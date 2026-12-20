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
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 0
+ 27 1
v n8
= 28 29
imp 30 5
all 31
imp 32 5
s 3
+ 34 1
v n3
* 27 36
s 37
= 35 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 3
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
* 3 1
v n9
= 53 54
imp 55 5
all 56
imp 57 5
= 53 36
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 34
+ 67 1
s 27
* 69 36
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 34
= 43 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 35 71
imp 87 5
all 88
imp 89 5
+ 76 3
= 43 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 33 103
all 104
all 105
s 43
+ 107 1
v n6
s 109
* 110 3
s 111
= 108 112
imp 113 5
all 114
imp 115 5
* 1 112
+ 117 43
= 0 118
imp 119 5
all 120
imp 121 5
imp 122 5
imp 116 123
imp 124 5
imp 125 5
imp 106 126
imp 127 5
imp 128 5
imp 26 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
all 135
imp 136 5
v n7
= 28 138
imp 139 5
all 140
imp 141 5
= 53 29
imp 143 5
all 144
imp 145 5
imp 146 64
all 147
imp 148 84
imp 148 5
imp 150 98
imp 151 5
imp 149 152
imp 153 5
imp 52 154
imp 142 155
all 156
all 157
s 36
+ 159 1
v n5
s 161
* 162 3
s 163
= 160 164
imp 165 5
all 166
imp 167 5
* 1 164
+ 169 36
= 0 170
imp 171 5
all 172
imp 173 5
imp 174 5
imp 168 175
imp 176 5
imp 177 5
imp 158 178
imp 179 5
imp 180 5
imp 26 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 186 5
all 187
imp 188 5
= 3 1
imp 189 190
imp 137 191
all 192
all 193
imp 190 5
s 10
* 196 3
= 197 1
imp 195 198
imp 194 199
imp 8 200
all 201
all 202"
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
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 479 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
* 0 0
+ 976 1
= 977 0
imp 978 89
all 979
imp 980 89
* 51 51
= 246 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 201 89
imp 990 219
all 991
all 992
s 454
+ 994 1
* 6 6
= 995 996
imp 997 89
all 998
imp 999 89
all 1000
+ 454 1
= 1002 454
imp 1003 89
all 1004
imp 1005 89
imp 1000 89
imp 1006 1007
imp 1008 89
all 1009
= 1002 17
imp 1011 89
all 1012
imp 1013 89
= 184 996
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1014 1019
imp 1020 89
= 1002 413
imp 1022 89
all 1023
imp 1024 89
= 941 996
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1025 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1021 1035
all 1036
all 1037
imp 1021 89
all 1039
imp 1040 89
all 1041
= 70 5
imp 1043 89
all 1044
imp 1045 89
= 5 51
imp 1047 89
s 51
+ 1049 1
= 1050 5
imp 1051 89
all 1052
imp 1053 89
imp 290 89
= 1 5
imp 1055 1056
imp 398 1057
all 1058
imp 1059 89
imp 1054 1060
imp 1061 89
imp 1062 89
imp 202 1063
imp 1048 1064
imp 1046 1065
all 1066
all 1067
= 1050 17
imp 1069 89
all 1070
imp 1071 89
imp 201 1063
imp 1072 1073
imp 1046 1074
all 1075
all 1076
= 672 127
imp 1078 89
all 1079
imp 1080 89
s 161
+ 1082 1
= 1083 163
imp 1084 89
all 1085
imp 1086 89
imp 123 1087
imp 355 1088
imp 1081 1089
all 1090
all 1091
all 1092
all 1093
= 7 454
imp 1095 89
all 1096
imp 1097 89
imp 1054 1098
all 1099
imp 1021 494
imp 1072 1101
all 1102
all 1103
all 1101
imp 1054 1105
all 1106
imp 1056 89
imp 1108 89
imp 1055 1109
imp 1110 89
imp 1111 89
imp 398 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1063 1117
imp 1054 1118
all 1119
= 48 5
imp 1121 89
all 1122
imp 1123 89
imp 1124 206
all 1125
= 5 0
imp 1127 89
imp 207 1128
imp 1046 1129
all 1130
all 1131
imp 207 123
imp 1046 1133
all 1134
all 1135
imp 494 89
imp 1054 1137
imp 1138 89
imp 1139 89
imp 398 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1063 1145
imp 1054 1146
all 1147
* 17 17
+ 1149 1
= 1150 127
imp 1151 89
all 1152
imp 1153 89
= 1002 127
imp 1155 89
all 1156
imp 1157 89
= 775 996
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1158 1163
imp 1164 89
imp 1165 123
imp 1154 1166
all 1167
all 1168
all 1169
all 1166
imp 398 89
imp 1171 1172
imp 1054 1173
all 1174
imp 1175 89
imp 1054 1176
imp 1177 89
imp 1062 1178
imp 1178 1062
imp 1180 89
imp 1179 1181
imp 1182 89
all 1183
imp 289 89
imp 219 1185
imp 1054 1186
all 1187
= 1 17
imp 1055 1189
imp 289 1190
all 1191
imp 1192 89
imp 1072 1193
imp 1194 89
imp 1188 1195
imp 1018 1196
imp 1072 1197
all 1198
all 1199
= 1050 1049
imp 1201 89
all 1202
imp 1203 89
= 59 1049
imp 1205 89
all 1206
imp 1207 89
= 1 1049
imp 1055 1209
imp 1208 1210
all 1211
imp 1212 89
imp 1204 1213
imp 1214 89
+ 69 1
= 1216 127
imp 1217 89
imp 534 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 359 1226
all 1227
all 1228
= 17 0
imp 1230 1127
= 7 142
imp 1232 89
all 1233
imp 1234 89
+ 463 1
= 1236 142
imp 1237 89
imp 1235 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 604 1243
imp 1244 89
imp 1231 1245
imp 1246 89
imp 1220 1247
all 1248
all 1249
all 1250
all 1251
imp 1127 206
imp 355 1223
imp 1254 89
imp 1253 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
all 1260
all 1261
= 1 127
imp 1230 1263
+ 368 5
= 1265 142
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 534 1270
imp 1271 89
imp 604 1272
imp 1273 89
imp 1264 1274
imp 1275 89
imp 1220 1276
all 1277
all 1278
all 1279
all 1280
imp 1127 1189
+ 70 5
= 1283 127
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 494 1288
imp 1289 89
imp 355 1290
imp 1291 89
imp 1282 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
all 1298
= 1049 0
imp 1300 1056
= 246 1049
imp 1302 89
all 1303
imp 1304 89
= 7 1049
imp 1306 89
all 1307
imp 1308 89
* 1049 1
+ 1310 5
= 1311 17
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1305 1318
imp 1319 89
imp 1301 1320
imp 1321 89
imp 207 290
imp 1322 1323
all 1324
all 1325
+ 1 1
= 5 1327
imp 1328 89
all 1329
imp 1330 89
= 1310 5
imp 1332 89
all 1333
imp 1334 89
imp 1331 1335
imp 1335 1331
imp 1337 89
imp 1336 1338
imp 1339 89
all 1340
imp 231 89
all 1342
imp 1343 89
imp 1344 206
all 1345
= 368 18
imp 1347 89
all 1348
imp 1349 89
= 368 5
imp 1351 89
all 1352
imp 1353 89
imp 1350 1354
imp 372 1355
all 1356
all 1357
all 1358
imp 1350 372
imp 1354 1360
all 1361
all 1362
all 1363
+ 17 163
+ 0 368
= 1365 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 1046
all 1374
all 1375
* 142 5
+ 127 1377
* 142 1
+ 17 1379
= 1378 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
+ 17 1377
+ 127 1379
= 1388 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1387 1396
all 1397
all 1398
all 1399
= 775 479
imp 1401 89
all 1402
imp 1403 89
* 142 127
+ 1405 17
= 1406 479
imp 1407 89
imp 1404 1408
imp 1409 89
= 7 479
imp 1411 89
all 1412
imp 1413 89
+ 1377 1
= 1415 479
imp 1416 89
imp 1414 1417
imp 1418 89
= 127 5
= 17 1
imp 1421 89
imp 1420 1422
imp 1423 89
imp 1419 1424
imp 1410 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
imp 1276 1220
imp 1247 1433
imp 604 1434
all 1435
all 1436
all 1437
all 1438
imp 1276 1217
imp 1247 1440
all 1441
all 1442
all 1443
all 1444
+ 142 368
= 1365 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1294 1453
all 1454
all 1455
all 1456
+ 17 142
* 479 5
+ 1458 1459
+ 17 127
* 479 1
+ 1461 1462
= 1460 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
+ 142 1459
+ 127 1462
= 1471 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1470 1479
all 1480
all 1481
all 1482
all 1483
imp 1479 1470
all 1485
all 1486
all 1487
all 1488
imp 1046 1373
all 1490
all 1491
+ 127 17
+ 1493 1379
= 1378 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 1354
imp 1354 1501
imp 1503 89
imp 1502 1504
imp 1505 89
all 1506
all 1507
all 1508
+ 1461 1
= 1510 5
imp 1511 89
all 1512
imp 1513 89
imp 201 1514
imp 1387 1515
all 1516
all 1517
all 1518
+ 5 127
= 184 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 123
imp 1387 1525
all 1526
all 1527
all 1528
imp 534 119
imp 850 1530
imp 1387 1531
all 1532
all 1533
all 1534
+ 127 1459
+ 17 1462
= 1536 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 1471 1537
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1544 1551
imp 1479 1552
all 1553
all 1554
all 1555
all 1556
+ 17 368
= 1365 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
all 1565
all 1566
* 0 5
+ 127 1568
+ 17 48
= 1569 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 119
imp 119 1577
imp 1579 89
imp 1578 1580
imp 1581 89
all 1582
all 1583
= 142 0
= 5 127
imp 1585 1586
= 246 479
imp 1588 89
all 1589
imp 1590 89
+ 1462 17
= 1592 142
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 622 1597
imp 1598 89
imp 1591 1599
imp 1600 89
imp 1587 1601
imp 1602 89
imp 1585 1189
+ 1462 5
= 1605 127
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1414 1610
imp 1611 89
imp 1591 1612
imp 1613 89
imp 1604 1614
imp 1615 89
* 281 5
+ 479 1617
* 281 1
+ 142 1619
= 1618 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 119
imp 119 1627
imp 1629 89
imp 1628 1630
imp 1631 89
imp 1616 1632
imp 1603 1633
all 1634
all 1635
all 1636
all 1637
all 1638
imp 1230 1586
+ 368 17
= 1641 142
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 850 1646
imp 1647 89
imp 604 1648
imp 1649 89
imp 1640 1650
imp 1651 89
imp 1276 119
imp 1652 1653
all 1654
all 1655
all 1656
all 1657
= 1283 0
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 494 1663
imp 1664 89
imp 355 1665
imp 1666 89
imp 1253 1667
imp 1668 89
imp 1669 206
all 1670
all 1671
= 70 127
imp 1673 89
all 1674
imp 1675 89
imp 206 1676
imp 1676 206
imp 1678 89
imp 1677 1679
imp 1680 89
imp 1294 1681
all 1682
all 1683
all 1684
+ 142 69
+ 127 70
= 1686 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1127 1263
= 1283 142
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 494 1700
imp 1701 89
imp 355 1702
imp 1703 89
imp 1695 1704
imp 1705 89
imp 1706 1189
all 1707
imp 201 1708
imp 1694 1709
all 1710
all 1711
all 1712
imp 1322 206
all 1714
imp 1331 1715
imp 1715 1331
imp 1717 89
imp 1716 1718
imp 1719 89
all 1720
imp 1331 89
imp 1322 290
all 1723
imp 1722 1724
imp 1724 1722
imp 1726 89
imp 1725 1727
imp 1728 89
all 1729
* 1049 5
+ 1731 51
= 1310 1732
imp 1733 89
all 1734
all 1735
imp 1735 89
imp 1737 89
all 1738
= 1732 1327
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
+ 1310 51
= 5 1746
imp 1747 89
all 1748
imp 1749 89
imp 1722 1750
imp 1750 1722
imp 1752 89
imp 1751 1753
imp 1754 89
all 1755
imp 1046 1354
imp 372 1757
all 1758
all 1759
all 1760
imp 1062 1172
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1055 1766
all 1767
imp 1335 89
imp 1750 1769
all 1770
= 17 1746
imp 1772 89
all 1773
imp 1774 89
imp 1046 1775
imp 1750 1776
all 1777
all 1778
imp 1209 89
imp 1780 1750
imp 1062 1781
all 1782
s 1049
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
imp 1750 89
imp 398 1797
imp 1798 89
imp 1799 89
imp 1062 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1796 1805
imp 1789 1806
all 1807
imp 490 216
imp 132 206
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
+ 127 1731
+ 17 1310
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 17 1327
imp 1828 89
all 1829
imp 1830 89
imp 1831 1331
imp 1331 1831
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
= 1379 5
imp 1844 89
all 1845
imp 1846 89
imp 1479 1847
imp 1847 1479
imp 1849 89
imp 1848 1850
imp 1851 89
imp 120 1852
all 1853
all 1854
all 1855
all 1856
imp 1813 1331
all 1858
imp 1859 1836
imp 1836 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 219 1864
all 1865
all 1866
imp 1797 1331
imp 1331 1797
imp 1869 89
imp 1868 1870
imp 1871 89
all 1872
imp 1775 1750
imp 1750 1775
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
imp 1750 1859
imp 1775 1887
all 1888
all 1889
imp 355 356
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 1331
all 1900
imp 1780 1901
imp 1062 1902
all 1903
= 5 1049
imp 1905 89
imp 1046 1906
imp 1750 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1195 1915
all 1916
all 1917
= 59 629
imp 1919 89
all 1920
imp 1921 89
imp 1922 291
all 1923
imp 1924 311
imp 1924 89
imp 1926 325
imp 1927 89
imp 1925 1928
imp 1929 89
imp 280 1930
imp 265 1931
all 1932
all 1933
= 775 248
imp 1935 89
all 1936
imp 1937 89
+ 253 127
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
imp 261 1950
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
= 184 629
imp 1962 89
all 1963
imp 1964 89
= 59 833
imp 1966 89
all 1967
imp 1968 89
imp 1969 291
all 1970
imp 1971 311
imp 1971 89
imp 1973 325
imp 1974 89
imp 1972 1975
imp 1976 89
imp 280 1977
imp 1965 1978
all 1979
all 1980
* 673 5
s 1982
= 775 1983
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
imp 261 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 608 290
imp 483 2009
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
imp 934 2023
all 2024
all 2025
all 2026
= 672 1983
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
imp 261 2043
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
s 629
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 673
* 2066 5
s 2067
= 775 2068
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
imp 261 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1056
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 398 290
imp 289 2106
all 2107
imp 608 2106
all 2109
imp 2108 2110
imp 372 2111
all 2112
all 2113
all 2114
imp 398 291
all 2116
imp 2108 2117
all 2118
all 2119
imp 398 398
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 289 398
imp 608 2131
all 2132
imp 2133 89
imp 398 2134
imp 2135 89
imp 2136 89
imp 289 2137
imp 2138 89
imp 608 398
imp 289 2140
all 2141
imp 2142 89
imp 289 2143
imp 2144 89
imp 2145 89
imp 398 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1379 127
imp 2153 89
all 2154
imp 2155 89
imp 1387 1544
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 483 398
imp 608 2163
all 2164
imp 2165 89
imp 608 2166
imp 2167 89
imp 2168 89
imp 289 2169
imp 2170 89
imp 289 2163
all 2172
imp 2173 89
imp 608 2174
imp 2175 89
imp 2176 89
imp 398 2177
imp 2178 89
imp 2171 2179
imp 1479 2180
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
+ 1379 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 474 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 483 2140
all 2205
imp 2206 89
imp 289 2207
imp 2208 89
imp 2209 89
imp 608 2210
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
imp 490 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 463 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1046 2232
all 2233
all 2234
all 2235
imp 1230 89
imp 2232 1046
imp 2237 2238
all 2239
all 2240
all 2241
= 368 479
imp 2243 89
all 2244
imp 2245 89
= 368 142
imp 2247 89
all 2248
imp 2249 89
imp 483 608
imp 285 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 479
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
imp 119 1046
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
imp 398 2293
imp 289 2294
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
= 59 463
imp 2306 89
all 2307
imp 2308 89
imp 2309 289
imp 289 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 398 2009
all 2319
imp 2309 398
imp 398 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1405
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
= 1050 127
imp 2347 89
all 2348
imp 2349 89
imp 1055 1263
imp 608 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 372 89
* 833 629
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 833
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 291
all 2369
imp 2370 311
imp 2370 89
imp 2372 325
imp 2373 89
imp 2371 2374
imp 2375 89
imp 280 2376
imp 2362 2377
all 2378
all 2379
* 629 479
s 2381
* 2382 5
s 2383
= 672 2384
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
imp 261 2401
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
imp 261 2431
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
= 672 2454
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
imp 261 2471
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
imp 261 2498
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
imp 483 291
all 2517
= 184 800
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 291
all 2529
imp 2530 311
imp 2530 89
imp 2532 325
imp 2533 89
imp 2531 2534
imp 2535 89
imp 280 2536
imp 2522 2537
all 2538
all 2539
* 899 5
s 2541
= 672 2542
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
imp 261 2559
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
imp 2571 291
all 2572
imp 2573 311
imp 2573 89
imp 2575 325
imp 2576 89
imp 2574 2577
imp 2578 89
imp 280 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 261 2586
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
imp 261 2613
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
s 800
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 899
* 2634 5
s 2635
= 672 2636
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
imp 261 2653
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
imp 261 2680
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
* 2363 800
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 800 281
+ 2708 673
s 2709
* 2710 5
s 2711
= 672 2712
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
imp 261 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 775 2636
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
imp 261 2753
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
imp 261 2780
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
imp 1235 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1046 89
all 2443
imp 2801 2802
imp 1195 2803
all 2804
all 2805
imp 1354 1350
imp 372 2807
all 2808
all 2809
all 2810
= 59 1493
imp 2812 89
all 2813
imp 2814 89
imp 2815 290
imp 289 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 793 1931
all 2826
all 2827
imp 2828 884
imp 2829 89
imp 2830 89
imp 261 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 793 1978
all 2840
all 2841
imp 2842 884
imp 2843 89
imp 2844 89
imp 261 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 800 281
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 479 127
s 2862
+ 2863 1
+ 281 142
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
imp 261 2885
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
* 479 629
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 880
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 479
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
imp 261 2931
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
= 1050 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1055 2948
imp 483 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 880
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 261 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 800 629
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 833 800
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 291
all 2980
imp 2981 311
imp 2981 89
imp 2983 325
imp 2984 89
imp 2982 2985
imp 2986 89
imp 280 2987
imp 2974 2988
all 2989
all 2990
* 281 479
s 2992
* 2993 5
s 2994
= 775 2995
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
imp 261 3012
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
imp 261 3046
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
imp 793 2988
all 3063
all 3064
imp 3065 884
imp 3066 89
imp 3067 89
imp 261 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 895 3076
all 3077
all 3078
imp 1046 3079
all 3080
all 3081
imp 102 291
all 3083
imp 3084 311
imp 3084 89
imp 3086 325
imp 3087 89
imp 3085 3088
imp 3089 89
imp 280 3090
imp 265 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 261 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1046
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
imp 261 3119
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
imp 261 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1046
imp 3127 3139
all 3140
all 3141
imp 1046 3142
all 3143
all 3144
imp 398 119
imp 1046 3146
all 3147
all 3148
imp 2293 290
all 3150
imp 2293 89
imp 1062 3152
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
imp 398 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 1331
all 3172
imp 1789 3173
all 3174
= 0 1746
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 1049
imp 3181 89
all 3182
imp 3183 89
imp 1208 291
all 3185
imp 3186 311
imp 3186 89
imp 3188 325
imp 3189 89
imp 3187 3190
imp 3191 89
imp 280 3192
imp 3184 3193
all 3194
all 3195
* 1784 5
s 3197
= 775 3198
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
imp 261 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 290
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 291
all 3230
imp 3231 311
imp 3231 89
imp 3233 325
imp 3234 89
imp 3232 3235
imp 3236 89
imp 280 3237
imp 3229 3238
all 3239
all 3240
s 1731
= 775 3242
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
imp 261 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 290
all 3268
imp 1048 1905
imp 2839 290
imp 3270 3271
all 3272
all 3273
imp 2839 1750
all 3275
imp 3276 1210
imp 1210 3276
imp 3278 89
imp 3277 3279
imp 3280 89
all 3281
all 3271
imp 3283 1210
imp 1210 3283
imp 3285 89
imp 3284 3286
imp 3287 89
all 3288
imp 2858 2580
all 3290
all 3291
= 775 2868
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
imp 261 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
= 8 1493
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 136 3321
imp 3322 89
imp 3316 3323
all 3324
all 3325
imp 895 3326
all 3327
all 3328
all 3329
imp 2597 2556
imp 3331 89
imp 3332 89
imp 261 3333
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
imp 2839 359
imp 355 3350
all 3351
all 3352
= 8 51
imp 3354 89
all 3355
imp 3356 89
imp 2839 3357
all 3358
imp 3359 1208
imp 359 3360
all 3361
imp 895 219
all 3363
all 3364
all 3365
imp 2839 219
all 3367
all 3368
= 184 833
imp 3370 89
all 3371
imp 3372 89
imp 3373 2580
all 3374
all 3375
+ 673 1
* 2058 5
s 3378
= 3377 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 479
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 89
imp 3376 3393
imp 3394 89
imp 3395 89
imp 261 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
= 184 2975
imp 3405 89
all 3406
imp 3407 89
imp 3408 2377
all 3409
all 3410
* 629 281
s 3412
* 3413 5
s 3414
= 775 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 127
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3428 89
imp 3411 3429
imp 3430 89
imp 3431 89
imp 261 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
= 1236 5
imp 3441 89
all 3442
imp 3443 89
imp 3440 3444
imp 3127 3445
imp 3404 3446
all 3447
all 3448
all 3449
all 3450
all 3451
imp 3138 89
all 3453
imp 2853 89
all 3455
imp 3456 89
hyp
spec 974 5 3458
spec 3457 5 3459
* 1049 17
= 3461 5
* 1049 127
= 3463 17
* 1049 142
= 3465 1
= 1 1377
= 1379 3465
mp 1212 3458 3458
intro 3469
intro 3470
mp 1214 3458 3471
intro 3472
dne 3473
spec 1211 1 3474
spec 3361 1 3458
= 0 1
imp 3477 89
imp 3478 359
imp 112 3479
spec 225 0 3458
spec 3480 1 3481
spec 112 1 3458
mp 112 3482 3483
spec 1131 1 3458
spec 1130 17 3485
* 1 127
= 3487 17
spec 287 127 3458
* 5 142
= 3490 1
* 1 142
= 1379 3492
spec 66 127 3458
spec 3493 1 3494
refl 368
law 3496
subst 3467 368 3487 3495 3497
subst 3491 368 17 3458 3498
mp 3488 3489 3499
intro 3500
mp 289 3486 3501
= 0 17
imp 359 3478
spec 204 0 3458
spec 3504 17 3505
imp 136 359
imp 604 3507
imp 123 359
imp 355 3509
all 3510
spec 140 51 3458
spec 3511 5 3512
spec 3508 17 3513
= 775 3379
imp 3515 89
all 3516
imp 3517 89
+ 3384 127
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 3376 3527
imp 3528 89
imp 3529 89
imp 261 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 359
imp 1591 3539
spec 3352 127 3458
spec 3540 5 3541
= 0 127
imp 3543 89
= 2 142
imp 3545 89
all 3546
imp 3547 89
spec 3480 127 3481
spec 112 127 3458
mp 3548 3549 3550
= 127 17
= 142 1
= 48 127
imp 3554 89
all 3555
imp 3556 89
spec 1125 17 3458
subst 608 127 0 3458 3458
mp 3557 3558 3559
refl 17
law 3561
subst 1263 17 0 3560 3562
subst 3553 0 17 3563 3458
mp 3552 3458 3564
intro 3565
refl 0
law 3567
subst 206 0 127 3458 3568
mp 2186 3566 3569
intro 3570
mp 3544 3551 3571
mp 474 3542 3572
mp 3127 3573 3458
mp 355 3514 3574
= 775 2542
imp 3576 89
all 3577
imp 3578 89
+ 2547 127
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 3116 3588
imp 3589 89
imp 3590 89
imp 261 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 478
spec 3368 17 3458
spec 3600 5 3601
mp 2969 3602 3458
mp 490 3575 3603
mp 604 3506 3604
subst 1263 17 0 3458 3562
mp 3503 3605 3606
intro 3607
mp 2237 3502 3608
subst 206 0 1 3458 3568
mp 206 3609 3610
intro 3611
mp 3478 3484 3612
mp 359 3476 3613
imp 1054 89
imp 3615 3357
spec 992 51 3458
spec 3616 1 3617
= 775 127
imp 3619 89
all 3620
imp 3621 89
spec 196 17 3458
+ 163 1
= 3624 127
imp 3625 89
all 3626
imp 3627 89
= 775 163
imp 3629 89
all 3630
imp 3631 89
= 672 161
imp 3633 89
all 3634
imp 3635 89
= 162 5
imp 3637 89
all 3638
imp 3639 89
= 672 5
imp 3641 89
all 3642
imp 3643 89
imp 3640 3644
imp 3636 3645
= 3377 17
imp 3647 89
all 3648
imp 3649 89
= 3377 5
imp 3651 89
all 3652
imp 3653 89
imp 123 3654
imp 3650 3655
all 3656
spec 140 183 3458
spec 3657 70 3658
spec 3646 17 3659
* 51 127
s 3661
+ 3662 1
= 3663 163
imp 3664 89
all 3665
imp 3666 89
= 775 3662
imp 3668 89
all 3669
imp 3670 89
* 51 142
s 3672
= 672 3673
imp 3674 89
all 3675
imp 3676 89
+ 3673 1
= 3678 5
imp 3679 89
all 3680
imp 3681 89
imp 3682 3644
imp 3677 3683
* 51 17
s 3685
spec 3657 3686 3658
spec 3684 70 3687
= 183 3686
= 413 1
imp 3690 3644
spec 125 183 3458
spec 3691 3686 3692
+ 51 17
= 1 3662
= 3662 1
+ 17 51
+ 1 127
= 128 3698
spec 15 17 3458
spec 3699 51 3700
+ 127 51
= 1 3702
= 3702 1
+ 17 0
s 3705
+ 127 0
s 3707
= 3708 208
add0 17
law 3710
refl 3706
law 3712
subst 3709 3705 17 3711 3713
addS 17 0
law 3715
subst 3704 3706 183 3714 3716
refl 3697
law 3718
subst 3703 3697 183 3717 3719
= 3662 208
spec 56 17 3458
refl 3686
law 3723
subst 3721 3685 17 3722 3724
subst 3696 183 3697 3720 3725
subst 3696 3697 3694 3701 3726
subst 3695 3686 3694 3727 3724
subst 3690 3697 3694 3701 3720
subst 3690 3694 3686 3728 3729
mp 3689 3693 3730
mp 3671 3688 3731
* 5 127
+ 3733 1
= 3734 163
imp 3735 89
all 3736
imp 3737 89
= 3663 3733
imp 3739 89
all 3740
imp 3741 89
= 3678 2265
imp 3743 89
all 3744
imp 3745 89
+ 2265 1
= 3747 5
imp 3748 89
all 3749
imp 3750 89
imp 3751 3682
imp 3746 3752
* 51 479
s 3754
+ 3755 1
= 3756 17
imp 3757 89
all 3758
imp 3759 89
= 3756 5
imp 3761 89
all 3762
imp 3763 89
imp 123 3764
imp 3760 3765
all 3766
* 1 17
spec 140 3686 3458
spec 3767 3768 3769
spec 3753 70 3770
= 128 127
imp 3772 89
all 3773
imp 3774 89
= 3678 69
imp 3776 89
all 3777
imp 3778 89
imp 745 3779
imp 474 3780
imp 1072 3781
+ 3686 1
= 3783 163
imp 3784 89
all 3785
imp 3786 89
imp 123 3787
imp 355 3788
imp 2350 3789
all 3790
all 3791
spec 1093 51 3458
spec 3792 1 3793
spec 3791 17 3794
spec 3782 17 3795
mp 1054 3796 3458
= 246 281
imp 3798 89
all 3799
imp 3800 89
= 184 2363
imp 3802 89
all 3803
imp 3804 89
= 59 2523
imp 3806 89
all 3807
imp 3808 89
imp 3809 291
all 3810
imp 3811 311
imp 3811 89
imp 3813 325
imp 3814 89
imp 3812 3815
imp 3816 89
imp 280 3817
imp 3805 3818
all 3819
all 3820
* 2626 5
s 3822
= 775 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 127
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 89
imp 3821 3837
imp 3838 89
imp 3839 89
imp 261 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 359
imp 3801 3849
spec 3352 142 3458
spec 3850 17 3851
= 0 142
imp 3853 89
= 2 479
imp 3855 89
all 3856
imp 3857 89
spec 3480 142 3481
spec 112 142 3458
mp 3858 3859 3860
= 142 127
= 479 1
= 48 142
imp 3864 89
all 3865
imp 3866 89
spec 1125 127 3458
subst 483 142 0 3458 3458
mp 3867 3868 3869
refl 127
law 3871
subst 2948 127 0 3870 3872
subst 3863 0 127 3873 3458
mp 3862 3458 3874
intro 3875
subst 206 0 142 3458 3568
mp 1585 3876 3877
intro 3878
mp 3854 3861 3879
mp 1591 3852 3880
mp 3404 3881 3458
mp 604 3797 3882
spec 107 17 3458
mp 3775 3883 3884
mp 3742 3771 3885
= 3768 70
= 3733 1
imp 3888 3751
spec 125 3768 3458
spec 3889 70 3890
= 1 163
= 368 3487
spec 66 17 3458
spec 3893 1 3894
refl 70
law 3896
subst 3892 70 3768 3895 3897
mp 3887 3891 3898
mp 3738 3886 3899
mp 3667 3732 3900
mp 3632 3660 3901
* 833 281
= 184 3903
imp 3904 89
all 3905
imp 3906 89
* 2363 629
= 59 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 291
all 3913
imp 3914 311
imp 3914 89
imp 3916 325
imp 3917 89
imp 3915 3918
imp 3919 89
imp 280 3920
imp 3907 3921
all 3922
all 3923
* 629 142
s 3925
* 3926 5
s 3927
= 3377 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 479
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
imp 3941 89
imp 3924 3942
imp 3943 89
imp 3944 89
imp 261 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
+ 899 1
= 3954 3823
imp 3955 89
all 3956
imp 3957 89
+ 3828 281
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 3821 3967
imp 3968 89
imp 3969 89
imp 261 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
= 184 3908
imp 3979 89
all 3980
imp 3981 89
* 2523 800
= 59 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 291
all 3988
imp 3989 311
imp 3989 89
imp 3991 325
imp 3992 89
imp 3990 3993
imp 3994 89
imp 280 3995
imp 3982 3996
all 3997
all 3998
* 800 479
s 4000
* 4001 5
s 4002
= 775 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 127
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
imp 4016 89
imp 3999 4017
imp 4018 89
imp 4019 89
imp 261 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 3640
imp 2969 4029
imp 3978 4030
= 184 2523
imp 4032 89
all 4033
imp 4034 89
v n12
= 59 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 291
all 4041
imp 4042 311
imp 4042 89
imp 4044 325
imp 4045 89
imp 4043 4046
imp 4047 89
imp 280 4048
imp 4035 4049
all 4050
all 4051
+ 2058 1
s 833
* 4054 5
s 4055
= 4053 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 629
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 89
imp 4052 4070
imp 4071 89
imp 4072 89
imp 261 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 184 3983
imp 4082 89
all 4083
imp 4084 89
* 4036 833
= 59 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 291
all 4091
imp 4092 311
imp 4092 89
imp 4094 325
imp 4095 89
imp 4093 4096
imp 4097 89
imp 280 4098
imp 4085 4099
all 4100
all 4101
s 3903
* 4103 5
s 4104
= 775 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 127
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
imp 4118 89
imp 4102 4119
imp 4120 89
imp 4121 89
imp 261 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
* 479 17
+ 4131 1
= 4132 5
imp 4133 89
all 4134
imp 4135 89
imp 4130 4136
imp 3127 4137
imp 4081 4138
all 4139
= 184 4036
imp 4141 89
all 4142
imp 4143 89
v n13
= 59 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 291
all 4150
imp 4151 311
imp 4151 89
imp 4153 325
imp 4154 89
imp 4152 4155
imp 4156 89
imp 280 4157
imp 4144 4158
all 4159
all 4160
s 2363
* 4162 5
s 4163
= 3377 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 479
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
imp 4161 4178
imp 4179 89
imp 4180 89
imp 261 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
= 672 3379
imp 4190 89
all 4191
imp 4192 89
+ 3384 142
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 89
imp 3376 4202
imp 4203 89
imp 4204 89
imp 261 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
= 184 4086
imp 4214 89
all 4215
imp 4216 89
* 4145 2363
= 59 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 291
all 4223
imp 4224 311
imp 4224 89
imp 4226 325
imp 4227 89
imp 4225 4228
imp 4229 89
imp 280 4230
imp 4217 4231
all 4232
all 4233
s 3908
* 4235 5
s 4236
= 775 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 127
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4234 4251
imp 4252 89
imp 4253 89
imp 261 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 3444
imp 4213 4263
imp 4189 4264
all 4265
all 4266
= 184 4145
imp 4268 89
all 4269
imp 4270 89
v n14
= 59 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 291
all 4277
imp 4278 311
imp 4278 89
imp 4280 325
imp 4281 89
imp 4279 4282
imp 4283 89
imp 280 4284
imp 4271 4285
all 4286
all 4287
s 2523
* 4289 5
s 4290
= 3377 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 479
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 4304 89
imp 4288 4305
imp 4306 89
imp 4307 89
imp 261 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
* 4145 800
= 184 4317
imp 4318 89
all 4319
imp 4320 89
* 4272 833
= 59 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 291
all 4327
imp 4328 311
imp 4328 89
imp 4330 325
imp 4331 89
imp 4329 4332
imp 4333 89
imp 280 4334
imp 4321 4335
all 4336
all 4337
* 2523 281
s 4339
* 4340 5
s 4341
= 775 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 127
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4358 89
imp 261 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 3444
imp 3127 4368
imp 4316 4369
all 4370
all 4371
all 4372
spec 3451 142 3458
spec 4373 5 4374
spec 4267 17 4375
spec 4140 1 4376
spec 4031 17 4377
mp 3404 4378 3458
mp 2839 4379 3458
imp 622 330
all 4381
all 4382
* 413 5
s 4384
= 3954 4385
imp 4386 89
all 4387
imp 4388 89
* 1 4385
+ 4390 281
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4389 4396
imp 4397 89
imp 4398 89
imp 4383 4399
imp 4400 89
imp 4401 89
imp 261 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
= 1 4131
refl 1377
law 4412
subst 4411 1377 127 3458 4413
subst 4410 127 1377 4414 3458
mp 3953 4380 4415
mp 3628 3902 4416
mp 3622 3623 4417
intro 4418
mp 3615 3618 4419
intro 4420
gen 4421
mp 3359 3614 4422
mp 1208 3475 4423
= 1379 142
refl 1
law 4426
subst 1056 1 51 3458 4427
spec 53 127 3458
subst 4425 51 1 4428 4429
subst 3467 368 127 4430 3497
subst 3553 368 17 3458 4431
mp 3552 3458 4432
intro 4433
mp 1055 4424 4434
subst 1056 1 1049 4435 4427
* 142 1049
= 4437 1
+ 127 127
= 1 3465
+ 51 51
* 4441 127
* 4441 142
= 4443 1
+ 3661 3661
+ 3672 3672
= 4446 1
+ 127 3661
+ 142 3672
= 4449 143
spec 56 127 3458
refl 4448
law 4452
subst 4450 3661 127 4451 4453
+ 1 3672
= 4446 4455
refl 4445
law 4457
subst 4456 3661 127 4451 4458
subst 4447 4448 4439 4454 4459
* 4441 1
+ 55 55
= 4461 4462
+ 51 5
* 4464 1
+ 55 59
= 4465 4466
all 4467
spec 80 51 3458
spec 4468 51 4469
spec 4463 127 4470
subst 4444 4445 4439 4460 4471
= 3465 3492
= 1 4441
= 4441 1
+ 51 0
s 4476
= 4477 208
add0 51
law 4479
refl 4477
law 4481
subst 4478 4476 51 4480 4482
addS 51 0
law 4484
subst 4475 4477 1049 4483 4485
refl 4441
law 4487
subst 4474 4441 1049 4486 4488
refl 3463
law 4490
subst 4473 1049 4441 4489 4491
subst 3466 4442 4439 4472 4492
subst 4440 3463 4439 4493 4491
* 127 4441
* 142 4441
= 4496 1
* 127 51
+ 4498 4498
* 142 51
+ 4500 4500
= 4501 1
+ 127 4498
+ 142 4500
= 4504 143
refl 4503
law 4506
subst 4505 4498 127 4429 4507
+ 1 4500
= 4501 4509
refl 4499
law 4511
subst 4510 4498 127 4429 4512
subst 4502 4503 4439 4508 4513
* 142 246
+ 4500 1379
= 4515 4516
* 479 8
+ 1459 1462
= 4518 4519
all 4520
spec 74 127 3458
spec 4521 51 4522
spec 4517 51 4523
subst 4497 4499 4439 4514 4524
= 4437 1379
* 127 1049
refl 4527
law 4528
subst 4526 1049 4441 4489 4529
subst 4438 4495 4439 4525 4530
subst 4438 4439 3463 4494 4531
subst 3468 1049 1 4436 4532
subst 3467 368 3463 4533 3497
subst 3466 368 17 3458 4534
mp 3464 3458 4535
intro 4536
gen 4537
mp 371 3458 4538
intro 4539
dne 4540
intro 4541
imp 3599 1421
imp 3404 4543
= 672 3823
imp 4545 89
all 4546
imp 4547 89
+ 3828 142
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 3821 4557
imp 4558 89
imp 4559 89
imp 261 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 3538 119
imp 4568 4569
all 4570
spec 4571 5 3458
spec 4544 1 4572
mp 3127 4573 3458
mp 3138 4574 3458
refl 5
law 4576
subst 1189 5 1 4575 4577
subst 3599 1 5 4578 3458
mp 2969 3458 4579
intro 4580
gen 4581
mp 3454 3460 4582
intro 4583
dne 4584
mp 2839 4542 4585
mp 3462 3458 4586
intro 4587
gen 4588
mp 3454 3460 4589
intro 4590
dne 4591
intro 4592
intro 4593
intro 4594
gen 4595
gen 4596
intro 4597
imp 494 3451
all 4599
all 4600
= 7 6
imp 4602 89
all 4603
imp 4604 89
= 7 183
imp 4606 89
all 4607
imp 4608 89
imp 4609 3451
spec 4600 208 3458
spec 4610 1 4611
spec 107 208 3458
mp 4605 4612 4613
gen 4614
intro 4615
all 4610
imp 4600 4617
all 4618
= 7 0
imp 4620 89
all 4621
imp 4622 89
imp 4623 3451
all 4624
ind 4600
spec 196 1 3458
imp 112 201
imp 265 4628
= 775 17
imp 4630 89
all 4631
imp 4632 89
= 775 5
imp 4634 89
all 4635
imp 4636 89
imp 123 4637
imp 4633 4638
all 4639
spec 140 208 3458
spec 4640 0 4641
spec 4629 1 4642
mp 4623 4643 3458
mp 112 4644 3483
mp 195 4627 4645
intro 4646
dne 4647
intro 4648
gen 4649
mp 4625 4626 4650
spec 1767 1 3458
mp 1055 4652 3458
= 3377 3823
imp 4654 89
all 4655
imp 4656 89
+ 3828 479
= 17 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 89
imp 3821 4666
imp 4667 89
imp 4668 89
imp 261 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 184 2699
imp 4678 89
all 4679
imp 4680 89
* 2523 833
= 59 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 291
all 4687
imp 4688 311
imp 4688 89
imp 4690 325
imp 4691 89
imp 4689 4692
imp 4693 89
imp 280 4694
imp 4681 4695
all 4696
all 4697
s 2708
* 4699 5
s 4700
= 775 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 127
= 17 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
imp 4714 89
imp 4698 4715
imp 4716 89
imp 4717 89
imp 261 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 3444
imp 3127 4727
imp 4677 4728
all 4729
all 4730
all 4731
all 4732
= 3377 4056
imp 4734 89
all 4735
imp 4736 89
+ 4061 479
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 4052 4746
imp 4747 89
imp 4748 89
imp 261 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4130 3444
imp 3127 4758
imp 4757 4759
all 4760
all 4761
all 4762
all 4763
imp 3848 89
all 4765
imp 793 4049
all 4767
all 4768
imp 4769 884
imp 4770 89
imp 4771 89
imp 261 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
spec 974 142 3458
spec 4783 142 4784
+ 1405 1
= 4786 17
imp 4787 89
all 4788
imp 4789 89
= 184 2524
imp 4791 89
all 4792
imp 4793 89
* 4036 2523
= 59 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 291
all 4800
imp 4801 311
imp 4801 89
imp 4803 325
imp 4804 89
imp 4802 4805
imp 4806 89
imp 280 4807
imp 4794 4808
all 4809
all 4810
s 2975
* 4812 5
s 4813
= 775 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 127
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 4827 89
imp 4811 4828
imp 4829 89
imp 4830 89
imp 261 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
* 4145 4036
= 59 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 291
all 4847
imp 4848 311
imp 4848 89
imp 4850 325
imp 4851 89
imp 4849 4852
imp 4853 89
imp 280 4854
imp 793 4855
all 4856
all 4857
imp 4858 884
imp 4859 89
imp 4860 89
imp 261 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
* 479 142
spec 974 4873 3458
spec 4872 4873 4874
+ 4873 1
= 4876 127
imp 4877 89
all 4878
imp 4879 89
* 800 1
= 4881 629
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
= 800 208
imp 4887 89
all 4888
= 629 0
imp 4890 89
spec 213 629 3458
= 0 629
= 246 800
imp 4894 89
all 4895
imp 4896 89
spec 3504 629 3505
= 1050 800
imp 4899 89
all 4900
imp 4901 89
imp 1054 359
imp 1305 4903
spec 3511 1049 3512
spec 4904 629 4905
spec 117 51 3458
mp 1305 4906 4907
= 1 800
imp 1055 4909
imp 1969 4910
all 4911
imp 4912 89
imp 4902 4913
mp 4902 3458 3458
intro 4915
intro 4916
mp 4914 3458 4917
intro 4918
dne 4919
mp 4902 4908 4920
mp 4897 4898 4921
refl 629
law 4923
subst 4909 629 0 3458 4924
mp 4893 4922 4925
intro 4926
mp 4891 4892 4927
+ 2992 1
= 4929 142
imp 4930 89
all 4931
imp 4932 89
* 833 1
= 4934 2970
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
* 5 2911
+ 4940 1
= 4941 142
imp 4942 89
all 4943
imp 4944 89
= 4929 4940
imp 4946 89
all 4947
imp 4948 89
+ 3412 1
* 142 281
* 17 4951
= 4950 4952
imp 4953 89
all 4954
imp 4955 89
+ 4952 1
= 4957 5
imp 4958 89
all 4959
imp 4960 89
= 4950 5
imp 4962 89
all 4963
imp 4964 89
imp 4961 4965
imp 4956 4966
+ 2970 1
= 4968 17
imp 4969 89
all 4970
imp 4971 89
= 4968 5
imp 4973 89
all 4974
imp 4975 89
imp 123 4976
imp 4972 4977
all 4978
* 1 2265
spec 140 4873 3458
spec 4979 4980 4981
spec 4967 127 4982
= 4873 4980
= 2992 1
imp 4985 4965
spec 125 4873 3458
spec 4986 4980 4987
* 1 479
= 4989 4940
= 1 281
= 184 4842
imp 4992 89
all 4993
imp 4994 89
* 4272 4145
= 59 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 291
all 5001
imp 5002 311
imp 5002 89
imp 5004 325
imp 5005 89
imp 5003 5006
imp 5007 89
imp 280 5008
imp 4995 5009
all 5010
all 5011
+ 2912 1
s 2524
* 5014 5
s 5015
= 5013 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 2911
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5012 5030
imp 5031 89
imp 5032 89
imp 261 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
+ 2626 1
= 5042 5016
imp 5043 89
all 5044
imp 5045 89
+ 5021 800
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 89
imp 5012 5055
imp 5056 89
imp 5057 89
imp 261 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 184 4996
imp 5067 89
all 5068
imp 5069 89
v n15
* 5071 4272
= 59 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 291
all 5077
imp 5078 311
imp 5078 89
imp 5080 325
imp 5081 89
imp 5079 5082
imp 5083 89
imp 280 5084
imp 5070 5085
all 5086
all 5087
+ 4054 1
s 4795
* 5090 5
s 5091
= 5089 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 833
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
imp 5088 5106
imp 5107 89
imp 5108 89
imp 261 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
= 775 5092
imp 5118 89
all 5119
imp 5120 89
+ 5097 127
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 89
imp 5088 5130
imp 5131 89
imp 5132 89
imp 261 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
= 281 1
imp 5141 5142
imp 5117 5143
= 184 5072
imp 5145 89
all 5146
imp 5147 89
v n16
* 5149 5071
= 59 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 291
all 5155
imp 5156 311
imp 5156 89
imp 5158 325
imp 5159 89
imp 5157 5160
imp 5161 89
imp 280 5162
imp 5148 5163
all 5164
all 5165
s 4842
* 5167 5
s 5168
= 672 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 142
= 17 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 5182 89
imp 5166 5183
imp 5184 89
imp 5185 89
imp 261 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
= 775 5169
imp 5195 89
all 5196
imp 5197 89
+ 5174 127
= 17 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5198 5204
imp 5205 89
imp 5206 89
imp 5166 5207
imp 5208 89
imp 5209 89
imp 261 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 119
imp 5194 5219
all 5220
v n17
* 5222 5149
= 59 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 291
all 5228
imp 5229 311
imp 5229 89
imp 5231 325
imp 5232 89
imp 5230 5233
imp 5234 89
imp 280 5235
imp 1965 5236
all 5237
all 5238
imp 5239 2040
imp 5240 89
imp 5241 89
imp 261 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5239 1997
imp 5251 89
imp 5252 89
imp 261 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 119
imp 5250 5262
all 5263
all 5264
spec 2056 2970 3458
spec 5265 2970 5266
spec 5221 479 5267
spec 5144 3768 5268
mp 5066 5269 3458
= 208 800
= 4934 800
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
= 1050 833
imp 5277 89
all 5278
imp 5279 89
= 1 833
imp 1055 5281
imp 2571 5282
all 5283
imp 5284 89
imp 5280 5285
imp 5286 89
= 1050 2363
imp 5288 89
all 5289
imp 5290 89
= 1 2363
imp 1055 5292
imp 3809 5293
all 5294
imp 5295 89
imp 5291 5296
imp 5297 89
* 2363 1
= 5299 833
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
= 3954 4291
imp 5305 89
all 5306
imp 5307 89
+ 4296 281
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 4288 5317
imp 5318 89
imp 5319 89
imp 261 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
= 208 833
* 127 281
s 5330
+ 5331 1
= 5332 5092
imp 5333 89
all 5334
imp 5335 89
+ 5097 5330
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
imp 5088 5345
imp 5346 89
imp 5347 89
imp 261 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5329 5356
imp 5328 5357
imp 5304 5358
imp 5298 5359
= 1050 2523
imp 5361 89
all 5362
imp 5363 89
= 1 2523
imp 1055 5365
imp 4040 5366
all 5367
imp 5368 89
imp 5364 5369
imp 5370 89
* 2523 1
= 5372 2363
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
= 184 4272
imp 5378 89
all 5379
imp 5380 89
= 59 5071
imp 5382 89
all 5383
imp 5384 89
imp 5385 291
all 5386
imp 5387 311
imp 5387 89
imp 5389 325
imp 5390 89
imp 5388 5391
imp 5392 89
imp 280 5393
imp 5381 5394
all 5395
all 5396
s 4036
* 5398 5
s 5399
= 672 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 142
= 17 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
imp 5413 89
imp 5397 5414
imp 5415 89
imp 5416 89
imp 261 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 208 2363
= 2910 5169
imp 5427 89
all 5428
imp 5429 89
+ 5174 2908
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5430 5436
imp 5437 89
imp 5438 89
imp 5166 5439
imp 5440 89
imp 5441 89
imp 261 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5426 5450
imp 5425 5451
imp 5377 5452
imp 5371 5453
all 5454
= 1050 4036
imp 5456 89
all 5457
imp 5458 89
= 1 4036
imp 1055 5460
imp 4149 5461
all 5462
imp 5463 89
imp 5459 5464
imp 5465 89
* 4036 1
= 5467 127
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
= 208 2523
* 5149 629
= 184 5474
imp 5475 89
all 5476
imp 5477 89
* 5222 800
= 59 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 291
all 5484
imp 5485 311
imp 5485 89
imp 5487 325
imp 5488 89
imp 5486 5489
imp 5490 89
imp 280 5491
imp 5478 5492
all 5493
all 5494
* 4272 479
s 5496
* 5497 5
s 5498
= 2910 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 2908
= 17 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
imp 5512 89
imp 5495 5513
imp 5514 89
imp 5515 89
imp 261 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5473 5524
imp 2969 5525
imp 5472 5526
imp 5466 5527
all 5528
all 5529
spec 3061 800 3458
spec 5530 629 5531
spec 5455 17 5532
spec 5360 1 5533
mp 5287 5534 3458
mp 5276 5535 3458
mp 4189 5536 3458
refl 800
law 5538
subst 5281 800 208 3458 5539
mp 5271 5537 5540
mp 5041 5270 5541
refl 479
law 5543
subst 4991 479 3768 5542 5544
* 3733 1
* 5 368
= 5546 5547
spec 86 1 3458
spec 85 17 5549
spec 5548 142 5550
subst 4990 3768 479 5545 5551
mp 4984 4988 5552
mp 4949 4983 5553
* 5 17
+ 5555 1
= 5556 142
imp 5557 89
all 5558
imp 5559 89
= 4941 5555
imp 5561 89
all 5562
imp 5563 89
= 4957 2270
imp 5565 89
all 5566
imp 5567 89
+ 2270 1
= 5569 5
imp 5570 89
all 5571
imp 5572 89
imp 5573 4961
imp 5568 5574
* 127 2900
+ 5576 1
= 5577 17
imp 5578 89
all 5579
imp 5580 89
= 5577 5
imp 5582 89
all 5583
imp 5584 89
imp 123 5585
imp 5581 5586
all 5587
spec 140 4980 3458
spec 5588 64 5589
spec 5575 127 5590
+ 2911 1
= 5592 17
imp 5593 89
all 5594
imp 5595 89
= 25 17
imp 5597 89
all 5598
imp 5599 89
+ 4951 1
= 5601 5
imp 5602 89
all 5603
imp 5604 89
= 4957 69
imp 5606 89
all 5607
imp 5608 89
imp 5605 5609
imp 5600 5610
= 1236 163
imp 5612 89
all 5613
imp 5614 89
imp 123 5615
imp 3775 5616
all 5617
spec 172 1 3458
spec 171 1 5619
spec 5618 2265 5620
spec 5611 5 5621
spec 107 1 3458
mp 107 5622 5623
= 184 4795
imp 5625 89
all 5626
imp 5627 89
imp 5628 4855
all 5629
all 5630
s 2364
* 5632 5
s 5633
= 672 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 142
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
imp 5647 89
imp 5631 5648
imp 5649 89
imp 5650 89
imp 261 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
= 5042 4164
imp 5660 89
all 5661
imp 5662 89
+ 4169 800
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 89
imp 4161 5672
imp 5673 89
imp 5674 89
imp 261 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 775 5016
imp 5684 89
all 5685
imp 5686 89
+ 5021 127
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 5012 5696
imp 5697 89
imp 5698 89
imp 261 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 5605
imp 5683 5708
imp 5328 5709
= 4053 5400
imp 5711 89
all 5712
imp 5713 89
+ 5405 629
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 89
imp 5397 5723
imp 5724 89
imp 5725 89
imp 261 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
= 672 4291
imp 5735 89
all 5736
imp 5737 89
+ 4296 142
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 5746 89
imp 4288 5747
imp 5748 89
imp 5749 89
imp 261 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5141 4136
imp 5758 5759
imp 5734 5760
all 5761
= 184 5071
imp 5763 89
all 5764
imp 5765 89
= 59 5149
imp 5767 89
all 5768
imp 5769 89
imp 5770 291
all 5771
imp 5772 311
imp 5772 89
imp 5774 325
imp 5775 89
imp 5773 5776
imp 5777 89
imp 280 5778
imp 5766 5779
all 5780
all 5781
s 4145
* 5783 5
s 5784
= 3377 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 479
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
imp 5798 89
imp 5782 5799
imp 5800 89
imp 5801 89
imp 261 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5218 3444
imp 5425 5811
imp 5810 5812
all 5813
all 5814
= 184 5149
imp 5816 89
all 5817
imp 5818 89
= 59 5222
imp 5820 89
all 5821
imp 5822 89
imp 5823 291
all 5824
imp 5825 311
imp 5825 89
imp 5827 325
imp 5828 89
imp 5826 5829
imp 5830 89
imp 280 5831
imp 5819 5832
all 5833
all 5834
s 4272
* 5836 5
s 5837
= 3377 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 479
= 17 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
imp 5851 89
imp 5835 5852
imp 5853 89
imp 5854 89
imp 261 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
* 5149 800
= 184 5864
imp 5865 89
all 5866
imp 5867 89
* 5222 833
= 59 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 291
all 5874
imp 5875 311
imp 5875 89
imp 5877 325
imp 5878 89
imp 5876 5879
imp 5880 89
imp 280 5881
imp 5868 5882
all 5883
all 5884
* 4272 281
s 5886
* 5887 5
s 5888
= 775 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 127
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 89
imp 5885 5903
imp 5904 89
imp 5905 89
imp 261 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 3444
imp 3127 5915
imp 5863 5916
all 5917
all 5918
all 5919
spec 5920 281 3458
spec 5815 17 5921
spec 5762 142 5922
spec 5710 5 5923
mp 4189 5924 3458
mp 4081 5925 3458
mp 5659 5926 3458
mp 5596 5624 5927
mp 5564 5591 5928
= 64 127
= 5555 1
imp 5931 5573
spec 125 64 3458
spec 5932 127 5933
* 4145 4795
= 184 5935
imp 5936 89
all 5937
imp 5938 89
* 4272 4842
= 59 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 291
all 5945
imp 5946 311
imp 5946 89
imp 5948 325
imp 5949 89
imp 5947 5950
imp 5951 89
imp 280 5952
imp 5939 5953
all 5954
all 5955
* 2523 2364
s 5957
* 5958 5
s 5959
= 3954 5960
imp 5961 89
all 5962
imp 5963 89
* 1 5960
+ 5965 281
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5964 5971
imp 5972 89
imp 5973 89
imp 5956 5974
imp 5975 89
imp 5976 89
imp 261 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
= 2910 5960
imp 5986 89
all 5987
imp 5988 89
+ 5965 2908
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 5997 89
imp 5956 5998
imp 5999 89
imp 6000 89
imp 261 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
= 184 5940
imp 6010 89
all 6011
imp 6012 89
* 5071 4996
= 59 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 291
all 6019
imp 6020 311
imp 6020 89
imp 6022 325
imp 6023 89
imp 6021 6024
imp 6025 89
imp 280 6026
imp 6013 6027
all 6028
all 6029
* 142 479
s 6031
+ 6032 1
* 4036 2524
s 6034
* 6035 5
s 6036
= 6033 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 6031
= 17 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 89
imp 6030 6051
imp 6052 89
imp 6053 89
imp 261 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
= 775 6037
imp 6063 89
all 6064
imp 6065 89
+ 6042 127
= 17 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 89
imp 6030 6075
imp 6076 89
imp 6077 89
imp 261 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 5931
imp 6062 6087
= 184 6014
imp 6089 89
all 6090
imp 6091 89
* 5149 5072
= 59 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 291
all 6098
imp 6099 311
imp 6099 89
imp 6101 325
imp 6102 89
imp 6100 6103
imp 6104 89
imp 280 6105
imp 6092 6106
all 6107
all 6108
s 5935
* 6110 5
s 6111
= 672 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 142
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 89
imp 6109 6126
imp 6127 89
imp 6128 89
imp 261 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
= 775 6112
imp 6138 89
all 6139
imp 6140 89
+ 6117 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
imp 6109 6150
imp 6151 89
imp 6152 89
imp 261 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 119
imp 6137 6162
all 6163
* 5222 5150
= 59 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 291
all 6170
imp 6171 311
imp 6171 89
imp 6173 325
imp 6174 89
imp 6172 6175
imp 6176 89
imp 280 6177
imp 1965 6178
all 6179
all 6180
imp 6181 2040
imp 6182 89
imp 6183 89
imp 261 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6181 1997
imp 6193 89
imp 6194 89
imp 261 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 119
imp 6192 6204
all 6205
all 6206
* 800 3412
spec 2056 6208 3458
spec 6207 6208 6209
spec 6164 64 6210
spec 6088 127 6211
= 5299 2975
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
= 3377 5016
imp 6218 89
all 6219
imp 6220 89
+ 5021 479
= 17 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
imp 6229 89
imp 5012 6230
imp 6231 89
imp 6232 89
imp 261 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
= 5013 6037
imp 6242 89
all 6243
imp 6244 89
+ 6042 2911
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 6030 6254
imp 6255 89
imp 6256 89
imp 261 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 5329 6265
imp 6241 6266
imp 6217 6267
imp 5298 6268
= 5372 2364
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
= 672 5092
imp 6275 89
all 6276
imp 6277 89
+ 5097 142
= 17 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 6286 89
imp 5088 6287
imp 6288 89
imp 6289 89
imp 261 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
= 2910 6112
imp 6299 89
all 6300
imp 6301 89
+ 6117 2908
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
imp 6310 89
imp 6109 6311
imp 6312 89
imp 6313 89
imp 261 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 5426 6322
imp 6298 6323
imp 6274 6324
imp 5371 6325
all 6326
spec 5530 3412 5531
spec 6327 5 6328
spec 6269 1 6329
mp 5287 6330 3458
mp 4939 6331 3458
mp 5659 6332 3458
mp 5271 6333 5540
mp 6009 6212 6334
= 4053 4385
imp 6336 89
all 6337
imp 6338 89
+ 4390 629
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 4383 6348
imp 6349 89
imp 6350 89
imp 261 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
* 2970 281
* 2975 629
= 6361 1
* 629 800
* 281 6363
* 833 2970
= 1 6365
= 6365 1
* 281 629
* 800 6368
* 833 6363
= 6370 1
* 281 2970
* 629 2975
* 629 1
= 6373 6374
* 1 833
= 4934 6376
spec 66 800 3458
spec 6377 629 6378
refl 6372
law 6380
subst 6375 2970 6363 6379 6381
* 281 800
* 6383 629
* 629 833
* 6385 1
* 629 4934
= 6386 6387
* 800 5
* 6389 1
* 800 59
= 6390 6391
all 6392
spec 86 281 3458
spec 6393 800 6394
spec 6388 629 6395
* 2708 629
* 2358 800
* 1 800
= 6398 6399
spec 6377 281 6378
refl 6397
law 6402
subst 6400 2708 6383 6401 6403
= 1 6398
* 2358 1
* 833 6374
= 6406 6407
* 2363 5
* 6409 1
* 2363 59
= 6410 6411
all 6412
spec 86 800 3458
spec 6413 281 6414
spec 6408 629 6415
subst 6405 6397 6369 6416 6403
subst 6371 6397 6384 6404 6417
subst 6371 6384 6372 6396 6418
subst 6371 6372 6364 6382 6419
= 6365 4934
= 4881 6399
spec 66 629 3458
spec 6422 281 6423
refl 6208
law 6425
subst 6421 3412 6368 6424 6426
subst 6367 6369 6364 6420 6427
subst 6366 6208 6364 6428 6426
* 6363 281
* 800 833
* 6431 629
= 6432 1
* 629 6383
* 800 6385
= 6435 1
* 6368 800
* 6363 1
* 629 4881
= 6438 6439
spec 6393 629 6394
spec 6440 800 6441
* 3412 800
* 2970 833
= 6444 6376
refl 6443
law 6446
subst 6445 3412 6368 6424 6447
= 1 6444
* 2970 1
* 800 6374
= 6450 6451
* 833 5
* 6453 1
* 833 59
= 6454 6455
all 6456
spec 86 629 3458
spec 6457 281 6458
spec 6452 800 6459
subst 6449 6443 6434 6460 6447
subst 6436 6443 6437 6448 6461
subst 6436 6437 6364 6442 6462
* 629 2708
* 800 2358
= 6465 4881
refl 6464
law 6467
subst 6466 2708 6383 6401 6468
* 6431 1
* 800 4934
= 6470 6471
spec 6457 800 6458
spec 6472 281 6473
subst 6433 6464 6434 6469 6474
subst 6433 6434 6364 6463 6475
* 1 629
= 6361 6477
refl 6360
law 6479
subst 6478 2970 6363 6379 6480
subst 6362 6430 6364 6476 6481
subst 6362 6364 6208 6429 6482
subst 6359 6360 6208 6483 3458
mp 5985 6335 6484
mp 5930 5934 6485
mp 5560 5929 6486
mp 4945 5554 6487
mp 4933 3458 6488
intro 6489
* 833 17
+ 6491 1
= 6492 142
imp 6493 89
all 6494
imp 6495 89
= 4941 6491
imp 6497 89
all 6498
imp 6499 89
* 2363 127
= 4957 6501
imp 6502 89
all 6503
imp 6504 89
+ 6501 1
= 6506 5
imp 6507 89
all 6508
imp 6509 89
imp 6510 4961
imp 6505 6511
spec 5588 6389 5589
spec 6512 127 6513
= 8 833
imp 6515 89
all 6516
imp 6517 89
= 25 2363
imp 6519 89
all 6520
imp 6521 89
= 4957 6409
imp 6523 89
all 6524
imp 6525 89
imp 5605 6526
imp 6522 6527
= 128 2523
imp 6529 89
all 6530
imp 6531 89
* 2523 5
= 1236 6533
imp 6534 89
all 6535
imp 6536 89
imp 123 6537
imp 6532 6538
all 6539
spec 171 800 5619
spec 6540 2265 6541
spec 6528 5 6542
= 7 833
imp 6544 89
all 6545
imp 6546 89
= 25 183
imp 6548 89
all 6549
imp 6550 89
imp 201 123
imp 6551 6552
spec 140 1 3458
spec 139 208 6554
spec 6553 800 6555
spec 117 1 3458
mp 117 6556 6557
= 6 1
imp 6559 201
spec 125 208 3458
spec 6560 800 6561
mp 5271 6562 5540
mp 6547 6558 6563
mp 6518 6543 6564
mp 5596 6565 5927
mp 6500 6514 6566
= 6389 127
= 6491 1
imp 6569 6510
spec 125 6389 3458
spec 6570 127 6571
* 2523 142
s 6573
+ 6574 1
= 6575 5960
imp 6576 89
all 6577
imp 6578 89
+ 5965 6573
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 89
imp 5956 6588
imp 6589 89
imp 6590 89
imp 261 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
* 4036 479
s 6600
+ 6601 1
= 6602 6037
imp 6603 89
all 6604
imp 6605 89
+ 6042 6600
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 89
imp 6030 6615
imp 6616 89
imp 6617 89
imp 261 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6086 6569
imp 6626 6627
spec 6164 6389 6210
spec 6628 127 6629
imp 5939 4855
all 6631
all 6632
imp 6633 6588
imp 6634 89
imp 6635 89
imp 261 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6013 5009
all 6645
all 6646
imp 6647 6075
imp 6648 89
imp 6649 89
imp 261 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 6086
imp 793 5085
all 6660
all 6661
imp 6662 884
imp 6663 89
imp 6664 89
imp 261 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 793 6106
all 6674
all 6675
imp 6676 884
imp 6677 89
imp 6678 89
imp 261 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6673 6687
all 6688
= 5299 5
imp 6690 89
all 6691
imp 6692 89
imp 793 5492
all 6694
all 6695
imp 6696 884
imp 6697 89
imp 6698 89
imp 261 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 895 6707
all 6708
all 6709
imp 6693 6710
spec 3081 800 3458
spec 6711 3412 6712
mp 4938 6713 3458
spec 6689 6208 6714
spec 6659 6389 6715
* 479 4842
= 184 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 5009
all 6722
all 6723
* 127 2524
s 6725
* 6726 5
s 6727
= 5013 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 2911
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
imp 6741 89
imp 6724 6742
imp 6743 89
imp 6744 89
imp 261 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
* 479 4996
= 184 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 5085
all 6759
all 6760
* 127 4795
s 6762
* 6763 5
s 6764
= 2910 6765
imp 6766 89
all 6767
imp 6768 89
* 1 6765
+ 6770 2908
= 17 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6769 6776
imp 6777 89
imp 6778 89
imp 6761 6779
imp 6780 89
imp 6781 89
imp 261 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
all 6790
imp 5707 6791
spec 2942 3412 3458
spec 6792 5 6793
mp 5659 6794 3458
spec 6753 800 6795
mp 6644 6716 6796
mp 6599 6630 6797
mp 5985 6798 6484
mp 6568 6572 6799
mp 6496 6567 6800
mp 4945 5554 6801
mp 4933 3458 6802
intro 6803
mp 4939 6490 6804
intro 6805
dne 6806
mp 4933 3458 6807
intro 6808
gen 6809
mp 4889 4928 6810
intro 6811
dne 6812
mp 4880 3458 6813
intro 6814
* 800 2265
+ 6816 1
= 6817 127
imp 6818 89
all 6819
imp 6820 89
= 4876 6816
imp 6822 89
all 6823
imp 6824 89
* 833 2911
= 4929 6826
imp 6827 89
all 6828
imp 6829 89
+ 6826 1
= 6831 5
imp 6832 89
all 6833
imp 6834 89
= 4929 5
imp 6836 89
all 6837
imp 6838 89
imp 6835 6839
imp 6830 6840
= 4950 17
imp 6842 89
all 6843
imp 6844 89
imp 123 4965
imp 6845 6846
all 6847
* 629 3733
spec 140 1405 3458
spec 6848 6849 6850
spec 6841 17 6851
= 1405 6849
= 4873 1
imp 6854 6839
spec 125 1405 3458
spec 6855 6849 6856
= 3492 6816
* 629 5
= 1 479
* 2363 142
s 6861
+ 6862 1
= 6863 5634
imp 6864 89
all 6865
imp 6866 89
+ 5639 6861
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 6875 89
imp 5631 6876
imp 6877 89
imp 6878 89
imp 261 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
= 4053 5634
imp 6888 89
all 6889
imp 6890 89
+ 5639 629
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
imp 6899 89
imp 5631 6900
imp 6901 89
imp 6902 89
imp 261 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 5707 3863
imp 5066 6912
imp 5141 119
imp 6298 6914
all 6915
imp 1965 5163
all 6917
all 6918
imp 6919 2040
imp 6920 89
imp 6921 89
imp 261 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6919 1997
imp 6931 89
imp 6932 89
imp 261 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 119
imp 6930 6942
all 6943
all 6944
spec 2056 3412 3458
spec 6945 3412 6946
spec 6916 142 6947
spec 6913 6859 6948
mp 6911 6949 3458
imp 5628 4049
all 6951
all 6952
imp 6953 6876
imp 6954 89
imp 6955 89
imp 261 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 4995 4158
all 6965
all 6966
imp 6967 5696
imp 6968 89
imp 6969 89
imp 261 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 5707
imp 793 4285
all 6980
all 6981
imp 6982 884
imp 6983 89
imp 6984 89
imp 261 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 6673
all 6994
= 4934 5
imp 6996 89
all 6997
imp 6998 89
= 59 5864
imp 7000 89
all 7001
imp 7002 89
imp 7003 291
all 7004
imp 7005 311
imp 7005 89
imp 7007 325
imp 7008 89
imp 7006 7009
imp 7010 89
imp 280 7011
imp 793 7012
all 7013
all 7014
imp 7015 884
imp 7016 89
imp 7017 89
imp 261 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 895 7026
all 7027
all 7028
imp 6999 7029
spec 3081 629 3458
spec 7030 281 7031
mp 4885 7032 3458
spec 6995 3412 7033
spec 6979 6859 7034
* 479 4036
= 184 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 4158
all 7041
all 7042
* 127 2363
s 7044
* 7045 5
s 7046
= 5013 7047
imp 7048 89
all 7049
imp 7050 89
* 1 7047
+ 7052 2911
= 17 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7051 7058
imp 7059 89
imp 7060 89
imp 7043 7061
imp 7062 89
imp 7063 89
imp 261 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
= 672 4056
imp 7073 89
all 7074
imp 7075 89
+ 4061 142
= 17 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7076 7082
imp 7083 89
imp 7084 89
imp 4052 7085
imp 7086 89
imp 7087 89
imp 261 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
= 775 4164
imp 7097 89
all 7098
imp 7099 89
+ 4169 127
= 17 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7100 7106
imp 7107 89
imp 7108 89
imp 4161 7109
imp 7110 89
imp 7111 89
imp 261 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
* 479 4145
= 184 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 4285
all 7126
all 7127
* 127 2523
s 7129
* 7130 5
s 7131
= 2910 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 2908
= 17 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
imp 7145 89
imp 7128 7146
imp 7147 89
imp 7148 89
imp 261 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
all 7157
imp 7120 7158
spec 2942 281 3458
spec 7159 5 7160
mp 7096 7161 3458
spec 7072 629 7162
mp 6964 7035 7163
mp 6887 6950 7164
refl 142
law 7166
subst 6860 142 6859 7165 7167
* 800 17
* 7169 142
= 7170 1
* 127 629
* 5 7172
= 1 6816
= 6816 1
* 629 127
* 5 7176
* 800 142
* 17 7178
= 7179 70
spec 6422 127 6423
refl 7177
law 7182
subst 7180 7176 7172 7181 7183
* 5 629
* 7185 127
* 17 800
* 7187 1
* 17 4881
= 7188 7189
* 163 1
* 127 59
= 7191 7192
all 7193
spec 86 5 3458
spec 7194 629 7195
spec 7190 127 7196
* 6859 127
= 7170 3492
spec 6422 5 6423
refl 7198
law 7201
subst 7199 6859 7185 7200 7202
= 1 7170
* 7169 1
* 800 70
= 7205 7206
spec 6457 5 6458
spec 7207 127 7208
subst 7204 7198 6849 7209 7202
subst 7175 7198 7186 7203 7210
subst 7175 7186 7177 7197 7211
subst 7175 7177 7173 7184 7212
refl 6849
law 7214
subst 7174 6849 7173 7213 7215
* 7187 142
= 7217 1
subst 7218 7177 7173 7184 7197
subst 7171 7186 7173 7219 7203
subst 7171 7173 6849 7216 7220
subst 6858 6859 142 7168 7221
mp 6853 6857 7222
mp 6825 6852 7223
+ 6389 1
= 7225 127
imp 7226 89
all 7227
imp 7228 89
= 6817 6389
imp 7230 89
all 7231
imp 7232 89
= 6831 6491
imp 7234 89
all 7235
imp 7236 89
= 6492 5
imp 7238 89
all 7239
imp 7240 89
imp 7241 6835
imp 7237 7242
* 2363 4951
+ 7244 1
= 7245 17
imp 7246 89
all 7247
imp 7248 89
= 7245 5
imp 7250 89
all 7251
imp 7252 89
imp 123 7253
imp 7249 7254
all 7255
spec 140 6849 3458
spec 7256 6374 7257
spec 7243 17 7258
+ 800 1
= 7260 800
imp 7261 89
all 7262
imp 7263 89
+ 833 1
= 7265 833
imp 7266 89
all 7267
imp 7268 89
= 5592 5
imp 7270 89
all 7271
imp 7272 89
= 6831 6453
imp 7274 89
all 7275
imp 7276 89
imp 7273 7277
imp 7269 7278
+ 2363 1
= 7280 2363
imp 7281 89
all 7282
imp 7283 89
* 2363 17
+ 7285 1
= 7286 6409
imp 7287 89
all 7288
imp 7289 89
imp 123 7290
imp 7284 7291
all 7292
+ 2523 1
= 7294 127
imp 7295 89
all 7296
imp 7297 89
* 2523 17
+ 7299 1
= 7300 163
imp 7301 89
all 7302
imp 7303 89
imp 123 7304
imp 7298 7305
all 7306
all 7307
spec 172 629 3458
spec 7308 629 7309
spec 7293 3733 7310
spec 7279 1 7311
spec 107 629 3458
mp 7264 7312 7313
= 775 5634
imp 7315 89
all 7316
imp 7317 89
+ 5639 127
= 17 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 89
imp 5631 7327
imp 7328 89
imp 7329 89
imp 261 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 7273
imp 4081 7339
imp 4189 7340
= 672 4164
imp 7342 89
all 7343
imp 7344 89
+ 4169 142
= 17 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7345 7351
imp 7352 89
imp 7353 89
imp 4161 7354
imp 7355 89
imp 7356 89
imp 261 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 5707 3640
imp 7365 7366
imp 5328 7367
all 7368
= 3377 5400
imp 7370 89
all 7371
imp 7372 89
+ 5405 479
= 17 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7373 7379
imp 7380 89
imp 7381 89
imp 5397 7382
imp 7383 89
imp 7384 89
imp 261 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 5141 3444
imp 5758 7394
imp 7393 7395
all 7396
all 7397
* 5071 800
= 184 7399
imp 7400 89
all 7401
imp 7402 89
* 5149 833
= 59 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 291
all 7409
imp 7410 311
imp 7410 89
imp 7412 325
imp 7413 89
imp 7411 7414
imp 7415 89
imp 280 7416
imp 7403 7417
all 7418
all 7419
* 4145 281
s 7421
* 7422 5
s 7423
= 775 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 127
= 17 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
imp 7437 89
imp 7420 7438
imp 7439 89
imp 7440 89
imp 261 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 3444
imp 3127 7450
imp 5810 7451
all 7452
all 7453
all 7454
spec 7455 479 3458
spec 7398 5 7456
spec 7369 127 7457
spec 7341 1 7458
mp 7096 7459 3458
mp 3978 7460 3458
mp 4839 7461 3458
mp 3751 7314 7462
mp 7233 7259 7463
= 6374 17
= 6389 1
imp 7466 7241
spec 125 6374 3458
spec 7467 17 7468
= 184 6034
imp 7470 89
all 7471
imp 7472 89
= 59 5935
imp 7474 89
all 7475
imp 7476 89
imp 7477 291
all 7478
imp 7479 311
imp 7479 89
imp 7481 325
imp 7482 89
imp 7480 7483
imp 7484 89
imp 280 7485
imp 7473 7486
all 7487
all 7488
* 2363 2975
s 7490
* 7491 5
s 7492
= 3377 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 479
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7506 89
imp 7489 7507
imp 7508 89
imp 7509 89
imp 261 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
s 6501
+ 7519 1
= 7520 7493
imp 7521 89
all 7522
imp 7523 89
+ 7498 6501
= 17 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7524 7530
imp 7531 89
imp 7532 89
imp 7489 7533
imp 7534 89
imp 7535 89
imp 261 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
= 775 5960
imp 7545 89
all 7546
imp 7547 89
+ 5965 127
= 17 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7548 7554
imp 7555 89
imp 7556 89
imp 5956 7557
imp 7558 89
imp 7559 89
imp 261 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 7466
imp 6599 7569
= 672 6037
imp 7571 89
all 7572
imp 7573 89
+ 6042 142
= 17 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7574 7580
imp 7581 89
imp 7582 89
imp 6030 7583
imp 7584 89
imp 7585 89
imp 261 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 6086 119
imp 7594 7595
all 7596
imp 1965 6106
all 7598
all 7599
imp 7600 2040
imp 7601 89
imp 7602 89
imp 261 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7600 1997
imp 7612 89
imp 7613 89
imp 261 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 119
imp 7611 7623
all 7624
all 7625
* 629 2992
spec 2056 7627 3458
spec 7626 7627 7628
spec 7597 6374 7629
spec 7570 17 7630
imp 7473 4808
all 7632
all 7633
imp 7634 7533
imp 7635 89
imp 7636 89
imp 261 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 6633 7557
imp 7646 89
imp 7647 89
imp 261 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 7568
imp 793 5009
all 7658
all 7659
imp 7660 884
imp 7661 89
imp 7662 89
imp 261 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 793 6027
all 7672
all 7673
imp 7674 884
imp 7675 89
imp 7676 89
imp 261 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7671 7685
all 7686
= 4881 3412
imp 7688 89
all 7689
imp 7690 89
spec 7030 2992 7031
= 4934 6389
imp 7693 89
all 7694
imp 7695 89
imp 5275 7696
= 5299 17
imp 7698 89
all 7699
imp 7700 89
= 5299 69
imp 7702 89
all 7703
imp 7704 89
imp 7701 7705
all 7706
spec 379 629 3458
spec 7707 281 7708
spec 7697 479 7709
mp 4885 7710 3458
mp 7691 7692 7711
spec 7687 7627 7712
spec 7657 6374 7713
* 479 4795
= 184 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 4855
all 7720
all 7721
* 127 2364
s 7723
* 7724 5
s 7725
= 2910 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 2908
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
imp 7739 89
imp 7722 7740
imp 7741 89
imp 7742 89
imp 261 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
= 2910 6728
imp 7752 89
all 7753
imp 7754 89
+ 6733 2908
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 6724 7764
imp 7765 89
imp 7766 89
imp 261 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
all 7775
imp 7338 7776
spec 2942 2992 3458
spec 7777 1 7778
mp 4839 7779 3458
spec 7751 629 7780
mp 7645 7714 7781
mp 7544 7631 7782
* 3412 479
= 6360 1
* 479 6368
= 1 6208
= 6208 1
* 479 281
* 629 7789
= 6369 1
* 479 3412
= 6372 1619
refl 7792
law 7794
subst 7793 3412 6368 6424 7795
* 2900 281
* 6383 1
* 281 4881
= 7798 7799
* 6859 1
* 629 59
= 7801 7802
all 7803
spec 86 479 3458
spec 7804 629 7805
spec 7800 281 7806
* 2381 281
= 6397 6477
spec 6422 479 6423
refl 7808
law 7811
subst 7809 2381 2900 7810 7812
= 1 6397
* 2708 1
* 800 1619
= 7815 7816
spec 6457 479 6458
spec 7817 281 7818
subst 7814 7808 7790 7819 7812
subst 7791 7808 7797 7813 7820
subst 7791 7797 7792 7807 7821
subst 7791 7792 7786 7796 7822
= 6208 4881
= 6374 6477
spec 66 281 3458
spec 7825 479 7826
refl 7627
law 7828
subst 7824 2992 7789 7827 7829
subst 7788 7790 7786 7823 7830
subst 7787 7627 7786 7831 7829
* 6368 479
= 6430 1
* 281 2900
= 6434 1
* 7789 629
* 6368 1
* 281 6374
= 7838 7839
spec 7804 281 7805
spec 7840 629 7841
* 2992 629
= 6443 6399
refl 7843
law 7845
subst 7844 2992 7789 7827 7846
= 1 6443
* 3412 1
* 629 1619
= 7849 7850
spec 6393 479 6394
spec 7851 629 7852
subst 7848 7843 7835 7853 7846
subst 7836 7843 7837 7847 7854
subst 7836 7837 7786 7842 7855
* 281 2381
= 6464 6374
refl 7857
law 7859
subst 7858 2381 2900 7810 7860
spec 6440 479 6441
subst 7834 7857 7835 7861 7862
subst 7834 7835 7786 7856 7863
* 1 281
= 6360 7865
refl 7784
law 7867
subst 7866 3412 6368 6424 7868
subst 7785 7833 7786 7864 7869
subst 7785 7786 7627 7832 7870
subst 4410 7784 7627 7871 3458
mp 7518 7783 7872
mp 7465 7469 7873
mp 7229 7464 7874
mp 6821 7224 7875
mp 4880 3458 7876
intro 7877
mp 4886 6815 7878
intro 7879
dne 7880
mp 4880 3458 7881
intro 7882
gen 7883
mp 4841 4875 7884
intro 7885
dne 7886
mp 4790 3458 7887
intro 7888
gen 7889
mp 4766 4785 7890
intro 7891
dne 7892
intro 7893
intro 7894
intro 7895
gen 7896
gen 7897
gen 7898
gen 7899
subst 3451 59 17 3458 7900
intro 7901
imp 1235 3451
spec 7903 1 3458
= 7 163
imp 7905 89
all 7906
imp 7907 89
imp 207 7908
imp 2356 7909
spec 1917 5 3458
spec 7910 1 7911
mp 1195 7912 3458
mp 207 7913 3458
subst 201 59 17 3458 7914
mp 534 7904 7915
mp 3451 7902 7916
intro 7917
= 64 17
spec 287 5 3458
= 1 69
= 70 3768
spec 66 5 3458
spec 7922 1 7923
refl 59
law 7925
subst 7921 59 64 7924 7926
subst 5931 59 17 3458 7927
mp 7919 7920 7928
intro 7929
mp 289 3486 7930
mp 2237 7931 3458
mp 207 7918 7932
mp 4764 3458 7933
intro 7934
gen 7935
mp 397 3458 7936
intro 7937
dne 7938
intro 7939
mp 398 3458 3458
intro 7941
intro 7942
mp 1762 3458 7943
intro 7944
dne 7945
mp 398 7940 7946
intro 7947
mp 1062 3458 3458
intro 7949
intro 7950
mp 1762 3458 7951
intro 7952
dne 7953
mp 1062 7948 7954
intro 7955
mp 1763 7956 3458
mp 4733 3458 7957
intro 7958
gen 7959
mp 1765 4653 7960
intro 7961
dne 7962
mp 3451 3458 7963
intro 7964
= 69 1
= 463 1
= 4786 5
imp 7968 89
all 7969
imp 7970 89
imp 7967 7971
spec 125 69 3458
spec 7972 1 7973
imp 3538 1421
imp 3404 7975
imp 3848 119
imp 4568 7977
all 7978
imp 1965 4049
all 7980
all 7981
imp 7982 2040
imp 7983 89
imp 7984 89
imp 261 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7982 1997
imp 7994 89
imp 7995 89
imp 261 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 119
imp 7993 8005
all 8006
all 8007
spec 2056 127 3458
spec 8008 127 8009
spec 7979 5 8010
spec 7976 1 8011
mp 3127 8012 3458
= 672 4385
imp 8014 89
all 8015
imp 8016 89
+ 4390 142
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 4383 8026
imp 8027 89
imp 8028 89
imp 261 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
subst 8037 3661 127 4451 3458
mp 3599 8013 8038
= 3768 17
= 3377 3242
imp 8041 89
all 8042
imp 8043 89
+ 3247 479
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 8052 89
imp 3241 8053
imp 8054 89
imp 8055 89
imp 261 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
spec 3268 17 3458
mp 8064 8065 3458
subst 1263 17 51 8066 3562
spec 56 5 3458
subst 8040 51 17 8067 8068
subst 7967 5 1 8039 8069
mp 7966 7974 8070
intro 8071
intro 8072
intro 8073
gen 8074
gen 8075
gen 8076
gen 8077
subst 3451 51 1 4428 8078
mp 3451 3458 8079
intro 8080
mp 1055 7965 8081
intro 8082
dne 8083
mp 3451 3458 8084
intro 8085
subst 1056 1 0 3458 4427
imp 3094 334
imp 8088 89
imp 8089 89
imp 261 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 3105 3477
imp 8098 8099
= 672 248
imp 8101 89
all 8102
imp 8103 89
+ 253 142
= 17 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8104 8110
imp 8111 89
imp 8112 89
imp 3094 8113
imp 8114 89
imp 8115 89
imp 261 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 3105 119
imp 8124 8125
all 8126
imp 1965 3091
all 8128
all 8129
imp 8130 2040
imp 8131 89
imp 8132 89
imp 261 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8130 1997
imp 8142 89
imp 8143 89
imp 261 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 119
imp 8141 8153
all 8154
all 8155
spec 2056 0 3458
spec 8156 0 8157
spec 8127 0 8158
spec 8100 1 8159
spec 345 0 3458
mp 8098 8160 8161
* 0 127
spec 49 127 3458
subst 8037 8163 0 8164 3458
mp 3105 8162 8165
= 3768 0
= 3377 248
imp 8168 89
all 8169
imp 8170 89
+ 253 479
= 17 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
imp 8179 89
imp 3094 8180
imp 8181 89
imp 8182 89
imp 261 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
spec 3106 17 3458
mp 8191 8192 3458
subst 1263 17 0 8193 3562
spec 49 5 3458
subst 8167 0 17 8194 8195
subst 7967 0 1 8166 8196
mp 7966 7974 8197
intro 8198
intro 8199
intro 8200
gen 8201
gen 8202
gen 8203
gen 8204
subst 3451 0 1 8087 8205
mp 3451 3458 8206
intro 8207
mp 207 8086 8208
intro 8209
dne 8210
intro 8211
imp 136 201
imp 850 8213
spec 4640 5 4641
spec 8214 17 8215
mp 494 8216 3458
= 775 6
imp 8218 89
all 8219
imp 8220 89
imp 8221 136
spec 382 5 3458
spec 8222 17 8223
mp 696 8224 3458
mp 490 8217 8225
mp 534 7904 8226
intro 8227
gen 8228
mp 4600 8212 8229
intro 8230
gen 8231
intro 8232
gen 8233
mp 4619 4651 8234
mp 4601 4616 8235
mp 3452 4598 8236
intro 8237
imp 3138 394
imp 2853 219
all 8240
spec 3365 5 3458
spec 8241 5 8242
spec 8239 1 8243
mp 2839 8244 3458
intro 8245
gen 8246
gen 8247
mp 3369 8238 8248
intro 8249
imp 123 123
imp 5600 8251
spec 139 1 6554
spec 8252 5 8253
= 1 1
spec 125 1 3458
spec 124 1 8256
mp 8255 8257 4427
mp 107 8254 8258
+ 0 17
+ 8260 1
= 8261 17
imp 8262 89
all 8263
imp 8264 89
= 8 8260
imp 8266 89
all 8267
imp 8268 89
+ 0 127
= 25 8270
imp 8271 89
all 8272
imp 8273 89
+ 8270 1
= 8275 5
imp 8276 89
all 8277
imp 8278 89
imp 8279 123
imp 8274 8280
+ 0 5
spec 139 8282 6554
spec 8281 5 8283
imp 8269 89
imp 112 8285
+ 0 281
= 184 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 880
all 8292
all 8293
+ 0 142
s 8295
* 8296 5
s 8297
= 775 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 127
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
imp 8311 89
imp 8294 8312
imp 8313 89
imp 8314 89
imp 261 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
+ 0 629
= 184 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 1978
all 8329
all 8330
+ 0 479
s 8332
* 8333 5
s 8334
= 775 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 127
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
imp 8348 89
imp 8331 8349
imp 8350 89
imp 8351 89
imp 261 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
= 8 8270
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 112 8365
imp 8366 89
imp 8360 8367
imp 8291 2580
all 8369
all 8370
imp 8371 8312
imp 8372 89
imp 8373 89
imp 261 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8286 89
imp 8382 8383
all 8384
imp 265 880
all 8386
all 8387
imp 8388 334
imp 8389 89
imp 8390 89
imp 261 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 265 1978
all 8400
all 8401
imp 8402 1947
imp 8403 89
imp 8404 89
imp 261 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8291 3818
all 8414
all 8415
imp 8416 8312
imp 8417 89
imp 8418 89
imp 261 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 3323
all 8428
all 8429
imp 8413 8430
imp 793 2580
all 8432
all 8433
imp 8434 884
imp 8435 89
imp 8436 89
imp 261 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 2858 4049
all 8446
all 8447
imp 8448 3305
imp 8449 89
imp 8450 89
imp 261 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 3323
all 8460
all 8461
imp 8445 8462
all 8463
spec 3329 17 3458
spec 8464 0 8465
spec 8431 0 8466
spec 345 17 3458
mp 8399 8467 8468
spec 8385 5 8469
spec 8368 1 8470
imp 622 1978
all 8472
all 8473
imp 8474 8026
imp 8475 89
imp 8476 89
imp 261 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
= 1 8260
spec 3 5 3458
refl 8282
law 8488
subst 8486 8282 5 8487 8489
subst 8485 5 8282 8490 3458
mp 8323 8471 8491
mp 8269 3458 3458
intro 8493
intro 8494
mp 8286 8492 8495
intro 8496
dne 8497
mp 8269 8284 8498
= 8282 5
= 8260 1
imp 8501 8279
spec 125 8282 3458
spec 8502 5 8503
mp 8500 8504 8487
mp 8265 8499 8505
mp 219 8259 8506
intro 8507
gen 8508
gen 8509
gen 8510
mp 3366 8250 8511
intro 8512
spec 3288 1 3458
mp 3284 3458 3458
intro 8515
intro 8516
mp 3287 8514 8517
intro 8518
dne 8519
spec 229 1 3458
spec 228 51 8521
imp 3138 3357
spec 8523 1 3458
mp 2839 8524 3458
mp 3357 8522 8525
imp 3138 359
imp 604 8527
spec 3352 5 3458
spec 8528 1 8529
mp 355 8530 3458
mp 2839 8531 3458
mp 359 8526 8532
intro 8533
gen 8534
mp 3283 8520 8535
mp 1055 8536 3458
spec 92 1 3458
subst 1046 1 1049 8537 8538
mp 1208 3458 8539
intro 8540
* 1 1049
= 8542 1049
spec 1206 1049 3458
* 51 1049
= 8545 1
refl 1049
law 8547
subst 1209 1049 4441 4489 8548
* 51 4441
= 8550 1
+ 982 982
= 8552 1
+ 51 982
= 8554 246
spec 56 51 3458
refl 8554
law 8557
subst 8555 982 51 8556 8558
+ 1 982
= 8552 8560
refl 8552
law 8562
subst 8561 982 51 8556 8563
subst 8553 8554 4441 8559 8564
* 51 246
+ 982 55
= 8566 8567
* 51 8
+ 247 55
= 8569 8570
all 8571
spec 74 51 3458
spec 8572 51 8573
spec 8568 51 8574
subst 8551 8552 4441 8565 8575
= 8545 55
refl 8545
law 8578
subst 8577 1049 4441 4489 8579
subst 8546 8550 4441 8576 8580
subst 8546 4441 1049 8549 8581
subst 8543 51 1 4428 8582
mp 8543 8544 8583
intro 8584
mp 1208 3458 8585
intro 8586
mp 1055 8541 8587
intro 8588
dne 8589
intro 8590
intro 8591
gen 8592
mp 3362 8513 8593
intro 8594
imp 3184 1931
all 8596
all 8597
= 1050 3198
imp 8599 89
all 8600
imp 8601 89
+ 3203 51
= 17 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8602 8608
imp 8609 89
imp 8610 89
imp 8598 8611
imp 8612 89
imp 8613 89
imp 261 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 3184 880
all 8623
all 8624
imp 8625 8611
imp 8626 89
imp 8627 89
imp 261 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 8527
imp 2350 8637
imp 3184 1978
all 8639
all 8640
= 672 3198
imp 8642 89
all 8643
imp 8644 89
+ 3203 142
= 17 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8645 8651
imp 8652 89
imp 8653 89
imp 8641 8654
imp 8655 89
imp 8656 89
imp 261 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 3599 123
imp 8665 8666
imp 2947 8667
all 8668
imp 3184 2580
all 8670
all 8671
imp 8672 8654
imp 8673 89
imp 8674 89
imp 261 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 3342
imp 2350 8684
all 8685
all 8686
imp 2522 3818
all 8688
all 8689
imp 8690 2556
imp 8691 89
imp 8692 89
imp 261 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 1965 3818
all 8702
all 8703
imp 8704 1997
imp 8705 89
imp 8706 89
imp 261 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 123
imp 8701 8716
imp 147 8717
all 8718
all 8719
all 8720
spec 3348 5 3458
spec 8721 1049 8722
spec 8687 5 8723
spec 8669 51 8724
spec 8638 1 8725
mp 1072 8726 3458
imp 289 3150
all 8728
imp 3229 1931
all 8730
all 8731
= 246 3242
imp 8733 89
all 8734
imp 8735 89
+ 3247 0
= 17 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8736 8742
imp 8743 89
imp 8744 89
imp 8732 8745
imp 8746 89
imp 8747 89
imp 261 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 3229 880
all 8757
all 8758
imp 8759 3256
imp 8760 89
imp 8761 89
imp 261 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 608 3150
all 8771
= 941 3198
imp 8773 89
all 8774
imp 8775 89
+ 3203 413
= 17 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 89
imp 8625 8785
imp 8786 89
imp 8787 89
imp 261 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8772 8796
imp 8770 8797
imp 903 1978
all 8799
all 8800
imp 8801 954
imp 8802 89
imp 8803 89
imp 261 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 2518 8812
imp 2853 8813
all 8814
spec 969 5 3458
spec 8815 51 8816
spec 8798 0 8817
imp 102 290
imp 289 8819
all 8820
imp 8821 89
imp 1934 334
imp 8823 89
imp 8824 89
imp 261 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8388 1947
imp 8834 89
imp 8835 89
imp 261 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 608 8819
all 8845
imp 8846 89
imp 8847 8770
imp 8844 8848
imp 2518 89
imp 8801 923
imp 8851 89
imp 8852 89
imp 261 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8850 8861
imp 2853 8862
all 8863
spec 938 5 3458
spec 8864 0 8865
spec 8849 0 8866
spec 345 5 3458
mp 8833 8867 8868
= 51 5
= 51 1
imp 8871 89
imp 1054 8872
spec 204 51 3458
spec 8873 5 8874
mp 1072 8875 3458
subst 1189 5 51 3458 4577
mp 8870 8876 8877
intro 8878
= 70 0
imp 8880 89
all 8881
imp 8882 89
= 70 17
imp 8884 89
all 8885
imp 8886 89
spec 8820 5 3458
spec 92 5 3458
mp 8887 8888 8889
spec 102 5 3458
mp 8883 8890 8891
mp 1047 8879 8892
intro 8893
mp 8822 8869 8894
mp 8756 8818 8895
imp 8729 3157
imp 3157 8729
imp 8898 89
imp 8897 8899
spec 3170 5 3458
mp 8898 3458 3458
intro 8902
intro 8903
mp 8900 8901 8904
intro 8905
dne 8906
intro 3458
mp 3157 8907 8908
mp 8729 8896 8909
mp 8622 8727 8910
mp 2839 8911 3458
intro 8912
imp 8870 89
imp 8872 1054
imp 359 8915
spec 225 51 3458
spec 8916 5 8917
mp 355 8918 3458
refl 51
law 8920
subst 290 51 5 3458 8921
mp 1047 3458 8922
intro 8923
mp 8914 8919 8924
mp 1072 8913 8925
mp 359 3458 8926
intro 8927
imp 8871 359
spec 125 51 3458
spec 8929 1 8930
spec 3268 1 3458
subst 8037 5 51 3458 3458
mp 3267 8932 8933
subst 1056 1 51 8934 4427
mp 8871 8931 8935
mp 359 3458 8936
intro 8937
mp 1048 8928 8938
intro 8939
dne 8940
intro 8941
intro 8942
gen 8943
gen 8944
mp 3353 8595 8945
intro 8946
= 25 150
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 132 8952
+ 833 479
= 184 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 3818
all 8959
all 8960
+ 629 127
s 8962
* 8963 5
s 8964
= 672 8965
imp 8966 89
all 8967
imp 8968 89
* 1 8965
+ 8970 142
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8969 8976
imp 8977 89
imp 8978 89
imp 8961 8979
imp 8980 89
imp 8981 89
imp 261 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
+ 2363 281
= 184 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 4049
all 8996
all 8997
+ 800 142
s 8999
* 9000 5
s 9001
= 775 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 127
= 17 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
imp 9015 89
imp 8998 9016
imp 9017 89
imp 9018 89
imp 261 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
= 8 148
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 745 9032
imp 9033 89
imp 9027 9034
+ 2523 281
= 184 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 4158
all 9041
all 9042
+ 833 142
s 9044
* 9045 5
s 9046
= 775 9047
imp 9048 89
all 9049
imp 9050 89
* 1 9047
+ 9052 127
= 17 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
imp 9060 89
imp 9043 9061
imp 9062 89
imp 9063 89
imp 261 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
+ 479 1
= 9073 5
imp 9074 89
all 9075
imp 9076 89
+ 479 17
= 8 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9077 9083
imp 9084 89
imp 9072 9085
all 9086
imp 3373 3818
all 9088
all 9089
imp 9090 3393
imp 9091 89
imp 9092 89
imp 261 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 3805 4049
all 9102
all 9103
imp 9104 3837
imp 9105 89
imp 9106 89
imp 261 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
+ 4036 281
= 184 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 4285
all 9121
all 9122
+ 2363 142
s 9124
* 9125 5
s 9126
= 775 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 127
= 17 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
imp 9140 89
imp 9123 9141
imp 9142 89
imp 9143 89
imp 261 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 3323
all 9153
all 9154
imp 9115 9155
imp 793 4158
all 9157
all 9158
imp 9159 884
imp 9160 89
imp 9161 89
imp 261 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 2858 5394
all 9171
all 9172
imp 9173 3305
imp 9174 89
imp 9175 89
imp 261 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 3323
all 9185
all 9186
imp 9170 9187
all 9188
spec 3329 479 3458
spec 9189 142 9190
spec 9156 17 9191
mp 9101 9192 3458
spec 9087 1 9193
spec 9035 5 9194
imp 622 4049
all 9196
all 9197
= 3377 4385
imp 9199 89
all 9200
imp 9201 89
+ 4390 479
= 17 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
imp 9210 89
imp 9198 9211
imp 9212 89
imp 9213 89
imp 261 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
= 1 586
refl 143
law 9224
subst 9223 143 127 3458 9225
subst 9222 127 143 9226 3458
mp 8990 9195 9227
mp 132 3458 3458
intro 9229
intro 9230
mp 8953 9228 9231
intro 9232
dne 9233
mp 132 3458 9234
intro 9235
gen 9236
mp 146 3458 9237
intro 9238
dne 9239
intro 9240
intro 9241
intro 9242
gen 9243
gen 9244
gen 9245
gen 9246
gen 9247
mp 3349 8947 9248
intro 9249
+ 800 899
= 184 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 2580
all 9256
all 9257
+ 281 671
s 9259
* 9260 5
s 9261
= 775 9262
imp 9263 89
all 9264
imp 9265 89
* 1 9262
+ 9267 127
= 17 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9266 9273
imp 9274 89
imp 9275 89
imp 9258 9276
imp 9277 89
imp 9278 89
imp 261 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
+ 127 183
= 8 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 136 9293
imp 9294 89
imp 9287 9295
all 9296
imp 3325 9297
all 9298
+ 629 0
= 184 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 1978
all 9305
all 9306
+ 479 0
s 9308
* 9309 5
s 9310
= 775 9311
imp 9312 89
all 9313
imp 9314 89
* 1 9311
+ 9316 127
= 17 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9315 9322
imp 9323 89
imp 9324 89
imp 9307 9325
imp 9326 89
imp 9327 89
imp 261 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
= 8 3705
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 123 9341
imp 9342 89
imp 9336 9343
all 9344
ind 3325
imp 1421 136
spec 125 5 3458
spec 9347 1 9348
= 3377 2542
imp 9350 89
all 9351
imp 9352 89
+ 2547 479
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9353 9359
imp 9360 89
imp 9361 89
imp 2597 9362
imp 9363 89
imp 9364 89
imp 261 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 2597 3588
imp 9374 89
imp 9375 89
imp 261 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 1421
imp 9373 9385
imp 9090 4202
imp 9387 89
imp 9388 89
imp 261 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9090 3527
imp 9398 89
imp 9399 89
imp 261 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 119
imp 9397 9409
all 9410
spec 8008 17 8009
spec 9411 5 9412
spec 9386 1 9413
mp 2051 9414 3458
imp 622 2580
all 9416
all 9417
imp 9418 8026
imp 9419 89
imp 9420 89
imp 261 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
subst 9429 3705 17 3711 3458
mp 2008 9415 9430
mp 119 9349 9431
mp 123 3458 9432
+ 5 0
= 1 9434
spec 124 9434 8256
= 1 3705
add0 5
law 9438
refl 9434
law 9440
subst 9437 9434 5 9439 9441
subst 1189 5 1 9431 4577
subst 119 5 9434 9442 9443
mp 9435 9436 9444
mp 9340 9433 9445
intro 9446
intro 9447
gen 9448
mp 9345 9346 9449
+ 833 629
= 184 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 3818
all 9456
all 9457
+ 629 479
s 9459
* 9460 5
s 9461
= 775 9462
imp 9463 89
all 9464
imp 9465 89
* 1 9462
+ 9467 127
= 17 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9466 9473
imp 9474 89
imp 9475 89
imp 9458 9476
imp 9477 89
imp 9478 89
imp 261 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
spec 4783 150 4784
= 143 17
imp 9491 89
all 9492
imp 9493 89
+ 142 413
= 25 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
= 8 2413
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 745 9507
imp 9508 89
= 59 2865
imp 9510 89
all 9511
imp 9512 89
imp 9513 290
imp 1922 9514
all 9515
imp 9516 89
+ 479 671
= 8 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9077 9523
imp 9524 89
imp 9516 209
imp 9517 119
imp 9527 89
imp 9526 9528
s 9451
= 184 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 3818
all 9535
all 9536
s 9460
* 9538 5
s 9539
= 672 9540
imp 9541 89
all 9542
imp 9543 89
* 1 9540
+ 9545 142
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
imp 9553 89
imp 9537 9554
imp 9555 89
imp 9556 89
imp 261 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
+ 2363 800
= 184 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 4049
all 9571
all 9572
s 2854
* 9574 5
s 9575
= 672 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 142
= 17 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
imp 9589 89
imp 9573 9590
imp 9591 89
imp 9592 89
imp 261 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
s 9566
= 184 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 4049
all 9607
all 9608
s 9574
* 9610 5
s 9611
= 775 9612
imp 9613 89
all 9614
imp 9615 89
* 1 9612
+ 9617 127
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9616 9623
imp 9624 89
imp 9625 89
imp 9609 9626
imp 9627 89
imp 9628 89
imp 261 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
= 59 9459
imp 9638 89
all 9639
imp 9640 89
imp 9641 290
imp 871 9642
all 9643
imp 9644 2094
imp 9644 89
imp 9646 1056
imp 9647 89
imp 9645 9648
imp 9649 89
imp 9637 9650
imp 9601 9651
+ 2523 833
= 184 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 4158
all 9658
all 9659
* 9530 5
s 9661
= 672 9662
imp 9663 89
all 9664
imp 9665 89
* 1 9662
+ 9667 142
= 17 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9666 9673
imp 9674 89
imp 9675 89
imp 9660 9676
imp 9677 89
imp 9678 89
imp 261 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
s 9653
= 184 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 4158
all 9693
all 9694
s 9530
* 9696 5
s 9697
= 775 9698
imp 9699 89
all 9700
imp 9701 89
* 1 9698
+ 9703 127
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9702 9709
imp 9710 89
imp 9711 89
imp 9695 9712
imp 9713 89
imp 9714 89
imp 261 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
= 59 2854
imp 9724 89
all 9725
imp 9726 89
imp 9727 290
imp 1969 9728
all 9729
imp 9730 2094
imp 9730 89
imp 9732 1056
imp 9733 89
imp 9731 9734
imp 9735 89
imp 9723 9736
imp 9687 9737
all 9738
imp 1965 4285
all 9740
all 9741
imp 9742 2040
imp 9743 89
imp 9744 89
imp 261 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 2062 4285
all 9754
all 9755
imp 9756 2082
imp 9757 89
imp 9758 89
imp 261 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 2571 2009
all 9768
imp 9769 2094
imp 9769 89
imp 9771 1056
imp 9772 89
imp 9770 9773
imp 9774 89
imp 9767 9775
imp 9753 9776
all 9777
all 9778
spec 2104 479 3458
spec 9779 148 9780
spec 9739 1 9781
spec 9652 5 9782
mp 9487 9783 3458
+ 142 183
s 148
+ 479 413
= 9787 1
+ 51 1458
= 1 2863
= 2863 1
+ 1458 51
+ 127 479
+ 9793 51
= 9794 1
+ 51 142
+ 17 9796
+ 127 246
+ 51 128
= 9798 9799
+ 142 8
+ 5 143
= 9801 9802
all 9803
spec 34 17 3458
spec 9804 51 9805
spec 9800 142 9806
+ 142 51
+ 17 9808
+ 479 51
+ 127 9810
= 9811 128
+ 1 479
= 9073 9813
spec 15 142 3458
spec 9814 51 9815
refl 9809
law 9817
subst 9812 9808 9796 9816 9818
+ 9793 1
+ 127 9073
= 9820 9821
+ 142 5
+ 9823 1
= 9824 9801
all 9825
spec 23 17 3458
spec 9826 142 9827
spec 9822 51 9828
subst 9795 9809 9797 9819 9829
subst 9795 9797 9789 9807 9830
s 1458
= 1 9794
+ 1458 0
s 9834
+ 9793 0
s 9836
= 9837 208
add0 1458
law 9839
refl 9835
law 9841
subst 9838 9834 1458 9840 9842
addS 1458 0
law 9844
subst 9795 9835 9832 9843 9845
refl 9792
law 9847
subst 9833 9792 9832 9846 9848
= 2863 208
spec 9814 17 9815
refl 9786
law 9852
subst 9850 148 1458 9851 9853
subst 9791 9832 9792 9849 9854
subst 9791 9792 9789 9831 9855
subst 9790 9786 9789 9856 9853
+ 142 3694
+ 51 127
+ 479 9859
= 9860 1
+ 51 148
+ 51 2862
= 9863 246
refl 9862
law 9865
subst 9864 148 1458 9851 9866
+ 479 246
+ 51 9073
= 9868 9869
+ 281 8
+ 281 1
+ 5 9872
= 9871 9873
all 9874
spec 34 142 3458
spec 9875 51 9876
spec 9870 17 9877
subst 9861 9862 9789 9867 9878
= 9787 9073
refl 9785
law 9881
subst 9880 183 3694 3729 9882
subst 9788 9858 9789 9879 9883
subst 9788 9789 9786 9857 9884
subst 9222 9785 9786 9885 3458
mp 9565 9784 9886
mp 9527 3458 3458
intro 9888
intro 9889
mp 9529 9887 9890
intro 9891
dne 9892
mp 9517 9893 3458
subst 1189 5 1 9894 4577
= 8 9495
imp 9896 89
all 9897
imp 9898 89
mp 745 3458 3458
+ 2413 1
= 9901 9495
imp 9902 89
all 9903
imp 9904 89
+ 479 142
= 25 9906
imp 9907 89
all 9908
imp 9909 89
+ 9906 1
= 9911 5
imp 9912 89
all 9913
imp 9914 89
imp 9915 123
imp 9910 9916
spec 139 1493 6554
spec 9917 9288 9918
mp 9506 9919 3458
= 128 413
imp 9921 89
all 9922
imp 9923 89
= 143 142
imp 9925 89
all 9926
imp 9927 89
= 9073 479
imp 9929 89
all 9930
imp 9931 89
= 9911 586
imp 9933 89
all 9934
imp 9935 89
imp 745 9936
imp 9932 9937
= 9872 281
imp 9939 89
all 9940
imp 9941 89
+ 281 17
+ 9943 1
+ 281 5
= 9944 9945
imp 9946 89
all 9947
imp 9948 89
imp 123 9949
imp 9942 9950
all 9951
+ 629 1
= 9953 127
imp 9954 89
all 9955
imp 9956 89
+ 629 17
+ 9958 1
= 9959 150
imp 9960 89
all 9961
imp 9962 89
imp 123 9963
imp 9957 9964
all 9965
all 9966
spec 159 127 3458
spec 9967 127 9968
spec 9952 17 9969
spec 9938 183 9970
spec 107 127 3458
mp 9928 9971 9972
spec 117 17 3458
mp 9924 9973 9974
mp 9905 9920 9975
mp 9899 9900 9976
intro 9977
subst 9525 1 5 9895 9978
mp 9502 3458 9979
intro 9980
mp 9526 3458 3458
intro 9982
intro 9983
mp 9529 9887 9984
intro 9985
dne 9986
mp 9516 9987 3458
subst 1189 5 208 9988 4577
= 7 9495
imp 9990 89
all 9991
imp 9992 89
= 143 6
imp 9994 89
all 9995
imp 9996 89
= 9073 17
imp 9998 89
all 9999
imp 10000 89
imp 123 9077
imp 10001 10002
= 9872 17
imp 10004 89
all 10005
imp 10006 89
= 9872 5
imp 10008 89
all 10009
imp 10010 89
imp 123 10011
imp 10007 10012
all 10013
spec 140 127 3458
spec 10014 1 10015
spec 10003 208 10016
mp 745 10017 3458
mp 117 10018 6557
mp 9997 3458 10019
= 184 183
imp 10021 89
all 10022
imp 10023 89
imp 201 201
imp 10024 10025
spec 4640 208 4641
spec 10026 9288 10027
= 208 208
spec 6560 208 6561
refl 208
law 10031
mp 10029 10030 10032
mp 4605 10028 10033
= 2415 9495
imp 10035 89
all 10036
imp 10037 89
= 7 2414
imp 10039 89
all 10040
imp 10041 89
s 9906
= 184 10043
imp 10044 89
all 10045
imp 10046 89
+ 10043 1
= 10048 5
imp 10049 89
all 10050
imp 10051 89
imp 10052 201
imp 10047 10053
s 1493
spec 4640 10055 4641
spec 10054 9288 10056
spec 190 1 3458
spec 189 1493 10058
mp 9506 10059 3458
mp 10042 10057 10060
= 10055 9288
= 2414 1
imp 10063 10052
spec 125 10055 3458
spec 10064 9288 10065
+ 51 1461
= 1 9495
= 9495 1
+ 127 3694
+ 142 9859
= 10071 1
+ 51 1493
+ 51 2413
= 10074 246
+ 1 142
= 143 10076
spec 15 127 3458
spec 10077 17 10078
refl 10073
law 10080
subst 10075 1493 1461 10079 10081
+ 142 246
+ 51 143
= 10083 10084
+ 479 8
+ 5 9073
= 10086 10087
all 10088
spec 34 127 3458
spec 10089 51 10090
spec 10085 17 10091
subst 10072 10073 10067 10082 10092
= 9495 143
refl 9288
law 10095
subst 10094 183 3694 3729 10096
subst 10069 10070 10067 10093 10097
subst 10068 9288 10067 10098 10096
+ 1461 51
+ 127 142
+ 10101 51
= 10102 1
+ 17 9859
spec 9800 127 9806
+ 17 3702
+ 127 9808
= 10107 128
spec 10077 51 10078
refl 10106
law 10110
subst 10108 3702 9859 10109 10111
+ 10101 1
+ 127 143
= 10113 10114
spec 9826 127 9827
spec 10115 51 10116
subst 10103 10106 10104 10112 10117
subst 10103 10104 10067 10105 10118
s 1461
= 1 10102
+ 1461 0
s 10122
+ 10101 0
s 10124
= 10125 208
add0 1461
law 10127
refl 10123
law 10129
subst 10126 10122 1461 10128 10130
addS 1461 0
law 10132
subst 10103 10123 10120 10131 10133
refl 10100
law 10135
subst 10121 10100 10120 10134 10136
= 2414 208
refl 10055
law 10139
subst 10138 1493 1461 10079 10140
subst 10063 10120 10100 10137 10141
subst 10063 10100 10067 10119 10142
subst 10063 10067 9288 10099 10143
mp 10062 10066 10144
mp 10038 10061 10145
mp 9993 10034 10146
mp 9993 10020 10147
intro 10148
subst 9525 208 5 9989 10149
mp 9502 3458 10150
intro 10151
mp 9517 9981 10152
intro 10153
dne 10154
intro 10155
mp 9506 3458 3458
intro 10157
intro 10158
mp 9508 3458 10159
intro 10160
dne 10161
mp 9506 10156 10162
intro 10163
intro 9900
intro 10165
mp 9508 3458 10166
intro 10167
dne 10168
mp 745 10164 10169
intro 10170
= 775 9576
imp 10172 89
all 10173
imp 10174 89
+ 9581 127
= 17 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10175 10181
imp 10182 89
imp 10183 89
imp 9573 10184
imp 10185 89
imp 10186 89
imp 261 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
= 8 9906
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 9077 10200
imp 10201 89
imp 10195 10202
spec 10203 1 3458
mp 9487 10204 3458
mp 9509 10171 10205
mp 9502 3458 10206
intro 10207
gen 10208
mp 9489 9490 10209
intro 10210
dne 10211
intro 10212
gen 10213
intro 10214
gen 10215
mp 9299 9450 10216
intro 10217
gen 10218
gen 10219
gen 10220
mp 3330 9250 10221
intro 10222
spec 3281 1 3458
mp 3277 3458 3458
intro 10225
intro 10226
mp 3280 10224 10227
intro 10228
dne 10229
imp 3138 290
spec 10231 1 3458
mp 2839 10232 3458
subst 1056 1 51 10233 4427
* 1049 0
+ 10235 51
= 51 10236
= 51 1746
imp 10238 89
spec 10239 0 3458
= 1 10236
= 10236 1
+ 0 51
spec 3 51 3458
+ 1 51
= 10236 10245
= 10235 1
* 4441 0
mul0 4441
law 10249
* 1 0
= 10235 10251
refl 10235
law 10253
subst 10252 1049 4441 4489 10254
subst 10247 10248 0 10250 10255
refl 10236
law 10257
subst 10246 10235 0 10256 10258
subst 10242 10243 51 10244 10259
subst 10241 10236 51 10260 10258
mp 10237 10240 10261
intro 10262
subst 1750 51 1 10234 10263
intro 10264
gen 10265
mp 3276 10230 10266
intro 10267
mp 3284 3458 10268
= 17 51
imp 10270 89
= 17 1049
imp 10271 10272
imp 10273 10231
spec 3273 5 3458
spec 10274 1 10275
mp 3270 10276 3458
mp 2839 10277 3458
intro 10278
gen 10279
intro 10280
mp 3285 10269 10281
intro 10282
gen 10283
mp 3289 10223 10284
intro 10285
= 8 1049
imp 10287 89
all 10288
imp 10289 89
spec 228 1049 8521
imp 1789 89
imp 10292 10290
spec 992 1049 3458
spec 10293 1 10294
imp 2839 89
all 10296
spec 974 1 3458
spec 973 1 10298
spec 1755 1 3458
mp 1752 3458 3458
intro 10301
intro 10302
mp 1754 10300 10303
intro 10304
dne 10305
imp 3138 1750
spec 10307 1 3458
mp 2839 10308 3458
mp 1750 10306 10309
imp 3138 1331
= 1785 17
imp 10312 89
all 10313
imp 10314 89
spec 3174 5 3458
mp 10315 10316 3458
spec 10311 1 10317
mp 2839 10318 3458
mp 1331 10310 10319
mp 89 3458 10320
intro 10321
gen 10322
mp 10297 10299 10323
intro 10324
dne 10325
intro 10326
mp 10292 10295 10327
mp 10290 10291 10328
spec 8916 1 8917
= 246 4385
imp 10331 89
all 10332
imp 10333 89
+ 4390 0
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 10342 89
imp 4383 10343
imp 10344 89
imp 10345 89
imp 261 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
spec 3275 0 3458
subst 10354 0 1 8087 8161
mp 10354 10355 10356
mp 3179 3458 10357
intro 10358
mp 206 10359 3610
intro 10360
mp 3478 3484 10361
mp 359 10330 10362
subst 290 51 1 3458 8921
mp 290 3458 10364
intro 10365
mp 8872 10363 10366
mp 1054 10329 10367
intro 10368
intro 10369
mp 3277 3458 10370
subst 1056 1 51 10278 4427
subst 1750 51 1 10372 10263
intro 10373
gen 10374
intro 10375
mp 3278 10371 10376
intro 10377
gen 10378
mp 3282 10286 10379
intro 10380
spec 3224 1 3458
mp 1048 3458 3458
subst 8037 5 1049 10383 3458
mp 3223 10382 10384
mp 290 3458 10385
intro 10386
mp 290 3458 8934
intro 10388
mp 1048 10387 10389
intro 10390
dne 10391
intro 10392
intro 10393
gen 10394
gen 10395
mp 3274 10381 10396
intro 10397
= 1050 3242
imp 10399 89
all 10400
imp 10401 89
+ 3247 51
= 17 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
imp 10410 89
imp 3241 10411
imp 10412 89
imp 10413 89
imp 261 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
= 672 3242
imp 10423 89
all 10424
imp 10425 89
+ 3247 142
= 17 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
imp 10434 89
imp 3241 10435
imp 10436 89
imp 10437 89
imp 261 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 3267 119
imp 10446 10447
all 10448
imp 1965 3238
all 10450
all 10451
imp 10452 2040
imp 10453 89
imp 10454 89
imp 261 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10452 1997
imp 10464 89
imp 10465 89
imp 261 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 119
imp 10463 10475
all 10476
all 10477
spec 2056 51 3458
spec 10478 51 10479
spec 10449 1 10480
spec 10448 51 10481
mp 3267 10482 3458
imp 2293 8819
all 10484
imp 265 3238
all 10486
all 10487
imp 10488 334
imp 10489 89
imp 10490 89
imp 261 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10488 1947
imp 10500 89
imp 10501 89
imp 261 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
= 941 3242
imp 10511 89
all 10512
imp 10513 89
+ 3247 413
= 17 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10514 10520
imp 10521 89
imp 10522 89
imp 3241 10523
imp 10524 89
imp 10525 89
imp 261 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10485 10534
imp 10510 10535
imp 793 3238
all 10537
all 10538
imp 10539 884
imp 10540 89
imp 10541 89
imp 261 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 903 3238
all 10551
all 10552
imp 10553 954
imp 10554 89
imp 10555 89
imp 261 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 3231 10564
imp 10550 10565
all 10566
spec 969 51 3458
spec 10567 0 10568
spec 10536 0 10569
spec 345 51 3458
mp 10499 10570 10571
imp 10485 3157
imp 3157 10485
imp 10574 89
imp 10573 10575
spec 3162 0 3458
mp 10574 3458 3458
intro 10578
intro 10579
mp 10576 10577 10580
intro 10581
dne 10582
mp 3157 10583 8908
mp 10485 10572 10584
mp 10422 10483 10585
intro 10586
gen 10587
mp 3269 10398 10588
intro 10589
imp 3196 8611
imp 10591 89
imp 10592 89
imp 261 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 3196 8654
imp 10602 89
imp 10603 89
imp 261 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 3223 119
imp 10612 10613
all 10614
imp 1965 3193
all 10616
all 10617
imp 10618 2040
imp 10619 89
imp 10620 89
imp 261 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10618 1997
imp 10630 89
imp 10631 89
imp 261 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 119
imp 10629 10641
all 10642
all 10643
spec 2056 1049 3458
spec 10644 1049 10645
spec 10615 1 10646
spec 10614 51 10647
mp 3223 10648 3458
imp 1208 3150
all 10650
imp 3229 3193
all 10652
all 10653
imp 10654 8745
imp 10655 89
imp 10656 89
imp 261 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10654 3256
imp 10666 89
imp 10667 89
imp 261 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 3196 8785
imp 10677 89
imp 10678 89
imp 261 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10651 10687
imp 10676 10688
imp 793 3193
all 10690
all 10691
imp 10692 884
imp 10693 89
imp 10694 89
imp 261 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 903 3193
all 10704
all 10705
imp 10706 954
imp 10707 89
imp 10708 89
imp 261 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 3186 10717
imp 10703 10718
all 10719
spec 969 1049 3458
spec 10720 51 10721
spec 10689 0 10722
imp 1208 8819
all 10724
imp 10725 89
imp 265 3193
all 10727
all 10728
imp 10729 334
imp 10730 89
imp 10731 89
imp 261 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10729 1947
imp 10741 89
imp 10742 89
imp 261 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10726 10676
imp 10751 10752
imp 10706 923
imp 10754 89
imp 10755 89
imp 261 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 3188 10764
imp 10703 10765
all 10766
spec 938 1049 3458
spec 10767 0 10768
spec 10753 0 10769
spec 345 1049 3458
mp 10740 10770 10771
= 1049 51
= 51 1049
spec 8873 1049 8874
spec 107 1049 3458
mp 1204 10775 10776
subst 1209 1049 51 3458 8548
mp 10774 10777 10778
intro 10779
= 1310 0
imp 10781 89
all 10782
imp 10783 89
= 1310 1049
imp 10785 89
all 10786
imp 10787 89
spec 10724 1049 3458
spec 92 1049 3458
mp 10788 10789 10790
spec 102 1049 3458
mp 10784 10791 10792
mp 10773 10780 10793
intro 10794
mp 10726 10772 10795
mp 10665 10723 10796
imp 10651 3157
imp 3157 10651
imp 10799 89
imp 10798 10800
spec 3170 1049 3458
mp 10799 3458 3458
intro 10803
intro 10804
mp 10801 10802 10805
intro 10806
dne 10807
mp 3157 10808 8908
mp 10651 10797 10809
mp 10601 10649 10810
intro 10811
gen 10812
mp 3225 10590 10813
intro 10814
= 0 1327
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10820 3179
imp 3179 10820
imp 10822 89
imp 10821 10823
spec 1755 0 3458
mp 10822 3458 3458
intro 10826
intro 10827
mp 10824 10825 10828
intro 10829
dne 10830
mp 3179 10831 3458
+ 0 0
= 0 10833
spec 10817 0 3458
= 1 10833
add0 0
law 10837
refl 10833
law 10839
subst 10836 10833 0 10838 10840
mp 10834 10835 10841
intro 10842
mp 10819 10832 10843
intro 10844
mp 3180 10815 10845
intro 10846
= 1791 17
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 289 1797
imp 10853 89
imp 10854 89
imp 1062 10855
imp 10856 89
imp 10857 89
all 10858
spec 1807 5 3458
mp 10315 10860 3458
mp 10852 10861 3458
imp 1899 89
all 10863
spec 1817 1 3458
spec 1816 51 10865
= 127 1327
imp 10867 89
all 10868
imp 10869 89
= 1310 127
imp 10871 89
all 10872
imp 10873 89
imp 10870 10874
imp 10874 10870
imp 10876 89
imp 10875 10877
spec 1340 17 3458
mp 10876 3458 3458
intro 10880
intro 10881
mp 10878 10879 10882
intro 10883
dne 10884
= 1310 17
imp 10886 89
all 10887
imp 10888 89
imp 1046 1335
imp 10889 10890
all 10891
spec 1760 1049 3458
spec 10892 1 10893
spec 10891 17 10894
spec 1340 1 3458
mp 1336 3458 3458
intro 10897
intro 10898
mp 1339 10896 10899
intro 10900
dne 10901
imp 604 352
= 128 51
imp 10904 89
all 10905
imp 10906 89
imp 10907 206
imp 10908 89
imp 10903 10909
imp 10910 89
imp 10911 1331
spec 1903 5 3458
mp 1195 10913 3458
imp 10272 89
imp 1354 10915
imp 1750 10916
spec 1909 5 3458
spec 10917 5 10918
mp 1775 10919 3458
mp 8887 10920 8889
mp 1906 10914 10921
spec 10912 1 10922
mp 1899 10923 3458
mp 1331 10902 10924
mp 1335 10895 10925
imp 3116 9362
imp 10927 89
imp 10928 89
imp 261 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 3538 1046
imp 2969 10938
imp 3848 1046
imp 3127 10940
all 10941
= 70 142
imp 10943 89
all 10944
imp 10945 89
imp 4213 3139
all 10947
all 10948
imp 1354 10949
spec 3144 5 3458
spec 10950 127 10951
mp 10946 10952 3458
spec 10942 1 10953
spec 10939 17 10954
* 5 51
spec 53 5 3458
* 629 51
= 184 10958
imp 10959 89
all 10960
imp 10961 89
* 800 51
= 59 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 291
all 10968
imp 10969 311
imp 10969 89
imp 10971 325
imp 10972 89
imp 10970 10973
imp 10974 89
imp 280 10975
imp 10962 10976
all 10977
all 10978
* 479 51
s 10980
* 10981 5
s 10982
= 775 10983
imp 10984 89
all 10985
imp 10986 89
* 1 10983
+ 10988 127
= 17 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10987 10994
imp 10995 89
imp 10996 89
imp 10979 10997
imp 10998 89
imp 10999 89
imp 261 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
spec 53 1 3458
= 208 5
= 70 51
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
= 368 51
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
= 208 17
s 4498
+ 11022 1
= 11023 10983
imp 11024 89
all 11025
imp 11026 89
+ 10988 4498
= 17 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 10979 11036
imp 11037 89
imp 11038 89
imp 261 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11021 11047
imp 10422 11048
imp 11020 11049
imp 2356 11050
= 1379 51
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
= 184 10963
imp 11057 89
all 11058
imp 11059 89
* 833 51
= 59 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 291
all 11066
imp 11067 311
imp 11067 89
imp 11069 325
imp 11070 89
imp 11068 11071
imp 11072 89
imp 280 11073
imp 11060 11074
all 11075
all 11076
* 281 51
s 11078
* 11079 5
s 11080
= 2910 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 2908
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
imp 11094 89
imp 11077 11095
imp 11096 89
imp 11097 89
imp 261 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 3030 11106
imp 10446 11107
imp 11056 11108
imp 2954 11109
all 11110
= 1050 479
imp 11112 89
all 11113
imp 11114 89
imp 1055 6860
imp 285 11116
all 11117
imp 11118 89
imp 11115 11119
imp 11120 89
= 1462 127
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
= 208 142
= 59 2699
imp 11128 89
all 11129
imp 11130 89
imp 11131 291
all 11132
imp 11133 311
imp 11133 89
imp 11135 325
imp 11136 89
imp 11134 11137
imp 11138 89
imp 280 11139
imp 2362 11140
all 11141
all 11142
= 2910 2384
imp 11144 89
all 11145
imp 11146 89
+ 2389 2908
= 17 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11147 11153
imp 11154 89
imp 11155 89
imp 11143 11156
imp 11157 89
imp 11158 89
imp 261 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11127 11167
imp 2969 11168
imp 11126 11169
imp 11121 11170
all 11171
all 11172
spec 3061 5 3458
spec 11173 51 11174
spec 11111 51 11175
spec 11051 1 11176
mp 1195 11177 3458
spec 3153 5 3458
mp 1195 11179 3458
mp 11015 11178 11180
mp 10422 11181 10585
mp 1891 3458 3458
intro 11183
intro 11184
mp 1898 3458 11185
intro 11186
dne 11187
spec 4904 5 4905
mp 1305 11189 4907
mp 1072 3458 3458
intro 11191
intro 11192
mp 1194 3458 11193
intro 11194
dne 11195
mp 1072 11190 11196
mp 355 11188 11197
spec 15 1 3458
spec 14 51 11199
+ 5 51
= 1 11201
= 11201 1
+ 1 0
s 11204
s 9434
= 11206 208
add0 1
law 11208
refl 11205
law 11210
subst 11207 11204 1 11209 11211
addS 1 0
law 11213
subst 11203 11205 208 11212 11214
refl 10245
law 11216
subst 11202 10245 208 11215 11217
subst 6559 10245 246 11200 11218
subst 6559 246 5 11198 11219
mp 11010 11182 11220
subst 11008 52 1 11009 11221
subst 8037 10956 5 10957 11222
mp 2839 10955 11223
mp 10937 11224 3458
mp 289 10926 11225
mp 10874 10885 11226
mp 10870 3458 11227
intro 11228
gen 11229
mp 10864 10866 11230
intro 11231
dne 11232
intro 11233
mp 1750 3458 3458
intro 11235
intro 11236
mp 10853 3458 11237
intro 11238
dne 11239
mp 1750 11234 11240
intro 11241
mp 289 3458 3458
intro 11243
intro 11244
mp 10853 3458 11245
intro 11246
dne 11247
mp 289 11242 11248
intro 11249
mp 10854 3458 3458
intro 11251
intro 11252
mp 10856 3458 11253
intro 11254
dne 11255
mp 10854 11250 11256
intro 11257
mp 10856 3458 7951
intro 11259
dne 11260
mp 1062 11258 11261
intro 11262
mp 10857 11263 3458
mp 1831 3458 11264
intro 11265
gen 11266
mp 10859 10862 11267
intro 11268
dne 11269
mp 1331 3458 11270
intro 11271
mp 1337 3458 3458
intro 11273
intro 11274
mp 1339 10896 11275
intro 11276
dne 11277
= 184 1790
imp 11279 89
all 11280
imp 11281 89
= 59 1790
imp 11283 89
all 11284
imp 11285 89
imp 11286 291
all 11287
imp 11288 311
imp 11288 89
imp 11290 325
imp 11291 89
imp 11289 11292
imp 11293 89
imp 280 11294
imp 11282 11295
all 11296
all 11297
s 1790
* 11299 5
s 11300
= 1785 11301
imp 11302 89
all 11303
imp 11304 89
* 1 11301
+ 11306 1049
= 17 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11305 11312
imp 11313 89
imp 11314 89
imp 11298 11315
imp 11316 89
imp 11317 89
imp 261 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 3138 1335
imp 11326 11327
= 672 11301
imp 11329 89
all 11330
imp 11331 89
+ 11306 142
= 17 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11332 11338
imp 11339 89
imp 11340 89
imp 11298 11341
imp 11342 89
imp 11343 89
imp 261 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 3599 1046
imp 11352 11353
all 11354
imp 11352 3139
all 11356
all 11357
imp 1795 11358
spec 3144 1790 3458
spec 11359 5 11360
mp 10851 11361 3458
spec 11355 1049 11362
spec 11328 1 11363
= 1785 4385
imp 11365 89
all 11366
imp 11367 89
+ 4390 1049
= 17 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
imp 11376 89
imp 4383 11377
imp 11378 89
imp 11379 89
imp 261 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
* 1049 1049
= 11389 1
+ 51 4441
+ 51 11391
= 1 1790
= 1790 1
+ 11391 51
= 11395 1
+ 4441 51
+ 51 11397
= 11398 246
+ 4441 1
+ 51 246
= 11400 11401
+ 4464 1
+ 51 8
= 11403 11404
all 11405
spec 23 51 3458
spec 11406 51 11407
spec 11402 51 11408
refl 11398
law 11410
subst 11399 11397 11391 11409 11411
+ 11391 1
+ 51 11400
= 11413 11414
spec 11406 4441 11407
spec 11415 51 11416
subst 11396 11398 11392 11412 11417
s 11391
= 1 11395
+ 11391 0
s 11421
= 11422 208
add0 11391
law 11424
refl 11422
law 11426
subst 11423 11421 11391 11425 11427
addS 11391 0
law 11429
subst 11396 11422 11419 11428 11430
refl 11395
law 11432
subst 11420 11395 11419 11431 11433
= 1790 208
= 1784 1
s 4441
= 1 11397
= 11397 1
+ 4441 0
s 11440
= 11441 208
add0 4441
law 11443
refl 11441
law 11445
subst 11442 11440 4441 11444 11446
addS 4441 0
law 11448
subst 11439 11441 11437 11447 11449
refl 11397
law 11451
subst 11438 11397 11437 11450 11452
= 1784 208
refl 1784
law 11455
subst 11454 1049 4441 4489 11456
subst 11436 11437 11397 11453 11457
subst 11436 11397 11391 11409 11458
refl 1790
law 11460
subst 11435 1784 11391 11459 11461
subst 11394 11419 11395 11434 11462
subst 11394 11395 11392 11418 11463
subst 11393 1790 11392 11464 11461
* 4441 4441
= 11466 1
+ 4441 4441
spec 11402 4441 11408
+ 8550 8550
= 11470 1
+ 4441 8550
= 11472 11400
refl 11472
law 11474
subst 11473 8550 4441 8576 11475
+ 1 8550
= 11470 11477
refl 11470
law 11479
subst 11478 8550 4441 8576 11480
subst 11471 11472 11468 11476 11481
spec 4463 4441 4470
subst 11467 11470 11468 11482 11483
subst 11467 11468 11392 11469 11484
* 4441 1049
= 11486 4461
refl 11486
law 11488
subst 11487 1049 4441 4489 11489
= 11389 8542
refl 11389
law 11492
subst 11491 1049 4441 4489 11493
subst 11390 11486 11466 11490 11494
subst 11390 11466 11392 11485 11495
subst 11390 11392 1790 11465 11496
= 184 11389
imp 11498 89
all 11499
imp 11500 89
= 59 11389
imp 11502 89
all 11503
imp 11504 89
imp 11505 291
all 11506
imp 11507 311
imp 11507 89
imp 11509 325
imp 11510 89
imp 11508 11511
imp 11512 89
imp 280 11513
imp 11501 11514
all 11515
all 11516
s 11389
* 11518 5
s 11519
= 775 11520
imp 11521 89
all 11522
imp 11523 89
* 1 11520
+ 11525 127
= 17 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11524 11531
imp 11532 89
imp 11533 89
imp 11517 11534
imp 11535 89
imp 11536 89
imp 261 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
* 1049 51
= 11546 1
* 4441 51
= 11548 1
spec 4463 51 4470
subst 11549 8552 4441 8565 11550
= 11546 52
refl 11546
law 11553
subst 11552 1049 4441 4489 11554
subst 11547 11548 4441 11551 11555
subst 11547 4441 1049 8549 11556
imp 11501 3193
all 11558
all 11559
s 11546
+ 11561 1
= 11562 11520
imp 11563 89
all 11564
imp 11565 89
+ 11525 11546
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 89
imp 11560 11575
imp 11576 89
imp 11577 89
imp 261 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11560 11534
imp 11587 89
imp 11588 89
imp 261 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 11545
imp 793 11514
all 11599
all 11600
imp 11601 884
imp 11602 89
imp 11603 89
imp 261 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 10703 11612
all 11613
* 1049 800
= 59 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 291
all 11620
imp 11621 311
imp 11621 89
imp 11623 325
imp 11624 89
imp 11622 11625
imp 11626 89
imp 280 11627
imp 793 11628
all 11629
all 11630
imp 11631 884
imp 11632 89
imp 11633 89
imp 261 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 895 11642
all 11643
all 11644
imp 1335 11645
spec 3081 1049 3458
spec 11646 1049 11647
mp 10788 11648 10790
spec 11614 11389 11649
spec 11598 11546 11650
* 479 1049
= 184 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 3193
all 11657
all 11658
s 4527
* 11660 5
s 11661
= 11023 11662
imp 11663 89
all 11664
imp 11665 89
* 1 11662
+ 11667 4498
= 17 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11666 11673
imp 11674 89
imp 11675 89
imp 11659 11676
imp 11677 89
imp 11678 89
imp 261 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
= 2910 11662
imp 11688 89
all 11689
imp 11690 89
+ 11667 2908
= 17 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11691 11697
imp 11698 89
imp 11699 89
imp 11659 11700
imp 11701 89
imp 11702 89
imp 261 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
all 11711
imp 3223 11712
spec 2942 1049 3458
spec 11713 51 11714
mp 10601 11715 10810
spec 11687 1049 11716
mp 11586 11651 11717
subst 11545 11546 1049 11557 11718
subst 11388 11389 1790 11497 11719
mp 11326 11364 11720
mp 2839 11721 3458
mp 1335 11278 11722
mp 1331 3458 11723
intro 11724
mp 10852 11272 11725
intro 11726
dne 11727
intro 11728
gen 11729
intro 11730
gen 11731
mp 3175 10847 11732
intro 11733
intro 8908
mp 3166 3458 11735
spec 3150 1 3458
mp 2293 11737 3458
intro 11738
intro 11739
gen 11740
intro 11741
mp 3167 11736 11742
intro 11743
gen 11744
mp 3171 11734 11745
intro 11746
mp 3158 3458 11735
mp 3159 11748 11742
intro 11749
gen 11750
mp 3163 11747 11751
intro 11752
spec 8873 1 8874
mp 1054 3458 3458
intro 11755
intro 11756
mp 1061 3458 11757
intro 11758
dne 11759
mp 1054 11754 11760
mp 8871 11761 4428
intro 11762
mp 290 11763 11738
intro 11764
intro 11765
gen 11766
mp 3154 11753 11767
intro 11768
spec 3148 1 3458
spec 3147 51 11770
mp 2293 11771 3458
spec 97 1 3458
mp 97 11772 11773
intro 11774
gen 11775
mp 3151 11769 11776
intro 11777
imp 394 1421
imp 136 11779
spec 229 5 3458
spec 11780 1 11781
imp 207 136
imp 1354 11783
spec 1135 5 3458
spec 11784 1 11785
mp 1046 11786 3458
mp 207 11787 3458
mp 123 11782 11788
spec 1135 1 3458
spec 1134 5 11790
mp 398 11791 3458
mp 1128 11792 3458
mp 219 11789 11793
mp 119 3458 11794
intro 11795
subst 1189 5 0 3458 4577
subst 119 0 5 11797 3458
intro 11798
= 48 17
imp 11800 89
all 11801
imp 11802 89
spec 1125 5 3458
subst 289 1 0 3458 3458
mp 11803 11804 11805
mp 1127 11799 11806
subst 1056 1 5 11807 4427
mp 119 3458 11808
intro 11809
mp 207 11796 11810
intro 11811
dne 11812
mp 119 3458 11813
intro 11814
subst 1421 0 1 8087 3458
intro 11816
spec 1125 1 3458
subst 398 5 0 3458 3458
mp 1124 11818 11819
mp 206 11817 11820
mp 119 3458 11821
intro 11822
mp 1128 11815 11823
intro 11824
dne 11825
intro 11826
intro 11827
gen 11828
gen 11829
mp 3149 11778 11830
intro 11831
* 479 833
= 184 11833
imp 11834 89
all 11835
imp 11836 89
* 281 2363
= 59 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 291
all 11843
imp 11844 311
imp 11844 89
imp 11846 325
imp 11847 89
imp 11845 11848
imp 11849 89
imp 280 11850
imp 11837 11851
all 11852
all 11853
s 7172
* 11855 5
s 11856
= 672 11857
imp 11858 89
all 11859
imp 11860 89
* 1 11857
+ 11862 142
= 17 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11861 11868
imp 11869 89
imp 11870 89
imp 11854 11871
imp 11872 89
imp 11873 89
imp 261 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
= 184 11838
imp 11883 89
all 11884
imp 11885 89
* 629 2523
= 59 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 291
all 11892
imp 11893 311
imp 11893 89
imp 11895 325
imp 11896 89
imp 11894 11897
imp 11898 89
imp 280 11899
imp 11886 11900
all 11901
all 11902
* 142 800
s 11904
* 11905 5
s 11906
= 775 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 127
= 17 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
imp 11920 89
imp 11903 11921
imp 11922 89
imp 11923 89
imp 261 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 1847
imp 3978 11933
= 184 11887
imp 11935 89
all 11936
imp 11937 89
* 800 4036
= 59 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 291
all 11944
imp 11945 311
imp 11945 89
imp 11947 325
imp 11948 89
imp 11946 11949
imp 11950 89
imp 280 11951
imp 11938 11952
all 11953
all 11954
s 11833
* 11956 5
s 11957
= 775 11958
imp 11959 89
all 11960
imp 11961 89
* 1 11958
+ 11963 127
= 17 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11962 11969
imp 11970 89
imp 11971 89
imp 11955 11972
imp 11973 89
imp 11974 89
imp 261 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 1046
imp 7096 11984
all 11985
spec 3112 1 3458
spec 3111 142 11987
spec 11986 17 11988
spec 11934 5 11989
mp 3404 11990 3458
imp 4383 9211
imp 11992 89
imp 11993 89
imp 261 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
= 1462 4989
spec 66 142 3458
spec 12003 1 12004
= 1 1459
refl 1379
law 12007
subst 12006 1379 127 3458 12008
subst 3553 1379 3492 12005 12009
subst 12002 127 3492 12010 3458
mp 11882 11991 12011
mp 372 3458 12012
intro 12013
gen 12014
mp 2155 3458 12015
intro 12016
dne 12017
intro 12018
intro 12019
gen 12020
gen 12021
intro 12022
gen 12023
gen 12024
mp 3145 11832 12025
intro 12026
imp 494 3112
all 12028
all 12029
imp 4609 3112
spec 12029 208 3458
spec 12031 1 12032
mp 4605 12033 4613
gen 12034
intro 12035
all 12031
imp 12029 12037
all 12038
imp 4623 3112
all 12040
ind 12029
mp 12041 12042 4650
= 775 2384
imp 12044 89
all 12045
imp 12046 89
+ 2389 127
= 17 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12047 12053
imp 12054 89
imp 12055 89
imp 11143 12056
imp 12057 89
imp 12058 89
imp 261 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 1046
imp 2969 12068
all 12069
all 12070
all 12071
imp 4028 1046
imp 2969 12073
all 12074
all 12075
all 12076
imp 3440 89
all 12078
imp 793 2537
all 12080
all 12081
imp 12082 884
imp 12083 89
imp 12084 89
imp 261 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
spec 974 463 3458
spec 12096 463 12097
= 1619 4873
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
= 281 208
imp 12104 89
all 12105
= 479 0
imp 12107 89
spec 213 479 3458
= 0 479
spec 3504 479 3505
= 1050 281
imp 12112 89
all 12113
imp 12114 89
spec 4904 479 4905
mp 1305 12116 4907
imp 1055 4991
imp 1922 12118
all 12119
imp 12120 89
imp 12115 12121
mp 12115 3458 3458
intro 12123
intro 12124
mp 12122 3458 12125
intro 12126
dne 12127
mp 12115 12117 12128
mp 3801 12111 12129
subst 4991 479 0 3458 5544
mp 12110 12130 12131
intro 12132
mp 12108 12109 12133
= 1462 5
imp 12135 89
all 12136
imp 12137 89
= 184 5957
imp 12139 89
all 12140
imp 12141 89
= 59 6034
imp 12143 89
all 12144
imp 12145 89
imp 12146 291
all 12147
imp 12148 311
imp 12148 89
imp 12150 325
imp 12151 89
imp 12149 12152
imp 12153 89
imp 280 12154
imp 12142 12155
all 12156
all 12157
s 6365
* 12159 5
s 12160
= 3377 12161
imp 12162 89
all 12163
imp 12164 89
* 1 12161
+ 12166 479
= 17 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12165 12172
imp 12173 89
imp 12174 89
imp 12158 12175
imp 12176 89
imp 12177 89
imp 261 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
= 2910 12161
imp 12187 89
all 12188
imp 12189 89
+ 12166 2908
= 17 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 89
imp 12158 12199
imp 12200 89
imp 12201 89
imp 261 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
= 6033 7493
imp 12211 89
all 12212
imp 12213 89
+ 7498 6031
= 17 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12214 12220
imp 12221 89
imp 12222 89
imp 7489 12223
imp 12224 89
imp 12225 89
imp 261 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
= 775 7493
imp 12235 89
all 12236
imp 12237 89
+ 7498 127
= 17 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12246 89
imp 7489 12247
imp 12248 89
imp 12249 89
imp 261 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 5931
imp 12234 12259
= 672 5960
imp 12261 89
all 12262
imp 12263 89
+ 5965 142
= 17 12265
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 12264 12270
imp 12271 89
imp 12272 89
imp 5956 12273
imp 12274 89
imp 12275 89
imp 261 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 7568 119
imp 12284 12285
all 12286
imp 1965 6027
all 12288
all 12289
imp 12290 2040
imp 12291 89
imp 12292 89
imp 261 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12290 1997
imp 12302 89
imp 12303 89
imp 261 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 119
imp 12301 12313
all 12314
all 12315
* 281 4873
spec 2056 12317 3458
spec 12316 12317 12318
spec 12287 64 12319
spec 12260 17 12320
= 208 281
= 184 2364
imp 12323 89
all 12324
imp 12325 89
imp 12326 2537
all 12327
all 12328
s 2970
* 12330 5
s 12331
= 672 12332
imp 12333 89
all 12334
imp 12335 89
* 1 12332
+ 12337 142
= 17 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12336 12343
imp 12344 89
imp 12345 89
imp 12329 12346
imp 12347 89
imp 12348 89
imp 261 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
= 6374 2992
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
= 1050 629
imp 12363 89
all 12364
imp 12365 89
= 1 629
imp 1055 12367
imp 871 12368
all 12369
imp 12370 89
imp 12366 12371
imp 12372 89
imp 4914 89
imp 7691 89
= 3377 4814
imp 12376 89
all 12377
imp 12378 89
+ 4819 479
= 17 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 12379 12385
imp 12386 89
imp 12387 89
imp 4811 12388
imp 12389 89
imp 12390 89
imp 261 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
= 208 629
= 5013 7493
imp 12401 89
all 12402
imp 12403 89
+ 7498 2911
= 17 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
imp 12412 89
imp 7489 12413
imp 12414 89
imp 12415 89
imp 261 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12400 12424
imp 12399 12425
imp 12375 12426
imp 12374 12427
imp 5271 6009
imp 5659 12429
imp 4939 12430
imp 5287 12431
all 12432
= 5299 127
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
* 4272 629
= 184 12439
imp 12440 89
all 12441
imp 12442 89
= 59 7399
imp 12444 89
all 12445
imp 12446 89
imp 12447 291
all 12448
imp 12449 311
imp 12449 89
imp 12451 325
imp 12452 89
imp 12450 12453
imp 12454 89
imp 280 12455
imp 12443 12456
all 12457
all 12458
* 6601 5
s 12460
= 2910 12461
imp 12462 89
all 12463
imp 12464 89
* 1 12461
+ 12466 2908
= 17 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12465 12472
imp 12473 89
imp 12474 89
imp 12459 12475
imp 12476 89
imp 12477 89
imp 261 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 5329 12486
imp 2969 12487
imp 12438 12488
imp 5298 12489
all 12490
all 12491
spec 3061 281 3458
spec 12492 4873 12493
spec 12433 5 12494
spec 12428 1 12495
mp 12373 12496 3458
mp 12362 12497 3458
mp 12357 12498 3458
refl 281
law 12500
subst 12367 281 208 3458 12501
mp 12322 12499 12502
mp 12210 12321 12503
* 2992 142
= 7784 1
* 142 7789
= 1 7627
= 7627 1
* 281 6031
= 7790 1
* 142 2992
= 7792 1462
refl 12512
law 12514
subst 12513 2992 7789 7827 12515
* 4951 479
* 2900 1
* 479 6374
= 12518 12519
* 1617 1
* 281 59
= 12521 12522
all 12523
spec 86 142 3458
spec 12524 281 12525
spec 12520 479 12526
* 281 142
* 12528 479
= 7808 7865
spec 7825 142 7826
refl 12529
law 12532
subst 12530 12528 4951 12531 12533
= 1 7808
* 2381 1
* 629 1462
= 12536 12537
spec 6393 142 6394
spec 12538 479 12539
subst 12535 12529 12510 12540 12533
subst 12511 12529 12517 12534 12541
subst 12511 12517 12512 12527 12542
subst 12511 12512 12507 12516 12543
= 7627 6374
= 1619 7865
spec 66 479 3458
spec 12546 142 12547
refl 12317
law 12549
subst 12545 4873 6031 12548 12550
subst 12509 12510 12507 12544 12551
subst 12508 12317 12507 12552 12550
* 7789 142
= 7833 1
* 479 4951
= 7835 1
* 6031 281
* 7789 1
* 479 1619
= 12559 12560
spec 12524 479 12525
spec 12561 281 12562
* 4873 281
= 7843 6477
refl 12564
law 12566
subst 12565 4873 6031 12548 12567
= 1 7843
* 2992 1
* 281 1462
= 12570 12571
spec 7804 142 7805
spec 12572 281 12573
subst 12569 12564 12556 12574 12567
subst 12557 12564 12558 12568 12575
subst 12557 12558 12507 12563 12576
* 479 12528
= 7857 1619
refl 12578
law 12580
subst 12579 12528 4951 12531 12581
spec 7840 142 7841
subst 12555 12578 12556 12582 12583
subst 12555 12556 12507 12577 12584
= 7784 4989
refl 12505
law 12587
subst 12586 2992 7789 7827 12588
subst 12506 12554 12507 12585 12589
subst 12506 12507 12317 12553 12590
subst 4410 12505 12317 12591 3458
mp 12186 12504 12592
= 1379 17
imp 12594 89
all 12595
imp 12596 89
= 1462 163
imp 12598 89
all 12599
imp 12600 89
imp 11125 12601
= 1619 17
imp 12603 89
all 12604
imp 12605 89
= 1619 69
imp 12607 89
all 12608
imp 12609 89
imp 12606 12610
all 12611
spec 379 127 3458
spec 12612 5 12613
spec 12602 1 12614
= 3954 3379
imp 12616 89
all 12617
imp 12618 89
+ 3384 281
= 17 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 12627 89
imp 3376 12628
imp 12629 89
imp 12630 89
imp 261 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
= 4053 3823
imp 12640 89
all 12641
imp 12642 89
+ 3828 629
= 17 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12643 12649
imp 12650 89
imp 12651 89
imp 3821 12652
imp 12653 89
imp 12654 89
imp 261 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 4839 12138
imp 12663 12664
imp 7338 1046
imp 7096 12666
all 12667
* 4145 629
= 184 12669
imp 12670 89
all 12671
imp 12672 89
* 4272 800
= 59 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 291
all 12679
imp 12680 311
imp 12680 89
imp 12682 325
imp 12683 89
imp 12681 12684
imp 12685 89
imp 280 12686
imp 12673 12687
all 12688
all 12689
* 2523 479
s 12691
* 12692 5
s 12693
= 775 12694
imp 12695 89
all 12696
imp 12697 89
* 1 12694
+ 12699 127
= 17 12700
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12698 12705
imp 12706 89
imp 12707 89
imp 12690 12708
imp 12709 89
imp 12710 89
imp 261 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 1046
imp 2969 12720
all 12721
all 12722
spec 12723 142 3458
spec 12668 127 12724
spec 12665 5 12725
mp 12639 12726 3458
mp 12357 12727 3458
mp 12597 12615 12728
subst 12138 59 64 7924 12729
subst 12138 64 17 12593 12730
mp 2156 3458 12731
intro 12732
gen 12733
mp 12106 12134 12734
intro 12735
dne 12736
mp 372 3458 12737
intro 12738
= 184 7490
imp 12740 89
all 12741
imp 12742 89
= 59 5957
imp 12744 89
all 12745
imp 12746 89
imp 12747 291
all 12748
imp 12749 311
imp 12749 89
imp 12751 325
imp 12752 89
imp 12750 12753
imp 12754 89
imp 280 12755
imp 12743 12756
all 12757
all 12758
s 6208
* 12760 5
s 12761
= 672 12762
imp 12763 89
all 12764
imp 12765 89
* 1 12762
+ 12767 142
= 17 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12766 12773
imp 12774 89
imp 12775 89
imp 12759 12776
imp 12777 89
imp 12778 89
imp 261 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
* 800 127
s 12788
+ 12789 1
= 12790 12762
imp 12791 89
all 12792
imp 12793 89
+ 12767 12788
= 17 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
imp 12802 89
imp 12759 12803
imp 12804 89
imp 12805 89
imp 261 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
* 833 142
s 12815
+ 12816 1
= 12817 12161
imp 12818 89
all 12819
imp 12820 89
+ 12166 12815
= 17 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
imp 12821 12827
imp 12828 89
imp 12829 89
imp 12158 12830
imp 12831 89
imp 12832 89
imp 261 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
= 775 12161
imp 12842 89
all 12843
imp 12844 89
+ 12166 127
= 17 12846
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 12845 12851
imp 12852 89
imp 12853 89
imp 12158 12854
imp 12855 89
imp 12856 89
imp 261 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
= 1617 1
imp 12865 12866
imp 12841 12867
= 672 7493
imp 12869 89
all 12870
imp 12871 89
+ 7498 142
= 17 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12872 12878
imp 12879 89
imp 12880 89
imp 7489 12881
imp 12882 89
imp 12883 89
imp 261 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12258 119
imp 12892 12893
all 12894
imp 1965 5953
all 12896
all 12897
imp 12898 2040
imp 12899 89
imp 12900 89
imp 261 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12898 1997
imp 12910 89
imp 12911 89
imp 261 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 119
imp 12909 12921
all 12922
all 12923
* 479 1405
spec 2056 12925 3458
spec 12924 12925 12926
spec 12895 1462 12927
spec 12868 5 12928
imp 12743 2377
all 12930
all 12931
imp 12932 12803
imp 12933 89
imp 12934 89
imp 261 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12142 2537
all 12944
all 12945
imp 12946 12854
imp 12947 89
imp 12948 89
imp 261 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 12865
imp 793 4808
all 12959
all 12960
imp 12961 884
imp 12962 89
imp 12963 89
imp 261 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 793 7486
all 12973
all 12974
imp 12975 884
imp 12976 89
imp 12977 89
imp 261 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12972 12986
all 12987
= 6374 5
imp 12989 89
all 12990
imp 12991 89
imp 793 12687
all 12993
all 12994
imp 12995 884
imp 12996 89
imp 12997 89
imp 261 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 895 13006
all 13007
all 13008
imp 12992 13009
spec 3081 479 3458
spec 13010 1405 13011
mp 12102 13012 3458
spec 12988 12925 13013
spec 12958 1462 13014
* 479 2364
= 184 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 2537
all 13021
all 13022
* 127 2970
s 13024
* 13025 5
s 13026
= 2910 13027
imp 13028 89
all 13029
imp 13030 89
* 1 13027
+ 13032 2908
= 17 13033
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
imp 13031 13038
imp 13039 89
imp 13040 89
imp 13023 13041
imp 13042 89
imp 13043 89
imp 261 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
= 775 12332
imp 13053 89
all 13054
imp 13055 89
+ 12337 127
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
imp 13064 89
imp 12329 13065
imp 13066 89
imp 13067 89
imp 261 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
* 479 2524
= 184 13077
imp 13078 89
all 13079
imp 13080 89
imp 13081 4808
all 13082
all 13083
* 127 2975
s 13085
* 13086 5
s 13087
= 2910 13088
imp 13089 89
all 13090
imp 13091 89
* 1 13088
+ 13093 2908
= 17 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13092 13099
imp 13100 89
imp 13101 89
imp 13084 13102
imp 13103 89
imp 13104 89
imp 261 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
all 13113
imp 13076 13114
spec 2942 1405 3458
spec 13115 1 13116
mp 3440 13117 3458
spec 13052 479 13118
mp 12943 13015 13119
mp 12814 12929 13120
* 4873 127
= 12505 1
* 127 6031
= 1 12317
= 12317 1
* 479 2908
= 12510 1
* 127 4873
= 12512 1379
refl 13129
law 13131
subst 13130 4873 6031 12548 13132
* 2911 142
* 4951 1
* 142 1619
= 13135 13136
* 1459 1
* 479 59
= 13138 13139
all 13140
spec 86 127 3458
spec 13141 479 13142
spec 13137 142 13143
* 479 127
* 13145 142
= 12529 4989
spec 12546 127 12547
refl 13146
law 13149
subst 13147 13145 2911 13148 13150
= 1 12529
* 12528 1
* 281 1379
= 13153 13154
spec 7804 127 7805
spec 13155 142 13156
subst 13152 13146 13127 13157 13150
subst 13128 13146 13134 13151 13158
subst 13128 13134 13129 13144 13159
subst 13128 13129 13124 13133 13160
= 12317 1619
spec 12003 127 12004
refl 12925
law 13164
subst 13162 1405 2908 13163 13165
subst 13126 13127 13124 13161 13166
subst 13125 12925 13124 13167 13165
* 6031 127
= 12554 1
* 142 2911
= 12556 1
* 2908 479
* 6031 1
* 142 1462
= 13174 13175
spec 13141 142 13142
spec 13176 479 13177
* 1405 479
= 12564 7865
refl 13179
law 13181
subst 13180 1405 2908 13163 13182
= 1 12564
* 4873 1
* 479 1379
= 13185 13186
spec 12524 127 12525
spec 13187 479 13188
subst 13184 13179 13171 13189 13182
subst 13172 13179 13173 13183 13190
subst 13172 13173 13124 13178 13191
* 142 13145
= 12578 1462
refl 13193
law 13195
subst 13194 13145 2911 13148 13196
spec 12561 127 12562
subst 13170 13193 13171 13197 13198
subst 13170 13171 13124 13192 13199
= 12505 3492
refl 13122
law 13202
subst 13201 4873 6031 12548 13203
subst 13123 13169 13124 13200 13204
subst 13123 13124 12925 13168 13205
subst 12002 13122 12925 13206 3458
mp 12787 13121 13207
= 1 1617
spec 12546 1 12547
refl 1462
law 13211
subst 13209 1462 4989 13210 13212
= 1379 69
imp 13214 89
all 13215
imp 13216 89
imp 12597 13217
= 1462 17
imp 13219 89
all 13220
imp 13221 89
= 1462 69
imp 13223 89
all 13224
imp 13225 89
imp 13222 13226
all 13227
spec 379 17 3458
spec 13228 1 13229
spec 13218 479 13230
imp 13076 1847
imp 12639 13232
imp 4839 1046
imp 4568 13234
all 13235
* 4036 629
= 184 13237
imp 13238 89
all 13239
imp 13240 89
= 59 4317
imp 13242 89
all 13243
imp 13244 89
imp 13245 291
all 13246
imp 13247 311
imp 13247 89
imp 13249 325
imp 13250 89
imp 13248 13251
imp 13252 89
imp 280 13253
imp 13241 13254
all 13255
all 13256
* 2363 479
s 13258
* 13259 5
s 13260
= 775 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 127
= 17 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
imp 13274 89
imp 13257 13275
imp 13276 89
imp 13277 89
imp 261 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 1046
imp 2969 13287
all 13288
all 13289
spec 13290 127 3458
spec 13236 17 13291
spec 13233 1 13292
mp 10937 13293 3458
mp 3440 13294 3458
mp 1354 13231 13295
subst 1847 4989 1462 13213 13296
subst 1847 1462 5 13208 13297
mp 372 3458 13298
intro 13299
mp 12103 12739 13300
intro 13301
dne 13302
mp 372 3458 13303
intro 13304
gen 13305
mp 12079 12098 13306
intro 13307
dne 13308
intro 13309
intro 13310
gen 13311
gen 13312
gen 13313
subst 3112 59 17 3458 13314
intro 13315
imp 1235 3112
spec 13317 1 3458
mp 534 13318 7915
mp 3112 13316 13319
intro 13320
mp 207 13321 7932
mp 12077 3458 13322
intro 13323
gen 13324
mp 397 3458 13325
intro 13326
dne 13327
intro 13328
mp 398 13329 7946
intro 13330
mp 1062 13331 7954
intro 13332
mp 1763 13333 3458
mp 12072 3458 13334
intro 13335
gen 13336
mp 1765 4653 13337
intro 13338
dne 13339
mp 3112 3458 13340
intro 13341
imp 10937 4543
imp 4213 4569
all 13344
imp 8704 2040
imp 13346 89
imp 13347 89
imp 261 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 8715 119
imp 13356 13357
all 13358
all 13359
spec 2056 17 3458
spec 13360 17 13361
spec 13345 5 13362
spec 13343 1 13363
mp 2969 13364 3458
subst 8037 3685 17 3722 3458
mp 3138 13365 13366
subst 1354 5 1 13367 8889
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
subst 3112 51 1 4428 13373
mp 3112 3458 13374
intro 13375
mp 1055 13342 13376
intro 13377
dne 13378
mp 3112 3458 13379
intro 13380
spec 3106 1 3458
* 0 17
spec 49 17 3458
subst 8037 13383 0 13384 3458
mp 3105 13382 13385
subst 1056 1 0 13386 4427
subst 1354 0 1 13387 8891
intro 13388
intro 13389
gen 13390
gen 13391
gen 13392
subst 3112 0 1 8087 13393
mp 3112 3458 13394
intro 13395
mp 207 13381 13396
intro 13397
dne 13398
intro 13399
mp 534 13318 8226
intro 13401
gen 13402
mp 12029 13400 13403
intro 13404
gen 13405
intro 13406
gen 13407
mp 12039 12043 13408
mp 12030 12036 13409
mp 3113 12027 13410
intro 13411
spec 8127 1 8158
spec 8126 0 13413
mp 3105 13414 3458
mp 8098 13415 8161
intro 13416
gen 13417
mp 3107 13412 13418
intro 13419
imp 903 2988
all 13421
all 13422
imp 13423 923
imp 13424 89
imp 13425 89
imp 261 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 934 13434
all 13435
imp 3078 13436
all 13437
= 59 2970
imp 13439 89
all 13440
imp 13441 89
imp 13442 291
all 13443
imp 13444 311
imp 13444 89
imp 13446 325
imp 13447 89
imp 13445 13448
imp 13449 89
imp 280 13450
imp 265 13451
all 13452
all 13453
imp 13454 1947
imp 13455 89
imp 13456 89
imp 261 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 1958 13465
all 13466
ind 3078
imp 265 2988
all 13469
all 13470
imp 13471 1947
imp 13472 89
imp 13473 89
imp 261 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 8844 3477
imp 8399 13483
imp 8402 8113
imp 13485 89
imp 13486 89
imp 261 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 8413 119
imp 13495 13496
all 13497
imp 2583 2040
imp 13499 89
imp 13500 89
imp 261 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 2594 119
imp 13509 13510
all 13511
all 13512
spec 2056 5 3458
spec 13513 0 13514
spec 13498 0 13515
spec 13484 1 13516
mp 8833 13517 8868
mp 1958 13518 3458
spec 345 69 3458
subst 13482 0 1 13519 13520
intro 13521
gen 13522
mp 13467 13468 13523
imp 2008 89
all 13525
imp 8445 89
all 13527
imp 13528 89
spec 974 17 3458
spec 13529 5 13530
imp 2062 2377
all 13532
all 13533
= 672 2068
imp 13535 89
all 13536
imp 13537 89
+ 2073 142
= 17 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13538 13544
imp 13545 89
imp 13546 89
imp 13534 13547
imp 13548 89
imp 13549 89
imp 261 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 1965 2377
all 13559
all 13560
imp 13561 1997
imp 13562 89
imp 13563 89
imp 261 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 2633 2750
imp 13573 89
imp 13574 89
imp 261 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 2065 13547
imp 13584 89
imp 13585 89
imp 261 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 483 290
imp 285 13595
all 13596
imp 13597 2094
imp 13597 89
imp 13599 1056
imp 13600 89
imp 13598 13601
imp 13602 89
imp 2761 13603
imp 3341 13604
= 184 4054
imp 13606 89
all 13607
imp 13608 89
imp 13609 3818
all 13610
all 13611
s 2058
* 13613 5
s 13614
= 775 13615
imp 13616 89
all 13617
imp 13618 89
* 1 13615
+ 13620 127
= 17 13621
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 13619 13626
imp 13627 89
imp 13628 89
imp 13612 13629
imp 13630 89
imp 13631 89
imp 261 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 285 290
imp 1922 13641
all 13642
imp 13643 2094
imp 13643 89
imp 13645 1056
imp 13646 89
imp 13644 13647
imp 13648 89
imp 13640 13649
imp 9397 13650
all 13651
imp 2062 4049
all 13653
all 13654
imp 13655 2082
imp 13656 89
imp 13657 89
imp 261 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 871 2009
all 13667
imp 13668 2094
imp 13668 89
imp 13670 1056
imp 13671 89
imp 13669 13672
imp 13673 89
imp 13666 13674
imp 7993 13675
all 13676
all 13677
spec 2104 127 3458
spec 13678 17 13679
spec 13652 1 13680
spec 13605 5 13681
mp 2008 13682 3458
mp 13594 13683 3458
mp 2014 3458 3458
intro 13685
intro 13686
mp 2016 13684 13687
intro 13688
dne 13689
mp 2013 13690 3458
subst 1189 5 1 13691 4577
= 59 2992
imp 13693 89
all 13694
imp 13695 89
imp 13696 2009
all 13697
imp 13698 89
imp 2540 3588
imp 13700 89
imp 13701 89
imp 261 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
= 59 3412
imp 13711 89
all 13712
imp 13713 89
imp 13714 13595
all 13715
imp 13716 89
imp 13717 13583
imp 13710 13718
imp 903 4808
all 13720
all 13721
imp 13722 923
imp 13723 89
imp 13724 89
imp 261 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13446 13733
imp 12972 13734
all 13735
spec 938 1405 3458
spec 13736 17 13737
spec 13719 1 13738
mp 13572 13739 3458
= 1379 4873
imp 13741 89
all 13742
imp 13743 89
= 1462 2992
imp 13745 89
all 13746
imp 13747 89
imp 13714 2106
all 13749
imp 285 2106
all 13751
imp 13750 13752
imp 13748 13753
imp 1922 2106
all 13755
imp 2108 13756
imp 12606 13757
all 13758
spec 2114 127 3458
spec 13759 1405 13760
spec 13754 17 13761
= 2908 1405
spec 13742 142 3458
= 1 4873
refl 1405
law 13766
subst 13765 1405 2908 13163 13767
mp 13763 13764 13768
intro 13769
mp 13744 13762 13770
mp 13698 13771 3458
mp 2011 3458 13772
intro 13773
mp 13699 13740 13774
subst 13583 1 5 13692 13775
mp 13558 3458 13776
intro 13777
mp 2012 3458 3458
intro 13779
intro 13780
mp 2016 13684 13781
intro 13782
dne 13783
mp 2011 13784 3458
subst 1189 5 208 13785 4577
= 941 2636
imp 13787 89
all 13788
imp 13789 89
+ 2641 413
= 17 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13790 13796
imp 13797 89
imp 13798 89
imp 2633 13799
imp 13800 89
imp 13801 89
imp 261 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13716 13810
imp 13710 13811
imp 13722 954
imp 13813 89
imp 13814 89
imp 261 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13444 13823
imp 12972 13824
all 13825
spec 969 1405 3458
spec 13826 17 13827
spec 13812 1 13828
mp 13572 13829 3458
imp 285 2009
all 13831
imp 13832 2013
imp 13833 89
imp 13698 13834
imp 13834 13698
imp 13836 89
imp 13835 13837
imp 13752 89
imp 13756 13839
imp 13840 89
imp 13750 13841
imp 13841 13750
imp 13843 89
imp 13842 13844
imp 13845 89
= 59 12788
imp 13847 89
all 13848
imp 13849 89
imp 13850 2106
all 13851
imp 871 2106
all 13853
imp 13854 2336
imp 13855 89
imp 13852 13856
imp 13856 13852
imp 13858 89
imp 13857 13859
imp 13860 89
all 13861
spec 2345 142 3458
spec 13862 127 13863
spec 13846 17 13864
mp 13836 3458 3458
intro 13866
intro 13867
mp 13838 13865 13868
intro 13869
dne 13870
= 1462 142
imp 13872 89
all 13873
imp 13874 89
= 1619 479
imp 13876 89
all 13877
imp 13878 89
imp 13752 13756
imp 13879 13880
imp 7465 89
all 13882
imp 13883 89
imp 2108 13854
imp 13884 13885
all 13886
spec 2114 142 3458
spec 13887 127 13888
spec 13881 17 13889
mp 13875 13890 3458
mp 2011 13891 3458
mp 13832 3458 13892
mp 2011 13893 3458
intro 13894
mp 13834 13871 13895
mp 13698 13830 13896
subst 13583 208 5 13786 13897
mp 13558 3458 13898
intro 13899
mp 2013 13778 13900
intro 13901
dne 13902
intro 13903
imp 9384 13710
spec 13905 1 3458
mp 2008 13906 3458
mp 13572 13904 13907
mp 13558 3458 13908
intro 13909
gen 13910
mp 13526 13531 13911
intro 13912
dne 13913
intro 13914
gen 13915
intro 13916
gen 13917
mp 13438 13524 13918
intro 13919
gen 13920
gen 13921
mp 3082 13420 13922
intro 13923
= 6033 3415
imp 13925 89
all 13926
imp 13927 89
+ 3420 6031
= 17 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
imp 13936 89
imp 3411 13937
imp 13938 89
imp 13939 89
imp 261 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
+ 5555 17
= 42 13949
= 8 5569
= 5 2270
imp 13951 13952
spec 40 1 3458
spec 39 5555 13954
spec 13953 17 13955
= 1520 1
+ 2270 127
= 3487 13958
= 1 183
refl 6
law 13961
subst 13960 6 142 3458 13962
subst 6860 142 6 13963 7167
= 266 1
* 4464 17
* 3694 127
= 13967 1
+ 17 5555
spec 3699 5555 3700
+ 3685 5555
+ 3661 2270
+ 1 2270
= 13972 13973
refl 13971
law 13975
subst 13974 3685 17 3722 13976
* 3694 1
+ 55 70
= 13978 13979
spec 4468 5 4469
spec 13980 17 13981
subst 13968 13971 13969 13977 13982
subst 13968 13969 13949 13970 13983
= 266 3487
= 183 1
= 25 42
spec 15 5 3458
spec 13987 51 13988
= 1 3697
= 3697 1
= 3706 208
refl 11206
law 13993
subst 13992 9434 5 9439 13994
addS 5 0
law 13996
subst 13991 11206 6 13995 13997
refl 11201
law 13999
subst 13990 11201 6 13998 14000
subst 13986 11201 4464 13989 14001
* 6 17
refl 14003
law 14004
subst 13985 6 4464 14002 14005
subst 13965 13966 13949 13984 14006
subst 13959 6 142 13964 14007
imp 13875 89
imp 12122 89
imp 13879 89
= 3698 13145
imp 13076 14012
imp 12639 14013
imp 14011 14014
imp 14010 14015
= 6374 281
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
= 13 1617
imp 4839 14022
imp 4568 14023
imp 14021 14024
imp 12373 14025
all 14026
= 4881 127
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
= 13 6859
imp 13286 14033
imp 2969 14034
imp 14032 14035
imp 12374 14036
all 14037
all 14038
spec 3028 142 3458
spec 14039 127 14040
spec 14027 17 14041
spec 14016 1 14042
mp 11121 14043 3458
mp 14009 14044 3458
mp 10937 14045 3458
mp 3440 14046 3458
subst 13957 161 13949 14008 14047
mp 13950 13956 14048
subst 13076 1 5555 14049 3458
mp 13948 3458 14050
intro 14051
gen 14052
mp 12079 12098 14053
intro 14054
dne 14055
intro 14056
intro 14057
intro 14058
intro 14059
gen 14060
gen 14061
gen 14062
gen 14063
mp 3062 13924 14064
intro 14065
imp 2974 880
all 14067
all 14068
s 12528
+ 14070 1
= 14071 2995
imp 14072 89
all 14073
imp 14074 89
+ 3000 12528
= 17 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
imp 14083 89
imp 14069 14084
imp 14085 89
imp 14086 89
imp 261 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
s 10101
+ 14096 1
= 14097 2995
imp 14098 89
all 14099
imp 14100 89
+ 3000 10101
= 17 14102
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 14101 14107
imp 14108 89
imp 14109 89
imp 14069 14110
imp 14111 89
imp 14112 89
imp 261 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 3408 1978
all 14122
all 14123
+ 142 479
s 14125
+ 14126 1
= 14127 3415
imp 14128 89
all 14129
imp 14130 89
+ 3420 14125
= 17 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 14131 14137
imp 14138 89
imp 14139 89
imp 14124 14140
imp 14141 89
imp 14142 89
imp 261 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14124 3429
imp 14152 89
imp 14153 89
imp 261 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
+ 5 17
= 14163 1
imp 14162 14164
imp 14151 14165
imp 12326 2580
all 14167
all 14168
imp 14169 12346
imp 14170 89
imp 14171 89
imp 261 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14169 13065
imp 14181 89
imp 14182 89
imp 261 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 119
imp 14180 14192
all 14193
spec 13360 463 13361
spec 14194 13 14195
spec 14166 163 14196
= 672 3415
imp 14198 89
all 14199
imp 14200 89
+ 3420 142
= 17 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
imp 3411 14210
imp 14211 89
imp 14212 89
imp 261 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
= 2415 3415
imp 14222 89
all 14223
imp 14224 89
+ 3420 2413
= 17 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14225 14231
imp 14232 89
imp 14233 89
imp 14124 14234
imp 14235 89
imp 14236 89
imp 261 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 3599 14245
imp 14221 14246
= 2415 12332
imp 14248 89
all 14249
imp 14250 89
+ 12337 2413
= 17 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14251 14257
imp 14258 89
imp 14259 89
imp 14169 14260
imp 14261 89
imp 14262 89
imp 261 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 3538 14271
imp 12357 14272
all 14273
* 2523 629
= 184 14275
imp 14276 89
all 14277
imp 14278 89
imp 14279 4808
all 14280
all 14281
* 833 479
s 14283
* 14284 5
s 14285
= 672 14286
imp 14287 89
all 14288
imp 14289 89
* 1 14286
+ 14291 142
= 17 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14290 14297
imp 14298 89
imp 14299 89
imp 14282 14300
imp 14301 89
imp 14302 89
imp 261 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 14279 3818
all 14312
all 14313
= 2415 14286
imp 14315 89
all 14316
imp 14317 89
+ 14291 2413
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14318 14324
imp 14325 89
imp 14326 89
imp 14314 14327
imp 14328 89
imp 14329 89
imp 261 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 8715 14338
imp 14311 14339
all 14340
all 14341
imp 12138 89
* 4145 833
= 59 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 291
all 14349
imp 14350 311
imp 14350 89
imp 14352 325
imp 14353 89
imp 14351 14354
imp 14355 89
imp 280 14356
imp 13241 14357
all 14358
all 14359
= 672 13261
imp 14361 89
all 14362
imp 14363 89
+ 13266 142
= 17 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14364 14370
imp 14371 89
imp 14372 89
imp 14360 14373
imp 14374 89
imp 14375 89
imp 261 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 13241 1978
all 14385
all 14386
= 2415 13261
imp 14388 89
all 14389
imp 14390 89
+ 13266 2413
= 17 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 14399 89
imp 14387 14400
imp 14401 89
imp 14402 89
imp 261 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 2008 14411
imp 14384 14412
all 14413
all 14414
all 14415
imp 14343 14416
imp 11121 14417
spec 2805 127 3458
spec 14418 17 14419
mp 2954 14420 3458
mp 2955 14421 3458
spec 14342 17 14422
spec 14274 1 14423
spec 14247 5 14424
mp 3020 14425 3458
mp 2969 14426 3458
mp 14121 14197 14427
* 479 800
= 184 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 1978
all 14434
all 14435
* 5331 5
s 14437
= 5013 14438
imp 14439 89
all 14440
imp 14441 89
* 1 14438
+ 14443 2911
= 17 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14442 14449
imp 14450 89
imp 14451 89
imp 14436 14452
imp 14453 89
imp 14454 89
imp 261 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 11837 2580
all 14464
all 14465
= 2910 11857
imp 14467 89
all 14468
imp 14469 89
+ 11862 2908
= 17 14471
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 14470 14476
imp 14477 89
imp 14478 89
imp 14466 14479
imp 14480 89
imp 14481 89
imp 261 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
all 14490
imp 3599 14491
spec 2942 17 3458
spec 14492 5 14493
mp 2969 14494 3458
spec 14463 127 14495
mp 14095 14428 14496
intro 14497
intro 14498
intro 14499
intro 14500
gen 14501
gen 14502
gen 14503
gen 14504
mp 3029 14066 14505
intro 14506
* 673 629
= 184 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 880
all 14513
all 14514
+ 539 1
* 499 5
s 14517
= 14516 14518
imp 14519 89
all 14520
imp 14521 89
* 1 14518
+ 14523 538
= 17 14524
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 14522 14529
imp 14530 89
imp 14531 89
imp 14515 14532
imp 14533 89
imp 14534 89
imp 261 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 2939 14543
all 14544
* 0 281
= 184 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 1931
all 14551
all 14552
s 8163
+ 14554 1
* 0 142
s 14556
* 14557 5
s 14558
= 14555 14559
imp 14560 89
all 14561
imp 14562 89
* 1 14559
+ 14564 8163
= 17 14565
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14563 14570
imp 14571 89
imp 14572 89
imp 14553 14573
imp 14574 89
imp 14575 89
imp 261 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
ind 2939
imp 622 880
all 14586
all 14587
+ 14557 1
= 14589 4385
imp 14590 89
all 14591
imp 14592 89
+ 4390 14556
= 17 14594
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 14593 14599
imp 14600 89
imp 14601 89
imp 14588 14602
imp 14603 89
imp 14604 89
imp 261 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
= 1 13383
refl 1568
law 14615
subst 14614 1568 0 8195 14616
= 1 1568
spec 49 1 3458
refl 48
law 14620
subst 14618 48 0 14619 14621
subst 8844 0 48 14622 8868
subst 14613 0 1568 14617 14623
mp 14584 14585 14624
* 671 479
s 14626
+ 14627 1
= 14628 4385
imp 14629 89
all 14630
imp 14631 89
+ 4390 14626
= 17 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
imp 14640 89
imp 8474 14641
imp 14642 89
imp 14643 89
imp 261 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
+ 17 3768
* 208 17
+ 127 3733
= 14655 1
+ 3768 17
* 6 127
= 1 14658
= 14658 1
* 246 17
* 4464 127
= 14662 1
spec 3699 3768 3700
+ 3685 3768
+ 3661 3733
+ 1 3733
= 14666 14667
refl 14665
law 14669
subst 14668 3685 17 3722 14670
spec 4468 1 4469
spec 4467 17 14672
subst 14663 14665 14653 14671 14673
subst 14663 14653 14657 14664 14674
= 14658 3487
refl 14654
law 14677
subst 14676 208 246 11219 14678
subst 14660 14661 14657 14675 14679
subst 14659 14654 14657 14680 14678
subst 14656 14657 14654 14681 14664
+ 800 6383
= 184 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 1978
all 14688
all 14689
+ 281 4951
s 14691
* 14692 5
s 14693
= 775 14694
imp 14695 89
all 14696
imp 14697 89
* 1 14694
+ 14699 127
= 17 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
imp 14707 89
imp 14690 14708
imp 14709 89
imp 14710 89
imp 261 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
+ 5 64
* 208 5
= 13969 1
+ 64 5
= 1 14003
= 14003 1
* 246 5
= 13966 1
spec 13987 64 13988
+ 247 64
+ 1 5555
= 13971 14730
refl 14729
law 14732
subst 14731 247 5 8068 14733
spec 4467 5 14672
subst 14727 14729 14720 14734 14735
subst 14727 14720 14723 14728 14736
= 14003 3768
refl 14721
law 14739
subst 14738 208 246 11219 14740
subst 14725 14726 14723 14737 14741
subst 14724 14721 14723 14742 14740
subst 14722 14723 14721 14743 14728
= 184 6383
imp 14745 89
all 14746
imp 14747 89
imp 14748 1978
all 14749
all 14750
s 4951
* 14752 5
s 14753
= 775 14754
imp 14755 89
all 14756
imp 14757 89
* 1 14754
+ 14759 127
= 17 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14758 14765
imp 14766 89
imp 14767 89
imp 14751 14768
imp 14769 89
imp 14770 89
imp 261 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
= 2864 14694
imp 14780 89
all 14781
imp 14782 89
+ 14699 2862
= 17 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14783 14789
imp 14790 89
imp 14791 89
imp 14690 14792
imp 14793 89
imp 14794 89
imp 261 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14779 14803
+ 833 281
= 184 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 2580
all 14810
all 14811
+ 281 127
s 14813
+ 14814 1
+ 629 142
s 14816
* 14817 5
s 14818
= 14815 14819
imp 14820 89
all 14821
imp 14822 89
* 1 14819
+ 14824 14813
= 17 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14823 14830
imp 14831 89
imp 14832 89
imp 14812 14833
imp 14834 89
imp 14835 89
imp 261 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 8445 14844
all 14845
imp 793 3818
all 14847
all 14848
imp 14849 884
imp 14850 89
imp 14851 89
imp 261 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 8995 3818
all 14861
all 14862
= 2864 9002
imp 14864 89
all 14865
imp 14866 89
+ 9007 2862
= 17 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14867 14873
imp 14874 89
imp 14875 89
imp 14863 14876
imp 14877 89
imp 14878 89
imp 261 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14860 14887
all 14888
all 14889
imp 3599 14890
spec 2898 17 3458
spec 14891 5 14892
mp 2969 14893 3458
spec 14846 3768 14894
spec 14804 64 14895
mp 2939 14896 3458
subst 14719 14720 14721 14744 14897
subst 14652 14653 14654 14682 14898
intro 14899
gen 14900
mp 14545 14625 14901
intro 14902
gen 14903
gen 14904
mp 2943 14507 14905
intro 14906
imp 9255 1978
all 14908
all 14909
= 2864 9262
imp 14911 89
all 14912
imp 14913 89
+ 9267 2862
= 17 14915
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14914 14920
imp 14921 89
imp 14922 89
imp 14910 14923
imp 14924 89
imp 14925 89
imp 261 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 8861 14934
all 14935
imp 2895 14936
all 14937
imp 9304 880
all 14939
all 14940
= 2415 9311
imp 14942 89
all 14943
imp 14944 89
+ 9316 2413
= 17 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
imp 14953 89
imp 14941 14954
imp 14955 89
imp 14956 89
imp 261 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 8844 14965
all 14966
ind 2895
+ 800 0
= 184 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 1978
all 14974
all 14975
+ 281 0
s 14977
* 14978 5
s 14979
= 2864 14980
imp 14981 89
all 14982
imp 14983 89
* 1 14980
+ 14985 2862
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14984 14991
imp 14992 89
imp 14993 89
imp 14976 14994
imp 14995 89
imp 14996 89
imp 261 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 8402 334
imp 15006 89
imp 15007 89
imp 261 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 8413 3477
imp 15016 15017
imp 265 2580
all 15019
all 15020
imp 15021 8113
imp 15022 89
imp 15023 89
imp 261 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15021 1947
imp 15033 89
imp 15034 89
imp 261 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 119
imp 15032 15044
all 15045
spec 13360 0 13361
spec 15046 0 15047
spec 15018 1 15048
mp 8399 15049 8468
mp 8844 15050 3458
+ 9309 1
= 15052 4385
imp 15053 89
all 15054
imp 15055 89
+ 4390 9308
= 17 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15056 15062
imp 15063 89
imp 15064 89
imp 8474 15065
imp 15066 89
imp 15067 89
imp 261 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
= 1 3707
refl 3705
law 15078
subst 15077 3705 17 3711 15079
subst 3599 5 9434 9442 3458
subst 15076 17 3705 15080 15081
subst 15005 0 1 15051 15082
intro 15083
gen 15084
mp 14967 14968 15085
imp 2594 89
all 15087
imp 14860 89
all 15089
imp 15090 89
spec 974 127 3458
spec 15091 5 15092
+ 833 2058
= 184 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 2580
all 15099
all 15100
+ 2866 1
+ 629 673
s 15103
* 15104 5
s 15105
= 15102 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 2865
= 17 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
imp 15119 89
imp 15101 15120
imp 15121 89
imp 15122 89
imp 261 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 9455 2580
all 15132
all 15133
= 14815 9462
imp 15135 89
all 15136
imp 15137 89
+ 9467 14813
= 17 15139
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 15138 15144
imp 15145 89
imp 15146 89
imp 15134 15147
imp 15148 89
imp 15149 89
imp 261 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 13832 89
+ 2363 2626
= 184 15160
imp 15161 89
all 15162
imp 15163 89
imp 15164 3818
all 15165
all 15166
+ 8963 1
s 9251
* 15169 5
s 15170
= 15168 15171
imp 15172 89
all 15173
imp 15174 89
* 1 15171
+ 15176 8962
= 17 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15175 15182
imp 15183 89
imp 15184 89
imp 15167 15185
imp 15186 89
imp 15187 89
imp 261 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 13832 209
imp 15159 119
imp 15198 89
imp 15197 15199
imp 2062 2580
all 15201
all 15202
imp 15203 13547
imp 15204 89
imp 15205 89
imp 261 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 2630 3818
all 15215
all 15216
imp 15217 2750
imp 15218 89
imp 15219 89
imp 261 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 1922 13595
all 15229
imp 15230 2094
imp 15230 89
imp 15232 1056
imp 15233 89
imp 15231 15234
imp 15235 89
imp 15228 15236
imp 8701 15237
imp 3373 4049
all 15239
all 15240
imp 15241 4202
imp 15242 89
imp 15243 89
imp 261 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 13609 4049
all 15253
all 15254
imp 15255 13629
imp 15256 89
imp 15257 89
imp 261 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 871 13641
all 15267
imp 15268 2094
imp 15268 89
imp 15270 1056
imp 15271 89
imp 15269 15272
imp 15273 89
imp 15266 15274
imp 15252 15275
all 15276
imp 1965 4158
all 15278
all 15279
imp 15280 2040
imp 15281 89
imp 15282 89
imp 261 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 2062 4158
all 15292
all 15293
imp 15294 2082
imp 15295 89
imp 15296 89
imp 261 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 1969 2009
all 15306
imp 15307 2094
imp 15307 89
imp 15309 1056
imp 15310 89
imp 15308 15311
imp 15312 89
imp 15305 15313
imp 15291 15314
all 15315
all 15316
spec 2104 142 3458
spec 15317 17 15318
spec 15277 1 15319
spec 15238 5 15320
mp 2594 15321 3458
mp 15214 15322 3458
mp 15198 3458 3458
intro 15324
intro 15325
mp 15200 15323 15326
intro 15327
dne 15328
mp 15159 15329 3458
subst 1189 5 1 15330 4577
imp 622 3818
all 15332
all 15333
+ 14817 1
= 15335 4385
imp 15336 89
all 15337
imp 15338 89
+ 4390 14816
= 17 15340
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
imp 15339 15345
imp 15346 89
imp 15347 89
imp 15334 15348
imp 15349 89
imp 15350 89
imp 261 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
= 1 9787
subst 15360 9785 9789 9884 9882
subst 9791 9789 9785 15361 9856
imp 9606 3818
all 15363
all 15364
imp 15365 9626
imp 15366 89
imp 15367 89
imp 261 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
refl 128
law 15377
imp 285 9514
all 15379
imp 15380 89
imp 9570 3818
all 15382
all 15383
imp 15384 10184
imp 15385 89
imp 15386 89
imp 261 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 1922 9642
all 15396
imp 15397 89
imp 15398 15376
imp 15395 15399
imp 903 4049
all 15401
all 15402
imp 15403 923
imp 15404 89
imp 15405 89
imp 261 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 875 15414
imp 4780 15415
all 15416
spec 938 142 3458
spec 15417 148 15418
spec 15400 128 15419
mp 15158 15420 3458
imp 15380 13832
imp 13832 15380
imp 15423 89
imp 15422 15424
= 59 9958
imp 15426 89
all 15427
imp 15428 89
imp 15429 290
imp 1922 15430
all 15431
imp 15432 13756
imp 13756 15432
imp 15434 89
imp 15433 15435
imp 15436 89
spec 2824 142 3458
spec 15437 17 15438
mp 15422 3458 3458
intro 15440
intro 15441
mp 15425 15439 15442
intro 15443
dne 15444
mp 15380 15445 3458
mp 13832 3458 15446
intro 15447
mp 15381 15421 15448
subst 15376 128 128 15378 15449
subst 15359 9786 9785 15362 15450
subst 15196 1 5 15331 15451
mp 15131 3458 15452
intro 15453
mp 15197 3458 3458
intro 15455
intro 15456
mp 15200 15323 15457
intro 15458
dne 15459
mp 13832 15460 3458
subst 1189 5 208 15461 4577
+ 629 671
s 15463
+ 15464 1
= 15465 4385
imp 15466 89
all 15467
imp 15468 89
+ 4390 15463
= 17 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 15469 15475
imp 15476 89
imp 15477 89
imp 15334 15478
imp 15479 89
imp 15480 89
imp 261 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
s 128
+ 127 208
s 9823
= 15492 1
+ 51 3698
+ 142 6
= 1 15495
= 15495 1
+ 142 4464
= 15498 1
+ 51 9823
= 15500 246
spec 10077 1 10078
refl 9799
law 15503
subst 15501 128 3698 15502 15504
spec 10085 1 10091
subst 15499 9799 15494 15505 15506
= 15495 143
refl 15491
law 15509
subst 15508 208 246 11219 15510
subst 15497 9798 15494 15507 15511
subst 15496 15491 15494 15512 15510
+ 3698 51
+ 5 142
+ 15515 51
= 15516 1
+ 1 9859
+ 5 246
= 15519 11404
spec 34 1 3458
spec 33 51 15521
spec 15520 127 15522
+ 1 3702
+ 5 9808
= 15525 8
refl 15524
law 15527
subst 15526 3702 9859 10109 15528
+ 15515 1
= 15530 9802
spec 23 1 3458
spec 22 127 15532
spec 15531 51 15533
subst 15517 15524 15518 15529 15534
subst 15517 15518 15494 15523 15535
s 3698
= 1 15516
+ 3698 0
s 15539
+ 15515 0
s 15541
= 15542 208
add0 3698
law 15544
refl 15540
law 15546
subst 15543 15539 3698 15545 15547
addS 3698 0
law 15549
subst 15517 15540 15537 15548 15550
refl 15514
law 15552
subst 15538 15514 15537 15551 15553
= 15492 208
refl 15490
law 15556
subst 15555 128 3698 15502 15557
subst 15493 15537 15514 15554 15558
subst 15493 15514 15494 15536 15559
subst 15493 15494 15491 15513 15560
= 941 9612
imp 15562 89
all 15563
imp 15564 89
+ 9617 413
= 17 15566
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15565 15571
imp 15572 89
imp 15573 89
imp 15365 15574
imp 15575 89
imp 15576 89
imp 261 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15397 15585
imp 15395 15586
imp 15403 954
imp 15588 89
imp 15589 89
imp 261 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 873 15598
imp 4780 15599
all 15600
spec 969 142 3458
spec 15601 148 15602
spec 15587 128 15603
mp 15158 15604 3458
mp 15423 3458 3458
intro 15606
intro 15607
mp 15425 15439 15608
intro 15609
dne 15610
mp 13832 15611 3458
mp 15380 15605 15612
subst 15376 15490 15491 15561 15613
subst 15489 9786 9785 15362 15614
subst 15196 208 5 15462 15615
mp 15131 3458 15616
intro 15617
mp 15159 15454 15618
intro 15619
dne 15620
intro 15621
imp 8690 3588
imp 15623 89
imp 15624 89
imp 261 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
= 15168 9576
imp 15634 89
all 15635
imp 15636 89
+ 9581 8962
= 17 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15637 15643
imp 15644 89
imp 15645 89
imp 15384 15646
imp 15647 89
imp 15648 89
imp 261 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15633 15657
spec 15658 1 3458
mp 2594 15659 3458
mp 15158 15622 15660
mp 15131 3458 15661
intro 15662
gen 15663
mp 15088 15093 15664
intro 15665
dne 15666
intro 15667
gen 15668
intro 15669
gen 15670
mp 14938 15086 15671
intro 15672
gen 15673
gen 15674
mp 2899 14907 15675
intro 15676
= 59 2413
imp 15678 89
all 15679
imp 15680 89
imp 15681 290
imp 608 15682
spec 15683 1 3458
mp 289 15684 3458
= 70 9823
imp 15686 89
all 15687
imp 15688 89
imp 1046 15689
imp 10946 15690
spec 2810 1 3458
spec 2809 17 15692
spec 15691 5 15693
mp 289 15694 3458
mp 398 15695 3458
mp 2815 15685 15696
intro 15697
intro 15698
gen 15699
intro 15700
mp 2819 3458 15701
spec 896 1 3458
mp 289 15703 3458
imp 15689 1046
imp 10946 15705
spec 1358 1 3458
spec 1357 17 15707
spec 15706 5 15708
mp 289 15709 3458
mp 2815 15710 3458
mp 398 15704 15711
intro 15712
intro 15713
gen 15714
intro 15715
mp 2820 15702 15716
intro 15717
gen 15718
gen 15719
mp 2825 15677 15720
intro 15721
= 1379 1493
imp 15723 89
all 15724
imp 15725 89
= 1462 2413
imp 15727 89
all 15728
imp 15729 89
* 142 8
= 15731 1493
spec 15728 8 3458
* 479 18
= 15734 1
+ 1377 1379
+ 4131 1459
= 15737 1
= 1471 143
refl 1389
law 15740
subst 15739 1379 17 3458 15741
+ 1 1459
= 15737 15743
refl 15736
law 15745
subst 15744 1377 127 3458 15746
subst 15738 1389 1493 15742 15747
* 479 25
+ 4131 1462
= 15749 15750
* 281 8
+ 1617 1619
= 15752 15753
all 15754
spec 74 142 3458
spec 15755 5 15756
spec 15751 1 15757
subst 15735 15736 1493 15748 15758
mp 15732 15733 15759
intro 15760
mp 15730 3458 15761
intro 15762
gen 15763
mp 12596 3458 15764
intro 15765
dne 15766
mp 15726 3458 15767
intro 15768
gen 15769
mp 371 3458 15770
intro 15771
dne 15772
intro 15773
intro 15774
gen 15775
gen 15776
gen 15777
mp 2811 15722 15778
intro 15779
* 833 2058
= 184 15781
imp 15782 89
all 15783
imp 15784 89
imp 15785 2377
all 15786
all 15787
* 629 673
s 15789
* 15790 5
s 15791
= 672 15792
imp 15793 89
all 15794
imp 15795 89
* 1 15792
+ 15797 142
= 17 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15796 15803
imp 15804 89
imp 15805 89
imp 15788 15806
imp 15807 89
imp 15808 89
imp 261 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15785 1978
all 15818
all 15819
= 2415 15792
imp 15821 89
all 15822
imp 15823 89
+ 15797 2413
= 17 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15824 15830
imp 15831 89
imp 15832 89
imp 15820 15833
imp 15834 89
imp 15835 89
imp 261 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 2093 15844
imp 15817 15845
all 15846
all 15847
imp 2443 15848
all 15849
* 800 0
= 184 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 2988
all 15856
all 15857
* 281 0
s 15859
* 15860 5
s 15861
= 672 15862
imp 15863 89
all 15864
imp 15865 89
* 1 15862
+ 15867 142
= 17 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 15866 15873
imp 15874 89
imp 15875 89
imp 15858 15876
imp 15877 89
imp 15878 89
imp 261 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15855 880
all 15888
all 15889
= 2415 15862
imp 15891 89
all 15892
imp 15893 89
+ 15867 2413
= 17 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15894 15900
imp 15901 89
imp 15902 89
imp 15890 15903
imp 15904 89
imp 15905 89
imp 261 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 8844 15914
imp 15887 15915
all 15916
all 15917
ind 2443
imp 13561 2040
imp 15920 89
imp 15921 89
imp 261 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
= 2415 1983
imp 15931 89
all 15932
imp 15933 89
+ 1988 2413
= 17 15935
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 15934 15940
imp 15941 89
imp 15942 89
imp 1981 15943
imp 15944 89
imp 15945 89
imp 261 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 8413 15954
imp 15930 15955
all 15956
all 15957
* 5 0
* 17 0
= 1 15960
mul0 5
law 15962
refl 15959
law 15964
subst 15961 15959 0 15963 15965
= 1 18
= 13 5
imp 13471 8113
imp 15969 89
imp 15970 89
imp 261 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 265 2377
all 15980
all 15981
imp 15982 1947
imp 15983 89
imp 15984 89
imp 261 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15993 206
spec 1960 463 3458
spec 15994 5 15995
mp 15979 15996 3458
subst 1189 5 0 15997 4577
spec 3 1 3458
subst 15968 0 5 15998 15999
refl 8
law 16001
subst 15967 8 1 16000 16002
subst 8413 1 8 16003 3458
intro 16004
intro 16005
gen 16006
gen 16007
subst 15958 0 15959 15966 16008
mp 15918 15919 16009
= 127 208
imp 16011 89
all 16012
spec 213 17 3458
spec 4904 17 4905
mp 1305 16015 4907
mp 2350 3458 3458
intro 16017
intro 16018
mp 2355 3458 16019
intro 16020
dne 16021
mp 2350 16016 16022
mp 604 3506 16023
mp 3503 16024 3606
intro 16025
mp 2237 16014 16026
* 2363 2626
= 184 16028
imp 16029 89
all 16030
imp 16031 89
imp 16032 2537
all 16033
all 16034
* 800 899
s 16036
* 16037 5
s 16038
= 672 16039
imp 16040 89
all 16041
imp 16042 89
* 1 16039
+ 16044 142
= 17 16045
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 16043 16050
imp 16051 89
imp 16052 89
imp 16035 16053
imp 16054 89
imp 16055 89
imp 261 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16032 2580
all 16065
all 16066
= 2415 16039
imp 16068 89
all 16069
imp 16070 89
+ 16044 2413
= 17 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16071 16077
imp 16078 89
imp 16079 89
imp 16067 16080
imp 16081 89
imp 16082 89
imp 261 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 2761 16091
imp 16064 16092
all 16093
all 16094
imp 1965 4808
all 16096
all 16097
imp 16098 2040
imp 16099 89
imp 16100 89
imp 261 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 8704 15943
imp 16110 89
imp 16111 89
imp 261 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 13640 16120
imp 16109 16121
all 16122
all 16123
+ 163 208
* 127 6
+ 3768 6
* 1 183
= 16127 16128
subst 2948 127 208 3458 3872
+ 14003 6
= 16131 1
+ 1 14723
+ 51 16133
* 208 6
* 6 183
= 1 16136
= 16136 1
* 246 4464
* 4464 3694
= 16140 1
+ 1 64
+ 4464 16142
+ 5 5555
+ 3694 16144
= 16145 1
+ 5 16142
+ 51 16147
+ 17 16144
+ 51 16149
= 16150 246
= 16149 1
+ 1 14720
+ 5 13969
= 16154 8
refl 16153
law 16156
subst 16155 14720 14723 14728 16157
+ 127 8
+ 5 128
= 16159 16160
all 16161
spec 34 5 3458
spec 16162 1 16163
spec 32 64 16164
subst 16152 16153 16133 16158 16165
refl 16148
law 16167
subst 16151 16147 16133 16166 16168
+ 3694 1
+ 51 25
= 16170 16171
spec 11406 5 11407
spec 16172 16142 16173
subst 16146 16148 16134 16169 16174
* 51 4464
* 1 4464
+ 16176 16177
* 51 3694
* 5 3694
+ 16179 16180
= 16181 1
+ 4464 16177
+ 3694 16180
= 16184 16170
= 16180 1
+ 52 64
+ 10956 5555
= 16188 14730
refl 16187
law 16190
subst 16189 52 1 11009 16191
* 5 246
+ 10956 59
= 16193 16194
spec 74 1 3458
spec 73 51 16196
spec 16195 5 16197
subst 16186 16187 16142 16192 16198
refl 16183
law 16200
subst 16185 16177 16142 16199 16201
+ 1 16180
= 16181 16203
= 16179 1
+ 982 247
+ 982 3685
= 16207 1
+ 51 247
+ 51 3685
= 16210 246
refl 16209
law 16212
subst 16211 247 5 8068 16213
+ 1 3685
= 16207 16215
refl 16206
law 16217
subst 16216 982 51 8556 16218
subst 16208 16209 4464 16214 16219
spec 8568 5 8574
subst 16205 16206 4464 16220 16221
refl 16178
law 16223
subst 16204 16176 4464 16222 16224
subst 16182 16183 16143 16202 16225
spec 4467 4464 14672
subst 16141 16178 16143 16226 16227
subst 16141 16143 16134 16175 16228
* 246 6
* 4464 183
= 16231 4465
refl 16230
law 16233
subst 16232 6 4464 14002 16234
= 16136 16128
refl 16135
law 16237
subst 16236 208 246 11219 16238
subst 16138 16230 16139 16235 16239
subst 16138 16139 16134 16229 16240
subst 16137 16135 16134 16241 16238
+ 14723 246
+ 13949 4464
= 16244 1
+ 51 13
+ 64 16246
+ 51 14163
+ 5555 16248
= 16249 1
+ 64 13
+ 51 16251
+ 5555 14163
+ 51 16253
= 16254 246
+ 5555 8
+ 5 5556
= 16256 16257
+ 2270 8
+ 5 5569
= 16259 16260
all 16261
spec 34 64 3458
spec 16262 1 16263
spec 16258 5 16264
refl 16252
law 16266
subst 16255 16251 16133 16265 16267
+ 5555 246
+ 51 5556
= 16269 16270
spec 16262 51 16263
spec 16271 13 16272
subst 16250 16252 16134 16268 16273
+ 64 15519
+ 17 4464
+ 5555 16276
= 16277 5556
= 16276 1
+ 51 18
= 16280 246
spec 13987 1 13988
refl 11404
law 16283
subst 16281 8 13 16282 16284
+ 17 246
= 16286 16171
spec 16162 51 16163
spec 16287 1 16288
subst 16279 11404 16246 16285 16289
refl 16275
law 16291
subst 16278 15519 16246 16290 16292
+ 13949 1
+ 5555 25
= 16294 16295
+ 2270 5
+ 16297 1
= 16298 16259
all 16299
spec 23 64 3458
spec 16300 5 16301
spec 16296 246 16302
subst 16245 16275 16247 16293 16303
subst 16245 16247 16134 16274 16304
+ 14723 208
+ 13949 6
= 16307 16294
refl 16306
law 16309
subst 16308 208 246 11219 16310
+ 1 6
= 16131 16312
+ 14721 208
refl 16314
law 16315
subst 16313 14721 14723 14742 16316
subst 16132 16306 16243 16311 16317
subst 16132 16243 16134 16305 16318
subst 16132 16134 16135 16242 16319
subst 16129 208 127 16130 16320
+ 4682 2058
= 184 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 4808
all 16327
all 16328
+ 2358 673
s 16330
* 16331 5
s 16332
= 672 16333
imp 16334 89
all 16335
imp 16336 89
* 1 16333
+ 16338 142
= 17 16339
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
imp 16337 16344
imp 16345 89
imp 16346 89
imp 16329 16347
imp 16348 89
imp 16349 89
imp 261 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16326 3818
all 16359
all 16360
= 2415 16333
imp 16362 89
all 16363
imp 16364 89
+ 16338 2413
= 17 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
imp 16373 89
imp 16361 16374
imp 16375 89
imp 16376 89
imp 261 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 13640 16385
imp 16358 16386
all 16387
all 16388
imp 1414 16389
imp 4681 2537
all 16391
all 16392
= 672 4701
imp 16394 89
all 16395
imp 16396 89
+ 4706 142
= 17 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16397 16403
imp 16404 89
imp 16405 89
imp 16393 16406
imp 16407 89
imp 16408 89
imp 261 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 4681 2580
all 16418
all 16419
= 2415 4701
imp 16421 89
all 16422
imp 16423 89
+ 4706 2413
= 17 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16424 16430
imp 16431 89
imp 16432 89
imp 16420 16433
imp 16434 89
imp 16435 89
imp 261 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 9384 16444
imp 16417 16445
all 16446
all 16447
= 7 281
imp 16449 89
all 16450
imp 16451 89
* 4036 800
+ 16453 2058
= 184 16454
imp 16455 89
all 16456
imp 16457 89
imp 16458 4855
all 16459
all 16460
* 2363 281
+ 16462 673
s 16463
* 16464 5
s 16465
= 672 16466
imp 16467 89
all 16468
imp 16469 89
* 1 16466
+ 16471 142
= 17 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16470 16477
imp 16478 89
imp 16479 89
imp 16461 16480
imp 16481 89
imp 16482 89
imp 261 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 2630 4049
all 16492
all 16493
imp 16494 2750
imp 16495 89
imp 16496 89
imp 261 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16458 4049
all 16506
all 16507
= 2415 16466
imp 16509 89
all 16510
imp 16511 89
+ 16471 2413
= 17 16513
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 16512 16518
imp 16519 89
imp 16520 89
imp 16508 16521
imp 16522 89
imp 16523 89
imp 261 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16505 16532
imp 16491 16533
all 16534
all 16535
imp 16452 16536
all 16537
imp 14342 16538
imp 14009 16539
imp 11121 16540
imp 12606 89
= 7 629
imp 16543 89
all 16544
imp 16545 89
+ 4317 2058
= 184 16547
imp 16548 89
all 16549
imp 16550 89
* 4272 2363
= 59 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 291
all 16557
imp 16558 311
imp 16558 89
imp 16560 325
imp 16561 89
imp 16559 16562
imp 16563 89
imp 280 16564
imp 16551 16565
all 16566
all 16567
+ 4339 673
s 16569
* 16570 5
s 16571
= 672 16572
imp 16573 89
all 16574
imp 16575 89
* 1 16572
+ 16577 142
= 17 16578
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 16576 16583
imp 16584 89
imp 16585 89
imp 16568 16586
imp 16587 89
imp 16588 89
imp 261 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16551 2580
all 16598
all 16599
= 2415 16572
imp 16601 89
all 16602
imp 16603 89
+ 16577 2413
= 17 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16604 16610
imp 16611 89
imp 16612 89
imp 16600 16613
imp 16614 89
imp 16615 89
imp 261 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 2761 16624
imp 16597 16625
all 16626
all 16627
imp 16546 16628
all 16629
imp 14415 16630
imp 16542 16631
imp 14010 16632
all 16633
spec 2799 127 3458
spec 16634 17 16635
spec 16541 5 16636
mp 2954 16637 3458
mp 2955 16638 3458
mp 16448 16639 3458
spec 16390 1 16640
spec 6560 127 6561
mp 3030 16642 16130
mp 1235 16641 16643
subst 16124 16125 16126 16321 16644
mp 16095 3458 16645
intro 16646
gen 16647
mp 16013 16027 16648
intro 16649
dne 16650
intro 16651
gen 16652
mp 15850 16010 16653
intro 16654
intro 16655
gen 16656
gen 16657
mp 2806 15780 16658
intro 16659
= 295 142
imp 16661 89
all 16662
imp 16663 89
+ 2699 13613
= 184 16665
imp 16666 89
all 16667
imp 16668 89
imp 16669 2537
all 16670
all 16671
+ 2708 2066
s 16673
* 16674 5
s 16675
= 672 16676
imp 16677 89
all 16678
imp 16679 89
* 1 16676
+ 16681 142
= 17 16682
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 16680 16687
imp 16688 89
imp 16689 89
imp 16672 16690
imp 16691 89
imp 16692 89
imp 261 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16669 2580
all 16702
all 16703
= 2415 16676
imp 16705 89
all 16706
imp 16707 89
+ 16681 2413
= 17 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16708 16714
imp 16715 89
imp 16716 89
imp 16704 16717
imp 16718 89
imp 16719 89
imp 261 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 2761 16728
imp 16701 16729
all 16730
all 16731
imp 16664 16732
imp 2793 16733
all 16734
+ 2358 51
= 184 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 2377
all 16741
all 16742
+ 2381 51
s 16744
* 16745 5
s 16746
= 672 16747
imp 16748 89
all 16749
imp 16750 89
* 1 16747
+ 16752 142
= 17 16753
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 16751 16758
imp 16759 89
imp 16760 89
imp 16743 16761
imp 16762 89
imp 16763 89
imp 261 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16740 1978
all 16773
all 16774
= 2415 16747
imp 16776 89
all 16777
imp 16778 89
+ 16752 2413
= 17 16780
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 16779 16785
imp 16786 89
imp 16787 89
imp 16775 16788
imp 16789 89
imp 16790 89
imp 261 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 2093 16799
imp 16772 16800
all 16801
all 16802
imp 604 16803
ind 2793
imp 1965 2537
all 16806
all 16807
imp 16808 2040
imp 16809 89
imp 16810 89
imp 261 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 2583 15943
imp 16820 89
imp 16821 89
imp 261 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 2761 16830
imp 16819 16831
all 16832
all 16833
+ 70 51
s 163
= 16836 1
+ 51 3768
+ 163 51
= 1 16839
= 16839 1
+ 3768 51
= 3734 14667
spec 15 3768 3458
spec 16843 51 16844
= 16839 10245
refl 16835
law 16847
subst 16846 70 3768 3895 16848
subst 16841 16842 16838 16845 16849
subst 16840 16835 16838 16850 16848
s 3768
+ 3733 51
= 1 16853
= 16853 1
+ 3768 0
s 16856
+ 3733 0
s 16858
= 16859 208
add0 3768
law 16861
refl 16857
law 16863
subst 16860 16856 3768 16862 16864
addS 3768 0
law 16866
subst 16855 16857 16852 16865 16867
refl 16842
law 16869
subst 16854 16842 16852 16868 16870
= 16836 208
refl 517
law 16873
subst 16872 70 3768 3895 16874
subst 16837 16852 16842 16871 16875
subst 16837 16842 16838 16845 16876
subst 16837 16838 16835 16851 16877
imp 3982 2537
all 16879
all 16880
= 672 4003
imp 16882 89
all 16883
imp 16884 89
+ 4008 142
= 17 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16885 16891
imp 16892 89
imp 16893 89
imp 16881 16894
imp 16895 89
imp 16896 89
imp 261 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 3982 2580
all 16906
all 16907
= 2415 4003
imp 16909 89
all 16910
imp 16911 89
+ 4008 2413
= 17 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16912 16918
imp 16919 89
imp 16920 89
imp 16908 16921
imp 16922 89
imp 16923 89
imp 261 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 2594 16932
imp 16905 16933
all 16934
all 16935
= 184 4235
imp 16937 89
all 16938
imp 16939 89
imp 16940 2537
all 16941
all 16942
s 4001
* 16944 5
s 16945
= 672 16946
imp 16947 89
all 16948
imp 16949 89
* 1 16946
+ 16951 142
= 17 16952
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 16950 16957
imp 16958 89
imp 16959 89
imp 16943 16960
imp 16961 89
imp 16962 89
imp 261 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 15203 2082
imp 16972 89
imp 16973 89
imp 261 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16940 2580
all 16983
all 16984
= 2415 16946
imp 16986 89
all 16987
imp 16988 89
+ 16951 2413
= 17 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
imp 16997 89
imp 16985 16998
imp 16999 89
imp 17000 89
imp 261 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 16982 17009
imp 16971 17010
all 17011
all 17012
imp 16936 17013
imp 2955 17014
imp 2954 17015
imp 13222 89
imp 14279 4099
all 17018
all 17019
imp 17020 14300
imp 17021 89
imp 17022 89
imp 261 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 14279 1978
all 17032
all 17033
imp 17034 14327
imp 17035 89
imp 17036 89
imp 261 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 2008 17045
imp 17031 17046
all 17047
all 17048
s 14275
= 184 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 4099
all 17055
all 17056
s 14284
* 17058 5
s 17059
= 672 17060
imp 17061 89
all 17062
imp 17063 89
* 1 17060
+ 17065 142
= 17 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17064 17071
imp 17072 89
imp 17073 89
imp 17057 17074
imp 17075 89
imp 17076 89
imp 261 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17054 1978
all 17086
all 17087
= 2415 17060
imp 17089 89
all 17090
imp 17091 89
+ 17065 2413
= 17 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17092 17098
imp 17099 89
imp 17100 89
imp 17088 17101
imp 17102 89
imp 17103 89
imp 261 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 2093 17112
imp 17085 17113
all 17114
all 17115
imp 17049 17116
imp 17017 17117
imp 11121 17118
all 17119
spec 2515 17 3458
spec 17120 5 17121
spec 17016 1 17122
mp 2356 17123 3458
mp 2357 17124 3458
mp 2443 17125 3458
subst 16834 517 16835 16878 17126
intro 17127
mp 16804 16805 17128
s 16125
s 208
+ 163 17131
+ 161 6
s 17133
= 17134 1
+ 51 14667
+ 51 17136
+ 161 294
= 1 17138
= 17138 1
+ 3733 11401
+ 51 4464
+ 2265 17142
= 17143 1
+ 3733 246
+ 51 17145
+ 2265 4464
+ 51 17147
= 17148 246
= 17147 1
+ 51 3734
+ 2265 5
+ 51 17152
= 17153 246
+ 1 2265
= 3747 17155
spec 15 3733 3458
spec 17156 1 17157
refl 17151
law 17159
subst 17154 3734 14667 17158 17160
+ 2265 246
+ 51 3747
= 17162 17163
+ 2911 8
+ 5 5592
= 17165 17166
all 17167
spec 34 3733 3458
spec 17168 51 17169
spec 17164 1 17170
subst 17150 17151 17136 17161 17171
refl 17146
law 17173
subst 17149 17145 17136 17172 17174
spec 17164 246 17170
subst 17144 17146 17137 17175 17176
+ 3733 17131
+ 2265 294
= 17179 3747
= 294 1
+ 246 51
+ 4464 51
= 17183 1
+ 51 10245
+ 51 11201
= 17186 246
refl 17185
law 17188
subst 17187 10245 246 11200 17189
spec 11406 1 11407
spec 11405 51 17191
subst 17184 17185 11401 17190 17192
s 246
= 1 17183
+ 246 0
s 17196
+ 4464 0
s 17198
= 17199 208
add0 246
law 17201
refl 17197
law 17203
subst 17200 17196 246 17202 17204
addS 246 0
law 17206
subst 17184 17197 17194 17205 17207
refl 17182
law 17209
subst 17195 17182 17194 17208 17210
= 294 208
refl 17131
law 17213
subst 17212 208 246 11219 17214
subst 17181 17194 17182 17211 17215
subst 17181 17182 11401 17193 17216
refl 17178
law 17218
subst 17180 17131 11401 17217 17219
+ 1 294
= 17138 17221
spec 3493 5 3494
refl 17132
law 17224
subst 17222 163 3733 17223 17225
subst 17140 17178 17141 17220 17226
subst 17140 17141 17137 17177 17227
subst 17139 17132 17137 17228 17225
+ 17136 51
+ 5 2265
+ 51 17231
+ 17232 51
= 17233 1
+ 14667 51
+ 51 17235
+ 17231 51
+ 51 17237
= 17238 246
= 17237 1
+ 51 3733
+ 1 17241
spec 15520 3733 15522
+ 1 16853
+ 2265 51
+ 5 17245
= 17246 8
spec 17156 51 17157
refl 17244
law 17249
subst 17247 16853 17241 17248 17250
+ 17231 1
+ 5 3747
= 17252 17253
spec 22 3733 15532
spec 17254 51 17255
subst 17240 17244 17242 17251 17256
subst 17240 17242 17136 17243 17257
refl 17236
law 17259
subst 17239 17235 17136 17258 17260
+ 17232 1
+ 51 17252
= 17262 17263
spec 11406 14667 11407
spec 17264 51 17265
subst 17234 17236 17137 17261 17266
s 17136
= 1 17233
+ 17136 0
s 17270
+ 17232 0
s 17272
= 17273 208
add0 17136
law 17275
refl 17271
law 17277
subst 17274 17270 17136 17276 17278
addS 17136 0
law 17280
subst 17234 17271 17268 17279 17281
refl 17230
law 17283
subst 17269 17230 17268 17282 17284
= 17134 208
= 17133 1
+ 3733 208
+ 2265 6
= 17289 3747
refl 17288
law 17291
subst 17290 208 246 11219 17292
= 17133 16312
refl 16125
law 17295
subst 17294 163 3733 17223 17296
subst 17287 17288 17145 17293 17297
subst 17287 17145 17136 17172 17298
refl 17130
law 17300
subst 17286 16125 17136 17299 17301
subst 17135 17268 17230 17285 17302
subst 17135 17230 17137 17267 17303
subst 17135 17137 17132 17229 17304
+ 13145 183
= 59 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 290
imp 483 17311
all 17312
+ 12528 413
= 59 17314
imp 17315 89
all 17316
imp 17317 89
imp 17318 290
imp 285 17319
all 17320
+ 4682 2626
= 184 17322
imp 17323 89
all 17324
imp 17325 89
imp 17326 4808
all 17327
all 17328
+ 2358 899
s 17330
* 17331 5
s 17332
= 672 17333
imp 17334 89
all 17335
imp 17336 89
* 1 17333
+ 17338 142
= 17 17339
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 17337 17344
imp 17345 89
imp 17346 89
imp 17329 17347
imp 17348 89
imp 17349 89
imp 261 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17326 3818
all 17359
all 17360
= 2415 17333
imp 17362 89
all 17363
imp 17364 89
+ 17338 2413
= 17 17366
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
imp 17365 17371
imp 17372 89
imp 17373 89
imp 17361 17374
imp 17375 89
imp 17376 89
imp 261 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 8715 17385
imp 17358 17386
all 17387
all 17388
s 17322
= 184 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 4808
all 17395
all 17396
s 17331
* 17398 5
s 17399
= 672 17400
imp 17401 89
all 17402
imp 17403 89
* 1 17400
+ 17405 142
= 17 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
imp 17404 17411
imp 17412 89
imp 17413 89
imp 17397 17414
imp 17415 89
imp 17416 89
imp 261 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17394 3818
all 17426
all 17427
= 2415 17400
imp 17429 89
all 17430
imp 17431 89
+ 17405 2413
= 17 17433
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
imp 17432 17438
imp 17439 89
imp 17440 89
imp 17428 17441
imp 17442 89
imp 17443 89
imp 261 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 8715 17452
imp 17425 17453
all 17454
all 17455
imp 17389 17456
imp 17321 17457
imp 2522 4855
all 17459
all 17460
imp 17461 2556
imp 17462 89
imp 17463 89
imp 261 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 2522 4049
all 17473
all 17474
imp 17475 2610
imp 17476 89
imp 17477 89
imp 261 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 8004 17486
imp 17472 17487
all 17488
all 17489
imp 2630 4855
all 17491
all 17492
imp 17493 2650
imp 17494 89
imp 17495 89
imp 261 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 16494 2677
imp 17505 89
imp 17506 89
imp 261 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 8004 17515
imp 17504 17516
all 17517
all 17518
imp 17490 17519
imp 1924 17520
all 17521
imp 2522 16565
all 17523
all 17524
imp 17525 2556
imp 17526 89
imp 17527 89
imp 261 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 2622
all 17537
all 17538
imp 2630 16565
all 17540
all 17541
imp 17542 2650
imp 17543 89
imp 17544 89
imp 261 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 2689
all 17554
all 17555
imp 17539 17556
imp 873 17557
all 17558
all 17559
spec 2697 127 3458
spec 17560 17 17561
spec 17522 16125 17562
spec 17458 6 17563
= 1462 17306
imp 17565 89
all 17566
imp 17567 89
+ 296 1
= 17569 183
imp 17570 89
all 17571
imp 17572 89
spec 196 6 3458
= 9073 183
imp 17575 89
all 17576
imp 17577 89
= 17569 479
imp 17579 89
all 17580
imp 17581 89
= 941 281
imp 17583 89
all 17584
imp 17585 89
= 941 5
imp 17587 89
all 17588
imp 17589 89
imp 10011 17590
imp 17586 17591
+ 907 1
= 17593 17
imp 17594 89
all 17595
imp 17596 89
= 17593 5
imp 17598 89
all 17599
imp 17600 89
imp 123 17601
imp 17597 17602
all 17603
spec 140 294 3458
spec 17604 142 17605
spec 17592 6 17606
mp 17582 17607 3458
= 6 0
imp 17609 89
= 1462 183
imp 17611 89
all 17612
imp 17613 89
= 1619 5
imp 17615 89
all 17616
imp 17617 89
imp 207 10011
imp 17618 17619
spec 1135 142 3458
spec 17620 6 17621
= 1462 13145
imp 17623 89
all 17624
imp 17625 89
= 1619 12528
imp 17627 89
all 17628
imp 17629 89
+ 12528 5
= 1619 17631
imp 17632 89
all 17633
imp 17634 89
imp 17635 17618
imp 17630 17636
= 6374 18
imp 17638 89
all 17639
imp 17640 89
imp 17641 12992
imp 13884 17642
all 17643
spec 1358 142 3458
spec 17644 161 17645
spec 17637 6 17646
= 161 161
spec 17624 17 3458
refl 161
law 17650
mp 17648 17649 17651
intro 17652
mp 17626 17647 17653
mp 17568 17654 3458
mp 17614 17622 17655
nz 5
law 17657
mp 17610 17656 17658
mp 17578 17608 17659
mp 17573 17574 17660
intro 17661
mp 11118 3458 3458
intro 17663
intro 17664
mp 11120 3458 17665
intro 17666
dne 17667
spec 11117 1 17668
mp 483 17669 3458
mp 1055 17670 3458
subst 17318 1 142 17671 3458
mp 17568 17662 17672
intro 17673
dne 17674
intro 17675
intro 17676
gen 17677
mp 17313 17564 17678
= 7 294
imp 17680 89
all 17681
imp 17682 89
= 184 296
imp 17684 89
all 17685
imp 17686 89
= 17569 5
imp 17688 89
all 17689
imp 17690 89
imp 17691 201
imp 17687 17692
spec 4640 17131 4641
spec 17693 127 17694
spec 189 208 10058
mp 117 17696 6557
mp 17683 17695 17697
mp 16664 17698 3458
mp 1235 3458 17699
mp 2792 17679 17700
subst 16124 17130 17132 17305 17701
intro 17702
intro 17703
gen 17704
mp 16735 17129 17705
intro 17706
intro 17707
intro 17708
gen 17709
gen 17710
gen 17711
mp 2800 16660 17712
intro 17713
imp 3373 4808
all 17715
all 17716
imp 17717 3527
imp 17718 89
imp 17719 89
imp 261 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
spec 4872 127 4874
= 10048 13615
imp 17732 89
all 17733
imp 17734 89
+ 13620 9906
= 17 17736
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 17735 17741
imp 17742 89
imp 17743 89
imp 13612 17744
imp 17745 89
imp 17746 89
imp 261 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
= 14097 3379
imp 17756 89
all 17757
imp 17758 89
+ 3384 10101
= 17 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17759 17765
imp 17766 89
imp 17767 89
imp 9090 17768
imp 17769 89
imp 17770 89
imp 261 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
= 184 4162
imp 17780 89
all 17781
imp 17782 89
imp 17783 4049
all 17784
all 17785
s 2626
* 17787 5
s 17788
= 775 17789
imp 17790 89
all 17791
imp 17792 89
* 1 17789
+ 17794 127
= 17 17795
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
imp 17793 17800
imp 17801 89
imp 17802 89
imp 17786 17803
imp 17804 89
imp 17805 89
imp 261 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
= 14163 42
imp 13442 13641
all 17816
imp 17817 89
= 17 208
imp 17817 17819
imp 17818 1421
imp 17821 89
imp 17820 17822
imp 13609 4808
all 17824
all 17825
= 3377 13615
imp 17827 89
all 17828
imp 17829 89
+ 13620 479
= 17 17831
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 17830 17836
imp 17837 89
imp 17838 89
imp 17826 17839
imp 17840 89
imp 17841 89
imp 261 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 3805 4855
all 17851
all 17852
imp 17853 4557
imp 17854 89
imp 17855 89
imp 261 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17783 4855
all 17865
all 17866
imp 17867 17803
imp 17868 89
imp 17869 89
imp 261 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 1922 290
imp 2979 17879
all 17880
imp 17881 2094
imp 17881 89
imp 17883 1056
imp 17884 89
imp 17882 17885
imp 17886 89
imp 17878 17887
imp 17864 17888
imp 4035 5009
all 17890
all 17891
imp 17892 7085
imp 17893 89
imp 17894 89
imp 261 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
= 184 4289
imp 17904 89
all 17905
imp 17906 89
imp 17907 5009
all 17908
all 17909
s 4054
* 17911 5
s 17912
= 775 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 127
= 17 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
imp 17926 89
imp 17910 17927
imp 17928 89
imp 17929 89
imp 261 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 871 290
imp 2368 17939
all 17940
imp 17941 2094
imp 17941 89
imp 17943 1056
imp 17944 89
imp 17942 17945
imp 17946 89
imp 17938 17947
imp 17903 17948
all 17949
imp 1965 5085
all 17951
all 17952
imp 17953 2040
imp 17954 89
imp 17955 89
imp 261 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 2062 5085
all 17965
all 17966
imp 17967 2082
imp 17968 89
imp 17969 89
imp 261 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 2528 2009
all 17979
imp 17980 2094
imp 17980 89
imp 17982 1056
imp 17983 89
imp 17981 17984
imp 17985 89
imp 17978 17986
imp 17964 17987
all 17988
all 17989
spec 2104 2992 3458
spec 17990 142 17991
spec 17950 1 17992
spec 17889 17 17993
mp 17728 17994 3458
mp 17850 17995 3458
mp 17821 3458 3458
intro 17997
intro 17998
mp 17823 17996 17999
intro 18000
dne 18001
= 1619 3412
imp 18003 89
all 18004
imp 18005 89
= 6374 2970
imp 18007 89
all 18008
imp 18009 89
imp 2979 2106
all 18011
imp 18012 13854
imp 18010 18013
= 4881 17
imp 18015 89
all 18016
imp 18017 89
imp 1969 2106
all 18019
imp 2108 18020
imp 18018 18021
all 18022
spec 2114 479 3458
spec 18023 2992 18024
spec 18014 142 18025
= 7789 2992
spec 18004 281 3458
= 1 3412
refl 2992
law 18030
subst 18029 2992 7789 7827 18031
mp 18027 18028 18032
intro 18033
mp 18006 18026 18034
mp 17817 18035 3458
mp 13643 3458 18036
intro 18037
mp 17818 18002 18038
subst 1263 17 1 18039 3562
refl 13
law 18041
subst 17815 1 17 18040 18042
imp 871 17879
all 18044
imp 18045 89
imp 18046 17814
imp 9115 18047
imp 903 4158
all 18049
all 18050
imp 18051 923
imp 18052 89
imp 18053 89
imp 261 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 1973 18062
imp 9170 18063
all 18064
spec 938 479 3458
spec 18065 142 18066
spec 18048 13 18067
mp 17779 18068 3458
mp 13645 18069 3458
subst 17814 13 18 18043 18070
mp 17755 3458 18071
intro 18072
s 13
s 14163
= 18075 42
mp 17820 3458 3458
intro 18077
intro 18078
mp 17823 17996 18079
intro 18080
dne 18081
imp 15268 13645
imp 18083 89
imp 17817 18084
imp 18084 17817
imp 18086 89
imp 18085 18087
imp 13854 89
imp 18020 18089
imp 18090 89
imp 18012 18091
imp 18091 18012
imp 18093 89
imp 18092 18094
imp 18095 89
= 59 6501
imp 18097 89
all 18098
imp 18099 89
imp 18100 2106
all 18101
imp 2571 2106
all 18103
imp 18104 2336
imp 18105 89
imp 18102 18106
imp 18106 18102
imp 18108 89
imp 18107 18109
imp 18110 89
all 18111
spec 2345 281 3458
spec 18112 479 18113
spec 18096 142 18114
mp 18086 3458 3458
intro 18116
intro 18117
mp 18088 18115 18118
intro 18119
dne 18120
mp 15268 3458 3458
mp 13643 18122 3458
intro 18123
mp 18084 18121 18124
mp 17817 18082 18125
subst 1263 17 208 18126 3562
= 18075 1
+ 208 5
+ 6 17
= 1 18130
= 18130 1
+ 246 5
spec 11405 5 17191
= 18130 42
refl 18129
law 18136
subst 18135 208 246 11219 18137
subst 18132 18133 16246 18134 18138
subst 18131 18129 16246 18139 18137
+ 13 51
+ 14163 51
= 18142 1
+ 1 4464
spec 15520 5 15522
+ 1 11201
+ 5 3697
= 18147 8
refl 18146
law 18149
subst 18148 11201 4464 13989 18150
+ 14163 1
= 18152 31
spec 22 5 15532
spec 18153 51 18154
subst 18143 18146 18144 18151 18155
subst 18143 18144 16246 18145 18156
= 1 18142
+ 13 0
s 18159
+ 14163 0
s 18161
= 18162 208
add0 13
law 18164
refl 18160
law 18166
subst 18163 18159 13 18165 18167
addS 13 0
law 18169
subst 18143 18160 18074 18168 18170
refl 18141
law 18172
subst 18158 18141 18074 18171 18173
subst 18128 18141 16246 18157 18174
subst 18128 16246 18129 18140 18175
subst 18076 208 17 18127 18176
= 941 17789
imp 18178 89
all 18179
imp 18180 89
+ 17794 413
= 17 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18181 18187
imp 18188 89
imp 18189 89
imp 17786 18190
imp 18191 89
imp 18192 89
imp 261 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18045 18201
imp 9115 18202
imp 18051 954
imp 18204 89
imp 18205 89
imp 261 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 1971 18214
imp 9170 18215
all 18216
spec 969 479 3458
spec 18217 142 18218
spec 18203 13 18219
mp 17779 18220 3458
mp 13643 18221 3458
subst 17814 18074 18 18177 18222
mp 17755 3458 18223
intro 18224
mp 13645 18073 18225
intro 18226
dne 18227
intro 18228
imp 15241 3527
imp 18230 89
imp 18231 89
imp 261 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
= 2415 3823
imp 18241 89
all 18242
imp 18243 89
+ 3828 2413
= 17 18245
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
imp 18244 18250
imp 18251 89
imp 18252 89
imp 9104 18253
imp 18254 89
imp 18255 89
imp 261 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18240 18264
imp 17864 18265
imp 3805 4158
all 18267
all 18268
imp 18269 3837
imp 18270 89
imp 18271 89
imp 261 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 4035 4158
all 18281
all 18282
= 2415 4056
imp 18284 89
all 18285
imp 18286 89
+ 4061 2413
= 17 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18287 18293
imp 18294 89
imp 18295 89
imp 18283 18296
imp 18297 89
imp 18298 89
imp 261 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18280 18307
imp 17903 18308
all 18309
spec 18310 1 3458
spec 18266 5 18311
mp 17728 18312 3458
mp 8701 18313 3458
mp 17779 18229 18314
mp 17755 3458 18315
intro 18316
gen 18317
mp 17730 17731 18318
intro 18319
dne 18320
intro 18321
intro 18322
gen 18323
gen 18324
intro 18325
intro 18326
gen 18327
gen 18328
gen 18329
gen 18330
mp 2698 17714 18331
intro 18332
imp 16393 4715
imp 18334 89
imp 18335 89
imp 261 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 12972 89
all 18347
imp 18348 89
spec 974 1405 3458
spec 18349 161 18350
s 2699
= 184 18352
imp 18353 89
all 18354
imp 18355 89
imp 18356 2580
all 18357
all 18358
s 4699
* 18360 5
s 18361
= 10048 18362
imp 18363 89
all 18364
imp 18365 89
* 1 18362
+ 18367 9906
= 17 18368
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 18366 18373
imp 18374 89
imp 18375 89
imp 18359 18376
imp 18377 89
imp 18378 89
imp 261 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 9408 89
all 18388
spec 4783 127 4784
s 4682
= 184 18391
imp 18392 89
all 18393
imp 18394 89
imp 18395 3818
all 18396
all 18397
+ 281 479
s 18399
+ 18400 1
s 2444
* 18402 5
s 18403
= 18401 18404
imp 18405 89
all 18406
imp 18407 89
* 1 18404
+ 18409 18399
= 17 18410
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 18408 18415
imp 18416 89
imp 18417 89
imp 18398 18418
imp 18419 89
imp 18420 89
imp 261 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
= 184 4682
imp 18430 89
all 18431
imp 18432 89
imp 18433 3818
all 18434
all 18435
* 2444 5
s 18437
= 2415 18438
imp 18439 89
all 18440
imp 18441 89
* 1 18438
+ 18443 2413
= 17 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 18442 18449
imp 18450 89
imp 18451 89
imp 18436 18452
imp 18453 89
imp 18454 89
imp 261 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
* 4036 2363
s 18464
= 184 18465
imp 18466 89
all 18467
imp 18468 89
imp 18469 4049
all 18470
all 18471
s 18352
* 18473 5
s 18474
= 775 18475
imp 18476 89
all 18477
imp 18478 89
* 1 18475
+ 18480 127
= 17 18481
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 18479 18486
imp 18487 89
imp 18488 89
imp 18472 18489
imp 18490 89
imp 18491 89
imp 261 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
= 18 3698
= 59 2708
imp 18502 89
all 18503
imp 18504 89
imp 18505 290
imp 13442 18506
all 18507
imp 18508 89
= 127 6
imp 18508 18510
imp 18509 1420
imp 18512 89
imp 18511 18513
imp 18395 4808
all 18515
all 18516
= 3954 18404
imp 18518 89
all 18519
imp 18520 89
+ 18409 281
= 17 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18521 18527
imp 18528 89
imp 18529 89
imp 18517 18530
imp 18531 89
imp 18532 89
imp 261 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 18433 4808
all 18542
all 18543
= 672 18438
imp 18545 89
all 18546
imp 18547 89
+ 18443 142
= 17 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18548 18554
imp 18555 89
imp 18556 89
imp 18544 18557
imp 18558 89
imp 18559 89
imp 261 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
= 184 18464
imp 18569 89
all 18570
imp 18571 89
imp 18572 4855
all 18573
all 18574
* 18352 5
s 18576
= 3377 18577
imp 18578 89
all 18579
imp 18580 89
* 1 18577
+ 18582 479
= 17 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 18581 18588
imp 18589 89
imp 18590 89
imp 18575 18591
imp 18592 89
imp 18593 89
imp 261 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18469 4855
all 18603
all 18604
imp 18605 18489
imp 18606 89
imp 18607 89
imp 261 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
= 59 2358
imp 18617 89
all 18618
imp 18619 89
imp 18620 290
imp 2979 18621
all 18622
imp 18623 13960
imp 18623 89
imp 18625 1189
imp 18626 89
imp 18624 18627
imp 18628 89
imp 18616 18629
imp 18602 18630
* 4145 2523
= 184 18632
imp 18633 89
all 18634
imp 18635 89
imp 18636 5009
all 18637
all 18638
* 18391 5
s 18640
= 672 18641
imp 18642 89
all 18643
imp 18644 89
* 1 18641
+ 18646 142
= 17 18647
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
imp 18645 18652
imp 18653 89
imp 18654 89
imp 18639 18655
imp 18656 89
imp 18657 89
imp 261 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
s 18632
= 184 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 5009
all 18672
all 18673
s 18391
* 18675 5
s 18676
= 775 18677
imp 18678 89
all 18679
imp 18680 89
* 1 18677
+ 18682 127
= 17 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18681 18688
imp 18689 89
imp 18690 89
imp 18674 18691
imp 18692 89
imp 18693 89
imp 261 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 11131 290
imp 2368 18703
all 18704
imp 18705 2094
imp 18705 89
imp 18707 1056
imp 18708 89
imp 18706 18709
imp 18710 89
imp 18702 18711
imp 18666 18712
all 18713
spec 17990 12528 17991
spec 18714 5 18715
spec 18631 127 18716
mp 18568 18717 3458
mp 18541 18718 3458
mp 18512 3458 3458
intro 18720
intro 18721
mp 18514 18719 18722
intro 18723
dne 18724
= 6374 2381
imp 18726 89
all 18727
imp 18728 89
= 281 51
= 51 281
spec 8873 281 8874
mp 12366 3458 3458
intro 18733
intro 18734
mp 12372 3458 18735
intro 18736
dne 18737
mp 12366 18732 18738
subst 12367 281 51 3458 12501
mp 18731 18739 18740
intro 18741
= 6374 629
imp 18743 89
all 18744
imp 18745 89
imp 871 18506
= 6374 3412
imp 18748 89
all 18749
imp 18750 89
= 4881 2970
imp 18752 89
all 18753
imp 18754 89
imp 18012 18020
imp 18755 18756
= 4934 17
imp 18758 89
all 18759
imp 18760 89
imp 2108 18104
imp 18761 18762
all 18763
spec 2114 281 3458
spec 18764 2992 18765
spec 18757 12528 18766
= 2992 2992
spec 18749 479 3458
mp 18768 18769 18031
intro 18770
mp 18751 18767 18771
mp 18508 18772 3458
spec 18747 281 18773
spec 92 281 3458
mp 18746 18774 18775
mp 18729 18776 3458
mp 18730 18742 18777
intro 18778
= 12528 12528
spec 18727 142 3458
refl 12528
law 18782
mp 18780 18781 18783
intro 18784
mp 18729 18779 18785
intro 18786
mp 18509 18725 18787
subst 2948 127 5 18788 3872
= 18 25
imp 13643 17819
imp 13645 1421
imp 18792 89
imp 18791 18793
imp 13612 17839
imp 18795 89
imp 18796 89
imp 261 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 9104 4557
imp 18806 89
imp 18807 89
imp 261 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18045 2094
imp 18046 1056
imp 18818 89
imp 18817 18819
imp 18820 89
imp 17814 18821
imp 18816 18822
imp 18283 7085
imp 18824 89
imp 18825 89
imp 261 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 17907 4158
all 18835
all 18836
imp 18837 17927
imp 18838 89
imp 18839 89
imp 261 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 1969 17939
all 18849
imp 18850 2094
imp 18850 89
imp 18852 1056
imp 18853 89
imp 18851 18854
imp 18855 89
imp 18848 18856
imp 18834 18857
all 18858
spec 9779 142 9780
spec 18859 1 18860
spec 18823 17 18861
mp 9408 18862 3458
mp 18805 18863 3458
mp 18792 3458 3458
intro 18865
intro 18866
mp 18794 18864 18867
intro 18868
dne 18869
mp 13645 18870 3458
subst 1263 17 1 18871 3562
subst 18790 1 17 18872 16002
subst 18501 5 127 18789 18873
imp 1922 18506
all 18875
imp 18876 89
imp 18572 4049
all 18878
all 18879
= 775 18577
imp 18881 89
all 18882
imp 18883 89
+ 18582 127
= 17 18885
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 18884 18890
imp 18891 89
imp 18892 89
imp 18880 18893
imp 18894 89
imp 18895 89
imp 261 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 871 18621
all 18905
imp 18906 89
imp 18907 18500
imp 18904 18908
spec 18065 12528 18066
spec 18909 8 18910
mp 18463 18911 3458
imp 285 17879
all 18913
imp 398 17879
all 18915
imp 13756 18916
spec 2119 142 3458
spec 18917 479 18918
imp 18505 17879
all 18920
= 1462 2381
imp 18922 89
all 18923
imp 18924 89
= 1619 2708
imp 18926 89
all 18927
imp 18928 89
imp 18620 2106
all 18930
imp 18931 13756
imp 18929 18932
spec 13887 12528 13888
spec 18933 479 18934
= 4951 12528
spec 18923 281 3458
= 1 2381
subst 18938 12528 4951 12531 18783
mp 18936 18937 18939
intro 18940
mp 18925 18935 18941
imp 398 17939
all 18943
imp 13854 18944
spec 2119 479 3458
spec 18945 12528 18946
mp 18876 18947 3458
mp 18921 18942 18948
mp 18914 18919 18949
mp 13643 3458 18950
intro 18951
mp 18877 18912 18952
subst 18500 8 1493 18874 18953
mp 18429 3458 18954
intro 18955
s 18
= 18957 3698
= 18957 25
mp 18791 3458 3458
intro 18960
intro 18961
mp 18794 18864 18962
intro 18963
dne 18964
mp 13643 18965 3458
subst 1263 17 208 18966 3562
= 18957 1
+ 5 208
+ 17 6
= 1 18970
= 18970 1
= 18970 25
refl 18969
law 18974
subst 18973 208 246 11219 18975
subst 18972 15519 16246 16290 18976
subst 18971 18969 16246 18977 18975
= 18957 208
refl 9
law 18980
subst 18979 8 13 16282 18981
subst 18968 18074 18141 18174 18982
subst 18968 18141 16246 18157 18983
subst 18968 16246 18969 18978 18984
subst 18959 208 17 18967 18985
subst 18958 5 127 18789 18986
= 941 18475
imp 18988 89
all 18989
imp 18990 89
+ 18480 413
= 17 18992
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
imp 18991 18997
imp 18998 89
imp 18999 89
imp 18472 19000
imp 19001 89
imp 19002 89
imp 261 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 18906 19011
imp 18904 19012
spec 18217 12528 18218
spec 19013 8 19014
mp 18463 19015 3458
imp 398 18621
all 19017
imp 18931 19018
spec 2119 12528 3458
spec 19019 479 19020
imp 18914 89
imp 18045 19022
imp 19023 89
imp 18921 19024
imp 19024 18921
imp 19026 89
imp 19025 19027
imp 13756 89
imp 18020 19029
imp 19030 89
imp 18931 19031
imp 19031 18931
imp 19033 89
imp 19032 19034
imp 19035 89
spec 18112 142 18113
spec 19036 479 19037
mp 19026 3458 3458
intro 19039
intro 19040
mp 19028 19038 19041
intro 19042
dne 19043
mp 4912 3458 3458
intro 19045
intro 19046
mp 4914 3458 19047
intro 19048
dne 19049
spec 4911 1 19050
mp 871 19051 3458
mp 1055 19052 3458
subst 871 1 629 19053 3458
mp 4885 3458 19054
intro 19055
dne 19056
intro 19057
intro 19058
gen 19059
mp 18045 3458 19060
spec 18945 142 18946
mp 13643 19062 3458
mp 18914 19061 19063
intro 19064
mp 19024 19044 19065
mp 18921 19021 19066
mp 18876 19016 19067
subst 18500 9 1493 18987 19068
mp 18429 3458 19069
intro 19070
mp 13645 18956 19071
intro 19072
dne 19073
intro 19074
= 2864 18577
imp 19076 89
all 19077
imp 19078 89
+ 18582 2862
= 17 19080
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 19079 19085
imp 19086 89
imp 19087 89
imp 18880 19088
imp 19089 89
imp 19090 89
imp 261 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 9115 19099
imp 18602 19100
= 775 4056
imp 19102 89
all 19103
imp 19104 89
+ 4061 127
= 17 19106
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 19105 19111
imp 19112 89
imp 19113 89
imp 18283 19114
imp 19115 89
imp 19116 89
imp 261 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 18636 4158
all 19126
all 19127
= 2415 18641
imp 19129 89
all 19130
imp 19131 89
+ 18646 2413
= 17 19133
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 19132 19138
imp 19139 89
imp 19140 89
imp 19128 19141
imp 19142 89
imp 19143 89
imp 261 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19125 19152
imp 18666 19153
all 19154
spec 19155 5 3458
spec 19101 1 19156
mp 18568 19157 3458
mp 9408 19158 3458
mp 18463 19075 19159
mp 18429 3458 19160
intro 19161
gen 19162
mp 18389 18390 19163
intro 19164
dne 19165
mp 18387 3458 19166
intro 19167
gen 19168
mp 18346 18351 19169
intro 19170
dne 19171
intro 19172
intro 19173
gen 19174
gen 19175
intro 19176
intro 19177
intro 19178
gen 19179
gen 19180
gen 19181
mp 2516 18333 19182
intro 19183
= 368 463
imp 19185 89
all 19186
imp 19187 89
= 1379 1405
imp 19189 89
all 19190
imp 19191 89
= 59 4873
imp 19193 89
all 19194
imp 19195 89
imp 19196 2106
all 19197
imp 483 2106
all 19199
imp 19198 19200
imp 19192 19201
imp 2108 13752
imp 13222 19203
all 19204
spec 2114 17 3458
spec 19205 69 19206
spec 19202 1 19207
= 69 69
spec 19186 5 3458
refl 69
law 19211
mp 19209 19210 19212
intro 19213
mp 19188 19208 19214
mp 2335 19215 3458
mp 2110 3458 19216
= 70 463
imp 19218 89
all 19219
imp 19220 89
= 368 1405
imp 19222 89
all 19223
imp 19224 89
imp 19198 2110
imp 19225 19226
imp 2108 19200
imp 12597 19228
all 19229
spec 2114 5 3458
spec 19230 69 19231
spec 19227 1 19232
= 5555 69
spec 19219 17 3458
= 1 463
spec 3893 5 3894
subst 19236 69 5555 19237 19212
mp 19234 19235 19238
intro 19239
mp 19221 19233 19240
mp 2335 19241 3458
mp 2108 19217 19242
intro 19243
intro 19244
mp 2339 3458 19245
imp 2333 289
imp 289 2333
imp 19248 89
imp 19247 19249
imp 398 13595
all 19251
imp 398 13641
all 19253
imp 19196 608
imp 608 19196
imp 19256 89
imp 19255 19257
imp 19258 89
imp 19254 19259
* 281 17
= 59 19261
imp 19262 89
all 19263
imp 19264 89
imp 19265 398
imp 398 19265
imp 19267 89
imp 19266 19268
imp 19269 89
imp 18916 19270
all 19271
spec 2328 127 3458
spec 19272 17 19273
spec 19260 1 19274
imp 289 13595
all 19276
imp 2110 2108
imp 1676 19278
spec 2114 1 3458
spec 2113 5 19280
spec 19279 127 19281
mp 398 19282 3458
imp 13752 19254
spec 2119 127 3458
spec 19284 5 19285
mp 2518 19286 3458
mp 19277 19283 19287
mp 19252 19275 19288
mp 19247 3458 3458
intro 19290
intro 19291
mp 19250 19289 19292
intro 19293
dne 19294
mp 2333 19295 3458
mp 289 15703 19296
mp 398 19297 3458
intro 19298
intro 19299
gen 19300
intro 19301
mp 2108 3458 3458
intro 19303
intro 19304
mp 2337 3458 19305
intro 19306
dne 19307
mp 2108 19302 19308
intro 19309
mp 2110 3458 3458
intro 19311
intro 19312
mp 2337 3458 19313
intro 19314
dne 19315
mp 2110 19310 19316
intro 19317
mp 2338 19318 3458
intro 19319
mp 2340 19246 19320
intro 19321
gen 19322
gen 19323
gen 19324
mp 2346 19184 19325
intro 19326
imp 2274 398
imp 398 2274
imp 19329 89
imp 19328 19330
= 59 2908
imp 19332 89
all 19333
imp 19334 89
imp 19335 289
imp 289 19335
imp 19337 89
imp 19336 19338
imp 19339 89
imp 19252 19340
= 59 161
imp 19342 89
all 19343
imp 19344 89
imp 19345 608
imp 608 19345
imp 19347 89
imp 19346 19348
imp 19349 89
imp 2117 19350
all 19351
spec 2317 5 3458
spec 19352 17 19353
spec 19341 1 19354
mp 2320 19355 3458
mp 19328 3458 3458
intro 19357
intro 19358
mp 19331 19356 19359
intro 19360
dne 19361
subst 1046 69 5555 19237 3458
mp 2274 19362 19363
intro 19364
mp 2321 3458 19365
= 70 163
imp 19367 89
all 19368
imp 19369 89
imp 1676 19370
spec 379 1 3458
spec 378 5 19372
spec 19371 17 19373
mp 398 19374 3458
subst 1046 5555 69 19238 19375
intro 19376
mp 2322 19366 19377
intro 19378
intro 19379
gen 19380
gen 19381
gen 19382
mp 2329 19327 19383
intro 19384
* 17 51
spec 53 17 3458
= 59 163
imp 19388 89
all 19389
imp 19390 89
imp 289 2293
imp 398 19392
all 19393
imp 19394 89
imp 2289 19395
imp 19396 89
imp 19397 89
imp 97 19398
imp 19399 89
= 55 127
imp 19401 89
all 19402
imp 19403 89
imp 608 2293
imp 289 19405
all 19406
imp 19407 89
imp 19404 19408
imp 19409 89
imp 19410 89
imp 2289 19411
imp 19412 89
= 59 4500
imp 19414 89
all 19415
imp 19416 89
imp 2333 19417
imp 19345 19418
imp 19413 19419
= 55 142
imp 19421 89
all 19422
imp 19423 89
imp 483 2293
imp 608 19425
all 19426
imp 19427 89
imp 19424 19428
imp 19429 89
imp 19430 89
imp 19404 19431
imp 19432 89
= 59 19386
imp 19434 89
all 19435
imp 19436 89
imp 2269 19437
imp 2274 19438
imp 19433 19439
all 19440
imp 285 608
imp 483 19442
all 19443
imp 19444 89
imp 2246 19445
imp 19446 89
imp 19447 89
imp 2250 19448
imp 19449 89
imp 2264 2274
imp 2269 19451
imp 19450 19452
all 19453
all 19454
spec 2281 1 3458
spec 2280 5 19456
spec 19455 51 19457
spec 19441 17 19458
spec 19420 1 19459
spec 2304 1 3458
spec 2303 5 19461
mp 2117 19462 3458
mp 19400 19460 19463
spec 19389 17 3458
mp 3887 19465 3898
intro 19466
mp 19391 19464 19467
mp 2309 19468 3458
subst 1046 19386 17 19387 19469
intro 19470
mp 2310 3458 19471
= 70 1377
imp 19473 89
all 19474
imp 19475 89
imp 10946 19476
spec 378 17 19372
spec 19477 5 19478
mp 289 19479 3458
intro 19480
mp 2311 19472 19481
intro 19482
intro 19483
gen 19484
gen 19485
gen 19486
mp 2318 19385 19487
intro 19488
spec 97 5 3458
mp 2289 3458 19490
mp 97 3458 11773
spec 2284 1 3458
spec 2283 51 19493
mp 398 15704 3458
mp 290 19494 19495
intro 19496
intro 19497
gen 19498
mp 2296 19492 19499
intro 19500
mp 2299 19491 19501
intro 19502
intro 19503
gen 19504
gen 19505
mp 2305 19489 19506
intro 19507
subst 1354 5 1 3458 8889
intro 19509
gen 19510
gen 19511
mp 2285 19508 19512
intro 19513
= 59 5330
imp 19515 89
all 19516
imp 19517 89
= 59 2911
imp 19519 89
all 19520
imp 19521 89
* 142 629
= 59 19523
imp 19524 89
all 19525
imp 19526 89
= 59 4951
imp 19528 89
all 19529
imp 19530 89
imp 19531 398
imp 19527 19532
all 19533
imp 19534 89
imp 19522 19535
imp 19536 89
imp 19537 89
imp 19518 19538
imp 19539 89
imp 19540 89
all 19541
= 59 14429
imp 19543 89
all 19544
imp 19545 89
imp 19546 2131
all 19547
imp 19548 89
imp 398 19549
imp 19550 89
imp 19551 89
imp 19527 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
spec 2226 3490 3458
spec 19557 3733 19558
= 70 2908
imp 19560 89
all 19561
imp 19562 89
= 368 2911
imp 19564 89
all 19565
imp 19566 89
= 368 5330
imp 19568 89
all 19569
imp 19570 89
mp 19537 3458 3458
intro 19572
intro 19573
mp 19539 3458 19574
intro 19575
dne 19576
mp 19534 3458 3458
intro 19578
intro 19579
mp 19536 19577 19580
intro 19581
dne 19582
spec 19533 17 19583
= 2260 2260
spec 19569 479 3458
refl 2260
law 19587
mp 19585 19586 19588
intro 19589
mp 19571 19584 19590
= 2265 2265
spec 19565 142 3458
refl 2265
law 19594
mp 19592 19593 19595
intro 19596
mp 19567 19591 19597
= 368 6031
imp 19599 89
all 19600
imp 19601 89
= 70 6031
imp 19603 89
all 19604
imp 19605 89
imp 1354 1847
imp 2156 19607
imp 1046 12138
imp 13222 19609
all 19610
spec 1760 17 3458
spec 19611 5 19612
spec 19608 2908 19613
= 368 4951
imp 19615 89
all 19616
imp 19617 89
= 368 19523
imp 19619 89
all 19620
imp 19621 89
= 59 2900
imp 19623 89
all 19624
imp 19625 89
imp 19626 289
imp 19546 19627
= 70 4951
imp 19629 89
all 19630
imp 19631 89
all 19628
imp 19633 89
imp 19632 19634
= 70 19523
imp 19636 89
all 19637
imp 19638 89
imp 19635 89
imp 19640 89
imp 19639 19641
mp 19640 3458 3458
intro 19643
intro 19644
mp 19642 3458 19645
intro 19646
dne 19647
mp 19633 3458 3458
intro 19649
intro 19650
mp 19635 19648 19651
intro 19652
dne 19653
spec 19628 17 19654
mp 19622 19655 3458
mp 19618 19656 3458
mp 372 19614 19657
= 59 7789
imp 19659 89
all 19660
imp 19661 89
* 4131 1
= 19663 1459
imp 19664 89
all 19665
imp 19666 89
imp 1046 19667
* 19261 1
= 19669 1617
imp 19670 89
all 19671
imp 19672 89
imp 1046 19673
all 19674
spec 2235 127 3458
spec 19675 1 19676
spec 19668 142 19677
imp 1922 285
imp 871 19679
= 1462 281
imp 19681 89
all 19682
imp 19683 89
all 19680
imp 19685 89
imp 19684 19686
= 1462 629
imp 19688 89
all 19689
imp 19690 89
imp 19687 89
imp 19692 89
imp 19691 19693
mp 19692 3458 3458
intro 19695
intro 19696
mp 19694 3458 19697
intro 19698
dne 19699
mp 19685 3458 3458
intro 19701
intro 19702
mp 19687 19700 19703
intro 19704
dne 19705
spec 19680 1 19706
* 1377 1
= 19708 19523
imp 19709 89
all 19710
imp 19711 89
imp 2186 89
imp 1585 89
imp 19667 1046
imp 19714 19715
imp 19673 1046
imp 12108 19717
all 19718
spec 2241 127 3458
spec 19719 1 19720
spec 19716 281 19721
mp 19713 19722 3458
subst 3467 368 5 3458 3497
mp 19639 3458 3458
intro 19725
intro 19726
mp 19642 3458 19727
intro 19728
dne 19729
subst 19546 5 368 19724 19730
mp 19712 19723 19731
mp 1922 19707 19732
= 19708 4951
imp 19734 89
all 19735
imp 19736 89
spec 19716 479 19721
mp 19713 19738 3458
mp 19632 3458 3458
intro 19740
intro 19741
mp 19635 19648 19742
intro 19743
dne 19744
subst 19626 5 368 19724 19745
mp 19737 19739 19746
mp 285 19733 19747
mp 483 19678 19748
subst 19662 368 5 3458 19749
mp 19606 19658 19750
mp 19602 3458 19751
intro 19752
gen 19753
mp 1353 19598 19754
intro 19755
dne 19756
mp 19563 3458 19757
intro 19758
gen 19759
mp 19542 19559 19760
intro 19761
dne 19762
mp 2274 3458 19763
intro 19764
= 1 2270
= 3487 0
subst 19767 0 5 11797 13384
refl 5555
law 19769
subst 19766 5555 0 19768 19770
spec 102 1 3458
subst 1046 0 5555 19771 19772
mp 2274 3458 19773
intro 19774
mp 1128 19765 19775
intro 19776
dne 19777
intro 19778
intro 19779
intro 19780
gen 19781
gen 19782
gen 19783
gen 19784
gen 19785
mp 2282 19514 19786
intro 19787
spec 370 1 3458
= 142 208
imp 19790 89
all 19791
spec 213 127 3458
mp 19713 19793 3458
= 163 17
* 163 208
= 19796 235
* 161 208
* 127 208
= 19798 19799
= 161 127
imp 19800 19801
* 13145 208
= 19803 236
= 13145 5
imp 19804 19805
all 19806
spec 244 163 3458
spec 19807 17 19808
spec 19802 1 19809
* 161 1
= 19811 368
* 161 479
= 19813 1
* 1405 5
* 4873 17
= 19816 1
spec 12003 17 12004
subst 19817 161 2265 19818 3458
* 5 2908
= 1 19816
* 2908 5
* 6031 17
= 19823 1
* 127 3490
* 142 2260
= 19826 1
* 3733 142
* 2265 1
* 17 1379
= 19829 19830
spec 7194 127 7195
spec 19831 142 19832
* 163 142
= 19813 4989
refl 19834
law 19836
subst 19835 163 3733 17223 19837
= 1 19813
* 142 70
= 19811 19840
spec 13141 5 13142
spec 19841 142 19842
subst 19839 19834 19825 19843 19837
subst 19827 19834 19828 19838 19844
subst 19827 19828 19820 19833 19845
* 127 1377
* 142 4131
= 19848 1379
spec 12003 5 12004
refl 19847
law 19851
subst 19849 1377 3490 19850 19852
spec 13176 5 13177
subst 19824 19847 19825 19853 19854
subst 19824 19825 19820 19846 19855
= 19816 3768
refl 19815
law 19858
subst 19857 1405 2908 13163 19859
subst 19817 19822 19820 19856 19860
subst 19821 19815 19820 19861 19859
subst 19814 19828 19820 19833 19838
subst 19814 19820 19815 19862 19863
subst 19814 19815 2265 19819 19864
subst 19812 142 208 3458 19865
mp 19797 19810 19866
mp 19795 3458 19867
intro 19868
gen 19869
mp 19792 19794 19870
intro 19871
dne 19872
mp 1043 19789 19873
intro 19874
mp 372 3458 19875
intro 19876
gen 19877
mp 2231 3458 19878
intro 19879
dne 19880
intro 19881
intro 19882
gen 19883
gen 19884
gen 19885
mp 2242 19788 19886
intro 19887
* 1405 1
= 19889 161
imp 19890 89
all 19891
imp 19892 89
spec 19891 1 3458
= 19815 1
* 127 70
* 142 163
= 19897 1379
refl 19896
law 19899
subst 19898 70 5 3458 19900
* 1 2270
= 1 19897
= 19897 1
* 127 3768
* 142 3733
= 19906 1
* 1 463
* 5 1405
= 19909 59
spec 3493 17 3494
refl 19908
law 19912
subst 19910 463 2270 19911 19913
* 3487 17
* 3490 1
* 5 1379
= 19916 19917
spec 85 127 5549
spec 19918 17 19919
* 368 17
* 1377 127
= 19922 3487
refl 19921
law 19924
subst 19923 368 3487 3495 19925
= 1 19922
* 142 59
= 19708 19928
spec 13141 1 13142
spec 19929 17 19930
subst 19927 19921 19905 19931 19925
subst 19907 19921 19915 19926 19932
subst 19907 19915 19908 19920 19933
subst 19907 19908 19902 19914 19934
subst 19898 70 3768 3895 19900
subst 19904 19905 19902 19935 19936
subst 19903 19896 19902 19937 19900
* 2270 1
= 19822 1
* 17 3487
= 19825 1
* 3768 127
spec 5548 127 5550
* 70 127
= 19834 3492
refl 19945
law 19947
subst 19946 70 3768 3895 19948
= 1 19834
all 19929
spec 86 17 3458
spec 19951 1 19952
spec 7193 127 19953
subst 19950 19945 19941 19954 19948
subst 19942 19945 19943 19949 19955
subst 19942 19943 19902 19944 19956
* 17 368
= 19847 368
refl 19958
law 19960
subst 19959 368 3487 3495 19961
* 2908 1
* 127 1379
= 19963 19964
spec 19951 127 19952
spec 19965 1 19966
subst 19940 19958 19941 19962 19967
subst 19940 19941 19902 19957 19968
= 19815 64
refl 2228
law 19971
subst 19970 463 2270 19911 19972
subst 19895 19939 19902 19969 19973
subst 19895 19902 19896 19938 19974
subst 19895 19896 163 19901 19975
mp 2229 19894 19976
intro 19977
mp 19893 3458 19978
intro 19979
gen 19980
mp 1045 3458 19981
intro 19982
dne 19983
intro 19984
gen 19985
gen 19986
gen 19987
mp 2236 19888 19988
intro 19989
imp 483 2131
all 19991
imp 19992 89
imp 398 19993
imp 19994 89
imp 19995 89
imp 608 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 3775 20001
= 25 142
imp 20003 89
all 20004
imp 20005 89
imp 20006 2221
all 20007
spec 2224 5 3458
spec 20008 5 20009
spec 20002 1 20010
spec 107 5 3458
mp 5600 20011 20012
gen 20013
gen 20014
mp 2227 19990 20015
intro 20016
= 25 413
imp 20018 89
all 20019
imp 20020 89
imp 20021 2221
all 20022
all 20023
imp 2224 20024
all 20025
= 25 0
imp 20027 89
all 20028
imp 20029 89
imp 20030 2221
all 20031
all 20032
ind 2224
imp 289 2121
all 20035
imp 20036 89
imp 92 20037
imp 20038 89
imp 20039 89
imp 398 20040
imp 20041 89
spec 2219 1 3458
imp 289 289
imp 398 20044
all 20045
imp 20046 89
imp 8887 20047
imp 20048 89
imp 20049 89
imp 1046 20050
imp 20051 89
spec 1345 5 3458
mp 20030 20053 3458
subst 1189 5 0 20054 4577
spec 2129 1 3458
subst 20052 0 5 20055 20056
mp 20042 20043 20057
intro 20058
intro 20059
gen 20060
gen 20061
mp 20033 20034 20062
imp 1230 1056
= 1265 17
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 534 20069
imp 20070 89
imp 604 20071
imp 20072 89
imp 20064 20073
imp 20074 89
imp 20075 89
all 20076
spec 1298 1 3458
spec 1297 5 20078
imp 2212 89
all 20080
imp 20081 89
imp 2179 89
all 20083
= 25 479
imp 20085 89
all 20086
imp 20087 89
imp 20088 2221
= 25 281
imp 20090 89
all 20091
imp 20092 89
imp 20093 2221
all 20094
spec 20095 1 3458
spec 20089 17 20096
= 7 671
imp 20098 89
all 20099
imp 20100 89
spec 382 1 3458
spec 381 127 20102
= 128 671
imp 20104 89
all 20105
imp 20106 89
imp 745 201
imp 2192 20108
spec 4640 17 4641
spec 20109 413 20110
mp 20072 3458 3458
intro 20112
intro 20113
mp 20074 3458 20114
intro 20115
dne 20116
imp 3503 89
= 2 127
imp 20119 89
all 20120
imp 20121 89
spec 3480 17 3481
spec 112 17 3458
mp 20122 20123 20124
subst 206 0 17 3458 3568
mp 1230 3458 20126
intro 20127
mp 20118 20125 20128
mp 604 20117 20129
mp 534 3458 3458
intro 20131
intro 20132
mp 20070 20130 20133
intro 20134
dne 20135
mp 534 20111 20136
mp 20107 20137 3458
mp 20101 20103 20138
mp 478 20097 20139
imp 285 2163
all 20141
imp 20142 89
imp 608 20143
imp 20144 89
imp 20145 89
imp 483 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
spec 20149 1 3458
= 17 127
imp 1585 20153
+ 1462 127
= 20155 142
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
imp 1404 20160
imp 20161 89
imp 1591 20162
imp 20163 89
imp 20154 20164
imp 20165 89
imp 285 398
imp 608 20167
all 20168
imp 20169 89
imp 483 20170
imp 20171 89
imp 20172 89
imp 289 20173
imp 20174 89
imp 20175 20148
imp 20166 20176
= 5 142
imp 12107 20178
+ 1619 17
= 20180 479
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 793 20185
imp 20186 89
imp 3801 20187
imp 20188 89
imp 20179 20189
imp 20190 89
imp 1922 398
imp 289 20192
all 20193
imp 20194 89
imp 285 20195
imp 20196 89
imp 20197 89
imp 398 20198
imp 20199 89
imp 1922 20167
all 20201
imp 20202 89
imp 483 20203
imp 20204 89
imp 20205 89
imp 285 20206
imp 20207 89
imp 20200 20208
imp 20191 20209
all 20210
= 281 0
imp 20212 2187
= 246 629
imp 20214 89
all 20215
imp 20216 89
+ 6374 17
= 20218 127
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 1965 20223
imp 20224 89
imp 20217 20225
imp 20226 89
imp 20213 20227
imp 20228 89
imp 871 398
imp 289 20230
all 20231
imp 20232 89
imp 1922 20233
imp 20234 89
imp 20235 89
imp 398 20236
imp 20237 89
imp 871 2140
all 20239
imp 20240 89
imp 289 20241
imp 20242 89
imp 20243 89
imp 1922 20244
imp 20245 89
imp 20238 20246
imp 20229 20247
all 20248
all 20249
spec 2217 127 3458
spec 20250 17 20251
spec 20211 5 20252
spec 20177 1 20253
mp 2204 20254 3458
mp 2179 20255 3458
mp 2212 20152 20256
intro 20257
mp 20151 3458 20258
intro 20259
gen 20260
mp 20084 20140 20261
intro 20262
dne 20263
mp 20082 3458 20264
intro 20265
gen 20266
mp 20077 20079 20267
intro 20268
dne 20269
mp 2221 3458 20270
intro 20271
subst 20052 0 5 11797 20056
mp 20042 20043 20273
intro 20274
mp 2221 3458 20275
intro 20276
mp 1128 20272 20277
intro 20278
dne 20279
intro 20280
gen 20281
gen 20282
intro 20283
gen 20284
mp 20026 20063 20285
mp 2225 20017 20286
intro 20287
imp 483 20167
all 20289
imp 20290 89
imp 483 20291
imp 20292 89
imp 20293 89
imp 608 20294
imp 20295 89
imp 20296 20148
imp 285 2131
all 20298
imp 20299 89
imp 398 20300
imp 20301 89
imp 20302 89
imp 483 20303
imp 20304 89
imp 289 20167
all 20306
imp 20307 89
imp 483 20308
imp 20309 89
imp 20310 89
imp 398 20311
imp 20312 89
imp 20305 20313
all 20314
spec 2151 17 3458
spec 20315 127 20316
spec 20297 1 20317
+ 142 1462
= 1536 20319
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
all 20324
imp 20325 89
+ 142 1617
+ 479 1619
= 20327 20328
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20175 20296
imp 20335 20336
+ 479 6859
+ 127 6374
= 20338 20339
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 483 20192
all 20347
imp 20348 89
imp 285 20349
imp 20350 89
imp 20351 89
imp 608 20352
imp 20353 89
imp 20354 20200
imp 20346 20355
all 20356
+ 142 6389
+ 127 4881
= 20358 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 608 20230
all 20367
imp 20368 89
imp 1922 20369
imp 20370 89
imp 20371 89
imp 289 20372
imp 20373 89
imp 20374 20238
imp 20366 20375
all 20376
all 20377
spec 2184 127 3458
spec 20378 5 20379
spec 20357 17 20380
spec 20337 1 20381
imp 1585 1263
= 1605 142
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 1414 20388
imp 20389 89
imp 1591 20390
imp 20391 89
imp 20383 20392
imp 20393 89
+ 17 1617
= 20395 20328
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20394 20402
imp 1127 2948
= 1283 479
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
imp 494 20409
imp 20410 89
imp 355 20411
imp 20412 89
imp 20404 20413
imp 20414 89
+ 281 368
= 1365 20416
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
all 20421
imp 20422 89
imp 20415 20423
all 20424
spec 1456 17 3458
spec 20425 127 20426
spec 20403 5 20427
mp 2204 20428 3458
mp 20326 20382 20429
mp 2179 20430 3458
mp 2171 20318 20431
intro 20432
intro 20433
gen 20434
gen 20435
gen 20436
gen 20437
mp 2218 20288 20438
intro 20439
+ 127 69
+ 0 70
= 20441 20442
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
spec 1375 1 3458
spec 1374 5 20450
= 1686 20442
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
+ 142 70
= 20441 20459
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
+ 142 163
+ 479 368
= 20467 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
+ 479 163
= 20476 1558
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
= 20467 1558
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
all 20488
imp 20489 89
imp 20483 20490
imp 20475 20491
+ 479 1377
= 20493 1389
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
= 20493 1380
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 1387 20507
imp 20500 20508
all 20509
spec 1556 1 3458
spec 1555 5 20511
spec 20510 17 20512
spec 20492 0 20513
= 1365 20468
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20483 20521
spec 1399 1 3458
spec 1398 17 20523
spec 20522 5 20524
= 70 479
imp 20526 89
all 20527
imp 20528 89
+ 17 1619
= 1618 20530
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 20483
imp 20529 20538
= 368 281
imp 20540 89
all 20541
imp 20542 89
+ 127 6859
+ 17 6374
= 20544 20545
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 20552 1387
imp 20543 20553
all 20554
spec 2161 1 3458
spec 2160 127 20556
spec 20555 17 20557
spec 20539 5 20558
mp 2168 3458 3458
intro 20560
intro 20561
mp 2170 3458 20562
intro 20563
dne 20564
mp 608 3458 3458
intro 20566
intro 20567
mp 2167 20565 20568
intro 20569
dne 20570
mp 608 20559 20571
mp 1479 20572 3458
mp 1694 20525 20573
mp 20466 20514 20574
spec 1491 1 3458
spec 1490 17 20576
mp 2170 3458 11245
intro 20578
dne 20579
mp 289 20577 20580
mp 20458 20575 20581
mp 20449 20451 20582
mp 398 3458 20583
mp 608 3458 20571
imp 285 289
imp 483 20586
all 20587
imp 20588 89
imp 20529 20589
imp 20590 89
imp 20591 89
imp 10946 20592
mp 20591 3458 3458
intro 20594
intro 20595
mp 20593 3458 20596
intro 20597
dne 20598
mp 20588 3458 3458
intro 20600
intro 20601
mp 20590 20599 20602
intro 20603
dne 20604
spec 20587 1 20605
+ 479 69
= 20607 20442
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
spec 1374 127 20450
= 20607 20459
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
+ 281 163
= 20623 20468
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
= 20623 1558
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20483 20637
imp 20630 20638
+ 629 1377
= 20640 1389
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
= 20640 1380
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 1387 20654
imp 20647 20655
all 20656
spec 1555 127 20511
spec 20657 17 20658
spec 20639 0 20659
+ 479 70
= 1686 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
spec 20522 127 20524
= 70 281
imp 20670 89
all 20671
imp 20672 89
= 20338 20545
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 20680 20483
imp 20673 20681
= 368 629
imp 20683 89
all 20684
imp 20685 89
+ 127 6389
+ 17 4881
= 20687 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 20695 1387
imp 20686 20696
all 20697
spec 2160 142 20556
spec 20698 17 20699
spec 20682 127 20700
mp 483 20701 3458
+ 281 6859
= 20703 20545
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
+ 17 6859
+ 281 6374
= 20711 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
imp 20710 20719
+ 17 6389
= 20721 20359
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20695 20728
all 20729
spec 1399 142 3458
spec 20730 127 20731
spec 20720 17 20732
mp 1627 20733 3458
mp 20335 20702 20734
mp 20668 20669 20735
mp 20622 20660 20736
mp 289 20577 3458
mp 20458 20737 20738
mp 20614 20615 20739
mp 608 20606 20740
mp 483 20741 3458
intro 20742
intro 20743
gen 20744
mp 2173 20585 20745
intro 20746
mp 2176 20584 20747
intro 20748
intro 20749
intro 20750
gen 20751
gen 20752
gen 20753
gen 20754
mp 2185 20440 20755
intro 20756
+ 127 1619
= 20327 20758
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
+ 142 6374
= 20338 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
+ 281 6389
+ 479 4881
= 20774 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
* 629 463
+ 479 20783
= 20784 20766
imp 20785 89
all 20786
imp 20787 89
spec 20780 69 3458
* 281 69
+ 142 20790
* 281 70
+ 127 20792
= 20791 20793
spec 20786 70 3458
= 20784 1
* 19261 5
+ 142 20797
* 7176 17
+ 479 20799
= 20800 1
+ 479 19261
= 20802 1
= 20327 1
+ 127 19669
* 7176 5
+ 142 20806
= 20807 1
* 17 281
* 1 20809
+ 20810 127
* 629 163
+ 142 20812
= 1 20813
= 20813 1
+ 127 20810
spec 10077 20810 10078
= 20813 143
= 20812 1
* 281 3768
= 6849 1
* 1 19261
= 7177 59
spec 7825 17 7826
refl 20822
law 20825
subst 20823 19261 20809 20824 20826
* 7865 17
* 7185 1
* 5 6374
= 20829 20830
spec 85 281 5549
spec 20831 17 20832
* 1619 17
= 7198 3487
spec 7825 1 7826
refl 20834
law 20837
subst 20835 1619 7865 20836 20838
= 1 7198
spec 6393 1 6394
spec 7803 17 20841
subst 20840 20834 20820 20842 20838
subst 20821 20834 20828 20839 20843
subst 20821 20828 20822 20833 20844
subst 20821 20822 20810 20827 20845
= 20812 6374
refl 20792
law 20848
subst 20847 70 3768 3895 20849
subst 20819 20820 20810 20846 20850
refl 20793
law 20852
subst 20818 20792 20810 20851 20853
subst 20815 20816 20811 20817 20854
subst 20814 20793 20811 20855 20853
= 20807 143
= 20806 1
* 20809 1
* 7172 5
= 20860 1
* 17 7865
* 127 7185
= 20863 1
* 3768 281
spec 5548 281 5550
* 70 281
* 163 629
= 20868 6477
refl 20867
law 20870
subst 20869 70 3768 3895 20871
= 1 20868
spec 7193 281 19953
subst 20873 20867 20862 20874 20871
subst 20864 20867 20865 20872 20875
subst 20864 20865 20810 20866 20876
* 17 1619
* 127 6859
= 20879 368
refl 20878
law 20881
subst 20880 1619 7865 20836 20882
* 7172 1
* 127 6374
= 20884 20885
spec 19951 281 19952
spec 20886 1 20887
subst 20861 20878 20862 20883 20888
subst 20861 20862 20810 20877 20889
= 20806 64
refl 19669
law 20892
subst 20891 19261 20809 20824 20893
subst 20858 20859 20810 20890 20894
refl 20805
law 20896
subst 20857 19669 20810 20895 20897
subst 20808 20816 20811 20817 20898
subst 20808 20811 20793 20856 20899
+ 142 64
= 20327 20901
= 1 7176
refl 19261
law 20904
subst 20903 19261 479 3458 20905
refl 1472
law 20907
subst 20902 479 19261 20906 20908
subst 20804 20805 20793 20900 20909
subst 20803 1472 20793 20910 3458
+ 479 3768
= 20800 20912
refl 20798
law 20914
subst 20913 19261 479 3458 20915
subst 20801 1471 20793 20911 20916
* 5 20809
+ 20918 142
= 1 20800
+ 142 20918
spec 9814 20918 9815
= 20800 9073
= 20799 1
* 20809 5
* 7172 17
= 20926 1
* 5 281
* 17 20928
* 17 629
* 127 20930
= 20931 1
* 5555 281
= 19939 19958
spec 7194 17 7195
spec 20934 281 20935
* 69 281
* 463 629
= 20938 6477
refl 20937
law 20940
subst 20939 69 5555 19237 20941
= 1 20938
= 2228 19896
spec 19951 5 19952
spec 20944 281 20945
subst 20943 20937 20929 20946 20941
subst 20932 20937 20933 20942 20947
subst 20932 20933 20918 20936 20948
* 17 1617
* 629 17
* 127 20951
= 20952 368
spec 7825 5 7826
refl 20950
law 20955
subst 20953 1617 20928 20954 20956
spec 20886 5 20887
subst 20927 20950 20929 20957 20958
subst 20927 20929 20918 20949 20959
= 20799 3768
refl 20797
law 20962
subst 20961 19261 20809 20824 20963
subst 20924 20925 20918 20960 20964
subst 20923 20797 20918 20965 20915
subst 20801 20921 20919 20922 20966
subst 20920 20798 20919 20967 20915
= 20784 9073
= 20783 1
* 281 5555
* 629 2270
= 20972 1
* 5 19261
* 17 7176
= 20975 70
refl 20974
law 20977
subst 20976 19261 20809 20824 20978
* 20928 17
* 20930 1
* 17 6374
= 20981 20982
spec 7194 281 7195
spec 20983 17 20984
* 1617 17
* 20951 127
= 20987 3487
refl 20986
law 20989
subst 20988 1617 20928 20954 20990
= 1 20987
* 20951 1
* 629 70
= 20993 20994
spec 6393 5 6394
spec 20995 17 20996
subst 20992 20986 20971 20997 20990
subst 20973 20986 20980 20991 20998
subst 20973 20980 20974 20985 20999
subst 20973 20974 20918 20979 21000
= 20783 6374
refl 20790
law 21003
subst 21002 69 5555 19237 21004
subst 20970 20971 20918 21001 21005
refl 20791
law 21007
subst 20969 20790 20918 21006 21008
subst 20796 20921 20919 20922 21009
subst 20796 20919 20798 20968 21010
subst 20796 20798 20793 20917 21011
mp 20794 20795 21012
intro 21013
mp 20788 20789 21014
intro 21015
mp 20782 3458 21016
intro 21017
gen 21018
mp 1475 3458 21019
intro 21020
dne 21021
mp 20773 3458 21022
intro 21023
gen 21024
mp 1478 3458 21025
intro 21026
dne 21027
mp 20765 3458 21028
intro 21029
gen 21030
mp 2155 3458 21031
intro 21032
dne 21033
intro 21034
intro 21035
gen 21036
gen 21037
gen 21038
gen 21039
mp 2162 20757 21040
intro 21041
mp 2136 3458 3458
intro 21043
intro 21044
mp 2138 3458 21045
intro 21046
dne 21047
mp 2135 21048 7943
intro 21049
dne 21050
mp 398 3458 21051
mp 2138 3458 11245
intro 21053
dne 21054
mp 289 3458 21055
imp 608 289
imp 483 21057
all 21058
imp 21059 89
imp 1676 21060
imp 21061 89
imp 21062 89
imp 10946 21063
mp 21062 3458 3458
intro 21065
intro 21066
mp 21064 3458 21067
intro 21068
dne 21069
mp 21059 3458 3458
intro 21071
intro 21072
mp 21061 21070 21073
intro 21074
dne 21075
spec 21058 1 21076
mp 608 21077 3458
mp 289 21078 3458
intro 21079
intro 21080
gen 21081
mp 2142 21056 21082
intro 21083
mp 2145 21052 21084
intro 21085
intro 21086
gen 21087
gen 21088
gen 21089
mp 2152 21042 21090
intro 21091
mp 102 3458 19772
mp 92 3458 8538
gen 11735
mp 2123 21094 21095
intro 21096
mp 2126 21093 21097
intro 21098
gen 21099
mp 2130 21092 21100
intro 21101
intro 19495
intro 21103
gen 21104
intro 21105
gen 21106
gen 21107
mp 2120 21102 21108
intro 21109
imp 12138 1046
imp 20529 21111
spec 1760 1 3458
spec 1759 127 21113
spec 21112 17 21114
mp 608 21115 3458
mp 2156 21116 3458
mp 289 15703 21117
mp 398 21118 3458
intro 21119
intro 21120
gen 21121
intro 21122
intro 21123
gen 21124
gen 21125
gen 21126
mp 2115 21110 21127
intro 21128
= 17593 2068
imp 21130 89
all 21131
imp 21132 89
+ 2073 671
= 17 21134
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 21133 21139
imp 21140 89
imp 21141 89
imp 2065 21142
imp 21143 89
imp 21144 89
imp 261 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 2664 2650
imp 21154 89
imp 21155 89
imp 261 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 2761 119
imp 21164 21165
= 672 13615
imp 21167 89
all 21168
imp 21169 89
+ 13620 142
= 17 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 21170 21176
imp 21177 89
imp 21178 89
imp 13612 21179
imp 21180 89
imp 21181 89
imp 261 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 13640 119
imp 21190 21191
all 21192
spec 8008 183 8009
spec 21193 1 21194
spec 21166 6 21195
mp 2093 21196 3458
imp 2664 13799
imp 21198 89
imp 21199 89
imp 261 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 13597 21208
imp 9384 21209
imp 903 3818
all 21211
all 21212
imp 21213 954
imp 21214 89
imp 21215 89
imp 261 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
all 21222
imp 21223 89
imp 1924 21224
imp 14860 21225
all 21226
spec 969 127 3458
spec 21227 17 21228
spec 21210 5 21229
mp 2051 21230 3458
mp 2011 21231 3458
mp 21153 21197 21232
intro 21233
mp 2095 3458 21234
spec 21166 5 21195
mp 2093 21236 3458
imp 13599 2761
imp 9384 21238
imp 21213 923
imp 21240 89
imp 21241 89
imp 261 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 1926 21250
imp 14860 21251
all 21252
spec 938 127 3458
spec 21253 17 21254
spec 21239 5 21255
mp 2051 21256 3458
mp 2013 21257 3458
mp 13594 21237 21258
intro 21259
mp 2096 21235 21260
intro 21261
intro 21262
intro 21263
gen 21264
gen 21265
gen 21266
gen 21267
mp 2105 21129 21268
intro 21269
imp 2093 119
imp 13594 21271
all 21272
all 21273
imp 2055 21274
all 21275
imp 8388 8113
imp 21277 89
imp 21278 89
imp 261 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 8844 119
imp 21287 21288
all 21289
all 21290
ind 2055
imp 8413 206
spec 1960 17 3458
spec 21293 1 21294
mp 8844 21295 3458
subst 1056 1 0 21296 4427
spec 21293 5 21294
mp 21287 21298 3458
subst 1421 0 1 21297 21299
intro 21300
intro 21301
gen 21302
gen 21303
mp 21291 21292 21304
imp 13597 17819
imp 13599 1421
imp 21307 89
imp 21306 21308
imp 21309 89
imp 21310 89
imp 9384 21311
imp 21312 89
imp 21313 89
all 21314
imp 13643 209
imp 13645 119
imp 21317 89
imp 21316 21318
imp 21319 89
imp 21320 89
imp 9408 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 2761 21326
imp 13668 209
imp 13670 119
imp 21329 89
imp 21328 21330
imp 21331 89
imp 21332 89
imp 8004 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21250 21338
all 21339
spec 2026 127 3458
spec 21340 17 21341
spec 21327 5 21342
mp 13594 21343 3458
imp 18794 89
imp 21345 89
imp 9408 21346
imp 21347 89
imp 21348 89
all 21349
imp 18045 209
imp 18046 119
imp 21352 89
imp 21351 21353
imp 21354 89
imp 21355 89
imp 9115 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 13640 21361
imp 15280 1997
imp 21363 89
imp 21364 89
imp 261 21365
imp 21366 89
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 15307 209
imp 15309 119
imp 21375 89
imp 21374 21376
imp 21377 89
imp 21378 89
imp 21373 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 15414 21384
all 21385
spec 2026 142 3458
spec 21386 127 21387
spec 21362 5 21388
mp 21164 21389 3458
mp 18794 3458 18867
intro 21391
dne 21392
mp 13645 21393 3458
subst 1263 17 1 21394 3562
imp 9104 4666
imp 21396 89
imp 21397 89
imp 261 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 9115 1421
imp 21406 21407
imp 19125 119
imp 18834 21409
all 21410
spec 21411 5 3458
spec 21408 1 21412
mp 9397 21413 3458
mp 9408 21414 3458
subst 1421 1 17 21395 21415
imp 13643 18510
imp 13645 1420
imp 21418 89
imp 21417 21419
mp 21418 3458 3458
intro 21421
intro 21422
mp 21420 3458 21423
intro 21424
dne 21425
mp 13645 21426 3458
subst 3553 5 17 21416 21427
mp 3552 3458 21428
intro 21429
mp 18794 3458 18962
intro 21431
dne 21432
mp 13643 21433 3458
subst 1263 17 208 21434 3562
= 183 208
subst 21436 5 1 21415 13962
subst 13986 208 17 21435 21437
mp 21417 3458 3458
intro 21439
intro 21440
mp 21420 3458 21441
intro 21442
dne 21443
mp 13643 21444 3458
subst 3553 6 17 21438 21445
mp 3552 3458 21446
intro 21447
mp 13645 21430 21448
intro 21449
dne 21450
intro 21451
mp 21345 3458 3458
intro 21453
intro 21454
mp 21347 3458 21455
intro 21456
dne 21457
mp 21345 21452 21458
intro 21459
mp 9408 3458 3458
intro 21461
intro 21462
mp 21347 3458 21463
intro 21464
dne 21465
mp 9408 21460 21466
intro 21467
mp 21348 21468 3458
mp 3552 3458 21469
intro 21470
gen 21471
mp 21350 21390 21472
intro 21473
dne 21474
intro 21475
mp 21310 3458 3458
intro 21477
intro 21478
mp 21312 3458 21479
intro 21480
dne 21481
mp 21310 21476 21482
intro 21483
mp 9384 3458 3458
intro 21485
intro 21486
mp 21312 3458 21487
intro 21488
dne 21489
mp 9384 21484 21490
intro 21491
mp 21313 21492 3458
mp 37 3458 21493
intro 21494
gen 21495
mp 21315 21344 21496
intro 21497
dne 21498
intro 21499
intro 21500
gen 21501
gen 21502
intro 21503
gen 21504
mp 21276 21305 21505
gen 21506
mp 2057 21270 21507
intro 21508
imp 21315 89
imp 13643 16011
= 127 1
imp 13645 21512
imp 21513 89
imp 21511 21514
imp 21515 89
imp 21516 89
imp 9408 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
* 673 17
s 21523
= 7 21524
imp 21525 89
all 21526
imp 21527 89
* 1 21524
+ 21529 5
= 127 21530
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
imp 21528 21535
imp 21536 89
imp 21537 89
all 21538
= 479 273
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
imp 271 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
all 21549
spec 450 5 3458
spec 21550 1 21551
spec 448 127 21552
imp 18045 19790
imp 18046 3553
imp 21555 89
imp 21554 21556
imp 21557 89
imp 21558 89
imp 9115 21559
imp 21560 89
imp 21561 89
all 21562
imp 21563 89
spec 21562 1 3458
= 142 254
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
imp 252 21570
imp 21571 89
= 281 273
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
imp 271 21577
imp 21578 89
= 281 304
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 302 21584
imp 21585 89
imp 2573 21586
= 281 318
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 317 21592
imp 21593 89
imp 2575 21594
imp 21595 89
imp 21587 21596
imp 21597 89
imp 21579 21598
imp 2522 21599
all 21600
all 21601
= 184 2542
imp 21603 89
all 21604
imp 21605 89
+ 2547 17
= 142 21607
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 21606 21612
imp 21613 89
imp 21614 89
imp 21602 21615
imp 21616 89
imp 21617 89
imp 21572 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
spec 9406 17 3458
= 246 3686
imp 21625 89
all 21626
imp 21627 89
* 1 3686
+ 21629 0
= 127 21630
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 21628 21635
imp 21636 89
* 296 142
s 21638
= 295 21639
imp 21640 89
all 21641
imp 21642 89
* 1 21639
+ 21644 6
= 479 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 21643 21650
imp 21651 89
imp 1971 21652
= 7 21639
imp 21654 89
all 21655
imp 21656 89
+ 21644 5
= 479 21658
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
imp 21657 21663
imp 21664 89
imp 1973 21665
imp 21666 89
imp 21653 21667
imp 21668 89
imp 857 21669
imp 1965 21670
all 21671
all 21672
imp 21673 21538
imp 21674 89
imp 21675 89
imp 21637 21676
imp 21677 89
spec 21621 5 3458
mp 21637 3458 3458
= 775 2626
imp 21681 89
all 21682
imp 21683 89
= 7 499
imp 21685 89
all 21686
imp 21687 89
* 1 499
+ 21689 5
= 281 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21688 21695
imp 21696 89
* 940 479
s 21698
= 295 21699
imp 21700 89
all 21701
imp 21702 89
* 1 21699
+ 21704 6
= 281 21705
imp 21706 89
all 21707
imp 21708 89
imp 21709 89
imp 21703 21710
imp 21711 89
imp 9769 21712
= 7 21699
imp 21714 89
all 21715
imp 21716 89
+ 21704 5
= 281 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21717 21723
imp 21724 89
imp 9771 21725
imp 21726 89
imp 21713 21727
imp 21728 89
imp 21697 21729
imp 21684 21730
* 296 281
s 21732
= 295 21733
imp 21734 89
all 21735
imp 21736 89
* 1 21733
+ 21738 6
= 629 21739
imp 21740 89
all 21741
imp 21742 89
imp 21743 89
imp 21737 21744
imp 21745 89
imp 3811 21746
= 7 21733
imp 21748 89
all 21749
imp 21750 89
+ 21738 5
= 629 21752
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
imp 21751 21757
imp 21758 89
imp 3813 21759
imp 21760 89
imp 21747 21761
imp 21762 89
imp 638 21763
imp 13609 21764
all 21765
spec 21766 5 3458
spec 21731 1 21767
= 9953 2058
imp 21769 89
all 21770
imp 21771 89
= 775 800
imp 21773 89
all 21774
imp 21775 89
= 7260 5
imp 21777 89
all 21778
imp 21779 89
imp 21780 4637
imp 21776 21781
= 672 17
imp 21783 89
all 21784
imp 21785 89
imp 123 3644
imp 21786 21787
all 21788
spec 140 6 3458
spec 21789 281 21790
spec 21782 899 21791
mp 1965 21792 3458
spec 117 281 3458
mp 21772 21793 21794
mp 2062 21768 21795
mp 857 21796 3458
intro 21797
intro 21798
gen 21799
gen 21800
mp 21673 3458 21801
mp 21537 21802 3458
intro 21803
mp 21675 21680 21804
intro 21805
mp 21678 21679 21806
intro 21807
mp 21623 21624 21808
intro 21809
mp 9408 3458 21810
* 2066 17
s 21812
= 295 21813
imp 21814 89
all 21815
imp 21816 89
* 1 21813
+ 21818 6
= 127 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
imp 21817 21824
imp 21825 89
= 672 21813
imp 21827 89
all 21828
imp 21829 89
+ 21818 142
= 127 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 21830 21836
imp 21837 89
* 2634 127
s 21839
= 3377 21840
imp 21841 89
all 21842
imp 21843 89
* 1 21840
+ 21845 479
= 142 21846
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
imp 21844 21851
imp 21852 89
= 7 21840
imp 21854 89
all 21855
imp 21856 89
+ 21845 5
= 142 21858
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
imp 21857 21863
imp 21864 89
imp 21865 3553
imp 21853 21866
* 13613 142
s 21868
= 184 21869
imp 21870 89
all 21871
imp 21872 89
* 1 21869
+ 21874 17
= 479 21875
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 21873 21880
imp 21881 89
= 7 21869
imp 21883 89
all 21884
imp 21885 89
+ 21874 5
= 479 21887
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
imp 21886 21892
imp 21893 89
imp 21894 119
imp 21882 21895
all 21896
= 184 499
imp 21898 89
all 21899
imp 21900 89
+ 21689 17
= 281 21902
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 21901 21907
imp 21908 89
imp 21697 119
imp 21909 21910
all 21911
all 21912
= 629 573
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
imp 571 21918
imp 21919 89
= 629 727
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 726 21925
imp 21926 89
imp 21927 119
imp 21920 21928
all 21929
all 21930
all 21931
spec 740 17 3458
spec 21932 5 21933
spec 21913 671 21934
spec 21897 127 21935
spec 21867 208 21936
mp 21838 21937 3458
imp 13643 21826
= 7 21813
imp 21940 89
all 21941
imp 21942 89
+ 21818 5
= 127 21944
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 21943 21949
imp 21950 89
imp 13645 21951
imp 21952 89
imp 21939 21953
= 3377 673
imp 21955 89
all 21956
imp 21957 89
= 3954 899
imp 21959 89
all 21960
imp 21961 89
* 899 127
s 21963
= 7 21964
imp 21965 89
all 21966
imp 21967 89
* 1 21964
+ 21969 5
= 142 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21968 21975
imp 21976 89
= 295 21840
imp 21978 89
all 21979
imp 21980 89
+ 21845 6
= 142 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21981 21987
imp 21988 89
imp 18045 21989
imp 18046 21865
imp 21991 89
imp 21990 21992
imp 21993 89
imp 21977 21994
imp 21962 21995
imp 2062 21670
all 21997
spec 21998 142 3458
spec 21996 1 21999
spec 107 671 3458
mp 21958 22000 22001
mp 21537 22002 3458
mp 21939 3458 3458
intro 22004
intro 22005
mp 21954 22003 22006
intro 22007
dne 22008
mp 13643 22009 3458
mp 21826 21938 22010
intro 22011
mp 21511 3458 22012
spec 21867 1 21936
mp 21838 22014 3458
mp 21952 3458 3458
intro 22016
intro 22017
mp 21954 22003 22018
intro 22019
dne 22020
mp 13645 22021 3458
mp 21951 22015 22022
intro 22023
mp 21513 22013 22024
intro 22025
mp 21516 21811 22026
intro 22027
mp 21519 21565 22028
intro 22029
mp 21564 3458 22030
intro 22031
gen 22032
mp 21539 21553 22033
intro 22034
dne 22035
intro 22036
mp 922 3458 3458
intro 22038
intro 22039
mp 924 3458 22040
intro 22041
dne 22042
mp 922 22037 22043
intro 22044
mp 906 3458 3458
intro 22046
intro 22047
mp 924 3458 22048
intro 22049
dne 22050
mp 906 22045 22051
intro 22052
mp 925 3458 3458
intro 22054
intro 22055
mp 927 3458 22056
intro 22057
dne 22058
mp 925 22053 22059
intro 22060
mp 261 3458 3458
intro 22062
intro 22063
mp 927 3458 22064
intro 22065
dne 22066
mp 261 22061 22067
intro 22068
mp 928 22069 3458
mp 21522 3458 22070
intro 22071
gen 22072
mp 930 3458 22073
intro 22074
dne 22075
mp 21510 3458 22076
intro 22077
gen 22078
mp 933 3458 22079
intro 22080
dne 22081
intro 22082
gen 22083
gen 22084
gen 22085
mp 2027 21509 22086
intro 22087
= 672 3686
imp 22089 89
all 22090
imp 22091 89
+ 21629 142
= 127 22093
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
imp 22092 22098
imp 22099 89
= 7 3686
imp 22101 89
all 22102
imp 22103 89
+ 21629 5
= 127 22105
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 22104 22110
imp 22111 89
imp 22112 21512
imp 22100 22113
= 184 3662
imp 22115 89
all 22116
imp 22117 89
* 1 3662
+ 22119 17
= 142 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22118 22125
imp 22126 89
= 7 3662
imp 22128 89
all 22129
imp 22130 89
+ 22119 5
= 142 22132
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
imp 22131 22137
imp 22138 89
imp 22139 119
imp 22127 22140
all 22141
= 281 573
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 571 22147
imp 22148 89
= 281 727
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
imp 726 22154
imp 22155 89
imp 22156 119
imp 22149 22157
all 22158
all 22159
all 22160
spec 740 5 3458
spec 22161 1 22162
spec 738 0 22163
spec 22142 17 22164
spec 22114 0 22165
mp 1946 22166 3458
mp 261 22167 3458
intro 22168
mp 1946 3458 3458
intro 22170
intro 22171
mp 1948 3458 22172
intro 22173
dne 22174
mp 1946 22169 22175
intro 22176
mp 1934 3458 3458
intro 22178
intro 22179
mp 1948 3458 22180
intro 22181
dne 22182
mp 1934 22177 22183
intro 22184
mp 1949 3458 3458
intro 22186
intro 22187
mp 1951 3458 22188
intro 22189
dne 22190
mp 1949 22185 22191
intro 22192
mp 1951 3458 22064
intro 22194
dne 22195
mp 261 22193 22196
intro 22197
mp 1952 22198 3458
mp 1230 3458 22199
intro 22200
gen 22201
mp 1954 3458 22202
intro 22203
dne 22204
mp 1127 3458 22205
intro 22206
gen 22207
mp 1957 3458 22208
intro 22209
dne 22210
intro 22211
gen 22212
gen 22213
mp 1961 22088 22214
intro 22215
+ 248 1
= 22217 69
imp 22218 89
all 22219
imp 22220 89
= 7 248
imp 22222 89
all 22223
imp 22224 89
= 184 3686
imp 22226 89
all 22227
imp 22228 89
= 3783 5
imp 22230 89
all 22231
imp 22232 89
imp 22233 201
imp 22229 22234
s 55
spec 4640 22236 4641
spec 22235 59 22237
= 208 22236
spec 6560 22236 6561
= 1 248
= 248 1
= 248 208
spec 56 1 3458
refl 22236
law 22245
subst 22243 55 1 22244 22246
subst 22242 208 10245 11218 22247
subst 22242 10245 246 11200 22248
subst 22241 22236 246 22249 22246
subst 6559 246 22236 22250 11219
mp 22239 22240 22251
mp 22225 22238 22252
= 1216 69
imp 22254 89
all 22255
imp 22256 89
= 3783 463
imp 22258 89
all 22259
imp 22260 89
imp 3444 22233
imp 22261 22262
= 3663 17
imp 22264 89
all 22265
imp 22266 89
= 3663 5
imp 22268 89
all 22269
imp 22270 89
imp 123 22271
imp 22267 22272
all 22273
spec 140 22236 3458
spec 22274 59 22275
spec 22263 59 22276
= 3783 1377
imp 22278 89
all 22279
imp 22280 89
imp 123 22281
imp 355 22282
imp 2947 22283
all 22284
spec 3792 5 3793
spec 22285 1 22286
spec 3790 1 22287
mp 1072 22288 11196
mp 206 3458 3610
intro 22290
mp 3478 3484 22291
mp 359 22289 22292
mp 107 22293 5623
mp 22221 22277 22294
= 59 59
imp 7966 3444
spec 125 59 3458
spec 22297 59 22298
mp 22296 22299 7926
mp 22257 22295 22300
mp 22221 22253 22301
intro 22302
intro 22303
gen 22304
gen 22305
mp 1918 22216 22306
intro 22307
spec 1770 1 3458
mp 1750 22309 3458
subst 398 5 1049 3458 3458
mp 1335 22310 22311
intro 22312
intro 22313
intro 22314
gen 22315
gen 22316
mp 1910 22308 22317
intro 22318
all 10239
imp 22320 89
spec 1889 1 3458
spec 1888 51 22322
mp 1751 3458 3458
intro 22324
intro 22325
mp 1754 10300 22326
intro 22327
dne 22328
imp 10773 89
mp 1059 3458 3458
intro 22331
intro 22332
mp 1061 3458 22333
intro 22334
dne 22335
spec 1058 1049 22336
mp 1331 10902 3458
mp 1335 22337 22338
mp 1204 3458 3458
intro 22340
intro 22341
mp 1214 3458 22342
intro 22343
dne 22344
mp 1204 10775 22345
mp 10774 22346 10778
intro 22347
mp 22330 22339 22348
subst 1209 1049 1 22349 8548
mp 1209 3458 22350
intro 22351
mp 1722 22329 22352
mp 1750 22323 22353
mp 22321 22354 10263
intro 22355
intro 22356
gen 22357
mp 1904 22319 22358
intro 22359
imp 490 89
mp 1810 3458 3458
intro 22362
intro 22363
mp 1812 3458 22364
intro 22365
dne 22366
imp 402 394
spec 221 5 3458
spec 22368 17 22369
mp 22361 22370 3458
mp 132 22367 22371
subst 1056 1 0 22372 4427
subst 1331 0 1 22373 10843
mp 1331 3458 22374
intro 22375
= 128 142
imp 22377 89
all 22378
imp 22379 89
imp 22380 487
imp 147 206
imp 22382 89
imp 22381 22383
imp 22384 89
imp 22385 1331
= 127 1746
imp 22387 89
all 22388
imp 22389 89
imp 22390 1775
imp 1775 22390
imp 22392 89
imp 22391 22393
imp 22394 89
all 22386
imp 22396 22395
imp 22395 22396
imp 22398 89
imp 22397 22399
imp 20088 475
imp 10001 206
imp 22402 89
imp 22401 22403
imp 22404 89
imp 22405 1331
all 22406
= 142 1746
imp 22408 89
all 22409
imp 22410 89
imp 22411 1750
imp 1750 22411
imp 22413 89
imp 22412 22414
imp 22415 89
imp 22407 22416
imp 22416 22407
imp 22418 89
imp 22417 22419
imp 22420 89
imp 478 22421
spec 1885 17 3458
spec 22422 5 22423
mp 490 22424 3458
mp 22398 3458 3458
intro 22426
intro 22427
mp 22400 22425 22428
intro 22429
dne 22430
mp 22391 3458 8908
mp 22392 22432 8908
intro 22433
mp 22395 22431 22434
spec 22386 1 22435
mp 1813 22436 3458
mp 1331 3458 22437
intro 22438
mp 22361 22376 22439
intro 22440
dne 22441
intro 22442
gen 22443
intro 22444
intro 22445
gen 22446
gen 22447
mp 1890 22360 22448
intro 22449
imp 1831 89
imp 22451 1775
imp 1775 22451
imp 22453 89
imp 22452 22454
spec 1755 5 3458
mp 22453 3458 3458
intro 22457
intro 22458
mp 22455 22456 22459
intro 22460
dne 22461
mp 1775 22462 3458
imp 20006 391
imp 9494 206
imp 22465 89
imp 22464 22466
imp 22467 89
imp 22468 1331
all 22469
imp 10870 1331
imp 1331 10870
imp 22472 89
imp 22471 22473
imp 22474 89
imp 22470 22475
imp 22475 22470
imp 22477 89
imp 22476 22478
imp 22479 89
imp 394 22480
spec 1866 5 3458
spec 22481 1 22482
mp 219 22483 3458
mp 1860 3458 3458
intro 22485
intro 22486
mp 1863 22484 22487
intro 22488
dne 22489
mp 1859 22490 3458
mp 1833 3458 3458
intro 22492
intro 22493
mp 1835 22491 22494
intro 22495
dne 22496
mp 1331 22497 3458
mp 1831 22463 22498
intro 22499
mp 1722 22329 22500
intro 22501
mp 1874 3458 22502
mp 22452 3458 3458
intro 22504
intro 22505
mp 22455 22456 22506
intro 22507
dne 22508
mp 1750 10306 3458
mp 1832 3458 3458
intro 22511
intro 22512
mp 1835 22491 22513
intro 22514
dne 22515
mp 1831 22516 3458
mp 1331 22510 22517
intro 22518
mp 22451 22509 22519
intro 22520
mp 1875 22503 22521
intro 22522
intro 22523
mp 1879 3458 22524
mp 1861 3458 3458
intro 22526
intro 22527
mp 1863 22484 22528
intro 22529
dne 22530
spec 1872 1 3458
mp 1868 3458 3458
intro 22533
intro 22534
mp 1871 22532 22535
intro 22536
dne 22537
mp 1831 22463 3458
intro 22539
mp 1875 3458 3458
intro 22541
intro 22542
mp 1877 3458 22543
intro 22544
dne 22545
mp 1750 22546 3458
mp 1775 22540 22547
intro 22548
mp 1797 22538 22549
intro 22550
mp 1832 3458 22551
imp 1775 89
imp 22553 1831
imp 1831 22553
imp 22555 89
imp 22554 22556
spec 1872 5 3458
mp 22554 3458 3458
intro 22559
intro 22560
mp 22557 22558 22561
intro 22562
dne 22563
mp 1331 22510 3458
intro 22565
mp 1874 3458 3458
intro 22567
intro 22568
mp 1877 3458 22569
intro 22570
dne 22571
mp 1775 22572 3458
mp 1750 22566 22573
intro 22574
mp 22553 22564 22575
intro 22576
mp 1833 22552 22577
intro 22578
mp 1836 22531 22579
intro 22580
mp 1880 22525 22581
intro 22582
intro 22583
gen 22584
gen 22585
mp 1886 22450 22586
intro 22587
mp 1722 22329 3458
mp 1750 3458 22589
intro 22590
dne 22591
intro 22592
mp 1868 3458 22593
intro 22566
mp 1869 22594 22595
intro 22596
gen 22597
mp 1873 22588 22598
intro 22599
imp 22468 89
all 22601
imp 22602 89
spec 1817 5 3458
spec 22603 1 22604
imp 10870 1831
imp 1831 10870
imp 22607 89
imp 22606 22608
imp 22609 89
+ 142 1731
+ 127 1310
= 22611 22612
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 22610
imp 22610 22619
imp 22621 89
imp 22620 22622
+ 479 1731
= 22624 1820
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
all 22629
imp 22630 89
= 142 1327
imp 22632 89
all 22633
imp 22634 89
imp 22635 1331
imp 1331 22635
imp 22637 89
imp 22636 22638
imp 22639 89
imp 22631 22640
imp 22640 22631
imp 22642 89
imp 22641 22643
imp 22644 89
spec 1842 17 3458
spec 22645 5 22646
mp 22620 3458 3458
intro 22648
intro 22649
mp 22623 22647 22650
intro 22651
dne 22652
+ 142 1310
= 1819 22654
imp 22655 89
all 22656
imp 22657 89
imp 22658 89
all 22659
imp 22660 89
= 22611 1820
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
+ 17 1731
= 22669 22654
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 22668 22676
= 22669 22612
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
imp 1827 22684
all 22685
spec 1399 1049 3458
spec 22686 5 22687
spec 22677 17 22688
imp 22661 1335
imp 1335 22661
imp 22691 89
imp 22690 22692
+ 479 1310
= 22611 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 1335
imp 1335 22701
imp 22703 89
imp 22702 22704
imp 22705 89
imp 487 22706
= 22624 22612
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
all 22712
imp 22713 89
imp 22714 1335
imp 1335 22714
imp 22716 89
imp 22715 22717
imp 22718 89
imp 133 22719
all 22720
imp 22619 1335
imp 1335 22619
imp 22723 89
imp 22722 22724
imp 22725 89
imp 120 22726
all 22727
all 22728
spec 1856 1049 3458
spec 22729 5 22730
spec 22721 17 22731
spec 22707 1 22732
mp 1809 3458 3458
intro 22734
intro 22735
mp 1812 3458 22736
intro 22737
dne 22738
mp 490 22739 3458
mp 216 22733 22740
mp 22691 3458 3458
intro 22742
intro 22743
mp 22693 22741 22744
intro 22745
dne 22746
spec 22386 1 3458
mp 1813 22748 3458
mp 1331 10902 22749
mp 1335 22747 22750
mp 22661 22689 22751
mp 22619 22653 22752
mp 22610 3458 22753
intro 22754
gen 22755
mp 1815 22605 22756
intro 22757
dne 22758
intro 22759
mp 1860 3458 22760
mp 22690 3458 3458
intro 22762
intro 22763
mp 22693 22741 22764
intro 22765
dne 22766
= 22669 22694
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
all 22772
imp 22773 89
imp 22631 22774
spec 22686 17 22687
spec 22775 5 22776
mp 22621 3458 3458
intro 22778
intro 22779
mp 22623 22647 22780
intro 22781
dne 22782
mp 22610 22783 3458
mp 22619 22777 22784
mp 22661 22767 22785
mp 1335 11278 22786
intro 22787
gen 22788
intro 22789
mp 1861 22761 22790
intro 22791
intro 22792
gen 22793
gen 22794
mp 1867 22600 22795
intro 22796
+ 148 1462
= 1471 22798
imp 22799 89
all 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
imp 22805 1847
imp 1847 22805
imp 22807 89
imp 22806 22808
+ 9078 1619
= 1618 22810
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 12138
imp 12138 22817
imp 22819 89
imp 22818 22820
imp 22821 89
+ 1493 6374
= 20544 22823
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
all 22828
imp 22829 89
imp 22830 17618
imp 17618 22830
imp 22832 89
imp 22831 22833
imp 22834 89
all 22835
spec 1508 127 3458
spec 22836 17 22837
spec 22822 1 22838
mp 22806 3458 3458
intro 22840
intro 22841
mp 22809 22839 22842
intro 22843
dne 22844
= 1 150
refl 25
law 22847
subst 22846 25 5 3458 22848
subst 20537 5 25 22849 3458
mp 22805 22845 22850
intro 22851
mp 1848 3458 22852
mp 22807 3458 3458
intro 22854
intro 22855
mp 22809 22839 22856
intro 22857
dne 22858
mp 1847 22859 3458
subst 20537 25 5 3458 22860
intro 22861
mp 1849 22853 22862
intro 22863
intro 22864
gen 22865
gen 22866
gen 22867
gen 22868
mp 1857 22797 22869
intro 22870
+ 0 1310
= 22669 22872
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22879 1335
spec 1375 1049 3458
spec 22880 1 22881
= 1819 22872
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 22668 1827
imp 22661 22890
imp 1827 22668
imp 22619 22892
all 22893
all 22894
spec 1556 1049 3458
spec 22895 1 22896
spec 22894 5 22897
spec 22891 0 22898
spec 22677 1 22688
mp 1827 22900 3458
mp 22684 22899 22901
imp 1335 22879
spec 1491 1049 3458
spec 22903 5 22904
imp 1831 10889
imp 10889 1831
imp 22907 89
imp 22906 22908
spec 1340 5 3458
mp 22906 3458 3458
intro 22911
intro 22912
mp 22909 22910 22913
intro 22914
dne 22915
mp 1831 22916 3458
mp 10889 22905 22917
mp 22889 22902 22918
mp 22879 22882 22919
mp 1335 11278 22920
intro 22921
mp 1832 3458 22922
mp 22907 3458 3458
intro 22924
intro 22925
mp 22909 22910 22926
intro 22927
dne 22928
spec 22880 5 22881
imp 1827 22631
imp 22714 22931
all 22932
spec 22895 5 22896
spec 22933 1 22934
spec 22893 0 22935
spec 22686 1 22687
spec 22685 5 22937
mp 22684 22938 22901
mp 1827 22936 22939
spec 22903 1 22904
mp 1335 22941 22338
mp 22879 22940 22942
mp 22889 22930 22943
mp 10889 22929 22944
intro 22945
mp 1833 22923 22946
intro 22947
intro 22948
mp 1837 3458 22949
+ 51 1731
= 22951 1820
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
+ 51 1310
= 1819 22959
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
= 22611 22959
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 22958 22668
imp 22973 22974
spec 22933 51 22934
spec 22975 1 22976
imp 1300 1189
= 1311 127
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
imp 1309 22983
imp 22984 89
imp 1305 22985
imp 22986 89
imp 22978 22987
imp 22988 89
imp 22989 89
all 22990
imp 1706 89
all 22992
imp 22993 89
spec 1298 5 3458
spec 22994 1049 22995
imp 1300 1263
= 1311 142
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
imp 1309 23002
imp 23003 89
imp 1305 23004
imp 23005 89
imp 22997 23006
imp 23007 89
imp 23008 290
imp 10870 89
all 23009
imp 23010 23011
imp 23011 23010
imp 23013 89
imp 23012 23014
spec 1729 17 3458
mp 23012 3458 3458
intro 23017
intro 23018
mp 23015 23016 23019
intro 23020
dne 23021
mp 23010 23022 3458
spec 23009 1 23023
mp 22989 23024 3458
spec 22685 17 22937
imp 23008 22774
spec 20425 1049 20426
spec 23027 1 23028
mp 22989 23029 3458
mp 22676 23026 23030
subst 22631 1 51 23025 23031
mp 22973 3458 23032
intro 23033
gen 23034
mp 22991 22996 23035
intro 23036
dne 23037
mp 22966 22977 23038
= 22669 22959
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
spec 22685 51 22937
imp 1322 89
all 23048
spec 1297 1049 20078
imp 22989 290
all 23051
imp 22451 23052
imp 23052 22451
imp 23054 89
imp 23053 23055
spec 1729 5 3458
mp 23053 3458 3458
intro 23058
intro 23059
mp 23056 23057 23060
intro 23061
dne 23062
mp 22607 3458 3458
intro 23064
intro 23065
mp 22609 3458 23066
intro 23067
dne 23068
mp 1831 23069 3458
mp 10870 3458 23070
intro 23071
mp 22451 23063 23072
spec 23051 1 23073
mp 1322 23074 3458
imp 22989 22676
imp 1706 20521
all 23077
spec 1456 5 3458
spec 23078 1049 23079
spec 23076 1 23080
mp 1322 23081 3458
mp 22684 22938 23082
subst 22668 1 51 23075 23083
mp 22966 3458 23084
intro 23085
gen 23086
mp 23049 23050 23087
intro 23088
dne 23089
mp 23046 23047 23090
mp 22958 23039 23091
mp 1827 3458 23092
intro 23093
+ 0 1731
= 23095 1820
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
= 22611 22872
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23102 22668
imp 23109 23110
spec 22933 0 22934
spec 23111 1 23112
mp 22889 23113 22918
spec 22685 0 22937
mp 1835 3458 22513
intro 23116
dne 23117
mp 1831 23118 3458
mp 1331 10902 23119
mp 1335 22941 23120
mp 22879 23115 23121
mp 23102 23114 23122
mp 1827 3458 23123
intro 23124
mp 22451 23094 23125
intro 23126
dne 23127
intro 23128
mp 1838 22950 23129
intro 23130
gen 23131
gen 23132
mp 1843 22871 23133
intro 23134
spec 22368 1 22369
mp 215 23136 3458
imp 22385 89
all 23138
imp 23139 89
spec 23138 1 3458
mp 1809 3458 8908
dne 9230
intro 23143
mp 1810 23142 23144
intro 23145
mp 1813 23141 23146
intro 23147
mp 23140 3458 23148
intro 23149
gen 23150
mp 218 23137 23151
intro 23152
dne 23153
mp 1816 3458 23154
intro 23155
= 11204 5
imp 219 23157
= 0 0
imp 123 23159
imp 23160 89
imp 23158 23161
imp 23162 89
spec 1814 0 3458
= 9434 1
spec 228 5 8521
mp 219 23166 3458
mp 123 23167 3458
subst 23165 1 5 23168 11209
intro 23169
mp 23158 3458 23170
intro 3568
mp 23160 23171 23172
intro 23173
mp 23163 23164 23174
intro 23175
mp 1816 3458 23176
intro 23177
mp 215 23156 23178
intro 23179
dne 23180
gen 23181
gen 23182
mp 1818 23135 23183
intro 23184
= 1050 1784
imp 23186 89
all 23187
imp 23188 89
imp 1789 1054
imp 23189 23190
imp 123 1054
imp 1072 23192
all 23193
spec 140 1049 3458
spec 23194 1784 23195
spec 23191 1 23196
= 1050 6
imp 23198 89
all 23199
imp 23200 89
imp 359 23201
spec 190 51 3458
spec 23202 1049 23203
mp 1305 23204 4907
mp 23189 23197 23205
mp 1789 23206 3458
mp 1054 11754 23207
mp 8871 23208 4428
intro 23209
mp 1055 4652 23210
imp 10859 89
spec 10858 1 3458
spec 1778 1 3458
spec 1777 5 23214
mp 10889 3458 22917
intro 23216
mp 22451 22509 23217
mp 1775 23215 23218
mp 398 23219 3458
mp 1750 7941 23220
intro 23221
mp 1799 7949 23222
intro 23223
mp 1802 23213 23224
intro 23225
intro 23226
mp 398 23227 7946
intro 23228
mp 1062 23229 7954
intro 23230
mp 1763 23231 3458
mp 23212 3458 23232
intro 23233
gen 23234
mp 1765 23211 23235
intro 23236
dne 23237
mp 1805 3458 23238
intro 23239
= 1049 5
= 1049 1
imp 23242 89
imp 1789 23243
spec 204 1049 3458
spec 23244 5 23245
mp 10315 23246 3458
= 1 1731
subst 10785 51 1 4428 11557
refl 1310
law 23250
subst 23248 1310 1049 23249 23251
subst 23242 1310 5 3458 23252
mp 23241 23247 23253
intro 23254
mp 1055 4652 23255
imp 608 1797
imp 23257 89
imp 23258 89
imp 1062 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
spec 23262 1 3458
imp 1354 1046
imp 1676 23266
spec 1759 5 21113
spec 23267 17 23268
mp 398 23269 3458
* 5 1049
= 23271 17
spec 1674 1049 3458
* 17 1049
= 23274 1
+ 5 5
= 1 3461
= 3461 1
* 4441 5
* 4441 17
= 23280 1
+ 247 247
+ 3685 3685
= 23283 1
+ 5 247
+ 17 3685
= 23286 25
refl 23285
law 23288
subst 23287 247 5 8068 23289
= 23283 16215
refl 23282
law 23292
subst 23291 247 5 8068 23293
subst 23284 23285 23276 23290 23294
spec 4463 5 4470
subst 23281 23282 23276 23295 23296
= 3461 3768
refl 1731
law 23299
subst 23298 1049 4441 4489 23300
subst 23278 23279 23276 23297 23301
subst 23277 1731 23276 23302 23300
* 5 4441
* 17 4441
= 23305 1
+ 10956 10956
+ 19386 19386
= 23308 1
+ 5 10956
+ 17 19386
= 23311 25
refl 23310
law 23313
subst 23312 10956 5 10957 23314
+ 1 19386
= 23308 23316
refl 23307
law 23318
subst 23317 10956 5 10957 23319
subst 23309 23310 23276 23315 23320
* 17 246
+ 19386 70
= 23322 23323
* 127 8
+ 163 368
= 23325 23326
all 23327
spec 74 5 3458
spec 23328 51 23329
spec 23324 51 23330
subst 23306 23307 23276 23321 23331
= 23274 70
refl 23271
law 23334
subst 23333 1049 4441 4489 23335
subst 23275 23304 23276 23332 23336
subst 23275 23276 1731 23303 23337
subst 23275 1731 17 3458 23338
mp 23272 23273 23339
intro 23340
mp 1676 23270 23341
mp 289 3458 23342
spec 1782 1 3458
mp 1062 23344 3458
= 1791 127
imp 23346 89
all 23347
imp 23348 89
= 1791 142
imp 23350 89
all 23351
imp 23352 89
spec 23351 1 3458
* 1790 5
= 23355 1
* 1049 59
* 1049 69
= 23358 1
= 23358 1310
refl 23357
law 23361
subst 23360 59 17 3458 23362
subst 23359 3461 127 3458 23363
= 1 23358
* 1049 64
= 23366 23355
subst 1189 5 1049 3458 4577
* 1049 1731
= 23369 1
+ 1 1327
+ 1 23371
= 1 23355
* 11392 1
* 11392 5
= 23375 1
* 11391 1
+ 55 23377
* 11391 5
+ 247 23379
= 23380 1
+ 1 23377
+ 5 23379
= 23383 8
= 23379 1
+ 55 4461
+ 247 23279
= 23387 1
+ 1 4461
+ 5 23279
= 23390 8
= 23279 1
= 23282 1
+ 1 55
= 23285 8
refl 23394
law 23396
subst 23395 55 1 22244 23397
+ 1 247
= 23282 23399
refl 4462
law 23401
subst 23400 55 1 22244 23402
subst 23393 23394 1327 23398 23403
spec 4463 1 4470
subst 23392 4462 1327 23404 23405
refl 23389
law 23407
subst 23391 4461 1327 23406 23408
+ 1 23279
= 23387 23410
refl 23386
law 23412
subst 23411 55 1 22244 23413
subst 23388 23389 23371 23409 23414
= 23377 23386
spec 4468 4441 4469
spec 23416 1 23417
subst 23385 23386 23371 23415 23418
refl 23382
law 23420
subst 23384 23377 23371 23419 23421
+ 1 23379
= 23380 23423
refl 23378
law 23425
subst 23424 55 1 22244 23426
subst 23381 23382 23372 23422 23427
= 23374 23378
spec 4468 11391 4469
spec 23429 1 23430
subst 23376 23378 23372 23428 23431
= 23355 64
refl 1791
law 23434
subst 23433 1790 11392 11464 23435
subst 23356 23374 23372 23432 23436
subst 23373 1791 23372 23437 23435
* 4441 1327
* 4441 23276
= 23440 1
+ 1327 1327
+ 23276 1
+ 5 8
= 23443 23444
spec 22 1 15532
spec 23445 1327 23446
* 51 1327
+ 23448 23448
* 51 23276
+ 23450 23450
= 23451 1
+ 1327 23448
+ 23276 23450
= 23454 23443
= 23450 1
spec 8572 1 8573
spec 8571 1 23457
subst 23456 4462 1327 23404 23458
refl 23453
law 23460
subst 23455 23448 1327 23459 23461
+ 1 23450
= 23451 23463
refl 23449
law 23465
subst 23464 23448 1327 23459 23466
subst 23452 23453 23442 23462 23467
spec 4463 1327 4470
subst 23441 23449 23442 23468 23469
subst 23441 23442 23372 23447 23470
* 4441 1310
* 4441 1731
= 23473 4461
= 1731 1
= 1731 64
subst 23476 1049 4441 4489 23251
subst 23475 4461 1327 23406 23477
refl 23472
law 23479
subst 23474 1310 1327 23478 23480
* 1 1731
= 23369 23482
* 1049 1310
refl 23484
law 23485
subst 23483 1049 4441 4489 23486
subst 23370 23472 23439 23481 23487
subst 23370 23439 23372 23471 23488
subst 23370 23372 1791 23438 23489
subst 23367 1049 5 23368 23490
subst 23365 23357 1791 23491 23362
subst 23356 23357 127 23364 23492
mp 23346 23354 23493
intro 23494
mp 23353 3458 23495
intro 23496
gen 23497
mp 397 3458 23498
intro 23499
dne 23500
mp 23349 3458 23501
intro 23502
mp 1780 23345 23503
mp 1750 23343 23504
intro 23505
mp 10854 7949 23506
intro 23507
mp 10857 23265 23508
intro 23509
intro 23510
mp 398 23511 7946
intro 23512
mp 1062 23513 7954
intro 23514
mp 1763 23515 3458
mp 23264 3458 23516
intro 23517
gen 23518
mp 1765 23256 23519
intro 23520
dne 23521
mp 23212 3458 23522
intro 23523
gen 23524
mp 1334 3458 23525
intro 23526
dne 23527
mp 1805 3458 23528
intro 23529
mp 1769 23240 23530
intro 23531
dne 23532
intro 23533
intro 23534
gen 23535
mp 1808 23185 23536
intro 23537
intro 22353
intro 23539
gen 23540
mp 1783 23538 23541
intro 23542
imp 1354 1335
imp 10874 23544
spec 10892 5 10893
spec 23545 1 23546
mp 10889 23547 22917
mp 1046 23548 3458
mp 1335 22310 23549
intro 23550
mp 22451 22509 23551
intro 23552
intro 23553
gen 23554
gen 23555
mp 1779 23543 23556
intro 23557
mp 1335 11278 3458
mp 1331 22510 23559
intro 23560
intro 23561
gen 23562
mp 1771 23558 23563
intro 23564
imp 494 1767
all 23566
all 23567
imp 4609 1767
spec 23567 208 3458
spec 23569 1 23570
mp 4605 23571 4613
gen 23572
intro 23573
all 23569
imp 23567 23575
all 23576
imp 4623 1767
all 23578
ind 23567
mp 23579 23580 4650
spec 1147 1 3458
mp 359 10330 22292
mp 8872 23583 10366
mp 1054 23582 23584
mp 1063 23585 3458
imp 1062 1185
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
imp 534 1767
spec 23592 1 3458
mp 494 23593 3458
mp 1054 11754 3458
mp 8871 23595 4428
intro 23596
mp 1055 23594 23597
imp 608 89
imp 1062 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
spec 23602 1 3458
mp 1676 23270 3458
mp 289 7949 23606
intro 23607
mp 23588 23605 23608
intro 23609
intro 23610
mp 398 23611 7946
intro 23612
mp 1062 23613 7954
intro 23614
mp 1763 23615 3458
mp 23604 3458 23616
intro 23617
gen 23618
mp 1765 23598 23619
intro 23620
dne 23621
intro 23622
mp 494 3458 3458
intro 23624
intro 23625
mp 1138 3458 23626
intro 23627
dne 23628
mp 494 23623 23629
intro 23630
mp 1138 3458 11757
intro 23632
dne 23633
mp 1054 23631 23634
intro 23635
mp 1139 3458 3458
intro 23637
intro 23638
mp 1141 3458 23639
intro 23640
dne 23641
mp 1139 23636 23642
intro 23643
mp 1141 3458 7943
intro 23645
dne 23646
mp 398 23644 23647
intro 23648
mp 1142 23649 3458
mp 23591 3458 23650
intro 23651
gen 23652
mp 1144 23586 23653
intro 23654
dne 23655
mp 1766 3458 23656
intro 23657
imp 92 89
imp 1062 23659
imp 23660 89
spec 1764 1 3458
mp 92 7949 8538
intro 23663
mp 23661 23662 23664
intro 23665
mp 1766 3458 23666
intro 23667
mp 1063 23658 23668
intro 23669
dne 23670
mp 1766 3458 23671
intro 23672
imp 1215 1769
imp 23674 89
spec 1764 1049 3458
mp 1215 3458 3458
subst 1335 0 1 8087 10792
mp 1335 23677 23678
intro 23679
mp 23675 23676 23680
intro 23681
mp 1766 3458 23682
intro 23683
mp 207 23673 23684
intro 23685
dne 23686
intro 23687
intro 23688
imp 1235 1767
spec 23690 1 3458
mp 534 23691 8226
intro 23692
gen 23693
mp 23567 23689 23694
intro 23695
gen 23696
intro 23697
gen 23698
mp 23577 23581 23699
mp 23568 23574 23700
mp 1768 23565 23701
intro 23702
= 19928 17
spec 11123 59 3458
* 479 69
= 23706 1
* 4131 5
= 23708 1
= 23708 64
refl 19708
law 23711
subst 23710 1377 127 3458 23712
subst 23709 368 17 3458 23713
= 1 23708
* 479 70
= 19663 23716
spec 12524 5 12525
spec 23717 1 23718
subst 23715 19708 19928 23719 23712
subst 23707 19708 17 23714 23720
mp 23704 23705 23721
intro 23722
mp 11125 3458 23723
intro 23724
gen 23725
mp 371 3458 23726
intro 23727
dne 23728
mp 12597 3458 23729
intro 23730
gen 23731
mp 371 3458 23732
intro 23733
dne 23734
intro 23735
intro 23736
gen 23737
gen 23738
gen 23739
mp 1761 23703 23740
intro 23741
imp 1300 206
+ 1731 1
= 23744 17
imp 23745 89
imp 1309 23746
imp 23747 89
imp 23748 89
all 23749
imp 23750 89
imp 1305 23751
imp 23752 89
imp 23743 23753
imp 23754 89
imp 23755 89
all 23756
spec 1261 1 3458
spec 1260 1049 23758
= 17 1732
spec 22388 5 3458
+ 3461 51
= 1 23762
= 23762 1
imp 1300 1127
+ 3461 1
= 23766 127
imp 23767 89
imp 1309 23768
imp 23769 89
imp 23770 89
all 23771
imp 23772 89
imp 1305 23773
imp 23774 89
imp 23765 23775
imp 23776 89
imp 1300 1230
+ 3463 1
= 23779 142
imp 23780 89
imp 1309 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 1305 23786
imp 23787 89
imp 23778 23788
imp 23789 89
imp 23008 23767
imp 23790 23791
= 23766 479
imp 23793 89
imp 1309 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 1305 23799
imp 23800 89
imp 23765 23801
imp 23802 89
imp 1300 2948
= 1311 479
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 1309 23809
imp 23810 89
imp 1305 23811
imp 23812 89
imp 23804 23813
imp 23814 89
= 23744 142
imp 23815 23816
imp 23803 23817
all 23818
= 1236 281
imp 23820 89
imp 1235 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 604 23826
imp 23827 89
imp 1231 23828
imp 23829 89
imp 1230 6860
= 1265 281
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 534 23836
imp 23837 89
imp 604 23838
imp 23839 89
imp 23831 23840
imp 23841 89
= 1216 479
imp 23842 23843
imp 23830 23844
all 23845
all 23846
spec 1444 17 3458
spec 23847 1049 23848
spec 23819 5 23849
spec 23792 1 23850
mp 23777 23851 3458
mp 22989 23852 3458
= 23762 23766
subst 1056 1 51 23025 4427
refl 1732
law 23856
subst 23854 51 1 23855 23857
subst 23764 23744 17 23853 23858
subst 23763 1732 17 23859 23857
mp 23760 23761 23860
intro 23861
mp 22390 3458 23862
intro 23863
gen 23864
mp 22991 22996 23865
intro 23866
dne 23867
mp 1775 3458 23868
intro 23869
gen 23870
mp 23757 23759 23871
intro 23872
dne 23873
intro 23874
mp 1751 3458 23875
subst 1189 5 1746 3458 4577
spec 1744 1 3458
subst 1722 1746 5 23877 23878
mp 22451 3458 23879
intro 23880
gen 23881
mp 1749 3458 23882
intro 23883
dne 23884
intro 23885
mp 1752 23876 23886
intro 23887
gen 23888
mp 1756 23742 23889
intro 23890
spec 1738 1 3458
imp 1743 1737
imp 1737 1743
imp 23894 89
imp 23893 23895
spec 1340 1746 3458
mp 23893 3458 3458
intro 23898
intro 23899
mp 23896 23897 23900
intro 23901
dne 23902
mp 1743 23903 3458
mp 1737 23892 23904
intro 23905
gen 23906
mp 1745 23891 23907
intro 23908
= 1310 23762
imp 23910 89
spec 1735 5 3458
spec 23911 1 23912
mp 1733 23913 3458
mp 89 3458 23914
intro 23915
gen 23916
mp 1735 3458 23917
intro 23918
dne 23919
intro 23920
gen 23921
mp 1739 23909 23922
intro 23923
imp 219 89
s 23762
+ 23926 1
= 23927 23762
imp 23928 89
all 23929
imp 23930 89
spec 196 1732 3458
+ 23762 1
= 23933 23762
imp 23934 89
all 23935
imp 23936 89
+ 3463 51
s 23938
+ 23939 1
= 23940 23938
imp 23941 89
all 23942
imp 23943 89
+ 23938 1
= 23945 5
imp 23946 89
all 23947
imp 23948 89
= 23940 5
imp 23950 89
all 23951
imp 23952 89
imp 23949 23953
imp 23944 23954
+ 3465 51
s 23956
+ 23957 1
= 23958 17
imp 23959 89
all 23960
imp 23961 89
= 23958 5
imp 23963 89
all 23964
imp 23965 89
imp 123 23966
imp 23962 23967
all 23968
s 1732
spec 140 23970 3458
spec 23969 1732 23971
spec 23955 1732 23972
* 1049 183
+ 23974 1
= 23975 23762
imp 23976 89
all 23977
imp 23978 89
= 23927 23974
imp 23980 89
all 23981
imp 23982 89
* 1049 413
= 23940 23984
imp 23985 89
all 23986
imp 23987 89
+ 23984 1
= 23989 5
imp 23990 89
all 23991
imp 23992 89
imp 23993 23953
imp 23988 23994
* 1049 6
spec 23969 23996 23971
spec 23995 1732 23997
= 23970 23996
= 23926 1
imp 24000 23953
spec 125 23970 3458
spec 24001 23996 24002
+ 51 23276
+ 51 24004
= 1 23974
= 23974 1
* 4441 4464
* 4441 3694
= 24009 1
+ 4464 4464
+ 3694 3694
= 24012 1
+ 5 4464
+ 51 24014
+ 17 3694
+ 51 24016
= 24017 246
spec 16287 5 16288
refl 24015
law 24020
subst 24018 24014 24004 24019 24021
spec 16172 4464 16173
subst 24013 24015 24005 24022 24023
+ 16176 16176
+ 16179 16179
= 24026 1
+ 4464 16176
+ 3694 16179
= 24029 16170
refl 24028
law 24031
subst 24030 16176 4464 16222 24032
+ 1 16179
= 24026 24034
refl 24025
law 24036
subst 24035 16176 4464 16222 24037
subst 24027 24028 24011 24033 24038
spec 4463 4464 4470
subst 24010 24025 24011 24039 24040
subst 24010 24011 24005 24024 24041
* 4441 6
* 4441 183
= 24044 4461
refl 24043
law 24046
subst 24045 6 4464 14002 24047
= 23974 16128
refl 23996
law 24050
subst 24049 1049 4441 4489 24051
subst 24007 24043 24008 24048 24052
subst 24007 24008 24005 24042 24053
subst 24006 23996 24005 24054 24051
+ 24004 51
+ 17 17
+ 51 24057
+ 24058 51
= 24059 1
+ 23276 51
+ 51 24061
+ 24057 51
+ 51 24063
= 24064 246
= 24063 1
+ 5 11201
+ 17 3697
= 24068 25
refl 24067
law 24070
subst 24069 11201 4464 13989 24071
+ 24057 1
+ 17 25
= 24073 24074
= 174 16159
all 24076
spec 23 5 3458
spec 24077 5 24078
spec 24075 51 24079
subst 24066 24067 24014 24072 24080
subst 24066 24014 24004 24019 24081
refl 24062
law 24083
subst 24065 24061 24004 24082 24084
+ 24058 1
+ 51 24073
= 24086 24087
spec 11406 23276 11407
spec 24088 51 24089
subst 24060 24062 24005 24085 24090
s 24004
= 1 24059
+ 24004 0
s 24094
+ 24058 0
s 24096
= 24097 208
add0 24004
law 24099
refl 24095
law 24101
subst 24098 24094 24004 24100 24102
addS 24004 0
law 24104
subst 24060 24095 24092 24103 24105
refl 24056
law 24107
subst 24093 24056 24092 24106 24108
= 23926 208
= 23762 10245
subst 24111 1731 23276 23302 23857
subst 23764 24061 24004 24082 24112
refl 23970
law 24114
subst 24110 1732 24004 24113 24115
subst 24000 24092 24056 24109 24116
subst 24000 24056 24005 24091 24117
subst 24000 24005 23996 24055 24118
mp 23999 24003 24119
mp 23983 23998 24120
= 23744 23762
imp 24122 89
all 24123
imp 24124 89
= 23975 1731
imp 24126 89
all 24127
imp 24128 89
= 23989 3461
imp 24130 89
all 24131
imp 24132 89
= 23766 5
imp 24134 89
all 24135
imp 24136 89
imp 24137 23993
imp 24133 24138
* 1049 671
+ 24140 1
= 24141 17
imp 24142 89
all 24143
imp 24144 89
= 24141 5
imp 24146 89
all 24147
imp 24148 89
imp 123 24149
imp 24145 24150
all 24151
spec 140 23996 3458
spec 24152 1310 24153
spec 24139 1732 24154
= 23989 1731
imp 24156 89
all 24157
imp 24158 89
imp 4637 24159
imp 1204 24160
= 23766 1731
imp 24162 89
all 24163
imp 24164 89
imp 123 24165
imp 1204 24166
all 24167
= 23766 163
imp 24169 89
all 24170
imp 24171 89
imp 123 24172
imp 2350 24173
all 24174
all 24175
spec 172 1049 3458
spec 24176 1049 24177
spec 24168 6 24178
spec 24161 1 24179
mp 1204 24180 10776
spec 669 1 3458
spec 668 5 24182
mp 23925 24183 3458
mp 201 24181 24184
mp 24129 24155 24185
imp 23475 24137
spec 125 1310 3458
spec 24187 1732 24188
mp 1733 24189 3458
mp 24125 24186 24190
mp 23979 24121 24191
mp 23931 23973 24192
spec 107 1732 3458
mp 23937 24193 24194
mp 23931 23932 24195
mp 89 3458 24196
intro 24197
s 3461
+ 24199 1
= 24200 3461
imp 24201 89
all 24202
imp 24203 89
spec 196 1731 3458
= 23766 3461
imp 24206 89
all 24207
imp 24208 89
s 3463
+ 24210 1
= 24211 3463
imp 24212 89
all 24213
imp 24214 89
= 23779 5
imp 24216 89
all 24217
imp 24218 89
= 24211 5
imp 24220 89
all 24221
imp 24222 89
imp 24219 24223
imp 24215 24224
s 3465
+ 24226 1
= 24227 17
imp 24228 89
all 24229
imp 24230 89
= 24227 5
imp 24232 89
all 24233
imp 24234 89
imp 123 24235
imp 24231 24236
all 24237
spec 140 3242 3458
spec 24238 1731 24239
spec 24225 1731 24240
= 23744 3461
imp 24242 89
all 24243
imp 24244 89
= 24200 1731
imp 24246 89
all 24247
imp 24248 89
= 24211 3461
imp 24250 89
all 24251
imp 24252 89
imp 24137 24223
imp 24253 24254
spec 24238 1310 24239
spec 24255 1731 24256
= 3242 1310
= 24199 1
imp 24259 24223
spec 125 3242 3458
spec 24260 1310 24261
subst 23248 1310 1732 3458 23251
subst 23763 1732 24004 24113 23857
s 23276
= 1 24063
+ 23276 0
s 24267
+ 24057 0
s 24269
= 24270 208
add0 23276
law 24272
refl 24268
law 24274
subst 24271 24267 23276 24273 24275
addS 23276 0
law 24277
subst 24066 24268 24265 24276 24278
refl 24061
law 24280
subst 24266 24061 24265 24279 24281
= 24199 208
refl 3242
law 24284
subst 24283 1731 23276 23302 24285
subst 24259 24265 24061 24282 24286
subst 24259 24061 24004 24082 24287
subst 24259 24004 1732 24264 24288
subst 24259 1732 1310 24263 24289
mp 24258 24262 24290
mp 24249 24257 24291
spec 24168 1 24178
spec 24167 5 24293
mp 1204 24294 10776
mp 219 24295 3458
mp 24245 24292 24296
mp 24204 24241 24297
spec 107 1731 3458
mp 24209 24298 24299
mp 24204 24205 24300
mp 89 3458 24301
intro 24302
mp 23925 24198 24303
intro 24304
dne 24305
intro 24306
gen 24307
gen 24308
mp 1736 23924 24309
intro 24310
imp 22989 1323
spec 1325 5 3458
spec 24312 1 24313
mp 1322 24314 3458
imp 206 10889
imp 10889 206
imp 24317 89
imp 24316 24318
imp 206 10874
imp 10874 206
imp 24321 89
imp 24320 24322
imp 24323 89
imp 22989 24324
imp 206 10946
imp 10946 206
imp 24327 89
imp 24326 24328
imp 24329 89
imp 1706 24330
all 24331
spec 1684 5 3458
spec 24332 1049 24333
spec 24325 1 24334
mp 1322 24335 3458
mp 24316 3458 3458
intro 24337
intro 24338
mp 24319 24336 24339
intro 24340
dne 24341
mp 206 24342 3458
mp 10889 22929 24343
mp 1831 3458 24344
intro 24345
mp 207 24315 24346
intro 24347
gen 24348
intro 24349
mp 1725 3458 24350
= 0 51
= 246 51
imp 24353 89
all 24354
imp 24355 89
spec 3504 51 3505
spec 350 0 3458
mp 24356 24357 24358
spec 23051 1 3458
mp 1322 24360 3458
imp 22989 206
all 24362
imp 1831 24363
imp 24363 1831
imp 24365 89
imp 24364 24366
spec 1720 5 3458
mp 24364 3458 3458
intro 24369
intro 24370
mp 24367 24368 24371
intro 24372
dne 24373
mp 1831 24374 3458
spec 24362 1 24375
mp 1322 24376 3458
subst 1056 1 0 24377 4427
subst 3477 1 51 24361 24378
mp 24352 24359 24379
mp 89 3458 24380
intro 24381
gen 24382
mp 23049 23050 24383
intro 24384
dne 24385
intro 24386
intro 24387
mp 1726 24351 24388
intro 24389
gen 24390
mp 1730 24311 24391
intro 24392
imp 1294 206
all 24394
imp 359 24395
imp 20449 24396
spec 1712 1 3458
spec 1711 0 24398
spec 24397 1049 24399
mp 22879 24400 22942
= 4441 1049
spec 1303 51 3458
mp 24402 24403 8549
intro 24404
mp 1305 24401 24405
intro 24406
mp 1716 3458 24407
spec 24362 1 3458
mp 1322 24409 3458
subst 22668 1 0 24410 23083
mp 22889 3458 24411
intro 24412
gen 24413
mp 23049 23050 24414
intro 24415
dne 24416
mp 22879 22882 24417
mp 1335 11278 24418
intro 24419
mp 1717 24408 24420
intro 24421
gen 24422
mp 1721 24393 24423
intro 24424
imp 1235 119
imp 2192 24426
imp 1544 24427
all 24428
spec 1534 5 3458
spec 24429 1 24430
spec 1532 17 24431
= 20476 1446
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
all 24437
imp 24438 89
+ 281 1379
= 1378 24440
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
+ 281 1377
= 24448 1380
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 24455 1387
imp 24447 24456
+ 127 1617
= 24458 20530
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
= 20327 20530
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24465 24472
imp 20765 24473
all 24474
all 24475
spec 1556 5 3458
spec 24476 1 24477
spec 1554 127 24478
spec 24457 17 24479
imp 1230 2948
= 1265 479
imp 24482 89
all 24483
imp 24484 89
imp 24485 89
imp 534 24486
imp 24487 89
imp 604 24488
imp 24489 89
imp 24481 24490
imp 24491 89
= 1388 24440
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 24492 24499
imp 1127 6860
= 1283 281
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
imp 494 24506
imp 24507 89
imp 355 24508
imp 24509 89
imp 24501 24510
imp 24511 89
+ 629 368
= 1365 24513
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24512 24520
all 24521
spec 1456 127 3458
spec 24522 5 24523
spec 24500 1 24524
mp 1706 24525 3458
mp 20521 24480 24526
mp 24439 24527 3458
mp 1453 24432 24528
mp 1703 3458 3458
intro 24530
intro 24531
mp 1705 3458 24532
intro 24533
dne 24534
= 246 413
imp 24536 89
all 24537
imp 24538 89
= 246 671
imp 24540 89
all 24541
imp 24542 89
imp 3644 359
imp 24543 24544
spec 3511 183 3512
spec 24545 5 24546
imp 112 350
spec 190 0 3458
spec 24548 17 24549
mp 20122 24550 20124
mp 24539 24547 24551
mp 4633 24552 3458
mp 355 24535 24553
mp 1701 24554 23626
intro 24555
dne 24556
mp 494 24529 24557
mp 4633 24558 3458
intro 24559
gen 24560
intro 24561
intro 24562
gen 24563
gen 24564
gen 24565
mp 1713 24425 24566
intro 24567
= 20467 1366
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
+ 0 1379
= 1388 24576
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 24583 1354
spec 1375 5 3458
spec 24584 17 24585
+ 17 1459
= 24587 1472
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
all 24592
imp 24593 89
imp 1544 24594
all 24595
spec 1399 5 3458
spec 24596 1 24597
spec 1397 17 24598
+ 479 1379
= 1388 24600
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
imp 1276 24607
spec 20425 5 20426
spec 24608 1 24609
mp 1294 24610 3458
mp 1453 24599 24611
subst 20507 1 0 3458 24612
mp 24575 24586 24613
intro 24614
mp 1677 3458 24615
imp 1230 206
= 1265 0
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
imp 534 24622
imp 24623 89
imp 604 24624
imp 24625 89
imp 24617 24626
imp 24627 89
imp 24628 89
all 24629
imp 1669 89
all 24631
imp 24632 89
spec 1298 0 3458
spec 24633 5 24634
imp 2186 206
+ 1379 5
= 24637 0
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 1235 24642
imp 24643 89
imp 474 24644
imp 24645 89
imp 24636 24646
imp 24647 89
imp 24648 206
spec 1671 17 3458
spec 24649 1 24650
mp 24628 24651 3458
= 20493 24576
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
imp 24659 119
imp 119 24659
imp 24661 89
imp 24660 24662
= 17 142
imp 2186 24664
= 775 142
imp 24666 89
all 24667
imp 24668 89
+ 1379 127
= 24670 479
imp 24671 89
all 24672
imp 24673 89
imp 24674 89
imp 24669 24675
imp 24676 89
imp 474 24677
imp 24678 89
imp 24665 24679
imp 24680 89
+ 281 1459
+ 0 1462
= 24682 24683
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24690 1421
imp 1421 24690
imp 24692 89
imp 24691 24693
imp 24694 89
imp 24648 24695
imp 24681 24696
= 5 479
imp 1585 24698
= 1592 281
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
imp 622 24704
imp 24705 89
imp 1591 24706
imp 24707 89
imp 24699 24708
imp 24709 89
imp 1585 206
= 1605 0
imp 24712 89
all 24713
imp 24714 89
imp 24715 89
imp 1414 24716
imp 24717 89
imp 1591 24718
imp 24719 89
imp 24711 24720
imp 24721 89
+ 629 1617
+ 0 1619
= 24723 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24731 119
imp 119 24731
imp 24733 89
imp 24732 24734
imp 24735 89
imp 24722 24736
imp 24710 24737
all 24738
= 5 281
imp 12107 24740
= 20180 629
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
imp 793 24746
imp 24747 89
imp 3801 24748
imp 24749 89
imp 24741 24750
imp 24751 89
imp 12107 1189
+ 1619 5
= 24754 127
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 16452 24759
imp 24760 89
imp 3801 24761
imp 24762 89
imp 24753 24763
imp 24764 89
+ 800 6859
= 24766 20766
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
all 24771
imp 24772 89
imp 24773 119
imp 119 24773
imp 24775 89
imp 24774 24776
imp 24777 89
imp 24765 24778
imp 24752 24779
all 24780
all 24781
imp 20212 1586
= 20218 142
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 1965 24788
imp 24789 89
imp 20217 24790
imp 24791 89
imp 24783 24792
imp 24793 89
imp 20212 1189
+ 6374 5
= 24796 127
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 16546 24801
imp 24802 89
imp 20217 24803
imp 24804 89
imp 24795 24805
imp 24806 89
+ 479 6389
+ 142 4881
= 24808 24809
imp 24810 89
all 24811
imp 24812 89
imp 24813 89
all 24814
imp 24815 89
imp 24816 119
imp 119 24816
imp 24818 89
imp 24817 24819
imp 24820 89
imp 24807 24821
imp 24794 24822
all 24823
all 24824
all 24825
spec 1638 17 3458
spec 24826 127 24827
spec 24782 0 24828
spec 24739 5 24829
spec 24697 1 24830
mp 1652 24831 3458
mp 24628 24832 3458
mp 24660 3458 3458
intro 24834
intro 24835
mp 24663 24833 24836
intro 24837
dne 24838
= 24587 24683
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 1847 24846
spec 1491 17 3458
spec 24847 127 24848
mp 2250 24849 3458
mp 24659 24839 24850
subst 1421 1 0 24652 24851
mp 1127 3458 24852
intro 24853
gen 24854
mp 24630 24635 24855
intro 24856
dne 24857
intro 24858
mp 1678 24616 24859
intro 24860
intro 24861
gen 24862
gen 24863
gen 24864
mp 1685 24568 24865
intro 24866
imp 1127 23159
+ 70 0
= 24869 0
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 355 24874
imp 24875 89
imp 355 24876
imp 24877 89
imp 24868 24878
imp 24879 89
= 1641 0
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
imp 850 24885
imp 24886 89
imp 604 24887
imp 24888 89
imp 1231 24889
imp 24890 89
imp 24628 119
imp 24891 24892
imp 2186 1127
= 2193 0
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
imp 2192 24899
imp 24900 89
imp 474 24901
imp 24902 89
imp 24894 24903
imp 24904 89
imp 24648 119
imp 24905 24906
all 24907
all 24893
all 24909
spec 1657 0 3458
spec 24910 5 24911
spec 24908 1 24912
spec 24893 0 24913
mp 1669 24914 3458
mp 24868 3458 23172
mp 355 3458 3458
+ 15959 0
= 24918 0
spec 24871 0 3458
+ 15960 0
= 24921 1
= 24921 11204
refl 24918
law 24924
subst 24923 15959 0 15963 24925
subst 24922 10833 0 10838 24926
mp 24919 24920 24927
intro 24928
mp 24873 24917 24929
intro 24930
intro 24931
mp 24877 24916 24932
intro 24933
mp 24880 24915 24934
intro 24935
gen 24936
gen 24937
mp 1672 24867 24938
intro 24939
imp 24669 1643
imp 24941 89
= 2193 479
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
imp 2192 24947
imp 24948 89
imp 1404 24944
imp 24950 89
imp 3552 89
imp 119 24952
= 672 479
imp 24954 89
all 24955
imp 24956 89
+ 1377 127
= 24958 479
imp 24959 89
imp 24957 24960
imp 24961 89
= 3377 281
imp 24963 89
all 24964
imp 24965 89
+ 4131 142
= 24967 281
imp 24968 89
imp 24966 24969
imp 24970 89
+ 1459 1
= 24972 281
imp 24973 89
imp 16452 24974
imp 24975 89
imp 3553 89
imp 37 24977
imp 24978 89
imp 24976 24979
imp 24971 24980
= 3954 629
imp 24982 89
all 24983
imp 24984 89
* 281 127
+ 24986 479
= 24987 629
imp 24988 89
imp 24985 24989
imp 24990 89
+ 1617 1
= 24992 629
imp 24993 89
imp 16546 24994
imp 24995 89
imp 3863 89
imp 1420 24997
imp 24998 89
imp 24996 24999
imp 24991 25000
all 25001
+ 3925 17
= 25003 800
imp 25004 89
imp 21776 25005
imp 25006 89
= 7 800
imp 25008 89
all 25009
imp 25010 89
+ 6859 1
= 25012 800
imp 25013 89
imp 25011 25014
imp 25015 89
= 142 5
imp 25017 1422
imp 25018 89
imp 25016 25019
imp 25007 25020
all 25021
all 25022
= 775 833
imp 25024 89
all 25025
imp 25026 89
+ 12788 17
= 25028 833
imp 25029 89
imp 25027 25030
imp 25031 89
= 7225 833
imp 25033 89
imp 6547 25034
imp 25035 89
imp 25036 1424
imp 25032 25037
all 25038
all 25039
all 25040
= 1406 2363
imp 25042 89
imp 1404 25043
imp 25044 89
= 1415 2363
imp 25046 89
imp 1414 25047
imp 25048 89
imp 25049 1424
imp 25045 25050
all 25051
all 25052
all 25053
all 25054
spec 1431 479 3458
spec 25055 142 25056
spec 25041 5 25057
spec 25023 127 25058
spec 25002 1 25059
spec 24981 17 25060
mp 24962 25061 3458
mp 24951 25062 3458
mp 3552 3458 3458
intro 25064
intro 25065
mp 24953 25063 25066
intro 25067
dne 25068
intro 25069
mp 1404 3458 3458
mp 24943 25071 3458
intro 25072
mp 24951 25070 25073
mp 3552 3458 25074
intro 25075
gen 25076
mp 24945 3458 25077
intro 25078
dne 25079
intro 25080
mp 24946 3458 3458
intro 25082
intro 25083
mp 24948 3458 25084
intro 25085
dne 25086
mp 24946 25081 25087
intro 25088
mp 2192 3458 3458
intro 25090
intro 25091
mp 24948 3458 25092
intro 25093
dne 25094
mp 2192 25089 25095
intro 25096
imp 2186 20178
imp 474 24949
imp 25099 89
imp 25098 25100
mp 25099 3458 3458
intro 25102
intro 25103
mp 25101 3458 25104
intro 25105
dne 25106
mp 2186 3458 3569
intro 25108
mp 3544 3551 25109
mp 474 25107 25110
mp 24949 25097 25111
intro 25112
mp 24669 3458 3458
mp 1642 25114 3458
intro 25115
mp 24942 25113 25116
mp 37 3458 25117
intro 25118
gen 25119
mp 1644 3458 25120
intro 25121
dne 25122
intro 25123
mp 1645 3458 3458
intro 25125
intro 25126
mp 1647 3458 25127
intro 25128
dne 25129
mp 1645 25124 25130
intro 25131
mp 850 3458 3458
intro 25133
intro 25134
mp 1647 3458 25135
intro 25136
dne 25137
mp 850 25132 25138
intro 25139
mp 1649 3458 3458
intro 25141
intro 25142
mp 1651 3458 25143
intro 25144
dne 25145
mp 604 25146 20129
mp 1648 25140 25147
mp 119 3458 25148
intro 25149
mp 1264 3458 3458
intro 25151
intro 25152
mp 1275 3458 25153
intro 25154
dne 25155
mp 1230 25156 3458
subst 1056 1 127 25157 4427
mp 1640 3458 3458
intro 25159
intro 25160
mp 1651 3458 25161
intro 25162
dne 25163
mp 1230 25164 3458
subst 1421 127 1 25158 25165
mp 119 3458 25166
intro 25167
mp 2237 25150 25168
intro 25169
dne 25170
intro 25171
intro 25172
gen 25173
gen 25174
gen 25175
gen 25176
mp 1658 24940 25177
intro 25178
+ 142 6859
= 25180 20545
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
= 775 281
imp 25188 89
all 25189
imp 25190 89
imp 16452 1421
imp 25191 25192
imp 25187 25193
imp 16546 119
imp 1965 25195
imp 20695 25196
all 25197
spec 1534 142 3458
spec 25198 5 25199
spec 25194 1 25200
= 24458 20328
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
all 25206
imp 25207 89
= 25180 20712
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 20710 25187
imp 25215 25216
= 24808 20359
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
= 24808 20688
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 20695 25231
imp 25224 25232
all 25233
+ 142 6453
+ 127 4934
= 25235 25236
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
+ 127 6453
+ 17 4934
= 25244 25245
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
all 25250
imp 25251 89
= 25235 25245
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
all 25257
imp 25258 89
imp 25252 25259
imp 25243 25260
all 25261
all 25262
spec 1556 142 3458
spec 25263 5 25264
spec 25234 127 25265
spec 25217 1 25266
imp 12107 2948
= 24754 479
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
imp 16452 25273
imp 25274 89
imp 3801 25275
imp 25276 89
imp 25268 25277
imp 25278 89
imp 25279 20719
spec 24522 142 24523
spec 25280 5 25281
mp 1603 25282 3458
mp 25208 25267 25283
+ 479 6374
= 20703 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
all 25290
imp 25291 89
imp 20680 20710
imp 25292 25293
+ 629 6389
= 25295 20359
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
= 25295 20688
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
imp 20695 25309
imp 25302 25310
all 25311
spec 25263 127 25264
spec 25312 17 25313
spec 25294 1 25314
mp 1627 25315 3458
= 20395 1620
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
= 20711 20339
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
imp 20552 25330
spec 20730 1 20731
spec 25331 17 25332
imp 12107 1263
= 24754 142
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
imp 16452 25339
imp 25340 89
imp 3801 25341
imp 25342 89
imp 25334 25343
imp 25344 89
= 20711 25285
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 25345 25352
spec 20425 142 20426
spec 25353 1 25354
mp 1616 25355 3458
mp 25323 25333 25356
mp 24472 25316 25357
mp 20537 25284 25358
mp 24465 25201 25359
mp 1600 3458 3458
intro 25361
intro 25362
mp 1602 3458 25363
intro 25364
dne 25365
mp 1585 3458 3877
intro 25367
mp 3854 3861 25368
mp 1591 25366 25369
mp 622 3458 3458
intro 25371
intro 25372
mp 1598 25370 25373
intro 25374
dne 25375
mp 622 25360 25376
mp 1613 3458 3458
intro 25378
intro 25379
mp 1615 3458 25380
intro 25381
dne 25382
mp 1591 25383 25369
mp 1414 3458 3458
intro 25385
intro 25386
mp 1611 25384 25387
intro 25388
dne 25389
mp 1414 25377 25390
mp 119 3458 25391
intro 25392
mp 1604 3458 3458
intro 25394
intro 25395
mp 1615 3458 25396
intro 25397
dne 25398
mp 1585 25399 3458
subst 1056 1 17 25400 4427
+ 479 1568
+ 142 48
= 25402 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
imp 25410 3552
imp 3552 25410
imp 25412 89
imp 25411 25413
+ 281 1568
= 25415 1570
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 25422 3553
imp 3553 25422
imp 25424 89
imp 25423 25425
imp 25426 89
spec 1583 127 3458
spec 25427 17 25428
mp 25411 3458 3458
intro 25430
intro 25431
mp 25414 25429 25432
intro 25433
dne 25434
+ 281 69
= 25436 20661
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
subst 25443 142 0 3458 3458
mp 25410 25435 25444
subst 3553 17 1 25401 25445
mp 1587 3458 3458
intro 25447
intro 25448
mp 1602 3458 25449
intro 25450
dne 25451
mp 1585 25452 3458
subst 1421 127 1 25446 25453
mp 119 3458 25454
intro 25455
mp 19714 25393 25456
intro 25457
dne 25458
intro 25459
mp 1628 3458 25460
= 24458 1620
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
all 25466
imp 25467 89
= 1618 20758
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
= 20703 20766
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
imp 25187 20710
imp 25482 25483
spec 25312 5 25313
spec 25484 17 25485
= 20711 20766
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
imp 25187 25493
spec 20730 5 20731
spec 25494 127 25495
mp 25208 25496 25283
mp 25475 25486 25497
subst 1189 5 1 3458 4577
subst 25352 1 5 25499 25356
mp 25468 25498 25500
intro 25501
mp 1629 25461 25502
intro 25503
intro 25504
intro 25505
gen 25506
gen 25507
gen 25508
gen 25509
gen 25510
mp 1639 25179 25511
intro 25512
+ 142 13383
= 25514 1
= 1569 1
= 1569 128
refl 1570
law 25518
subst 25517 48 0 14619 25519
subst 25516 3705 17 3711 25520
subst 25515 1570 17 25521 3458
= 1 25514
add0 127
law 25524
= 25514 143
refl 1569
law 25527
subst 25526 1568 0 8195 25528
subst 25515 3707 127 25525 25529
subst 25523 1569 127 25530 25528
subst 3553 1569 17 25522 25531
mp 3552 3458 25532
intro 25533
gen 25534
mp 1573 3458 25535
intro 25536
dne 25537
mp 37 3458 25538
intro 25539
gen 25540
mp 1576 3458 25541
intro 25542
dne 25543
intro 25544
mp 1578 3458 25545
+ 142 1568
= 25547 1570
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
all 25552
imp 25553 89
+ 17 1568
= 25555 1570
imp 25556 89
all 25557
imp 25558 89
imp 25559 89
all 25560
imp 25561 89
spec 1566 0 3458
spec 25562 5 25563
subst 25554 5 1 3458 25564
intro 25565
mp 1579 25546 25566
intro 25567
gen 25568
gen 25569
mp 1584 25513 25570
intro 25571
+ 5 15960
+ 5 70
= 25573 25574
imp 25575 89
all 25576
imp 25577 89
spec 1563 0 3458
+ 1 15959
= 25580 25580
spec 25576 0 3458
refl 25580
law 25583
mp 25581 25582 25584
intro 25585
mp 25578 25579 25586
intro 25587
gen 25588
gen 25589
mp 1567 25572 25590
intro 25591
= 25295 20775
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
+ 800 6453
+ 281 4934
= 25600 25601
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
* 800 148
+ 629 25609
= 25610 20775
imp 25611 89
all 25612
imp 25613 89
spec 25606 150 3458
* 629 150
+ 281 25616
* 629 25
+ 142 25618
= 25617 25619
spec 25612 25 3458
= 25610 1
+ 281 7176
+ 25623 6859
+ 629 7178
+ 25625 7169
= 25626 1
+ 479 20951
+ 25628 6859
+ 281 12788
+ 25630 7169
= 25631 1
+ 20338 20951
+ 281 7169
+ 25634 12788
= 25635 1
+ 20766 20951
+ 24808 12788
= 25638 1
+ 20930 142
+ 6477 25640
* 800 150
+ 479 25642
= 1 25643
= 25643 1
+ 6477 20930
+ 142 25646
* 5 800
* 127 800
+ 25648 25649
+ 479 25650
= 25651 1
+ 142 20930
+ 6477 25653
+ 479 25649
+ 25648 25655
+ 25648 1
= 25656 25657
spec 9814 20930 9815
refl 25654
law 25660
subst 25658 25653 25640 25659 25661
+ 479 25657
+ 25648 9073
= 25663 25664
spec 9875 6477 9876
spec 25665 20930 25666
subst 25652 25654 25641 25662 25667
= 25643 9073
= 25642 1
* 629 42
* 800 1520
= 25672 1
+ 6374 20951
+ 6389 12788
= 25675 1
+ 6477 20951
+ 25648 12788
= 25678 25657
spec 6422 17 6423
refl 25677
law 25681
subst 25679 20951 20930 25680 25682
+ 1 12788
= 25675 25684
spec 6422 1 6423
refl 25674
law 25687
subst 25685 6374 6477 25686 25688
subst 25676 25677 25646 25683 25689
* 800 8
+ 6389 4881
= 25691 25692
* 833 8
+ 6453 4934
= 25694 25695
all 25696
spec 74 629 3458
spec 25697 1 25698
spec 25693 17 25699
subst 25673 25674 25646 25690 25700
= 25642 4881
spec 3699 1 3700
refl 25618
law 25704
subst 25702 25 42 25703 25705
subst 25670 25671 25646 25701 25706
refl 25619
law 25708
subst 25669 25618 25646 25707 25709
subst 25645 25647 25641 25668 25710
subst 25644 25619 25641 25711 25709
+ 6477 142
+ 25713 20930
+ 25648 479
+ 25715 25649
= 25716 1
+ 25715 1
= 25718 25664
* 17 833
+ 25720 5
+ 25721 1
+ 25720 8
= 25722 25723
all 25724
spec 23 6477 3458
spec 25725 142 25726
spec 25719 20930 25727
subst 25717 25654 25641 25662 25728
+ 25713 20951
+ 25715 12788
= 25731 25718
refl 25730
law 25733
subst 25732 20951 20930 25680 25734
= 25638 25684
= 24808 1
+ 142 6477
spec 9814 6477 9815
= 24808 9073
refl 20766
law 25741
subst 25740 6374 6477 25686 25742
subst 25737 25738 25713 25739 25743
refl 25637
law 25745
subst 25736 20766 25713 25744 25746
subst 25639 25730 25714 25735 25747
subst 25639 25714 25641 25729 25748
subst 25639 25641 25619 25712 25749
= 25635 25684
refl 25633
law 25752
subst 25751 20338 20766 3458 25753
subst 25636 25637 25619 25750 25754
+ 20930 479
+ 7185 25756
= 1 25635
+ 7185 479
+ 25759 20930
+ 7187 281
+ 25761 25649
= 25762 1
+ 479 20930
+ 7185 25764
+ 281 25649
+ 7187 25766
+ 7187 1
= 25767 25768
+ 1 281
= 9872 25770
spec 15 479 3458
spec 25771 20930 25772
refl 25765
law 25774
subst 25769 25764 25756 25773 25775
+ 25761 1
+ 7187 9872
= 25777 25778
* 127 833
+ 25780 5
+ 25781 1
+ 25780 8
= 25782 25783
all 25784
spec 23 7185 3458
spec 25785 479 25786
spec 25779 20930 25787
subst 25763 25765 25757 25776 25788
+ 25759 20951
+ 25761 12788
= 25791 25777
refl 25790
law 25793
subst 25792 20951 20930 25680 25794
= 25634 1
+ 479 7185
spec 25771 7185 25772
= 25634 9872
refl 20338
law 25800
subst 25799 6859 7185 7200 25801
subst 25796 25797 25759 25798 25802
subst 25751 20338 25759 25803 25753
subst 25636 25790 25760 25795 25804
subst 25636 25760 25757 25789 25805
subst 25758 25633 25757 25806 25753
+ 25756 7185
+ 25649 281
+ 25809 7187
= 25810 1
+ 20930 25759
+ 25649 25768
+ 25649 1
+ 7187 25814
= 25813 25815
* 142 833
+ 25817 8
+ 25817 1
+ 5 25819
= 25818 25820
all 25821
spec 34 20930 3458
spec 25822 7185 25823
spec 25816 479 25824
+ 20930 25797
+ 281 7187
+ 25649 25827
= 25828 25814
refl 25826
law 25830
subst 25829 25797 25759 25798 25831
+ 25809 1
+ 25649 9872
= 25833 25834
+ 25817 5
+ 25836 1
= 25837 25818
all 25838
spec 23 20930 3458
spec 25839 479 25840
spec 25835 7185 25841
subst 25811 25826 25812 25832 25842
subst 25811 25812 25757 25825 25843
+ 25756 6859
+ 25809 7169
= 25846 25833
refl 25845
law 25848
subst 25847 6859 7185 7200 25849
+ 1 7169
= 25631 25851
= 25630 1
= 25630 9872
refl 25628
law 25855
subst 25854 20951 20930 25680 25856
subst 25853 25764 25756 25773 25857
refl 25629
law 25859
subst 25852 25628 25756 25858 25860
subst 25632 25845 25808 25850 25861
subst 25632 25808 25757 25844 25862
subst 25632 25757 25633 25807 25863
subst 25632 25633 25619 25755 25864
= 25626 25851
refl 25624
law 25867
subst 25866 25623 25628 3458 25868
subst 25627 25629 25619 25865 25869
+ 7172 281
+ 7185 25871
= 1 25626
+ 25871 7185
+ 11904 629
+ 25875 7187
= 25876 1
+ 7185 281
+ 7172 25878
+ 11904 25768
+ 11904 1
+ 7187 25881
= 25880 25882
+ 11833 8
+ 11833 1
+ 5 25885
= 25884 25886
all 25887
spec 34 7172 3458
spec 25888 7185 25889
spec 25883 281 25890
+ 281 7185
+ 7172 25892
+ 629 7187
+ 11904 25894
= 25895 25881
+ 1 629
= 9953 25897
spec 15 281 3458
spec 25898 7185 25899
refl 25893
law 25901
subst 25896 25892 25878 25900 25902
+ 25875 1
+ 11904 9953
= 25904 25905
+ 11833 5
+ 25907 1
= 25908 25884
all 25909
spec 23 7172 3458
spec 25910 281 25911
spec 25906 7185 25912
subst 25877 25893 25879 25903 25913
subst 25877 25879 25872 25891 25914
+ 25871 6859
+ 25875 7169
= 25917 25904
refl 25916
law 25919
subst 25918 6859 7185 7200 25920
= 25625 1
+ 281 7172
spec 25898 7172 25899
= 25625 9953
refl 25623
law 25926
subst 25925 7176 7172 7181 25927
subst 25922 25923 25871 25924 25928
subst 25866 25623 25871 25929 25868
subst 25627 25916 25874 25921 25930
subst 25627 25874 25872 25915 25931
subst 25873 25624 25872 25932 25868
+ 7185 7172
+ 281 25934
+ 7187 11904
+ 629 25936
= 25937 1
+ 7185 25923
+ 629 11904
+ 7187 25940
= 25941 25768
refl 25939
law 25943
subst 25942 25923 25871 25924 25944
+ 629 25768
+ 7187 9953
= 25946 25947
+ 800 8
+ 5 7260
= 25949 25950
all 25951
spec 34 281 3458
spec 25952 7185 25953
spec 25948 7172 25954
subst 25938 25939 25872 25945 25955
= 25610 9953
= 25609 1
* 629 1520
* 800 1458
= 25960 1
+ 6859 7176
+ 7169 7178
= 25963 1
+ 7185 7176
+ 7187 7178
= 25966 25768
refl 25965
law 25968
subst 25967 7176 7172 7181 25969
+ 1 7178
= 25963 25971
refl 25962
law 25973
subst 25972 6859 7185 7200 25974
subst 25964 25965 25934 25970 25975
* 800 25
+ 7169 4881
= 25977 25978
spec 25697 5 25698
spec 25979 127 25980
subst 25961 25962 25934 25976 25981
= 25609 4881
spec 10077 5 10078
refl 25616
law 25985
subst 25983 150 1520 25984 25986
subst 25958 25959 25934 25982 25987
refl 25617
law 25989
subst 25957 25616 25934 25988 25990
subst 25622 25935 25872 25956 25991
subst 25622 25872 25624 25933 25992
subst 25622 25624 25619 25870 25993
mp 25620 25621 25994
intro 25995
mp 25614 25615 25996
intro 25997
mp 25608 3458 25998
intro 25999
gen 26000
mp 20769 3458 26001
intro 26002
dne 26003
mp 25599 3458 26004
intro 26005
gen 26006
mp 20772 3458 26007
intro 26008
dne 26009
mp 25482 3458 26010
intro 26011
gen 26012
mp 1475 3458 26013
intro 26014
dne 26015
mp 25475 3458 26016
intro 26017
gen 26018
mp 1478 3458 26019
intro 26020
dne 26021
intro 26022
intro 26023
gen 26024
gen 26025
gen 26026
gen 26027
mp 1557 25592 26028
intro 26029
= 775 15515
imp 26031 89
all 26032
imp 26033 89
imp 26034 136
imp 1551 26035
+ 5 479
= 184 26037
imp 26038 89
all 26039
imp 26040 89
imp 26041 123
imp 24465 26042
all 26043
spec 1528 17 3458
spec 26044 5 26045
spec 26036 1 26046
mp 1387 26047 3458
= 128 1520
imp 26049 89
all 26050
imp 26051 89
imp 745 4637
imp 24669 26053
spec 21789 17 21790
spec 26054 42 26055
mp 850 26056 3458
spec 26050 1 3458
mp 13987 26058 25703
intro 26059
mp 26052 26057 26060
mp 1524 26048 26061
mp 123 11782 26062
= 7 1461
imp 26064 89
all 26065
imp 26066 89
= 184 15515
imp 26068 89
all 26069
imp 26070 89
imp 26071 123
imp 1544 26072
spec 26044 1 26045
spec 26073 5 26074
= 24587 20319
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
imp 1551 26082
= 20395 20758
imp 26084 89
all 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 24465 26090
all 26091
spec 1399 17 3458
spec 26092 5 26093
spec 26083 1 26094
mp 1387 26095 3458
mp 1396 26075 26096
= 128 1461
imp 26098 89
all 26099
imp 26100 89
spec 20109 14163 20110
mp 534 26102 3458
= 18 14163
spec 26099 5 3458
spec 3699 5 3700
mp 26104 26105 26106
intro 26107
mp 26101 26103 26108
mp 26067 26097 26109
mp 219 26063 26110
intro 26111
intro 26112
intro 26113
gen 26114
gen 26115
gen 26116
mp 1535 26030 26117
intro 26118
= 184 17
imp 26120 89
all 26121
imp 26122 89
spec 196 5 3458
+ 1520 1
= 26125 17
imp 26126 89
all 26127
imp 26128 89
= 775 1458
imp 26130 89
all 26131
imp 26132 89
+ 1458 1
= 26134 5
imp 26135 89
all 26136
imp 26137 89
imp 26138 4637
imp 26133 26139
spec 21789 42 21790
spec 26140 5 26141
mp 1524 26142 3458
imp 201 26138
imp 1544 26144
+ 17 479
+ 26146 1
= 26147 5
imp 26148 89
all 26149
imp 26150 89
imp 201 26151
imp 24465 26152
all 26153
spec 1518 17 3458
spec 26154 1 26155
spec 26145 5 26156
mp 1396 26157 26096
imp 402 534
spec 669 5 3458
spec 26159 1 26160
mp 215 26161 3458
mp 494 26158 26162
mp 26129 26143 26163
mp 26123 26124 26164
intro 26165
dne 26166
intro 26167
intro 26168
gen 26169
gen 26170
gen 26171
mp 1529 26119 26172
intro 26173
imp 4637 136
imp 9924 26175
imp 123 745
imp 9494 26177
all 26178
spec 140 5 3458
spec 26179 6 26180
spec 26176 1 26181
spec 117 5 3458
mp 6551 26182 26183
mp 201 26184 3458
= 10113 17
imp 26186 89
all 26187
imp 26188 89
= 174 17
imp 26190 89
all 26191
imp 26192 89
= 10113 150
imp 26194 89
all 26195
imp 26196 89
+ 14125 1
= 26198 148
imp 26199 89
all 26200
imp 26201 89
= 149 5
imp 26203 89
all 26204
imp 26205 89
= 26198 5
imp 26207 89
all 26208
imp 26209 89
imp 26206 26210
imp 26202 26211
+ 479 281
+ 26213 1
= 26214 17
imp 26215 89
all 26216
imp 26217 89
= 26214 5
imp 26219 89
all 26220
imp 26221 89
imp 123 26222
imp 26218 26223
all 26224
spec 140 1461 3458
spec 26225 25 26226
spec 26212 5 26227
= 26198 9823
imp 26229 89
all 26230
imp 26231 89
imp 9077 26232
imp 9928 26233
+ 9078 1
= 26235 586
imp 26236 89
all 26237
imp 26238 89
imp 123 26239
imp 9932 26240
all 26241
= 9872 127
imp 26243 89
all 26244
imp 26245 89
= 9944 150
imp 26247 89
all 26248
imp 26249 89
imp 123 26250
imp 26246 26251
all 26252
all 26253
spec 159 17 3458
spec 26254 17 26255
spec 26242 127 26256
spec 26234 1 26257
mp 3775 26258 3884
imp 207 9077
imp 12138 26260
spec 1135 127 3458
spec 26261 1 26262
mp 1847 26263 22851
mp 207 26264 3458
mp 745 26259 26265
mp 26197 26228 26266
= 150 1
imp 26268 26206
spec 125 25 3458
spec 26269 5 26270
mp 120 26271 3458
mp 26193 26267 26272
intro 26273
imp 21512 89
imp 3644 26275
spec 204 17 3458
spec 26276 5 26277
mp 4633 26278 3458
= 3707 1
= 3707 128
subst 26281 0 1 8087 15079
subst 26280 25 5 3458 26282
subst 21512 3705 5 26283 15080
mp 37 26279 26284
intro 26285
mp 207 26274 26286
mp 26189 3458 26287
intro 26288
gen 26289
mp 122 26185 26290
intro 26291
dne 26292
intro 26293
intro 26294
gen 26295
gen 26296
gen 26297
mp 1519 26174 26298
intro 26299
imp 24846 1847
spec 1375 17 3458
spec 26301 1 26302
+ 1493 1377
+ 3707 1379
= 26304 26305
imp 26306 89
all 26307
imp 26308 89
imp 26309 89
all 26310
imp 26311 89
+ 1461 1459
+ 3705 1462
= 26313 26314
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
all 26319
imp 26320 89
= 1536 24683
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
imp 26321 26328
+ 1458 1617
+ 1461 1619
= 26330 26331
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 20765
all 26339
+ 1458 6859
+ 1461 6374
= 26341 26342
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
all 26347
imp 26348 89
= 25180 20339
imp 26350 89
all 26351
imp 26352 89
imp 26353 89
all 26354
imp 26355 89
imp 26349 26356
all 26357
all 26358
spec 1483 17 3458
spec 26359 1 26360
spec 26340 0 26361
spec 26329 5 26362
+ 2413 1459
= 26364 1537
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
spec 26083 8 26094
mp 1501 26372 3458
subst 26082 8 8 16002 26373
subst 26371 5 9434 9442 26374
mp 26312 26363 26375
mp 24583 26303 26376
intro 26377
mp 1502 3458 26378
= 26304 1389
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
all 26384
imp 26385 89
+ 2413 1462
= 24587 26387
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
all 26392
imp 26393 89
imp 26371 26394
spec 26092 8 26093
spec 26395 5 26396
+ 142 0
+ 26398 1462
= 24587 26399
imp 26400 89
all 26401
imp 26402 89
imp 26403 89
all 26404
imp 26405 89
imp 26328 26321
imp 20765 26338
all 26408
imp 26356 26349
all 26410
all 26411
spec 1488 17 3458
spec 26412 1 26413
spec 26409 0 26414
spec 26407 5 26415
spec 24847 1 24848
mp 1354 26417 3458
mp 24583 26416 26418
subst 26406 8 8 16002 26419
subst 26371 9434 5 9439 26420
mp 26386 26397 26421
intro 26422
mp 1503 26379 26423
intro 26424
gen 26425
gen 26426
gen 26427
mp 1509 26300 26428
intro 26429
= 1378 24576
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
* 127 0
+ 17 26438
= 26439 1366
imp 26440 89
all 26441
imp 26442 89
spec 26435 0 3458
= 25573 20442
spec 26441 1 3458
= 26439 1
= 163 1
+ 0 163
= 1 26449
= 26449 1
+ 0 3768
spec 3 3768 3458
= 26449 2
refl 20442
law 26455
subst 26454 70 3768 3895 26456
subst 26451 26452 3768 26453 26457
subst 26450 20442 3768 26458 26456
subst 26448 3768 20442 26459 3895
subst 3892 70 5 3458 3897
subst 1421 70 20442 26460 26461
= 26439 25
mul0 17
law 26464
refl 25573
law 26466
subst 26463 15960 0 26465 26467
subst 26447 9434 5 9439 26468
subst 26447 5 20442 26462 26469
mp 26445 26446 26470
intro 26471
mp 26443 26444 26472
intro 26473
mp 26437 3458 26474
intro 26475
gen 26476
mp 1045 3458 26477
intro 26478
dne 26479
intro 26480
gen 26481
gen 26482
mp 1492 26430 26483
intro 26484
+ 9793 1617
+ 10101 1619
= 26486 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
+ 142 281
+ 26495 6859
+ 14125 6374
= 26496 26497
imp 26498 89
all 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
+ 9793 19261
= 26505 26487
imp 26506 89
all 26507
imp 26508 89
spec 26502 5 3458
spec 26507 1 3458
= 26505 1
+ 17 1471
+ 127 20802
= 26514 1
+ 17 1472
+ 127 20327
= 26517 1
+ 4989 1461
+ 10101 1617
= 1 26520
= 26520 1
+ 1461 4989
+ 10101 20928
= 26524 1
+ 4989 127
+ 17 26526
+ 20928 1
+ 127 26528
+ 20928 128
= 26529 26530
spec 9804 4989 9805
spec 26531 127 26532
+ 127 4989
+ 17 26534
+ 142 20928
+ 127 26536
= 26537 128
spec 10077 4989 10078
refl 26535
law 26540
subst 26538 26534 26526 26539 26541
spec 10115 4989 10116
subst 26525 26535 26527 26542 26543
subst 26525 26527 26519 26533 26544
= 26520 10113
refl 1463
law 26547
subst 26546 1462 4989 13210 26548
subst 26522 26523 26519 26545 26549
subst 26521 1463 26519 26550 26548
= 26517 128
= 20327 143
subst 26553 1462 4989 13210 20908
subst 20804 26534 26526 26539 26554
refl 26516
law 26556
subst 26552 1472 26526 26555 26557
subst 26518 26527 26519 26533 26558
subst 26518 26519 1463 26551 26559
= 26514 128
refl 26513
law 26562
subst 26561 1471 1472 3458 26563
subst 26515 26516 1463 26560 26564
* 5 479
+ 26566 1458
= 1 26514
+ 26566 142
+ 17 26569
+ 20809 1
+ 127 26571
+ 20809 128
= 26572 26573
spec 9804 26566 9805
spec 26574 142 26575
+ 142 26566
spec 9814 26566 9815
= 20802 9073
spec 12546 5 12547
refl 1471
law 26581
subst 26579 1459 26566 26580 26582
subst 20803 26577 26569 26578 26583
subst 26561 1471 26569 26584 26563
subst 26515 26570 26567 26576 26585
subst 26568 26513 26567 26586 26563
+ 1458 26566
+ 9793 20809
= 26589 1
+ 17 26577
+ 479 20809
+ 127 26592
= 26593 128
refl 26591
law 26595
subst 26594 26577 26569 26578 26596
spec 9822 26566 9828
subst 26590 26591 26570 26597 26598
subst 26590 26570 26567 26576 26599
= 26505 9820
refl 1460
law 26602
subst 26601 1459 26566 26580 26603
subst 26512 26588 26567 26600 26604
subst 26512 26567 26513 26587 26605
subst 26512 26513 1463 26565 26606
mp 1464 26511 26607
intro 26608
mp 26509 26510 26609
intro 26610
mp 26504 3458 26611
intro 26612
gen 26613
mp 1475 3458 26614
intro 26615
dne 26616
mp 26494 3458 26617
intro 26618
gen 26619
mp 1478 3458 26620
intro 26621
dne 26622
intro 26623
gen 26624
gen 26625
gen 26626
gen 26627
mp 1489 26485 26628
intro 26629
= 20802 1620
imp 26631 89
all 26632
imp 26633 89
spec 25290 5 3458
spec 26632 1 3458
= 26513 26516
+ 1 20802
+ 1 20327
= 26638 26639
= 20802 20327
imp 26640 26641
+ 1 25623
= 26643 13
= 25623 5
imp 26644 26645
all 26646
spec 46 1471 3458
spec 26647 1472 26648
spec 26642 17 26649
= 1 26517
subst 26651 26516 26519 26559 26557
subst 26522 26519 26516 26652 26550
subst 26512 1463 26516 26653 3458
= 1 26505
subst 26655 1460 26567 26605 26603
subst 26515 26567 1460 26656 26586
subst 26515 1460 26516 26654 26657
mp 26637 26650 26658
mp 1473 26636 26659
intro 26660
mp 26634 26635 26661
intro 26662
mp 25292 3458 26663
intro 26664
gen 26665
mp 1466 3458 26666
intro 26667
dne 26668
mp 1627 3458 26669
intro 26670
gen 26671
mp 1469 3458 26672
intro 26673
dne 26674
intro 26675
gen 26676
gen 26677
gen 26678
gen 26679
mp 1484 26630 26680
intro 26681
= 3624 142
imp 26683 89
imp 1235 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
imp 604 26689
imp 26690 89
imp 24617 26691
imp 26692 89
imp 26693 89
all 26694
imp 23843 89
imp 534 26696
imp 26697 89
imp 26698 89
all 26699
imp 26700 89
imp 355 26701
imp 26702 89
imp 1253 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
spec 1261 17 3458
spec 26708 5 26709
= 1378 24600
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
spec 26715 1 3458
+ 127 15960
= 25574 26719
spec 1448 0 3458
= 1365 1
+ 163 17
= 26723 1
+ 142 26438
= 1 26725
= 26725 1
= 26725 143
refl 26719
law 26729
subst 26728 15960 0 26465 26730
subst 26727 3707 127 25525 26731
subst 26726 26719 127 26732 26730
= 162 479
imp 26734 89
imp 1414 26735
imp 26736 89
imp 26737 89
all 26738
imp 26739 89
imp 474 26740
imp 26741 89
imp 24894 26742
imp 26743 89
imp 2186 2948
= 24637 479
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
imp 1235 26750
imp 26751 89
imp 474 26752
imp 26753 89
imp 26745 26754
imp 26755 89
imp 26756 26683
imp 26744 26757
imp 1585 1127
= 4132 281
imp 26760 89
imp 16452 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 1591 26766
imp 26767 89
imp 26759 26768
imp 26769 89
imp 1585 6860
= 1605 281
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
imp 1414 26776
imp 26777 89
imp 1591 26778
imp 26779 89
imp 26771 26780
imp 26781 89
imp 26782 1416
imp 26770 26783
all 26784
= 1236 629
imp 26786 89
imp 1235 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 604 26792
imp 26793 89
imp 1231 26794
imp 26795 89
imp 1230 4991
= 1265 629
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
imp 534 26802
imp 26803 89
imp 604 26804
imp 26805 89
imp 26797 26806
imp 26807 89
= 1216 281
imp 26808 26809
imp 26796 26810
all 26811
all 26812
spec 1444 127 3458
spec 26813 17 26814
spec 26785 1 26815
spec 26758 5 26816
mp 26693 26817 3458
mp 1652 26818 3458
subst 26724 127 26719 26733 26819
+ 3768 5
= 1 26723
= 26723 42
refl 1283
law 26824
subst 26823 70 3768 3895 26825
subst 26822 1283 26821 26826 26825
+ 5 3768
spec 13987 3768 13988
= 1365 25
refl 25574
law 26831
subst 26830 70 3768 3895 26832
subst 26722 26828 26821 26829 26833
subst 26722 26821 1283 26827 26834
subst 26722 1283 26719 26820 26835
mp 26720 26721 26836
intro 26837
mp 1450 26718 26838
intro 26839
mp 26717 3458 26840
intro 26841
gen 26842
mp 26695 26710 26843
intro 26844
dne 26845
intro 26846
gen 26847
gen 26848
gen 26849
mp 1457 26682 26850
intro 26851
imp 2186 1230
= 4786 479
imp 26854 89
imp 1414 26855
imp 26856 89
imp 26857 89
all 26858
imp 26859 89
imp 474 26860
imp 26861 89
imp 26853 26862
imp 26863 89
imp 26756 1240
imp 26864 26865
imp 474 26866
imp 26782 1419
imp 26770 26868
imp 1591 26869
all 26870
imp 26809 89
imp 534 26872
imp 26873 89
imp 26808 26874
imp 26796 26875
imp 604 26876
all 26877
all 26878
spec 1438 127 3458
spec 26879 17 26880
spec 26871 5 26881
spec 26867 1 26882
mp 604 26883 20129
mp 1247 26884 3458
mp 1276 26885 3458
mp 1217 3458 3458
intro 26887
intro 26888
mp 1219 26886 26889
intro 26890
dne 26891
mp 1217 3458 26892
intro 26893
= 556 1
= 556 13
= 463 3768
subst 26897 17 0 3458 19212
subst 7967 1568 0 8195 26898
refl 1216
law 26900
subst 26896 69 0 26899 26901
subst 26895 2 1 15999 26902
subst 26895 1 127 25157 26903
mp 1217 3458 26904
intro 26905
mp 2237 26894 26906
intro 26907
dne 26908
intro 26909
intro 26910
gen 26911
gen 26912
gen 26913
gen 26914
mp 1445 26852 26915
intro 26916
mp 1244 3458 3458
intro 26918
intro 26919
mp 1246 3458 26920
intro 26921
dne 26922
mp 604 26923 3458
= 556 142
imp 26925 89
imp 2192 26926
imp 26927 89
= 4876 281
imp 26929 89
imp 16452 26930
imp 26931 89
imp 2187 89
imp 21512 26933
+ 1405 5
= 26935 479
imp 26936 89
imp 622 26937
imp 26938 89
+ 4873 17
= 26940 281
imp 26941 89
imp 25191 26942
imp 26943 89
imp 24976 25019
imp 26944 26945
= 672 629
imp 26947 89
all 26948
imp 26949 89
+ 2992 127
= 26951 629
imp 26952 89
imp 26950 26953
imp 26954 89
= 479 5
imp 26956 26275
imp 26957 89
imp 24996 26958
imp 26955 26959
all 26960
+ 3412 17
= 26962 800
imp 26963 89
imp 21776 26964
imp 26965 89
= 281 5
imp 26967 1422
imp 26968 89
imp 25016 26969
imp 26966 26970
all 26971
all 26972
spec 25041 127 25057
spec 26973 5 26974
spec 26961 1 26975
spec 26946 17 26976
mp 26939 26977 3458
mp 24951 26978 3458
mp 2187 3458 3458
intro 26980
intro 26981
mp 26934 26979 26982
intro 26983
dne 26984
subst 26932 5 17 26985 3458
intro 26986
mp 24951 26987 25073
mp 1410 3458 26988
intro 26989
gen 26990
mp 24945 3458 26991
intro 26992
dne 26993
intro 26994
mp 24946 26995 25087
intro 26996
mp 2192 26997 25095
intro 26998
mp 474 25107 3458
mp 24949 26999 27000
intro 27001
mp 1237 3458 3458
intro 27003
intro 27004
mp 1239 3458 27005
intro 27006
dne 27007
mp 1237 27002 27008
intro 27009
mp 1235 3458 3458
intro 27011
intro 27012
mp 1239 3458 27013
intro 27014
dne 27015
mp 1235 27010 27016
intro 27017
mp 1240 27018 3458
mp 26928 3458 27019
intro 27020
gen 27021
mp 1242 26924 27022
intro 27023
dne 27024
intro 27025
intro 27026
intro 27027
gen 27028
gen 27029
gen 27030
gen 27031
mp 1439 26917 27032
intro 27033
= 479 208
imp 27035 89
all 27036
spec 452 142 3458
spec 24545 142 24546
mp 24539 27039 24551
intro 25071
intro 27041
mp 1409 3458 27042
intro 27043
dne 27044
mp 1404 27040 27045
mp 1591 27038 27046
= 142 17
imp 1420 89
imp 27048 27049
imp 27050 89
= 672 6
imp 27052 89
all 27053
imp 27054 89
* 208 142
+ 27056 127
= 27057 281
imp 27058 89
imp 27055 27059
imp 27060 89
+ 14654 5
= 27062 281
imp 27063 89
imp 188 27064
imp 27065 89
= 128 479
imp 27067 89
all 27068
imp 27069 89
= 9073 127
imp 27071 89
all 27072
imp 27073 89
= 8 281
imp 27075 89
all 27076
imp 27077 89
imp 27078 3863
imp 10011 27079
spec 229 142 3458
spec 27080 17 27081
= 775 183
imp 27083 89
all 27084
imp 27085 89
+ 14658 17
= 27087 629
+ 58 142
= 27089 629
imp 27090 478
imp 27088 27091
imp 27086 27092
= 672 413
imp 27094 89
all 27095
imp 27096 89
* 183 5
+ 27098 127
= 27099 800
* 183 1
+ 27101 479
= 27102 800
imp 27103 219
imp 27100 27104
imp 27097 27105
all 27106
= 3377 671
imp 27108 89
all 27109
imp 27110 89
+ 4384 142
= 27112 833
= 697 833
imp 27114 219
imp 27113 27115
imp 27111 27116
all 27117
all 27118
= 679 2363
= 682 2363
imp 27121 219
imp 27120 27122
imp 677 27123
all 27124
all 27125
all 27126
= 679 2523
= 682 2523
imp 27129 219
imp 27128 27130
imp 677 27131
all 27132
all 27133
all 27134
all 27135
spec 691 281 3458
spec 27136 1 27137
spec 27127 5 27138
spec 27119 127 27139
spec 27107 17 27140
spec 27093 142 27141
mp 188 27142 3458
mp 27063 27143 3458
mp 27058 27144 3458
mp 27074 27082 27145
= 3377 183
imp 27147 89
all 27148
imp 27149 89
* 6 479
+ 27151 142
= 27152 629
+ 58 17
= 27154 629
imp 27155 27078
imp 27153 27156
imp 27150 27157
= 3954 413
imp 27159 89
all 27160
imp 27161 89
+ 27098 479
= 27163 800
+ 27101 127
= 27165 800
imp 27166 219
imp 27164 27167
imp 27162 27168
all 27169
= 4053 671
imp 27171 89
all 27172
imp 27173 89
+ 4384 281
= 27175 833
imp 27176 27115
imp 27174 27177
all 27178
all 27179
spec 27127 127 27138
spec 27180 5 27181
spec 27170 142 27182
spec 27158 17 27183
mp 27055 27184 3458
mp 27058 27185 3458
mp 27063 27186 3458
mp 27070 27146 27187
mp 27048 3458 27188
+ 27056 5
= 27057 27190
= 10076 42
imp 27192 27048
= 9813 13
imp 27194 26956
all 27195
spec 46 127 3458
spec 27196 5 27197
spec 27193 27056 27198
= 27152 1
= 629 1
= 27087 27154
subst 6860 142 17 27188 7167
refl 27062
law 27204
subst 27202 17 142 27203 27205
= 1 27087
subst 27207 27062 281 3458 27205
subst 27201 27062 27190 27206 27208
subst 27200 281 27190 27209 3458
mp 27191 27199 27210
mp 1420 27189 27211
intro 27212
intro 27213
mp 27063 3458 3458
intro 27215
intro 27216
mp 27065 3458 27217
intro 27218
dne 27219
mp 27063 27214 27220
intro 27221
mp 188 3458 3458
intro 27223
intro 27224
mp 27065 3458 27225
intro 27226
dne 27227
mp 188 27222 27228
intro 27229
+ 3487 17
= 27231 629
imp 27232 89
imp 4637 27233
imp 27234 89
subst 27235 479 208 3458 3458
mp 27066 27230 27236
intro 27237
mp 27058 3458 3458
intro 27239
intro 27240
mp 27060 3458 27241
intro 27242
dne 27243
mp 27058 27238 27244
intro 27245
mp 27055 3458 3458
intro 27247
intro 27248
mp 27060 3458 27249
intro 27250
dne 27251
mp 27055 27246 27252
intro 27253
+ 4989 142
= 27255 629
imp 27256 89
imp 3654 27257
imp 27258 89
subst 27259 479 208 3458 3458
mp 27061 27254 27260
mp 27051 3458 27261
intro 27262
gen 27263
mp 27037 27047 27264
intro 27265
dne 27266
intro 27267
intro 27268
gen 27269
gen 27270
gen 27271
gen 27272
gen 27273
gen 27274
mp 1432 27034 27275
intro 27276
spec 20333 1 3458
= 1380 1378
spec 20321 5 3458
+ 142 4131
= 1 27281
refl 1378
law 27283
subst 27282 1378 1380 3458 27284
mp 27279 27280 27285
intro 27286
mp 20323 27278 27287
intro 27288
mp 20335 3458 27289
intro 27290
gen 27291
mp 1383 3458 27292
intro 27293
dne 27294
mp 20326 3458 27295
intro 27296
gen 27297
mp 1386 3458 27298
intro 27299
dne 27300
intro 27301
gen 27302
gen 27303
gen 27304
mp 1400 27277 27305
intro 27306
+ 127 161
= 1379 27308
imp 27309 89
all 27310
imp 27311 89
= 1379 161
imp 27313 89
all 27314
imp 27315 89
= 1462 9823
imp 27317 89
all 27318
imp 27319 89
imp 27320 13875
imp 12138 27321
= 1619 18
imp 27323 89
all 27324
imp 27325 89
imp 27326 12606
imp 17618 27327
all 27328
spec 1363 127 3458
spec 27329 17 27330
spec 27322 163 27331
= 163 163
spec 27314 5 3458
refl 163
law 27335
mp 27333 27334 27336
intro 27337
mp 27316 27332 27338
= 368 1365
spec 27310 1 3458
= 1377 1
= 1 27308
refl 1365
law 27344
subst 27343 1365 1366 3458 27345
+ 0 1377
= 1 27347
= 27347 1
+ 0 3487
spec 3 3487 3458
= 27347 2
refl 1366
law 27353
subst 27352 368 3487 3495 27354
subst 27349 27350 3487 27351 27355
subst 27348 1366 3487 27356 27354
subst 27342 3487 1366 27357 3495
subst 27342 1366 1365 27346 27358
mp 27340 27341 27359
intro 27360
mp 27312 27339 27361
mp 2156 3458 27362
intro 27363
gen 27364
mp 1369 3458 27365
intro 27366
dne 27367
mp 372 3458 27368
intro 27369
gen 27370
mp 1372 3458 27371
intro 27372
dne 27373
intro 27374
gen 27375
gen 27376
mp 1376 27307 27377
intro 27378
= 368 14163
imp 27380 89
all 27381
imp 27382 89
= 1379 18
imp 27384 89
all 27385
imp 27386 89
imp 27387 1847
imp 12597 27388
= 1462 18
imp 27390 89
all 27391
imp 27392 89
imp 27393 12138
imp 13222 27394
all 27395
spec 1358 17 3458
spec 27396 1 27397
spec 27389 5 27398
mp 1354 27399 3458
subst 1847 8 13 16282 3458
mp 27383 27400 27401
intro 27402
intro 27403
gen 27404
gen 27405
gen 27406
mp 1364 27379 27407
intro 27408
= 9901 142
imp 27410 89
all 27411
imp 27412 89
spec 102 142 3458
subst 17618 0 17 3606 27414
intro 27415
= 128 0
imp 27417 89
all 27418
imp 27419 89
spec 1345 17 3458
= 10113 8295
imp 27422 89
all 27423
imp 27424 89
= 9824 8282
imp 27426 89
all 27427
imp 27428 89
= 143 0
imp 27430 89
all 27431
imp 27432 89
imp 27429 27433
+ 586 1
= 27435 18
imp 27436 89
all 27437
imp 27438 89
imp 27439 10001
all 27440
spec 181 17 3458
spec 27441 0 27442
spec 27434 127 27443
= 9901 8295
imp 27445 89
all 27446
imp 27447 89
= 10113 2413
imp 27449 89
all 27450
imp 27451 89
= 26198 9906
imp 27453 89
all 27454
imp 27455 89
imp 9915 26210
imp 27456 27457
spec 26225 1493 26226
spec 27458 8270 27459
= 1461 1493
= 10101 1
imp 27462 26210
spec 125 1461 3458
spec 27463 1493 27464
= 1 2413
refl 1493
law 27467
subst 27466 1493 1461 10079 27468
mp 27461 27465 27469
mp 27452 27460 27470
= 143 8295
imp 27472 89
all 27473
imp 27474 89
= 9911 479
imp 27476 89
all 27477
imp 27478 89
imp 9077 9915
imp 27479 27480
+ 18399 1
= 27482 17
imp 27483 89
all 27484
imp 27485 89
= 27482 5
imp 27487 89
all 27488
imp 27489 89
imp 123 27490
imp 27486 27491
all 27492
spec 140 1493 3458
spec 27493 127 27494
spec 27481 8270 27495
mp 27413 27496 3458
= 127 8270
imp 3553 9077
spec 125 127 3458
spec 27499 8270 27500
= 1 8295
spec 3 127 3458
refl 8270
law 27504
subst 27502 8270 127 27503 27505
mp 27498 27501 27506
mp 27475 27497 27507
mp 27448 27471 27508
mp 27425 27444 27509
mp 27420 27421 27510
mp 1230 27416 27511
intro 27512
= 24972 142
imp 27514 89
all 27515
imp 27516 89
= 9901 1459
imp 27518 89
all 27519
imp 27520 89
= 9911 19261
imp 27522 89
all 27523
imp 27524 89
+ 19261 1
= 27526 5
imp 27527 89
all 27528
imp 27529 89
imp 27530 9915
imp 27525 27531
spec 27493 1379 27494
spec 27532 127 27533
= 1493 1379
= 2413 1
imp 27536 9915
spec 125 1493 3458
spec 27537 1379 27538
subst 12006 1379 1493 3458 12008
mp 27535 27539 27540
mp 27521 27534 27541
= 4132 142
imp 27543 89
all 27544
imp 27545 89
= 24972 4131
imp 27547 89
all 27548
imp 27549 89
= 27526 24986
imp 27551 89
all 27552
imp 27553 89
+ 24986 1
= 27555 5
imp 27556 89
all 27557
imp 27558 89
imp 27559 27530
imp 27554 27560
+ 7176 1
= 27562 17
imp 27563 89
all 27564
imp 27565 89
= 27562 5
imp 27567 89
all 27568
imp 27569 89
imp 123 27570
imp 27566 27571
all 27572
spec 140 1379 3458
spec 27573 1377 27574
spec 27561 127 27575
= 27526 1617
imp 27577 89
all 27578
imp 27579 89
imp 123 27580
imp 9942 27581
= 9953 629
imp 27583 89
all 27584
imp 27585 89
+ 20951 1
= 27587 6859
imp 27588 89
all 27589
imp 27590 89
imp 123 27591
imp 27586 27592
all 27593
= 7260 127
imp 27595 89
all 27596
imp 27597 89
+ 7169 1
= 27599 163
imp 27600 89
all 27601
imp 27602 89
imp 123 27603
imp 27598 27604
all 27605
all 27606
spec 172 142 3458
spec 27607 142 27608
spec 27594 1 27609
spec 27582 5 27610
spec 107 142 3458
mp 9932 27611 27612
mp 219 27613 23137
mp 27550 27576 27614
= 1377 127
= 4131 1
imp 27617 27559
spec 125 1377 3458
spec 27618 127 27619
mp 27616 27620 3458
mp 27546 27615 27621
mp 27517 27542 27622
mp 27413 27513 27623
mp 11125 3458 27624
intro 27625
= 1619 142
imp 27627 89
all 27628
imp 27629 89
spec 27628 1 3458
= 20319 2413
+ 1 1617
= 27633 10076
= 1617 142
imp 27634 27635
+ 1 20951
= 27637 13
= 20951 5
imp 27638 27639
all 27640
spec 46 1462 3458
spec 27641 127 27642
spec 27636 142 27643
= 1618 1
+ 24986 1617
= 27646 1
* 281 150
= 27648 1
= 27648 1619
refl 15749
law 27651
subst 27650 25 5 3458 27652
subst 27649 1459 2413 3458 27653
= 1 27648
* 281 128
+ 24986 1619
= 27656 27657
* 629 8
+ 6859 6374
= 27659 27660
all 27661
spec 74 479 3458
spec 27662 17 27663
spec 27658 1 27664
subst 27655 15749 15750 27665 27652
subst 27647 15749 2413 27654 27666
= 1618 27633
= 1 24986
refl 4131
law 27670
subst 27669 4131 142 3458 27671
refl 20319
law 27673
subst 27668 142 4131 27672 27674
subst 27645 15750 2413 27667 27675
mp 27632 27644 27676
mp 11122 27631 27677
intro 27678
mp 27630 3458 27679
intro 27680
gen 27681
mp 122 3458 27682
intro 27683
dne 27684
mp 11125 3458 27685
intro 27686
mp 215 27626 27687
intro 27688
dne 27689
mp 11125 3458 27690
intro 27691
gen 27692
mp 15725 3458 27693
intro 27694
dne 27695
mp 12597 3458 27696
intro 27697
gen 27698
mp 371 3458 27699
intro 27700
dne 27701
intro 27702
intro 27703
gen 27704
gen 27705
gen 27706
mp 1359 27409 27707
intro 27708
spec 228 0 8521
mp 1344 27710 3458
mp 112 27711 3483
intro 27712
gen 27713
mp 1346 27709 27714
intro 27715
spec 10887 1 3458
subst 1189 5 1327 3458 4577
subst 23475 1327 5 27718 23478
mp 1332 27717 27719
intro 27720
mp 10889 3458 27721
intro 27722
gen 27723
mp 1330 3458 27724
intro 27725
dne 27726
intro 27727
mp 1336 3458 27728
spec 1829 1 3458
subst 23248 1310 5 3458 23251
subst 1421 1310 1327 23478 27731
mp 1328 27730 27732
intro 27733
mp 1831 3458 27734
intro 27735
gen 27736
mp 1334 3458 27737
intro 27738
dne 27739
intro 27740
mp 1337 27729 27741
intro 27742
gen 27743
mp 1341 27716 27744
intro 27745
spec 381 51 20102
mp 1319 3458 3458
intro 27748
intro 27749
mp 1321 3458 27750
intro 27751
dne 27752
spec 350 51 3458
mp 1305 27753 27754
mp 1309 3458 3458
intro 27756
intro 27757
mp 1317 27755 27758
intro 27759
dne 27760
mp 1309 27747 27761
mp 3357 8522 27762
mp 359 27763 22292
intro 27764
intro 27765
gen 27766
gen 27767
mp 1326 27746 27768
intro 27769
= 1216 142
imp 27771 89
imp 534 27772
imp 27773 89
imp 27774 89
all 27775
imp 27776 89
imp 27777 89
all 27778
imp 27779 89
imp 359 27780
spec 1228 5 3458
spec 27781 1 27782
mp 359 27783 22292
imp 1276 89
all 27785
imp 27786 89
imp 26756 89
all 27788
imp 27789 89
spec 27788 1 3458
imp 1240 26756
imp 1419 26782
all 27793
imp 26874 26808
all 27795
all 27796
spec 1280 127 3458
spec 27797 17 27798
spec 27794 5 27799
spec 27792 1 27800
mp 1220 27801 3458
mp 1276 27791 27802
intro 27803
mp 27790 3458 27804
intro 27805
gen 27806
mp 1222 3458 27807
intro 27808
dne 27809
mp 27787 3458 27810
intro 27811
gen 27812
mp 1225 27784 27813
intro 27814
dne 27815
mp 1297 3458 27816
intro 27817
= 5 5
imp 206 27819
+ 59 17
= 27821 17
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
imp 201 27826
imp 27827 89
imp 359 27828
imp 27829 89
imp 27820 27830
imp 27831 89
spec 1295 5 3458
intro 4577
mp 27820 3458 27834
spec 3504 1 3505
mp 359 27836 3458
mp 3477 27837 8087
intro 27838
dne 27839
intro 27840
mp 27829 27835 27841
intro 27842
mp 27832 27833 27843
intro 27844
mp 1297 3458 27845
intro 27846
mp 207 27818 27847
intro 27848
dne 27849
gen 27850
gen 27851
mp 1299 27770 27852
intro 27853
= 246 183
imp 27855 89
all 27856
imp 27857 89
imp 201 359
imp 27858 27859
spec 3511 208 3512
spec 27860 17 27861
spec 24548 1 24549
mp 112 27863 3483
mp 350 27862 27864
mp 1219 3458 20133
intro 27866
dne 27867
mp 534 27865 27868
mp 604 3506 27869
mp 3503 27870 3606
intro 27871
dne 27872
intro 27873
mp 1264 3458 27874
mp 534 3458 27868
spec 1267 5 3458
mp 1219 3458 26889
intro 27878
dne 27879
mp 1217 27877 27880
intro 27881
mp 1269 27876 27882
intro 27883
intro 27884
mp 1273 27875 27885
intro 27886
intro 27887
gen 27888
gen 27889
gen 27890
gen 27891
mp 1281 27854 27892
intro 27893
imp 26695 89
imp 1419 89
all 27896
imp 27897 89
imp 474 27898
imp 27899 89
imp 24636 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
spec 27903 5 3458
imp 1240 26864
imp 1419 26770
all 27908
imp 26874 26796
all 27910
all 27911
spec 1251 127 3458
spec 27912 17 27913
spec 27909 5 27914
spec 27907 1 27915
mp 1220 27916 3458
mp 1247 27906 27917
intro 27918
mp 27905 3458 27919
intro 27920
gen 27921
mp 1222 3458 27922
intro 27923
dne 27924
mp 27895 3458 27925
intro 27926
gen 27927
mp 1225 27784 27928
intro 27929
dne 27930
mp 1260 3458 27931
intro 27932
imp 206 23159
+ 15959 1
= 27935 17
imp 27936 89
imp 494 27937
imp 27938 89
imp 27939 89
all 27940
imp 27941 89
imp 359 27942
imp 27943 89
imp 27934 27944
imp 27945 89
spec 1258 0 3458
mp 27934 3458 23172
mp 27943 27948 27841
intro 27949
mp 27946 27947 27950
intro 27951
mp 1260 3458 27952
intro 27953
mp 207 27933 27954
intro 27955
dne 27956
gen 27957
gen 27958
mp 1262 27894 27959
intro 27960
mp 1231 3458 27874
spec 1241 1 3458
mp 1220 27963 3458
intro 27964
intro 27965
mp 1244 27962 27966
intro 27967
intro 27968
gen 27969
gen 27970
gen 27971
gen 27972
mp 1252 27961 27973
intro 27974
spec 452 1 3458
mp 359 27976 3458
imp 26689 89
all 27978
imp 27979 89
imp 26701 89
all 27981
imp 27982 89
subst 1189 5 208 3458 4577
+ 27101 5
= 27985 142
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
imp 4609 27990
imp 27991 89
imp 27992 89
all 27993
spec 430 1 3458
spec 429 17 27995
+ 4384 1
= 27997 479
imp 27998 89
imp 20101 27999
imp 28000 89
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
= 7 673
imp 28008 89
all 28009
imp 28010 89
+ 678 1
= 28012 281
imp 28013 89
imp 28011 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
spec 28020 1 3458
imp 696 27987
imp 28024 89
spec 28002 5 3458
mp 696 3458 3458
mp 27986 28027 3458
intro 28028
mp 28025 28026 28029
intro 28030
mp 28004 28023 28031
intro 28032
mp 28022 3458 28033
intro 28034
gen 28035
mp 27988 3458 28036
intro 28037
dne 28038
intro 28039
mp 27989 3458 3458
intro 28041
intro 28042
mp 27991 3458 28043
intro 28044
dne 28045
mp 27989 28040 28046
intro 28047
mp 4609 3458 3458
intro 28049
intro 28050
mp 27991 3458 28051
intro 28052
dne 28053
mp 4609 28048 28054
intro 28055
mp 27992 28056 3458
mp 28007 3458 28057
intro 28058
gen 28059
mp 27994 27996 28060
intro 28061
dne 28062
subst 27983 208 5 27984 28063
mp 27980 3458 28064
intro 28065
gen 28066
mp 211 27977 28067
intro 28068
dne 28069
intro 28070
gen 28071
gen 28072
mp 1229 27975 28073
intro 28074
imp 1208 89
imp 3357 28076
imp 1054 28077
all 28078
= 1785 11389
imp 28080 89
all 28081
imp 28082 89
= 1785 996
imp 28084 89
all 28085
imp 28086 89
imp 219 28076
imp 1054 28088
all 28089
imp 28090 1215
imp 28087 28091
imp 1204 28092
spec 1199 1049 3458
spec 28093 51 28094
+ 1049 0
= 28096 1049
spec 1202 0 3458
= 28096 1
= 28096 11204
refl 28096
law 28101
subst 28100 1049 4441 4489 28102
subst 28099 11440 4441 11444 28103
subst 28099 4441 1049 8549 28104
mp 28097 28098 28105
intro 28106
mp 1204 28095 28107
+ 1784 51
= 28109 11389
spec 28081 51 3458
= 28109 1
= 1 11389
subst 28113 11389 11392 11496 11493
= 28109 10245
refl 28109
law 28116
subst 28115 1784 11391 11459 28117
subst 28112 11395 11392 11418 28118
subst 28112 11392 11389 28114 28119
mp 28110 28111 28120
intro 28121
mp 28083 28108 28122
= 1050 51
imp 28124 89
all 28125
imp 28126 89
spec 196 51 3458
spec 23194 1 23195
spec 23193 51 28129
mp 1054 28130 3458
mp 3357 28131 3458
mp 28127 28128 28132
intro 28133
intro 28134
intro 28135
gen 28136
mp 28079 28123 28137
mp 1215 28075 28138
intro 28139
= 1002 142
imp 28141 89
all 28142
imp 28143 89
= 672 996
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
imp 28144 28149
imp 28150 89
imp 28151 123
all 28152
imp 28153 1185
imp 1054 28154
all 28155
imp 28156 89
imp 1072 28157
imp 28158 89
imp 1195 28159
imp 28159 1195
imp 28161 89
imp 28160 28162
spec 1183 5 3458
mp 28161 3458 3458
intro 28165
intro 28166
mp 28163 28164 28167
intro 28168
dne 28169
imp 394 23599
imp 1054 28171
spec 28172 1 3458
mp 1054 28173 3458
imp 4637 89
imp 28175 394
spec 992 5 3458
spec 28176 1 28177
imp 28151 89
all 28179
spec 1041 17 3458
= 672 142
imp 28182 89
all 28183
imp 28184 89
spec 196 127 3458
* 413 413
+ 28187 1
= 28188 142
imp 28189 89
all 28190
imp 28191 89
= 672 28187
imp 28193 89
all 28194
imp 28195 89
* 671 671
= 3377 28197
imp 28198 89
all 28199
imp 28200 89
+ 28197 1
= 28202 5
imp 28203 89
all 28204
imp 28205 89
imp 28206 3654
imp 28201 28207
= 3954 17
imp 28209 89
all 28210
imp 28211 89
= 3954 5
imp 28213 89
all 28214
imp 28215 89
imp 123 28216
imp 28212 28217
all 28218
* 183 183
spec 140 413 3458
spec 28219 28220 28221
spec 28208 127 28222
mp 28196 28223 3458
= 28188 454
imp 28225 89
all 28226
imp 28227 89
= 28202 1149
imp 28229 89
all 28230
imp 28231 89
= 1150 5
imp 28233 89
all 28234
imp 28235 89
imp 28236 28206
imp 28232 28237
* 673 673
+ 28239 1
= 28240 17
imp 28241 89
all 28242
imp 28243 89
= 28240 5
imp 28245 89
all 28246
imp 28247 89
imp 123 28248
imp 28244 28249
all 28250
* 1 1
spec 140 28220 3458
spec 28251 28252 28253
spec 28238 127 28254
= 28202 69
imp 28256 89
all 28257
imp 28258 89
imp 3644 28259
imp 21786 28260
= 3377 127
imp 28262 89
all 28263
imp 28264 89
+ 21523 1
= 28266 163
imp 28267 89
all 28268
imp 28269 89
imp 123 28270
imp 28265 28271
all 28272
= 3954 127
imp 28274 89
all 28275
imp 28276 89
* 899 17
+ 28278 1
= 28279 163
imp 28280 89
all 28281
imp 28282 89
imp 123 28283
imp 28277 28284
all 28285
all 28286
spec 172 183 3458
spec 28287 1 28288
spec 28273 183 28289
spec 28261 1 28290
imp 136 3644
imp 1081 28292
spec 3657 5 3658
spec 28293 1 28294
mp 4633 28295 3458
= 1002 479
imp 28297 89
all 28298
imp 28299 89
= 3377 996
imp 28301 89
all 28302
imp 28303 89
imp 28304 89
imp 28300 28305
imp 28306 89
imp 28307 136
spec 28308 1 3458
mp 28151 28309 3458
mp 123 28296 28310
mp 4637 28291 28311
mp 4637 28312 28311
mp 28228 28255 28313
mp 28144 3458 3458
intro 28315
intro 28316
mp 28150 3458 28317
intro 28318
dne 28319
mp 28144 28314 28320
mp 28192 28224 28321
mp 28185 28186 28322
mp 89 3458 28323
intro 28324
gen 28325
mp 28180 28181 28326
intro 28327
dne 28328
intro 28329
mp 990 28178 28330
mp 219 28174 28331
mp 289 28332 3458
intro 28333
intro 28334
intro 28335
gen 28336
mp 28156 11191 28337
intro 28338
mp 28159 28170 28339
intro 28340
intro 28341
intro 28342
gen 28343
gen 28344
mp 1200 28140 28345
intro 28346
mp 1054 3458 11760
imp 1165 89
all 28349
spec 1041 5 3458
imp 4637 1063
imp 2350 28352
imp 1354 28353
spec 1076 5 3458
spec 28354 17 28355
mp 1676 28356 3458
mp 1072 28357 3458
imp 201 4637
imp 27086 28359
spec 21789 208 21790
spec 28360 17 28361
imp 136 8221
spec 190 5 3458
spec 28363 1 28364
imp 28151 136
spec 28366 1 3458
mp 1165 28367 3458
mp 123 28365 28368
mp 188 28362 28369
imp 28151 1235
spec 1106 17 3458
mp 2350 28372 16022
spec 28371 1 28373
mp 1165 28374 3458
mp 534 28370 28375
mp 850 28358 28376
mp 2356 28377 3458
mp 89 3458 28378
intro 28379
gen 28380
mp 28350 28351 28381
intro 28382
dne 28383
intro 28384
intro 28385
intro 28386
gen 28387
mp 1175 28348 28388
intro 28389
intro 28390
mp 1179 3458 28391
mp 1054 23582 3458
mp 1063 28393 3458
imp 28307 123
all 28395
imp 28396 23599
imp 1054 28397
spec 28398 1 3458
mp 2350 16016 3458
mp 604 3506 28400
mp 3503 28401 3606
intro 28402
mp 2237 7931 28403
mp 206 28404 3610
intro 28405
mp 3478 3484 28406
mp 359 10330 28407
imp 4637 1422
spec 204 5 3458
spec 28409 17 28410
mp 850 28411 3458
subst 8884 51 1 4428 10957
subst 7921 59 5 28413 7926
subst 1421 59 17 3458 28414
mp 2187 28412 28415
intro 28416
mp 290 28417 10364
intro 28418
mp 8872 28408 28419
mp 1054 28399 28420
= 1150 142
imp 28422 89
all 28423
imp 28424 89
* 127 127
+ 28426 1
= 28427 479
imp 28428 89
all 28429
imp 28430 89
imp 28431 28308
= 1150 281
imp 28433 89
all 28434
imp 28435 89
= 1002 281
imp 28437 89
all 28438
imp 28439 89
= 3954 996
imp 28441 89
all 28442
imp 28443 89
imp 28444 89
imp 28440 28445
imp 28446 89
imp 28447 123
imp 28436 28448
all 28449
spec 1169 127 3458
spec 28450 5 28451
spec 28432 1 28452
all 1238
imp 28454 89
= 1150 463
imp 28456 89
all 28457
imp 28458 89
= 28427 1405
imp 28460 89
all 28461
imp 28462 89
= 28427 5
imp 28464 89
all 28465
imp 28466 89
imp 7971 28467
imp 28463 28468
* 142 142
+ 28470 1
= 28471 17
imp 28472 89
all 28473
imp 28474 89
= 28471 5
imp 28476 89
all 28477
imp 28478 89
imp 123 28479
imp 28475 28480
all 28481
spec 140 454 3458
spec 28482 69 28483
spec 28469 127 28484
= 28427 1377
imp 28486 89
all 28487
imp 28488 89
imp 136 28489
imp 22380 28490
= 143 479
imp 28492 89
all 28493
imp 28494 89
= 162 1459
imp 28496 89
all 28497
imp 28498 89
imp 123 28499
imp 28495 28500
all 28501
= 4132 163
imp 28503 89
all 28504
imp 28505 89
imp 123 28506
imp 27074 28507
all 28508
all 28509
spec 172 5 3458
spec 28510 17 28511
spec 28502 5 28512
spec 28491 5 28513
imp 132 89
imp 745 89
imp 28516 478
spec 221 17 3458
spec 28517 5 28518
mp 28515 28519 3458
mp 490 28514 28520
mp 5600 28521 20012
mp 28459 28485 28522
= 69 127
spec 7972 127 7973
mp 28524 28525 3458
mp 28455 28523 28526
mp 28425 28453 28527
mp 28151 28528 3458
intro 28529
gen 28530
mp 28153 28421 28531
mp 289 28532 7930
mp 89 3458 28533
intro 28534
all 28366
spec 28398 5 3458
mp 1072 28537 3458
= 28427 142
imp 28539 89
all 28540
imp 28541 89
= 28471 479
imp 28543 89
all 28544
imp 28545 89
imp 28307 745
imp 28546 28547
spec 28450 17 28451
spec 28548 1 28549
= 28427 463
imp 28551 89
all 28552
imp 28553 89
= 28471 1405
imp 28555 89
all 28556
imp 28557 89
imp 7971 28479
imp 28558 28559
* 479 479
+ 28561 1
= 28562 17
imp 28563 89
all 28564
imp 28565 89
= 28562 5
imp 28567 89
all 28568
imp 28569 89
imp 123 28570
imp 28566 28571
all 28572
spec 140 1149 3458
spec 28573 69 28574
spec 28560 127 28575
= 28471 1377
imp 28577 89
all 28578
imp 28579 89
imp 745 28580
imp 9928 28581
= 4132 1459
imp 28583 89
all 28584
imp 28585 89
imp 123 28586
imp 9932 28587
all 28588
= 27526 163
imp 28590 89
all 28591
imp 28592 89
imp 123 28593
imp 26246 28594
all 28595
all 28596
spec 172 17 3458
spec 28597 17 28598
spec 28589 17 28599
spec 28582 5 28600
mp 3775 28601 3884
mp 132 28602 3458
mp 28554 28576 28603
mp 28455 28604 28526
mp 28542 28550 28605
mp 28151 28606 3458
intro 28607
gen 28608
mp 28536 28538 28609
mp 1676 28610 3458
mp 89 3458 28611
intro 28612
mp 215 28535 28613
intro 28614
dne 28615
mp 89 3458 28616
intro 28617
gen 28618
mp 397 3458 28619
intro 28620
dne 28621
intro 28622
mp 494 28623 23629
intro 28624
mp 1054 28625 23634
intro 28626
mp 1139 28627 23642
intro 28628
mp 398 28629 23647
intro 28630
mp 1142 28631 3458
mp 89 3458 28632
intro 28633
gen 28634
mp 1144 28394 28635
intro 28636
dne 28637
intro 28638
dne 28639
intro 28640
mp 1175 3458 3458
intro 28642
intro 28643
mp 1177 3458 28644
intro 28645
dne 28646
mp 1175 28641 28647
intro 28648
mp 1177 3458 11757
intro 28650
dne 28651
mp 1054 28649 28652
intro 28653
mp 1178 28654 3458
intro 28655
mp 1180 28392 28656
intro 28657
gen 28658
mp 1184 28347 28659
intro 28660
spec 992 1 3458
spec 991 5 28662
+ 996 1
= 28664 127
imp 28665 89
all 28666
imp 28667 89
= 672 28220
imp 28669 89
all 28670
imp 28671 89
+ 28220 1
= 28673 5
imp 28674 89
all 28675
imp 28676 89
imp 28677 3644
imp 28672 28678
* 208 208
spec 3657 28680 3658
spec 28679 17 28681
mp 1162 3458 3458
intro 28683
intro 28684
mp 1164 3458 28685
intro 28686
dne 28687
mp 1162 28682 28688
= 28664 1149
imp 28690 89
all 28691
imp 28692 89
= 28673 28426
imp 28694 89
all 28695
imp 28696 89
imp 28467 28677
imp 28697 28698
= 28188 17
imp 28700 89
all 28701
imp 28702 89
= 28188 5
imp 28704 89
all 28705
imp 28706 89
imp 123 28707
imp 28703 28708
all 28709
spec 140 28680 3458
spec 28710 454 28711
spec 28699 17 28712
= 28673 163
imp 28714 89
all 28715
imp 28716 89
imp 201 28717
imp 850 28718
* 413 17
+ 28720 1
= 28721 1377
imp 28722 89
all 28723
imp 28724 89
imp 123 28725
imp 24669 28726
all 28727
* 671 17
+ 28729 1
= 28730 163
imp 28731 89
all 28732
imp 28733 89
imp 123 28734
imp 1081 28735
all 28736
all 28737
spec 172 208 3458
spec 28738 5 28739
spec 28728 208 28740
spec 28719 5 28741
mp 494 28742 3458
mp 494 28743 3458
mp 28693 28713 28744
mp 1154 28745 3458
mp 28668 28689 28746
mp 3622 3623 28747
intro 28748
mp 1137 28663 28749
intro 28750
intro 28751
gen 28752
gen 28753
gen 28754
mp 1170 28661 28755
intro 28756
spec 1119 1 3458
mp 1054 28758 3458
mp 1063 28759 3458
imp 534 89
imp 1054 28761
imp 28762 89
imp 28763 89
imp 289 28764
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
spec 28767 1 3458
spec 1130 5 3485
mp 398 28771 3458
= 0 5
spec 3504 5 3505
mp 1072 11190 3458
mp 355 28774 28775
mp 28773 28776 11797
intro 28777
mp 1128 28772 28778
mp 206 28779 3610
intro 28780
mp 3478 3484 28781
mp 359 10330 28782
mp 8872 28783 10366
mp 1054 3458 28784
spec 225 1 3458
spec 224 5 28786
mp 1128 11792 28778
mp 219 28787 28788
mp 1108 28789 3458
mp 494 28785 28790
intro 28791
mp 1139 7941 28792
intro 28793
mp 1142 28770 28794
intro 28795
intro 28796
mp 1108 3458 3458
intro 28798
intro 28799
mp 1110 3458 28800
intro 28801
dne 28802
mp 1108 28797 28803
intro 28804
mp 1055 3458 3458
intro 28806
intro 28807
mp 1110 3458 28808
intro 28809
dne 28810
mp 1055 28805 28811
intro 28812
mp 1111 3458 3458
intro 28814
intro 28815
mp 1113 3458 28816
intro 28817
dne 28818
mp 1111 28813 28819
intro 28820
mp 1113 3458 7943
intro 28822
dne 28823
mp 398 28821 28824
intro 28825
mp 1114 28826 3458
mp 28769 3458 28827
intro 28828
gen 28829
mp 1116 28760 28830
intro 28831
dne 28832
intro 28833
intro 28834
gen 28835
mp 1148 28757 28836
intro 28837
= 3624 17
imp 28839 89
all 28840
imp 28841 89
= 128 163
imp 28843 89
all 28844
imp 28845 89
= 143 161
imp 28847 89
all 28848
imp 28849 89
imp 3640 745
imp 28850 28851
all 10003
spec 140 17 3458
spec 28853 70 28854
spec 28852 5 28855
= 143 1377
imp 28857 89
all 28858
imp 28859 89
imp 359 28860
spec 389 17 3458
spec 28861 1 28862
mp 359 28863 22292
mp 28846 28856 28864
imp 26448 3640
spec 125 70 3458
spec 28866 5 28867
mp 1043 28868 3458
mp 28842 28865 28869
intro 28870
= 163 368
subst 28872 1 0 3458 3897
subst 26448 15960 0 26465 28873
subst 1421 70 0 28874 26461
mp 1127 3458 28875
intro 28876
mp 207 28871 28877
mp 132 3458 28878
intro 28879
gen 28880
mp 1045 3458 28881
intro 28882
dne 28883
intro 28884
intro 28885
gen 28886
gen 28887
mp 1136 28838 28888
intro 28889
mp 206 3458 11820
intro 28891
intro 28892
intro 28893
gen 28894
gen 28895
mp 1132 28890 28896
intro 28897
subst 14618 48 5 3458 14621
subst 1421 48 0 14619 28899
mp 1127 3458 28900
intro 28901
gen 28902
mp 1123 3458 28903
intro 28904
dne 28905
intro 28906
gen 28907
mp 1126 28898 28908
intro 28909
imp 1189 89
imp 28911 89
imp 1055 28912
imp 28913 89
imp 28914 89
imp 289 28915
imp 28916 89
imp 28917 89
all 28918
imp 28919 89
spec 28918 1 3458
mp 1108 28806 3458
intro 28922
mp 1111 7941 28923
intro 28924
mp 1114 28921 28925
intro 28926
mp 28920 3458 28927
intro 28928
dne 28929
intro 28930
intro 28931
gen 28932
mp 1059 11755 28933
intro 28934
mp 1062 3458 28935
intro 28936
dne 28937
intro 28938
intro 28939
gen 28940
mp 1120 28910 28941
intro 28942
imp 1165 534
imp 2350 28944
spec 1103 5 3458
spec 28945 1 28946
mp 1072 28947 3458
mp 1021 28948 3458
intro 28949
gen 28950
intro 28951
gen 28952
mp 1107 28943 28953
intro 28954
= 1150 17
imp 28956 89
all 28957
imp 28958 89
= 184 1149
imp 28960 89
all 28961
imp 28962 89
= 775 28426
imp 28964 89
all 28965
imp 28966 89
imp 28467 4637
imp 28967 28968
spec 21789 454 21790
spec 28969 5 28970
spec 1099 5 3458
mp 1072 28972 3458
mp 28963 28971 28973
= 1150 454
imp 28975 89
all 28976
imp 28977 89
= 28427 1149
imp 28979 89
all 28980
imp 28981 89
imp 28236 28467
imp 28982 28983
spec 28482 28252 28483
spec 28984 5 28985
= 28427 69
imp 28987 89
all 28988
imp 28989 89
imp 136 28990
imp 132 28991
spec 28510 1 28511
spec 170 5 28993
spec 28992 1 28994
mp 123 28995 3458
mp 123 28996 3458
mp 28978 28986 28997
mp 1014 3458 3458
intro 28999
intro 29000
mp 1020 3458 29001
intro 29002
dne 29003
mp 1014 28998 29004
mp 28959 28974 29005
mp 26123 26124 29006
intro 29007
mp 215 26161 29008
intro 29009
intro 29010
gen 29011
gen 29012
mp 1104 28955 29013
intro 29014
= 22217 454
imp 29016 89
all 29017
imp 29018 89
spec 22235 28252 22237
mp 22225 29020 22252
= 3783 1149
imp 29022 89
all 29023
imp 29024 89
imp 28236 22233
imp 29025 29026
spec 22274 28252 22275
spec 29027 28252 29028
= 3783 69
imp 29030 89
all 29031
imp 29032 89
imp 123 29033
imp 355 29034
imp 1072 29035
spec 3791 1 3794
spec 29036 1 29037
mp 1054 29038 3458
spec 4904 1 4905
mp 1305 29040 4907
mp 1054 29041 3458
mp 359 29039 29042
mp 107 29043 5623
mp 29019 29029 29044
= 28252 28252
= 454 1
imp 29047 28236
spec 125 28252 3458
spec 29048 28252 29049
refl 28252
law 29051
mp 29046 29050 29052
mp 1006 29045 29053
mp 29019 29021 29054
intro 29055
gen 29056
mp 1100 29015 29057
intro 29058
= 1083 28729
imp 29060 89
all 29061
imp 29062 89
s 13145
+ 29064 1
* 673 127
= 29065 29066
imp 29067 89
all 29068
imp 29069 89
+ 29066 1
= 29071 5
imp 29072 89
all 29073
imp 29074 89
= 29065 5
imp 29076 89
all 29077
imp 29078 89
imp 29075 29079
imp 29070 29080
= 14071 17
imp 29082 89
all 29083
imp 29084 89
= 14071 5
imp 29086 89
all 29087
imp 29088 89
imp 123 29089
imp 29085 29090
all 29091
spec 140 16836 3458
spec 29092 4384 29093
spec 29081 70 29094
+ 161 51
+ 29096 1
= 29097 28729
imp 29098 89
all 29099
imp 29100 89
= 1083 29096
imp 29102 89
all 29103
imp 29104 89
+ 13145 51
= 29065 29106
imp 29107 89
all 29108
imp 29109 89
+ 29106 1
= 29111 5
imp 29112 89
all 29113
imp 29114 89
imp 29115 29079
imp 29110 29116
spec 29092 16839 29093
spec 29117 4384 29118
= 16836 16839
= 1082 1
imp 29121 29079
spec 125 16836 3458
spec 29122 16839 29123
= 1 29096
= 29096 1
= 29096 10245
refl 16839
law 29128
subst 29127 163 3733 17223 29129
subst 29126 16853 17241 17248 29130
subst 29125 16839 17241 29131 29129
s 3733
= 1 17245
= 17245 1
+ 2265 0
s 29136
= 29137 208
add0 3733
law 29139
refl 16859
law 29141
subst 29138 16858 3733 29140 29142
addS 3733 0
law 29144
subst 29135 16859 29133 29143 29145
refl 16853
law 29147
subst 29134 16853 29133 29146 29148
= 1082 208
refl 16836
law 29151
subst 29150 163 3733 17223 29152
subst 29121 29133 16853 29149 29153
subst 29121 16853 17241 17248 29154
subst 29121 17241 16839 29132 29155
mp 29120 29124 29156
mp 29105 29119 29157
+ 161 17
+ 29159 1
= 29160 28729
imp 29161 89
all 29162
imp 29163 89
= 29097 29159
imp 29165 89
all 29166
imp 29167 89
+ 13145 127
= 29111 29169
imp 29170 89
all 29171
imp 29172 89
+ 29169 1
= 29174 5
imp 29175 89
all 29176
imp 29177 89
imp 29178 29115
imp 29173 29179
+ 12528 51
+ 29181 1
= 29182 17
imp 29183 89
all 29184
imp 29185 89
= 29182 5
imp 29187 89
all 29188
imp 29189 89
imp 123 29190
imp 29186 29191
all 29192
+ 163 5
spec 140 16839 3458
spec 29193 29194 29195
spec 29180 4384 29196
= 162 161
imp 29198 89
all 29199
imp 29200 89
+ 13145 1
= 29202 13145
imp 29203 89
all 29204
imp 29205 89
+ 13145 5
= 29111 29207
imp 29208 89
all 29209
imp 29210 89
imp 359 29211
imp 29206 29212
+ 12528 1
= 29214 12528
imp 29215 89
all 29216
imp 29217 89
+ 12528 17
+ 29219 1
= 29220 17631
imp 29221 89
all 29222
imp 29223 89
imp 123 29224
imp 29218 29225
all 29226
+ 2381 1
= 29228 127
imp 29229 89
all 29230
imp 29231 89
+ 2381 17
+ 29233 1
= 29234 150
imp 29235 89
all 29236
imp 29237 89
imp 123 29238
imp 29232 29239
all 29240
all 29241
spec 159 163 3458
spec 29242 163 29243
spec 29227 51 29244
spec 29213 5 29245
spec 107 163 3458
mp 29201 29246 29247
mp 355 29248 3458
mp 29168 29197 29249
= 29194 4384
= 29159 1
imp 29252 29178
spec 125 29194 3458
spec 29253 4384 29254
+ 5 3733
= 1 28729
= 28729 1
* 9859 5
* 9796 17
= 29260 1
+ 247 163
+ 3685 161
= 29263 1
+ 5 163
+ 17 161
= 29266 25
refl 29265
law 29268
subst 29267 163 3733 17223 29269
+ 1 161
= 29263 29271
refl 29262
law 29273
subst 29272 247 5 8068 29274
subst 29264 29265 29256 29270 29275
* 9796 1
+ 55 1379
= 29277 29278
spec 4468 127 4469
spec 29279 5 29280
subst 29261 29262 29256 29276 29281
= 28729 3768
= 671 1
= 1 9808
= 9808 1
s 26398
= 29287 208
refl 3708
law 29289
subst 29288 3707 127 25525 29290
addS 127 0
law 29292
subst 29286 3708 413 29291 29293
refl 3702
law 29295
subst 29285 3702 413 29294 29296
subst 29284 3702 9859 10109 29297
refl 4384
law 29299
subst 29283 413 9859 29298 29300
subst 29258 29259 29256 29282 29301
subst 29257 4384 29256 29302 29300
+ 3733 5
spec 17156 5 17157
= 29159 42
refl 29194
law 29307
subst 29306 163 3733 17223 29308
subst 29252 29304 29256 29305 29309
subst 29252 29256 4384 29303 29310
mp 29251 29255 29311
mp 29164 29250 29312
mp 29101 29158 29313
mp 29063 29095 29314
= 3377 142
imp 29316 89
all 29317
imp 29318 89
= 29071 1377
imp 29320 89
all 29321
imp 29322 89
imp 136 29323
imp 29319 29324
= 3954 479
imp 29326 89
all 29327
imp 29328 89
= 28279 1459
imp 29330 89
all 29331
imp 29332 89
imp 123 29333
imp 29329 29334
all 29335
= 4053 127
imp 29337 89
all 29338
imp 29339 89
* 2058 17
+ 29341 1
= 29342 163
imp 29343 89
all 29344
imp 29345 89
imp 123 29346
imp 29340 29347
all 29348
all 29349
spec 172 413 3458
spec 29350 17 29351
spec 29336 5 29352
spec 29325 1 29353
mp 1081 29354 3458
mp 123 29355 3458
mp 28734 29315 29356
intro 29357
intro 29358
intro 29359
gen 29360
gen 29361
gen 29362
gen 29363
mp 1094 29059 29364
intro 29365
imp 1422 1063
imp 10271 29367
imp 1354 29368
spec 1067 5 3458
spec 29369 1 29370
mp 1046 29371 3458
mp 1048 29372 8879
spec 28409 1 28410
mp 201 29374 3458
mp 202 29373 29375
intro 29376
intro 29377
intro 29378
gen 29379
gen 29380
mp 1077 29366 29381
intro 29382
spec 1058 5 22336
mp 1046 29384 3458
mp 1048 29385 3458
mp 119 3458 29386
intro 29387
intro 29388
intro 29389
intro 29390
gen 29391
gen 29392
mp 1068 29383 29393
intro 29394
= 1002 183
imp 29396 89
all 29397
imp 29398 89
= 17569 996
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
imp 29399 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 1041 29409
all 29410
= 1002 0
imp 29412 89
all 29413
imp 29414 89
= 246 996
imp 29416 89
all 29417
imp 29418 89
imp 29419 89
imp 29415 29420
imp 29421 89
imp 29422 89
all 29423
imp 29424 89
ind 1041
spec 29423 0 3458
mp 989 29427 3458
intro 29428
mp 29425 29426 29429
= 1002 671
imp 29431 89
all 29432
imp 29433 89
= 17593 996
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
imp 29434 29439
imp 29440 89
imp 29441 89
all 29442
imp 29443 89
imp 1165 29444
spec 1037 5 3458
spec 29445 1 29446
mp 1021 29447 3458
mp 1035 3458 29448
intro 29449
gen 29450
mp 1040 3458 29451
intro 29452
dne 29453
intro 29454
gen 29455
mp 29411 29430 29456
mp 1042 29395 29457
intro 29458
= 28664 183
imp 29460 89
all 29461
imp 29462 89
* 294 294
= 17569 29464
imp 29465 89
all 29466
imp 29467 89
imp 29468 89
imp 29463 29469
imp 29470 89
spec 1033 208 3458
* 296 296
= 7 29473
imp 29474 89
all 29475
imp 29476 89
imp 29477 89
imp 28677 29478
imp 29479 89
= 8 28220
imp 29481 89
all 29482
imp 29483 89
= 996 1
imp 29484 29485
imp 28677 29486
spec 229 28680 3458
spec 29487 6 29488
imp 17590 89
= 8 413
imp 29491 89
all 29492
imp 29493 89
imp 29490 29494
spec 992 6 3458
spec 29495 28680 29496
mp 29404 29497 3458
mp 29463 29489 29498
mp 1018 3458 3458
intro 29500
intro 29501
mp 1020 3458 29502
intro 29503
dne 29504
mp 1018 29499 29505
spec 1009 208 3458
subst 29480 28680 6 29506 29507
mp 29471 29472 29508
intro 29509
mp 1035 3458 29510
intro 29511
spec 1033 1 3458
imp 136 28236
imp 1154 29514
= 28427 17
imp 29516 89
all 29517
imp 29518 89
imp 123 28467
imp 29519 29520
all 29521
spec 140 28252 3458
spec 29522 5 29523
spec 29515 6 29524
mp 1014 29525 29004
mp 6551 29526 26183
mp 29399 3458 29527
mp 29403 29528 3458
intro 29529
mp 29406 29513 29530
intro 29531
mp 1035 3458 29532
intro 29533
mp 29404 29512 29534
intro 29535
dne 29536
intro 29537
gen 29538
gen 29539
mp 1038 29459 29540
intro 29541
spec 107 28252 3458
mp 1006 3458 29543
spec 1000 1 3458
mp 1000 29544 29545
intro 29546
gen 29547
mp 1010 29542 29548
intro 29549
s 28252
+ 29551 1327
= 29552 28680
spec 998 1327 3458
+ 994 23276
= 29555 1
+ 1 28252
+ 1 29557
+ 51 29558
= 1 996
* 246 246
* 4464 4464
= 29562 1
+ 246 29557
spec 11405 29557 17191
* 1 246
+ 8566 29566
* 5 4464
+ 16176 29568
= 29569 1
+ 246 29566
+ 4464 29568
= 29572 11403
= 29568 1
+ 52 28252
+ 10956 454
+ 1 454
= 29576 29577
refl 29575
law 29579
subst 29578 52 1 11009 29580
spec 16195 1 16197
subst 29574 29575 29557 29581 29582
refl 29571
law 29584
subst 29573 29566 29557 29583 29585
+ 1 29568
= 29569 29587
= 16176 1
= 16206 1
+ 51 55
= 16209 246
refl 29591
law 29593
subst 29592 55 1 22244 29594
= 16206 23399
refl 8567
law 29597
subst 29596 982 51 8556 29598
subst 29590 29591 246 29595 29599
spec 8568 1 8574
subst 29589 8567 246 29600 29601
refl 29567
law 29603
subst 29588 8566 246 29602 29604
subst 29570 29571 29564 29586 29605
spec 4467 246 14672
subst 29563 29567 29564 29606 29607
subst 29563 29564 29559 29565 29608
* 246 208
* 4464 6
= 29611 4465
refl 29610
law 29613
subst 29612 208 246 11219 29614
* 1 6
= 996 29616
refl 28680
law 29618
subst 29617 208 246 11219 29619
subst 29485 29610 29561 29615 29620
subst 29485 29561 29559 29609 29621
subst 29560 28680 29559 29622 29619
+ 51 28252
+ 29624 1327
+ 51 454
+ 29626 23276
= 29627 1
+ 28252 1327
+ 51 29629
+ 454 23276
+ 51 29631
= 29632 246
= 29631 1
+ 28252 1
+ 1 29635
+ 454 5
+ 5 29637
= 29638 8
= 1002 29577
spec 15 28252 3458
spec 29640 1 29641
refl 29636
law 29643
subst 29639 29635 29557 29642 29644
+ 454 8
+ 5 1002
= 29646 29647
+ 1149 8
+ 5 1150
= 29649 29650
all 29651
spec 34 28252 3458
spec 29652 1 29653
spec 29648 1 29654
subst 29634 29636 29558 29645 29655
refl 29630
law 29657
subst 29633 29629 29558 29656 29658
+ 29626 1
+ 51 1002
= 29660 29661
spec 11406 28252 11407
spec 29662 1327 29663
subst 29628 29630 29559 29659 29664
+ 1 23276
= 29555 29666
= 994 1
+ 28252 51
spec 29640 51 29641
+ 454 51
= 1 29671
= 29671 1
+ 28252 0
s 29674
+ 454 0
s 29676
= 29677 208
add0 28252
law 29679
refl 29675
law 29681
subst 29678 29674 28252 29680 29682
addS 28252 0
law 29684
subst 29673 29675 29551 29683 29685
refl 29669
law 29687
subst 29672 29669 29551 29686 29688
subst 29668 29669 29624 29670 29689
refl 29552
law 29691
subst 29667 29551 29624 29690 29692
subst 29556 29625 29559 29665 29693
subst 29556 29559 28680 29623 29694
mp 29553 29554 29695
intro 29696
gen 29697
mp 1001 29550 29698
intro 29699
mp 201 3458 24184
intro 29701
dne 29702
intro 29703
gen 29704
gen 29705
mp 993 29700 29706
intro 29707
+ 976 0
= 29709 0
spec 979 0 3458
= 29709 1
= 29709 11204
mul0 0
law 29714
refl 29709
law 29716
subst 29713 976 0 29715 29717
subst 29712 10833 0 10838 29718
mp 29710 29711 29719
intro 29720
mp 981 3458 29721
= 4476 982
spec 984 0 3458
= 4476 1
= 1 982
refl 982
law 29727
subst 29726 982 51 8556 29728
subst 29725 51 982 29729 4480
mp 29723 29724 29730
intro 29731
mp 986 29722 29732
intro 29733
mp 989 29708 29734
intro 29735
imp 934 89
all 29737
imp 29738 89
imp 973 29739
all 29740
imp 1958 89
all 29742
imp 29743 89
ind 973
spec 29742 0 3458
spec 345 1 3458
mp 345 29746 29747
intro 29748
mp 29744 29745 29749
imp 2093 89
all 29751
imp 29752 89
spec 29751 1 3458
imp 2013 2093
imp 2008 29755
imp 903 2580
all 29757
all 29758
imp 29759 923
imp 29760 89
imp 29761 89
imp 261 29762
imp 29763 89
imp 29764 89
all 29765
imp 29766 89
imp 29767 89
all 29768
imp 29769 89
imp 313 29770
imp 8445 29771
all 29772
spec 938 17 3458
spec 29773 5 29774
spec 29756 1 29775
mp 895 29776 3458
mp 898 29777 3458
mp 934 29754 29778
intro 29779
mp 29753 3458 29780
intro 29781
spec 29751 208 3458
= 941 2068
imp 29784 89
all 29785
imp 29786 89
+ 2073 413
= 17 29788
imp 29789 89
all 29790
imp 29791 89
imp 29792 89
imp 29787 29793
imp 29794 89
imp 29795 89
imp 2065 29796
imp 29797 89
imp 29798 89
imp 261 29799
imp 29800 89
imp 29801 89
all 29802
imp 29803 89
imp 29804 89
all 29805
imp 29806 89
imp 2011 29807
imp 2008 29808
imp 29759 954
imp 29810 89
imp 29811 89
imp 261 29812
imp 29813 89
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
all 29818
imp 29819 89
imp 293 29820
imp 8445 29821
all 29822
spec 969 17 3458
spec 29823 5 29824
spec 29809 1 29825
mp 895 29826 3458
mp 897 29827 3458
mp 965 29783 29828
intro 29829
mp 29753 3458 29830
intro 29831
mp 898 29782 29832
intro 29833
dne 29834
mp 29753 3458 29835
intro 29836
gen 29837
mp 972 3458 29838
intro 29839
dne 29840
intro 29841
gen 29842
mp 29741 29750 29843
gen 29844
mp 975 29736 29845
intro 29846
+ 2066 1
= 29848 2636
imp 29849 89
all 29850
imp 29851 89
+ 2641 673
= 17 29853
imp 29854 89
all 29855
imp 29856 89
imp 29857 89
imp 29852 29858
imp 29859 89
imp 29860 89
imp 2664 29861
imp 29862 89
imp 29863 89
imp 261 29864
imp 29865 89
imp 29866 89
all 29867
imp 29868 89
imp 29869 89
all 29870
imp 29871 89
= 7 496
imp 29873 89
all 29874
imp 29875 89
* 1 496
+ 29877 5
= 281 29878
imp 29879 89
all 29880
imp 29881 89
imp 29882 89
imp 29876 29883
imp 29884 89
imp 29885 280
imp 2630 29886
all 29887
all 29888
imp 29889 89
imp 29860 29890
imp 29891 89
imp 29892 89
all 29893
imp 29894 89
imp 29895 89
all 29896
imp 638 280
imp 13609 29898
all 29899
all 29900
imp 29901 89
imp 13628 29902
imp 29903 89
imp 29904 89
all 29905
imp 29906 89
imp 29907 89
all 29908
imp 29909 89
= 833 802
imp 29911 89
all 29912
imp 29913 89
imp 29914 89
imp 799 29915
imp 29916 89
imp 29917 280
imp 793 29918
all 29919
all 29920
imp 29921 89
imp 789 29922
imp 29923 89
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
all 29928
imp 29929 89
all 29930
all 29931
spec 825 5 3458
spec 29932 1 29933
spec 823 413 29934
spec 29910 183 29935
+ 2634 1
= 29937 13615
imp 29938 89
all 29939
imp 29940 89
+ 13620 899
= 17 29942
imp 29943 89
all 29944
imp 29945 89
imp 29946 89
imp 29941 29947
imp 29948 89
imp 29949 89
imp 13612 29950
imp 29951 89
imp 29952 89
imp 261 29953
imp 29954 89
imp 29955 89
all 29956
imp 29957 89
imp 29958 89
all 29959
imp 29960 89
+ 13613 1
= 29962 17789
imp 29963 89
all 29964
imp 29965 89
+ 17794 2058
= 17 29967
imp 29968 89
all 29969
imp 29970 89
imp 29971 89
imp 29966 29972
imp 29973 89
imp 29974 89
imp 17786 29975
imp 29976 89
imp 29977 89
imp 261 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29983 89
all 29984
imp 29985 89
imp 18045 29860
= 3377 2636
imp 29988 89
all 29989
imp 29990 89
+ 2641 479
= 17 29992
imp 29993 89
all 29994
imp 29995 89
imp 29996 89
imp 29991 29997
imp 29998 89
imp 18046 29999
imp 30000 89
imp 29987 30001
imp 30002 89
= 127 254
imp 30004 89
all 30005
imp 30006 89
imp 30007 89
imp 252 30008
imp 30009 89
= 479 304
imp 30011 89
all 30012
imp 30013 89
imp 30014 89
imp 302 30015
imp 30016 89
imp 3811 30017
= 479 318
imp 30019 89
all 30020
imp 30021 89
imp 30022 89
imp 317 30023
imp 30024 89
imp 3813 30025
imp 30026 89
imp 30018 30027
imp 30028 89
imp 21546 30029
imp 13609 30030
all 30031
all 30032
= 127 29942
imp 30034 89
all 30035
imp 30036 89
imp 30037 89
imp 29941 30038
imp 30039 89
imp 30040 89
imp 30033 30041
imp 30042 89
imp 30043 89
imp 30010 30044
imp 30045 89
imp 30046 89
all 30047
imp 30048 89
spec 29984 5 3458
spec 30047 1 3458
= 246 3662
imp 30052 89
all 30053
imp 30054 89
+ 22119 0
= 142 30056
imp 30057 89
all 30058
imp 30059 89
imp 30060 89
imp 30055 30061
imp 30062 89
= 246 899
imp 30064 89
all 30065
imp 30066 89
= 246 2058
imp 30068 89
all 30069
imp 30070 89
= 7 3673
imp 30072 89
all 30073
imp 30074 89
* 1 3673
+ 30076 5
= 479 30077
imp 30078 89
all 30079
imp 30080 89
imp 30081 89
imp 30075 30082
imp 30083 89
imp 30084 22112
imp 30071 30085
spec 29888 0 3458
spec 30086 0 30087
spec 350 479 3458
mp 30067 30088 30089
mp 30063 30090 3458
mp 261 3458 30091
= 5 629
imp 30093 89
* 296 479
s 30095
= 295 30096
imp 30097 89
all 30098
imp 30099 89
* 1 30096
+ 30101 6
= 281 30102
imp 30103 89
all 30104
imp 30105 89
imp 30106 89
imp 30100 30107
imp 30108 89
= 17569 2626
imp 30110 89
all 30111
imp 30112 89
= 941 4054
imp 30114 89
all 30115
imp 30116 89
* 940 281
s 30118
= 7 30119
imp 30120 89
all 30121
imp 30122 89
* 1 30119
+ 30124 5
= 629 30125
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
imp 30123 30130
imp 30131 89
* 940 142
s 30133
= 7 30134
imp 30135 89
all 30136
imp 30137 89
* 1 30134
+ 30139 5
= 479 30140
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
imp 30138 30145
imp 30146 89
imp 30132 30147
imp 30117 30148
imp 809 29885
imp 17783 30150
all 30151
spec 30152 6 3458
spec 30149 208 30153
= 941 6
imp 30155 89
all 30156
imp 30157 89
imp 4637 30158
spec 190 6 3458
spec 30159 629 30160
mp 2522 30161 3458
mp 30113 30154 30162
imp 2573 30109
= 7 30096
imp 30165 89
all 30166
imp 30167 89
+ 30101 5
= 281 30169
imp 30170 89
all 30171
imp 30172 89
imp 30173 89
imp 30168 30174
imp 30175 89
imp 2575 30176
imp 30177 89
imp 30164 30178
* 413 281
s 30180
= 7 30181
imp 30182 89
all 30183
imp 30184 89
* 1 30181
+ 30186 5
= 629 30187
imp 30188 89
all 30189
imp 30190 89
imp 30191 89
imp 30185 30192
imp 30193 89
imp 3809 2009
all 30195
= 295 30119
imp 30197 89
all 30198
imp 30199 89
+ 30124 6
= 629 30201
imp 30202 89
all 30203
imp 30204 89
imp 30205 89
imp 30200 30206
imp 30207 89
imp 30196 30208
imp 30196 89
imp 30210 30132
imp 30211 89
imp 30209 30212
imp 30213 89
imp 30194 30214
imp 25027 30215
* 296 629
s 30217
= 295 30218
imp 30219 89
all 30220
imp 30221 89
* 1 30218
+ 30223 6
= 800 30224
imp 30225 89
all 30226
imp 30227 89
imp 30228 89
imp 30222 30229
imp 30230 89
imp 4042 30231
= 7 30218
imp 30233 89
all 30234
imp 30235 89
+ 30223 5
= 800 30237
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
imp 30236 30242
imp 30243 89
imp 4044 30244
imp 30245 89
imp 30232 30246
imp 30247 89
imp 809 30248
imp 3805 30249
all 30250
spec 30251 5 3458
spec 30216 1 30252
mp 2522 30253 3458
all 30152
imp 17907 843
all 30256
all 30257
= 775 4054
imp 30259 89
all 30260
imp 30261 89
imp 734 30194
imp 30262 30263
imp 30258 30264
= 184 5398
imp 30266 89
all 30267
imp 30268 89
* 183 833
s 30270
= 7 30271
imp 30272 89
all 30273
imp 30274 89
* 1 30271
+ 30276 5
= 2363 30277
imp 30278 89
all 30279
imp 30280 89
imp 30281 89
imp 30275 30282
imp 30283 89
imp 30284 809
imp 30269 30285
all 30286
all 30287
imp 29885 809
imp 17783 30289
imp 30288 30290
all 30291
* 183 2363
s 30293
= 7 30294
imp 30295 89
all 30296
imp 30297 89
* 1 30294
+ 30299 5
= 2523 30300
imp 30301 89
all 30302
imp 30303 89
imp 30304 89
imp 30298 30305
imp 30306 89
imp 30307 842
imp 622 30308
all 30309
all 30310
imp 638 842
imp 850 30312
imp 30311 30313
all 30314
all 30315
* 183 2523
s 30317
= 7 30318
imp 30319 89
all 30320
imp 30321 89
* 1 30318
+ 30323 5
= 4036 30324
imp 30325 89
all 30326
imp 30327 89
imp 30328 89
imp 30322 30329
imp 30330 89
= 2363 631
imp 30332 89
all 30333
imp 30334 89
imp 30335 89
imp 628 30336
imp 30337 89
imp 30331 30338
imp 622 30339
all 30340
all 30341
= 800 753
imp 30343 89
all 30344
imp 30345 89
imp 30346 89
imp 751 30347
imp 30348 89
imp 30349 30284
imp 850 30350
imp 30342 30351
all 30352
all 30353
all 30354
* 183 4036
s 30356
= 7 30357
imp 30358 89
all 30359
imp 30360 89
* 1 30357
+ 30362 5
= 4145 30363
imp 30364 89
all 30365
imp 30366 89
imp 30367 89
imp 30361 30368
imp 30369 89
imp 30370 638
imp 622 30371
all 30372
all 30373
imp 857 30307
imp 850 30375
imp 30374 30376
all 30377
all 30378
all 30379
all 30380
= 4272 835
imp 30382 89
all 30383
imp 30384 89
imp 30385 89
imp 832 30386
imp 30387 89
imp 30388 638
imp 622 30389
all 30390
all 30391
= 4036 631
imp 30393 89
all 30394
imp 30395 89
imp 30396 89
imp 628 30397
imp 30398 89
imp 857 30399
imp 850 30400
imp 30392 30401
all 30402
all 30403
all 30404
all 30405
all 30406
spec 866 479 3458
spec 30407 142 30408
spec 30381 127 30409
spec 30355 17 30410
spec 30316 2058 30411
spec 30292 5 30412
spec 30265 1 30413
mp 30255 30414 3458
mp 2630 30415 3458
mp 280 30416 3458
mp 29885 30254 30417
mp 30164 3458 3458
intro 30419
intro 30420
mp 30179 30418 30421
intro 30422
dne 30423
mp 2573 30424 3458
mp 30109 30163 30425
intro 30426
mp 2574 3458 30427
spec 30149 1 30153
mp 30113 30429 30162
mp 30177 3458 3458
intro 30431
intro 30432
mp 30179 30418 30433
intro 30434
dne 30435
mp 2575 30436 3458
mp 30176 30430 30437
intro 30438
mp 2576 30428 30439
intro 30440
intro 30441
= 25 800
imp 30443 89
all 30444
imp 30445 89
imp 1422 4637
imp 136 30447
spec 225 5 3458
spec 30448 629 30449
spec 8222 629 8223
mp 2630 30451 3458
mp 30446 30450 30452
mp 30094 30453 3458
mp 2522 30442 30454
mp 2579 3458 30455
intro 30456
imp 3809 2106
all 30458
* 294 142
s 30460
= 17569 30461
imp 30462 89
all 30463
imp 30464 89
* 1 30461
+ 30466 183
= 479 30467
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 30465 30472
imp 30473 89
imp 30459 30474
imp 30459 89
= 184 30461
imp 30477 89
all 30478
imp 30479 89
+ 30466 17
= 479 30481
imp 30482 89
all 30483
imp 30484 89
imp 30485 89
imp 30480 30486
imp 30487 89
imp 30476 30488
imp 30489 89
imp 30475 30490
imp 30491 89
subst 1189 5 629 3458 4577
imp 2571 290
imp 3809 30494
all 30495
* 17911 142
s 30497
= 295 30498
imp 30499 89
all 30500
imp 30501 89
* 1 30498
+ 30503 6
= 479 30504
imp 30505 89
all 30506
imp 30507 89
imp 30508 89
imp 30502 30509
imp 30510 89
imp 30496 30511
imp 30496 89
= 7 30498
imp 30514 89
all 30515
imp 30516 89
+ 30503 5
= 479 30518
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
imp 30517 30523
imp 30524 89
imp 30513 30525
imp 30526 89
imp 30512 30527
imp 30528 89
* 2626 127
s 30530
= 7 30531
imp 30532 89
all 30533
imp 30534 89
* 1 30531
+ 30536 5
= 142 30537
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
imp 30535 30542
imp 30543 89
= 4053 30531
imp 30545 89
all 30546
imp 30547 89
+ 30536 629
= 142 30549
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
imp 30548 30554
imp 30555 89
* 4054 142
s 30557
= 5042 30558
imp 30559 89
all 30560
imp 30561 89
* 1 30558
+ 30563 800
= 479 30564
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 30562 30569
imp 30570 89
= 7 30558
imp 30572 89
all 30573
imp 30574 89
+ 30563 5
= 479 30576
imp 30577 89
all 30578
imp 30579 89
imp 30580 89
imp 30575 30581
imp 30582 89
imp 30583 27201
imp 30571 30584
* 4162 479
s 30586
= 184 30587
imp 30588 89
all 30589
imp 30590 89
* 1 30587
+ 30592 17
= 281 30593
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
imp 30591 30598
imp 30599 89
= 7 30587
imp 30601 89
all 30602
imp 30603 89
+ 30592 5
= 281 30605
imp 30606 89
all 30607
imp 30608 89
imp 30609 89
imp 30604 30610
imp 30611 89
imp 30612 119
imp 30600 30613
all 30614
= 184 30181
imp 30616 89
all 30617
imp 30618 89
+ 30186 17
= 629 30620
imp 30621 89
all 30622
imp 30623 89
imp 30624 89
imp 30619 30625
imp 30626 89
imp 30194 119
imp 30627 30628
all 30629
all 30630
= 800 573
imp 30632 89
all 30633
imp 30634 89
imp 30635 89
imp 571 30636
imp 30637 89
= 800 727
imp 30639 89
all 30640
imp 30641 89
imp 30642 89
imp 726 30643
imp 30644 89
imp 30645 119
imp 30638 30646
all 30647
all 30648
all 30649
spec 740 127 3458
spec 30650 17 30651
spec 30631 629 30652
spec 30615 281 30653
spec 30585 1 30654
* 2626 479
s 30656
= 4053 30657
imp 30658 89
all 30659
imp 30660 89
* 1 30657
+ 30662 629
= 281 30663
imp 30664 89
all 30665
imp 30666 89
imp 30667 89
imp 30661 30668
imp 30669 89
= 5042 2626
imp 30671 89
all 30672
imp 30673 89
= 5089 4054
imp 30675 89
all 30676
imp 30677 89
* 4054 281
s 30679
= 7 30680
imp 30681 89
all 30682
imp 30683 89
* 1 30680
+ 30685 5
= 629 30686
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
imp 30684 30691
imp 30692 89
imp 30693 30583
imp 30678 30694
spec 30152 629 3458
spec 30695 281 30696
spec 107 2058 3458
mp 30674 30697 30698
mp 30670 30699 3458
mp 30556 30655 30700
= 184 536
imp 30702 89
all 30703
imp 30704 89
* 1 536
+ 30706 17
= 479 30707
imp 30708 89
all 30709
imp 30710 89
imp 30711 89
imp 30705 30712
imp 30713 89
subst 30714 5 629 3458 3458
mp 30544 30701 30715
subst 30529 281 1 30716 3458
subst 30492 629 5 30493 30717
mp 2579 3458 30718
intro 30719
mp 30094 30457 30720
intro 30721
dne 30722
intro 30723
intro 30724
gen 30725
gen 30726
mp 2664 3458 30727
mp 29860 30728 3458
intro 30729
mp 29863 30092 30730
intro 30731
mp 29866 30051 30732
intro 30733
mp 30049 30050 30734
intro 30735
intro 30736
mp 29987 3458 8908
mp 18045 3458 3458
intro 30739
dne 30740
intro 30741
mp 30000 30738 30742
intro 30743
mp 30003 30737 30744
intro 30745
mp 29889 3458 3458
intro 30747
intro 30748
mp 29891 3458 30749
intro 30750
dne 30751
mp 29889 30746 30752
intro 30753
mp 29860 3458 3458
intro 30755
intro 30756
mp 29891 3458 30757
intro 30758
dne 30759
mp 29860 30754 30760
intro 30761
mp 29892 30762 3458
mp 29986 3458 30763
intro 30764
gen 30765
mp 29894 3458 30766
intro 30767
dne 30768
mp 29961 3458 30769
intro 30770
gen 30771
mp 29897 29936 30772
intro 30773
dne 30774
intro 30775
mp 789 3458 3458
intro 30777
intro 30778
mp 885 3458 30779
intro 30780
dne 30781
mp 789 30776 30782
intro 30783
mp 883 3458 3458
intro 30785
intro 30786
mp 885 3458 30787
intro 30788
dne 30789
mp 883 30784 30790
intro 30791
mp 886 3458 3458
intro 30793
intro 30794
mp 888 3458 30795
intro 30796
dne 30797
mp 886 30792 30798
intro 30799
mp 888 3458 22064
intro 30801
dne 30802
mp 261 30800 30803
intro 30804
mp 889 30805 3458
mp 29872 3458 30806
intro 30807
gen 30808
mp 891 3458 30809
intro 30810
dne 30811
mp 21153 3458 30812
intro 30813
gen 30814
mp 894 3458 30815
intro 30816
dne 30817
intro 30818
intro 30819
gen 30820
gen 30821
gen 30822
mp 970 29847 30823
intro 30824
imp 29999 89
imp 2664 30826
imp 30827 89
imp 30828 89
imp 261 30829
imp 30830 89
imp 30831 89
all 30832
imp 30833 89
imp 30834 89
all 30835
imp 30836 89
imp 29999 29890
imp 30838 89
imp 30839 89
all 30840
imp 30841 89
imp 30842 89
all 30843
spec 29910 17 29935
= 3954 13615
imp 30846 89
all 30847
imp 30848 89
+ 13620 281
= 17 30850
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
imp 30849 30855
imp 30856 89
imp 30857 89
imp 13612 30858
imp 30859 89
imp 30860 89
imp 261 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
= 4053 17789
imp 30870 89
all 30871
imp 30872 89
+ 17794 629
= 17 30874
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
imp 30873 30879
imp 30880 89
imp 30881 89
imp 17786 30882
imp 30883 89
imp 30884 89
imp 261 30885
imp 30886 89
imp 30887 89
all 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
= 127 30850
imp 30894 89
all 30895
imp 30896 89
imp 30897 89
imp 30849 30898
imp 30899 89
imp 30900 89
imp 30033 30901
imp 30902 89
imp 30903 89
imp 30010 30904
imp 30905 89
imp 30906 89
all 30907
imp 30908 89
spec 30891 5 3458
spec 30907 1 3458
mp 29999 30728 3458
intro 30912
mp 30828 30092 30913
intro 30914
mp 30831 30911 30915
intro 30916
mp 30909 30910 30917
intro 30918
intro 30919
mp 29987 3458 30742
mp 30000 30921 8908
intro 30922
mp 30003 30920 30923
intro 30924
mp 30838 3458 30749
intro 30926
dne 30927
mp 29889 30925 30928
intro 30929
mp 29999 3458 3458
intro 30931
intro 30932
mp 30838 3458 30933
intro 30934
dne 30935
mp 29999 30930 30936
intro 30937
mp 30839 30938 3458
mp 30893 3458 30939
intro 30940
gen 30941
mp 30841 3458 30942
intro 30943
dne 30944
mp 30869 3458 30945
intro 30946
gen 30947
mp 30844 30845 30948
intro 30949
dne 30950
intro 30951
mp 789 30952 30782
intro 30953
mp 883 30954 30790
intro 30955
mp 886 30956 30798
intro 30957
mp 261 30958 30803
intro 30959
mp 889 30960 3458
mp 30837 3458 30961
intro 30962
gen 30963
mp 891 3458 30964
intro 30965
dne 30966
mp 13594 3458 30967
intro 30968
gen 30969
mp 894 3458 30970
intro 30971
dne 30972
intro 30973
intro 30974
gen 30975
gen 30976
gen 30977
mp 939 30825 30978
intro 30979
* 413 629
s 30981
= 7 30982
imp 30983 89
all 30984
imp 30985 89
* 1 30982
+ 30987 5
= 800 30988
imp 30989 89
all 30990
imp 30991 89
imp 30992 89
imp 30986 30993
imp 30994 89
imp 30995 89
all 30996
imp 842 89
all 30998
imp 30999 89
= 2363 273
imp 31001 89
all 31002
imp 31003 89
imp 31004 89
imp 271 31005
imp 31006 89
imp 31007 89
all 31008
imp 31009 89
all 31010
spec 450 281 3458
spec 31011 479 31012
spec 31000 5 31013
= 184 30982
imp 31015 89
all 31016
imp 31017 89
+ 30987 17
= 800 31019
imp 31020 89
all 31021
imp 31022 89
imp 31023 89
imp 31018 31024
imp 31025 89
* 671 800
s 31027
= 7 31028
imp 31029 89
all 31030
imp 31031 89
* 1 31028
+ 31033 5
= 833 31034
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
imp 31032 31039
imp 31040 89
* 671 281
s 31042
= 184 31043
imp 31044 89
all 31045
imp 31046 89
* 1 31043
+ 31048 17
= 629 31049
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
imp 31047 31054
imp 31055 89
= 7 31043
imp 31057 89
all 31058
imp 31059 89
+ 31048 5
= 629 31061
imp 31062 89
all 31063
imp 31064 89
imp 31065 89
imp 31060 31066
imp 31067 89
imp 31068 119
imp 31056 31069
s 14508
= 184 31071
imp 31072 89
all 31073
imp 31074 89
* 1 31071
+ 31076 17
= 800 31077
imp 31078 89
all 31079
imp 31080 89
imp 31081 89
imp 31075 31082
imp 31083 89
= 7 31071
imp 31085 89
all 31086
imp 31087 89
+ 31076 5
= 800 31089
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
imp 31088 31094
imp 31095 89
imp 31096 119
imp 31084 31097
all 31098
* 413 800
s 31100
= 184 31101
imp 31102 89
all 31103
imp 31104 89
* 1 31101
+ 31106 17
= 833 31107
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
imp 31105 31112
imp 31113 89
= 7 31101
imp 31115 89
all 31116
imp 31117 89
+ 31106 5
= 833 31119
imp 31120 89
all 31121
imp 31122 89
imp 31123 89
imp 31118 31124
imp 31125 89
imp 31126 119
imp 31114 31127
all 31128
all 31129
= 2363 573
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
imp 571 31135
imp 31136 89
= 2363 727
imp 31138 89
all 31139
imp 31140 89
imp 31141 89
imp 726 31142
imp 31143 89
imp 31144 119
imp 31137 31145
all 31146
all 31147
all 31148
spec 740 479 3458
spec 31149 142 31150
spec 31130 17 31151
spec 31099 1 31152
spec 31070 5 31153
imp 31041 31068
imp 24957 31155
imp 793 30285
all 31157
spec 31158 17 3458
spec 31156 1 31159
mp 24669 31160 3458
mp 30995 31161 3458
mp 21697 31154 31162
mp 21909 31163 3458
subst 31041 1 5 31164 3458
mp 31026 3458 31165
intro 31166
gen 31167
mp 30997 31014 31168
intro 31169
dne 31170
intro 31171
intro 31172
intro 31173
gen 31174
gen 31175
gen 31176
gen 31177
gen 31178
gen 31179
gen 31180
mp 867 30980 31181
intro 31182
imp 478 398
imp 359 31184
all 31185
= 26235 5
imp 31187 89
all 31188
imp 31189 89
imp 31190 89
imp 31186 31191
imp 31192 89
imp 31193 89
imp 359 31194
imp 31195 89
imp 31196 89
all 31197
+ 14813 1
= 31199 5
imp 31200 89
all 31201
imp 31202 89
imp 31203 89
imp 401 31204
imp 31205 89
imp 31206 89
imp 359 31207
imp 31208 89
imp 31209 89
all 31210
imp 31211 89
spec 411 128 3458
spec 31212 5 31213
imp 842 280
imp 1965 31215
all 31216
all 31217
imp 31218 89
imp 2039 31219
imp 31220 89
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
all 31225
imp 31226 89
imp 809 760
imp 793 31228
all 31229
all 31230
imp 31231 89
all 31232
= 8 479
imp 31234 89
all 31235
imp 31236 89
imp 31237 398
imp 359 31238
all 31239
imp 842 760
imp 1965 31241
all 31242
all 31243
imp 31244 89
all 31245
imp 31246 89
imp 10011 31247
imp 31240 31248
imp 359 31249
= 9953 5
imp 31251 89
all 31252
imp 31253 89
imp 30284 760
imp 622 31255
all 31256
all 31257
imp 31258 89
all 31259
imp 31260 89
imp 31254 31261
imp 401 31262
imp 359 31263
all 31264
= 2523 631
imp 31266 89
all 31267
imp 31268 89
imp 31269 89
imp 628 31270
imp 31271 89
imp 31272 760
imp 622 31273
all 31274
all 31275
imp 31276 89
all 31277
imp 31278 89
imp 21780 31279
imp 401 31280
imp 359 31281
all 31282
all 31283
spec 773 142 3458
spec 31284 127 31285
spec 31265 17 31286
spec 31250 1 31287
mp 359 31288 3458
mp 31186 31289 3458
= 9073 9078
imp 31291 89
all 31292
imp 31293 89
= 9872 14813
imp 31295 89
all 31296
imp 31297 89
imp 31203 10011
imp 31298 31299
= 9953 17
imp 31301 89
all 31302
imp 31303 89
imp 123 31254
imp 31304 31305
all 31306
spec 140 142 3458
spec 31307 9823 31308
spec 31300 1 31309
= 9823 9823
spec 31292 5 3458
refl 9823
law 31313
mp 31311 31312 31314
intro 31315
mp 31294 31310 31316
mp 31190 31317 3458
mp 9077 31290 31318
imp 30284 280
imp 2522 31320
all 31321
all 31322
imp 31323 89
imp 9361 31324
imp 31325 89
imp 31326 89
all 31327
imp 31328 89
imp 31329 89
all 31330
imp 31331 89
s 29066
= 672 31333
imp 31334 89
all 31335
imp 31336 89
* 1 31333
+ 31338 142
= 5 31339
imp 31340 89
all 31341
imp 31342 89
imp 31343 89
imp 31337 31344
imp 31345 89
= 142 29878
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
imp 29876 31351
imp 31352 89
= 127 29878
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
imp 29876 31358
imp 31359 89
imp 31353 31360
imp 1965 31361
all 31362
all 31363
imp 31364 89
imp 31346 31365
imp 31366 89
imp 31367 89
all 31368
imp 31237 289
imp 359 31370
all 31371
imp 27078 608
imp 359 31373
all 31374
* 899 142
s 31376
= 184 31377
imp 31378 89
all 31379
imp 31380 89
* 1 31377
+ 31382 17
= 5 31383
imp 31384 89
all 31385
imp 31386 89
imp 31387 89
imp 31381 31388
imp 31389 89
= 479 631
imp 31391 89
all 31392
imp 31393 89
imp 31394 89
imp 628 31395
imp 31396 89
imp 31397 645
imp 2522 31398
all 31399
all 31400
imp 31401 89
imp 31390 31402
imp 31403 89
imp 31404 89
all 31405
imp 31406 89
imp 394 31407
imp 31375 31408
imp 604 31409
imp 394 483
imp 359 31411
all 31412
= 5 21902
imp 31414 89
all 31415
imp 31416 89
imp 31417 89
imp 21901 31418
imp 31419 89
= 281 802
imp 31421 89
all 31422
imp 31423 89
imp 31424 89
imp 799 31425
imp 31426 89
= 127 802
imp 31428 89
all 31429
imp 31430 89
imp 31431 89
imp 799 31432
imp 31433 89
imp 31427 31434
imp 622 31435
all 31436
all 31437
imp 31438 89
imp 31420 31439
imp 31440 89
imp 31441 89
all 31442
imp 31443 89
imp 478 31444
imp 31413 31445
imp 474 31446
all 31447
spec 661 1 3458
spec 660 5 31449
spec 31448 127 31450
spec 31410 17 31451
mp 355 31452 3458
mp 31372 31453 3458
= 31199 17
imp 31455 89
all 31456
imp 31457 89
= 128 14813
imp 31459 89
all 31460
imp 31461 89
= 143 14816
imp 31463 89
all 31464
imp 31465 89
+ 14816 1
= 31467 5
imp 31468 89
all 31469
imp 31470 89
imp 31471 745
imp 31466 31472
spec 28853 9078 28854
spec 31473 5 31474
= 26146 9078
spec 31460 479 3458
spec 3699 479 3700
mp 31476 31477 31478
intro 31479
mp 31462 31475 31480
mp 31458 31481 3458
mp 132 31454 31482
imp 30307 280
imp 3373 31484
all 31485
all 31486
imp 31487 89
imp 12627 31488
imp 31489 89
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
all 31494
imp 31495 89
spec 31494 1 3458
imp 842 31360
imp 1965 31498
all 31499
all 31500
imp 31501 89
imp 31346 31502
imp 31503 89
spec 31327 17 3458
mp 31346 3458 3458
= 479 30187
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
imp 30185 31511
imp 31512 89
= 142 30187
imp 31514 89
all 31515
imp 31516 89
imp 31517 89
imp 30185 31518
imp 31519 89
imp 31513 31520
imp 21776 31521
= 479 802
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
imp 799 31527
imp 31528 89
imp 31427 31529
imp 3373 31530
all 31531
spec 31532 5 3458
spec 31522 1 31533
mp 1965 31534 3458
* 413 833
s 31536
= 7 31537
imp 31538 89
all 31539
imp 31540 89
* 1 31537
+ 31542 5
= 2363 31543
imp 31544 89
all 31545
imp 31546 89
imp 31547 89
imp 31541 31548
imp 31549 89
imp 31550 31513
imp 21776 31551
imp 30307 31427
imp 3373 31553
all 31554
spec 31555 5 3458
spec 31552 1 31556
mp 1965 31557 3458
mp 842 31558 3458
mp 31353 31535 31559
intro 31560
intro 31561
gen 31562
gen 31563
mp 31501 31506 31564
intro 31565
mp 31504 31505 31566
intro 31567
mp 31329 31497 31568
intro 31569
intro 31570
mp 31364 3458 3458
intro 31572
intro 31573
mp 31366 3458 31574
intro 31575
dne 31576
mp 31364 31571 31577
intro 31578
intro 31506
intro 31580
mp 31366 3458 31581
intro 31582
dne 31583
mp 31346 31579 31584
intro 31585
mp 31367 31586 3458
mp 31496 3458 31587
intro 31588
gen 31589
mp 31369 31483 31590
intro 31591
dne 31592
mp 31332 3458 31593
intro 31594
gen 31595
mp 31233 31319 31596
intro 31597
dne 31598
intro 31599
mp 31190 3458 3458
intro 31601
intro 31602
mp 31192 3458 31603
intro 31604
dne 31605
mp 31190 31600 31606
intro 31607
mp 31186 3458 3458
intro 31609
intro 31610
mp 31192 3458 31611
intro 31612
dne 31613
mp 31186 31608 31614
intro 31615
mp 31193 3458 3458
intro 31617
intro 31618
mp 31195 3458 31619
intro 31620
dne 31621
mp 31193 31616 31622
intro 31623
mp 359 3458 3458
intro 31625
intro 31626
mp 31195 3458 31627
intro 31628
dne 31629
mp 359 31624 31630
intro 31631
mp 31196 31632 3458
mp 31227 3458 31633
intro 31634
gen 31635
mp 31198 31214 31636
intro 31637
dne 31638
gen 31639
gen 31640
gen 31641
gen 31642
mp 826 31183 31643
intro 31644
imp 809 31360
imp 2192 31646
all 31647
all 31648
imp 31649 89
all 31650
imp 31651 89
imp 394 31652
all 31653
spec 31653 5 3458
mp 5600 31655 20012
intro 31656
= 184 671
imp 31658 89
all 31659
imp 31660 89
imp 31661 31646
all 31662
all 31663
imp 31664 89
all 31665
imp 31666 89
imp 534 31667
imp 31653 31668
all 31669
= 2 17
imp 31671 89
all 31672
imp 31673 89
imp 265 761
all 31675
all 31676
imp 31677 89
all 31678
imp 31679 89
imp 31674 31680
ind 31653
= 0 273
imp 31683 89
all 31684
imp 31685 89
imp 31686 89
imp 271 31687
imp 31688 89
imp 29885 31689
imp 265 31690
all 31691
all 31692
spec 31678 0 3458
= 775 0
imp 31695 89
all 31696
imp 31697 89
imp 112 4637
imp 31698 31699
spec 21789 0 21790
spec 31700 5 31701
mp 265 31702 3458
spec 112 5 3458
mp 31674 31703 31704
mp 26123 26124 31705
intro 31706
dne 31707
intro 31708
intro 31709
gen 31710
gen 31711
mp 31693 31694 31712
intro 31713
intro 31714
mp 31681 31682 31715
mp 394 3458 3458
= 184 673
imp 31718 89
all 31719
imp 31720 89
imp 842 645
imp 31721 31722
all 31723
all 31724
imp 31725 89
all 31726
imp 31727 89
imp 30194 89
all 31729
imp 809 89
all 31731
imp 31732 89
= 833 273
imp 31734 89
all 31735
imp 31736 89
imp 31737 89
imp 271 31738
imp 31739 89
imp 31740 89
all 31741
imp 31742 89
all 31743
spec 450 479 3458
spec 31744 142 31745
spec 31733 5 31746
imp 30284 31434
imp 903 31748
all 31749
all 31750
imp 31751 89
all 31752
imp 31753 89
= 184 14627
imp 31755 89
all 31756
imp 31757 89
* 1 14627
+ 31759 17
= 5 31760
imp 31761 89
all 31762
imp 31763 89
imp 31764 89
imp 31758 31765
imp 31766 89
imp 31529 31434
imp 793 31768
all 31769
all 31770
imp 31771 89
imp 31767 31772
imp 31773 89
imp 31774 89
all 31775
imp 31237 285
imp 359 31777
all 31778
* 673 281
s 31780
= 184 31781
imp 31782 89
all 31783
imp 31784 89
* 1 31781
+ 31786 17
= 5 31787
imp 31788 89
all 31789
imp 31790 89
imp 31791 89
imp 31785 31792
imp 31793 89
= 281 835
imp 31795 89
all 31796
imp 31797 89
imp 31798 89
imp 832 31799
imp 31800 89
= 127 835
imp 31802 89
all 31803
imp 31804 89
imp 31805 89
imp 832 31806
imp 31807 89
imp 31801 31808
imp 1965 31809
all 31810
all 31811
imp 31812 89
imp 31794 31813
imp 31814 89
imp 31815 89
all 31816
imp 31817 89
imp 31237 31818
imp 31779 31819
imp 1591 31820
imp 394 1922
imp 359 31822
all 31823
= 5 31019
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
imp 31018 31829
imp 31830 89
= 629 30277
imp 31832 89
all 31833
imp 31834 89
imp 31835 89
imp 30275 31836
imp 31837 89
= 127 30277
imp 31839 89
all 31840
imp 31841 89
imp 31842 89
imp 30275 31843
imp 31844 89
imp 31838 31845
imp 622 31846
all 31847
all 31848
imp 31849 89
imp 31831 31850
imp 31851 89
imp 31852 89
all 31853
imp 31854 89
imp 27078 31855
imp 31824 31856
imp 3801 31857
all 31858
= 800 631
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
imp 628 31864
imp 31865 89
imp 31866 645
imp 622 31867
all 31868
all 31869
imp 31870 89
imp 618 31871
imp 31872 89
imp 31873 89
all 31874
imp 31875 89
imp 394 31876
imp 611 31877
imp 604 31878
all 31879
all 31880
spec 661 5 3458
spec 31881 127 31882
spec 31859 17 31883
spec 31821 1 31884
mp 474 31885 3458
= 8 629
imp 31887 89
all 31888
imp 31889 89
imp 31890 285
imp 359 31891
spec 31892 1 3458
mp 359 31893 3458
= 143 281
imp 31895 89
all 31896
imp 31897 89
imp 9077 123
imp 20088 31899
spec 139 127 6554
spec 31900 479 31901
mp 478 31902 3458
mp 31898 31903 3458
mp 27078 31894 31904
intro 31905
intro 31906
gen 31907
mp 486 31886 31908
= 9953 142
imp 31910 89
all 31911
imp 31912 89
imp 21780 123
imp 30446 31914
spec 139 281 6554
spec 31915 127 31916
* 671 629
s 31918
= 7 31919
imp 31920 89
all 31921
imp 31922 89
* 1 31919
+ 31924 5
= 800 31925
imp 31926 89
all 31927
imp 31928 89
imp 31929 89
imp 31923 31930
imp 31931 89
= 8 800
imp 31933 89
all 31934
imp 31935 89
imp 31932 31936
imp 842 6518
all 31938
= 8 2363
imp 31940 89
all 31941
imp 31942 89
imp 31007 31943
all 31944
all 31945
spec 666 281 3458
spec 31946 479 31947
spec 31939 17 31948
spec 31937 1 31949
mp 30194 31950 3458
mp 31890 31917 31951
mp 31913 31952 3458
mp 478 31909 31953
imp 30307 31808
imp 2062 31955
all 31956
all 31957
imp 31958 89
all 31959
imp 31960 89
spec 31959 1 3458
imp 24698 89
= 775 629
imp 31964 89
all 31965
imp 31966 89
= 281 31119
imp 31968 89
all 31969
imp 31970 89
imp 31971 89
imp 31118 31972
imp 31973 89
= 142 31119
imp 31975 89
all 31976
imp 31977 89
imp 31978 89
imp 31118 31979
imp 31980 89
imp 31974 31981
imp 31967 31982
= 479 30277
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
imp 30275 31988
imp 31989 89
imp 31838 31990
imp 2522 31991
all 31992
spec 31993 5 3458
spec 31983 1 31994
mp 793 31995 3458
* 413 2363
s 31997
= 7 31998
imp 31999 89
all 32000
imp 32001 89
* 1 31998
+ 32003 5
= 2523 32004
imp 32005 89
all 32006
imp 32007 89
imp 32008 89
imp 32002 32009
imp 32010 89
imp 32011 31974
imp 31967 32012
imp 30331 31838
imp 2522 32014
all 32015
spec 32016 5 3458
spec 32013 1 32017
mp 793 32018 3458
mp 30284 32019 3458
mp 31529 31996 32020
intro 32021
spec 30448 479 30449
spec 8222 479 8223
mp 903 32024 3458
mp 20093 32023 32025
mp 31963 32026 3458
mp 793 32022 32027
mp 31434 3458 32028
intro 32029
* 6 800
s 32031
= 184 32032
imp 32033 89
all 32034
imp 32035 89
* 1 32032
+ 32037 17
= 142 32038
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
imp 32036 32043
imp 32044 89
subst 1189 5 479 3458 4577
* 899 833
s 32047
= 7 32048
imp 32049 89
all 32050
imp 32051 89
* 1 32048
+ 32053 5
= 2363 32054
imp 32055 89
all 32056
imp 32057 89
imp 32058 89
imp 32052 32059
imp 32060 89
* 2058 800
s 32062
= 7 32063
imp 32064 89
all 32065
imp 32066 89
* 1 32063
+ 32068 5
= 142 32069
imp 32070 89
all 32071
imp 32072 89
imp 32073 89
imp 32067 32074
imp 32075 89
= 672 32048
imp 32077 89
all 32078
imp 32079 89
+ 32053 142
= 2363 32081
imp 32082 89
all 32083
imp 32084 89
imp 32085 89
imp 32080 32086
imp 32087 89
* 2058 2363
s 32089
= 3377 32090
imp 32091 89
all 32092
imp 32093 89
* 1 32090
+ 32095 479
= 2523 32096
imp 32097 89
all 32098
imp 32099 89
imp 32100 89
imp 32094 32101
imp 32102 89
= 7 32090
imp 32104 89
all 32105
imp 32106 89
+ 32095 5
= 2523 32108
imp 32109 89
all 32110
imp 32111 89
imp 32112 89
imp 32107 32113
imp 32114 89
imp 32115 3553
imp 32103 32116
* 2626 2523
s 32118
= 184 32119
imp 32120 89
all 32121
imp 32122 89
* 1 32119
+ 32124 17
= 4036 32125
imp 32126 89
all 32127
imp 32128 89
imp 32129 89
imp 32123 32130
imp 32131 89
= 7 32119
imp 32133 89
all 32134
imp 32135 89
+ 32124 5
= 4036 32137
imp 32138 89
all 32139
imp 32140 89
imp 32141 89
imp 32136 32142
imp 32143 89
imp 32144 119
imp 32132 32145
all 32146
* 413 4036
s 32148
= 184 32149
imp 32150 89
all 32151
imp 32152 89
* 1 32149
+ 32154 17
= 4145 32155
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
imp 32153 32160
imp 32161 89
= 7 32149
imp 32163 89
all 32164
imp 32165 89
+ 32154 5
= 4145 32167
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
imp 32166 32172
imp 32173 89
imp 32174 119
imp 32162 32175
all 32176
all 32177
= 4272 573
imp 32179 89
all 32180
imp 32181 89
imp 32182 89
imp 571 32183
imp 32184 89
= 4272 727
imp 32186 89
all 32187
imp 32188 89
imp 32189 89
imp 726 32190
imp 32191 89
imp 32192 119
imp 32185 32193
all 32194
all 32195
all 32196
spec 740 833 3458
spec 32197 800 32198
spec 32178 479 32199
spec 32147 127 32200
spec 32117 1 32201
mp 32088 32202 3458
mp 32061 32203 3458
subst 32076 127 1 32204 3458
intro 32205
* 6 2363
s 32207
= 184 32208
imp 32209 89
all 32210
imp 32211 89
* 1 32208
+ 32213 17
= 2523 32214
imp 32215 89
all 32216
imp 32217 89
imp 32218 89
imp 32212 32219
imp 32220 89
subst 4991 479 5 32046 5544
subst 32221 5 479 32222 3458
mp 32061 32206 32223
subst 32045 479 5 32046 32224
mp 31434 3458 32225
intro 32226
mp 31963 32030 32227
intro 32228
dne 32229
intro 32230
intro 32231
gen 32232
gen 32233
mp 31751 31962 32234
intro 32235
intro 32236
mp 31771 3458 3458
intro 32238
intro 32239
mp 31773 3458 32240
intro 32241
dne 32242
mp 31771 32237 32243
intro 32244
mp 31767 3458 3458
intro 32246
intro 32247
mp 31773 3458 32248
intro 32249
dne 32250
mp 31767 32245 32251
intro 32252
mp 31774 32253 3458
mp 31961 3458 32254
intro 32255
gen 32256
mp 31776 31954 32257
intro 32258
dne 32259
mp 31754 3458 32260
intro 32261
gen 32262
mp 31730 31747 32263
intro 32264
dne 32265
mp 31728 3458 32266
intro 32267
gen 32268
mp 31651 31717 32269
intro 32270
dne 32271
intro 32272
spec 6553 17 6555
mp 117 32274 6557
mp 534 32275 3458
mp 394 32273 32276
intro 32277
intro 32278
gen 32279
mp 31670 31716 32280
mp 31654 31657 32281
intro 32282
intro 32283
intro 32284
gen 32285
gen 32286
gen 32287
gen 32288
mp 774 31645 32289
intro 32290
+ 581 5
= 32292 479
imp 32293 89
all 32294
imp 32295 89
imp 32296 89
imp 726 32297
imp 32298 89
+ 581 17
= 32300 479
imp 32301 89
all 32302
imp 32303 89
imp 32304 89
imp 571 32305
imp 32306 89
= 775 14627
imp 32308 89
all 32309
imp 32310 89
* 14627 1
+ 32312 127
= 32313 281
imp 32314 89
all 32315
imp 32316 89
imp 32317 89
imp 32311 32318
imp 32319 89
= 7 14627
imp 32321 89
all 32322
imp 32323 89
+ 32312 5
= 32325 281
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
imp 32324 32330
imp 32331 89
imp 32332 1421
imp 32320 32333
* 31781 1
+ 32335 17
= 32336 629
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
imp 31785 32341
imp 32342 89
= 7 31781
imp 32344 89
all 32345
imp 32346 89
+ 32335 5
= 32348 629
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
imp 32347 32353
imp 32354 89
imp 32355 119
imp 32343 32356
all 32357
= 697 800
imp 32359 89
all 32360
imp 32361 89
imp 32362 89
imp 696 32363
imp 32364 89
= 419 800
imp 32366 89
all 32367
imp 32368 89
imp 32369 89
imp 417 32370
imp 32371 89
imp 32372 119
imp 32365 32373
all 32374
all 32375
spec 716 142 3458
spec 32376 266 32377
spec 32358 5 32378
spec 32334 1 32379
+ 31759 5
= 281 32381
imp 32382 89
all 32383
imp 32384 89
imp 32385 89
imp 32324 32386
imp 32387 89
imp 32388 32332
* 624 1
+ 32390 5
= 32391 629
imp 32392 89
all 32393
imp 32394 89
imp 32395 89
imp 628 32396
imp 32397 89
imp 638 32398
all 32399
= 800 273
imp 32401 89
all 32402
imp 32403 89
imp 32404 89
imp 271 32405
imp 32406 89
= 433 800
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
imp 271 32412
imp 32413 89
imp 32407 32414
all 32415
all 32416
spec 721 142 3458
spec 32417 127 32418
spec 32400 17 32419
spec 32389 5 32420
mp 580 32421 3458
mp 32307 32380 32422
spec 32389 1 32420
mp 734 32424 3458
mp 32299 32423 32425
intro 32426
intro 32427
gen 32428
gen 32429
gen 32430
gen 32431
gen 32432
mp 741 32291 32433
intro 32434
mp 271 3458 3458
intro 32436
intro 32437
mp 279 3458 32438
intro 32439
dne 32440
mp 271 3458 32441
mp 277 3458 3458
intro 32443
intro 32444
mp 279 3458 32445
intro 32446
dne 32447
spec 32302 1 3458
* 539 5
+ 32450 17
= 32451 1
subst 6860 142 273 3458 7167
= 32451 42
= 581 572
spec 66 267 3458
spec 32455 1 32456
refl 433
law 32458
subst 32454 432 272 32457 32459
subst 32452 273 142 32453 32460
mp 434 32449 32461
intro 32462
mp 32304 3458 32463
intro 32464
gen 32465
mp 276 32448 32466
intro 32467
dne 32468
mp 437 32442 32469
intro 32470
intro 32471
gen 32472
gen 32473
gen 32474
gen 32475
mp 722 32435 32476
intro 32477
imp 683 89
all 32479
+ 678 17
= 679 32481
= 10076 3698
imp 32483 3862
spec 27196 17 27197
spec 32484 678 32485
+ 21523 142
= 32487 1
* 673 1
+ 32489 127
+ 21523 127
= 32490 32491
= 775 673
imp 32493 89
all 32494
imp 32495 89
= 672 899
imp 32497 89
all 32498
imp 32499 89
+ 1982 127
= 32501 281
+ 32489 142
= 32503 281
imp 32504 219
imp 32502 32505
imp 32500 32506
= 3377 2058
imp 32508 89
all 32509
imp 32510 89
+ 2541 142
= 32512 629
* 899 1
+ 32514 479
= 32515 629
imp 32516 219
imp 32513 32517
imp 32511 32518
all 32519
= 3954 2626
imp 32521 89
all 32522
imp 32523 89
+ 3378 479
= 32525 800
* 2058 1
+ 32527 17
= 32528 800
imp 32529 219
imp 32526 32530
imp 32524 32531
all 32532
all 32533
= 672 4054
imp 32535 89
all 32536
imp 32537 89
+ 3822 127
= 32539 833
* 2626 1
+ 32541 17
= 32542 833
imp 32543 219
imp 32540 32544
imp 32538 32545
all 32546
all 32547
all 32548
all 27127
spec 691 479 3458
spec 32550 142 32551
spec 32549 17 32552
spec 32534 127 32553
spec 32520 1 32554
spec 32507 5 32555
mp 32496 32556 3458
mp 683 32557 3458
mp 680 32558 3458
mp 123 11782 32559
= 3377 899
imp 32561 89
all 32562
imp 32563 89
= 32487 281
= 32490 281
imp 32566 394
imp 32565 32567
imp 32564 32568
= 3954 2058
imp 32570 89
all 32571
imp 32572 89
+ 2541 479
= 32574 629
+ 32514 142
= 32576 629
imp 32577 219
imp 32575 32578
imp 32573 32579
all 32580
= 4053 2626
imp 32582 89
all 32583
imp 32584 89
+ 3378 281
= 32586 800
imp 32587 32530
imp 32585 32588
all 32589
all 32590
spec 32549 127 32552
spec 32591 17 32592
spec 32581 5 32593
spec 32569 1 32594
mp 677 32595 3458
mp 680 32596 3458
mp 683 32597 3458
mp 219 32560 32598
subst 1189 5 1 32599 4577
subst 1056 1 5 32600 4427
refl 32481
law 32602
subst 32492 5 1 32601 32603
= 1 32501
refl 682
law 32606
subst 32605 682 479 3458 32607
subst 5142 682 32481 32604 32608
subst 32488 479 32481 32609 3458
mp 32482 32486 32610
mp 3552 3458 32611
intro 32612
gen 32613
mp 32480 3458 32614
intro 32615
dne 32616
mp 37 3458 32617
intro 32618
gen 32619
mp 700 3458 32620
intro 32621
dne 32622
intro 32623
mp 708 3458 3458
intro 32625
intro 32626
mp 710 3458 32627
intro 32628
dne 32629
mp 708 32624 32630
intro 32631
mp 417 3458 3458
intro 32633
intro 32634
mp 710 3458 32635
intro 32636
dne 32637
mp 417 32632 32638
intro 32639
mp 711 32640 3458
intro 32641
mp 701 3458 3458
intro 32643
intro 32644
mp 703 3458 32645
intro 32646
dne 32647
mp 701 32642 32648
intro 32649
intro 28027
intro 32651
mp 703 3458 32652
intro 32653
dne 32654
mp 696 32650 32655
intro 32656
mp 704 32657 3458
intro 32658
intro 32659
gen 32660
gen 32661
gen 32662
gen 32663
mp 717 32478 32664
intro 32665
s 32487
+ 32667 1
= 32668 32487
imp 32669 89
all 32670
imp 32671 89
spec 196 679 3458
+ 32501 1
= 32674 32487
imp 32675 89
all 32676
imp 32677 89
= 32668 32501
imp 32679 89
all 32680
imp 32681 89
+ 21963 479
s 32683
+ 32684 1
+ 28278 142
= 32685 32686
imp 32687 89
all 32688
imp 32689 89
+ 32686 1
= 32691 5
imp 32692 89
all 32693
imp 32694 89
= 32685 5
imp 32696 89
all 32697
imp 32698 89
imp 32695 32699
imp 32690 32700
* 2058 142
+ 32702 281
s 32703
+ 32704 1
= 32705 17
imp 32706 89
all 32707
imp 32708 89
= 32705 5
imp 32710 89
all 32711
imp 32712 89
imp 123 32713
imp 32709 32714
all 32715
s 679
spec 140 32717 3458
spec 32716 682 32718
spec 32701 679 32719
+ 21523 673
+ 32721 1
= 32722 32501
imp 32723 89
all 32724
imp 32725 89
= 32668 32721
imp 32727 89
all 32728
imp 32729 89
+ 21963 899
= 32685 32731
imp 32732 89
all 32733
imp 32734 89
+ 32731 1
= 32736 5
imp 32737 89
all 32738
imp 32739 89
imp 32740 32699
imp 32735 32741
+ 678 671
spec 32716 32743 32718
spec 32742 682 32744
+ 21523 671
+ 32746 1
= 32747 32721
imp 32748 89
all 32749
imp 32750 89
= 32668 32746
imp 32752 89
all 32753
imp 32754 89
+ 21963 673
= 32685 32756
imp 32757 89
all 32758
imp 32759 89
+ 32756 1
= 32761 5
imp 32762 89
all 32763
imp 32764 89
imp 32765 32699
imp 32760 32766
+ 678 413
spec 32716 32768 32718
spec 32767 32743 32769
= 32717 32768
= 32667 1
imp 32772 32699
spec 125 32717 3458
spec 32773 32768 32774
= 1 32746
addS 678 127
law 32777
refl 32768
law 32779
subst 32776 32768 32717 32778 32780
mp 32771 32775 32781
mp 32755 32770 32782
= 28266 21523
imp 32784 89
all 32785
imp 32786 89
+ 21963 1
= 32788 21963
imp 32789 89
all 32790
imp 32791 89
+ 21963 5
= 32761 32793
imp 32794 89
all 32795
imp 32796 89
imp 3654 32797
imp 32792 32798
+ 32702 1
= 32800 32702
imp 32801 89
all 32802
imp 32803 89
+ 32702 17
+ 32805 1
+ 32702 5
= 32806 32807
imp 32808 89
all 32809
imp 32810 89
imp 123 32811
imp 32804 32812
all 32813
+ 30656 1
= 32815 127
imp 32816 89
all 32817
imp 32818 89
+ 30656 17
+ 32820 1
= 32821 150
imp 32822 89
all 32823
imp 32824 89
imp 123 32825
imp 32819 32826
all 32827
all 32828
spec 159 678 3458
spec 32829 678 32830
spec 32814 413 32831
spec 32799 671 32832
spec 107 678 3458
mp 32787 32833 32834
mp 677 32835 3458
mp 32751 32783 32836
mp 32730 32745 32837
+ 1982 1
= 32839 32501
imp 32840 89
all 32841
imp 32842 89
= 32722 1982
imp 32844 89
all 32845
imp 32846 89
= 32736 28278
imp 32848 89
all 32849
imp 32850 89
= 28279 5
imp 32852 89
all 32853
imp 32854 89
imp 32855 32740
imp 32851 32856
+ 32702 2058
+ 32858 1
= 32859 17
imp 32860 89
all 32861
imp 32862 89
= 32859 5
imp 32864 89
all 32865
imp 32866 89
imp 123 32867
imp 32863 32868
all 32869
spec 140 32743 3458
spec 32870 681 32871
spec 32857 682 32872
* 673 183
+ 32874 1
= 32875 1982
imp 32876 89
all 32877
imp 32878 89
= 32722 32874
imp 32880 89
all 32881
imp 32882 89
* 899 413
= 32736 32884
imp 32885 89
all 32886
imp 32887 89
+ 32884 1
= 32889 5
imp 32890 89
all 32891
imp 32892 89
imp 32893 32740
imp 32888 32894
* 671 6
spec 32870 32896 32871
spec 32895 681 32897
= 32743 32896
= 32721 1
imp 32900 32740
spec 125 32743 3458
spec 32901 32896 32902
= 1 32874
mulS 671 5
law 32905
refl 32896
law 32907
subst 32904 32896 32743 32906 32908
mp 32899 32903 32909
mp 32883 32898 32910
= 32889 2541
imp 32912 89
all 32913
imp 32914 89
imp 4637 32915
imp 21962 32916
= 4053 2058
imp 32918 89
all 32919
imp 32920 89
= 29342 3378
imp 32922 89
all 32923
imp 32924 89
imp 123 32925
imp 32921 32926
all 32927
= 5042 127
imp 32929 89
all 32930
imp 32931 89
* 2626 17
+ 32933 1
= 32934 163
imp 32935 89
all 32936
imp 32937 89
imp 123 32938
imp 32932 32939
all 32940
all 32941
spec 172 671 3458
spec 32942 671 32943
spec 32928 6 32944
spec 32917 1 32945
mp 21958 32946 22001
mp 201 32947 3458
mp 32879 32911 32948
mp 32847 32873 32949
= 682 682
spec 32841 17 3458
mp 32951 32952 32607
intro 32953
mp 32843 32950 32954
mp 32726 32838 32955
mp 32682 32720 32956
= 682 679
= 32501 1
imp 32959 32695
spec 125 682 3458
spec 32960 679 32961
= 1 32487
refl 679
law 32964
subst 32963 679 479 3458 32965
subst 32959 479 679 32966 3458
mp 32958 32962 32967
mp 32678 32957 32968
mp 32672 32673 32969
intro 32970
mp 201 32971 24184
intro 32972
dne 32973
intro 32974
intro 32975
intro 32976
gen 32977
gen 32978
gen 32979
gen 32980
gen 32981
gen 32982
mp 692 32666 32983
intro 32984
mp 219 28787 23137
subst 1056 1 5 3458 4427
mp 119 9349 32987
mp 123 3458 32988
intro 32989
mp 1108 32986 32990
intro 32991
gen 32992
gen 32993
mp 670 32985 32994
intro 32995
+ 5 272
= 32997 142
spec 20086 272 3458
* 5 539
+ 17 33000
= 33001 1
spec 13987 272 13988
subst 33002 273 142 32453 33003
mp 32998 32999 33004
intro 33005
mp 20088 3458 33006
intro 33007
gen 33008
mp 276 32448 33009
intro 33010
dne 33011
intro 33012
gen 33013
gen 33014
gen 33015
gen 33016
mp 667 32996 33017
intro 33018
s 27151
* 33020 1
* 14627 17
s 33022
= 33021 33023
imp 33024 89
all 33025
imp 33026 89
imp 1235 33027
all 33028
imp 33029 89
all 33030
imp 219 483
imp 359 33032
all 33033
* 6 281
s 33035
* 33036 1
* 30181 17
s 33038
= 33037 33039
imp 33040 89
all 33041
imp 33042 89
imp 534 33043
all 33044
imp 33045 89
all 33046
imp 33047 89
imp 33034 33048
imp 474 33049
spec 553 17 3458
spec 33050 5 33051
mp 604 33052 3458
mp 611 33053 3458
+ 31759 127
= 5 33055
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
imp 32311 33060
imp 33061 89
imp 809 31434
imp 793 33063
all 33064
all 33065
imp 33066 89
imp 33062 33067
imp 33068 89
imp 33069 89
all 33070
imp 33071 89
s 32450
* 538 479
+ 33074 17
* 33073 33075
+ 479 33076
= 33077 573
imp 33078 89
all 33079
imp 33080 89
imp 33081 89
imp 571 33082
imp 33083 89
* 31781 127
s 33085
* 31780 629
+ 33087 142
* 33086 33088
+ 629 33089
= 33090 631
imp 33091 89
all 33092
imp 33093 89
imp 33094 89
imp 628 33095
imp 33096 89
imp 638 33097
imp 622 33098
all 33099
all 33100
imp 33101 89
imp 33084 33102
imp 33103 89
s 432
* 266 142
+ 33106 5
* 33105 33107
+ 142 33108
spec 33070 33109 3458
= 25 538
imp 33111 89
all 33112
imp 33113 89
spec 28363 266 28364
= 143 538
imp 33116 89
all 33117
imp 33118 89
imp 9077 136
imp 27070 33120
spec 26179 127 26180
spec 33121 266 33122
mp 20006 33123 3458
+ 3672 1
= 33125 538
imp 33126 89
all 33127
imp 33128 89
= 143 3672
imp 33130 89
all 33131
imp 33132 89
= 9073 3754
imp 33134 89
all 33135
imp 33136 89
+ 3754 1
= 33138 5
imp 33139 89
all 33140
imp 33141 89
imp 33142 9077
imp 33137 33143
spec 10014 3661 10015
spec 33144 266 33145
= 127 3661
spec 27499 3661 27500
= 1 3672
refl 3661
law 33150
subst 33149 3661 127 4451 33151
mp 33147 33148 33152
mp 33133 33146 33153
= 33138 678
imp 33155 89
all 33156
imp 33157 89
imp 9077 33158
imp 24543 33159
= 246 673
imp 33161 89
all 33162
imp 33163 89
+ 3685 1
= 33165 1982
imp 33166 89
all 33167
imp 33168 89
imp 123 33169
imp 33164 33170
all 33171
= 33165 163
imp 33173 89
all 33174
imp 33175 89
imp 123 33176
imp 604 33177
all 33178
all 33179
spec 172 51 3458
spec 33180 183 33181
spec 33172 127 33182
spec 33160 127 33183
spec 350 17 3458
mp 24539 33184 33185
mp 9928 33186 9972
mp 33129 33154 33187
mp 33119 33124 33188
mp 33114 33115 33189
mp 571 3458 33190
* 1 33107
+ 33192 142
* 33193 267
+ 33194 5
= 33109 33195
spec 33079 33193 3458
s 581
* 33198 33075
+ 479 33199
* 1 33075
+ 33201 479
* 33202 539
+ 33203 17
= 33200 33204
s 32312
* 14626 281
+ 33207 5
* 33206 33208
+ 281 33209
* 1 33208
+ 33211 281
* 33212 14627
+ 33213 5
= 33210 33214
all 33215
s 32335
* 31780 17
+ 33218 5
* 33217 33219
+ 17 33220
* 1 33219
+ 33222 17
* 33223 31781
+ 33224 5
= 33221 33225
all 33226
all 33227
spec 566 266 3458
spec 33228 142 33229
spec 33216 5 33230
spec 33205 1 33231
mp 33196 33197 33232
intro 33233
mp 33081 33191 33234
intro 33235
mp 33084 3458 33236
= 32390 33089
imp 33238 89
all 33239
imp 33240 89
* 30982 1
= 33242 5
imp 33243 89
all 33244
imp 33245 89
+ 800 5
= 33247 31019
imp 33248 89
all 33249
imp 33250 89
imp 33251 89
imp 31018 33252
imp 33253 89
imp 33246 33254
imp 31026 33255
+ 33207 127
* 33023 33257
= 184 31028
imp 33259 89
all 33260
imp 33261 89
+ 31033 17
= 833 33263
imp 33264 89
all 33265
imp 33266 89
imp 33267 89
imp 33262 33268
imp 33269 89
* 31028 1
= 33271 5
imp 33272 89
all 33273
imp 33274 89
+ 833 5
= 33276 33263
imp 33277 89
all 33278
imp 33279 89
imp 33280 89
imp 33262 33281
imp 33282 89
imp 33275 33283
imp 33270 33284
all 33285
= 184 31537
imp 33287 89
all 33288
imp 33289 89
+ 31542 17
= 2363 33291
imp 33292 89
all 33293
imp 33294 89
imp 33295 89
imp 33290 33296
imp 33297 89
* 31537 1
= 33299 5
imp 33300 89
all 33301
imp 33302 89
+ 2363 5
= 33304 33291
imp 33305 89
all 33306
imp 33307 89
imp 33308 89
imp 33290 33309
imp 33310 89
imp 33303 33311
imp 33298 33312
all 33313
all 33314
= 2523 573
imp 33316 89
all 33317
imp 33318 89
imp 33319 89
imp 571 33320
imp 33321 89
+ 2523 5
= 33323 573
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
imp 571 33328
imp 33329 89
imp 585 33330
imp 33322 33331
all 33332
all 33333
all 33334
spec 599 281 3458
spec 33335 479 33336
spec 33315 5 33337
spec 33286 1 33338
spec 33256 33258 33339
mp 638 33340 3458
= 32390 33086
imp 33342 89
all 33343
imp 33344 89
* 899 629
s 33346
* 33347 142
s 33348
= 33242 33349
imp 33350 89
all 33351
imp 33352 89
* 33349 5
= 33242 33354
imp 33355 89
all 33356
imp 33357 89
imp 33353 33358
= 33271 17
imp 33360 89
all 33361
imp 33362 89
= 33271 69
imp 33364 89
all 33365
imp 33366 89
imp 33363 33367
all 33368
spec 379 33020 3458
spec 33369 33023 33370
spec 33359 33257 33371
* 6 629
s 33373
* 33374 1
= 33375 33349
imp 33376 89
all 33377
imp 33378 89
imp 16452 33379
spec 33380 5 3458
mp 622 33381 3458
mp 33345 33372 33382
mp 33241 33341 33383
intro 33384
intro 33385
gen 33386
gen 33387
mp 33101 33237 33388
intro 33389
mp 33104 33110 33390
intro 33391
mp 33072 3458 33392
intro 33393
gen 33394
mp 33031 33054 33395
intro 33396
dne 33397
intro 33398
intro 33399
intro 33400
gen 33401
gen 33402
gen 33403
gen 33404
mp 662 33019 33405
intro 33406
mp 571 3458 3458
intro 33408
intro 33409
mp 579 3458 33410
intro 33411
dne 33412
mp 571 3458 33413
mp 577 3458 3458
intro 33415
intro 33416
mp 579 3458 33417
intro 33418
dne 33419
= 9943 33055
imp 33421 89
all 33422
imp 33423 89
= 32312 17
imp 33425 89
all 33426
+ 31786 142
= 8962 33428
imp 33429 89
all 33430
imp 33431 89
* 8 14627
+ 33433 127
= 9943 33434
spec 33430 8 3458
* 18 31781
+ 33437 142
= 3698 33438
* 5 14627
+ 33440 127
subst 12367 281 33441 3458 12501
* 17 31781
+ 33443 142
+ 33444 1
= 33445 33438
* 31781 5
= 1 33447
refl 32312
law 33449
subst 33448 32312 17 3458 33450
subst 1263 17 32312 33451 3562
+ 33444 33447
= 33453 1
* 1 6031
* 5 6031
+ 26566 127
+ 33456 33457
+ 5 33458
+ 4989 33459
+ 33455 33460
+ 1 33461
= 1 33438
= 33438 1
+ 33456 26566
+ 5 33465
+ 4989 33466
+ 33455 33467
+ 1 33468
+ 33469 127
* 5 7789
* 17 7789
+ 33472 20809
+ 17 33473
+ 20928 33474
+ 33471 33475
+ 5 33476
+ 33477 142
= 33478 1
+ 33468 127
+ 1 33480
+ 33476 142
+ 5 33482
= 33483 8
= 33482 1
+ 33467 127
+ 33455 33486
+ 33475 142
+ 33471 33488
+ 33471 1
= 33489 33490
= 33488 1
+ 33466 127
+ 4989 33493
+ 33474 142
+ 20928 33495
= 33496 26528
= 33495 1
+ 33465 127
+ 5 33499
+ 33473 142
+ 17 33501
= 33502 25
+ 33473 1
+ 33472 26571
= 33504 33505
* 127 6368
+ 33507 5
+ 33508 1
+ 33507 8
= 33509 33510
all 33511
spec 23 33456 3458
spec 33512 26566 33513
spec 33506 127 33514
refl 33500
law 33516
subst 33503 33499 33458 33515 33517
+ 33474 1
+ 17 33504
= 33519 33520
spec 24077 33465 24078
spec 33521 127 33522
subst 33498 33500 33459 33518 33523
refl 33494
law 33525
subst 33497 33493 33459 33524 33526
+ 33475 1
+ 20928 33519
= 33528 33529
+ 20930 5
+ 33531 1
+ 20930 8
= 33532 33533
all 33534
spec 23 4989 3458
spec 33535 33466 33536
spec 33530 127 33537
subst 33492 33494 33460 33527 33538
refl 33487
law 33540
subst 33491 33486 33460 33539 33541
+ 33476 1
+ 33471 33528
= 33543 33544
* 17 6368
+ 33546 5
+ 33547 1
+ 33546 8
= 33548 33549
all 33550
spec 23 33455 3458
spec 33551 33467 33552
spec 33545 127 33553
subst 33485 33487 33461 33542 33554
refl 33481
law 33556
subst 33484 33480 33461 33555 33557
+ 33477 1
+ 5 33543
= 33559 33560
spec 22 33468 15532
spec 33561 127 33562
subst 33479 33481 33462 33558 33563
= 33438 10076
= 33437 1
+ 6031 479
+ 51 33567
* 13 33568
+ 7789 281
+ 51 33570
* 14163 33571
= 33572 1
+ 33455 4989
+ 1 33574
+ 33575 33466
+ 33471 20928
+ 5 33577
+ 33578 33474
= 33579 1
+ 33574 33466
+ 1 33581
+ 33577 33474
+ 5 33583
= 33584 8
+ 33577 1
+ 33471 26528
= 33586 33587
spec 33551 4989 33552
spec 33588 33466 33589
refl 33582
law 33591
subst 33585 33581 33468 33590 33592
+ 33578 1
+ 5 33586
= 33594 33595
spec 22 33574 15532
spec 33596 33466 33597
subst 33580 33582 33469 33593 33598
* 1 33568
* 5 33568
+ 33600 33601
* 5 33571
* 17 33571
+ 33603 33604
= 33605 1
+ 33575 33601
+ 33578 33604
= 33608 33594
= 33604 1
* 5 33567
+ 10956 33611
* 17 33570
+ 19386 33613
= 33614 1
+ 5 33611
+ 17 33613
= 33617 25
+ 7789 1
* 17 33619
+ 33472 70
= 33620 33621
spec 23328 6031 23329
spec 33622 479 33623
refl 33616
law 33625
subst 33618 33611 33465 33624 33626
+ 1 33613
= 33614 33628
refl 33612
law 33630
subst 33629 10956 5 10957 33631
subst 33615 33616 33466 33627 33632
spec 23324 33567 23330
subst 33610 33612 33466 33633 33634
refl 33607
law 33636
subst 33609 33601 33466 33635 33637
+ 1 33604
= 33605 33639
= 33603 1
* 1 33567
+ 52 33642
* 5 33570
+ 10956 33644
= 33645 1
+ 1 33642
+ 5 33644
= 33648 8
* 5 33619
+ 33471 59
= 33650 33651
spec 73 6031 16196
spec 33652 479 33653
refl 33647
law 33655
subst 33649 33642 33574 33654 33656
+ 1 33644
= 33645 33658
refl 33643
law 33660
subst 33659 52 1 11009 33661
subst 33646 33647 33575 33657 33662
spec 16195 33567 16197
subst 33641 33643 33575 33663 33664
refl 33602
law 33666
subst 33640 33600 33575 33665 33667
subst 33606 33607 33576 33638 33668
* 14163 1
+ 59 70
= 33670 33671
spec 80 1 3458
spec 79 5 33673
spec 33672 33568 33674
subst 33573 33602 33576 33669 33675
subst 33573 33576 33469 33599 33676
* 13 14627
* 14163 31781
= 33679 33670
= 31781 1
+ 33567 51
+ 33570 51
= 33683 1
+ 51 479
+ 6031 33685
+ 7789 246
+ 51 33619
= 33687 33688
+ 6368 8
+ 6368 1
+ 5 33691
= 33690 33692
all 33693
spec 34 6031 3458
spec 33694 51 33695
spec 33689 479 33696
+ 6031 9810
+ 281 51
+ 7789 33699
= 33700 33619
spec 25771 51 25772
refl 33698
law 33703
subst 33701 9810 33685 33702 33704
+ 33570 1
+ 7789 9872
= 33706 33707
+ 6368 5
+ 33709 1
= 33710 33690
all 33711
spec 23 6031 3458
spec 33712 479 33713
spec 33708 51 33714
subst 33684 33698 33686 33705 33715
subst 33684 33686 33568 33697 33716
s 33567
= 1 33683
+ 33567 0
s 33720
+ 33570 0
s 33722
= 33723 208
add0 33567
law 33725
refl 33721
law 33727
subst 33724 33720 33567 33726 33728
addS 33567 0
law 33730
subst 33684 33721 33718 33729 33731
refl 33682
law 33733
subst 33719 33682 33718 33732 33734
= 31781 208
= 31780 1
* 9796 479
* 33685 281
= 33739 1
+ 479 6031
spec 25771 6031 25772
+ 3754 6031
* 51 281
+ 33744 7789
+ 1 7789
= 33745 33746
spec 56 479 3458
refl 33743
law 33749
subst 33747 3754 479 33748 33750
* 33685 1
+ 55 1462
= 33752 33753
spec 4468 142 4469
spec 33754 479 33755
subst 33740 33743 33741 33751 33756
subst 33740 33741 33567 33742 33757
= 31780 7865
= 673 1
= 1 9810
= 9810 1
= 9309 208
add0 142
law 33764
refl 29287
law 33766
subst 33763 26398 142 33765 33767
addS 142 0
law 33769
subst 33762 29287 671 33768 33770
refl 9808
law 33772
subst 33761 9808 671 33771 33773
subst 33760 9808 9796 9816 33774
refl 14626
law 33776
subst 33759 671 9796 33775 33777
subst 33737 33738 33567 33758 33778
refl 14627
law 33780
subst 33736 14626 33567 33779 33781
subst 33681 33718 33682 33735 33782
subst 33681 33682 33568 33717 33783
refl 33678
law 33785
subst 33680 14627 33568 33784 33786
= 33437 31786
refl 33433
law 33789
subst 33788 8 13 16282 33790
subst 33566 33678 33569 33787 33791
subst 33566 33569 33469 33677 33792
refl 33434
law 33794
subst 33565 33433 33469 33793 33795
subst 33464 33470 33462 33564 33796
subst 33463 33434 33462 33797 33795
+ 33459 33575
+ 20809 142
+ 33472 33800
+ 17 33801
+ 33802 33578
= 33803 1
+ 4989 33458
+ 33455 33805
+ 1 33806
+ 5 33807
+ 20928 33801
+ 33471 33809
+ 5 33810
+ 17 33811
= 33812 1
+ 5 33806
+ 1 33814
+ 17 33810
+ 5 33816
= 33817 8
= 33816 1
+ 5 33805
+ 33455 33820
+ 17 33809
+ 33471 33822
= 33823 33490
+ 17 26528
+ 20928 25
= 33825 33826
spec 16162 4989 16163
spec 33827 33458 33828
refl 33821
law 33830
subst 33824 33820 33460 33829 33831
+ 17 33490
+ 33471 25
= 33833 33834
spec 16162 33455 16163
spec 33835 33805 33836
subst 33819 33821 33461 33832 33837
refl 33815
law 33839
subst 33818 33814 33461 33838 33840
spec 32 33806 16164
subst 33813 33815 33462 33841 33842
+ 33458 33575
+ 5 33844
+ 33801 33578
+ 17 33846
= 33847 25
= 33846 1
+ 4989 33457
+ 33455 33850
+ 1 33851
+ 33456 33852
+ 20928 33800
+ 33471 33854
+ 5 33855
+ 33472 33856
= 33857 1
+ 33456 33851
+ 1 33859
+ 33472 33855
+ 5 33861
= 33862 8
= 33861 1
+ 33456 33850
+ 33455 33865
+ 33472 33854
+ 33471 33867
= 33868 33490
+ 33472 26528
+ 33472 1
+ 20928 33871
= 33870 33872
+ 33507 1
+ 5 33874
= 33510 33875
all 33876
spec 34 33456 3458
spec 33877 4989 33878
spec 33873 33457 33879
refl 33866
law 33881
subst 33869 33865 33805 33880 33882
+ 33472 33490
+ 33471 33871
= 33884 33885
spec 33877 33455 33878
spec 33886 33850 33887
subst 33864 33866 33806 33883 33888
refl 33860
law 33890
subst 33863 33859 33806 33889 33891
+ 33472 8
+ 5 33871
= 33893 33894
spec 33877 1 33878
spec 33895 33851 33896
subst 33858 33860 33807 33892 33897
+ 33457 33575
+ 33456 33899
+ 33800 33578
+ 33472 33901
= 33902 33871
= 33901 1
+ 33455 26526
+ 1 33905
+ 26566 33906
+ 20928 142
+ 33471 33908
+ 5 33909
+ 20809 33910
= 33911 1
+ 26566 33905
+ 1 33913
+ 20809 33909
+ 5 33915
= 33916 8
= 33915 1
+ 26566 26526
+ 33455 33919
+ 20809 33908
+ 33471 33921
= 33922 33490
+ 20809 26528
+ 20928 26571
= 33924 33925
+ 7172 8
+ 7172 1
+ 5 33928
= 33927 33929
all 33930
spec 34 26566 3458
spec 33931 4989 33932
spec 33926 127 33933
refl 33920
law 33935
subst 33923 33919 33850 33934 33936
+ 20809 33490
+ 33471 26571
= 33938 33939
spec 33931 33455 33932
spec 33940 26526 33941
subst 33918 33920 33851 33937 33942
refl 33914
law 33944
subst 33917 33913 33851 33943 33945
+ 20809 8
+ 5 26571
= 33947 33948
spec 33931 1 33932
spec 33949 33905 33950
subst 33912 33914 33852 33946 33951
+ 127 33575
+ 26566 33953
+ 142 33578
+ 20809 33955
= 33956 26571
= 33955 1
+ 127 33574
+ 1 33959
+ 142 33577
+ 5 33961
= 33962 8
= 33961 1
+ 33455 26534
+ 33471 26536
= 33966 33490
refl 33965
law 33968
subst 33967 26534 26526 26539 33969
+ 142 33490
+ 33471 143
= 33971 33972
spec 10089 33455 10090
spec 33973 4989 33974
subst 33964 33965 33905 33970 33975
refl 33960
law 33977
subst 33963 33959 33905 33976 33978
spec 10089 1 10090
spec 9803 33574 33980
subst 33958 33960 33906 33979 33981
refl 33954
law 33983
subst 33957 33953 33906 33982 33984
+ 33800 1
+ 20809 143
= 33986 33987
+ 7172 5
+ 33989 1
= 33990 33927
all 33991
spec 23 26566 3458
spec 33992 127 33993
spec 33988 33575 33994
subst 33904 33954 33907 33985 33995
subst 33904 33907 33852 33952 33996
refl 33900
law 33998
subst 33903 33899 33852 33997 33999
+ 33801 1
+ 33472 33986
= 34001 34002
spec 33512 33457 33513
spec 34003 33575 34004
subst 33849 33900 33853 34000 34005
subst 33849 33853 33807 33898 34006
refl 33845
law 34008
subst 33848 33844 33807 34007 34009
+ 33802 1
+ 17 34001
= 34011 34012
spec 24077 33458 24078
spec 34013 33575 34014
subst 33804 33845 33808 34010 34015
subst 33804 33808 33462 33843 34016
+ 33459 32312
+ 33802 33447
= 34019 34011
= 33447 1
* 33568 1
* 33571 5
= 34023 1
* 33567 1
+ 55 34025
* 33570 5
+ 247 34027
= 34028 1
+ 1 34025
+ 5 34027
= 34031 8
= 34027 1
+ 13174 1462
* 7789 5
+ 34035 1617
= 34036 1
+ 33455 1462
+ 33471 1617
= 34039 33490
refl 34038
law 34041
subst 34040 1462 4989 13210 34042
= 34036 27633
= 34035 1
* 142 4989
* 479 20928
= 34047 1
* 3492 479
* 26566 1
* 5 1462
= 34050 34051
spec 85 142 5549
spec 34052 479 34053
* 1379 479
* 1459 281
= 34056 7865
refl 34055
law 34058
subst 34057 1379 3492 12005 34059
= 1 34056
spec 12524 1 12525
spec 13140 479 34062
subst 34061 34055 34046 34063 34059
subst 34048 34055 34049 34060 34064
subst 34048 34049 33455 34054 34065
* 479 1617
= 34067 1462
refl 13175
law 34069
subst 34068 1462 4989 13210 34070
spec 12561 1 12562
subst 34045 13175 34046 34071 34072
subst 34045 34046 33455 34066 34073
refl 34034
law 34075
subst 34044 13174 33455 34074 34076
subst 34037 34038 33574 34043 34077
* 33570 1
+ 12559 1619
= 34079 34080
* 33709 1
+ 7838 59
= 34082 34083
all 34084
spec 80 6031 3458
spec 34085 479 34086
spec 34081 1 34087
subst 34033 34034 33574 34078 34088
refl 34030
law 34090
subst 34032 34025 33574 34089 34091
+ 1 34027
= 34028 34093
refl 34026
law 34095
subst 34094 55 1 22244 34096
subst 34029 34030 33575 34092 34097
* 33571 1
+ 55 34079
= 34099 34100
spec 4468 33567 4469
spec 34101 1 34102
subst 34024 34026 33575 34098 34103
= 33447 64
subst 34105 14627 33568 33784 33450
subst 34021 34022 33575 34104 34106
refl 34018
law 34108
subst 34020 32312 33575 34107 34109
+ 1 33447
= 33453 34111
= 33444 1
= 33444 10076
= 33443 1
= 33443 70
refl 33440
law 34117
subst 34116 14627 33568 33784 34118
subst 34115 33601 33466 33635 34119
refl 33441
law 34121
subst 34114 33440 33466 34120 34122
subst 34113 33493 33459 33524 34123
+ 33441 32312
refl 34125
law 34126
subst 34112 33441 33459 34124 34127
subst 33454 34018 33799 34110 34128
subst 33454 33799 33462 34017 34129
subst 33454 33462 33434 33798 34130
subst 33446 32312 17 33452 34131
subst 33439 33441 281 33442 34132
mp 33435 33436 34133
intro 34134
mp 33432 3458 34135
intro 34136
gen 34137
mp 33427 3458 34138
intro 34139
dne 34140
mp 33424 3458 34141
intro 34142
gen 34143
mp 576 33420 34144
intro 34145
dne 34146
mp 590 33414 34147
intro 34148
intro 34149
intro 34150
gen 34151
gen 34152
gen 34153
gen 34154
gen 34155
mp 600 33407 34156
intro 34157
* 776 1406
+ 127 34159
= 34160 1
* 1 3733
* 17 28426
* 1 34163
+ 17 2270
+ 5 34165
+ 34164 34166
+ 19902 34167
+ 34162 34168
+ 64 34169
* 5 1406
+ 34171 127
* 34172 671
+ 34173 17
= 1 34174
= 34174 1
+ 34164 34165
+ 19902 34177
+ 34162 34178
+ 64 34179
+ 34180 5
* 5 2265
* 127 28470
* 5 34183
+ 127 2908
+ 34184 34185
+ 19820 34186
+ 34182 34187
+ 5555 34188
+ 34189 17
= 34190 1
+ 34179 5
+ 64 34192
+ 34188 17
+ 5555 34194
= 34195 5556
= 34194 1
+ 34178 5
+ 34162 34198
+ 34187 17
+ 34182 34200
+ 34182 1
= 34201 34202
= 34200 1
+ 34177 5
+ 19902 34205
+ 34186 17
+ 19820 34207
+ 19820 1
= 34208 34209
= 34207 1
+ 34165 5
+ 34164 34212
+ 34185 17
+ 34184 34214
+ 34184 1
= 34215 34216
= 34214 1
+ 5 2270
+ 17 34219
+ 127 25
+ 17 128
= 34221 34222
spec 9804 5 9805
spec 34223 2270 34224
+ 17 16297
+ 2908 17
+ 127 34227
= 34228 128
+ 2908 1
+ 1 2908
= 34230 34231
spec 15 2270 3458
spec 34232 5 34233
refl 34226
law 34235
subst 34229 16297 34219 34234 34236
+ 34185 1
+ 127 34230
= 34238 34239
spec 9826 2270 9827
spec 34240 5 34241
subst 34218 34226 34220 34237 34242
subst 34218 34220 34166 34225 34243
refl 34213
law 34245
subst 34217 34212 34166 34244 34246
+ 34186 1
+ 34184 34238
= 34248 34249
* 142 28561
* 17 34251
+ 34252 5
+ 34253 1
+ 34252 8
= 34254 34255
all 34256
spec 23 34164 3458
spec 34257 34165 34258
spec 34250 5 34259
subst 34211 34213 34167 34247 34260
refl 34206
law 34262
subst 34210 34205 34167 34261 34263
+ 34187 1
+ 19820 34248
= 34265 34266
* 17 6031
+ 34268 5
+ 34269 1
+ 34268 8
= 34270 34271
all 34272
spec 23 19902 3458
spec 34273 34177 34274
spec 34267 5 34275
subst 34204 34206 34168 34264 34276
refl 34199
law 34278
subst 34203 34198 34168 34277 34279
+ 34188 1
+ 34182 34265
= 34281 34282
* 17 2911
+ 34284 5
+ 34285 1
+ 34284 8
= 34286 34287
all 34288
spec 23 34162 3458
spec 34289 34178 34290
spec 34283 5 34291
subst 34197 34199 34169 34280 34292
refl 34193
law 34294
subst 34196 34192 34169 34293 34295
+ 34189 1
+ 5555 34281
= 34297 34298
spec 16300 34179 16301
spec 34299 5 34300
subst 34191 34193 34170 34296 34301
= 34174 42
= 34173 1
+ 19902 17
+ 64 34305
* 34306 9859
+ 19820 127
+ 5555 34308
* 34309 9796
= 34310 1
+ 64 34162
+ 34312 34178
+ 5555 34182
+ 34314 1
+ 5555 34202
= 34315 34316
spec 16300 34162 16301
spec 34317 34178 34318
* 64 9859
* 34305 9859
+ 34320 34321
* 5555 9796
* 34308 9796
+ 34323 34324
= 34325 1
+ 34312 34321
+ 34314 34324
= 34328 34315
= 34324 1
+ 19902 34164
+ 34331 34165
+ 19820 34184
+ 34333 1
+ 19820 34216
= 34334 34335
spec 34273 34164 34274
spec 34336 34165 34337
* 19902 9859
* 17 9859
+ 34339 34340
* 19820 9796
* 127 9796
+ 34342 34343
= 34344 1
+ 34331 34340
+ 34333 34343
= 34347 34334
= 34343 1
+ 19386 2270
+ 4498 2908
= 34351 34231
refl 34350
law 34353
subst 34352 19386 17 19387 34354
* 127 246
+ 4498 368
= 34356 34357
= 15731 15736
all 34359
spec 74 17 3458
spec 34360 51 34361
spec 34358 127 34362
subst 34349 34350 34165 34355 34363
refl 34346
law 34365
subst 34348 34340 34165 34364 34366
+ 1 34343
= 34344 34368
= 34342 1
* 19902 51
* 19902 127
+ 34371 34372
* 19820 51
* 19820 142
+ 34374 34375
= 34376 1
+ 19902 34372
+ 19820 34375
= 34379 34209
= 34375 1
* 2270 127
* 1 34382
* 2908 142
* 5 34384
= 34385 59
spec 19965 127 19966
refl 34383
law 34388
subst 34386 34382 34163 34387 34389
* 19820 1
* 5 19963
= 34391 34392
spec 85 2270 5549
spec 34393 127 34394
subst 34381 34383 34164 34390 34395
refl 34378
law 34397
subst 34380 34372 34164 34396 34398
+ 1 34375
= 34376 34400
spec 53 19902 3458
refl 34373
law 34403
subst 34401 34371 19902 34402 34404
subst 34377 34378 34331 34399 34405
* 19820 246
+ 34374 34391
= 34407 34408
* 34268 8
* 34268 5
* 34268 1
+ 34411 34412
= 34410 34413
all 34414
spec 74 19902 3458
spec 34415 51 34416
spec 34409 127 34417
subst 34370 34373 34331 34406 34418
refl 34341
law 34420
subst 34369 34339 34331 34419 34421
subst 34345 34346 34332 34367 34422
* 34308 1
+ 34391 368
= 34424 34425
* 34269 1
+ 34412 59
= 34427 34428
all 34429
spec 80 19902 3458
spec 34430 17 34431
spec 34426 9859 34432
subst 34330 34341 34332 34423 34433
subst 34330 34332 34178 34338 34434
refl 34327
law 34436
subst 34329 34321 34178 34435 34437
+ 1 34324
= 34325 34439
= 34323 1
* 64 51
* 64 127
+ 34442 34443
* 5555 51
* 5555 142
+ 34445 34446
= 34447 1
+ 64 34443
+ 5555 34446
= 34450 5556
* 5555 1
* 5 70
= 34452 34453
spec 85 5 5549
spec 34454 127 34455
refl 34449
law 34457
subst 34451 34443 34162 34456 34458
+ 1 34446
= 34447 34460
spec 53 64 3458
refl 34444
law 34463
subst 34461 34442 64 34462 34464
subst 34448 34449 34312 34459 34465
* 5555 246
+ 34445 34452
= 34467 34468
* 2270 8
* 2270 5
+ 34471 19939
= 34470 34472
all 34473
spec 74 64 3458
spec 34474 51 34475
spec 34469 127 34476
subst 34441 34444 34312 34466 34477
refl 34322
law 34479
subst 34440 34320 34312 34478 34480
subst 34326 34327 34313 34438 34481
* 34309 1
+ 34452 34424
= 34483 34484
* 16297 1
+ 19939 59
= 34486 34487
all 34488
spec 80 64 3458
spec 34489 34305 34490
spec 34485 9859 34491
subst 34311 34322 34313 34482 34492
subst 34311 34313 34180 34319 34493
* 34306 413
* 34309 671
= 34496 34483
refl 34495
law 34498
subst 34497 413 9859 29298 34499
* 1 671
= 34173 34501
= 34172 1
+ 64 19902
+ 34504 17
+ 5555 19820
+ 34506 1
+ 5555 34209
= 34507 34508
spec 16300 19902 16301
spec 34509 17 34510
= 34172 3698
= 34171 1
* 1 34219
* 5 25
+ 5555 59
= 34515 34516
spec 73 5 16196
spec 34517 2270 34518
= 34171 59
= 1406 1
= 1406 42
refl 556
law 34523
subst 34522 463 2270 19911 34524
subst 34521 16297 34219 34234 34525
refl 559
law 34527
subst 34520 556 34219 34526 34528
subst 34513 34514 34504 34519 34529
refl 560
law 34531
subst 34512 559 34504 34530 34532
subst 34503 34505 34306 34511 34533
refl 561
law 34535
subst 34502 560 34306 34534 34536
subst 34304 34495 34307 34500 34537
subst 34304 34307 34180 34494 34538
refl 562
law 34540
subst 34303 561 34180 34539 34541
subst 34176 34181 34170 34302 34542
subst 34175 562 34170 34543 34541
+ 34164 34219
+ 19902 34545
+ 34162 34546
+ 64 34547
+ 17 34548
+ 17 2908
+ 34184 34550
+ 19820 34551
+ 34182 34552
+ 5555 34553
+ 127 34554
= 34555 1
+ 17 34547
+ 64 34557
+ 127 34553
+ 5555 34559
= 34560 5556
= 34559 1
+ 17 34546
+ 34162 34563
+ 127 34552
+ 34182 34565
= 34566 34202
= 34565 1
+ 17 34545
+ 19902 34569
+ 127 34551
+ 19820 34571
= 34572 34209
= 34571 1
+ 34164 34220
+ 127 34550
+ 34184 34576
= 34577 34216
refl 34575
law 34579
subst 34578 34220 34166 34225 34580
+ 127 34216
+ 34184 128
= 34582 34583
spec 9804 34164 9805
spec 34584 34219 34585
subst 34574 34575 34167 34581 34586
refl 34570
law 34588
subst 34573 34569 34167 34587 34589
+ 127 34209
+ 19820 128
= 34591 34592
spec 9804 19902 9805
spec 34593 34545 34594
subst 34568 34570 34168 34590 34595
refl 34564
law 34597
subst 34567 34563 34168 34596 34598
+ 127 34202
+ 34182 128
= 34600 34601
spec 9804 34162 9805
spec 34602 34546 34603
subst 34562 34564 34169 34599 34604
refl 34558
law 34606
subst 34561 34557 34169 34605 34607
+ 127 5556
+ 5555 128
= 34609 34610
spec 9804 64 9805
spec 34611 34547 34612
subst 34556 34558 34170 34608 34613
= 34160 128
= 34159 1
+ 1 3487
+ 51 34617
* 34618 34219
+ 5 3490
+ 51 34620
* 34621 34550
= 34622 1
+ 34162 34331
+ 64 34624
+ 34219 34625
+ 34182 34333
+ 5555 34627
+ 34550 34628
= 34629 1
+ 34164 2270
+ 19902 34631
+ 34162 34632
+ 64 34633
+ 5 34634
+ 34184 2908
+ 19820 34636
+ 34182 34637
+ 5555 34638
+ 17 34639
= 34640 1
+ 5 34633
+ 64 34642
+ 17 34638
+ 5555 34644
= 34645 5556
= 34644 1
+ 5 34632
+ 34162 34648
+ 17 34637
+ 34182 34650
= 34651 34202
= 34650 1
+ 5 34631
+ 19902 34654
+ 17 34636
+ 19820 34656
= 34657 34209
+ 17 34216
+ 34184 25
= 34659 34660
spec 16162 34164 16163
spec 34661 2270 34662
refl 34655
law 34664
subst 34658 34654 34545 34663 34665
+ 17 34209
+ 19820 25
= 34667 34668
spec 16162 19902 16163
spec 34669 34631 34670
subst 34653 34655 34546 34666 34671
refl 34649
law 34673
subst 34652 34648 34546 34672 34674
+ 17 34202
+ 34182 25
= 34676 34677
spec 16162 34162 16163
spec 34678 34632 34679
subst 34647 34649 34547 34675 34680
refl 34643
law 34682
subst 34646 34642 34547 34681 34683
+ 17 5556
= 34685 16295
spec 16162 64 16163
spec 34686 34633 34687
subst 34641 34643 34548 34684 34688
+ 2270 34625
+ 5 34690
+ 2908 34628
+ 17 34692
= 34693 25
= 34692 1
+ 2270 34624
+ 64 34696
+ 2908 34627
+ 5555 34698
= 34699 5556
= 34698 1
+ 2270 34331
+ 34162 34702
+ 2908 34333
+ 34182 34704
= 34705 34202
= 34704 1
+ 2270 34164
+ 19902 34708
+ 2908 34184
+ 19820 34710
= 34711 34209
spec 34232 34164 34233
refl 34709
law 34714
subst 34712 34708 34631 34713 34715
+ 2908 34209
+ 19820 34230
= 34717 34718
+ 6031 8
+ 6031 1
+ 5 34721
= 34720 34722
all 34723
spec 34 2270 3458
spec 34724 19902 34725
spec 34719 34164 34726
subst 34707 34709 34632 34716 34727
refl 34703
law 34729
subst 34706 34702 34632 34728 34730
+ 2908 34202
+ 34182 34230
= 34732 34733
spec 34724 34162 34725
spec 34734 34331 34735
subst 34701 34703 34633 34731 34736
refl 34697
law 34738
subst 34700 34696 34633 34737 34739
+ 2908 5556
+ 5555 34230
= 34741 34742
spec 34724 64 34725
spec 34743 34624 34744
subst 34695 34697 34634 34740 34745
refl 34691
law 34747
subst 34694 34690 34634 34746 34748
+ 34550 1
+ 17 34230
= 34750 34751
spec 24077 2270 24078
spec 34752 34625 34753
subst 34630 34691 34635 34749 34754
subst 34630 34635 34548 34689 34755
* 51 34219
* 34617 34219
+ 34757 34758
* 51 34550
* 34620 34550
+ 34760 34761
= 34762 1
+ 34219 34758
+ 34550 34761
= 34765 34750
= 34761 1
+ 34162 34164
+ 34504 34768
+ 34182 34184
+ 34506 34770
= 34771 1
+ 19902 34768
+ 64 34773
+ 19820 34770
+ 5555 34775
= 34776 5556
+ 19820 34202
+ 34182 34209
= 34778 34779
+ 34268 1
+ 5 34781
= 34271 34782
all 34783
spec 34 19902 3458
spec 34784 34162 34785
spec 34780 34164 34786
refl 34774
law 34788
subst 34777 34773 34624 34787 34789
spec 34509 34768 34510
subst 34772 34774 34625 34790 34791
* 3487 34219
+ 34514 34793
* 5 34550
* 3490 34550
+ 34795 34796
= 34797 1
+ 34504 34793
+ 34506 34796
= 34800 34507
= 34796 1
* 3487 5
* 3487 2270
+ 34803 34804
* 3490 17
* 3490 2908
+ 34806 34807
= 34808 1
+ 34162 34804
+ 34182 34807
= 34811 34202
= 34807 1
* 127 2270
* 1 34814
* 142 2908
* 5 34816
= 34817 59
= 34816 1
* 463 127
* 1405 142
= 34821 3492
refl 34820
law 34823
subst 34822 463 2270 19911 34824
= 1 34821
* 142 368
= 19889 34827
spec 13141 17 13142
spec 34828 127 34829
subst 34826 34820 34814 34830 34824
subst 34819 34820 34382 34825 34831
subst 34819 34382 34163 34387 34832
refl 34815
law 34834
subst 34818 34814 34163 34833 34835
spec 19918 2270 19919
subst 34813 34815 34164 34836 34837
refl 34810
law 34839
subst 34812 34804 34164 34838 34840
+ 1 34807
= 34808 34842
= 34806 1
* 1 163
* 5 161
= 34846 59
refl 34845
law 34848
subst 34847 163 3733 17223 34849
spec 19918 5 19919
subst 34844 34845 34162 34850 34851
refl 34805
law 34853
subst 34843 34803 34162 34852 34854
subst 34809 34810 34768 34841 34855
* 3490 25
+ 34806 19916
= 34857 34858
* 2260 8
* 2260 5
* 2260 1
+ 34861 34862
= 34860 34863
all 34864
spec 74 3487 3458
spec 34865 5 34866
spec 34859 2270 34867
subst 34802 34805 34768 34856 34868
refl 34799
law 34870
subst 34801 34793 34768 34869 34871
+ 1 34796
= 34797 34873
refl 34794
law 34875
subst 34874 34514 34504 34519 34876
subst 34798 34799 34769 34872 34877
* 34620 1
+ 59 19916
= 34879 34880
spec 79 3487 33673
spec 34881 34219 34882
subst 34767 34794 34769 34878 34883
subst 34767 34769 34625 34792 34884
refl 34764
law 34886
subst 34766 34758 34625 34885 34887
+ 1 34761
= 34762 34889
= 34760 1
* 51 2270
+ 247 34892
* 51 2908
+ 3685 34894
= 34895 1
+ 5 34892
+ 17 34894
= 34898 25
spec 56 2270 3458
refl 34897
law 34901
subst 34899 34892 2270 34900 34902
+ 1 34894
= 34895 34904
refl 34893
law 34906
subst 34905 247 5 8068 34907
subst 34896 34897 34219 34903 34908
* 51 25
+ 3685 55
= 34910 34911
spec 8572 5 8573
spec 34912 2270 34913
subst 34891 34893 34219 34909 34914
refl 34759
law 34916
subst 34890 34757 34219 34915 34917
subst 34763 34764 34626 34888 34918
* 34621 1
+ 55 34879
= 34920 34921
spec 4468 34617 4469
spec 34922 34219 34923
subst 34623 34759 34626 34919 34924
subst 34623 34626 34548 34756 34925
* 34618 556
* 34621 1406
= 34928 34920
refl 34927
law 34930
subst 34929 556 34219 34526 34931
* 1 1406
= 34159 34933
= 776 1
+ 34617 51
+ 34620 51
= 34937 1
+ 51 3487
+ 1 34939
spec 15520 3487 15522
+ 3487 51
+ 1 34942
+ 3490 51
+ 5 34944
= 34945 8
+ 3490 1
+ 1 3490
= 34947 34948
spec 15 3487 3458
spec 34949 51 34950
refl 34943
law 34952
subst 34946 34942 34939 34951 34953
+ 34620 1
+ 5 34947
= 34955 34956
spec 22 3487 15532
spec 34957 51 34958
subst 34938 34943 34940 34954 34959
subst 34938 34940 34618 34941 34960
s 34617
= 1 34937
+ 34617 0
s 34964
+ 34620 0
s 34966
= 34967 208
add0 34617
law 34969
refl 34965
law 34971
subst 34968 34964 34617 34970 34972
addS 34617 0
law 34974
subst 34938 34965 34962 34973 34975
refl 34936
law 34977
subst 34963 34936 34962 34976 34978
= 776 208
= 678 1
* 9859 1
* 9796 5
= 34983 1
+ 55 368
+ 247 1377
= 34986 1
+ 1 368
+ 5 1377
= 34989 8
refl 34988
law 34991
subst 34990 368 3487 3495 34992
+ 1 1377
= 34986 34994
refl 34985
law 34996
subst 34995 55 1 22244 34997
subst 34987 34988 34617 34993 34998
spec 29279 1 29280
subst 34984 34985 34617 34999 35000
= 678 64
refl 418
law 35003
subst 35002 413 9859 29298 35004
subst 34981 34982 34617 35001 35005
refl 555
law 35007
subst 34980 418 34617 35006 35008
subst 34935 34962 34936 34979 35009
subst 34935 34936 34618 34961 35010
refl 557
law 35012
subst 34934 555 34618 35011 35013
subst 34616 34927 34619 34932 35014
subst 34616 34619 34548 34926 35015
refl 558
law 35017
subst 34615 557 34548 35016 35018
subst 34161 34549 34170 34614 35019
subst 34161 34170 562 34544 35020
gen 35021
gen 35022
gen 35023
gen 35024
mp 567 34158 35025
intro 35026
imp 534 33027
all 35028
imp 35029 89
all 35030
imp 35031 89
imp 219 35032
all 35033
spec 35033 1 3458
mp 107 35035 5623
intro 35036
imp 417 33027
all 35038
imp 35039 89
all 35040
imp 35041 89
imp 494 35042
imp 35033 35043
all 35044
imp 4623 545
all 35046
imp 35047 89
all 35048
imp 35049 89
imp 112 35050
ind 35033
s 14658
* 35053 1
* 267 0
s 35055
= 35054 35056
imp 35057 89
all 35058
imp 35059 89
imp 4623 35060
all 35061
spec 35048 0 3458
mp 35062 35063 4650
intro 35064
intro 35065
mp 35051 35052 35066
spec 6553 5 6555
mp 117 35068 6557
mp 494 35069 3458
mp 219 3458 35070
* 31781 17
s 35072
= 33037 35073
imp 35074 89
all 35075
imp 35076 89
imp 20101 35077
all 35078
imp 35079 89
all 35080
imp 35081 89
= 14517 33206
imp 35083 89
all 35084
imp 35085 89
imp 35086 89
all 35087
* 624 5
= 35089 33217
imp 35090 89
all 35091
imp 35092 89
imp 35093 89
all 35094
imp 35095 89
imp 1235 35096
imp 9928 35097
imp 31779 35098
imp 1591 35099
imp 27078 1922
imp 359 35101
all 35102
* 795 5
s 33242
= 35104 35105
imp 35106 89
all 35107
imp 35108 89
imp 35109 89
all 35110
imp 35111 89
imp 494 35112
imp 20088 35113
imp 35103 35114
imp 3801 35115
all 35116
imp 478 871
imp 359 35118
all 35119
* 828 5
* 31101 1
s 35122
= 35121 35123
imp 35124 89
all 35125
imp 35126 89
imp 35127 89
all 35128
imp 35129 89
imp 494 35130
imp 490 35131
imp 35120 35132
imp 20217 35133
all 35134
all 35135
spec 515 127 3458
spec 35136 17 35137
spec 35117 17 35138
spec 35100 5 35139
mp 474 35140 3458
mp 486 35141 3458
mp 3775 35142 3884
mp 850 35143 3458
* 33347 17
s 35145
= 33375 35146
imp 35147 89
all 35148
imp 35149 89
imp 28011 35150
all 35151
imp 35152 89
all 35153
imp 35154 89
= 7 899
imp 35156 89
all 35157
imp 35158 89
* 32032 1
* 32063 17
s 35161
= 35160 35162
imp 35163 89
all 35164
imp 35165 89
imp 35159 35166
all 35167
imp 35168 89
all 35169
imp 35170 89
* 142 35146
+ 35172 17
* 33347 35173
s 35174
= 33375 35175
imp 35176 89
all 35177
imp 35178 89
imp 28011 35179
all 35180
* 17 33206
+ 35182 1
spec 35169 35183 3458
* 828 1
= 35185 5
imp 35186 89
all 35187
imp 35188 89
s 33447
* 33086 35190
* 127 35190
+ 35192 5
* 31781 35193
s 35194
= 1 35175
* 33347 1
s 35197
* 142 35198
+ 35199 1
* 33347 35200
s 35201
* 33349 35198
= 35202 35203
* 32063 1
s 35205
* 5 35206
+ 35207 1
* 32063 35208
s 35209
* 32063 5
s 35211
* 35212 35206
= 35210 35213
all 35214
spec 526 31781 3458
spec 35215 127 35216
spec 35204 5 35217
refl 35195
law 35219
subst 35196 35195 35191 35218 35220
imp 2948 89
* 33349 35146
= 33375 35223
imp 35224 89
all 35225
imp 35226 89
* 32063 479
s 35228
= 35185 35229
imp 35230 89
all 35231
imp 35232 89
* 35229 5
= 35185 35234
imp 35235 89
all 35236
imp 35237 89
imp 35233 35238
= 33299 17
imp 35240 89
all 35241
imp 35242 89
= 33299 69
imp 35244 89
all 35245
imp 35246 89
imp 35243 35247
all 35248
* 208 281
s 35250
spec 379 35251 3458
spec 35249 33086 35252
spec 35239 35190 35253
= 35160 35229
imp 35255 89
all 35256
imp 35257 89
imp 16452 35258
spec 35259 1 3458
spec 224 142 28786
spec 381 142 20102
mp 28011 35262 3458
mp 31237 35261 35263
mp 35222 35264 3458
mp 1414 35260 35265
mp 33379 35254 35266
mp 35227 3458 35267
intro 35268
* 32063 127
s 35270
* 35229 35271
= 35160 35272
imp 35273 89
all 35274
imp 35275 89
subst 1056 1 142 3458 4427
* 899 800
s 35278
* 35279 1
= 35280 5
imp 35281 89
all 35282
imp 35283 89
* 35190 33086
= 1 35223
* 33349 1
* 1 33349
= 35287 35288
spec 66 33086 3458
spec 35289 35190 35290
refl 35191
law 35292
subst 35286 35191 35285 35291 35293
* 31071 1
= 35295 35146
imp 35296 89
all 35297
imp 35298 89
= 35280 35271
imp 35300 89
all 35301
imp 35302 89
* 35271 5
= 35280 35304
imp 35305 89
all 35306
imp 35307 89
imp 35303 35308
* 2058 833
s 35310
* 35311 1
= 35312 17
imp 35313 89
all 35314
imp 35315 89
= 35312 69
imp 35317 89
all 35318
imp 35319 89
imp 35316 35320
all 35321
spec 379 31043 3458
spec 35322 35190 35323
spec 35309 33086 35324
* 31043 17
= 35326 35190
spec 35297 17 3458
mp 35327 35328 3458
intro 35329
mp 35299 35325 35330
subst 35284 35285 35191 35294 35331
subst 35276 142 1 35277 35332
mp 35227 3458 35333
intro 35334
mp 35222 35269 35335
intro 35336
dne 35337
subst 35189 35191 35195 35221 35338
intro 35339
gen 35340
mp 35181 35184 35341
intro 35342
mp 35171 3458 35343
intro 35344
gen 35345
mp 35085 3458 35346
intro 35347
dne 35348
mp 35155 3458 35349
intro 35350
gen 35351
mp 35088 35144 35352
intro 35353
dne 35354
mp 35082 3458 35355
intro 35356
gen 35357
mp 35031 35071 35358
intro 35359
dne 35360
intro 35361
intro 35362
gen 35363
mp 35045 35067 35364
mp 35034 35037 35365
intro 35366
intro 35367
gen 35368
gen 35369
mp 554 35027 35370
intro 35371
* 17 16836
+ 35373 5
* 127 35374
s 35375
= 35376 1
* 5 1149
* 1 35378
+ 3768 5555
+ 35379 35380
+ 51 35381
s 463
* 35383 16836
= 1 35384
= 35384 1
+ 51 5555
* 35387 16838
+ 51 2270
* 35389 17241
= 35390 1
+ 35379 5555
+ 16838 35392
* 5 34163
+ 35394 2270
+ 17241 35395
= 35396 1
+ 3768 35392
+ 51 35398
+ 3733 35395
+ 51 35400
= 35401 246
+ 35394 1
+ 3733 35403
+ 35394 3734
= 35404 35405
+ 2265 8
= 35407 17253
all 35408
spec 34 3768 3458
spec 35409 35379 35410
spec 35406 5555 35411
refl 35399
law 35413
subst 35402 35398 35381 35412 35414
+ 17241 1
= 35416 17151
spec 11406 3768 11407
spec 35417 35392 35418
subst 35397 35399 35382 35415 35419
* 51 16838
* 5555 16838
+ 35421 35422
* 51 17241
* 2270 17241
+ 35424 35425
= 35426 1
+ 16838 35422
+ 17241 35425
= 35429 35416
= 35425 1
+ 5555 35379
= 5569 13973
spec 15 5555 3458
spec 35433 35379 35434
* 5555 3768
+ 34445 35436
* 2270 51
* 2270 3733
+ 35438 35439
= 35440 1
+ 5555 35436
+ 2270 35439
= 35443 5569
= 35439 1
* 1 1149
* 5 35446
* 5 28426
* 17 35448
= 35449 1
* 64 1149
spec 34454 1149 34455
* 59 1149
* 69 28426
* 1 28426
= 35454 35455
refl 35453
law 35457
subst 35456 59 64 7924 35458
= 1 35454
spec 7194 1 7195
spec 84 1149 35461
subst 35460 35453 35447 35462 35458
subst 35450 35453 35451 35459 35463
subst 35450 35451 35379 35452 35464
* 17 3768
* 5 35466
* 127 3733
* 17 35468
= 35469 70
= 35468 1
* 3768 17
spec 5548 17 5550
* 70 17
* 163 127
= 35475 3487
refl 35474
law 35477
subst 35476 70 3768 3895 35478
= 1 35475
spec 7193 17 19953
subst 35480 35474 35466 35481 35478
subst 35471 35474 35472 35479 35482
subst 35471 35472 35446 35473 35483
refl 35467
law 35485
subst 35470 35466 35446 35484 35486
spec 20934 3768 20935
subst 35445 35467 35447 35487 35488
subst 35445 35447 35379 35465 35489
refl 35442
law 35491
subst 35444 35436 35379 35490 35492
+ 1 35439
= 35440 35494
spec 53 5555 3458
refl 35437
law 35497
subst 35495 34445 5555 35496 35498
subst 35441 35442 35432 35493 35499
* 2270 246
+ 35438 19939
= 35501 35502
* 2908 8
+ 19822 19963
= 35504 35505
all 35506
spec 74 5555 3458
spec 35507 51 35508
spec 35503 3768 35509
subst 35431 35437 35432 35500 35510
subst 35431 35432 35392 35435 35511
refl 35428
law 35513
subst 35430 35422 35392 35512 35514
+ 1 35425
= 35426 35516
= 35424 1
* 51 3768
+ 982 35519
* 51 3733
+ 982 35521
= 35522 1
+ 51 35519
+ 51 35521
= 35525 246
spec 56 3768 3458
refl 35524
law 35528
subst 35526 35519 3768 35527 35529
+ 1 35521
= 35522 35531
refl 35520
law 35533
subst 35532 982 51 8556 35534
subst 35523 35524 16838 35530 35535
spec 8568 3768 8574
subst 35518 35520 16838 35536 35537
refl 35423
law 35539
subst 35517 35421 16838 35538 35540
subst 35427 35428 35393 35515 35541
* 35389 1
+ 55 19939
= 35543 35544
spec 4468 5555 4469
spec 35545 16838 35546
subst 35391 35423 35393 35542 35547
subst 35391 35393 35382 35420 35548
* 35387 517
* 35389 16836
= 35551 35543
refl 35550
law 35553
subst 35552 517 16838 16877 35554
* 1 16836
= 35384 35556
= 35383 1
+ 5555 51
spec 35433 51 35434
s 5555
+ 2270 51
= 1 35562
= 35562 1
+ 5555 0
s 35565
+ 2270 0
s 35567
= 35568 208
add0 5555
law 35570
refl 35566
law 35572
subst 35569 35565 5555 35571 35573
addS 5555 0
law 35575
subst 35564 35566 35561 35574 35576
refl 35559
law 35578
subst 35563 35559 35561 35577 35579
= 35383 208
refl 522
law 35582
subst 35581 69 5555 19237 35583
subst 35558 35561 35559 35580 35584
subst 35558 35559 35387 35560 35585
refl 523
law 35587
subst 35557 522 35387 35586 35588
subst 35386 35550 35388 35555 35589
subst 35386 35388 35382 35549 35590
subst 35385 523 35382 35591 35588
+ 35381 51
+ 3733 2270
+ 35394 35594
+ 35595 51
= 35596 1
+ 51 35380
+ 35379 35598
+ 35394 246
+ 51 35403
= 35600 35601
* 17 34183
+ 35603 8
+ 35603 1
+ 5 35605
= 35604 35606
all 35607
spec 34 35379 3458
spec 35608 51 35609
spec 35602 35380 35610
+ 35380 51
+ 35379 35612
+ 35594 51
+ 35394 35614
= 35615 35403
= 35614 1
+ 3768 35387
= 17145 17151
spec 35409 51 35410
spec 35619 5555 35620
+ 3768 35559
+ 3733 35562
= 35623 3734
refl 35622
law 35625
subst 35624 35559 35387 35560 35626
+ 35594 1
+ 3733 5569
= 35628 35629
+ 17152 1
= 35631 35407
all 35632
spec 23 3768 3458
spec 35633 5555 35634
spec 35630 51 35635
subst 35617 35622 35618 35627 35636
subst 35617 35618 35598 35621 35637
refl 35613
law 35639
subst 35616 35612 35598 35638 35640
+ 35595 1
+ 35394 35628
= 35642 35643
+ 35603 5
+ 35645 1
= 35646 35604
all 35647
spec 23 35379 3458
spec 35648 35380 35649
spec 35644 51 35650
subst 35597 35613 35599 35641 35651
subst 35597 35599 35382 35611 35652
s 35381
= 1 35596
+ 35381 0
s 35656
+ 35595 0
s 35658
= 35659 208
add0 35381
law 35661
refl 35657
law 35663
subst 35660 35656 35381 35662 35664
addS 35381 0
law 35666
subst 35597 35657 35654 35665 35667
refl 35593
law 35669
subst 35655 35593 35654 35668 35670
= 35376 208
= 35375 1
* 1 5555
+ 35674 5
+ 1 35675
* 17 35676
* 5 2270
+ 35678 17
+ 5 35679
* 127 35680
= 35681 1
* 17 35675
+ 70 35683
* 127 35679
+ 163 35685
= 35686 1
+ 3768 35683
+ 3733 35685
= 35689 3734
= 35685 1
* 17 35674
+ 35692 69
* 127 35678
+ 35694 463
= 35695 1
+ 35379 69
+ 35394 463
= 35698 35403
refl 35697
law 35700
subst 35699 69 5555 19237 35701
+ 1 463
= 35695 35703
= 35694 1
* 17 5555
* 1 35706
* 5 34814
= 35708 59
= 34814 1
* 5555 17
spec 20934 17 20935
* 69 17
= 34820 3487
refl 35713
law 35715
subst 35714 69 5555 19237 35716
= 1 34820
spec 20944 17 20945
subst 35718 35713 35706 35719 35716
subst 35710 35713 35711 35717 35720
subst 35710 35711 35378 35712 35721
refl 35707
law 35723
subst 35709 35706 35378 35722 35724
* 3768 5555
spec 5548 5555 5550
* 70 5555
* 163 2270
= 35729 19902
refl 35728
law 35731
subst 35730 70 3768 3895 35732
= 1 35729
spec 7193 5555 19953
subst 35734 35728 35692 35735 35732
subst 35705 35728 35726 35733 35736
subst 35705 35726 35707 35727 35737
subst 35705 35707 35379 35725 35738
refl 35693
law 35740
subst 35704 35692 35379 35739 35741
subst 35696 35697 35392 35702 35742
+ 35678 1
* 127 35744
+ 35694 368
= 35745 35746
spec 34360 35674 34361
spec 35747 5 35748
subst 35691 35693 35392 35743 35749
refl 35688
law 35751
subst 35690 35683 35392 35750 35752
+ 1 35685
= 35686 35754
refl 35684
law 35756
subst 35755 70 3768 3895 35757
subst 35687 35688 35398 35753 35758
spec 34360 1 34361
spec 23327 35675 35760
subst 35682 35684 35398 35759 35761
subst 35682 35398 35381 35412 35762
= 35375 368
= 35374 1
+ 35675 1
+ 35679 5
= 35767 1
+ 35674 13
+ 35678 8
+ 5 35744
= 35770 35771
* 17 2908
+ 35773 8
+ 35773 1
+ 5 35775
= 35774 35776
all 35777
spec 34 35674 3458
spec 35778 1 35779
spec 35772 5 35780
+ 35674 8
+ 35678 18
= 35783 35744
refl 35782
law 35785
subst 35784 8 13 16282 35786
+ 35679 1
+ 35678 25
= 35788 35789
+ 35773 5
+ 35791 1
= 35792 35774
all 35793
spec 23 35674 3458
spec 35794 5 35795
spec 35790 1 35796
subst 35768 35782 35769 35787 35797
subst 35768 35769 35676 35781 35798
= 35374 13
= 35373 1
* 5 16838
* 17 17241
= 35803 1
+ 5 35674
spec 13987 35674 13988
* 5 3768
+ 10956 35807
* 17 3733
+ 19386 35809
= 35810 1
+ 5 35807
+ 17 35809
= 35813 25
= 35809 1
* 64 17
spec 34454 17 34455
* 59 17
* 69 127
= 35819 3487
refl 35818
law 35821
subst 35820 59 64 7924 35822
= 1 35819
spec 84 17 35461
subst 35824 35818 35807 35825 35822
subst 35815 35818 35816 35823 35826
subst 35815 35816 35674 35817 35827
refl 35812
law 35829
subst 35814 35807 35674 35828 35830
+ 1 35809
= 35810 35832
refl 35808
law 35834
subst 35833 10956 5 10957 35835
subst 35811 35812 35805 35831 35836
spec 23324 3768 23330
subst 35804 35808 35805 35837 35838
subst 35804 35805 35675 35806 35839
= 35373 70
refl 518
law 35842
subst 35841 517 16838 16877 35843
subst 35801 35802 35675 35840 35844
refl 519
law 35846
subst 35800 518 35675 35845 35847
subst 35765 35766 35676 35799 35848
refl 520
law 35850
subst 35764 519 35676 35849 35851
subst 35673 35677 35381 35763 35852
refl 521
law 35854
subst 35672 520 35381 35853 35855
subst 35377 35654 35593 35671 35856
subst 35377 35593 35382 35653 35857
subst 35377 35382 523 35592 35858
gen 35859
gen 35860
gen 35861
mp 527 35372 35862
intro 35863
* 30181 5
* 31043 1
s 35866
= 35865 35867
imp 35868 89
all 35869
imp 35870 89
imp 35871 89
all 35872
imp 35873 89
= 58 479
imp 35875 89
all 35876
spec 31778 208 3458
spec 350 1 3458
mp 350 35878 35879
spec 20109 127 20110
= 18129 17
spec 532 5 3458
+ 183 5
= 1 35884
= 35884 1
+ 3694 5
= 35887 1
spec 16172 1 16173
subst 35888 11404 16246 16285 35889
= 35884 13
refl 7
law 35892
subst 35891 6 4464 14002 35893
subst 35886 11403 16246 35890 35894
subst 35885 7 16246 35895 35893
subst 18132 16246 7 35896 18139
subst 18132 7 17 3458 35897
mp 35882 35883 35898
intro 35899
mp 534 35881 35900
mp 22380 35901 3458
mp 1235 35880 35902
* 31919 5
s 35295
= 35904 35905
imp 35906 89
all 35907
imp 35908 89
imp 35909 89
all 35910
imp 35911 89
* 30181 1
* 30180 30180
* 30180 35914
s 35915
= 35913 35916
imp 35917 89
all 35918
= 246 30180
imp 35920 89
all 35921
imp 35922 89
spec 461 495 3458
= 246 678
imp 35925 89
all 35926
imp 35927 89
imp 359 35928
imp 24543 35929
spec 366 183 3458
spec 35930 479 35931
mp 24539 35932 33185
mp 3801 35933 3458
mp 35923 35924 35934
* 673 800
s 35936
* 35937 5
s 35280
= 35938 35939
imp 35940 89
all 35941
imp 35942 89
imp 35943 89
all 35944
imp 35945 89
* 671 31918
* 28729 35947
+ 35948 5
* 31919 35949
= 35950 35905
imp 35951 89
all 35952
imp 35953 89
* 413 30180
* 4384 35955
+ 35956 1
spec 35944 35957 3458
* 30181 35957
* 31043 35956
s 35960
= 35959 35961
spec 35952 35956 3458
= 35950 1
* 30181 35956
+ 35965 35913
* 31919 35948
+ 35967 35904
= 35968 1
+ 35965 35916
* 31918 31918
* 31918 35971
s 35972
+ 35967 35973
= 35974 1
* 623 35956
s 35976
+ 35965 35977
* 30981 35948
s 35979
+ 35967 35980
= 35981 1
+ 30181 623
* 35983 35956
s 35984
+ 31919 30981
* 35986 35948
s 35987
* 1 35948
s 35989
= 35988 35990
= 1 31071
= 31071 1
+ 413 183
* 35994 281
s 35995
+ 671 413
* 35997 629
s 35998
= 35999 1
+ 30180 623
s 36001
= 1 35986
+ 31919 1
+ 31918 1
s 36005
= 36004 36006
spec 11 30180 3458
spec 36007 623 36008
refl 35983
law 36010
subst 36003 35983 36002 36009 36011
= 35999 208
* 35997 1
+ 681 418
= 36014 36015
+ 673 5
* 36017 1
+ 32489 59
= 36018 36019
all 36020
spec 80 413 3458
spec 36021 183 36022
spec 36016 281 36023
refl 35996
law 36025
subst 36013 35995 36001 36024 36026
subst 36000 36002 35983 36012 36027
s 6477
= 31071 36029
+ 413 17
s 36031
= 1 35997
addS 413 17
law 36034
refl 35994
law 36036
subst 36033 35994 36032 36035 36037
= 673 208
+ 671 127
= 1 36040
refl 36031
law 36042
subst 36041 36031 142 3458 36043
refl 671
law 36045
subst 36039 142 36031 36044 36046
subst 33760 36032 35994 36038 36047
refl 31043
law 36049
subst 36030 671 35994 36048 36050
subst 35993 35996 35983 36028 36051
subst 35992 31043 35983 36052 36050
refl 35985
law 36054
subst 35991 35983 31043 36053 36055
+ 35965 35976
s 36057
+ 35967 35979
s 36059
= 36060 208
= 1 35987
* 35986 1
* 31919 1
* 30981 1
+ 36064 36065
= 36063 36066
+ 35937 5
* 36068 1
* 35937 1
+ 36070 59
= 36069 36071
all 36072
spec 80 30181 3458
spec 36073 623 36074
spec 36067 35956 36075
refl 35984
law 36077
subst 36062 35984 36057 36076 36078
refl 36058
law 36080
subst 36061 36057 35984 36079 36081
addS 35965 35976
law 36083
subst 35982 36058 35985 36082 36084
subst 35982 35985 35961 36056 36085
+ 35967 208
= 35974 36087
= 1 35979
= 35979 1
* 183 4384
* 281 35955
* 36091 36092
* 629 35947
* 1 36094
= 36095 35972
* 413 28729
= 1 36097
= 36097 1
* 413 27098
* 671 28720
= 36101 681
refl 36100
law 36103
subst 36102 27098 281 3458 36104
+ 35678 3733
+ 5555 36106
+ 5 36107
= 1 36101
= 36101 1
* 9859 16144
* 9796 34165
= 36112 1
+ 16144 36106
+ 34165 1
+ 17 5569
= 36115 36116
spec 24077 5555 24078
spec 36117 36106 36118
* 51 16144
* 127 16144
+ 36120 36121
* 51 34165
* 142 34165
+ 36123 36124
= 36125 1
+ 16144 36121
+ 34165 36124
= 36128 36115
= 36124 1
+ 3733 35678
spec 17156 35678 17157
* 127 5555
+ 163 36133
* 142 2270
+ 161 36135
= 36136 1
+ 3733 36133
+ 2265 36135
= 36139 3747
= 36135 1
* 5 463
* 17 1405
= 36143 70
refl 36142
law 36145
subst 36144 463 2270 19911 36146
* 3733 17
spec 19831 17 19832
* 163 17
* 161 127
= 36151 3487
refl 36150
law 36153
subst 36152 163 3733 17223 36154
= 1 36151
spec 19841 17 19842
subst 36156 36150 36133 36157 36154
subst 36141 36150 36148 36155 36158
subst 36141 36148 36142 36149 36159
subst 36141 36142 35678 36147 36160
refl 36138
law 36162
subst 36140 36133 35678 36161 36163
+ 1 36135
= 36136 36165
refl 36134
law 36167
subst 36166 163 3733 17223 36168
subst 36137 36138 36131 36164 36169
* 142 25
+ 161 1379
= 36171 36172
spec 4521 5 4522
spec 36173 5555 36174
subst 36130 36134 36131 36170 36175
subst 36130 36131 36106 36132 36176
refl 36127
law 36178
subst 36129 36121 36106 36177 36179
+ 1 36124
= 36125 36181
= 36123 1
* 51 5555
+ 247 36184
+ 3685 34892
= 36186 1
+ 5 36184
+ 17 34892
= 36189 25
spec 56 5555 3458
refl 36188
law 36192
subst 36190 36184 5555 36191 36193
+ 1 34892
= 36186 36195
refl 36185
law 36197
subst 36196 247 5 8068 36198
subst 36187 36188 16144 36194 36199
spec 34912 5555 34913
subst 36183 36185 16144 36200 36201
refl 36122
law 36203
subst 36182 36120 16144 36202 36204
subst 36126 36127 36114 36180 36205
spec 29279 16144 29280
subst 36113 36122 36114 36206 36207
subst 36113 36114 36108 36119 36208
* 9859 27098
* 9796 28720
= 36211 29277
= 28720 1
* 3694 5
* 9859 17
= 36215 1
+ 247 69
+ 3685 463
= 36218 1
+ 5 69
+ 17 463
= 36221 25
refl 36220
law 36223
subst 36222 69 5555 19237 36224
= 36218 35703
refl 36217
law 36227
subst 36226 247 5 8068 36228
subst 36219 36220 16144 36225 36229
= 34982 34985
spec 4468 17 4469
spec 36231 5 36232
subst 36216 36217 16144 36230 36233
= 28720 3768
refl 27098
law 36236
subst 36235 183 3694 3729 36237
subst 36213 36214 16144 36234 36238
refl 36210
law 36240
subst 36212 27098 16144 36239 36241
* 1 28720
= 36101 36243
subst 36244 413 9859 29298 36104
subst 36110 36210 36111 36242 36245
subst 36110 36111 36108 36209 36246
subst 36109 36100 36108 36247 36104
* 3694 29256
+ 17 2265
* 9859 36250
= 36251 1
+ 5555 35678
+ 29256 36253
+ 2270 35773
+ 36250 36255
= 36256 1
+ 3733 36253
+ 5 36258
+ 2265 36255
+ 17 36260
= 36261 25
= 36260 1
+ 5555 36131
+ 2265 35773
+ 2270 36265
= 36266 5569
refl 36264
law 36268
subst 36267 36131 36106 36132 36269
+ 2265 5569
+ 2270 3747
= 36271 36272
spec 17168 5555 17169
spec 36273 35678 36274
subst 36263 36264 36107 36270 36275
refl 36259
law 36277
subst 36262 36258 36107 36276 36278
+ 36250 1
+ 17 3747
= 36280 36281
spec 24077 3733 24078
spec 36282 36253 36283
subst 36257 36259 36108 36279 36284
* 51 29256
* 17 29256
+ 36286 36287
* 51 36250
* 127 36250
+ 36289 36290
= 36291 1
+ 29256 36287
+ 36250 36290
= 36294 36280
= 36290 1
+ 69 35809
* 127 2265
+ 463 36298
= 36299 1
+ 5555 35809
+ 2270 36298
= 36302 5569
= 36298 1
* 5555 127
spec 20934 127 20935
* 463 142
= 36307 3492
refl 35819
law 36309
subst 36308 69 5555 19237 36310
= 1 36307
spec 20944 127 20945
subst 36312 35819 35809 36313 36310
subst 36304 35819 36305 36311 36314
subst 36304 36305 35678 36306 36315
refl 36301
law 36317
subst 36303 35809 35678 36316 36318
+ 1 36298
= 36299 36320
refl 36297
law 36322
subst 36321 69 5555 19237 36323
subst 36300 36301 36253 36319 36324
* 127 25
+ 463 368
= 36326 36327
spec 34360 5 34361
spec 36328 3733 36329
subst 36296 36297 36253 36325 36330
refl 36293
law 36332
subst 36295 36287 36253 36331 36333
+ 1 36290
= 36291 36335
= 36289 1
+ 247 35521
* 51 2265
+ 3685 36339
= 36340 1
+ 5 35521
+ 17 36339
= 36343 25
spec 56 3733 3458
refl 36342
law 36346
subst 36344 35521 3733 36345 36347
+ 1 36339
= 36340 36349
refl 36338
law 36351
subst 36350 247 5 8068 36352
subst 36341 36342 29256 36348 36353
spec 34912 3733 34913
subst 36337 36338 29256 36354 36355
refl 36288
law 36357
subst 36336 36286 29256 36356 36358
subst 36292 36293 36254 36334 36359
spec 36231 29256 36232
subst 36252 36288 36254 36360 36361
subst 36252 36254 36108 36285 36362
* 3694 4384
* 9859 28729
= 36365 34982
refl 36364
law 36367
subst 36366 4384 29256 29302 36368
* 1 28729
= 36097 36370
refl 36091
law 36372
subst 36371 183 3694 3729 36373
subst 36099 36364 36249 36369 36374
subst 36099 36249 36108 36363 36375
subst 36099 36108 36100 36248 36376
subst 36099 36100 30180 36105 36377
subst 36098 36091 30180 36378 36373
* 31918 1
= 36380 35972
= 1 36094
= 36094 1
* 281 413
* 36384 30180
* 629 671
* 36386 31918
* 1 31918
= 36387 36388
spec 7825 413 7826
refl 36385
law 36391
subst 36389 36384 30180 36390 36392
= 1 36387
* 36386 1
* 629 681
= 36395 36396
spec 6393 413 6394
spec 36397 30180 36398
subst 36394 36385 36092 36399 36392
subst 36383 36385 35914 36393 36400
refl 36092
law 36402
subst 36382 36092 35914 36401 36403
refl 35915
law 36405
subst 36381 35914 36092 36404 36406
subst 36096 30180 36091 36379 36407
* 28729 1
* 30981 36409
* 36097 6374
= 36410 36411
* 31027 59
* 678 4881
= 36413 36414
all 36415
* 21523 59
* 1982 70
= 36417 36418
all 36419
all 36420
spec 469 183 3458
spec 36421 281 36422
spec 36416 4384 36423
spec 36412 35955 36424
subst 36090 36093 35915 36408 36425
refl 35976
law 36427
subst 36089 35976 35915 36426 36428
refl 35970
law 36430
subst 36088 35915 35976 36429 36431
subst 35975 35978 35961 36086 36432
+ 35967 1
= 35968 36434
refl 35966
law 36436
subst 36435 35913 35916 3458 36437
subst 35969 35970 35961 36433 36438
+ 35948 1
* 31919 36440
+ 35967 36064
= 36441 36442
* 35937 8
+ 35938 36070
= 36444 36445
all 36446
spec 74 30181 3458
spec 36447 35956 36448
spec 36443 1 36449
subst 35964 35966 35961 36439 36450
mp 35962 35963 36451
intro 36452
mp 35954 35958 36453
intro 36454
mp 35946 3458 36455
intro 36456
gen 36457
mp 35919 35935 36458
intro 36459
dne 36460
mp 35912 3458 36461
intro 36462
gen 36463
mp 35877 35903 36464
intro 36465
dne 36466
mp 35874 3458 36467
intro 36468
gen 36469
mp 493 3458 36470
intro 36471
dne 36472
intro 36473
intro 36474
intro 36475
intro 36476
gen 36477
gen 36478
gen 36479
gen 36480
mp 516 35864 36481
intro 36482
* 1405 69
= 36484 1
* 127 83
* 127 69
* 142 36487
= 36488 1
* 127 34453
* 161 163
= 1 36491
spec 19841 70 19842
refl 465
law 36494
subst 36492 465 36490 36493 36495
= 36488 1379
= 36487 1
* 17 163
= 1 36499
= 36499 1
= 36499 70
refl 34453
law 36503
subst 36502 70 3768 3895 36504
subst 36501 35807 35674 35828 36505
subst 36500 34453 35674 36506 36504
* 17 64
= 36133 1
* 1 69
= 36142 59
refl 36510
law 36512
subst 36511 69 5555 19237 36513
* 3768 5
spec 5548 5 5550
* 70 5
= 36150 3768
refl 36517
law 36519
subst 36518 70 3768 3895 36520
= 1 36150
spec 7193 5 19953
subst 36522 36517 36508 36523 36520
subst 36509 36517 36515 36521 36524
subst 36509 36515 36510 36516 36525
subst 36509 36510 35674 36514 36526
= 36487 368
refl 83
law 36529
subst 36528 59 64 7924 36530
subst 36498 36508 35674 36527 36531
subst 36498 35674 34453 36507 36532
refl 36486
law 36534
subst 36497 83 34453 36533 36535
subst 36489 36490 465 36496 36536
spec 34828 59 34829
subst 36485 36486 465 36537 36538
gen 36539
gen 36540
gen 36541
gen 36542
mp 470 36483 36543
intro 36544
* 17 1149
s 36546
= 27101 36547
imp 36548 89
all 36549
imp 36550 89
s 59
* 6 36552
= 36553 456
spec 36549 36552 3458
s 64
* 208 36556
* 1 28252
s 36558
= 36557 36559
* 6 5
s 36561
* 294 36562
= 36563 1
+ 28252 36558
+ 28252 36565
+ 28252 36566
+ 1 36567
+ 1 36568
+ 1 36569
+ 51 36570
+ 51 36571
* 208 28680
s 36573
* 6 996
s 36575
= 1 36576
= 36576 1
+ 36571 51
+ 454 455
+ 454 36580
+ 454 36581
+ 5 36582
+ 5 36583
+ 5 36584
+ 51 36585
+ 36586 51
= 36587 1
+ 36570 51
+ 51 36589
+ 36585 51
+ 51 36591
= 36592 246
= 36591 1
+ 51 36569
+ 1 36595
spec 15520 36569 15522
+ 36569 51
+ 1 36598
+ 36584 51
+ 5 36600
= 36601 8
= 36600 1
+ 51 36568
+ 1 36604
spec 15520 36568 15522
+ 36568 51
+ 1 36607
+ 36583 51
+ 5 36609
= 36610 8
= 36609 1
+ 51 36567
+ 1 36613
spec 15520 36567 15522
+ 36567 51
+ 1 36616
+ 36582 51
+ 5 36618
= 36619 8
= 36618 1
+ 51 36566
+ 28252 36622
+ 454 246
= 36624 29661
spec 29652 51 29653
spec 36625 36566 36626
+ 36566 51
+ 28252 36628
+ 36581 51
+ 454 36630
= 36631 1002
= 36630 1
+ 51 36565
+ 28252 36634
spec 36625 36565 36626
+ 36565 51
+ 28252 36637
+ 36580 51
+ 454 36639
= 36640 1002
= 36639 1
+ 51 36558
+ 28252 36643
spec 36625 36558 36626
+ 36558 51
+ 28252 36646
+ 455 51
+ 454 36648
= 36649 1002
+ 455 1
+ 1 455
= 36651 36652
spec 15 36558 3458
spec 36653 51 36654
refl 36647
law 36656
subst 36650 36646 36643 36655 36657
+ 36580 1
+ 454 36651
= 36659 36660
+ 1149 5
+ 36662 1
= 36663 29649
all 36664
spec 23 28252 3458
spec 36665 36558 36666
spec 36661 51 36667
subst 36642 36647 36644 36658 36668
subst 36642 36644 36634 36645 36669
refl 36638
law 36671
subst 36641 36637 36634 36670 36672
+ 36581 1
+ 454 36659
= 36674 36675
spec 36665 36565 36666
spec 36676 51 36677
subst 36633 36638 36635 36673 36678
subst 36633 36635 36622 36636 36679
refl 36629
law 36681
subst 36632 36628 36622 36680 36682
+ 36582 1
+ 454 36674
= 36684 36685
spec 36665 36566 36666
spec 36686 51 36687
subst 36621 36629 36623 36683 36688
subst 36621 36623 36613 36627 36689
refl 36617
law 36691
subst 36620 36616 36613 36690 36692
+ 36583 1
+ 5 36684
= 36694 36695
spec 22 36567 15532
spec 36696 51 36697
subst 36612 36617 36614 36693 36698
subst 36612 36614 36604 36615 36699
refl 36608
law 36701
subst 36611 36607 36604 36700 36702
+ 36584 1
+ 5 36694
= 36704 36705
spec 22 36568 15532
spec 36706 51 36707
subst 36603 36608 36605 36703 36708
subst 36603 36605 36595 36606 36709
refl 36599
law 36711
subst 36602 36598 36595 36710 36712
+ 36585 1
+ 5 36704
= 36714 36715
spec 22 36569 15532
spec 36716 51 36717
subst 36594 36599 36596 36713 36718
subst 36594 36596 36571 36597 36719
refl 36590
law 36721
subst 36593 36589 36571 36720 36722
+ 36586 1
+ 51 36714
= 36724 36725
spec 11406 36570 11407
spec 36726 51 36727
subst 36588 36590 36572 36723 36728
s 36571
= 1 36587
+ 36571 0
s 36732
+ 36586 0
s 36734
= 36735 208
add0 36571
law 36737
refl 36733
law 36739
subst 36736 36732 36571 36738 36740
addS 36571 0
law 36742
subst 36588 36733 36730 36741 36743
refl 36579
law 36745
subst 36731 36579 36730 36744 36746
= 36576 208
= 36575 1
* 246 29559
+ 5 454
+ 5 36751
+ 51 36752
* 4464 36753
= 36754 1
+ 1 36566
+ 29559 36756
+ 5 36581
+ 36753 36758
= 36759 1
+ 29558 36756
+ 51 36761
+ 36752 36758
+ 51 36763
= 36764 246
= 36763 1
+ 29557 36756
+ 1 36767
+ 36751 36758
+ 5 36769
= 36770 8
= 36769 1
+ 28252 36756
+ 1 36773
+ 454 36758
+ 5 36775
= 36776 8
spec 29648 36566 29654
refl 36774
law 36779
subst 36777 36773 36568 36778 36780
+ 36751 1
= 36782 29647
spec 22 28252 15532
spec 36783 36756 36784
subst 36772 36774 36569 36781 36785
refl 36768
law 36787
subst 36771 36767 36569 36786 36788
+ 36752 1
+ 5 36782
= 36790 36791
spec 22 29557 15532
spec 36792 36756 36793
subst 36766 36768 36570 36789 36794
refl 36762
law 36796
subst 36765 36761 36570 36795 36797
+ 36753 1
+ 51 36790
= 36799 36800
spec 11406 29558 11407
spec 36801 36756 36802
subst 36760 36762 36571 36798 36803
* 51 29559
* 1 29559
+ 36805 36806
* 51 36753
* 5 36753
+ 36808 36809
= 36810 1
+ 29559 36806
+ 36753 36809
= 36813 36799
= 36809 1
* 1 29558
+ 52 36816
* 5 36752
+ 10956 36818
= 36819 1
+ 1 36816
+ 5 36818
= 36822 8
= 36818 1
* 1 29557
+ 28252 36825
* 5 36751
+ 454 36827
= 36828 1002
* 5 8
+ 454 59
= 36830 36831
spec 73 1 16196
spec 36832 28252 36833
refl 36826
law 36835
subst 36829 36825 36565 36834 36836
spec 36832 29557 36833
subst 36824 36826 36566 36837 36838
refl 36821
law 36840
subst 36823 36816 36566 36839 36841
+ 1 36818
= 36819 36843
refl 36817
law 36845
subst 36844 52 1 11009 36846
subst 36820 36821 36756 36842 36847
spec 16195 29558 16197
subst 36815 36817 36756 36848 36849
refl 36812
law 36851
subst 36814 36806 36756 36850 36852
+ 1 36809
= 36810 36854
= 36808 1
* 51 29558
+ 982 36857
* 51 36752
+ 982 36859
= 36860 1
+ 51 36857
+ 51 36859
= 36863 246
= 36859 1
* 51 29557
+ 55 36866
* 51 36751
+ 247 36868
= 36869 1
+ 1 36866
+ 5 36868
= 36872 8
= 36868 1
* 51 28252
+ 55 36875
* 51 454
+ 247 36877
= 36878 1
+ 1 36875
+ 5 36877
= 36881 8
spec 56 28252 3458
refl 36880
law 36884
subst 36882 36875 28252 36883 36885
+ 1 36877
= 36878 36887
refl 36876
law 36889
subst 36888 55 1 22244 36890
subst 36879 36880 29557 36886 36891
spec 8571 28252 23457
subst 36874 36876 29557 36892 36893
refl 36871
law 36895
subst 36873 36866 29557 36894 36896
+ 1 36868
= 36869 36898
refl 36867
law 36900
subst 36899 55 1 22244 36901
subst 36870 36871 29558 36897 36902
spec 8571 29557 23457
subst 36865 36867 29558 36903 36904
refl 36862
law 36906
subst 36864 36857 29558 36905 36907
+ 1 36859
= 36860 36909
refl 36858
law 36911
subst 36910 982 51 8556 36912
subst 36861 36862 29559 36908 36913
spec 8568 29558 8574
subst 36856 36858 29559 36914 36915
refl 36807
law 36917
subst 36855 36805 29559 36916 36918
subst 36811 36812 36757 36853 36919
spec 4467 29559 14672
subst 36755 36807 36757 36920 36921
subst 36755 36757 36571 36804 36922
* 246 28680
* 4464 996
= 36925 4465
refl 36924
law 36927
subst 36926 28680 29559 29622 36928
* 1 996
= 36575 36930
refl 36573
law 36932
subst 36931 208 246 11219 36933
subst 36749 36924 36750 36929 36934
subst 36749 36750 36571 36923 36935
refl 36574
law 36937
subst 36748 36573 36571 36936 36938
subst 36578 36730 36579 36747 36939
subst 36578 36579 36572 36729 36940
subst 36577 36574 36572 36941 36938
+ 51 29557
* 11401 36943
+ 51 36751
* 17142 36945
= 36946 1
+ 1 36756
+ 51 36948
+ 36943 36949
+ 5 36758
+ 51 36951
+ 36945 36952
= 36953 1
+ 29557 36949
+ 51 36955
+ 36751 36952
+ 51 36957
= 36958 246
= 36957 1
+ 28252 36949
+ 1 36961
+ 454 36952
+ 5 36963
= 36964 8
= 36963 1
+ 28252 36948
+ 51 36967
+ 454 36951
+ 51 36969
= 36970 246
= 36969 1
spec 29648 36756 29654
subst 36972 36774 36569 36781 36973
refl 36968
law 36975
subst 36971 36967 36569 36974 36976
spec 36625 36948 36626
subst 36966 36968 36595 36977 36978
refl 36962
law 36980
subst 36965 36961 36595 36979 36981
spec 36783 36949 36784
subst 36960 36962 36596 36982 36983
subst 36960 36596 36571 36597 36984
refl 36956
law 36986
subst 36959 36955 36571 36985 36987
+ 36945 1
+ 51 36782
= 36989 36990
spec 11406 29557 11407
spec 36991 36949 36992
subst 36954 36956 36572 36988 36993
* 51 36943
* 246 36943
+ 36995 36996
* 51 36945
* 4464 36945
+ 36998 36999
= 37000 1
+ 36943 36996
+ 36945 36999
= 37003 36989
= 36999 1
+ 1 36565
+ 36943 37006
+ 5 36580
+ 36945 37008
= 37009 1
+ 29557 37006
+ 51 37011
+ 36751 37008
+ 51 37013
= 37014 246
= 37013 1
+ 28252 37006
+ 1 37017
+ 454 37008
+ 5 37019
= 37020 8
spec 29648 36565 29654
refl 37018
law 37023
subst 37021 37017 36756 37022 37024
spec 36783 37006 36784
subst 37016 37018 36948 37025 37026
refl 37012
law 37028
subst 37015 37011 36948 37027 37029
spec 36991 37006 36992
subst 37010 37012 36949 37030 37031
* 1 36943
+ 36995 37033
* 5 36945
+ 36998 37035
= 37036 1
+ 36943 37033
+ 36945 37035
= 37039 36989
= 37035 1
+ 52 36825
+ 10956 36827
= 37043 1
+ 1 36825
+ 5 36827
= 37046 8
refl 37045
law 37048
subst 37047 36825 36565 36834 37049
+ 1 36827
= 37043 37051
refl 37042
law 37053
subst 37052 52 1 11009 37054
subst 37044 37045 37006 37050 37055
spec 16195 29557 16197
subst 37041 37042 37006 37056 37057
refl 37038
law 37059
subst 37040 37033 37006 37058 37060
+ 1 37035
= 37036 37062
= 36998 1
+ 982 36866
+ 982 36868
= 37066 1
+ 51 36866
+ 51 36868
= 37069 246
refl 37068
law 37071
subst 37070 36866 29557 36894 37072
= 37066 36898
refl 37065
law 37075
subst 37074 982 51 8556 37076
subst 37067 37068 36943 37073 37077
spec 8568 29557 8574
subst 37064 37065 36943 37078 37079
refl 37034
law 37081
subst 37063 36995 36943 37080 37082
subst 37037 37038 37007 37061 37083
spec 4467 36943 14672
subst 37005 37034 37007 37084 37085
subst 37005 37007 36949 37032 37086
refl 37002
law 37088
subst 37004 36996 36949 37087 37089
+ 1 36999
= 37000 37091
refl 36997
law 37093
subst 37092 36995 36943 37080 37094
subst 37001 37002 36950 37090 37095
* 17142 1
+ 55 4465
= 37097 37098
spec 4468 246 4469
spec 37099 36943 37100
subst 36947 36997 36950 37096 37101
subst 36947 36950 36572 36994 37102
* 208 1
s 37104
* 11401 37105
* 17142 36562
= 37107 37097
= 36562 1
+ 29557 51
+ 36751 51
= 37111 1
+ 1 29624
spec 15520 28252 15522
+ 1 29669
+ 5 29671
= 37116 8
refl 37115
law 37118
subst 37117 29669 29624 29670 37119
spec 36783 51 36784
subst 37112 37115 37113 37120 37121
subst 37112 37113 36943 37114 37122
s 29557
= 1 37111
+ 29557 0
s 37126
+ 36751 0
s 37128
= 37129 208
add0 29557
law 37131
refl 37127
law 37133
subst 37130 37126 29557 37132 37134
addS 29557 0
law 37136
subst 37112 37127 37124 37135 37137
refl 37110
law 37139
subst 37125 37110 37124 37138 37140
= 36562 208
= 36561 1
* 246 1
* 4464 5
= 37145 1
+ 55 28252
+ 247 454
= 37148 29577
refl 37147
law 37150
subst 37149 55 1 22244 37151
spec 4467 1 14672
subst 37146 37147 29557 37152 37153
= 36561 64
refl 37104
law 37156
subst 37155 208 246 11219 37157
subst 37143 37144 29557 37154 37158
refl 37105
law 37160
subst 37142 37104 29557 37159 37161
subst 37109 37124 37110 37141 37162
subst 37109 37110 36943 37123 37163
refl 37106
law 37165
subst 37108 37105 36943 37164 37166
* 1 36562
= 36563 37168
* 17131 37105
refl 37170
law 37171
subst 37169 17131 11401 17217 37172
subst 36564 37106 36944 37167 37173
subst 36564 36944 36572 37103 37174
subst 36564 36572 36574 36942 37175
subst 36560 208 5 27984 37176
mp 36554 36555 37177
intro 37178
mp 36551 3458 37179
intro 37180
gen 37181
mp 211 27977 37182
intro 37183
dne 37184
intro 37185
gen 37186
mp 462 36545 37187
intro 37188
spec 213 1 3458
mp 207 37190 27839
intro 37191
gen 37192
mp 453 37189 37193
intro 37194
imp 440 89
all 37196
= 32292 17
imp 37198 89
all 37199
imp 37200 89
imp 37201 89
imp 726 37202
imp 37203 89
imp 37204 89
all 37205
imp 37206 89
spec 430 14721 3458
spec 37207 17 37208
imp 734 89
all 37210
imp 37211 89
spec 37210 1 3458
imp 32299 734
* 496 1
+ 37215 5
= 37216 281
imp 37217 89
all 37218
imp 37219 89
imp 37220 89
imp 29876 37221
imp 37222 89
imp 37223 29885
all 37224
= 433 629
imp 37226 89
all 37227
imp 37228 89
imp 37229 89
imp 271 37230
imp 37231 89
= 629 273
imp 37233 89
all 37234
imp 37235 89
imp 37236 89
imp 271 37237
imp 37238 89
imp 37232 37239
all 37240
all 37241
spec 444 127 3458
spec 37242 17 37243
spec 37225 5 37244
spec 37214 1 37245
mp 440 37246 3458
mp 280 37213 37247
intro 37248
mp 37212 3458 37249
intro 37250
gen 37251
mp 37197 37209 37252
intro 37253
dne 37254
gen 37255
gen 37256
gen 37257
mp 451 37195 37258
intro 37259
mp 439 3458 32438
intro 37261
dne 37262
mp 271 3458 37263
mp 437 3458 3458
intro 37265
intro 37266
mp 439 3458 37267
intro 37268
dne 37269
spec 575 1 3458
= 1 32451
subst 37272 433 142 3458 32459
subst 3863 433 273 32460 37273
mp 274 37271 37274
intro 37275
mp 577 3458 37276
intro 37277
gen 37278
mp 436 37270 37279
intro 37280
dne 37281
mp 277 37264 37282
intro 37283
intro 37284
gen 37285
gen 37286
gen 37287
gen 37288
mp 445 37260 37289
intro 37290
= 419 183
imp 37292 89
all 37293
imp 37294 89
imp 37295 89
imp 417 37296
imp 37297 89
imp 37298 89
all 37299
imp 37300 89
imp 429 37301
all 37302
= 27985 0
imp 37304 89
all 37305
imp 37306 89
imp 37307 89
imp 4609 37308
imp 37309 89
imp 37310 89
all 37311
imp 37312 89
ind 429
+ 58 0
= 37315 0
imp 37316 89
all 37317
imp 37318 89
imp 37319 89
imp 350 37320
imp 37321 89
spec 37311 0 3458
mp 350 3458 35879
* 208 0
+ 37325 0
= 37326 0
spec 37317 0 3458
* 6 0
+ 37329 0
= 37330 1
mul0 208
law 37332
add0 37325
law 37334
subst 37331 37325 0 37333 37335
mp 37327 37328 37336
intro 37337
mp 37319 37324 37338
intro 37339
mp 37322 37323 37340
intro 37341
mp 37313 37314 37342
+ 681 5
= 37344 413
imp 37345 89
all 37346
imp 37347 89
imp 37348 89
imp 20101 37349
imp 37350 89
imp 37351 89
all 37352
imp 37353 89
mp 423 3458 3458
intro 37355
intro 37356
mp 425 3458 37357
intro 37358
dne 37359
+ 32489 5
= 37361 671
imp 37362 89
all 37363
imp 37364 89
imp 37365 89
imp 28011 37366
imp 37367 89
imp 37368 89
all 37369
imp 37370 89
= 6 413
imp 37372 89
= 17569 671
imp 37374 89
all 37375
imp 37376 89
+ 681 183
= 37378 413
imp 37379 89
all 37380
imp 37381 89
imp 37382 89
imp 37377 37383
imp 37384 89
spec 37369 6 3458
imp 13986 89
imp 37387 17590
imp 4637 37388
spec 225 6 3458
spec 37389 413 37390
mp 31661 37391 3458
mp 37373 37392 3458
mp 37377 3458 37393
+ 418 6
= 37395 183
spec 37380 1 3458
+ 678 183
= 37398 1
s 419
s 32481
= 37401 208
refl 37400
law 37403
subst 37402 419 17 3458 37404
addS 418 5
law 37406
subst 37399 37400 183 37405 37407
mp 37396 37397 37408
intro 37409
mp 37382 37394 37410
intro 37411
mp 37385 37386 37412
intro 37413
mp 37371 3458 37414
intro 37415
+ 681 0
= 37417 413
imp 37418 89
all 37419
imp 37420 89
imp 37421 89
imp 24543 37422
imp 37423 89
spec 37369 0 3458
spec 350 127 3458
mp 24543 3458 37426
* 413 208
+ 37428 0
= 37429 183
spec 37419 208 3458
+ 32896 0
= 37432 1
+ 418 413
= 32743 1
+ 64 1
+ 64 183
= 37436 37437
= 1 671
subst 13960 6 413 3458 13962
refl 413
law 37441
subst 37439 413 6 37440 37442
+ 58 6
refl 37444
law 37445
subst 37438 6 413 37443 37446
subst 37435 37395 183 37408 37447
mulS 413 1
law 37449
add0 37428
law 37451
subst 37433 37428 37434 37450 37452
subst 37433 37434 183 37448 37453
mp 37430 37431 37454
intro 37455
mp 37421 37427 37456
intro 37457
mp 37424 37425 37458
intro 37459
mp 37371 3458 37460
intro 37461
mp 37373 37416 37462
intro 37463
dne 37464
mp 37371 3458 37465
intro 37466
gen 37467
mp 422 37360 37468
intro 37469
dne 37470
intro 37471
mp 425 3458 32635
intro 37473
dne 37474
mp 417 37472 37475
mp 37354 3458 37476
intro 37477
gen 37478
mp 428 3458 37479
intro 37480
dne 37481
intro 37482
gen 37483
mp 37303 37343 37484
gen 37485
mp 431 37291 37486
intro 37487
imp 29494 398
imp 359 37489
all 37490
imp 37491 402
imp 37492 89
imp 37493 89
imp 359 37494
imp 37495 89
imp 37496 89
all 37497
imp 37498 89
imp 410 37499
all 37500
imp 1344 398
imp 359 37502
all 37503
imp 37504 215
imp 37505 89
imp 37506 89
imp 359 37507
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
ind 410
= 59 183
imp 37514 89
all 37515
imp 37516 89
imp 1344 37517
imp 359 37518
all 37519
imp 117 89
imp 37520 37521
imp 37522 89
imp 37523 89
imp 350 37524
imp 37525 89
spec 37510 208 3458
= 246 0
imp 37528 89
all 37529
imp 37530 89
spec 196 0 3458
spec 3511 1 3512
spec 3510 0 37533
mp 359 37534 3458
mp 1344 37535 3458
mp 37531 37532 37536
intro 37537
dne 37538
intro 37539
intro 37540
gen 37541
mp 37520 3458 37542
mp 117 37543 6557
intro 37544
mp 37523 37324 37545
intro 37546
mp 37526 37527 37547
intro 37548
mp 37512 37513 37549
= 8 671
imp 37551 89
all 37552
imp 37553 89
imp 37554 398
imp 359 37555
all 37556
imp 37557 28516
imp 37558 89
imp 37559 89
imp 359 37560
imp 37561 89
imp 37562 89
all 37563
imp 37564 89
* 5 183
= 246 37566
imp 37567 89
all 37568
imp 37569 89
* 17 413
= 59 37571
imp 37572 89
all 37573
imp 37574 89
imp 29494 37575
imp 359 37576
all 37577
= 128 37566
imp 37579 89
all 37580
imp 37581 89
imp 37582 89
imp 37578 37583
imp 37584 89
imp 37585 89
imp 37570 37586
imp 37587 89
spec 37563 29616 3458
spec 366 1 3458
spec 365 6 37590
mp 359 37591 3458
spec 350 5 3458
mp 27858 37592 37593
mp 37570 3458 37594
imp 13960 89
spec 19371 183 19373
imp 478 289
imp 359 37598
spec 37599 1 3458
mp 359 37600 3458
spec 381 17 20102
spec 224 183 28786
mp 29494 37603 3458
mp 37596 37604 3458
mp 417 37602 37605
mp 394 37601 37606
mp 398 37597 37607
mp 37575 3458 37608
intro 37609
= 64 37566
spec 37573 5 3458
= 3768 37571
subst 1056 1 183 3458 4427
* 1 413
= 418 37615
spec 66 183 3458
spec 37616 5 37617
subst 37613 183 1 37614 37618
mp 37611 37612 37619
intro 37620
mp 37575 3458 37621
intro 37622
mp 37596 37610 37623
intro 37624
dne 37625
intro 37626
intro 37627
gen 37628
mp 37578 3458 37629
= 8 37566
imp 37631 89
all 37632
imp 37633 89
spec 28853 1 28854
spec 26178 29616 37635
mp 136 37636 3458
spec 389 1 3458
spec 388 6 37638
mp 27858 37639 37593
mp 37634 37637 37640
mp 37582 37630 37641
intro 37642
mp 37585 37595 37643
intro 37644
mp 37588 37589 37645
intro 37646
intro 37647
mp 136 3458 3458
intro 37649
intro 37650
mp 403 3458 37651
intro 37652
dne 37653
mp 136 37648 37654
intro 37655
mp 401 3458 3458
intro 37657
intro 37658
mp 403 3458 37659
intro 37660
dne 37661
mp 401 37656 37662
intro 37663
mp 404 3458 3458
intro 37665
intro 37666
mp 406 3458 37667
intro 37668
dne 37669
mp 404 37664 37670
intro 37671
mp 406 3458 31627
intro 37673
dne 37674
mp 359 37672 37675
intro 37676
mp 407 37677 3458
mp 37565 3458 37678
intro 37679
gen 37680
mp 409 3458 37681
intro 37682
dne 37683
intro 37684
gen 37685
mp 37501 37550 37686
gen 37687
mp 412 37488 37688
intro 37689
+ 19386 1
= 37691 69
imp 37692 89
all 37693
imp 37694 89
= 25 19386
imp 37696 89
all 37697
imp 37698 89
= 128 4498
imp 37700 89
all 37701
imp 37702 89
+ 4498 1
= 37704 5
imp 37705 89
all 37706
imp 37707 89
imp 37708 136
imp 37703 37709
spec 26179 10956 26180
spec 37710 59 37711
= 5 10956
spec 9347 10956 9348
= 1 19386
refl 10956
law 37716
subst 37715 10956 5 10957 37717
mp 37713 37714 37718
mp 37699 37712 37719
= 37704 163
imp 37721 89
all 37722
imp 37723 89
imp 359 37724
imp 3775 37725
= 162 1377
imp 37727 89
all 37728
imp 37729 89
imp 123 37730
imp 9928 37731
all 37732
spec 28510 5 28511
spec 37733 51 37734
spec 37726 1 37735
mp 5600 37736 20012
mp 359 37737 3458
mp 37695 37720 37738
intro 37739
gen 37740
gen 37741
mp 390 37690 37742
intro 37743
+ 3697 1
= 37745 11201
imp 37746 89
all 37747
imp 37748 89
= 9824 18
imp 37750 89
all 37751
imp 37752 89
imp 37753 9494
all 37754
spec 181 5 3458
spec 37755 1 37756
spec 179 51 37757
= 184 11201
imp 37759 89
all 37760
imp 37761 89
= 37745 183
imp 37763 89
all 37764
imp 37765 89
+ 3702 1
= 37767 413
imp 37768 89
all 37769
imp 37770 89
= 37767 5
imp 37772 89
all 37773
imp 37774 89
imp 4637 37775
imp 37771 37776
+ 9808 1
= 37778 17
imp 37779 89
all 37780
imp 37781 89
= 37778 5
imp 37783 89
all 37784
imp 37785 89
imp 123 37786
imp 37782 37787
all 37788
spec 140 11201 3458
spec 37789 6 37790
spec 37777 10245 37791
= 11201 6
imp 13991 37775
spec 125 11201 3458
spec 37794 6 37795
subst 13960 6 4464 14002 13962
subst 13991 4464 6 37797 13989
mp 37793 37796 37798
mp 37766 37792 37799
= 7 11201
imp 37801 89
all 37802
imp 37803 89
spec 28360 10245 28361
mp 188 37805 3458
= 208 10245
spec 6560 10245 6561
subst 11202 10245 246 11200 11217
subst 6559 246 10245 37809 11219
mp 37807 37808 37810
mp 37804 37806 37811
mp 37762 37800 37812
mp 37749 37758 37813
intro 37814
gen 37815
gen 37816
mp 383 37744 37817
intro 37818
= 1379 463
imp 37820 89
all 37821
imp 37822 89
* 127 64
= 37824 69
spec 37821 64 3458
* 142 5555
= 37827 1
* 368 5
* 1377 17
= 37830 3768
refl 37829
law 37832
subst 37831 368 17 3458 37833
= 1 37830
spec 19929 5 19930
subst 37835 37829 37824 37836 37833
subst 37828 37829 69 37834 37837
mp 37825 37826 37838
intro 37839
mp 37823 3458 37840
intro 37841
gen 37842
mp 371 3458 37843
intro 37844
dne 37845
intro 37846
gen 37847
gen 37848
gen 37849
mp 380 37819 37850
intro 37851
+ 982 1
= 37853 69
imp 37854 89
all 37855
imp 37856 89
= 37853 5
imp 37858 89
all 37859
imp 37860 89
imp 37861 359
imp 986 37862
spec 3511 982 3512
spec 37863 59 37864
= 51 982
spec 8929 982 8930
mp 37866 37867 29729
mp 986 37865 37868
= 37853 163
imp 37870 89
all 37871
imp 37872 89
imp 359 37873
imp 604 37874
= 33165 1377
imp 37876 89
all 37877
imp 37878 89
imp 123 37879
imp 474 37880
all 37881
spec 33180 5 33181
spec 37882 51 37883
spec 37875 1 37884
mp 355 37885 3458
mp 359 37886 3458
mp 37857 37869 37887
intro 37888
intro 37889
gen 37890
gen 37891
mp 367 37852 37892
intro 37893
gen 27864
mp 351 37894 37895
intro 37896
= 0 254
imp 37898 89
all 37899
imp 37900 89
imp 37901 89
imp 252 37902
imp 37903 89
= 0 304
imp 37905 89
all 37906
imp 37907 89
imp 37908 89
imp 302 37909
imp 37910 89
imp 2518 37911
= 0 318
imp 37913 89
all 37914
imp 37915 89
imp 37916 89
imp 317 37917
imp 37918 89
imp 8850 37919
imp 37920 89
imp 37912 37921
imp 37922 89
imp 31689 37923
imp 265 37924
all 37925
all 37926
imp 37904 89
imp 37927 37928
imp 37929 89
imp 37930 89
imp 37904 37931
imp 37932 89
imp 37933 89
all 37934
imp 37935 89
spec 343 0 3458
* 51 0
s 37938
= 246 37939
imp 37940 89
all 37941
imp 37942 89
* 1 37939
+ 37944 0
= 0 37945
imp 37946 89
all 37947
imp 37948 89
imp 37949 89
imp 37943 37950
imp 37951 89
* 183 0
s 37953
= 7 37954
imp 37955 89
all 37956
imp 37957 89
* 1 37954
+ 37959 5
= 0 37960
imp 37961 89
all 37962
imp 37963 89
imp 37964 89
imp 37958 37965
imp 37966 89
* 296 0
s 37968
= 295 37969
imp 37970 89
all 37971
imp 37972 89
* 1 37969
+ 37974 6
= 0 37975
imp 37976 89
all 37977
imp 37978 89
imp 37979 89
imp 37973 37980
imp 37981 89
imp 897 37982
= 7 37969
imp 37984 89
all 37985
imp 37986 89
+ 37974 5
= 0 37988
imp 37989 89
all 37990
imp 37991 89
imp 37992 89
imp 37987 37993
imp 37994 89
imp 898 37995
imp 37996 89
imp 37983 37997
imp 37998 89
imp 37967 37999
imp 265 38000
all 38001
all 38002
imp 37952 89
imp 38003 38004
imp 38005 89
imp 38006 89
imp 37952 38007
imp 38008 89
spec 37934 0 3458
= 4476 37939
spec 37941 0 3458
= 1 37939
= 37939 208
mul0 51
law 38015
refl 37939
law 38017
subst 38014 37938 0 38016 38018
subst 38013 37939 51 38019 38018
subst 29725 51 37939 38020 4480
mp 38011 38012 38021
intro 38022
mp 37943 3458 38023
* 0 37939
+ 38025 0
= 0 38026
spec 37947 0 3458
= 1 38026
= 38026 1
= 38026 11204
= 38025 1
* 0 51
spec 49 51 3458
= 38025 48
refl 38025
law 38036
subst 38035 37939 51 38019 38037
subst 38032 38033 0 38034 38038
refl 38026
law 38040
subst 38031 38025 0 38039 38041
subst 38030 10833 0 10838 38042
subst 38029 38026 0 38043 38041
mp 38027 38028 38044
intro 38045
mp 37949 38024 38046
intro 38047
mp 37952 3458 38048
mp 38003 3458 31712
mp 37952 38050 38048
intro 38051
mp 38006 38049 38052
intro 38053
mp 38009 38010 38054
intro 38055
mp 37936 37937 38056
intro 38057
gen 38058
mp 346 37897 38059
intro 38060
= 236 235
= 235 19799
imp 38063 20153
imp 22380 38064
= 19799 236
imp 38066 1420
imp 9494 38067
all 38068
spec 241 5 3458
spec 38069 17 38070
spec 38065 1 38071
mp 490 38072 28520
= 1 16126
refl 235
law 38075
subst 38074 235 236 3458 38076
mp 38062 38073 38077
subst 1189 5 17 38078 4577
mp 37 3458 38079
intro 38080
= 19799 235
imp 38082 3552
imp 147 38083
* 142 208
= 38085 236
imp 38086 25017
imp 10001 38087
all 38088
spec 241 17 3458
spec 38089 5 38090
spec 38084 1 38091
mp 132 38092 3458
mp 237 38093 3458
mp 37 3458 38094
intro 38095
mp 28515 38081 38096
intro 38097
dne 38098
intro 38099
gen 38100
gen 38101
gen 38102
mp 245 38061 38103
intro 38104
= 29616 0
= 142 143
= 1 26398
refl 3707
law 38109
subst 38108 3707 127 25525 38110
subst 38107 0 1 8087 38111
subst 3553 128 17 3458 38112
intro 38113
= 37436 0
= 5556 0
imp 38116 206
spec 233 64 3458
spec 38117 1 38118
+ 5555 5
= 38120 1
= 1 37566
mulS 1 5
law 38123
refl 29616
law 38125
subst 38122 29616 37436 38124 38126
subst 38121 29616 0 3458 38127
mp 38115 38119 38128
mp 206 38114 38129
intro 38130
+ 16126 29616
+ 16126 0
= 38132 38133
+ 1 37566
= 38135 11204
= 37566 0
imp 38136 38137
+ 1 37571
= 38139 13
= 37571 5
imp 38140 38141
all 38142
spec 46 29616 3458
spec 38143 0 38144
spec 38138 16126 38145
* 142 183
+ 38147 37566
= 38148 1
* 128 6
* 9823 183
= 38151 1
* 17 6
* 127 183
= 38154 1
+ 38147 0
= 1 38156
add0 16126
law 38158
refl 38133
law 38160
subst 38157 38133 16126 38159 38161
= 1 38147
refl 16126
law 38164
subst 38163 16126 38153 3458 38165
subst 38155 16126 38133 38162 38166
= 38151 16128
refl 38150
law 38169
subst 38168 128 17 3458 38170
subst 38152 38153 38133 38167 38171
+ 3733 127
+ 64 38173
+ 1 38174
= 1 38151
* 3698 4464
* 15515 3694
= 38178 1
+ 16142 38173
+ 16144 1
= 38181 16257
spec 22 64 15532
spec 38182 38173 38183
* 127 4464
+ 16177 38185
* 142 3694
+ 16180 38187
= 38188 1
+ 16142 38185
+ 16144 38187
= 38191 38181
= 38187 1
spec 10077 3733 10078
+ 4498 163
+ 4500 161
= 38196 1
+ 127 163
+ 142 161
= 38199 143
refl 38198
law 38201
subst 38200 163 3733 17223 38202
= 38196 29271
refl 38195
law 38205
subst 38204 4498 127 4429 38206
subst 38197 38198 14655 38203 38207
spec 4517 5 4523
subst 38193 38195 14655 38208 38209
subst 38193 14655 38173 38194 38210
refl 38190
law 38212
subst 38192 38185 38173 38211 38213
+ 1 38187
= 38188 38215
refl 38186
law 38217
subst 38216 16177 16142 16199 38218
subst 38189 38190 38180 38214 38219
* 15515 1
+ 59 1379
= 38221 38222
spec 79 127 33673
spec 38223 4464 38224
subst 38179 38186 38180 38220 38225
subst 38179 38180 38175 38184 38226
* 3698 6
* 15515 183
= 38229 38221
refl 38228
law 38231
subst 38230 6 4464 14002 38232
subst 38168 128 3698 15502 38170
subst 38152 38228 38177 38233 38234
subst 38152 38177 38175 38227 38235
subst 38176 38150 38175 38236 38170
+ 38173 16142
+ 2265 142
+ 38239 16144
= 38240 1
+ 64 127
+ 1 38242
+ 3733 38243
+ 5555 142
+ 5 38245
+ 2265 38246
= 38247 1
+ 3733 38242
+ 1 38249
+ 2265 38245
+ 5 38251
= 38252 8
+ 2265 5556
+ 5555 3747
= 38254 38255
spec 17168 64 17169
spec 38256 127 38257
refl 38250
law 38259
subst 38253 38249 38174 38258 38260
spec 17168 1 17169
spec 35408 38242 38262
subst 38248 38250 38175 38261 38263
+ 127 16142
+ 3733 38265
+ 142 16144
+ 2265 38267
= 38268 3747
= 38267 1
+ 127 64
+ 1 38271
+ 142 5555
+ 5 38273
= 38274 8
spec 10077 64 10078
refl 38272
law 38277
subst 38275 38271 38242 38276 38278
spec 9803 64 33980
subst 38270 38272 38243 38279 38280
refl 38266
law 38282
subst 38269 38265 38243 38281 38283
+ 38239 1
+ 2265 143
= 38285 38286
+ 2911 5
+ 38288 1
= 38289 17165
all 38290
spec 23 3733 3458
spec 38291 127 38292
spec 38287 16142 38293
subst 38241 38266 38244 38284 38294
subst 38241 38244 38175 38264 38295
+ 38173 29616
+ 38239 37566
= 38298 38285
= 37566 1
= 37566 59
subst 38301 6 4464 14002 38126
subst 38300 16177 16142 16199 38302
refl 38297
law 38304
subst 38299 29616 16142 38303 38305
= 38148 38135
= 38147 1
= 38147 1379
subst 38309 6 4464 14002 38165
subst 38308 38185 38173 38211 38310
refl 38132
law 38312
subst 38307 16126 38173 38311 38313
subst 38149 38297 38238 38306 38314
subst 38149 38238 38175 38296 38315
subst 38149 38175 38150 38237 38316
subst 38149 38150 38133 38172 38317
mp 38134 38146 38318
mp 38106 38131 38319
mp 3552 3458 38320
intro 38321
gen 38322
mp 131 3458 38323
intro 38324
dne 38325
intro 38326
intro 38327
gen 38328
gen 38329
gen 38330
mp 242 38105 38331
intro 38332
= 18969 0
= 208 0
imp 38334 38335
imp 232 38336
all 38337
= 11204 0
imp 38339 23159
ind 232
mp 38340 38341 23172
= 9 0
nz 8
law 38344
addS 5 1
law 38346
subst 18971 18969 9 38347 18975
subst 18968 18969 0 3458 38348
mp 38343 38345 38349
intro 38350
dne 38351
intro 38352
intro 38353
gen 38354
mp 38338 38342 38355
gen 38356
mp 234 38333 38357
intro 38358
spec 21789 1 21790
spec 4639 5 38360
spec 30448 1 30449
mp 123 38362 3458
mp 202 38363 3458
mp 201 38361 38364
mp 219 38365 3458
mp 26123 26124 38366
intro 38367
dne 38368
intro 38369
intro 38370
gen 38371
gen 38372
mp 230 38359 38373
intro 38374
mp 207 37190 3458
spec 1079 1 3458
+ 671 5
= 38378 1
= 1 148
refl 150
law 38381
subst 38380 150 17 3458 38382
subst 1263 17 150 38383 3562
= 38378 143
+ 9859 1
+ 9796 5
= 38387 1
+ 9796 1
= 38389 10084
spec 11406 127 11407
spec 38390 1 38391
subst 38388 9799 15494 15505 38392
= 38378 13
refl 775
law 38395
subst 38394 413 9859 29298 38396
subst 38379 38386 15494 38393 38397
subst 38379 15494 15491 15513 38398
subst 38385 208 5 27984 38399
subst 38379 150 17 38384 38400
mp 4630 38377 38401
intro 38402
mp 1081 3458 38403
intro 38404
gen 38405
mp 211 38376 38406
intro 38407
dne 38408
mp 4633 3458 38409
intro 38410
= 127 128
subst 38412 0 1 8087 15080
subst 21512 25 5 3458 38413
mp 37 3458 38414
intro 38415
dne 38416
mp 4633 3458 38417
intro 38418
mp 207 38411 38419
intro 38420
dne 38421
mp 4633 3458 38422
intro 38423
gen 38424
mp 122 3458 38425
intro 38426
dne 38427
intro 38428
intro 38429
gen 38430
gen 38431
mp 226 38375 38432
intro 38433
= 8 183
imp 38435 89
all 38436
imp 38437 89
imp 990 38438
all 38439
imp 221 38440
all 38441
imp 112 89
imp 38443 1344
all 38444
ind 221
mp 112 3458 3483
intro 38447
dne 38448
intro 38449
gen 38450
mp 38445 38446 38451
spec 189 17 10058
spec 28517 1 3458
imp 745 27055
spec 190 17 3458
spec 38455 1 38456
mp 136 38457 3458
subst 3644 208 5 27984 38458
mp 4633 3458 38459
intro 38460
mp 402 38454 38461
mp 394 38453 38462
subst 37554 208 5 27984 38463
mp 20021 3458 38464
intro 38465
gen 38466
mp 211 38376 38467
intro 38468
dne 38469
mp 38438 3458 38470
intro 38471
spec 112 6 3458
subst 29494 0 1 8087 38473
mp 38438 3458 38474
intro 38475
mp 207 38472 38476
intro 38477
dne 38478
intro 38479
gen 38480
intro 38481
gen 38482
mp 38442 38452 38483
mp 222 38434 38484
intro 38485
imp 38335 89
= 6 208
imp 38488 89
all 38489
imp 38490 89
imp 38487 38491
imp 213 38492
all 38493
imp 23159 89
= 0 208
imp 38496 89
all 38497
imp 38498 89
imp 38495 38499
ind 213
mp 23159 3458 3568
intro 38502
dne 38503
intro 38504
mp 38500 38501 38505
spec 38489 1 3458
mp 10029 38507 10032
intro 38508
intro 38509
intro 38510
gen 38511
mp 38494 38506 38512
mp 214 38486 38513
intro 38514
mp 201 38361 3458
spec 124 5 8256
mp 1056 38517 25499
mp 219 38516 38518
mp 26123 26124 38519
intro 38520
intro 38521
gen 38522
gen 38523
mp 205 38515 38524
intro 38525
nz 1
law 38527
= 18969 9434
= 16312 11204
imp 38530 17609
+ 1 183
= 38532 13
= 183 5
imp 38533 38534
all 38535
spec 46 208 3458
spec 38536 0 38537
spec 38531 5 38538
subst 35886 5 9434 9442 3458
subst 18972 16246 7 35896 18977
subst 18972 7 9434 38540 38541
mp 38529 38539 38542
mp 38335 38528 38543
mp 89 3458 38544
intro 38545
gen 38546
mp 194 3458 38547
intro 38548
dne 38549
intro 38550
gen 38551
mp 197 38526 38552
intro 38553
spec 27084 1 3458
+ 413 5
= 38556 208
subst 1189 5 25 22849 4577
= 38556 1
+ 51 42
s 25
s 150
= 1 38562
= 38562 1
+ 42 51
+ 1520 51
= 38566 1
+ 1 3694
spec 15520 17 15522
+ 1 3697
+ 5 3702
= 38571 8
refl 38570
law 38573
subst 38572 3697 3694 3701 38574
= 26125 16160
spec 22 17 15532
spec 38576 51 38577
subst 38567 38570 38568 38575 38578
subst 38567 38568 38560 38569 38579
s 42
= 1 38566
+ 42 0
s 38583
+ 1520 0
s 38585
= 38586 208
add0 42
law 38588
refl 38584
law 38590
subst 38587 38583 42 38589 38591
addS 42 0
law 38593
subst 38567 38584 38581 38592 38594
refl 38565
law 38596
subst 38582 38565 38581 38595 38597
= 38562 208
refl 38561
law 38600
subst 38599 25 42 25703 38601
subst 38564 38581 38565 38598 38602
subst 38564 38565 38560 38580 38603
subst 38563 38561 38560 38604 38601
+ 9859 5
= 38606 1
+ 51 150
= 38608 246
refl 16171
law 38610
subst 38609 25 42 25703 38611
= 38386 9799
spec 11406 17 11407
spec 38613 1 38614
subst 38607 16171 38560 38612 38615
= 38556 13
refl 184
law 38618
subst 38617 183 3694 3729 38619
subst 38559 16170 38560 38616 38620
subst 38559 38560 38561 38605 38621
subst 38557 25 5 38558 38622
mp 185 38555 38623
intro 38624
mp 27086 3458 38625
intro 38626
gen 38627
mp 122 3458 38628
intro 38629
dne 38630
intro 38631
gen 38632
gen 38633
mp 191 38554 38634
intro 38635
spec 145 1 3458
+ 128 5
= 38638 18
= 9824 128
= 9823 127
imp 38640 38641
= 26235 8
= 9078 5
imp 38643 38644
all 38645
spec 40 128 3458
spec 38646 17 38647
spec 38642 5 38648
+ 9823 17
= 38650 1
+ 1 1520
+ 148 5
= 1 38653
= 38653 1
+ 1458 5
= 38656 1
+ 5 3698
spec 32 127 16164
+ 17 9823
= 38660 25
refl 16160
law 38662
subst 38661 128 3698 15502 38663
+ 17 143
= 26134 38665
spec 24077 127 24078
spec 38666 1 38667
subst 38657 16160 38658 38664 38668
subst 38657 38658 38652 38659 38669
= 38653 13
refl 174
law 38672
subst 38671 150 1520 25984 38673
subst 38655 26125 38652 38670 38674
subst 38654 174 38652 38675 38673
+ 3698 5
+ 15515 17
= 38678 1
+ 1 150
+ 5 148
= 38681 8
refl 38680
law 38683
subst 38682 150 1520 25984 38684
spec 15531 5 15533
subst 38679 38680 38652 38685 38686
= 38650 42
refl 38638
law 38689
subst 38688 128 3698 15502 38690
subst 38651 38677 38652 38687 38691
subst 38651 38652 174 38676 38692
subst 38651 174 18 3458 38693
mp 38639 38649 38694
mp 129 38637 38695
intro 38696
mp 147 3458 38697
intro 38698
gen 38699
mp 177 3458 38700
intro 38701
dne 38702
intro 38703
gen 38704
gen 38705
gen 38706
mp 182 38636 38707
intro 38708
= 29202 161
imp 38710 89
all 38711
imp 38712 89
= 29214 13145
imp 38714 89
all 38715
imp 38716 89
+ 3733 1379
+ 13145 38718
= 38719 161
spec 38715 38718 3458
+ 2265 64
+ 12528 38722
= 38723 3487
= 1 9943
refl 586
law 38726
subst 38725 586 142 3458 38727
subst 6860 142 586 38728 7167
* 9943 5
+ 2265 38730
+ 12528 38731
* 9943 1
= 38732 38733
= 1 9823
subst 38735 128 17 3458 15378
subst 1263 17 128 38736 3562
= 38732 1
+ 3733 2911
+ 4989 38739
+ 64 38740
* 586 128
* 9943 9823
= 1 38743
= 38743 1
* 26037 3698
+ 17 281
* 38747 15515
= 38748 1
+ 64 3733
+ 4989 2911
+ 38750 38751
+ 5555 2265
+ 20928 4951
+ 38753 38754
= 38755 1
+ 3733 38751
+ 64 38757
+ 2265 38754
+ 5555 38759
= 38760 5556
+ 2265 26528
+ 20928 3747
= 38762 38763
spec 17168 4989 17169
spec 38764 2911 38765
refl 38758
law 38767
subst 38761 38757 38740 38766 38768
+ 38753 1
= 38770 38255
spec 16300 3733 16301
spec 38771 38751 38772
subst 38756 38758 38741 38769 38773
* 5 3698
* 479 3698
+ 38775 38776
* 17 15515
* 281 15515
+ 38778 38779
= 38780 1
+ 38750 38776
+ 38753 38779
= 38783 38770
= 38779 1
+ 1462 13145
+ 1617 12528
= 38787 1
+ 4989 13145
+ 20928 12528
= 38790 26528
refl 38789
law 38792
subst 38791 13145 2911 13148 38793
+ 1 12528
= 38787 38795
refl 38786
law 38797
subst 38796 1462 4989 13210 38798
subst 38788 38789 38751 38794 38799
spec 27662 1 27663
spec 15754 127 38801
subst 38785 38786 38751 38800 38802
refl 38782
law 38804
subst 38784 38776 38751 38803 38805
+ 1 38779
= 38780 38807
= 38778 1
+ 59 3733
+ 69 2265
= 38811 17155
refl 38810
law 38813
subst 38812 59 64 7924 38814
spec 23328 1 23329
spec 72 127 38816
subst 38809 38810 38750 38815 38817
refl 38777
law 38819
subst 38808 38775 38750 38818 38820
subst 38781 38782 38752 38806 38821
* 38747 1
+ 70 1619
= 38823 38824
* 150 1
+ 368 59
= 38826 38827
all 38828
spec 80 5 3458
spec 38829 479 38830
spec 38825 3698 38831
subst 38749 38777 38752 38822 38832
subst 38749 38752 38741 38774 38833
* 26037 128
* 38747 9823
= 38836 38823
refl 38835
law 38838
subst 38837 128 3698 15502 38839
* 1 9823
= 38743 38841
spec 25771 5 25772
refl 38742
law 38844
subst 38842 586 26037 38843 38845
subst 38745 38835 38746 38840 38846
subst 38745 38746 38741 38834 38847
subst 38744 38742 38741 38848 38845
+ 4989 3733
+ 64 38850
+ 2911 38851
+ 20928 2265
+ 5555 38853
+ 4951 38854
= 38855 1
+ 2911 38850
+ 64 38857
+ 4951 38853
+ 5555 38859
= 38860 5556
= 38859 1
+ 2911 3733
+ 4989 38863
+ 4951 2265
+ 20928 38865
= 38866 26528
+ 1 4951
= 5601 38868
spec 15 2911 3458
spec 38869 3733 38870
refl 38864
law 38872
subst 38867 38863 38739 38871 38873
+ 4951 26528
+ 20928 5601
= 38875 38876
+ 2900 8
+ 2900 1
+ 5 38879
= 38878 38880
all 38881
spec 34 2911 3458
spec 38882 4989 38883
spec 38877 3733 38884
subst 38862 38864 38740 38874 38885
refl 38858
law 38887
subst 38861 38857 38740 38886 38888
+ 4951 5556
+ 5555 5601
= 38890 38891
spec 38882 64 38883
spec 38892 38850 38893
subst 38856 38858 38741 38889 38894
* 586 1
+ 3733 38896
+ 2911 38897
+ 4951 38731
= 38899 5601
= 38731 1
+ 64 4989
+ 3733 38902
+ 5555 20928
+ 2265 38904
= 38905 1
+ 3733 4989
+ 64 38907
+ 2265 20928
+ 5555 38909
= 38910 5556
spec 17156 4989 17157
refl 38908
law 38913
subst 38911 38907 38850 38912 38914
spec 38256 4989 38257
subst 38906 38908 38851 38915 38916
= 38731 3747
= 38730 1
* 26037 1
* 38747 5
= 38921 1
+ 59 1462
+ 69 1617
= 38924 1
+ 64 1462
+ 5555 1617
= 38927 5556
refl 38926
law 38929
subst 38928 1462 4989 13210 38930
= 38924 27633
refl 38923
law 38933
subst 38932 59 64 7924 38934
subst 38925 38926 38902 38931 38935
spec 38825 1 38831
subst 38922 38923 38902 38936 38937
= 38730 64
refl 38896
law 38940
subst 38939 586 26037 38843 38941
subst 38919 38920 38902 38938 38942
refl 38897
law 38944
subst 38918 38896 38902 38943 38945
subst 38901 38903 38851 38917 38946
refl 38898
law 38948
subst 38900 38897 38851 38947 38949
+ 1 38731
= 38732 38951
+ 13145 38897
refl 38953
law 38954
subst 38952 13145 2911 13148 38955
subst 38738 38898 38852 38950 38956
subst 38738 38852 38741 38895 38957
subst 38738 38741 38742 38849 38958
subst 38734 128 17 38737 38959
subst 38724 586 142 38729 38960
mp 38720 38721 38961
intro 38962
mp 38717 3458 38963
intro 38964
gen 38965
mp 131 3458 38966
intro 38967
dne 38968
mp 38713 3458 38969
intro 38970
gen 38971
mp 146 3458 38972
intro 38973
dne 38974
intro 38975
intro 38976
gen 38977
gen 38978
gen 38979
gen 38980
mp 173 38709 38981
intro 38982
+ 2862 1
= 38984 148
imp 38985 89
all 38986
imp 38987 89
+ 2865 1
= 38989 2862
imp 38990 89
all 38991
imp 38992 89
+ 2862 8
= 38994 148
spec 38991 8 3458
+ 2865 18
= 38997 3698
= 38997 9944
= 38997 1
+ 5 9793
+ 1 39001
+ 586 128
+ 9943 9823
= 1 39004
= 39004 1
+ 26037 3698
+ 38747 15515
= 39008 1
+ 1 9793
+ 5 39010
spec 32 9793 16164
+ 479 3698
+ 5 39013
+ 281 15515
+ 17 39015
= 39016 25
= 39015 1
+ 1 2862
+ 5 2865
= 39020 8
spec 25771 127 25772
refl 39019
law 39023
subst 39021 2862 9793 39022 39024
+ 629 8
+ 5 9953
= 39026 39027
all 39028
spec 34 479 3458
spec 39029 1 39030
spec 9874 127 39031
subst 39018 39019 39010 39025 39032
refl 39014
law 39034
subst 39017 39013 39010 39033 39035
+ 38747 1
+ 17 9872
= 39037 39038
spec 24077 479 24078
spec 39039 3698 39040
subst 39009 39014 39011 39036 39041
subst 39009 39011 39002 39012 39042
+ 26037 128
+ 38747 9823
= 39045 39037
refl 39044
law 39047
subst 39046 128 3698 15502 39048
+ 1 9823
= 39004 39050
refl 39003
law 39052
subst 39051 586 26037 38843 39053
subst 39006 39044 39007 39049 39054
subst 39006 39007 39002 39043 39055
subst 39005 39003 39002 39056 39053
+ 9793 13
+ 26495 14163
= 39059 1
+ 1 26037
+ 127 39061
+ 5 38747
+ 142 39063
= 39064 1
+ 127 26037
+ 1 39066
+ 142 38747
+ 5 39068
= 39069 8
+ 142 25
= 39071 38665
spec 10089 5 10090
spec 39072 479 39073
refl 39067
law 39075
subst 39070 39066 39001 39074 39076
spec 9803 26037 33980
subst 39065 39067 39002 39077 39078
+ 479 13
+ 127 39080
+ 281 14163
+ 142 39082
= 39083 143
= 39082 1
+ 1 586
+ 5 9943
= 39087 8
refl 39086
law 39089
subst 39088 586 26037 38843 39090
spec 9874 5 39031
subst 39085 39086 39061 39091 39092
refl 39081
law 39094
subst 39084 39080 39061 39093 39095
+ 26495 1
+ 142 9872
= 39097 39098
= 27435 10086
all 39100
spec 23 127 3458
spec 39101 479 39102
spec 39099 13 39103
subst 39060 39081 39062 39096 39104
subst 39060 39062 39002 39079 39105
+ 9793 8
+ 26495 18
= 39108 39097
refl 39107
law 39110
subst 39109 8 13 16282 39111
+ 1 18
= 38997 39113
refl 38994
law 39115
subst 39114 2862 9793 39022 39116
subst 39000 39107 39058 39112 39117
subst 39000 39058 39002 39106 39118
subst 39000 39002 39003 39057 39119
subst 38999 128 17 38737 39120
subst 38998 586 142 38729 39121
mp 38995 38996 39122
intro 39123
mp 38993 3458 39124
intro 39125
gen 39126
mp 131 3458 39127
intro 39128
dne 39129
mp 38988 3458 39130
intro 39131
gen 39132
mp 146 3458 39133
intro 39134
dne 39135
intro 39136
intro 39137
gen 39138
gen 39139
gen 39140
gen 39141
mp 160 38983 39142
intro 39143
= 9801 17
spec 27072 8 3458
+ 479 18
= 39147 1
= 39147 13
= 1 9078
subst 39150 9823 127 3458 31314
subst 2948 127 9823 39151 3872
+ 1 15515
+ 9078 5
= 1 39154
= 39154 1
+ 26146 5
= 39157 1
+ 5 10076
spec 32 142 16164
+ 17 586
= 39161 25
spec 9814 1 9815
refl 9802
law 39164
subst 39162 143 10076 39163 39165
+ 17 9073
= 26147 39167
spec 24077 142 24078
spec 39168 1 39169
subst 39158 9802 39159 39166 39170
subst 39158 39159 39153 39160 39171
= 39154 13
spec 9814 5 9815
refl 9824
law 39175
subst 39173 9823 15515 39174 39176
subst 39156 15530 39153 39172 39177
subst 39155 9824 39153 39178 39176
+ 142 13
+ 479 14163
= 39181 1
+ 5 9078
= 39183 8
refl 39050
law 39185
subst 39184 9823 15515 39174 39186
spec 9875 1 9876
spec 10088 5 39188
subst 39182 39050 39153 39187 39189
= 39147 9073
refl 9801
law 39192
subst 39191 8 13 16282 39193
subst 39148 39180 39153 39190 39194
subst 39148 39153 9824 39179 39195
subst 39149 9823 127 39152 39196
subst 39148 128 17 38737 39197
mp 39145 39146 39198
intro 39199
mp 27074 3458 39200
intro 39201
gen 39202
mp 131 3458 39203
intro 39204
dne 39205
mp 9494 3458 39206
intro 39207
gen 39208
mp 131 3458 39209
intro 39210
dne 39211
intro 39212
intro 39213
gen 39214
gen 39215
gen 39216
mp 141 39144 39217
intro 39218
spec 121 0 3458
= 3705 1
subst 39221 5 1 3458 9439
mp 23165 39220 39222
intro 39223
intro 39224
gen 39225
gen 39226
mp 126 39219 39227
intro 39228
= 10245 208
spec 115 51 3458
subst 2094 208 246 11219 10032
subst 11203 246 208 39232 11200
mp 39230 39231 39233
intro 39234
gen 39235
mp 118 39229 39236
intro 39237
spec 110 1 3458
mp 3 39239 15999
intro 39240
gen 39241
mp 113 39238 39242
intro 39243
= 11204 1
spec 105 0 3458
mp 39245 39246 11209
intro 39247
gen 39248
mp 108 39244 39249
intro 39250
= 10251 0
spec 100 0 3458
mul0 1
law 39254
mp 39252 39253 39255
intro 39256
gen 39257
mp 103 39251 39258
intro 39259
spec 95 1 3458
mp 56 39261 22244
intro 39262
gen 39263
mp 98 39260 39264
intro 39265
spec 90 51 3458
mp 53 39267 11009
intro 39268
gen 39269
mp 93 39266 39270
intro 39271
* 69 208
* 17 236
= 39273 39274
imp 84 39275
all 39276
* 59 0
* 5 10251
= 39278 39279
ind 84
* 69 0
= 39282 1
= 15960 70
= 1 15959
refl 10251
law 39286
subst 39285 10251 0 39255 39287
subst 39284 0 10251 39288 15965
subst 3477 15959 39279 39289 15966
mul0 59
law 39291
subst 39283 0 39279 39290 39292
mp 39280 39281 39293
* 463 6
= 39295 1
+ 82 69
* 463 5
+ 39298 463
= 39299 1
+ 83 69
+ 36487 463
= 39302 1
+ 59 5
* 17 39304
+ 69 17
* 127 39306
= 39307 368
= 1 38153
mulS 5 1
law 39310
refl 236
law 39312
subst 39309 236 39304 39311 39313
refl 39305
law 39315
subst 39308 39304 236 39314 39316
= 1 39307
* 127 1216
+ 36487 368
= 39319 39320
spec 34360 59 34361
spec 39321 5 39322
subst 39318 39305 39301 39323 39316
subst 39303 39305 39274 39317 39324
= 39299 35703
refl 39297
law 39327
subst 39326 82 83 3458 39328
subst 39300 39301 39274 39325 39329
mulS 69 1
law 39331
subst 39296 39297 39274 39330 39332
intro 39333
gen 39334
mp 39277 39294 39335
gen 39336
gen 39337
mp 87 39272 39338
intro 39339
* 1493 5
= 39341 1
* 1 18
* 5 1493
= 39344 1
+ 3768 64
+ 3733 5555
= 39347 1
+ 70 64
+ 163 5555
= 39350 3624
spec 66 1 3458
spec 65 5 39352
refl 39349
law 39354
subst 39351 64 59 39353 39355
= 39347 14730
spec 65 17 39352
refl 39346
law 39359
subst 39357 3768 70 39358 39360
subst 39348 39349 77 39356 39361
* 5 128
+ 3733 59
= 39363 39364
spec 73 17 16196
spec 39365 5 39366
subst 39345 39346 77 39362 39367
* 1493 1
* 1 1493
= 39369 39370
spec 66 18 3458
spec 39371 1 39372
subst 39342 39343 77 39368 39373
gen 39374
gen 39375
gen 39376
mp 81 39340 39377
intro 39378
* 17 18969
+ 69 235
= 39380 39381
imp 72 39382
all 39383
* 5 11204
+ 59 15959
= 39385 39386
ind 72
* 17 9434
= 39389 1
+ 59 0
+ 69 0
= 39392 1216
refl 39391
law 39394
subst 39393 0 15959 15966 39395
= 1 39392
add0 59
law 39398
subst 39397 39391 59 39399 39395
subst 7966 39391 39386 39396 39400
= 39389 70
refl 39385
law 39403
subst 39402 11204 1 11209 39404
subst 39390 59 39386 39401 39405
mp 39387 39388 39406
* 127 18970
= 39408 1
* 17 9
* 127 18957
= 39411 1
+ 68 17
* 127 18
+ 39414 127
= 39415 1
+ 71 17
+ 463 163
+ 39418 127
= 39419 1
+ 70 17
+ 69 39421
+ 163 127
+ 463 39423
= 39424 1236
mulS 17 1
law 39426
subst 38074 235 39421 39427 38076
refl 39422
law 39429
subst 39425 39421 235 39428 39430
+ 39418 1
+ 463 3624
= 39432 39433
+ 26935 1
+ 1405 8
= 39435 39436
all 39437
spec 23 69 3458
spec 39438 70 39439
spec 39434 17 39440
subst 39420 39422 39381 39431 39441
= 39415 3698
refl 39413
law 39444
subst 39443 68 71 3458 39445
subst 39416 39417 39381 39442 39446
mulS 17 8
law 39448
subst 39412 39413 39381 39447 39449
= 39408 368
refl 39380
law 39452
subst 39451 18969 9 38347 39453
subst 39409 39410 39381 39450 39454
intro 39455
gen 39456
mp 39384 39407 39457
gen 39458
gen 39459
mp 75 39379 39460
intro 39461
= 236 14721
imp 65 39463
all 39464
= 10251 48
ind 65
= 15959 1
subst 39468 0 48 14622 39255
mp 39466 39467 39469
= 38153 1
= 39306 1
spec 62 1 3458
spec 61 5 39473
subst 14724 14721 14723 39474 14740
= 39306 42
refl 39304
law 39477
subst 39476 59 64 3458 39478
subst 39472 14723 14721 39475 39479
subst 39471 39304 14721 39480 39311
intro 39481
gen 39482
mp 39465 39470 39483
gen 39484
mp 67 39462 39485
intro 39486
* 6 208
+ 236 208
= 39488 39489
imp 61 39490
all 39491
+ 10251 0
= 37325 39493
ind 61
= 37329 1
= 1 24918
add0 10251
law 39498
refl 39493
law 39500
subst 39497 39493 10251 39499 39501
subst 3477 10251 39493 39502 39288
subst 39496 0 39493 39503 37333
mp 39494 39495 39504
* 183 6
= 39506 1
+ 27098 183
= 39508 1
+ 60 6
+ 69 5
+ 39511 183
= 39512 1
+ 60 5
s 39514
+ 39511 17
s 39516
= 39517 1
+ 39304 1
s 39519
+ 39306 5
s 39521
= 39522 1
+ 39304 208
+ 39306 6
= 39525 16312
refl 39524
law 39527
subst 39526 39304 236 39314 39528
= 1 39525
addS 39304 1
law 39531
subst 39530 39524 39520 39532 39528
subst 39523 39524 39489 39529 39533
= 39517 208
+ 39511 1
+ 1216 5
= 39536 39537
+ 556 1
+ 1236 5
= 39539 39540
all 39541
spec 29 59 3458
spec 39542 1 39543
spec 39538 5 39544
refl 39515
law 39546
subst 39535 39514 39519 39545 39547
subst 39518 39520 39489 39534 39548
addS 60 5
law 39550
subst 39513 39515 39489 39549 39551
= 39508 38532
subst 39553 58 60 3458 37446
subst 39509 39510 39489 39552 39554
mulS 6 1
law 39556
subst 39507 37444 39489 39555 39557
intro 39558
gen 39559
mp 39492 39505 39560
gen 39561
mp 63 39487 39562
intro 39563
* 51 208
= 39565 208
imp 56 39566
all 39567
= 37938 0
ind 56
mp 39569 39570 38016
* 51 6
= 39572 1
+ 55 51
+ 247 51
= 39575 1
+ 55 0
s 39577
+ 247 0
s 39579
= 39580 1
subst 22243 55 1 3458 22246
= 39580 208
add0 55
law 39584
refl 39578
law 39586
subst 39583 39577 55 39585 39587
subst 39581 22236 208 39582 39588
addS 55 0
law 39590
subst 39576 39578 208 39589 39591
mulS 51 1
law 39593
subst 39573 39574 208 39592 39594
intro 39595
gen 39596
mp 39568 39571 39597
mp 57 39564 39598
intro 39599
= 10956 1
+ 10251 1
+ 15959 5
= 39603 1
= 39603 13
refl 39602
law 39606
subst 39605 10251 0 39255 39607
subst 39604 2 1 15999 39608
mulS 1 0
law 39610
subst 39601 39602 1 39609 39611
gen 39612
mp 54 39600 39613
intro 39614
* 0 208
= 39616 0
imp 49 39617
all 39618
= 976 0
ind 49
mp 39620 39621 29715
* 0 6
= 39623 1
+ 48 0
+ 1568 0
= 39626 1
add0 48
law 39628
subst 39627 48 0 3458 39629
mulS 0 1
law 39631
subst 39624 39625 0 39630 39632
intro 39633
gen 39634
mp 39619 39622 39635
mp 50 39615 39636
intro 39637
= 128 25
imp 39639 3552
= 143 8
imp 39641 25017
all 39642
spec 40 17 3458
spec 39643 5 39644
spec 39640 1 39645
spec 14 5 11199
subst 13957 13 8 39647 3458
subst 26268 42 8 39648 25703
mp 36 39646 39649
intro 39650
gen 39651
gen 39652
gen 39653
mp 47 39638 39654
intro 39655
+ 17 208
= 39657 18969
imp 39658 37
imp 38 39659
all 39660
= 9434 11204
imp 39662 119
ind 38
subst 39221 11204 1 11209 3458
subst 1421 9434 1 39665 9442
intro 39666
mp 39663 39664 39667
= 38561 9
inj 25 8
law 39670
+ 127 6
= 39672 1
subst 39673 18969 9 38347 3458
= 1 39672
addS 17 1
law 39676
refl 39657
law 39678
subst 39675 39657 38561 39677 39679
subst 38564 39657 9 39674 39680
mp 39669 39671 39681
mp 36 3458 39682
intro 39683
intro 39684
gen 39685
mp 39661 39668 39686
gen 39687
gen 39688
mp 41 39656 39689
intro 39690
+ 127 18
= 39692 1
+ 1493 5
= 39694 1
= 1510 34222
spec 24077 17 24078
spec 39696 1 39697
= 39694 13
refl 19
law 39700
subst 39699 18 14163 26106 39701
subst 39695 18152 31 39698 39702
= 1 39694
+ 1493 1
= 39705 34221
spec 9826 5 9827
spec 39706 1 39707
subst 39704 19 20 39708 39701
subst 39693 19 31 39703 39709
gen 39710
gen 39711
gen 39712
mp 35 39691 39713
intro 39714
+ 17 13
+ 150 17
= 1 39717
spec 9826 1 9827
spec 24076 5 39719
refl 26
law 39721
subst 39718 26 39716 39720 39722
= 39692 128
refl 20
law 39725
subst 39724 8 13 16282 39726
subst 39693 39716 26 39723 39727
subst 39695 20 26 39728 39708
gen 39729
gen 39730
gen 39731
mp 30 39715 39732
intro 39733
+ 18 208
+ 17 18969
= 39735 39736
imp 21 39737
all 39738
+ 8 0
+ 5 11204
= 39740 39741
ind 21
+ 18 0
= 39744 1
refl 11204
law 39746
subst 9435 11204 1 11209 39747
subst 18790 1 11204 39748 16002
add0 8
law 39750
subst 39745 8 39741 39749 39751
mp 39742 39743 39752
+ 1493 6
= 39754 1
s 19
s 39694
= 39757 1
s 20
s 39692
= 39760 1
+ 17 9
+ 127 18957
= 39763 128
refl 39762
law 39765
subst 39764 9 18969 38348 39766
= 1 39763
addS 17 8
law 39769
subst 39768 39762 39759 39770 39766
subst 39761 39762 39736 39767 39771
= 39757 208
refl 39756
law 39774
subst 39773 19 20 3458 39775
subst 39758 39759 39736 39772 39776
addS 18 1
law 39778
subst 39755 39756 39736 39777 39779
intro 39780
gen 39781
mp 39739 39753 39782
gen 39783
gen 39784
mp 24 39734 39785
intro 39786
= 18969 18129
imp 14 39788
all 39789
= 11204 2
ind 14
= 1 8282
refl 2
law 39794
subst 39793 2 1 15999 39795
subst 23165 1 2 39796 11209
mp 39791 39792 39797
spec 11 1 3458
spec 10 5 39799
subst 18131 18129 18074 39800 18137
subst 18979 8 13 3458 18981
subst 18968 18074 18129 39801 39802
subst 18972 9 18129 39803 38347
intro 39804
gen 39805
mp 39790 39798 39806
gen 39807
mp 16 39787 39808
intro 39809
+ 6 208
s 18969
= 39811 39812
imp 10 39813
all 39814
+ 208 0
= 39816 11205
ind 10
+ 6 0
= 39819 1
subst 38488 1 11204 39748 10032
add0 208
law 39822
subst 39820 208 11205 39821 39823
mp 39817 39818 39824
+ 183 6
= 39826 1
s 7
s 35884
= 39829 1
s 9
s 18957
= 39832 208
refl 39831
law 39834
subst 39833 9 18969 38348 39835
= 39829 208
refl 39828
law 39838
subst 39837 7 9 3458 39839
subst 39830 39831 39812 39836 39840
addS 6 1
law 39842
subst 39827 39828 39812 39841 39843
intro 39844
gen 39845
mp 39815 39825 39846
gen 39847
mp 12 39810 39848
intro 39849
+ 0 208
= 39851 208
imp 3 39852
all 39853
= 10833 0
ind 3
mp 39855 39856 10838
+ 0 6
= 39858 1
s 2
s 8282
= 39861 208
refl 39860
law 39863
subst 39862 2 1 3458 39864
addS 0 1
law 39866
subst 39859 39860 208 39865 39867
intro 39868
gen 39869
mp 39854 39857 39870
mp 4 39850 39871"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 14
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 11
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 5
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 6
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 7
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 6
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part26.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 14 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 6 result17
    (link Peanis.Theory.pa target part17.rest 11 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 5 result21
    (link Peanis.Theory.pa target part21.rest 6 result22
    (link Peanis.Theory.pa target part22.rest 7 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 6 result25
    (link Peanis.Theory.pa target part25.rest 1 result26 bodyOk)))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))) → (((n0 = n1) → False) → (((Nat.succ (Nat.succ 0)) * n0) = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))) → (((n0 = n1) → False) → (((Nat.succ (Nat.succ 0)) * n0) = n1)))))) :=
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
