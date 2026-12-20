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
* 0 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
= 0 2
imp 20 21
all 22
v n2
= 3 24
imp 25 6
all 26
imp 27 6
s 24
+ 29 2
z
s 31
+ 0 32
* 33 33
= 30 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 28 39
imp 40 6
imp 23 41
imp 41 23
imp 43 6
imp 42 44
imp 45 6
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 102 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 102 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 98 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 102 177
all 178
all 179
imp 168 98
imp 102 181
all 182
all 183
* 0 0
+ 185 1
= 186 0
imp 187 83
all 188
imp 189 83
+ 51 1
* 51 51
= 191 192
imp 193 83
all 194
imp 195 83
imp 196 83
imp 190 197
imp 198 83
= 7 17
imp 200 83
all 201
imp 202 83
imp 164 203
all 204
all 205
imp 176 83
imp 207 168
all 208
all 209
* 5 5
s 211
+ 212 1
* 6 6
= 213 214
imp 215 83
all 216
imp 217 83
all 218
+ 211 1
= 220 211
imp 221 83
all 222
imp 223 83
imp 218 83
imp 224 225
imp 226 83
all 227
= 220 17
imp 229 83
all 230
imp 231 83
= 141 214
imp 233 83
all 234
imp 235 83
imp 236 83
imp 232 237
imp 238 83
s 106
= 220 240
imp 241 83
all 242
imp 243 83
s 240
+ 245 1
= 246 214
imp 247 83
all 248
imp 249 83
imp 250 83
imp 244 251
imp 252 83
imp 253 83
all 254
imp 255 83
imp 239 256
all 257
all 258
imp 239 83
all 260
imp 261 83
all 262
* 17 17
+ 264 1
= 265 106
imp 266 83
all 267
imp 268 83
= 220 106
imp 270 83
all 271
imp 272 83
+ 240 1
= 274 214
imp 275 83
all 276
imp 277 83
imp 278 83
imp 273 279
imp 280 83
imp 281 102
imp 269 282
all 283
all 284
all 285
* 140 140
= 274 287
imp 288 83
all 289
imp 290 83
imp 291 83
imp 269 292
imp 293 83
imp 281 98
imp 294 295
all 296
all 297
all 298
+ 5 51
* 300 300
= 141 301
imp 302 83
all 303
imp 304 83
imp 305 83
imp 232 306
imp 307 83
all 295
imp 308 309
imp 309 308
hyp
imp 281 83
all 313
spec 262 5 312
= 220 121
imp 316 83
all 317
imp 318 83
s 121
+ 320 1
= 321 214
imp 322 83
all 323
imp 324 83
imp 325 83
imp 319 326
imp 327 83
= 1 17
= 17 1
imp 328 330
spec 331 1 312
mp 281 332 312
refl 5
law 334
subst 329 5 1 333 335
subst 328 1 5 336 312
mp 294 312 337
intro 338
gen 339
mp 314 315 340
intro 341
dne 342
mp 232 312 312
intro 344
intro 345
mp 238 343 346
intro 347
dne 348
mp 232 312 349
= 274 5
imp 351 83
all 352
imp 353 83
* 157 157
+ 1 51
* 356 356
= 214 1
* 1 1
+ 1 359
+ 1 360
+ 51 361
= 1 301
= 301 1
* 191 191
+ 51 5
* 366 366
= 367 1
+ 191 360
+ 366 1
+ 51 8
= 370 371
all 372
spec 23 51 312
spec 373 1 374
spec 372 360 375
* 51 191
* 1 191
+ 377 378
* 51 366
* 5 366
+ 380 381
= 382 1
+ 191 378
+ 366 381
= 385 370
= 381 1
+ 52 359
* 5 51
+ 389 211
+ 1 211
= 390 391
spec 53 1 312
refl 388
law 394
subst 392 52 1 393 395
* 5 191
+ 389 59
= 397 398
spec 74 1 312
spec 73 51 400
spec 399 1 401
subst 387 388 360 396 402
refl 384
law 404
subst 386 378 360 403 405
+ 1 381
= 382 407
= 380 1
+ 192 55
* 51 5
+ 192 411
= 412 1
+ 51 55
+ 51 411
= 415 191
spec 56 1 312
refl 414
law 418
subst 416 55 1 417 419
+ 1 411
= 412 421
spec 56 51 312
refl 410
law 424
subst 422 192 51 423 425
subst 413 414 191 420 426
= 377 410
* 51 8
+ 411 55
= 429 430
all 431
spec 74 51 312
spec 432 51 433
spec 428 1 434
subst 409 410 191 427 435
refl 379
law 437
subst 408 377 191 436 438
subst 383 384 369 406 439
* 366 1
+ 55 59
= 441 442
all 443
spec 80 51 312
spec 444 1 445
spec 443 191 446
subst 368 379 369 440 447
subst 368 369 362 376 448
* 191 356
* 366 300
= 451 441
spec 15 1 312
spec 14 51 453
refl 450
law 455
subst 452 356 191 454 456
* 1 300
= 301 458
refl 357
law 460
subst 459 356 191 454 461
subst 364 450 365 457 462
subst 364 365 362 449 463
subst 363 357 362 464 461
* 191 157
* 366 6
= 467 441
= 6 1
= 1 300
= 300 1
+ 1 0
s 472
+ 5 0
s 474
= 475 157
add0 1
law 477
refl 473
law 479
subst 476 472 1 478 480
addS 1 0
law 482
subst 471 473 157 481 483
refl 356
law 485
subst 470 356 157 484 486
subst 469 356 191 454 487
refl 466
law 489
subst 468 157 191 488 490
* 1 6
= 214 492
refl 355
law 494
subst 493 157 191 488 495
subst 358 466 365 491 496
subst 358 365 362 449 497
subst 358 362 357 465 498
mp 236 312 312
intro 500
intro 501
mp 238 343 502
intro 503
dne 504
subst 354 355 357 499 505
mp 305 350 506
intro 507
intro 508
mp 311 312 509
* 106 106
+ 511 1
= 512 121
imp 513 83
all 514
imp 515 83
* 240 240
= 321 517
imp 518 83
all 519
imp 520 83
imp 521 83
imp 516 522
imp 523 83
imp 524 331
v n5
= 265 526
imp 527 83
all 528
imp 529 83
s 526
+ 531 1
= 532 287
imp 533 83
all 534
imp 535 83
imp 536 83
imp 530 537
imp 538 83
= 220 526
imp 540 83
all 541
imp 542 83
= 532 214
imp 544 83
all 545
imp 546 83
imp 547 83
imp 543 548
imp 549 83
imp 550 98
imp 539 551
all 552
spec 298 17 312
spec 553 5 554
spec 525 1 555
+ 17 51
* 557 557
= 274 558
imp 559 83
all 560
imp 561 83
imp 562 83
imp 269 563
mp 269 312 312
intro 565
intro 566
mp 564 312 567
intro 568
dne 569
mp 269 312 570
= 321 5
imp 572 83
all 573
imp 574 83
= 558 1
+ 5 211
+ 5 577
+ 51 578
= 1 287
= 287 1
+ 51 17
* 582 582
= 583 1
+ 366 577
+ 582 1
+ 51 25
= 586 587
spec 373 5 374
spec 588 577 589
* 51 582
* 17 582
+ 591 592
= 593 1
+ 582 592
= 595 586
= 592 1
* 17 51
+ 598 264
+ 1 264
= 599 600
spec 53 5 312
refl 390
law 603
subst 601 389 5 602 604
* 17 191
+ 598 70
= 606 607
* 106 8
* 106 1
+ 129 610
= 609 611
all 612
spec 74 5 312
spec 613 51 614
spec 608 5 615
subst 597 390 577 605 616
refl 385
law 618
subst 596 381 577 617 619
+ 1 592
= 593 621
= 591 1
* 51 17
+ 192 624
= 625 1
+ 51 624
= 627 191
spec 56 5 312
refl 415
law 630
subst 628 411 5 629 631
+ 1 624
= 625 633
refl 412
law 635
subst 634 192 51 423 636
subst 626 415 366 632 637
spec 428 5 434
subst 623 412 366 638 639
refl 382
law 641
subst 622 380 366 640 642
subst 594 385 585 620 643
* 582 1
+ 55 70
= 645 646
spec 444 5 445
spec 647 366 648
subst 584 382 585 644 649
subst 584 585 579 590 650
* 582 140
= 652 645
= 140 1
= 25 42
spec 15 5 312
spec 655 51 656
= 1 557
= 557 1
+ 17 0
s 660
= 661 157
add0 5
law 663
refl 475
law 665
subst 662 474 5 664 666
addS 5 0
law 668
subst 659 475 6 667 669
refl 300
law 671
subst 658 300 6 670 672
subst 654 300 366 657 673
refl 467
law 675
subst 653 6 366 674 676
* 1 140
= 287 678
refl 214
law 680
subst 679 6 366 674 681
subst 581 467 367 677 682
subst 581 367 579 651 683
subst 580 214 579 684 681
* 582 557
= 686 645
refl 451
law 688
subst 687 300 366 657 689
* 1 557
= 558 691
refl 301
law 693
subst 692 300 366 657 694
subst 576 451 367 690 695
subst 576 367 579 651 696
subst 576 579 214 685 697
mp 562 312 312
intro 699
intro 700
mp 564 312 701
intro 702
dne 703
subst 575 301 214 698 704
mp 291 571 705
intro 706
mp 294 556 707
mp 281 708 312
intro 709
gen 710
intro 711
mp 310 510 712
intro 713
gen 714
gen 715
intro 716
= 8 106
imp 718 83
all 719
imp 720 83
imp 721 330
imp 115 722
spec 183 5 312
spec 723 1 724
imp 328 115
imp 516 726
imp 550 102
imp 530 728
all 729
spec 285 17 312
spec 730 5 731
spec 727 1 732
mp 293 312 567
intro 734
dne 735
mp 269 733 736
mp 281 737 312
mp 102 725 738
= 265 121
imp 740 83
all 741
imp 742 83
imp 328 102
imp 743 744
spec 730 1 731
spec 745 5 746
mp 273 312 312
intro 748
intro 749
mp 280 312 750
intro 751
dne 752
mp 273 747 753
mp 294 754 312
mp 168 739 755
intro 756
intro 757
gen 758
gen 759
gen 760
mp 299 717 761
intro 762
imp 203 83
spec 209 1 312
spec 208 5 765
= 274 106
imp 767 83
all 768
imp 769 83
spec 153 17 312
+ 214 1
= 772 106
imp 773 83
all 774
imp 775 83
= 321 287
imp 777 83
all 778
imp 779 83
+ 287 1
= 781 5
imp 782 83
all 783
imp 784 83
imp 785 575
imp 780 786
= 532 17
imp 788 83
all 789
imp 790 83
= 532 5
imp 792 83
all 793
imp 794 83
imp 102 795
imp 791 796
all 797
spec 119 140 312
spec 798 355 799
spec 787 17 800
mp 278 312 312
intro 802
intro 803
mp 280 312 804
intro 805
dne 806
mp 278 801 807
= 772 264
imp 809 83
all 810
imp 811 83
= 781 511
imp 813 83
all 814
imp 815 83
= 512 5
imp 817 83
all 818
imp 819 83
imp 820 785
imp 816 821
+ 517 1
= 823 17
imp 824 83
all 825
imp 826 83
= 823 5
imp 828 83
all 829
imp 830 83
imp 102 831
imp 827 832
all 833
spec 119 355 312
spec 834 211 835
spec 822 17 836
= 141 106
imp 838 83
all 839
imp 840 83
= 781 129
imp 842 83
all 843
imp 844 83
imp 176 845
imp 841 846
= 274 121
imp 848 83
all 849
imp 850 83
* 240 17
+ 852 1
* 121 5
= 853 854
imp 855 83
all 856
imp 857 83
imp 102 858
imp 851 859
all 860
= 321 106
imp 862 83
all 863
imp 864 83
* 320 17
+ 866 1
= 867 129
imp 868 83
all 869
imp 870 83
imp 102 871
imp 865 872
all 873
all 874
spec 138 157 312
spec 875 5 876
spec 861 157 877
spec 847 5 878
mp 203 879 312
mp 203 880 312
mp 812 837 881
mp 269 882 312
mp 776 808 883
mp 770 771 884
intro 885
mp 764 766 886
intro 887
intro 888
gen 889
gen 890
gen 891
mp 286 763 892
intro 893
= 220 140
imp 895 83
all 896
imp 897 83
s 140
+ 899 1
= 900 214
imp 901 83
all 902
imp 903 83
imp 904 83
imp 898 905
imp 906 83
imp 907 83
all 908
imp 909 83
imp 262 910
all 911
= 220 0
imp 913 83
all 914
imp 915 83
= 191 214
imp 917 83
all 918
imp 919 83
imp 920 83
imp 916 921
imp 922 83
imp 923 83
all 924
imp 925 83
ind 262
spec 924 0 312
mp 199 928 312
intro 929
mp 926 927 930
= 220 320
imp 932 83
all 933
imp 934 83
s 320
+ 936 1
= 937 214
imp 938 83
all 939
imp 940 83
imp 941 83
imp 935 942
imp 943 83
imp 944 83
all 945
imp 946 83
imp 281 947
spec 258 5 312
spec 948 1 949
mp 239 950 312
mp 256 312 951
intro 952
gen 953
mp 261 312 954
intro 955
dne 956
intro 957
gen 958
mp 912 931 959
mp 263 894 960
intro 961
= 772 140
imp 963 83
all 964
imp 965 83
s 6
* 967 967
= 900 968
imp 969 83
all 970
imp 971 83
imp 972 83
imp 966 973
imp 974 83
spec 254 157 312
* 899 899
= 7 977
imp 978 83
all 979
imp 980 83
imp 981 83
imp 785 982
imp 983 83
= 8 287
imp 985 83
all 986
imp 987 83
imp 988 358
imp 785 989
spec 183 355 312
spec 990 6 991
= 246 5
imp 993 83
all 994
imp 995 83
imp 996 83
= 8 240
imp 998 83
all 999
imp 1000 83
imp 997 1001
spec 209 6 312
spec 1002 355 1003
mp 905 1004 312
mp 966 992 1005
mp 238 312 502
intro 1007
dne 1008
mp 236 1006 1009
spec 227 157 312
subst 984 355 6 1010 1011
mp 975 976 1012
intro 1013
mp 256 312 1014
intro 1015
spec 254 1 312
= 25 140
imp 1018 83
all 1019
imp 1020 83
= 265 5
imp 1022 83
all 1023
imp 1024 83
imp 115 1025
imp 269 1026
= 512 17
imp 1028 83
all 1029
imp 1030 83
imp 102 820
imp 1031 1032
all 1033
spec 119 359 312
spec 1034 5 1035
spec 1027 6 1036
mp 238 312 346
intro 1038
dne 1039
mp 232 1037 1040
spec 96 5 312
mp 1021 1041 1042
mp 898 312 1043
mp 904 1044 312
intro 1045
mp 907 1017 1046
intro 1047
mp 256 312 1048
intro 1049
mp 905 1016 1050
intro 1051
dne 1052
intro 1053
gen 1054
gen 1055
mp 259 962 1056
intro 1057
spec 86 359 312
mp 224 312 1059
spec 218 1 312
mp 218 1060 1061
intro 1062
gen 1063
mp 228 1058 1064
intro 1065
s 359
+ 1 1
+ 1067 1068
= 1069 355
spec 216 1068 312
+ 5 5
+ 212 1072
= 1073 1
= 1 214
subst 1075 355 362 498 495
+ 51 359
+ 1077 1068
+ 51 211
+ 1079 1072
= 1080 1
+ 359 1068
+ 51 1082
+ 211 1072
+ 51 1084
= 1085 191
= 1084 1
+ 359 1
+ 1 1088
+ 211 5
+ 5 1090
= 1091 8
= 220 391
spec 15 359 312
spec 1093 1 1094
refl 1089
law 1096
subst 1092 1088 360 1095 1097
+ 211 8
+ 5 220
= 1099 1100
+ 264 8
+ 5 265
= 1102 1103
all 1104
spec 34 359 312
spec 1105 1 1106
spec 1101 1 1107
subst 1087 1089 361 1098 1108
refl 1083
law 1110
subst 1086 1082 361 1109 1111
+ 1079 1
+ 51 220
= 1113 1114
spec 373 359 374
spec 1115 1068 1116
subst 1081 1083 362 1112 1117
+ 1 1072
= 1073 1119
= 212 1
+ 359 51
spec 1093 51 1094
+ 211 51
= 1 1124
= 1124 1
+ 359 0
s 1127
+ 211 0
s 1129
= 1130 157
add0 359
law 1132
refl 1128
law 1134
subst 1131 1127 359 1133 1135
addS 359 0
law 1137
subst 1126 1128 1067 1136 1138
refl 1122
law 1140
subst 1125 1122 1067 1139 1141
subst 1121 1122 1077 1123 1142
refl 1069
law 1144
subst 1120 1067 1077 1143 1145
subst 1074 1078 362 1118 1146
subst 1074 362 355 1076 1147
mp 1070 1071 1148
intro 1149
gen 1150
mp 219 1066 1151
intro 1152
imp 168 83
spec 205 1 312
spec 204 5 1155
mp 1154 1156 312
mp 176 312 1157
intro 1158
dne 1159
intro 1160
gen 1161
gen 1162
mp 210 1153 1163
intro 1164
= 1 5
imp 1166 83
spec 179 1 312
spec 178 5 1168
imp 115 83
imp 1170 721
spec 170 5 312
spec 1171 1 1172
mp 164 1173 312
mp 168 1169 1174
imp 330 115
spec 104 5 312
spec 1176 1 1177
refl 1
law 1179
subst 1166 1 5 312 1180
mp 98 1178 1181
mp 102 312 1182
intro 1183
mp 1167 1175 1184
intro 1185
gen 1186
gen 1187
mp 206 1165 1188
intro 1189
+ 185 0
= 1191 0
spec 188 0 312
= 1191 1
+ 0 0
add0 0
law 1196
= 1191 472
mul0 0
law 1199
refl 1191
law 1201
subst 1198 185 0 1200 1202
subst 1194 1195 0 1197 1203
mp 1192 1193 1204
intro 1205
mp 190 312 1206
+ 51 0
= 1208 192
spec 194 0 312
= 1208 1
= 1 192
refl 192
law 1213
subst 1212 192 51 423 1214
add0 51
law 1216
subst 1211 51 192 1215 1217
mp 1209 1210 1218
intro 1219
mp 196 1207 1220
intro 1221
mp 199 1190 1222
intro 1223
= 141 17
imp 1225 83
all 1226
imp 1227 83
spec 153 5 312
= 274 17
imp 1230 83
all 1231
imp 1232 83
imp 102 354
imp 1233 1234
= 321 17
imp 1236 83
all 1237
imp 1238 83
imp 102 575
imp 1239 1240
all 1241
spec 119 6 312
spec 1242 1 1243
spec 1235 5 1244
imp 330 83
imp 1246 354
imp 115 1247
spec 179 5 312
spec 1248 1 1249
mp 102 1250 312
mp 172 1251 312
mp 176 1245 1252
mp 168 1253 312
mp 1228 1229 1254
intro 1255
dne 1256
intro 1257
intro 1258
gen 1259
gen 1260
mp 184 1224 1261
intro 1262
spec 162 1 312
mp 156 1264 312
spec 863 1 312
+ 320 5
= 1267 1
+ 106 5
= 1 106
+ 121 17
= 1 1271
refl 1269
law 1273
subst 1272 1269 17 312 1274
refl 17
law 1276
subst 1270 17 1269 1275 1277
= 1267 122
subst 329 5 157 312 335
+ 1 106
+ 51 1281
+ 106 157
+ 121 6
= 1 1284
= 1284 1
+ 106 191
+ 121 366
= 1288 1
+ 51 107
+ 121 5
+ 51 1291
= 1292 191
+ 1 121
= 122 1294
spec 15 106 312
spec 1295 1 1296
refl 1290
law 1298
subst 1293 107 1281 1297 1299
+ 121 191
+ 51 122
= 1301 1302
+ 526 8
+ 526 1
+ 5 1305
= 1304 1306
all 1307
spec 34 106 312
spec 1308 51 1309
spec 1303 1 1310
subst 1289 1290 1282 1300 1311
= 1284 122
refl 1283
law 1314
subst 1313 157 191 488 1315
subst 1286 1287 1282 1312 1316
subst 1285 1283 1282 1317 1315
+ 51 106
+ 1319 1
+ 51 121
+ 1321 5
= 1322 1
+ 1321 1
= 1324 1302
spec 373 106 374
spec 1325 1 1326
subst 1323 1290 1282 1300 1327
= 1267 13
= 320 1
+ 106 51
spec 1295 51 1296
+ 121 51
= 1 1333
= 1333 1
+ 106 0
s 1336
+ 121 0
s 1338
= 1339 157
add0 106
law 1341
refl 1337
law 1343
subst 1340 1336 106 1342 1344
addS 106 0
law 1346
subst 1335 1337 240 1345 1347
refl 1331
law 1349
subst 1334 1331 240 1348 1350
subst 1330 1331 1319 1332 1351
refl 274
law 1353
subst 1329 240 1319 1352 1354
subst 1268 1320 1282 1328 1355
subst 1268 1282 1283 1318 1356
subst 1279 157 5 1280 1357
subst 1268 1269 17 1278 1358
mp 1230 1266 1359
intro 1360
mp 865 312 1361
intro 1362
gen 1363
mp 160 1265 1364
intro 1365
dne 1366
mp 1233 312 1367
intro 1368
= 106 1
= 106 107
subst 1166 1 0 312 1180
= 1 1336
add0 17
law 1374
refl 660
law 1376
subst 1373 660 17 1375 1377
subst 1371 0 1 1372 1378
subst 1370 25 5 312 1379
mp 37 312 1380
intro 1381
dne 1382
mp 1233 312 1383
intro 1384
mp 156 1369 1385
intro 1386
dne 1387
mp 1233 312 1388
intro 1389
gen 1390
mp 101 312 1391
intro 1392
dne 1393
intro 1394
intro 1395
gen 1396
gen 1397
mp 180 1263 1398
intro 1399
= 8 140
imp 1401 83
all 1402
imp 1403 83
imp 207 1404
all 1405
imp 170 1406
all 1407
imp 91 83
= 8 0
imp 1410 83
all 1411
imp 1412 83
imp 1409 1413
all 1414
ind 170
spec 91 1 312
mp 91 312 1417
intro 1418
dne 1419
intro 1420
gen 1421
mp 1415 1416 1422
= 25 240
imp 1424 83
all 1425
imp 1426 83
= 8 320
imp 1428 83
all 1429
imp 1430 83
spec 147 1 312
spec 146 17 1432
= 122 5
imp 1434 83
all 1435
imp 1436 83
imp 1437 83
= 8 121
imp 1439 83
all 1440
imp 1441 83
imp 1438 1442
spec 1443 1 312
= 321 6
imp 1445 83
all 1446
imp 1447 83
imp 1437 1448
spec 147 17 312
spec 1449 1 1450
mp 115 1451 312
subst 575 157 5 1280 1452
mp 1233 312 1453
intro 1454
mp 1170 1444 1455
mp 721 1433 1456
subst 1431 157 5 1280 1457
mp 1427 312 1458
intro 1459
gen 1460
mp 160 1265 1461
intro 1462
dne 1463
mp 1404 312 1464
intro 1465
spec 91 6 312
subst 1001 0 1 1372 1467
mp 1404 312 1468
intro 1469
mp 156 1466 1470
intro 1471
dne 1472
intro 1473
gen 1474
intro 1475
gen 1476
mp 1408 1423 1477
mp 171 1400 1478
intro 1479
= 157 0
imp 1481 83
= 6 157
imp 1483 83
all 1484
imp 1485 83
imp 1482 1486
imp 162 1487
all 1488
= 0 0
imp 1490 83
= 0 157
imp 1492 83
all 1493
imp 1494 83
imp 1491 1495
ind 162
refl 0
law 1498
mp 1490 312 1499
intro 1500
dne 1501
intro 1502
mp 1496 1497 1503
= 157 157
spec 1484 1 312
refl 157
law 1507
mp 1505 1506 1508
intro 1509
intro 1510
intro 1511
gen 1512
mp 1489 1504 1513
mp 163 1480 1514
intro 1515
nz 1
law 1517
+ 5 157
= 1519 474
+ 1 6
= 1521 472
= 6 0
imp 1522 1523
+ 1 140
= 1525 13
= 140 5
imp 1526 1527
all 1528
spec 46 157 312
spec 1529 0 1530
spec 1524 5 1531
+ 17 6
= 1533 1
+ 140 5
= 1535 1
= 1 660
refl 474
law 1538
subst 1537 474 5 664 1539
subst 1536 5 474 1540 312
+ 51 13
= 1 1535
+ 582 5
= 1544 1
+ 51 18
= 1546 191
spec 655 1 656
refl 371
law 1549
subst 1547 8 13 1548 1550
spec 588 1 589
subst 1545 371 1542 1551 1552
= 1535 13
refl 7
law 1555
subst 1554 6 366 674 1556
subst 1536 370 1542 1553 1557
subst 1543 7 1542 1558 1556
+ 5 191
+ 17 366
= 1561 1
+ 17 191
= 1563 587
+ 106 8
+ 5 107
= 1565 1566
all 1567
spec 34 5 312
spec 1568 51 1569
spec 1564 1 1570
subst 1562 371 1542 1551 1571
= 1533 25
refl 1519
law 1574
subst 1573 157 191 488 1575
subst 1534 1560 1542 1572 1576
subst 1534 1542 7 1559 1577
subst 1534 7 474 1541 1578
mp 1520 1532 1579
mp 1481 1518 1580
mp 83 312 1581
intro 1582
gen 1583
mp 151 312 1584
intro 1585
dne 1586
intro 1587
gen 1588
mp 154 1516 1589
intro 1590
= 274 140
imp 1592 83
all 1593
imp 1594 83
spec 1593 1 312
+ 240 5
= 1597 157
= 1 1269
refl 25
law 1600
subst 1599 25 5 312 1601
subst 329 5 25 1602 335
= 1597 1
+ 51 42
s 25
s 1269
= 1 1607
= 1607 1
+ 42 51
+ 5 106
+ 1611 51
= 1612 1
+ 1 582
= 1560 371
spec 34 1 312
spec 33 51 1616
spec 1615 17 1617
+ 1 557
+ 5 1331
= 1620 8
= 107 1281
spec 15 17 312
spec 1622 51 1623
refl 1619
law 1625
subst 1621 557 582 1624 1626
+ 1611 1
= 1628 1566
spec 23 1 312
spec 22 17 1630
spec 1629 51 1631
subst 1613 1619 1614 1627 1632
subst 1613 1614 1605 1618 1633
s 42
= 1 1612
+ 42 0
s 1637
+ 1611 0
s 1639
= 1640 157
add0 42
law 1642
refl 1638
law 1644
subst 1641 1637 42 1643 1645
addS 42 0
law 1647
subst 1613 1638 1635 1646 1648
refl 1610
law 1650
subst 1636 1610 1635 1649 1651
= 1607 157
spec 1622 1 1623
refl 1606
law 1655
subst 1653 25 42 1654 1656
subst 1609 1635 1610 1652 1657
subst 1609 1610 1605 1634 1658
subst 1608 1606 1605 1659 1656
+ 1319 5
= 1661 1
+ 51 1269
= 1663 191
refl 587
law 1665
subst 1664 25 42 1654 1666
= 1320 1290
spec 373 17 374
spec 1668 1 1669
subst 1662 587 1605 1667 1670
= 1597 13
= 240 1
= 1 1331
= 1331 1
= 1337 157
refl 661
law 1677
subst 1676 660 17 1375 1678
addS 17 0
law 1680
subst 1675 661 140 1679 1681
refl 557
law 1683
subst 1674 557 140 1682 1684
subst 1673 557 582 1624 1685
refl 141
law 1687
subst 1672 140 582 1686 1688
subst 1604 586 1605 1671 1689
subst 1604 1605 1606 1660 1690
subst 1598 25 5 1603 1691
mp 142 1596 1692
intro 1693
mp 1595 312 1694
intro 1695
gen 1696
mp 101 312 1697
intro 1698
dne 1699
intro 1700
gen 1701
gen 1702
mp 148 1591 1703
intro 1704
* 526 106
+ 1706 1
= 1707 127
imp 1708 83
all 1709
imp 1710 83
v n6
* 1712 121
+ 1713 1
= 1714 1706
imp 1715 83
all 1716
imp 1717 83
* 5 106
* 121 1
+ 1719 1720
+ 1706 1721
= 1722 127
spec 1716 1721 312
* 17 121
+ 1725 64
+ 1713 1726
* 1 106
= 1727 1728
+ 526 5
= 1 526
+ 1712 17
= 1 1732
refl 1730
law 1734
subst 1733 1730 121 312 1735
refl 121
law 1737
subst 1731 121 1730 1736 1738
* 1732 5
+ 1725 1740
+ 1713 1741
* 1732 1
= 1742 1743
= 1 1291
refl 107
law 1746
subst 1745 107 17 312 1747
subst 1270 17 107 1748 1277
= 1742 1
* 1 526
* 106 526
+ 1719 1752
+ 1751 1753
+ 64 1754
* 1730 107
* 1732 1291
= 1 1757
= 1757 1
+ 5 526
* 1760 1281
+ 17 1712
+ 5 121
* 1762 1763
= 1764 1
+ 64 1719
+ 1751 1752
+ 1766 1767
* 5 17
+ 1769 1725
* 5 1712
* 121 1712
+ 1771 1772
+ 1770 1773
= 1774 1
+ 1719 1767
+ 64 1776
+ 1725 1773
+ 1769 1778
+ 1769 1
= 1779 1780
+ 1771 1
+ 1725 1782
+ 1725 1
+ 1771 1784
= 1783 1785
+ 1752 8
+ 1752 1
+ 5 1788
= 1787 1789
all 1790
spec 34 1719 312
spec 1791 1751 1792
spec 1786 1752 1793
refl 1777
law 1795
subst 1781 1776 1754 1794 1796
+ 1770 1
+ 1769 1784
= 1798 1799
* 17 106
+ 1801 5
+ 1802 1
+ 1801 8
= 1803 1804
all 1805
spec 23 64 312
spec 1806 1719 1807
spec 1800 1767 1808
subst 1775 1777 1755 1797 1809
* 5 1281
* 526 1281
+ 1811 1812
* 17 1763
* 1712 1763
+ 1814 1815
= 1816 1
+ 1766 1812
+ 1770 1815
= 1819 1798
= 1815 1
* 526 1
+ 1822 1706
* 1712 5
+ 1824 1713
= 1825 1
+ 1751 1706
+ 1771 1713
= 1828 1782
* 1712 1
* 1 1712
= 1830 1831
spec 66 526 312
spec 1832 106 1833
refl 1827
law 1835
subst 1829 1706 1752 1834 1836
+ 1 1713
= 1825 1838
spec 1832 1 1833
refl 1823
law 1841
subst 1839 1822 1751 1840 1842
subst 1826 1827 1767 1837 1843
* 1712 8
+ 1824 1830
= 1845 1846
v n7
* 1848 8
* 1848 5
* 1848 1
+ 1850 1851
= 1849 1852
all 1853
spec 74 526 312
spec 1854 1 1855
spec 1847 106 1856
subst 1821 1823 1767 1844 1857
refl 1818
law 1859
subst 1820 1812 1767 1858 1860
+ 1 1815
= 1816 1862
= 1814 1
+ 59 1719
+ 69 1725
+ 1 1725
= 1866 1867
* 1 17
= 70 1869
spec 66 5 312
spec 1870 1 1871
refl 1865
law 1873
subst 1868 59 64 1872 1874
spec 613 1 614
spec 72 106 1876
subst 1864 1865 1766 1875 1877
refl 1813
law 1879
subst 1863 1811 1766 1878 1880
subst 1817 1818 1768 1861 1881
* 1762 1
+ 70 1830
= 1883 1884
* 1269 1
+ 610 59
= 1886 1887
all 1888
spec 80 5 312
spec 1889 526 1890
spec 1885 1281 1891
subst 1765 1813 1768 1882 1892
subst 1765 1768 1755 1810 1893
* 1760 107
* 1762 1291
= 1896 1883
refl 1895
law 1898
subst 1897 107 1281 1297 1899
* 1 1291
= 1757 1901
+ 1712 1
+ 1 1712
= 1903 1904
spec 15 526 312
spec 1905 5 1906
refl 1756
law 1908
subst 1902 1730 1760 1907 1909
subst 1759 1895 1761 1900 1910
subst 1759 1761 1755 1894 1911
subst 1758 1756 1755 1912 1909
+ 1751 1719
+ 64 1914
+ 1752 1915
+ 1771 1725
+ 1769 1917
+ 1772 1918
= 1919 1
+ 1752 1914
+ 64 1921
+ 1772 1917
+ 1769 1923
= 1924 1780
= 1923 1
+ 1752 1719
+ 1751 1927
+ 1772 1725
+ 1771 1929
= 1930 1782
+ 1772 1
+ 1 1772
= 1932 1933
spec 15 1752 312
spec 1934 1719 1935
refl 1928
law 1937
subst 1931 1927 1753 1936 1938
+ 1772 1782
+ 1771 1932
= 1940 1941
* 526 1848
+ 1943 8
+ 1943 1
+ 5 1945
= 1944 1946
all 1947
spec 34 1752 312
spec 1948 1751 1949
spec 1942 1719 1950
subst 1926 1928 1754 1939 1951
refl 1922
law 1953
subst 1925 1921 1754 1952 1954
+ 1772 1780
+ 1769 1932
= 1956 1957
spec 1948 64 1949
spec 1958 1914 1959
subst 1920 1922 1755 1955 1960
* 1730 1
+ 1719 1962
+ 1752 1963
+ 1772 1741
= 1965 1932
= 1741 1
+ 64 1751
+ 1719 1968
+ 1769 1771
+ 1725 1970
= 1971 1
+ 1719 1751
+ 64 1973
+ 1725 1771
+ 1769 1975
= 1976 1780
= 1784 1867
spec 15 1719 312
spec 1978 1751 1979
refl 1974
law 1981
subst 1977 1973 1914 1980 1982
+ 1725 1780
= 1984 1799
spec 1791 64 1792
spec 1985 1751 1986
subst 1972 1974 1915 1983 1987
= 1741 1784
= 1740 1
* 1760 1
* 1762 5
= 1992 1
+ 59 1822
+ 69 1824
= 1995 1
+ 64 1822
+ 1769 1824
= 1998 1780
refl 1997
law 2000
subst 1999 1822 1751 1840 2001
+ 1 1824
= 1995 2003
refl 1994
law 2005
subst 2004 59 64 1872 2006
subst 1996 1997 1968 2002 2007
spec 1885 1 1891
subst 1993 1994 1968 2008 2009
= 1740 64
refl 1962
law 2012
subst 2011 1730 1760 1907 2013
subst 1990 1991 1968 2010 2014
refl 1963
law 2016
subst 1989 1962 1968 2015 2017
subst 1967 1969 1915 1988 2018
refl 1964
law 2020
subst 1966 1963 1915 2019 2021
+ 1 1741
= 1742 2023
+ 1706 1963
refl 2025
law 2026
subst 2024 1706 1752 1834 2027
subst 1750 1964 1916 2022 2028
subst 1750 1916 1755 1961 2029
subst 1750 1755 1756 1913 2030
subst 1744 107 17 1749 2031
subst 1729 1730 121 1739 2032
mp 1723 1724 2033
intro 2034
mp 1718 312 2035
intro 2036
gen 2037
mp 110 312 2038
intro 2039
dne 2040
mp 1711 312 2041
intro 2042
gen 2043
mp 125 312 2044
intro 2045
dne 2046
intro 2047
intro 2048
gen 2049
gen 2050
gen 2051
gen 2052
mp 139 1705 2053
intro 2054
= 122 17
imp 2056 83
all 2057
imp 2058 83
= 1305 106
imp 2060 83
all 2061
imp 2062 83
+ 121 8
= 2064 17
spec 2061 8 312
+ 526 18
= 2067 1
= 2067 13
= 1 121
+ 526 17
= 1 2071
refl 1291
law 2073
subst 2072 1291 106 312 2074
refl 106
law 2076
subst 2070 106 1291 2075 2077
+ 1 1763
+ 1291 1
+ 2071 5
= 1 2081
= 2081 1
+ 1763 1
+ 17 526
+ 2085 5
= 2086 1
+ 5 1294
spec 1568 1 1569
spec 32 121 2089
+ 5 122
+ 17 1730
= 2092 25
+ 1 526
= 1305 2094
spec 15 121 312
spec 2095 1 2096
refl 2091
law 2098
subst 2093 122 1294 2097 2099
+ 2085 1
+ 17 1305
= 2101 2102
+ 1269 1
= 2104 1565
all 2105
spec 23 5 312
spec 2106 121 2107
spec 2103 1 2108
subst 2087 2091 2088 2100 2109
subst 2087 2088 2079 2090 2110
= 2081 13
spec 2095 5 2096
refl 2080
law 2114
subst 2112 1291 1763 2113 2115
subst 2083 2084 2079 2111 2116
subst 2082 2080 2079 2117 2115
+ 121 13
+ 5 17
+ 526 2120
= 2121 1
+ 1 1291
+ 5 2071
= 2124 8
refl 2123
law 2126
subst 2125 1291 1763 2113 2127
+ 1712 8
+ 5 1903
= 2129 2130
all 2131
spec 34 121 312
spec 2132 1 2133
spec 1307 5 2134
subst 2122 2123 2079 2128 2135
= 2067 1305
refl 2064
law 2138
subst 2137 8 13 1548 2139
subst 2068 2119 2079 2136 2140
subst 2068 2079 2080 2118 2141
subst 2069 1291 106 2078 2142
subst 2068 107 17 1749 2143
mp 2065 2066 2144
intro 2145
mp 2063 312 2146
intro 2147
gen 2148
mp 110 312 2149
intro 2150
dne 2151
mp 2059 312 2152
intro 2153
gen 2154
mp 110 312 2155
intro 2156
dne 2157
intro 2158
intro 2159
gen 2160
gen 2161
gen 2162
mp 120 2055 2163
intro 2164
= 474 1
spec 100 0 312
= 660 1
subst 2168 5 1 312 664
mp 2166 2167 2169
intro 2170
intro 2171
gen 2172
gen 2173
mp 105 2165 2174
intro 2175
= 356 157
spec 94 51 312
= 1 6
subst 2179 157 191 488 1508
subst 471 191 157 2180 454
mp 2177 2178 2181
intro 2182
gen 2183
mp 97 2176 2184
intro 2185
spec 89 1 312
spec 3 1 312
mp 3 2187 2188
intro 2189
gen 2190
mp 92 2186 2191
intro 2192
= 472 1
spec 84 0 312
mp 2194 2195 478
intro 2196
gen 2197
mp 87 2193 2198
intro 2199
+ 106 17
* 2201 5
= 2202 1
* 1 18
* 5 2201
= 2205 1
+ 1869 64
+ 1719 1769
= 2208 1
+ 70 64
+ 129 1769
+ 129 1
= 2211 2212
spec 66 1 312
spec 65 5 2214
refl 2210
law 2216
subst 2213 64 59 2215 2217
+ 1 1769
= 2208 2219
spec 65 17 2214
refl 2207
law 2222
subst 2220 1869 70 2221 2223
subst 2209 2210 77 2218 2224
* 5 107
+ 1719 59
= 2226 2227
spec 73 17 400
spec 2228 5 2229
subst 2206 2207 77 2225 2230
* 2201 1
* 1 2201
= 2232 2233
spec 66 18 312
spec 2234 1 2235
subst 2203 2204 77 2231 2236
gen 2237
gen 2238
gen 2239
mp 81 2200 2240
intro 2241
* 17 1519
* 17 157
+ 69 2244
= 2243 2245
imp 72 2246
all 2247
* 5 472
* 5 0
+ 59 2250
= 2249 2251
ind 72
* 17 474
= 2254 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2258 2259
* 17 0
= 1 2261
mul0 5
law 2263
refl 2250
law 2265
subst 2262 2250 0 2264 2266
refl 2257
law 2268
subst 2260 0 2250 2267 2269
= 1 2258
add0 59
law 2272
subst 2271 2257 59 2273 2269
subst 2256 2257 2251 2270 2274
= 2254 70
refl 2249
law 2277
subst 2276 472 1 478 2278
subst 2255 59 2251 2275 2279
mp 2252 2253 2280
* 106 1533
= 2282 1
* 17 9
s 18
* 106 2285
= 2286 1
+ 68 17
* 106 18
+ 2289 106
= 2290 1
+ 71 17
* 106 17
+ 2293 129
+ 2294 106
= 2295 1
+ 70 17
+ 69 2297
+ 129 106
+ 2293 2299
+ 2293 1
= 2300 2301
* 106 6
= 1 2303
mulS 17 1
law 2305
refl 2244
law 2307
subst 2304 2244 2297 2306 2308
refl 2298
law 2310
subst 2302 2297 2244 2309 2311
+ 2294 1
+ 2293 2212
= 2313 2314
* 121 106
+ 2316 5
+ 2317 1
+ 2316 8
= 2318 2319
all 2320
spec 23 69 312
spec 2321 70 2322
spec 2315 17 2323
subst 2296 2298 2245 2312 2324
= 2290 1281
refl 2288
law 2327
subst 2326 68 71 312 2328
subst 2291 2292 2245 2325 2329
mulS 17 8
law 2331
subst 2287 2288 2245 2330 2332
= 2282 610
addS 5 1
law 2335
refl 2243
law 2337
subst 2334 1519 9 2336 2338
subst 2283 2284 2245 2333 2339
intro 2340
gen 2341
mp 2248 2281 2342
gen 2343
gen 2344
mp 75 2242 2345
intro 2346
* 5 157
* 157 5
= 2348 2349
imp 65 2350
all 2351
* 1 0
= 2353 48
ind 65
= 2250 1
* 0 5
= 1 2357
spec 49 1 312
refl 48
law 2360
subst 2358 48 0 2359 2361
mul0 1
law 2363
subst 2356 0 48 2362 2364
mp 2354 2355 2365
* 17 6
= 2367 1
+ 59 5
+ 69 17
= 2370 1
+ 64 5
* 6 17
= 1 2373
spec 62 1 312
spec 61 5 2375
refl 2349
law 2377
subst 2374 2349 2372 2376 2378
= 2370 42
refl 2369
law 2381
subst 2380 59 64 312 2382
subst 2371 2372 2349 2379 2383
mulS 5 1
law 2385
subst 2368 2369 2349 2384 2386
intro 2387
gen 2388
mp 2352 2366 2389
gen 2390
mp 67 2347 2391
intro 2392
* 6 157
+ 2348 157
= 2394 2395
imp 61 2396
all 2397
* 157 0
+ 2353 0
= 2399 2400
ind 61
* 6 0
= 2403 1
= 0 1
+ 2250 0
= 1 2406
add0 2353
law 2408
refl 2400
law 2410
subst 2407 2400 2353 2409 2411
= 1 2250
refl 2353
law 2414
subst 2413 2353 0 2364 2415
subst 2405 2353 2400 2412 2416
mul0 157
law 2418
subst 2404 0 2400 2417 2419
mp 2401 2402 2420
* 140 6
= 2422 1
+ 58 6
* 140 5
+ 2425 140
= 2426 1
+ 60 6
+ 69 5
+ 2429 140
= 2430 1
+ 60 5
s 2432
+ 2429 17
s 2434
= 2435 1
+ 2369 1
s 2437
+ 2370 5
s 2439
= 2440 1
+ 2369 157
+ 2370 6
= 2443 1521
= 1 2367
refl 2348
law 2446
subst 2445 2348 2369 2386 2447
refl 2442
law 2449
subst 2444 2369 2348 2448 2450
= 1 2443
addS 2369 1
law 2453
subst 2452 2442 2438 2454 2450
subst 2441 2442 2395 2451 2455
= 2435 157
+ 2429 1
+ 2259 5
= 2458 2459
+ 2293 5
+ 2461 1
+ 2301 5
= 2462 2463
all 2464
spec 29 59 312
spec 2465 1 2466
spec 2460 5 2467
refl 2433
law 2469
subst 2457 2432 2437 2468 2470
subst 2436 2438 2395 2456 2471
addS 60 5
law 2473
subst 2431 2433 2395 2472 2474
= 2426 1525
refl 2424
law 2477
subst 2476 58 60 312 2478
subst 2427 2428 2395 2475 2479
mulS 6 1
law 2481
subst 2423 2424 2395 2480 2482
intro 2483
gen 2484
mp 2398 2421 2485
gen 2486
mp 63 2393 2487
intro 2488
* 51 157
= 2490 157
imp 56 2491
all 2492
* 51 0
= 2494 0
ind 56
mul0 51
law 2497
mp 2495 2496 2498
* 51 6
= 2500 1
+ 55 51
+ 411 51
= 2503 1
+ 55 0
s 2505
+ 411 0
s 2507
= 2508 1
s 55
s 411
= 2511 157
refl 2510
law 2513
subst 2512 55 1 312 2514
= 2508 157
add0 55
law 2517
refl 2506
law 2519
subst 2516 2505 55 2518 2520
subst 2509 2510 157 2515 2521
addS 55 0
law 2523
subst 2504 2506 157 2522 2524
mulS 51 1
law 2526
subst 2501 2502 157 2525 2527
intro 2528
gen 2529
mp 2493 2499 2530
mp 57 2489 2531
intro 2532
= 389 1
+ 2353 1
+ 2250 5
= 2536 1
= 2536 13
refl 2535
law 2539
subst 2538 2353 0 2364 2540
subst 2537 2 1 2188 2541
mulS 1 0
law 2543
subst 2534 2535 1 2542 2544
gen 2545
mp 54 2533 2546
intro 2547
* 0 157
= 2549 0
imp 49 2550
all 2551
= 185 0
ind 49
mp 2553 2554 1200
* 0 6
= 2556 1
+ 48 0
+ 2357 0
= 2559 1
add0 48
law 2561
subst 2560 48 0 312 2562
mulS 0 1
law 2564
subst 2557 2558 0 2563 2565
intro 2566
gen 2567
mp 2552 2555 2568
mp 50 2548 2569
intro 2570
= 107 25
= 106 17
imp 2572 2573
= 122 8
= 121 5
imp 2575 2576
all 2577
spec 40 17 312
spec 2578 5 2579
spec 2574 1 2580
= 1269 1
= 1611 1
spec 14 5 453
subst 2583 13 8 2584 312
subst 2582 42 8 2585 1654
mp 36 2581 2586
intro 2587
gen 2588
gen 2589
gen 2590
mp 47 2571 2591
intro 2592
+ 17 157
= 2594 1519
imp 2595 37
imp 38 2596
all 2597
= 474 472
imp 2599 98
ind 38
subst 2168 472 1 478 312
subst 330 474 1 2602 1540
intro 2603
mp 2600 2601 2604
= 1606 9
inj 25 8
law 2607
+ 106 6
= 2609 1
subst 2610 1519 9 2336 312
= 1 2609
addS 17 1
law 2613
refl 2594
law 2615
subst 2612 2594 1606 2614 2616
subst 1609 2594 9 2611 2617
mp 2606 2608 2618
mp 36 312 2619
intro 2620
intro 2621
gen 2622
mp 2598 2605 2623
gen 2624
gen 2625
mp 41 2593 2626
intro 2627
+ 106 18
= 2629 1
+ 2201 5
= 2631 1
+ 2120 1
+ 17 106
+ 2634 1
+ 17 107
= 2635 2636
spec 2106 17 2107
spec 2637 1 2638
= 2631 13
spec 1622 5 1623
refl 19
law 2642
subst 2640 18 2120 2641 2643
subst 2632 2633 31 2639 2644
= 1 2631
+ 2201 1
+ 106 25
= 2647 2648
= 2080 2064
all 2650
spec 23 17 312
spec 2651 5 2652
spec 2649 1 2653
subst 2646 19 20 2654 2643
subst 2630 19 31 2645 2655
gen 2656
gen 2657
gen 2658
mp 35 2628 2659
intro 2660
+ 17 13
+ 1269 17
= 1 2663
spec 2651 1 2652
spec 2105 5 2665
refl 26
law 2667
subst 2664 26 2662 2666 2668
= 2629 107
refl 20
law 2671
subst 2670 8 13 1548 2672
subst 2630 2662 26 2669 2673
subst 2632 20 26 2674 2654
gen 2675
gen 2676
gen 2677
mp 30 2661 2678
intro 2679
+ 18 157
+ 17 1519
= 2681 2682
imp 21 2683
all 2684
+ 8 0
+ 5 472
= 2686 2687
ind 21
+ 18 0
= 2690 1
= 18 25
= 1 474
refl 472
law 2694
subst 2693 472 1 478 2695
refl 8
law 2697
subst 2692 1 472 2696 2698
add0 8
law 2700
subst 2691 8 2687 2699 2701
mp 2688 2689 2702
+ 2201 6
= 2704 1
s 19
s 2631
= 2707 1
s 20
s 2629
= 2710 1
+ 17 9
+ 106 2285
= 2713 107
= 1 1533
subst 2715 1519 9 2336 1575
refl 2712
law 2717
subst 2714 9 1519 2716 2718
= 1 2713
addS 17 8
law 2721
subst 2720 2712 2709 2722 2718
subst 2711 2712 2682 2719 2723
= 2707 157
refl 2706
law 2726
subst 2725 19 20 312 2727
subst 2708 2709 2682 2724 2728
addS 18 1
law 2730
subst 2705 2706 2682 2729 2731
intro 2732
gen 2733
mp 2685 2703 2734
gen 2735
gen 2736
mp 24 2680 2737
intro 2738
+ 157 5
= 1519 2740
imp 14 2741
all 2742
= 472 2
ind 14
+ 0 5
= 1 2746
refl 2
law 2748
subst 2747 2 1 2188 2749
subst 2166 1 2 2750 478
mp 2744 2745 2751
= 2285 1
s 13
+ 6 17
= 1 2755
spec 11 1 312
spec 10 5 2757
refl 2740
law 2759
subst 2756 2740 2754 2758 2760
= 2285 157
refl 9
law 2763
subst 2762 8 13 312 2764
subst 2753 2754 2740 2761 2765
subst 1534 9 2740 2766 2336
intro 2767
gen 2768
mp 2743 2752 2769
gen 2770
mp 16 2739 2771
intro 2772
+ 6 157
s 1519
= 2774 2775
imp 10 2776
all 2777
+ 157 0
= 2779 473
ind 10
+ 6 0
= 2782 1
subst 1483 1 472 2696 1508
add0 157
law 2785
subst 2783 157 473 2784 2786
mp 2780 2781 2787
+ 140 6
= 2789 1
s 7
s 1535
= 2792 1
s 9
s 2285
= 2795 157
refl 2794
law 2797
subst 2796 9 1519 2716 2798
= 2792 157
refl 2791
law 2801
subst 2800 7 9 312 2802
subst 2793 2794 2775 2799 2803
addS 6 1
law 2805
subst 2790 2791 2775 2804 2806
intro 2807
gen 2808
mp 2778 2788 2809
gen 2810
mp 12 2773 2811
intro 2812
+ 0 157
= 2814 157
imp 3 2815
all 2816
= 1195 0
ind 3
mp 2818 2819 1197
+ 0 6
= 2821 1
s 2
s 2746
= 2824 157
refl 2823
law 2826
subst 2825 2 1 312 2827
addS 0 1
law 2829
subst 2822 2823 157 2828 2830
intro 2831
gen 2832
mp 2817 2820 2833
mp 4 2813 2834"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n1 = n2))) → ((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((n1 + (Nat.succ 0)) * (n1 + (Nat.succ 0)))) → False)) → False) → False)) → False)) → ((((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((n1 + (Nat.succ 0)) * (n1 + (Nat.succ 0)))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n1 = n2)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n1 = n2))) → ((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((n1 + (Nat.succ 0)) * (n1 + (Nat.succ 0))))))) ∧ (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((n1 + (Nat.succ 0)) * (n1 + (Nat.succ 0)))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n1 = n2))))))) :=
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
