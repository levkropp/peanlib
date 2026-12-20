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
z
s 24
s 25
+ 26 2
* 25 0
s 28
= 27 29
imp 30 6
all 31
imp 32 6
v n2
* 2 29
+ 35 25
= 34 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 33 41
imp 42 6
s 34
+ 44 2
= 45 26
imp 46 6
all 47
imp 48 6
+ 12 2
* 44 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
v n4
* 2 52
+ 58 0
= 57 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 56 64
imp 65 6
v n6
* 0 67
s 68
+ 69 2
s 44
* 71 4
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 57 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 66 86
imp 49 87
all 88
all 89
s 26
* 91 0
s 92
= 11 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 4
= 34 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 90 107
imp 108 6
imp 109 6
imp 43 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
+ 0 2
= 119 4
imp 120 6
all 121
imp 122 6
imp 118 123
all 124
+ 67 25
* 0 126
s 127
+ 128 2
= 129 73
imp 130 6
all 131
imp 132 6
+ 78 127
= 57 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 133 139
imp 140 6
imp 66 141
imp 49 142
all 143
all 144
imp 145 107
imp 146 6
imp 147 6
imp 43 148
imp 149 6
imp 150 6
all 151
imp 152 6
imp 153 6
all 154
imp 155 6
= 11 0
imp 157 6
all 158
imp 159 6
imp 156 160
all 161
imp 162 6
imp 125 163
imp 164 6
imp 23 165
imp 165 23
imp 167 6
imp 166 168
imp 169 6
all 170
all 171"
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
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
* 0 0
+ 1126 1
= 1127 0
imp 1128 89
all 1129
imp 1130 89
* 51 51
= 415 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 186 89
imp 1140 204
all 1141
all 1142
s 653
+ 1144 1
* 6 6
= 1145 1146
imp 1147 89
all 1148
imp 1149 89
all 1150
+ 653 1
= 1152 653
imp 1153 89
all 1154
imp 1155 89
imp 1150 89
imp 1156 1157
imp 1158 89
all 1159
= 1152 17
imp 1161 89
all 1162
imp 1163 89
= 169 1146
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1164 1169
imp 1170 89
= 1152 246
imp 1172 89
all 1173
imp 1174 89
s 246
+ 1176 1
= 1177 1146
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1171 1187
all 1188
all 1189
imp 1171 89
all 1191
imp 1192 89
all 1193
* 17 17
+ 1195 1
= 1196 112
imp 1197 89
all 1198
imp 1199 89
= 1152 112
imp 1201 89
all 1202
imp 1203 89
= 386 1146
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1204 1209
imp 1210 89
imp 1211 108
imp 1200 1212
all 1213
all 1214
all 1215
* 168 168
= 386 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1200 1222
imp 1223 89
imp 1211 104
imp 1224 1225
all 1226
all 1227
all 1228
imp 1090 382
all 1230
all 1231
= 386 1099
imp 1233 89
all 1234
imp 1235 89
+ 1104 112
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 1232 1245
imp 1246 89
imp 1247 89
imp 357 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 632
all 1257
+ 362 51
* 5 1259
s 1260
+ 1261 1
= 1262 368
imp 1263 89
all 1264
imp 1265 89
+ 373 1260
= 127 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 292 1274
imp 1090 1275
all 1276
all 1277
imp 1278 1245
imp 1279 89
imp 1280 89
imp 357 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
= 386 5
imp 1290 89
all 1291
imp 1292 89
imp 1289 1293
all 1294
imp 1295 89
imp 1258 1296
imp 1297 89
all 1225
imp 1298 1299
imp 1299 1298
hyp
= 1 5
* 127 127
s 1304
+ 1305 1
= 1306 1099
imp 1307 89
all 1308
imp 1309 89
+ 1104 1304
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 1232 1319
imp 1320 89
imp 1321 89
imp 357 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1090 465
all 1331
all 1332
= 224 1099
imp 1334 89
all 1335
imp 1336 89
+ 1104 127
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1333 1346
imp 1347 89
imp 1348 89
imp 357 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1333 1245
imp 1358 89
imp 1359 89
imp 357 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 104
imp 1357 1369
imp 1090 517
all 1371
all 1372
imp 1373 1346
imp 1374 89
imp 1375 89
imp 357 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1373 1245
imp 1385 89
imp 1386 89
imp 357 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 104
imp 1384 1396
all 1397
* 5 939
s 1399
+ 1400 1
= 1401 368
imp 1402 89
all 1403
imp 1404 89
+ 373 1399
= 127 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 292 1413
imp 500 1414
all 1415
all 1416
imp 1417 572
imp 1418 89
imp 1419 89
imp 357 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1417 536
imp 1429 89
imp 1430 89
imp 357 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 104
imp 1428 1440
all 1441
all 1442
spec 588 5 1302
spec 1443 341 1444
spec 1398 1 1445
spec 1370 653 1446
mp 1256 1447 1302
spec 1124 5 1302
mp 1330 1448 1449
refl 1
law 1451
subst 1303 1 653 1450 1452
= 1152 127
imp 1454 89
all 1455
imp 1456 89
= 224 1146
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1457 1462
imp 1463 89
imp 1464 89
all 1465
spec 1193 17 1302
+ 1094 1
= 1468 127
imp 1469 89
all 1470
imp 1471 89
* 246 246
= 224 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
= 1152 225
imp 1481 89
all 1482
imp 1483 89
+ 226 1
= 1485 1146
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1484 1490
imp 1491 89
= 1 112
= 112 1
imp 1492 1494
spec 1495 1 1302
mp 1464 1496 1302
refl 17
law 1498
subst 1493 17 1 1497 1499
subst 1492 1 17 1500 1302
mp 1480 1302 1501
intro 1502
gen 1503
mp 1466 1467 1504
intro 1505
dne 1506
mp 1200 1302 1302
intro 1508
intro 1509
mp 1223 1507 1510
intro 1511
dne 1512
subst 677 653 1 1453 1513
intro 1514
gen 1515
mp 1258 1302 1516
= 224 5
imp 1518 89
all 1519
imp 1520 89
+ 5 51
* 1522 1522
+ 127 51
* 1524 1524
s 1525
+ 1526 1
= 1527 1099
imp 1528 89
all 1529
imp 1530 89
+ 1104 1525
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 89
imp 1278 1540
imp 1541 89
imp 1542 89
imp 357 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
+ 449 51
* 5 1552
s 1553
+ 1554 1
= 1555 368
imp 1556 89
all 1557
imp 1558 89
+ 373 1553
= 127 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1559 1565
imp 1566 89
imp 292 1567
imp 1090 1568
all 1569
all 1570
imp 1571 1346
imp 1572 89
imp 1573 89
imp 357 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1571 1245
imp 1583 89
imp 1584 89
imp 357 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 104
imp 1582 1594
+ 501 51
* 5 1596
s 1597
+ 1598 1
= 1599 368
imp 1600 89
all 1601
imp 1602 89
+ 373 1597
= 127 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 292 1611
imp 1090 1612
all 1613
all 1614
imp 1615 1346
imp 1616 89
imp 1617 89
imp 357 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1615 1245
imp 1627 89
imp 1628 89
imp 357 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 104
imp 1626 1638
all 1639
+ 939 51
* 5 1641
s 1642
+ 1643 1
= 1644 368
imp 1645 89
all 1646
imp 1647 89
+ 373 1642
= 127 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 292 1656
imp 500 1657
all 1658
all 1659
imp 1660 572
imp 1661 89
imp 1662 89
imp 357 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1660 536
imp 1672 89
imp 1673 89
imp 357 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 104
imp 1671 1683
all 1684
all 1685
spec 588 1522 1302
spec 1686 341 1687
spec 1640 1 1688
spec 1595 1523 1689
mp 1289 1690 1302
spec 1124 1522 1302
mp 1551 1691 1692
subst 1303 1 1523 1693 1452
= 1217 1
+ 5 653
+ 5 1696
+ 51 1697
+ 17 51
* 1699 1699
= 1 1700
= 1700 1
+ 51 5
* 1703 1703
+ 51 17
* 1705 1705
= 1706 1
+ 1703 1696
+ 1705 1
+ 51 25
= 1709 1710
+ 1703 1
+ 51 8
= 1712 1713
all 1714
spec 23 51 1302
spec 1715 5 1716
spec 1711 1696 1717
* 51 1703
* 5 1703
+ 1719 1720
* 51 1705
* 17 1705
+ 1722 1723
= 1724 1
+ 1703 1720
+ 1705 1723
= 1727 1709
= 1723 1
* 5 51
+ 1730 653
* 17 51
+ 1732 1195
+ 1 1195
= 1733 1734
spec 53 5 1302
refl 1731
law 1737
subst 1735 1730 5 1736 1738
* 17 415
+ 1732 70
= 1740 1741
* 112 8
+ 148 606
= 1743 1744
all 1745
spec 74 5 1302
spec 1746 51 1747
spec 1742 5 1748
subst 1729 1731 1696 1739 1749
refl 1726
law 1751
subst 1728 1720 1696 1750 1752
+ 1 1723
= 1724 1754
= 1722 1
+ 1132 343
* 51 17
+ 1132 1758
= 1759 1
+ 51 343
+ 51 1758
= 1762 415
spec 56 5 1302
refl 1761
law 1765
subst 1763 343 5 1764 1766
+ 1 1758
= 1759 1768
spec 56 51 1302
refl 1757
law 1771
subst 1769 1132 51 1770 1772
subst 1760 1761 1703 1767 1773
* 51 415
+ 1132 55
= 1775 1776
* 51 8
+ 343 55
= 1778 1779
all 1780
spec 74 51 1302
spec 1781 51 1782
spec 1777 5 1783
subst 1756 1757 1703 1774 1784
refl 1721
law 1786
subst 1755 1719 1703 1785 1787
subst 1725 1726 1708 1753 1788
* 1705 1
+ 55 70
= 1790 1791
* 1703 1
+ 55 59
= 1793 1794
all 1795
spec 80 51 1302
spec 1796 5 1797
spec 1792 1703 1798
subst 1707 1721 1708 1789 1799
subst 1707 1708 1698 1718 1800
* 1703 1522
* 1705 1699
= 1803 1790
= 25 42
spec 15 5 1302
spec 1805 51 1806
refl 1802
law 1808
subst 1804 1522 1703 1807 1809
* 1 1699
= 1700 1811
refl 1523
law 1813
subst 1812 1522 1703 1807 1814
subst 1702 1802 1704 1810 1815
subst 1702 1704 1698 1801 1816
subst 1701 1523 1698 1817 1814
* 1703 6
* 1705 168
= 1820 1790
= 168 1
= 1 1699
= 1699 1
+ 5 0
s 1825
+ 17 0
s 1827
= 1828 193
add0 5
law 1830
refl 1826
law 1832
subst 1829 1825 5 1831 1833
addS 5 0
law 1835
subst 1824 1826 6 1834 1836
refl 1522
law 1838
subst 1823 1522 6 1837 1839
subst 1822 1522 1703 1807 1840
refl 1819
law 1842
subst 1821 6 1703 1841 1843
* 1 168
= 1217 1845
refl 1146
law 1847
subst 1846 6 1703 1841 1848
subst 1695 1819 1704 1844 1849
subst 1695 1704 1698 1801 1850
subst 1695 1698 1523 1818 1851
mp 1221 1302 1302
intro 1853
intro 1854
mp 1223 1507 1855
intro 1856
dne 1857
subst 1521 1146 1523 1852 1858
subst 1521 1523 1 1694 1859
intro 1860
gen 1861
mp 1295 1517 1862
intro 1863
intro 1864
mp 1301 1302 1865
= 17 1
imp 1464 1867
imp 1480 1868
= 1196 225
imp 1870 89
all 1871
imp 1872 89
= 1485 1217
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1873 1878
imp 1879 89
imp 1492 104
imp 1880 1881
all 1882
spec 1228 17 1302
spec 1883 5 1884
spec 1869 1 1885
imp 1368 677
all 1887
imp 1593 1521
all 1889
imp 1890 89
imp 1888 1891
mp 1888 1302 1302
intro 1893
intro 1894
mp 1892 1302 1895
intro 1896
dne 1897
spec 1887 653 1898
mp 1330 1899 1449
mp 1200 1302 1900
= 1 1217
subst 1902 1146 1698 1851 1848
subst 1702 1698 1146 1903 1817
mp 1890 1302 1302
intro 1905
intro 1906
mp 1892 1302 1907
intro 1908
dne 1909
spec 1889 1523 1910
mp 1551 1911 1692
subst 1521 1523 1146 1904 1912
mp 1221 1901 1913
intro 1914
mp 1224 1886 1915
mp 1211 1916 1302
intro 1917
gen 1918
intro 1919
mp 1300 1866 1920
intro 1921
gen 1922
gen 1923
intro 1924
imp 632 1867
imp 121 1926
spec 214 5 1302
spec 1927 1 1928
imp 1464 121
imp 1472 1930
imp 1492 108
imp 1873 1932
all 1933
spec 1215 17 1302
spec 1934 5 1935
spec 1931 1 1936
mp 1223 1302 1510
intro 1938
dne 1939
mp 1200 1937 1940
mp 1211 1941 1302
mp 108 1929 1942
= 1196 127
imp 1944 89
all 1945
imp 1946 89
imp 1464 108
imp 1947 1948
spec 1934 1 1935
spec 1949 5 1950
mp 1204 1302 1302
intro 1952
intro 1953
mp 1210 1302 1954
intro 1955
dne 1956
mp 1204 1951 1957
mp 1224 1958 1302
mp 204 1943 1959
intro 1960
intro 1961
gen 1962
gen 1963
gen 1964
mp 1229 1925 1965
intro 1966
imp 219 89
spec 1142 1 1302
spec 1141 5 1969
= 386 112
imp 1971 89
all 1972
imp 1973 89
spec 181 17 1302
+ 1146 1
= 1976 112
imp 1977 89
all 1978
imp 1979 89
= 224 1217
imp 1981 89
all 1982
imp 1983 89
+ 1217 1
= 1985 5
imp 1986 89
all 1987
imp 1988 89
imp 1989 1521
imp 1984 1990
= 1485 17
imp 1992 89
all 1993
imp 1994 89
= 1485 5
imp 1996 89
all 1997
imp 1998 89
imp 108 1999
imp 1995 2000
all 2001
* 193 193
spec 125 168 1302
spec 2002 2003 2004
spec 1991 17 2005
mp 1208 1302 1302
intro 2007
intro 2008
mp 1210 1302 2009
intro 2010
dne 2011
mp 1208 2006 2012
= 1976 1195
imp 2014 89
all 2015
imp 2016 89
= 1985 1094
imp 2018 89
all 2019
imp 2020 89
= 1468 5
imp 2022 89
all 2023
imp 2024 89
imp 2025 1989
imp 2021 2026
+ 1473 1
= 2028 17
imp 2029 89
all 2030
imp 2031 89
= 2028 5
imp 2033 89
all 2034
imp 2035 89
imp 108 2036
imp 2032 2037
all 2038
spec 125 2003 1302
spec 2039 653 2040
spec 2027 17 2041
= 1985 148
imp 2043 89
all 2044
imp 2045 89
imp 186 2046
imp 956 2047
= 386 127
imp 2049 89
all 2050
imp 2051 89
* 246 17
+ 2053 1
* 127 5
= 2054 2055
imp 2056 89
all 2057
imp 2058 89
imp 108 2059
imp 2052 2060
all 2061
= 224 112
imp 2063 89
all 2064
imp 2065 89
* 223 17
+ 2067 1
= 2068 148
imp 2069 89
all 2070
imp 2071 89
imp 108 2072
imp 2066 2073
all 2074
all 2075
spec 157 193 1302
spec 2076 5 2077
spec 2062 193 2078
spec 2048 5 2079
mp 219 2080 1302
mp 219 2081 1302
mp 2017 2042 2082
mp 1200 2083 1302
mp 1980 2013 2084
mp 1974 1975 2085
intro 2086
mp 1968 1970 2087
intro 2088
intro 2089
gen 2090
gen 2091
gen 2092
mp 1216 1967 2093
intro 2094
= 1152 168
imp 2096 89
all 2097
imp 2098 89
+ 366 1
= 2100 1146
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 1193 2110
all 2111
= 1152 0
imp 2113 89
all 2114
imp 2115 89
= 415 1146
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2116 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
ind 1193
spec 2124 0 1302
mp 1139 2128 1302
intro 2129
mp 2126 2127 2130
= 1152 223
imp 2132 89
all 2133
imp 2134 89
+ 469 1
= 2136 1146
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1211 2146
spec 1189 5 1302
spec 2147 1 2148
mp 1171 2149 1302
mp 1187 1302 2150
intro 2151
gen 2152
mp 1192 1302 2153
intro 2154
dne 2155
intro 2156
gen 2157
mp 2112 2131 2158
mp 1194 2095 2159
intro 2160
= 1976 168
imp 2162 89
all 2163
imp 2164 89
s 6
* 2166 2166
= 2100 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
spec 1185 193 1302
* 366 366
= 7 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 1989 2181
imp 2182 89
= 8 1217
imp 2184 89
all 2185
imp 2186 89
= 1146 1
imp 2187 2188
imp 1989 2189
spec 214 2003 1302
spec 2190 6 2191
= 1177 5
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
= 8 246
imp 2198 89
all 2199
imp 2200 89
imp 2197 2201
spec 1142 6 1302
spec 2202 2003 2203
mp 2105 2204 1302
mp 2165 2192 2205
mp 1168 1302 1302
intro 2207
intro 2208
mp 1170 1302 2209
intro 2210
dne 2211
mp 1168 2206 2212
spec 1159 193 1302
subst 2183 2003 6 2213 2214
mp 2174 2175 2215
intro 2216
mp 1187 1302 2217
intro 2218
spec 1185 1 1302
= 25 168
imp 2221 89
all 2222
imp 2223 89
= 1196 5
imp 2225 89
all 2226
imp 2227 89
imp 121 2228
imp 1200 2229
= 1468 17
imp 2231 89
all 2232
imp 2233 89
imp 108 2025
imp 2234 2235
all 2236
* 1 1
spec 125 2238 1302
spec 2237 5 2239
spec 2230 6 2240
mp 1164 1302 1302
intro 2242
intro 2243
mp 1170 1302 2244
intro 2245
dne 2246
mp 1164 2241 2247
spec 102 5 1302
mp 2224 2248 2249
mp 2099 1302 2250
mp 2104 2251 1302
intro 2252
mp 2107 2220 2253
intro 2254
mp 1187 1302 2255
intro 2256
mp 2105 2219 2257
intro 2258
dne 2259
intro 2260
gen 2261
gen 2262
mp 1190 2161 2263
intro 2264
spec 92 2238 1302
mp 1156 1302 2266
spec 1150 1 1302
mp 1150 2267 2268
intro 2269
gen 2270
mp 1160 2265 2271
intro 2272
s 2238
+ 1 1
+ 2274 2275
= 2276 2003
spec 1148 2275 1302
+ 5 5
+ 1144 2279
= 2280 1
+ 1 2238
+ 1 2282
+ 51 2283
= 1 1146
* 415 415
= 1704 1
+ 415 2282
spec 1715 1 1716
spec 1714 2282 2289
* 1 415
+ 1775 2291
= 1721 1
+ 415 2291
= 1726 1712
= 1720 1
+ 52 2238
+ 1 653
= 1731 2298
spec 53 1 1302
refl 2297
law 2301
subst 2299 52 1 2300 2302
* 5 415
+ 1730 59
= 2304 2305
spec 74 1 1302
spec 73 51 2307
spec 2306 1 2308
subst 2296 2297 2282 2303 2309
refl 2294
law 2311
subst 2295 2291 2282 2310 2312
+ 1 1720
= 1721 2314
= 1719 1
= 1757 1
+ 51 55
= 1761 415
spec 56 1 1302
refl 2318
law 2321
subst 2319 55 1 2320 2322
+ 1 343
= 1757 2324
refl 1776
law 2326
subst 2325 1132 51 1770 2327
subst 2317 2318 415 2323 2328
spec 1777 1 1783
subst 2316 1776 415 2329 2330
refl 2292
law 2332
subst 2315 1775 415 2331 2333
subst 2293 2294 2288 2313 2334
spec 1796 1 1797
spec 1795 415 2336
subst 2287 2292 2288 2335 2337
subst 2287 2288 2284 2290 2338
* 415 193
= 1819 1793
= 6 1
+ 1 51
spec 15 1 1302
spec 14 51 2344
= 1 1522
= 1522 1
+ 1 0
s 2348
= 1826 193
add0 1
law 2351
refl 2349
law 2353
subst 2350 2348 1 2352 2354
addS 1 0
law 2356
subst 2347 2349 193 2355 2357
refl 2343
law 2359
subst 2346 2343 193 2358 2360
subst 2342 2343 415 2345 2361
refl 2340
law 2363
subst 2341 193 415 2362 2364
* 1 6
= 1146 2366
refl 2003
law 2368
subst 2367 193 415 2362 2369
subst 2188 2340 2286 2365 2370
subst 2188 2286 2284 2339 2371
subst 2285 2003 2284 2372 2369
+ 51 2238
+ 2374 2275
+ 51 653
+ 2376 2279
= 2377 1
+ 2238 2275
+ 51 2379
+ 653 2279
+ 51 2381
= 2382 415
= 2381 1
+ 2238 1
+ 1 2385
+ 653 5
+ 5 2387
= 2388 8
= 1152 2298
spec 15 2238 1302
spec 2390 1 2391
refl 2386
law 2393
subst 2389 2385 2282 2392 2394
+ 653 8
+ 5 1152
= 2396 2397
+ 1195 8
+ 5 1196
= 2399 2400
all 2401
spec 34 2238 1302
spec 2402 1 2403
spec 2398 1 2404
subst 2384 2386 2283 2395 2405
refl 2380
law 2407
subst 2383 2379 2283 2406 2408
+ 2376 1
+ 51 1152
= 2410 2411
spec 1715 2238 1716
spec 2412 2275 2413
subst 2378 2380 2284 2409 2414
+ 1 2279
= 2280 2416
= 1144 1
+ 2238 51
spec 2390 51 2391
+ 653 51
= 1 2421
= 2421 1
+ 2238 0
s 2424
+ 653 0
s 2426
= 2427 193
add0 2238
law 2429
refl 2425
law 2431
subst 2428 2424 2238 2430 2432
addS 2238 0
law 2434
subst 2423 2425 2274 2433 2435
refl 2419
law 2437
subst 2422 2419 2274 2436 2438
subst 2418 2419 2374 2420 2439
refl 2276
law 2441
subst 2417 2274 2374 2440 2442
subst 2281 2375 2284 2415 2443
subst 2281 2284 2003 2373 2444
mp 2277 2278 2445
intro 2446
gen 2447
mp 1151 2273 2448
intro 2449
imp 204 89
spec 221 1 1302
spec 220 5 2452
mp 2451 2453 1302
mp 186 1302 2454
intro 2455
dne 2456
intro 2457
gen 2458
gen 2459
mp 1143 2450 2460
intro 2461
+ 1126 0
= 2463 0
spec 1129 0 1302
= 2463 1
+ 0 0
add0 0
law 2468
= 2463 2348
mul0 0
law 2471
refl 2463
law 2473
subst 2470 1126 0 2472 2474
subst 2466 2467 0 2469 2475
mp 2464 2465 2476
intro 2477
mp 1131 1302 2478
+ 51 0
= 2480 1132
spec 1134 0 1302
= 2480 1
= 1 1132
refl 1132
law 2485
subst 2484 1132 51 1770 2486
add0 51
law 2488
subst 2483 51 1132 2487 2489
mp 2481 2482 2490
intro 2491
mp 1136 2479 2492
intro 2493
mp 1139 2462 2494
intro 2495
imp 1055 382
all 2497
all 2498
imp 2499 1074
imp 2500 89
imp 2501 89
imp 357 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
* 112 127
s 2511
+ 2512 1
= 2513 1099
imp 2514 89
all 2515
imp 2516 89
+ 1104 2511
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 1232 2526
imp 2527 89
imp 2528 89
imp 357 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2510 2537
spec 1018 1 1302
spec 1017 51 2539
spec 2538 1 2540
spec 1085 1 1302
mp 1085 2541 2542
gen 2543
mp 1125 2496 2544
intro 2545
= 2513 1060
imp 2547 89
all 2548
imp 2549 89
+ 1065 2511
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2499 2559
imp 2560 89
imp 2561 89
imp 357 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 410 2570
spec 1017 0 2539
spec 2571 51 2572
spec 1050 1 1302
mp 1050 2573 2574
subst 2510 55 1 2320 2575
gen 2576
mp 1086 2546 2577
intro 2578
= 51 350
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 348 2584
imp 2585 89
= 51 285
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 283 2591
imp 2592 89
* 5 127
s 2594
+ 2595 1
= 2596 368
imp 2597 89
all 2598
imp 2599 89
+ 373 2594
= 51 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2593 2608
imp 361 2609
all 2610
all 2611
imp 2586 89
imp 2612 2613
imp 2614 89
imp 2615 89
imp 2586 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
spec 1048 51 1302
s 1132
= 342 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 51
= 51 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
* 168 51
s 2637
= 7 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 5
= 51 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
* 5 112
s 2652
+ 2653 1
* 366 51
s 2655
= 2654 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 2652
= 51 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2651 2669
imp 361 2670
all 2671
all 2672
imp 2636 89
imp 2673 2674
imp 2675 89
imp 2676 89
imp 2636 2677
imp 2678 89
spec 2619 51 1302
+ 341 0
= 2681 2623
spec 2625 0 1302
= 2681 1
+ 51 51
= 1 2623
= 2623 1
= 1 2685
= 2685 1
s 2480
= 2690 193
refl 2690
law 2692
subst 2691 2480 51 2489 2693
addS 51 0
law 2695
subst 2689 2690 341 2694 2696
refl 2685
law 2698
subst 2688 2685 341 2697 2699
= 2623 193
refl 2623
law 2702
subst 2701 1132 51 1770 2703
subst 2687 341 2685 2700 2704
subst 2686 2623 2685 2705 2703
+ 2685 0
add0 2685
law 2708
= 2681 2348
refl 2681
law 2711
subst 2710 341 2685 2700 2712
subst 2684 2707 2685 2709 2713
subst 2684 2685 2623 2706 2714
mp 2682 2683 2715
intro 2716
mp 2627 1302 2717
* 0 2623
+ 2719 51
= 51 2720
spec 2631 0 1302
= 1 2720
= 2720 1
+ 0 51
spec 3 51 1302
= 2720 2343
= 2719 1
* 0 2685
spec 49 2685 1302
= 2719 48
refl 2719
law 2732
subst 2731 2623 2685 2705 2733
subst 2728 2729 0 2730 2734
refl 2720
law 2736
subst 2727 2719 0 2735 2737
subst 2724 2725 51 2726 2738
subst 2723 2720 51 2739 2737
mp 2721 2722 2740
intro 2741
mp 2633 2718 2742
intro 2743
mp 2636 1302 2744
= 169 17
imp 2746 89
all 2747
imp 2748 89
spec 181 5 1302
= 2 17
imp 2751 89
all 2752
imp 2753 89
= 386 0
imp 2755 89
all 2756
imp 2757 89
imp 97 1293
imp 2758 2759
= 224 17
imp 2761 89
all 2762
imp 2763 89
imp 108 1521
imp 2764 2765
all 2766
spec 125 6 1302
spec 2767 0 2768
spec 2760 5 2769
mp 361 2770 1302
spec 97 5 1302
mp 2754 2771 2772
mp 2749 2750 2773
intro 2774
dne 2775
intro 2776
intro 2777
gen 2778
gen 2779
mp 2673 1302 2780
mp 2636 2781 2744
intro 2782
mp 2676 2745 2783
intro 2784
mp 2679 2680 2785
intro 2786
mp 2621 2622 2787
intro 2788
gen 2789
mp 1051 2579 2790
intro 2791
s 449
= 169 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 517
all 2798
all 2799
* 127 362
s 2801
+ 2802 1
s 226
* 2804 5
s 2805
= 2803 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 2801
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 89
imp 2800 2820
imp 2821 89
imp 2822 89
imp 357 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
s 501
= 169 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 1414
all 2837
all 2838
* 225 449
s 2840
+ 2841 1
s 444
* 2843 5
s 2844
= 2842 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 2840
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2858 89
imp 2839 2859
imp 2860 89
imp 2861 89
imp 357 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
= 7 690
imp 2871 89
all 2872
imp 2873 89
* 1 690
+ 2875 5
= 362 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
imp 2883 292
imp 2836 2884
all 2885
all 2886
imp 2887 89
imp 2858 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
s 2793
* 2896 5
s 2897
= 386 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 112
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
s 939
= 169 2912
imp 2913 89
all 2914
imp 2915 89
imp 820 292
imp 2916 2917
all 2918
all 2919
imp 2920 89
imp 2911 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
* 17 127
= 939 908
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 906 2935
imp 2936 89
imp 2937 292
imp 900 2938
all 2939
all 2940
imp 2941 89
imp 896 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
all 2950
all 2951
spec 931 5 1302
spec 2952 1 2953
spec 929 246 2954
spec 2929 2930 2955
v n10
* 5 2957
s 2958
+ 2959 1
= 2960 368
imp 2961 89
all 2962
imp 2963 89
+ 373 2958
= 127 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 292 2972
imp 2916 2973
all 2974
all 2975
* 362 501
s 2977
+ 2978 1
= 2979 2898
imp 2980 89
all 2981
imp 2982 89
+ 2903 2977
= 17 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
imp 2991 89
imp 2976 2992
imp 2993 89
imp 2994 89
imp 357 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
s 2957
= 169 3004
imp 3005 89
all 3006
imp 3007 89
v n11
* 5 3009
s 3010
+ 3011 1
= 3012 368
imp 3013 89
all 3014
imp 3015 89
+ 373 3010
= 127 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 292 3024
imp 3008 3025
all 3026
all 3027
* 449 939
s 3029
+ 3030 1
s 2832
* 3032 5
s 3033
= 3031 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 3029
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 3028 3048
imp 3049 89
imp 3050 89
imp 357 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 112 350
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 348 3064
imp 3065 89
= 225 285
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 283 3071
imp 3072 89
= 225 2965
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 2964 3078
imp 3079 89
imp 3073 3080
imp 2916 3081
all 3082
all 3083
= 112 2984
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 2983 3089
imp 3090 89
imp 3091 89
imp 3084 3092
imp 3093 89
imp 3094 89
imp 3066 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
spec 3057 5 1302
spec 3098 1 1302
* 51 112
s 3103
= 342 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 51
= 127 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
= 415 444
imp 3118 89
all 3119
imp 3120 89
= 415 2793
imp 3122 89
all 3123
imp 3124 89
* 51 127
s 3126
= 7 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 5
= 225 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
s 1758
= 7 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 5
= 112 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3140 3154
imp 3125 3155
spec 2886 0 1302
spec 3156 51 3157
spec 419 225 1302
mp 3121 3158 3159
mp 3117 3160 1302
mp 357 1302 3161
= 5 449
imp 3163 89
= 169 501
imp 3165 89
all 3166
imp 3167 89
* 366 225
s 3169
= 1401 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 1399
= 362 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 2100 2832
imp 3184 89
all 3185
imp 3186 89
= 1177 2912
imp 3188 89
all 3189
imp 3190 89
* 1176 362
s 3192
= 7 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 5
= 449 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
* 1176 127
s 3207
= 7 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 5
= 225 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 3206 3221
imp 3191 3222
* 1 501
imp 915 2883
imp 3008 3225
all 3226
spec 3227 6 1302
spec 3223 3224 3228
= 1177 6
imp 3230 89
all 3231
imp 3232 89
imp 1293 3233
spec 175 6 1302
spec 3234 449 3235
mp 3168 3236 1302
mp 3187 3229 3237
= 386 939
imp 3239 89
all 3240
imp 3241 89
* 246 362
s 3243
= 7 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 5
= 449 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
= 2960 3193
imp 3258 89
all 3259
imp 3260 89
+ 3198 2958
= 449 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3257 3269
imp 3242 3270
= 169 2957
imp 3272 89
all 3273
imp 3274 89
* 366 449
s 3276
= 3012 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 3010
= 501 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 915 3290
imp 3275 3291
all 3292
spec 3293 5 1302
spec 3271 1 3294
mp 3168 3295 1302
all 3227
s 3009
= 169 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 949
all 3303
all 3304
= 386 2912
imp 3306 89
all 3307
imp 3308 89
imp 333 3257
imp 3309 3310
imp 3305 3311
v n12
s 3313
= 169 3314
imp 3315 89
all 3316
imp 3317 89
* 168 939
s 3319
= 7 3320
imp 3321 89
all 3322
imp 3323 89
* 1 3320
+ 3325 5
= 2957 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3324 3331
imp 3332 89
imp 3333 915
imp 3318 3334
all 3335
all 3336
imp 2883 915
imp 3008 3338
imp 3337 3339
all 3340
* 168 2957
s 3342
= 7 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 5
= 3009 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 948
imp 805 3357
all 3358
all 3359
imp 820 948
imp 956 3361
imp 3360 3362
all 3363
all 3364
* 168 3009
s 3366
= 7 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 5
= 3313 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
= 2957 813
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 811 3385
imp 3386 89
imp 3380 3387
imp 805 3388
all 3389
all 3390
= 501 861
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 859 3396
imp 3397 89
imp 3398 3333
imp 956 3399
imp 3391 3400
all 3401
all 3402
all 3403
* 168 3313
s 3405
= 7 3406
imp 3407 89
all 3408
imp 3409 89
v n13
* 1 3406
+ 3412 5
= 3411 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3410 3418
imp 3419 89
imp 3420 820
imp 805 3421
all 3422
all 3423
imp 963 3356
imp 956 3425
imp 3424 3426
all 3427
all 3428
all 3429
all 3430
v n14
= 3432 941
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 938 3437
imp 3438 89
imp 3439 820
imp 805 3440
all 3441
all 3442
= 3313 813
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 811 3448
imp 3449 89
imp 963 3450
imp 956 3451
imp 3443 3452
all 3453
all 3454
all 3455
all 3456
all 3457
spec 972 225 1302
spec 3458 127 3459
spec 3431 112 3460
spec 3404 17 3461
spec 3365 2793 3462
spec 3341 5 3463
spec 3312 1 3464
mp 3297 3465 1302
mp 2836 3466 1302
mp 292 3467 1302
mp 2883 3296 3468
mp 3183 3238 3469
intro 3470
= 25 501
imp 3472 89
all 3473
imp 3474 89
imp 1867 89
imp 3476 1293
imp 121 3477
spec 210 5 1302
spec 3478 449 3479
= 386 6
imp 3481 89
all 3482
imp 3483 89
imp 3484 121
spec 620 5 1302
spec 3485 449 3486
mp 2836 3487 1302
mp 3475 3480 3488
mp 3164 3489 1302
mp 3168 3471 3490
mp 1413 1302 3491
intro 3492
* 17 2957
s 3494
+ 3495 1
* 2166 127
s 3497
= 3496 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 3494
= 225 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
= 1 17
refl 5
law 3513
subst 3512 5 449 1302 3514
s 2912
* 3516 127
s 3517
= 2960 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 2958
= 225 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
* 2832 112
s 3532
= 7 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 5
= 127 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
+ 2793 1
= 3547 3533
imp 3548 89
all 3549
imp 3550 89
+ 3538 449
= 127 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
+ 2832 1
* 2912 127
s 3561
= 3560 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 501
= 225 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
= 7 3562
imp 3576 89
all 3577
imp 3578 89
+ 3567 5
= 225 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
= 449 1
imp 3587 3588
imp 3575 3589
* 3004 225
s 3591
= 169 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 17
= 362 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 7 3592
imp 3606 89
all 3607
imp 3608 89
+ 3597 5
= 362 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 104
imp 3605 3618
all 3619
= 169 3244
imp 3621 89
all 3622
imp 3623 89
+ 3249 17
= 449 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3624 3630
imp 3631 89
imp 3257 104
imp 3632 3633
all 3634
all 3635
= 501 314
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 312 3641
imp 3642 89
= 501 326
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 325 3648
imp 3649 89
imp 3650 104
imp 3643 3651
all 3652
all 3653
all 3654
spec 339 112 1302
spec 3655 17 3656
spec 3636 449 3657
spec 3620 362 3658
spec 3590 1 3659
* 2832 225
s 3661
= 3547 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 449
= 362 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
= 3560 2832
imp 3676 89
all 3677
imp 3678 89
+ 2912 1
= 3680 2912
imp 3681 89
all 3682
imp 3683 89
* 2912 362
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 449 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 3587
imp 3684 3700
spec 3227 449 1302
spec 3701 362 3702
spec 92 2793 1302
mp 3679 3703 3704
mp 3675 3705 1302
mp 3559 3660 3706
= 169 734
imp 3708 89
all 3709
imp 3710 89
* 1 734
+ 3712 17
= 225 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
subst 3720 5 449 1302 1302
mp 3546 3707 3721
subst 3531 362 1 3722 1302
subst 3511 449 5 3515 3723
mp 1413 1302 3724
intro 3725
mp 3164 3493 3726
intro 3727
dne 3728
intro 3729
intro 3730
gen 3731
gen 3732
mp 2839 1302 3733
mp 2858 3734 1302
intro 3735
mp 2861 3162 3736
intro 3737
mp 2864 3102 3738
intro 3739
mp 3100 3101 3740
intro 3741
intro 3742
mp 2887 1302 1302
intro 3744
intro 3745
mp 2889 1302 3746
intro 3747
dne 3748
mp 2887 3743 3749
intro 3750
mp 2858 1302 1302
intro 3752
intro 3753
mp 2889 1302 3754
intro 3755
dne 3756
mp 2858 3751 3757
intro 3758
mp 2890 3759 1302
mp 3059 1302 3760
intro 3761
gen 3762
mp 2892 1302 3763
intro 3764
dne 3765
mp 3003 1302 3766
intro 3767
gen 3768
mp 2895 2956 3769
intro 3770
dne 3771
intro 3772
mp 896 1302 1302
intro 3774
intro 3775
mp 978 1302 3776
intro 3777
dne 3778
mp 896 3773 3779
intro 3780
mp 976 1302 1302
intro 3782
intro 3783
mp 978 1302 3784
intro 3785
dne 3786
mp 976 3781 3787
intro 3788
mp 979 1302 1302
intro 3790
intro 3791
mp 981 1302 3792
intro 3793
dne 3794
mp 979 3789 3795
intro 3796
mp 357 1302 1302
intro 3798
intro 3799
mp 981 1302 3800
intro 3801
dne 3802
mp 357 3797 3803
intro 3804
mp 982 3805 1302
mp 2870 1302 3806
intro 3807
gen 3808
mp 984 1302 3809
intro 3810
dne 3811
mp 2831 1302 3812
intro 3813
gen 3814
mp 987 1302 3815
intro 3816
dne 3817
intro 3818
gen 3819
gen 3820
gen 3821
mp 1019 2792 3822
intro 3823
* 246 449
s 3825
= 7 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 5
= 501 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
all 3840
imp 948 89
all 3842
imp 3843 89
= 2957 285
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 283 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
all 3854
spec 442 362 1302
spec 3855 225 3856
spec 3844 5 3857
= 169 3826
imp 3859 89
all 3860
imp 3861 89
+ 3831 17
= 501 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
* 223 501
s 3871
= 7 3872
imp 3873 89
all 3874
imp 3875 89
* 1 3872
+ 3877 5
= 939 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3876 3883
imp 3884 89
= 169 693
imp 3886 89
all 3887
imp 3888 89
* 1 693
+ 3890 17
= 362 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 7 693
imp 3899 89
all 3900
imp 3901 89
+ 3890 5
= 362 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
* 223 362
s 3911
= 169 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 17
= 449 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
= 7 3912
imp 3926 89
all 3927
imp 3928 89
+ 3917 5
= 449 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3929 3935
imp 3936 89
imp 3937 104
imp 3925 3938
* 226 449
s 3940
= 169 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 17
= 501 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
= 7 3941
imp 3955 89
all 3956
imp 3957 89
+ 3946 5
= 501 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 104
imp 3954 3967
all 3968
* 246 501
s 3970
= 169 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 17
= 939 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
= 7 3971
imp 3985 89
all 3986
imp 3987 89
+ 3976 5
= 939 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3988 3994
imp 3995 89
imp 3996 104
imp 3984 3997
all 3998
all 3999
= 2957 314
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 312 4005
imp 4006 89
= 2957 326
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 325 4012
imp 4013 89
imp 4014 104
imp 4007 4015
all 4016
all 4017
all 4018
spec 339 225 1302
spec 4019 127 4020
spec 4000 17 4021
spec 3969 1 4022
spec 3939 5 4023
= 224 225
imp 4025 89
all 4026
imp 4027 89
imp 3885 3937
imp 4028 4029
imp 900 3334
all 4031
spec 4032 17 1302
spec 4030 1 4033
mp 2052 4034 1302
mp 3839 4035 1302
mp 3910 4024 4036
mp 3898 4037 1302
subst 3885 1 5 4038 1302
mp 3870 1302 4039
intro 4040
gen 4041
mp 3841 3858 4042
intro 4043
dne 4044
intro 4045
intro 4046
intro 4047
gen 4048
gen 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
mp 973 3824 4055
intro 4056
imp 677 636
imp 597 4058
all 4059
+ 225 17
+ 4061 1
= 4062 5
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
imp 4069 89
imp 597 4070
imp 4071 89
imp 4072 89
all 4073
+ 362 112
+ 4075 1
= 4076 5
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 639 4081
imp 4082 89
imp 4083 89
imp 597 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
spec 649 113 1302
spec 4089 5 4090
imp 948 292
imp 500 4092
all 4093
all 4094
imp 4095 89
imp 571 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 915 868
imp 900 4105
all 4106
all 4107
imp 4108 89
all 4109
+ 225 1
= 4111 5
imp 4112 89
all 4113
imp 4114 89
= 8 225
imp 4116 89
all 4117
imp 4118 89
imp 4119 636
imp 597 4120
all 4121
+ 362 1
= 4123 5
imp 4124 89
all 4125
imp 4126 89
imp 948 868
imp 500 4128
all 4129
all 4130
imp 4131 89
all 4132
imp 4133 89
imp 4127 4134
imp 4122 4135
imp 597 4136
+ 449 1
= 4138 5
imp 4139 89
all 4140
imp 4141 89
imp 3333 868
imp 805 4143
all 4144
all 4145
imp 4146 89
all 4147
imp 4148 89
imp 4142 4149
imp 639 4150
imp 597 4151
all 4152
+ 501 1
= 4154 5
imp 4155 89
all 4156
imp 4157 89
= 3009 813
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 811 4163
imp 4164 89
imp 4165 868
imp 805 4166
all 4167
all 4168
imp 4169 89
all 4170
imp 4171 89
imp 4158 4172
imp 639 4173
imp 597 4174
all 4175
all 4176
spec 881 127 1302
spec 4177 112 4178
spec 4153 17 4179
spec 4137 1 4180
mp 597 4181 1302
mp 4060 4182 1302
= 4111 4061
imp 4184 89
all 4185
imp 4186 89
= 4123 4075
imp 4188 89
all 4189
imp 4190 89
imp 4080 4127
imp 4191 4192
= 4138 17
imp 4194 89
all 4195
imp 4196 89
imp 108 4142
imp 4197 4198
all 4199
+ 127 5
spec 125 127 1302
spec 4200 4201 4202
spec 4193 1 4203
= 4201 4201
spec 4185 5 1302
refl 4201
law 4207
mp 4205 4206 4208
intro 4209
mp 4187 4204 4210
mp 4066 4211 1302
mp 4115 4183 4212
* 444 5
s 4214
= 1485 4215
imp 4216 89
all 4217
imp 4218 89
* 1 4215
+ 4220 225
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4219 4226
imp 4227 89
imp 3333 292
imp 3168 4229
all 4230
all 4231
imp 4232 89
imp 4228 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
* 226 112
s 4242
= 224 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 127
= 5 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
= 127 2876
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 2874 4261
imp 4262 89
= 112 2876
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 2874 4268
imp 4269 89
imp 4263 4270
imp 500 4271
all 4272
all 4273
imp 4274 89
imp 4256 4275
imp 4276 89
imp 4277 89
all 4278
imp 4119 725
imp 597 4280
all 4281
= 8 362
imp 4283 89
all 4284
imp 4285 89
imp 4286 791
imp 597 4287
all 4288
* 444 127
s 4290
= 169 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 17
= 5 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
= 225 813
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 811 4309
imp 4310 89
imp 4311 827
imp 3168 4312
all 4313
all 4314
imp 4315 89
imp 4304 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 632 4321
imp 4289 4322
imp 787 4323
imp 632 681
imp 597 4325
all 4326
= 5 3891
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 3889 4332
imp 4333 89
= 362 908
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 906 4339
imp 4340 89
= 112 908
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 906 4346
imp 4347 89
imp 4341 4348
imp 805 4349
all 4350
all 4351
imp 4352 89
imp 4334 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 677 4358
imp 4327 4359
imp 673 4360
all 4361
spec 843 1 1302
spec 842 5 4363
spec 4362 112 4364
spec 4324 17 4365
mp 593 4366 1302
mp 4282 4367 1302
= 4076 17
imp 4369 89
all 4370
imp 4371 89
= 113 4075
imp 4373 89
all 4374
imp 4375 89
+ 449 127
= 128 4377
imp 4378 89
all 4379
imp 4380 89
+ 4377 1
= 4382 5
imp 4383 89
all 4384
imp 4385 89
imp 4386 853
imp 4381 4387
= 4111 17
imp 4389 89
all 4390
imp 4391 89
imp 108 4115
imp 4392 4393
all 4394
spec 125 17 1302
spec 4395 4061 4396
spec 4388 5 4397
+ 17 225
= 4399 4061
spec 4374 225 1302
+ 1 112
= 113 4402
spec 15 17 1302
spec 4403 225 4404
mp 4400 4401 4405
intro 4406
mp 4376 4398 4407
mp 4372 4408 1302
mp 117 4368 4409
+ 444 1
* 2793 5
s 4412
= 4411 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 362
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
= 169 939
imp 4427 89
all 4428
imp 4429 89
imp 3356 292
imp 4430 4431
all 4432
all 4433
imp 4434 89
imp 4426 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 4441 1 1302
imp 948 4270
imp 500 4445
all 4446
all 4447
imp 4448 89
imp 4256 4449
imp 4450 89
spec 4236 17 1302
mp 4256 1302 1302
= 386 501
imp 4454 89
all 4455
imp 4456 89
= 225 3250
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 3248 4462
imp 4463 89
= 127 3250
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 3248 4469
imp 4470 89
imp 4464 4471
imp 4457 4472
= 225 908
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 906 4478
imp 4479 89
imp 4341 4480
imp 4430 4481
all 4482
spec 4483 5 1302
spec 4473 1 4484
mp 500 4485 1302
* 246 939
s 4487
= 7 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 5
= 2957 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 4464
imp 4457 4502
imp 3356 4341
imp 4430 4504
all 4505
spec 4506 5 1302
spec 4503 1 4507
mp 500 4508 1302
mp 948 4509 1302
mp 4263 4486 4510
intro 4511
intro 4512
gen 4513
gen 4514
mp 4448 4453 4515
intro 4516
mp 4451 4452 4517
intro 4518
mp 4238 4444 4519
intro 4520
intro 4521
mp 4274 1302 1302
intro 4523
intro 4524
mp 4276 1302 4525
intro 4526
dne 4527
mp 4274 4522 4528
intro 4529
intro 4453
intro 4531
mp 4276 1302 4532
intro 4533
dne 4534
mp 4256 4530 4535
intro 4536
mp 4277 4537 1302
mp 4443 1302 4538
intro 4539
gen 4540
mp 4279 4410 4541
intro 4542
dne 4543
mp 4241 1302 4544
intro 4545
gen 4546
mp 4110 4213 4547
intro 4548
dne 4549
intro 4550
mp 4066 1302 1302
intro 4552
intro 4553
mp 4068 1302 4554
intro 4555
dne 4556
mp 4066 4551 4557
intro 4558
mp 4060 1302 1302
intro 4560
intro 4561
mp 4068 1302 4562
intro 4563
dne 4564
mp 4060 4559 4565
intro 4566
mp 4069 1302 1302
intro 4568
intro 4569
mp 4071 1302 4570
intro 4571
dne 4572
mp 4069 4567 4573
intro 4574
mp 597 1302 1302
intro 4576
intro 4577
mp 4071 1302 4578
intro 4579
dne 4580
mp 597 4575 4581
intro 4582
mp 4072 4583 1302
mp 4104 1302 4584
intro 4585
gen 4586
mp 4074 4091 4587
intro 4588
dne 4589
gen 4590
gen 4591
gen 4592
gen 4593
mp 932 4057 4594
intro 4595
= 169 127
imp 4597 89
all 4598
imp 4599 89
imp 915 4270
imp 4600 4601
all 4602
all 4603
imp 4604 89
all 4605
imp 4606 89
imp 632 4607
all 4608
= 25 17
imp 4610 89
all 4611
imp 4612 89
spec 4608 5 1302
spec 92 5 1302
mp 4613 4614 4615
intro 4616
= 169 223
imp 4618 89
all 4619
imp 4620 89
imp 4621 4601
all 4622
all 4623
imp 4624 89
all 4625
imp 4626 89
imp 732 4627
imp 4608 4628
all 4629
imp 361 869
all 4631
all 4632
imp 4633 89
all 4634
imp 4635 89
imp 2754 4636
ind 4608
= 0 285
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 283 4643
imp 4644 89
imp 2883 4645
imp 361 4646
all 4647
all 4648
spec 4634 0 1302
mp 4649 4650 2780
intro 4651
intro 4652
mp 4637 4638 4653
mp 632 1302 1302
= 169 226
imp 4656 89
all 4657
imp 4658 89
imp 948 827
imp 4659 4660
all 4661
all 4662
imp 4663 89
all 4664
imp 4665 89
imp 3257 89
all 4667
imp 915 89
all 4669
imp 4670 89
= 939 285
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 283 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
all 4681
spec 442 225 1302
spec 4682 127 4683
spec 4671 5 4684
imp 3333 4348
imp 448 4686
all 4687
all 4688
imp 4689 89
all 4690
imp 4691 89
* 223 225
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 17
= 5 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 4480 4348
imp 900 4708
all 4709
all 4710
imp 4711 89
imp 4707 4712
imp 4713 89
imp 4714 89
all 4715
= 415 225
imp 4717 89
all 4718
imp 4719 89
= 59 362
imp 4721 89
all 4722
imp 4723 89
imp 4119 4724
imp 597 4725
all 4726
* 226 362
s 4728
= 169 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 17
= 5 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
= 362 941
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 938 4747
imp 4748 89
= 112 941
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 938 4754
imp 4755 89
imp 4749 4756
imp 500 4757
all 4758
all 4759
imp 4760 89
imp 4742 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4119 4766
imp 4727 4767
imp 4720 4768
= 415 362
imp 4770 89
all 4771
imp 4772 89
= 59 449
imp 4774 89
all 4775
imp 4776 89
imp 632 4777
imp 597 4778
all 4779
= 5 3863
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 3862 4785
imp 4786 89
= 449 3326
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 3324 4792
imp 4793 89
= 112 3326
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 3324 4799
imp 4800 89
imp 4794 4801
imp 805 4802
all 4803
all 4804
imp 4805 89
imp 4787 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4286 4811
imp 4780 4812
imp 4773 4813
all 4814
= 501 813
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 811 4820
imp 4821 89
imp 4822 827
imp 805 4823
all 4824
all 4825
imp 4826 89
imp 801 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 632 4832
imp 794 4833
imp 787 4834
all 4835
all 4836
spec 843 5 1302
spec 4837 112 4838
spec 4815 17 4839
spec 4769 1 4840
mp 673 4841 1302
= 8 449
imp 4843 89
all 4844
imp 4845 89
imp 4846 4724
imp 597 4847
spec 4848 1 1302
mp 597 4849 1302
= 128 362
imp 4851 89
all 4852
imp 4853 89
= 25 225
imp 4855 89
all 4856
imp 4857 89
imp 4115 108
imp 4858 4859
spec 125 1 1302
spec 124 112 4861
spec 4860 225 4862
mp 677 4863 1302
mp 4854 4864 1302
mp 4286 4850 4865
intro 4866
intro 4867
gen 4868
mp 684 4842 4869
= 4138 127
imp 4871 89
all 4872
imp 4873 89
imp 4158 108
imp 3475 4875
spec 124 362 4861
spec 4876 112 4877
* 223 449
s 4879
= 7 4880
imp 4881 89
all 4882
imp 4883 89
* 1 4880
+ 4885 5
= 501 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4884 4891
imp 4892 89
= 8 501
imp 4894 89
all 4895
imp 4896 89
imp 4893 4897
= 8 939
imp 4899 89
all 4900
imp 4901 89
imp 948 4902
all 4903
= 8 2957
imp 4905 89
all 4906
imp 4907 89
imp 3851 4908
all 4909
all 4910
spec 848 362 1302
spec 4911 225 4912
spec 4904 17 4913
spec 4898 1 4914
mp 3257 4915 1302
mp 4846 4878 4916
mp 4874 4917 1302
mp 677 4870 4918
imp 3356 4756
imp 2797 4920
all 4921
all 4922
imp 4923 89
all 4924
imp 4925 89
spec 4924 1 1302
= 5 225
imp 4928 89
= 386 449
imp 4930 89
all 4931
imp 4932 89
= 362 3989
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 3988 4938
imp 4939 89
= 127 3989
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 3988 4945
imp 4946 89
imp 4940 4947
imp 4933 4948
= 225 3326
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 3324 4954
imp 4955 89
imp 4794 4956
imp 3168 4957
all 4958
spec 4959 5 1302
spec 4949 1 4960
mp 900 4961 1302
* 246 2957
s 4963
= 7 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 5
= 3009 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4977 4940
imp 4933 4978
imp 3380 4794
imp 3168 4980
all 4981
spec 4982 5 1302
spec 4979 1 4983
mp 900 4984 1302
mp 3333 4985 1302
mp 4480 4962 4986
intro 4987
= 25 362
imp 4989 89
all 4990
imp 4991 89
spec 3478 225 3479
spec 3485 225 3486
mp 448 4994 1302
mp 4992 4993 4995
mp 4929 4996 1302
mp 900 4988 4997
mp 4348 1302 4998
intro 4999
* 6 501
s 5001
= 169 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 17
= 127 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
subst 3512 5 225 1302 3514
* 444 939
s 5017
= 7 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 5
= 2957 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
* 2793 501
s 5032
= 7 5033
imp 5034 89
all 5035
imp 5036 89
* 1 5033
+ 5038 5
= 127 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 5037 5044
imp 5045 89
= 224 5018
imp 5047 89
all 5048
imp 5049 89
+ 5023 127
= 2957 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
* 2793 2957
s 5059
= 1485 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 225
= 3009 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
= 7 5060
imp 5074 89
all 5075
imp 5076 89
+ 5065 5
= 3009 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
= 127 1
imp 5085 5086
imp 5073 5087
* 2832 3009
s 5089
= 169 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 17
= 3313 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
= 7 5090
imp 5104 89
all 5105
imp 5106 89
+ 5095 5
= 3313 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 104
imp 5103 5116
all 5117
* 246 3313
s 5119
= 169 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 17
= 3411 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
= 7 5120
imp 5134 89
all 5135
imp 5136 89
+ 5125 5
= 3411 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
imp 5145 104
imp 5133 5146
all 5147
all 5148
= 3432 314
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 312 5154
imp 5155 89
= 3432 326
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 325 5161
imp 5162 89
imp 5163 104
imp 5156 5164
all 5165
all 5166
all 5167
spec 339 939 1302
spec 5168 501 5169
spec 5149 225 5170
spec 5118 112 5171
spec 5088 1 5172
mp 5058 5173 1302
mp 5031 5174 1302
subst 5046 112 1 5175 1302
intro 5176
* 6 2957
s 5178
= 169 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 17
= 3009 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
= 1 362
refl 225
law 5194
subst 5193 225 5 5016 5195
subst 5192 5 225 5196 1302
mp 5031 5177 5197
subst 5015 225 5 5016 5198
mp 4348 1302 5199
intro 5200
mp 4929 5000 5201
intro 5202
dne 5203
intro 5204
intro 5205
gen 5206
gen 5207
mp 4689 4927 5208
intro 5209
intro 5210
mp 4711 1302 1302
intro 5212
intro 5213
mp 4713 1302 5214
intro 5215
dne 5216
mp 4711 5211 5217
intro 5218
mp 4707 1302 1302
intro 5220
intro 5221
mp 4713 1302 5222
intro 5223
dne 5224
mp 4707 5219 5225
intro 5226
mp 4714 5227 1302
mp 4926 1302 5228
intro 5229
gen 5230
mp 4716 4919 5231
intro 5232
dne 5233
mp 4692 1302 5234
intro 5235
gen 5236
mp 4668 4685 5237
intro 5238
dne 5239
mp 4666 1302 5240
intro 5241
gen 5242
mp 4606 4655 5243
intro 5244
dne 5245
intro 5246
imp 186 108
imp 2224 5248
spec 124 193 4861
spec 5249 17 5250
spec 102 1 1302
mp 102 5251 5252
mp 732 5253 1302
mp 632 5247 5254
intro 5255
intro 5256
gen 5257
mp 4630 4654 5258
mp 4609 4617 5259
intro 5260
intro 5261
intro 5262
gen 5263
gen 5264
gen 5265
gen 5266
mp 882 4596 5267
intro 5268
mp 289 1302 1302
intro 5270
intro 5271
mp 291 1302 5272
intro 5273
dne 5274
+ 5 284
= 5276 127
spec 4856 284 1302
* 5 308
+ 17 5279
= 5280 1
= 1 225
refl 127
law 5283
subst 5282 127 285 1302 5284
spec 1805 284 1806
subst 5281 285 127 5285 5286
mp 5277 5278 5287
intro 5288
mp 4858 1302 5289
intro 5290
gen 5291
mp 288 5275 5292
intro 5293
dne 5294
intro 5295
gen 5296
gen 5297
gen 5298
gen 5299
mp 849 5269 5300
intro 5301
= 7 127
imp 5303 89
all 5304
imp 5305 89
* 6 225
s 5307
* 5308 1
* 4694 17
s 5310
= 5309 5311
imp 5312 89
all 5313
imp 5314 89
imp 5306 5315
all 5316
imp 5317 89
all 5318
imp 204 681
imp 597 5320
all 5321
* 6 362
s 5323
* 5324 1
* 3244 17
s 5326
= 5325 5327
imp 5328 89
all 5329
imp 5330 89
imp 732 5331
all 5332
imp 5333 89
all 5334
imp 5335 89
imp 5322 5336
imp 673 5337
spec 749 17 1302
spec 5338 5 5339
mp 787 5340 1302
mp 794 5341 1302
= 386 4694
imp 5343 89
all 5344
imp 5345 89
+ 4699 112
= 5 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
imp 915 4348
imp 900 5355
all 5356
all 5357
imp 5358 89
imp 5354 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
* 308 5
s 5365
* 307 225
+ 5367 17
* 5366 5368
+ 225 5369
= 5370 314
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 312 5375
imp 5376 89
* 4729 112
s 5378
* 4728 449
+ 5380 127
* 5379 5381
+ 449 5382
= 5383 813
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 811 5388
imp 5389 89
imp 820 5390
imp 805 5391
all 5392
all 5393
imp 5394 89
imp 5377 5395
imp 5396 89
s 293
* 278 127
+ 5399 5
* 5398 5400
+ 127 5401
spec 5362 5402 1302
= 25 307
imp 5404 89
all 5405
imp 5406 89
imp 121 3484
spec 175 5 1302
spec 5408 278 5409
= 128 307
imp 5411 89
all 5412
imp 5413 89
= 25 127
imp 5415 89
all 5416
imp 5417 89
= 113 225
imp 5419 89
all 5420
imp 5421 89
imp 4115 121
imp 5422 5423
= 128 17
imp 5425 89
all 5426
imp 5427 89
imp 108 853
imp 5428 5429
all 5430
spec 125 5 1302
spec 5431 112 5432
spec 5424 278 5433
mp 5418 5434 1302
+ 3126 1
= 5436 307
imp 5437 89
all 5438
imp 5439 89
= 128 3126
imp 5441 89
all 5442
imp 5443 89
* 51 225
= 4111 5445
imp 5446 89
all 5447
imp 5448 89
+ 5445 1
= 5450 5
imp 5451 89
all 5452
imp 5453 89
imp 5454 4115
imp 5449 5455
= 4123 17
imp 5457 89
all 5458
imp 5459 89
imp 108 4127
imp 5460 5461
all 5462
spec 125 112 1302
spec 5463 3103 5464
spec 5456 278 5465
= 112 3103
imp 5086 4115
spec 110 112 1302
spec 5468 3103 5469
= 1 3126
spec 56 112 1302
refl 3103
law 5473
subst 5471 3103 112 5472 5474
mp 5467 5470 5475
mp 5444 5466 5476
= 128 127
imp 5478 89
all 5479
imp 5480 89
= 415 246
imp 5482 89
all 5483
imp 5484 89
= 415 223
imp 5486 89
all 5487
imp 5488 89
= 5450 231
imp 5490 89
all 5491
imp 5492 89
imp 4115 5493
imp 5489 5494
= 415 226
imp 5496 89
all 5497
imp 5498 89
+ 1758 1
= 5500 521
imp 5501 89
all 5502
imp 5503 89
imp 108 5504
imp 5499 5505
all 5506
= 5500 148
imp 5508 89
all 5509
imp 5510 89
imp 108 5511
imp 787 5512
all 5513
all 5514
spec 157 51 1302
spec 5515 168 5516
spec 5507 112 5517
spec 5495 112 5518
spec 419 17 1302
mp 5485 5519 5520
spec 92 112 1302
mp 5481 5521 5522
mp 5440 5477 5523
mp 5414 5435 5524
mp 5407 5410 5525
mp 312 1302 5526
* 1 5400
+ 5528 127
* 5529 279
+ 5530 5
= 5402 5531
spec 5372 5529 1302
s 764
* 5534 5368
+ 225 5535
* 1 5368
+ 5537 225
* 5538 308
+ 5539 17
= 5536 5540
* 4694 1
s 5542
* 4693 362
+ 5544 5
* 5543 5545
+ 362 5546
* 1 5545
+ 5548 362
* 5549 4694
+ 5550 5
= 5547 5551
all 5552
* 4729 1
s 5554
* 4728 17
+ 5556 5
* 5555 5557
+ 17 5558
* 1 5557
+ 5560 17
* 5561 4729
+ 5562 5
= 5559 5563
all 5564
all 5565
spec 762 278 1302
spec 5566 127 5567
spec 5553 5 5568
spec 5541 1 5569
mp 5532 5533 5570
intro 5571
mp 5374 5527 5572
intro 5573
mp 5377 1302 5574
* 807 1
= 5576 5382
imp 5577 89
all 5578
imp 5579 89
* 3826 1
= 5581 5
imp 5582 89
all 5583
imp 5584 89
+ 501 5
= 5586 3863
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 3862 5591
imp 5592 89
imp 5585 5593
imp 3870 5594
+ 5544 112
* 5311 5596
= 169 3872
imp 5598 89
all 5599
imp 5600 89
+ 3877 17
= 939 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
* 3872 1
= 5610 5
imp 5611 89
all 5612
imp 5613 89
+ 939 5
= 5615 5602
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5601 5620
imp 5621 89
imp 5614 5622
imp 5609 5623
all 5624
= 169 4488
imp 5626 89
all 5627
imp 5628 89
+ 4493 17
= 2957 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
* 4488 1
= 5638 5
imp 5639 89
all 5640
imp 5641 89
+ 2957 5
= 5643 5630
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5629 5648
imp 5649 89
imp 5642 5650
imp 5637 5651
all 5652
all 5653
= 3009 314
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 312 5659
imp 5660 89
+ 3009 5
= 5662 314
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 312 5667
imp 5668 89
imp 768 5669
imp 5661 5670
all 5671
all 5672
all 5673
spec 782 362 1302
spec 5674 225 5675
spec 5654 5 5676
spec 5625 1 5677
spec 5595 5597 5678
mp 820 5679 1302
= 5576 5379
imp 5681 89
all 5682
imp 5683 89
* 444 449
s 5685
* 5686 127
s 5687
= 5581 5688
imp 5689 89
all 5690
imp 5691 89
* 5688 5
= 5581 5693
imp 5694 89
all 5695
imp 5696 89
imp 5692 5697
= 5610 17
imp 5699 89
all 5700
imp 5701 89
= 5610 69
imp 5703 89
all 5704
imp 5705 89
imp 5702 5706
all 5707
spec 617 5308 1302
spec 5708 5311 5709
spec 5698 5596 5710
= 7 362
imp 5712 89
all 5713
imp 5714 89
* 6 449
s 5716
* 5717 1
= 5718 5688
imp 5719 89
all 5720
imp 5721 89
imp 5715 5722
spec 5723 5 1302
mp 805 5724 1302
mp 5684 5711 5725
mp 5580 5680 5726
intro 5727
intro 5728
gen 5729
gen 5730
mp 5394 5575 5731
intro 5732
mp 5397 5403 5733
intro 5734
mp 5364 1302 5735
intro 5736
gen 5737
mp 5319 5342 5738
intro 5739
dne 5740
intro 5741
intro 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 844 5302 5748
intro 5749
mp 312 1302 1302
intro 5751
intro 5752
mp 320 1302 5753
intro 5754
dne 5755
mp 312 1302 5756
mp 318 1302 1302
intro 5758
intro 5759
mp 320 1302 5760
intro 5761
dne 5762
+ 362 17
= 5764 5347
imp 5765 89
all 5766
imp 5767 89
= 5542 17
imp 5769 89
all 5770
+ 449 112
+ 4734 127
= 5772 5773
imp 5774 89
all 5775
imp 5776 89
* 8 4694
+ 5778 112
= 5764 5779
spec 5775 8 1302
* 18 4729
+ 5782 127
= 4402 5783
* 5 4694
+ 5785 112
= 1 449
refl 362
law 5788
subst 5787 362 5786 1302 5789
* 17 4729
+ 5791 127
+ 5792 1
= 5793 5783
* 4729 5
= 1 5795
refl 5542
law 5797
subst 5796 5542 17 1302 5798
subst 1493 17 5542 5799 1499
+ 5792 5795
= 5801 1
* 127 225
* 1 5803
* 1 225
* 5 5803
+ 1020 112
+ 5806 5807
+ 5 5808
+ 5805 5809
+ 5804 5810
+ 1 5811
= 1 5783
= 5783 1
+ 5806 1020
+ 5 5815
+ 5805 5816
+ 5804 5817
+ 1 5818
+ 5819 112
* 225 362
* 5 5821
* 17 5821
* 17 362
+ 5823 5824
+ 17 5825
+ 363 5826
+ 5822 5827
+ 5 5828
+ 5829 127
= 5830 1
+ 5818 112
+ 1 5832
+ 5828 127
+ 5 5834
= 5835 8
= 5834 1
+ 5817 112
+ 5804 5838
+ 5827 127
+ 5822 5840
+ 5822 1
= 5841 5842
= 5840 1
+ 5816 112
+ 5805 5845
+ 5826 127
+ 363 5847
+ 363 1
= 5848 5849
= 5847 1
+ 5815 112
+ 5 5852
+ 5825 127
+ 17 5854
= 5855 25
+ 5825 1
+ 5824 1
+ 5823 5858
= 5857 5859
* 362 449
* 112 5861
+ 5862 5
+ 5863 1
+ 5862 8
= 5864 5865
all 5866
spec 23 5806 1302
spec 5867 1020 5868
spec 5860 112 5869
refl 5853
law 5871
subst 5856 5852 5808 5870 5872
+ 5826 1
+ 17 5857
= 5874 5875
+ 112 8
= 159 5877
all 5878
spec 23 5 1302
spec 5879 5815 5880
spec 5876 112 5881
subst 5851 5853 5809 5873 5882
refl 5846
law 5884
subst 5850 5845 5809 5883 5885
+ 5827 1
+ 363 5874
= 5887 5888
* 17 449
+ 5890 5
+ 5891 1
+ 5890 8
= 5892 5893
all 5894
spec 23 5805 1302
spec 5895 5816 5896
spec 5889 112 5897
subst 5844 5846 5810 5886 5898
refl 5839
law 5900
subst 5843 5838 5810 5899 5901
+ 5828 1
+ 5822 5887
= 5903 5904
* 17 5861
+ 5906 5
+ 5907 1
+ 5906 8
= 5908 5909
all 5910
spec 23 5804 1302
spec 5911 5817 5912
spec 5905 112 5913
subst 5837 5839 5811 5902 5914
refl 5833
law 5916
subst 5836 5832 5811 5915 5917
+ 5829 1
+ 5 5903
= 5919 5920
spec 23 1 1302
spec 22 5818 5922
spec 5921 112 5923
subst 5831 5833 5812 5918 5924
+ 1 127
= 5783 5926
= 5782 1
+ 5803 225
+ 51 5929
* 13 5930
+ 5 17
+ 5821 362
+ 51 5933
* 5932 5934
= 5935 1
+ 5804 5805
+ 1 5937
+ 5938 5816
+ 5822 363
+ 5 5940
+ 5941 5826
= 5942 1
+ 5937 5816
+ 1 5944
+ 5940 5826
+ 5 5946
= 5947 8
+ 5940 1
+ 5822 5849
= 5949 5950
spec 5911 5805 5912
spec 5951 5816 5952
refl 5945
law 5954
subst 5948 5944 5818 5953 5955
+ 5941 1
+ 5 5949
= 5957 5958
spec 22 5937 5922
spec 5959 5816 5960
subst 5943 5945 5819 5956 5961
* 1 5930
* 5 5930
+ 5963 5964
* 5 5934
* 17 5934
+ 5966 5967
= 5968 1
+ 5938 5964
+ 5941 5967
= 5971 5957
= 5967 1
* 5 5929
+ 1730 5974
* 17 5933
+ 1732 5976
= 5977 1
+ 5 5974
+ 17 5976
= 5980 25
+ 5821 1
* 17 5982
+ 5823 70
= 5983 5984
spec 1746 5803 1747
spec 5985 225 5986
refl 5979
law 5988
subst 5981 5974 5815 5987 5989
+ 1 5976
= 5977 5991
refl 5975
law 5993
subst 5992 1730 5 1736 5994
subst 5978 5979 5816 5990 5995
spec 1742 5929 1748
subst 5973 5975 5816 5996 5997
refl 5970
law 5999
subst 5972 5964 5816 5998 6000
+ 1 5967
= 5968 6002
= 5966 1
* 1 5929
+ 52 6005
* 5 5933
+ 1730 6007
= 6008 1
+ 1 6005
+ 5 6007
= 6011 8
* 5 5982
+ 5822 59
= 6013 6014
spec 73 5803 2307
spec 6015 225 6016
refl 6010
law 6018
subst 6012 6005 5937 6017 6019
+ 1 6007
= 6008 6021
refl 6006
law 6023
subst 6022 52 1 2300 6024
subst 6009 6010 5938 6020 6025
spec 2306 5929 2308
subst 6004 6006 5938 6026 6027
refl 5965
law 6029
subst 6003 5963 5938 6028 6030
subst 5969 5970 5939 6001 6031
* 5932 1
+ 59 70
= 6033 6034
spec 80 1 1302
spec 79 5 6036
spec 6035 5930 6037
subst 5936 5965 5939 6032 6038
subst 5936 5939 5819 5962 6039
* 13 4694
* 5932 4729
= 6042 6033
= 4729 1
+ 5929 51
+ 5933 51
= 6046 1
+ 51 225
+ 5803 6048
+ 5821 415
+ 51 5982
= 6050 6051
+ 5861 8
+ 5861 1
+ 5 6054
= 6053 6055
all 6056
spec 34 5803 1302
spec 6057 51 6058
spec 6052 225 6059
+ 225 51
+ 5803 6061
+ 5821 1259
= 6063 5982
+ 1 362
= 4123 6065
spec 15 225 1302
spec 6066 51 6067
refl 6062
law 6069
subst 6064 6061 6048 6068 6070
+ 5933 1
+ 5821 4123
= 6072 6073
+ 5861 5
+ 6075 1
= 6076 6053
all 6077
spec 23 5803 1302
spec 6078 225 6079
spec 6074 51 6080
subst 6047 6062 6049 6071 6081
subst 6047 6049 5930 6060 6082
s 5929
= 1 6046
+ 5929 0
s 6086
+ 5933 0
s 6088
= 6089 193
add0 5929
law 6091
refl 6087
law 6093
subst 6090 6086 5929 6092 6094
addS 5929 0
law 6096
subst 6047 6087 6084 6095 6097
refl 6045
law 6099
subst 6085 6045 6084 6098 6100
= 4729 193
= 4728 1
+ 51 127
* 6104 225
* 6048 362
= 6106 1
+ 225 5803
spec 6066 5803 6067
+ 5445 5803
* 51 362
+ 6111 5821
+ 1 5821
= 6112 6113
spec 56 225 1302
refl 6110
law 6116
subst 6114 5445 225 6115 6117
* 6048 1
* 225 1
+ 55 6120
= 6119 6121
spec 1796 127 1797
spec 6122 225 6123
subst 6107 6110 6108 6118 6124
subst 6107 6108 5929 6109 6125
* 1 362
= 4728 6127
= 226 1
+ 1 225
= 4111 6130
spec 15 127 1302
spec 6131 51 6132
= 1 6061
= 6061 1
+ 127 0
s 6136
+ 225 0
s 6138
= 6139 193
add0 127
law 6141
refl 6137
law 6143
subst 6140 6136 127 6142 6144
addS 127 0
law 6146
subst 6135 6137 223 6145 6147
refl 1524
law 6149
subst 6134 1524 223 6148 6150
subst 6129 1524 6104 6133 6151
refl 4693
law 6153
subst 6128 223 6104 6152 6154
subst 6103 6105 5929 6126 6155
refl 4694
law 6157
subst 6102 4693 5929 6156 6158
subst 6044 6084 6045 6101 6159
subst 6044 6045 5930 6083 6160
refl 6041
law 6162
subst 6043 4694 5930 6161 6163
= 5782 4734
spec 1805 1 1806
refl 5778
law 6167
subst 6165 8 13 6166 6168
subst 5928 6041 5931 6164 6169
subst 5928 5931 5819 6040 6170
refl 5779
law 6172
subst 5927 5778 5819 6171 6173
subst 5814 5820 5812 5925 6174
subst 5813 5779 5812 6175 6173
+ 5809 5938
+ 5824 127
+ 5823 6178
+ 17 6179
+ 6180 5941
= 6181 1
+ 5805 5808
+ 5804 6183
+ 1 6184
+ 5 6185
+ 363 6179
+ 5822 6187
+ 5 6188
+ 17 6189
= 6190 1
+ 5 6184
+ 1 6192
+ 17 6188
+ 5 6194
= 6195 8
= 6194 1
+ 5 6183
+ 5804 6198
+ 17 6187
+ 5822 6200
= 6201 5842
+ 17 5849
+ 363 25
= 6203 6204
+ 5 113
= 5877 6206
all 6207
spec 34 5 1302
spec 6208 5805 6209
spec 6205 5808 6210
refl 6199
law 6212
subst 6202 6198 5810 6211 6213
+ 17 5842
+ 5822 25
= 6215 6216
spec 6208 5804 6209
spec 6217 6183 6218
subst 6197 6199 5811 6214 6219
refl 6193
law 6221
subst 6196 6192 5811 6220 6222
spec 6208 1 6209
spec 32 6184 6224
subst 6191 6193 5812 6223 6225
+ 5808 5938
+ 5 6227
+ 6179 5941
+ 17 6229
= 6230 25
= 6229 1
+ 5805 5807
+ 5804 6233
+ 1 6234
+ 5806 6235
+ 363 6178
+ 5822 6237
+ 5 6238
+ 5823 6239
= 6240 1
+ 5806 6234
+ 1 6242
+ 5823 6238
+ 5 6244
= 6245 8
= 6244 1
+ 5806 6233
+ 5804 6248
+ 5823 6237
+ 5822 6250
= 6251 5842
+ 5823 5849
+ 5823 1
+ 363 6254
= 6253 6255
+ 5862 1
+ 5 6257
= 5865 6258
all 6259
spec 34 5806 1302
spec 6260 5805 6261
spec 6256 5807 6262
refl 6249
law 6264
subst 6252 6248 6183 6263 6265
+ 5823 5842
+ 5822 6254
= 6267 6268
spec 6260 5804 6261
spec 6269 6233 6270
subst 6247 6249 6184 6266 6271
refl 6243
law 6273
subst 6246 6242 6184 6272 6274
+ 5823 8
+ 5 6254
= 6276 6277
spec 6260 1 6261
spec 6278 6234 6279
subst 6241 6243 6185 6275 6280
+ 5807 5938
+ 5806 6282
+ 6178 5941
+ 5823 6284
= 6285 6254
= 6284 1
+ 5805 112
+ 5804 6288
+ 1 6289
+ 1020 6290
+ 363 127
+ 5822 6292
+ 5 6293
+ 5824 6294
= 6295 1
+ 1020 6289
+ 1 6297
+ 5824 6293
+ 5 6299
= 6300 8
= 6299 1
+ 1020 6288
+ 5804 6303
+ 5824 6292
+ 5822 6305
= 6306 5842
+ 5824 5849
+ 363 5858
= 6308 6309
* 112 449
+ 6311 8
+ 6311 1
+ 5 6313
= 6312 6314
all 6315
spec 34 1020 1302
spec 6316 5805 6317
spec 6310 112 6318
refl 6304
law 6320
subst 6307 6303 6233 6319 6321
+ 5824 5842
+ 5822 5858
= 6323 6324
spec 6316 5804 6317
spec 6325 6288 6326
subst 6302 6304 6234 6322 6327
refl 6298
law 6329
subst 6301 6297 6234 6328 6330
+ 5824 8
+ 5 5858
= 6332 6333
spec 6316 1 6317
spec 6334 6289 6335
subst 6296 6298 6235 6331 6336
+ 112 5938
+ 1020 6338
+ 127 5941
+ 5824 6340
= 6341 5858
= 6340 1
+ 112 5937
+ 1 6344
+ 127 5940
+ 5 6346
= 6347 8
= 6346 1
+ 112 5805
+ 5804 6350
+ 127 363
+ 5822 6352
= 6353 5842
= 128 5926
spec 15 112 1302
spec 6355 5805 6356
refl 6351
law 6358
subst 6354 6350 6288 6357 6359
+ 127 5842
+ 5822 128
= 6361 6362
+ 225 8
+ 5 4111
= 6364 6365
all 6366
spec 34 112 1302
spec 6367 5804 6368
spec 6363 5805 6369
subst 6349 6351 6289 6360 6370
refl 6345
law 6372
subst 6348 6344 6289 6371 6373
+ 127 8
+ 5 128
= 6375 6376
spec 6367 1 6368
spec 6377 5937 6378
subst 6343 6345 6290 6374 6379
refl 6339
law 6381
subst 6342 6338 6290 6380 6382
+ 6178 1
+ 5824 128
= 6384 6385
+ 6311 5
+ 6387 1
= 6388 6312
all 6389
spec 23 1020 1302
spec 6390 112 6391
spec 6386 5938 6392
subst 6287 6339 6291 6383 6393
subst 6287 6291 6235 6337 6394
refl 6283
law 6396
subst 6286 6282 6235 6395 6397
+ 6179 1
+ 5823 6384
= 6399 6400
spec 5867 5807 5868
spec 6401 5938 6402
subst 6232 6283 6236 6398 6403
subst 6232 6236 6185 6281 6404
refl 6228
law 6406
subst 6231 6227 6185 6405 6407
+ 6180 1
+ 17 6399
= 6409 6410
spec 5879 5808 5880
spec 6411 5938 6412
subst 6182 6228 6186 6408 6413
subst 6182 6186 5812 6226 6414
+ 5809 5542
+ 6180 5795
= 6417 6409
= 5795 1
* 5930 1
* 5934 5
= 6421 1
* 5929 1
+ 55 6423
* 5933 5
+ 343 6425
= 6426 1
+ 1 6423
+ 5 6425
= 6429 8
= 6425 1
* 5803 1
+ 6432 6120
* 5821 5
* 362 5
+ 6434 6435
= 6436 1
+ 5804 6120
+ 5822 6435
= 6439 5842
* 362 1
= 6441 6127
spec 66 225 1302
spec 6442 1 6443
refl 6438
law 6445
subst 6440 6120 5805 6444 6446
+ 1 6435
= 6436 6448
= 6434 1
* 127 5805
* 225 363
= 6452 1
* 1 127
* 6454 225
* 1020 1
* 5 6120
= 6456 6457
spec 86 1 1302
spec 85 127 6459
spec 6458 225 6460
* 127 1
* 6462 225
* 225 5
* 6464 362
= 6465 6127
= 6120 5805
spec 66 127 1302
spec 6467 1 6468
refl 6463
law 6470
subst 6466 6462 6454 6469 6471
= 1 6465
* 6464 1
* 225 59
= 6474 6475
* 6435 1
* 362 59
= 6477 6478
all 6479
spec 86 127 1302
spec 6480 1 6481
spec 6476 225 6482
subst 6473 6463 6451 6483 6471
subst 6453 6463 6455 6472 6484
subst 6453 6455 5804 6461 6485
* 127 6120
* 225 6435
= 6488 6120
refl 6487
law 6490
subst 6489 6120 5805 6444 6491
* 5821 1
* 225 6441
= 6493 6494
spec 6480 225 6481
spec 6495 1 6496
subst 6450 6487 6451 6492 6497
subst 6450 6451 5804 6486 6498
refl 6433
law 6500
subst 6449 6432 5804 6499 6501
subst 6437 6438 5937 6447 6502
* 5933 1
+ 6493 6441
= 6504 6505
* 6075 1
* 5861 1
+ 6508 59
= 6507 6509
all 6510
spec 80 5803 1302
spec 6511 225 6512
spec 6506 1 6513
subst 6431 6433 5937 6503 6514
refl 6428
law 6516
subst 6430 6423 5937 6515 6517
+ 1 6425
= 6426 6519
refl 6424
law 6521
subst 6520 55 1 2320 6522
subst 6427 6428 5938 6518 6523
* 5934 1
+ 55 6504
= 6525 6526
spec 1796 5929 1797
spec 6527 1 6528
subst 6422 6424 5938 6524 6529
= 5795 64
subst 6531 4694 5930 6161 5798
subst 6419 6420 5938 6530 6532
refl 6416
law 6534
subst 6418 5542 5938 6533 6535
+ 1 5795
= 5801 6537
= 5792 1
= 5792 5926
= 5791 1
= 5791 70
refl 5785
law 6543
subst 6542 4694 5930 6161 6544
subst 6541 5964 5816 5998 6545
refl 5786
law 6547
subst 6540 5785 5816 6546 6548
subst 6539 5845 5809 5883 6549
+ 5786 5542
refl 6551
law 6552
subst 6538 5786 5809 6550 6553
subst 5802 6416 6177 6536 6554
subst 5802 6177 5812 6415 6555
subst 5802 5812 5779 6176 6556
subst 5794 5542 17 5800 6557
subst 5784 5786 362 5790 6558
mp 5780 5781 6559
intro 6560
mp 5777 1302 6561
intro 6562
gen 6563
mp 5771 1302 6564
intro 6565
dne 6566
mp 5768 1302 6567
intro 6568
gen 6569
mp 317 5763 6570
intro 6571
dne 6572
mp 773 5757 6573
intro 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
gen 6581
mp 783 5750 6582
intro 6583
* 127 112
+ 6585 17
* 883 6586
+ 112 6587
= 6588 1
* 1 2652
* 17 112
* 1 6591
* 17 1094
* 1 6593
+ 17 6591
+ 5 6595
+ 6594 6596
+ 6592 6597
+ 6590 6598
+ 64 6599
* 5 6586
+ 6601 112
* 6602 223
+ 6603 17
= 1 6604
= 6604 1
+ 6594 6595
+ 6592 6607
+ 6590 6608
+ 64 6609
+ 6610 5
* 5 17
* 5 2930
* 5 2511
* 112 1304
* 5 6615
+ 112 2511
+ 6616 6617
+ 6614 6618
+ 6613 6619
+ 6612 6620
+ 6621 17
= 6622 1
+ 6609 5
+ 64 6624
+ 6620 17
+ 6612 6626
+ 6612 1
= 6627 6628
= 6626 1
+ 6608 5
+ 6590 6631
+ 6619 17
+ 6613 6633
+ 6613 1
= 6634 6635
= 6633 1
+ 6607 5
+ 6592 6638
+ 6618 17
+ 6614 6640
+ 6614 1
= 6641 6642
= 6640 1
+ 6595 5
+ 6594 6645
+ 6617 17
+ 6616 6647
+ 6616 1
= 6648 6649
= 6647 1
+ 5 6591
+ 17 6652
+ 112 25
+ 17 113
= 6654 6655
all 6377
spec 34 17 1302
spec 6657 5 6658
spec 6656 6591 6659
+ 6591 5
+ 17 6661
+ 2511 17
+ 112 6663
= 6664 113
+ 2511 1
+ 1 2511
= 6666 6667
spec 15 6591 1302
spec 6668 5 6669
refl 6662
law 6671
subst 6665 6661 6652 6670 6672
+ 6617 1
+ 112 6666
= 6674 6675
+ 4201 1
= 6677 6375
all 6678
spec 23 17 1302
spec 6679 6591 6680
spec 6676 5 6681
subst 6651 6662 6653 6673 6682
subst 6651 6653 6596 6660 6683
refl 6646
law 6685
subst 6650 6645 6596 6684 6686
+ 6618 1
+ 6616 6674
= 6688 6689
* 225 225
* 127 6691
* 17 6692
+ 6693 5
+ 6694 1
+ 6693 8
= 6695 6696
all 6697
spec 23 6594 1302
spec 6698 6595 6699
spec 6690 5 6700
subst 6644 6646 6597 6687 6701
refl 6639
law 6703
subst 6643 6638 6597 6702 6704
+ 6619 1
+ 6614 6688
= 6706 6707
* 17 5803
+ 6709 5
+ 6710 1
+ 6709 8
= 6711 6712
all 6713
spec 23 6592 1302
spec 6714 6607 6715
spec 6708 5 6716
subst 6637 6639 6598 6705 6717
refl 6632
law 6719
subst 6636 6631 6598 6718 6720
+ 6620 1
+ 6613 6706
= 6722 6723
* 17 989
+ 6725 5
+ 6726 1
+ 6725 8
= 6727 6728
all 6729
spec 23 6590 1302
spec 6730 6608 6731
spec 6724 5 6732
subst 6630 6632 6599 6721 6733
refl 6625
law 6735
subst 6629 6624 6599 6734 6736
+ 6621 1
+ 6612 6722
= 6738 6739
+ 6661 1
+ 6591 8
= 6741 6742
all 6743
spec 23 64 1302
spec 6744 6609 6745
spec 6740 5 6746
subst 6623 6625 6600 6737 6747
= 6604 42
= 6603 1
+ 6592 17
+ 64 6751
+ 51 112
* 6752 6753
+ 6614 112
+ 6612 6755
* 6756 6104
= 6757 1
+ 64 6590
+ 6759 6608
+ 6612 6613
+ 6761 1
+ 6612 6635
= 6762 6763
spec 6744 6590 6745
spec 6764 6608 6765
* 64 6753
* 6751 6753
+ 6767 6768
* 6612 6104
* 6755 6104
+ 6770 6771
= 6772 1
+ 6759 6768
+ 6761 6771
= 6775 6762
= 6771 1
+ 6592 6594
+ 6778 6595
+ 6614 6616
+ 6780 1
+ 6614 6649
= 6781 6782
spec 6714 6594 6715
spec 6783 6595 6784
* 6592 6753
* 17 6753
+ 6786 6787
* 6614 6104
* 112 6104
+ 6789 6790
= 6791 1
+ 6778 6787
+ 6780 6790
= 6794 6781
= 6790 1
+ 1732 6591
* 112 51
+ 6798 2511
= 6799 6667
spec 53 17 1302
refl 6797
law 6802
subst 6800 1732 17 6801 6803
* 112 415
+ 6798 606
= 6805 6806
* 127 8
+ 2055 6462
= 6808 6809
all 6810
spec 74 17 1302
spec 6811 51 6812
spec 6807 112 6813
subst 6796 6797 6595 6804 6814
refl 6793
law 6816
subst 6795 6787 6595 6815 6817
+ 1 6790
= 6791 6819
= 6789 1
* 6592 51
* 6592 112
+ 6822 6823
* 6614 51
* 6614 127
+ 6825 6826
= 6827 1
+ 6592 6823
+ 6614 6826
= 6830 6642
= 6826 1
* 6591 112
* 1 6833
* 2511 127
* 5 6835
= 6836 59
* 2511 1
* 112 6462
= 6838 6839
* 2055 1
* 127 59
= 6841 6842
all 6843
spec 86 17 1302
spec 6844 112 6845
spec 6840 112 6846
refl 6834
law 6848
subst 6837 6833 6593 6847 6849
* 6614 1
* 5 6838
= 6851 6852
spec 85 6591 6459
spec 6853 112 6854
subst 6832 6834 6594 6850 6855
refl 6829
law 6857
subst 6831 6823 6594 6856 6858
+ 1 6826
= 6827 6860
spec 53 6592 1302
refl 6824
law 6863
subst 6861 6822 6592 6862 6864
subst 6828 6829 6778 6859 6865
* 6614 415
+ 6825 6851
= 6867 6868
* 6709 8
* 6709 5
* 6709 1
+ 6871 6872
= 6870 6873
all 6874
spec 74 6592 1302
spec 6875 51 6876
spec 6869 112 6877
subst 6821 6824 6778 6866 6878
refl 6788
law 6880
subst 6820 6786 6778 6879 6881
subst 6792 6793 6779 6818 6882
* 6755 1
+ 6851 606
= 6884 6885
* 6710 1
+ 6872 59
= 6887 6888
all 6889
spec 80 6592 1302
spec 6890 17 6891
spec 6886 6753 6892
subst 6777 6788 6779 6883 6893
subst 6777 6779 6608 6785 6894
refl 6774
law 6896
subst 6776 6768 6608 6895 6897
+ 1 6771
= 6772 6899
= 6770 1
* 64 51
* 64 112
+ 6902 6903
* 6612 51
* 6612 127
+ 6905 6906
= 6907 1
+ 64 6903
+ 6612 6906
= 6910 6628
* 6612 1
* 5 70
= 6912 6913
spec 85 5 6459
spec 6914 112 6915
refl 6909
law 6917
subst 6911 6903 6590 6916 6918
+ 1 6906
= 6907 6920
spec 53 64 1302
refl 6904
law 6923
subst 6921 6902 64 6922 6924
subst 6908 6909 6759 6919 6925
* 6612 415
+ 6905 6912
= 6927 6928
* 6591 8
* 6591 5
* 6591 1
+ 6931 6932
= 6930 6933
all 6934
spec 74 64 1302
spec 6935 51 6936
spec 6929 112 6937
subst 6901 6904 6759 6926 6938
refl 6769
law 6940
subst 6900 6767 6759 6939 6941
subst 6773 6774 6760 6898 6942
* 6756 1
+ 6912 6884
= 6944 6945
* 6661 1
+ 6932 59
= 6947 6948
all 6949
spec 80 64 1302
spec 6950 6751 6951
spec 6946 6753 6952
subst 6758 6769 6760 6943 6953
subst 6758 6760 6610 6766 6954
* 6752 246
* 6756 223
= 6957 6944
= 223 1
+ 112 51
spec 6355 51 6356
= 1 1524
= 1524 1
+ 112 0
s 6964
= 6137 193
add0 112
law 6967
refl 6965
law 6969
subst 6966 6964 112 6968 6970
addS 112 0
law 6972
subst 6963 6965 246 6971 6973
refl 6960
law 6975
subst 6962 6960 246 6974 6976
subst 6959 6960 6753 6961 6977
refl 6956
law 6979
subst 6958 246 6753 6978 6980
* 1 223
= 6603 6982
= 6602 1
+ 64 6592
+ 6985 17
+ 6612 6614
+ 6987 1
+ 6612 6642
= 6988 6989
spec 6744 6592 6745
spec 6990 17 6991
= 6602 4402
= 6601 1
* 1 6652
* 5 25
+ 6612 59
= 6996 6997
spec 73 5 2307
spec 6998 6591 6999
= 6601 59
= 6586 1
= 6586 42
= 6462 6454
spec 66 112 1302
spec 7004 17 7005
refl 752
law 7007
subst 7003 662 6591 7006 7008
subst 7002 6661 6652 6670 7009
refl 755
law 7011
subst 7001 752 6652 7010 7012
subst 6994 6995 6985 7000 7013
refl 756
law 7015
subst 6993 755 6985 7014 7016
subst 6984 6986 6752 6992 7017
refl 757
law 7019
subst 6983 756 6752 7018 7020
subst 6750 6956 6754 6981 7021
subst 6750 6754 6610 6955 7022
refl 758
law 7024
subst 6749 757 6610 7023 7025
subst 6606 6611 6600 6748 7026
subst 6605 758 6600 7027 7025
+ 6594 6652
+ 6592 7029
+ 6590 7030
+ 64 7031
+ 17 7032
+ 17 2511
+ 6616 7034
+ 6614 7035
+ 6613 7036
+ 6612 7037
+ 112 7038
= 7039 1
+ 17 7031
+ 64 7041
+ 112 7037
+ 6612 7043
= 7044 6628
= 7043 1
+ 17 7030
+ 6590 7047
+ 112 7036
+ 6613 7049
= 7050 6635
= 7049 1
+ 17 7029
+ 6592 7053
+ 112 7035
+ 6614 7055
= 7056 6642
= 7055 1
+ 6594 6653
+ 112 7034
+ 6616 7060
= 7061 6649
refl 7059
law 7063
subst 7062 6653 6596 6660 7064
+ 112 6649
+ 6616 113
= 7066 7067
spec 6657 6594 6658
spec 7068 6652 7069
subst 7058 7059 6597 7065 7070
refl 7054
law 7072
subst 7057 7053 6597 7071 7073
+ 112 6642
+ 6614 113
= 7075 7076
spec 6657 6592 6658
spec 7077 7029 7078
subst 7052 7054 6598 7074 7079
refl 7048
law 7081
subst 7051 7047 6598 7080 7082
+ 112 6635
+ 6613 113
= 7084 7085
spec 6657 6590 6658
spec 7086 7030 7087
subst 7046 7048 6599 7083 7088
refl 7042
law 7090
subst 7045 7041 6599 7089 7091
+ 112 6628
+ 6612 113
= 7093 7094
spec 6657 64 6658
spec 7095 7031 7096
subst 7040 7042 6600 7092 7097
= 6588 113
= 6587 1
+ 1 548
+ 51 7101
* 7102 6652
+ 5 2594
+ 51 7104
* 7105 7034
= 7106 1
+ 6590 6778
+ 64 7108
+ 6652 7109
+ 6613 6780
+ 6612 7111
+ 7034 7112
= 7113 1
+ 6594 6591
+ 6592 7115
+ 6590 7116
+ 64 7117
+ 5 7118
+ 6616 2511
+ 6614 7120
+ 6613 7121
+ 6612 7122
+ 17 7123
= 7124 1
+ 5 7117
+ 64 7126
+ 17 7122
+ 6612 7128
= 7129 6628
= 7128 1
+ 5 7116
+ 6590 7132
+ 17 7121
+ 6613 7134
= 7135 6635
= 7134 1
+ 5 7115
+ 6592 7138
+ 17 7120
+ 6614 7140
= 7141 6642
+ 17 6649
+ 6616 25
= 7143 7144
spec 6208 6594 6209
spec 7145 6591 7146
refl 7139
law 7148
subst 7142 7138 7029 7147 7149
+ 17 6642
+ 6614 25
= 7151 7152
spec 6208 6592 6209
spec 7153 7115 7154
subst 7137 7139 7030 7150 7155
refl 7133
law 7157
subst 7136 7132 7030 7156 7158
+ 17 6635
+ 6613 25
= 7160 7161
spec 6208 6590 6209
spec 7162 7116 7163
subst 7131 7133 7031 7159 7164
refl 7127
law 7166
subst 7130 7126 7031 7165 7167
+ 17 6628
+ 6612 25
= 7169 7170
spec 6208 64 6209
spec 7171 7117 7172
subst 7125 7127 7032 7168 7173
+ 6591 7109
+ 5 7175
+ 2511 7112
+ 17 7177
= 7178 25
= 7177 1
+ 6591 7108
+ 64 7181
+ 2511 7111
+ 6612 7183
= 7184 6628
= 7183 1
+ 6591 6778
+ 6590 7187
+ 2511 6780
+ 6613 7189
= 7190 6635
= 7189 1
+ 6591 6594
+ 6592 7193
+ 2511 6616
+ 6614 7195
= 7196 6642
spec 6668 6594 6669
refl 7194
law 7199
subst 7197 7193 7115 7198 7200
+ 2511 6642
+ 6614 6666
= 7202 7203
+ 5803 8
+ 5803 1
+ 5 7206
= 7205 7207
all 7208
spec 34 6591 1302
spec 7209 6592 7210
spec 7204 6594 7211
subst 7192 7194 7116 7201 7212
refl 7188
law 7214
subst 7191 7187 7116 7213 7215
+ 2511 6635
+ 6613 6666
= 7217 7218
spec 7209 6590 7210
spec 7219 6778 7220
subst 7186 7188 7117 7216 7221
refl 7182
law 7223
subst 7185 7181 7117 7222 7224
+ 2511 6628
+ 6612 6666
= 7226 7227
spec 7209 64 7210
spec 7228 7108 7229
subst 7180 7182 7118 7225 7230
refl 7176
law 7232
subst 7179 7175 7118 7231 7233
+ 7034 1
+ 17 6666
= 7235 7236
spec 5879 6591 5880
spec 7237 7109 7238
subst 7114 7176 7119 7234 7239
subst 7114 7119 7032 7174 7240
* 51 6652
* 7101 6652
+ 7242 7243
* 51 7034
* 7104 7034
+ 7245 7246
= 7247 1
+ 6652 7243
+ 7034 7246
= 7250 7235
= 7246 1
+ 6590 6594
+ 6985 7253
+ 6613 6616
+ 6987 7255
= 7256 1
+ 6592 7253
+ 64 7258
+ 6614 7255
+ 6612 7260
= 7261 6628
+ 6614 6635
+ 6613 6642
= 7263 7264
+ 6709 1
+ 5 7266
= 6712 7267
all 7268
spec 34 6592 1302
spec 7269 6590 7270
spec 7265 6594 7271
refl 7259
law 7273
subst 7262 7258 7108 7272 7274
spec 6990 7253 6991
subst 7257 7259 7109 7275 7276
* 548 6652
+ 6995 7278
* 5 7034
* 2594 7034
+ 7280 7281
= 7282 1
+ 6985 7278
+ 6987 7281
= 7285 6988
= 7281 1
* 548 5
* 548 6591
+ 7288 7289
* 2594 17
* 2594 2511
+ 7291 7292
= 7293 1
+ 6590 7289
+ 6613 7292
= 7296 6635
= 7292 1
* 112 6591
* 1 7299
* 127 2511
* 5 7301
= 7302 59
= 7301 1
* 662 112
* 6585 127
= 7306 6454
refl 7305
law 7308
subst 7307 662 6591 7006 7309
= 1 7306
* 6585 1
* 127 606
= 7312 7313
all 6476
spec 86 112 1302
spec 7315 17 7316
spec 7314 112 7317
subst 7311 7305 7299 7318 7309
subst 7304 7305 6833 7310 7319
subst 7304 6833 6593 6847 7320
refl 7300
law 7322
subst 7303 7299 6593 7321 7323
* 2594 1
* 5 6462
= 7325 7326
spec 85 112 6459
spec 7327 6591 7328
subst 7298 7300 6594 7324 7329
refl 7295
law 7331
subst 7297 7289 6594 7330 7332
+ 1 7292
= 7293 7334
= 7291 1
* 1 148
* 5 146
= 7338 59
spec 7004 5 7005
refl 7337
law 7341
subst 7339 148 2652 7340 7342
spec 7327 5 7328
subst 7336 7337 6590 7343 7344
refl 7290
law 7346
subst 7335 7288 6590 7345 7347
subst 7294 7295 7253 7333 7348
* 2594 25
+ 7291 7325
= 7350 7351
* 17 225
* 7353 8
* 7353 5
* 7353 1
+ 7355 7356
= 7354 7357
all 7358
spec 74 548 1302
spec 7359 5 7360
spec 7352 6591 7361
subst 7287 7290 7253 7349 7362
refl 7284
law 7364
subst 7286 7278 7253 7363 7365
+ 1 7281
= 7282 7367
refl 7279
law 7369
subst 7368 6995 6985 7000 7370
subst 7283 7284 7254 7366 7371
* 7104 1
+ 59 7325
= 7373 7374
spec 79 548 6036
spec 7375 6652 7376
subst 7252 7279 7254 7372 7377
subst 7252 7254 7109 7277 7378
refl 7249
law 7380
subst 7251 7243 7109 7379 7381
+ 1 7246
= 7247 7383
= 7245 1
* 51 6591
+ 343 7386
* 51 2511
+ 1758 7388
= 7389 1
+ 5 7386
+ 17 7388
= 7392 25
spec 56 6591 1302
refl 7391
law 7395
subst 7393 7386 6591 7394 7396
+ 1 7388
= 7389 7398
refl 7387
law 7400
subst 7399 343 5 1764 7401
subst 7390 7391 6652 7397 7402
* 51 25
+ 1758 55
= 7404 7405
spec 1781 5 1782
spec 7406 6591 7407
subst 7385 7387 6652 7403 7408
refl 7244
law 7410
subst 7384 7242 6652 7409 7411
subst 7248 7249 7110 7382 7412
* 7105 1
+ 55 7373
= 7414 7415
spec 1796 7101 1797
spec 7416 6652 7417
subst 7107 7244 7110 7413 7418
subst 7107 7110 7032 7241 7419
* 7102 752
* 7105 6586
= 7422 7414
refl 7421
law 7424
subst 7423 752 6652 7010 7425
* 1 6586
= 6587 7427
= 883 1
+ 7101 51
+ 7104 51
= 7431 1
+ 51 548
+ 1 7433
+ 5 415
= 7435 1713
spec 34 1 1302
spec 33 51 7437
spec 7436 548 7438
+ 548 51
+ 1 7440
+ 2594 51
+ 5 7442
= 7443 8
+ 2594 1
+ 1 2594
= 7445 7446
spec 15 548 1302
spec 7447 51 7448
refl 7441
law 7450
subst 7444 7440 7433 7449 7451
+ 7104 1
+ 5 7445
= 7453 7454
spec 22 548 5922
spec 7455 51 7456
subst 7432 7441 7434 7452 7457
subst 7432 7434 7102 7439 7458
s 7101
= 1 7431
+ 7101 0
s 7462
+ 7104 0
s 7464
= 7465 193
add0 7101
law 7467
refl 7463
law 7469
subst 7466 7462 7101 7468 7470
addS 7101 0
law 7472
subst 7432 7463 7460 7471 7473
refl 7430
law 7475
subst 7461 7430 7460 7474 7476
= 883 193
= 231 1
* 6753 1
* 6104 5
= 7481 1
+ 55 606
+ 343 2055
= 7484 1
+ 1 606
+ 5 2055
= 7487 8
spec 7004 1 7005
refl 7486
law 7490
subst 7488 606 548 7489 7491
+ 1 2055
= 7484 7493
refl 7483
law 7495
subst 7494 55 1 2320 7496
subst 7485 7486 7101 7492 7497
* 6104 1
+ 55 6462
= 7499 7500
spec 1796 112 1797
spec 7501 1 7502
subst 7482 7483 7101 7498 7503
= 231 64
refl 251
law 7506
subst 7505 246 6753 6978 7507
subst 7479 7480 7101 7504 7508
refl 751
law 7510
subst 7478 251 7101 7509 7511
subst 7429 7460 7430 7477 7512
subst 7429 7430 7102 7459 7513
refl 753
law 7515
subst 7428 751 7102 7514 7516
subst 7100 7421 7103 7426 7517
subst 7100 7103 7032 7420 7518
refl 754
law 7520
subst 7099 753 7032 7519 7521
subst 6589 7033 6600 7098 7522
subst 6589 6600 758 7028 7523
gen 7524
gen 7525
gen 7526
gen 7527
mp 763 6584 7528
intro 7529
imp 732 5315
all 7531
imp 7532 89
all 7533
imp 7534 89
imp 204 7535
all 7536
spec 7536 1 1302
spec 92 1 1302
mp 92 7538 7539
intro 7540
imp 263 5315
all 7542
imp 7543 89
all 7544
imp 7545 89
imp 219 7546
imp 7536 7547
all 7548
= 7 0
imp 7550 89
all 7551
imp 7552 89
imp 7553 741
all 7554
imp 7555 89
all 7556
imp 7557 89
imp 97 7558
ind 7536
* 6 112
s 7561
* 7562 1
* 279 0
s 7564
= 7563 7565
imp 7566 89
all 7567
imp 7568 89
imp 7553 7569
all 7570
spec 7556 0 1302
spec 181 1 1302
imp 97 186
imp 361 7574
= 386 17
imp 7576 89
all 7577
imp 7578 89
imp 108 1293
imp 7579 7580
all 7581
spec 125 193 1302
spec 7582 0 7583
spec 7575 1 7584
mp 7553 7585 1302
spec 97 1 1302
mp 97 7586 7587
mp 180 7573 7588
intro 7589
dne 7590
intro 7591
gen 7592
mp 7571 7572 7593
intro 7594
intro 7595
mp 7559 7560 7596
spec 5249 5 5250
mp 102 7598 5252
mp 219 7599 1302
mp 204 1302 7600
= 7 223
imp 7602 89
all 7603
imp 7604 89
* 4729 17
s 7606
= 5325 7607
imp 7608 89
all 7609
imp 7610 89
imp 7605 7611
all 7612
imp 7613 89
all 7614
imp 7615 89
* 693 5
= 7617 5543
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
= 113 112
imp 7624 89
all 7625
imp 7626 89
* 807 5
= 7628 5555
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 5306 7635
imp 5481 7636
imp 4727 7637
imp 4720 7638
imp 4286 4777
imp 597 7640
all 7641
* 902 5
s 5581
= 7643 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 219 7651
imp 4858 7652
imp 7642 7653
imp 4773 7654
all 7655
= 415 449
imp 7657 89
all 7658
imp 7659 89
= 59 501
imp 7661 89
all 7662
imp 7663 89
imp 677 7664
imp 597 7665
all 7666
* 934 5
* 3971 1
s 7669
= 7668 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 219 7677
imp 688 7678
imp 7667 7679
imp 7660 7680
all 7681
all 7682
spec 709 112 1302
spec 7683 17 7684
spec 7656 17 7685
spec 7639 5 7686
mp 673 7687 1302
mp 684 7688 1302
spec 92 17 1302
mp 7627 7689 7690
mp 956 7691 1302
= 7 226
imp 7693 89
all 7694
imp 7695 89
* 5686 17
s 7697
= 5718 7698
imp 7699 89
all 7700
imp 7701 89
imp 7696 7702
all 7703
imp 7704 89
all 7705
imp 7706 89
= 7 444
imp 7708 89
all 7709
imp 7710 89
* 5002 1
* 5033 17
s 7713
= 7712 7714
imp 7715 89
all 7716
imp 7717 89
imp 7711 7718
all 7719
imp 7720 89
all 7721
imp 7722 89
* 127 7698
+ 7724 17
* 5686 7725
s 7726
= 5718 7727
imp 7728 89
all 7729
imp 7730 89
imp 7696 7731
all 7732
* 17 5543
+ 7734 1
spec 7721 7735 1302
* 934 1
= 7737 5
imp 7738 89
all 7739
imp 7740 89
s 5795
* 5379 7742
* 112 7742
+ 7744 5
* 4729 7745
s 7746
= 1 7727
* 5686 1
s 7749
* 127 7750
+ 7751 1
* 5686 7752
s 7753
* 5688 7750
= 7754 7755
* 5033 1
s 7757
* 5 7758
+ 7759 1
* 5033 7760
s 7761
* 5033 5
s 7763
* 7764 7758
= 7762 7765
all 7766
spec 720 4729 1302
spec 7767 112 7768
spec 7756 5 7769
refl 7747
law 7771
subst 7748 7747 7743 7770 7772
= 1 127
imp 7774 89
* 5688 7698
= 5718 7776
imp 7777 89
all 7778
imp 7779 89
* 5033 225
s 7781
= 7737 7782
imp 7783 89
all 7784
imp 7785 89
* 7782 5
= 7737 7787
imp 7788 89
all 7789
imp 7790 89
imp 7786 7791
= 5638 17
imp 7793 89
all 7794
imp 7795 89
= 5638 69
imp 7797 89
all 7798
imp 7799 89
imp 7796 7800
all 7801
* 193 362
s 7803
spec 617 7804 1302
spec 7802 5379 7805
spec 7792 7742 7806
= 7 225
imp 7808 89
all 7809
imp 7810 89
= 7712 7782
imp 7812 89
all 7813
imp 7814 89
imp 5715 7815
spec 7816 1 1302
spec 210 1 1302
spec 209 127 7818
spec 620 1 1302
spec 619 127 7820
mp 7696 7821 1302
mp 4119 7819 7822
mp 7775 7823 1302
mp 7811 7817 7824
mp 5722 7807 7825
mp 7780 1302 7826
intro 7827
* 5033 112
s 7829
* 7782 7830
= 7712 7831
imp 7832 89
all 7833
imp 7834 89
subst 1303 1 127 1302 1452
* 444 501
s 7837
* 7838 1
= 7839 5
imp 7840 89
all 7841
imp 7842 89
* 7742 5379
= 1 7776
* 5688 1
* 1 5688
= 7846 7847
spec 66 5379 1302
spec 7848 7742 7849
refl 7743
law 7851
subst 7845 7743 7844 7850 7852
* 3941 1
= 7854 7698
imp 7855 89
all 7856
imp 7857 89
= 7839 7830
imp 7859 89
all 7860
imp 7861 89
* 7830 5
= 7839 7863
imp 7864 89
all 7865
imp 7866 89
imp 7862 7867
* 2793 939
s 7869
* 7870 1
= 7871 17
imp 7872 89
all 7873
imp 7874 89
= 7871 69
imp 7876 89
all 7877
imp 7878 89
imp 7875 7879
all 7880
spec 617 3912 1302
spec 7881 7742 7882
spec 7868 5379 7883
* 3912 17
= 7885 7742
spec 7856 17 1302
mp 7886 7887 1302
intro 7888
mp 7858 7884 7889
subst 7843 7844 7743 7853 7890
subst 7835 127 1 7836 7891
mp 7780 1302 7892
intro 7893
mp 7775 7828 7894
intro 7895
dne 7896
subst 7741 7743 7747 7773 7897
intro 7898
gen 7899
mp 7733 7736 7900
intro 7901
mp 7723 1302 7902
intro 7903
gen 7904
mp 7620 1302 7905
intro 7906
dne 7907
mp 7707 1302 7908
intro 7909
gen 7910
mp 7623 7692 7911
intro 7912
dne 7913
mp 7616 1302 7914
intro 7915
gen 7916
mp 7534 7601 7917
intro 7918
dne 7919
intro 7920
intro 7921
gen 7922
mp 7549 7597 7923
mp 7537 7541 7924
intro 7925
intro 7926
gen 7927
gen 7928
mp 750 7530 7929
intro 7930
s 148
* 17 7932
+ 7933 5
* 112 7934
s 7935
= 7936 1
* 5 1195
* 1 7938
* 1 17
+ 7940 6612
+ 7939 7941
+ 51 7942
s 662
* 7944 7932
= 1 7945
= 7945 1
+ 51 6612
+ 51 7940
* 7948 7949
+ 51 6591
+ 51 2652
* 7951 7952
= 7953 1
+ 7939 6612
+ 7949 7955
* 5 6593
+ 7957 6591
+ 7952 7958
= 7959 1
+ 7940 7955
+ 51 7961
+ 2652 7958
+ 51 7963
= 7964 415
+ 7957 1
+ 2652 7966
+ 2652 1
+ 7957 7968
= 7967 7969
+ 2930 8
+ 2930 1
+ 5 7972
= 7971 7973
all 7974
spec 34 7940 1302
spec 7975 7939 7976
spec 7970 6612 7977
refl 7962
law 7979
subst 7965 7961 7942 7978 7980
+ 7952 1
+ 51 7968
= 7982 7983
spec 1715 7940 1716
spec 7984 7955 7985
subst 7960 7962 7943 7981 7986
* 51 7949
* 6612 7949
+ 7988 7989
* 51 7952
* 6591 7952
+ 7991 7992
= 7993 1
+ 7949 7989
+ 7952 7992
= 7996 7982
= 7992 1
+ 6612 7939
+ 6591 1
+ 1 6591
= 8000 8001
spec 15 6612 1302
spec 8002 7939 8003
* 6612 7940
+ 6905 8005
* 6591 51
* 6591 2652
+ 8007 8008
= 8009 1
+ 6612 8005
+ 6591 8008
= 8012 8000
= 8008 1
* 1 1195
* 5 8015
* 5 1094
* 17 8017
= 8018 1
* 64 1195
spec 6914 1195 6915
* 59 1195
* 69 1094
* 1 1094
= 8023 8024
= 70 7940
spec 66 5 1302
spec 8026 1 8027
refl 8022
law 8029
subst 8025 59 64 8028 8030
= 1 8023
* 148 1
* 112 59
= 8033 8034
all 8035
spec 86 5 1302
spec 8036 1 8037
spec 84 1195 8038
subst 8032 8022 8016 8039 8030
subst 8019 8022 8020 8031 8040
subst 8019 8020 7939 8021 8041
* 17 7940
* 5 8043
* 112 2652
* 17 8045
= 8046 70
= 8045 1
* 7940 17
* 2652 1
* 5 606
= 8050 8051
spec 85 17 6459
spec 8052 17 8053
* 70 17
* 148 112
= 8056 548
= 606 548
spec 66 17 1302
spec 8058 1 8059
refl 8055
law 8061
subst 8057 70 7940 8060 8062
= 1 8056
spec 6844 1 6845
spec 8035 17 8065
subst 8064 8055 8043 8066 8062
subst 8048 8055 8049 8063 8067
subst 8048 8049 8015 8054 8068
refl 8044
law 8070
subst 8047 8043 8015 8069 8071
* 17 606
= 6932 8073
spec 8036 17 8037
spec 8074 7940 8075
subst 8014 8044 8016 8072 8076
subst 8014 8016 7939 8042 8077
refl 8011
law 8079
subst 8013 8005 7939 8078 8080
+ 1 8008
= 8009 8082
spec 53 6612 1302
refl 8006
law 8085
subst 8083 6905 6612 8084 8086
subst 8010 8011 7999 8081 8087
* 6591 415
+ 8007 6932
= 8089 8090
* 2511 8
* 2511 5
+ 8093 6838
= 8092 8094
all 8095
spec 74 6612 1302
spec 8096 51 8097
spec 8091 7940 8098
subst 7998 8006 7999 8088 8099
subst 7998 7999 7955 8004 8100
refl 7995
law 8102
subst 7997 7989 7955 8101 8103
+ 1 7992
= 7993 8105
= 7991 1
* 51 7940
+ 1132 8108
* 51 2652
+ 1132 8110
= 8111 1
+ 51 8108
+ 51 8110
= 8114 415
spec 56 7940 1302
refl 8113
law 8117
subst 8115 8108 7940 8116 8118
+ 1 8110
= 8111 8120
refl 8109
law 8122
subst 8121 1132 51 1770 8123
subst 8112 8113 7949 8119 8124
spec 1777 7940 1783
subst 8107 8109 7949 8125 8126
refl 7990
law 8128
subst 8106 7988 7949 8127 8129
subst 7994 7995 7956 8104 8130
* 7951 1
+ 55 6932
= 8132 8133
spec 1796 6612 1797
spec 8134 7949 8135
subst 7954 7990 7956 8131 8136
subst 7954 7956 7943 7987 8137
* 7948 711
* 7951 7932
= 8140 8132
= 7932 1
+ 7940 51
+ 1 2652
= 7968 8144
spec 15 7940 1302
spec 8145 51 8146
s 7940
+ 2652 51
= 1 8149
= 8149 1
+ 7940 0
s 8152
+ 2652 0
s 8154
= 8155 193
add0 7940
law 8157
refl 8153
law 8159
subst 8156 8152 7940 8158 8160
addS 7940 0
law 8162
subst 8151 8153 8148 8161 8163
refl 8143
law 8165
subst 8150 8143 8148 8164 8166
= 7932 193
refl 711
law 8169
subst 8168 70 7940 8060 8170
subst 8142 8148 8143 8167 8171
subst 8142 8143 7949 8147 8172
refl 8139
law 8174
subst 8141 711 7949 8173 8175
* 1 7932
= 7945 8177
= 7944 1
+ 6612 51
spec 8002 51 8003
s 6612
+ 6591 51
= 1 8183
= 8183 1
+ 6612 0
s 8186
+ 6591 0
s 8188
= 8189 193
add0 6612
law 8191
refl 8187
law 8193
subst 8190 8186 6612 8192 8194
addS 6612 0
law 8196
subst 8185 8187 8182 8195 8197
refl 8180
law 8199
subst 8184 8180 8182 8198 8200
= 7944 193
spec 8058 5 8059
refl 716
law 8204
subst 8202 69 6612 8203 8205
subst 8179 8182 8180 8201 8206
subst 8179 8180 7948 8181 8207
refl 717
law 8209
subst 8178 716 7948 8208 8210
subst 7947 8139 7950 8176 8211
subst 7947 7950 7943 8138 8212
subst 7946 717 7943 8213 8210
+ 7942 51
+ 2652 6591
+ 7957 8216
+ 8217 51
= 8218 1
+ 51 7941
+ 7939 8220
+ 7957 415
+ 51 7966
= 8222 8223
* 17 6615
+ 8225 8
+ 8225 1
+ 5 8227
= 8226 8228
all 8229
spec 34 7939 1302
spec 8230 51 8231
spec 8224 7941 8232
+ 7941 51
+ 7939 8234
+ 8216 51
+ 7957 8236
= 8237 7966
= 8236 1
+ 7940 7948
+ 2652 415
= 8241 7983
spec 7975 51 7976
spec 8242 6612 8243
+ 7940 8180
+ 2652 8183
= 8246 7968
refl 8245
law 8248
subst 8247 8180 7948 8181 8249
+ 8216 1
+ 2652 8000
= 8251 8252
+ 2930 5
+ 8254 1
= 8255 7971
all 8256
spec 23 7940 1302
spec 8257 6612 8258
spec 8253 51 8259
subst 8239 8245 8240 8250 8260
subst 8239 8240 8220 8244 8261
refl 8235
law 8263
subst 8238 8234 8220 8262 8264
+ 8217 1
+ 7957 8251
= 8266 8267
+ 8225 5
+ 8269 1
= 8270 8226
all 8271
spec 23 7939 1302
spec 8272 7941 8273
spec 8268 51 8274
subst 8219 8235 8221 8265 8275
subst 8219 8221 7943 8233 8276
s 7942
= 1 8218
+ 7942 0
s 8280
+ 8217 0
s 8282
= 8283 193
add0 7942
law 8285
refl 8281
law 8287
subst 8284 8280 7942 8286 8288
addS 7942 0
law 8290
subst 8219 8281 8278 8289 8291
refl 8215
law 8293
subst 8279 8215 8278 8292 8294
= 7936 193
= 7935 1
* 1 6612
+ 8298 5
+ 1 8299
* 17 8300
* 5 6591
+ 8302 17
+ 5 8303
* 112 8304
= 8305 1
* 17 8299
+ 70 8307
* 112 8303
+ 148 8309
= 8310 1
+ 7940 8307
+ 2652 8309
= 8313 7968
= 8309 1
* 17 8298
+ 8316 69
* 112 8302
+ 8318 662
= 8319 1
+ 7939 69
+ 7957 662
= 8322 7966
refl 8321
law 8324
subst 8323 69 6612 8203 8325
+ 1 662
= 8319 8327
= 8318 1
* 17 6612
* 1 8330
* 5 7299
= 8332 59
= 7299 1
* 6612 17
spec 8074 17 8075
* 69 17
= 7305 548
refl 8337
law 8339
subst 8338 69 6612 8203 8340
= 1 7305
* 662 1
* 112 70
= 8343 8344
spec 6844 5 6845
spec 8345 17 8346
subst 8342 8337 8330 8347 8340
subst 8334 8337 8335 8341 8348
subst 8334 8335 7938 8336 8349
refl 8331
law 8351
subst 8333 8330 7938 8350 8352
* 7940 6612
spec 8052 6612 8053
* 70 6612
* 148 6591
= 8357 6592
refl 8356
law 8359
subst 8358 70 7940 8060 8360
= 1 8357
spec 8035 6612 8065
subst 8362 8356 8316 8363 8360
subst 8329 8356 8354 8361 8364
subst 8329 8354 8331 8355 8365
subst 8329 8331 7939 8353 8366
refl 8317
law 8368
subst 8328 8316 7939 8367 8369
subst 8320 8321 7955 8326 8370
+ 8302 1
* 112 8372
+ 8318 606
= 8373 8374
spec 6811 8298 6812
spec 8375 5 8376
subst 8315 8317 7955 8371 8377
refl 8312
law 8379
subst 8314 8307 7955 8378 8380
+ 1 8309
= 8310 8382
refl 8308
law 8384
subst 8383 70 7940 8060 8385
subst 8311 8312 7961 8381 8386
spec 6811 1 6812
spec 1745 8299 8388
subst 8306 8308 7961 8387 8389
subst 8306 7961 7942 7978 8390
= 7935 606
= 7934 1
+ 8299 1
+ 8303 5
= 8395 1
+ 8298 13
+ 8302 8
+ 5 8372
= 8398 8399
* 17 2511
+ 8401 8
+ 8401 1
+ 5 8403
= 8402 8404
all 8405
spec 34 8298 1302
spec 8406 1 8407
spec 8400 5 8408
+ 8298 8
+ 8302 18
= 8411 8372
refl 8410
law 8413
subst 8412 8 13 6166 8414
+ 8303 1
+ 8302 25
= 8416 8417
+ 8401 5
+ 8419 1
= 8420 8402
all 8421
spec 23 8298 1302
spec 8422 5 8423
spec 8418 1 8424
subst 8396 8410 8397 8415 8425
subst 8396 8397 8300 8409 8426
= 7934 13
= 7933 1
* 5 7949
* 17 7952
= 8431 1
+ 5 8298
spec 1805 8298 1806
* 5 7940
+ 1730 8435
* 17 2652
+ 1732 8437
= 8438 1
+ 5 8435
+ 17 8437
= 8441 25
= 8437 1
* 64 17
spec 6914 17 6915
* 59 17
* 69 112
= 8447 548
refl 8446
law 8449
subst 8448 59 64 8028 8450
= 1 8447
spec 84 17 8038
subst 8452 8446 8435 8453 8450
subst 8443 8446 8444 8451 8454
subst 8443 8444 8298 8445 8455
refl 8440
law 8457
subst 8442 8435 8298 8456 8458
+ 1 8437
= 8438 8460
refl 8436
law 8462
subst 8461 1730 5 1736 8463
subst 8439 8440 8433 8459 8464
spec 1742 7940 1748
subst 8432 8436 8433 8465 8466
subst 8432 8433 8299 8434 8467
= 7933 70
refl 712
law 8470
subst 8469 711 7949 8173 8471
subst 8429 8430 8299 8468 8472
refl 713
law 8474
subst 8428 712 8299 8473 8475
subst 8393 8394 8300 8427 8476
refl 714
law 8478
subst 8392 713 8300 8477 8479
subst 8297 8301 7942 8391 8480
refl 715
law 8482
subst 8296 714 7942 8481 8483
subst 7937 8278 8215 8295 8484
subst 7937 8215 7943 8277 8485
subst 7937 7943 717 8214 8486
gen 8487
gen 8488
gen 8489
mp 721 7931 8490
intro 8491
* 3244 5
* 3912 1
s 8494
= 8493 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
= 58 225
imp 8503 89
all 8504
spec 4726 193 1302
spec 419 1 1302
mp 419 8506 8507
= 113 127
imp 8509 89
all 8510
imp 8511 89
imp 853 186
imp 4600 8513
spec 7582 17 7583
spec 8514 112 8515
+ 193 5
= 8517 17
spec 730 5 1302
+ 6 17
= 8520 1
+ 51 13
+ 168 5
= 1 8523
= 8523 1
+ 1705 5
= 8526 1
+ 51 18
= 8528 415
refl 1713
law 8530
subst 8529 8 13 6166 8531
spec 1711 1 1717
subst 8527 1713 8522 8532 8533
= 8523 13
refl 7
law 8536
subst 8535 6 1703 1841 8537
subst 8525 1712 8522 8534 8538
subst 8524 7 8522 8539 8537
+ 415 5
spec 1714 5 2289
= 8520 42
refl 8517
law 8544
subst 8543 193 415 2362 8545
subst 8521 8541 8522 8542 8546
subst 8521 8522 7 8540 8547
subst 8521 7 17 1302 8548
mp 8518 8519 8549
intro 8550
mp 732 8516 8551
mp 8512 8552 1302
mp 5306 8508 8553
* 4880 5
s 7854
= 8555 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
* 3244 1
* 3243 3243
* 3243 8565
s 8566
= 8564 8567
imp 8568 89
all 8569
= 415 3243
imp 8571 89
all 8572
imp 8573 89
spec 660 689 1302
= 415 231
imp 8576 89
all 8577
imp 8578 89
imp 597 8579
imp 5489 8580
spec 604 168 1302
spec 8581 225 8582
mp 5485 8583 5520
mp 4773 8584 1302
mp 8574 8575 8585
* 226 501
s 8587
* 8588 5
s 7839
= 8589 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
* 223 4879
* 2067 8598
+ 8599 5
* 4880 8600
= 8601 8556
imp 8602 89
all 8603
imp 8604 89
* 246 5
* 246 3243
* 8606 8607
+ 8608 1
spec 8595 8609 1302
* 3244 8609
* 3912 8608
s 8612
= 8611 8613
spec 8603 8608 1302
= 8601 1
* 3244 8608
+ 8617 8564
* 4880 8599
+ 8619 8555
= 8620 1
+ 8617 8567
* 4879 4879
* 4879 8623
s 8624
+ 8619 8625
= 8626 1
* 806 8608
s 8628
+ 8617 8629
* 3825 8599
s 8631
+ 8619 8632
= 8633 1
+ 3244 806
* 8635 8608
s 8636
+ 4880 3825
* 8638 8599
s 8639
* 1 8599
s 8641
= 8640 8642
= 1 3941
= 3941 1
+ 246 168
* 8646 362
s 8647
+ 223 246
* 8649 449
s 8650
= 8651 1
+ 3243 806
s 8653
= 1 8638
+ 4880 1
+ 4879 1
s 8657
= 8656 8658
spec 11 3243 1302
spec 8659 806 8660
refl 8635
law 8662
subst 8655 8635 8654 8661 8663
= 8651 193
* 8649 1
+ 234 251
= 8666 8667
+ 226 5
* 8669 1
* 226 1
+ 8671 59
= 8670 8672
all 8673
spec 80 246 1302
spec 8674 168 8675
spec 8668 362 8676
refl 8648
law 8678
subst 8665 8647 8653 8677 8679
subst 8652 8654 8635 8664 8680
* 1 449
s 8682
= 3941 8683
+ 246 17
s 8685
= 1 8649
addS 246 17
law 8688
refl 8646
law 8690
subst 8687 8646 8686 8689 8691
= 226 193
+ 223 112
= 1 8694
refl 8685
law 8696
subst 8695 8685 127 1302 8697
refl 223
law 8699
subst 8693 127 8685 8698 8700
subst 6129 8686 8646 8692 8701
refl 3912
law 8703
subst 8684 223 8646 8702 8704
subst 8645 8648 8635 8681 8705
subst 8644 3912 8635 8706 8704
refl 8637
law 8708
subst 8643 8635 3912 8707 8709
+ 8617 8628
s 8711
+ 8619 8631
s 8713
= 8714 193
= 1 8639
* 8638 1
* 4880 1
* 3825 1
+ 8718 8719
= 8717 8720
+ 8588 5
* 8722 1
* 8588 1
+ 8724 59
= 8723 8725
all 8726
spec 80 3244 1302
spec 8727 806 8728
spec 8721 8608 8729
refl 8636
law 8731
subst 8716 8636 8711 8730 8732
refl 8712
law 8734
subst 8715 8711 8636 8733 8735
addS 8617 8628
law 8737
subst 8634 8712 8637 8736 8738
subst 8634 8637 8613 8710 8739
+ 8619 193
= 8626 8741
= 1 8631
= 8631 1
* 168 8606
* 362 8607
* 8745 8746
* 449 8598
* 1 8748
= 8749 8624
* 246 2067
= 1 8751
= 8751 1
* 168 5
* 246 8754
* 223 2053
= 8756 234
refl 8755
law 8758
subst 8757 8754 362 1302 8759
+ 8302 2652
+ 6612 8761
+ 5 8762
= 1 8756
= 8756 1
+ 5 6612
* 6753 8766
* 6104 6595
= 8768 1
+ 8766 8761
+ 6595 1
+ 17 8000
= 8771 8772
spec 5879 6612 5880
spec 8773 8761 8774
* 51 8766
* 112 8766
+ 8776 8777
* 51 6595
* 127 6595
+ 8779 8780
= 8781 1
+ 8766 8777
+ 6595 8780
= 8784 8771
= 8780 1
+ 2652 8302
+ 1 2930
= 7972 8788
spec 15 2652 1302
spec 8789 8302 8790
* 112 6612
+ 148 8792
* 127 6591
+ 146 8794
= 8795 1
+ 2652 8792
+ 2930 8794
= 8798 7972
= 8794 1
* 5 662
* 17 6585
= 8802 70
refl 8801
law 8804
subst 8803 662 6591 7006 8805
* 2652 17
* 2930 1
* 17 6462
= 8808 8809
spec 8036 112 8037
spec 8810 17 8811
* 148 17
* 146 112
= 8814 548
refl 8813
law 8816
subst 8815 148 2652 7340 8817
= 1 8814
* 146 1
* 127 70
= 8820 8821
spec 7315 5 7316
spec 8822 17 8823
subst 8819 8813 8792 8824 8817
subst 8800 8813 8807 8818 8825
subst 8800 8807 8801 8812 8826
subst 8800 8801 8302 8806 8827
refl 8797
law 8829
subst 8799 8792 8302 8828 8830
+ 1 8794
= 8795 8832
refl 8793
law 8834
subst 8833 148 2652 7340 8835
subst 8796 8797 8787 8831 8836
* 127 25
+ 146 6462
= 8838 8839
* 225 8
+ 6464 6120
= 8841 8842
all 8843
spec 74 112 1302
spec 8844 5 8845
spec 8840 6612 8846
subst 8786 8793 8787 8837 8847
subst 8786 8787 8761 8791 8848
refl 8783
law 8850
subst 8785 8777 8761 8849 8851
+ 1 8780
= 8781 8853
= 8779 1
* 51 6612
+ 343 8856
+ 1758 7386
= 8858 1
+ 5 8856
+ 17 7386
= 8861 25
spec 56 6612 1302
refl 8860
law 8864
subst 8862 8856 6612 8863 8865
+ 1 7386
= 8858 8867
refl 8857
law 8869
subst 8868 343 5 1764 8870
subst 8859 8860 8766 8866 8871
spec 7406 6612 7407
subst 8855 8857 8766 8872 8873
refl 8778
law 8875
subst 8854 8776 8766 8874 8876
subst 8782 8783 8770 8852 8877
spec 7501 8766 7502
subst 8769 8778 8770 8878 8879
subst 8769 8770 8763 8775 8880
* 6753 8754
* 6104 2053
= 8883 7499
= 2053 1
* 1705 5
* 6753 17
= 8887 1
+ 343 69
+ 1758 662
= 8890 1
+ 5 69
+ 17 662
= 8893 25
refl 8892
law 8895
subst 8894 69 6612 8203 8896
= 8890 8327
refl 8889
law 8899
subst 8898 343 5 1764 8900
subst 8891 8892 8766 8897 8901
= 7480 7483
spec 1796 17 1797
spec 8903 5 8904
subst 8888 8889 8766 8902 8905
= 2053 7940
= 246 1
spec 4403 51 4404
= 1 6960
= 6960 1
= 6965 193
add0 17
law 8913
refl 1828
law 8915
subst 8912 1827 17 8914 8916
addS 17 0
law 8918
subst 8911 1828 168 8917 8919
refl 1699
law 8921
subst 8910 1699 168 8920 8922
subst 8908 1699 1705 8909 8923
refl 8754
law 8925
subst 8907 168 1705 8924 8926
subst 8885 8886 8766 8906 8927
refl 8882
law 8929
subst 8884 8754 8766 8928 8930
* 1 2053
= 8756 8932
subst 8933 246 6753 6978 8759
subst 8765 8882 8767 8931 8934
subst 8765 8767 8763 8881 8935
subst 8764 8755 8763 8936 8759
+ 5 2652
* 1705 8938
+ 17 2930
* 6753 8940
= 8941 1
+ 6612 8302
+ 8938 8943
+ 6591 8401
+ 8940 8945
= 8946 1
+ 2652 8943
+ 5 8948
+ 2930 8945
+ 17 8950
= 8951 25
= 8950 1
+ 6612 8787
+ 2930 8401
+ 6591 8955
= 8956 8000
refl 8954
law 8958
subst 8957 8787 8761 8791 8959
+ 2930 8000
+ 6591 7972
= 8961 8962
+ 989 8
+ 989 1
+ 5 8965
= 8964 8966
all 8967
spec 34 2652 1302
spec 8968 6612 8969
spec 8963 8302 8970
subst 8953 8954 8762 8960 8971
refl 8949
law 8973
subst 8952 8948 8762 8972 8974
+ 8940 1
+ 17 7972
= 8976 8977
spec 5879 2652 5880
spec 8978 8943 8979
subst 8947 8949 8763 8975 8980
* 51 8938
* 17 8938
+ 8982 8983
* 51 8940
* 112 8940
+ 8985 8986
= 8987 1
+ 8938 8983
+ 8940 8986
= 8990 8976
= 8986 1
+ 69 8437
* 112 2930
+ 662 8994
= 8995 1
+ 6612 8437
+ 6591 8994
= 8998 8000
= 8994 1
* 6612 112
spec 8074 112 8075
* 662 127
= 9003 6454
refl 8447
law 9005
subst 9004 69 6612 8203 9006
= 1 9003
spec 8345 112 8346
subst 9008 8447 8437 9009 9006
subst 9000 8447 9001 9007 9010
subst 9000 9001 8302 9002 9011
refl 8997
law 9013
subst 8999 8437 8302 9012 9014
+ 1 8994
= 8995 9016
refl 8993
law 9018
subst 9017 69 6612 8203 9019
subst 8996 8997 8943 9015 9020
* 112 25
+ 662 606
= 9022 9023
spec 6811 5 6812
spec 9024 2652 9025
subst 8992 8993 8943 9021 9026
refl 8989
law 9028
subst 8991 8983 8943 9027 9029
+ 1 8986
= 8987 9031
= 8985 1
+ 343 8110
* 51 2930
+ 1758 9035
= 9036 1
+ 5 8110
+ 17 9035
= 9039 25
spec 56 2652 1302
refl 9038
law 9042
subst 9040 8110 2652 9041 9043
+ 1 9035
= 9036 9045
refl 9034
law 9047
subst 9046 343 5 1764 9048
subst 9037 9038 8938 9044 9049
spec 7406 2652 7407
subst 9033 9034 8938 9050 9051
refl 8984
law 9053
subst 9032 8982 8938 9052 9054
subst 8988 8989 8944 9030 9055
spec 8903 8938 8904
subst 8942 8984 8944 9056 9057
subst 8942 8944 8763 8981 9058
* 1705 8606
* 6753 2067
= 9061 7480
= 2067 1
* 6753 5
* 6104 17
= 9065 1
+ 343 148
+ 1758 146
= 9068 1
+ 5 148
+ 17 146
= 9071 25
refl 9070
law 9073
subst 9072 148 2652 7340 9074
+ 1 146
= 9068 9076
refl 9067
law 9078
subst 9077 343 5 1764 9079
subst 9069 9070 8938 9075 9080
spec 7501 5 7502
subst 9066 9067 8938 9081 9082
= 2067 7940
refl 8606
law 9085
subst 9084 246 6753 6978 9086
subst 9063 9064 8938 9083 9087
refl 9060
law 9089
subst 9062 8606 8938 9088 9090
* 1 2067
= 8751 9092
refl 8745
law 9094
subst 9093 168 1705 8924 9095
subst 8753 9060 8939 9091 9096
subst 8753 8939 8763 9059 9097
subst 8753 8763 8755 8937 9098
subst 8753 8755 3243 8760 9099
subst 8752 8745 3243 9100 9095
* 4879 1
= 9102 8624
= 1 8748
= 8748 1
* 362 246
* 9106 3243
* 449 223
* 9108 4879
* 1 4879
= 9109 9110
* 449 1
= 9112 8682
spec 66 362 1302
spec 9113 246 9114
refl 9107
law 9116
subst 9111 9106 3243 9115 9117
= 1 9109
* 9108 1
* 449 234
= 9120 9121
* 501 5
* 9123 1
* 501 59
= 9124 9125
all 9126
spec 86 362 1302
spec 9127 246 9128
spec 9122 3243 9129
subst 9119 9107 8746 9130 9117
subst 9105 9107 8565 9118 9131
refl 8746
law 9133
subst 9104 8746 8565 9132 9134
refl 8566
law 9136
subst 9103 8565 8746 9135 9137
subst 8750 3243 8745 9101 9138
* 2067 1
* 3825 9140
* 8751 9112
= 9141 9142
* 3871 59
* 501 1
* 231 9145
= 9144 9146
all 9147
* 226 17
* 9149 59
* 521 70
= 9150 9151
all 9152
all 9153
spec 668 168 1302
spec 9154 362 9155
spec 9148 8606 9156
spec 9143 8607 9157
subst 8744 8747 8566 9139 9158
refl 8628
law 9160
subst 8743 8628 8566 9159 9161
refl 8622
law 9163
subst 8742 8566 8628 9162 9164
subst 8627 8630 8613 8740 9165
+ 8619 1
= 8620 9167
refl 8618
law 9169
subst 9168 8564 8567 1302 9170
subst 8621 8622 8613 9166 9171
+ 8599 1
* 4880 9173
+ 8619 8718
= 9174 9175
* 8588 8
+ 8589 8724
= 9177 9178
all 9179
spec 74 3244 1302
spec 9180 8608 9181
spec 9176 1 9182
subst 8616 8618 8613 9172 9183
mp 8614 8615 9184
intro 9185
mp 8605 8610 9186
intro 9187
mp 8597 1302 9188
intro 9189
gen 9190
mp 8570 8586 9191
intro 9192
dne 9193
mp 8563 1302 9194
intro 9195
gen 9196
mp 8505 8554 9197
intro 9198
dne 9199
mp 8502 1302 9200
intro 9201
gen 9202
mp 218 1302 9203
intro 9204
dne 9205
intro 9206
intro 9207
intro 9208
intro 9209
gen 9210
gen 9211
gen 9212
gen 9213
mp 710 8492 9214
intro 9215
* 6585 69
= 9217 1
* 112 83
* 112 69
* 127 9220
= 9221 1
* 112 6913
* 146 148
= 1 9224
spec 8822 70 8823
refl 664
law 9227
subst 9225 664 9223 9226 9228
= 9221 6462
= 9220 1
* 17 148
= 1 9232
= 9232 1
= 9232 70
refl 6913
law 9236
subst 9235 70 7940 8060 9237
subst 9234 8435 8298 8456 9238
subst 9233 6913 8298 9239 9237
* 17 64
= 8792 1
* 1 69
= 8801 59
refl 9243
law 9245
subst 9244 69 6612 8203 9246
* 7940 5
spec 8052 5 8053
* 70 5
= 8813 7940
refl 9250
law 9252
subst 9251 70 7940 8060 9253
= 1 8813
spec 8035 5 8065
subst 9255 9250 9241 9256 9253
subst 9242 9250 9248 9254 9257
subst 9242 9248 9243 9249 9258
subst 9242 9243 8298 9247 9259
= 9220 606
refl 83
law 9262
subst 9261 59 64 8028 9263
subst 9231 9241 8298 9260 9264
subst 9231 8298 6913 9240 9265
refl 9219
law 9267
subst 9230 83 6913 9266 9268
subst 9222 9223 664 9229 9269
spec 7314 59 7317
subst 9218 9219 664 9270 9271
gen 9272
gen 9273
gen 9274
gen 9275
mp 669 9216 9276
intro 9277
spec 651 1 1302
mp 597 9279 1302
* 168 1
* 17 1195
s 9282
= 9281 9283
imp 9284 89
all 9285
imp 9286 89
s 59
* 6 9288
= 9289 655
spec 9285 9288 1302
s 64
* 193 9292
* 1 2238
s 9294
= 9293 9295
subst 3512 5 193 1302 3514
* 6 5
s 9298
* 2166 9299
= 9300 1
+ 2238 9294
+ 2238 9302
+ 2238 9303
+ 1 9304
+ 1 9305
+ 1 9306
+ 51 9307
+ 51 9308
* 193 2003
s 9310
* 6 1146
s 9312
= 1 9313
= 9313 1
+ 9308 51
+ 653 654
+ 653 9317
+ 653 9318
+ 5 9319
+ 5 9320
+ 5 9321
+ 51 9322
+ 9323 51
= 9324 1
+ 9307 51
+ 51 9326
+ 9322 51
+ 51 9328
= 9329 415
= 9328 1
+ 51 9306
+ 1 9332
spec 7436 9306 7438
+ 9306 51
+ 1 9335
+ 9321 51
+ 5 9337
= 9338 8
= 9337 1
+ 51 9305
+ 1 9341
spec 7436 9305 7438
+ 9305 51
+ 1 9344
+ 9320 51
+ 5 9346
= 9347 8
= 9346 1
+ 51 9304
+ 1 9350
spec 7436 9304 7438
+ 9304 51
+ 1 9353
+ 9319 51
+ 5 9355
= 9356 8
= 9355 1
+ 51 9303
+ 2238 9359
+ 653 415
= 9361 2411
spec 2402 51 2403
spec 9362 9303 9363
+ 9303 51
+ 2238 9365
+ 9318 51
+ 653 9367
= 9368 1152
= 9367 1
+ 51 9302
+ 2238 9371
spec 9362 9302 9363
+ 9302 51
+ 2238 9374
+ 9317 51
+ 653 9376
= 9377 1152
= 9376 1
+ 51 9294
+ 2238 9380
spec 9362 9294 9363
+ 9294 51
+ 2238 9383
+ 654 51
+ 653 9385
= 9386 1152
+ 654 1
+ 1 654
= 9388 9389
spec 15 9294 1302
spec 9390 51 9391
refl 9384
law 9393
subst 9387 9383 9380 9392 9394
+ 9317 1
+ 653 9388
= 9396 9397
+ 1195 5
+ 9399 1
= 9400 2399
all 9401
spec 23 2238 1302
spec 9402 9294 9403
spec 9398 51 9404
subst 9379 9384 9381 9395 9405
subst 9379 9381 9371 9382 9406
refl 9375
law 9408
subst 9378 9374 9371 9407 9409
+ 9318 1
+ 653 9396
= 9411 9412
spec 9402 9302 9403
spec 9413 51 9414
subst 9370 9375 9372 9410 9415
subst 9370 9372 9359 9373 9416
refl 9366
law 9418
subst 9369 9365 9359 9417 9419
+ 9319 1
+ 653 9411
= 9421 9422
spec 9402 9303 9403
spec 9423 51 9424
subst 9358 9366 9360 9420 9425
subst 9358 9360 9350 9364 9426
refl 9354
law 9428
subst 9357 9353 9350 9427 9429
+ 9320 1
+ 5 9421
= 9431 9432
spec 22 9304 5922
spec 9433 51 9434
subst 9349 9354 9351 9430 9435
subst 9349 9351 9341 9352 9436
refl 9345
law 9438
subst 9348 9344 9341 9437 9439
+ 9321 1
+ 5 9431
= 9441 9442
spec 22 9305 5922
spec 9443 51 9444
subst 9340 9345 9342 9440 9445
subst 9340 9342 9332 9343 9446
refl 9336
law 9448
subst 9339 9335 9332 9447 9449
+ 9322 1
+ 5 9441
= 9451 9452
spec 22 9306 5922
spec 9453 51 9454
subst 9331 9336 9333 9450 9455
subst 9331 9333 9308 9334 9456
refl 9327
law 9458
subst 9330 9326 9308 9457 9459
+ 9323 1
+ 51 9451
= 9461 9462
spec 1715 9307 1716
spec 9463 51 9464
subst 9325 9327 9309 9460 9465
s 9308
= 1 9324
+ 9308 0
s 9469
+ 9323 0
s 9471
= 9472 193
add0 9308
law 9474
refl 9470
law 9476
subst 9473 9469 9308 9475 9477
addS 9308 0
law 9479
subst 9325 9470 9467 9478 9480
refl 9316
law 9482
subst 9468 9316 9467 9481 9483
= 9313 193
= 9312 1
* 415 2284
* 1703 1698
= 9488 1
+ 1 9303
+ 2284 9490
+ 5 9318
+ 1698 9492
= 9493 1
+ 2283 9490
+ 51 9495
+ 1697 9492
+ 51 9497
= 9498 415
= 9497 1
+ 2282 9490
+ 1 9501
+ 1696 9492
+ 5 9503
= 9504 8
= 9503 1
+ 2238 9490
+ 1 9507
+ 653 9492
+ 5 9509
= 9510 8
spec 2398 9303 2404
refl 9508
law 9513
subst 9511 9507 9305 9512 9514
+ 1696 1
= 9516 2397
spec 22 2238 5922
spec 9517 9490 9518
subst 9506 9508 9306 9515 9519
refl 9502
law 9521
subst 9505 9501 9306 9520 9522
+ 1697 1
+ 5 9516
= 9524 9525
spec 22 2282 5922
spec 9526 9490 9527
subst 9500 9502 9307 9523 9528
refl 9496
law 9530
subst 9499 9495 9307 9529 9531
+ 1698 1
+ 51 9524
= 9533 9534
spec 1715 2283 1716
spec 9535 9490 9536
subst 9494 9496 9308 9532 9537
* 51 2284
* 1 2284
+ 9539 9540
* 51 1698
* 5 1698
+ 9542 9543
= 9544 1
+ 2284 9540
+ 1698 9543
= 9547 9533
= 9543 1
* 1 2283
+ 52 9550
* 5 1697
+ 1730 9552
= 9553 1
+ 1 9550
+ 5 9552
= 9556 8
= 9552 1
* 1 2282
+ 2238 9559
* 5 1696
+ 653 9561
= 9562 1152
* 5 8
+ 653 59
= 9564 9565
spec 73 1 2307
spec 9566 2238 9567
refl 9560
law 9569
subst 9563 9559 9302 9568 9570
spec 9566 2282 9567
subst 9558 9560 9303 9571 9572
refl 9555
law 9574
subst 9557 9550 9303 9573 9575
+ 1 9552
= 9553 9577
refl 9551
law 9579
subst 9578 52 1 2300 9580
subst 9554 9555 9490 9576 9581
spec 2306 2283 2308
subst 9549 9551 9490 9582 9583
refl 9546
law 9585
subst 9548 9540 9490 9584 9586
+ 1 9543
= 9544 9588
= 9542 1
* 51 2283
+ 1132 9591
* 51 1697
+ 1132 9593
= 9594 1
+ 51 9591
+ 51 9593
= 9597 415
= 9593 1
* 51 2282
+ 55 9600
* 51 1696
+ 343 9602
= 9603 1
+ 1 9600
+ 5 9602
= 9606 8
= 9602 1
* 51 2238
+ 55 9609
* 51 653
+ 343 9611
= 9612 1
+ 1 9609
+ 5 9611
= 9615 8
spec 56 2238 1302
refl 9614
law 9618
subst 9616 9609 2238 9617 9619
+ 1 9611
= 9612 9621
refl 9610
law 9623
subst 9622 55 1 2320 9624
subst 9613 9614 2282 9620 9625
spec 1781 1 1782
spec 1780 2238 9627
subst 9608 9610 2282 9626 9628
refl 9605
law 9630
subst 9607 9600 2282 9629 9631
+ 1 9602
= 9603 9633
refl 9601
law 9635
subst 9634 55 1 2320 9636
subst 9604 9605 2283 9632 9637
spec 1780 2282 9627
subst 9599 9601 2283 9638 9639
refl 9596
law 9641
subst 9598 9591 2283 9640 9642
+ 1 9593
= 9594 9644
refl 9592
law 9646
subst 9645 1132 51 1770 9647
subst 9595 9596 2284 9643 9648
spec 1777 2283 1783
subst 9590 9592 2284 9649 9650
refl 9541
law 9652
subst 9589 9539 2284 9651 9653
subst 9545 9546 9491 9587 9654
spec 1795 2284 2336
subst 9489 9541 9491 9655 9656
subst 9489 9491 9308 9538 9657
* 415 2003
* 1703 1146
= 9660 1793
refl 9659
law 9662
subst 9661 2003 2284 2372 9663
* 1 1146
= 9312 9665
refl 9310
law 9667
subst 9666 193 415 2362 9668
subst 9486 9659 9487 9664 9669
subst 9486 9487 9308 9658 9670
refl 9311
law 9672
subst 9485 9310 9308 9671 9673
subst 9315 9467 9316 9484 9674
subst 9315 9316 9309 9466 9675
subst 9314 9311 9309 9676 9673
+ 51 415
+ 51 2282
* 9678 9679
+ 51 1703
+ 51 1696
* 9681 9682
= 9683 1
+ 1 9490
+ 51 9685
+ 9679 9686
+ 5 9492
+ 51 9688
+ 9682 9689
= 9690 1
+ 2282 9686
+ 51 9692
+ 1696 9689
+ 51 9694
= 9695 415
= 9694 1
+ 2238 9686
+ 1 9698
+ 653 9689
+ 5 9700
= 9701 8
= 9700 1
+ 2238 9685
+ 51 9704
+ 653 9688
+ 51 9706
= 9707 415
= 9706 1
spec 2398 9490 2404
subst 9709 9508 9306 9515 9710
refl 9705
law 9712
subst 9708 9704 9306 9711 9713
spec 9362 9685 9363
subst 9703 9705 9332 9714 9715
refl 9699
law 9717
subst 9702 9698 9332 9716 9718
spec 9517 9686 9518
subst 9697 9699 9333 9719 9720
subst 9697 9333 9308 9334 9721
refl 9693
law 9723
subst 9696 9692 9308 9722 9724
+ 9682 1
+ 51 9516
= 9726 9727
spec 1715 2282 1716
spec 9728 9686 9729
subst 9691 9693 9309 9725 9730
* 51 9679
* 415 9679
+ 9732 9733
* 51 9682
* 1703 9682
+ 9735 9736
= 9737 1
+ 9679 9733
+ 9682 9736
= 9740 9726
= 9736 1
+ 1 9302
+ 9679 9743
+ 5 9317
+ 9682 9745
= 9746 1
+ 2282 9743
+ 51 9748
+ 1696 9745
+ 51 9750
= 9751 415
= 9750 1
+ 2238 9743
+ 1 9754
+ 653 9745
+ 5 9756
= 9757 8
spec 2398 9302 2404
refl 9755
law 9760
subst 9758 9754 9490 9759 9761
spec 9517 9743 9518
subst 9753 9755 9685 9762 9763
refl 9749
law 9765
subst 9752 9748 9685 9764 9766
spec 9728 9743 9729
subst 9747 9749 9686 9767 9768
* 1 9679
+ 9732 9770
* 5 9682
+ 9735 9772
= 9773 1
+ 9679 9770
+ 9682 9772
= 9776 9726
= 9772 1
+ 52 9559
+ 1730 9561
= 9780 1
+ 1 9559
+ 5 9561
= 9783 8
refl 9782
law 9785
subst 9784 9559 9302 9568 9786
+ 1 9561
= 9780 9788
refl 9779
law 9790
subst 9789 52 1 2300 9791
subst 9781 9782 9743 9787 9792
spec 2306 2282 2308
subst 9778 9779 9743 9793 9794
refl 9775
law 9796
subst 9777 9770 9743 9795 9797
+ 1 9772
= 9773 9799
= 9735 1
+ 1132 9600
+ 1132 9602
= 9803 1
+ 51 9600
+ 51 9602
= 9806 415
refl 9805
law 9808
subst 9807 9600 2282 9629 9809
= 9803 9633
refl 9802
law 9812
subst 9811 1132 51 1770 9813
subst 9804 9805 9679 9810 9814
spec 1777 2282 1783
subst 9801 9802 9679 9815 9816
refl 9771
law 9818
subst 9800 9732 9679 9817 9819
subst 9774 9775 9744 9798 9820
spec 1795 9679 2336
subst 9742 9771 9744 9821 9822
subst 9742 9744 9686 9769 9823
refl 9739
law 9825
subst 9741 9733 9686 9824 9826
+ 1 9736
= 9737 9828
refl 9734
law 9830
subst 9829 9732 9679 9817 9831
subst 9738 9739 9687 9827 9832
* 9681 1
+ 55 1793
= 9834 9835
spec 1796 415 1797
spec 9836 9679 9837
subst 9684 9734 9687 9833 9838
subst 9684 9687 9309 9731 9839
* 193 1
s 9841
* 9678 9842
* 9681 9299
= 9844 9834
= 9299 1
+ 2282 51
+ 1696 51
= 9848 1
+ 1 2374
spec 7436 2238 7438
+ 1 2419
+ 5 2421
= 9853 8
refl 9852
law 9855
subst 9854 2419 2374 2420 9856
spec 9517 51 9518
subst 9849 9852 9850 9857 9858
subst 9849 9850 9679 9851 9859
s 2282
= 1 9848
+ 2282 0
s 9863
+ 1696 0
s 9865
= 9866 193
add0 2282
law 9868
refl 9864
law 9870
subst 9867 9863 2282 9869 9871
addS 2282 0
law 9873
subst 9849 9864 9861 9872 9874
refl 9847
law 9876
subst 9862 9847 9861 9875 9877
= 9299 193
= 9298 1
* 415 1
* 1703 5
= 9882 1
+ 55 2238
+ 343 653
= 9885 2298
refl 9884
law 9887
subst 9886 55 1 2320 9888
spec 1795 1 2336
subst 9883 9884 2282 9889 9890
= 9298 64
refl 9841
law 9893
subst 9892 193 415 2362 9894
subst 9880 9881 2282 9891 9895
refl 9842
law 9897
subst 9879 9841 2282 9896 9898
subst 9846 9861 9847 9878 9899
subst 9846 9847 9679 9860 9900
refl 9843
law 9902
subst 9845 9842 9679 9901 9903
* 1 9299
= 9300 9905
s 193
= 2166 1
+ 415 51
+ 1703 51
= 9910 1
+ 51 2343
+ 51 1522
= 9913 415
refl 9912
law 9915
subst 9914 2343 415 2345 9916
spec 1714 51 2289
subst 9911 9912 9678 9917 9918
s 415
= 1 9910
+ 415 0
s 9922
+ 1703 0
s 9924
= 9925 193
add0 415
law 9927
refl 9923
law 9929
subst 9926 9922 415 9928 9930
addS 415 0
law 9932
subst 9911 9923 9920 9931 9933
refl 9909
law 9935
subst 9921 9909 9920 9934 9936
= 2166 193
refl 9907
law 9939
subst 9938 193 415 2362 9940
subst 9908 9920 9909 9937 9941
subst 9908 9909 9678 9919 9942
* 9907 9842
refl 9944
law 9945
subst 9906 9907 9678 9943 9946
subst 9301 9843 9680 9904 9947
subst 9301 9680 9309 9840 9948
subst 9301 9309 9311 9677 9949
subst 9296 193 5 9297 9950
mp 9290 9291 9951
intro 9952
mp 9287 1302 9953
intro 9954
gen 9955
mp 196 9280 9956
intro 9957
dne 9958
intro 9959
gen 9960
mp 661 9278 9961
intro 9962
spec 198 1 1302
= 0 1
imp 9965 89
imp 597 9966
spec 189 0 1302
spec 9967 1 9968
mp 597 9969 1302
subst 1303 1 0 1302 1452
mp 9965 9970 9971
intro 9972
mp 192 9964 9973
intro 9974
gen 9975
mp 652 9963 9976
intro 9977
imp 2201 636
imp 597 9979
all 9980
imp 9981 640
imp 9982 89
imp 9983 89
imp 597 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 648 9989
all 9990
= 8 0
imp 9992 89
all 9993
imp 9994 89
imp 9995 636
imp 597 9996
all 9997
imp 9998 200
imp 9999 89
imp 10000 89
imp 597 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
ind 648
= 59 168
imp 10008 89
all 10009
imp 10010 89
imp 9995 10011
imp 597 10012
all 10013
imp 102 89
imp 10014 10015
imp 10016 89
imp 10017 89
imp 419 10018
imp 10019 89
spec 10004 193 1302
mp 419 1302 8507
= 415 0
imp 10023 89
all 10024
imp 10025 89
spec 181 0 1302
imp 108 597
imp 593 10028
all 10029
spec 125 51 1302
spec 10030 1 10031
spec 10029 0 10032
mp 597 10033 1302
mp 9995 10034 1302
mp 10026 10027 10035
intro 10036
dne 10037
intro 10038
intro 10039
gen 10040
mp 10014 1302 10041
mp 102 10042 5252
intro 10043
mp 10017 10022 10044
intro 10045
mp 10020 10021 10046
intro 10047
mp 10006 10007 10048
= 8 223
imp 10050 89
all 10051
imp 10052 89
imp 10053 636
imp 597 10054
all 10055
imp 853 89
imp 10056 10057
imp 10058 89
imp 10059 89
imp 597 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
* 5 168
= 415 10066
imp 10067 89
all 10068
imp 10069 89
* 17 246
= 59 10071
imp 10072 89
all 10073
imp 10074 89
imp 2201 10075
imp 597 10076
all 10077
= 113 10066
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10078 10083
imp 10084 89
imp 10085 89
imp 10070 10086
imp 10087 89
spec 10063 2366 1302
= 415 168
imp 10090 89
all 10091
imp 10092 89
spec 604 1 1302
spec 603 6 10094
mp 597 10095 1302
spec 419 5 1302
mp 10093 10096 10097
mp 10070 1302 10098
= 1 168
imp 10100 89
= 70 112
imp 10102 89
all 10103
imp 10104 89
= 70 148
imp 10106 89
all 10107
imp 10108 89
imp 10105 10109
spec 617 1 1302
spec 616 5 10111
spec 10110 168 10112
imp 677 725
imp 597 10114
spec 10115 1 1302
mp 597 10116 1302
spec 619 17 7820
spec 209 168 7818
mp 2201 10119 1302
mp 10101 10120 1302
mp 263 10118 10121
mp 632 10117 10122
mp 636 10113 10123
mp 10075 1302 10124
intro 10125
= 64 10066
spec 10073 5 1302
= 7940 10071
subst 1303 1 168 1302 1452
* 1 246
= 251 10131
spec 66 168 1302
spec 10132 5 10133
subst 10129 168 1 10130 10134
mp 10127 10128 10135
intro 10136
mp 10075 1302 10137
intro 10138
mp 10101 10126 10139
intro 10140
dne 10141
intro 10142
intro 10143
gen 10144
mp 10078 1302 10145
= 8 10066
imp 10147 89
all 10148
imp 10149 89
spec 4395 1 4396
spec 5430 2366 10151
mp 121 10152 1302
spec 627 1 1302
spec 626 6 10154
mp 10093 10155 10097
mp 10150 10153 10156
mp 10082 10146 10157
intro 10158
mp 10085 10099 10159
intro 10160
mp 10088 10089 10161
intro 10162
intro 10163
mp 121 1302 1302
intro 10165
intro 10166
mp 641 1302 10167
intro 10168
dne 10169
mp 121 10164 10170
intro 10171
mp 639 1302 1302
intro 10173
intro 10174
mp 641 1302 10175
intro 10176
dne 10177
mp 639 10172 10178
intro 10179
mp 642 1302 1302
intro 10181
intro 10182
mp 644 1302 10183
intro 10184
dne 10185
mp 642 10180 10186
intro 10187
mp 644 1302 4578
intro 10189
dne 10190
mp 597 10188 10191
intro 10192
mp 645 10193 1302
mp 10065 1302 10194
intro 10195
gen 10196
mp 647 1302 10197
intro 10198
dne 10199
intro 10200
gen 10201
mp 9991 10049 10202
gen 10203
mp 650 9978 10204
intro 10205
+ 1732 1
= 10207 69
imp 10208 89
all 10209
imp 10210 89
= 25 1732
imp 10212 89
all 10213
imp 10214 89
= 113 6798
imp 10216 89
all 10217
imp 10218 89
+ 6798 1
= 10220 5
imp 10221 89
all 10222
imp 10223 89
imp 10224 121
imp 10219 10225
spec 5431 1730 5432
spec 10226 59 10227
= 5 1730
imp 1867 121
spec 110 5 1302
spec 10230 1730 10231
= 1 1732
refl 1730
law 10234
subst 10233 1730 5 1736 10235
mp 10229 10232 10236
mp 10215 10228 10237
= 10220 148
imp 10239 89
all 10240
imp 10241 89
imp 597 10242
imp 7627 10243
= 147 2055
imp 10245 89
all 10246
imp 10247 89
imp 108 10248
imp 5481 10249
all 10250
= 4111 112
imp 10252 89
all 10253
imp 10254 89
* 225 17
+ 10256 1
= 10257 148
imp 10258 89
all 10259
imp 10260 89
imp 108 10261
imp 10255 10262
all 10263
all 10264
spec 157 5 1302
spec 10265 5 10266
spec 10251 51 10267
spec 10244 1 10268
mp 4613 10269 4615
mp 597 10270 1302
mp 10211 10238 10271
intro 10272
gen 10273
gen 10274
mp 628 10206 10275
intro 10276
+ 1699 1
= 10278 1522
imp 10279 89
all 10280
imp 10281 89
= 6677 18
imp 10283 89
all 10284
imp 10285 89
imp 10286 5428
all 10287
spec 166 5 1302
spec 10288 1 10289
spec 164 51 10290
= 169 1522
imp 10292 89
all 10293
imp 10294 89
= 10278 168
imp 10296 89
all 10297
imp 10298 89
+ 6960 1
= 10300 246
imp 10301 89
all 10302
imp 10303 89
= 10300 5
imp 10305 89
all 10306
imp 10307 89
imp 1293 10308
imp 10304 10309
+ 1524 1
= 10311 17
imp 10312 89
all 10313
imp 10314 89
= 10311 5
imp 10316 89
all 10317
imp 10318 89
imp 108 10319
imp 10315 10320
all 10321
spec 125 1522 1302
spec 10322 6 10323
spec 10310 2343 10324
= 1522 6
imp 1824 10308
spec 110 1522 1302
spec 10327 6 10328
refl 6
law 10330
subst 10100 6 1703 1841 10331
subst 1824 1703 6 10332 1807
mp 10326 10329 10333
mp 10299 10325 10334
= 7 1522
imp 10336 89
all 10337
imp 10338 89
= 386 168
imp 10340 89
all 10341
imp 10342 89
imp 186 1293
imp 10343 10344
spec 2767 193 2768
spec 10345 2343 10346
mp 173 10347 1302
= 193 2343
imp 2342 186
spec 110 193 1302
spec 10350 2343 10351
subst 2346 2343 415 2345 2360
subst 2342 415 2343 10353 2362
mp 10349 10352 10354
mp 10339 10348 10355
mp 10295 10335 10356
mp 10282 10291 10357
intro 10358
gen 10359
gen 10360
mp 621 10277 10361
intro 10362
= 6462 662
imp 10364 89
all 10365
imp 10366 89
* 112 64
= 10368 69
spec 10365 64 1302
* 127 6612
= 10371 1
* 606 5
* 2055 17
= 10374 7940
refl 10373
law 10376
subst 10375 606 17 1302 10377
= 1 10374
spec 7315 1 7316
spec 6843 5 10380
subst 10379 10373 10368 10381 10377
subst 10372 10373 69 10378 10382
mp 10369 10370 10383
intro 10384
mp 10367 1302 10385
intro 10386
gen 10387
mp 609 1302 10388
intro 10389
dne 10390
intro 10391
gen 10392
gen 10393
gen 10394
mp 618 10363 10395
intro 10396
+ 1132 1
= 10398 69
imp 10399 89
all 10400
imp 10401 89
= 10398 5
imp 10403 89
all 10404
imp 10405 89
imp 10406 597
imp 1136 10407
spec 10030 1132 10031
spec 10408 59 10409
= 51 1132
= 51 1
imp 10412 597
spec 110 51 1302
spec 10413 1132 10414
mp 10411 10415 2487
mp 1136 10410 10416
= 10398 148
imp 10418 89
all 10419
imp 10420 89
imp 597 10421
imp 787 10422
= 5500 2055
imp 10424 89
all 10425
imp 10426 89
imp 108 10427
imp 673 10428
all 10429
spec 5515 5 5516
spec 10430 51 10431
spec 10423 1 10432
mp 593 10433 1302
mp 597 10434 1302
mp 10402 10417 10435
intro 10436
intro 10437
gen 10438
gen 10439
mp 605 10397 10440
intro 10441
= 224 2806
imp 10443 89
all 10444
imp 10445 89
+ 2811 127
= 17 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10446 10452
imp 10453 89
imp 10454 89
imp 2800 10455
imp 10456 89
imp 10457 89
imp 357 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
= 386 2806
imp 10467 89
all 10468
imp 10469 89
+ 2811 112
= 17 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
imp 10478 89
imp 2800 10479
imp 10480 89
imp 10481 89
imp 357 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 104
imp 10466 10491
all 10492
all 10493
imp 587 10494
all 10495
imp 361 465
all 10497
all 10498
= 224 344
imp 10500 89
all 10501
imp 10502 89
+ 349 127
= 17 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 89
imp 10499 10512
imp 10513 89
imp 10514 89
imp 357 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10499 399
imp 10524 89
imp 10525 89
imp 357 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 104
imp 10523 10535
all 10536
all 10537
ind 587
imp 361 517
all 10540
all 10541
imp 10542 399
imp 10543 89
imp 10544 89
imp 357 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 411
spec 413 17 1302
spec 10554 1 10555
mp 10534 10556 1302
subst 1303 1 51 10557 1452
spec 10554 5 10555
mp 10523 10559 1302
subst 1867 51 1 10558 10560
intro 10561
intro 10562
gen 10563
gen 10564
mp 10538 10539 10565
imp 3168 1414
all 10567
all 10568
= 386 4215
imp 10570 89
all 10571
imp 10572 89
+ 4220 112
= 17 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 10581 89
imp 10569 10582
imp 10583 89
imp 10584 89
imp 357 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
= 17 6454
imp 10594 89
imp 10593 10595
imp 10596 89
imp 10597 89
all 10598
= 386 2845
imp 10600 89
all 10601
imp 10602 89
+ 2850 112
= 17 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10603 10609
imp 10610 89
imp 10611 89
imp 2839 10612
imp 10613 89
imp 10614 89
imp 357 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 4430 2973
all 10624
all 10625
= 386 4413
imp 10627 89
all 10628
imp 10629 89
+ 4418 112
= 17 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10638 89
imp 10626 10639
imp 10640 89
imp 10641 89
imp 357 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
= 5 5805
imp 10651 89
imp 10650 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10623 10657
imp 448 2973
all 10659
all 10660
imp 10661 485
imp 10662 89
imp 10663 89
imp 357 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 500 3025
all 10673
all 10674
imp 10675 536
imp 10676 89
imp 10677 89
imp 357 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
= 5 6127
imp 10687 89
imp 10686 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10672 10693
all 10694
spec 558 112 1302
spec 10695 17 10696
spec 10658 5 10697
mp 10466 10698 1302
= 17 5805
imp 10700 89
imp 10650 10701
imp 10702 89
imp 10703 89
all 10704
= 224 2845
imp 10706 89
all 10707
imp 10708 89
+ 2850 127
= 17 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10709 10715
imp 10716 89
imp 10717 89
imp 2839 10718
imp 10719 89
imp 10720 89
imp 357 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 2911 89
imp 2976 10730
imp 10731 89
imp 10732 89
imp 357 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 3275 3025
all 10742
all 10743
* 2832 5
s 10745
= 386 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 112
= 17 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
imp 10759 89
imp 10744 10760
imp 10761 89
imp 10762 89
imp 357 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 10688
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10741 10776
imp 448 3025
all 10778
all 10779
imp 10780 485
imp 10781 89
imp 10782 89
imp 357 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
* 5 3313
s 10792
+ 10793 1
= 10794 368
imp 10795 89
all 10796
imp 10797 89
+ 373 10792
= 127 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
imp 292 10806
imp 500 10807
all 10808
all 10809
imp 10810 536
imp 10811 89
imp 10812 89
imp 357 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
= 5 8682
imp 10822 89
imp 10821 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10791 10828
all 10829
spec 558 127 1302
spec 10830 112 10831
spec 10777 5 10832
mp 10729 10833 1302
= 112 17
= 5824 1
mp 10700 1302 1302
intro 10837
intro 10838
mp 10702 1302 10839
intro 10840
dne 10841
subst 1493 17 5805 10842 1499
= 5824 6127
= 224 4413
imp 10845 89
all 10846
imp 10847 89
+ 4418 127
= 17 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 10856 89
imp 10626 10857
imp 10858 89
imp 10859 89
imp 357 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
= 1485 10746
imp 10869 89
all 10870
imp 10871 89
+ 10751 225
= 17 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
imp 10880 89
imp 10744 10881
imp 10882 89
imp 10883 89
imp 357 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10771 1867
imp 10892 10893
= 169 3009
imp 10895 89
all 10896
imp 10897 89
imp 10898 10807
all 10899
all 10900
* 2912 5
s 10902
= 224 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 127
= 17 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 10916 89
imp 10901 10917
imp 10918 89
imp 10919 89
imp 357 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
= 386 10903
imp 10929 89
all 10930
imp 10931 89
+ 10908 112
= 17 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
imp 10901 10941
imp 10942 89
imp 10943 89
imp 357 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 104
imp 10928 10953
all 10954
spec 10955 5 1302
spec 10894 1 10956
= 112 1020
imp 10958 89
imp 10868 10959
mp 10868 1302 1302
intro 10961
intro 10962
mp 10960 1302 10963
intro 10964
dne 10965
mp 10868 10957 10966
mp 10650 1302 1302
intro 10968
intro 10969
mp 10702 1302 10970
intro 10971
dne 10972
mp 10650 10967 10973
refl 1020
law 10975
subst 10844 5 1 10974 10976
subst 10836 5805 17 10843 10977
mp 10958 1302 1302
intro 10979
intro 10980
mp 10960 1302 10981
intro 10982
dne 10983
subst 5086 1020 17 10978 10984
mp 10835 1302 10985
intro 10986
gen 10987
mp 10705 10834 10988
intro 10989
dne 10990
mp 37 1302 10991
intro 10992
gen 10993
mp 10599 10699 10994
intro 10995
dne 10996
intro 10997
intro 10998
gen 10999
gen 11000
intro 11001
gen 11002
mp 10496 10566 11003
gen 11004
mp 589 10442 11005
intro 11006
imp 10599 89
= 112 5805
imp 11009 89
imp 10650 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
s 9149
= 7 11016
imp 11017 89
all 11018
imp 11019 89
* 1 11016
+ 11021 5
= 112 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11020 11027
imp 11028 89
imp 11029 89
all 11030
imp 3073 89
all 11032
imp 11033 89
all 11034
spec 442 5 1302
spec 11035 1 11036
spec 440 112 11037
= 127 6127
imp 11039 89
imp 10771 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
spec 11043 1 1302
= 127 350
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 348 11051
imp 11052 89
= 362 285
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 283 11058
imp 11059 89
= 362 1406
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 1405 11065
imp 11066 89
imp 11060 11067
imp 3168 11068
all 11069
all 11070
= 169 4215
imp 11072 89
all 11073
imp 11074 89
+ 4220 17
= 127 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11075 11081
imp 11082 89
imp 11083 89
imp 11071 11084
imp 11085 89
imp 11086 89
imp 11053 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
spec 10648 17 1302
= 342 3141
imp 11094 89
all 11095
imp 11096 89
+ 3146 51
= 112 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
* 366 127
s 11106
= 504 11107
imp 11108 89
all 11109
imp 11110 89
* 1 11107
+ 11112 502
= 225 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
imp 963 11120
imp 500 11121
all 11122
all 11123
imp 11124 11030
imp 11125 89
imp 11126 89
imp 11105 11127
imp 11128 89
spec 11090 5 1302
mp 11105 1302 1302
= 386 2832
imp 11132 89
all 11133
imp 11134 89
* 1176 225
s 11136
= 1401 11137
imp 11138 89
all 11139
imp 11140 89
* 1 11137
+ 11142 1399
= 362 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
imp 3910 11150
imp 11135 11151
* 366 362
s 11153
= 2960 11154
imp 11155 89
all 11156
imp 11157 89
* 1 11154
+ 11159 2958
= 449 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11158 11165
imp 11166 89
imp 820 11167
imp 2916 11168
all 11169
spec 11170 5 1302
spec 11152 1 11171
= 4138 2793
imp 11173 89
all 11174
imp 11175 89
imp 4158 1293
imp 4457 11177
spec 2767 362 2768
spec 11178 444 11179
mp 500 11180 1302
spec 102 362 1302
mp 11176 11181 11182
mp 2797 11172 11183
mp 963 11184 1302
intro 11185
intro 11186
gen 11187
gen 11188
mp 11124 1302 11189
mp 11029 11190 1302
intro 11191
mp 11126 11131 11192
intro 11193
mp 11129 11130 11194
intro 11195
mp 11092 11093 11196
intro 11197
mp 10650 1302 11198
* 2804 17
s 11200
= 365 11201
imp 11202 89
all 11203
imp 11204 89
* 1 11201
+ 11206 363
= 112 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11205 11212
imp 11213 89
= 224 11201
imp 11215 89
all 11216
imp 11217 89
+ 11206 127
= 112 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11218 11224
imp 11225 89
* 2843 112
s 11227
= 1485 11228
imp 11229 89
all 11230
imp 11231 89
* 1 11228
+ 11233 225
= 127 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11232 11239
imp 11240 89
= 7 11228
imp 11242 89
all 11243
imp 11244 89
+ 11233 5
= 127 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
imp 11253 5086
imp 11241 11254
* 2896 127
s 11256
= 169 11257
imp 11258 89
all 11259
imp 11260 89
* 1 11257
+ 11262 17
= 225 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
= 7 11257
imp 11271 89
all 11272
imp 11273 89
+ 11262 5
= 225 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 11282 104
imp 11270 11283
all 11284
imp 3910 104
imp 3898 11286
all 11287
all 11288
= 449 314
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 312 11294
imp 11295 89
= 449 326
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 325 11301
imp 11302 89
imp 11303 104
imp 11296 11304
all 11305
all 11306
all 11307
spec 339 17 1302
spec 11308 5 11309
spec 11289 223 11310
spec 11285 112 11311
spec 11255 5805 11312
mp 11226 11313 1302
= 1485 226
imp 11315 89
all 11316
imp 11317 89
= 4411 444
imp 11319 89
all 11320
imp 11321 89
* 444 112
s 11323
= 7 11324
imp 11325 89
all 11326
imp 11327 89
* 1 11324
+ 11329 5
= 127 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11328 11335
imp 11336 89
= 452 11228
imp 11338 89
all 11339
imp 11340 89
+ 11233 450
= 127 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11337 11349
imp 11322 11350
imp 2797 11121
all 11352
spec 11353 127 1302
spec 11351 1 11354
spec 92 223 1302
mp 11318 11355 11356
mp 11029 11357 1302
mp 11214 11314 11358
mp 11009 11199 11359
intro 11360
mp 11012 11046 11361
intro 11362
mp 11045 1302 11363
intro 11364
gen 11365
mp 11031 11038 11366
intro 11367
dne 11368
intro 11369
mp 484 1302 1302
intro 11371
intro 11372
mp 486 1302 11373
intro 11374
dne 11375
mp 484 11370 11376
intro 11377
mp 468 1302 1302
intro 11379
intro 11380
mp 486 1302 11381
intro 11382
dne 11383
mp 468 11378 11384
intro 11385
mp 487 1302 1302
intro 11387
intro 11388
mp 489 1302 11389
intro 11390
dne 11391
mp 487 11386 11392
intro 11393
mp 489 1302 3800
intro 11395
dne 11396
mp 357 11394 11397
intro 11398
mp 490 11399 1302
mp 11015 1302 11400
intro 11401
gen 11402
mp 492 1302 11403
intro 11404
dne 11405
mp 11008 1302 11406
intro 11407
gen 11408
mp 495 1302 11409
intro 11410
dne 11411
intro 11412
gen 11413
gen 11414
gen 11415
mp 559 11007 11416
intro 11417
imp 301 89
all 11419
+ 764 5
= 11421 17
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 325 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
* 193 5
spec 431 11432 1302
spec 11431 17 11433
imp 333 89
all 11435
imp 11436 89
spec 11435 1 1302
= 11421 225
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 325 11443
imp 11444 89
imp 11445 333
* 690 1
+ 11447 5
= 11448 362
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 2874 11453
imp 11454 89
imp 11455 2883
all 11456
= 294 449
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 283 11462
imp 11463 89
= 449 285
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 283 11469
imp 11470 89
imp 11464 11471
all 11472
all 11473
spec 436 112 1302
spec 11474 17 11475
spec 11457 5 11476
spec 11446 1 11477
mp 301 11478 1302
mp 292 11438 11479
intro 11480
mp 11437 1302 11481
intro 11482
gen 11483
mp 11420 11434 11484
intro 11485
dne 11486
gen 11487
gen 11488
gen 11489
mp 443 11418 11490
intro 11491
mp 283 1302 1302
intro 11493
intro 11494
mp 300 1302 11495
intro 11496
dne 11497
mp 283 1302 11498
mp 298 1302 1302
intro 11500
intro 11501
mp 300 1302 11502
intro 11503
dne 11504
spec 316 1 1302
= 225 1
+ 5365 17
= 11508 42
= 764 313
spec 66 279 1302
spec 11510 1 11511
refl 294
law 11513
subst 11509 293 284 11512 11514
= 1 11508
subst 11516 294 127 1302 11514
subst 11507 294 285 11515 11517
mp 286 11506 11518
intro 11519
mp 318 1302 11520
intro 11521
gen 11522
mp 297 11505 11523
intro 11524
dne 11525
mp 289 11499 11526
intro 11527
intro 11528
gen 11529
gen 11530
gen 11531
gen 11532
mp 437 11492 11533
intro 11534
= 264 168
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 263 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 430 11545
all 11546
= 7 168
imp 11548 89
all 11549
imp 11550 89
+ 9281 5
= 11552 0
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
ind 430
+ 58 0
= 11564 0
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 419 11569
imp 11570 89
spec 11560 0 1302
* 193 0
+ 11573 0
= 11574 0
spec 11566 0 1302
* 6 0
+ 11577 0
= 11578 1
mul0 193
law 11580
add0 11573
law 11582
subst 11579 11573 0 11581 11583
mp 11575 11576 11584
intro 11585
mp 11568 10022 11586
intro 11587
mp 11571 11572 11588
intro 11589
mp 11562 11563 11590
+ 234 5
= 11592 246
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 7605 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
mp 424 1302 1302
intro 11603
intro 11604
mp 426 1302 11605
intro 11606
dne 11607
+ 8671 5
= 11609 223
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 7696 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
= 6 246
imp 11620 89
= 2100 223
imp 11622 89
all 11623
imp 11624 89
+ 234 168
= 11626 246
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11625 11631
imp 11632 89
spec 11617 6 1302
imp 1822 89
imp 11635 2196
imp 1293 11636
spec 210 6 1302
spec 11637 246 11638
mp 4621 11639 1302
mp 11621 11640 1302
mp 11625 1302 11641
+ 251 6
= 11643 168
spec 11628 1 1302
+ 231 168
= 11646 1
s 264
+ 231 17
s 11649
= 11650 193
refl 11648
law 11652
subst 11651 264 17 1302 11653
addS 251 5
law 11655
subst 11647 11648 168 11654 11656
mp 11644 11645 11657
intro 11658
mp 11630 11642 11659
intro 11660
mp 11633 11634 11661
intro 11662
mp 11619 1302 11663
intro 11664
+ 234 0
= 11666 246
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 5489 11671
imp 11672 89
spec 11617 0 1302
spec 419 112 1302
mp 5489 1302 11675
* 246 193
+ 11677 0
= 11678 168
spec 11668 193 1302
* 223 6
+ 11681 0
= 11682 1
+ 251 246
+ 231 223
= 11685 1
+ 64 1
+ 64 168
= 11687 11688
= 1 223
subst 10100 6 246 1302 10331
refl 246
law 11692
subst 11690 246 6 11691 11693
+ 58 6
refl 11695
law 11696
subst 11689 6 246 11694 11697
subst 11686 11643 168 11657 11698
mulS 246 1
law 11700
add0 11677
law 11702
subst 11683 11677 11684 11701 11703
subst 11683 11684 168 11699 11704
mp 11679 11680 11705
intro 11706
mp 11670 11676 11707
intro 11708
mp 11673 11674 11709
intro 11710
mp 11619 1302 11711
intro 11712
mp 11621 11665 11713
intro 11714
dne 11715
mp 11619 1302 11716
intro 11717
gen 11718
mp 423 11608 11719
intro 11720
dne 11721
intro 11722
mp 263 1302 1302
intro 11724
intro 11725
mp 426 1302 11726
intro 11727
dne 11728
mp 263 11723 11729
mp 11602 1302 11730
intro 11731
gen 11732
mp 429 1302 11733
intro 11734
dne 11735
intro 11736
gen 11737
mp 11547 11591 11738
gen 11739
mp 432 11535 11740
intro 11741
imp 97 419
spec 175 0 1302
spec 11743 1 11744
mp 97 11745 7587
gen 11746
mp 420 11742 11747
intro 11748
= 5 51
= 17 51
= 224 3141
imp 11752 89
all 11753
imp 11754 89
+ 3146 127
= 112 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11755 11761
imp 11762 89
imp 3154 1494
imp 11763 11764
= 169 3104
imp 11766 89
all 11767
imp 11768 89
+ 3109 17
= 127 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
= 7 3104
imp 11778 89
all 11779
imp 11780 89
+ 3109 5
= 127 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11781 11787
imp 11788 89
imp 11789 104
imp 11777 11790
all 11791
= 362 314
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 312 11797
imp 11798 89
= 362 326
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 325 11804
imp 11805 89
imp 11806 104
imp 11799 11807
all 11808
all 11809
all 11810
spec 339 5 1302
spec 11811 1 11812
spec 337 0 11813
spec 11792 17 11814
spec 11765 51 11815
mp 398 11816 1302
mp 357 11817 1302
intro 11818
mp 398 1302 1302
intro 11820
intro 11821
mp 400 1302 11822
intro 11823
dne 11824
mp 398 11819 11825
intro 11826
mp 385 1302 1302
intro 11828
intro 11829
mp 400 1302 11830
intro 11831
dne 11832
mp 385 11827 11833
intro 11834
mp 401 1302 1302
intro 11836
intro 11837
mp 403 1302 11838
intro 11839
dne 11840
mp 401 11835 11841
intro 11842
mp 403 1302 3800
intro 11844
dne 11845
mp 357 11843 11846
intro 11847
mp 404 11848 1302
mp 11751 1302 11849
intro 11850
gen 11851
mp 406 1302 11852
intro 11853
dne 11854
mp 11750 1302 11855
intro 11856
gen 11857
mp 409 1302 11858
intro 11859
dne 11860
intro 11861
gen 11862
gen 11863
mp 414 11749 11864
intro 11865
+ 764 17
= 11867 225
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 312 11872
imp 11873 89
+ 5542 112
= 11875 362
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 5346 11880
imp 11881 89
= 7 4694
imp 11883 89
all 11884
imp 11885 89
+ 5542 5
= 11887 362
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 1867
imp 11882 11895
+ 5554 17
= 11897 449
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 4733 11902
imp 11903 89
= 7 4729
imp 11905 89
all 11906
imp 11907 89
+ 5554 5
= 11909 449
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11908 11914
imp 11915 89
imp 11916 104
imp 11904 11917
all 11918
= 252 501
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 250 11924
imp 11925 89
= 264 501
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 263 11931
imp 11932 89
imp 11933 104
imp 11926 11934
all 11935
all 11936
spec 276 127 1302
spec 11937 278 11938
spec 11919 5 11939
spec 11896 1 11940
+ 4699 5
= 362 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11886 11947
imp 11948 89
imp 11949 11894
+ 5576 5
= 11951 449
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 811 11956
imp 11957 89
imp 820 11958
all 11959
= 501 285
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 283 11965
imp 11966 89
= 294 501
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 283 11972
imp 11973 89
imp 11967 11974
all 11975
all 11976
spec 305 127 1302
spec 11977 112 11978
spec 11960 17 11979
spec 11950 5 11980
mp 321 11981 1302
mp 11874 11941 11982
spec 11950 1 11980
mp 333 11984 1302
mp 11445 11983 11985
intro 11986
intro 11987
gen 11988
gen 11989
gen 11990
gen 11991
gen 11992
mp 340 11866 11993
intro 11994
mp 291 1302 11495
intro 11996
dne 11997
mp 283 1302 11998
spec 11869 1 1302
= 11508 1
subst 12001 285 127 5285 11515
mp 295 12000 12002
intro 12003
mp 11871 1302 12004
intro 12005
gen 12006
mp 288 5275 12007
intro 12008
dne 12009
mp 298 11999 12010
intro 12011
intro 12012
gen 12013
gen 12014
gen 12015
gen 12016
mp 306 11995 12017
intro 12018
imp 236 89
all 12020
= 232 11649
= 5926 4402
= 127 112
imp 12023 12024
= 6130 13
= 225 5
imp 12026 12027
all 12028
spec 46 112 1302
spec 12029 17 12030
spec 12025 231 12031
+ 9149 127
= 12033 1
= 362 1
+ 8671 112
+ 9149 112
= 12036 12037
= 386 226
imp 12039 89
all 12040
imp 12041 89
= 224 444
imp 12043 89
all 12044
imp 12045 89
+ 521 112
= 12047 362
+ 8671 127
= 12049 362
imp 12050 204
imp 12048 12051
imp 12046 12052
= 1485 2793
imp 12054 89
all 12055
imp 12056 89
+ 4214 127
= 12058 449
* 444 1
+ 12060 225
= 12061 449
imp 12062 204
imp 12059 12063
imp 12057 12064
all 12065
= 4411 2832
imp 12067 89
all 12068
imp 12069 89
+ 4412 225
= 12071 501
* 2793 1
+ 12073 17
= 12074 501
imp 12075 204
imp 12072 12076
imp 12070 12077
all 12078
all 12079
= 224 2912
imp 12081 89
all 12082
imp 12083 89
+ 10745 112
= 12085 939
* 2832 1
+ 12087 17
= 12088 939
imp 12089 204
imp 12086 12090
imp 12084 12091
all 12092
all 12093
all 12094
= 232 2957
= 235 2957
imp 12097 204
imp 12096 12098
imp 230 12099
all 12100
all 12101
all 12102
all 12103
spec 244 225 1302
spec 12104 127 12105
spec 12095 17 12106
spec 12080 112 12107
spec 12066 1 12108
spec 12053 5 12109
mp 12042 12110 1302
mp 236 12111 1302
mp 233 12112 1302
mp 108 1929 12113
= 1485 444
imp 12115 89
all 12116
imp 12117 89
= 12033 362
= 12036 362
imp 12120 632
imp 12119 12121
imp 12118 12122
= 4411 2793
imp 12124 89
all 12125
imp 12126 89
+ 4214 225
= 12128 449
+ 12060 127
= 12130 449
imp 12131 204
imp 12129 12132
imp 12127 12133
all 12134
= 3547 2832
imp 12136 89
all 12137
imp 12138 89
+ 4412 362
= 12140 501
imp 12141 12076
imp 12139 12142
all 12143
all 12144
spec 12095 112 12106
spec 12145 17 12146
spec 12135 5 12147
spec 12123 1 12148
mp 230 12149 1302
mp 233 12150 1302
mp 236 12151 1302
mp 204 12114 12152
subst 3512 5 1 12153 3514
subst 1303 1 5 12154 1452
refl 11649
law 12156
subst 12038 5 1 12155 12157
= 1 12047
refl 235
law 12160
subst 12159 235 225 1302 12161
subst 12035 235 11649 12158 12162
subst 12034 225 11649 12163 1302
mp 12022 12032 12164
mp 10835 1302 12165
intro 12166
gen 12167
mp 12021 1302 12168
intro 12169
dne 12170
mp 37 1302 12171
intro 12172
gen 12173
mp 255 1302 12174
intro 12175
dne 12176
intro 12177
mp 268 1302 1302
intro 12179
intro 12180
mp 270 1302 12181
intro 12182
dne 12183
mp 268 12178 12184
intro 12185
mp 270 1302 11726
intro 12187
dne 12188
mp 263 12186 12189
intro 12190
mp 271 12191 1302
intro 12192
mp 256 1302 1302
intro 12194
intro 12195
mp 258 1302 12196
intro 12197
dne 12198
mp 256 12193 12199
intro 12200
mp 250 1302 1302
intro 12202
intro 12203
mp 258 1302 12204
intro 12205
dne 12206
mp 250 12201 12207
intro 12208
mp 259 12209 1302
intro 12210
intro 12211
gen 12212
gen 12213
gen 12214
gen 12215
mp 277 12019 12216
intro 12217
s 12033
+ 12219 1
= 12220 12033
imp 12221 89
all 12222
imp 12223 89
spec 181 232 1302
+ 12047 1
= 12226 12033
imp 12227 89
all 12228
imp 12229 89
= 12220 12047
imp 12231 89
all 12232
imp 12233 89
+ 11323 225
s 12235
+ 12236 1
* 444 17
+ 12238 127
= 12237 12239
imp 12240 89
all 12241
imp 12242 89
+ 12239 1
= 12244 5
imp 12245 89
all 12246
imp 12247 89
= 12237 5
imp 12249 89
all 12250
imp 12251 89
imp 12248 12252
imp 12243 12253
* 2793 127
+ 12255 362
s 12256
+ 12257 1
= 12258 17
imp 12259 89
all 12260
imp 12261 89
= 12258 5
imp 12263 89
all 12264
imp 12265 89
imp 108 12266
imp 12262 12267
all 12268
s 232
spec 125 12270 1302
spec 12269 235 12271
spec 12254 232 12272
+ 9149 226
+ 12274 1
= 12275 12047
imp 12276 89
all 12277
imp 12278 89
= 12220 12274
imp 12280 89
all 12281
imp 12282 89
+ 11323 444
= 12237 12284
imp 12285 89
all 12286
imp 12287 89
+ 12284 1
= 12289 5
imp 12290 89
all 12291
imp 12292 89
imp 12293 12252
imp 12288 12294
spec 12269 11685 12271
spec 12295 235 12296
+ 9149 223
+ 12298 1
= 12299 12274
imp 12300 89
all 12301
imp 12302 89
= 12220 12298
imp 12304 89
all 12305
imp 12306 89
+ 11323 226
= 12237 12308
imp 12309 89
all 12310
imp 12311 89
+ 12308 1
= 12313 5
imp 12314 89
all 12315
imp 12316 89
imp 12317 12252
imp 12312 12318
+ 231 246
spec 12269 12320 12271
spec 12319 11685 12321
= 12270 12320
= 12219 1
imp 12324 12252
spec 110 12270 1302
spec 12325 12320 12326
= 1 12298
addS 231 112
law 12329
refl 12320
law 12331
subst 12328 12320 12270 12330 12332
mp 12323 12327 12333
mp 12307 12322 12334
+ 9149 1
= 12336 9149
imp 12337 89
all 12338
imp 12339 89
+ 11323 1
= 12341 11323
imp 12342 89
all 12343
imp 12344 89
+ 11323 5
= 12313 12346
imp 12347 89
all 12348
imp 12349 89
imp 1999 12350
imp 12345 12351
+ 12255 1
= 12353 12255
imp 12354 89
all 12355
imp 12356 89
+ 12255 17
+ 12358 1
+ 12255 5
= 12359 12360
imp 12361 89
all 12362
imp 12363 89
imp 108 12364
imp 12357 12365
all 12366
+ 3661 1
= 12368 112
imp 12369 89
all 12370
imp 12371 89
+ 3661 17
+ 12373 1
= 12374 135
imp 12375 89
all 12376
imp 12377 89
imp 108 12378
imp 12372 12379
all 12380
all 12381
spec 144 231 1302
spec 12382 231 12383
spec 12367 246 12384
spec 12352 223 12385
spec 92 231 1302
mp 12340 12386 12387
mp 230 12388 1302
mp 12303 12335 12389
mp 12283 12297 12390
+ 521 1
= 12392 12047
imp 12393 89
all 12394
imp 12395 89
= 12275 521
imp 12397 89
all 12398
imp 12399 89
= 12289 12238
imp 12401 89
all 12402
imp 12403 89
+ 12238 1
= 12405 5
imp 12406 89
all 12407
imp 12408 89
imp 12409 12293
imp 12404 12410
+ 12255 2793
+ 12412 1
= 12413 17
imp 12414 89
all 12415
imp 12416 89
= 12413 5
imp 12418 89
all 12419
imp 12420 89
imp 108 12421
imp 12417 12422
all 12423
spec 125 11685 1302
spec 12424 234 12425
spec 12411 235 12426
* 226 168
+ 12428 1
= 12429 521
imp 12430 89
all 12431
imp 12432 89
= 12275 12428
imp 12434 89
all 12435
imp 12436 89
* 444 246
= 12289 12438
imp 12439 89
all 12440
imp 12441 89
+ 12438 1
= 12443 5
imp 12444 89
all 12445
imp 12446 89
imp 12447 12293
imp 12442 12448
spec 12424 11681 12425
spec 12449 234 12450
= 11685 11681
= 12274 1
imp 12453 12293
spec 110 11685 1302
spec 12454 11681 12455
= 1 12428
mulS 223 5
law 12458
refl 11681
law 12460
subst 12457 11681 11685 12459 12461
mp 12452 12456 12462
mp 12437 12451 12463
= 12443 4214
imp 12465 89
all 12466
imp 12467 89
imp 1293 12468
imp 11322 12469
= 3547 2793
imp 12471 89
all 12472
imp 12473 89
* 2793 17
+ 12475 1
= 12476 4412
imp 12477 89
all 12478
imp 12479 89
imp 108 12480
imp 12474 12481
all 12482
= 3560 112
imp 12484 89
all 12485
imp 12486 89
* 2832 17
+ 12488 1
= 12489 148
imp 12490 89
all 12491
imp 12492 89
imp 108 12493
imp 12487 12494
all 12495
all 12496
spec 157 223 1302
spec 12497 223 12498
spec 12483 6 12499
spec 12470 1 12500
mp 11318 12501 11356
mp 186 12502 1302
mp 12433 12464 12503
mp 12400 12427 12504
= 235 235
spec 12394 17 1302
mp 12506 12507 12161
intro 12508
mp 12396 12505 12509
mp 12279 12391 12510
mp 12234 12273 12511
= 235 232
= 12047 1
imp 12514 12248
spec 110 235 1302
spec 12515 232 12516
= 1 12033
refl 232
law 12519
subst 12518 232 225 1302 12520
subst 12514 225 232 12521 1302
mp 12513 12517 12522
mp 12230 12512 12523
mp 12224 12225 12524
intro 12525
mp 186 12526 2454
intro 12527
dne 12528
intro 12529
intro 12530
intro 12531
gen 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
mp 245 12218 12538
intro 12539
imp 1303 89
spec 209 5 7818
imp 640 632
spec 206 5 1302
spec 12543 1 12544
mp 200 12545 1302
mp 204 12542 12546
spec 10230 1 10231
subst 1303 1 5 1302 1452
mp 104 12548 12549
mp 108 1302 12550
intro 12551
mp 12541 12547 12552
intro 12553
gen 12554
gen 12555
mp 222 12540 12556
intro 12557
spec 2767 1 2768
spec 7581 5 12559
spec 3478 1 3479
mp 108 12561 1302
mp 187 12562 1302
mp 186 12560 12563
mp 204 12564 1302
mp 2749 2750 12565
intro 12566
dne 12567
intro 12568
intro 12569
gen 12570
gen 12571
mp 215 12558 12572
intro 12573
mp 192 9964 1302
spec 2064 1 1302
+ 223 5
= 12577 1
= 1 133
refl 135
law 12580
subst 12579 135 17 1302 12581
subst 1493 17 135 12582 1499
= 12577 128
+ 51 4402
+ 112 193
+ 127 6
= 1 12587
= 12587 1
+ 112 415
+ 127 1703
= 12591 1
+ 51 113
+ 51 4201
= 12594 415
spec 6355 1 6356
refl 12593
law 12597
subst 12595 113 4402 12596 12598
+ 127 415
+ 51 128
= 12600 12601
spec 6367 51 6368
spec 12602 1 12603
subst 12592 12593 12585 12599 12604
= 12587 128
refl 12586
law 12607
subst 12606 193 415 2362 12608
subst 12589 12590 12585 12605 12609
subst 12588 12586 12585 12610 12608
+ 6753 1
+ 6104 5
= 12613 1
+ 6104 1
= 12615 12601
spec 1715 112 1716
spec 12616 1 12617
subst 12614 12593 12585 12599 12618
= 12577 13
refl 386
law 12621
subst 12620 246 6753 6978 12622
subst 12578 12612 12585 12619 12623
subst 12578 12585 12586 12611 12624
subst 12584 193 5 9297 12625
subst 12578 135 17 12583 12626
mp 7576 12576 12627
intro 12628
mp 2066 1302 12629
intro 12630
gen 12631
mp 196 12575 12632
intro 12633
dne 12634
mp 7579 1302 12635
intro 12636
= 112 113
= 1 6964
refl 1827
law 12640
subst 12639 1827 17 8914 12641
subst 12638 0 1 9971 12642
subst 1494 25 5 1302 12643
mp 37 1302 12644
intro 12645
dne 12646
mp 7579 1302 12647
intro 12648
mp 192 12637 12649
intro 12650
dne 12651
mp 7579 1302 12652
intro 12653
gen 12654
mp 107 1302 12655
intro 12656
dne 12657
intro 12658
intro 12659
gen 12660
gen 12661
mp 211 12574 12662
intro 12663
= 8 168
imp 12665 89
all 12666
imp 12667 89
imp 1140 12668
all 12669
imp 206 12670
all 12671
imp 97 89
imp 12673 9995
all 12674
ind 206
mp 97 1302 7587
intro 12677
dne 12678
intro 12679
gen 12680
mp 12675 12676 12681
= 25 246
imp 12683 89
all 12684
imp 12685 89
spec 175 1 1302
spec 174 17 12687
imp 10057 677
spec 12689 1 1302
= 224 6
imp 12691 89
all 12692
imp 12693 89
imp 853 12694
spec 175 17 1302
spec 12695 1 12696
mp 121 12697 1302
subst 1521 193 5 9297 12698
mp 7579 1302 12699
intro 12700
mp 640 12690 12701
mp 632 12688 12702
subst 10053 193 5 9297 12703
mp 12686 1302 12704
intro 12705
gen 12706
mp 196 12575 12707
intro 12708
dne 12709
mp 12668 1302 12710
intro 12711
spec 97 6 1302
subst 2201 0 1 9971 12713
mp 12668 1302 12714
intro 12715
mp 192 12712 12716
intro 12717
dne 12718
intro 12719
gen 12720
intro 12721
gen 12722
mp 12672 12682 12723
mp 207 12664 12724
intro 12725
= 193 0
imp 12727 89
= 6 193
imp 12729 89
all 12730
imp 12731 89
imp 12728 12732
imp 198 12733
all 12734
= 0 0
imp 12736 89
= 0 193
imp 12738 89
all 12739
imp 12740 89
imp 12737 12741
ind 198
refl 0
law 12744
mp 12736 1302 12745
intro 12746
dne 12747
intro 12748
mp 12742 12743 12749
= 193 193
spec 12730 1 1302
refl 193
law 12753
mp 12751 12752 12754
intro 12755
intro 12756
intro 12757
gen 12758
mp 12735 12750 12759
mp 199 12726 12760
intro 12761
mp 186 12560 1302
spec 110 1 1302
spec 109 5 12764
subst 3512 5 1 1302 3514
mp 1303 12765 12766
mp 204 12763 12767
mp 2749 2750 12768
intro 12769
intro 12770
gen 12771
gen 12772
mp 190 12762 12773
intro 12774
nz 1
law 12776
+ 5 193
= 12778 1825
+ 1 6
= 12780 2348
= 6 0
imp 12781 12782
+ 1 168
= 12784 13
= 168 5
imp 12785 12786
all 12787
spec 46 193 1302
spec 12788 0 12789
spec 12783 5 12790
+ 17 6
= 12792 1
= 1 1827
refl 1825
law 12795
subst 12794 1825 5 1831 12796
subst 8525 5 1825 12797 1302
+ 17 1703
= 12799 1
+ 17 415
= 12801 1710
spec 6208 51 6209
spec 12802 1 12803
subst 12800 1713 8522 8532 12804
= 12792 25
refl 12778
law 12807
subst 12806 193 415 2362 12808
subst 12793 7435 8522 12805 12809
subst 12793 8522 7 8540 12810
subst 12793 7 1825 12798 12811
mp 12779 12791 12812
mp 12727 12777 12813
mp 89 1302 12814
intro 12815
gen 12816
mp 179 1302 12817
intro 12818
dne 12819
intro 12820
gen 12821
mp 182 12775 12822
intro 12823
spec 10341 1 1302
+ 246 5
= 12826 193
= 1 135
refl 25
law 12829
subst 12828 25 5 1302 12830
subst 3512 5 25 12831 3514
= 12826 1
+ 51 42
s 25
s 135
= 1 12836
= 12836 1
+ 42 51
+ 5 112
+ 12840 51
= 12841 1
+ 1 1705
spec 7436 17 7438
+ 1 1699
+ 5 6960
= 12846 8
refl 12845
law 12848
subst 12847 1699 1705 8909 12849
+ 12840 1
= 12851 6206
spec 22 17 5922
spec 12852 51 12853
subst 12842 12845 12843 12850 12854
subst 12842 12843 12834 12844 12855
s 42
= 1 12841
+ 42 0
s 12859
+ 12840 0
s 12861
= 12862 193
add0 42
law 12864
refl 12860
law 12866
subst 12863 12859 42 12865 12867
addS 42 0
law 12869
subst 12842 12860 12857 12868 12870
refl 12839
law 12872
subst 12858 12839 12857 12871 12873
= 12836 193
spec 4403 1 4404
refl 12835
law 12877
subst 12875 25 42 12876 12878
subst 12838 12857 12839 12874 12879
subst 12838 12839 12834 12856 12880
subst 12837 12835 12834 12881 12878
+ 6753 5
= 12883 1
+ 51 135
= 12885 415
refl 1710
law 12887
subst 12886 25 42 12876 12888
= 12612 12593
spec 1715 17 1716
spec 12890 1 12891
subst 12884 1710 12834 12889 12892
= 12826 13
refl 169
law 12895
subst 12894 168 1705 8924 12896
subst 12833 1709 12834 12893 12897
subst 12833 12834 12835 12882 12898
subst 12827 25 5 12832 12899
mp 170 12825 12900
intro 12901
mp 10343 1302 12902
intro 12903
gen 12904
mp 107 1302 12905
intro 12906
dne 12907
intro 12908
gen 12909
gen 12910
mp 176 12824 12911
intro 12912
spec 130 1 1302
+ 113 5
= 12915 18
= 6677 113
= 4201 112
imp 12917 12918
= 4062 8
= 4061 5
imp 12920 12921
all 12922
spec 40 113 1302
spec 12923 17 12924
spec 12919 5 12925
+ 4201 17
= 12927 1
+ 1 12840
+ 133 5
= 1 12930
= 12930 1
+ 17 127
+ 12933 5
= 12934 1
+ 5 4402
spec 32 112 6224
+ 17 4201
= 12938 25
refl 6206
law 12940
subst 12939 113 4402 12596 12941
+ 12933 1
+ 17 128
= 12943 12944
spec 5879 112 5880
spec 12945 1 12946
subst 12935 6206 12936 12942 12947
subst 12935 12936 12929 12937 12948
= 12930 13
spec 6355 5 6356
refl 159
law 12952
subst 12950 135 12840 12951 12953
subst 12932 12851 12929 12949 12954
subst 12931 159 12929 12955 12953
+ 4402 5
+ 5 127
+ 12958 17
= 12959 1
+ 1 135
+ 5 133
= 12962 8
refl 12961
law 12964
subst 12963 135 12840 12951 12965
+ 12958 1
= 12967 6376
spec 22 112 5922
spec 12968 5 12969
subst 12960 12961 12929 12966 12970
= 12927 42
refl 12915
law 12973
subst 12972 113 4402 12596 12974
subst 12928 12957 12929 12971 12975
subst 12928 12929 159 12956 12976
subst 12928 159 18 1302 12977
mp 12916 12926 12978
mp 114 12914 12979
intro 12980
mp 132 1302 12981
intro 12982
gen 12983
mp 162 1302 12984
intro 12985
dne 12986
intro 12987
gen 12988
gen 12989
gen 12990
mp 167 12913 12991
intro 12992
* 225 112
+ 12994 1
= 12995 146
imp 12996 89
all 12997
imp 12998 89
* 362 127
+ 13000 1
= 13001 12994
imp 13002 89
all 13003
imp 13004 89
+ 2652 6462
+ 12994 13006
= 13007 146
spec 13003 13006 1302
+ 2930 64
+ 13000 13010
= 13011 548
= 1 5764
refl 769
law 13014
subst 13013 769 127 1302 13015
subst 5282 127 769 13016 5284
* 5764 5
+ 2930 13018
+ 13000 13019
* 5764 1
= 13020 13021
= 1 4201
refl 113
law 13024
subst 13023 113 17 1302 13025
subst 1493 17 113 13026 1499
= 13020 1
+ 2652 989
+ 5805 13029
+ 64 13030
* 769 113
* 5764 4201
= 1 13033
= 13033 1
+ 5 225
* 13036 4402
+ 17 362
* 13038 12958
= 13039 1
+ 64 2652
+ 5805 989
+ 13041 13042
+ 6612 2930
+ 363 2801
+ 13044 13045
= 13046 1
+ 2652 13042
+ 64 13048
+ 2930 13045
+ 6612 13050
= 13051 6628
+ 2930 5849
+ 363 7972
= 13053 13054
spec 8968 5805 8969
spec 13055 989 13056
refl 13049
law 13058
subst 13052 13048 13030 13057 13059
+ 13044 1
+ 6612 7972
= 13061 13062
spec 6744 2652 6745
spec 13063 13042 13064
subst 13047 13049 13031 13060 13065
* 5 4402
* 225 4402
+ 13067 13068
* 17 12958
* 362 12958
+ 13070 13071
= 13072 1
+ 13041 13068
+ 13044 13071
= 13075 13061
= 13071 1
+ 6120 12994
+ 6435 13000
= 13079 1
+ 5805 12994
+ 363 13000
= 13082 5849
spec 6442 112 6443
refl 13081
law 13085
subst 13083 12994 989 13084 13086
+ 1 13000
= 13079 13088
refl 13078
law 13090
subst 13089 6120 5805 6444 13091
subst 13080 13081 13042 13087 13092
* 362 8
+ 6435 6441
= 13094 13095
* 449 8
* 449 5
+ 13098 9112
= 13097 13099
all 13100
spec 74 225 1302
spec 13101 1 13102
spec 13096 112 13103
subst 13077 13078 13042 13093 13104
refl 13074
law 13106
subst 13076 13068 13042 13105 13107
+ 1 13071
= 13072 13109
= 13070 1
+ 59 2652
+ 69 2930
= 13113 8788
refl 13112
law 13115
subst 13114 59 64 8028 13116
spec 1746 1 1747
spec 72 112 13118
subst 13111 13112 13041 13117 13119
refl 13069
law 13121
subst 13110 13067 13041 13120 13122
subst 13073 13074 13043 13108 13123
* 13038 1
+ 70 6441
= 13125 13126
* 135 1
+ 606 59
= 13128 13129
all 13130
spec 80 5 1302
spec 13131 225 13132
spec 13127 4402 13133
subst 13040 13069 13043 13124 13134
subst 13040 13043 13031 13066 13135
* 13036 113
* 13038 4201
= 13138 13125
refl 13137
law 13140
subst 13139 113 4402 12596 13141
* 1 4201
= 13033 13143
spec 6066 5 6067
refl 13032
law 13146
subst 13144 769 13036 13145 13147
subst 13035 13137 13037 13142 13148
subst 13035 13037 13031 13136 13149
subst 13034 13032 13031 13150 13147
+ 5805 2652
+ 64 13152
+ 989 13153
+ 363 2930
+ 6612 13155
+ 2801 13156
= 13157 1
+ 989 13152
+ 64 13159
+ 2801 13155
+ 6612 13161
= 13162 6628
= 13161 1
+ 989 2652
+ 5805 13165
+ 2801 2930
+ 363 13167
= 13168 5849
+ 2801 1
+ 1 2801
= 13170 13171
spec 15 989 1302
spec 13172 2652 13173
refl 13166
law 13175
subst 13169 13165 13029 13174 13176
+ 2801 5849
+ 363 13170
= 13178 13179
+ 2840 8
+ 2840 1
+ 5 13182
= 13181 13183
all 13184
spec 34 989 1302
spec 13185 5805 13186
spec 13180 2652 13187
subst 13164 13166 13030 13177 13188
refl 13160
law 13190
subst 13163 13159 13030 13189 13191
+ 2801 6628
+ 6612 13170
= 13193 13194
spec 13185 64 13186
spec 13195 13152 13196
subst 13158 13160 13031 13192 13197
* 769 1
+ 2652 13199
+ 989 13200
+ 2801 13019
= 13202 13170
= 13019 1
+ 64 5805
+ 2652 13205
+ 6612 363
+ 2930 13207
= 13208 1
+ 2652 5805
+ 64 13210
+ 2930 363
+ 6612 13212
= 13213 6628
spec 8789 5805 8790
refl 13211
law 13216
subst 13214 13210 13152 13215 13217
+ 2930 6628
= 13219 13062
spec 8968 64 8969
spec 13220 5805 13221
subst 13209 13211 13153 13218 13222
= 13019 7972
= 13018 1
* 13036 1
* 13038 5
= 13227 1
+ 59 6120
+ 69 6435
= 13230 1
+ 64 6120
+ 6612 6435
= 13233 6628
refl 13232
law 13235
subst 13234 6120 5805 6444 13236
= 13230 6448
refl 13229
law 13239
subst 13238 59 64 8028 13240
subst 13231 13232 13205 13237 13241
spec 13127 1 13133
subst 13228 13229 13205 13242 13243
= 13018 64
refl 13199
law 13246
subst 13245 769 13036 13145 13247
subst 13225 13226 13205 13244 13248
refl 13200
law 13250
subst 13224 13199 13205 13249 13251
subst 13204 13206 13153 13223 13252
refl 13201
law 13254
subst 13203 13200 13153 13253 13255
+ 1 13019
= 13020 13257
+ 12994 13200
refl 13259
law 13260
subst 13258 12994 989 13084 13261
subst 13028 13201 13154 13256 13262
subst 13028 13154 13031 13198 13263
subst 13028 13031 13032 13151 13264
subst 13022 113 17 13027 13265
subst 13012 769 127 13017 13266
mp 13008 13009 13267
intro 13268
mp 13005 1302 13269
intro 13270
gen 13271
mp 116 1302 13272
intro 13273
dne 13274
mp 12999 1302 13275
intro 13276
gen 13277
mp 131 1302 13278
intro 13279
dne 13280
intro 13281
intro 13282
gen 13283
gen 13284
gen 13285
gen 13286
mp 158 12993 13287
intro 13288
+ 225 112
+ 13290 1
= 13291 133
imp 13292 89
all 13293
imp 13294 89
+ 362 127
+ 13296 1
= 13297 13290
imp 13298 89
all 13299
imp 13300 89
+ 13290 8
= 13302 133
spec 13299 8 1302
+ 13296 18
= 13305 4402
+ 5764 1
= 13305 13307
= 13305 1
+ 112 225
+ 5 13310
+ 1 13311
+ 769 113
+ 5764 4201
= 1 13314
= 13314 1
+ 13036 4402
+ 13038 12958
= 13318 1
+ 1 13310
+ 5 13320
spec 32 13310 6224
+ 225 4402
+ 5 13323
+ 362 12958
+ 17 13325
= 13326 25
= 13325 1
+ 1 13290
+ 5 13296
= 13330 8
spec 6066 112 6067
refl 13329
law 13333
subst 13331 13290 13310 13332 13334
+ 362 8
+ 5 4123
= 13336 13337
+ 449 8
+ 5 4138
= 13339 13340
all 13341
spec 34 225 1302
spec 13342 1 13343
spec 13338 112 13344
subst 13328 13329 13320 13335 13345
refl 13324
law 13347
subst 13327 13323 13320 13346 13348
+ 13038 1
+ 17 4123
= 13350 13351
spec 5879 225 5880
spec 13352 4402 13353
subst 13319 13324 13321 13349 13354
subst 13319 13321 13312 13322 13355
+ 13036 113
+ 13038 4201
= 13358 13350
refl 13357
law 13360
subst 13359 113 4402 12596 13361
+ 1 4201
= 13314 13363
refl 13313
law 13365
subst 13364 769 13036 13145 13366
subst 13316 13357 13317 13362 13367
subst 13316 13317 13312 13356 13368
subst 13315 13313 13312 13369 13366
+ 13310 13
+ 127 362
+ 13372 5932
= 13373 1
+ 1 13036
+ 112 13375
+ 5 13038
+ 127 13377
= 13378 1
+ 112 13036
+ 1 13380
+ 127 13038
+ 5 13382
= 13383 8
+ 127 25
= 13385 12944
spec 6367 5 6368
spec 13386 225 13387
refl 13381
law 13389
subst 13384 13380 13311 13388 13390
spec 6377 13036 6378
subst 13379 13381 13312 13391 13392
+ 225 13
+ 112 13394
+ 362 5932
+ 127 13396
= 13397 128
= 13396 1
+ 1 769
+ 5 5764
= 13401 8
refl 13400
law 13403
subst 13402 769 13036 13145 13404
spec 13338 5 13344
subst 13399 13400 13375 13405 13406
refl 13395
law 13408
subst 13398 13394 13375 13407 13409
+ 13372 1
+ 127 4123
= 13411 13412
+ 769 1
= 13414 6364
all 13415
spec 23 112 1302
spec 13416 225 13417
spec 13413 13 13418
subst 13374 13395 13376 13410 13419
subst 13374 13376 13312 13393 13420
+ 13310 8
+ 13372 18
= 13423 13411
refl 13422
law 13425
subst 13424 8 13 6166 13426
+ 1 18
= 13305 13428
refl 13302
law 13430
subst 13429 13290 13310 13332 13431
subst 13309 13422 13371 13427 13432
subst 13309 13371 13312 13421 13433
subst 13309 13312 13313 13370 13434
subst 13308 113 17 13027 13435
subst 13306 769 127 13017 13436
mp 13303 13304 13437
intro 13438
mp 13301 1302 13439
intro 13440
gen 13441
mp 116 1302 13442
intro 13443
dne 13444
mp 13295 1302 13445
intro 13446
gen 13447
mp 131 1302 13448
intro 13449
dne 13450
intro 13451
intro 13452
gen 13453
gen 13454
gen 13455
gen 13456
mp 145 13289 13457
intro 13458
= 6375 17
spec 10253 8 1302
+ 225 18
= 13462 1
= 13462 13
= 1 4061
subst 13465 4201 112 1302 4208
refl 112
law 13467
subst 7774 112 4201 13466 13468
+ 1 12958
+ 4061 5
= 1 13471
= 13471 1
+ 4399 5
= 13474 1
+ 5 5926
spec 32 127 6224
+ 17 769
= 13478 25
spec 6131 1 6132
refl 6376
law 13481
subst 13479 128 5926 13480 13482
+ 4399 1
+ 17 4111
= 13484 13485
spec 5879 127 5880
spec 13486 1 13487
subst 13475 6376 13476 13483 13488
subst 13475 13476 13470 13477 13489
= 13471 13
spec 6131 5 6132
refl 6677
law 13493
subst 13491 4201 12958 13492 13494
subst 13473 12967 13470 13490 13495
subst 13472 6677 13470 13496 13494
+ 127 13
+ 225 5932
= 13499 1
+ 5 4061
= 13501 8
refl 13363
law 13503
subst 13502 4201 12958 13492 13504
all 13338
spec 34 127 1302
spec 13506 1 13507
spec 6366 5 13508
subst 13500 13363 13470 13505 13509
= 13462 4111
refl 6375
law 13512
subst 13511 8 13 6166 13513
subst 13463 13498 13470 13510 13514
subst 13463 13470 6677 13497 13515
subst 13464 4201 112 13469 13516
subst 13463 113 17 13027 13517
mp 13460 13461 13518
intro 13519
mp 10255 1302 13520
intro 13521
gen 13522
mp 116 1302 13523
intro 13524
dne 13525
mp 5428 1302 13526
intro 13527
gen 13528
mp 116 1302 13529
intro 13530
dne 13531
intro 13532
intro 13533
gen 13534
gen 13535
gen 13536
mp 126 13459 13537
intro 13538
= 1825 1
spec 106 0 1302
= 1827 1
subst 13542 5 1 1302 1831
mp 13540 13541 13543
intro 13544
intro 13545
gen 13546
gen 13547
mp 111 13539 13548
intro 13549
= 2343 193
spec 100 51 1302
= 1 6
subst 13553 193 415 2362 12754
subst 2347 415 193 13554 2345
mp 13551 13552 13555
intro 13556
gen 13557
mp 103 13550 13558
intro 13559
spec 95 1 1302
spec 3 1 1302
mp 3 13561 13562
intro 13563
gen 13564
mp 98 13560 13565
intro 13566
= 2348 1
spec 90 0 1302
mp 13568 13569 2352
intro 13570
gen 13571
mp 93 13567 13572
intro 13573
* 69 193
* 5 193
* 17 13576
= 13575 13577
imp 84 13578
all 13579
* 59 0
* 1 0
* 5 13582
= 13581 13583
ind 84
* 69 0
= 13586 1
* 5 0
* 17 0
= 13589 70
= 1 13588
mul0 1
law 13592
refl 13582
law 13594
subst 13591 13582 0 13593 13595
refl 13588
law 13597
subst 13590 0 13582 13596 13598
= 1 13589
mul0 5
law 13601
subst 13600 13588 0 13602 13598
subst 9965 13588 13583 13599 13603
mul0 59
law 13605
subst 13587 0 13583 13604 13606
mp 13584 13585 13607
* 662 6
= 13609 1
+ 82 69
* 662 5
+ 13612 662
= 13613 1
+ 83 69
+ 9220 662
= 13616 1
+ 59 5
* 17 13618
+ 69 17
* 112 13620
= 13621 606
* 17 6
= 1 13623
mulS 5 1
law 13625
refl 13576
law 13627
subst 13624 13576 13618 13626 13628
refl 13619
law 13630
subst 13622 13618 13576 13629 13631
= 1 13621
+ 69 1
* 112 13634
+ 9220 606
= 13635 13636
spec 6811 59 6812
spec 13637 5 13638
subst 13633 13619 13615 13639 13631
subst 13617 13619 13577 13632 13640
= 13613 8327
refl 13611
law 13643
subst 13642 82 83 1302 13644
subst 13614 13615 13577 13641 13645
mulS 69 1
law 13647
subst 13610 13611 13577 13646 13648
intro 13649
gen 13650
mp 13580 13608 13651
gen 13652
gen 13653
mp 87 13574 13654
intro 13655
+ 112 17
* 13657 5
= 13658 1
* 1 18
* 5 13657
= 13661 1
+ 7940 64
+ 2652 6612
= 13664 1
+ 70 64
+ 148 6612
+ 148 1
= 13667 13668
spec 66 1 1302
spec 65 5 13670
refl 13666
law 13672
subst 13669 64 59 13671 13673
+ 1 6612
= 13664 13675
spec 65 17 13670
refl 13663
law 13678
subst 13676 7940 70 13677 13679
subst 13665 13666 77 13674 13680
* 5 113
+ 2652 59
= 13682 13683
spec 73 17 2307
spec 13684 5 13685
subst 13662 13663 77 13681 13686
* 13657 1
* 1 13657
= 13688 13689
spec 66 18 1302
spec 13690 1 13691
subst 13659 13660 77 13687 13692
gen 13693
gen 13694
gen 13695
mp 81 13656 13696
intro 13697
* 17 12778
* 17 193
+ 69 13700
= 13699 13701
imp 72 13702
all 13703
* 5 2348
+ 59 13588
= 13705 13706
ind 72
* 17 1825
= 13709 1
= 69 1
+ 59 0
+ 69 0
= 13713 13634
refl 13712
law 13715
subst 13714 0 13588 13603 13716
= 1 13713
add0 59
law 13719
subst 13718 13712 59 13720 13716
subst 13711 13712 13706 13717 13721
= 13709 70
refl 13705
law 13724
subst 13723 2348 1 2352 13725
subst 13710 59 13706 13722 13726
mp 13707 13708 13727
* 112 12792
= 13729 1
* 17 9
s 18
* 112 13732
= 13733 1
+ 68 17
* 112 18
+ 13736 112
= 13737 1
+ 71 17
+ 662 148
+ 13740 112
= 13741 1
+ 70 17
+ 69 13743
+ 148 112
+ 662 13745
+ 662 1
= 13746 13747
* 112 6
= 1 13749
mulS 17 1
law 13751
refl 13700
law 13753
subst 13750 13700 13743 13752 13754
refl 13744
law 13756
subst 13748 13743 13700 13755 13757
+ 13740 1
+ 662 13668
= 13759 13760
+ 6585 5
+ 13762 1
+ 6585 8
= 13763 13764
all 13765
spec 23 69 1302
spec 13766 70 13767
spec 13761 17 13768
subst 13742 13744 13701 13758 13769
= 13737 4402
refl 13735
law 13772
subst 13771 68 71 1302 13773
subst 13738 13739 13701 13770 13774
mulS 17 8
law 13776
subst 13734 13735 13701 13775 13777
= 13729 606
addS 5 1
law 13780
refl 13699
law 13782
subst 13779 12778 9 13781 13783
subst 13730 13731 13701 13778 13784
intro 13785
gen 13786
mp 13704 13728 13787
gen 13788
gen 13789
mp 75 13698 13790
intro 13791
= 13576 11432
imp 65 13793
all 13794
= 13582 48
ind 65
= 13588 1
* 0 5
= 1 13799
spec 49 1 1302
refl 48
law 13802
subst 13800 48 0 13801 13803
subst 13798 0 48 13804 13593
mp 13796 13797 13805
= 13623 1
= 13620 1
+ 64 5
* 6 17
= 1 13810
spec 62 1 1302
spec 61 5 13812
refl 11432
law 13814
subst 13811 11432 13809 13813 13815
= 13620 42
refl 13618
law 13818
subst 13817 59 64 1302 13819
subst 13808 13809 11432 13816 13820
subst 13807 13618 11432 13821 13626
intro 13822
gen 13823
mp 13795 13806 13824
gen 13825
mp 67 13792 13826
intro 13827
* 6 193
+ 13576 193
= 13829 13830
imp 61 13831
all 13832
+ 13582 0
= 11573 13834
ind 61
= 11577 1
+ 13588 0
= 1 13838
add0 13582
law 13840
refl 13834
law 13842
subst 13839 13834 13582 13841 13843
subst 9965 13582 13834 13844 13596
subst 13837 0 13834 13845 11581
mp 13835 13836 13846
* 168 6
= 13848 1
+ 8754 168
= 13850 1
+ 60 6
+ 69 5
+ 13853 168
= 13854 1
+ 60 5
s 13856
+ 13853 17
s 13858
= 13859 1
+ 13618 1
s 13861
+ 13620 5
s 13863
= 13864 1
+ 13618 193
+ 13620 6
= 13867 12780
refl 13866
law 13869
subst 13868 13618 13576 13629 13870
= 1 13867
addS 13618 1
law 13873
subst 13872 13866 13862 13874 13870
subst 13865 13866 13830 13871 13875
= 13859 193
+ 13853 1
+ 13634 5
= 13878 13879
+ 752 1
+ 13747 5
= 13881 13882
all 13883
spec 29 59 1302
spec 13884 1 13885
spec 13880 5 13886
refl 13857
law 13888
subst 13877 13856 13861 13887 13889
subst 13860 13862 13830 13876 13890
addS 60 5
law 13892
subst 13855 13857 13830 13891 13893
= 13850 12784
subst 13895 58 60 1302 11697
subst 13851 13852 13830 13894 13896
mulS 6 1
law 13898
subst 13849 11695 13830 13897 13899
intro 13900
gen 13901
mp 13833 13847 13902
gen 13903
mp 63 13828 13904
intro 13905
* 51 193
= 13907 193
imp 56 13908
all 13909
* 51 0
= 13911 0
ind 56
mul0 51
law 13914
mp 13912 13913 13915
* 51 6
= 13917 1
+ 55 51
+ 343 51
= 13920 1
+ 55 0
s 13922
+ 343 0
s 13924
= 13925 1
s 55
= 344 193
refl 13927
law 13929
subst 13928 55 1 1302 13930
= 13925 193
add0 55
law 13933
refl 13923
law 13935
subst 13932 13922 55 13934 13936
subst 13926 13927 193 13931 13937
addS 55 0
law 13939
subst 13921 13923 193 13938 13940
mulS 51 1
law 13942
subst 13918 13919 193 13941 13943
intro 13944
gen 13945
mp 13910 13916 13946
mp 57 13906 13947
intro 13948
= 1730 1
+ 13582 1
+ 13588 5
= 13952 1
= 13952 13
refl 13951
law 13955
subst 13954 13582 0 13593 13956
subst 13953 2 1 13562 13957
mulS 1 0
law 13959
subst 13950 13951 1 13958 13960
gen 13961
mp 54 13949 13962
intro 13963
* 0 193
= 13965 0
imp 49 13966
all 13967
= 1126 0
ind 49
mp 13969 13970 2472
* 0 6
= 13972 1
+ 48 0
+ 13799 0
= 13975 1
add0 48
law 13977
subst 13976 48 0 1302 13978
mulS 0 1
law 13980
subst 13973 13974 0 13979 13981
intro 13982
gen 13983
mp 13968 13971 13984
mp 50 13964 13985
intro 13986
= 113 25
imp 13988 10835
= 128 8
= 127 5
imp 13990 13991
all 13992
spec 40 17 1302
spec 13993 5 13994
spec 13989 1 13995
= 135 1
= 12840 1
spec 14 5 2344
subst 13998 13 8 13999 1302
subst 13997 42 8 14000 12876
mp 36 13996 14001
intro 14002
gen 14003
gen 14004
gen 14005
mp 47 13987 14006
intro 14007
+ 17 193
= 14009 12778
imp 14010 37
imp 38 14011
all 14012
= 1825 2348
imp 14014 104
ind 38
subst 13542 2348 1 2352 1302
subst 1867 1825 1 14017 12797
intro 14018
mp 14015 14016 14019
= 12835 9
inj 25 8
law 14022
+ 112 6
= 14024 1
subst 14025 12778 9 13781 1302
= 1 14024
addS 17 1
law 14028
refl 14009
law 14030
subst 14027 14009 12835 14029 14031
subst 12838 14009 9 14026 14032
mp 14021 14023 14033
mp 36 1302 14034
intro 14035
intro 14036
gen 14037
mp 14013 14020 14038
gen 14039
gen 14040
mp 41 14008 14041
intro 14042
+ 112 18
= 14044 1
+ 13657 5
= 14046 1
+ 5932 1
+ 17 112
+ 14049 1
= 14050 6655
spec 5879 17 5880
spec 14051 1 14052
= 14046 13
spec 4403 5 4404
refl 19
law 14056
subst 14054 18 5932 14055 14057
subst 14047 14048 31 14053 14058
= 1 14046
+ 13657 1
= 14061 6654
spec 6679 5 6680
spec 14062 1 14063
subst 14060 19 20 14064 14057
subst 14045 19 31 14059 14065
gen 14066
gen 14067
gen 14068
mp 35 14043 14069
intro 14070
+ 17 13
+ 135 17
= 1 14073
spec 6679 1 6680
spec 5878 5 14075
refl 26
law 14077
subst 14074 26 14072 14076 14078
= 14044 113
refl 20
law 14081
subst 14080 8 13 6166 14082
subst 14045 14072 26 14079 14083
subst 14047 20 26 14084 14064
gen 14085
gen 14086
gen 14087
mp 30 14071 14088
intro 14089
+ 18 193
+ 17 12778
= 14091 14092
imp 21 14093
all 14094
+ 8 0
+ 5 2348
= 14096 14097
ind 21
+ 18 0
= 14100 1
= 18 25
= 1 1825
refl 2348
law 14104
subst 14103 2348 1 2352 14105
refl 8
law 14107
subst 14102 1 2348 14106 14108
add0 8
law 14110
subst 14101 8 14097 14109 14111
mp 14098 14099 14112
+ 13657 6
= 14114 1
s 19
s 14046
= 14117 1
s 20
s 14044
= 14120 1
+ 17 9
+ 112 13732
= 14123 113
= 1 12792
subst 14125 12778 9 13781 12808
refl 14122
law 14127
subst 14124 9 12778 14126 14128
= 1 14123
addS 17 8
law 14131
subst 14130 14122 14119 14132 14128
subst 14121 14122 14092 14129 14133
= 14117 193
refl 14116
law 14136
subst 14135 19 20 1302 14137
subst 14118 14119 14092 14134 14138
addS 18 1
law 14140
subst 14115 14116 14092 14139 14141
intro 14142
gen 14143
mp 14095 14113 14144
gen 14145
gen 14146
mp 24 14090 14147
intro 14148
= 12778 8517
imp 14 14150
all 14151
= 2348 2
ind 14
+ 0 5
= 1 14155
refl 2
law 14157
subst 14156 2 1 13562 14158
subst 13540 1 2 14159 2352
mp 14153 14154 14160
= 13732 1
s 13
= 1 8520
spec 11 1 1302
spec 10 5 14165
subst 14164 8517 14163 14166 8545
= 13732 193
refl 9
law 14169
subst 14168 8 13 1302 14170
subst 14162 14163 8517 14167 14171
subst 12793 9 8517 14172 13781
intro 14173
gen 14174
mp 14152 14161 14175
gen 14176
mp 16 14149 14177
intro 14178
+ 6 193
s 12778
= 14180 14181
imp 10 14182
all 14183
+ 193 0
= 14185 2349
ind 10
+ 6 0
= 14188 1
subst 12729 1 2348 14106 12754
add0 193
law 14191
subst 14189 193 2349 14190 14192
mp 14186 14187 14193
+ 168 6
= 14195 1
s 7
s 8523
= 14198 1
s 9
s 13732
= 14201 193
refl 14200
law 14203
subst 14202 9 12778 14126 14204
= 14198 193
refl 14197
law 14207
subst 14206 7 9 1302 14208
subst 14199 14200 14181 14205 14209
addS 6 1
law 14211
subst 14196 14197 14181 14210 14212
intro 14213
gen 14214
mp 14184 14194 14215
gen 14216
mp 12 14179 14217
intro 14218
+ 0 193
= 14220 193
imp 3 14221
all 14222
= 2467 0
ind 3
mp 14224 14225 2469
+ 0 6
= 14227 1
s 2
s 14155
= 14230 193
refl 14229
law 14232
subst 14231 2 1 1302 14233
addS 0 1
law 14235
subst 14228 14229 193 14234 14236
intro 14237
gen 14238
mp 14223 14226 14239
mp 4 14219 14240"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 11 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n1 = n2))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n1 = n2)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n1 = n2))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n0)))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n2 + n3) = n0)))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (n1 + (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (n1 + (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n1 = n2))))))) :=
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
