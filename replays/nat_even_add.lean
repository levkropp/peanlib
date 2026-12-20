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
v n1
+ 0 1
v n0
+ 3 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 0 4
imp 10 6
all 11
imp 12 6
= 1 4
imp 14 6
all 15
imp 16 6
imp 13 17
imp 17 13
imp 19 6
imp 18 20
imp 21 6
imp 9 22
imp 22 9
imp 24 6
imp 23 25
imp 26 6
all 27
all 28"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 1 1
= 5 215
imp 216 83
all 217
imp 218 83
s 51
* 220 1
= 221 5
imp 222 83
all 223
imp 224 83
imp 219 225
imp 225 219
imp 227 83
imp 226 228
imp 229 83
all 230
= 8 0
imp 232 83
all 233
imp 234 83
imp 235 190
all 236
* 111 1
= 238 17
imp 239 83
all 240
imp 241 83
= 238 18
imp 243 83
all 244
imp 245 83
= 238 5
imp 247 83
all 248
imp 249 83
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 147
+ 0 238
= 261 262
imp 263 83
all 264
imp 265 83
imp 266 83
all 267
imp 268 83
= 70 5
imp 270 83
all 271
imp 272 83
imp 269 273
all 274
all 275
v n5
* 277 5
+ 126 278
* 277 1
+ 111 280
= 279 281
imp 282 83
all 283
imp 284 83
imp 285 83
all 286
imp 287 83
+ 111 278
+ 17 280
= 289 290
imp 291 83
all 292
imp 293 83
imp 294 83
all 295
imp 296 83
= 279 290
imp 298 83
all 299
imp 300 83
imp 301 83
all 302
imp 303 83
imp 297 304
imp 288 305
all 306
all 307
all 308
all 309
* 126 5
+ 111 311
* 126 1
+ 17 313
= 312 314
imp 315 83
all 316
imp 317 83
imp 318 83
all 319
imp 320 83
+ 17 311
+ 111 313
= 322 323
imp 324 83
all 325
imp 326 83
imp 327 83
all 328
imp 329 83
imp 321 330
all 331
all 332
all 333
imp 273 269
all 335
all 336
+ 51 1
= 338 5
imp 339 83
all 340
imp 341 83
imp 342 196
all 343
= 338 6
imp 345 83
all 346
imp 347 83
all 348
s 111
= 7 350
imp 351 83
all 352
imp 353 83
* 350 1
+ 355 5
= 356 17
imp 357 83
all 358
imp 359 83
imp 360 83
imp 354 361
imp 362 83
imp 363 83
all 364
imp 365 83
all 366
all 367
= 7 111
imp 369 83
all 370
imp 371 83
+ 69 1
= 373 111
imp 374 83
imp 372 375
imp 376 83
imp 377 83
all 378
imp 379 83
imp 380 83
all 381
imp 382 83
imp 342 383
all 384
all 385
= 17 0
= 1 111
imp 387 388
= 338 111
imp 390 83
all 391
imp 392 83
+ 238 5
= 394 126
imp 395 83
all 396
imp 397 83
imp 398 83
imp 372 399
imp 400 83
imp 393 401
imp 402 83
imp 389 403
imp 404 83
imp 377 405
all 406
all 407
all 408
all 409
= 5 0
= 1 17
imp 411 412
= 338 17
imp 414 83
all 415
imp 416 83
= 7 17
imp 418 83
all 419
imp 420 83
+ 70 5
= 422 111
imp 423 83
all 424
imp 425 83
imp 426 83
imp 421 427
imp 428 83
imp 417 429
imp 430 83
imp 413 431
imp 432 83
imp 433 83
all 434
imp 435 83
all 436
all 437
imp 172 107
all 439
all 440
= 220 0
= 1 5
imp 442 443
= 338 220
imp 445 83
all 446
imp 447 83
= 7 220
imp 449 83
all 450
imp 451 83
+ 221 5
= 453 17
imp 454 83
all 455
imp 456 83
imp 457 83
imp 452 458
imp 459 83
imp 448 460
imp 461 83
imp 444 462
imp 463 83
= 1 51
imp 191 465
imp 464 466
all 467
all 468
imp 387 411
= 7 126
imp 471 83
all 472
imp 473 83
* 111 17
+ 475 1
= 476 126
imp 477 83
imp 474 478
imp 479 83
imp 480 83
all 481
imp 482 83
imp 393 483
imp 484 83
imp 470 485
imp 486 83
imp 377 487
all 488
all 489
all 490
all 491
imp 411 190
imp 417 380
imp 494 83
imp 493 495
imp 496 83
imp 497 83
all 498
imp 499 83
all 500
all 501
imp 199 421
all 503
all 504
s 126
+ 506 1
s 277
= 507 508
imp 509 83
all 510
imp 511 83
* 506 5
+ 513 111
= 514 277
* 506 1
+ 516 17
= 517 277
imp 518 203
imp 515 519
imp 512 520
all 521
all 522
all 523
all 524
all 525
all 526
+ 350 1
= 528 277
imp 529 83
all 530
imp 531 83
* 126 111
+ 533 17
= 534 277
imp 535 83
imp 532 536
imp 537 83
= 7 277
imp 539 83
all 540
imp 541 83
+ 311 1
= 543 277
imp 544 83
imp 542 545
imp 546 83
= 111 5
= 17 1
imp 549 83
imp 548 550
imp 551 83
imp 547 552
imp 538 553
all 554
all 555
all 556
all 557
all 558
all 559
imp 405 377
imp 487 561
imp 393 562
all 563
all 564
all 565
all 566
imp 405 374
imp 487 568
all 569
all 570
all 571
all 572
+ 126 238
= 261 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
imp 433 581
all 582
all 583
all 584
= 25 69
imp 586 83
all 587
imp 588 83
imp 342 589
all 590
all 591
imp 191 107
imp 273 593
all 594
all 595
+ 17 126
+ 597 278
+ 17 111
+ 599 280
= 598 600
imp 601 83
all 602
imp 603 83
imp 604 83
all 605
imp 606 83
imp 607 288
all 608
all 609
all 610
all 611
imp 288 607
all 613
all 614
all 615
all 616
+ 111 17
+ 618 313
= 312 619
imp 620 83
all 621
imp 622 83
imp 623 83
all 624
imp 625 83
imp 626 250
imp 250 626
imp 628 83
imp 627 629
imp 630 83
all 631
all 632
all 633
+ 599 1
= 635 5
imp 636 83
all 637
imp 638 83
imp 185 639
imp 321 640
all 641
all 642
all 643
+ 5 111
= 168 645
imp 646 83
all 647
imp 648 83
imp 649 107
imp 321 650
all 651
all 652
all 653
= 168 111
imp 655 83
all 656
imp 657 83
imp 372 103
imp 658 659
imp 321 660
all 661
all 662
all 663
+ 17 238
= 261 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 338 277
imp 695 83
all 696
imp 697 83
= 168 277
imp 699 83
all 700
imp 701 83
+ 280 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 412
+ 280 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 542 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 277 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 387 693
+ 238 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 658 758
imp 759 83
imp 393 760
imp 761 83
imp 752 762
imp 763 83
imp 405 103
imp 764 765
all 766
all 767
all 768
all 769
= 422 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 421 775
imp 776 83
imp 417 777
imp 778 83
imp 493 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 433 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 411 388
= 422 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 421 812
imp 813 83
imp 417 814
imp 815 83
imp 807 816
imp 817 83
imp 818 412
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 464 190
all 826
imp 219 827
imp 827 219
imp 829 83
imp 828 830
imp 831 83
all 832
imp 219 83
imp 464 465
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 220 5
+ 111 843
+ 17 221
= 844 845
imp 846 83
all 847
imp 848 83
imp 849 83
all 850
imp 851 83
= 17 215
imp 853 83
all 854
imp 855 83
imp 856 219
imp 219 856
imp 858 83
imp 857 859
imp 860 83
imp 852 861
imp 861 852
imp 863 83
imp 862 864
imp 865 83
all 866
all 867
+ 132 278
+ 618 280
= 869 870
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 877 288
all 878
all 879
all 880
all 881
imp 288 877
all 883
all 884
all 885
all 886
= 18 215
imp 888 83
all 889
imp 890 83
imp 861 891
imp 891 861
hyp
+ 126 843
= 895 845
imp 896 83
all 897
imp 898 83
imp 899 83
all 900
imp 901 83
= 111 215
imp 903 83
all 904
imp 905 83
imp 906 219
imp 219 906
imp 908 83
imp 907 909
imp 910 83
imp 902 911
imp 911 902
imp 913 83
imp 912 914
imp 915 83
spec 867 5 894
spec 916 1 917
mp 862 894 894
intro 919
intro 920
mp 865 918 921
intro 922
dne 923
+ 618 843
+ 17 17
+ 926 221
= 925 927
imp 928 83
all 929
imp 930 83
imp 931 83
all 932
imp 933 83
+ 132 843
+ 618 221
= 935 936
imp 937 83
all 938
imp 939 83
imp 940 83
all 941
imp 942 83
+ 111 221
= 895 944
imp 945 83
all 946
imp 947 83
imp 948 83
all 949
imp 950 83
imp 943 951
+ 277 17
+ 953 843
= 954 936
imp 955 83
all 956
imp 957 83
imp 958 83
all 959
imp 960 83
+ 277 843
= 962 944
imp 963 83
all 964
imp 965 83
imp 966 83
all 967
imp 968 83
imp 961 969
all 970
all 952
all 972
spec 881 220 894
spec 973 5 974
spec 971 1 975
spec 952 1 976
+ 0 843
= 978 927
imp 979 83
all 980
imp 981 83
imp 982 83
all 983
imp 984 83
+ 0 221
= 925 986
imp 987 83
all 988
imp 989 83
imp 990 83
all 991
imp 992 83
+ 126 111
+ 994 843
= 995 986
imp 996 83
all 997
imp 998 83
imp 999 83
all 1000
imp 1001 83
= 978 845
imp 1003 83
all 1004
imp 1005 83
imp 1006 83
all 1007
imp 1008 83
= 995 845
imp 1010 83
all 1011
imp 1012 83
imp 1013 83
all 1014
imp 1015 83
imp 1009 1016
imp 1002 1017
+ 277 126
+ 1019 843
= 1020 944
imp 1021 83
all 1022
imp 1023 83
imp 1024 83
all 1025
imp 1026 83
= 1020 845
imp 1028 83
all 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 852 1034
imp 1027 1035
all 1036
imp 852 902
imp 951 1038
all 1039
all 1040
spec 309 220 894
spec 1041 8 1042
spec 1037 0 1043
spec 1018 215 1044
= 221 18
imp 1046 83
all 1047
imp 1048 83
+ 17 843
= 1050 986
imp 1051 83
all 1052
imp 1053 83
imp 1054 83
all 1055
imp 1056 83
imp 225 1057
spec 336 220 894
spec 1058 8 1059
imp 891 1049
imp 1049 891
imp 1062 83
imp 1061 1063
spec 230 8 894
mp 1061 894 894
intro 1066
intro 1067
mp 1064 1065 1068
intro 1069
dne 1070
mp 891 1071 894
mp 1049 1060 1072
mp 993 1045 1073
+ 926 843
= 1075 986
imp 1076 83
all 1077
imp 1078 83
imp 1079 83
all 1080
imp 1081 83
+ 111 111
+ 1083 843
= 1084 845
imp 1085 83
all 1086
imp 1087 83
imp 1088 83
all 1089
imp 1090 83
+ 1083 221
= 1050 1092
imp 1093 83
all 1094
imp 1095 83
imp 1096 83
all 1097
imp 1098 83
imp 1091 1099
= 1050 944
imp 1101 83
all 1102
imp 1103 83
imp 1104 83
all 1105
imp 1106 83
imp 852 1107
all 1108
spec 333 220 894
spec 1109 215 1110
spec 1100 0 1111
+ 5 5
= 221 1113
imp 1114 83
all 1115
imp 1116 83
spec 1058 215 1059
= 1113 215
imp 1119 83
all 1120
imp 1121 83
imp 1122 1117
imp 1117 1122
imp 1124 83
imp 1123 1125
spec 230 215 894
mp 1123 894 894
intro 1128
intro 1129
mp 1126 1127 1130
intro 1131
dne 1132
= 215 215
spec 1120 1 894
refl 215
law 1136
mp 1134 1135 1137
intro 1138
mp 1122 1133 1139
mp 1117 1118 1140
mp 1082 1112 1141
mp 985 1074 1142
mp 934 977 1143
mp 852 924 1144
intro 1145
mp 893 894 1146
mp 1062 894 894
intro 1148
intro 1149
mp 1064 1065 1150
intro 1151
dne 1152
imp 1057 225
spec 275 220 894
spec 1154 8 1155
= 995 1092
imp 1157 83
all 1158
imp 1159 83
imp 1160 83
all 1161
imp 1162 83
imp 1091 1016
imp 1163 1164
spec 1037 215 1043
spec 1165 0 1166
imp 951 943
imp 969 961
all 1169
all 1168
all 1171
spec 886 220 894
spec 1172 5 1173
spec 1170 1 1174
spec 1168 1 1175
mp 863 894 894
intro 1177
intro 1178
mp 865 918 1179
intro 1180
dne 1181
mp 861 1182 894
mp 852 1176 1183
mp 934 1167 1184
mp 1082 1185 1141
mp 993 1156 1186
mp 1049 1153 1187
intro 1188
mp 892 1147 1189
intro 1190
gen 1191
gen 1192
intro 1193
+ 277 111
+ 1195 729
+ 994 731
= 1196 1197
imp 1198 83
all 1199
imp 1200 83
imp 1201 83
all 1202
imp 1203 83
+ 728 126
v n7
* 1206 5
+ 1205 1207
* 1206 1
+ 1019 1209
= 1208 1210
imp 1211 83
all 1212
imp 1213 83
imp 1214 83
all 1215
imp 1216 83
* 728 17
+ 1195 1218
= 1219 1197
imp 1220 83
all 1221
imp 1222 83
spec 1215 5 894
spec 1221 1 894
= 1219 1
+ 279 17
+ 277 1218
+ 1228 111
= 1229 1
+ 281 17
+ 126 729
+ 1232 111
= 1233 1
* 1 277
+ 1235 599
+ 994 729
= 1 1237
= 1237 1
+ 599 1235
+ 111 126
* 5 728
+ 1241 1242
= 1243 1
+ 1235 111
+ 17 1245
+ 1242 1
+ 111 1247
+ 1242 112
= 1248 1249
+ 126 8
+ 5 127
= 1251 1252
all 1253
spec 34 17 894
spec 1254 1235 1255
spec 1250 111 1256
+ 111 1235
+ 17 1258
+ 126 1242
+ 111 1260
= 1261 112
+ 1 126
= 127 1263
spec 15 111 894
spec 1264 1235 1265
refl 1259
law 1267
subst 1262 1258 1245 1266 1268
+ 1241 1
+ 111 127
= 1270 1271
+ 126 5
+ 1273 1
= 1274 1251
all 1275
spec 23 17 894
spec 1276 111 1277
spec 1272 1235 1278
subst 1244 1259 1246 1269 1279
subst 1244 1246 1236 1257 1280
+ 1241 729
= 1282 1270
* 1 728
= 731 1284
spec 66 277 894
spec 1285 1 1286
refl 600
law 1288
subst 1283 280 1235 1287 1289
+ 1 729
= 1237 1291
spec 1264 17 1265
refl 870
law 1294
subst 1292 618 599 1293 1295
subst 1239 600 1240 1290 1296
subst 1239 1240 1236 1281 1297
subst 1238 870 1236 1298 1295
+ 1245 17
+ 1242 126
+ 1301 111
= 1302 1
+ 1235 618
+ 1242 994
= 1305 1247
refl 1304
law 1307
subst 1306 618 599 1293 1308
+ 1301 1
+ 1242 127
= 1310 1311
* 17 1206
+ 1313 5
+ 1314 1
+ 1313 8
= 1315 1316
all 1317
spec 23 1235 894
spec 1318 111 1319
spec 1312 17 1320
subst 1303 1304 1236 1309 1321
+ 1 111
= 1233 1323
= 1232 1
= 1232 127
refl 281
law 1327
subst 1326 280 1235 1287 1328
subst 1325 1258 1245 1266 1329
refl 1231
law 1331
subst 1324 281 1245 1330 1332
subst 1234 1300 1236 1322 1333
subst 1234 1236 870 1299 1334
= 1229 1323
refl 1227
law 1337
subst 1336 279 281 894 1338
subst 1230 1231 870 1335 1339
* 5 277
+ 1341 597
= 1 1229
+ 1341 126
+ 1344 17
* 17 728
+ 1346 277
+ 1347 111
= 1348 1
+ 1341 132
+ 1346 1195
+ 1346 1
= 1351 1352
+ 277 1
+ 1 277
= 1354 1355
spec 15 126 894
spec 1356 17 1357
refl 1350
law 1359
subst 1353 132 597 1358 1360
+ 1347 1
+ 1346 1354
= 1362 1363
* 111 1206
+ 1365 5
+ 1366 1
+ 1365 8
= 1367 1368
all 1369
spec 23 1341 894
spec 1370 126 1371
spec 1364 17 1372
subst 1349 1350 1342 1361 1373
= 1228 1
+ 126 1341
spec 1356 1341 1357
= 1228 1354
spec 1285 5 1286
refl 279
law 1380
subst 1378 278 1341 1379 1381
subst 1375 1376 1344 1377 1382
subst 1336 279 1344 1383 1338
subst 1230 1345 1342 1374 1384
subst 1343 1227 1342 1385 1338
+ 597 1341
+ 111 277
+ 1388 1346
= 1389 1
+ 17 1344
+ 111 1352
+ 1346 112
= 1392 1393
spec 1254 1341 1255
spec 1394 126 1395
+ 17 1376
+ 277 1346
+ 111 1398
= 1399 112
refl 1397
law 1401
subst 1400 1376 1344 1377 1402
+ 1388 1
+ 111 1354
= 1404 1405
spec 1276 126 1277
spec 1406 1341 1407
subst 1390 1397 1391 1403 1408
subst 1390 1391 1342 1396 1409
+ 1388 1218
= 1411 1404
refl 598
law 1413
subst 1412 278 1341 1379 1414
+ 1 1218
= 1219 1416
refl 869
law 1418
subst 1417 132 597 1358 1419
subst 1226 598 1387 1415 1420
subst 1226 1387 1342 1410 1421
subst 1226 1342 1227 1386 1422
subst 1226 1227 870 1340 1423
mp 871 1225 1424
intro 1425
mp 1223 1224 1426
intro 1427
mp 1217 894 1428
intro 1429
gen 1430
mp 284 894 1431
intro 1432
dne 1433
mp 1204 894 1434
intro 1435
gen 1436
mp 287 894 1437
intro 1438
dne 1439
intro 1440
gen 1441
gen 1442
gen 1443
gen 1444
mp 887 1194 1445
intro 1446
+ 728 1207
+ 277 1209
= 1448 1449
imp 1450 83
all 1451
imp 1452 83
imp 1453 83
all 1454
imp 1455 83
= 1228 732
imp 1457 83
all 1458
imp 1459 83
spec 1454 5 894
spec 1458 1 894
+ 17 279
+ 17 281
= 1463 1464
+ 1 1228
+ 1 1232
= 1466 1467
= 1228 1232
imp 1468 1469
* 1206 111
+ 728 1471
+ 1 1472
= 1473 13
= 1472 5
imp 1474 1475
all 1476
spec 46 279 894
spec 1477 281 1478
spec 1470 17 1479
+ 111 1228
= 1481 1
+ 111 1232
= 1 1483
= 1483 1
= 1483 112
refl 1464
law 1487
subst 1486 281 1245 1330 1488
subst 1485 1246 1236 1257 1489
subst 1484 1464 1236 1490 1488
subst 1239 1236 1464 1491 1298
subst 1226 870 1464 1492 894
= 1 1219
subst 1494 869 1342 1422 1419
= 1481 112
refl 1463
law 1497
subst 1496 279 1344 1383 1498
subst 1482 1391 1342 1396 1499
subst 1482 1342 869 1495 1500
subst 1482 869 1464 1493 1501
mp 1465 1480 1502
mp 282 1462 1503
intro 1504
mp 1460 1461 1505
intro 1506
mp 1456 894 1507
intro 1508
gen 1509
mp 873 894 1510
intro 1511
dne 1512
mp 739 894 1513
intro 1514
gen 1515
mp 876 894 1516
intro 1517
dne 1518
intro 1519
gen 1520
gen 1521
gen 1522
gen 1523
mp 882 1447 1524
intro 1525
spec 230 1 894
mp 227 894 894
intro 1528
intro 1529
mp 229 1527 1530
intro 1531
dne 1532
spec 1154 1 1155
= 844 986
imp 1535 83
all 1536
imp 1537 83
imp 1538 83
all 1539
imp 1540 83
+ 126 221
= 844 1542
imp 1543 83
all 1544
imp 1545 83
imp 1546 83
all 1547
imp 1548 83
imp 902 852
imp 1549 1550
spec 1041 1 1042
spec 1040 5 1552
spec 1551 0 1553
= 1050 1542
imp 1555 83
all 1556
imp 1557 83
imp 1558 83
all 1559
imp 1560 83
imp 902 1561
spec 1109 5 1110
spec 1562 1 1563
mp 852 1564 894
mp 1107 1554 1565
= 221 17
imp 1567 83
all 1568
imp 1569 83
spec 1058 5 1059
imp 856 1570
imp 1570 856
imp 1573 83
imp 1572 1574
spec 230 5 894
mp 1572 894 894
intro 1577
intro 1578
mp 1575 1576 1579
intro 1580
dne 1581
mp 856 1582 894
mp 1570 1571 1583
mp 1541 1566 1584
mp 1057 1534 1585
mp 225 1533 1586
intro 1587
mp 857 894 1588
mp 1573 894 894
intro 1590
intro 1591
mp 1575 1576 1592
intro 1593
dne 1594
spec 1154 5 1155
= 962 845
imp 1597 83
all 1598
imp 1599 83
imp 1600 83
all 1601
imp 1602 83
imp 852 1603
imp 969 1604
all 1605
spec 1041 5 1042
spec 1606 1 1607
spec 1039 0 1608
spec 1109 1 1110
spec 1108 5 1610
mp 1107 1611 1565
mp 852 1609 1612
spec 1058 1 1059
mp 226 894 894
intro 1615
intro 1616
mp 229 1527 1617
intro 1618
dne 1619
mp 219 1620 894
mp 225 1614 1621
mp 1057 1613 1622
mp 1541 1596 1623
mp 1570 1595 1624
intro 1625
mp 858 1589 1626
intro 1627
intro 1628
mp 862 894 1629
imp 856 83
+ 51 843
= 1632 845
imp 1633 83
all 1634
imp 1635 83
imp 1636 83
all 1637
imp 1638 83
+ 51 221
= 844 1640
imp 1641 83
all 1642
imp 1643 83
imp 1644 83
all 1645
imp 1646 83
= 895 1640
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
imp 1639 902
imp 1654 1655
spec 1606 51 1607
spec 1656 1 1657
imp 442 412
= 453 111
imp 1660 83
all 1661
imp 1662 83
imp 1663 83
imp 452 1664
imp 1665 83
imp 448 1666
imp 1667 83
imp 1659 1668
imp 1669 83
imp 1670 83
all 1671
imp 818 83
all 1673
imp 1674 83
spec 437 5 894
spec 1675 220 1676
imp 442 388
= 453 126
imp 1679 83
all 1680
imp 1681 83
imp 1682 83
imp 452 1683
imp 1684 83
imp 448 1685
imp 1686 83
imp 1678 1687
imp 1688 83
imp 1689 465
imp 906 83
all 1690
imp 1691 1692
imp 1692 1691
imp 1694 83
imp 1693 1695
spec 841 17 894
mp 1693 894 894
intro 1698
intro 1699
mp 1696 1697 1700
intro 1701
dne 1702
mp 1691 1703 894
spec 1690 1 1704
mp 1670 1705 894
spec 1108 17 1610
+ 277 221
= 1050 1708
imp 1709 83
all 1710
imp 1711 83
imp 1712 83
all 1713
imp 1714 83
imp 1689 1715
= 1 126
imp 411 1717
= 422 277
imp 1719 83
all 1720
imp 1721 83
imp 1722 83
imp 421 1723
imp 1724 83
imp 417 1725
imp 1726 83
imp 1718 1727
imp 1728 83
+ 728 238
= 261 1730
imp 1731 83
all 1732
imp 1733 83
imp 1734 83
all 1735
imp 1736 83
imp 1729 1737
all 1738
spec 584 17 894
spec 1739 220 1740
spec 1716 1 1741
mp 1670 1742 894
mp 1561 1707 1743
subst 1603 1 51 1706 1744
mp 1654 894 1745
intro 1746
gen 1747
mp 1672 1677 1748
intro 1749
dne 1750
mp 1647 1658 1751
= 1050 1640
imp 1753 83
all 1754
imp 1755 83
imp 1756 83
all 1757
imp 1758 83
spec 1108 51 1610
imp 464 83
all 1761
spec 437 1 894
spec 436 220 1763
imp 1670 465
all 1765
imp 1631 1766
imp 1766 1631
imp 1768 83
imp 1767 1769
spec 841 5 894
mp 1767 894 894
intro 1772
intro 1773
mp 1770 1771 1774
intro 1775
dne 1776
imp 906 856
imp 856 906
imp 1779 83
imp 1778 1780
mp 1779 894 894
intro 1782
intro 1783
mp 1781 894 1784
intro 1785
dne 1786
mp 856 1787 894
mp 906 894 1788
intro 1789
mp 1631 1777 1790
spec 1765 1 1791
mp 464 1792 894
imp 1670 1561
+ 277 238
= 261 1795
imp 1796 83
all 1797
imp 1798 83
imp 1799 83
all 1800
imp 1801 83
imp 818 1802
all 1803
spec 584 5 894
spec 1804 220 1805
spec 1794 1 1806
mp 464 1807 894
mp 1107 1611 1808
subst 902 1 51 1793 1809
mp 1647 894 1810
intro 1811
gen 1812
mp 1762 1764 1813
intro 1814
dne 1815
mp 1759 1760 1816
mp 1639 1752 1817
mp 852 894 1818
intro 1819
= 895 986
imp 1821 83
all 1822
imp 1823 83
imp 1824 83
all 1825
imp 1826 83
imp 1009 902
imp 1827 1828
spec 1606 0 1607
spec 1829 1 1830
mp 1541 1831 1584
spec 1108 0 1610
mp 857 894 894
intro 1834
intro 1835
mp 860 894 1836
intro 1837
dne 1838
mp 856 1839 894
mp 219 1620 1840
mp 225 1614 1841
mp 1057 1833 1842
mp 1009 1832 1843
mp 852 894 1844
intro 1845
mp 1631 1820 1846
intro 1847
dne 1848
intro 1849
mp 863 1630 1850
intro 1851
gen 1852
gen 1853
mp 868 1526 1854
intro 1855
imp 1670 466
spec 468 5 894
spec 1857 1 1858
mp 464 1859 894
imp 190 1570
imp 1570 190
imp 1862 83
imp 1861 1863
= 221 111
imp 1865 83
all 1866
imp 1867 83
imp 190 1868
imp 1868 190
imp 1870 83
imp 1869 1871
imp 1872 83
imp 1670 1873
= 70 126
imp 1875 83
all 1876
imp 1877 83
imp 190 1878
imp 1878 190
imp 1880 83
imp 1879 1881
imp 1882 83
imp 818 1883
all 1884
spec 796 5 894
spec 1885 220 1886
spec 1874 1 1887
mp 464 1888 894
mp 1861 894 894
intro 1890
intro 1891
mp 1864 1889 1892
intro 1893
dne 1894
mp 190 1895 894
mp 1570 1595 1896
mp 856 894 1897
intro 1898
mp 191 1860 1899
intro 1900
gen 1901
intro 1902
mp 837 894 1903
= 0 51
= 338 51
imp 1906 83
all 1907
imp 1908 83
= 0 1
imp 1910 83
imp 342 1911
spec 188 0 894
spec 1912 51 1913
spec 348 0 894
mp 1909 1914 1915
spec 1765 1 894
mp 464 1917 894
imp 1670 190
all 1919
imp 856 1920
imp 1920 856
imp 1922 83
imp 1921 1923
spec 832 5 894
mp 1921 894 894
intro 1926
intro 1927
mp 1924 1925 1928
intro 1929
dne 1930
mp 856 1931 894
spec 1919 1 1932
mp 464 1933 894
refl 1
law 1935
subst 443 1 0 1934 1936
subst 1910 1 51 1918 1937
mp 1905 1916 1938
mp 83 894 1939
intro 1940
gen 1941
mp 1762 1764 1942
intro 1943
dne 1944
intro 1945
intro 1946
mp 838 1904 1947
intro 1948
gen 1949
mp 842 1856 1950
intro 1951
+ 111 69
+ 0 70
= 1953 1954
imp 1955 83
all 1956
imp 1957 83
imp 1958 83
all 1959
imp 1960 83
imp 433 190
all 1962
imp 342 1963
imp 1961 1964
spec 824 1 894
spec 823 0 1966
spec 1965 220 1967
mp 1057 1968 1622
+ 51 51
= 1970 220
spec 446 51 894
= 1 220
= 1 1970
= 1970 1
+ 51 0
s 1976
= 1977 192
add0 51
law 1979
refl 1977
law 1981
subst 1978 1976 51 1980 1982
addS 51 0
law 1984
subst 1975 1977 220 1983 1985
refl 1970
law 1987
subst 1974 1970 220 1986 1988
refl 220
law 1990
subst 1973 220 1970 1989 1991
mp 1971 1972 1992
intro 1993
mp 448 1969 1994
intro 1995
mp 828 894 1996
spec 1919 1 894
mp 464 1998 894
subst 902 1 0 1999 1809
mp 1541 894 2000
intro 2001
gen 2002
mp 1762 1764 2003
intro 2004
dne 2005
mp 1057 1534 2006
mp 225 1533 2007
intro 2008
mp 829 1997 2009
intro 2010
gen 2011
mp 833 1952 2012
intro 2013
= 528 17
imp 2015 83
all 2016
imp 2017 83
= 168 126
imp 2019 83
all 2020
imp 2021 83
imp 474 103
imp 2022 2023
imp 297 2024
all 2025
spec 663 5 894
spec 2026 1 2027
spec 661 17 2028
+ 277 147
= 2030 574
imp 2031 83
all 2032
imp 2033 83
imp 2034 83
all 2035
imp 2036 83
+ 728 313
= 312 2038
imp 2039 83
all 2040
imp 2041 83
imp 2042 83
all 2043
imp 2044 83
+ 728 311
= 2046 314
imp 2047 83
all 2048
imp 2049 83
imp 2050 83
all 2051
imp 2052 83
imp 2053 321
imp 2045 2054
+ 111 731
= 1232 2056
imp 2057 83
all 2058
imp 2059 83
imp 2060 83
all 2061
imp 2062 83
+ 111 729
+ 17 731
= 2064 2065
imp 2066 83
all 2067
imp 2068 83
imp 2069 83
all 2070
imp 2071 83
= 1232 2065
imp 2073 83
all 2074
imp 2075 83
imp 2076 83
all 2077
imp 2078 83
imp 2072 2079
imp 2063 2080
all 2081
all 2082
spec 309 5 894
spec 2083 1 2084
spec 307 111 2085
spec 2055 17 2086
imp 387 1717
= 394 277
imp 2089 83
all 2090
imp 2091 83
imp 2092 83
imp 372 2093
imp 2094 83
imp 393 2095
imp 2096 83
imp 2088 2097
imp 2098 83
= 322 2038
imp 2100 83
all 2101
imp 2102 83
imp 2103 83
all 2104
imp 2105 83
imp 2099 2106
= 1 277
imp 411 2108
= 422 728
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
imp 421 2114
imp 2115 83
imp 417 2116
imp 2117 83
imp 2109 2118
imp 2119 83
+ 1206 238
= 261 2121
imp 2122 83
all 2123
imp 2124 83
imp 2125 83
all 2126
imp 2127 83
imp 2120 2128
all 2129
spec 584 111 894
spec 2130 5 2131
spec 2107 1 2132
mp 818 2133 894
mp 1802 2087 2134
mp 2037 2135 894
mp 581 2029 2136
mp 815 894 894
intro 2138
intro 2139
mp 817 894 2140
intro 2141
dne 2142
= 338 350
imp 2144 83
all 2145
imp 2146 83
= 338 506
imp 2148 83
all 2149
imp 2150 83
= 507 5
imp 2152 83
all 2153
imp 2154 83
imp 2155 342
imp 2151 2156
imp 107 342
imp 417 2158
all 2159
spec 124 51 894
spec 2160 167 2161
spec 2157 5 2162
= 2 111
imp 2164 83
all 2165
imp 2166 83
imp 96 348
spec 174 0 894
spec 2168 17 2169
spec 96 17 894
mp 2167 2170 2171
mp 2147 2163 2172
mp 2018 2173 894
mp 417 2143 2174
mp 421 894 894
intro 2176
intro 2177
mp 813 2175 2178
intro 2179
dne 2180
mp 421 2137 2181
mp 2018 2182 894
intro 2183
gen 2184
intro 2185
intro 2186
gen 2187
gen 2188
gen 2189
mp 825 2014 2190
intro 2191
+ 126 147
= 2193 262
imp 2194 83
all 2195
imp 2196 83
imp 2197 83
all 2198
imp 2199 83
+ 0 313
= 322 2201
imp 2202 83
all 2203
imp 2204 83
imp 2205 83
all 2206
imp 2207 83
imp 2208 250
spec 275 5 894
spec 2209 17 2210
+ 277 311
= 2212 314
imp 2213 83
all 2214
imp 2215 83
imp 2216 83
all 2217
imp 2218 83
+ 17 278
= 2220 281
imp 2221 83
all 2222
imp 2223 83
imp 2224 83
all 2225
imp 2226 83
imp 297 2227
all 2228
spec 333 5 894
spec 2229 1 2230
spec 331 17 2231
+ 277 313
= 322 2233
imp 2234 83
all 2235
imp 2236 83
imp 2237 83
all 2238
imp 2239 83
imp 405 2240
spec 1739 5 1740
spec 2241 1 2242
mp 433 2243 894
mp 581 2232 2244
subst 2219 1 0 894 2245
mp 2200 2211 2246
intro 2247
mp 789 894 2248
imp 387 190
= 394 0
imp 2251 83
all 2252
imp 2253 83
imp 2254 83
imp 372 2255
imp 2256 83
imp 393 2257
imp 2258 83
imp 2250 2259
imp 2260 83
imp 2261 83
all 2262
imp 781 83
all 2264
imp 2265 83
spec 437 0 894
spec 2266 5 2267
= 111 0
imp 2269 190
= 338 126
imp 2271 83
all 2272
imp 2273 83
+ 313 5
= 2275 0
imp 2276 83
all 2277
imp 2278 83
imp 2279 83
imp 474 2280
imp 2281 83
imp 2274 2282
imp 2283 83
imp 2270 2284
imp 2285 83
imp 2286 190
spec 783 17 894
spec 2287 1 2288
mp 2261 2289 894
= 2212 2201
imp 2291 83
all 2292
imp 2293 83
imp 2294 83
all 2295
imp 2296 83
imp 2297 103
imp 103 2297
imp 2299 83
imp 2298 2300
= 17 126
imp 2269 2302
= 528 126
imp 2304 83
all 2305
imp 2306 83
+ 313 111
= 2308 277
imp 2309 83
all 2310
imp 2311 83
imp 2312 83
imp 2307 2313
imp 2314 83
imp 2274 2315
imp 2316 83
imp 2303 2317
imp 2318 83
+ 728 278
+ 0 280
= 2320 2321
imp 2322 83
all 2323
imp 2324 83
imp 2325 83
all 2326
imp 2327 83
imp 2328 549
imp 549 2328
imp 2330 83
imp 2329 2331
imp 2332 83
imp 2286 2333
imp 2319 2334
= 5 277
imp 692 2336
= 703 728
imp 2338 83
all 2339
imp 2340 83
imp 2341 83
imp 702 2342
imp 2343 83
imp 698 2344
imp 2345 83
imp 2337 2346
imp 2347 83
imp 692 190
= 716 0
imp 2350 83
all 2351
imp 2352 83
imp 2353 83
imp 542 2354
imp 2355 83
imp 698 2356
imp 2357 83
imp 2349 2358
imp 2359 83
+ 1206 729
+ 0 731
= 2361 2362
imp 2363 83
all 2364
imp 2365 83
imp 2366 83
all 2367
imp 2368 83
imp 2369 103
imp 103 2369
imp 2371 83
imp 2370 2372
imp 2373 83
imp 2360 2374
imp 2348 2375
all 2376
= 277 0
= 5 728
imp 2378 2379
= 338 728
imp 2381 83
all 2382
imp 2383 83
= 168 728
imp 2385 83
all 2386
imp 2387 83
+ 731 17
= 2389 1206
imp 2390 83
all 2391
imp 2392 83
imp 2393 83
imp 2388 2394
imp 2395 83
imp 2384 2396
imp 2397 83
imp 2380 2398
imp 2399 83
imp 2378 412
= 7 728
imp 2402 83
all 2403
imp 2404 83
+ 731 5
= 2406 111
imp 2407 83
all 2408
imp 2409 83
imp 2410 83
imp 2405 2411
imp 2412 83
imp 2384 2413
imp 2414 83
imp 2401 2415
imp 2416 83
v n8
+ 2418 1207
+ 126 1209
= 2419 2420
imp 2421 83
all 2422
imp 2423 83
imp 2424 83
all 2425
imp 2426 83
imp 2427 103
imp 103 2427
imp 2429 83
imp 2428 2430
imp 2431 83
imp 2417 2432
imp 2400 2433
all 2434
all 2435
= 728 0
imp 2437 693
= 338 1206
imp 2439 83
all 2440
imp 2441 83
= 168 1206
imp 2443 83
all 2444
imp 2445 83
+ 1209 17
= 2447 126
imp 2448 83
all 2449
imp 2450 83
imp 2451 83
imp 2446 2452
imp 2453 83
imp 2442 2454
imp 2455 83
imp 2438 2456
imp 2457 83
imp 2437 412
= 7 1206
imp 2460 83
all 2461
imp 2462 83
+ 1209 5
= 2464 111
imp 2465 83
all 2466
imp 2467 83
imp 2468 83
imp 2463 2469
imp 2470 83
imp 2442 2471
imp 2472 83
imp 2459 2473
imp 2474 83
* 2418 5
+ 277 2476
* 2418 1
+ 126 2478
= 2477 2479
imp 2480 83
all 2481
imp 2482 83
imp 2483 83
all 2484
imp 2485 83
imp 2486 103
imp 103 2486
imp 2488 83
imp 2487 2489
imp 2490 83
imp 2475 2491
imp 2458 2492
all 2493
all 2494
all 2495
spec 750 17 894
spec 2496 111 2497
spec 2436 0 2498
spec 2377 5 2499
spec 2335 1 2500
mp 764 2501 894
mp 2261 2502 894
mp 2298 894 894
intro 2504
intro 2505
mp 2301 2503 2506
intro 2507
dne 2508
= 238 126
imp 2510 83
all 2511
imp 2512 83
= 313 5
imp 2514 83
all 2515
imp 2516 83
= 2220 2321
imp 2518 83
all 2519
imp 2520 83
imp 2521 83
all 2522
imp 2523 83
imp 2517 2524
spec 336 17 894
spec 2525 111 2526
mp 2513 2527 894
mp 2297 2509 2528
subst 549 1 0 2290 2529
mp 411 894 2530
intro 2531
gen 2532
mp 2263 2268 2533
intro 2534
dne 2535
intro 2536
mp 790 2249 2537
intro 2538
intro 2539
gen 2540
gen 2541
gen 2542
mp 797 2192 2543
intro 2544
= 0 0
imp 411 2546
+ 70 0
= 2548 0
imp 2549 83
all 2550
imp 2551 83
imp 2552 83
imp 417 2553
imp 2554 83
imp 417 2555
imp 2556 83
imp 2547 2557
imp 2558 83
= 753 0
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
imp 658 2564
imp 2565 83
imp 393 2566
imp 2567 83
imp 470 2568
imp 2569 83
imp 2261 103
imp 2570 2571
imp 2269 411
+ 313 17
= 2574 0
imp 2575 83
all 2576
imp 2577 83
imp 2578 83
imp 2022 2579
imp 2580 83
imp 2274 2581
imp 2582 83
imp 2573 2583
imp 2584 83
imp 2286 103
imp 2585 2586
all 2587
all 2572
all 2589
spec 769 0 894
spec 2590 5 2591
spec 2588 1 2592
spec 2572 0 2593
mp 781 2594 894
refl 0
law 2596
intro 2597
mp 2547 894 2598
mp 417 894 894
* 5 0
+ 2601 0
= 2602 0
spec 2550 0 894
* 17 0
+ 2605 0
= 2606 1
+ 0 0
add0 0
law 2609
+ 1 0
= 2606 2611
mul0 5
law 2613
refl 2602
law 2615
subst 2612 2601 0 2614 2616
subst 2607 2608 0 2610 2617
mp 2603 2604 2618
intro 2619
mp 2552 2600 2620
intro 2621
intro 2622
mp 2556 2599 2623
intro 2624
mp 2559 2595 2625
intro 2626
gen 2627
gen 2628
mp 784 2545 2629
intro 2630
imp 387 83
imp 2307 755
imp 2633 83
= 2574 277
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
imp 2022 2639
imp 2640 83
= 111 17
imp 532 2636
imp 2643 83
imp 2642 83
imp 103 2645
= 507 277
imp 2647 83
all 2648
imp 2649 83
+ 311 111
= 2651 277
imp 2652 83
imp 2650 2653
imp 2654 83
+ 508 1
= 2656 728
imp 2657 83
all 2658
imp 2659 83
* 277 17
+ 2661 126
= 2662 728
imp 2663 83
imp 2660 2664
imp 2665 83
+ 278 1
= 2667 728
imp 2668 83
imp 2405 2669
imp 2670 83
= 126 1
imp 2672 83
imp 37 2673
imp 2674 83
imp 2671 2675
imp 2666 2676
s 728
+ 2678 1
= 2679 1206
imp 2680 83
all 2681
imp 2682 83
* 728 111
+ 2684 277
= 2685 1206
imp 2686 83
imp 2683 2687
imp 2688 83
+ 729 1
= 2690 1206
imp 2691 83
imp 2463 2692
imp 2693 83
= 277 1
imp 2695 83
imp 548 2696
imp 2697 83
imp 2694 2698
imp 2689 2699
all 2700
= 528 2418
imp 2702 83
all 2703
imp 2704 83
* 1206 126
+ 2706 17
= 2707 2418
imp 2708 83
imp 2705 2709
imp 2710 83
= 7 2418
imp 2712 83
all 2713
imp 2714 83
+ 1207 1
= 2716 2418
imp 2717 83
imp 2715 2718
imp 2719 83
= 126 5
imp 2721 550
imp 2722 83
imp 2720 2723
imp 2711 2724
all 2725
all 2726
v n9
= 528 2728
imp 2729 83
all 2730
imp 2731 83
* 2418 111
+ 2733 17
= 2734 2728
imp 2735 83
imp 2732 2736
imp 2737 83
= 7 2728
imp 2739 83
all 2740
imp 2741 83
+ 2476 1
= 2743 2728
imp 2744 83
imp 2742 2745
imp 2746 83
imp 2747 552
imp 2738 2748
all 2749
all 2750
all 2751
v n10
= 534 2753
imp 2754 83
imp 532 2755
imp 2756 83
= 543 2753
imp 2758 83
imp 542 2759
imp 2760 83
imp 2761 552
imp 2757 2762
all 2763
all 2764
all 2765
all 2766
spec 559 277 894
spec 2767 126 2768
spec 2752 5 2769
spec 2727 111 2770
spec 2701 1 2771
spec 2677 17 2772
mp 2655 2773 894
mp 2644 2774 894
mp 2642 894 894
intro 2776
intro 2777
mp 2646 2775 2778
intro 2779
dne 2780
intro 2781
mp 532 894 894
mp 2635 2783 894
intro 2784
mp 2644 2782 2785
mp 2642 894 2786
intro 2787
gen 2788
mp 2637 894 2789
intro 2790
dne 2791
intro 2792
mp 2638 894 894
intro 2794
intro 2795
mp 2640 894 2796
intro 2797
dne 2798
mp 2638 2793 2799
intro 2800
mp 2022 894 894
intro 2802
intro 2803
mp 2640 894 2804
intro 2805
dne 2806
mp 2022 2801 2807
intro 2808
= 5 126
imp 2269 2810
imp 2274 2641
imp 2812 83
imp 2811 2813
mp 2812 894 894
intro 2815
intro 2816
mp 2814 894 2817
intro 2818
dne 2819
= 0 111
imp 2821 83
= 2 126
imp 2823 83
all 2824
imp 2825 83
imp 1911 342
imp 96 2827
spec 209 0 894
spec 2828 111 2829
spec 96 111 894
mp 2826 2830 2831
subst 190 0 111 894 2597
mp 2269 894 2833
intro 2834
mp 2822 2832 2835
mp 2274 2820 2836
mp 2641 2809 2837
intro 2838
mp 2307 894 894
mp 754 2840 894
intro 2841
mp 2634 2839 2842
mp 37 894 2843
intro 2844
gen 2845
mp 756 894 2846
intro 2847
dne 2848
intro 2849
mp 757 894 894
intro 2851
intro 2852
mp 759 894 2853
intro 2854
dne 2855
mp 757 2850 2856
intro 2857
mp 658 894 894
intro 2859
intro 2860
mp 759 894 2861
intro 2862
dne 2863
mp 658 2858 2864
intro 2865
mp 761 894 894
intro 2867
intro 2868
mp 763 894 2869
intro 2870
dne 2871
= 0 17
imp 2873 83
spec 2828 17 2829
mp 2167 2875 2171
subst 190 0 17 894 2597
mp 387 894 2877
intro 2878
mp 2874 2876 2879
mp 393 2872 2880
mp 760 2866 2881
mp 103 894 2882
intro 2883
mp 389 894 894
intro 2885
intro 2886
mp 404 894 2887
intro 2888
dne 2889
mp 387 2890 894
subst 443 1 111 2891 1936
mp 752 894 894
intro 2893
intro 2894
mp 763 894 2895
intro 2896
dne 2897
mp 387 2898 894
subst 549 111 1 2892 2899
mp 103 894 2900
intro 2901
mp 2632 2884 2902
intro 2903
dne 2904
intro 2905
intro 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 770 2631 2911
intro 2912
imp 692 83
+ 126 1207
+ 17 1209
= 2915 2916
imp 2917 83
all 2918
imp 2919 83
imp 2920 83
all 2921
imp 2922 83
= 528 728
imp 2924 83
all 2925
imp 2926 83
imp 2405 549
imp 2927 2928
imp 2923 2929
+ 111 2476
+ 17 2478
= 2931 2932
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
all 2937
imp 2938 83
imp 2463 103
imp 2446 2940
imp 2939 2941
all 2942
spec 663 126 894
spec 2943 5 2944
spec 2930 1 2945
= 730 2065
imp 2947 83
all 2948
imp 2949 83
imp 2950 83
all 2951
imp 2952 83
+ 277 731
= 2064 2954
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
+ 728 1209
= 2915 2962
imp 2963 83
all 2964
imp 2965 83
imp 2966 83
all 2967
imp 2968 83
= 1448 2916
imp 2970 83
all 2971
imp 2972 83
imp 2973 83
all 2974
imp 2975 83
imp 2976 2923
imp 2969 2977
+ 111 2478
= 2477 2979
imp 2980 83
all 2981
imp 2982 83
imp 2983 83
all 2984
imp 2985 83
= 2477 2932
imp 2987 83
all 2988
imp 2989 83
imp 2990 83
all 2991
imp 2992 83
imp 2939 2993
imp 2986 2994
all 2995
* 2728 5
+ 126 2997
* 2728 1
+ 111 2999
= 2998 3000
imp 3001 83
all 3002
imp 3003 83
imp 3004 83
all 3005
imp 3006 83
+ 111 2997
+ 17 2999
= 3008 3009
imp 3010 83
all 3011
imp 3012 83
imp 3013 83
all 3014
imp 3015 83
= 2998 3009
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
imp 3016 3023
imp 3007 3024
all 3025
all 3026
spec 309 126 894
spec 3027 5 3028
spec 2996 111 3029
spec 2978 1 3030
imp 2378 1717
= 2406 277
imp 3033 83
all 3034
imp 3035 83
imp 3036 83
imp 2405 3037
imp 3038 83
imp 2384 3039
imp 3040 83
imp 3032 3041
imp 3042 83
+ 17 1207
= 3044 2962
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
all 3049
imp 3050 83
imp 3043 3051
spec 2130 126 2131
spec 3052 5 3053
mp 714 3054 894
mp 2961 3031 3055
+ 277 1207
= 3057 2916
imp 3058 83
all 3059
imp 3060 83
imp 3061 83
all 3062
imp 3063 83
imp 3064 2976
imp 1456 3065
+ 1206 2476
= 3067 2979
imp 3068 83
all 3069
imp 3070 83
imp 3071 83
all 3072
imp 3073 83
= 3067 2932
imp 3075 83
all 3076
imp 3077 83
imp 3078 83
all 3079
imp 3080 83
imp 2939 3081
imp 3074 3082
all 3083
spec 3027 111 3028
spec 3084 17 3085
spec 3066 1 3086
mp 739 3087 894
+ 17 729
= 3089 732
imp 3090 83
all 3091
imp 3092 83
imp 3093 83
all 3094
imp 3095 83
+ 111 1207
= 3097 2916
imp 3098 83
all 3099
imp 3100 83
imp 3101 83
all 3102
imp 3103 83
+ 111 1209
= 3044 3105
imp 3106 83
all 3107
imp 3108 83
imp 3109 83
all 3110
imp 3111 83
imp 3104 3112
+ 17 2476
= 3114 2979
imp 3115 83
all 3116
imp 3117 83
imp 3118 83
all 3119
imp 3120 83
imp 2939 3121
all 3122
spec 333 126 894
spec 3123 1 3124
spec 3113 17 3125
imp 2378 388
= 2406 126
imp 3128 83
all 3129
imp 3130 83
imp 3131 83
imp 2405 3132
imp 3133 83
imp 2384 3134
imp 3135 83
imp 3127 3136
imp 3137 83
= 3044 1449
imp 3139 83
all 3140
imp 3141 83
imp 3142 83
all 3143
imp 3144 83
imp 3138 3145
spec 1739 126 1740
spec 3146 1 3147
mp 727 3148 894
mp 3096 3126 3149
mp 2079 3088 3150
mp 2953 3056 3151
mp 2072 2946 3152
mp 711 894 894
intro 3154
intro 3155
mp 713 894 3156
intro 3157
dne 3158
= 0 126
imp 3160 83
= 2 277
imp 3162 83
all 3163
imp 3164 83
spec 2828 126 2829
spec 96 126 894
mp 3165 3166 3167
subst 190 0 126 894 2597
mp 692 894 3169
intro 3170
mp 3161 3168 3171
mp 698 3159 3172
mp 702 894 894
intro 3174
intro 3175
mp 709 3173 3176
intro 3177
dne 3178
mp 702 3153 3179
mp 724 894 894
intro 3181
intro 3182
mp 726 894 3183
intro 3184
dne 3185
mp 698 3186 3172
mp 542 894 894
intro 3188
intro 3189
mp 722 3187 3190
intro 3191
dne 3192
mp 542 3180 3193
mp 103 894 3194
intro 3195
mp 715 894 894
intro 3197
intro 3198
mp 726 894 3199
intro 3200
dne 3201
mp 692 3202 894
subst 443 1 17 3203 1936
+ 277 675
+ 126 48
= 3205 3206
imp 3207 83
all 3208
imp 3209 83
imp 3210 83
all 3211
imp 3212 83
imp 3213 2642
imp 2642 3213
imp 3215 83
imp 3214 3216
+ 728 675
= 3218 677
imp 3219 83
all 3220
imp 3221 83
imp 3222 83
all 3223
imp 3224 83
imp 3225 2672
imp 2672 3225
imp 3227 83
imp 3226 3228
imp 3229 83
spec 690 111 894
spec 3230 17 3231
mp 3214 894 894
intro 3233
intro 3234
mp 3217 3232 3235
intro 3236
dne 3237
+ 728 69
+ 277 70
= 3239 3240
imp 3241 83
all 3242
imp 3243 83
imp 3244 83
all 3245
imp 3246 83
subst 3247 126 0 894 894
mp 3213 3238 3248
subst 2672 17 1 3204 3249
mp 694 894 894
intro 3251
intro 3252
mp 713 894 3253
intro 3254
dne 3255
mp 692 3256 894
subst 549 111 1 3250 3257
mp 103 894 3258
intro 3259
mp 2914 3196 3260
intro 3261
dne 3262
intro 3263
mp 740 894 3264
= 2064 732
imp 3266 83
all 3267
imp 3268 83
imp 3269 83
all 3270
imp 3271 83
= 730 2056
imp 3273 83
all 3274
imp 3275 83
imp 3276 83
all 3277
imp 3278 83
= 1448 2420
imp 3280 83
all 3281
imp 3282 83
imp 3283 83
all 3284
imp 3285 83
imp 2923 2976
imp 3286 3287
spec 3084 5 3085
spec 3288 17 3289
= 3044 2420
imp 3291 83
all 3292
imp 3293 83
imp 3294 83
all 3295
imp 3296 83
imp 2923 3297
spec 3123 5 3124
spec 3298 111 3299
mp 2961 3300 3055
mp 3279 3290 3301
refl 5
law 3303
subst 412 5 1 894 3304
subst 3145 1 5 3305 3149
mp 3272 3302 3306
intro 3307
mp 741 3265 3308
intro 3309
intro 3310
intro 3311
gen 3312
gen 3313
gen 3314
gen 3315
gen 3316
mp 751 2913 3317
intro 3318
* 0 17
+ 126 3320
= 3321 1
= 676 1
+ 17 0
add0 17
law 3325
= 676 112
spec 49 1 894
refl 677
law 3329
subst 3327 48 0 3328 3330
subst 3323 3324 17 3326 3331
subst 3322 677 17 3332 894
= 1 3321
+ 111 0
add0 111
law 3336
= 3321 127
spec 49 5 894
refl 676
law 3340
subst 3338 675 0 3339 3341
subst 3322 3335 111 3337 3342
subst 3334 676 111 3343 3341
subst 2672 676 17 3333 3344
mp 2642 894 3345
intro 3346
gen 3347
mp 680 894 3348
intro 3349
dne 3350
mp 37 894 3351
intro 3352
gen 3353
mp 683 894 3354
intro 3355
dne 3356
intro 3357
mp 685 894 3358
+ 126 675
= 3360 677
imp 3361 83
all 3362
imp 3363 83
imp 3364 83
all 3365
imp 3366 83
+ 17 675
= 3368 677
imp 3369 83
all 3370
imp 3371 83
imp 3372 83
all 3373
imp 3374 83
spec 673 0 894
spec 3375 5 3376
subst 3367 5 1 894 3377
intro 3378
mp 686 3359 3379
intro 3380
gen 3381
gen 3382
mp 691 3319 3383
intro 3384
+ 5 2605
+ 5 70
= 3386 3387
imp 3388 83
all 3389
imp 3390 83
spec 670 0 894
+ 1 2601
= 3393 3393
spec 3389 0 894
refl 3393
law 3396
mp 3394 3395 3397
intro 3398
mp 3391 3392 3399
intro 3400
gen 3401
gen 3402
mp 674 3385 3403
intro 3404
= 8 111
imp 3406 83
all 3407
imp 3408 83
imp 3409 549
imp 120 3410
spec 213 5 894
spec 3411 1 3412
+ 5 126
= 528 3414
imp 3415 83
all 3416
imp 3417 83
imp 3418 120
imp 304 3419
+ 5 277
= 168 3421
imp 3422 83
all 3423
imp 3424 83
imp 3425 107
imp 2072 3426
all 3427
spec 653 17 894
spec 3428 5 3429
spec 3420 1 3430
mp 321 3431 894
= 112 645
imp 3433 83
all 3434
imp 3435 83
= 127 5
imp 3437 83
all 3438
imp 3439 83
= 528 5
imp 3441 83
all 3442
imp 3443 83
imp 3440 3444
imp 2307 3445
= 507 17
imp 3447 83
all 3448
imp 3449 83
imp 107 2155
imp 3450 3451
all 3452
spec 124 6 894
spec 3453 17 3454
spec 3446 42 3455
mp 658 3456 894
= 25 42
spec 3434 1 894
= 112 1323
spec 15 17 894
spec 3460 1 3461
mp 3458 3459 3462
intro 3463
mp 3436 3457 3464
mp 649 3432 3465
mp 107 3413 3466
= 7 599
imp 3468 83
all 3469
imp 3470 83
= 168 3414
imp 3472 83
all 3473
imp 3474 83
imp 3475 107
imp 297 3476
spec 3428 1 3429
spec 3477 5 3478
+ 126 280
= 2220 3480
imp 3481 83
all 3482
imp 3483 83
imp 3484 83
all 3485
imp 3486 83
imp 304 3487
= 3089 2056
imp 3489 83
all 3490
imp 3491 83
imp 3492 83
all 3493
imp 3494 83
imp 2072 3495
all 3496
spec 333 17 894
spec 3497 5 3498
spec 3488 1 3499
mp 321 3500 894
mp 330 3479 3501
= 112 599
imp 3503 83
all 3504
imp 3505 83
imp 3440 185
imp 2022 3507
+ 5 17
imp 107 3444
imp 2018 3510
all 3511
spec 124 192 894
spec 3512 17 3513
spec 3508 3509 3514
mp 372 3515 894
= 18 3509
spec 3504 5 894
spec 3460 5 3461
mp 3517 3518 3519
intro 3520
mp 3506 3516 3521
mp 3471 3502 3522
mp 203 3467 3523
intro 3524
intro 3525
intro 3526
gen 3527
gen 3528
gen 3529
mp 664 3405 3530
intro 3531
= 168 17
imp 3533 83
all 3534
imp 3535 83
spec 180 5 894
+ 645 1
= 3538 17
imp 3539 83
all 3540
imp 3541 83
= 528 597
imp 3543 83
all 3544
imp 3545 83
+ 597 1
= 3547 5
imp 3548 83
all 3549
imp 3550 83
imp 3551 3444
imp 3546 3552
spec 3453 42 3454
spec 3553 5 3554
mp 649 3555 894
imp 185 3551
imp 297 3557
+ 17 277
+ 3559 1
= 3560 5
imp 3561 83
all 3562
imp 3563 83
imp 185 3564
imp 2072 3565
all 3566
spec 643 17 894
spec 3567 1 3568
spec 3558 5 3569
mp 330 3570 3501
imp 120 83
imp 3572 372
spec 504 5 894
spec 3573 1 3574
mp 199 3575 894
mp 421 3571 3576
mp 3542 3556 3577
mp 3536 3537 3578
intro 3579
dne 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
mp 654 3532 3586
intro 3587
= 25 167
imp 3589 83
all 3590
imp 3591 83
= 112 350
imp 3593 83
all 3594
imp 3595 83
imp 3444 120
imp 3596 3597
= 127 17
imp 3599 83
all 3600
imp 3601 83
imp 107 3440
imp 3602 3603
all 3604
spec 124 5 894
spec 3605 6 3606
spec 3598 1 3607
spec 101 5 894
mp 3592 3608 3609
mp 185 3610 894
= 1270 17
imp 3612 83
all 3613
imp 3614 83
= 158 17
imp 3616 83
all 3617
imp 3618 83
= 1270 134
imp 3620 83
all 3621
imp 3622 83
+ 126 277
+ 3624 1
= 3625 132
imp 3626 83
all 3627
imp 3628 83
= 133 5
imp 3630 83
all 3631
imp 3632 83
= 3625 5
imp 3634 83
all 3635
imp 3636 83
imp 3633 3637
imp 3629 3638
+ 277 728
+ 3640 1
= 3641 17
imp 3642 83
all 3643
imp 3644 83
= 3641 5
imp 3646 83
all 3647
imp 3648 83
imp 107 3649
imp 3645 3650
all 3651
spec 124 599 894
spec 3652 25 3653
spec 3639 5 3654
= 112 111
imp 3656 83
all 3657
imp 3658 83
= 127 126
imp 3660 83
all 3661
imp 3662 83
= 1354 5
imp 3664 83
all 3665
imp 3666 83
= 3625 1273
imp 3668 83
all 3669
imp 3670 83
imp 3667 3671
imp 3663 3672
= 1354 277
imp 3674 83
all 3675
imp 3676 83
+ 953 1
+ 277 5
= 3678 3679
imp 3680 83
all 3681
imp 3682 83
imp 107 3683
imp 3677 3684
all 3685
+ 728 1
= 3687 111
imp 3688 83
all 3689
imp 3690 83
+ 728 17
+ 3692 1
= 3693 134
imp 3694 83
all 3695
imp 3696 83
imp 107 3697
imp 3691 3698
all 3699
all 3700
spec 143 17 894
spec 3701 17 3702
spec 3686 111 3703
spec 3673 1 3704
spec 91 17 894
mp 3659 3705 3706
= 280 5
imp 3708 83
all 3709
imp 3710 83
imp 191 3667
imp 3711 3712
spec 595 111 894
spec 3713 1 3714
+ 132 280
= 279 3716
imp 3717 83
all 3718
imp 3719 83
imp 3720 83
all 3721
imp 3722 83
imp 3723 2517
imp 2517 3723
imp 3725 83
imp 3724 3726
+ 953 731
= 730 3728
imp 3729 83
all 3730
imp 3731 83
imp 3732 83
all 3733
imp 3734 83
imp 3735 3711
imp 3711 3735
imp 3737 83
imp 3736 3738
imp 3739 83
+ 618 1209
= 3097 3741
imp 3742 83
all 3743
imp 3744 83
imp 3745 83
all 3746
imp 3747 83
= 731 5
imp 3749 83
all 3750
imp 3751 83
imp 3748 3752
imp 3752 3748
imp 3754 83
imp 3753 3755
imp 3756 83
all 3757
spec 633 111 894
spec 3758 17 3759
spec 3740 1 3760
mp 3724 894 894
intro 3762
intro 3763
mp 3727 3761 3764
intro 3765
dne 3766
= 1 134
refl 25
law 3769
subst 3768 25 5 894 3770
subst 2953 5 25 3771 894
mp 3723 3767 3772
mp 2517 3715 3773
mp 191 3774 894
mp 3440 3707 3775
mp 3623 3655 3776
= 134 1
imp 3778 3633
spec 109 25 894
spec 3779 5 3780
mp 104 3781 894
mp 3619 3777 3782
intro 3783
= 111 1
imp 3785 83
imp 2155 3786
spec 188 17 894
spec 3787 5 3788
mp 2018 3789 894
= 3335 1
= 3335 112
subst 443 1 0 894 1936
refl 3324
law 3794
subst 3792 0 1 3793 3795
subst 3791 25 5 894 3796
= 1 3335
subst 3798 3324 17 3326 3795
subst 3785 3324 5 3797 3799
mp 37 3790 3800
intro 3801
mp 191 3784 3802
mp 3615 894 3803
intro 3804
gen 3805
mp 106 3611 3806
intro 3807
dne 3808
intro 3809
intro 3810
gen 3811
gen 3812
gen 3813
mp 644 3588 3814
intro 3815
imp 2524 2517
spec 275 17 894
spec 3817 1 3818
+ 618 311
+ 3335 313
= 3820 3821
imp 3822 83
all 3823
imp 3824 83
imp 3825 83
all 3826
imp 3827 83
+ 599 278
+ 3324 280
= 3829 3830
imp 3831 83
all 3832
imp 3833 83
imp 3834 83
all 3835
imp 3836 83
= 289 2321
imp 3838 83
all 3839
imp 3840 83
imp 3841 83
all 3842
imp 3843 83
imp 3837 3844
+ 597 729
+ 599 731
= 3846 3847
imp 3848 83
all 3849
imp 3850 83
imp 3851 83
all 3852
imp 3853 83
imp 3854 2063
all 3855
+ 597 1207
+ 599 1209
= 3857 3858
imp 3859 83
all 3860
imp 3861 83
imp 3862 83
all 3863
imp 3864 83
= 2915 3105
imp 3866 83
all 3867
imp 3868 83
imp 3869 83
all 3870
imp 3871 83
imp 3865 3872
all 3873
all 3874
spec 611 17 894
spec 3875 1 3876
spec 3856 0 3877
spec 3845 5 3878
+ 994 278
= 3880 290
imp 3881 83
all 3882
imp 3883 83
imp 3884 83
all 3885
imp 3886 83
+ 5 0
= 1 3324
add0 5
law 3890
refl 3888
law 3892
subst 3889 3888 5 3891 3893
refl 8
law 3895
spec 3488 8 3499
mp 626 3897 894
subst 3487 8 8 3896 3898
subst 3887 5 3888 3894 3899
mp 3828 3879 3900
mp 2208 3819 3901
intro 3902
mp 627 894 3903
= 3820 323
imp 3905 83
all 3906
imp 3907 83
imp 3908 83
all 3909
imp 3910 83
+ 994 280
= 2220 3912
imp 3913 83
all 3914
imp 3915 83
imp 3916 83
all 3917
imp 3918 83
imp 3887 3919
spec 3497 8 3498
spec 3920 5 3921
+ 126 0
+ 3923 280
= 2220 3924
imp 3925 83
all 3926
imp 3927 83
imp 3928 83
all 3929
imp 3930 83
imp 3844 3837
imp 2063 3854
all 3933
imp 3872 3865
all 3935
all 3936
spec 616 17 894
spec 3937 1 3938
spec 3934 0 3939
spec 3932 5 3940
spec 2525 1 2526
mp 250 3942 894
mp 2208 3941 3943
subst 3931 8 8 3896 3944
subst 3887 3888 5 3891 3945
mp 3911 3922 3946
intro 3947
mp 628 3904 3948
intro 3949
gen 3950
gen 3951
gen 3952
mp 634 3816 3953
intro 3954
+ 1388 729
+ 1241 731
= 3956 3957
imp 3958 83
all 3959
imp 3960 83
imp 3961 83
all 3962
imp 3963 83
+ 126 728
+ 3965 1207
+ 3624 1209
= 3966 3967
imp 3968 83
all 3969
imp 3970 83
imp 3971 83
all 3972
imp 3973 83
= 1411 3957
imp 3975 83
all 3976
imp 3977 83
spec 3972 5 894
spec 3976 1 894
= 1411 1
= 1 1282
= 1282 1
subst 3983 1240 1236 1281 1290
subst 3982 600 1236 3984 1289
subst 1485 1236 600 3985 1490
subst 1496 279 281 894 1498
subst 1482 1464 600 3986 3987
= 1 1481
subst 3989 1463 1342 1500 1498
subst 3981 1387 1342 1410 1415
subst 3981 1342 1463 3990 3991
subst 3981 1463 600 3988 3992
mp 601 3980 3993
intro 3994
mp 3978 3979 3995
intro 3996
mp 3974 894 3997
intro 3998
gen 3999
mp 284 894 4000
intro 4001
dne 4002
mp 3964 894 4003
intro 4004
gen 4005
mp 287 894 4006
intro 4007
dne 4008
intro 4009
gen 4010
gen 4011
gen 4012
gen 4013
mp 617 3955 4014
intro 4015
subst 3983 1236 1464 1491 3984
subst 3981 600 1464 4017 894
= 1 1411
subst 4019 598 1342 3991 1414
subst 1482 1342 598 4020 1500
subst 1482 598 1464 4018 4021
mp 1465 1480 4022
mp 282 1462 4023
intro 4024
mp 1460 1461 4025
intro 4026
mp 1456 894 4027
intro 4028
gen 4029
mp 603 894 4030
intro 4031
dne 4032
mp 739 894 4033
intro 4034
gen 4035
mp 606 894 4036
intro 4037
dne 4038
intro 4039
gen 4040
gen 4041
gen 4042
gen 4043
mp 612 4016 4044
intro 4045
+ 147 1
= 4047 17
imp 4048 83
all 4049
imp 4050 83
= 112 147
imp 4052 83
all 4053
imp 4054 83
= 127 145
imp 4056 83
all 4057
imp 4058 83
= 146 5
imp 4060 83
all 4061
imp 4062 83
imp 4063 3440
imp 4059 4064
= 1354 17
imp 4066 83
all 4067
imp 4068 83
imp 107 3667
imp 4069 4070
all 4071
spec 124 17 894
spec 4072 70 4073
spec 4065 5 4074
= 127 311
imp 4076 83
all 4077
imp 4078 83
imp 342 4079
spec 591 17 894
spec 4080 1 4081
spec 2828 1 2829
spec 96 1 894
mp 96 4083 4084
subst 190 0 1 894 2597
mp 190 894 4086
intro 4087
mp 1911 4085 4088
mp 342 4082 4089
mp 4055 4075 4090
= 147 1
imp 4092 4063
spec 109 70 894
spec 4093 5 4094
mp 270 4095 894
mp 4051 4091 4096
intro 4097
mul0 17
law 4099
= 147 238
refl 70
law 4102
subst 4101 1 0 894 4103
subst 4092 2605 0 4100 4104
= 1 147
subst 4106 70 5 894 4103
subst 549 70 0 4105 4107
mp 411 894 4108
intro 4109
mp 191 4098 4110
mp 116 894 4111
intro 4112
gen 4113
mp 272 894 4114
intro 4115
dne 4116
intro 4117
intro 4118
gen 4119
gen 4120
mp 596 4046 4121
intro 4122
* 17 51
+ 4124 1
= 4125 69
imp 4126 83
all 4127
imp 4128 83
= 25 4124
imp 4130 83
all 4131
imp 4132 83
* 111 51
= 112 4134
imp 4135 83
all 4136
imp 4137 83
+ 4134 1
= 4139 5
imp 4140 83
all 4141
imp 4142 83
imp 4143 120
imp 4138 4144
* 5 51
spec 3605 4146 3606
spec 4145 59 4147
= 5 4146
imp 549 120
spec 109 5 894
spec 4150 4146 4151
= 1 4124
spec 53 5 894
refl 4146
law 4155
subst 4153 4146 5 4154 4156
mp 4149 4152 4157
mp 4133 4148 4158
= 25 17
imp 4160 83
all 4161
imp 4162 83
= 4139 147
imp 4164 83
all 4165
imp 4166 83
imp 342 4167
imp 3659 4168
= 146 311
imp 4170 83
all 4171
imp 4172 83
imp 107 4173
imp 3663 4174
all 4175
= 1354 111
imp 4177 83
all 4178
imp 4179 83
+ 2661 1
= 4181 147
imp 4182 83
all 4183
imp 4184 83
imp 107 4185
imp 4180 4186
all 4187
all 4188
spec 156 5 894
spec 4189 5 4190
spec 4176 51 4191
spec 4169 1 4192
spec 91 5 894
mp 4163 4193 4194
mp 342 4195 894
mp 4129 4159 4196
intro 4197
gen 4198
gen 4199
mp 592 4123 4200
intro 4201
= 4047 126
imp 4203 83
imp 474 4204
imp 4205 83
imp 4206 83
all 4207
imp 4208 83
imp 393 4209
imp 4210 83
imp 2250 4211
imp 4212 83
imp 4213 83
all 4214
= 373 277
imp 4216 83
imp 372 4217
imp 4218 83
imp 4219 83
all 4220
imp 4221 83
imp 417 4222
imp 4223 83
imp 493 4224
imp 4225 83
imp 4226 83
all 4227
imp 4228 83
spec 501 17 894
spec 4229 5 4230
= 312 2233
imp 4232 83
all 4233
imp 4234 83
imp 4235 83
all 4236
imp 4237 83
spec 4236 1 894
+ 111 2605
= 3387 4240
spec 576 0 894
= 261 1
+ 147 17
= 4244 1
* 111 0
+ 126 4246
= 1 4247
= 4247 1
= 4247 127
refl 4240
law 4251
subst 4250 2605 0 4100 4252
subst 4249 3335 111 3337 4253
subst 4248 4240 111 4254 4252
= 146 277
imp 4256 83
imp 542 4257
imp 4258 83
imp 4259 83
all 4260
imp 4261 83
imp 2274 4262
imp 4263 83
imp 2573 4264
imp 4265 83
imp 2269 1717
= 2275 277
imp 4268 83
all 4269
imp 4270 83
imp 4271 83
imp 474 4272
imp 4273 83
imp 2274 4274
imp 4275 83
imp 4267 4276
imp 4277 83
imp 4278 4203
imp 4266 4279
imp 692 411
= 4181 728
imp 4282 83
imp 2405 4283
imp 4284 83
imp 4285 83
all 4286
imp 4287 83
imp 698 4288
imp 4289 83
imp 4281 4290
imp 4291 83
imp 692 2108
= 716 728
imp 4294 83
all 4295
imp 4296 83
imp 4297 83
imp 542 4298
imp 4299 83
imp 698 4300
imp 4301 83
imp 4293 4302
imp 4303 83
imp 4304 544
imp 4292 4305
all 4306
= 476 1206
imp 4308 83
imp 474 4309
imp 4310 83
imp 4311 83
all 4312
imp 4313 83
imp 393 4314
imp 4315 83
imp 470 4316
imp 4317 83
= 1 728
imp 387 4319
= 394 1206
imp 4321 83
all 4322
imp 4323 83
imp 4324 83
imp 372 4325
imp 4326 83
imp 393 4327
imp 4328 83
imp 4320 4329
imp 4330 83
= 373 728
imp 4331 4332
imp 4318 4333
all 4334
all 4335
spec 572 111 894
spec 4336 17 4337
spec 4307 1 4338
spec 4280 5 4339
mp 4213 4340 894
mp 764 4341 894
subst 4245 111 4240 4255 4342
* 1 17
+ 4344 5
= 1 4244
= 4244 42
* 1 111
= 238 4348
spec 66 17 894
spec 4349 1 4350
refl 422
law 4352
subst 4347 70 4344 4351 4353
subst 4346 422 4345 4354 4353
+ 5 4344
spec 15 5 894
spec 3458 4344 4357
= 261 25
refl 3387
law 4360
subst 4359 70 4344 4351 4361
subst 4243 4356 4345 4358 4362
subst 4243 4345 422 4355 4363
subst 4243 422 4240 4343 4364
mp 4241 4242 4365
intro 4366
mp 578 4239 4367
intro 4368
mp 4238 894 4369
intro 4370
gen 4371
mp 4215 4231 4372
intro 4373
dne 4374
intro 4375
gen 4376
gen 4377
gen 4378
mp 585 4202 4379
intro 4380
imp 2269 387
+ 533 1
= 4383 277
imp 4384 83
imp 542 4385
imp 4386 83
imp 4387 83
all 4388
imp 4389 83
imp 2274 4390
imp 4391 83
imp 4382 4392
imp 4393 83
imp 4278 480
imp 4394 4395
imp 2274 4396
imp 4304 547
imp 4292 4398
imp 698 4399
all 4400
imp 4332 83
imp 372 4402
imp 4403 83
imp 4331 4404
imp 4318 4405
imp 393 4406
all 4407
all 4408
spec 566 111 894
spec 4409 17 4410
spec 4401 5 4411
spec 4397 1 4412
mp 393 4413 2880
mp 487 4414 894
mp 405 4415 894
mp 374 894 894
intro 4417
intro 4418
mp 376 4416 4419
intro 4420
dne 4421
mp 374 894 4422
intro 4423
+ 475 5
= 4425 1
spec 3 1 894
= 4425 13
= 475 1
= 475 4344
refl 69
law 4431
subst 4430 17 0 894 4432
subst 4429 675 0 3339 4433
refl 373
law 4435
subst 4428 69 0 4434 4436
subst 4426 2 1 4427 4437
subst 4426 1 111 2891 4438
mp 374 894 4439
intro 4440
mp 2632 4424 4441
intro 4442
dne 4443
intro 4444
intro 4445
gen 4446
gen 4447
gen 4448
gen 4449
mp 573 4381 4450
intro 4451
mp 484 894 894
intro 4453
intro 4454
mp 486 894 4455
intro 4456
dne 4457
mp 393 4458 894
= 4425 126
imp 4460 83
imp 2022 4461
imp 4462 83
* 277 126
+ 4464 1
= 4465 728
imp 4466 83
imp 2405 4467
imp 4468 83
= 5 17
imp 4470 83
imp 3785 4471
+ 533 5
= 4473 277
imp 4474 83
imp 702 4475
imp 4476 83
+ 4464 17
= 4478 728
imp 4479 83
imp 2927 4480
imp 4481 83
imp 2671 2723
imp 4482 4483
= 507 1206
imp 4485 83
all 4486
imp 4487 83
* 728 277
+ 4489 111
= 4490 1206
imp 4491 83
imp 4488 4492
imp 4493 83
= 277 5
imp 4495 3786
imp 4496 83
imp 2694 4497
imp 4494 4498
all 4499
* 1206 728
+ 4501 17
= 4502 2418
imp 4503 83
imp 2705 4504
imp 4505 83
= 728 5
imp 4507 550
imp 4508 83
imp 2720 4509
imp 4506 4510
all 4511
all 4512
spec 2752 111 2769
spec 4513 5 4514
spec 4500 1 4515
spec 4484 17 4516
mp 4477 4517 894
mp 2644 4518 894
mp 4470 894 894
intro 4520
intro 4521
mp 4472 4519 4522
intro 4523
dne 4524
subst 4469 5 17 4525 894
intro 4526
mp 2644 4527 2785
mp 538 894 4528
intro 4529
gen 4530
mp 2637 894 4531
intro 4532
dne 4533
intro 4534
mp 2638 4535 2799
intro 4536
mp 2022 4537 2807
intro 4538
mp 2274 2820 894
mp 2641 4539 4540
intro 4541
mp 477 894 894
intro 4543
intro 4544
mp 479 894 4545
intro 4546
dne 4547
mp 477 4542 4548
intro 4549
mp 474 894 894
intro 4551
intro 4552
mp 479 894 4553
intro 4554
dne 4555
mp 474 4550 4556
intro 4557
mp 480 4558 894
mp 4463 894 4559
intro 4560
gen 4561
mp 482 4459 4562
intro 4563
dne 4564
intro 4565
intro 4566
intro 4567
gen 4568
gen 4569
gen 4570
gen 4571
mp 567 4452 4572
intro 4573
= 277 192
imp 4575 83
all 4576
spec 343 126 894
spec 2157 126 2162
mp 2147 4579 2172
intro 2783
intro 4581
mp 537 894 4582
intro 4583
dne 4584
mp 532 4580 4585
mp 698 4578 4586
= 126 17
imp 548 83
imp 4588 4589
imp 4590 83
= 507 6
imp 4592 83
all 4593
imp 4594 83
* 192 126
+ 4596 111
= 4597 728
imp 4598 83
imp 4595 4599
imp 4600 83
* 192 17
+ 4602 5
= 4603 728
imp 4604 83
imp 172 4605
imp 4606 83
= 112 277
imp 4608 83
all 4609
imp 4610 83
= 3687 5
imp 4612 83
all 4613
imp 4614 83
= 8 728
imp 4616 83
all 4617
imp 4618 83
imp 4619 2695
imp 4615 4620
spec 213 126 894
spec 4621 17 4622
= 528 167
imp 4624 83
all 4625
imp 4626 83
* 6 111
+ 4628 17
= 4629 1206
+ 58 126
= 4631 1206
= 8 126
imp 4633 83
all 4634
imp 4635 83
imp 4632 4636
imp 4630 4637
imp 4627 4638
= 507 350
imp 4640 83
all 4641
imp 4642 83
* 167 5
+ 4644 111
= 4645 2418
* 167 1
+ 4647 277
= 4648 2418
imp 4649 203
imp 4646 4650
imp 4643 4651
all 4652
= 2656 506
imp 4654 83
all 4655
imp 4656 83
* 350 5
+ 4658 126
= 4659 2728
+ 355 17
= 4661 2728
imp 4662 203
imp 4660 4663
imp 4657 4664
all 4665
all 4666
= 514 2753
= 517 2753
imp 4669 203
imp 4668 4670
imp 512 4671
all 4672
all 4673
all 4674
v n11
= 514 4676
= 517 4676
imp 4678 203
imp 4677 4679
imp 512 4680
all 4681
all 4682
all 4683
all 4684
spec 526 728 894
spec 4685 1 4686
spec 4675 5 4687
spec 4667 111 4688
spec 4653 17 4689
spec 4639 126 4690
mp 172 4691 894
mp 4604 4692 894
mp 4598 4693 894
mp 4180 4623 4694
= 2656 167
imp 4696 83
all 4697
imp 4698 83
* 6 277
+ 4700 126
= 4701 1206
+ 58 17
= 4703 1206
imp 4704 4619
imp 4702 4705
imp 4699 4706
= 2679 350
imp 4708 83
all 4709
imp 4710 83
+ 4644 277
= 4712 2418
+ 4647 111
= 4714 2418
imp 4715 203
imp 4713 4716
imp 4711 4717
all 4718
s 1206
+ 4720 1
= 4721 506
imp 4722 83
all 4723
imp 4724 83
+ 4658 728
= 4726 2728
imp 4727 4663
imp 4725 4728
all 4729
all 4730
spec 4675 111 4687
spec 4731 5 4732
spec 4719 126 4733
spec 4707 17 4734
mp 4595 4735 894
mp 4598 4736 894
mp 4604 4737 894
mp 4611 4695 4738
mp 4588 894 4739
+ 4596 5
= 4597 4741
= 1263 42
imp 4743 4588
= 1355 13
imp 4745 4495
all 4746
spec 46 111 894
spec 4747 5 4748
spec 4744 4596 4749
= 4701 1
= 1206 1
= 4629 4703
refl 126
law 4754
subst 2108 126 17 4739 4755
refl 4603
law 4757
subst 4753 17 126 4756 4758
= 1 4629
subst 4760 4603 728 894 4758
subst 4752 4603 4741 4759 4761
subst 4751 728 4741 4762 894
mp 4742 4750 4763
mp 548 4740 4764
intro 4765
intro 4766
mp 4604 894 894
intro 4768
intro 4769
mp 4606 894 4770
intro 4771
dne 4772
mp 4604 4767 4773
intro 4774
mp 172 894 894
intro 4776
intro 4777
mp 4606 894 4778
intro 4779
dne 4780
mp 172 4775 4781
intro 4782
+ 4348 17
= 4784 1206
imp 4785 83
imp 3444 4786
imp 4787 83
subst 4788 277 192 894 894
mp 4607 4783 4789
intro 4790
mp 4598 894 894
intro 4792
intro 4793
mp 4600 894 4794
intro 4795
dne 4796
mp 4598 4791 4797
intro 4798
mp 4595 894 894
intro 4800
intro 4801
mp 4600 894 4802
intro 4803
dne 4804
mp 4595 4799 4805
intro 4806
= 2656 5
imp 4808 83
all 4809
imp 4810 83
+ 1235 126
= 4812 1206
imp 4813 83
imp 4811 4814
imp 4815 83
subst 4816 277 192 894 894
mp 4601 4807 4817
mp 4591 894 4818
intro 4819
gen 4820
mp 4577 4587 4821
intro 4822
dne 4823
intro 4824
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
gen 4830
gen 4831
mp 560 4574 4832
intro 4833
* 508 17
+ 4835 126
s 4836
+ 4837 1
= 4838 4836
imp 4839 83
all 4840
imp 4841 83
spec 180 514 894
* 508 5
+ 4844 111
+ 4845 1
= 4846 4836
imp 4847 83
all 4848
imp 4849 83
= 4838 4845
imp 4851 83
all 4852
imp 4853 83
* 2678 111
+ 4855 277
s 4856
+ 4857 1
* 2678 17
+ 4859 126
= 4858 4860
imp 4861 83
all 4862
imp 4863 83
+ 4860 1
= 4865 5
imp 4866 83
all 4867
imp 4868 83
= 4858 5
imp 4870 83
all 4871
imp 4872 83
imp 4869 4873
imp 4864 4874
* 4720 126
+ 4876 728
s 4877
+ 4878 1
= 4879 17
imp 4880 83
all 4881
imp 4882 83
= 4879 5
imp 4884 83
all 4885
imp 4886 83
imp 107 4887
imp 4883 4888
all 4889
s 514
spec 124 4891 894
spec 4890 517 4892
spec 4875 514 4893
+ 4835 508
+ 4895 1
= 4896 4845
imp 4897 83
all 4898
imp 4899 83
= 4838 4895
imp 4901 83
all 4902
imp 4903 83
+ 4855 2678
= 4858 4905
imp 4906 83
all 4907
imp 4908 83
+ 4905 1
= 4910 5
imp 4911 83
all 4912
imp 4913 83
imp 4914 4873
imp 4909 4915
+ 513 506
spec 4890 4917 4892
spec 4916 517 4918
+ 4835 506
+ 4920 1
= 4921 4895
imp 4922 83
all 4923
imp 4924 83
= 4838 4920
imp 4926 83
all 4927
imp 4928 83
+ 4855 508
= 4858 4930
imp 4931 83
all 4932
imp 4933 83
+ 4930 1
= 4935 5
imp 4936 83
all 4937
imp 4938 83
imp 4939 4873
imp 4934 4940
+ 513 350
spec 4890 4942 4892
spec 4941 4917 4943
= 4891 4942
= 4837 1
imp 4946 4873
spec 109 4891 894
spec 4947 4942 4948
= 1 4920
addS 513 111
law 4951
refl 4942
law 4953
subst 4950 4942 4891 4952 4954
mp 4945 4949 4955
mp 4929 4944 4956
+ 4835 1
= 4958 4835
imp 4959 83
all 4960
imp 4961 83
+ 4855 1
= 4963 4855
imp 4964 83
all 4965
imp 4966 83
+ 4855 5
= 4935 4968
imp 4969 83
all 4970
imp 4971 83
imp 4811 4972
imp 4967 4973
+ 4876 1
= 4975 4876
imp 4976 83
all 4977
imp 4978 83
+ 4876 17
+ 4980 1
+ 4876 5
= 4981 4982
imp 4983 83
all 4984
imp 4985 83
imp 107 4986
imp 4979 4987
all 4988
s 2418
* 4990 277
+ 4991 1
= 4992 111
imp 4993 83
all 4994
imp 4995 83
+ 4991 17
+ 4997 1
= 4998 134
imp 4999 83
all 5000
imp 5001 83
imp 107 5002
imp 4996 5003
all 5004
all 5005
spec 143 513 894
spec 5006 513 5007
spec 4989 350 5008
spec 4974 506 5009
spec 91 513 894
mp 4962 5010 5011
mp 512 5012 894
mp 4925 4957 5013
mp 4904 4919 5014
+ 4844 1
= 5016 4845
imp 5017 83
all 5018
imp 5019 83
= 4896 4844
imp 5021 83
all 5022
imp 5023 83
= 4910 4859
imp 5025 83
all 5026
imp 5027 83
+ 4859 1
= 5029 5
imp 5030 83
all 5031
imp 5032 83
imp 5033 4914
imp 5028 5034
+ 4876 4720
+ 5036 1
= 5037 17
imp 5038 83
all 5039
imp 5040 83
= 5037 5
imp 5042 83
all 5043
imp 5044 83
imp 107 5045
imp 5041 5046
all 5047
spec 124 4917 894
spec 5048 516 5049
spec 5035 517 5050
* 508 167
+ 5052 1
= 5053 4844
imp 5054 83
all 5055
imp 5056 83
= 4896 5052
imp 5058 83
all 5059
imp 5060 83
* 2678 350
= 4910 5062
imp 5063 83
all 5064
imp 5065 83
+ 5062 1
= 5067 5
imp 5068 83
all 5069
imp 5070 83
imp 5071 4914
imp 5066 5072
* 506 6
spec 5048 5074 5049
spec 5073 516 5075
= 4917 5074
= 4895 1
imp 5078 4914
spec 109 4917 894
spec 5079 5074 5080
= 1 5052
mulS 506 5
law 5083
refl 5074
law 5085
subst 5082 5074 4917 5084 5086
mp 5077 5081 5087
mp 5061 5076 5088
= 2656 508
imp 5090 83
all 5091
imp 5092 83
= 2679 2678
imp 5094 83
all 5095
imp 5096 83
* 2678 5
= 5067 5098
imp 5099 83
all 5100
imp 5101 83
imp 3444 5102
imp 5097 5103
= 4721 4720
imp 5105 83
all 5106
imp 5107 83
* 4720 17
+ 5109 1
* 4720 5
= 5110 5111
imp 5112 83
all 5113
imp 5114 83
imp 107 5115
imp 5108 5116
all 5117
+ 4990 1
= 5119 111
imp 5120 83
all 5121
imp 5122 83
* 4990 17
+ 5124 1
= 5125 147
imp 5126 83
all 5127
imp 5128 83
imp 107 5129
imp 5123 5130
all 5131
all 5132
spec 156 506 894
spec 5133 506 5134
spec 5118 6 5135
spec 5104 1 5136
spec 91 506 894
mp 5093 5137 5138
mp 185 5139 894
mp 5057 5089 5140
mp 5024 5051 5141
= 517 517
spec 5018 17 894
refl 517
law 5145
mp 5143 5144 5146
intro 5147
mp 5020 5142 5148
mp 4900 5015 5149
mp 4854 4894 5150
= 517 514
= 4845 1
imp 5153 4869
spec 109 517 894
spec 5154 514 5155
= 1 4836
refl 514
law 5158
subst 5157 514 277 894 5159
subst 5153 277 514 5160 894
mp 5152 5156 5161
mp 4850 5151 5162
mp 4842 4843 5163
intro 5164
imp 203 83
spec 504 1 894
spec 503 5 5167
mp 5166 5168 894
mp 185 5165 5169
intro 5170
dne 5171
intro 5172
intro 5173
intro 5174
gen 5175
gen 5176
gen 5177
gen 5178
gen 5179
gen 5180
mp 527 4834 5181
intro 5182
imp 443 83
spec 209 1 894
spec 208 5 5185
imp 3572 3409
spec 205 5 894
spec 5187 1 5188
mp 199 5189 894
mp 203 5186 5190
spec 4150 1 4151
subst 443 1 5 894 1936
mp 103 5192 5193
mp 107 894 5194
intro 5195
mp 5184 5191 5196
intro 5197
gen 5198
gen 5199
mp 505 5183 5200
intro 5201
= 373 126
imp 5203 83
imp 372 5204
imp 5205 83
imp 5206 83
all 5207
imp 5208 83
imp 5209 83
all 5210
imp 5211 83
imp 342 5212
spec 385 5 894
spec 5213 1 5214
mp 342 5215 4089
imp 4215 83
imp 547 83
all 5218
imp 5219 83
imp 2274 5220
imp 5221 83
imp 2270 5222
imp 5223 83
imp 5224 83
all 5225
imp 5226 83
spec 5225 5 894
imp 480 4394
imp 547 4292
all 5230
imp 4404 4318
all 5232
all 5233
spec 491 111 894
spec 5234 17 5235
spec 5231 5 5236
spec 5229 1 5237
mp 377 5238 894
mp 487 5228 5239
intro 5240
mp 5227 894 5241
intro 5242
gen 5243
mp 379 894 5244
intro 5245
dne 5246
mp 5217 894 5247
intro 5248
gen 5249
mp 382 5216 5250
intro 5251
dne 5252
mp 500 894 5253
intro 5254
imp 190 2546
+ 2601 1
= 5257 17
imp 5258 83
imp 421 5259
imp 5260 83
imp 5261 83
all 5262
imp 5263 83
imp 342 5264
imp 5265 83
imp 5256 5266
imp 5267 83
spec 498 0 894
mp 5256 894 2598
spec 1912 1 1913
mp 342 5271 894
mp 1910 5272 3793
intro 5273
dne 5274
intro 5275
mp 5265 5270 5276
intro 5277
mp 5268 5269 5278
intro 5279
mp 500 894 5280
intro 5281
mp 191 5255 5282
intro 5283
dne 5284
gen 5285
gen 5286
mp 502 5202 5287
intro 5288
spec 1912 17 1913
= 338 167
imp 5291 83
all 5292
imp 5293 83
imp 185 342
imp 5294 5295
spec 2160 192 2161
spec 5296 17 5297
spec 2168 1 2169
mp 96 5299 4084
mp 348 5298 5300
mp 372 894 894
intro 5302
intro 5303
mp 376 894 5304
intro 5305
dne 5306
mp 372 5301 5307
mp 393 5290 5308
refl 17
law 5310
subst 388 17 0 894 5311
mp 2873 5309 5312
intro 5313
dne 5314
intro 5315
mp 470 894 5316
spec 481 1 894
mp 377 5318 894
intro 5319
intro 5320
mp 484 5317 5321
intro 5322
intro 5323
gen 5324
gen 5325
gen 5326
gen 5327
mp 492 5289 5328
intro 5329
= 8 51
imp 5331 83
all 5332
imp 5333 83
spec 213 1 894
spec 212 51 5335
spec 440 1 894
spec 439 51 5337
mp 461 894 894
intro 5339
intro 5340
mp 463 894 5341
intro 5342
dne 5343
spec 348 51 894
mp 448 5344 5345
mp 452 894 894
intro 5347
intro 5348
mp 459 5346 5349
intro 5350
dne 5351
mp 452 5338 5352
mp 5334 5336 5353
mp 342 5354 4089
intro 5355
intro 5356
gen 5357
gen 5358
mp 469 5330 5359
intro 5360
+ 17 51
+ 5362 1
+ 5 51
= 5363 5364
imp 5365 83
all 5366
imp 5367 83
= 1274 18
imp 5369 83
all 5370
imp 5371 83
imp 5372 3602
all 5373
spec 165 5 894
spec 5374 1 5375
spec 163 51 5376
= 168 5364
imp 5378 83
all 5379
imp 5380 83
= 5363 167
imp 5382 83
all 5383
imp 5384 83
+ 111 51
+ 5386 1
= 5387 350
imp 5388 83
all 5389
imp 5390 83
= 5387 5
imp 5392 83
all 5393
imp 5394 83
imp 3444 5395
imp 5391 5396
+ 1 51
+ 126 51
+ 5399 1
= 5400 17
imp 5401 83
all 5402
imp 5403 83
= 5400 5
imp 5405 83
all 5406
imp 5407 83
imp 107 5408
imp 5404 5409
all 5410
spec 124 5364 894
spec 5411 6 5412
spec 5397 5398 5413
= 5364 6
= 5362 1
imp 5416 5395
spec 109 5364 894
spec 5417 6 5418
+ 51 5
= 1 167
= 167 1
spec 3458 51 4357
= 1 5362
s 3888
s 3324
= 5426 192
refl 5425
law 5428
subst 5427 3888 5 3891 5429
addS 5 0
law 5431
subst 5416 5425 6 5430 5432
refl 5364
law 5434
subst 5424 5364 6 5433 5435
subst 5422 5364 5420 5423 5436
refl 6
law 5438
subst 5421 6 5420 5437 5439
subst 5416 5420 6 5440 5423
mp 5415 5419 5441
mp 5385 5414 5442
= 7 5364
imp 5444 83
all 5445
imp 5446 83
imp 185 3444
imp 4627 5448
spec 3453 192 3454
spec 5449 5398 5450
mp 172 5451 894
= 192 5398
= 6 1
imp 5454 185
spec 109 192 894
spec 5455 5398 5456
= 1 5364
spec 15 1 894
spec 14 51 5459
refl 5398
law 5461
subst 5458 5398 338 5460 5462
= 5364 1
s 2611
= 5425 192
add0 1
law 5467
refl 5465
law 5469
subst 5466 2611 1 5468 5470
addS 1 0
law 5472
subst 5464 5465 192 5471 5473
subst 5458 5398 192 5474 5462
subst 5454 5398 338 5460 5475
subst 5454 338 5398 5463 5476
mp 5453 5457 5477
mp 5447 5452 5478
mp 5381 5443 5479
mp 5368 5377 5480
intro 5481
gen 5482
gen 5483
mp 441 5361 5484
intro 5485
imp 405 83
all 5487
imp 5488 83
imp 4278 83
all 5490
imp 5491 83
spec 5490 1 894
imp 480 4278
imp 547 4304
all 5495
imp 4404 4331
all 5497
all 5498
spec 409 111 894
spec 5499 17 5500
spec 5496 5 5501
spec 5494 1 5502
mp 377 5503 894
mp 405 5493 5504
intro 5505
mp 5492 894 5506
intro 5507
gen 5508
mp 379 894 5509
intro 5510
dne 5511
mp 5489 894 5512
intro 5513
gen 5514
mp 382 5216 5515
intro 5516
dne 5517
mp 436 894 5518
intro 5519
= 5 5
imp 190 5521
+ 59 17
= 5523 17
imp 5524 83
all 5525
imp 5526 83
imp 5527 83
imp 185 5528
imp 5529 83
imp 342 5530
imp 5531 83
imp 5522 5532
imp 5533 83
spec 434 5 894
intro 3304
mp 5522 894 5536
mp 5531 5537 5276
intro 5538
mp 5534 5535 5539
intro 5540
mp 436 894 5541
intro 5542
mp 191 5520 5543
intro 5544
dne 5545
gen 5546
gen 5547
mp 438 5486 5548
intro 5549
mp 389 894 5316
mp 372 894 5307
spec 396 5 894
mp 376 894 4419
intro 5554
dne 5555
mp 374 5553 5556
intro 5557
mp 398 5552 5558
intro 5559
intro 5560
mp 402 5551 5561
intro 5562
intro 5563
gen 5564
gen 5565
gen 5566
gen 5567
mp 410 5550 5568
intro 5569
spec 343 1 894
mp 342 5571 894
imp 4209 83
all 5573
imp 5574 83
imp 4222 83
all 5576
imp 5577 83
subst 412 5 192 894 3304
= 7 167
imp 5580 83
all 5581
imp 5582 83
+ 4647 5
= 5584 126
imp 5585 83
all 5586
imp 5587 83
imp 5588 83
imp 5583 5589
imp 5590 83
imp 5591 83
all 5592
spec 367 1 894
spec 366 17 5594
= 7 506
imp 5596 83
all 5597
imp 5598 83
+ 4658 1
= 5600 277
imp 5601 83
imp 5599 5602
imp 5603 83
imp 5604 83
all 5605
imp 5606 83
imp 5607 83
all 5608
imp 5609 83
= 7 508
imp 5611 83
all 5612
imp 5613 83
+ 513 1
= 5615 728
imp 5616 83
imp 5614 5617
imp 5618 83
imp 5619 83
all 5620
imp 5621 83
imp 5622 83
all 5623
imp 5624 83
spec 5623 1 894
= 168 350
imp 5627 83
all 5628
imp 5629 83
imp 5630 5586
imp 5631 83
spec 5605 5 894
mp 5630 894 894
mp 5585 5634 894
intro 5635
mp 5632 5633 5636
intro 5637
mp 5607 5626 5638
intro 5639
mp 5625 894 5640
intro 5641
gen 5642
mp 5587 894 5643
intro 5644
dne 5645
intro 5646
mp 5588 894 894
intro 5648
intro 5649
mp 5590 894 5650
intro 5651
dne 5652
mp 5588 5647 5653
intro 5654
mp 5583 894 894
intro 5656
intro 5657
mp 5590 894 5658
intro 5659
dne 5660
mp 5583 5655 5661
intro 5662
mp 5591 5663 894
mp 5610 894 5664
intro 5665
gen 5666
mp 5593 5595 5667
intro 5668
dne 5669
subst 5578 192 5 5579 5670
mp 5575 894 5671
intro 5672
gen 5673
mp 195 5572 5674
intro 5675
dne 5676
intro 5677
gen 5678
gen 5679
mp 386 5570 5680
intro 5681
= 356 167
imp 5683 83
all 5684
imp 5685 83
imp 5686 83
imp 354 5687
imp 5688 83
imp 5689 83
all 5690
imp 5691 83
imp 366 5692
all 5693
= 5584 0
imp 5695 83
all 5696
imp 5697 83
imp 5698 83
imp 5583 5699
imp 5700 83
imp 5701 83
all 5702
imp 5703 83
ind 366
+ 58 0
= 5706 0
imp 5707 83
all 5708
imp 5709 83
imp 5710 83
imp 348 5711
imp 5712 83
spec 5702 0 894
spec 348 1 894
mp 348 894 5715
* 192 0
+ 5717 0
= 5718 0
spec 5708 0 894
* 6 0
+ 5721 0
= 5722 1
mul0 192
law 5724
add0 5717
law 5726
subst 5723 5717 0 5725 5727
mp 5719 5720 5728
intro 5729
mp 5710 5716 5730
intro 5731
mp 5713 5714 5732
intro 5733
mp 5704 5705 5734
+ 516 5
= 5736 350
imp 5737 83
all 5738
imp 5739 83
imp 5740 83
imp 5599 5741
imp 5742 83
imp 5743 83
all 5744
imp 5745 83
mp 360 894 894
intro 5747
intro 5748
mp 362 894 5749
intro 5750
dne 5751
* 508 1
+ 5753 5
= 5754 506
imp 5755 83
all 5756
imp 5757 83
imp 5758 83
imp 5614 5759
imp 5760 83
imp 5761 83
all 5762
imp 5763 83
= 6 350
imp 5765 83
s 167
+ 5767 1
= 5768 506
imp 5769 83
all 5770
imp 5771 83
+ 516 167
= 5773 350
imp 5774 83
all 5775
imp 5776 83
imp 5777 83
imp 5772 5778
imp 5779 83
spec 5762 6 894
= 168 506
imp 5782 83
all 5783
imp 5784 83
imp 5422 83
s 350
+ 5787 1
= 5788 5
imp 5789 83
all 5790
imp 5791 83
imp 5786 5792
imp 3444 5793
spec 209 6 894
spec 5794 350 5795
mp 5785 5796 894
mp 5766 5797 894
mp 5772 894 5798
+ 355 6
= 5800 167
spec 5775 1 894
+ 513 167
= 5803 1
s 356
+ 513 17
s 5806
= 5807 192
refl 5805
law 5809
subst 5808 356 17 894 5810
addS 355 5
law 5812
subst 5804 5805 167 5811 5813
mp 5801 5802 5814
intro 5815
mp 5777 5799 5816
intro 5817
mp 5780 5781 5818
intro 5819
mp 5764 894 5820
intro 5821
+ 516 0
= 5823 350
imp 5824 83
all 5825
imp 5826 83
imp 5827 83
imp 2151 5828
imp 5829 83
spec 5762 0 894
spec 348 111 894
mp 2151 894 5832
* 350 192
+ 5834 0
= 5835 167
spec 5825 192 894
+ 5074 0
= 5838 1
+ 355 350
= 4917 1
+ 64 1
+ 64 167
= 5842 5843
= 1 506
subst 5421 6 350 894 5439
refl 350
law 5847
subst 5845 350 6 5846 5848
+ 58 6
refl 5850
law 5851
subst 5844 6 350 5849 5852
subst 5841 5800 167 5814 5853
mulS 350 1
law 5855
add0 5834
law 5857
subst 5839 5834 5840 5856 5858
subst 5839 5840 167 5854 5859
mp 5836 5837 5860
intro 5861
mp 5827 5833 5862
intro 5863
mp 5830 5831 5864
intro 5865
mp 5764 894 5866
intro 5867
mp 5766 5822 5868
intro 5869
dne 5870
mp 5764 894 5871
intro 5872
gen 5873
mp 359 5752 5874
intro 5875
dne 5876
intro 5877
mp 354 894 894
intro 5879
intro 5880
mp 362 894 5881
intro 5882
dne 5883
mp 354 5878 5884
mp 5746 894 5885
intro 5886
gen 5887
mp 365 894 5888
intro 5889
dne 5890
intro 5891
gen 5892
mp 5694 5735 5893
gen 5894
mp 368 5682 5895
intro 5896
gen 5300
mp 349 5897 5898
intro 5899
spec 197 1 894
mp 191 5901 5274
intro 5902
gen 5903
mp 344 5900 5904
intro 5905
= 312 2201
imp 5907 83
all 5908
imp 5909 83
imp 5910 83
all 5911
imp 5912 83
+ 17 4246
= 5914 262
imp 5915 83
all 5916
imp 5917 83
spec 5911 0 894
= 3386 1954
spec 5916 1 894
= 5914 1
+ 0 147
= 1 5923
= 5923 1
+ 0 4344
spec 3 4344 894
= 5923 2
refl 1954
law 5929
subst 5928 70 4344 4351 5930
subst 5925 5926 4344 5927 5931
subst 5924 1954 4344 5932 5930
subst 4092 4344 1954 5933 4351
subst 549 70 1954 5934 4107
= 5914 25
refl 3386
law 5937
subst 5936 2605 0 4100 5938
subst 5922 3888 5 3891 5939
subst 5922 5 1954 5935 5940
mp 5920 5921 5941
intro 5942
mp 5918 5919 5943
intro 5944
mp 5913 894 5945
intro 5946
gen 5947
mp 272 894 5948
intro 5949
dne 5950
intro 5951
gen 5952
gen 5953
mp 337 5906 5954
intro 5955
= 289 3480
imp 5957 83
all 5958
imp 5959 83
imp 5960 83
all 5961
imp 5962 83
= 1232 2954
imp 5964 83
all 5965
imp 5966 83
imp 5967 83
all 5968
imp 5969 83
spec 5968 1 894
= 314 312
spec 5958 5 894
+ 126 2661
= 1 5974
refl 312
law 5976
subst 5975 312 314 894 5977
mp 5972 5973 5978
intro 5979
mp 5960 5971 5980
intro 5981
mp 5970 894 5982
intro 5983
gen 5984
mp 317 894 5985
intro 5986
dne 5987
mp 5963 894 5988
intro 5989
gen 5990
mp 320 894 5991
intro 5992
dne 5993
intro 5994
gen 5995
gen 5996
gen 5997
mp 334 5956 5998
intro 5999
= 3057 2420
imp 6001 83
all 6002
imp 6003 83
imp 6004 83
all 6005
+ 277 2478
= 3067 6007
imp 6008 83
all 6009
imp 6010 83
imp 6011 83
all 6012
imp 6013 83
+ 2418 2997
+ 728 2999
= 6015 6016
imp 6017 83
all 6018
imp 6019 83
imp 6020 83
all 6021
imp 6022 83
* 2418 132
+ 1206 6024
= 6025 6007
imp 6026 83
all 6027
imp 6028 83
spec 6021 134 894
* 1206 134
+ 728 6031
* 1206 25
+ 126 6033
= 6032 6034
spec 6027 25 894
= 6025 1
+ 1472 1207
* 2418 126
+ 1206 6039
* 2418 17
+ 6040 6041
= 6042 1
* 1206 17
+ 277 6044
+ 6045 1207
+ 728 2733
+ 6047 6041
= 6048 1
+ 3057 6044
+ 728 6041
+ 6051 2733
= 6052 1
+ 2420 6044
+ 2477 2733
= 6055 1
* 1 1206
+ 1313 126
+ 6057 6058
* 2418 134
+ 277 6060
= 1 6061
= 6061 1
+ 6057 1313
+ 126 6064
* 5 2418
* 111 2418
+ 6066 6067
+ 277 6068
= 6069 1
+ 126 1313
+ 6057 6071
+ 277 6067
+ 6066 6073
+ 6066 1
= 6074 6075
spec 1356 1313 1357
refl 6072
law 6078
subst 6076 6071 6058 6077 6079
+ 277 6075
+ 6066 1354
= 6081 6082
+ 728 8
+ 5 3687
= 6084 6085
all 6086
spec 34 126 894
spec 6087 6057 6088
spec 6083 1313 6089
subst 6070 6072 6059 6080 6090
= 6061 1354
= 6060 1
* 1206 42
* 2418 645
= 6095 1
+ 1209 6044
+ 2476 2733
= 6098 1
+ 6057 6044
+ 6066 2733
= 6101 6075
* 1 2418
= 2478 6103
spec 66 1206 894
spec 6104 17 6105
refl 6100
law 6107
subst 6102 6044 1313 6106 6108
+ 1 2733
= 6098 6110
spec 6104 1 6105
refl 6097
law 6113
subst 6111 1209 6057 6112 6114
subst 6099 6100 6064 6109 6115
* 2418 8
+ 2476 2478
= 6117 6118
* 2728 8
+ 2997 2999
= 6120 6121
all 6122
spec 74 1206 894
spec 6123 1 6124
spec 6119 17 6125
subst 6096 6097 6064 6116 6126
= 6060 2478
refl 6033
law 6129
subst 6128 25 42 3462 6130
subst 6093 6094 6064 6127 6131
refl 6034
law 6133
subst 6092 6033 6064 6132 6134
subst 6063 6065 6059 6091 6135
subst 6062 6034 6059 6136 6134
+ 6057 126
+ 6138 1313
+ 6066 277
+ 6140 6067
= 6141 1
+ 6140 1
= 6143 6082
* 17 2728
+ 6145 5
+ 6146 1
+ 6145 8
= 6147 6148
all 6149
spec 23 6057 894
spec 6150 126 6151
spec 6144 1313 6152
subst 6142 6072 6059 6080 6153
+ 6138 6044
+ 6140 2733
= 6156 6143
refl 6155
law 6158
subst 6157 6044 1313 6106 6159
= 6055 6110
= 2477 1
+ 126 6057
spec 1356 6057 1357
= 2477 1354
refl 2420
law 6166
subst 6165 1209 6057 6112 6167
subst 6162 6163 6138 6164 6168
refl 6054
law 6170
subst 6161 2420 6138 6169 6171
subst 6056 6155 6139 6160 6172
subst 6056 6139 6059 6154 6173
subst 6056 6059 6034 6137 6174
= 6052 6110
refl 6050
law 6177
subst 6176 3057 2420 894 6178
subst 6053 6054 6034 6175 6179
* 5 1206
+ 1313 277
+ 6181 6182
= 1 6052
+ 6181 277
+ 6185 1313
* 17 2418
+ 6187 728
+ 6188 6067
= 6189 1
+ 277 1313
+ 6181 6191
+ 728 6067
+ 6187 6193
+ 6187 1
= 6194 6195
+ 1 728
= 3687 6197
spec 15 277 894
spec 6198 1313 6199
refl 6192
law 6201
subst 6196 6191 6182 6200 6202
+ 6188 1
+ 6187 3687
= 6204 6205
* 111 2728
+ 6207 5
+ 6208 1
+ 6207 8
= 6209 6210
all 6211
spec 23 6181 894
spec 6212 277 6213
spec 6206 1313 6214
subst 6190 6192 6183 6203 6215
+ 6185 6044
+ 6188 2733
= 6218 6204
refl 6217
law 6220
subst 6219 6044 1313 6106 6221
= 6051 1
+ 277 6181
spec 6198 6181 6199
= 6051 3687
spec 6104 5 6105
refl 3057
law 6228
subst 6226 1207 6181 6227 6229
subst 6223 6224 6185 6225 6230
subst 6176 3057 6185 6231 6178
subst 6053 6217 6186 6222 6232
subst 6053 6186 6183 6216 6233
subst 6184 6050 6183 6234 6178
+ 6182 6181
+ 6067 728
+ 6237 6187
= 6238 1
+ 1313 6185
+ 6067 6195
+ 6067 1
+ 6187 6242
= 6241 6243
* 126 2728
+ 6245 8
+ 6245 1
+ 5 6247
= 6246 6248
all 6249
spec 34 1313 894
spec 6250 6181 6251
spec 6244 277 6252
+ 1313 6224
+ 728 6187
+ 6067 6255
= 6256 6242
refl 6254
law 6258
subst 6257 6224 6185 6225 6259
+ 6237 1
+ 6067 3687
= 6261 6262
+ 6245 5
+ 6264 1
= 6265 6246
all 6266
spec 23 1313 894
spec 6267 277 6268
spec 6263 6181 6269
subst 6239 6254 6240 6260 6270
subst 6239 6240 6183 6253 6271
+ 6182 1207
+ 6237 6041
= 6274 6261
refl 6273
law 6276
subst 6275 1207 6181 6227 6277
+ 1 6041
= 6048 6279
= 6047 1
= 6047 3687
refl 6045
law 6283
subst 6282 6044 1313 6106 6284
subst 6281 6191 6182 6200 6285
refl 6046
law 6287
subst 6280 6045 6182 6286 6288
subst 6049 6273 6236 6278 6289
subst 6049 6236 6183 6272 6290
subst 6049 6183 6050 6235 6291
subst 6049 6050 6034 6180 6292
= 6042 6279
refl 6038
law 6295
subst 6294 1472 6045 894 6296
subst 6043 6046 6034 6293 6297
+ 1365 728
+ 6181 6299
= 1 6042
+ 6299 6181
* 126 2418
+ 6303 1206
+ 6304 6187
= 6305 1
+ 6181 728
+ 1365 6307
+ 6303 6195
+ 6303 1
+ 6187 6310
= 6309 6311
* 277 2728
+ 6313 8
+ 6313 1
+ 5 6315
= 6314 6316
all 6317
spec 34 1365 894
spec 6318 6181 6319
spec 6312 728 6320
+ 728 6181
+ 1365 6322
+ 1206 6187
+ 6303 6324
= 6325 6310
+ 1206 1
+ 1 1206
= 6327 6328
spec 15 728 894
spec 6329 6181 6330
refl 6323
law 6332
subst 6326 6322 6307 6331 6333
+ 6304 1
+ 6303 6327
= 6335 6336
+ 6313 5
+ 6338 1
= 6339 6314
all 6340
spec 23 1365 894
spec 6341 728 6342
spec 6337 6181 6343
subst 6306 6323 6308 6334 6344
subst 6306 6308 6300 6321 6345
+ 6299 1207
+ 6304 6041
= 6348 6335
refl 6347
law 6350
subst 6349 1207 6181 6227 6351
= 6040 1
+ 728 1365
spec 6329 1365 6330
= 6040 6327
spec 6104 111 6105
refl 1472
law 6358
subst 6356 1471 1365 6357 6359
subst 6353 6354 6299 6355 6360
subst 6294 1472 6299 6361 6296
subst 6043 6347 6302 6352 6362
subst 6043 6302 6300 6346 6363
subst 6301 6038 6300 6364 6296
+ 6181 1365
+ 728 6366
+ 6187 6303
+ 1206 6368
= 6369 1
+ 6181 6354
+ 1206 6303
+ 6187 6372
= 6373 6195
refl 6371
law 6375
subst 6374 6354 6299 6355 6376
+ 1206 6195
+ 6187 6327
= 6378 6379
+ 2418 8
+ 2418 1
+ 5 6382
= 6381 6383
all 6384
spec 34 728 894
spec 6385 6181 6386
spec 6380 1365 6387
subst 6370 6371 6300 6377 6388
= 6025 6327
= 6024 1
* 1206 645
* 2418 597
= 6393 1
+ 1207 1471
+ 6041 6039
= 6396 1
+ 6181 1471
+ 6187 6039
= 6399 6195
refl 6398
law 6401
subst 6400 1471 1365 6357 6402
+ 1 6039
= 6396 6404
refl 6395
law 6406
subst 6405 1207 6181 6227 6407
subst 6397 6398 6366 6403 6408
* 2418 25
+ 6041 2478
= 6410 6411
spec 6123 5 6124
spec 6412 111 6413
subst 6394 6395 6366 6409 6414
= 6024 2478
spec 1264 5 1265
refl 6031
law 6418
subst 6416 134 645 6417 6419
subst 6391 6392 6366 6415 6420
refl 6032
law 6422
subst 6390 6031 6366 6421 6423
subst 6037 6367 6300 6389 6424
subst 6037 6300 6038 6365 6425
subst 6037 6038 6034 6298 6426
mp 6035 6036 6427
intro 6428
mp 6029 6030 6429
intro 6430
mp 6023 894 6431
intro 6432
gen 6433
mp 6003 894 6434
intro 6435
dne 6436
mp 6014 894 6437
intro 6438
gen 6439
mp 6006 894 6440
intro 6441
dne 6442
mp 3286 894 6443
intro 6444
gen 6445
mp 284 894 6446
intro 6447
dne 6448
mp 3279 894 6449
intro 6450
gen 6451
mp 287 894 6452
intro 6453
dne 6454
intro 6455
intro 6456
gen 6457
gen 6458
gen 6459
gen 6460
mp 310 6000 6461
intro 6462
= 313 111
imp 6464 83
all 6465
imp 6466 83
+ 111 145
= 313 6468
imp 6469 83
all 6470
imp 6471 83
= 313 145
imp 6473 83
all 6474
imp 6475 83
= 280 1273
imp 6477 83
all 6478
imp 6479 83
= 280 126
imp 6481 83
all 6482
imp 6483 83
imp 6480 6484
imp 3711 6485
= 731 18
imp 6487 83
all 6488
imp 6489 83
= 731 17
imp 6491 83
all 6492
imp 6493 83
imp 6490 6494
imp 3752 6495
all 6496
spec 259 111 894
spec 6497 17 6498
spec 6486 147 6499
= 147 147
spec 6474 5 894
refl 147
law 6503
mp 6501 6502 6504
intro 6505
mp 6476 6500 6506
= 238 261
spec 6470 1 894
= 311 1
= 1 6468
refl 261
law 6512
subst 6511 261 262 894 6513
+ 0 311
= 1 6515
= 6515 1
+ 0 4348
spec 3 4348 894
= 6515 2
* 1 126
= 313 6521
spec 66 111 894
spec 6522 1 6523
refl 262
law 6525
subst 6520 238 4348 6524 6526
subst 6517 6518 4348 6519 6527
subst 6516 262 4348 6528 6526
subst 6510 4348 262 6529 6524
subst 6510 262 261 6514 6530
mp 6508 6509 6531
intro 6532
mp 6472 6507 6533
mp 6467 894 6534
intro 6535
gen 6536
mp 265 894 6537
intro 6538
dne 6539
mp 242 894 6540
intro 6541
gen 6542
mp 268 894 6543
intro 6544
dne 6545
intro 6546
gen 6547
gen 6548
mp 276 6463 6549
intro 6550
= 238 3509
imp 6552 83
all 6553
imp 6554 83
= 313 17
imp 6556 83
all 6557
imp 6558 83
= 313 18
imp 6560 83
all 6561
imp 6562 83
imp 6563 2517
imp 6559 6564
= 280 17
imp 6566 83
all 6567
imp 6568 83
= 280 18
imp 6570 83
all 6571
imp 6572 83
imp 6573 3711
imp 6569 6574
all 6575
spec 254 17 894
spec 6576 1 6577
spec 6565 5 6578
mp 250 6579 894
spec 3458 1 4357
subst 2517 8 13 6581 894
mp 6555 6580 6582
intro 6583
intro 6584
gen 6585
gen 6586
gen 6587
mp 260 6551 6588
intro 6589
= 313 618
imp 6591 83
all 6592
= 280 111
imp 6594 83
all 6595
imp 6596 83
+ 994 1
= 6598 126
imp 6599 83
all 6600
imp 6601 83
spec 86 126 894
subst 3752 0 17 5312 6603
intro 6604
= 112 0
imp 6606 83
all 6607
imp 6608 83
spec 236 17 894
+ 0 126
= 1270 6611
imp 6612 83
all 6613
imp 6614 83
+ 0 5
= 1274 6616
imp 6617 83
all 6618
imp 6619 83
= 127 0
imp 6621 83
all 6622
imp 6623 83
imp 6620 6624
+ 3679 1
= 6626 18
imp 6627 83
all 6628
imp 6629 83
imp 6630 4069
all 6631
spec 165 17 894
spec 6632 0 6633
spec 6625 111 6634
= 6598 6611
imp 6636 83
all 6637
imp 6638 83
= 1270 994
imp 6640 83
all 6641
imp 6642 83
= 3625 1019
imp 6644 83
all 6645
imp 6646 83
+ 1019 1
= 6648 5
imp 6649 83
all 6650
imp 6651 83
imp 6652 3637
imp 6647 6653
+ 0 111
spec 3652 618 3653
spec 6654 6655 6656
= 599 618
= 1241 1
imp 6659 3637
spec 109 599 894
spec 6660 618 6661
= 1 994
refl 618
law 6664
subst 6663 618 599 1293 6665
mp 6658 6662 6666
mp 6643 6657 6667
= 127 6611
imp 6669 83
all 6670
imp 6671 83
= 6648 277
imp 6673 83
all 6674
imp 6675 83
imp 3667 6652
imp 6676 6677
+ 728 277
+ 6679 1
= 6680 17
imp 6681 83
all 6682
imp 6683 83
= 6680 5
imp 6685 83
all 6686
imp 6687 83
imp 107 6688
imp 6684 6689
all 6690
spec 124 618 894
spec 6691 111 6692
spec 6678 6655 6693
mp 6602 6694 894
= 111 6655
imp 2672 3667
spec 109 111 894
spec 6697 6655 6698
= 1 6611
spec 3 111 894
refl 6655
law 6702
subst 6700 6655 111 6701 6703
mp 6696 6699 6704
mp 6672 6695 6705
mp 6639 6668 6706
mp 6615 6635 6707
mp 6609 6610 6708
mp 387 6605 6709
intro 6710
= 2667 126
imp 6712 83
all 6713
imp 6714 83
= 6598 278
imp 6716 83
all 6717
imp 6718 83
= 6648 1218
imp 6720 83
all 6721
imp 6722 83
+ 1218 1
= 6724 5
imp 6725 83
all 6726
imp 6727 83
imp 6728 6652
imp 6723 6729
spec 6691 313 6692
spec 6730 111 6731
= 618 313
= 994 1
imp 6734 6652
spec 109 618 894
spec 6735 313 6736
= 1 278
refl 313
law 6739
subst 6738 313 618 894 6740
mp 6733 6737 6741
mp 6719 6732 6742
= 4181 126
imp 6744 83
all 6745
imp 6746 83
= 2667 2661
imp 6748 83
all 6749
imp 6750 83
= 6724 2684
imp 6752 83
all 6753
imp 6754 83
+ 2684 1
= 6756 5
imp 6757 83
all 6758
imp 6759 83
imp 6760 6728
imp 6755 6761
+ 1471 1
= 6763 17
imp 6764 83
all 6765
imp 6766 83
= 6763 5
imp 6768 83
all 6769
imp 6770 83
imp 107 6771
imp 6767 6772
all 6773
spec 124 313 894
spec 6774 311 6775
spec 6762 111 6776
= 3687 728
imp 6778 83
all 6779
imp 6780 83
= 6724 729
imp 6782 83
all 6783
imp 6784 83
imp 107 6785
imp 6781 6786
= 6327 1206
imp 6788 83
all 6789
imp 6790 83
+ 6044 1
= 6792 1207
imp 6793 83
all 6794
imp 6795 83
imp 107 6796
imp 6791 6797
all 6798
= 6382 111
imp 6800 83
all 6801
imp 6802 83
+ 6041 1
= 6804 147
imp 6805 83
all 6806
imp 6807 83
imp 107 6808
imp 6803 6809
all 6810
all 6811
spec 156 126 894
spec 6812 126 6813
spec 6799 1 6814
spec 6787 5 6815
spec 91 126 894
mp 3677 6816 6817
mp 203 6818 5190
mp 6751 6777 6819
= 311 111
= 2661 1
imp 6822 6760
spec 109 311 894
spec 6823 111 6824
mp 6821 6825 894
mp 6747 6820 6826
mp 6715 6743 6827
mp 6602 6711 6828
mp 6597 894 6829
intro 6830
= 731 126
imp 6832 83
all 6833
imp 6834 83
spec 6833 1 894
= 3480 994
= 1291 1263
= 729 126
imp 6838 6839
+ 1 6044
= 6841 13
= 6044 5
imp 6842 6843
all 6844
spec 46 280 894
spec 6845 111 6846
spec 6840 126 6847
= 730 1
+ 2661 280
+ 2684 729
= 6851 1
* 277 25
* 728 134
= 6854 1
= 6854 731
refl 6853
law 6857
subst 6856 25 5 894 6858
subst 6855 278 994 894 6859
= 1 6854
* 728 112
+ 2684 731
= 6862 6863
* 1206 8
+ 1207 1209
= 6865 6866
all 6867
spec 74 277 894
spec 6868 17 6869
spec 6864 1 6870
subst 6861 6853 6850 6871 6858
subst 6852 6853 994 6860 6872
= 730 1291
= 1 2684
refl 2661
law 6876
subst 6875 2661 126 894 6877
refl 3480
law 6879
subst 6874 126 2661 6878 6880
subst 6849 6850 994 6873 6881
mp 6837 6848 6882
mp 6594 6836 6883
intro 6884
mp 6835 894 6885
intro 6886
gen 6887
mp 106 894 6888
intro 6889
dne 6890
mp 6597 894 6891
intro 6892
mp 199 6831 6893
intro 6894
dne 6895
mp 6597 894 6896
intro 6897
gen 6898
mp 6593 894 6899
intro 6900
dne 6901
mp 6559 894 6902
intro 6903
gen 6904
mp 241 894 6905
intro 6906
dne 6907
intro 6908
intro 6909
gen 6910
gen 6911
gen 6912
mp 255 6590 6913
intro 6914
spec 212 0 5335
mp 235 6916 894
mp 96 6917 4084
intro 6918
gen 6919
mp 237 6915 6920
intro 6921
spec 1568 1 894
= 843 1
subst 412 5 215 894 3304
* 1970 1
* 1970 5
= 6927 1
+ 55 55
* 51 5
+ 6930 6930
= 6931 1
+ 1 55
+ 5 6930
= 6934 8
spec 56 1 894
refl 6933
law 6937
subst 6935 55 1 6936 6938
+ 1 6930
= 6931 6940
refl 6929
law 6942
subst 6941 55 1 6936 6943
subst 6932 6933 215 6939 6944
= 6926 6929
* 5420 1
+ 55 59
= 6947 6948
all 6949
spec 80 51 894
spec 6950 51 6951
spec 6946 1 6952
subst 6928 6929 215 6945 6953
= 843 64
refl 221
law 6956
subst 6955 220 1970 1989 6957
subst 6924 6926 215 6954 6958
subst 6924 215 5 6925 6959
mp 222 6923 6960
intro 6961
mp 1570 894 6962
intro 6963
gen 6964
mp 218 894 6965
intro 6966
dne 6967
intro 6968
mp 226 894 6969
spec 854 1 894
= 1 843
subst 6972 221 5 894 6957
subst 549 221 215 6959 6973
mp 216 6971 6974
intro 6975
mp 856 894 6976
intro 6977
gen 6978
mp 224 894 6979
intro 6980
dne 6981
intro 6982
mp 227 6970 6983
intro 6984
gen 6985
mp 231 6922 6986
intro 6987
spec 3453 1 3454
spec 3511 5 6989
imp 550 3444
imp 120 6991
spec 209 5 894
spec 6992 1 6993
mp 107 6994 894
mp 186 6995 894
mp 185 6990 6996
mp 203 6997 894
mp 3536 3537 6998
intro 6999
dne 7000
intro 7001
intro 7002
gen 7003
gen 7004
mp 214 6988 7005
intro 7006
mp 191 5901 894
= 507 111
imp 7009 83
all 7010
imp 7011 83
spec 7010 1 894
+ 506 5
= 7014 1
= 1 132
refl 134
law 7017
subst 7016 134 17 894 7018
subst 388 17 134 7019 5311
= 7014 127
+ 51 1323
+ 111 192
+ 126 6
= 1 7024
= 7024 1
+ 111 338
+ 126 5420
= 7028 1
+ 51 112
+ 51 1273
= 7031 338
spec 1264 1 1265
refl 7030
law 7034
subst 7032 112 1323 7033 7035
+ 126 338
+ 51 127
= 7037 7038
+ 277 8
+ 5 1354
= 7040 7041
all 7042
spec 34 111 894
spec 7043 51 7044
spec 7039 1 7045
subst 7029 7030 7022 7036 7046
= 7024 127
refl 7023
law 7049
subst 7048 192 338 5476 7050
subst 7026 7027 7022 7047 7051
subst 7025 7023 7022 7052 7050
+ 51 111
+ 7054 1
+ 51 126
+ 7056 5
= 7057 1
+ 7056 1
= 7059 7038
+ 5420 1
+ 51 8
= 7061 7062
all 7063
spec 23 51 894
spec 7064 111 7065
spec 7060 1 7066
subst 7058 7030 7022 7036 7067
= 7014 13
= 506 1
spec 1264 51 1265
= 1 5399
= 5399 1
s 3335
s 3923
= 7075 192
refl 7074
law 7077
subst 7076 3335 111 3337 7078
addS 111 0
law 7080
subst 7073 7074 350 7079 7081
refl 5386
law 7083
subst 7072 5386 350 7082 7084
subst 7070 5386 7054 7071 7085
refl 528
law 7087
subst 7069 350 7054 7086 7088
subst 7015 7055 7022 7068 7089
subst 7015 7022 7023 7053 7090
subst 7021 192 5 5579 7091
subst 7015 134 17 7020 7092
mp 2015 7013 7093
intro 7094
mp 7012 894 7095
intro 7096
gen 7097
mp 195 7008 7098
intro 7099
dne 7100
mp 2018 894 7101
intro 7102
= 111 112
subst 7104 0 1 3793 3799
subst 3785 25 5 894 7105
mp 37 894 7106
intro 7107
dne 7108
mp 2018 894 7109
intro 7110
mp 191 7103 7111
intro 7112
dne 7113
mp 2018 894 7114
intro 7115
gen 7116
mp 106 894 7117
intro 7118
dne 7119
intro 7120
intro 7121
gen 7122
gen 7123
mp 210 7007 7124
intro 7125
imp 185 83
= 8 167
imp 7128 83
all 7129
imp 7130 83
imp 7127 7131
all 7132
imp 205 7133
all 7134
imp 96 83
imp 7136 235
all 7137
ind 205
mp 96 894 4084
intro 7140
dne 7141
intro 7142
gen 7143
mp 7138 7139 7144
= 25 350
imp 7146 83
all 7147
imp 7148 83
= 8 506
imp 7150 83
all 7151
imp 7152 83
spec 174 1 894
spec 173 17 7154
imp 3440 83
imp 7156 4636
spec 7157 1 894
imp 3440 4595
spec 174 17 894
spec 7159 1 7160
mp 120 7161 894
subst 2155 192 5 5579 7162
mp 2018 894 7163
intro 7164
mp 3572 7158 7165
mp 3409 7155 7166
subst 7153 192 5 5579 7167
mp 7149 894 7168
intro 7169
gen 7170
mp 195 7008 7171
intro 7172
dne 7173
mp 7131 894 7174
intro 7175
= 8 350
imp 7177 83
all 7178
imp 7179 83
spec 96 6 894
subst 7180 0 1 3793 7181
mp 7131 894 7182
intro 7183
mp 191 7176 7184
intro 7185
dne 7186
intro 7187
gen 7188
intro 7189
gen 7190
mp 7135 7145 7191
mp 206 7126 7192
intro 7193
= 192 0
imp 7195 83
= 6 192
imp 7197 83
all 7198
imp 7199 83
imp 7196 7200
imp 197 7201
all 7202
imp 2546 83
= 0 192
imp 7205 83
all 7206
imp 7207 83
imp 7204 7208
ind 197
mp 2546 894 2597
intro 7211
dne 7212
intro 7213
mp 7209 7210 7214
= 192 192
spec 7198 1 894
refl 192
law 7218
mp 7216 7217 7219
intro 7220
intro 7221
intro 7222
gen 7223
mp 7203 7215 7224
mp 198 7194 7225
intro 7226
mp 185 6990 894
spec 109 1 894
spec 108 5 7229
mp 443 7230 3305
mp 203 7228 7231
mp 3536 3537 7232
intro 7233
intro 7234
gen 7235
gen 7236
mp 189 7227 7237
intro 7238
nz 1
law 7240
+ 5 192
= 7242 3888
+ 1 6
= 7244 2611
= 6 0
imp 7245 7246
+ 1 167
= 7248 13
= 167 5
imp 7249 7250
all 7251
spec 46 192 894
spec 7252 0 7253
spec 7247 5 7254
+ 17 6
= 7256 1
+ 167 5
= 7258 1
subst 7259 5 3888 3894 894
+ 51 13
= 1 7258
+ 51 17
+ 7263 5
= 7264 1
+ 51 18
= 7266 338
refl 7062
law 7268
subst 7267 8 13 6581 7269
+ 7263 1
+ 51 25
= 7271 7272
spec 7064 5 7065
spec 7273 1 7274
subst 7265 7062 7261 7270 7275
= 7258 13
refl 7
law 7278
subst 7277 6 5420 5437 7279
subst 7259 7061 7261 7276 7280
subst 7262 7 7261 7281 7279
+ 5 338
+ 17 5420
= 7284 1
+ 17 338
= 7286 7272
+ 111 8
+ 5 112
= 7288 7289
all 7290
spec 34 5 894
spec 7291 51 7292
spec 7287 1 7293
subst 7285 7062 7261 7270 7294
= 7256 25
refl 7242
law 7297
subst 7296 192 338 5476 7298
subst 7257 7283 7261 7295 7299
subst 7257 7261 7 7282 7300
subst 7257 7 3888 7260 7301
mp 7243 7255 7302
mp 7195 7241 7303
mp 83 894 7304
intro 7305
gen 7306
mp 178 894 7307
intro 7308
dne 7309
intro 7310
gen 7311
mp 181 7239 7312
intro 7313
spec 4625 1 894
+ 350 5
= 7316 192
subst 412 5 25 3771 3304
= 7316 1
+ 51 42
s 25
s 134
= 1 7322
= 7322 1
+ 42 51
+ 645 51
= 7326 1
+ 1 7263
= 7283 7062
spec 34 1 894
spec 33 51 7330
spec 7329 17 7331
+ 1 5362
+ 5 5386
= 7334 8
spec 3460 51 3461
refl 7333
law 7337
subst 7335 5362 7263 7336 7338
= 3538 7289
spec 23 1 894
spec 22 17 7341
spec 7340 51 7342
subst 7327 7333 7328 7339 7343
subst 7327 7328 7320 7332 7344
s 42
= 1 7326
+ 42 0
s 7348
+ 645 0
s 7350
= 7351 192
add0 42
law 7353
refl 7349
law 7355
subst 7352 7348 42 7354 7356
addS 42 0
law 7358
subst 7327 7349 7346 7357 7359
refl 7325
law 7361
subst 7347 7325 7346 7360 7362
= 7322 192
refl 7321
law 7365
subst 7364 25 42 3462 7366
subst 7324 7346 7325 7363 7367
subst 7324 7325 7320 7345 7368
subst 7323 7321 7320 7369 7366
+ 7054 5
= 7371 1
+ 51 134
= 7373 338
refl 7272
law 7375
subst 7374 25 42 3462 7376
= 7055 7030
spec 7064 17 7065
spec 7378 1 7379
subst 7372 7272 7320 7377 7380
= 7316 13
= 350 1
= 1 5386
= 5386 1
= 7074 192
refl 5426
law 7387
subst 7386 3324 17 3326 7388
addS 17 0
law 7390
subst 7385 5426 167 7389 7391
refl 5362
law 7393
subst 7384 5362 167 7392 7394
subst 7383 5362 7263 7336 7395
refl 168
law 7397
subst 7382 167 7263 7396 7398
subst 7319 7271 7320 7381 7399
subst 7319 7320 7321 7370 7400
subst 7317 25 5 7318 7401
mp 169 7315 7402
intro 7403
mp 4627 894 7404
intro 7405
gen 7406
mp 106 894 7407
intro 7408
dne 7409
intro 7410
gen 7411
gen 7412
mp 175 7314 7413
intro 7414
spec 129 1 894
+ 112 5
= 7417 18
= 1274 112
= 1273 111
imp 7419 7420
= 3678 8
= 953 5
imp 7422 7423
all 7424
spec 40 112 894
spec 7425 17 7426
spec 7421 5 7427
+ 1273 17
= 7429 1
+ 1 645
+ 132 5
= 1 7432
= 7432 1
+ 597 5
= 7435 1
+ 5 1323
spec 7291 1 7292
spec 32 111 7438
+ 17 1273
= 7440 25
refl 7289
law 7442
subst 7441 112 1323 7033 7443
+ 17 127
= 3547 7445
= 158 7288
all 7447
spec 23 5 894
spec 7448 111 7449
spec 7446 1 7450
subst 7436 7289 7437 7444 7451
subst 7436 7437 7431 7439 7452
= 7432 13
refl 158
law 7455
subst 7454 134 645 6417 7456
subst 7434 3538 7431 7453 7457
subst 7433 158 7431 7458 7456
+ 1323 5
+ 3414 17
= 7461 1
+ 1 134
+ 5 132
= 7464 8
refl 7463
law 7466
subst 7465 134 645 6417 7467
+ 3414 1
= 7469 1252
spec 22 111 7341
spec 7470 5 7471
subst 7462 7463 7431 7468 7472
= 7429 42
refl 7417
law 7475
subst 7474 112 1323 7033 7476
subst 7430 7460 7431 7473 7477
subst 7430 7431 158 7459 7478
subst 7430 158 18 894 7479
mp 7418 7428 7480
mp 113 7416 7481
intro 7482
mp 131 894 7483
intro 7484
gen 7485
mp 161 894 7486
intro 7487
dne 7488
intro 7489
gen 7490
gen 7491
gen 7492
mp 166 7415 7493
intro 7494
* 277 111
+ 7496 1
= 7497 145
imp 7498 83
all 7499
imp 7500 83
* 728 126
+ 7502 1
= 7503 7496
imp 7504 83
all 7505
imp 7506 83
* 5 111
+ 7508 313
+ 7496 7509
= 7510 145
spec 7505 7509 894
* 17 126
+ 7513 64
+ 7502 7514
= 7515 4348
= 1 3692
refl 3679
law 7518
subst 7517 3679 126 894 7519
subst 2108 126 3679 7520 4755
* 3692 5
+ 7513 7522
+ 7502 7523
* 3692 1
= 7524 7525
= 1 1273
refl 112
law 7528
subst 7527 112 17 894 7529
subst 388 17 112 7530 5311
= 7524 1
* 111 277
+ 7508 7533
+ 1235 7534
+ 64 7535
* 3679 112
* 3692 1273
= 1 7538
= 7538 1
* 3421 1323
+ 17 728
* 7542 3414
= 7543 1
+ 64 7508
+ 1235 7533
+ 7545 7546
* 5 17
+ 7548 7513
* 126 728
+ 1242 7550
+ 7549 7551
= 7552 1
+ 7508 7546
+ 64 7554
+ 7513 7551
+ 7548 7556
+ 7548 1
= 7557 7558
+ 7513 1247
+ 7513 1
+ 1242 7561
= 7560 7562
+ 7533 8
+ 7533 1
+ 5 7565
= 7564 7566
all 7567
spec 34 7508 894
spec 7568 1235 7569
spec 7563 7533 7570
refl 7555
law 7572
subst 7559 7554 7535 7571 7573
+ 7549 1
+ 7548 7561
= 7575 7576
* 17 111
+ 7578 5
+ 7579 1
+ 7578 8
= 7580 7581
all 7582
spec 23 64 894
spec 7583 7508 7584
spec 7577 7546 7585
subst 7553 7555 7536 7574 7586
* 5 1323
* 277 1323
+ 7588 7589
* 17 3414
* 728 3414
+ 7591 7592
= 7593 1
+ 7545 7589
+ 7549 7592
= 7596 7575
= 7592 1
+ 280 7496
+ 729 7502
= 7600 1
+ 1235 7496
+ 1242 7502
= 7603 1247
spec 1285 111 1286
refl 7602
law 7606
subst 7604 7496 7533 7605 7607
+ 1 7502
= 7600 7609
refl 7599
law 7611
subst 7610 280 1235 1287 7612
subst 7601 7602 7546 7608 7613
* 728 8
+ 729 731
= 7615 7616
spec 6868 1 6869
spec 7617 111 7618
subst 7598 7599 7546 7614 7619
refl 7595
law 7621
subst 7597 7589 7546 7620 7622
+ 1 7592
= 7593 7624
= 7591 1
+ 59 7508
+ 69 7513
+ 1 7513
= 7628 7629
= 70 4344
spec 66 5 894
spec 7631 1 7632
refl 7627
law 7634
subst 7630 59 64 7633 7635
* 111 8
+ 147 238
= 7637 7638
all 7639
spec 74 5 894
spec 7640 1 7641
spec 72 111 7642
subst 7626 7627 7545 7636 7643
refl 7590
law 7645
subst 7625 7588 7545 7644 7646
subst 7594 7595 7547 7623 7647
* 7542 1
+ 70 731
= 7649 7650
* 134 1
+ 238 59
= 7652 7653
all 7654
spec 80 5 894
spec 7655 277 7656
spec 7651 1323 7657
subst 7544 7590 7547 7648 7658
subst 7544 7547 7536 7587 7659
* 3421 112
* 7542 1273
= 7662 7649
refl 7661
law 7664
subst 7663 112 1323 7033 7665
* 1 1273
= 7538 7667
spec 6198 5 6199
refl 7537
law 7670
subst 7668 3679 3421 7669 7671
subst 7540 7661 7541 7666 7672
subst 7540 7541 7536 7660 7673
subst 7539 7537 7536 7674 7671
+ 1235 7508
+ 64 7676
+ 7533 7677
+ 1242 7513
+ 7548 7679
+ 7550 7680
= 7681 1
+ 7533 7676
+ 64 7683
+ 7550 7679
+ 7548 7685
= 7686 7558
= 7685 1
+ 7533 7508
+ 1235 7689
+ 7550 7513
+ 1242 7691
= 7692 1247
+ 7550 1
+ 1 7550
= 7694 7695
spec 15 7533 894
spec 7696 7508 7697
refl 7690
law 7699
subst 7693 7689 7534 7698 7700
+ 7550 1247
+ 1242 7694
= 7702 7703
* 277 1206
+ 7705 8
+ 7705 1
+ 5 7707
= 7706 7708
all 7709
spec 34 7533 894
spec 7710 1235 7711
spec 7704 7508 7712
subst 7688 7690 7535 7701 7713
refl 7684
law 7715
subst 7687 7683 7535 7714 7716
+ 7550 7558
+ 7548 7694
= 7718 7719
spec 7710 64 7711
spec 7720 7676 7721
subst 7682 7684 7536 7717 7722
* 3679 1
+ 7508 7724
+ 7533 7725
+ 7550 7523
= 7727 7694
= 7523 1
+ 64 1235
+ 7508 7730
+ 7548 1242
+ 7513 7732
= 7733 1
+ 7508 1235
+ 64 7735
+ 7513 1242
+ 7548 7737
= 7738 7558
= 7561 7629
spec 15 7508 894
spec 7740 1235 7741
refl 7736
law 7743
subst 7739 7735 7676 7742 7744
+ 7513 7558
= 7746 7576
spec 7568 64 7569
spec 7747 1235 7748
subst 7734 7736 7677 7745 7749
= 7523 7561
= 7522 1
* 3421 1
* 7542 5
= 7754 1
+ 59 280
+ 69 729
= 7757 1
+ 64 280
+ 7548 729
= 7760 7558
refl 7759
law 7762
subst 7761 280 1235 1287 7763
= 7757 1291
refl 7756
law 7766
subst 7765 59 64 7633 7767
subst 7758 7759 7730 7764 7768
spec 7651 1 7657
subst 7755 7756 7730 7769 7770
= 7522 64
refl 7724
law 7773
subst 7772 3679 3421 7669 7774
subst 7752 7753 7730 7771 7775
refl 7725
law 7777
subst 7751 7724 7730 7776 7778
subst 7729 7731 7677 7750 7779
refl 7726
law 7781
subst 7728 7725 7677 7780 7782
+ 1 7523
= 7524 7784
+ 7496 7725
refl 7786
law 7787
subst 7785 7496 7533 7605 7788
subst 7532 7726 7678 7783 7789
subst 7532 7678 7536 7723 7790
subst 7532 7536 7537 7675 7791
subst 7526 112 17 7531 7792
subst 7516 3679 126 7521 7793
mp 7511 7512 7794
intro 7795
mp 7507 894 7796
intro 7797
gen 7798
mp 115 894 7799
intro 7800
dne 7801
mp 7501 894 7802
intro 7803
gen 7804
mp 130 894 7805
intro 7806
dne 7807
intro 7808
intro 7809
gen 7810
gen 7811
gen 7812
gen 7813
mp 157 7495 7814
intro 7815
+ 1195 1
= 7817 132
imp 7818 83
all 7819
imp 7820 83
+ 1205 1
= 7822 1195
imp 7823 83
all 7824
imp 7825 83
+ 1195 8
= 7827 132
spec 7824 8 894
+ 1205 18
= 7830 1323
= 7830 3693
= 7830 1
+ 5 1388
+ 1 7834
+ 3679 112
+ 3692 1273
= 1 7837
= 7837 1
+ 3421 1323
+ 7542 3414
= 7841 1
+ 1 1388
+ 5 7843
spec 32 1388 7438
+ 277 1323
+ 5 7846
+ 728 3414
+ 17 7848
= 7849 25
= 7848 1
+ 1 1195
+ 5 1205
= 7853 8
spec 6198 111 6199
refl 7852
law 7856
subst 7854 1195 1388 7855 7857
+ 1206 8
+ 5 6327
= 7859 7860
all 7861
spec 34 277 894
spec 7862 1 7863
spec 6086 111 7864
subst 7851 7852 7843 7858 7865
refl 7847
law 7867
subst 7850 7846 7843 7866 7868
+ 7542 1
+ 17 3687
= 7870 7871
spec 7448 277 7449
spec 7872 1323 7873
subst 7842 7847 7844 7869 7874
subst 7842 7844 7835 7845 7875
+ 3421 112
+ 7542 1273
= 7878 7870
refl 7877
law 7880
subst 7879 112 1323 7033 7881
+ 1 1273
= 7837 7883
refl 7836
law 7885
subst 7884 3679 3421 7669 7886
subst 7839 7877 7840 7882 7887
subst 7839 7840 7835 7876 7888
subst 7838 7836 7835 7889 7886
+ 1388 13
+ 3965 3509
= 7892 1
+ 1 3421
+ 111 7894
+ 5 7542
+ 126 7896
= 7897 1
+ 111 3421
+ 1 7899
+ 126 7542
+ 5 7901
= 7902 8
+ 126 25
= 7904 7445
spec 7043 5 7044
spec 7905 277 7906
refl 7900
law 7908
subst 7903 7899 7834 7907 7909
spec 7043 1 7044
spec 1253 3421 7911
subst 7898 7900 7835 7910 7912
+ 277 13
+ 111 7914
+ 728 3509
+ 126 7916
= 7917 127
= 7916 1
+ 1 3679
+ 5 3692
= 7921 8
refl 7920
law 7923
subst 7922 3679 3421 7669 7924
spec 6086 5 7864
subst 7919 7920 7894 7925 7926
refl 7915
law 7928
subst 7918 7914 7894 7927 7929
+ 3965 1
+ 126 3687
= 7931 7932
= 6626 7040
all 7934
spec 23 111 894
spec 7935 277 7936
spec 7933 13 7937
subst 7893 7915 7895 7930 7938
subst 7893 7895 7835 7913 7939
+ 1388 8
+ 3965 18
= 7942 7931
refl 7941
law 7944
subst 7943 8 13 6581 7945
+ 1 18
= 7830 7947
refl 7827
law 7949
subst 7948 1195 1388 7855 7950
subst 7833 7941 7891 7946 7951
subst 7833 7891 7835 7940 7952
subst 7833 7835 7836 7890 7953
subst 7832 112 17 7531 7954
subst 7831 3679 126 7521 7955
mp 7828 7829 7956
intro 7957
mp 7826 894 7958
intro 7959
gen 7960
mp 115 894 7961
intro 7962
dne 7963
mp 7821 894 7964
intro 7965
gen 7966
mp 130 894 7967
intro 7968
dne 7969
intro 7970
intro 7971
gen 7972
gen 7973
gen 7974
gen 7975
mp 144 7816 7976
intro 7977
= 1251 17
spec 4178 8 894
+ 277 18
= 7981 1
= 7981 13
= 1 953
refl 1273
law 7985
subst 7984 1273 111 894 7986
refl 111
law 7988
subst 1717 111 1273 7987 7989
+ 1 3414
+ 953 5
= 1 7992
= 7992 1
+ 3559 5
= 7995 1
+ 5 1263
spec 32 126 7438
+ 17 3679
= 7999 25
spec 1356 1 1357
refl 1252
law 8002
subst 8000 127 1263 8001 8003
+ 17 1354
= 3560 8005
spec 7448 126 7449
spec 8006 1 8007
subst 7996 1252 7997 8004 8008
subst 7996 7997 7991 7998 8009
= 7992 13
spec 1356 5 1357
refl 1274
law 8013
subst 8011 1273 3414 8012 8014
subst 7994 7469 7991 8010 8015
subst 7993 1274 7991 8016 8014
+ 126 13
+ 277 3509
= 8019 1
+ 5 953
= 8021 8
refl 7883
law 8023
subst 8022 1273 3414 8012 8024
spec 6087 1 6088
spec 7042 5 8026
subst 8020 7883 7991 8025 8027
= 7981 1354
refl 1251
law 8030
subst 8029 8 13 6581 8031
subst 7982 8018 7991 8028 8032
subst 7982 7991 1274 8017 8033
subst 7983 1273 111 7990 8034
subst 7982 112 17 7531 8035
mp 7979 7980 8036
intro 8037
mp 4180 894 8038
intro 8039
gen 8040
mp 115 894 8041
intro 8042
dne 8043
mp 3602 894 8044
intro 8045
gen 8046
mp 115 894 8047
intro 8048
dne 8049
intro 8050
intro 8051
gen 8052
gen 8053
gen 8054
mp 125 7978 8055
intro 8056
= 3888 1
spec 105 0 894
= 3324 1
subst 8060 5 1 894 3891
mp 8058 8059 8061
intro 8062
intro 8063
gen 8064
gen 8065
mp 110 8057 8066
intro 8067
= 5398 192
spec 99 51 894
= 1 6
subst 8071 192 338 5476 7219
subst 5464 338 192 8072 5460
mp 8069 8070 8073
intro 8074
gen 8075
mp 102 8068 8076
intro 8077
spec 94 1 894
mp 3 8079 4427
intro 8080
gen 8081
mp 97 8078 8082
intro 8083
= 2611 1
spec 89 0 894
mp 8085 8086 5468
intro 8087
gen 8088
mp 92 8084 8089
intro 8090
* 1 0
= 8092 0
spec 84 0 894
mul0 1
law 8095
mp 8093 8094 8096
intro 8097
gen 8098
mp 87 8091 8099
intro 8100
* 618 5
= 8102 1
* 1 18
* 5 618
= 8105 1
+ 4344 64
+ 7508 7548
= 8108 1
+ 70 64
+ 147 7548
= 8111 4047
spec 66 1 894
spec 65 5 8113
refl 8110
law 8115
subst 8112 64 59 8114 8116
+ 1 7548
= 8108 8118
spec 65 17 8113
refl 8107
law 8121
subst 8119 4344 70 8120 8122
subst 8109 8110 77 8117 8123
* 5 112
+ 7508 59
= 8125 8126
spec 74 1 894
spec 73 17 8128
spec 8127 5 8129
subst 8106 8107 77 8124 8130
* 618 1
* 1 618
= 8132 8133
spec 66 18 894
spec 8134 1 8135
subst 8103 8104 77 8131 8136
gen 8137
gen 8138
gen 8139
mp 81 8101 8140
intro 8141
* 17 7242
* 17 192
+ 69 8144
= 8143 8145
imp 72 8146
all 8147
* 5 2611
+ 59 2601
= 8149 8150
ind 72
* 17 3888
= 8153 1
= 69 1
+ 59 0
+ 69 0
= 8157 373
= 1 2605
refl 2601
law 8160
subst 8159 2601 0 2614 8161
refl 8156
law 8163
subst 8158 0 2601 8162 8164
= 1 8157
add0 59
law 8167
subst 8166 8156 59 8168 8164
subst 8155 8156 8150 8165 8169
= 8153 70
refl 8149
law 8172
subst 8171 2611 1 5468 8173
subst 8154 59 8150 8170 8174
mp 8151 8152 8175
* 111 7256
= 8177 1
* 17 9
s 18
* 111 8180
= 8181 1
+ 68 17
* 111 18
+ 8184 111
= 8185 1
+ 71 17
+ 475 147
+ 8188 111
= 8189 1
+ 70 17
+ 69 8191
+ 147 111
+ 475 8193
= 8194 476
* 111 6
= 1 8196
mulS 17 1
law 8198
refl 8144
law 8200
subst 8197 8144 8191 8199 8201
refl 8192
law 8203
subst 8195 8191 8144 8202 8204
+ 8188 1
+ 475 4047
= 8206 8207
+ 4473 1
+ 533 8
= 8209 8210
all 8211
spec 23 69 894
spec 8212 70 8213
spec 8208 17 8214
subst 8190 8192 8145 8205 8215
= 8185 1323
refl 8183
law 8218
subst 8217 68 71 894 8219
subst 8186 8187 8145 8216 8220
mulS 17 8
law 8222
subst 8182 8183 8145 8221 8223
= 8177 238
addS 5 1
law 8226
refl 8143
law 8228
subst 8225 7242 9 8227 8229
subst 8178 8179 8145 8224 8230
intro 8231
gen 8232
mp 8148 8176 8233
gen 8234
gen 8235
mp 75 8142 8236
intro 8237
* 5 192
* 192 5
= 8239 8240
imp 65 8241
all 8242
= 8092 48
ind 65
= 2601 1
= 1 675
refl 48
law 8248
subst 8247 48 0 3328 8249
subst 8246 0 48 8250 8096
mp 8244 8245 8251
* 17 6
= 8253 1
+ 59 5
+ 69 17
= 8256 1
+ 64 5
* 6 17
= 1 8259
spec 62 1 894
spec 61 5 8261
refl 8240
law 8263
subst 8260 8240 8258 8262 8264
= 8256 42
refl 8255
law 8267
subst 8266 59 64 894 8268
subst 8257 8258 8240 8265 8269
mulS 5 1
law 8271
subst 8254 8255 8240 8270 8272
intro 8273
gen 8274
mp 8243 8252 8275
gen 8276
mp 67 8238 8277
intro 8278
* 6 192
+ 8239 192
= 8280 8281
imp 61 8282
all 8283
+ 8092 0
= 5717 8285
ind 61
= 5721 1
= 1 2602
add0 8092
law 8290
refl 8285
law 8292
subst 8289 8285 8092 8291 8293
= 1 2601
refl 8092
law 8296
subst 8295 8092 0 8096 8297
subst 1910 8092 8285 8294 8298
subst 8288 0 8285 8299 5725
mp 8286 8287 8300
* 167 6
= 8302 1
+ 4644 167
= 8304 1
+ 60 6
+ 69 5
+ 8307 167
= 8308 1
+ 60 5
s 8310
+ 8307 17
s 8312
= 8313 1
+ 8255 1
s 8315
+ 8256 5
s 8317
= 8318 1
+ 8255 192
+ 8256 6
= 8321 7244
= 1 8253
refl 8239
law 8324
subst 8323 8239 8255 8272 8325
refl 8320
law 8327
subst 8322 8255 8239 8326 8328
= 1 8321
addS 8255 1
law 8331
subst 8330 8320 8316 8332 8328
subst 8319 8320 8281 8329 8333
= 8313 192
+ 8307 1
+ 373 5
= 8336 8337
+ 4425 1
+ 476 5
= 8339 8340
all 8341
spec 29 59 894
spec 8342 1 8343
spec 8338 5 8344
refl 8311
law 8346
subst 8335 8310 8315 8345 8347
subst 8314 8316 8281 8334 8348
addS 60 5
law 8350
subst 8309 8311 8281 8349 8351
= 8304 7248
subst 8353 58 60 894 5852
subst 8305 8306 8281 8352 8354
mulS 6 1
law 8356
subst 8303 5850 8281 8355 8357
intro 8358
gen 8359
mp 8284 8301 8360
gen 8361
mp 63 8279 8362
intro 8363
* 51 192
= 8365 192
imp 56 8366
all 8367
* 51 0
= 8369 0
ind 56
mul0 51
law 8372
mp 8370 8371 8373
* 51 6
= 8375 1
+ 55 51
+ 6930 51
= 8378 1
+ 55 0
s 8380
+ 6930 0
s 8382
= 8383 1
s 55
s 6930
= 8386 192
refl 8385
law 8388
subst 8387 55 1 894 8389
= 8383 192
add0 55
law 8392
refl 8381
law 8394
subst 8391 8380 55 8393 8395
subst 8384 8385 192 8390 8396
addS 55 0
law 8398
subst 8379 8381 192 8397 8399
mulS 51 1
law 8401
subst 8376 8377 192 8400 8402
intro 8403
gen 8404
mp 8368 8374 8405
mp 57 8364 8406
intro 8407
= 4146 1
+ 8092 1
+ 2601 5
= 8411 1
= 8411 13
refl 8410
law 8414
subst 8413 8092 0 8096 8415
subst 8412 2 1 4427 8416
mulS 1 0
law 8418
subst 8409 8410 1 8417 8419
gen 8420
mp 54 8408 8421
intro 8422
* 0 192
= 8424 0
imp 49 8425
all 8426
* 0 0
= 8428 0
ind 49
mul0 0
law 8431
mp 8429 8430 8432
* 0 6
= 8434 1
+ 48 0
+ 675 0
= 8437 1
add0 48
law 8439
subst 8438 48 0 894 8440
mulS 0 1
law 8442
subst 8435 8436 0 8441 8443
intro 8444
gen 8445
mp 8427 8433 8446
mp 50 8423 8447
intro 8448
= 112 25
imp 8450 2642
= 127 8
imp 8452 2721
all 8453
spec 40 17 894
spec 8454 5 8455
spec 8451 1 8456
= 645 1
spec 14 5 5459
subst 8458 13 8 8459 894
subst 3778 42 8 8460 3462
mp 36 8457 8461
intro 8462
gen 8463
gen 8464
gen 8465
mp 47 8449 8466
intro 8467
+ 17 192
= 8469 7242
imp 8470 37
imp 38 8471
all 8472
= 3888 2611
imp 8474 103
ind 38
subst 8060 2611 1 5468 894
subst 549 3888 1 8477 3894
intro 8478
mp 8475 8476 8479
= 7321 9
inj 25 8
law 8482
+ 111 6
= 8484 1
subst 8485 7242 9 8227 894
= 1 8484
addS 17 1
law 8488
refl 8469
law 8490
subst 8487 8469 7321 8489 8491
subst 7324 8469 9 8486 8492
mp 8481 8483 8493
mp 36 894 8494
intro 8495
intro 8496
gen 8497
mp 8473 8480 8498
gen 8499
gen 8500
mp 41 8468 8501
intro 8502
+ 111 18
= 8504 1
+ 618 5
= 8506 1
+ 3509 1
+ 17 112
= 635 8509
spec 7448 17 7449
spec 8510 1 8511
= 8506 13
refl 19
law 8514
subst 8513 18 3509 3519 8515
subst 8507 8508 31 8512 8516
= 1 8506
+ 618 1
+ 111 25
= 8519 8520
spec 1276 5 1277
spec 8521 1 8522
subst 8518 19 20 8523 8515
subst 8505 19 31 8517 8524
gen 8525
gen 8526
gen 8527
mp 35 8503 8528
intro 8529
+ 17 13
+ 134 17
= 1 8532
spec 1276 1 1277
spec 7447 5 8534
refl 26
law 8536
subst 8533 26 8531 8535 8537
= 8504 112
refl 20
law 8540
subst 8539 8 13 6581 8541
subst 8505 8531 26 8538 8542
subst 8507 20 26 8543 8523
gen 8544
gen 8545
gen 8546
mp 30 8530 8547
intro 8548
+ 18 192
+ 17 7242
= 8550 8551
imp 21 8552
all 8553
+ 8 0
+ 5 2611
= 8555 8556
ind 21
+ 18 0
= 8559 1
= 18 25
= 1 3888
refl 2611
law 8563
subst 8562 2611 1 5468 8564
subst 8561 1 2611 8565 3896
add0 8
law 8567
subst 8560 8 8556 8566 8568
mp 8557 8558 8569
+ 618 6
= 8571 1
s 19
s 8506
= 8574 1
s 20
s 8504
= 8577 1
+ 17 9
+ 111 8180
= 8580 112
= 1 7256
subst 8582 7242 9 8227 7298
refl 8579
law 8584
subst 8581 9 7242 8583 8585
= 1 8580
addS 17 8
law 8588
subst 8587 8579 8576 8589 8585
subst 8578 8579 8551 8586 8590
= 8574 192
refl 8573
law 8593
subst 8592 19 20 894 8594
subst 8575 8576 8551 8591 8595
addS 18 1
law 8597
subst 8572 8573 8551 8596 8598
intro 8599
gen 8600
mp 8554 8570 8601
gen 8602
gen 8603
mp 24 8549 8604
intro 8605
+ 192 5
= 7242 8607
imp 14 8608
all 8609
= 2611 2
ind 14
= 1 6616
refl 2
law 8614
subst 8613 2 1 4427 8615
subst 8058 1 2 8616 5468
mp 8611 8612 8617
= 8180 1
s 13
+ 6 17
= 1 8621
spec 11 1 894
spec 10 5 8623
refl 8607
law 8625
subst 8622 8607 8620 8624 8626
= 8180 192
refl 9
law 8629
subst 8628 8 13 894 8630
subst 8619 8620 8607 8627 8631
subst 7257 9 8607 8632 8227
intro 8633
gen 8634
mp 8610 8618 8635
gen 8636
mp 16 8606 8637
intro 8638
+ 6 192
s 7242
= 8640 8641
imp 10 8642
all 8643
+ 192 0
= 8645 5465
ind 10
+ 6 0
= 8648 1
subst 7197 1 2611 8565 7219
add0 192
law 8651
subst 8649 192 5465 8650 8652
mp 8646 8647 8653
+ 167 6
= 8655 1
s 7
s 7258
= 8658 1
s 9
s 8180
= 8661 192
refl 8660
law 8663
subst 8662 9 7242 8583 8664
= 8658 192
refl 8657
law 8667
subst 8666 7 9 894 8668
subst 8659 8660 8641 8665 8669
addS 6 1
law 8671
subst 8656 8657 8641 8670 8672
intro 8673
gen 8674
mp 8644 8654 8675
gen 8676
mp 12 8639 8677
intro 8678
+ 0 192
= 8680 192
imp 3 8681
all 8682
= 2608 0
ind 3
mp 8684 8685 2610
+ 0 6
= 8687 1
s 2
s 6616
= 8690 192
refl 8689
law 8692
subst 8691 2 1 894 8693
addS 0 1
law 8695
subst 8688 8689 192 8694 8696
intro 8697
gen 8698
mp 8683 8686 8699
mp 4 8679 8700"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 2 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False) → (((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n1) = (n2 + n2))) → (((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2)))))) ∧ ((((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))) → (∃ n2 : Nat, ((n0 + n1) = (n2 + n2))))))) :=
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
