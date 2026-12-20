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
s 1
+ 0 2
v n0
+ 4 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 0 5
imp 11 7
all 12
imp 13 7
imp 14 7
imp 10 15
imp 15 10
imp 17 7
imp 16 18
imp 19 7
all 20"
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
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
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
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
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
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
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
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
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
imp 527 793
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
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
= 51 254
imp 843 83
all 844
imp 845 83
imp 846 83
* 224 5
+ 111 848
+ 17 236
= 849 850
imp 851 83
all 852
imp 853 83
imp 854 83
all 855
imp 856 83
= 17 254
imp 858 83
all 859
imp 860 83
imp 861 258
imp 258 861
imp 863 83
imp 862 864
imp 865 83
imp 857 866
imp 866 857
imp 868 83
imp 867 869
imp 870 83
all 871
all 872
+ 132 562
+ 596 565
= 874 875
imp 876 83
all 877
imp 878 83
imp 879 83
all 880
imp 881 83
imp 882 582
all 883
all 884
all 885
all 886
imp 582 882
all 888
all 889
all 890
all 891
= 18 254
imp 893 83
all 894
imp 895 83
imp 896 866
imp 866 896
imp 898 83
imp 897 899
imp 900 83
all 901
all 902
+ 5 51
= 904 254
imp 905 83
all 906
imp 907 83
imp 834 908
imp 908 834
hyp
imp 258 846
imp 846 258
imp 913 83
imp 912 914
imp 915 83
imp 908 916
imp 916 908
imp 918 83
imp 917 919
spec 902 1 911
spec 901 51 921
mp 917 911 911
intro 923
intro 924
mp 920 922 925
intro 926
dne 927
mp 908 928 911
mp 912 911 911
intro 930
intro 931
mp 915 929 932
intro 933
dne 934
mp 258 935 911
mp 846 911 936
intro 937
intro 938
mp 910 911 939
mp 918 911 911
intro 941
intro 942
mp 920 922 943
intro 944
dne 945
mp 258 911 911
intro 947
dne 948
intro 949
mp 912 911 950
mp 846 911 911
intro 952
dne 953
intro 954
mp 913 951 955
intro 956
mp 916 946 957
intro 958
mp 909 940 959
intro 960
gen 961
intro 962
+ 126 848
= 964 850
imp 965 83
all 966
imp 967 83
imp 968 83
all 969
imp 970 83
= 111 254
imp 972 83
all 973
imp 974 83
imp 975 258
imp 258 975
imp 977 83
imp 976 978
imp 979 83
imp 971 980
imp 980 971
imp 982 83
imp 981 983
imp 984 83
spec 872 5 911
spec 985 1 986
mp 867 911 911
intro 988
intro 989
mp 870 987 990
intro 991
dne 992
+ 596 848
+ 17 17
+ 995 236
= 994 996
imp 997 83
all 998
imp 999 83
imp 1000 83
all 1001
imp 1002 83
+ 132 848
+ 596 236
= 1004 1005
imp 1006 83
all 1007
imp 1008 83
imp 1009 83
all 1010
imp 1011 83
+ 111 236
= 964 1013
imp 1014 83
all 1015
imp 1016 83
imp 1017 83
all 1018
imp 1019 83
imp 1012 1020
+ 433 17
+ 1022 848
= 1023 1005
imp 1024 83
all 1025
imp 1026 83
imp 1027 83
all 1028
imp 1029 83
+ 433 848
= 1031 1013
imp 1032 83
all 1033
imp 1034 83
imp 1035 83
all 1036
imp 1037 83
imp 1030 1038
all 1039
all 1021
all 1041
spec 886 224 911
spec 1042 5 1043
spec 1040 1 1044
spec 1021 1 1045
+ 0 848
= 1047 996
imp 1048 83
all 1049
imp 1050 83
imp 1051 83
all 1052
imp 1053 83
+ 0 236
= 994 1055
imp 1056 83
all 1057
imp 1058 83
imp 1059 83
all 1060
imp 1061 83
+ 126 111
+ 1063 848
= 1064 1055
imp 1065 83
all 1066
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
= 1047 850
imp 1072 83
all 1073
imp 1074 83
imp 1075 83
all 1076
imp 1077 83
= 1064 850
imp 1079 83
all 1080
imp 1081 83
imp 1082 83
all 1083
imp 1084 83
imp 1078 1085
imp 1071 1086
+ 433 126
+ 1088 848
= 1089 1013
imp 1090 83
all 1091
imp 1092 83
imp 1093 83
all 1094
imp 1095 83
= 1089 850
imp 1097 83
all 1098
imp 1099 83
imp 1100 83
all 1101
imp 1102 83
imp 857 1103
imp 1096 1104
all 1105
imp 857 971
imp 1020 1107
all 1108
all 1109
spec 663 224 911
spec 1110 8 1111
spec 1106 0 1112
spec 1087 254 1113
= 236 18
imp 1115 83
all 1116
imp 1117 83
+ 17 848
= 1119 1055
imp 1120 83
all 1121
imp 1122 83
imp 1123 83
all 1124
imp 1125 83
imp 262 1126
spec 594 224 911
spec 1127 8 1128
imp 896 1118
imp 1118 896
imp 1131 83
imp 1130 1132
spec 267 8 911
mp 1130 911 911
intro 1135
intro 1136
mp 1133 1134 1137
intro 1138
dne 1139
mp 896 1140 911
mp 1118 1129 1141
mp 1062 1114 1142
+ 995 848
= 1144 1055
imp 1145 83
all 1146
imp 1147 83
imp 1148 83
all 1149
imp 1150 83
+ 111 111
+ 1152 848
= 1153 850
imp 1154 83
all 1155
imp 1156 83
imp 1157 83
all 1158
imp 1159 83
+ 1152 236
= 1119 1161
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
all 1166
imp 1167 83
imp 1160 1168
= 1119 1013
imp 1170 83
all 1171
imp 1172 83
imp 1173 83
all 1174
imp 1175 83
imp 857 1176
all 1177
spec 336 224 911
spec 1178 254 1179
spec 1169 0 1180
+ 5 5
= 236 1182
imp 1183 83
all 1184
imp 1185 83
spec 1127 254 1128
= 1182 254
imp 1188 83
all 1189
imp 1190 83
imp 1191 1186
imp 1186 1191
imp 1193 83
imp 1192 1194
spec 267 254 911
mp 1192 911 911
intro 1197
intro 1198
mp 1195 1196 1199
intro 1200
dne 1201
= 254 254
spec 1189 1 911
refl 254
law 1205
mp 1203 1204 1206
intro 1207
mp 1191 1202 1208
mp 1186 1187 1209
mp 1151 1181 1210
mp 1054 1143 1211
mp 1003 1046 1212
mp 857 993 1213
intro 1214
mp 897 911 1215
mp 1131 911 911
intro 1217
intro 1218
mp 1133 1134 1219
intro 1220
dne 1221
imp 1126 262
spec 312 224 911
spec 1223 8 1224
= 1064 1161
imp 1226 83
all 1227
imp 1228 83
imp 1229 83
all 1230
imp 1231 83
imp 1160 1085
imp 1232 1233
spec 1106 254 1112
spec 1234 0 1235
imp 1020 1012
imp 1038 1030
all 1238
all 1237
all 1240
spec 891 224 911
spec 1241 5 1242
spec 1239 1 1243
spec 1237 1 1244
mp 868 911 911
intro 1246
intro 1247
mp 870 987 1248
intro 1249
dne 1250
mp 866 1251 911
mp 857 1245 1252
mp 1003 1236 1253
mp 1151 1254 1210
mp 1062 1225 1255
mp 1118 1222 1256
intro 1257
mp 898 1216 1258
intro 1259
gen 1260
gen 1261
mp 903 963 1262
intro 1263
+ 433 111
+ 1265 729
+ 1063 731
= 1266 1267
imp 1268 83
all 1269
imp 1270 83
imp 1271 83
all 1272
imp 1273 83
+ 728 126
v n7
* 1276 5
+ 1275 1277
* 1276 1
+ 1088 1279
= 1278 1280
imp 1281 83
all 1282
imp 1283 83
imp 1284 83
all 1285
imp 1286 83
* 728 17
+ 1265 1288
= 1289 1267
imp 1290 83
all 1291
imp 1292 83
spec 1285 5 911
spec 1291 1 911
= 1289 1
+ 574 17
+ 433 1288
+ 1298 111
= 1299 1
+ 575 17
+ 126 729
+ 1302 111
= 1303 1
* 1 433
+ 1305 564
+ 1063 729
= 1 1307
= 1307 1
+ 564 1305
+ 111 126
* 5 728
+ 1311 1312
= 1313 1
+ 1305 111
+ 17 1315
+ 1312 1
+ 111 1317
+ 1312 112
= 1318 1319
+ 126 8
+ 5 127
= 1321 1322
all 1323
spec 34 17 911
spec 1324 1305 1325
spec 1320 111 1326
+ 111 1305
+ 17 1328
+ 126 1312
+ 111 1330
= 1331 112
+ 1 126
= 127 1333
spec 15 111 911
spec 1334 1305 1335
refl 1329
law 1337
subst 1332 1328 1315 1336 1338
+ 1311 1
+ 111 127
= 1340 1341
+ 126 5
+ 1343 1
= 1344 1321
all 1345
spec 23 17 911
spec 1346 111 1347
spec 1342 1305 1348
subst 1314 1329 1316 1339 1349
subst 1314 1316 1306 1327 1350
+ 1311 729
= 1352 1340
* 1 728
= 731 1354
spec 66 433 911
spec 1355 1 1356
refl 566
law 1358
subst 1353 565 1305 1357 1359
+ 1 729
= 1307 1361
spec 1334 17 1335
refl 875
law 1364
subst 1362 596 564 1363 1365
subst 1309 566 1310 1360 1366
subst 1309 1310 1306 1351 1367
subst 1308 875 1306 1368 1365
+ 1315 17
+ 1312 126
+ 1371 111
= 1372 1
+ 1305 596
+ 1312 1063
= 1375 1317
refl 1374
law 1377
subst 1376 596 564 1363 1378
+ 1371 1
+ 1312 127
= 1380 1381
* 17 1276
+ 1383 5
+ 1384 1
+ 1383 8
= 1385 1386
all 1387
spec 23 1305 911
spec 1388 111 1389
spec 1382 17 1390
subst 1373 1374 1306 1379 1391
+ 1 111
= 1303 1393
= 1302 1
= 1302 127
refl 575
law 1397
subst 1396 565 1305 1357 1398
subst 1395 1328 1315 1336 1399
refl 1301
law 1401
subst 1394 575 1315 1400 1402
subst 1304 1370 1306 1392 1403
subst 1304 1306 875 1369 1404
= 1299 1393
refl 1297
law 1407
subst 1406 574 575 911 1408
subst 1300 1301 875 1405 1409
* 5 433
+ 1411 561
= 1 1299
+ 1411 126
+ 1414 17
* 17 728
+ 1416 433
+ 1417 111
= 1418 1
+ 1411 132
+ 1416 1265
+ 1416 1
= 1421 1422
+ 433 1
+ 1 433
= 1424 1425
spec 15 126 911
spec 1426 17 1427
refl 1420
law 1429
subst 1423 132 561 1428 1430
+ 1417 1
+ 1416 1424
= 1432 1433
* 111 1276
+ 1435 5
+ 1436 1
+ 1435 8
= 1437 1438
all 1439
spec 23 1411 911
spec 1440 126 1441
spec 1434 17 1442
subst 1419 1420 1412 1431 1443
= 1298 1
+ 126 1411
spec 1426 1411 1427
= 1298 1424
spec 1355 5 1356
refl 574
law 1450
subst 1448 562 1411 1449 1451
subst 1445 1446 1414 1447 1452
subst 1406 574 1414 1453 1408
subst 1300 1415 1412 1444 1454
subst 1413 1297 1412 1455 1408
+ 561 1411
+ 111 433
+ 1458 1416
= 1459 1
+ 17 1414
+ 111 1422
+ 1416 112
= 1462 1463
spec 1324 1411 1325
spec 1464 126 1465
+ 17 1446
+ 433 1416
+ 111 1468
= 1469 112
refl 1467
law 1471
subst 1470 1446 1414 1447 1472
+ 1458 1
+ 111 1424
= 1474 1475
spec 1346 126 1347
spec 1476 1411 1477
subst 1460 1467 1461 1473 1478
subst 1460 1461 1412 1466 1479
+ 1458 1288
= 1481 1474
refl 563
law 1483
subst 1482 562 1411 1449 1484
+ 1 1288
= 1289 1486
refl 874
law 1488
subst 1487 132 561 1428 1489
subst 1296 563 1457 1485 1490
subst 1296 1457 1412 1480 1491
subst 1296 1412 1297 1456 1492
subst 1296 1297 875 1410 1493
mp 876 1295 1494
intro 1495
mp 1293 1294 1496
intro 1497
mp 1287 911 1498
intro 1499
gen 1500
mp 578 911 1501
intro 1502
dne 1503
mp 1274 911 1504
intro 1505
gen 1506
mp 581 911 1507
intro 1508
dne 1509
intro 1510
gen 1511
gen 1512
gen 1513
gen 1514
mp 892 1264 1515
intro 1516
+ 728 1277
+ 433 1279
= 1518 1519
imp 1520 83
all 1521
imp 1522 83
imp 1523 83
all 1524
imp 1525 83
= 1298 732
imp 1527 83
all 1528
imp 1529 83
spec 1524 5 911
spec 1528 1 911
+ 17 574
+ 17 575
= 1533 1534
+ 1 1298
+ 1 1302
= 1536 1537
= 1298 1302
imp 1538 1539
* 1276 111
+ 728 1541
+ 1 1542
= 1543 13
= 1542 5
imp 1544 1545
all 1546
spec 46 574 911
spec 1547 575 1548
spec 1540 17 1549
+ 111 1298
= 1551 1
+ 111 1302
= 1 1553
= 1553 1
= 1553 112
refl 1534
law 1557
subst 1556 575 1315 1400 1558
subst 1555 1316 1306 1327 1559
subst 1554 1534 1306 1560 1558
subst 1309 1306 1534 1561 1368
subst 1296 875 1534 1562 911
= 1 1289
subst 1564 874 1412 1492 1489
= 1551 112
refl 1533
law 1567
subst 1566 574 1414 1453 1568
subst 1552 1461 1412 1466 1569
subst 1552 1412 874 1565 1570
subst 1552 874 1534 1563 1571
mp 1535 1550 1572
mp 576 1532 1573
intro 1574
mp 1530 1531 1575
intro 1576
mp 1526 911 1577
intro 1578
gen 1579
mp 878 911 1580
intro 1581
dne 1582
mp 739 911 1583
intro 1584
gen 1585
mp 881 911 1586
intro 1587
dne 1588
intro 1589
gen 1590
gen 1591
gen 1592
gen 1593
mp 887 1517 1594
intro 1595
spec 267 1 911
mp 264 911 911
intro 1598
intro 1599
mp 266 1597 1600
intro 1601
dne 1602
spec 1223 1 1224
= 849 1055
imp 1605 83
all 1606
imp 1607 83
imp 1608 83
all 1609
imp 1610 83
+ 126 236
= 849 1612
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
all 1617
imp 1618 83
imp 971 857
imp 1619 1620
spec 1110 1 1111
spec 1109 5 1622
spec 1621 0 1623
= 1119 1612
imp 1625 83
all 1626
imp 1627 83
imp 1628 83
all 1629
imp 1630 83
imp 971 1631
spec 1178 5 1179
spec 1632 1 1633
mp 857 1634 911
mp 1176 1624 1635
= 236 17
imp 1637 83
all 1638
imp 1639 83
spec 1127 5 1128
imp 861 1640
imp 1640 861
imp 1643 83
imp 1642 1644
spec 267 5 911
mp 1642 911 911
intro 1647
intro 1648
mp 1645 1646 1649
intro 1650
dne 1651
mp 861 1652 911
mp 1640 1641 1653
mp 1611 1636 1654
mp 1126 1604 1655
mp 262 1603 1656
intro 1657
mp 862 911 1658
mp 1643 911 911
intro 1660
intro 1661
mp 1645 1646 1662
intro 1663
dne 1664
spec 1223 5 1224
= 1031 850
imp 1667 83
all 1668
imp 1669 83
imp 1670 83
all 1671
imp 1672 83
imp 857 1673
imp 1038 1674
all 1675
spec 1110 5 1111
spec 1676 1 1677
spec 1108 0 1678
spec 1178 1 1179
spec 1177 5 1680
mp 1176 1681 1635
mp 857 1679 1682
spec 1127 1 1128
mp 263 911 911
intro 1685
intro 1686
mp 266 1597 1687
intro 1688
dne 1689
mp 258 1690 911
mp 262 1684 1691
mp 1126 1683 1692
mp 1611 1666 1693
mp 1640 1665 1694
intro 1695
mp 863 1659 1696
intro 1697
intro 1698
mp 867 911 1699
imp 861 83
+ 51 848
= 1702 850
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
all 1707
imp 1708 83
+ 51 236
= 849 1710
imp 1711 83
all 1712
imp 1713 83
imp 1714 83
all 1715
imp 1716 83
= 964 1710
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
imp 1709 971
imp 1724 1725
spec 1676 51 1677
spec 1726 1 1727
imp 225 514
= 237 111
imp 1730 83
all 1731
imp 1732 83
imp 1733 83
imp 235 1734
imp 1735 83
imp 231 1736
imp 1737 83
imp 1729 1738
imp 1739 83
imp 1740 83
all 1741
imp 818 83
all 1743
imp 1744 83
spec 548 5 911
spec 1745 224 1746
imp 225 487
= 237 126
imp 1749 83
all 1750
imp 1751 83
imp 1752 83
imp 235 1753
imp 1754 83
imp 231 1755
imp 1756 83
imp 1748 1757
imp 1758 83
imp 1759 249
imp 975 83
all 1760
imp 1761 1762
imp 1762 1761
imp 1764 83
imp 1763 1765
spec 841 17 911
mp 1763 911 911
intro 1768
intro 1769
mp 1766 1767 1770
intro 1771
dne 1772
mp 1761 1773 911
spec 1760 1 1774
mp 1740 1775 911
spec 1177 17 1680
+ 433 236
= 1119 1778
imp 1779 83
all 1780
imp 1781 83
imp 1782 83
all 1783
imp 1784 83
imp 1759 1785
= 1 126
imp 382 1787
= 516 433
imp 1789 83
all 1790
imp 1791 83
imp 1792 83
imp 427 1793
imp 1794 83
imp 414 1795
imp 1796 83
imp 1788 1797
imp 1798 83
+ 728 275
= 298 1800
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
all 1805
imp 1806 83
imp 1799 1807
all 1808
spec 538 17 911
spec 1809 224 1810
spec 1786 1 1811
mp 1740 1812 911
mp 1631 1777 1813
subst 1673 1 51 1776 1814
mp 1724 911 1815
intro 1816
gen 1817
mp 1742 1747 1818
intro 1819
dne 1820
mp 1717 1728 1821
= 1119 1710
imp 1823 83
all 1824
imp 1825 83
imp 1826 83
all 1827
imp 1828 83
spec 1177 51 1680
imp 248 83
all 1831
spec 548 1 911
spec 547 224 1833
imp 1740 249
all 1835
imp 1701 1836
imp 1836 1701
imp 1838 83
imp 1837 1839
spec 841 5 911
mp 1837 911 911
intro 1842
intro 1843
mp 1840 1841 1844
intro 1845
dne 1846
imp 975 861
imp 861 975
imp 1849 83
imp 1848 1850
mp 1849 911 911
intro 1852
intro 1853
mp 1851 911 1854
intro 1855
dne 1856
mp 861 1857 911
mp 975 911 1858
intro 1859
mp 1701 1847 1860
spec 1835 1 1861
mp 248 1862 911
imp 1740 1631
+ 433 275
= 298 1865
imp 1866 83
all 1867
imp 1868 83
imp 1869 83
all 1870
imp 1871 83
imp 818 1872
all 1873
spec 538 5 911
spec 1874 224 1875
spec 1864 1 1876
mp 248 1877 911
mp 1176 1681 1878
subst 971 1 51 1863 1879
mp 1717 911 1880
intro 1881
gen 1882
mp 1832 1834 1883
intro 1884
dne 1885
mp 1829 1830 1886
mp 1709 1822 1887
mp 857 911 1888
intro 1889
= 964 1055
imp 1891 83
all 1892
imp 1893 83
imp 1894 83
all 1895
imp 1896 83
imp 1078 971
imp 1897 1898
spec 1676 0 1677
spec 1899 1 1900
mp 1611 1901 1654
spec 1177 0 1680
mp 862 911 911
intro 1904
intro 1905
mp 865 911 1906
intro 1907
dne 1908
mp 861 1909 911
mp 258 1690 1910
mp 262 1684 1911
mp 1126 1903 1912
mp 1078 1902 1913
mp 857 911 1914
intro 1915
mp 1701 1890 1916
intro 1917
dne 1918
intro 1919
mp 868 1700 1920
intro 1921
gen 1922
gen 1923
mp 873 1596 1924
intro 1925
imp 225 249
= 237 51
imp 1928 83
all 1929
imp 1930 83
imp 1931 83
imp 235 1932
imp 1933 83
imp 231 1934
imp 1935 83
imp 1927 1936
imp 1937 83
imp 1938 249
all 1939
imp 847 1940
imp 1940 847
imp 1942 83
imp 1941 1943
spec 841 51 911
mp 1942 911 911
intro 1946
intro 1947
mp 1944 1945 1948
intro 1949
dne 1950
+ 224 1
= 1952 224
imp 1953 83
all 1954
imp 1955 83
= 1702 1710
imp 1957 83
all 1958
imp 1959 83
imp 1960 83
all 1961
imp 1962 83
+ 51 69
+ 51 70
= 1964 1965
imp 1966 83
all 1967
imp 1968 83
imp 1969 83
all 1970
imp 1971 83
= 1952 5
imp 1973 83
all 1974
imp 1975 83
imp 382 249
= 516 51
imp 1978 83
all 1979
imp 1980 83
imp 1981 83
imp 427 1982
imp 1983 83
imp 414 1984
imp 1985 83
imp 1977 1986
imp 1987 83
imp 1988 249
all 1989
imp 1976 1990
imp 1972 1991
= 1964 799
imp 1993 83
all 1994
imp 1995 83
imp 1996 83
all 1997
imp 1998 83
imp 1988 514
all 2000
imp 185 2001
imp 1999 2002
all 2003
spec 824 51 911
spec 2004 51 2005
spec 1992 224 2006
= 1119 850
imp 2008 83
all 2009
imp 2010 83
imp 2011 83
all 2012
imp 2013 83
spec 673 224 911
spec 2014 51 2015
mp 1963 2007 2016
+ 224 0
= 2018 224
spec 1954 0 911
= 2018 1
+ 51 51
= 1 224
= 1 2022
= 2022 1
+ 51 0
s 2026
= 2027 192
add0 51
law 2029
refl 2027
law 2031
subst 2028 2026 51 2030 2032
addS 51 0
law 2034
subst 2025 2027 224 2033 2035
refl 2022
law 2037
subst 2024 2022 224 2036 2038
refl 224
law 2040
subst 2023 224 2022 2039 2041
+ 2022 0
add0 2022
law 2044
+ 1 0
= 2018 2046
refl 2018
law 2048
subst 2047 224 2022 2039 2049
subst 2021 2043 2022 2045 2050
subst 2021 2022 224 2042 2051
mp 2019 2020 2052
intro 2053
mp 1956 2017 2054
mp 1940 1951 2055
mp 847 1926 2056
intro 2057
imp 1740 250
spec 252 5 911
spec 2059 1 2060
mp 248 2061 911
imp 190 1640
imp 1640 190
imp 2064 83
imp 2063 2065
= 236 111
imp 2067 83
all 2068
imp 2069 83
imp 190 2070
imp 2070 190
imp 2072 83
imp 2071 2073
imp 2074 83
imp 1740 2075
= 70 126
imp 2077 83
all 2078
imp 2079 83
imp 190 2080
imp 2080 190
imp 2082 83
imp 2081 2083
imp 2084 83
imp 818 2085
all 2086
spec 796 5 911
spec 2087 224 2088
spec 2076 1 2089
mp 248 2090 911
mp 2063 911 911
intro 2092
intro 2093
mp 2066 2091 2094
intro 2095
dne 2096
mp 190 2097 911
mp 1640 1665 2098
mp 861 911 2099
intro 2100
mp 191 2062 2101
intro 2102
gen 2103
intro 2104
mp 837 911 2105
= 0 51
= 218 51
imp 2108 83
all 2109
imp 2110 83
= 0 1
imp 2112 83
imp 341 2113
spec 188 0 911
spec 2114 51 2115
spec 222 0 911
mp 2111 2116 2117
spec 1835 1 911
mp 248 2119 911
imp 1740 190
all 2121
imp 861 2122
imp 2122 861
imp 2124 83
imp 2123 2125
spec 832 5 911
mp 2123 911 911
intro 2128
intro 2129
mp 2126 2127 2130
intro 2131
dne 2132
mp 861 2133 911
spec 2121 1 2134
mp 248 2135 911
refl 1
law 2137
subst 226 1 0 2136 2138
subst 2112 1 51 2120 2139
mp 2107 2118 2140
mp 83 911 2141
intro 2142
gen 2143
mp 1832 1834 2144
intro 2145
dne 2146
intro 2147
intro 2148
mp 838 2106 2149
intro 2150
gen 2151
mp 842 2058 2152
intro 2153
+ 111 69
+ 0 70
= 2155 2156
imp 2157 83
all 2158
imp 2159 83
imp 2160 83
all 2161
imp 2162 83
imp 527 190
all 2164
imp 341 2165
imp 2163 2166
spec 824 1 911
spec 823 0 2168
spec 2167 224 2169
mp 1126 2170 1692
= 2022 224
spec 229 51 911
mp 2172 2173 2042
intro 2174
mp 231 2171 2175
intro 2176
mp 828 911 2177
spec 2121 1 911
mp 248 2179 911
subst 971 1 0 2180 1879
mp 1611 911 2181
intro 2182
gen 2183
mp 1832 1834 2184
intro 2185
dne 2186
mp 1126 1604 2187
mp 262 1603 2188
intro 2189
mp 829 2178 2190
intro 2191
gen 2192
mp 833 2154 2193
intro 2194
= 454 17
imp 2196 83
all 2197
imp 2198 83
= 168 126
imp 2200 83
all 2201
imp 2202 83
imp 391 103
imp 2203 2204
imp 651 2205
all 2206
spec 641 5 911
spec 2207 1 2208
spec 639 17 2209
+ 433 147
= 2211 528
imp 2212 83
all 2213
imp 2214 83
imp 2215 83
all 2216
imp 2217 83
+ 728 316
= 315 2219
imp 2220 83
all 2221
imp 2222 83
imp 2223 83
all 2224
imp 2225 83
+ 728 314
= 2227 317
imp 2228 83
all 2229
imp 2230 83
imp 2231 83
all 2232
imp 2233 83
imp 2234 324
imp 2226 2235
+ 111 731
= 1302 2237
imp 2238 83
all 2239
imp 2240 83
imp 2241 83
all 2242
imp 2243 83
+ 111 729
+ 17 731
= 2245 2246
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
= 1302 2246
imp 2254 83
all 2255
imp 2256 83
imp 2257 83
all 2258
imp 2259 83
imp 2253 2260
imp 2244 2261
all 2262
all 2263
spec 663 5 911
spec 2264 1 2265
spec 661 111 2266
spec 2236 17 2267
imp 381 1787
= 489 433
imp 2270 83
all 2271
imp 2272 83
imp 2273 83
imp 366 2274
imp 2275 83
imp 387 2276
imp 2277 83
imp 2269 2278
imp 2279 83
= 325 2219
imp 2281 83
all 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 2280 2287
= 1 433
imp 382 2289
= 516 728
imp 2291 83
all 2292
imp 2293 83
imp 2294 83
imp 427 2295
imp 2296 83
imp 414 2297
imp 2298 83
imp 2290 2299
imp 2300 83
+ 1276 275
= 298 2302
imp 2303 83
all 2304
imp 2305 83
imp 2306 83
all 2307
imp 2308 83
imp 2301 2309
all 2310
spec 538 111 911
spec 2311 5 2312
spec 2288 1 2313
mp 818 2314 911
mp 1872 2268 2315
mp 2218 2316 911
mp 535 2210 2317
mp 815 911 911
intro 2319
intro 2320
mp 817 911 2321
intro 2322
dne 2323
= 218 344
imp 2325 83
all 2326
imp 2327 83
= 218 431
imp 2329 83
all 2330
imp 2331 83
= 432 5
imp 2333 83
all 2334
imp 2335 83
imp 2336 341
imp 2332 2337
imp 107 341
imp 414 2339
all 2340
spec 124 51 911
spec 2341 167 2342
spec 2338 5 2343
= 2 111
imp 2345 83
all 2346
imp 2347 83
imp 96 222
spec 174 0 911
spec 2349 17 2350
spec 96 17 911
mp 2348 2351 2352
mp 2328 2344 2353
mp 2199 2354 911
mp 414 2324 2355
mp 427 911 911
intro 2357
intro 2358
mp 813 2356 2359
intro 2360
dne 2361
mp 427 2318 2362
mp 2199 2363 911
intro 2364
gen 2365
intro 2366
intro 2367
gen 2368
gen 2369
gen 2370
mp 825 2195 2371
intro 2372
+ 126 147
= 2374 299
imp 2375 83
all 2376
imp 2377 83
imp 2378 83
all 2379
imp 2380 83
+ 0 316
= 325 2382
imp 2383 83
all 2384
imp 2385 83
imp 2386 83
all 2387
imp 2388 83
imp 2389 287
spec 312 5 911
spec 2390 17 2391
+ 433 314
= 2393 317
imp 2394 83
all 2395
imp 2396 83
imp 2397 83
all 2398
imp 2399 83
+ 17 562
= 2401 575
imp 2402 83
all 2403
imp 2404 83
imp 2405 83
all 2406
imp 2407 83
imp 651 2408
all 2409
spec 336 5 911
spec 2410 1 2411
spec 334 17 2412
+ 433 316
= 325 2414
imp 2415 83
all 2416
imp 2417 83
imp 2418 83
all 2419
imp 2420 83
imp 500 2421
spec 1809 5 1810
spec 2422 1 2423
mp 527 2424 911
mp 535 2413 2425
subst 2400 1 0 911 2426
mp 2381 2392 2427
intro 2428
mp 789 911 2429
imp 381 190
= 489 0
imp 2432 83
all 2433
imp 2434 83
imp 2435 83
imp 366 2436
imp 2437 83
imp 387 2438
imp 2439 83
imp 2431 2440
imp 2441 83
imp 2442 83
all 2443
imp 781 83
all 2445
imp 2446 83
spec 548 0 911
spec 2447 5 2448
= 111 0
imp 2450 190
= 218 126
imp 2452 83
all 2453
imp 2454 83
+ 316 5
= 2456 0
imp 2457 83
all 2458
imp 2459 83
imp 2460 83
imp 391 2461
imp 2462 83
imp 2455 2463
imp 2464 83
imp 2451 2465
imp 2466 83
imp 2467 190
spec 783 17 911
spec 2468 1 2469
mp 2442 2470 911
= 2393 2382
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
all 2476
imp 2477 83
imp 2478 103
imp 103 2478
imp 2480 83
imp 2479 2481
= 17 126
imp 2450 2483
= 454 126
imp 2485 83
all 2486
imp 2487 83
+ 316 111
= 2489 433
imp 2490 83
all 2491
imp 2492 83
imp 2493 83
imp 2488 2494
imp 2495 83
imp 2455 2496
imp 2497 83
imp 2484 2498
imp 2499 83
+ 728 562
+ 0 565
= 2501 2502
imp 2503 83
all 2504
imp 2505 83
imp 2506 83
all 2507
imp 2508 83
imp 2509 475
imp 475 2509
imp 2511 83
imp 2510 2512
imp 2513 83
imp 2467 2514
imp 2500 2515
= 5 433
imp 692 2517
= 703 728
imp 2519 83
all 2520
imp 2521 83
imp 2522 83
imp 702 2523
imp 2524 83
imp 698 2525
imp 2526 83
imp 2518 2527
imp 2528 83
imp 692 190
= 716 0
imp 2531 83
all 2532
imp 2533 83
imp 2534 83
imp 468 2535
imp 2536 83
imp 698 2537
imp 2538 83
imp 2530 2539
imp 2540 83
+ 1276 729
+ 0 731
= 2542 2543
imp 2544 83
all 2545
imp 2546 83
imp 2547 83
all 2548
imp 2549 83
imp 2550 103
imp 103 2550
imp 2552 83
imp 2551 2553
imp 2554 83
imp 2541 2555
imp 2529 2556
all 2557
= 433 0
= 5 728
imp 2559 2560
= 218 728
imp 2562 83
all 2563
imp 2564 83
= 168 728
imp 2566 83
all 2567
imp 2568 83
+ 731 17
= 2570 1276
imp 2571 83
all 2572
imp 2573 83
imp 2574 83
imp 2569 2575
imp 2576 83
imp 2565 2577
imp 2578 83
imp 2561 2579
imp 2580 83
imp 2559 514
= 7 728
imp 2583 83
all 2584
imp 2585 83
+ 731 5
= 2587 111
imp 2588 83
all 2589
imp 2590 83
imp 2591 83
imp 2586 2592
imp 2593 83
imp 2565 2594
imp 2595 83
imp 2582 2596
imp 2597 83
v n8
+ 2599 1277
+ 126 1279
= 2600 2601
imp 2602 83
all 2603
imp 2604 83
imp 2605 83
all 2606
imp 2607 83
imp 2608 103
imp 103 2608
imp 2610 83
imp 2609 2611
imp 2612 83
imp 2598 2613
imp 2581 2614
all 2615
all 2616
= 728 0
imp 2618 693
= 218 1276
imp 2620 83
all 2621
imp 2622 83
= 168 1276
imp 2624 83
all 2625
imp 2626 83
+ 1279 17
= 2628 126
imp 2629 83
all 2630
imp 2631 83
imp 2632 83
imp 2627 2633
imp 2634 83
imp 2623 2635
imp 2636 83
imp 2619 2637
imp 2638 83
imp 2618 514
= 7 1276
imp 2641 83
all 2642
imp 2643 83
+ 1279 5
= 2645 111
imp 2646 83
all 2647
imp 2648 83
imp 2649 83
imp 2644 2650
imp 2651 83
imp 2623 2652
imp 2653 83
imp 2640 2654
imp 2655 83
* 2599 5
+ 433 2657
* 2599 1
+ 126 2659
= 2658 2660
imp 2661 83
all 2662
imp 2663 83
imp 2664 83
all 2665
imp 2666 83
imp 2667 103
imp 103 2667
imp 2669 83
imp 2668 2670
imp 2671 83
imp 2656 2672
imp 2639 2673
all 2674
all 2675
all 2676
spec 750 17 911
spec 2677 111 2678
spec 2617 0 2679
spec 2558 5 2680
spec 2516 1 2681
mp 764 2682 911
mp 2442 2683 911
mp 2479 911 911
intro 2685
intro 2686
mp 2482 2684 2687
intro 2688
dne 2689
= 275 126
imp 2691 83
all 2692
imp 2693 83
= 316 5
imp 2695 83
all 2696
imp 2697 83
= 2401 2502
imp 2699 83
all 2700
imp 2701 83
imp 2702 83
all 2703
imp 2704 83
imp 2698 2705
spec 594 17 911
spec 2706 111 2707
mp 2694 2708 911
mp 2478 2690 2709
subst 475 1 0 2471 2710
mp 382 911 2711
intro 2712
gen 2713
mp 2444 2449 2714
intro 2715
dne 2716
intro 2717
mp 790 2430 2718
intro 2719
intro 2720
gen 2721
gen 2722
gen 2723
mp 797 2373 2724
intro 2725
= 0 0
imp 382 2727
+ 70 0
= 2729 0
imp 2730 83
all 2731
imp 2732 83
imp 2733 83
imp 414 2734
imp 2735 83
imp 414 2736
imp 2737 83
imp 2728 2738
imp 2739 83
= 753 0
imp 2741 83
all 2742
imp 2743 83
imp 2744 83
imp 636 2745
imp 2746 83
imp 387 2747
imp 2748 83
imp 383 2749
imp 2750 83
imp 2442 103
imp 2751 2752
imp 2450 382
+ 316 17
= 2755 0
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
imp 2203 2760
imp 2761 83
imp 2455 2762
imp 2763 83
imp 2754 2764
imp 2765 83
imp 2467 103
imp 2766 2767
all 2768
all 2753
all 2770
spec 769 0 911
spec 2771 5 2772
spec 2769 1 2773
spec 2753 0 2774
mp 781 2775 911
refl 0
law 2777
intro 2778
mp 2728 911 2779
mp 414 911 911
* 5 0
+ 2782 0
= 2783 0
spec 2731 0 911
* 17 0
+ 2786 0
= 2787 1
+ 0 0
add0 0
law 2790
= 2787 2046
mul0 5
law 2793
refl 2783
law 2795
subst 2792 2782 0 2794 2796
subst 2788 2789 0 2791 2797
mp 2784 2785 2798
intro 2799
mp 2733 2781 2800
intro 2801
intro 2802
mp 2737 2780 2803
intro 2804
mp 2740 2776 2805
intro 2806
gen 2807
gen 2808
mp 784 2726 2809
intro 2810
imp 381 83
imp 2488 755
imp 2813 83
= 2755 433
imp 2815 83
all 2816
imp 2817 83
imp 2818 83
imp 2203 2819
imp 2820 83
= 111 17
imp 458 2816
imp 2823 83
imp 2822 83
imp 103 2825
= 432 433
imp 2827 83
all 2828
imp 2829 83
+ 314 111
= 2831 433
imp 2832 83
imp 2830 2833
imp 2834 83
+ 434 1
= 2836 728
imp 2837 83
all 2838
imp 2839 83
* 433 17
+ 2841 126
= 2842 728
imp 2843 83
imp 2840 2844
imp 2845 83
+ 562 1
= 2847 728
imp 2848 83
imp 2586 2849
imp 2850 83
= 126 1
imp 2852 83
imp 37 2853
imp 2854 83
imp 2851 2855
imp 2846 2856
s 728
+ 2858 1
= 2859 1276
imp 2860 83
all 2861
imp 2862 83
* 728 111
+ 2864 433
= 2865 1276
imp 2866 83
imp 2863 2867
imp 2868 83
+ 729 1
= 2870 1276
imp 2871 83
imp 2644 2872
imp 2873 83
= 433 1
imp 2875 83
imp 474 2876
imp 2877 83
imp 2874 2878
imp 2869 2879
all 2880
= 454 2599
imp 2882 83
all 2883
imp 2884 83
* 1276 126
+ 2886 17
= 2887 2599
imp 2888 83
imp 2885 2889
imp 2890 83
= 7 2599
imp 2892 83
all 2893
imp 2894 83
+ 1277 1
= 2896 2599
imp 2897 83
imp 2895 2898
imp 2899 83
= 126 5
imp 2901 476
imp 2902 83
imp 2900 2903
imp 2891 2904
all 2905
all 2906
v n9
= 454 2908
imp 2909 83
all 2910
imp 2911 83
* 2599 111
+ 2913 17
= 2914 2908
imp 2915 83
imp 2912 2916
imp 2917 83
= 7 2908
imp 2919 83
all 2920
imp 2921 83
+ 2657 1
= 2923 2908
imp 2924 83
imp 2922 2925
imp 2926 83
imp 2927 478
imp 2918 2928
all 2929
all 2930
all 2931
v n10
= 460 2933
imp 2934 83
imp 458 2935
imp 2936 83
= 469 2933
imp 2938 83
imp 468 2939
imp 2940 83
imp 2941 478
imp 2937 2942
all 2943
all 2944
all 2945
all 2946
spec 485 433 911
spec 2947 126 2948
spec 2932 5 2949
spec 2907 111 2950
spec 2881 1 2951
spec 2857 17 2952
mp 2835 2953 911
mp 2824 2954 911
mp 2822 911 911
intro 2956
intro 2957
mp 2826 2955 2958
intro 2959
dne 2960
intro 2961
mp 458 911 911
mp 2815 2963 911
intro 2964
mp 2824 2962 2965
mp 2822 911 2966
intro 2967
gen 2968
mp 2817 911 2969
intro 2970
dne 2971
intro 2972
mp 2818 911 911
intro 2974
intro 2975
mp 2820 911 2976
intro 2977
dne 2978
mp 2818 2973 2979
intro 2980
mp 2203 911 911
intro 2982
intro 2983
mp 2820 911 2984
intro 2985
dne 2986
mp 2203 2981 2987
intro 2988
= 5 126
imp 2450 2990
imp 2455 2821
imp 2992 83
imp 2991 2993
mp 2992 911 911
intro 2995
intro 2996
mp 2994 911 2997
intro 2998
dne 2999
= 0 111
imp 3001 83
= 2 126
imp 3003 83
all 3004
imp 3005 83
imp 2113 341
imp 96 3007
spec 209 0 911
spec 3008 111 3009
spec 96 111 911
mp 3006 3010 3011
subst 190 0 111 911 2778
mp 2450 911 3013
intro 3014
mp 3002 3012 3015
mp 2455 3000 3016
mp 2821 2989 3017
intro 3018
mp 2488 911 911
mp 754 3020 911
intro 3021
mp 2814 3019 3022
mp 37 911 3023
intro 3024
gen 3025
mp 756 911 3026
intro 3027
dne 3028
intro 3029
mp 757 911 911
intro 3031
intro 3032
mp 759 911 3033
intro 3034
dne 3035
mp 757 3030 3036
intro 3037
mp 636 911 911
intro 3039
intro 3040
mp 759 911 3041
intro 3042
dne 3043
mp 636 3038 3044
intro 3045
mp 761 911 911
intro 3047
intro 3048
mp 763 911 3049
intro 3050
dne 3051
= 0 17
imp 3053 83
spec 3008 17 3009
mp 2348 3055 2352
subst 190 0 17 911 2778
mp 381 911 3057
intro 3058
mp 3054 3056 3059
mp 387 3052 3060
mp 760 3046 3061
mp 103 911 3062
intro 3063
mp 488 911 911
intro 3065
intro 3066
mp 499 911 3067
intro 3068
dne 3069
mp 381 3070 911
subst 226 1 111 3071 2138
mp 752 911 911
intro 3073
intro 3074
mp 763 911 3075
intro 3076
dne 3077
mp 381 3078 911
subst 475 111 1 3072 3079
mp 103 911 3080
intro 3081
mp 2812 3064 3082
intro 3083
dne 3084
intro 3085
intro 3086
gen 3087
gen 3088
gen 3089
gen 3090
mp 770 2811 3091
intro 3092
imp 692 83
+ 126 1277
+ 17 1279
= 3095 3096
imp 3097 83
all 3098
imp 3099 83
imp 3100 83
all 3101
imp 3102 83
= 454 728
imp 3104 83
all 3105
imp 3106 83
imp 2586 475
imp 3107 3108
imp 3103 3109
+ 111 2657
+ 17 2659
= 3111 3112
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
all 3117
imp 3118 83
imp 2644 103
imp 2627 3120
imp 3119 3121
all 3122
spec 641 126 911
spec 3123 5 3124
spec 3110 1 3125
= 730 2246
imp 3127 83
all 3128
imp 3129 83
imp 3130 83
all 3131
imp 3132 83
+ 433 731
= 2245 3134
imp 3135 83
all 3136
imp 3137 83
imp 3138 83
all 3139
imp 3140 83
+ 728 1279
= 3095 3142
imp 3143 83
all 3144
imp 3145 83
imp 3146 83
all 3147
imp 3148 83
= 1518 3096
imp 3150 83
all 3151
imp 3152 83
imp 3153 83
all 3154
imp 3155 83
imp 3156 3103
imp 3149 3157
+ 111 2659
= 2658 3159
imp 3160 83
all 3161
imp 3162 83
imp 3163 83
all 3164
imp 3165 83
= 2658 3112
imp 3167 83
all 3168
imp 3169 83
imp 3170 83
all 3171
imp 3172 83
imp 3119 3173
imp 3166 3174
all 3175
* 2908 5
+ 126 3177
* 2908 1
+ 111 3179
= 3178 3180
imp 3181 83
all 3182
imp 3183 83
imp 3184 83
all 3185
imp 3186 83
+ 111 3177
+ 17 3179
= 3188 3189
imp 3190 83
all 3191
imp 3192 83
imp 3193 83
all 3194
imp 3195 83
= 3178 3189
imp 3197 83
all 3198
imp 3199 83
imp 3200 83
all 3201
imp 3202 83
imp 3196 3203
imp 3187 3204
all 3205
all 3206
spec 663 126 911
spec 3207 5 3208
spec 3176 111 3209
spec 3158 1 3210
imp 2559 1787
= 2587 433
imp 3213 83
all 3214
imp 3215 83
imp 3216 83
imp 2586 3217
imp 3218 83
imp 2565 3219
imp 3220 83
imp 3212 3221
imp 3222 83
+ 17 1277
= 3224 3142
imp 3225 83
all 3226
imp 3227 83
imp 3228 83
all 3229
imp 3230 83
imp 3223 3231
spec 2311 126 2312
spec 3232 5 3233
mp 714 3234 911
mp 3141 3211 3235
+ 433 1277
= 3237 3096
imp 3238 83
all 3239
imp 3240 83
imp 3241 83
all 3242
imp 3243 83
imp 3244 3156
imp 1526 3245
+ 1276 2657
= 3247 3159
imp 3248 83
all 3249
imp 3250 83
imp 3251 83
all 3252
imp 3253 83
= 3247 3112
imp 3255 83
all 3256
imp 3257 83
imp 3258 83
all 3259
imp 3260 83
imp 3119 3261
imp 3254 3262
all 3263
spec 3207 111 3208
spec 3264 17 3265
spec 3246 1 3266
mp 739 3267 911
+ 17 729
= 3269 732
imp 3270 83
all 3271
imp 3272 83
imp 3273 83
all 3274
imp 3275 83
+ 111 1277
= 3277 3096
imp 3278 83
all 3279
imp 3280 83
imp 3281 83
all 3282
imp 3283 83
+ 111 1279
= 3224 3285
imp 3286 83
all 3287
imp 3288 83
imp 3289 83
all 3290
imp 3291 83
imp 3284 3292
+ 17 2657
= 3294 3159
imp 3295 83
all 3296
imp 3297 83
imp 3298 83
all 3299
imp 3300 83
imp 3119 3301
all 3302
spec 336 126 911
spec 3303 1 3304
spec 3293 17 3305
imp 2559 487
= 2587 126
imp 3308 83
all 3309
imp 3310 83
imp 3311 83
imp 2586 3312
imp 3313 83
imp 2565 3314
imp 3315 83
imp 3307 3316
imp 3317 83
= 3224 1519
imp 3319 83
all 3320
imp 3321 83
imp 3322 83
all 3323
imp 3324 83
imp 3318 3325
spec 1809 126 1810
spec 3326 1 3327
mp 727 3328 911
mp 3276 3306 3329
mp 2260 3268 3330
mp 3133 3236 3331
mp 2253 3126 3332
mp 711 911 911
intro 3334
intro 3335
mp 713 911 3336
intro 3337
dne 3338
= 0 126
imp 3340 83
= 2 433
imp 3342 83
all 3343
imp 3344 83
spec 3008 126 3009
spec 96 126 911
mp 3345 3346 3347
subst 190 0 126 911 2778
mp 692 911 3349
intro 3350
mp 3341 3348 3351
mp 698 3339 3352
mp 702 911 911
intro 3354
intro 3355
mp 709 3353 3356
intro 3357
dne 3358
mp 702 3333 3359
mp 724 911 911
intro 3361
intro 3362
mp 726 911 3363
intro 3364
dne 3365
mp 698 3366 3352
mp 468 911 911
intro 3368
intro 3369
mp 722 3367 3370
intro 3371
dne 3372
mp 468 3360 3373
mp 103 911 3374
intro 3375
mp 715 911 911
intro 3377
intro 3378
mp 726 911 3379
intro 3380
dne 3381
mp 692 3382 911
subst 226 1 17 3383 2138
+ 433 675
+ 126 48
= 3385 3386
imp 3387 83
all 3388
imp 3389 83
imp 3390 83
all 3391
imp 3392 83
imp 3393 2822
imp 2822 3393
imp 3395 83
imp 3394 3396
+ 728 675
= 3398 677
imp 3399 83
all 3400
imp 3401 83
imp 3402 83
all 3403
imp 3404 83
imp 3405 2852
imp 2852 3405
imp 3407 83
imp 3406 3408
imp 3409 83
spec 690 111 911
spec 3410 17 3411
mp 3394 911 911
intro 3413
intro 3414
mp 3397 3412 3415
intro 3416
dne 3417
+ 728 69
+ 433 70
= 3419 3420
imp 3421 83
all 3422
imp 3423 83
imp 3424 83
all 3425
imp 3426 83
subst 3427 126 0 911 911
mp 3393 3418 3428
subst 2852 17 1 3384 3429
mp 694 911 911
intro 3431
intro 3432
mp 713 911 3433
intro 3434
dne 3435
mp 692 3436 911
subst 475 111 1 3430 3437
mp 103 911 3438
intro 3439
mp 3094 3376 3440
intro 3441
dne 3442
intro 3443
mp 740 911 3444
= 2245 732
imp 3446 83
all 3447
imp 3448 83
imp 3449 83
all 3450
imp 3451 83
= 730 2237
imp 3453 83
all 3454
imp 3455 83
imp 3456 83
all 3457
imp 3458 83
= 1518 2601
imp 3460 83
all 3461
imp 3462 83
imp 3463 83
all 3464
imp 3465 83
imp 3103 3156
imp 3466 3467
spec 3264 5 3265
spec 3468 17 3469
= 3224 2601
imp 3471 83
all 3472
imp 3473 83
imp 3474 83
all 3475
imp 3476 83
imp 3103 3477
spec 3303 5 3304
spec 3478 111 3479
mp 3141 3480 3235
mp 3459 3470 3481
refl 5
law 3483
subst 514 5 1 911 3484
subst 3325 1 5 3485 3329
mp 3452 3482 3486
intro 3487
mp 741 3445 3488
intro 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
gen 3496
mp 751 3093 3497
intro 3498
* 0 17
+ 126 3500
= 3501 1
= 676 1
+ 17 0
add0 17
law 3505
= 676 112
spec 49 1 911
refl 677
law 3509
subst 3507 48 0 3508 3510
subst 3503 3504 17 3506 3511
subst 3502 677 17 3512 911
= 1 3501
+ 111 0
add0 111
law 3516
= 3501 127
spec 49 5 911
refl 676
law 3520
subst 3518 675 0 3519 3521
subst 3502 3515 111 3517 3522
subst 3514 676 111 3523 3521
subst 2852 676 17 3513 3524
mp 2822 911 3525
intro 3526
gen 3527
mp 680 911 3528
intro 3529
dne 3530
mp 37 911 3531
intro 3532
gen 3533
mp 683 911 3534
intro 3535
dne 3536
intro 3537
mp 685 911 3538
+ 126 675
= 3540 677
imp 3541 83
all 3542
imp 3543 83
imp 3544 83
all 3545
imp 3546 83
+ 17 675
= 3548 677
imp 3549 83
all 3550
imp 3551 83
imp 3552 83
all 3553
imp 3554 83
spec 673 0 911
spec 3555 5 3556
subst 3547 5 1 911 3557
intro 3558
mp 686 3539 3559
intro 3560
gen 3561
gen 3562
mp 691 3499 3563
intro 3564
+ 5 2786
+ 5 70
= 3566 3567
imp 3568 83
all 3569
imp 3570 83
spec 670 0 911
+ 1 2782
= 3573 3573
spec 3569 0 911
refl 3573
law 3576
mp 3574 3575 3577
intro 3578
mp 3571 3572 3579
intro 3580
gen 3581
gen 3582
mp 674 3565 3583
intro 3584
= 3237 2601
imp 3586 83
all 3587
imp 3588 83
imp 3589 83
all 3590
+ 433 2659
= 3247 3592
imp 3593 83
all 3594
imp 3595 83
imp 3596 83
all 3597
imp 3598 83
+ 2599 3177
+ 728 3179
= 3600 3601
imp 3602 83
all 3603
imp 3604 83
imp 3605 83
all 3606
imp 3607 83
* 2599 132
+ 1276 3609
= 3610 3592
imp 3611 83
all 3612
imp 3613 83
spec 3606 134 911
* 1276 134
+ 728 3616
* 1276 25
+ 126 3618
= 3617 3619
spec 3612 25 911
= 3610 1
+ 1542 1277
* 2599 126
+ 1276 3624
* 2599 17
+ 3625 3626
= 3627 1
* 1276 17
+ 433 3629
+ 3630 1277
+ 728 2913
+ 3632 3626
= 3633 1
+ 3237 3629
+ 728 3626
+ 3636 2913
= 3637 1
+ 2601 3629
+ 2658 2913
= 3640 1
* 1 1276
+ 1383 126
+ 3642 3643
* 2599 134
+ 433 3645
= 1 3646
= 3646 1
+ 3642 1383
+ 126 3649
* 5 2599
* 111 2599
+ 3651 3652
+ 433 3653
= 3654 1
+ 126 1383
+ 3642 3656
+ 433 3652
+ 3651 3658
+ 3651 1
= 3659 3660
spec 1426 1383 1427
refl 3657
law 3663
subst 3661 3656 3643 3662 3664
+ 433 3660
+ 3651 1424
= 3666 3667
+ 728 8
+ 728 1
+ 5 3670
= 3669 3671
all 3672
spec 34 126 911
spec 3673 3642 3674
spec 3668 1383 3675
subst 3655 3657 3644 3665 3676
= 3646 1424
= 3645 1
* 1276 42
* 2599 623
= 3681 1
+ 1279 3629
+ 2657 2913
= 3684 1
+ 3642 3629
+ 3651 2913
= 3687 3660
* 1 2599
= 2659 3689
spec 66 1276 911
spec 3690 17 3691
refl 3686
law 3693
subst 3688 3629 1383 3692 3694
+ 1 2913
= 3684 3696
spec 3690 1 3691
refl 3683
law 3699
subst 3697 1279 3642 3698 3700
subst 3685 3686 3649 3695 3701
* 2599 8
+ 2657 2659
= 3703 3704
* 2908 8
+ 3177 3179
= 3706 3707
all 3708
spec 74 1276 911
spec 3709 1 3710
spec 3705 17 3711
subst 3682 3683 3649 3702 3712
= 3645 2659
= 112 1393
spec 15 17 911
spec 3715 1 3716
refl 3618
law 3718
subst 3714 25 42 3717 3719
subst 3679 3680 3649 3713 3720
refl 3619
law 3722
subst 3678 3618 3649 3721 3723
subst 3648 3650 3644 3677 3724
subst 3647 3619 3644 3725 3723
+ 3642 126
+ 3727 1383
+ 3651 433
+ 3729 3652
= 3730 1
+ 3729 1
= 3732 3667
* 17 2908
+ 3734 5
+ 3735 1
+ 3734 8
= 3736 3737
all 3738
spec 23 3642 911
spec 3739 126 3740
spec 3733 1383 3741
subst 3731 3657 3644 3665 3742
+ 3727 3629
+ 3729 2913
= 3745 3732
refl 3744
law 3747
subst 3746 3629 1383 3692 3748
= 3640 3696
= 2658 1
+ 126 3642
spec 1426 3642 1427
= 2658 1424
refl 2601
law 3755
subst 3754 1279 3642 3698 3756
subst 3751 3752 3727 3753 3757
refl 3639
law 3759
subst 3750 2601 3727 3758 3760
subst 3641 3744 3728 3749 3761
subst 3641 3728 3644 3743 3762
subst 3641 3644 3619 3726 3763
= 3637 3696
refl 3635
law 3766
subst 3765 3237 2601 911 3767
subst 3638 3639 3619 3764 3768
* 5 1276
+ 1383 433
+ 3770 3771
= 1 3637
+ 3770 433
+ 3774 1383
* 17 2599
+ 3776 728
+ 3777 3652
= 3778 1
+ 433 1383
+ 3770 3780
+ 728 3652
+ 3776 3782
+ 3776 1
= 3783 3784
+ 1 728
= 3670 3786
spec 15 433 911
spec 3787 1383 3788
refl 3781
law 3790
subst 3785 3780 3771 3789 3791
+ 3777 1
+ 3776 3670
= 3793 3794
* 111 2908
+ 3796 5
+ 3797 1
+ 3796 8
= 3798 3799
all 3800
spec 23 3770 911
spec 3801 433 3802
spec 3795 1383 3803
subst 3779 3781 3772 3792 3804
+ 3774 3629
+ 3777 2913
= 3807 3793
refl 3806
law 3809
subst 3808 3629 1383 3692 3810
= 3636 1
+ 433 3770
spec 3787 3770 3788
= 3636 3670
spec 3690 5 3691
refl 3237
law 3817
subst 3815 1277 3770 3816 3818
subst 3812 3813 3774 3814 3819
subst 3765 3237 3774 3820 3767
subst 3638 3806 3775 3811 3821
subst 3638 3775 3772 3805 3822
subst 3773 3635 3772 3823 3767
+ 3771 3770
+ 3652 728
+ 3826 3776
= 3827 1
+ 1383 3774
+ 3652 3784
+ 3652 1
+ 3776 3831
= 3830 3832
* 126 2908
+ 3834 8
+ 3834 1
+ 5 3836
= 3835 3837
all 3838
spec 34 1383 911
spec 3839 3770 3840
spec 3833 433 3841
+ 1383 3813
+ 728 3776
+ 3652 3844
= 3845 3831
refl 3843
law 3847
subst 3846 3813 3774 3814 3848
+ 3826 1
+ 3652 3670
= 3850 3851
+ 3834 5
+ 3853 1
= 3854 3835
all 3855
spec 23 1383 911
spec 3856 433 3857
spec 3852 3770 3858
subst 3828 3843 3829 3849 3859
subst 3828 3829 3772 3842 3860
+ 3771 1277
+ 3826 3626
= 3863 3850
refl 3862
law 3865
subst 3864 1277 3770 3816 3866
+ 1 3626
= 3633 3868
= 3632 1
= 3632 3670
refl 3630
law 3872
subst 3871 3629 1383 3692 3873
subst 3870 3780 3771 3789 3874
refl 3631
law 3876
subst 3869 3630 3771 3875 3877
subst 3634 3862 3825 3867 3878
subst 3634 3825 3772 3861 3879
subst 3634 3772 3635 3824 3880
subst 3634 3635 3619 3769 3881
= 3627 3868
refl 3623
law 3884
subst 3883 1542 3630 911 3885
subst 3628 3631 3619 3882 3886
+ 1435 728
+ 3770 3888
= 1 3627
+ 3888 3770
* 126 2599
+ 3892 1276
+ 3893 3776
= 3894 1
+ 3770 728
+ 1435 3896
+ 3892 3784
+ 3892 1
+ 3776 3899
= 3898 3900
* 433 2908
+ 3902 8
+ 3902 1
+ 5 3904
= 3903 3905
all 3906
spec 34 1435 911
spec 3907 3770 3908
spec 3901 728 3909
+ 728 3770
+ 1435 3911
+ 1276 3776
+ 3892 3913
= 3914 3899
+ 1276 1
+ 1 1276
= 3916 3917
spec 15 728 911
spec 3918 3770 3919
refl 3912
law 3921
subst 3915 3911 3896 3920 3922
+ 3893 1
+ 3892 3916
= 3924 3925
+ 3902 5
+ 3927 1
= 3928 3903
all 3929
spec 23 1435 911
spec 3930 728 3931
spec 3926 3770 3932
subst 3895 3912 3897 3923 3933
subst 3895 3897 3889 3910 3934
+ 3888 1277
+ 3893 3626
= 3937 3924
refl 3936
law 3939
subst 3938 1277 3770 3816 3940
= 3625 1
+ 728 1435
spec 3918 1435 3919
= 3625 3916
spec 3690 111 3691
refl 1542
law 3947
subst 3945 1541 1435 3946 3948
subst 3942 3943 3888 3944 3949
subst 3883 1542 3888 3950 3885
subst 3628 3936 3891 3941 3951
subst 3628 3891 3889 3935 3952
subst 3890 3623 3889 3953 3885
+ 3770 1435
+ 728 3955
+ 3776 3892
+ 1276 3957
= 3958 1
+ 3770 3943
+ 1276 3892
+ 3776 3961
= 3962 3784
refl 3960
law 3964
subst 3963 3943 3888 3944 3965
+ 1276 3784
+ 3776 3916
= 3967 3968
+ 2599 8
+ 2599 1
+ 5 3971
= 3970 3972
all 3973
spec 34 728 911
spec 3974 3770 3975
spec 3969 1435 3976
subst 3959 3960 3889 3966 3977
= 3610 3916
= 3609 1
* 1276 623
* 2599 561
= 3982 1
+ 1277 1541
+ 3626 3624
= 3985 1
+ 3770 1541
+ 3776 3624
= 3988 3784
refl 3987
law 3990
subst 3989 1541 1435 3946 3991
+ 1 3624
= 3985 3993
refl 3984
law 3995
subst 3994 1277 3770 3816 3996
subst 3986 3987 3955 3992 3997
* 2599 25
+ 3626 2659
= 3999 4000
spec 3709 5 3710
spec 4001 111 4002
subst 3983 3984 3955 3998 4003
= 3609 2659
spec 1334 5 1335
refl 3616
law 4007
subst 4005 134 623 4006 4008
subst 3980 3981 3955 4004 4009
refl 3617
law 4011
subst 3979 3616 3955 4010 4012
subst 3622 3956 3889 3978 4013
subst 3622 3889 3623 3954 4014
subst 3622 3623 3619 3887 4015
mp 3620 3621 4016
intro 4017
mp 3614 3615 4018
intro 4019
mp 3608 911 4020
intro 4021
gen 4022
mp 3588 911 4023
intro 4024
dne 4025
mp 3599 911 4026
intro 4027
gen 4028
mp 3591 911 4029
intro 4030
dne 4031
mp 3466 911 4032
intro 4033
gen 4034
mp 578 911 4035
intro 4036
dne 4037
mp 3459 911 4038
intro 4039
gen 4040
mp 581 911 4041
intro 4042
dne 4043
intro 4044
intro 4045
gen 4046
gen 4047
gen 4048
gen 4049
mp 664 3585 4050
intro 4051
= 8 111
imp 4053 83
all 4054
imp 4055 83
imp 4056 475
imp 120 4057
spec 213 5 911
spec 4058 1 4059
+ 5 126
= 454 4061
imp 4062 83
all 4063
imp 4064 83
imp 4065 120
imp 658 4066
+ 5 433
= 168 4068
imp 4069 83
all 4070
imp 4071 83
imp 4072 107
imp 2253 4073
all 4074
spec 631 17 911
spec 4075 5 4076
spec 4067 1 4077
mp 324 4078 911
= 112 623
imp 4080 83
all 4081
imp 4082 83
= 127 5
imp 4084 83
all 4085
imp 4086 83
= 454 5
imp 4088 83
all 4089
imp 4090 83
imp 4087 4091
imp 2488 4092
= 432 17
imp 4094 83
all 4095
imp 4096 83
imp 107 2336
imp 4097 4098
all 4099
spec 124 6 911
spec 4100 17 4101
spec 4093 42 4102
mp 636 4103 911
= 25 42
spec 4081 1 911
mp 4105 4106 3717
intro 4107
mp 4083 4104 4108
mp 627 4079 4109
mp 107 4060 4110
= 7 564
imp 4112 83
all 4113
imp 4114 83
= 168 4061
imp 4116 83
all 4117
imp 4118 83
imp 4119 107
imp 651 4120
spec 4075 1 4076
spec 4121 5 4122
+ 126 565
= 2401 4124
imp 4125 83
all 4126
imp 4127 83
imp 4128 83
all 4129
imp 4130 83
imp 658 4131
= 3269 2237
imp 4133 83
all 4134
imp 4135 83
imp 4136 83
all 4137
imp 4138 83
imp 2253 4139
all 4140
spec 336 17 911
spec 4141 5 4142
spec 4132 1 4143
mp 324 4144 911
mp 333 4123 4145
= 112 564
imp 4147 83
all 4148
imp 4149 83
imp 4087 185
imp 2203 4151
+ 5 17
imp 107 4091
imp 2199 4154
all 4155
spec 124 192 911
spec 4156 17 4157
spec 4152 4153 4158
mp 366 4159 911
= 18 4153
spec 4148 5 911
spec 3715 5 3716
mp 4161 4162 4163
intro 4164
mp 4150 4160 4165
mp 4115 4146 4166
mp 203 4111 4167
intro 4168
intro 4169
intro 4170
gen 4171
gen 4172
gen 4173
mp 642 4052 4174
intro 4175
= 168 17
imp 4177 83
all 4178
imp 4179 83
spec 180 5 911
+ 623 1
= 4182 17
imp 4183 83
all 4184
imp 4185 83
= 454 561
imp 4187 83
all 4188
imp 4189 83
+ 561 1
= 4191 5
imp 4192 83
all 4193
imp 4194 83
imp 4195 4091
imp 4190 4196
spec 4100 42 4101
spec 4197 5 4198
mp 627 4199 911
imp 185 4195
imp 651 4201
+ 17 433
+ 4203 1
= 4204 5
imp 4205 83
all 4206
imp 4207 83
imp 185 4208
imp 2253 4209
all 4210
spec 621 17 911
spec 4211 1 4212
spec 4202 5 4213
mp 333 4214 4145
imp 120 83
imp 4216 366
spec 429 5 911
spec 4217 1 4218
mp 199 4219 911
mp 427 4215 4220
mp 4186 4200 4221
mp 4180 4181 4222
intro 4223
dne 4224
intro 4225
intro 4226
gen 4227
gen 4228
gen 4229
mp 632 4176 4230
intro 4231
= 25 167
imp 4233 83
all 4234
imp 4235 83
= 112 344
imp 4237 83
all 4238
imp 4239 83
imp 4091 120
imp 4240 4241
= 127 17
imp 4243 83
all 4244
imp 4245 83
imp 107 4087
imp 4246 4247
all 4248
spec 124 5 911
spec 4249 6 4250
spec 4242 1 4251
spec 101 5 911
mp 4236 4252 4253
mp 185 4254 911
= 1340 17
imp 4256 83
all 4257
imp 4258 83
= 158 17
imp 4260 83
all 4261
imp 4262 83
= 1340 134
imp 4264 83
all 4265
imp 4266 83
+ 126 433
+ 4268 1
= 4269 132
imp 4270 83
all 4271
imp 4272 83
= 133 5
imp 4274 83
all 4275
imp 4276 83
= 4269 5
imp 4278 83
all 4279
imp 4280 83
imp 4277 4281
imp 4273 4282
+ 433 728
+ 4284 1
= 4285 17
imp 4286 83
all 4287
imp 4288 83
= 4285 5
imp 4290 83
all 4291
imp 4292 83
imp 107 4293
imp 4289 4294
all 4295
spec 124 564 911
spec 4296 25 4297
spec 4283 5 4298
= 112 111
imp 4300 83
all 4301
imp 4302 83
= 127 126
imp 4304 83
all 4305
imp 4306 83
= 1424 5
imp 4308 83
all 4309
imp 4310 83
= 4269 1343
imp 4312 83
all 4313
imp 4314 83
imp 4311 4315
imp 4307 4316
= 1424 433
imp 4318 83
all 4319
imp 4320 83
+ 1022 1
+ 433 5
= 4322 4323
imp 4324 83
all 4325
imp 4326 83
imp 107 4327
imp 4321 4328
all 4329
= 3670 111
imp 4331 83
all 4332
imp 4333 83
+ 728 17
+ 4335 1
= 4336 134
imp 4337 83
all 4338
imp 4339 83
imp 107 4340
imp 4334 4341
all 4342
all 4343
spec 143 17 911
spec 4344 17 4345
spec 4330 111 4346
spec 4317 1 4347
spec 91 17 911
mp 4303 4348 4349
= 565 5
imp 4351 83
all 4352
imp 4353 83
imp 191 4311
imp 4354 4355
spec 559 111 911
spec 4356 1 4357
+ 132 565
= 574 4359
imp 4360 83
all 4361
imp 4362 83
imp 4363 83
all 4364
imp 4365 83
imp 4366 2698
imp 2698 4366
imp 4368 83
imp 4367 4369
+ 1022 731
= 730 4371
imp 4372 83
all 4373
imp 4374 83
imp 4375 83
all 4376
imp 4377 83
imp 4378 4354
imp 4354 4378
imp 4380 83
imp 4379 4381
imp 4382 83
+ 596 1279
= 3277 4384
imp 4385 83
all 4386
imp 4387 83
imp 4388 83
all 4389
imp 4390 83
= 731 5
imp 4392 83
all 4393
imp 4394 83
imp 4391 4395
imp 4395 4391
imp 4397 83
imp 4396 4398
imp 4399 83
all 4400
spec 611 111 911
spec 4401 17 4402
spec 4383 1 4403
mp 4367 911 911
intro 4405
intro 4406
mp 4370 4404 4407
intro 4408
dne 4409
= 1 134
refl 25
law 4412
subst 4411 25 5 911 4413
subst 3133 5 25 4414 911
mp 4366 4410 4415
mp 2698 4358 4416
mp 191 4417 911
mp 4087 4350 4418
mp 4267 4299 4419
= 134 1
imp 4421 4277
spec 109 25 911
spec 4422 5 4423
mp 104 4424 911
mp 4263 4420 4425
intro 4426
= 111 1
imp 4428 83
imp 2336 4429
spec 188 17 911
spec 4430 5 4431
mp 2199 4432 911
= 3515 1
= 3515 112
subst 226 1 0 911 2138
refl 3504
law 4437
subst 4435 0 1 4436 4438
subst 4434 25 5 911 4439
= 1 3515
subst 4441 3504 17 3506 4438
subst 4428 3504 5 4440 4442
mp 37 4433 4443
intro 4444
mp 191 4427 4445
mp 4259 911 4446
intro 4447
gen 4448
mp 106 4255 4449
intro 4450
dne 4451
intro 4452
intro 4453
gen 4454
gen 4455
gen 4456
mp 622 4232 4457
intro 4458
imp 2705 2698
spec 312 17 911
spec 4460 1 4461
+ 596 314
+ 3515 316
= 4463 4464
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
all 4469
imp 4470 83
+ 564 562
+ 3504 565
= 4472 4473
imp 4474 83
all 4475
imp 4476 83
imp 4477 83
all 4478
imp 4479 83
= 643 2502
imp 4481 83
all 4482
imp 4483 83
imp 4484 83
all 4485
imp 4486 83
imp 4480 4487
+ 561 729
+ 564 731
= 4489 4490
imp 4491 83
all 4492
imp 4493 83
imp 4494 83
all 4495
imp 4496 83
imp 4497 2244
all 4498
+ 561 1277
+ 564 1279
= 4500 4501
imp 4502 83
all 4503
imp 4504 83
imp 4505 83
all 4506
imp 4507 83
= 3095 3285
imp 4509 83
all 4510
imp 4511 83
imp 4512 83
all 4513
imp 4514 83
imp 4508 4515
all 4516
all 4517
spec 586 17 911
spec 4518 1 4519
spec 4499 0 4520
spec 4488 5 4521
+ 1063 562
= 4523 644
imp 4524 83
all 4525
imp 4526 83
imp 4527 83
all 4528
imp 4529 83
+ 5 0
= 1 3504
add0 5
law 4533
refl 4531
law 4535
subst 4532 4531 5 4534 4536
refl 8
law 4538
spec 4132 8 4143
mp 604 4540 911
subst 4131 8 8 4539 4541
subst 4530 5 4531 4537 4542
mp 4471 4522 4543
mp 2389 4462 4544
intro 4545
mp 605 911 4546
= 4463 326
imp 4548 83
all 4549
imp 4550 83
imp 4551 83
all 4552
imp 4553 83
+ 1063 565
= 2401 4555
imp 4556 83
all 4557
imp 4558 83
imp 4559 83
all 4560
imp 4561 83
imp 4530 4562
spec 4141 8 4142
spec 4563 5 4564
+ 126 0
+ 4566 565
= 2401 4567
imp 4568 83
all 4569
imp 4570 83
imp 4571 83
all 4572
imp 4573 83
imp 4487 4480
imp 2244 4497
all 4576
imp 4515 4508
all 4578
all 4579
spec 591 17 911
spec 4580 1 4581
spec 4577 0 4582
spec 4575 5 4583
spec 2706 1 2707
mp 287 4585 911
mp 2389 4584 4586
subst 4574 8 8 4539 4587
subst 4530 4531 5 4534 4588
mp 4554 4565 4589
intro 4590
mp 606 4547 4591
intro 4592
gen 4593
gen 4594
gen 4595
mp 612 4459 4596
intro 4597
= 315 2382
imp 4599 83
all 4600
imp 4601 83
imp 4602 83
all 4603
imp 4604 83
* 111 0
+ 17 4606
= 4607 299
imp 4608 83
all 4609
imp 4610 83
spec 4603 0 911
= 3566 2156
spec 4609 1 911
= 4607 1
= 147 1
* 1 17
+ 0 147
= 1 4618
= 4618 1
+ 0 4617
spec 3 4617 911
= 4618 2
* 1 111
= 275 4624
spec 66 17 911
spec 4625 1 4626
refl 2156
law 4628
subst 4623 70 4617 4627 4629
subst 4620 4621 4617 4622 4630
subst 4619 2156 4617 4631 4629
subst 4616 4617 2156 4632 4627
= 1 147
refl 70
law 4635
subst 4634 70 5 911 4636
subst 475 70 2156 4633 4637
= 4607 25
mul0 17
law 4640
refl 3566
law 4642
subst 4639 2786 0 4641 4643
subst 4615 4531 5 4534 4644
subst 4615 5 2156 4638 4645
mp 4613 4614 4646
intro 4647
mp 4611 4612 4648
intro 4649
mp 4605 911 4650
intro 4651
gen 4652
mp 309 911 4653
intro 4654
dne 4655
intro 4656
gen 4657
gen 4658
mp 595 4598 4659
intro 4660
+ 1458 729
+ 1311 731
= 4662 4663
imp 4664 83
all 4665
imp 4666 83
imp 4667 83
all 4668
imp 4669 83
+ 126 728
+ 4671 1277
+ 4268 1279
= 4672 4673
imp 4674 83
all 4675
imp 4676 83
imp 4677 83
all 4678
imp 4679 83
= 1481 4663
imp 4681 83
all 4682
imp 4683 83
spec 4678 5 911
spec 4682 1 911
= 1481 1
= 1 1352
= 1352 1
subst 4689 1310 1306 1351 1360
subst 4688 566 1306 4690 1359
subst 1555 1306 566 4691 1560
subst 1566 574 575 911 1568
subst 1552 1534 566 4692 4693
= 1 1551
subst 4695 1533 1412 1570 1568
subst 4687 1457 1412 1480 1485
subst 4687 1412 1533 4696 4697
subst 4687 1533 566 4694 4698
mp 567 4686 4699
intro 4700
mp 4684 4685 4701
intro 4702
mp 4680 911 4703
intro 4704
gen 4705
mp 578 911 4706
intro 4707
dne 4708
mp 4670 911 4709
intro 4710
gen 4711
mp 581 911 4712
intro 4713
dne 4714
intro 4715
gen 4716
gen 4717
gen 4718
gen 4719
mp 592 4661 4720
intro 4721
subst 4689 1306 1534 1561 4690
subst 4687 566 1534 4723 911
= 1 1481
subst 4725 563 1412 4697 1484
subst 1552 1412 563 4726 1570
subst 1552 563 1534 4724 4727
mp 1535 1550 4728
mp 576 1532 4729
intro 4730
mp 1530 1531 4731
intro 4732
mp 1526 911 4733
intro 4734
gen 4735
mp 569 911 4736
intro 4737
dne 4738
mp 739 911 4739
intro 4740
gen 4741
mp 572 911 4742
intro 4743
dne 4744
intro 4745
gen 4746
gen 4747
gen 4748
gen 4749
mp 587 4722 4750
intro 4751
+ 147 1
= 4753 17
imp 4754 83
all 4755
imp 4756 83
= 112 147
imp 4758 83
all 4759
imp 4760 83
= 127 145
imp 4762 83
all 4763
imp 4764 83
= 146 5
imp 4766 83
all 4767
imp 4768 83
imp 4769 4087
imp 4765 4770
= 1424 17
imp 4772 83
all 4773
imp 4774 83
imp 107 4311
imp 4775 4776
all 4777
spec 124 17 911
spec 4778 70 4779
spec 4771 5 4780
= 127 314
imp 4782 83
all 4783
imp 4784 83
imp 341 4785
spec 555 17 911
spec 4786 1 4787
spec 3008 1 3009
spec 96 1 911
mp 96 4789 4790
subst 190 0 1 911 2778
mp 190 911 4792
intro 4793
mp 2113 4791 4794
mp 341 4788 4795
mp 4761 4781 4796
imp 4616 4769
spec 109 70 911
spec 4798 5 4799
mp 307 4800 911
mp 4757 4797 4801
intro 4802
= 147 275
subst 4804 1 0 911 4636
subst 4616 2786 0 4641 4805
subst 475 70 0 4806 4637
mp 382 911 4807
intro 4808
mp 191 4803 4809
mp 116 911 4810
intro 4811
gen 4812
mp 309 911 4813
intro 4814
dne 4815
intro 4816
intro 4817
gen 4818
gen 4819
mp 560 4752 4820
intro 4821
* 17 51
+ 4823 1
= 4824 69
imp 4825 83
all 4826
imp 4827 83
= 25 4823
imp 4829 83
all 4830
imp 4831 83
* 111 51
= 112 4833
imp 4834 83
all 4835
imp 4836 83
+ 4833 1
= 4838 5
imp 4839 83
all 4840
imp 4841 83
imp 4842 120
imp 4837 4843
* 5 51
spec 4249 4845 4250
spec 4844 59 4846
= 5 4845
imp 475 120
spec 109 5 911
spec 4849 4845 4850
= 1 4823
spec 53 5 911
refl 4845
law 4854
subst 4852 4845 5 4853 4855
mp 4848 4851 4856
mp 4832 4847 4857
= 25 17
imp 4859 83
all 4860
imp 4861 83
= 4838 147
imp 4863 83
all 4864
imp 4865 83
imp 341 4866
imp 4303 4867
= 146 314
imp 4869 83
all 4870
imp 4871 83
imp 107 4872
imp 4307 4873
all 4874
= 1424 111
imp 4876 83
all 4877
imp 4878 83
+ 2841 1
= 4880 147
imp 4881 83
all 4882
imp 4883 83
imp 107 4884
imp 4879 4885
all 4886
all 4887
spec 156 5 911
spec 4888 5 4889
spec 4875 51 4890
spec 4868 1 4891
spec 91 5 911
mp 4862 4892 4893
mp 341 4894 911
mp 4828 4858 4895
intro 4896
gen 4897
gen 4898
mp 556 4822 4899
intro 4900
= 367 126
imp 4902 83
imp 366 4903
imp 4904 83
imp 4905 83
all 4906
imp 4907 83
imp 4908 83
all 4909
imp 4910 83
imp 341 4911
spec 379 5 911
spec 4912 1 4913
mp 341 4914 4795
imp 500 83
all 4916
imp 4917 83
imp 2450 1787
= 2456 433
imp 4920 83
all 4921
imp 4922 83
imp 4923 83
imp 391 4924
imp 4925 83
imp 2455 4926
imp 4927 83
imp 4919 4928
imp 4929 83
imp 4930 83
all 4931
imp 4932 83
spec 4931 1 911
imp 397 4930
imp 692 2289
= 716 728
imp 4937 83
all 4938
imp 4939 83
imp 4940 83
imp 468 4941
imp 4942 83
imp 698 4943
imp 4944 83
imp 4936 4945
imp 4946 83
imp 473 4947
all 4948
= 367 728
imp 4950 83
imp 366 4951
imp 4952 83
= 1 728
imp 381 4954
= 489 1276
imp 4956 83
all 4957
imp 4958 83
imp 4959 83
imp 366 4960
imp 4961 83
imp 387 4962
imp 4963 83
imp 4955 4964
imp 4965 83
imp 4953 4966
all 4967
all 4968
spec 543 111 911
spec 4969 17 4970
spec 4949 5 4971
spec 4935 1 4972
mp 371 4973 911
mp 500 4934 4974
intro 4975
mp 4933 911 4976
intro 4977
gen 4978
mp 373 911 4979
intro 4980
dne 4981
mp 4918 911 4982
intro 4983
gen 4984
mp 376 4915 4985
intro 4986
dne 4987
mp 547 911 4988
intro 4989
= 5 5
imp 190 4991
+ 59 17
= 4993 17
imp 4994 83
all 4995
imp 4996 83
imp 4997 83
imp 185 4998
imp 4999 83
imp 341 5000
imp 5001 83
imp 4992 5002
imp 5003 83
spec 545 5 911
intro 3484
mp 4992 911 5006
spec 2114 1 2115
mp 341 5008 911
mp 2112 5009 4436
intro 5010
dne 5011
intro 5012
mp 5001 5007 5013
intro 5014
mp 5004 5005 5015
intro 5016
mp 547 911 5017
intro 5018
mp 191 4990 5019
intro 5020
dne 5021
gen 5022
gen 5023
mp 549 4901 5024
intro 5025
spec 2114 17 2115
= 218 167
imp 5028 83
all 5029
imp 5030 83
imp 185 341
imp 5031 5032
spec 2341 192 2342
spec 5033 17 5034
spec 2349 1 2350
mp 96 5036 4790
mp 222 5035 5037
mp 366 911 911
intro 5039
intro 5040
mp 370 911 5041
intro 5042
dne 5043
mp 366 5038 5044
mp 387 5027 5045
refl 17
law 5047
subst 487 17 0 911 5048
mp 3053 5046 5049
intro 5050
dne 5051
intro 5052
mp 488 911 5053
mp 366 911 5044
spec 491 5 911
mp 368 911 911
intro 5057
intro 5058
mp 370 911 5059
intro 5060
dne 5061
mp 368 5056 5062
intro 5063
mp 493 5055 5064
intro 5065
intro 5066
mp 497 5054 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
gen 5073
mp 544 5026 5074
intro 5075
= 4753 126
imp 5077 83
imp 391 5078
imp 5079 83
imp 5080 83
all 5081
imp 5082 83
imp 387 5083
imp 5084 83
imp 2431 5085
imp 5086 83
imp 5087 83
all 5088
= 367 433
imp 5090 83
imp 366 5091
imp 5092 83
imp 5093 83
all 5094
imp 5095 83
imp 414 5096
imp 5097 83
imp 410 5098
imp 5099 83
imp 5100 83
all 5101
imp 5102 83
spec 422 17 911
spec 5103 5 5104
= 315 2414
imp 5106 83
all 5107
imp 5108 83
imp 5109 83
all 5110
imp 5111 83
spec 5110 1 911
+ 111 2786
= 3567 5114
spec 530 0 911
= 298 1
+ 147 17
= 5118 1
+ 126 4606
= 1 5120
= 5120 1
= 5120 127
refl 5114
law 5124
subst 5123 2786 0 4641 5125
subst 5122 3515 111 3517 5126
subst 5121 5114 111 5127 5125
= 146 433
imp 5129 83
imp 468 5130
imp 5131 83
imp 5132 83
all 5133
imp 5134 83
imp 2455 5135
imp 5136 83
imp 2754 5137
imp 5138 83
imp 4930 5077
imp 5139 5140
imp 692 382
= 4880 728
imp 5143 83
imp 2586 5144
imp 5145 83
imp 5146 83
all 5147
imp 5148 83
imp 698 5149
imp 5150 83
imp 5142 5151
imp 5152 83
imp 4947 470
imp 5153 5154
all 5155
= 393 1276
imp 5157 83
imp 391 5158
imp 5159 83
imp 5160 83
all 5161
imp 5162 83
imp 387 5163
imp 5164 83
imp 383 5165
imp 5166 83
imp 4966 4950
imp 5167 5168
all 5169
all 5170
spec 512 111 911
spec 5171 17 5172
spec 5156 1 5173
spec 5141 5 5174
mp 5087 5175 911
mp 764 5176 911
subst 5119 111 5114 5128 5177
+ 4617 5
= 1 5118
= 5118 42
refl 516
law 5182
subst 5181 70 4617 4627 5183
subst 5180 516 5179 5184 5183
+ 5 4617
spec 15 5 911
spec 4105 4617 5187
= 298 25
refl 3567
law 5190
subst 5189 70 4617 4627 5191
subst 5117 5186 5179 5188 5192
subst 5117 5179 516 5185 5193
subst 5117 516 5114 5178 5194
mp 5115 5116 5195
intro 5196
mp 532 5113 5197
intro 5198
mp 5112 911 5199
intro 5200
gen 5201
mp 5089 5105 5202
intro 5203
dne 5204
intro 5205
gen 5206
gen 5207
gen 5208
mp 539 5076 5209
intro 5210
imp 2450 381
+ 459 1
= 5213 433
imp 5214 83
imp 468 5215
imp 5216 83
imp 5217 83
all 5218
imp 5219 83
imp 2455 5220
imp 5221 83
imp 5212 5222
imp 5223 83
imp 4930 397
imp 5224 5225
imp 2455 5226
imp 4947 473
imp 5153 5228
imp 698 5229
all 5230
imp 4966 4953
imp 5167 5232
imp 387 5233
all 5234
all 5235
spec 506 111 911
spec 5236 17 5237
spec 5231 5 5238
spec 5227 1 5239
mp 387 5240 3060
mp 404 5241 911
mp 500 5242 911
mp 370 5243 5059
intro 5244
dne 5245
mp 368 911 5246
intro 5247
+ 392 5
= 5249 1
spec 3 1 911
= 5249 13
= 392 1
= 392 4617
refl 69
law 5255
subst 5254 17 0 911 5256
subst 5253 675 0 3519 5257
refl 367
law 5259
subst 5252 69 0 5258 5260
subst 5250 2 1 5251 5261
subst 5250 1 111 3071 5262
mp 368 911 5263
intro 5264
mp 2812 5248 5265
intro 5266
dne 5267
intro 5268
intro 5269
gen 5270
gen 5271
gen 5272
gen 5273
mp 513 5211 5274
intro 5275
mp 401 911 911
intro 5277
intro 5278
mp 403 911 5279
intro 5280
dne 5281
mp 387 5282 911
= 5249 126
imp 5284 83
imp 2203 5285
imp 5286 83
* 433 126
+ 5288 1
= 5289 728
imp 5290 83
imp 2586 5291
imp 5292 83
= 5 17
imp 5294 83
imp 4428 5295
+ 459 5
= 5297 433
imp 5298 83
imp 702 5299
imp 5300 83
+ 5288 17
= 5302 728
imp 5303 83
imp 3107 5304
imp 5305 83
imp 2851 2903
imp 5306 5307
= 432 1276
imp 5309 83
all 5310
imp 5311 83
* 728 433
+ 5313 111
= 5314 1276
imp 5315 83
imp 5312 5316
imp 5317 83
= 433 5
imp 5319 4429
imp 5320 83
imp 2874 5321
imp 5318 5322
all 5323
* 1276 728
+ 5325 17
= 5326 2599
imp 5327 83
imp 2885 5328
imp 5329 83
= 728 5
imp 5331 476
imp 5332 83
imp 2900 5333
imp 5330 5334
all 5335
all 5336
spec 2932 111 2949
spec 5337 5 5338
spec 5324 1 5339
spec 5308 17 5340
mp 5301 5341 911
mp 2824 5342 911
mp 5294 911 911
intro 5344
intro 5345
mp 5296 5343 5346
intro 5347
dne 5348
subst 5293 5 17 5349 911
intro 5350
mp 2824 5351 2965
mp 464 911 5352
intro 5353
gen 5354
mp 2817 911 5355
intro 5356
dne 5357
intro 5358
mp 2818 5359 2979
intro 5360
mp 2203 5361 2987
intro 5362
mp 2455 3000 911
mp 2821 5363 5364
intro 5365
mp 394 911 911
intro 5367
intro 5368
mp 396 911 5369
intro 5370
dne 5371
mp 394 5366 5372
intro 5373
mp 391 911 911
intro 5375
intro 5376
mp 396 911 5377
intro 5378
dne 5379
mp 391 5374 5380
intro 5381
mp 397 5382 911
mp 5287 911 5383
intro 5384
gen 5385
mp 399 5283 5386
intro 5387
dne 5388
intro 5389
intro 5390
intro 5391
gen 5392
gen 5393
gen 5394
gen 5395
mp 507 5276 5396
intro 5397
= 433 192
imp 5399 83
all 5400
spec 342 126 911
spec 2338 126 2343
mp 2328 5403 2353
intro 2963
intro 5405
mp 463 911 5406
intro 5407
dne 5408
mp 458 5404 5409
mp 698 5402 5410
= 126 17
imp 474 83
imp 5412 5413
imp 5414 83
= 432 6
imp 5416 83
all 5417
imp 5418 83
* 192 126
+ 5420 111
= 5421 728
imp 5422 83
imp 5419 5423
imp 5424 83
* 192 17
+ 5426 5
= 5427 728
imp 5428 83
imp 172 5429
imp 5430 83
= 112 433
imp 5432 83
all 5433
imp 5434 83
= 3670 5
imp 5436 83
all 5437
imp 5438 83
= 8 728
imp 5440 83
all 5441
imp 5442 83
imp 5443 2875
imp 5439 5444
spec 213 126 911
spec 5445 17 5446
= 454 167
imp 5448 83
all 5449
imp 5450 83
* 6 111
+ 5452 17
= 5453 1276
+ 58 126
= 5455 1276
= 8 126
imp 5457 83
all 5458
imp 5459 83
imp 5456 5460
imp 5454 5461
imp 5451 5462
= 432 344
imp 5464 83
all 5465
imp 5466 83
* 167 5
+ 5468 111
= 5469 2599
* 167 1
+ 5471 433
= 5472 2599
imp 5473 203
imp 5470 5474
imp 5467 5475
all 5476
= 2836 431
imp 5478 83
all 5479
imp 5480 83
* 344 5
+ 5482 126
= 5483 2908
+ 349 17
= 5485 2908
imp 5486 203
imp 5484 5487
imp 5481 5488
all 5489
all 5490
= 440 2933
= 443 2933
imp 5493 203
imp 5492 5494
imp 438 5495
all 5496
all 5497
all 5498
v n11
= 440 5500
= 443 5500
imp 5502 203
imp 5501 5503
imp 438 5504
all 5505
all 5506
all 5507
all 5508
spec 452 728 911
spec 5509 1 5510
spec 5499 5 5511
spec 5491 111 5512
spec 5477 17 5513
spec 5463 126 5514
mp 172 5515 911
mp 5428 5516 911
mp 5422 5517 911
mp 4879 5447 5518
= 2836 167
imp 5520 83
all 5521
imp 5522 83
* 6 433
+ 5524 126
= 5525 1276
+ 58 17
= 5527 1276
imp 5528 5443
imp 5526 5529
imp 5523 5530
= 2859 344
imp 5532 83
all 5533
imp 5534 83
+ 5468 433
= 5536 2599
+ 5471 111
= 5538 2599
imp 5539 203
imp 5537 5540
imp 5535 5541
all 5542
s 1276
+ 5544 1
= 5545 431
imp 5546 83
all 5547
imp 5548 83
+ 5482 728
= 5550 2908
imp 5551 5487
imp 5549 5552
all 5553
all 5554
spec 5499 111 5511
spec 5555 5 5556
spec 5543 126 5557
spec 5531 17 5558
mp 5419 5559 911
mp 5422 5560 911
mp 5428 5561 911
mp 5435 5519 5562
mp 5412 911 5563
+ 5420 5
= 5421 5565
= 1333 42
imp 5567 5412
= 1425 13
imp 5569 5319
all 5570
spec 46 111 911
spec 5571 5 5572
spec 5568 5420 5573
= 5525 1
= 1276 1
= 5453 5527
refl 126
law 5578
subst 2289 126 17 5563 5579
refl 5427
law 5581
subst 5577 17 126 5580 5582
= 1 5453
subst 5584 5427 728 911 5582
subst 5576 5427 5565 5583 5585
subst 5575 728 5565 5586 911
mp 5566 5574 5587
mp 474 5564 5588
intro 5589
intro 5590
mp 5428 911 911
intro 5592
intro 5593
mp 5430 911 5594
intro 5595
dne 5596
mp 5428 5591 5597
intro 5598
mp 172 911 911
intro 5600
intro 5601
mp 5430 911 5602
intro 5603
dne 5604
mp 172 5599 5605
intro 5606
+ 4624 17
= 5608 1276
imp 5609 83
imp 4091 5610
imp 5611 83
subst 5612 433 192 911 911
mp 5431 5607 5613
intro 5614
mp 5422 911 911
intro 5616
intro 5617
mp 5424 911 5618
intro 5619
dne 5620
mp 5422 5615 5621
intro 5622
mp 5419 911 911
intro 5624
intro 5625
mp 5424 911 5626
intro 5627
dne 5628
mp 5419 5623 5629
intro 5630
= 2836 5
imp 5632 83
all 5633
imp 5634 83
+ 1305 126
= 5636 1276
imp 5637 83
imp 5635 5638
imp 5639 83
subst 5640 433 192 911 911
mp 5425 5631 5641
mp 5415 911 5642
intro 5643
gen 5644
mp 5401 5411 5645
intro 5646
dne 5647
intro 5648
intro 5649
gen 5650
gen 5651
gen 5652
gen 5653
gen 5654
gen 5655
mp 486 5398 5656
intro 5657
* 434 17
+ 5659 126
s 5660
+ 5661 1
= 5662 5660
imp 5663 83
all 5664
imp 5665 83
spec 180 440 911
* 434 5
+ 5668 111
+ 5669 1
= 5670 5660
imp 5671 83
all 5672
imp 5673 83
= 5662 5669
imp 5675 83
all 5676
imp 5677 83
* 2858 111
+ 5679 433
s 5680
+ 5681 1
* 2858 17
+ 5683 126
= 5682 5684
imp 5685 83
all 5686
imp 5687 83
+ 5684 1
= 5689 5
imp 5690 83
all 5691
imp 5692 83
= 5682 5
imp 5694 83
all 5695
imp 5696 83
imp 5693 5697
imp 5688 5698
* 5544 126
+ 5700 728
s 5701
+ 5702 1
= 5703 17
imp 5704 83
all 5705
imp 5706 83
= 5703 5
imp 5708 83
all 5709
imp 5710 83
imp 107 5711
imp 5707 5712
all 5713
s 440
spec 124 5715 911
spec 5714 443 5716
spec 5699 440 5717
+ 5659 434
+ 5719 1
= 5720 5669
imp 5721 83
all 5722
imp 5723 83
= 5662 5719
imp 5725 83
all 5726
imp 5727 83
+ 5679 2858
= 5682 5729
imp 5730 83
all 5731
imp 5732 83
+ 5729 1
= 5734 5
imp 5735 83
all 5736
imp 5737 83
imp 5738 5697
imp 5733 5739
+ 439 431
spec 5714 5741 5716
spec 5740 443 5742
+ 5659 431
+ 5744 1
= 5745 5719
imp 5746 83
all 5747
imp 5748 83
= 5662 5744
imp 5750 83
all 5751
imp 5752 83
+ 5679 434
= 5682 5754
imp 5755 83
all 5756
imp 5757 83
+ 5754 1
= 5759 5
imp 5760 83
all 5761
imp 5762 83
imp 5763 5697
imp 5758 5764
+ 439 344
spec 5714 5766 5716
spec 5765 5741 5767
= 5715 5766
= 5661 1
imp 5770 5697
spec 109 5715 911
spec 5771 5766 5772
= 1 5744
addS 439 111
law 5775
refl 5766
law 5777
subst 5774 5766 5715 5776 5778
mp 5769 5773 5779
mp 5753 5768 5780
+ 5659 1
= 5782 5659
imp 5783 83
all 5784
imp 5785 83
+ 5679 1
= 5787 5679
imp 5788 83
all 5789
imp 5790 83
+ 5679 5
= 5759 5792
imp 5793 83
all 5794
imp 5795 83
imp 5635 5796
imp 5791 5797
+ 5700 1
= 5799 5700
imp 5800 83
all 5801
imp 5802 83
+ 5700 17
+ 5804 1
+ 5700 5
= 5805 5806
imp 5807 83
all 5808
imp 5809 83
imp 107 5810
imp 5803 5811
all 5812
s 2599
* 5814 433
+ 5815 1
= 5816 111
imp 5817 83
all 5818
imp 5819 83
+ 5815 17
+ 5821 1
= 5822 134
imp 5823 83
all 5824
imp 5825 83
imp 107 5826
imp 5820 5827
all 5828
all 5829
spec 143 439 911
spec 5830 439 5831
spec 5813 344 5832
spec 5798 431 5833
spec 91 439 911
mp 5786 5834 5835
mp 438 5836 911
mp 5749 5781 5837
mp 5728 5743 5838
+ 5668 1
= 5840 5669
imp 5841 83
all 5842
imp 5843 83
= 5720 5668
imp 5845 83
all 5846
imp 5847 83
= 5734 5683
imp 5849 83
all 5850
imp 5851 83
+ 5683 1
= 5853 5
imp 5854 83
all 5855
imp 5856 83
imp 5857 5738
imp 5852 5858
+ 5700 5544
+ 5860 1
= 5861 17
imp 5862 83
all 5863
imp 5864 83
= 5861 5
imp 5866 83
all 5867
imp 5868 83
imp 107 5869
imp 5865 5870
all 5871
spec 124 5741 911
spec 5872 442 5873
spec 5859 443 5874
* 434 167
+ 5876 1
= 5877 5668
imp 5878 83
all 5879
imp 5880 83
= 5720 5876
imp 5882 83
all 5883
imp 5884 83
* 2858 344
= 5734 5886
imp 5887 83
all 5888
imp 5889 83
+ 5886 1
= 5891 5
imp 5892 83
all 5893
imp 5894 83
imp 5895 5738
imp 5890 5896
* 431 6
spec 5872 5898 5873
spec 5897 442 5899
= 5741 5898
= 5719 1
imp 5902 5738
spec 109 5741 911
spec 5903 5898 5904
= 1 5876
mulS 431 5
law 5907
refl 5898
law 5909
subst 5906 5898 5741 5908 5910
mp 5901 5905 5911
mp 5885 5900 5912
= 2836 434
imp 5914 83
all 5915
imp 5916 83
= 2859 2858
imp 5918 83
all 5919
imp 5920 83
* 2858 5
= 5891 5922
imp 5923 83
all 5924
imp 5925 83
imp 4091 5926
imp 5921 5927
= 5545 5544
imp 5929 83
all 5930
imp 5931 83
* 5544 17
+ 5933 1
* 5544 5
= 5934 5935
imp 5936 83
all 5937
imp 5938 83
imp 107 5939
imp 5932 5940
all 5941
+ 5814 1
= 5943 111
imp 5944 83
all 5945
imp 5946 83
* 5814 17
+ 5948 1
= 5949 147
imp 5950 83
all 5951
imp 5952 83
imp 107 5953
imp 5947 5954
all 5955
all 5956
spec 156 431 911
spec 5957 431 5958
spec 5942 6 5959
spec 5928 1 5960
spec 91 431 911
mp 5917 5961 5962
mp 185 5963 911
mp 5881 5913 5964
mp 5848 5875 5965
= 443 443
spec 5842 17 911
refl 443
law 5969
mp 5967 5968 5970
intro 5971
mp 5844 5966 5972
mp 5724 5839 5973
mp 5678 5718 5974
= 443 440
= 5669 1
imp 5977 5693
spec 109 443 911
spec 5978 440 5979
= 1 5660
refl 440
law 5982
subst 5981 440 433 911 5983
subst 5977 433 440 5984 911
mp 5976 5980 5985
mp 5674 5975 5986
mp 5666 5667 5987
intro 5988
imp 203 83
spec 429 1 911
spec 428 5 5991
mp 5990 5992 911
mp 185 5989 5993
intro 5994
dne 5995
intro 5996
intro 5997
intro 5998
gen 5999
gen 6000
gen 6001
gen 6002
gen 6003
gen 6004
mp 453 5658 6005
intro 6006
imp 226 83
spec 209 1 911
spec 208 5 6009
imp 4216 4056
spec 205 5 911
spec 6011 1 6012
mp 199 6013 911
mp 203 6010 6014
spec 4849 1 4850
subst 226 1 5 911 2138
mp 103 6016 6017
mp 107 911 6018
intro 6019
mp 6008 6015 6020
intro 6021
gen 6022
gen 6023
mp 430 6007 6024
intro 6025
imp 5089 83
imp 473 83
all 6028
imp 6029 83
imp 2455 6030
imp 6031 83
imp 2451 6032
imp 6033 83
imp 6034 83
all 6035
imp 6036 83
spec 6035 5 911
imp 397 5224
imp 473 5153
all 6040
imp 4953 5167
all 6042
all 6043
spec 408 111 911
spec 6044 17 6045
spec 6041 5 6046
spec 6039 1 6047
mp 371 6048 911
mp 404 6038 6049
intro 6050
mp 6037 911 6051
intro 6052
gen 6053
mp 373 911 6054
intro 6055
dne 6056
mp 6027 911 6057
intro 6058
gen 6059
mp 376 4915 6060
intro 6061
dne 6062
mp 421 911 6063
intro 6064
imp 190 2727
+ 2782 1
= 6067 17
imp 6068 83
imp 427 6069
imp 6070 83
imp 6071 83
all 6072
imp 6073 83
imp 341 6074
imp 6075 83
imp 6066 6076
imp 6077 83
spec 419 0 911
mp 6066 911 2779
mp 6075 6080 5013
intro 6081
mp 6078 6079 6082
intro 6083
mp 421 911 6084
intro 6085
mp 191 6065 6086
intro 6087
dne 6088
gen 6089
gen 6090
mp 423 6026 6091
intro 6092
mp 383 911 5053
spec 398 1 911
mp 371 6095 911
intro 6096
intro 6097
mp 401 6094 6098
intro 6099
intro 6100
gen 6101
gen 6102
gen 6103
gen 6104
mp 409 6093 6105
intro 6106
spec 342 1 911
mp 341 6108 911
imp 5083 83
all 6110
imp 6111 83
imp 5096 83
all 6113
imp 6114 83
subst 514 5 192 911 3484
= 7 167
imp 6117 83
all 6118
imp 6119 83
+ 5471 5
= 6121 126
imp 6122 83
all 6123
imp 6124 83
imp 6125 83
imp 6120 6126
imp 6127 83
imp 6128 83
all 6129
spec 361 1 911
spec 360 17 6131
= 7 431
imp 6133 83
all 6134
imp 6135 83
+ 5482 1
= 6137 433
imp 6138 83
imp 6136 6139
imp 6140 83
imp 6141 83
all 6142
imp 6143 83
imp 6144 83
all 6145
imp 6146 83
= 7 434
imp 6148 83
all 6149
imp 6150 83
+ 439 1
= 6152 728
imp 6153 83
imp 6151 6154
imp 6155 83
imp 6156 83
all 6157
imp 6158 83
imp 6159 83
all 6160
imp 6161 83
spec 6160 1 911
= 168 344
imp 6164 83
all 6165
imp 6166 83
imp 6167 6123
imp 6168 83
spec 6142 5 911
mp 6167 911 911
mp 6122 6171 911
intro 6172
mp 6169 6170 6173
intro 6174
mp 6144 6163 6175
intro 6176
mp 6162 911 6177
intro 6178
gen 6179
mp 6124 911 6180
intro 6181
dne 6182
intro 6183
mp 6125 911 911
intro 6185
intro 6186
mp 6127 911 6187
intro 6188
dne 6189
mp 6125 6184 6190
intro 6191
mp 6120 911 911
intro 6193
intro 6194
mp 6127 911 6195
intro 6196
dne 6197
mp 6120 6192 6198
intro 6199
mp 6128 6200 911
mp 6147 911 6201
intro 6202
gen 6203
mp 6130 6132 6204
intro 6205
dne 6206
subst 6115 192 5 6116 6207
mp 6112 911 6208
intro 6209
gen 6210
mp 195 6109 6211
intro 6212
dne 6213
intro 6214
gen 6215
gen 6216
mp 380 6107 6217
intro 6218
= 350 167
imp 6220 83
all 6221
imp 6222 83
imp 6223 83
imp 348 6224
imp 6225 83
imp 6226 83
all 6227
imp 6228 83
imp 360 6229
all 6230
= 6121 0
imp 6232 83
all 6233
imp 6234 83
imp 6235 83
imp 6120 6236
imp 6237 83
imp 6238 83
all 6239
imp 6240 83
ind 360
+ 58 0
= 6243 0
imp 6244 83
all 6245
imp 6246 83
imp 6247 83
imp 222 6248
imp 6249 83
spec 6239 0 911
spec 222 1 911
mp 222 911 6252
* 192 0
+ 6254 0
= 6255 0
spec 6245 0 911
* 6 0
+ 6258 0
= 6259 1
mul0 192
law 6261
add0 6254
law 6263
subst 6260 6254 0 6262 6264
mp 6256 6257 6265
intro 6266
mp 6247 6253 6267
intro 6268
mp 6250 6251 6269
intro 6270
mp 6241 6242 6271
+ 442 5
= 6273 344
imp 6274 83
all 6275
imp 6276 83
imp 6277 83
imp 6136 6278
imp 6279 83
imp 6280 83
all 6281
imp 6282 83
mp 354 911 911
intro 6284
intro 6285
mp 356 911 6286
intro 6287
dne 6288
* 434 1
+ 6290 5
= 6291 431
imp 6292 83
all 6293
imp 6294 83
imp 6295 83
imp 6151 6296
imp 6297 83
imp 6298 83
all 6299
imp 6300 83
= 6 344
imp 6302 83
s 167
+ 6304 1
= 6305 431
imp 6306 83
all 6307
imp 6308 83
+ 442 167
= 6310 344
imp 6311 83
all 6312
imp 6313 83
imp 6314 83
imp 6309 6315
imp 6316 83
spec 6299 6 911
= 168 431
imp 6319 83
all 6320
imp 6321 83
= 167 1
imp 6323 83
s 344
+ 6325 1
= 6326 5
imp 6327 83
all 6328
imp 6329 83
imp 6324 6330
imp 4091 6331
spec 209 6 911
spec 6332 344 6333
mp 6322 6334 911
mp 6303 6335 911
mp 6309 911 6336
+ 349 6
= 6338 167
spec 6312 1 911
+ 439 167
= 6341 1
s 350
+ 439 17
s 6344
= 6345 192
refl 6343
law 6347
subst 6346 350 17 911 6348
addS 349 5
law 6350
subst 6342 6343 167 6349 6351
mp 6339 6340 6352
intro 6353
mp 6314 6337 6354
intro 6355
mp 6317 6318 6356
intro 6357
mp 6301 911 6358
intro 6359
+ 442 0
= 6361 344
imp 6362 83
all 6363
imp 6364 83
imp 6365 83
imp 2332 6366
imp 6367 83
spec 6299 0 911
spec 222 111 911
mp 2332 911 6370
* 344 192
+ 6372 0
= 6373 167
spec 6363 192 911
+ 5898 0
= 6376 1
+ 349 344
= 5741 1
+ 64 1
+ 64 167
= 6380 6381
= 1 431
= 1 167
refl 6
law 6385
subst 6384 6 344 911 6386
refl 344
law 6388
subst 6383 344 6 6387 6389
+ 58 6
refl 6391
law 6392
subst 6382 6 344 6390 6393
subst 6379 6338 167 6352 6394
mulS 344 1
law 6396
add0 6372
law 6398
subst 6377 6372 6378 6397 6399
subst 6377 6378 167 6395 6400
mp 6374 6375 6401
intro 6402
mp 6365 6371 6403
intro 6404
mp 6368 6369 6405
intro 6406
mp 6301 911 6407
intro 6408
mp 6303 6360 6409
intro 6410
dne 6411
mp 6301 911 6412
intro 6413
gen 6414
mp 353 6289 6415
intro 6416
dne 6417
intro 6418
mp 348 911 911
intro 6420
intro 6421
mp 356 911 6422
intro 6423
dne 6424
mp 348 6419 6425
mp 6283 911 6426
intro 6427
gen 6428
mp 359 911 6429
intro 6430
dne 6431
intro 6432
gen 6433
mp 6231 6272 6434
gen 6435
mp 362 6219 6436
intro 6437
spec 197 1 911
mp 191 6439 5011
intro 6440
gen 6441
mp 343 6438 6442
intro 6443
= 643 4124
imp 6445 83
all 6446
imp 6447 83
imp 6448 83
all 6449
imp 6450 83
= 1302 3134
imp 6452 83
all 6453
imp 6454 83
imp 6455 83
all 6456
imp 6457 83
spec 6456 1 911
= 317 315
spec 6446 5 911
+ 126 2841
= 1 6462
refl 315
law 6464
subst 6463 315 317 911 6465
mp 6460 6461 6466
intro 6467
mp 6448 6459 6468
intro 6469
mp 6458 911 6470
intro 6471
gen 6472
mp 320 911 6473
intro 6474
dne 6475
mp 6451 911 6476
intro 6477
gen 6478
mp 323 911 6479
intro 6480
dne 6481
intro 6482
gen 6483
gen 6484
gen 6485
mp 337 6444 6486
intro 6487
= 316 111
imp 6489 83
all 6490
imp 6491 83
+ 111 145
= 316 6493
imp 6494 83
all 6495
imp 6496 83
= 316 145
imp 6498 83
all 6499
imp 6500 83
= 565 1343
imp 6502 83
all 6503
imp 6504 83
= 565 126
imp 6506 83
all 6507
imp 6508 83
imp 6505 6509
imp 4354 6510
= 731 18
imp 6512 83
all 6513
imp 6514 83
= 731 17
imp 6516 83
all 6517
imp 6518 83
imp 6515 6519
imp 4395 6520
all 6521
spec 296 111 911
spec 6522 17 6523
spec 6511 147 6524
= 147 147
spec 6499 5 911
refl 147
law 6528
mp 6526 6527 6529
intro 6530
mp 6501 6525 6531
= 275 298
spec 6495 1 911
= 314 1
= 1 6493
refl 298
law 6537
subst 6536 298 299 911 6538
+ 0 314
= 1 6540
= 6540 1
+ 0 4624
spec 3 4624 911
= 6540 2
* 1 126
= 316 6546
spec 66 111 911
spec 6547 1 6548
refl 299
law 6550
subst 6545 275 4624 6549 6551
subst 6542 6543 4624 6544 6552
subst 6541 299 4624 6553 6551
subst 6535 4624 299 6554 6549
subst 6535 299 298 6539 6555
mp 6533 6534 6556
intro 6557
mp 6497 6532 6558
mp 6492 911 6559
intro 6560
gen 6561
mp 302 911 6562
intro 6563
dne 6564
mp 279 911 6565
intro 6566
gen 6567
mp 305 911 6568
intro 6569
dne 6570
intro 6571
gen 6572
gen 6573
mp 313 6488 6574
intro 6575
= 275 4153
imp 6577 83
all 6578
imp 6579 83
= 316 17
imp 6581 83
all 6582
imp 6583 83
= 316 18
imp 6585 83
all 6586
imp 6587 83
imp 6588 2698
imp 6584 6589
= 565 17
imp 6591 83
all 6592
imp 6593 83
= 565 18
imp 6595 83
all 6596
imp 6597 83
imp 6598 4354
imp 6594 6599
all 6600
spec 291 17 911
spec 6601 1 6602
spec 6590 5 6603
mp 287 6604 911
spec 4105 1 5187
subst 2698 8 13 6606 911
mp 6580 6605 6607
intro 6608
intro 6609
gen 6610
gen 6611
gen 6612
mp 297 6576 6613
intro 6614
= 316 596
imp 6616 83
all 6617
= 565 111
imp 6619 83
all 6620
imp 6621 83
+ 1063 1
= 6623 126
imp 6624 83
all 6625
imp 6626 83
spec 86 126 911
subst 4395 0 17 5049 6628
intro 6629
= 112 0
imp 6631 83
all 6632
imp 6633 83
spec 273 17 911
+ 0 126
= 1340 6636
imp 6637 83
all 6638
imp 6639 83
+ 0 5
= 1344 6641
imp 6642 83
all 6643
imp 6644 83
= 127 0
imp 6646 83
all 6647
imp 6648 83
imp 6645 6649
+ 4323 1
= 6651 18
imp 6652 83
all 6653
imp 6654 83
imp 6655 4775
all 6656
spec 165 17 911
spec 6657 0 6658
spec 6650 111 6659
= 6623 6636
imp 6661 83
all 6662
imp 6663 83
= 1340 1063
imp 6665 83
all 6666
imp 6667 83
= 4269 1088
imp 6669 83
all 6670
imp 6671 83
+ 1088 1
= 6673 5
imp 6674 83
all 6675
imp 6676 83
imp 6677 4281
imp 6672 6678
+ 0 111
spec 4296 596 4297
spec 6679 6680 6681
= 564 596
= 1311 1
imp 6684 4281
spec 109 564 911
spec 6685 596 6686
= 1 1063
refl 596
law 6689
subst 6688 596 564 1363 6690
mp 6683 6687 6691
mp 6668 6682 6692
= 127 6636
imp 6694 83
all 6695
imp 6696 83
= 6673 433
imp 6698 83
all 6699
imp 6700 83
imp 4311 6677
imp 6701 6702
+ 728 433
+ 6704 1
= 6705 17
imp 6706 83
all 6707
imp 6708 83
= 6705 5
imp 6710 83
all 6711
imp 6712 83
imp 107 6713
imp 6709 6714
all 6715
spec 124 596 911
spec 6716 111 6717
spec 6703 6680 6718
mp 6627 6719 911
= 111 6680
imp 2852 4311
spec 109 111 911
spec 6722 6680 6723
= 1 6636
spec 3 111 911
refl 6680
law 6727
subst 6725 6680 111 6726 6728
mp 6721 6724 6729
mp 6697 6720 6730
mp 6664 6693 6731
mp 6640 6660 6732
mp 6634 6635 6733
mp 381 6630 6734
intro 6735
= 2847 126
imp 6737 83
all 6738
imp 6739 83
= 6623 562
imp 6741 83
all 6742
imp 6743 83
= 6673 1288
imp 6745 83
all 6746
imp 6747 83
+ 1288 1
= 6749 5
imp 6750 83
all 6751
imp 6752 83
imp 6753 6677
imp 6748 6754
spec 6716 316 6717
spec 6755 111 6756
= 596 316
= 1063 1
imp 6759 6677
spec 109 596 911
spec 6760 316 6761
= 1 562
refl 316
law 6764
subst 6763 316 596 911 6765
mp 6758 6762 6766
mp 6744 6757 6767
= 4880 126
imp 6769 83
all 6770
imp 6771 83
= 2847 2841
imp 6773 83
all 6774
imp 6775 83
= 6749 2864
imp 6777 83
all 6778
imp 6779 83
+ 2864 1
= 6781 5
imp 6782 83
all 6783
imp 6784 83
imp 6785 6753
imp 6780 6786
+ 1541 1
= 6788 17
imp 6789 83
all 6790
imp 6791 83
= 6788 5
imp 6793 83
all 6794
imp 6795 83
imp 107 6796
imp 6792 6797
all 6798
spec 124 316 911
spec 6799 314 6800
spec 6787 111 6801
= 3670 728
imp 6803 83
all 6804
imp 6805 83
= 6749 729
imp 6807 83
all 6808
imp 6809 83
imp 107 6810
imp 6806 6811
= 3916 1276
imp 6813 83
all 6814
imp 6815 83
+ 3629 1
= 6817 1277
imp 6818 83
all 6819
imp 6820 83
imp 107 6821
imp 6816 6822
all 6823
= 3971 111
imp 6825 83
all 6826
imp 6827 83
+ 3626 1
= 6829 147
imp 6830 83
all 6831
imp 6832 83
imp 107 6833
imp 6828 6834
all 6835
all 6836
spec 156 126 911
spec 6837 126 6838
spec 6824 1 6839
spec 6812 5 6840
spec 91 126 911
mp 4321 6841 6842
mp 203 6843 6014
mp 6776 6802 6844
= 314 111
= 2841 1
imp 6847 6785
spec 109 314 911
spec 6848 111 6849
mp 6846 6850 911
mp 6772 6845 6851
mp 6740 6768 6852
mp 6627 6736 6853
mp 6622 911 6854
intro 6855
= 731 126
imp 6857 83
all 6858
imp 6859 83
spec 6858 1 911
= 4124 1063
= 1361 1333
= 729 126
imp 6863 6864
+ 1 3629
= 6866 13
= 3629 5
imp 6867 6868
all 6869
spec 46 565 911
spec 6870 111 6871
spec 6865 126 6872
= 730 1
+ 2841 565
+ 2864 729
= 6876 1
* 433 25
* 728 134
= 6879 1
= 6879 731
refl 6878
law 6882
subst 6881 25 5 911 6883
subst 6880 562 1063 911 6884
= 1 6879
* 728 112
+ 2864 731
= 6887 6888
* 1276 8
+ 1277 1279
= 6890 6891
all 6892
spec 74 433 911
spec 6893 17 6894
spec 6889 1 6895
subst 6886 6878 6875 6896 6883
subst 6877 6878 1063 6885 6897
= 730 1361
= 1 2864
refl 2841
law 6901
subst 6900 2841 126 911 6902
refl 4124
law 6904
subst 6899 126 2841 6903 6905
subst 6874 6875 1063 6898 6906
mp 6862 6873 6907
mp 6619 6861 6908
intro 6909
mp 6860 911 6910
intro 6911
gen 6912
mp 106 911 6913
intro 6914
dne 6915
mp 6622 911 6916
intro 6917
mp 199 6856 6918
intro 6919
dne 6920
mp 6622 911 6921
intro 6922
gen 6923
mp 6618 911 6924
intro 6925
dne 6926
mp 6584 911 6927
intro 6928
gen 6929
mp 278 911 6930
intro 6931
dne 6932
intro 6933
intro 6934
gen 6935
gen 6936
gen 6937
mp 292 6615 6938
intro 6939
spec 213 1 911
spec 212 0 6941
mp 272 6942 911
mp 96 6943 4790
intro 6944
gen 6945
mp 274 6940 6946
intro 6947
spec 1638 1 911
= 848 1
subst 514 5 254 911 3484
* 2022 1
* 2022 5
= 6953 1
+ 55 55
* 51 5
+ 6956 6956
= 6957 1
+ 1 55
+ 5 6956
= 6960 8
spec 56 1 911
refl 6959
law 6963
subst 6961 55 1 6962 6964
+ 1 6956
= 6957 6966
refl 6955
law 6968
subst 6967 55 1 6962 6969
subst 6958 6959 254 6965 6970
= 6952 6955
+ 51 5
* 6973 1
+ 55 59
= 6974 6975
all 6976
spec 80 51 911
spec 6977 51 6978
spec 6972 1 6979
subst 6954 6955 254 6971 6980
= 848 64
refl 236
law 6983
subst 6982 224 2022 2039 6984
subst 6950 6952 254 6981 6985
subst 6950 254 5 6951 6986
mp 259 6949 6987
intro 6988
mp 1640 911 6989
intro 6990
gen 6991
mp 257 911 6992
intro 6993
dne 6994
intro 6995
mp 263 911 6996
spec 859 1 911
= 1 848
subst 6999 236 5 911 6984
subst 475 236 254 6986 7000
mp 255 6998 7001
intro 7002
mp 861 911 7003
intro 7004
gen 7005
mp 261 911 7006
intro 7007
dne 7008
intro 7009
mp 264 6997 7010
intro 7011
gen 7012
mp 268 6948 7013
intro 7014
= 8 51
imp 7016 83
all 7017
imp 7018 83
spec 212 51 6941
spec 216 1 911
spec 215 51 7021
mp 245 911 911
intro 7023
intro 7024
mp 247 911 7025
intro 7026
dne 7027
spec 222 51 911
mp 231 7028 7029
mp 235 911 911
intro 7031
intro 7032
mp 243 7030 7033
intro 7034
dne 7035
mp 235 7022 7036
mp 7019 7020 7037
mp 341 7038 4795
intro 7039
intro 7040
gen 7041
gen 7042
mp 253 7015 7043
intro 7044
gen 5037
mp 223 7045 7046
intro 7047
+ 17 51
+ 7049 1
= 7050 904
imp 7051 83
all 7052
imp 7053 83
= 1344 18
imp 7055 83
all 7056
imp 7057 83
imp 7058 4246
all 7059
spec 165 5 911
spec 7060 1 7061
spec 163 51 7062
= 168 904
imp 7064 83
all 7065
imp 7066 83
= 7050 167
imp 7068 83
all 7069
imp 7070 83
+ 111 51
+ 7072 1
= 7073 344
imp 7074 83
all 7075
imp 7076 83
= 7073 5
imp 7078 83
all 7079
imp 7080 83
imp 4091 7081
imp 7077 7082
+ 1 51
+ 126 51
+ 7085 1
= 7086 17
imp 7087 83
all 7088
imp 7089 83
= 7086 5
imp 7091 83
all 7092
imp 7093 83
imp 107 7094
imp 7090 7095
all 7096
spec 124 904 911
spec 7097 6 7098
spec 7083 7084 7099
= 904 6
= 7049 1
imp 7102 7081
spec 109 904 911
spec 7103 6 7104
spec 4105 51 5187
= 1 7049
s 4531
s 3504
= 7109 192
refl 7108
law 7111
subst 7110 4531 5 4534 7112
addS 5 0
law 7114
subst 7102 7108 6 7113 7115
refl 904
law 7117
subst 7107 904 6 7116 7118
subst 6323 904 6973 7106 7119
subst 6384 6 6973 7120 6386
subst 7102 6973 6 7121 7106
mp 7101 7105 7122
mp 7071 7100 7123
= 7 904
imp 7125 83
all 7126
imp 7127 83
imp 185 4091
imp 5451 7129
spec 4100 192 4101
spec 7130 7084 7131
mp 172 7132 911
= 192 7084
= 6 1
imp 7135 185
spec 109 192 911
spec 7136 7084 7137
= 1 904
spec 15 1 911
spec 14 51 7140
refl 7084
law 7142
subst 7139 7084 218 7141 7143
= 904 1
s 2046
= 7108 192
add0 1
law 7148
refl 7146
law 7150
subst 7147 2046 1 7149 7151
addS 1 0
law 7153
subst 7145 7146 192 7152 7154
subst 7139 7084 192 7155 7143
subst 7135 7084 218 7141 7156
subst 7135 218 7084 7144 7157
mp 7134 7138 7158
mp 7128 7133 7159
mp 7067 7124 7160
mp 7054 7063 7161
intro 7162
gen 7163
gen 7164
mp 217 7048 7165
intro 7166
spec 4100 1 4101
spec 4155 5 7168
imp 476 4091
imp 120 7170
spec 209 5 911
spec 7171 1 7172
mp 107 7173 911
mp 186 7174 911
mp 185 7169 7175
mp 203 7176 911
mp 4180 4181 7177
intro 7178
dne 7179
intro 7180
intro 7181
gen 7182
gen 7183
mp 214 7167 7184
intro 7185
mp 191 6439 911
= 432 111
imp 7188 83
all 7189
imp 7190 83
spec 7189 1 911
+ 431 5
= 7193 1
= 1 132
refl 134
law 7196
subst 7195 134 17 911 7197
subst 487 17 134 7198 5048
= 7193 127
+ 51 1393
+ 111 192
+ 126 6
= 1 7203
= 7203 1
+ 111 218
+ 126 6973
= 7207 1
+ 51 112
+ 51 1343
= 7210 218
spec 1334 1 1335
refl 7209
law 7213
subst 7211 112 1393 7212 7214
+ 126 218
+ 51 127
= 7216 7217
+ 433 8
+ 5 1424
= 7219 7220
all 7221
spec 34 111 911
spec 7222 51 7223
spec 7218 1 7224
subst 7208 7209 7201 7215 7225
= 7203 127
refl 7202
law 7228
subst 7227 192 218 7157 7229
subst 7205 7206 7201 7226 7230
subst 7204 7202 7201 7231 7229
+ 51 111
+ 7233 1
+ 51 126
+ 7235 5
= 7236 1
+ 7235 1
= 7238 7217
+ 6973 1
+ 51 8
= 7240 7241
all 7242
spec 23 51 911
spec 7243 111 7244
spec 7239 1 7245
subst 7237 7209 7201 7215 7246
= 7193 13
= 431 1
spec 1334 51 1335
= 1 7085
= 7085 1
s 3515
s 4566
= 7254 192
refl 7253
law 7256
subst 7255 3515 111 3517 7257
addS 111 0
law 7259
subst 7252 7253 344 7258 7260
refl 7072
law 7262
subst 7251 7072 344 7261 7263
subst 7249 7072 7233 7250 7264
refl 454
law 7266
subst 7248 344 7233 7265 7267
subst 7194 7234 7201 7247 7268
subst 7194 7201 7202 7232 7269
subst 7200 192 5 6116 7270
subst 7194 134 17 7199 7271
mp 2196 7192 7272
intro 7273
mp 7191 911 7274
intro 7275
gen 7276
mp 195 7187 7277
intro 7278
dne 7279
mp 2199 911 7280
intro 7281
= 111 112
subst 7283 0 1 4436 4442
subst 4428 25 5 911 7284
mp 37 911 7285
intro 7286
dne 7287
mp 2199 911 7288
intro 7289
mp 191 7282 7290
intro 7291
dne 7292
mp 2199 911 7293
intro 7294
gen 7295
mp 106 911 7296
intro 7297
dne 7298
intro 7299
intro 7300
gen 7301
gen 7302
mp 210 7186 7303
intro 7304
imp 185 83
= 8 167
imp 7307 83
all 7308
imp 7309 83
imp 7306 7310
all 7311
imp 205 7312
all 7313
imp 96 83
imp 7315 272
all 7316
ind 205
mp 96 911 4790
intro 7319
dne 7320
intro 7321
gen 7322
mp 7317 7318 7323
= 25 344
imp 7325 83
all 7326
imp 7327 83
= 8 431
imp 7329 83
all 7330
imp 7331 83
spec 174 1 911
spec 173 17 7333
imp 4087 83
imp 7335 5460
spec 7336 1 911
imp 4087 5419
spec 174 17 911
spec 7338 1 7339
mp 120 7340 911
subst 2336 192 5 6116 7341
mp 2199 911 7342
intro 7343
mp 4216 7337 7344
mp 4056 7334 7345
subst 7332 192 5 6116 7346
mp 7328 911 7347
intro 7348
gen 7349
mp 195 7187 7350
intro 7351
dne 7352
mp 7310 911 7353
intro 7354
= 8 344
imp 7356 83
all 7357
imp 7358 83
spec 96 6 911
subst 7359 0 1 4436 7360
mp 7310 911 7361
intro 7362
mp 191 7355 7363
intro 7364
dne 7365
intro 7366
gen 7367
intro 7368
gen 7369
mp 7314 7324 7370
mp 206 7305 7371
intro 7372
= 192 0
imp 7374 83
= 6 192
imp 7376 83
all 7377
imp 7378 83
imp 7375 7379
imp 197 7380
all 7381
imp 2727 83
= 0 192
imp 7384 83
all 7385
imp 7386 83
imp 7383 7387
ind 197
mp 2727 911 2778
intro 7390
dne 7391
intro 7392
mp 7388 7389 7393
= 192 192
spec 7377 1 911
refl 192
law 7397
mp 7395 7396 7398
intro 7399
intro 7400
intro 7401
gen 7402
mp 7382 7394 7403
mp 198 7373 7404
intro 7405
mp 185 7169 911
spec 109 1 911
spec 108 5 7408
mp 226 7409 3485
mp 203 7407 7410
mp 4180 4181 7411
intro 7412
intro 7413
gen 7414
gen 7415
mp 189 7406 7416
intro 7417
nz 1
law 7419
+ 5 192
= 7421 4531
+ 1 6
= 7423 2046
= 6 0
imp 7424 7425
+ 1 167
= 7427 13
= 167 5
imp 7428 7429
all 7430
spec 46 192 911
spec 7431 0 7432
spec 7426 5 7433
+ 17 6
= 7435 1
+ 167 5
= 7437 1
subst 7438 5 4531 4537 911
+ 51 13
= 1 7437
+ 51 17
+ 7442 5
= 7443 1
+ 51 18
= 7445 218
refl 7241
law 7447
subst 7446 8 13 6606 7448
+ 7442 1
+ 51 25
= 7450 7451
spec 7243 5 7244
spec 7452 1 7453
subst 7444 7241 7440 7449 7454
= 7437 13
refl 7
law 7457
subst 7456 6 6973 7120 7458
subst 7438 7240 7440 7455 7459
subst 7441 7 7440 7460 7458
+ 5 218
+ 17 6973
= 7463 1
+ 17 218
= 7465 7451
+ 111 8
+ 5 112
= 7467 7468
all 7469
spec 34 5 911
spec 7470 51 7471
spec 7466 1 7472
subst 7464 7241 7440 7449 7473
= 7435 25
refl 7421
law 7476
subst 7475 192 218 7157 7477
subst 7436 7462 7440 7474 7478
subst 7436 7440 7 7461 7479
subst 7436 7 4531 7439 7480
mp 7422 7434 7481
mp 7374 7420 7482
mp 83 911 7483
intro 7484
gen 7485
mp 178 911 7486
intro 7487
dne 7488
intro 7489
gen 7490
mp 181 7418 7491
intro 7492
spec 5449 1 911
+ 344 5
= 7495 192
subst 514 5 25 4414 3484
= 7495 1
+ 51 42
s 25
s 134
= 1 7501
= 7501 1
+ 42 51
+ 623 51
= 7505 1
+ 1 7442
= 7462 7241
spec 34 1 911
spec 33 51 7509
spec 7508 17 7510
+ 1 7049
+ 5 7072
= 7513 8
spec 3715 51 3716
refl 7512
law 7516
subst 7514 7049 7442 7515 7517
= 4182 7468
spec 23 1 911
spec 22 17 7520
spec 7519 51 7521
subst 7506 7512 7507 7518 7522
subst 7506 7507 7499 7511 7523
s 42
= 1 7505
+ 42 0
s 7527
+ 623 0
s 7529
= 7530 192
add0 42
law 7532
refl 7528
law 7534
subst 7531 7527 42 7533 7535
addS 42 0
law 7537
subst 7506 7528 7525 7536 7538
refl 7504
law 7540
subst 7526 7504 7525 7539 7541
= 7501 192
refl 7500
law 7544
subst 7543 25 42 3717 7545
subst 7503 7525 7504 7542 7546
subst 7503 7504 7499 7524 7547
subst 7502 7500 7499 7548 7545
+ 7233 5
= 7550 1
+ 51 134
= 7552 218
refl 7451
law 7554
subst 7553 25 42 3717 7555
= 7234 7209
spec 7243 17 7244
spec 7557 1 7558
subst 7551 7451 7499 7556 7559
= 7495 13
= 344 1
= 1 7072
= 7072 1
= 7253 192
refl 7109
law 7566
subst 7565 3504 17 3506 7567
addS 17 0
law 7569
subst 7564 7109 167 7568 7570
refl 7049
law 7572
subst 7563 7049 167 7571 7573
subst 7562 7049 7442 7515 7574
refl 168
law 7576
subst 7561 167 7442 7575 7577
subst 7498 7450 7499 7560 7578
subst 7498 7499 7500 7549 7579
subst 7496 25 5 7497 7580
mp 169 7494 7581
intro 7582
mp 5451 911 7583
intro 7584
gen 7585
mp 106 911 7586
intro 7587
dne 7588
intro 7589
gen 7590
gen 7591
mp 175 7493 7592
intro 7593
spec 129 1 911
+ 112 5
= 7596 18
= 1344 112
= 1343 111
imp 7598 7599
= 4322 8
= 1022 5
imp 7601 7602
all 7603
spec 40 112 911
spec 7604 17 7605
spec 7600 5 7606
+ 1343 17
= 7608 1
+ 1 623
+ 132 5
= 1 7611
= 7611 1
+ 561 5
= 7614 1
+ 5 1393
spec 7470 1 7471
spec 32 111 7617
+ 17 1343
= 7619 25
refl 7468
law 7621
subst 7620 112 1393 7212 7622
+ 17 127
= 4191 7624
= 158 7467
all 7626
spec 23 5 911
spec 7627 111 7628
spec 7625 1 7629
subst 7615 7468 7616 7623 7630
subst 7615 7616 7610 7618 7631
= 7611 13
refl 158
law 7634
subst 7633 134 623 4006 7635
subst 7613 4182 7610 7632 7636
subst 7612 158 7610 7637 7635
+ 1393 5
+ 4061 17
= 7640 1
+ 1 134
+ 5 132
= 7643 8
refl 7642
law 7645
subst 7644 134 623 4006 7646
+ 4061 1
= 7648 1322
spec 22 111 7520
spec 7649 5 7650
subst 7641 7642 7610 7647 7651
= 7608 42
refl 7596
law 7654
subst 7653 112 1393 7212 7655
subst 7609 7639 7610 7652 7656
subst 7609 7610 158 7638 7657
subst 7609 158 18 911 7658
mp 7597 7607 7659
mp 113 7595 7660
intro 7661
mp 131 911 7662
intro 7663
gen 7664
mp 161 911 7665
intro 7666
dne 7667
intro 7668
gen 7669
gen 7670
gen 7671
mp 166 7594 7672
intro 7673
* 433 111
+ 7675 1
= 7676 145
imp 7677 83
all 7678
imp 7679 83
* 728 126
+ 7681 1
= 7682 7675
imp 7683 83
all 7684
imp 7685 83
* 5 111
+ 7687 316
+ 7675 7688
= 7689 145
spec 7684 7688 911
* 17 126
+ 7692 64
+ 7681 7693
= 7694 4624
= 1 4335
refl 4323
law 7697
subst 7696 4323 126 911 7698
subst 2289 126 4323 7699 5579
* 4335 5
+ 7692 7701
+ 7681 7702
* 4335 1
= 7703 7704
= 1 1343
refl 112
law 7707
subst 7706 112 17 911 7708
subst 487 17 112 7709 5048
= 7703 1
* 111 433
+ 7687 7712
+ 1305 7713
+ 64 7714
* 4323 112
* 4335 1343
= 1 7717
= 7717 1
* 4068 1393
+ 17 728
* 7721 4061
= 7722 1
+ 64 7687
+ 1305 7712
+ 7724 7725
* 5 17
+ 7727 7692
* 126 728
+ 1312 7729
+ 7728 7730
= 7731 1
+ 7687 7725
+ 64 7733
+ 7692 7730
+ 7727 7735
+ 7727 1
= 7736 7737
+ 7692 1317
+ 7692 1
+ 1312 7740
= 7739 7741
+ 7712 8
+ 7712 1
+ 5 7744
= 7743 7745
all 7746
spec 34 7687 911
spec 7747 1305 7748
spec 7742 7712 7749
refl 7734
law 7751
subst 7738 7733 7714 7750 7752
+ 7728 1
+ 7727 7740
= 7754 7755
* 17 111
+ 7757 5
+ 7758 1
+ 7757 8
= 7759 7760
all 7761
spec 23 64 911
spec 7762 7687 7763
spec 7756 7725 7764
subst 7732 7734 7715 7753 7765
* 5 1393
* 433 1393
+ 7767 7768
* 17 4061
* 728 4061
+ 7770 7771
= 7772 1
+ 7724 7768
+ 7728 7771
= 7775 7754
= 7771 1
+ 565 7675
+ 729 7681
= 7779 1
+ 1305 7675
+ 1312 7681
= 7782 1317
spec 1355 111 1356
refl 7781
law 7785
subst 7783 7675 7712 7784 7786
+ 1 7681
= 7779 7788
refl 7778
law 7790
subst 7789 565 1305 1357 7791
subst 7780 7781 7725 7787 7792
* 728 8
+ 729 731
= 7794 7795
spec 6893 1 6894
spec 7796 111 7797
subst 7777 7778 7725 7793 7798
refl 7774
law 7800
subst 7776 7768 7725 7799 7801
+ 1 7771
= 7772 7803
= 7770 1
+ 59 7687
+ 69 7692
+ 1 7692
= 7807 7808
= 70 4617
spec 66 5 911
spec 7810 1 7811
refl 7806
law 7813
subst 7809 59 64 7812 7814
* 111 8
+ 147 275
= 7816 7817
all 7818
spec 74 5 911
spec 7819 1 7820
spec 72 111 7821
subst 7805 7806 7724 7815 7822
refl 7769
law 7824
subst 7804 7767 7724 7823 7825
subst 7773 7774 7726 7802 7826
* 7721 1
+ 70 731
= 7828 7829
* 134 1
+ 275 59
= 7831 7832
all 7833
spec 80 5 911
spec 7834 433 7835
spec 7830 1393 7836
subst 7723 7769 7726 7827 7837
subst 7723 7726 7715 7766 7838
* 4068 112
* 7721 1343
= 7841 7828
refl 7840
law 7843
subst 7842 112 1393 7212 7844
* 1 1343
= 7717 7846
spec 3787 5 3788
refl 7716
law 7849
subst 7847 4323 4068 7848 7850
subst 7719 7840 7720 7845 7851
subst 7719 7720 7715 7839 7852
subst 7718 7716 7715 7853 7850
+ 1305 7687
+ 64 7855
+ 7712 7856
+ 1312 7692
+ 7727 7858
+ 7729 7859
= 7860 1
+ 7712 7855
+ 64 7862
+ 7729 7858
+ 7727 7864
= 7865 7737
= 7864 1
+ 7712 7687
+ 1305 7868
+ 7729 7692
+ 1312 7870
= 7871 1317
+ 7729 1
+ 1 7729
= 7873 7874
spec 15 7712 911
spec 7875 7687 7876
refl 7869
law 7878
subst 7872 7868 7713 7877 7879
+ 7729 1317
+ 1312 7873
= 7881 7882
* 433 1276
+ 7884 8
+ 7884 1
+ 5 7886
= 7885 7887
all 7888
spec 34 7712 911
spec 7889 1305 7890
spec 7883 7687 7891
subst 7867 7869 7714 7880 7892
refl 7863
law 7894
subst 7866 7862 7714 7893 7895
+ 7729 7737
+ 7727 7873
= 7897 7898
spec 7889 64 7890
spec 7899 7855 7900
subst 7861 7863 7715 7896 7901
* 4323 1
+ 7687 7903
+ 7712 7904
+ 7729 7702
= 7906 7873
= 7702 1
+ 64 1305
+ 7687 7909
+ 7727 1312
+ 7692 7911
= 7912 1
+ 7687 1305
+ 64 7914
+ 7692 1312
+ 7727 7916
= 7917 7737
= 7740 7808
spec 15 7687 911
spec 7919 1305 7920
refl 7915
law 7922
subst 7918 7914 7855 7921 7923
+ 7692 7737
= 7925 7755
spec 7747 64 7748
spec 7926 1305 7927
subst 7913 7915 7856 7924 7928
= 7702 7740
= 7701 1
* 4068 1
* 7721 5
= 7933 1
+ 59 565
+ 69 729
= 7936 1
+ 64 565
+ 7727 729
= 7939 7737
refl 7938
law 7941
subst 7940 565 1305 1357 7942
= 7936 1361
refl 7935
law 7945
subst 7944 59 64 7812 7946
subst 7937 7938 7909 7943 7947
spec 7830 1 7836
subst 7934 7935 7909 7948 7949
= 7701 64
refl 7903
law 7952
subst 7951 4323 4068 7848 7953
subst 7931 7932 7909 7950 7954
refl 7904
law 7956
subst 7930 7903 7909 7955 7957
subst 7908 7910 7856 7929 7958
refl 7905
law 7960
subst 7907 7904 7856 7959 7961
+ 1 7702
= 7703 7963
+ 7675 7904
refl 7965
law 7966
subst 7964 7675 7712 7784 7967
subst 7711 7905 7857 7962 7968
subst 7711 7857 7715 7902 7969
subst 7711 7715 7716 7854 7970
subst 7705 112 17 7710 7971
subst 7695 4323 126 7700 7972
mp 7690 7691 7973
intro 7974
mp 7686 911 7975
intro 7976
gen 7977
mp 115 911 7978
intro 7979
dne 7980
mp 7680 911 7981
intro 7982
gen 7983
mp 130 911 7984
intro 7985
dne 7986
intro 7987
intro 7988
gen 7989
gen 7990
gen 7991
gen 7992
mp 157 7674 7993
intro 7994
+ 1265 1
= 7996 132
imp 7997 83
all 7998
imp 7999 83
+ 1275 1
= 8001 1265
imp 8002 83
all 8003
imp 8004 83
+ 1265 8
= 8006 132
spec 8003 8 911
+ 1275 18
= 8009 1393
= 8009 4336
= 8009 1
+ 5 1458
+ 1 8013
+ 4323 112
+ 4335 1343
= 1 8016
= 8016 1
+ 4068 1393
+ 7721 4061
= 8020 1
+ 1 1458
+ 5 8022
spec 32 1458 7617
+ 433 1393
+ 5 8025
+ 728 4061
+ 17 8027
= 8028 25
= 8027 1
+ 1 1265
+ 5 1275
= 8032 8
spec 3787 111 3788
refl 8031
law 8035
subst 8033 1265 1458 8034 8036
+ 1276 8
+ 5 3916
= 8038 8039
all 8040
spec 34 433 911
spec 8041 1 8042
spec 3672 111 8043
subst 8030 8031 8022 8037 8044
refl 8026
law 8046
subst 8029 8025 8022 8045 8047
+ 7721 1
+ 17 3670
= 8049 8050
spec 7627 433 7628
spec 8051 1393 8052
subst 8021 8026 8023 8048 8053
subst 8021 8023 8014 8024 8054
+ 4068 112
+ 7721 1343
= 8057 8049
refl 8056
law 8059
subst 8058 112 1393 7212 8060
+ 1 1343
= 8016 8062
refl 8015
law 8064
subst 8063 4323 4068 7848 8065
subst 8018 8056 8019 8061 8066
subst 8018 8019 8014 8055 8067
subst 8017 8015 8014 8068 8065
+ 1458 13
+ 4671 4153
= 8071 1
+ 1 4068
+ 111 8073
+ 5 7721
+ 126 8075
= 8076 1
+ 111 4068
+ 1 8078
+ 126 7721
+ 5 8080
= 8081 8
+ 126 25
= 8083 7624
spec 7222 5 7223
spec 8084 433 8085
refl 8079
law 8087
subst 8082 8078 8013 8086 8088
spec 7222 1 7223
spec 1323 4068 8090
subst 8077 8079 8014 8089 8091
+ 433 13
+ 111 8093
+ 728 4153
+ 126 8095
= 8096 127
= 8095 1
+ 1 4323
+ 5 4335
= 8100 8
refl 8099
law 8102
subst 8101 4323 4068 7848 8103
spec 3672 5 8043
subst 8098 8099 8073 8104 8105
refl 8094
law 8107
subst 8097 8093 8073 8106 8108
+ 4671 1
+ 126 3670
= 8110 8111
= 6651 7219
all 8113
spec 23 111 911
spec 8114 433 8115
spec 8112 13 8116
subst 8072 8094 8074 8109 8117
subst 8072 8074 8014 8092 8118
+ 1458 8
+ 4671 18
= 8121 8110
refl 8120
law 8123
subst 8122 8 13 6606 8124
+ 1 18
= 8009 8126
refl 8006
law 8128
subst 8127 1265 1458 8034 8129
subst 8012 8120 8070 8125 8130
subst 8012 8070 8014 8119 8131
subst 8012 8014 8015 8069 8132
subst 8011 112 17 7710 8133
subst 8010 4323 126 7700 8134
mp 8007 8008 8135
intro 8136
mp 8005 911 8137
intro 8138
gen 8139
mp 115 911 8140
intro 8141
dne 8142
mp 8000 911 8143
intro 8144
gen 8145
mp 130 911 8146
intro 8147
dne 8148
intro 8149
intro 8150
gen 8151
gen 8152
gen 8153
gen 8154
mp 144 7995 8155
intro 8156
= 1321 17
spec 4877 8 911
+ 433 18
= 8160 1
= 8160 13
= 1 1022
refl 1343
law 8164
subst 8163 1343 111 911 8165
refl 111
law 8167
subst 1787 111 1343 8166 8168
+ 1 4061
+ 1022 5
= 1 8171
= 8171 1
+ 4203 5
= 8174 1
+ 5 1333
spec 32 126 7617
+ 17 4323
= 8178 25
spec 1426 1 1427
refl 1322
law 8181
subst 8179 127 1333 8180 8182
+ 17 1424
= 4204 8184
spec 7627 126 7628
spec 8185 1 8186
subst 8175 1322 8176 8183 8187
subst 8175 8176 8170 8177 8188
= 8171 13
spec 1426 5 1427
refl 1344
law 8192
subst 8190 1343 4061 8191 8193
subst 8173 7648 8170 8189 8194
subst 8172 1344 8170 8195 8193
+ 126 13
+ 433 4153
= 8198 1
+ 5 1022
= 8200 8
refl 8062
law 8202
subst 8201 1343 4061 8191 8203
spec 3673 1 3674
spec 7221 5 8205
subst 8199 8062 8170 8204 8206
= 8160 1424
refl 1321
law 8209
subst 8208 8 13 6606 8210
subst 8161 8197 8170 8207 8211
subst 8161 8170 1344 8196 8212
subst 8162 1343 111 8169 8213
subst 8161 112 17 7710 8214
mp 8158 8159 8215
intro 8216
mp 4879 911 8217
intro 8218
gen 8219
mp 115 911 8220
intro 8221
dne 8222
mp 4246 911 8223
intro 8224
gen 8225
mp 115 911 8226
intro 8227
dne 8228
intro 8229
intro 8230
gen 8231
gen 8232
gen 8233
mp 125 8157 8234
intro 8235
= 4531 1
spec 105 0 911
= 3504 1
subst 8239 5 1 911 4534
mp 8237 8238 8240
intro 8241
intro 8242
gen 8243
gen 8244
mp 110 8236 8245
intro 8246
= 7084 192
spec 99 51 911
= 1 6
subst 8250 192 218 7157 7398
subst 7145 218 192 8251 7141
mp 8248 8249 8252
intro 8253
gen 8254
mp 102 8247 8255
intro 8256
spec 94 1 911
mp 3 8258 5251
intro 8259
gen 8260
mp 97 8257 8261
intro 8262
= 2046 1
spec 89 0 911
mp 8264 8265 7149
intro 8266
gen 8267
mp 92 8263 8268
intro 8269
* 1 0
= 8271 0
spec 84 0 911
mul0 1
law 8274
mp 8272 8273 8275
intro 8276
gen 8277
mp 87 8270 8278
intro 8279
* 596 5
= 8281 1
* 1 18
* 5 596
= 8284 1
+ 4617 64
+ 7687 7727
= 8287 1
+ 70 64
+ 147 7727
= 8290 4753
spec 66 1 911
spec 65 5 8292
refl 8289
law 8294
subst 8291 64 59 8293 8295
+ 1 7727
= 8287 8297
spec 65 17 8292
refl 8286
law 8300
subst 8298 4617 70 8299 8301
subst 8288 8289 77 8296 8302
* 5 112
+ 7687 59
= 8304 8305
spec 74 1 911
spec 73 17 8307
spec 8306 5 8308
subst 8285 8286 77 8303 8309
* 596 1
* 1 596
= 8311 8312
spec 66 18 911
spec 8313 1 8314
subst 8282 8283 77 8310 8315
gen 8316
gen 8317
gen 8318
mp 81 8280 8319
intro 8320
* 17 7421
* 17 192
+ 69 8323
= 8322 8324
imp 72 8325
all 8326
* 5 2046
+ 59 2782
= 8328 8329
ind 72
* 17 4531
= 8332 1
= 69 1
+ 59 0
+ 69 0
= 8336 367
= 1 2786
refl 2782
law 8339
subst 8338 2782 0 2794 8340
refl 8335
law 8342
subst 8337 0 2782 8341 8343
= 1 8336
add0 59
law 8346
subst 8345 8335 59 8347 8343
subst 8334 8335 8329 8344 8348
= 8332 70
refl 8328
law 8351
subst 8350 2046 1 7149 8352
subst 8333 59 8329 8349 8353
mp 8330 8331 8354
* 111 7435
= 8356 1
* 17 9
s 18
* 111 8359
= 8360 1
+ 68 17
* 111 18
+ 8363 111
= 8364 1
+ 71 17
+ 392 147
+ 8367 111
= 8368 1
+ 70 17
+ 69 8370
+ 147 111
+ 392 8372
= 8373 393
* 111 6
= 1 8375
mulS 17 1
law 8377
refl 8323
law 8379
subst 8376 8323 8370 8378 8380
refl 8371
law 8382
subst 8374 8370 8323 8381 8383
+ 8367 1
+ 392 4753
= 8385 8386
+ 5297 1
+ 459 8
= 8388 8389
all 8390
spec 23 69 911
spec 8391 70 8392
spec 8387 17 8393
subst 8369 8371 8324 8384 8394
= 8364 1393
refl 8362
law 8397
subst 8396 68 71 911 8398
subst 8365 8366 8324 8395 8399
mulS 17 8
law 8401
subst 8361 8362 8324 8400 8402
= 8356 275
addS 5 1
law 8405
refl 8322
law 8407
subst 8404 7421 9 8406 8408
subst 8357 8358 8324 8403 8409
intro 8410
gen 8411
mp 8327 8355 8412
gen 8413
gen 8414
mp 75 8321 8415
intro 8416
* 5 192
* 192 5
= 8418 8419
imp 65 8420
all 8421
= 8271 48
ind 65
= 2782 1
= 1 675
refl 48
law 8427
subst 8426 48 0 3508 8428
subst 8425 0 48 8429 8275
mp 8423 8424 8430
* 17 6
= 8432 1
+ 59 5
+ 69 17
= 8435 1
+ 64 5
* 6 17
= 1 8438
spec 62 1 911
spec 61 5 8440
refl 8419
law 8442
subst 8439 8419 8437 8441 8443
= 8435 42
refl 8434
law 8446
subst 8445 59 64 911 8447
subst 8436 8437 8419 8444 8448
mulS 5 1
law 8450
subst 8433 8434 8419 8449 8451
intro 8452
gen 8453
mp 8422 8431 8454
gen 8455
mp 67 8417 8456
intro 8457
* 6 192
+ 8418 192
= 8459 8460
imp 61 8461
all 8462
+ 8271 0
= 6254 8464
ind 61
= 6258 1
= 1 2783
add0 8271
law 8469
refl 8464
law 8471
subst 8468 8464 8271 8470 8472
= 1 2782
refl 8271
law 8475
subst 8474 8271 0 8275 8476
subst 2112 8271 8464 8473 8477
subst 8467 0 8464 8478 6262
mp 8465 8466 8479
* 167 6
= 8481 1
+ 5468 167
= 8483 1
+ 60 6
+ 69 5
+ 8486 167
= 8487 1
+ 60 5
s 8489
+ 8486 17
s 8491
= 8492 1
+ 8434 1
s 8494
+ 8435 5
s 8496
= 8497 1
+ 8434 192
+ 8435 6
= 8500 7423
= 1 8432
refl 8418
law 8503
subst 8502 8418 8434 8451 8504
refl 8499
law 8506
subst 8501 8434 8418 8505 8507
= 1 8500
addS 8434 1
law 8510
subst 8509 8499 8495 8511 8507
subst 8498 8499 8460 8508 8512
= 8492 192
+ 8486 1
+ 367 5
= 8515 8516
+ 5249 1
+ 393 5
= 8518 8519
all 8520
spec 29 59 911
spec 8521 1 8522
spec 8517 5 8523
refl 8490
law 8525
subst 8514 8489 8494 8524 8526
subst 8493 8495 8460 8513 8527
addS 60 5
law 8529
subst 8488 8490 8460 8528 8530
= 8483 7427
subst 8532 58 60 911 6393
subst 8484 8485 8460 8531 8533
mulS 6 1
law 8535
subst 8482 6391 8460 8534 8536
intro 8537
gen 8538
mp 8463 8480 8539
gen 8540
mp 63 8458 8541
intro 8542
* 51 192
= 8544 192
imp 56 8545
all 8546
* 51 0
= 8548 0
ind 56
mul0 51
law 8551
mp 8549 8550 8552
* 51 6
= 8554 1
+ 55 51
+ 6956 51
= 8557 1
+ 55 0
s 8559
+ 6956 0
s 8561
= 8562 1
s 55
s 6956
= 8565 192
refl 8564
law 8567
subst 8566 55 1 911 8568
= 8562 192
add0 55
law 8571
refl 8560
law 8573
subst 8570 8559 55 8572 8574
subst 8563 8564 192 8569 8575
addS 55 0
law 8577
subst 8558 8560 192 8576 8578
mulS 51 1
law 8580
subst 8555 8556 192 8579 8581
intro 8582
gen 8583
mp 8547 8553 8584
mp 57 8543 8585
intro 8586
= 4845 1
+ 8271 1
+ 2782 5
= 8590 1
= 8590 13
refl 8589
law 8593
subst 8592 8271 0 8275 8594
subst 8591 2 1 5251 8595
mulS 1 0
law 8597
subst 8588 8589 1 8596 8598
gen 8599
mp 54 8587 8600
intro 8601
* 0 192
= 8603 0
imp 49 8604
all 8605
* 0 0
= 8607 0
ind 49
mul0 0
law 8610
mp 8608 8609 8611
* 0 6
= 8613 1
+ 48 0
+ 675 0
= 8616 1
add0 48
law 8618
subst 8617 48 0 911 8619
mulS 0 1
law 8621
subst 8614 8615 0 8620 8622
intro 8623
gen 8624
mp 8606 8612 8625
mp 50 8602 8626
intro 8627
= 112 25
imp 8629 2822
= 127 8
imp 8631 2901
all 8632
spec 40 17 911
spec 8633 5 8634
spec 8630 1 8635
= 623 1
spec 14 5 7140
subst 8637 13 8 8638 911
subst 4421 42 8 8639 3717
mp 36 8636 8640
intro 8641
gen 8642
gen 8643
gen 8644
mp 47 8628 8645
intro 8646
+ 17 192
= 8648 7421
imp 8649 37
imp 38 8650
all 8651
= 4531 2046
imp 8653 103
ind 38
subst 8239 2046 1 7149 911
subst 475 4531 1 8656 4537
intro 8657
mp 8654 8655 8658
= 7500 9
inj 25 8
law 8661
+ 111 6
= 8663 1
subst 8664 7421 9 8406 911
= 1 8663
addS 17 1
law 8667
refl 8648
law 8669
subst 8666 8648 7500 8668 8670
subst 7503 8648 9 8665 8671
mp 8660 8662 8672
mp 36 911 8673
intro 8674
intro 8675
gen 8676
mp 8652 8659 8677
gen 8678
gen 8679
mp 41 8647 8680
intro 8681
+ 111 18
= 8683 1
+ 596 5
= 8685 1
+ 4153 1
+ 17 112
= 613 8688
spec 7627 17 7628
spec 8689 1 8690
= 8685 13
refl 19
law 8693
subst 8692 18 4153 4163 8694
subst 8686 8687 31 8691 8695
= 1 8685
+ 596 1
+ 111 25
= 8698 8699
spec 1346 5 1347
spec 8700 1 8701
subst 8697 19 20 8702 8694
subst 8684 19 31 8696 8703
gen 8704
gen 8705
gen 8706
mp 35 8682 8707
intro 8708
+ 17 13
+ 134 17
= 1 8711
spec 1346 1 1347
spec 7626 5 8713
refl 26
law 8715
subst 8712 26 8710 8714 8716
= 8683 112
refl 20
law 8719
subst 8718 8 13 6606 8720
subst 8684 8710 26 8717 8721
subst 8686 20 26 8722 8702
gen 8723
gen 8724
gen 8725
mp 30 8709 8726
intro 8727
+ 18 192
+ 17 7421
= 8729 8730
imp 21 8731
all 8732
+ 8 0
+ 5 2046
= 8734 8735
ind 21
+ 18 0
= 8738 1
= 18 25
= 1 4531
refl 2046
law 8742
subst 8741 2046 1 7149 8743
subst 8740 1 2046 8744 4539
add0 8
law 8746
subst 8739 8 8735 8745 8747
mp 8736 8737 8748
+ 596 6
= 8750 1
s 19
s 8685
= 8753 1
s 20
s 8683
= 8756 1
+ 17 9
+ 111 8359
= 8759 112
= 1 7435
subst 8761 7421 9 8406 7477
refl 8758
law 8763
subst 8760 9 7421 8762 8764
= 1 8759
addS 17 8
law 8767
subst 8766 8758 8755 8768 8764
subst 8757 8758 8730 8765 8769
= 8753 192
refl 8752
law 8772
subst 8771 19 20 911 8773
subst 8754 8755 8730 8770 8774
addS 18 1
law 8776
subst 8751 8752 8730 8775 8777
intro 8778
gen 8779
mp 8733 8749 8780
gen 8781
gen 8782
mp 24 8728 8783
intro 8784
+ 192 5
= 7421 8786
imp 14 8787
all 8788
= 2046 2
ind 14
= 1 6641
refl 2
law 8793
subst 8792 2 1 5251 8794
subst 8237 1 2 8795 7149
mp 8790 8791 8796
= 8359 1
s 13
+ 6 17
= 1 8800
spec 11 1 911
spec 10 5 8802
refl 8786
law 8804
subst 8801 8786 8799 8803 8805
= 8359 192
refl 9
law 8808
subst 8807 8 13 911 8809
subst 8798 8799 8786 8806 8810
subst 7436 9 8786 8811 8406
intro 8812
gen 8813
mp 8789 8797 8814
gen 8815
mp 16 8785 8816
intro 8817
+ 6 192
s 7421
= 8819 8820
imp 10 8821
all 8822
+ 192 0
= 8824 7146
ind 10
+ 6 0
= 8827 1
subst 7376 1 2046 8744 7398
add0 192
law 8830
subst 8828 192 7146 8829 8831
mp 8825 8826 8832
+ 167 6
= 8834 1
s 7
s 7437
= 8837 1
s 9
s 8359
= 8840 192
refl 8839
law 8842
subst 8841 9 7421 8762 8843
= 8837 192
refl 8836
law 8846
subst 8845 7 9 911 8847
subst 8838 8839 8820 8844 8848
addS 6 1
law 8850
subst 8835 8836 8820 8849 8851
intro 8852
gen 8853
mp 8823 8833 8854
gen 8855
mp 12 8818 8856
intro 8857
+ 0 192
= 8859 192
imp 3 8860
all 8861
= 2789 0
ind 3
mp 8863 8864 2791
+ 0 6
= 8866 1
s 2
s 6641
= 8869 192
refl 8868
law 8871
subst 8870 2 1 911 8872
addS 0 1
law 8874
subst 8867 8868 192 8873 8875
intro 8876
gen 8877
mp 8862 8865 8878
mp 4 8858 8879"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + n1)) → False)) → False) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → ((∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + n1)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + (Nat.succ 0)) = (n1 + n1))) → ((∃ n1 : Nat, (n0 = (n1 + n1))) → False)) ∧ (((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∃ n1 : Nat, ((n0 + (Nat.succ 0)) = (n1 + n1)))))) :=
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
