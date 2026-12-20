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
z
s 10
s 11
* 12 3
+ 13 11
= 0 14
imp 15 6
all 16
imp 17 6
= 1 14
imp 19 6
all 20
imp 21 6
imp 18 22
imp 22 18
imp 24 6
imp 23 25
imp 26 6
imp 9 27
imp 27 9
imp 29 6
imp 28 30
imp 31 6
all 32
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
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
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
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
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
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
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
+ 17 309
= 426 665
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
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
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
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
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
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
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
imp 344 793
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
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
+ 111 843
+ 17 365
= 869 870
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
imp 876 83
= 17 383
imp 878 83
all 879
imp 880 83
imp 881 387
imp 387 881
imp 883 83
imp 882 884
imp 885 83
imp 877 886
imp 886 877
imp 888 83
imp 887 889
imp 890 83
all 891
all 892
+ 132 562
+ 596 565
= 894 895
imp 896 83
all 897
imp 898 83
imp 899 83
all 900
imp 901 83
imp 902 582
all 903
all 904
all 905
all 906
imp 582 902
all 908
all 909
all 910
all 911
= 18 383
imp 913 83
all 914
imp 915 83
imp 916 886
imp 886 916
imp 918 83
imp 917 919
imp 920 83
all 921
all 922
imp 862 83
imp 924 387
imp 387 924
imp 926 83
imp 925 927
imp 928 83
all 929
= 17 858
imp 931 83
all 932
imp 933 83
imp 934 862
imp 862 934
imp 936 83
imp 935 937
imp 938 83
imp 939 916
imp 916 939
hyp
spec 867 1 942
mp 863 942 942
intro 944
intro 945
mp 866 943 946
intro 947
dne 948
imp 881 83
imp 950 934
imp 934 950
imp 952 83
imp 951 953
spec 867 5 942
mp 952 942 942
intro 956
intro 957
mp 954 955 958
intro 959
dne 960
mp 934 961 942
= 134 383
imp 963 83
all 964
imp 965 83
= 111 383
imp 967 83
all 968
imp 969 83
imp 970 387
imp 387 970
imp 972 83
imp 971 973
imp 974 83
imp 966 975
imp 975 966
imp 977 83
imp 976 978
imp 979 83
spec 922 5 942
spec 980 1 981
mp 917 942 942
intro 983
intro 984
mp 920 982 985
intro 986
dne 987
mp 916 988 942
mp 883 942 942
intro 990
intro 991
mp 885 989 992
intro 993
dne 994
mp 387 995 942
mp 881 962 996
intro 997
mp 834 949 998
intro 999
mp 935 942 1000
mp 951 942 942
intro 1002
intro 1003
mp 954 955 1004
intro 1005
dne 1006
mp 864 942 942
intro 1008
intro 1009
mp 866 943 1010
intro 1011
dne 1012
mp 862 1013 942
mp 882 942 942
intro 1015
intro 1016
mp 885 989 1017
intro 1018
dne 1019
mp 881 1020 942
mp 387 1014 1021
intro 1022
mp 950 1007 1023
intro 1024
mp 936 1001 1025
intro 1026
intro 1027
mp 941 942 1028
mp 918 942 942
intro 1030
intro 1031
mp 920 982 1032
intro 1033
dne 1034
spec 929 1 942
mp 925 942 942
intro 1037
intro 1038
mp 928 1036 1039
intro 1040
dne 1041
mp 881 962 942
intro 1043
mp 936 942 942
intro 1045
intro 1046
mp 938 942 1047
intro 1048
dne 1049
mp 862 1050 942
mp 934 1044 1051
intro 1052
mp 924 1042 1053
intro 1054
mp 882 942 1055
imp 934 83
imp 1057 881
imp 881 1057
imp 1059 83
imp 1058 1060
spec 929 5 942
mp 1058 942 942
intro 1063
intro 1064
mp 1061 1062 1065
intro 1066
dne 1067
mp 387 1014 942
intro 1069
mp 935 942 942
intro 1071
intro 1072
mp 938 942 1073
intro 1074
dne 1075
mp 934 1076 942
mp 862 1070 1077
intro 1078
mp 1057 1068 1079
intro 1080
mp 883 1056 1081
intro 1082
mp 886 1035 1083
intro 1084
mp 940 1029 1085
intro 1086
gen 1087
gen 1088
intro 1089
mp 834 949 942
mp 862 942 1091
intro 1092
dne 1093
intro 1094
mp 925 942 1095
intro 1070
mp 926 1096 1097
intro 1098
gen 1099
mp 930 1090 1100
intro 1101
+ 126 843
= 1103 870
imp 1104 83
all 1105
imp 1106 83
imp 1107 83
all 1108
imp 1109 83
imp 1110 975
imp 975 1110
imp 1112 83
imp 1111 1113
imp 1114 83
spec 892 5 942
spec 1115 1 1116
mp 887 942 942
intro 1118
intro 1119
mp 890 1117 1120
intro 1121
dne 1122
+ 596 843
+ 17 17
+ 1125 365
= 1124 1126
imp 1127 83
all 1128
imp 1129 83
imp 1130 83
all 1131
imp 1132 83
+ 132 843
+ 596 365
= 1134 1135
imp 1136 83
all 1137
imp 1138 83
imp 1139 83
all 1140
imp 1141 83
+ 111 365
= 1103 1143
imp 1144 83
all 1145
imp 1146 83
imp 1147 83
all 1148
imp 1149 83
imp 1142 1150
+ 471 17
+ 1152 843
= 1153 1135
imp 1154 83
all 1155
imp 1156 83
imp 1157 83
all 1158
imp 1159 83
+ 471 843
= 1161 1143
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
all 1166
imp 1167 83
imp 1160 1168
all 1169
all 1151
all 1171
spec 906 353 942
spec 1172 5 1173
spec 1170 1 1174
spec 1151 1 1175
+ 0 843
= 1177 1126
imp 1178 83
all 1179
imp 1180 83
imp 1181 83
all 1182
imp 1183 83
+ 0 365
= 1124 1185
imp 1186 83
all 1187
imp 1188 83
imp 1189 83
all 1190
imp 1191 83
+ 126 111
+ 1193 843
= 1194 1185
imp 1195 83
all 1196
imp 1197 83
imp 1198 83
all 1199
imp 1200 83
= 1177 870
imp 1202 83
all 1203
imp 1204 83
imp 1205 83
all 1206
imp 1207 83
= 1194 870
imp 1209 83
all 1210
imp 1211 83
imp 1212 83
all 1213
imp 1214 83
imp 1208 1215
imp 1201 1216
+ 471 126
+ 1218 843
= 1219 1143
imp 1220 83
all 1221
imp 1222 83
imp 1223 83
all 1224
imp 1225 83
= 1219 870
imp 1227 83
all 1228
imp 1229 83
imp 1230 83
all 1231
imp 1232 83
imp 877 1233
imp 1226 1234
all 1235
imp 877 1110
imp 1150 1237
all 1238
all 1239
spec 663 353 942
spec 1240 8 1241
spec 1236 0 1242
spec 1217 383 1243
= 365 18
imp 1245 83
all 1246
imp 1247 83
+ 17 843
= 1249 1185
imp 1250 83
all 1251
imp 1252 83
imp 1253 83
all 1254
imp 1255 83
imp 391 1256
spec 594 353 942
spec 1257 8 1258
imp 916 1248
imp 1248 916
imp 1261 83
imp 1260 1262
spec 396 8 942
mp 1260 942 942
intro 1265
intro 1266
mp 1263 1264 1267
intro 1268
dne 1269
mp 916 1270 942
mp 1248 1259 1271
mp 1192 1244 1272
+ 1125 843
= 1274 1185
imp 1275 83
all 1276
imp 1277 83
imp 1278 83
all 1279
imp 1280 83
+ 111 111
+ 1282 843
= 1283 870
imp 1284 83
all 1285
imp 1286 83
imp 1287 83
all 1288
imp 1289 83
+ 1282 365
= 1249 1291
imp 1292 83
all 1293
imp 1294 83
imp 1295 83
all 1296
imp 1297 83
imp 1290 1298
= 1249 1143
imp 1300 83
all 1301
imp 1302 83
imp 1303 83
all 1304
imp 1305 83
imp 877 1306
all 1307
spec 464 353 942
spec 1308 383 1309
spec 1299 0 1310
+ 5 5
= 365 1312
imp 1313 83
all 1314
imp 1315 83
spec 1257 383 1258
= 1312 383
imp 1318 83
all 1319
imp 1320 83
imp 1321 1316
imp 1316 1321
imp 1323 83
imp 1322 1324
spec 396 383 942
mp 1322 942 942
intro 1327
intro 1328
mp 1325 1326 1329
intro 1330
dne 1331
= 383 383
spec 1319 1 942
refl 383
law 1335
mp 1333 1334 1336
intro 1337
mp 1321 1332 1338
mp 1316 1317 1339
mp 1281 1311 1340
mp 1184 1273 1341
mp 1133 1176 1342
mp 877 1123 1343
intro 1344
mp 917 942 1345
mp 1261 942 942
intro 1347
intro 1348
mp 1263 1264 1349
intro 1350
dne 1351
imp 1256 391
spec 440 353 942
spec 1353 8 1354
= 1194 1291
imp 1356 83
all 1357
imp 1358 83
imp 1359 83
all 1360
imp 1361 83
imp 1290 1215
imp 1362 1363
spec 1236 383 1242
spec 1364 0 1365
imp 1150 1142
imp 1168 1160
all 1368
all 1367
all 1370
spec 911 353 942
spec 1371 5 1372
spec 1369 1 1373
spec 1367 1 1374
mp 888 942 942
intro 1376
intro 1377
mp 890 1117 1378
intro 1379
dne 1380
mp 886 1381 942
mp 877 1375 1382
mp 1133 1366 1383
mp 1281 1384 1340
mp 1192 1355 1385
mp 1248 1352 1386
intro 1387
mp 918 1346 1388
intro 1389
gen 1390
gen 1391
mp 923 1102 1392
intro 1393
+ 471 111
+ 1395 729
+ 1193 731
= 1396 1397
imp 1398 83
all 1399
imp 1400 83
imp 1401 83
all 1402
imp 1403 83
+ 728 126
v n7
* 1406 5
+ 1405 1407
* 1406 1
+ 1218 1409
= 1408 1410
imp 1411 83
all 1412
imp 1413 83
imp 1414 83
all 1415
imp 1416 83
* 728 17
+ 1395 1418
= 1419 1397
imp 1420 83
all 1421
imp 1422 83
spec 1415 5 942
spec 1421 1 942
= 1419 1
+ 574 17
+ 471 1418
+ 1428 111
= 1429 1
+ 575 17
+ 126 729
+ 1432 111
= 1433 1
* 1 471
+ 1435 564
+ 1193 729
= 1 1437
= 1437 1
+ 564 1435
+ 111 126
* 5 728
+ 1441 1442
= 1443 1
+ 1435 111
+ 17 1445
+ 1442 1
+ 111 1447
+ 1442 112
= 1448 1449
+ 126 8
+ 5 127
= 1451 1452
all 1453
spec 34 17 942
spec 1454 1435 1455
spec 1450 111 1456
+ 111 1435
+ 17 1458
+ 126 1442
+ 111 1460
= 1461 112
+ 1 126
= 127 1463
spec 15 111 942
spec 1464 1435 1465
refl 1459
law 1467
subst 1462 1458 1445 1466 1468
+ 1441 1
+ 111 127
= 1470 1471
+ 126 5
+ 1473 1
= 1474 1451
all 1475
spec 23 17 942
spec 1476 111 1477
spec 1472 1435 1478
subst 1444 1459 1446 1469 1479
subst 1444 1446 1436 1457 1480
+ 1441 729
= 1482 1470
* 1 728
= 731 1484
spec 66 471 942
spec 1485 1 1486
refl 566
law 1488
subst 1483 565 1435 1487 1489
+ 1 729
= 1437 1491
spec 1464 17 1465
refl 895
law 1494
subst 1492 596 564 1493 1495
subst 1439 566 1440 1490 1496
subst 1439 1440 1436 1481 1497
subst 1438 895 1436 1498 1495
+ 1445 17
+ 1442 126
+ 1501 111
= 1502 1
+ 1435 596
+ 1442 1193
= 1505 1447
refl 1504
law 1507
subst 1506 596 564 1493 1508
+ 1501 1
+ 1442 127
= 1510 1511
* 17 1406
+ 1513 5
+ 1514 1
+ 1513 8
= 1515 1516
all 1517
spec 23 1435 942
spec 1518 111 1519
spec 1512 17 1520
subst 1503 1504 1436 1509 1521
+ 1 111
= 1433 1523
= 1432 1
= 1432 127
refl 575
law 1527
subst 1526 565 1435 1487 1528
subst 1525 1458 1445 1466 1529
refl 1431
law 1531
subst 1524 575 1445 1530 1532
subst 1434 1500 1436 1522 1533
subst 1434 1436 895 1499 1534
= 1429 1523
refl 1427
law 1537
subst 1536 574 575 942 1538
subst 1430 1431 895 1535 1539
* 5 471
+ 1541 561
= 1 1429
+ 1541 126
+ 1544 17
* 17 728
+ 1546 471
+ 1547 111
= 1548 1
+ 1541 132
+ 1546 1395
+ 1546 1
= 1551 1552
+ 471 1
+ 1 471
= 1554 1555
spec 15 126 942
spec 1556 17 1557
refl 1550
law 1559
subst 1553 132 561 1558 1560
+ 1547 1
+ 1546 1554
= 1562 1563
* 111 1406
+ 1565 5
+ 1566 1
+ 1565 8
= 1567 1568
all 1569
spec 23 1541 942
spec 1570 126 1571
spec 1564 17 1572
subst 1549 1550 1542 1561 1573
= 1428 1
+ 126 1541
spec 1556 1541 1557
= 1428 1554
spec 1485 5 1486
refl 574
law 1580
subst 1578 562 1541 1579 1581
subst 1575 1576 1544 1577 1582
subst 1536 574 1544 1583 1538
subst 1430 1545 1542 1574 1584
subst 1543 1427 1542 1585 1538
+ 561 1541
+ 111 471
+ 1588 1546
= 1589 1
+ 17 1544
+ 111 1552
+ 1546 112
= 1592 1593
spec 1454 1541 1455
spec 1594 126 1595
+ 17 1576
+ 471 1546
+ 111 1598
= 1599 112
refl 1597
law 1601
subst 1600 1576 1544 1577 1602
+ 1588 1
+ 111 1554
= 1604 1605
spec 1476 126 1477
spec 1606 1541 1607
subst 1590 1597 1591 1603 1608
subst 1590 1591 1542 1596 1609
+ 1588 1418
= 1611 1604
refl 563
law 1613
subst 1612 562 1541 1579 1614
+ 1 1418
= 1419 1616
refl 894
law 1618
subst 1617 132 561 1558 1619
subst 1426 563 1587 1615 1620
subst 1426 1587 1542 1610 1621
subst 1426 1542 1427 1586 1622
subst 1426 1427 895 1540 1623
mp 896 1425 1624
intro 1625
mp 1423 1424 1626
intro 1627
mp 1417 942 1628
intro 1629
gen 1630
mp 578 942 1631
intro 1632
dne 1633
mp 1404 942 1634
intro 1635
gen 1636
mp 581 942 1637
intro 1638
dne 1639
intro 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 912 1394 1645
intro 1646
+ 728 1407
+ 471 1409
= 1648 1649
imp 1650 83
all 1651
imp 1652 83
imp 1653 83
all 1654
imp 1655 83
= 1428 732
imp 1657 83
all 1658
imp 1659 83
spec 1654 5 942
spec 1658 1 942
+ 17 574
+ 17 575
= 1663 1664
+ 1 1428
+ 1 1432
= 1666 1667
= 1428 1432
imp 1668 1669
* 1406 111
+ 728 1671
+ 1 1672
= 1673 13
= 1672 5
imp 1674 1675
all 1676
spec 46 574 942
spec 1677 575 1678
spec 1670 17 1679
+ 111 1428
= 1681 1
+ 111 1432
= 1 1683
= 1683 1
= 1683 112
refl 1664
law 1687
subst 1686 575 1445 1530 1688
subst 1685 1446 1436 1457 1689
subst 1684 1664 1436 1690 1688
subst 1439 1436 1664 1691 1498
subst 1426 895 1664 1692 942
= 1 1419
subst 1694 894 1542 1622 1619
= 1681 112
refl 1663
law 1697
subst 1696 574 1544 1583 1698
subst 1682 1591 1542 1596 1699
subst 1682 1542 894 1695 1700
subst 1682 894 1664 1693 1701
mp 1665 1680 1702
mp 576 1662 1703
intro 1704
mp 1660 1661 1705
intro 1706
mp 1656 942 1707
intro 1708
gen 1709
mp 898 942 1710
intro 1711
dne 1712
mp 739 942 1713
intro 1714
gen 1715
mp 901 942 1716
intro 1717
dne 1718
intro 1719
gen 1720
gen 1721
gen 1722
gen 1723
mp 907 1647 1724
intro 1725
spec 396 1 942
mp 393 942 942
intro 1728
intro 1729
mp 395 1727 1730
intro 1731
dne 1732
spec 1353 1 1354
= 869 1185
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
+ 126 365
= 869 1742
imp 1743 83
all 1744
imp 1745 83
imp 1746 83
all 1747
imp 1748 83
imp 1110 877
imp 1749 1750
spec 1240 1 1241
spec 1239 5 1752
spec 1751 0 1753
= 1249 1742
imp 1755 83
all 1756
imp 1757 83
imp 1758 83
all 1759
imp 1760 83
imp 1110 1761
spec 1308 5 1309
spec 1762 1 1763
mp 877 1764 942
mp 1306 1754 1765
= 365 17
imp 1767 83
all 1768
imp 1769 83
spec 1257 5 1258
imp 881 1770
imp 1770 881
imp 1773 83
imp 1772 1774
spec 396 5 942
mp 1772 942 942
intro 1777
intro 1778
mp 1775 1776 1779
intro 1780
dne 1781
mp 881 1782 942
mp 1770 1771 1783
mp 1741 1766 1784
mp 1256 1734 1785
mp 391 1733 1786
intro 1787
mp 882 942 1788
mp 1773 942 942
intro 1790
intro 1791
mp 1775 1776 1792
intro 1793
dne 1794
spec 1353 5 1354
= 1161 870
imp 1797 83
all 1798
imp 1799 83
imp 1800 83
all 1801
imp 1802 83
imp 877 1803
imp 1168 1804
all 1805
spec 1240 5 1241
spec 1806 1 1807
spec 1238 0 1808
spec 1308 1 1309
spec 1307 5 1810
mp 1306 1811 1765
mp 877 1809 1812
spec 1257 1 1258
mp 392 942 942
intro 1815
intro 1816
mp 395 1727 1817
intro 1818
dne 1819
mp 387 1820 942
mp 391 1814 1821
mp 1256 1813 1822
mp 1741 1796 1823
mp 1770 1795 1824
intro 1825
mp 883 1789 1826
intro 1827
intro 1828
mp 887 942 1829
+ 51 843
= 1831 870
imp 1832 83
all 1833
imp 1834 83
imp 1835 83
all 1836
imp 1837 83
+ 51 365
= 869 1839
imp 1840 83
all 1841
imp 1842 83
imp 1843 83
all 1844
imp 1845 83
= 1103 1839
imp 1847 83
all 1848
imp 1849 83
imp 1850 83
all 1851
imp 1852 83
imp 1838 1110
imp 1853 1854
spec 1806 51 1807
spec 1855 1 1856
imp 354 327
= 366 111
imp 1859 83
all 1860
imp 1861 83
imp 1862 83
imp 364 1863
imp 1864 83
imp 360 1865
imp 1866 83
imp 1858 1867
imp 1868 83
imp 1869 83
all 1870
imp 818 83
all 1872
imp 1873 83
spec 348 5 942
spec 1874 353 1875
imp 354 307
= 366 126
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
imp 364 1882
imp 1883 83
imp 360 1884
imp 1885 83
imp 1877 1886
imp 1887 83
imp 1888 378
imp 970 83
all 1889
imp 1890 1891
imp 1891 1890
imp 1893 83
imp 1892 1894
spec 841 17 942
mp 1892 942 942
intro 1897
intro 1898
mp 1895 1896 1899
intro 1900
dne 1901
mp 1890 1902 942
spec 1889 1 1903
mp 1869 1904 942
spec 1307 17 1810
+ 471 365
= 1249 1907
imp 1908 83
all 1909
imp 1910 83
imp 1911 83
all 1912
imp 1913 83
imp 1888 1914
= 1 126
imp 265 1916
= 333 471
imp 1918 83
all 1919
imp 1920 83
imp 1921 83
imp 332 1922
imp 1923 83
imp 297 1924
imp 1925 83
imp 1917 1926
imp 1927 83
+ 728 309
= 426 1929
imp 1930 83
all 1931
imp 1932 83
imp 1933 83
all 1934
imp 1935 83
imp 1928 1936
all 1937
spec 548 17 942
spec 1938 353 1939
spec 1915 1 1940
mp 1869 1941 942
mp 1761 1906 1942
subst 1803 1 51 1905 1943
mp 1853 942 1944
intro 1945
gen 1946
mp 1871 1876 1947
intro 1948
dne 1949
mp 1846 1857 1950
= 1249 1839
imp 1952 83
all 1953
imp 1954 83
imp 1955 83
all 1956
imp 1957 83
spec 1307 51 1810
imp 377 83
all 1960
spec 348 1 942
spec 347 353 1962
imp 1869 378
all 1964
imp 950 1965
imp 1965 950
imp 1967 83
imp 1966 1968
spec 841 5 942
mp 1966 942 942
intro 1971
intro 1972
mp 1969 1970 1973
intro 1974
dne 1975
imp 970 881
imp 881 970
imp 1978 83
imp 1977 1979
mp 1978 942 942
intro 1981
intro 1982
mp 1980 942 1983
intro 1984
dne 1985
mp 881 1986 942
mp 970 942 1987
intro 1988
mp 950 1976 1989
spec 1964 1 1990
mp 377 1991 942
imp 1869 1761
+ 471 309
= 426 1994
imp 1995 83
all 1996
imp 1997 83
imp 1998 83
all 1999
imp 2000 83
imp 818 2001
all 2002
spec 548 5 942
spec 2003 353 2004
spec 1993 1 2005
mp 377 2006 942
mp 1306 1811 2007
subst 1110 1 51 1992 2008
mp 1846 942 2009
intro 2010
gen 2011
mp 1961 1963 2012
intro 2013
dne 2014
mp 1958 1959 2015
mp 1838 1951 2016
mp 877 942 2017
intro 2018
= 1103 1185
imp 2020 83
all 2021
imp 2022 83
imp 2023 83
all 2024
imp 2025 83
imp 1208 1110
imp 2026 2027
spec 1806 0 1807
spec 2028 1 2029
mp 1741 2030 1784
spec 1307 0 1810
mp 885 942 1017
intro 2033
dne 2034
mp 881 2035 942
mp 387 1820 2036
mp 391 1814 2037
mp 1256 2032 2038
mp 1208 2031 2039
mp 877 942 2040
intro 2041
mp 950 2019 2042
intro 2043
dne 2044
intro 2045
mp 888 1830 2046
intro 2047
gen 2048
gen 2049
mp 893 1726 2050
intro 2051
imp 354 190
+ 843 1
= 2054 17
imp 2055 83
imp 364 2056
imp 2057 83
imp 2058 83
all 2059
imp 2060 83
imp 360 2061
imp 2062 83
imp 2053 2063
imp 2064 83
imp 2065 83
all 2066
spec 305 1 942
spec 304 353 2068
= 111 858
imp 2070 83
all 2071
imp 2072 83
= 17 844
spec 2071 5 942
* 353 17
+ 2076 51
= 1 2077
= 2077 1
imp 354 265
+ 2076 1
= 2081 111
imp 2082 83
imp 364 2083
imp 2084 83
imp 2085 83
all 2086
imp 2087 83
imp 360 2088
imp 2089 83
imp 2080 2090
imp 2091 83
imp 354 264
* 353 111
+ 2094 1
= 2095 126
imp 2096 83
imp 364 2097
imp 2098 83
imp 2099 83
all 2100
imp 2101 83
imp 360 2102
imp 2103 83
imp 2093 2104
imp 2105 83
imp 1888 2082
imp 2106 2107
= 2081 471
imp 2109 83
imp 364 2110
imp 2111 83
imp 2112 83
all 2113
imp 2114 83
imp 360 2115
imp 2116 83
imp 2080 2117
imp 2118 83
imp 354 1916
= 366 471
imp 2121 83
all 2122
imp 2123 83
imp 2124 83
imp 364 2125
imp 2126 83
imp 360 2127
imp 2128 83
imp 2120 2129
imp 2130 83
= 2054 126
imp 2131 2132
imp 2119 2133
all 2134
= 276 728
imp 2136 83
imp 274 2137
imp 2138 83
imp 2139 83
all 2140
imp 2141 83
imp 270 2142
imp 2143 83
imp 266 2144
imp 2145 83
= 1 471
imp 264 2147
= 310 728
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
imp 249 2153
imp 2154 83
imp 270 2155
imp 2156 83
imp 2148 2157
imp 2158 83
= 250 471
imp 2159 2160
imp 2146 2161
all 2162
all 2163
spec 536 17 942
spec 2164 353 2165
spec 2135 5 2166
spec 2108 1 2167
mp 2092 2168 942
mp 1869 2169 942
= 2077 2081
refl 1
law 2172
subst 355 1 51 1905 2173
refl 844
law 2175
subst 2171 51 1 2174 2176
subst 2079 2054 17 2170 2177
subst 2078 844 17 2178 2176
mp 2074 2075 2179
intro 2180
mp 2073 942 2181
intro 2182
gen 2183
mp 1871 1876 2184
intro 2185
dne 2186
mp 934 942 2187
intro 2188
gen 2189
mp 2067 2069 2190
intro 2191
dne 2192
intro 2193
mp 863 942 2194
refl 5
law 2196
subst 327 5 858 942 2197
spec 856 1 942
subst 834 858 5 2198 2199
mp 950 942 2200
intro 2201
gen 2202
mp 861 942 2203
intro 2204
dne 2205
intro 2206
mp 864 2195 2207
intro 2208
gen 2209
mp 868 2052 2210
intro 2211
spec 850 1 942
imp 855 849
imp 849 855
imp 2215 83
imp 2214 2216
spec 396 858 942
mp 2214 942 942
intro 2219
intro 2220
mp 2217 2218 2221
intro 2222
dne 2223
mp 855 2224 942
mp 849 2213 2225
intro 2226
gen 2227
mp 857 2212 2228
intro 2229
= 365 2077
imp 2231 83
spec 847 5 942
spec 2232 1 2233
mp 845 2234 942
mp 83 942 2235
intro 2236
gen 2237
mp 847 942 2238
intro 2239
dne 2240
intro 2241
gen 2242
mp 851 2230 2243
intro 2244
imp 203 83
s 2077
+ 2247 1
= 2248 2077
imp 2249 83
all 2250
imp 2251 83
spec 180 844 942
+ 2077 1
= 2254 2077
imp 2255 83
all 2256
imp 2257 83
+ 2094 51
s 2259
+ 2260 1
= 2261 2259
imp 2262 83
all 2263
imp 2264 83
+ 2259 1
= 2266 5
imp 2267 83
all 2268
imp 2269 83
= 2261 5
imp 2271 83
all 2272
imp 2273 83
imp 2270 2274
imp 2265 2275
* 353 126
+ 2277 51
s 2278
+ 2279 1
= 2280 17
imp 2281 83
all 2282
imp 2283 83
= 2280 5
imp 2285 83
all 2286
imp 2287 83
imp 107 2288
imp 2284 2289
all 2290
s 844
spec 124 2292 942
spec 2291 844 2293
spec 2276 844 2294
* 353 167
+ 2296 1
= 2297 2077
imp 2298 83
all 2299
imp 2300 83
= 2248 2296
imp 2302 83
all 2303
imp 2304 83
* 353 227
= 2261 2306
imp 2307 83
all 2308
imp 2309 83
+ 2306 1
= 2311 5
imp 2312 83
all 2313
imp 2314 83
imp 2315 2274
imp 2310 2316
* 353 6
spec 2291 2318 2293
spec 2317 844 2319
= 2292 2318
= 2247 1
imp 2322 2274
spec 109 2292 942
spec 2323 2318 2324
+ 51 1312
+ 51 2326
= 1 2296
= 2296 1
+ 51 51
+ 51 5
* 2330 2331
+ 51 17
* 2330 2333
= 2334 1
+ 2331 2331
+ 2333 2333
= 2337 1
+ 5 2331
+ 51 2339
+ 17 2333
+ 51 2341
= 2342 215
+ 17 215
+ 51 25
= 2344 2345
+ 111 8
+ 5 112
= 2347 2348
all 2349
spec 34 5 942
spec 2350 51 2351
spec 2346 5 2352
refl 2340
law 2354
subst 2343 2339 2326 2353 2355
+ 2333 1
= 2357 2345
+ 2331 1
+ 51 8
= 2359 2360
all 2361
spec 23 51 942
spec 2362 5 2363
spec 2358 2331 2364
subst 2338 2340 2327 2356 2365
* 51 2331
+ 2367 2367
* 51 2333
+ 2369 2369
= 2370 1
+ 2331 2367
+ 2333 2369
= 2373 2357
= 2369 1
* 51 51
* 51 5
+ 2376 2377
* 51 17
+ 2376 2379
= 2380 1
+ 51 2377
+ 51 2379
= 2383 215
spec 56 5 942
refl 2382
law 2386
subst 2384 2377 5 2385 2387
+ 1 2379
= 2380 2389
spec 56 51 942
refl 2378
law 2392
subst 2390 2376 51 2391 2393
subst 2381 2382 2331 2388 2394
* 51 215
+ 2376 55
= 2396 2397
* 51 8
+ 2377 55
= 2399 2400
all 2401
spec 74 51 942
spec 2402 51 2403
spec 2398 5 2404
subst 2375 2378 2331 2395 2405
refl 2372
law 2407
subst 2374 2367 2331 2406 2408
+ 1 2369
= 2370 2410
refl 2368
law 2412
subst 2411 2367 2331 2406 2413
subst 2371 2372 2336 2409 2414
* 2330 1
+ 55 55
= 2416 2417
* 2331 1
+ 55 59
= 2419 2420
all 2421
spec 80 51 942
spec 2422 51 2423
spec 2418 2331 2424
subst 2335 2368 2336 2415 2425
subst 2335 2336 2327 2366 2426
* 2330 6
* 2330 167
= 2429 2416
= 167 1
+ 5 51
= 25 42
spec 15 5 942
spec 2433 51 2434
+ 17 51
= 1 2436
= 2436 1
+ 5 0
s 2439
+ 17 0
s 2441
= 2442 192
add0 5
law 2444
refl 2440
law 2446
subst 2443 2439 5 2445 2447
addS 5 0
law 2449
subst 2438 2440 6 2448 2450
refl 2432
law 2452
subst 2437 2432 6 2451 2453
subst 2431 2432 2331 2435 2454
refl 2428
law 2456
subst 2430 6 2331 2455 2457
* 1 167
= 2296 2459
= 1 2330
= 2330 1
+ 51 0
s 2463
= 2464 192
add0 51
law 2466
refl 2464
law 2468
subst 2465 2463 51 2467 2469
addS 51 0
law 2471
subst 2462 2464 353 2470 2472
refl 2330
law 2474
subst 2461 2330 353 2473 2475
refl 2318
law 2477
subst 2460 353 2330 2476 2478
subst 2329 2428 2332 2458 2479
subst 2329 2332 2327 2427 2480
subst 2328 2318 2327 2481 2478
+ 2326 51
+ 51 1125
+ 2484 51
= 2485 1
+ 1312 51
+ 51 2487
+ 1125 51
+ 51 2489
= 2490 215
= 2489 1
+ 5 2432
+ 17 2436
= 2494 25
refl 2493
law 2496
subst 2495 2432 2331 2435 2497
+ 1125 1
+ 17 25
= 2499 2500
= 158 2347
all 2502
spec 23 5 942
spec 2503 5 2504
spec 2501 51 2505
subst 2492 2493 2339 2498 2506
subst 2492 2339 2326 2353 2507
refl 2488
law 2509
subst 2491 2487 2326 2508 2510
+ 2484 1
+ 51 2499
= 2512 2513
spec 2362 1312 2363
spec 2514 51 2515
subst 2486 2488 2327 2511 2516
s 2326
= 1 2485
+ 2326 0
s 2520
+ 2484 0
s 2522
= 2523 192
add0 2326
law 2525
refl 2521
law 2527
subst 2524 2520 2326 2526 2528
addS 2326 0
law 2530
subst 2486 2521 2518 2529 2531
refl 2483
law 2533
subst 2519 2483 2518 2532 2534
= 2247 192
+ 1 51
= 2077 2537
= 2076 1
* 2330 5
* 2330 17
= 2541 1
+ 2377 2377
+ 2379 2379
= 2544 1
+ 5 2377
+ 17 2379
= 2547 25
refl 2546
law 2549
subst 2548 2377 5 2385 2550
= 2544 2389
refl 2543
law 2553
subst 2552 2377 5 2385 2554
subst 2545 2546 1312 2551 2555
spec 2418 5 2424
subst 2542 2543 1312 2556 2557
* 1 17
= 2076 2559
refl 843
law 2561
subst 2560 353 2330 2476 2562
subst 2539 2540 1312 2558 2563
subst 2538 843 1312 2564 2176
subst 2079 2487 2326 2508 2565
refl 2292
law 2567
subst 2536 844 2326 2566 2568
subst 2322 2518 2483 2535 2569
subst 2322 2483 2327 2517 2570
subst 2322 2327 2318 2482 2571
mp 2321 2325 2572
mp 2305 2320 2573
= 2054 2077
imp 2575 83
all 2576
imp 2577 83
= 2297 843
imp 2579 83
all 2580
imp 2581 83
= 2311 2076
imp 2583 83
all 2584
imp 2585 83
= 2081 5
imp 2587 83
all 2588
imp 2589 83
imp 2590 2315
imp 2586 2591
* 353 469
+ 2593 1
= 2594 17
imp 2595 83
all 2596
imp 2597 83
= 2594 5
imp 2599 83
all 2600
imp 2601 83
imp 107 2602
imp 2598 2603
all 2604
spec 124 2318 942
spec 2605 365 2606
spec 2592 844 2607
+ 353 1
= 2609 353
imp 2610 83
all 2611
imp 2612 83
= 492 5
imp 2614 83
all 2615
imp 2616 83
= 2311 843
imp 2618 83
all 2619
imp 2620 83
imp 2617 2621
imp 2613 2622
= 2081 843
imp 2624 83
all 2625
imp 2626 83
imp 107 2627
imp 2613 2628
all 2629
= 2609 111
imp 2631 83
all 2632
imp 2633 83
= 2081 147
imp 2635 83
all 2636
imp 2637 83
imp 107 2638
imp 2634 2639
all 2640
all 2641
spec 156 353 942
spec 2642 353 2643
spec 2630 6 2644
spec 2623 1 2645
spec 91 353 942
mp 2613 2646 2647
spec 467 1 942
spec 466 5 2649
mp 2246 2650 942
mp 185 2648 2651
mp 2582 2608 2652
= 843 1
imp 2654 2590
spec 109 365 942
spec 2655 844 2656
mp 845 2657 942
mp 2578 2653 2658
mp 2301 2574 2659
mp 2252 2295 2660
spec 91 844 942
mp 2258 2661 2662
mp 2252 2253 2663
mp 83 942 2664
intro 2665
s 2076
+ 2667 1
= 2668 2076
imp 2669 83
all 2670
imp 2671 83
spec 180 843 942
= 2081 2076
imp 2674 83
all 2675
imp 2676 83
s 2094
+ 2678 1
= 2679 2094
imp 2680 83
all 2681
imp 2682 83
= 2095 5
imp 2684 83
all 2685
imp 2686 83
= 2679 5
imp 2688 83
all 2689
imp 2690 83
imp 2687 2691
imp 2683 2692
s 2277
+ 2694 1
= 2695 17
imp 2696 83
all 2697
imp 2698 83
= 2695 5
imp 2700 83
all 2701
imp 2702 83
imp 107 2703
imp 2699 2704
all 2705
s 843
spec 124 2707 942
spec 2706 843 2708
spec 2693 843 2709
= 2054 2076
imp 2711 83
all 2712
imp 2713 83
= 2668 843
imp 2715 83
all 2716
imp 2717 83
= 2679 2076
imp 2719 83
all 2720
imp 2721 83
imp 2590 2691
imp 2722 2723
spec 2706 365 2708
spec 2724 843 2725
= 2707 365
= 2667 1
imp 2728 2691
spec 109 2707 942
spec 2729 365 2730
= 1 843
refl 365
law 2733
subst 2732 365 844 942 2734
subst 2078 844 2326 2566 2176
s 1312
= 1 2489
+ 1312 0
s 2739
+ 1125 0
s 2741
= 2742 192
add0 1312
law 2744
refl 2740
law 2746
subst 2743 2739 1312 2745 2747
addS 1312 0
law 2749
subst 2492 2740 2737 2748 2750
refl 2487
law 2752
subst 2738 2487 2737 2751 2753
= 2667 192
refl 2707
law 2756
subst 2755 843 1312 2564 2757
subst 2728 2737 2487 2754 2758
subst 2728 2487 2326 2508 2759
subst 2728 2326 844 2736 2760
subst 2728 844 365 2735 2761
mp 2727 2731 2762
mp 2718 2726 2763
spec 2630 1 2644
spec 2629 5 2765
mp 2613 2766 2647
mp 203 2767 942
mp 2714 2764 2768
mp 2672 2710 2769
spec 91 843 942
mp 2677 2770 2771
mp 2672 2673 2772
mp 83 942 2773
intro 2774
mp 2246 2666 2775
intro 2776
dne 2777
intro 2778
gen 2779
gen 2780
mp 848 2245 2781
intro 2782
imp 1869 379
spec 381 5 942
spec 2784 1 2785
mp 377 2786 942
imp 190 1770
imp 1770 190
imp 2789 83
imp 2788 2790
= 365 111
imp 2792 83
all 2793
imp 2794 83
imp 190 2795
imp 2795 190
imp 2797 83
imp 2796 2798
imp 2799 83
imp 1869 2800
= 70 126
imp 2802 83
all 2803
imp 2804 83
imp 190 2805
imp 2805 190
imp 2807 83
imp 2806 2808
imp 2809 83
imp 818 2810
all 2811
spec 796 5 942
spec 2812 353 2813
spec 2801 1 2814
mp 377 2815 942
mp 2788 942 942
intro 2817
intro 2818
mp 2791 2816 2819
intro 2820
dne 2821
mp 190 2822 942
mp 1770 1795 2823
mp 881 942 2824
intro 2825
mp 191 2787 2826
intro 2827
gen 2828
intro 2829
mp 837 942 2830
= 0 51
= 215 51
imp 2833 83
all 2834
imp 2835 83
= 0 1
imp 2837 83
imp 219 2838
spec 188 0 942
spec 2839 51 2840
spec 225 0 942
mp 2836 2841 2842
spec 1964 1 942
mp 377 2844 942
imp 1869 190
all 2846
imp 881 2847
imp 2847 881
imp 2849 83
imp 2848 2850
spec 832 5 942
mp 2848 942 942
intro 2853
intro 2854
mp 2851 2852 2855
intro 2856
dne 2857
mp 881 2858 942
spec 2846 1 2859
mp 377 2860 942
subst 355 1 0 2861 2173
subst 2837 1 51 2845 2862
mp 2832 2843 2863
mp 83 942 2864
intro 2865
gen 2866
mp 1961 1963 2867
intro 2868
dne 2869
intro 2870
intro 2871
mp 838 2831 2872
intro 2873
gen 2874
mp 842 2783 2875
intro 2876
+ 111 69
+ 0 70
= 2878 2879
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
all 2884
imp 2885 83
imp 344 190
all 2887
imp 219 2888
imp 2886 2889
spec 824 1 942
spec 823 0 2891
spec 2890 353 2892
mp 1256 2893 1822
= 2330 353
spec 358 51 942
= 1 353
refl 353
law 2898
subst 2897 353 2330 2476 2899
mp 2895 2896 2900
intro 2901
mp 360 2894 2902
intro 2903
mp 828 942 2904
spec 2846 1 942
mp 377 2906 942
subst 1110 1 0 2907 2008
mp 1741 942 2908
intro 2909
gen 2910
mp 1961 1963 2911
intro 2912
dne 2913
mp 1256 1734 2914
mp 391 1733 2915
intro 2916
mp 829 2905 2917
intro 2918
gen 2919
mp 833 2877 2920
intro 2921
= 492 17
imp 2923 83
all 2924
imp 2925 83
= 168 126
imp 2927 83
all 2928
imp 2929 83
imp 274 103
imp 2930 2931
imp 651 2932
all 2933
spec 641 5 942
spec 2934 1 2935
spec 639 17 2936
+ 471 147
= 2938 538
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
+ 728 444
= 443 2946
imp 2947 83
all 2948
imp 2949 83
imp 2950 83
all 2951
imp 2952 83
+ 728 442
= 2954 445
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
imp 2961 452
imp 2953 2962
+ 111 731
= 1432 2964
imp 2965 83
all 2966
imp 2967 83
imp 2968 83
all 2969
imp 2970 83
+ 111 729
+ 17 731
= 2972 2973
imp 2974 83
all 2975
imp 2976 83
imp 2977 83
all 2978
imp 2979 83
= 1432 2973
imp 2981 83
all 2982
imp 2983 83
imp 2984 83
all 2985
imp 2986 83
imp 2980 2987
imp 2971 2988
all 2989
all 2990
spec 663 5 942
spec 2991 1 2992
spec 661 111 2993
spec 2963 17 2994
imp 264 1916
= 310 471
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
imp 249 3001
imp 3002 83
imp 270 3003
imp 3004 83
imp 2996 3005
imp 3006 83
= 453 2946
imp 3008 83
all 3009
imp 3010 83
imp 3011 83
all 3012
imp 3013 83
imp 3007 3014
imp 265 2147
= 333 728
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
imp 332 3021
imp 3022 83
imp 297 3023
imp 3024 83
imp 3016 3025
imp 3026 83
+ 1406 309
= 426 3028
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
all 3033
imp 3034 83
imp 3027 3035
all 3036
spec 548 111 942
spec 3037 5 3038
spec 3015 1 3039
mp 818 3040 942
mp 2001 2995 3041
mp 2945 3042 942
mp 545 2937 3043
mp 815 942 942
intro 3045
intro 3046
mp 817 942 3047
intro 3048
dne 3049
= 215 227
imp 3051 83
all 3052
imp 3053 83
= 215 469
imp 3055 83
all 3056
imp 3057 83
= 470 5
imp 3059 83
all 3060
imp 3061 83
imp 3062 219
imp 3058 3063
imp 107 219
imp 297 3065
all 3066
spec 124 51 942
spec 3067 167 3068
spec 3064 5 3069
= 2 111
imp 3071 83
all 3072
imp 3073 83
imp 96 225
spec 174 0 942
spec 3075 17 3076
spec 96 17 942
mp 3074 3077 3078
mp 3054 3070 3079
mp 2926 3080 942
mp 297 3050 3081
mp 332 942 942
intro 3083
intro 3084
mp 813 3082 3085
intro 3086
dne 3087
mp 332 3044 3088
mp 2926 3089 942
intro 3090
gen 3091
intro 3092
intro 3093
gen 3094
gen 3095
gen 3096
mp 825 2922 3097
intro 3098
+ 126 147
= 3100 427
imp 3101 83
all 3102
imp 3103 83
imp 3104 83
all 3105
imp 3106 83
+ 0 444
= 453 3108
imp 3109 83
all 3110
imp 3111 83
imp 3112 83
all 3113
imp 3114 83
imp 3115 415
spec 440 5 942
spec 3116 17 3117
+ 471 442
= 3119 445
imp 3120 83
all 3121
imp 3122 83
imp 3123 83
all 3124
imp 3125 83
+ 17 562
= 3127 575
imp 3128 83
all 3129
imp 3130 83
imp 3131 83
all 3132
imp 3133 83
imp 651 3134
all 3135
spec 464 5 942
spec 3136 1 3137
spec 462 17 3138
+ 471 444
= 453 3140
imp 3141 83
all 3142
imp 3143 83
imp 3144 83
all 3145
imp 3146 83
imp 321 3147
spec 1938 5 1939
spec 3148 1 3149
mp 344 3150 942
mp 545 3139 3151
subst 3126 1 0 942 3152
mp 3107 3118 3153
intro 3154
mp 789 942 3155
imp 264 190
= 310 0
imp 3158 83
all 3159
imp 3160 83
imp 3161 83
imp 249 3162
imp 3163 83
imp 270 3164
imp 3165 83
imp 3157 3166
imp 3167 83
imp 3168 83
all 3169
imp 781 83
all 3171
imp 3172 83
spec 348 0 942
spec 3173 5 3174
= 111 0
imp 3176 190
= 215 126
imp 3178 83
all 3179
imp 3180 83
+ 444 5
= 3182 0
imp 3183 83
all 3184
imp 3185 83
imp 3186 83
imp 274 3187
imp 3188 83
imp 3181 3189
imp 3190 83
imp 3177 3191
imp 3192 83
imp 3193 190
spec 783 17 942
spec 3194 1 3195
mp 3168 3196 942
= 3119 3108
imp 3198 83
all 3199
imp 3200 83
imp 3201 83
all 3202
imp 3203 83
imp 3204 103
imp 103 3204
imp 3206 83
imp 3205 3207
= 17 126
imp 3176 3209
= 492 126
imp 3211 83
all 3212
imp 3213 83
+ 444 111
= 3215 471
imp 3216 83
all 3217
imp 3218 83
imp 3219 83
imp 3214 3220
imp 3221 83
imp 3181 3222
imp 3223 83
imp 3210 3224
imp 3225 83
+ 728 562
+ 0 565
= 3227 3228
imp 3229 83
all 3230
imp 3231 83
imp 3232 83
all 3233
imp 3234 83
imp 3235 513
imp 513 3235
imp 3237 83
imp 3236 3238
imp 3239 83
imp 3193 3240
imp 3226 3241
= 5 471
imp 692 3243
= 703 728
imp 3245 83
all 3246
imp 3247 83
imp 3248 83
imp 702 3249
imp 3250 83
imp 698 3251
imp 3252 83
imp 3244 3253
imp 3254 83
imp 692 190
= 716 0
imp 3257 83
all 3258
imp 3259 83
imp 3260 83
imp 506 3261
imp 3262 83
imp 698 3263
imp 3264 83
imp 3256 3265
imp 3266 83
+ 1406 729
+ 0 731
= 3268 3269
imp 3270 83
all 3271
imp 3272 83
imp 3273 83
all 3274
imp 3275 83
imp 3276 103
imp 103 3276
imp 3278 83
imp 3277 3279
imp 3280 83
imp 3267 3281
imp 3255 3282
all 3283
= 471 0
= 5 728
imp 3285 3286
= 215 728
imp 3288 83
all 3289
imp 3290 83
= 168 728
imp 3292 83
all 3293
imp 3294 83
+ 731 17
= 3296 1406
imp 3297 83
all 3298
imp 3299 83
imp 3300 83
imp 3295 3301
imp 3302 83
imp 3291 3303
imp 3304 83
imp 3287 3305
imp 3306 83
imp 3285 327
= 7 728
imp 3309 83
all 3310
imp 3311 83
+ 731 5
= 3313 111
imp 3314 83
all 3315
imp 3316 83
imp 3317 83
imp 3312 3318
imp 3319 83
imp 3291 3320
imp 3321 83
imp 3308 3322
imp 3323 83
v n8
+ 3325 1407
+ 126 1409
= 3326 3327
imp 3328 83
all 3329
imp 3330 83
imp 3331 83
all 3332
imp 3333 83
imp 3334 103
imp 103 3334
imp 3336 83
imp 3335 3337
imp 3338 83
imp 3324 3339
imp 3307 3340
all 3341
all 3342
= 728 0
imp 3344 693
= 215 1406
imp 3346 83
all 3347
imp 3348 83
= 168 1406
imp 3350 83
all 3351
imp 3352 83
+ 1409 17
= 3354 126
imp 3355 83
all 3356
imp 3357 83
imp 3358 83
imp 3353 3359
imp 3360 83
imp 3349 3361
imp 3362 83
imp 3345 3363
imp 3364 83
imp 3344 327
= 7 1406
imp 3367 83
all 3368
imp 3369 83
+ 1409 5
= 3371 111
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
imp 3370 3376
imp 3377 83
imp 3349 3378
imp 3379 83
imp 3366 3380
imp 3381 83
* 3325 5
+ 471 3383
* 3325 1
+ 126 3385
= 3384 3386
imp 3387 83
all 3388
imp 3389 83
imp 3390 83
all 3391
imp 3392 83
imp 3393 103
imp 103 3393
imp 3395 83
imp 3394 3396
imp 3397 83
imp 3382 3398
imp 3365 3399
all 3400
all 3401
all 3402
spec 750 17 942
spec 3403 111 3404
spec 3343 0 3405
spec 3284 5 3406
spec 3242 1 3407
mp 764 3408 942
mp 3168 3409 942
mp 3205 942 942
intro 3411
intro 3412
mp 3208 3410 3413
intro 3414
dne 3415
= 309 126
imp 3417 83
all 3418
imp 3419 83
= 444 5
imp 3421 83
all 3422
imp 3423 83
= 3127 3228
imp 3425 83
all 3426
imp 3427 83
imp 3428 83
all 3429
imp 3430 83
imp 3424 3431
spec 594 17 942
spec 3432 111 3433
mp 3420 3434 942
mp 3204 3416 3435
subst 513 1 0 3197 3436
mp 265 942 3437
intro 3438
gen 3439
mp 3170 3175 3440
intro 3441
dne 3442
intro 3443
mp 790 3156 3444
intro 3445
intro 3446
gen 3447
gen 3448
gen 3449
mp 797 3099 3450
intro 3451
= 0 0
imp 265 3453
+ 70 0
= 3455 0
imp 3456 83
all 3457
imp 3458 83
imp 3459 83
imp 297 3460
imp 3461 83
imp 297 3462
imp 3463 83
imp 3454 3464
imp 3465 83
= 753 0
imp 3467 83
all 3468
imp 3469 83
imp 3470 83
imp 636 3471
imp 3472 83
imp 270 3473
imp 3474 83
imp 266 3475
imp 3476 83
imp 3168 103
imp 3477 3478
imp 3176 265
+ 444 17
= 3481 0
imp 3482 83
all 3483
imp 3484 83
imp 3485 83
imp 2930 3486
imp 3487 83
imp 3181 3488
imp 3489 83
imp 3480 3490
imp 3491 83
imp 3193 103
imp 3492 3493
all 3494
all 3479
all 3496
spec 769 0 942
spec 3497 5 3498
spec 3495 1 3499
spec 3479 0 3500
mp 781 3501 942
refl 0
law 3503
intro 3504
mp 3454 942 3505
mp 297 942 942
* 5 0
+ 3508 0
= 3509 0
spec 3457 0 942
* 17 0
+ 3512 0
= 3513 1
+ 0 0
add0 0
law 3516
+ 1 0
= 3513 3518
mul0 5
law 3520
refl 3509
law 3522
subst 3519 3508 0 3521 3523
subst 3514 3515 0 3517 3524
mp 3510 3511 3525
intro 3526
mp 3459 3507 3527
intro 3528
intro 3529
mp 3463 3506 3530
intro 3531
mp 3466 3502 3532
intro 3533
gen 3534
gen 3535
mp 784 3452 3536
intro 3537
imp 264 83
imp 3214 755
imp 3540 83
= 3481 471
imp 3542 83
all 3543
imp 3544 83
imp 3545 83
imp 2930 3546
imp 3547 83
= 111 17
imp 496 3543
imp 3550 83
imp 3549 83
imp 103 3552
= 470 471
imp 3554 83
all 3555
imp 3556 83
+ 442 111
= 3558 471
imp 3559 83
imp 3557 3560
imp 3561 83
+ 472 1
= 3563 728
imp 3564 83
all 3565
imp 3566 83
* 471 17
+ 3568 126
= 3569 728
imp 3570 83
imp 3567 3571
imp 3572 83
+ 562 1
= 3574 728
imp 3575 83
imp 3312 3576
imp 3577 83
= 126 1
imp 3579 83
imp 37 3580
imp 3581 83
imp 3578 3582
imp 3573 3583
s 728
+ 3585 1
= 3586 1406
imp 3587 83
all 3588
imp 3589 83
* 728 111
+ 3591 471
= 3592 1406
imp 3593 83
imp 3590 3594
imp 3595 83
+ 729 1
= 3597 1406
imp 3598 83
imp 3370 3599
imp 3600 83
= 471 1
imp 3602 83
imp 512 3603
imp 3604 83
imp 3601 3605
imp 3596 3606
all 3607
= 492 3325
imp 3609 83
all 3610
imp 3611 83
* 1406 126
+ 3613 17
= 3614 3325
imp 3615 83
imp 3612 3616
imp 3617 83
= 7 3325
imp 3619 83
all 3620
imp 3621 83
+ 1407 1
= 3623 3325
imp 3624 83
imp 3622 3625
imp 3626 83
= 126 5
imp 3628 514
imp 3629 83
imp 3627 3630
imp 3618 3631
all 3632
all 3633
v n9
= 492 3635
imp 3636 83
all 3637
imp 3638 83
* 3325 111
+ 3640 17
= 3641 3635
imp 3642 83
imp 3639 3643
imp 3644 83
= 7 3635
imp 3646 83
all 3647
imp 3648 83
+ 3383 1
= 3650 3635
imp 3651 83
imp 3649 3652
imp 3653 83
imp 3654 516
imp 3645 3655
all 3656
all 3657
all 3658
v n10
= 498 3660
imp 3661 83
imp 496 3662
imp 3663 83
= 507 3660
imp 3665 83
imp 506 3666
imp 3667 83
imp 3668 516
imp 3664 3669
all 3670
all 3671
all 3672
all 3673
spec 523 471 942
spec 3674 126 3675
spec 3659 5 3676
spec 3634 111 3677
spec 3608 1 3678
spec 3584 17 3679
mp 3562 3680 942
mp 3551 3681 942
mp 3549 942 942
intro 3683
intro 3684
mp 3553 3682 3685
intro 3686
dne 3687
intro 3688
mp 496 942 942
mp 3542 3690 942
intro 3691
mp 3551 3689 3692
mp 3549 942 3693
intro 3694
gen 3695
mp 3544 942 3696
intro 3697
dne 3698
intro 3699
mp 3545 942 942
intro 3701
intro 3702
mp 3547 942 3703
intro 3704
dne 3705
mp 3545 3700 3706
intro 3707
mp 2930 942 942
intro 3709
intro 3710
mp 3547 942 3711
intro 3712
dne 3713
mp 2930 3708 3714
intro 3715
= 5 126
imp 3176 3717
imp 3181 3548
imp 3719 83
imp 3718 3720
mp 3719 942 942
intro 3722
intro 3723
mp 3721 942 3724
intro 3725
dne 3726
= 0 111
imp 3728 83
= 2 126
imp 3730 83
all 3731
imp 3732 83
imp 2838 219
imp 96 3734
spec 209 0 942
spec 3735 111 3736
spec 96 111 942
mp 3733 3737 3738
subst 190 0 111 942 3504
mp 3176 942 3740
intro 3741
mp 3729 3739 3742
mp 3181 3727 3743
mp 3548 3716 3744
intro 3745
mp 3214 942 942
mp 754 3747 942
intro 3748
mp 3541 3746 3749
mp 37 942 3750
intro 3751
gen 3752
mp 756 942 3753
intro 3754
dne 3755
intro 3756
mp 757 942 942
intro 3758
intro 3759
mp 759 942 3760
intro 3761
dne 3762
mp 757 3757 3763
intro 3764
mp 636 942 942
intro 3766
intro 3767
mp 759 942 3768
intro 3769
dne 3770
mp 636 3765 3771
intro 3772
mp 761 942 942
intro 3774
intro 3775
mp 763 942 3776
intro 3777
dne 3778
= 0 17
imp 3780 83
spec 3735 17 3736
mp 3074 3782 3078
subst 190 0 17 942 3504
mp 264 942 3784
intro 3785
mp 3781 3783 3786
mp 270 3779 3787
mp 760 3773 3788
mp 103 942 3789
intro 3790
mp 308 942 942
intro 3792
intro 3793
mp 320 942 3794
intro 3795
dne 3796
mp 264 3797 942
subst 355 1 111 3798 2173
mp 752 942 942
intro 3800
intro 3801
mp 763 942 3802
intro 3803
dne 3804
mp 264 3805 942
subst 513 111 1 3799 3806
mp 103 942 3807
intro 3808
mp 3539 3791 3809
intro 3810
dne 3811
intro 3812
intro 3813
gen 3814
gen 3815
gen 3816
gen 3817
mp 770 3538 3818
intro 3819
imp 692 83
+ 126 1407
+ 17 1409
= 3822 3823
imp 3824 83
all 3825
imp 3826 83
imp 3827 83
all 3828
imp 3829 83
= 492 728
imp 3831 83
all 3832
imp 3833 83
imp 3312 513
imp 3834 3835
imp 3830 3836
+ 111 3383
+ 17 3385
= 3838 3839
imp 3840 83
all 3841
imp 3842 83
imp 3843 83
all 3844
imp 3845 83
imp 3370 103
imp 3353 3847
imp 3846 3848
all 3849
spec 641 126 942
spec 3850 5 3851
spec 3837 1 3852
= 730 2973
imp 3854 83
all 3855
imp 3856 83
imp 3857 83
all 3858
imp 3859 83
+ 471 731
= 2972 3861
imp 3862 83
all 3863
imp 3864 83
imp 3865 83
all 3866
imp 3867 83
+ 728 1409
= 3822 3869
imp 3870 83
all 3871
imp 3872 83
imp 3873 83
all 3874
imp 3875 83
= 1648 3823
imp 3877 83
all 3878
imp 3879 83
imp 3880 83
all 3881
imp 3882 83
imp 3883 3830
imp 3876 3884
+ 111 3385
= 3384 3886
imp 3887 83
all 3888
imp 3889 83
imp 3890 83
all 3891
imp 3892 83
= 3384 3839
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
all 3898
imp 3899 83
imp 3846 3900
imp 3893 3901
all 3902
* 3635 5
+ 126 3904
* 3635 1
+ 111 3906
= 3905 3907
imp 3908 83
all 3909
imp 3910 83
imp 3911 83
all 3912
imp 3913 83
+ 111 3904
+ 17 3906
= 3915 3916
imp 3917 83
all 3918
imp 3919 83
imp 3920 83
all 3921
imp 3922 83
= 3905 3916
imp 3924 83
all 3925
imp 3926 83
imp 3927 83
all 3928
imp 3929 83
imp 3923 3930
imp 3914 3931
all 3932
all 3933
spec 663 126 942
spec 3934 5 3935
spec 3903 111 3936
spec 3885 1 3937
imp 3285 1916
= 3313 471
imp 3940 83
all 3941
imp 3942 83
imp 3943 83
imp 3312 3944
imp 3945 83
imp 3291 3946
imp 3947 83
imp 3939 3948
imp 3949 83
+ 17 1407
= 3951 3869
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
imp 3950 3958
spec 3037 126 3038
spec 3959 5 3960
mp 714 3961 942
mp 3868 3938 3962
+ 471 1407
= 3964 3823
imp 3965 83
all 3966
imp 3967 83
imp 3968 83
all 3969
imp 3970 83
imp 3971 3883
imp 1656 3972
+ 1406 3383
= 3974 3886
imp 3975 83
all 3976
imp 3977 83
imp 3978 83
all 3979
imp 3980 83
= 3974 3839
imp 3982 83
all 3983
imp 3984 83
imp 3985 83
all 3986
imp 3987 83
imp 3846 3988
imp 3981 3989
all 3990
spec 3934 111 3935
spec 3991 17 3992
spec 3973 1 3993
mp 739 3994 942
+ 17 729
= 3996 732
imp 3997 83
all 3998
imp 3999 83
imp 4000 83
all 4001
imp 4002 83
+ 111 1407
= 4004 3823
imp 4005 83
all 4006
imp 4007 83
imp 4008 83
all 4009
imp 4010 83
+ 111 1409
= 3951 4012
imp 4013 83
all 4014
imp 4015 83
imp 4016 83
all 4017
imp 4018 83
imp 4011 4019
+ 17 3383
= 4021 3886
imp 4022 83
all 4023
imp 4024 83
imp 4025 83
all 4026
imp 4027 83
imp 3846 4028
all 4029
spec 464 126 942
spec 4030 1 4031
spec 4020 17 4032
imp 3285 307
= 3313 126
imp 4035 83
all 4036
imp 4037 83
imp 4038 83
imp 3312 4039
imp 4040 83
imp 3291 4041
imp 4042 83
imp 4034 4043
imp 4044 83
= 3951 1649
imp 4046 83
all 4047
imp 4048 83
imp 4049 83
all 4050
imp 4051 83
imp 4045 4052
spec 1938 126 1939
spec 4053 1 4054
mp 727 4055 942
mp 4003 4033 4056
mp 2987 3995 4057
mp 3860 3963 4058
mp 2980 3853 4059
mp 711 942 942
intro 4061
intro 4062
mp 713 942 4063
intro 4064
dne 4065
= 0 126
imp 4067 83
= 2 471
imp 4069 83
all 4070
imp 4071 83
spec 3735 126 3736
spec 96 126 942
mp 4072 4073 4074
subst 190 0 126 942 3504
mp 692 942 4076
intro 4077
mp 4068 4075 4078
mp 698 4066 4079
mp 702 942 942
intro 4081
intro 4082
mp 709 4080 4083
intro 4084
dne 4085
mp 702 4060 4086
mp 724 942 942
intro 4088
intro 4089
mp 726 942 4090
intro 4091
dne 4092
mp 698 4093 4079
mp 506 942 942
intro 4095
intro 4096
mp 722 4094 4097
intro 4098
dne 4099
mp 506 4087 4100
mp 103 942 4101
intro 4102
mp 715 942 942
intro 4104
intro 4105
mp 726 942 4106
intro 4107
dne 4108
mp 692 4109 942
subst 355 1 17 4110 2173
+ 471 675
+ 126 48
= 4112 4113
imp 4114 83
all 4115
imp 4116 83
imp 4117 83
all 4118
imp 4119 83
imp 4120 3549
imp 3549 4120
imp 4122 83
imp 4121 4123
+ 728 675
= 4125 677
imp 4126 83
all 4127
imp 4128 83
imp 4129 83
all 4130
imp 4131 83
imp 4132 3579
imp 3579 4132
imp 4134 83
imp 4133 4135
imp 4136 83
spec 690 111 942
spec 4137 17 4138
mp 4121 942 942
intro 4140
intro 4141
mp 4124 4139 4142
intro 4143
dne 4144
+ 728 69
+ 471 70
= 4146 4147
imp 4148 83
all 4149
imp 4150 83
imp 4151 83
all 4152
imp 4153 83
subst 4154 126 0 942 942
mp 4120 4145 4155
subst 3579 17 1 4111 4156
mp 694 942 942
intro 4158
intro 4159
mp 713 942 4160
intro 4161
dne 4162
mp 692 4163 942
subst 513 111 1 4157 4164
mp 103 942 4165
intro 4166
mp 3821 4103 4167
intro 4168
dne 4169
intro 4170
mp 740 942 4171
= 2972 732
imp 4173 83
all 4174
imp 4175 83
imp 4176 83
all 4177
imp 4178 83
= 730 2964
imp 4180 83
all 4181
imp 4182 83
imp 4183 83
all 4184
imp 4185 83
= 1648 3327
imp 4187 83
all 4188
imp 4189 83
imp 4190 83
all 4191
imp 4192 83
imp 3830 3883
imp 4193 4194
spec 3991 5 3992
spec 4195 17 4196
= 3951 3327
imp 4198 83
all 4199
imp 4200 83
imp 4201 83
all 4202
imp 4203 83
imp 3830 4204
spec 4030 5 4031
spec 4205 111 4206
mp 3868 4207 3962
mp 4186 4197 4208
subst 327 5 1 942 2197
subst 4052 1 5 4210 4056
mp 4179 4209 4211
intro 4212
mp 741 4172 4213
intro 4214
intro 4215
intro 4216
gen 4217
gen 4218
gen 4219
gen 4220
gen 4221
mp 751 3820 4222
intro 4223
* 0 17
+ 126 4225
= 4226 1
= 676 1
add0 17
law 4229
= 676 112
spec 49 1 942
refl 677
law 4233
subst 4231 48 0 4232 4234
subst 4228 2441 17 4230 4235
subst 4227 677 17 4236 942
= 1 4226
+ 111 0
add0 111
law 4240
= 4226 127
spec 49 5 942
refl 676
law 4244
subst 4242 675 0 4243 4245
subst 4227 4239 111 4241 4246
subst 4238 676 111 4247 4245
subst 3579 676 17 4237 4248
mp 3549 942 4249
intro 4250
gen 4251
mp 680 942 4252
intro 4253
dne 4254
mp 37 942 4255
intro 4256
gen 4257
mp 683 942 4258
intro 4259
dne 4260
intro 4261
mp 685 942 4262
+ 126 675
= 4264 677
imp 4265 83
all 4266
imp 4267 83
imp 4268 83
all 4269
imp 4270 83
+ 17 675
= 4272 677
imp 4273 83
all 4274
imp 4275 83
imp 4276 83
all 4277
imp 4278 83
spec 673 0 942
spec 4279 5 4280
subst 4271 5 1 942 4281
intro 4282
mp 686 4263 4283
intro 4284
gen 4285
gen 4286
mp 691 4224 4287
intro 4288
+ 5 3512
+ 5 70
= 4290 4291
imp 4292 83
all 4293
imp 4294 83
spec 670 0 942
+ 1 3508
= 4297 4297
spec 4293 0 942
refl 4297
law 4300
mp 4298 4299 4301
intro 4302
mp 4295 4296 4303
intro 4304
gen 4305
gen 4306
mp 674 4289 4307
intro 4308
= 3964 3327
imp 4310 83
all 4311
imp 4312 83
imp 4313 83
all 4314
+ 471 3385
= 3974 4316
imp 4317 83
all 4318
imp 4319 83
imp 4320 83
all 4321
imp 4322 83
+ 3325 3904
+ 728 3906
= 4324 4325
imp 4326 83
all 4327
imp 4328 83
imp 4329 83
all 4330
imp 4331 83
* 3325 132
+ 1406 4333
= 4334 4316
imp 4335 83
all 4336
imp 4337 83
spec 4330 134 942
* 1406 134
+ 728 4340
* 1406 25
+ 126 4342
= 4341 4343
spec 4336 25 942
= 4334 1
+ 1672 1407
* 3325 126
+ 1406 4348
* 3325 17
+ 4349 4350
= 4351 1
* 1406 17
+ 471 4353
+ 4354 1407
+ 728 3640
+ 4356 4350
= 4357 1
+ 3964 4353
+ 728 4350
+ 4360 3640
= 4361 1
+ 3327 4353
+ 3384 3640
= 4364 1
* 1 1406
+ 1513 126
+ 4366 4367
* 3325 134
+ 471 4369
= 1 4370
= 4370 1
+ 4366 1513
+ 126 4373
* 5 3325
* 111 3325
+ 4375 4376
+ 471 4377
= 4378 1
+ 126 1513
+ 4366 4380
+ 471 4376
+ 4375 4382
+ 4375 1
= 4383 4384
spec 1556 1513 1557
refl 4381
law 4387
subst 4385 4380 4367 4386 4388
+ 471 4384
+ 4375 1554
= 4390 4391
+ 728 8
+ 728 1
+ 5 4394
= 4393 4395
all 4396
spec 34 126 942
spec 4397 4366 4398
spec 4392 1513 4399
subst 4379 4381 4368 4389 4400
= 4370 1554
= 4369 1
* 1406 42
* 3325 623
= 4405 1
+ 1409 4353
+ 3383 3640
= 4408 1
+ 4366 4353
+ 4375 3640
= 4411 4384
* 1 3325
= 3385 4413
spec 66 1406 942
spec 4414 17 4415
refl 4410
law 4417
subst 4412 4353 1513 4416 4418
+ 1 3640
= 4408 4420
spec 4414 1 4415
refl 4407
law 4423
subst 4421 1409 4366 4422 4424
subst 4409 4410 4373 4419 4425
* 3325 8
+ 3383 3385
= 4427 4428
* 3635 8
+ 3904 3906
= 4430 4431
all 4432
spec 74 1406 942
spec 4433 1 4434
spec 4429 17 4435
subst 4406 4407 4373 4426 4436
= 4369 3385
= 112 1523
spec 15 17 942
spec 4439 1 4440
refl 4342
law 4442
subst 4438 25 42 4441 4443
subst 4403 4404 4373 4437 4444
refl 4343
law 4446
subst 4402 4342 4373 4445 4447
subst 4372 4374 4368 4401 4448
subst 4371 4343 4368 4449 4447
+ 4366 126
+ 4451 1513
+ 4375 471
+ 4453 4376
= 4454 1
+ 4453 1
= 4456 4391
* 17 3635
+ 4458 5
+ 4459 1
+ 4458 8
= 4460 4461
all 4462
spec 23 4366 942
spec 4463 126 4464
spec 4457 1513 4465
subst 4455 4381 4368 4389 4466
+ 4451 4353
+ 4453 3640
= 4469 4456
refl 4468
law 4471
subst 4470 4353 1513 4416 4472
= 4364 4420
= 3384 1
+ 126 4366
spec 1556 4366 1557
= 3384 1554
refl 3327
law 4479
subst 4478 1409 4366 4422 4480
subst 4475 4476 4451 4477 4481
refl 4363
law 4483
subst 4474 3327 4451 4482 4484
subst 4365 4468 4452 4473 4485
subst 4365 4452 4368 4467 4486
subst 4365 4368 4343 4450 4487
= 4361 4420
refl 4359
law 4490
subst 4489 3964 3327 942 4491
subst 4362 4363 4343 4488 4492
* 5 1406
+ 1513 471
+ 4494 4495
= 1 4361
+ 4494 471
+ 4498 1513
* 17 3325
+ 4500 728
+ 4501 4376
= 4502 1
+ 471 1513
+ 4494 4504
+ 728 4376
+ 4500 4506
+ 4500 1
= 4507 4508
+ 1 728
= 4394 4510
spec 15 471 942
spec 4511 1513 4512
refl 4505
law 4514
subst 4509 4504 4495 4513 4515
+ 4501 1
+ 4500 4394
= 4517 4518
* 111 3635
+ 4520 5
+ 4521 1
+ 4520 8
= 4522 4523
all 4524
spec 23 4494 942
spec 4525 471 4526
spec 4519 1513 4527
subst 4503 4505 4496 4516 4528
+ 4498 4353
+ 4501 3640
= 4531 4517
refl 4530
law 4533
subst 4532 4353 1513 4416 4534
= 4360 1
+ 471 4494
spec 4511 4494 4512
= 4360 4394
spec 4414 5 4415
refl 3964
law 4541
subst 4539 1407 4494 4540 4542
subst 4536 4537 4498 4538 4543
subst 4489 3964 4498 4544 4491
subst 4362 4530 4499 4535 4545
subst 4362 4499 4496 4529 4546
subst 4497 4359 4496 4547 4491
+ 4495 4494
+ 4376 728
+ 4550 4500
= 4551 1
+ 1513 4498
+ 4376 4508
+ 4376 1
+ 4500 4555
= 4554 4556
* 126 3635
+ 4558 8
+ 4558 1
+ 5 4560
= 4559 4561
all 4562
spec 34 1513 942
spec 4563 4494 4564
spec 4557 471 4565
+ 1513 4537
+ 728 4500
+ 4376 4568
= 4569 4555
refl 4567
law 4571
subst 4570 4537 4498 4538 4572
+ 4550 1
+ 4376 4394
= 4574 4575
+ 4558 5
+ 4577 1
= 4578 4559
all 4579
spec 23 1513 942
spec 4580 471 4581
spec 4576 4494 4582
subst 4552 4567 4553 4573 4583
subst 4552 4553 4496 4566 4584
+ 4495 1407
+ 4550 4350
= 4587 4574
refl 4586
law 4589
subst 4588 1407 4494 4540 4590
+ 1 4350
= 4357 4592
= 4356 1
= 4356 4394
refl 4354
law 4596
subst 4595 4353 1513 4416 4597
subst 4594 4504 4495 4513 4598
refl 4355
law 4600
subst 4593 4354 4495 4599 4601
subst 4358 4586 4549 4591 4602
subst 4358 4549 4496 4585 4603
subst 4358 4496 4359 4548 4604
subst 4358 4359 4343 4493 4605
= 4351 4592
refl 4347
law 4608
subst 4607 1672 4354 942 4609
subst 4352 4355 4343 4606 4610
+ 1565 728
+ 4494 4612
= 1 4351
+ 4612 4494
* 126 3325
+ 4616 1406
+ 4617 4500
= 4618 1
+ 4494 728
+ 1565 4620
+ 4616 4508
+ 4616 1
+ 4500 4623
= 4622 4624
* 471 3635
+ 4626 8
+ 4626 1
+ 5 4628
= 4627 4629
all 4630
spec 34 1565 942
spec 4631 4494 4632
spec 4625 728 4633
+ 728 4494
+ 1565 4635
+ 1406 4500
+ 4616 4637
= 4638 4623
+ 1406 1
+ 1 1406
= 4640 4641
spec 15 728 942
spec 4642 4494 4643
refl 4636
law 4645
subst 4639 4635 4620 4644 4646
+ 4617 1
+ 4616 4640
= 4648 4649
+ 4626 5
+ 4651 1
= 4652 4627
all 4653
spec 23 1565 942
spec 4654 728 4655
spec 4650 4494 4656
subst 4619 4636 4621 4647 4657
subst 4619 4621 4613 4634 4658
+ 4612 1407
+ 4617 4350
= 4661 4648
refl 4660
law 4663
subst 4662 1407 4494 4540 4664
= 4349 1
+ 728 1565
spec 4642 1565 4643
= 4349 4640
spec 4414 111 4415
refl 1672
law 4671
subst 4669 1671 1565 4670 4672
subst 4666 4667 4612 4668 4673
subst 4607 1672 4612 4674 4609
subst 4352 4660 4615 4665 4675
subst 4352 4615 4613 4659 4676
subst 4614 4347 4613 4677 4609
+ 4494 1565
+ 728 4679
+ 4500 4616
+ 1406 4681
= 4682 1
+ 4494 4667
+ 1406 4616
+ 4500 4685
= 4686 4508
refl 4684
law 4688
subst 4687 4667 4612 4668 4689
+ 1406 4508
+ 4500 4640
= 4691 4692
+ 3325 8
+ 3325 1
+ 5 4695
= 4694 4696
all 4697
spec 34 728 942
spec 4698 4494 4699
spec 4693 1565 4700
subst 4683 4684 4613 4690 4701
= 4334 4640
= 4333 1
* 1406 623
* 3325 561
= 4706 1
+ 1407 1671
+ 4350 4348
= 4709 1
+ 4494 1671
+ 4500 4348
= 4712 4508
refl 4711
law 4714
subst 4713 1671 1565 4670 4715
+ 1 4348
= 4709 4717
refl 4708
law 4719
subst 4718 1407 4494 4540 4720
subst 4710 4711 4679 4716 4721
* 3325 25
+ 4350 3385
= 4723 4724
spec 4433 5 4434
spec 4725 111 4726
subst 4707 4708 4679 4722 4727
= 4333 3385
spec 1464 5 1465
refl 4340
law 4731
subst 4729 134 623 4730 4732
subst 4704 4705 4679 4728 4733
refl 4341
law 4735
subst 4703 4340 4679 4734 4736
subst 4346 4680 4613 4702 4737
subst 4346 4613 4347 4678 4738
subst 4346 4347 4343 4611 4739
mp 4344 4345 4740
intro 4741
mp 4338 4339 4742
intro 4743
mp 4332 942 4744
intro 4745
gen 4746
mp 4312 942 4747
intro 4748
dne 4749
mp 4323 942 4750
intro 4751
gen 4752
mp 4315 942 4753
intro 4754
dne 4755
mp 4193 942 4756
intro 4757
gen 4758
mp 578 942 4759
intro 4760
dne 4761
mp 4186 942 4762
intro 4763
gen 4764
mp 581 942 4765
intro 4766
dne 4767
intro 4768
intro 4769
gen 4770
gen 4771
gen 4772
gen 4773
mp 664 4309 4774
intro 4775
= 8 111
imp 4777 83
all 4778
imp 4779 83
imp 4780 513
imp 120 4781
spec 213 5 942
spec 4782 1 4783
+ 5 126
= 492 4785
imp 4786 83
all 4787
imp 4788 83
imp 4789 120
imp 658 4790
+ 5 471
= 168 4792
imp 4793 83
all 4794
imp 4795 83
imp 4796 107
imp 2980 4797
all 4798
spec 631 17 942
spec 4799 5 4800
spec 4791 1 4801
mp 452 4802 942
= 112 623
imp 4804 83
all 4805
imp 4806 83
= 127 5
imp 4808 83
all 4809
imp 4810 83
imp 4811 2617
imp 3214 4812
= 470 17
imp 4814 83
all 4815
imp 4816 83
imp 107 3062
imp 4817 4818
all 4819
spec 124 6 942
spec 4820 17 4821
spec 4813 42 4822
mp 636 4823 942
spec 4805 1 942
mp 2433 4825 4441
intro 4826
mp 4807 4824 4827
mp 627 4803 4828
mp 107 4784 4829
= 7 564
imp 4831 83
all 4832
imp 4833 83
= 168 4785
imp 4835 83
all 4836
imp 4837 83
imp 4838 107
imp 651 4839
spec 4799 1 4800
spec 4840 5 4841
+ 126 565
= 3127 4843
imp 4844 83
all 4845
imp 4846 83
imp 4847 83
all 4848
imp 4849 83
imp 658 4850
= 3996 2964
imp 4852 83
all 4853
imp 4854 83
imp 4855 83
all 4856
imp 4857 83
imp 2980 4858
all 4859
spec 464 17 942
spec 4860 5 4861
spec 4851 1 4862
mp 452 4863 942
mp 461 4842 4864
= 112 564
imp 4866 83
all 4867
imp 4868 83
imp 4811 185
imp 2930 4870
+ 5 17
imp 107 2617
imp 2926 4873
all 4874
spec 124 192 942
spec 4875 17 4876
spec 4871 4872 4877
mp 249 4878 942
= 18 4872
spec 4867 5 942
spec 4439 5 4440
mp 4880 4881 4882
intro 4883
mp 4869 4879 4884
mp 4834 4865 4885
mp 203 4830 4886
intro 4887
intro 4888
intro 4889
gen 4890
gen 4891
gen 4892
mp 642 4776 4893
intro 4894
= 168 17
imp 4896 83
all 4897
imp 4898 83
spec 180 5 942
+ 623 1
= 4901 17
imp 4902 83
all 4903
imp 4904 83
= 492 561
imp 4906 83
all 4907
imp 4908 83
+ 561 1
= 4910 5
imp 4911 83
all 4912
imp 4913 83
imp 4914 2617
imp 4909 4915
spec 4820 42 4821
spec 4916 5 4917
mp 627 4918 942
imp 185 4914
imp 651 4920
+ 17 471
+ 4922 1
= 4923 5
imp 4924 83
all 4925
imp 4926 83
imp 185 4927
imp 2980 4928
all 4929
spec 621 17 942
spec 4930 1 4931
spec 4921 5 4932
mp 461 4933 4864
imp 120 83
imp 4935 249
spec 467 5 942
spec 4936 1 4937
mp 199 4938 942
mp 332 4934 4939
mp 4905 4919 4940
mp 4899 4900 4941
intro 4942
dne 4943
intro 4944
intro 4945
gen 4946
gen 4947
gen 4948
mp 632 4895 4949
intro 4950
= 25 167
imp 4952 83
all 4953
imp 4954 83
= 112 227
imp 4956 83
all 4957
imp 4958 83
imp 2617 120
imp 4959 4960
= 127 17
imp 4962 83
all 4963
imp 4964 83
imp 107 4811
imp 4965 4966
all 4967
spec 124 5 942
spec 4968 6 4969
spec 4961 1 4970
spec 101 5 942
mp 4955 4971 4972
mp 185 4973 942
= 1470 17
imp 4975 83
all 4976
imp 4977 83
= 158 17
imp 4979 83
all 4980
imp 4981 83
= 1470 134
imp 4983 83
all 4984
imp 4985 83
+ 126 471
+ 4987 1
= 4988 132
imp 4989 83
all 4990
imp 4991 83
= 133 5
imp 4993 83
all 4994
imp 4995 83
= 4988 5
imp 4997 83
all 4998
imp 4999 83
imp 4996 5000
imp 4992 5001
+ 471 728
+ 5003 1
= 5004 17
imp 5005 83
all 5006
imp 5007 83
= 5004 5
imp 5009 83
all 5010
imp 5011 83
imp 107 5012
imp 5008 5013
all 5014
spec 124 564 942
spec 5015 25 5016
spec 5002 5 5017
= 112 111
imp 5019 83
all 5020
imp 5021 83
= 127 126
imp 5023 83
all 5024
imp 5025 83
= 1554 5
imp 5027 83
all 5028
imp 5029 83
= 4988 1473
imp 5031 83
all 5032
imp 5033 83
imp 5030 5034
imp 5026 5035
= 1554 471
imp 5037 83
all 5038
imp 5039 83
+ 1152 1
+ 471 5
= 5041 5042
imp 5043 83
all 5044
imp 5045 83
imp 107 5046
imp 5040 5047
all 5048
= 4394 111
imp 5050 83
all 5051
imp 5052 83
+ 728 17
+ 5054 1
= 5055 134
imp 5056 83
all 5057
imp 5058 83
imp 107 5059
imp 5053 5060
all 5061
all 5062
spec 143 17 942
spec 5063 17 5064
spec 5049 111 5065
spec 5036 1 5066
spec 91 17 942
mp 5022 5067 5068
= 565 5
imp 5070 83
all 5071
imp 5072 83
imp 191 5030
imp 5073 5074
spec 559 111 942
spec 5075 1 5076
+ 132 565
= 574 5078
imp 5079 83
all 5080
imp 5081 83
imp 5082 83
all 5083
imp 5084 83
imp 5085 3424
imp 3424 5085
imp 5087 83
imp 5086 5088
+ 1152 731
= 730 5090
imp 5091 83
all 5092
imp 5093 83
imp 5094 83
all 5095
imp 5096 83
imp 5097 5073
imp 5073 5097
imp 5099 83
imp 5098 5100
imp 5101 83
+ 596 1409
= 4004 5103
imp 5104 83
all 5105
imp 5106 83
imp 5107 83
all 5108
imp 5109 83
= 731 5
imp 5111 83
all 5112
imp 5113 83
imp 5110 5114
imp 5114 5110
imp 5116 83
imp 5115 5117
imp 5118 83
all 5119
spec 611 111 942
spec 5120 17 5121
spec 5102 1 5122
mp 5086 942 942
intro 5124
intro 5125
mp 5089 5123 5126
intro 5127
dne 5128
= 1 134
refl 25
law 5131
subst 5130 25 5 942 5132
subst 3860 5 25 5133 942
mp 5085 5129 5134
mp 3424 5077 5135
mp 191 5136 942
mp 4811 5069 5137
mp 4986 5018 5138
= 134 1
imp 5140 4996
spec 109 25 942
spec 5141 5 5142
mp 104 5143 942
mp 4982 5139 5144
intro 5145
= 111 1
imp 5147 83
imp 3062 5148
spec 188 17 942
spec 5149 5 5150
mp 2926 5151 942
= 4239 1
= 4239 112
subst 355 1 0 942 2173
refl 2441
law 5156
subst 5154 0 1 5155 5157
subst 5153 25 5 942 5158
= 1 4239
subst 5160 2441 17 4230 5157
subst 5147 2441 5 5159 5161
mp 37 5152 5162
intro 5163
mp 191 5146 5164
mp 4978 942 5165
intro 5166
gen 5167
mp 106 4974 5168
intro 5169
dne 5170
intro 5171
intro 5172
gen 5173
gen 5174
gen 5175
mp 622 4951 5176
intro 5177
imp 3431 3424
spec 440 17 942
spec 5179 1 5180
+ 596 442
+ 4239 444
= 5182 5183
imp 5184 83
all 5185
imp 5186 83
imp 5187 83
all 5188
imp 5189 83
+ 564 562
+ 2441 565
= 5191 5192
imp 5193 83
all 5194
imp 5195 83
imp 5196 83
all 5197
imp 5198 83
= 643 3228
imp 5200 83
all 5201
imp 5202 83
imp 5203 83
all 5204
imp 5205 83
imp 5199 5206
+ 561 729
+ 564 731
= 5208 5209
imp 5210 83
all 5211
imp 5212 83
imp 5213 83
all 5214
imp 5215 83
imp 5216 2971
all 5217
+ 561 1407
+ 564 1409
= 5219 5220
imp 5221 83
all 5222
imp 5223 83
imp 5224 83
all 5225
imp 5226 83
= 3822 4012
imp 5228 83
all 5229
imp 5230 83
imp 5231 83
all 5232
imp 5233 83
imp 5227 5234
all 5235
all 5236
spec 586 17 942
spec 5237 1 5238
spec 5218 0 5239
spec 5207 5 5240
+ 1193 562
= 5242 644
imp 5243 83
all 5244
imp 5245 83
imp 5246 83
all 5247
imp 5248 83
= 1 2441
refl 2439
law 5251
subst 5250 2439 5 2445 5252
refl 8
law 5254
spec 4851 8 4862
mp 604 5256 942
subst 4850 8 8 5255 5257
subst 5249 5 2439 5253 5258
mp 5190 5241 5259
mp 3115 5181 5260
intro 5261
mp 605 942 5262
= 5182 454
imp 5264 83
all 5265
imp 5266 83
imp 5267 83
all 5268
imp 5269 83
+ 1193 565
= 3127 5271
imp 5272 83
all 5273
imp 5274 83
imp 5275 83
all 5276
imp 5277 83
imp 5249 5278
spec 4860 8 4861
spec 5279 5 5280
+ 126 0
+ 5282 565
= 3127 5283
imp 5284 83
all 5285
imp 5286 83
imp 5287 83
all 5288
imp 5289 83
imp 5206 5199
imp 2971 5216
all 5292
imp 5234 5227
all 5294
all 5295
spec 591 17 942
spec 5296 1 5297
spec 5293 0 5298
spec 5291 5 5299
spec 3432 1 3433
mp 415 5301 942
mp 3115 5300 5302
subst 5290 8 8 5255 5303
subst 5249 2439 5 2445 5304
mp 5270 5281 5305
intro 5306
mp 606 5263 5307
intro 5308
gen 5309
gen 5310
gen 5311
mp 612 5178 5312
intro 5313
= 443 3108
imp 5315 83
all 5316
imp 5317 83
imp 5318 83
all 5319
imp 5320 83
* 111 0
+ 17 5322
= 5323 427
imp 5324 83
all 5325
imp 5326 83
spec 5319 0 942
= 4290 2879
spec 5325 1 942
= 5323 1
= 147 1
+ 0 147
= 1 5333
= 5333 1
+ 0 2559
spec 3 2559 942
= 5333 2
* 1 111
= 309 5339
spec 66 17 942
spec 5340 1 5341
refl 2879
law 5343
subst 5338 70 2559 5342 5344
subst 5335 5336 2559 5337 5345
subst 5334 2879 2559 5346 5344
subst 5332 2559 2879 5347 5342
= 1 147
refl 70
law 5350
subst 5349 70 5 942 5351
subst 513 70 2879 5348 5352
= 5323 25
mul0 17
law 5355
refl 4290
law 5357
subst 5354 3512 0 5356 5358
subst 5331 2439 5 2445 5359
subst 5331 5 2879 5353 5360
mp 5329 5330 5361
intro 5362
mp 5327 5328 5363
intro 5364
mp 5321 942 5365
intro 5366
gen 5367
mp 437 942 5368
intro 5369
dne 5370
intro 5371
gen 5372
gen 5373
mp 595 5314 5374
intro 5375
+ 1588 729
+ 1441 731
= 5377 5378
imp 5379 83
all 5380
imp 5381 83
imp 5382 83
all 5383
imp 5384 83
+ 126 728
+ 5386 1407
+ 4987 1409
= 5387 5388
imp 5389 83
all 5390
imp 5391 83
imp 5392 83
all 5393
imp 5394 83
= 1611 5378
imp 5396 83
all 5397
imp 5398 83
spec 5393 5 942
spec 5397 1 942
= 1611 1
= 1 1482
= 1482 1
subst 5404 1440 1436 1481 1490
subst 5403 566 1436 5405 1489
subst 1685 1436 566 5406 1690
subst 1696 574 575 942 1698
subst 1682 1664 566 5407 5408
= 1 1681
subst 5410 1663 1542 1700 1698
subst 5402 1587 1542 1610 1615
subst 5402 1542 1663 5411 5412
subst 5402 1663 566 5409 5413
mp 567 5401 5414
intro 5415
mp 5399 5400 5416
intro 5417
mp 5395 942 5418
intro 5419
gen 5420
mp 578 942 5421
intro 5422
dne 5423
mp 5385 942 5424
intro 5425
gen 5426
mp 581 942 5427
intro 5428
dne 5429
intro 5430
gen 5431
gen 5432
gen 5433
gen 5434
mp 592 5376 5435
intro 5436
subst 5404 1436 1664 1691 5405
subst 5402 566 1664 5438 942
= 1 1611
subst 5440 563 1542 5412 1614
subst 1682 1542 563 5441 1700
subst 1682 563 1664 5439 5442
mp 1665 1680 5443
mp 576 1662 5444
intro 5445
mp 1660 1661 5446
intro 5447
mp 1656 942 5448
intro 5449
gen 5450
mp 569 942 5451
intro 5452
dne 5453
mp 739 942 5454
intro 5455
gen 5456
mp 572 942 5457
intro 5458
dne 5459
intro 5460
gen 5461
gen 5462
gen 5463
gen 5464
mp 587 5437 5465
intro 5466
+ 147 1
= 5468 17
imp 5469 83
all 5470
imp 5471 83
= 112 147
imp 5473 83
all 5474
imp 5475 83
= 127 145
imp 5477 83
all 5478
imp 5479 83
= 146 5
imp 5481 83
all 5482
imp 5483 83
imp 5484 4811
imp 5480 5485
= 1554 17
imp 5487 83
all 5488
imp 5489 83
imp 107 5030
imp 5490 5491
all 5492
spec 124 17 942
spec 5493 70 5494
spec 5486 5 5495
= 127 442
imp 5497 83
all 5498
imp 5499 83
imp 219 5500
spec 555 17 942
spec 5501 1 5502
spec 3735 1 3736
spec 96 1 942
mp 96 5504 5505
subst 190 0 1 942 3504
mp 190 942 5507
intro 5508
mp 2838 5506 5509
mp 219 5503 5510
mp 5476 5496 5511
imp 5332 5484
spec 109 70 942
spec 5513 5 5514
mp 435 5515 942
mp 5472 5512 5516
intro 5517
= 147 309
subst 5519 1 0 942 5351
subst 5332 3512 0 5356 5520
subst 513 70 0 5521 5352
mp 265 942 5522
intro 5523
mp 191 5518 5524
mp 116 942 5525
intro 5526
gen 5527
mp 437 942 5528
intro 5529
dne 5530
intro 5531
intro 5532
gen 5533
gen 5534
mp 560 5467 5535
intro 5536
* 17 51
+ 5538 1
= 5539 69
imp 5540 83
all 5541
imp 5542 83
= 25 5538
imp 5544 83
all 5545
imp 5546 83
* 111 51
= 112 5548
imp 5549 83
all 5550
imp 5551 83
+ 5548 1
= 5553 5
imp 5554 83
all 5555
imp 5556 83
imp 5557 120
imp 5552 5558
* 5 51
spec 4968 5560 4969
spec 5559 59 5561
= 5 5560
imp 513 120
spec 109 5 942
spec 5564 5560 5565
= 1 5538
spec 53 5 942
refl 5560
law 5569
subst 5567 5560 5 5568 5570
mp 5563 5566 5571
mp 5547 5562 5572
= 25 17
imp 5574 83
all 5575
imp 5576 83
= 5553 147
imp 5578 83
all 5579
imp 5580 83
imp 219 5581
imp 5022 5582
= 146 442
imp 5584 83
all 5585
imp 5586 83
imp 107 5587
imp 5026 5588
all 5589
= 1554 111
imp 5591 83
all 5592
imp 5593 83
+ 3568 1
= 5595 147
imp 5596 83
all 5597
imp 5598 83
imp 107 5599
imp 5594 5600
all 5601
all 5602
spec 156 5 942
spec 5603 5 5604
spec 5590 51 5605
spec 5583 1 5606
spec 91 5 942
mp 5577 5607 5608
mp 219 5609 942
mp 5543 5573 5610
intro 5611
gen 5612
gen 5613
mp 556 5537 5614
intro 5615
= 5468 126
imp 5617 83
imp 274 5618
imp 5619 83
imp 5620 83
all 5621
imp 5622 83
imp 270 5623
imp 5624 83
imp 3157 5625
imp 5626 83
imp 5627 83
all 5628
imp 2160 83
imp 249 5630
imp 5631 83
imp 5632 83
all 5633
imp 5634 83
imp 297 5635
imp 5636 83
imp 293 5637
imp 5638 83
imp 5639 83
all 5640
imp 5641 83
spec 305 17 942
spec 5642 5 5643
= 443 3140
imp 5645 83
all 5646
imp 5647 83
imp 5648 83
all 5649
imp 5650 83
spec 5649 1 942
+ 111 3512
= 4291 5653
spec 540 0 942
= 426 1
+ 147 17
= 5657 1
+ 126 5322
= 1 5659
= 5659 1
= 5659 127
refl 5653
law 5663
subst 5662 3512 0 5356 5664
subst 5661 4239 111 4241 5665
subst 5660 5653 111 5666 5664
= 146 471
imp 5668 83
imp 506 5669
imp 5670 83
imp 5671 83
all 5672
imp 5673 83
imp 3181 5674
imp 5675 83
imp 3480 5676
imp 5677 83
imp 3176 1916
= 3182 471
imp 5680 83
all 5681
imp 5682 83
imp 5683 83
imp 274 5684
imp 5685 83
imp 3181 5686
imp 5687 83
imp 5679 5688
imp 5689 83
imp 5690 5617
imp 5678 5691
imp 692 265
= 5595 728
imp 5694 83
imp 3312 5695
imp 5696 83
imp 5697 83
all 5698
imp 5699 83
imp 698 5700
imp 5701 83
imp 5693 5702
imp 5703 83
imp 692 2147
= 716 728
imp 5706 83
all 5707
imp 5708 83
imp 5709 83
imp 506 5710
imp 5711 83
imp 698 5712
imp 5713 83
imp 5705 5714
imp 5715 83
imp 5716 508
imp 5704 5717
all 5718
= 276 1406
imp 5720 83
imp 274 5721
imp 5722 83
imp 5723 83
all 5724
imp 5725 83
imp 270 5726
imp 5727 83
imp 266 5728
imp 5729 83
= 1 728
imp 264 5731
= 310 1406
imp 5733 83
all 5734
imp 5735 83
imp 5736 83
imp 249 5737
imp 5738 83
imp 270 5739
imp 5740 83
imp 5732 5741
imp 5742 83
= 250 728
imp 5743 5744
imp 5730 5745
all 5746
all 5747
spec 536 111 942
spec 5748 17 5749
spec 5719 1 5750
spec 5692 5 5751
mp 5627 5752 942
mp 764 5753 942
subst 5658 111 5653 5667 5754
+ 2559 5
= 1 5657
= 5657 42
refl 333
law 5759
subst 5758 70 2559 5342 5760
subst 5757 333 5756 5761 5760
+ 5 2559
spec 2433 2559 2434
= 426 25
refl 4291
law 5766
subst 5765 70 2559 5342 5767
subst 5656 5763 5756 5764 5768
subst 5656 5756 333 5762 5769
subst 5656 333 5653 5755 5770
mp 5654 5655 5771
intro 5772
mp 542 5652 5773
intro 5774
mp 5651 942 5775
intro 5776
gen 5777
mp 5629 5644 5778
intro 5779
dne 5780
intro 5781
gen 5782
gen 5783
gen 5784
mp 549 5616 5785
intro 5786
imp 3176 264
+ 497 1
= 5789 471
imp 5790 83
imp 506 5791
imp 5792 83
imp 5793 83
all 5794
imp 5795 83
imp 3181 5796
imp 5797 83
imp 5788 5798
imp 5799 83
imp 5690 280
imp 5800 5801
imp 3181 5802
imp 5716 511
imp 5704 5804
imp 698 5805
all 5806
imp 5744 83
imp 249 5808
imp 5809 83
imp 5743 5810
imp 5730 5811
imp 270 5812
all 5813
all 5814
spec 530 111 942
spec 5815 17 5816
spec 5807 5 5817
spec 5803 1 5818
mp 270 5819 3787
mp 287 5820 942
mp 321 5821 942
mp 251 942 942
intro 5823
intro 5824
mp 253 5822 5825
intro 5826
dne 5827
mp 251 942 5828
intro 5829
+ 275 5
= 5831 1
spec 3 1 942
= 5831 13
= 275 1
= 275 2559
refl 69
law 5837
subst 5836 17 0 942 5838
subst 5835 675 0 4243 5839
refl 250
law 5841
subst 5834 69 0 5840 5842
subst 5832 2 1 5833 5843
subst 5832 1 111 3798 5844
mp 251 942 5845
intro 5846
mp 3539 5830 5847
intro 5848
dne 5849
intro 5850
intro 5851
gen 5852
gen 5853
gen 5854
gen 5855
mp 537 5787 5856
intro 5857
mp 284 942 942
intro 5859
intro 5860
mp 286 942 5861
intro 5862
dne 5863
mp 270 5864 942
= 5831 126
imp 5866 83
imp 2930 5867
imp 5868 83
* 471 126
+ 5870 1
= 5871 728
imp 5872 83
imp 3312 5873
imp 5874 83
= 5 17
imp 5876 83
imp 5147 5877
+ 497 5
= 5879 471
imp 5880 83
imp 702 5881
imp 5882 83
+ 5870 17
= 5884 728
imp 5885 83
imp 3834 5886
imp 5887 83
imp 3578 3630
imp 5888 5889
= 470 1406
imp 5891 83
all 5892
imp 5893 83
* 728 471
+ 5895 111
= 5896 1406
imp 5897 83
imp 5894 5898
imp 5899 83
= 471 5
imp 5901 5148
imp 5902 83
imp 3601 5903
imp 5900 5904
all 5905
* 1406 728
+ 5907 17
= 5908 3325
imp 5909 83
imp 3612 5910
imp 5911 83
= 728 5
imp 5913 514
imp 5914 83
imp 3627 5915
imp 5912 5916
all 5917
all 5918
spec 3659 111 3676
spec 5919 5 5920
spec 5906 1 5921
spec 5890 17 5922
mp 5883 5923 942
mp 3551 5924 942
mp 5876 942 942
intro 5926
intro 5927
mp 5878 5925 5928
intro 5929
dne 5930
subst 5875 5 17 5931 942
intro 5932
mp 3551 5933 3692
mp 502 942 5934
intro 5935
gen 5936
mp 3544 942 5937
intro 5938
dne 5939
intro 5940
mp 3545 5941 3706
intro 5942
mp 2930 5943 3714
intro 5944
mp 3181 3727 942
mp 3548 5945 5946
intro 5947
mp 277 942 942
intro 5949
intro 5950
mp 279 942 5951
intro 5952
dne 5953
mp 277 5948 5954
intro 5955
mp 274 942 942
intro 5957
intro 5958
mp 279 942 5959
intro 5960
dne 5961
mp 274 5956 5962
intro 5963
mp 280 5964 942
mp 5869 942 5965
intro 5966
gen 5967
mp 282 5865 5968
intro 5969
dne 5970
intro 5971
intro 5972
intro 5973
gen 5974
gen 5975
gen 5976
gen 5977
mp 531 5858 5978
intro 5979
= 471 192
imp 5981 83
all 5982
spec 220 126 942
spec 3064 126 3069
mp 3054 5985 3079
intro 3690
intro 5987
mp 501 942 5988
intro 5989
dne 5990
mp 496 5986 5991
mp 698 5984 5992
= 126 17
imp 512 83
imp 5994 5995
imp 5996 83
= 470 6
imp 5998 83
all 5999
imp 6000 83
* 192 126
+ 6002 111
= 6003 728
imp 6004 83
imp 6001 6005
imp 6006 83
* 192 17
+ 6008 5
= 6009 728
imp 6010 83
imp 172 6011
imp 6012 83
= 112 471
imp 6014 83
all 6015
imp 6016 83
= 4394 5
imp 6018 83
all 6019
imp 6020 83
= 8 728
imp 6022 83
all 6023
imp 6024 83
imp 6025 3602
imp 6021 6026
spec 213 126 942
spec 6027 17 6028
= 492 167
imp 6030 83
all 6031
imp 6032 83
* 6 111
+ 6034 17
= 6035 1406
+ 58 126
= 6037 1406
= 8 126
imp 6039 83
all 6040
imp 6041 83
imp 6038 6042
imp 6036 6043
imp 6033 6044
= 470 227
imp 6046 83
all 6047
imp 6048 83
* 167 5
+ 6050 111
= 6051 3325
* 167 1
+ 6053 471
= 6054 3325
imp 6055 203
imp 6052 6056
imp 6049 6057
all 6058
= 3563 469
imp 6060 83
all 6061
imp 6062 83
* 227 5
+ 6064 126
= 6065 3635
+ 232 17
= 6067 3635
imp 6068 203
imp 6066 6069
imp 6063 6070
all 6071
all 6072
= 478 3660
= 481 3660
imp 6075 203
imp 6074 6076
imp 476 6077
all 6078
all 6079
all 6080
v n11
= 478 6082
= 481 6082
imp 6084 203
imp 6083 6085
imp 476 6086
all 6087
all 6088
all 6089
all 6090
spec 490 728 942
spec 6091 1 6092
spec 6081 5 6093
spec 6073 111 6094
spec 6059 17 6095
spec 6045 126 6096
mp 172 6097 942
mp 6010 6098 942
mp 6004 6099 942
mp 5594 6029 6100
= 3563 167
imp 6102 83
all 6103
imp 6104 83
* 6 471
+ 6106 126
= 6107 1406
+ 58 17
= 6109 1406
imp 6110 6025
imp 6108 6111
imp 6105 6112
= 3586 227
imp 6114 83
all 6115
imp 6116 83
+ 6050 471
= 6118 3325
+ 6053 111
= 6120 3325
imp 6121 203
imp 6119 6122
imp 6117 6123
all 6124
s 1406
+ 6126 1
= 6127 469
imp 6128 83
all 6129
imp 6130 83
+ 6064 728
= 6132 3635
imp 6133 6069
imp 6131 6134
all 6135
all 6136
spec 6081 111 6093
spec 6137 5 6138
spec 6125 126 6139
spec 6113 17 6140
mp 6001 6141 942
mp 6004 6142 942
mp 6010 6143 942
mp 6017 6101 6144
mp 5994 942 6145
+ 6002 5
= 6003 6147
= 1463 42
imp 6149 5994
= 1555 13
imp 6151 5901
all 6152
spec 46 111 942
spec 6153 5 6154
spec 6150 6002 6155
= 6107 1
= 1406 1
= 6035 6109
refl 126
law 6160
subst 2147 126 17 6145 6161
refl 6009
law 6163
subst 6159 17 126 6162 6164
= 1 6035
subst 6166 6009 728 942 6164
subst 6158 6009 6147 6165 6167
subst 6157 728 6147 6168 942
mp 6148 6156 6169
mp 512 6146 6170
intro 6171
intro 6172
mp 6010 942 942
intro 6174
intro 6175
mp 6012 942 6176
intro 6177
dne 6178
mp 6010 6173 6179
intro 6180
mp 172 942 942
intro 6182
intro 6183
mp 6012 942 6184
intro 6185
dne 6186
mp 172 6181 6187
intro 6188
+ 5339 17
= 6190 1406
imp 6191 83
imp 2617 6192
imp 6193 83
subst 6194 471 192 942 942
mp 6013 6189 6195
intro 6196
mp 6004 942 942
intro 6198
intro 6199
mp 6006 942 6200
intro 6201
dne 6202
mp 6004 6197 6203
intro 6204
mp 6001 942 942
intro 6206
intro 6207
mp 6006 942 6208
intro 6209
dne 6210
mp 6001 6205 6211
intro 6212
= 3563 5
imp 6214 83
all 6215
imp 6216 83
+ 1435 126
= 6218 1406
imp 6219 83
imp 6217 6220
imp 6221 83
subst 6222 471 192 942 942
mp 6007 6213 6223
mp 5997 942 6224
intro 6225
gen 6226
mp 5983 5993 6227
intro 6228
dne 6229
intro 6230
intro 6231
gen 6232
gen 6233
gen 6234
gen 6235
gen 6236
gen 6237
mp 524 5980 6238
intro 6239
* 472 17
+ 6241 126
s 6242
+ 6243 1
= 6244 6242
imp 6245 83
all 6246
imp 6247 83
spec 180 478 942
* 472 5
+ 6250 111
+ 6251 1
= 6252 6242
imp 6253 83
all 6254
imp 6255 83
= 6244 6251
imp 6257 83
all 6258
imp 6259 83
* 3585 111
+ 6261 471
s 6262
+ 6263 1
* 3585 17
+ 6265 126
= 6264 6266
imp 6267 83
all 6268
imp 6269 83
+ 6266 1
= 6271 5
imp 6272 83
all 6273
imp 6274 83
= 6264 5
imp 6276 83
all 6277
imp 6278 83
imp 6275 6279
imp 6270 6280
* 6126 126
+ 6282 728
s 6283
+ 6284 1
= 6285 17
imp 6286 83
all 6287
imp 6288 83
= 6285 5
imp 6290 83
all 6291
imp 6292 83
imp 107 6293
imp 6289 6294
all 6295
s 478
spec 124 6297 942
spec 6296 481 6298
spec 6281 478 6299
+ 6241 472
+ 6301 1
= 6302 6251
imp 6303 83
all 6304
imp 6305 83
= 6244 6301
imp 6307 83
all 6308
imp 6309 83
+ 6261 3585
= 6264 6311
imp 6312 83
all 6313
imp 6314 83
+ 6311 1
= 6316 5
imp 6317 83
all 6318
imp 6319 83
imp 6320 6279
imp 6315 6321
+ 477 469
spec 6296 6323 6298
spec 6322 481 6324
+ 6241 469
+ 6326 1
= 6327 6301
imp 6328 83
all 6329
imp 6330 83
= 6244 6326
imp 6332 83
all 6333
imp 6334 83
+ 6261 472
= 6264 6336
imp 6337 83
all 6338
imp 6339 83
+ 6336 1
= 6341 5
imp 6342 83
all 6343
imp 6344 83
imp 6345 6279
imp 6340 6346
+ 477 227
spec 6296 6348 6298
spec 6347 6323 6349
= 6297 6348
= 6243 1
imp 6352 6279
spec 109 6297 942
spec 6353 6348 6354
= 1 6326
addS 477 111
law 6357
refl 6348
law 6359
subst 6356 6348 6297 6358 6360
mp 6351 6355 6361
mp 6335 6350 6362
+ 6241 1
= 6364 6241
imp 6365 83
all 6366
imp 6367 83
+ 6261 1
= 6369 6261
imp 6370 83
all 6371
imp 6372 83
+ 6261 5
= 6341 6374
imp 6375 83
all 6376
imp 6377 83
imp 6217 6378
imp 6373 6379
+ 6282 1
= 6381 6282
imp 6382 83
all 6383
imp 6384 83
+ 6282 17
+ 6386 1
+ 6282 5
= 6387 6388
imp 6389 83
all 6390
imp 6391 83
imp 107 6392
imp 6385 6393
all 6394
s 3325
* 6396 471
+ 6397 1
= 6398 111
imp 6399 83
all 6400
imp 6401 83
+ 6397 17
+ 6403 1
= 6404 134
imp 6405 83
all 6406
imp 6407 83
imp 107 6408
imp 6402 6409
all 6410
all 6411
spec 143 477 942
spec 6412 477 6413
spec 6395 227 6414
spec 6380 469 6415
spec 91 477 942
mp 6368 6416 6417
mp 476 6418 942
mp 6331 6363 6419
mp 6310 6325 6420
+ 6250 1
= 6422 6251
imp 6423 83
all 6424
imp 6425 83
= 6302 6250
imp 6427 83
all 6428
imp 6429 83
= 6316 6265
imp 6431 83
all 6432
imp 6433 83
+ 6265 1
= 6435 5
imp 6436 83
all 6437
imp 6438 83
imp 6439 6320
imp 6434 6440
+ 6282 6126
+ 6442 1
= 6443 17
imp 6444 83
all 6445
imp 6446 83
= 6443 5
imp 6448 83
all 6449
imp 6450 83
imp 107 6451
imp 6447 6452
all 6453
spec 124 6323 942
spec 6454 480 6455
spec 6441 481 6456
* 472 167
+ 6458 1
= 6459 6250
imp 6460 83
all 6461
imp 6462 83
= 6302 6458
imp 6464 83
all 6465
imp 6466 83
* 3585 227
= 6316 6468
imp 6469 83
all 6470
imp 6471 83
+ 6468 1
= 6473 5
imp 6474 83
all 6475
imp 6476 83
imp 6477 6320
imp 6472 6478
* 469 6
spec 6454 6480 6455
spec 6479 480 6481
= 6323 6480
= 6301 1
imp 6484 6320
spec 109 6323 942
spec 6485 6480 6486
= 1 6458
mulS 469 5
law 6489
refl 6480
law 6491
subst 6488 6480 6323 6490 6492
mp 6483 6487 6493
mp 6467 6482 6494
= 3563 472
imp 6496 83
all 6497
imp 6498 83
= 3586 3585
imp 6500 83
all 6501
imp 6502 83
* 3585 5
= 6473 6504
imp 6505 83
all 6506
imp 6507 83
imp 2617 6508
imp 6503 6509
= 6127 6126
imp 6511 83
all 6512
imp 6513 83
* 6126 17
+ 6515 1
* 6126 5
= 6516 6517
imp 6518 83
all 6519
imp 6520 83
imp 107 6521
imp 6514 6522
all 6523
+ 6396 1
= 6525 111
imp 6526 83
all 6527
imp 6528 83
* 6396 17
+ 6530 1
= 6531 147
imp 6532 83
all 6533
imp 6534 83
imp 107 6535
imp 6529 6536
all 6537
all 6538
spec 156 469 942
spec 6539 469 6540
spec 6524 6 6541
spec 6510 1 6542
spec 91 469 942
mp 6499 6543 6544
mp 185 6545 942
mp 6463 6495 6546
mp 6430 6457 6547
= 481 481
spec 6424 17 942
refl 481
law 6551
mp 6549 6550 6552
intro 6553
mp 6426 6548 6554
mp 6306 6421 6555
mp 6260 6300 6556
= 481 478
= 6251 1
imp 6559 6275
spec 109 481 942
spec 6560 478 6561
= 1 6242
refl 478
law 6564
subst 6563 478 471 942 6565
subst 6559 471 478 6566 942
mp 6558 6562 6567
mp 6256 6557 6568
mp 6248 6249 6569
intro 6570
mp 185 6571 2651
intro 6572
dne 6573
intro 6574
intro 6575
intro 6576
gen 6577
gen 6578
gen 6579
gen 6580
gen 6581
gen 6582
mp 491 6240 6583
intro 6584
imp 355 83
spec 209 1 942
spec 208 5 6587
imp 4935 4780
spec 205 5 942
spec 6589 1 6590
mp 199 6591 942
mp 203 6588 6592
spec 5564 1 5565
subst 355 1 5 942 2173
mp 103 6594 6595
mp 107 942 6596
intro 6597
mp 6586 6593 6598
intro 6599
gen 6600
gen 6601
mp 468 6585 6602
intro 6603
= 643 4843
imp 6605 83
all 6606
imp 6607 83
imp 6608 83
all 6609
imp 6610 83
= 1432 3861
imp 6612 83
all 6613
imp 6614 83
imp 6615 83
all 6616
imp 6617 83
spec 6616 1 942
= 445 443
spec 6606 5 942
+ 126 3568
= 1 6622
refl 443
law 6624
subst 6623 443 445 942 6625
mp 6620 6621 6626
intro 6627
mp 6608 6619 6628
intro 6629
mp 6618 942 6630
intro 6631
gen 6632
mp 448 942 6633
intro 6634
dne 6635
mp 6611 942 6636
intro 6637
gen 6638
mp 451 942 6639
intro 6640
dne 6641
intro 6642
gen 6643
gen 6644
gen 6645
mp 465 6604 6646
intro 6647
= 444 111
imp 6649 83
all 6650
imp 6651 83
+ 111 145
= 444 6653
imp 6654 83
all 6655
imp 6656 83
= 444 145
imp 6658 83
all 6659
imp 6660 83
= 565 1473
imp 6662 83
all 6663
imp 6664 83
= 565 126
imp 6666 83
all 6667
imp 6668 83
imp 6665 6669
imp 5073 6670
= 731 18
imp 6672 83
all 6673
imp 6674 83
= 731 17
imp 6676 83
all 6677
imp 6678 83
imp 6675 6679
imp 5114 6680
all 6681
spec 424 111 942
spec 6682 17 6683
spec 6671 147 6684
= 147 147
spec 6659 5 942
refl 147
law 6688
mp 6686 6687 6689
intro 6690
mp 6661 6685 6691
= 309 426
spec 6655 1 942
= 442 1
= 1 6653
refl 426
law 6697
subst 6696 426 427 942 6698
+ 0 442
= 1 6700
= 6700 1
+ 0 5339
spec 3 5339 942
= 6700 2
* 1 126
= 444 6706
spec 66 111 942
spec 6707 1 6708
refl 427
law 6710
subst 6705 309 5339 6709 6711
subst 6702 6703 5339 6704 6712
subst 6701 427 5339 6713 6711
subst 6695 5339 427 6714 6709
subst 6695 427 426 6699 6715
mp 6693 6694 6716
intro 6717
mp 6657 6692 6718
mp 6652 942 6719
intro 6720
gen 6721
mp 430 942 6722
intro 6723
dne 6724
mp 407 942 6725
intro 6726
gen 6727
mp 433 942 6728
intro 6729
dne 6730
intro 6731
gen 6732
gen 6733
mp 441 6648 6734
intro 6735
= 309 4872
imp 6737 83
all 6738
imp 6739 83
= 444 17
imp 6741 83
all 6742
imp 6743 83
= 444 18
imp 6745 83
all 6746
imp 6747 83
imp 6748 3424
imp 6744 6749
= 565 17
imp 6751 83
all 6752
imp 6753 83
= 565 18
imp 6755 83
all 6756
imp 6757 83
imp 6758 5073
imp 6754 6759
all 6760
spec 419 17 942
spec 6761 1 6762
spec 6750 5 6763
mp 415 6764 942
spec 2433 1 2434
subst 3424 8 13 6766 942
mp 6740 6765 6767
intro 6768
intro 6769
gen 6770
gen 6771
gen 6772
mp 425 6736 6773
intro 6774
= 444 596
imp 6776 83
all 6777
= 565 111
imp 6779 83
all 6780
imp 6781 83
+ 1193 1
= 6783 126
imp 6784 83
all 6785
imp 6786 83
refl 17
law 6788
subst 307 17 0 942 6789
spec 86 126 942
subst 5114 0 17 6790 6791
intro 6792
= 112 0
imp 6794 83
all 6795
imp 6796 83
spec 402 17 942
+ 0 126
= 1470 6799
imp 6800 83
all 6801
imp 6802 83
+ 0 5
= 1474 6804
imp 6805 83
all 6806
imp 6807 83
= 127 0
imp 6809 83
all 6810
imp 6811 83
imp 6808 6812
+ 5042 1
= 6814 18
imp 6815 83
all 6816
imp 6817 83
imp 6818 5490
all 6819
spec 165 17 942
spec 6820 0 6821
spec 6813 111 6822
= 6783 6799
imp 6824 83
all 6825
imp 6826 83
= 1470 1193
imp 6828 83
all 6829
imp 6830 83
= 4988 1218
imp 6832 83
all 6833
imp 6834 83
+ 1218 1
= 6836 5
imp 6837 83
all 6838
imp 6839 83
imp 6840 5000
imp 6835 6841
+ 0 111
spec 5015 596 5016
spec 6842 6843 6844
= 564 596
= 1441 1
imp 6847 5000
spec 109 564 942
spec 6848 596 6849
= 1 1193
refl 596
law 6852
subst 6851 596 564 1493 6853
mp 6846 6850 6854
mp 6831 6845 6855
= 127 6799
imp 6857 83
all 6858
imp 6859 83
= 6836 471
imp 6861 83
all 6862
imp 6863 83
imp 5030 6840
imp 6864 6865
+ 728 471
+ 6867 1
= 6868 17
imp 6869 83
all 6870
imp 6871 83
= 6868 5
imp 6873 83
all 6874
imp 6875 83
imp 107 6876
imp 6872 6877
all 6878
spec 124 596 942
spec 6879 111 6880
spec 6866 6843 6881
mp 6787 6882 942
= 111 6843
imp 3579 5030
spec 109 111 942
spec 6885 6843 6886
= 1 6799
spec 3 111 942
refl 6843
law 6890
subst 6888 6843 111 6889 6891
mp 6884 6887 6892
mp 6860 6883 6893
mp 6827 6856 6894
mp 6803 6823 6895
mp 6797 6798 6896
mp 264 6793 6897
intro 6898
= 3574 126
imp 6900 83
all 6901
imp 6902 83
= 6783 562
imp 6904 83
all 6905
imp 6906 83
= 6836 1418
imp 6908 83
all 6909
imp 6910 83
+ 1418 1
= 6912 5
imp 6913 83
all 6914
imp 6915 83
imp 6916 6840
imp 6911 6917
spec 6879 444 6880
spec 6918 111 6919
= 596 444
= 1193 1
imp 6922 6840
spec 109 596 942
spec 6923 444 6924
= 1 562
refl 444
law 6927
subst 6926 444 596 942 6928
mp 6921 6925 6929
mp 6907 6920 6930
= 5595 126
imp 6932 83
all 6933
imp 6934 83
= 3574 3568
imp 6936 83
all 6937
imp 6938 83
= 6912 3591
imp 6940 83
all 6941
imp 6942 83
+ 3591 1
= 6944 5
imp 6945 83
all 6946
imp 6947 83
imp 6948 6916
imp 6943 6949
+ 1671 1
= 6951 17
imp 6952 83
all 6953
imp 6954 83
= 6951 5
imp 6956 83
all 6957
imp 6958 83
imp 107 6959
imp 6955 6960
all 6961
spec 124 444 942
spec 6962 442 6963
spec 6950 111 6964
= 4394 728
imp 6966 83
all 6967
imp 6968 83
= 6912 729
imp 6970 83
all 6971
imp 6972 83
imp 107 6973
imp 6969 6974
= 4640 1406
imp 6976 83
all 6977
imp 6978 83
+ 4353 1
= 6980 1407
imp 6981 83
all 6982
imp 6983 83
imp 107 6984
imp 6979 6985
all 6986
= 4695 111
imp 6988 83
all 6989
imp 6990 83
+ 4350 1
= 6992 147
imp 6993 83
all 6994
imp 6995 83
imp 107 6996
imp 6991 6997
all 6998
all 6999
spec 156 126 942
spec 7000 126 7001
spec 6987 1 7002
spec 6975 5 7003
spec 91 126 942
mp 5040 7004 7005
mp 203 7006 6592
mp 6939 6965 7007
= 442 111
= 3568 1
imp 7010 6948
spec 109 442 942
spec 7011 111 7012
mp 7009 7013 942
mp 6935 7008 7014
mp 6903 6931 7015
mp 6787 6899 7016
mp 6782 942 7017
intro 7018
= 731 126
imp 7020 83
all 7021
imp 7022 83
spec 7021 1 942
= 4843 1193
= 1491 1463
= 729 126
imp 7026 7027
+ 1 4353
= 7029 13
= 4353 5
imp 7030 7031
all 7032
spec 46 565 942
spec 7033 111 7034
spec 7028 126 7035
= 730 1
+ 3568 565
+ 3591 729
= 7039 1
* 471 25
* 728 134
= 7042 1
= 7042 731
refl 7041
law 7045
subst 7044 25 5 942 7046
subst 7043 562 1193 942 7047
= 1 7042
* 728 112
+ 3591 731
= 7050 7051
* 1406 8
+ 1407 1409
= 7053 7054
all 7055
spec 74 471 942
spec 7056 17 7057
spec 7052 1 7058
subst 7049 7041 7038 7059 7046
subst 7040 7041 1193 7048 7060
= 730 1491
= 1 3591
refl 3568
law 7064
subst 7063 3568 126 942 7065
refl 4843
law 7067
subst 7062 126 3568 7066 7068
subst 7037 7038 1193 7061 7069
mp 7025 7036 7070
mp 6779 7024 7071
intro 7072
mp 7023 942 7073
intro 7074
gen 7075
mp 106 942 7076
intro 7077
dne 7078
mp 6782 942 7079
intro 7080
mp 199 7019 7081
intro 7082
dne 7083
mp 6782 942 7084
intro 7085
gen 7086
mp 6778 942 7087
intro 7088
dne 7089
mp 6744 942 7090
intro 7091
gen 7092
mp 406 942 7093
intro 7094
dne 7095
intro 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 420 6775 7101
intro 7102
spec 213 1 942
spec 212 0 7104
mp 401 7105 942
mp 96 7106 5505
intro 7107
gen 7108
mp 403 7103 7109
intro 7110
spec 1768 1 942
subst 327 5 383 942 2197
= 2540 1
= 2543 1
+ 1 55
= 2546 8
spec 56 1 942
refl 7116
law 7119
subst 7117 55 1 7118 7120
+ 1 2377
= 2543 7122
refl 2417
law 7124
subst 7123 55 1 7118 7125
subst 7115 7116 383 7121 7126
spec 2418 1 2424
subst 7114 2417 383 7127 7128
= 843 64
subst 7130 353 2330 2476 2734
subst 2654 2416 383 7129 7131
subst 2654 383 5 7113 7132
mp 388 7112 7133
intro 7134
mp 1770 942 7135
intro 7136
gen 7137
mp 386 942 7138
intro 7139
dne 7140
intro 7141
mp 392 942 7142
spec 879 1 942
subst 2732 365 5 942 2734
subst 513 365 383 7132 7145
mp 384 7144 7146
intro 7147
mp 881 942 7148
intro 7149
gen 7150
mp 390 942 7151
intro 7152
dne 7153
intro 7154
mp 393 7143 7155
intro 7156
gen 7157
mp 397 7111 7158
intro 7159
= 8 51
imp 7161 83
all 7162
imp 7163 83
spec 212 51 7104
spec 351 1 942
spec 350 51 7166
mp 374 942 942
intro 7168
intro 7169
mp 376 942 7170
intro 7171
dne 7172
spec 225 51 942
mp 360 7173 7174
mp 364 942 942
intro 7176
intro 7177
mp 372 7175 7178
intro 7179
dne 7180
mp 364 7167 7181
mp 7164 7165 7182
mp 219 7183 5510
intro 7184
intro 7185
gen 7186
gen 7187
mp 382 7160 7188
intro 7189
+ 2436 1
= 7191 2432
imp 7192 83
all 7193
imp 7194 83
= 1474 18
imp 7196 83
all 7197
imp 7198 83
imp 7199 4965
all 7200
spec 165 5 942
spec 7201 1 7202
spec 163 51 7203
= 168 2432
imp 7205 83
all 7206
imp 7207 83
= 7191 167
imp 7209 83
all 7210
imp 7211 83
+ 111 51
+ 7213 1
= 7214 227
imp 7215 83
all 7216
imp 7217 83
= 7214 5
imp 7219 83
all 7220
imp 7221 83
imp 2617 7222
imp 7218 7223
+ 126 51
+ 7225 1
= 7226 17
imp 7227 83
all 7228
imp 7229 83
= 7226 5
imp 7231 83
all 7232
imp 7233 83
imp 107 7234
imp 7230 7235
all 7236
spec 124 2432 942
spec 7237 6 7238
spec 7224 2537 7239
= 2432 6
imp 2438 7222
spec 109 2432 942
spec 7242 6 7243
= 1 167
refl 6
law 7246
subst 7245 6 2331 2455 7247
subst 2438 2331 6 7248 2435
mp 7241 7244 7249
mp 7212 7240 7250
= 7 2432
imp 7252 83
all 7253
imp 7254 83
imp 185 2617
imp 6033 7256
spec 4820 192 4821
spec 7257 2537 7258
mp 172 7259 942
= 192 2537
= 6 1
imp 7262 185
spec 109 192 942
spec 7263 2537 7264
= 1 2432
spec 15 1 942
spec 14 51 7267
refl 2537
law 7269
subst 7266 2537 215 7268 7270
= 2432 1
s 3518
= 2440 192
add0 1
law 7275
refl 7273
law 7277
subst 7274 3518 1 7276 7278
addS 1 0
law 7280
subst 7272 7273 192 7279 7281
subst 7266 2537 192 7282 7270
subst 7262 2537 215 7268 7283
subst 7262 215 2537 7271 7284
mp 7261 7265 7285
mp 7255 7260 7286
mp 7208 7251 7287
mp 7195 7204 7288
intro 7289
gen 7290
gen 7291
mp 352 7190 7292
intro 7293
= 250 126
imp 7295 83
imp 249 7296
imp 7297 83
imp 7298 83
all 7299
imp 7300 83
imp 7301 83
all 7302
imp 7303 83
imp 219 7304
spec 262 5 942
spec 7305 1 7306
mp 219 7307 5510
imp 321 83
all 7309
imp 7310 83
imp 5690 83
all 7312
imp 7313 83
spec 7312 1 942
imp 280 5690
imp 511 5716
all 7317
imp 5810 5743
all 7319
all 7320
spec 325 111 942
spec 7321 17 7322
spec 7318 5 7323
spec 7316 1 7324
mp 254 7325 942
mp 321 7315 7326
intro 7327
mp 7314 942 7328
intro 7329
gen 7330
mp 256 942 7331
intro 7332
dne 7333
mp 7311 942 7334
intro 7335
gen 7336
mp 259 7308 7337
intro 7338
dne 7339
mp 347 942 7340
intro 7341
= 5 5
imp 190 7343
+ 59 17
= 7345 17
imp 7346 83
all 7347
imp 7348 83
imp 7349 83
imp 185 7350
imp 7351 83
imp 219 7352
imp 7353 83
imp 7344 7354
imp 7355 83
spec 345 5 942
intro 2197
mp 7344 942 7358
spec 2839 1 2840
mp 219 7360 942
mp 2837 7361 5155
intro 7362
dne 7363
intro 7364
mp 7353 7359 7365
intro 7366
mp 7356 7357 7367
intro 7368
mp 347 942 7369
intro 7370
mp 191 7342 7371
intro 7372
dne 7373
gen 7374
gen 7375
mp 349 7294 7376
intro 7377
spec 2839 17 2840
= 215 167
imp 7380 83
all 7381
imp 7382 83
imp 185 219
imp 7383 7384
spec 3067 192 3068
spec 7385 17 7386
spec 3075 1 3076
mp 96 7388 5505
mp 225 7387 7389
mp 249 942 942
intro 7391
intro 7392
mp 253 942 7393
intro 7394
dne 7395
mp 249 7390 7396
mp 270 7379 7397
mp 3780 7398 6790
intro 7399
dne 7400
intro 7401
mp 308 942 7402
mp 249 942 7396
spec 312 5 942
mp 253 942 5825
intro 7406
dne 7407
mp 251 7405 7408
intro 7409
mp 314 7404 7410
intro 7411
intro 7412
mp 318 7403 7413
intro 7414
intro 7415
gen 7416
gen 7417
gen 7418
gen 7419
mp 326 7378 7420
intro 7421
imp 5629 83
imp 511 83
all 7424
imp 7425 83
imp 3181 7426
imp 7427 83
imp 3177 7428
imp 7429 83
imp 7430 83
all 7431
imp 7432 83
spec 7431 5 942
imp 280 5800
imp 511 5704
all 7436
imp 5810 5730
all 7438
all 7439
spec 291 111 942
spec 7440 17 7441
spec 7437 5 7442
spec 7435 1 7443
mp 254 7444 942
mp 287 7434 7445
intro 7446
mp 7433 942 7447
intro 7448
gen 7449
mp 256 942 7450
intro 7451
dne 7452
mp 7423 942 7453
intro 7454
gen 7455
mp 259 7308 7456
intro 7457
dne 7458
mp 304 942 7459
intro 7460
imp 190 3453
+ 3508 1
= 7463 17
imp 7464 83
imp 332 7465
imp 7466 83
imp 7467 83
all 7468
imp 7469 83
imp 219 7470
imp 7471 83
imp 7462 7472
imp 7473 83
spec 302 0 942
mp 7462 942 3505
mp 7471 7476 7365
intro 7477
mp 7474 7475 7478
intro 7479
mp 304 942 7480
intro 7481
mp 191 7461 7482
intro 7483
dne 7484
gen 7485
gen 7486
mp 306 7422 7487
intro 7488
mp 266 942 7402
spec 281 1 942
mp 254 7491 942
intro 7492
intro 7493
mp 284 7490 7494
intro 7495
intro 7496
gen 7497
gen 7498
gen 7499
gen 7500
mp 292 7489 7501
intro 7502
spec 220 1 942
mp 219 7504 942
imp 5623 83
all 7506
imp 7507 83
imp 5635 83
all 7509
imp 7510 83
subst 327 5 192 942 2197
= 7 167
imp 7513 83
all 7514
imp 7515 83
+ 6053 5
= 7517 126
imp 7518 83
all 7519
imp 7520 83
imp 7521 83
imp 7516 7522
imp 7523 83
imp 7524 83
all 7525
spec 244 1 942
spec 243 17 7527
= 7 469
imp 7529 83
all 7530
imp 7531 83
+ 6064 1
= 7533 471
imp 7534 83
imp 7532 7535
imp 7536 83
imp 7537 83
all 7538
imp 7539 83
imp 7540 83
all 7541
imp 7542 83
= 7 472
imp 7544 83
all 7545
imp 7546 83
+ 477 1
= 7548 728
imp 7549 83
imp 7547 7550
imp 7551 83
imp 7552 83
all 7553
imp 7554 83
imp 7555 83
all 7556
imp 7557 83
spec 7556 1 942
= 168 227
imp 7560 83
all 7561
imp 7562 83
imp 7563 7519
imp 7564 83
spec 7538 5 942
mp 7563 942 942
mp 7518 7567 942
intro 7568
mp 7565 7566 7569
intro 7570
mp 7540 7559 7571
intro 7572
mp 7558 942 7573
intro 7574
gen 7575
mp 7520 942 7576
intro 7577
dne 7578
intro 7579
mp 7521 942 942
intro 7581
intro 7582
mp 7523 942 7583
intro 7584
dne 7585
mp 7521 7580 7586
intro 7587
mp 7516 942 942
intro 7589
intro 7590
mp 7523 942 7591
intro 7592
dne 7593
mp 7516 7588 7594
intro 7595
mp 7524 7596 942
mp 7543 942 7597
intro 7598
gen 7599
mp 7526 7528 7600
intro 7601
dne 7602
subst 7511 192 5 7512 7603
mp 7508 942 7604
intro 7605
gen 7606
mp 195 7505 7607
intro 7608
dne 7609
intro 7610
gen 7611
gen 7612
mp 263 7503 7613
intro 7614
= 233 167
imp 7616 83
all 7617
imp 7618 83
imp 7619 83
imp 231 7620
imp 7621 83
imp 7622 83
all 7623
imp 7624 83
imp 243 7625
all 7626
= 7517 0
imp 7628 83
all 7629
imp 7630 83
imp 7631 83
imp 7516 7632
imp 7633 83
imp 7634 83
all 7635
imp 7636 83
ind 243
+ 58 0
= 7639 0
imp 7640 83
all 7641
imp 7642 83
imp 7643 83
imp 225 7644
imp 7645 83
spec 7635 0 942
spec 225 1 942
mp 225 942 7648
* 192 0
+ 7650 0
= 7651 0
spec 7641 0 942
* 6 0
+ 7654 0
= 7655 1
mul0 192
law 7657
add0 7650
law 7659
subst 7656 7650 0 7658 7660
mp 7652 7653 7661
intro 7662
mp 7643 7649 7663
intro 7664
mp 7646 7647 7665
intro 7666
mp 7637 7638 7667
+ 480 5
= 7669 227
imp 7670 83
all 7671
imp 7672 83
imp 7673 83
imp 7532 7674
imp 7675 83
imp 7676 83
all 7677
imp 7678 83
mp 237 942 942
intro 7680
intro 7681
mp 239 942 7682
intro 7683
dne 7684
* 472 1
+ 7686 5
= 7687 469
imp 7688 83
all 7689
imp 7690 83
imp 7691 83
imp 7547 7692
imp 7693 83
imp 7694 83
all 7695
imp 7696 83
= 6 227
imp 7698 83
s 167
+ 7700 1
= 7701 469
imp 7702 83
all 7703
imp 7704 83
+ 480 167
= 7706 227
imp 7707 83
all 7708
imp 7709 83
imp 7710 83
imp 7705 7711
imp 7712 83
spec 7695 6 942
= 168 469
imp 7715 83
all 7716
imp 7717 83
imp 2431 83
s 227
+ 7720 1
= 7721 5
imp 7722 83
all 7723
imp 7724 83
imp 7719 7725
imp 2617 7726
spec 209 6 942
spec 7727 227 7728
mp 7718 7729 942
mp 7699 7730 942
mp 7705 942 7731
+ 232 6
= 7733 167
spec 7708 1 942
+ 477 167
= 7736 1
s 233
+ 477 17
s 7739
= 7740 192
refl 7738
law 7742
subst 7741 233 17 942 7743
addS 232 5
law 7745
subst 7737 7738 167 7744 7746
mp 7734 7735 7747
intro 7748
mp 7710 7732 7749
intro 7750
mp 7713 7714 7751
intro 7752
mp 7697 942 7753
intro 7754
+ 480 0
= 7756 227
imp 7757 83
all 7758
imp 7759 83
imp 7760 83
imp 3058 7761
imp 7762 83
spec 7695 0 942
spec 225 111 942
mp 3058 942 7765
* 227 192
+ 7767 0
= 7768 167
spec 7758 192 942
+ 6480 0
= 7771 1
+ 232 227
= 6323 1
+ 64 1
+ 64 167
= 7775 7776
= 1 469
subst 7245 6 227 942 7247
refl 227
law 7780
subst 7778 227 6 7779 7781
+ 58 6
refl 7783
law 7784
subst 7777 6 227 7782 7785
subst 7774 7733 167 7747 7786
mulS 227 1
law 7788
add0 7767
law 7790
subst 7772 7767 7773 7789 7791
subst 7772 7773 167 7787 7792
mp 7769 7770 7793
intro 7794
mp 7760 7766 7795
intro 7796
mp 7763 7764 7797
intro 7798
mp 7697 942 7799
intro 7800
mp 7699 7755 7801
intro 7802
dne 7803
mp 7697 942 7804
intro 7805
gen 7806
mp 236 7685 7807
intro 7808
dne 7809
intro 7810
mp 231 942 942
intro 7812
intro 7813
mp 239 942 7814
intro 7815
dne 7816
mp 231 7811 7817
mp 7679 942 7818
intro 7819
gen 7820
mp 242 942 7821
intro 7822
dne 7823
intro 7824
gen 7825
mp 7627 7668 7826
gen 7827
mp 245 7615 7828
intro 7829
gen 7389
mp 226 7830 7831
intro 7832
spec 197 1 942
mp 191 7834 7363
intro 7835
gen 7836
mp 221 7833 7837
intro 7838
spec 4820 1 4821
spec 4874 5 7840
imp 514 2617
imp 120 7842
spec 209 5 942
spec 7843 1 7844
mp 107 7845 942
mp 186 7846 942
mp 185 7841 7847
mp 203 7848 942
mp 4899 4900 7849
intro 7850
dne 7851
intro 7852
intro 7853
gen 7854
gen 7855
mp 214 7839 7856
intro 7857
mp 191 7834 942
= 470 111
imp 7860 83
all 7861
imp 7862 83
spec 7861 1 942
+ 469 5
= 7865 1
= 1 132
refl 134
law 7868
subst 7867 134 17 942 7869
subst 307 17 134 7870 6789
= 7865 127
+ 51 1523
+ 111 192
+ 126 6
= 1 7875
= 7875 1
+ 111 215
+ 126 2331
= 7879 1
+ 51 112
+ 51 1473
= 7882 215
spec 1464 1 1465
refl 7881
law 7885
subst 7883 112 1523 7884 7886
+ 126 215
+ 51 127
= 7888 7889
+ 471 8
+ 5 1554
= 7891 7892
all 7893
spec 34 111 942
spec 7894 51 7895
spec 7890 1 7896
subst 7880 7881 7873 7887 7897
= 7875 127
refl 7874
law 7900
subst 7899 192 215 7284 7901
subst 7877 7878 7873 7898 7902
subst 7876 7874 7873 7903 7901
+ 51 111
+ 7905 1
+ 51 126
+ 7907 5
= 7908 1
+ 7907 1
= 7910 7889
spec 2362 111 2363
spec 7911 1 7912
subst 7909 7881 7873 7887 7913
= 7865 13
= 469 1
spec 1464 51 1465
= 1 7225
= 7225 1
s 4239
s 5282
= 7921 192
refl 7920
law 7923
subst 7922 4239 111 4241 7924
addS 111 0
law 7926
subst 7919 7920 227 7925 7927
refl 7213
law 7929
subst 7918 7213 227 7928 7930
subst 7916 7213 7905 7917 7931
refl 492
law 7933
subst 7915 227 7905 7932 7934
subst 7866 7906 7873 7914 7935
subst 7866 7873 7874 7904 7936
subst 7872 192 5 7512 7937
subst 7866 134 17 7871 7938
mp 2923 7864 7939
intro 7940
mp 7863 942 7941
intro 7942
gen 7943
mp 195 7859 7944
intro 7945
dne 7946
mp 2926 942 7947
intro 7948
= 111 112
subst 7950 0 1 5155 5161
subst 5147 25 5 942 7951
mp 37 942 7952
intro 7953
dne 7954
mp 2926 942 7955
intro 7956
mp 191 7949 7957
intro 7958
dne 7959
mp 2926 942 7960
intro 7961
gen 7962
mp 106 942 7963
intro 7964
dne 7965
intro 7966
intro 7967
gen 7968
gen 7969
mp 210 7858 7970
intro 7971
imp 185 83
= 8 167
imp 7974 83
all 7975
imp 7976 83
imp 7973 7977
all 7978
imp 205 7979
all 7980
imp 96 83
imp 7982 401
all 7983
ind 205
mp 96 942 5505
intro 7986
dne 7987
intro 7988
gen 7989
mp 7984 7985 7990
= 25 227
imp 7992 83
all 7993
imp 7994 83
= 8 469
imp 7996 83
all 7997
imp 7998 83
spec 174 1 942
spec 173 17 8000
imp 4811 83
imp 8002 6042
spec 8003 1 942
imp 4811 6001
spec 174 17 942
spec 8005 1 8006
mp 120 8007 942
subst 3062 192 5 7512 8008
mp 2926 942 8009
intro 8010
mp 4935 8004 8011
mp 4780 8001 8012
subst 7999 192 5 7512 8013
mp 7995 942 8014
intro 8015
gen 8016
mp 195 7859 8017
intro 8018
dne 8019
mp 7977 942 8020
intro 8021
= 8 227
imp 8023 83
all 8024
imp 8025 83
spec 96 6 942
subst 8026 0 1 5155 8027
mp 7977 942 8028
intro 8029
mp 191 8022 8030
intro 8031
dne 8032
intro 8033
gen 8034
intro 8035
gen 8036
mp 7981 7991 8037
mp 206 7972 8038
intro 8039
= 192 0
imp 8041 83
= 6 192
imp 8043 83
all 8044
imp 8045 83
imp 8042 8046
imp 197 8047
all 8048
imp 3453 83
= 0 192
imp 8051 83
all 8052
imp 8053 83
imp 8050 8054
ind 197
mp 3453 942 3504
intro 8057
dne 8058
intro 8059
mp 8055 8056 8060
= 192 192
spec 8044 1 942
refl 192
law 8064
mp 8062 8063 8065
intro 8066
intro 8067
intro 8068
gen 8069
mp 8049 8061 8070
mp 198 8040 8071
intro 8072
mp 185 7841 942
spec 109 1 942
spec 108 5 8075
mp 355 8076 4210
mp 203 8074 8077
mp 4899 4900 8078
intro 8079
intro 8080
gen 8081
gen 8082
mp 189 8073 8083
intro 8084
nz 1
law 8086
+ 5 192
= 8088 2439
+ 1 6
= 8090 3518
= 6 0
imp 8091 8092
+ 1 167
= 8094 13
= 167 5
imp 8095 8096
all 8097
spec 46 192 942
spec 8098 0 8099
spec 8093 5 8100
+ 17 6
= 8102 1
+ 167 5
= 8104 1
subst 8105 5 2439 5253 942
+ 51 13
= 1 8104
+ 2333 5
= 8109 1
+ 51 18
= 8111 215
refl 2360
law 8113
subst 8112 8 13 6766 8114
spec 2358 1 2364
subst 8110 2360 8107 8115 8116
= 8104 13
refl 7
law 8119
subst 8118 6 2331 2455 8120
subst 8105 2359 8107 8117 8121
subst 8108 7 8107 8122 8120
+ 5 215
+ 17 2331
= 8125 1
spec 2346 1 2352
subst 8126 2360 8107 8115 8127
= 8102 25
refl 8088
law 8130
subst 8129 192 215 7284 8131
subst 8103 8124 8107 8128 8132
subst 8103 8107 7 8123 8133
subst 8103 7 2439 8106 8134
mp 8089 8101 8135
mp 8041 8087 8136
mp 83 942 8137
intro 8138
gen 8139
mp 178 942 8140
intro 8141
dne 8142
intro 8143
gen 8144
mp 181 8085 8145
intro 8146
spec 6031 1 942
+ 227 5
= 8149 192
subst 327 5 25 5133 2197
= 8149 1
+ 51 42
s 25
s 134
= 1 8155
= 8155 1
+ 42 51
+ 623 51
= 8159 1
+ 1 2333
= 8124 2360
spec 34 1 942
spec 33 51 8163
spec 8162 17 8164
+ 1 2436
+ 5 7213
= 8167 8
spec 4439 51 4440
refl 8166
law 8170
subst 8168 2436 2333 8169 8171
= 4901 2348
spec 23 1 942
spec 22 17 8174
spec 8173 51 8175
subst 8160 8166 8161 8172 8176
subst 8160 8161 8153 8165 8177
s 42
= 1 8159
+ 42 0
s 8181
+ 623 0
s 8183
= 8184 192
add0 42
law 8186
refl 8182
law 8188
subst 8185 8181 42 8187 8189
addS 42 0
law 8191
subst 8160 8182 8179 8190 8192
refl 8158
law 8194
subst 8180 8158 8179 8193 8195
= 8155 192
refl 8154
law 8198
subst 8197 25 42 4441 8199
subst 8157 8179 8158 8196 8200
subst 8157 8158 8153 8178 8201
subst 8156 8154 8153 8202 8199
+ 7905 5
= 8204 1
+ 51 134
= 8206 215
refl 2345
law 8208
subst 8207 25 42 4441 8209
= 7906 7881
spec 2362 17 2363
spec 8211 1 8212
subst 8205 2345 8153 8210 8213
= 8149 13
= 227 1
= 1 7213
= 7213 1
= 7920 192
refl 2442
law 8220
subst 8219 2441 17 4230 8221
addS 17 0
law 8223
subst 8218 2442 167 8222 8224
refl 2436
law 8226
subst 8217 2436 167 8225 8227
subst 8216 2436 2333 8169 8228
refl 168
law 8230
subst 8215 167 2333 8229 8231
subst 8152 2357 8153 8214 8232
subst 8152 8153 8154 8203 8233
subst 8150 25 5 8151 8234
mp 169 8148 8235
intro 8236
mp 6033 942 8237
intro 8238
gen 8239
mp 106 942 8240
intro 8241
dne 8242
intro 8243
gen 8244
gen 8245
mp 175 8147 8246
intro 8247
spec 129 1 942
+ 112 5
= 8250 18
= 1474 112
= 1473 111
imp 8252 8253
= 5041 8
= 1152 5
imp 8255 8256
all 8257
spec 40 112 942
spec 8258 17 8259
spec 8254 5 8260
+ 1473 17
= 8262 1
+ 1 623
+ 132 5
= 1 8265
= 8265 1
+ 561 5
= 8268 1
+ 5 1523
spec 2350 1 2351
spec 32 111 8271
+ 17 1473
= 8273 25
refl 2348
law 8275
subst 8274 112 1523 7884 8276
+ 17 127
= 4910 8278
spec 2503 111 2504
spec 8279 1 8280
subst 8269 2348 8270 8277 8281
subst 8269 8270 8264 8272 8282
= 8265 13
refl 158
law 8285
subst 8284 134 623 4730 8286
subst 8267 4901 8264 8283 8287
subst 8266 158 8264 8288 8286
+ 1523 5
+ 4785 17
= 8291 1
+ 1 134
+ 5 132
= 8294 8
refl 8293
law 8296
subst 8295 134 623 4730 8297
+ 4785 1
= 8299 1452
spec 22 111 8174
spec 8300 5 8301
subst 8292 8293 8264 8298 8302
= 8262 42
refl 8250
law 8305
subst 8304 112 1523 7884 8306
subst 8263 8290 8264 8303 8307
subst 8263 8264 158 8289 8308
subst 8263 158 18 942 8309
mp 8251 8261 8310
mp 113 8249 8311
intro 8312
mp 131 942 8313
intro 8314
gen 8315
mp 161 942 8316
intro 8317
dne 8318
intro 8319
gen 8320
gen 8321
gen 8322
mp 166 8248 8323
intro 8324
* 471 111
+ 8326 1
= 8327 145
imp 8328 83
all 8329
imp 8330 83
* 728 126
+ 8332 1
= 8333 8326
imp 8334 83
all 8335
imp 8336 83
* 5 111
+ 8338 444
+ 8326 8339
= 8340 145
spec 8335 8339 942
* 17 126
+ 8343 64
+ 8332 8344
= 8345 5339
= 1 5054
refl 5042
law 8348
subst 8347 5042 126 942 8349
subst 2147 126 5042 8350 6161
* 5054 5
+ 8343 8352
+ 8332 8353
* 5054 1
= 8354 8355
= 1 1473
refl 112
law 8358
subst 8357 112 17 942 8359
subst 307 17 112 8360 6789
= 8354 1
* 111 471
+ 8338 8363
+ 1435 8364
+ 64 8365
* 5042 112
* 5054 1473
= 1 8368
= 8368 1
* 4792 1523
+ 17 728
* 8372 4785
= 8373 1
+ 64 8338
+ 1435 8363
+ 8375 8376
* 5 17
+ 8378 8343
* 126 728
+ 1442 8380
+ 8379 8381
= 8382 1
+ 8338 8376
+ 64 8384
+ 8343 8381
+ 8378 8386
+ 8378 1
= 8387 8388
+ 8343 1447
+ 8343 1
+ 1442 8391
= 8390 8392
+ 8363 8
+ 8363 1
+ 5 8395
= 8394 8396
all 8397
spec 34 8338 942
spec 8398 1435 8399
spec 8393 8363 8400
refl 8385
law 8402
subst 8389 8384 8365 8401 8403
+ 8379 1
+ 8378 8391
= 8405 8406
* 17 111
+ 8408 5
+ 8409 1
+ 8408 8
= 8410 8411
all 8412
spec 23 64 942
spec 8413 8338 8414
spec 8407 8376 8415
subst 8383 8385 8366 8404 8416
* 5 1523
* 471 1523
+ 8418 8419
* 17 4785
* 728 4785
+ 8421 8422
= 8423 1
+ 8375 8419
+ 8379 8422
= 8426 8405
= 8422 1
+ 565 8326
+ 729 8332
= 8430 1
+ 1435 8326
+ 1442 8332
= 8433 1447
spec 1485 111 1486
refl 8432
law 8436
subst 8434 8326 8363 8435 8437
+ 1 8332
= 8430 8439
refl 8429
law 8441
subst 8440 565 1435 1487 8442
subst 8431 8432 8376 8438 8443
* 728 8
+ 729 731
= 8445 8446
spec 7056 1 7057
spec 8447 111 8448
subst 8428 8429 8376 8444 8449
refl 8425
law 8451
subst 8427 8419 8376 8450 8452
+ 1 8422
= 8423 8454
= 8421 1
+ 59 8338
+ 69 8343
+ 1 8343
= 8458 8459
= 70 2559
spec 66 5 942
spec 8461 1 8462
refl 8457
law 8464
subst 8460 59 64 8463 8465
* 111 8
+ 147 309
= 8467 8468
all 8469
spec 74 5 942
spec 8470 1 8471
spec 72 111 8472
subst 8456 8457 8375 8466 8473
refl 8420
law 8475
subst 8455 8418 8375 8474 8476
subst 8424 8425 8377 8453 8477
* 8372 1
+ 70 731
= 8479 8480
* 134 1
+ 309 59
= 8482 8483
all 8484
spec 80 5 942
spec 8485 471 8486
spec 8481 1523 8487
subst 8374 8420 8377 8478 8488
subst 8374 8377 8366 8417 8489
* 4792 112
* 8372 1473
= 8492 8479
refl 8491
law 8494
subst 8493 112 1523 7884 8495
* 1 1473
= 8368 8497
spec 4511 5 4512
refl 8367
law 8500
subst 8498 5042 4792 8499 8501
subst 8370 8491 8371 8496 8502
subst 8370 8371 8366 8490 8503
subst 8369 8367 8366 8504 8501
+ 1435 8338
+ 64 8506
+ 8363 8507
+ 1442 8343
+ 8378 8509
+ 8380 8510
= 8511 1
+ 8363 8506
+ 64 8513
+ 8380 8509
+ 8378 8515
= 8516 8388
= 8515 1
+ 8363 8338
+ 1435 8519
+ 8380 8343
+ 1442 8521
= 8522 1447
+ 8380 1
+ 1 8380
= 8524 8525
spec 15 8363 942
spec 8526 8338 8527
refl 8520
law 8529
subst 8523 8519 8364 8528 8530
+ 8380 1447
+ 1442 8524
= 8532 8533
* 471 1406
+ 8535 8
+ 8535 1
+ 5 8537
= 8536 8538
all 8539
spec 34 8363 942
spec 8540 1435 8541
spec 8534 8338 8542
subst 8518 8520 8365 8531 8543
refl 8514
law 8545
subst 8517 8513 8365 8544 8546
+ 8380 8388
+ 8378 8524
= 8548 8549
spec 8540 64 8541
spec 8550 8506 8551
subst 8512 8514 8366 8547 8552
* 5042 1
+ 8338 8554
+ 8363 8555
+ 8380 8353
= 8557 8524
= 8353 1
+ 64 1435
+ 8338 8560
+ 8378 1442
+ 8343 8562
= 8563 1
+ 8338 1435
+ 64 8565
+ 8343 1442
+ 8378 8567
= 8568 8388
= 8391 8459
spec 15 8338 942
spec 8570 1435 8571
refl 8566
law 8573
subst 8569 8565 8506 8572 8574
+ 8343 8388
= 8576 8406
spec 8398 64 8399
spec 8577 1435 8578
subst 8564 8566 8507 8575 8579
= 8353 8391
= 8352 1
* 4792 1
* 8372 5
= 8584 1
+ 59 565
+ 69 729
= 8587 1
+ 64 565
+ 8378 729
= 8590 8388
refl 8589
law 8592
subst 8591 565 1435 1487 8593
= 8587 1491
refl 8586
law 8596
subst 8595 59 64 8463 8597
subst 8588 8589 8560 8594 8598
spec 8481 1 8487
subst 8585 8586 8560 8599 8600
= 8352 64
refl 8554
law 8603
subst 8602 5042 4792 8499 8604
subst 8582 8583 8560 8601 8605
refl 8555
law 8607
subst 8581 8554 8560 8606 8608
subst 8559 8561 8507 8580 8609
refl 8556
law 8611
subst 8558 8555 8507 8610 8612
+ 1 8353
= 8354 8614
+ 8326 8555
refl 8616
law 8617
subst 8615 8326 8363 8435 8618
subst 8362 8556 8508 8613 8619
subst 8362 8508 8366 8553 8620
subst 8362 8366 8367 8505 8621
subst 8356 112 17 8361 8622
subst 8346 5042 126 8351 8623
mp 8341 8342 8624
intro 8625
mp 8337 942 8626
intro 8627
gen 8628
mp 115 942 8629
intro 8630
dne 8631
mp 8331 942 8632
intro 8633
gen 8634
mp 130 942 8635
intro 8636
dne 8637
intro 8638
intro 8639
gen 8640
gen 8641
gen 8642
gen 8643
mp 157 8325 8644
intro 8645
+ 1395 1
= 8647 132
imp 8648 83
all 8649
imp 8650 83
+ 1405 1
= 8652 1395
imp 8653 83
all 8654
imp 8655 83
+ 1395 8
= 8657 132
spec 8654 8 942
+ 1405 18
= 8660 1523
= 8660 5055
= 8660 1
+ 5 1588
+ 1 8664
+ 5042 112
+ 5054 1473
= 1 8667
= 8667 1
+ 4792 1523
+ 8372 4785
= 8671 1
+ 1 1588
+ 5 8673
spec 32 1588 8271
+ 471 1523
+ 5 8676
+ 728 4785
+ 17 8678
= 8679 25
= 8678 1
+ 1 1395
+ 5 1405
= 8683 8
spec 4511 111 4512
refl 8682
law 8686
subst 8684 1395 1588 8685 8687
+ 1406 8
+ 5 4640
= 8689 8690
all 8691
spec 34 471 942
spec 8692 1 8693
spec 4396 111 8694
subst 8681 8682 8673 8688 8695
refl 8677
law 8697
subst 8680 8676 8673 8696 8698
+ 8372 1
+ 17 4394
= 8700 8701
spec 2503 471 2504
spec 8702 1523 8703
subst 8672 8677 8674 8699 8704
subst 8672 8674 8665 8675 8705
+ 4792 112
+ 8372 1473
= 8708 8700
refl 8707
law 8710
subst 8709 112 1523 7884 8711
+ 1 1473
= 8667 8713
refl 8666
law 8715
subst 8714 5042 4792 8499 8716
subst 8669 8707 8670 8712 8717
subst 8669 8670 8665 8706 8718
subst 8668 8666 8665 8719 8716
+ 1588 13
+ 5386 4872
= 8722 1
+ 1 4792
+ 111 8724
+ 5 8372
+ 126 8726
= 8727 1
+ 111 4792
+ 1 8729
+ 126 8372
+ 5 8731
= 8732 8
+ 126 25
= 8734 8278
spec 7894 5 7895
spec 8735 471 8736
refl 8730
law 8738
subst 8733 8729 8664 8737 8739
spec 7894 1 7895
spec 1453 4792 8741
subst 8728 8730 8665 8740 8742
+ 471 13
+ 111 8744
+ 728 4872
+ 126 8746
= 8747 127
= 8746 1
+ 1 5042
+ 5 5054
= 8751 8
refl 8750
law 8753
subst 8752 5042 4792 8499 8754
spec 4396 5 8694
subst 8749 8750 8724 8755 8756
refl 8745
law 8758
subst 8748 8744 8724 8757 8759
+ 5386 1
+ 126 4394
= 8761 8762
= 6814 7891
all 8764
spec 23 111 942
spec 8765 471 8766
spec 8763 13 8767
subst 8723 8745 8725 8760 8768
subst 8723 8725 8665 8743 8769
+ 1588 8
+ 5386 18
= 8772 8761
refl 8771
law 8774
subst 8773 8 13 6766 8775
+ 1 18
= 8660 8777
refl 8657
law 8779
subst 8778 1395 1588 8685 8780
subst 8663 8771 8721 8776 8781
subst 8663 8721 8665 8770 8782
subst 8663 8665 8666 8720 8783
subst 8662 112 17 8361 8784
subst 8661 5042 126 8351 8785
mp 8658 8659 8786
intro 8787
mp 8656 942 8788
intro 8789
gen 8790
mp 115 942 8791
intro 8792
dne 8793
mp 8651 942 8794
intro 8795
gen 8796
mp 130 942 8797
intro 8798
dne 8799
intro 8800
intro 8801
gen 8802
gen 8803
gen 8804
gen 8805
mp 144 8646 8806
intro 8807
= 1451 17
spec 5592 8 942
+ 471 18
= 8811 1
= 8811 13
= 1 1152
refl 1473
law 8815
subst 8814 1473 111 942 8816
refl 111
law 8818
subst 1916 111 1473 8817 8819
+ 1 4785
+ 1152 5
= 1 8822
= 8822 1
+ 4922 5
= 8825 1
+ 5 1463
spec 32 126 8271
+ 17 5042
= 8829 25
spec 1556 1 1557
refl 1452
law 8832
subst 8830 127 1463 8831 8833
+ 17 1554
= 4923 8835
spec 2503 126 2504
spec 8836 1 8837
subst 8826 1452 8827 8834 8838
subst 8826 8827 8821 8828 8839
= 8822 13
spec 1556 5 1557
refl 1474
law 8843
subst 8841 1473 4785 8842 8844
subst 8824 8299 8821 8840 8845
subst 8823 1474 8821 8846 8844
+ 126 13
+ 471 4872
= 8849 1
+ 5 1152
= 8851 8
refl 8713
law 8853
subst 8852 1473 4785 8842 8854
spec 4397 1 4398
spec 7893 5 8856
subst 8850 8713 8821 8855 8857
= 8811 1554
refl 1451
law 8860
subst 8859 8 13 6766 8861
subst 8812 8848 8821 8858 8862
subst 8812 8821 1474 8847 8863
subst 8813 1473 111 8820 8864
subst 8812 112 17 8361 8865
mp 8809 8810 8866
intro 8867
mp 5594 942 8868
intro 8869
gen 8870
mp 115 942 8871
intro 8872
dne 8873
mp 4965 942 8874
intro 8875
gen 8876
mp 115 942 8877
intro 8878
dne 8879
intro 8880
intro 8881
gen 8882
gen 8883
gen 8884
mp 125 8808 8885
intro 8886
= 2439 1
spec 105 0 942
= 2441 1
subst 8890 5 1 942 2445
mp 8888 8889 8891
intro 8892
intro 8893
gen 8894
gen 8895
mp 110 8887 8896
intro 8897
= 2537 192
spec 99 51 942
= 1 6
subst 8901 192 215 7284 8065
subst 7272 215 192 8902 7268
mp 8899 8900 8903
intro 8904
gen 8905
mp 102 8898 8906
intro 8907
spec 94 1 942
mp 3 8909 5833
intro 8910
gen 8911
mp 97 8908 8912
intro 8913
= 3518 1
spec 89 0 942
mp 8915 8916 7276
intro 8917
gen 8918
mp 92 8914 8919
intro 8920
* 1 0
= 8922 0
spec 84 0 942
mul0 1
law 8925
mp 8923 8924 8926
intro 8927
gen 8928
mp 87 8921 8929
intro 8930
* 596 5
= 8932 1
* 1 18
* 5 596
= 8935 1
+ 2559 64
+ 8338 8378
= 8938 1
+ 70 64
+ 147 8378
= 8941 5468
spec 66 1 942
spec 65 5 8943
refl 8940
law 8945
subst 8942 64 59 8944 8946
+ 1 8378
= 8938 8948
spec 65 17 8943
refl 8937
law 8951
subst 8949 2559 70 8950 8952
subst 8939 8940 77 8947 8953
* 5 112
+ 8338 59
= 8955 8956
spec 74 1 942
spec 73 17 8958
spec 8957 5 8959
subst 8936 8937 77 8954 8960
* 596 1
* 1 596
= 8962 8963
spec 66 18 942
spec 8964 1 8965
subst 8933 8934 77 8961 8966
gen 8967
gen 8968
gen 8969
mp 81 8931 8970
intro 8971
* 17 8088
* 17 192
+ 69 8974
= 8973 8975
imp 72 8976
all 8977
* 5 3518
+ 59 3508
= 8979 8980
ind 72
* 17 2439
= 8983 1
= 69 1
+ 59 0
+ 69 0
= 8987 250
= 1 3512
refl 3508
law 8990
subst 8989 3508 0 3521 8991
refl 8986
law 8993
subst 8988 0 3508 8992 8994
= 1 8987
add0 59
law 8997
subst 8996 8986 59 8998 8994
subst 8985 8986 8980 8995 8999
= 8983 70
refl 8979
law 9002
subst 9001 3518 1 7276 9003
subst 8984 59 8980 9000 9004
mp 8981 8982 9005
* 111 8102
= 9007 1
* 17 9
s 18
* 111 9010
= 9011 1
+ 68 17
* 111 18
+ 9014 111
= 9015 1
+ 71 17
+ 275 147
+ 9018 111
= 9019 1
+ 70 17
+ 69 9021
+ 147 111
+ 275 9023
= 9024 276
* 111 6
= 1 9026
mulS 17 1
law 9028
refl 8974
law 9030
subst 9027 8974 9021 9029 9031
refl 9022
law 9033
subst 9025 9021 8974 9032 9034
+ 9018 1
+ 275 5468
= 9036 9037
+ 5879 1
+ 497 8
= 9039 9040
all 9041
spec 23 69 942
spec 9042 70 9043
spec 9038 17 9044
subst 9020 9022 8975 9035 9045
= 9015 1523
refl 9013
law 9048
subst 9047 68 71 942 9049
subst 9016 9017 8975 9046 9050
mulS 17 8
law 9052
subst 9012 9013 8975 9051 9053
= 9007 309
addS 5 1
law 9056
refl 8973
law 9058
subst 9055 8088 9 9057 9059
subst 9008 9009 8975 9054 9060
intro 9061
gen 9062
mp 8978 9006 9063
gen 9064
gen 9065
mp 75 8972 9066
intro 9067
* 5 192
* 192 5
= 9069 9070
imp 65 9071
all 9072
= 8922 48
ind 65
= 3508 1
= 1 675
refl 48
law 9078
subst 9077 48 0 4232 9079
subst 9076 0 48 9080 8926
mp 9074 9075 9081
* 17 6
= 9083 1
+ 59 5
+ 69 17
= 9086 1
+ 64 5
* 6 17
= 1 9089
spec 62 1 942
spec 61 5 9091
refl 9070
law 9093
subst 9090 9070 9088 9092 9094
= 9086 42
refl 9085
law 9097
subst 9096 59 64 942 9098
subst 9087 9088 9070 9095 9099
mulS 5 1
law 9101
subst 9084 9085 9070 9100 9102
intro 9103
gen 9104
mp 9073 9082 9105
gen 9106
mp 67 9068 9107
intro 9108
* 6 192
+ 9069 192
= 9110 9111
imp 61 9112
all 9113
+ 8922 0
= 7650 9115
ind 61
= 7654 1
= 1 3509
add0 8922
law 9120
refl 9115
law 9122
subst 9119 9115 8922 9121 9123
= 1 3508
refl 8922
law 9126
subst 9125 8922 0 8926 9127
subst 2837 8922 9115 9124 9128
subst 9118 0 9115 9129 7658
mp 9116 9117 9130
* 167 6
= 9132 1
+ 6050 167
= 9134 1
+ 60 6
+ 69 5
+ 9137 167
= 9138 1
+ 60 5
s 9140
+ 9137 17
s 9142
= 9143 1
+ 9085 1
s 9145
+ 9086 5
s 9147
= 9148 1
+ 9085 192
+ 9086 6
= 9151 8090
= 1 9083
refl 9069
law 9154
subst 9153 9069 9085 9102 9155
refl 9150
law 9157
subst 9152 9085 9069 9156 9158
= 1 9151
addS 9085 1
law 9161
subst 9160 9150 9146 9162 9158
subst 9149 9150 9111 9159 9163
= 9143 192
+ 9137 1
+ 250 5
= 9166 9167
+ 5831 1
+ 276 5
= 9169 9170
all 9171
spec 29 59 942
spec 9172 1 9173
spec 9168 5 9174
refl 9141
law 9176
subst 9165 9140 9145 9175 9177
subst 9144 9146 9111 9164 9178
addS 60 5
law 9180
subst 9139 9141 9111 9179 9181
= 9134 8094
subst 9183 58 60 942 7785
subst 9135 9136 9111 9182 9184
mulS 6 1
law 9186
subst 9133 7783 9111 9185 9187
intro 9188
gen 9189
mp 9114 9131 9190
gen 9191
mp 63 9109 9192
intro 9193
* 51 192
= 9195 192
imp 56 9196
all 9197
* 51 0
= 9199 0
ind 56
mul0 51
law 9202
mp 9200 9201 9203
* 51 6
= 9205 1
+ 55 51
+ 2377 51
= 9208 1
+ 55 0
s 9210
+ 2377 0
s 9212
= 9213 1
s 55
s 2377
= 9216 192
refl 9215
law 9218
subst 9217 55 1 942 9219
= 9213 192
add0 55
law 9222
refl 9211
law 9224
subst 9221 9210 55 9223 9225
subst 9214 9215 192 9220 9226
addS 55 0
law 9228
subst 9209 9211 192 9227 9229
mulS 51 1
law 9231
subst 9206 9207 192 9230 9232
intro 9233
gen 9234
mp 9198 9204 9235
mp 57 9194 9236
intro 9237
= 5560 1
+ 8922 1
+ 3508 5
= 9241 1
= 9241 13
refl 9240
law 9244
subst 9243 8922 0 8926 9245
subst 9242 2 1 5833 9246
mulS 1 0
law 9248
subst 9239 9240 1 9247 9249
gen 9250
mp 54 9238 9251
intro 9252
* 0 192
= 9254 0
imp 49 9255
all 9256
* 0 0
= 9258 0
ind 49
mul0 0
law 9261
mp 9259 9260 9262
* 0 6
= 9264 1
+ 48 0
+ 675 0
= 9267 1
add0 48
law 9269
subst 9268 48 0 942 9270
mulS 0 1
law 9272
subst 9265 9266 0 9271 9273
intro 9274
gen 9275
mp 9257 9263 9276
mp 50 9253 9277
intro 9278
= 112 25
imp 9280 3549
= 127 8
imp 9282 3628
all 9283
spec 40 17 942
spec 9284 5 9285
spec 9281 1 9286
= 623 1
spec 14 5 7267
subst 9288 13 8 9289 942
subst 5140 42 8 9290 4441
mp 36 9287 9291
intro 9292
gen 9293
gen 9294
gen 9295
mp 47 9279 9296
intro 9297
+ 17 192
= 9299 8088
imp 9300 37
imp 38 9301
all 9302
= 2439 3518
imp 9304 103
ind 38
subst 8890 3518 1 7276 942
subst 513 2439 1 9307 5253
intro 9308
mp 9305 9306 9309
= 8154 9
inj 25 8
law 9312
+ 111 6
= 9314 1
subst 9315 8088 9 9057 942
= 1 9314
addS 17 1
law 9318
refl 9299
law 9320
subst 9317 9299 8154 9319 9321
subst 8157 9299 9 9316 9322
mp 9311 9313 9323
mp 36 942 9324
intro 9325
intro 9326
gen 9327
mp 9303 9310 9328
gen 9329
gen 9330
mp 41 9298 9331
intro 9332
+ 111 18
= 9334 1
+ 596 5
= 9336 1
+ 4872 1
+ 17 112
= 613 9339
spec 2503 17 2504
spec 9340 1 9341
= 9336 13
refl 19
law 9344
subst 9343 18 4872 4882 9345
subst 9337 9338 31 9342 9346
= 1 9336
+ 596 1
+ 111 25
= 9349 9350
spec 1476 5 1477
spec 9351 1 9352
subst 9348 19 20 9353 9345
subst 9335 19 31 9347 9354
gen 9355
gen 9356
gen 9357
mp 35 9333 9358
intro 9359
+ 17 13
+ 134 17
= 1 9362
spec 1476 1 1477
spec 2502 5 9364
refl 26
law 9366
subst 9363 26 9361 9365 9367
= 9334 112
refl 20
law 9370
subst 9369 8 13 6766 9371
subst 9335 9361 26 9368 9372
subst 9337 20 26 9373 9353
gen 9374
gen 9375
gen 9376
mp 30 9360 9377
intro 9378
+ 18 192
+ 17 8088
= 9380 9381
imp 21 9382
all 9383
+ 8 0
+ 5 3518
= 9385 9386
ind 21
+ 18 0
= 9389 1
= 18 25
= 1 2439
refl 3518
law 9393
subst 9392 3518 1 7276 9394
subst 9391 1 3518 9395 5255
add0 8
law 9397
subst 9390 8 9386 9396 9398
mp 9387 9388 9399
+ 596 6
= 9401 1
s 19
s 9336
= 9404 1
s 20
s 9334
= 9407 1
+ 17 9
+ 111 9010
= 9410 112
= 1 8102
subst 9412 8088 9 9057 8131
refl 9409
law 9414
subst 9411 9 8088 9413 9415
= 1 9410
addS 17 8
law 9418
subst 9417 9409 9406 9419 9415
subst 9408 9409 9381 9416 9420
= 9404 192
refl 9403
law 9423
subst 9422 19 20 942 9424
subst 9405 9406 9381 9421 9425
addS 18 1
law 9427
subst 9402 9403 9381 9426 9428
intro 9429
gen 9430
mp 9384 9400 9431
gen 9432
gen 9433
mp 24 9379 9434
intro 9435
+ 192 5
= 8088 9437
imp 14 9438
all 9439
= 3518 2
ind 14
= 1 6804
refl 2
law 9444
subst 9443 2 1 5833 9445
subst 8888 1 2 9446 7276
mp 9441 9442 9447
= 9010 1
s 13
+ 6 17
= 1 9451
spec 11 1 942
spec 10 5 9453
refl 9437
law 9455
subst 9452 9437 9450 9454 9456
= 9010 192
refl 9
law 9459
subst 9458 8 13 942 9460
subst 9449 9450 9437 9457 9461
subst 8103 9 9437 9462 9057
intro 9463
gen 9464
mp 9440 9448 9465
gen 9466
mp 16 9436 9467
intro 9468
+ 6 192
s 8088
= 9470 9471
imp 10 9472
all 9473
+ 192 0
= 9475 7273
ind 10
+ 6 0
= 9478 1
subst 8043 1 3518 9395 8065
add0 192
law 9481
subst 9479 192 7273 9480 9482
mp 9476 9477 9483
+ 167 6
= 9485 1
s 7
s 8104
= 9488 1
s 9
s 9010
= 9491 192
refl 9490
law 9493
subst 9492 9 8088 9413 9494
= 9488 192
refl 9487
law 9497
subst 9496 7 9 942 9498
subst 9489 9490 9471 9495 9499
addS 6 1
law 9501
subst 9486 9487 9471 9500 9502
intro 9503
gen 9504
mp 9474 9484 9505
gen 9506
mp 12 9469 9507
intro 9508
+ 0 192
= 9510 192
imp 3 9511
all 9512
= 3515 0
ind 3
mp 9514 9515 3517
+ 0 6
= 9517 1
s 2
s 6804
= 9520 192
refl 9519
law 9522
subst 9521 2 1 942 9523
addS 0 1
law 9525
subst 9518 9519 192 9524 9526
intro 9527
gen 9528
mp 9513 9516 9529
mp 4 9509 9530"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False) → (((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n1) = (n2 + n2))) → (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∃ n2 : Nat, ((n0 + n1) = (n2 + n2))))))) :=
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
