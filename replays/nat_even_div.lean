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
v n0
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
v n3
= 15 16
imp 17 10
all 18
imp 19 10
* 8 0
+ 21 3
= 22 16
imp 23 10
imp 20 24
imp 25 10
imp 26 10
all 27
imp 28 10
imp 13 29
imp 30 10
imp 5 31
imp 32 10
+ 3 3
= 0 34
imp 35 10
all 36
imp 37 10
imp 33 38
all 39
s 6
* 41 8
= 42 1
= 0 16
imp 43 44
* 41 16
= 7 46
imp 47 10
all 48
imp 49 10
s 8
+ 51 3
= 52 46
imp 53 10
all 54
imp 55 10
* 46 3
+ 57 8
v n4
= 58 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 56 64
imp 65 10
imp 50 66
imp 67 10
imp 45 68
imp 69 10
= 8 1
imp 71 4
= 7 16
imp 73 10
all 74
imp 75 10
= 15 59
imp 77 10
all 78
imp 79 10
* 16 0
+ 81 3
= 82 8
imp 83 10
imp 80 84
imp 85 10
imp 86 10
all 87
imp 88 10
imp 76 89
imp 90 10
imp 72 91
imp 92 10
imp 93 4
imp 70 94
all 95
all 96
imp 40 97
imp 97 40
imp 99 10
imp 98 100
imp 101 10
all 102
all 103"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 8 0
imp 313 89
all 314
imp 315 89
imp 316 196
all 317
* 117 1
= 319 17
imp 320 89
all 321
imp 322 89
= 319 18
imp 324 89
all 325
imp 326 89
= 319 5
imp 328 89
all 329
imp 330 89
imp 327 331
imp 323 332
all 333
all 334
all 335
imp 327 323
imp 331 337
all 338
all 339
all 340
+ 17 153
+ 0 319
= 342 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
= 70 5
imp 351 89
all 352
imp 353 89
imp 350 354
all 355
all 356
* 132 5
+ 117 358
* 132 1
+ 17 360
= 359 361
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
+ 17 358
+ 117 360
= 369 370
imp 371 89
all 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 368 377
all 378
all 379
all 380
= 7 17
imp 382 89
all 383
imp 384 89
imp 205 385
all 386
all 387
s 132
+ 389 1
v n5
s 391
= 390 392
imp 393 89
all 394
imp 395 89
* 389 5
+ 397 117
= 398 391
* 389 1
+ 400 17
= 401 391
imp 402 209
imp 399 403
imp 396 404
all 405
all 406
all 407
all 408
all 409
all 410
+ 233 1
= 412 391
imp 413 89
all 414
imp 415 89
* 132 117
+ 417 17
= 418 391
imp 419 89
imp 416 420
imp 421 89
= 7 391
imp 423 89
all 424
imp 425 89
+ 358 1
= 427 391
imp 428 89
imp 426 429
imp 430 89
= 117 5
= 17 1
imp 433 89
imp 432 434
imp 435 89
imp 431 436
imp 422 437
all 438
all 439
all 440
all 441
all 442
all 443
= 1 117
imp 270 445
+ 319 5
= 447 132
imp 448 89
all 449
imp 450 89
imp 451 89
imp 255 452
imp 453 89
imp 276 454
imp 455 89
imp 446 456
imp 457 89
imp 458 260
imp 293 459
imp 276 460
all 461
all 462
all 463
all 464
imp 458 257
imp 293 466
all 467
all 468
all 469
all 470
= 1 17
imp 271 472
+ 70 5
= 474 117
imp 475 89
all 476
imp 477 89
imp 478 89
imp 385 479
imp 480 89
imp 303 481
imp 482 89
imp 473 483
imp 484 89
+ 132 319
= 342 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 485 493
all 494
all 495
all 496
imp 260 458
all 498
all 499
all 500
all 501
imp 485 89
all 503
imp 504 89
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 225 511
all 512
all 513
imp 197 113
imp 354 515
all 516
all 517
+ 17 132
* 391 5
+ 519 520
+ 17 117
* 391 1
+ 522 523
= 521 524
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
+ 132 520
+ 117 523
= 532 533
imp 534 89
all 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 531 540
all 541
all 542
all 543
all 544
imp 540 531
all 546
all 547
all 548
all 549
imp 354 350
all 551
all 552
+ 117 17
+ 554 360
= 359 555
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
imp 562 331
imp 331 562
imp 564 89
imp 563 565
imp 566 89
all 567
all 568
all 569
+ 522 1
= 571 5
imp 572 89
all 573
imp 574 89
imp 191 575
imp 368 576
all 577
all 578
all 579
+ 5 117
= 174 581
imp 582 89
all 583
imp 584 89
imp 585 113
imp 368 586
all 587
all 588
all 589
= 174 117
imp 591 89
all 592
imp 593 89
imp 255 109
imp 594 595
imp 368 596
all 597
all 598
all 599
+ 117 520
+ 17 523
= 601 602
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
= 532 602
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 609 616
imp 540 617
all 618
all 619
all 620
all 621
+ 17 319
= 342 623
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
all 630
all 631
* 0 5
+ 117 633
+ 17 48
= 634 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 109
imp 109 642
imp 644 89
imp 643 645
imp 646 89
all 647
all 648
= 132 0
= 5 117
imp 650 651
= 221 391
imp 653 89
all 654
imp 655 89
= 174 391
imp 657 89
all 658
imp 659 89
+ 523 17
= 661 132
imp 662 89
all 663
imp 664 89
imp 665 89
imp 660 666
imp 667 89
imp 656 668
imp 669 89
imp 652 670
imp 671 89
imp 650 472
+ 523 5
= 674 117
imp 675 89
all 676
imp 677 89
imp 678 89
imp 426 679
imp 680 89
imp 656 681
imp 682 89
imp 673 683
imp 684 89
v n6
* 686 5
+ 391 687
* 686 1
+ 132 689
= 688 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 109
imp 109 697
imp 699 89
imp 698 700
imp 701 89
imp 685 702
imp 672 703
all 704
all 705
all 706
all 707
all 708
imp 270 651
+ 319 17
= 711 132
imp 712 89
all 713
imp 714 89
imp 715 89
imp 594 716
imp 717 89
imp 276 718
imp 719 89
imp 710 720
imp 721 89
imp 458 109
imp 722 723
all 724
all 725
all 726
all 727
= 474 0
imp 729 89
all 730
imp 731 89
imp 732 89
imp 385 733
imp 734 89
imp 303 735
imp 736 89
imp 299 737
imp 738 89
imp 739 196
all 740
all 741
= 70 117
imp 743 89
all 744
imp 745 89
imp 196 746
imp 746 196
imp 748 89
imp 747 749
imp 750 89
imp 485 751
all 752
all 753
all 754
= 221 69
imp 756 89
all 757
imp 758 89
imp 225 759
imp 303 760
all 761
all 762
all 258
imp 764 89
imp 307 765
all 766
all 767
all 768
= 390 117
imp 770 89
all 771
imp 772 89
s 138
+ 774 1
= 775 140
imp 776 89
all 777
imp 778 89
imp 113 779
imp 773 780
all 781
all 782
all 783
all 784
* 17 6
= 412 786
imp 787 89
all 788
imp 789 89
imp 307 790
imp 303 791
all 792
all 793
all 794
+ 153 1
= 796 132
imp 797 89
all 798
imp 799 89
imp 209 800
imp 800 209
imp 802 89
imp 801 803
imp 804 89
imp 293 805
imp 276 806
all 807
all 808
all 809
all 810
imp 270 196
imp 280 798
imp 813 89
imp 814 89
all 815
imp 816 89
imp 276 817
imp 818 89
imp 812 819
imp 820 89
imp 821 109
imp 293 822
all 823
all 824
all 825
all 826
= 221 132
imp 828 89
all 829
imp 830 89
imp 650 270
= 7 686
imp 833 89
all 834
imp 835 89
* 391 117
+ 837 1
= 838 686
imp 839 89
imp 836 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 656 845
imp 846 89
imp 832 847
imp 848 89
* 117 132
= 850 0
= 5 391
imp 851 852
* 132 391
= 221 854
imp 855 89
all 856
imp 857 89
= 174 854
imp 859 89
all 860
imp 861 89
* 854 1
+ 863 17
= 864 686
imp 865 89
all 866
imp 867 89
imp 868 89
imp 862 869
imp 870 89
imp 858 871
imp 872 89
imp 853 873
imp 874 89
imp 650 196
+ 520 1
= 877 17
imp 878 89
imp 836 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 656 884
imp 885 89
imp 876 886
imp 887 89
= 117 0
imp 889 472
+ 360 5
= 891 117
imp 892 89
all 893
imp 894 89
imp 895 89
imp 280 896
imp 897 89
imp 831 898
imp 899 89
imp 890 900
imp 901 89
imp 888 902
imp 875 903
imp 849 904
imp 831 905
all 906
all 907
all 908
all 909
all 910
all 911
+ 1 1
= 5 913
imp 914 89
all 915
imp 916 89
s 51
* 918 1
= 919 5
imp 920 89
all 921
imp 922 89
imp 917 923
imp 923 917
imp 925 89
imp 924 926
imp 927 89
all 928
* 918 17
= 930 0
imp 931 651
* 918 117
= 221 933
imp 934 89
all 935
imp 936 89
= 174 933
imp 938 89
all 939
imp 940 89
* 933 1
+ 942 17
= 943 132
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 937 950
imp 951 89
imp 932 952
imp 953 89
= 796 17
imp 955 89
imp 280 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 276 961
imp 962 89
imp 812 963
imp 964 89
imp 965 196
imp 954 966
all 967
all 968
imp 307 917
all 970
imp 969 971
imp 971 969
hyp
imp 889 196
imp 431 89
all 976
imp 977 89
imp 831 978
imp 979 89
imp 975 980
imp 981 89
imp 982 89
all 983
= 256 686
imp 985 89
imp 255 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 303 991
imp 992 89
imp 299 993
imp 994 89
imp 995 89
all 996
imp 997 89
spec 311 117 974
spec 998 17 999
imp 271 923
imp 923 271
imp 1002 89
imp 1001 1003
= 918 0
imp 1005 109
= 221 918
imp 1007 89
all 1008
imp 1009 89
= 174 918
imp 1011 89
all 1012
imp 1013 89
+ 919 17
= 1015 5
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1010 1022
imp 1023 89
imp 1006 1024
imp 1025 89
= 1 5
imp 1005 1027
= 7 918
imp 1029 89
all 1030
imp 1031 89
+ 919 5
= 1033 17
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1010 1040
imp 1041 89
imp 1028 1042
imp 1043 89
= 919 17
imp 1045 89
all 1046
imp 1047 89
imp 196 1048
imp 1048 196
imp 1050 89
imp 1049 1051
imp 1052 89
imp 1044 1053
spec 754 1 974
spec 753 918 1055
spec 1054 5 1056
imp 889 271
= 152 117
imp 1059 89
imp 426 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 831 1065
imp 1066 89
imp 1058 1067
imp 1068 89
= 933 0
= 17 132
imp 1070 1071
* 918 132
= 221 1073
imp 1074 89
all 1075
imp 1076 89
= 412 1073
imp 1078 89
all 1079
imp 1080 89
* 1073 1
+ 1082 117
= 1083 391
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
imp 1077 1090
imp 1091 89
imp 1072 1092
imp 1093 89
imp 650 271
* 391 17
+ 1096 1
= 1097 686
imp 1098 89
imp 836 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 656 1104
imp 1105 89
imp 1095 1106
imp 1107 89
= 1073 0
= 117 391
imp 1109 1110
* 918 391
= 221 1112
imp 1113 89
all 1114
imp 1115 89
= 390 1112
imp 1117 89
all 1118
imp 1119 89
* 1112 1
+ 1121 132
= 1122 686
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1120 1127
imp 1128 89
imp 1116 1129
imp 1130 89
imp 1111 1131
imp 1132 89
= 877 132
imp 1134 89
imp 836 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 656 1140
imp 1141 89
imp 876 1142
imp 1143 89
imp 1144 1044
imp 1133 1145
imp 1108 1146
imp 1010 1147
= 391 0
imp 1149 270
= 221 686
imp 1151 89
all 1152
imp 1153 89
v n7
= 7 1155
imp 1156 89
all 1157
imp 1158 89
* 686 117
+ 1160 1
= 1161 1155
imp 1162 89
imp 1159 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1154 1168
imp 1169 89
imp 1150 1170
imp 1171 89
= 1112 0
= 5 686
imp 1173 1174
* 918 686
= 221 1176
imp 1177 89
all 1178
imp 1179 89
= 174 1176
imp 1181 89
all 1182
imp 1183 89
* 1176 1
+ 1185 17
= 1186 1155
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1180 1193
imp 1194 89
imp 1175 1195
imp 1196 89
imp 1149 196
+ 687 1
= 1199 17
imp 1200 89
imp 1159 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1154 1206
imp 1207 89
imp 1198 1208
imp 1209 89
imp 1005 472
= 1033 117
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1032 1216
imp 1217 89
imp 1010 1218
imp 1219 89
imp 1211 1220
imp 1221 89
imp 1210 1222
imp 1197 1223
imp 1172 1224
imp 1010 1225
all 1226
= 686 0
imp 1228 270
= 221 1155
imp 1230 89
all 1231
imp 1232 89
v n8
= 7 1234
imp 1235 89
all 1236
imp 1237 89
* 1155 117
+ 1239 1
= 1240 1234
imp 1241 89
imp 1238 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1233 1247
imp 1248 89
imp 1229 1249
imp 1250 89
= 1176 0
= 5 1155
imp 1252 1253
* 918 1155
= 221 1255
imp 1256 89
all 1257
imp 1258 89
= 174 1255
imp 1260 89
all 1261
imp 1262 89
* 1255 1
+ 1264 17
= 1265 1234
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1259 1272
imp 1273 89
imp 1254 1274
imp 1275 89
imp 1228 196
* 1155 5
+ 1278 1
= 1279 17
imp 1280 89
imp 1238 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1233 1286
imp 1287 89
imp 1277 1288
imp 1289 89
imp 1290 1222
imp 1276 1291
imp 1251 1292
imp 1010 1293
all 1294
all 1295
= 1155 0
imp 1297 270
= 221 1234
imp 1299 89
all 1300
imp 1301 89
v n9
= 7 1303
imp 1304 89
all 1305
imp 1306 89
* 1234 117
+ 1308 1
= 1309 1303
imp 1310 89
imp 1307 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1302 1316
imp 1317 89
imp 1298 1318
imp 1319 89
* 117 1155
= 1321 0
= 5 1234
imp 1322 1323
* 132 1234
= 221 1325
imp 1326 89
all 1327
imp 1328 89
= 174 1325
imp 1330 89
all 1331
imp 1332 89
* 1325 1
+ 1334 17
= 1335 1303
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1329 1342
imp 1343 89
imp 1324 1344
imp 1345 89
imp 1297 196
* 1234 5
+ 1348 1
= 1349 17
imp 1350 89
imp 1307 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1302 1356
imp 1357 89
imp 1347 1358
imp 1359 89
imp 1360 902
imp 1346 1361
imp 1320 1362
imp 831 1363
all 1364
all 1365
all 1366
v n10
= 838 1368
imp 1369 89
imp 836 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 656 1375
imp 1376 89
imp 832 1377
imp 1378 89
= 5 1303
imp 851 1380
= 864 1368
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 862 1386
imp 1387 89
imp 858 1388
imp 1389 89
imp 1381 1390
imp 1391 89
imp 1392 903
imp 1379 1393
imp 831 1394
all 1395
all 1396
all 1397
all 1398
spec 911 132 974
spec 1399 117 1400
spec 1367 918 1401
spec 1296 1 1402
spec 1227 17 1403
spec 1148 5 1404
spec 231 51 974
mp 1010 1405 1406
mp 982 1407 974
mp 1094 1408 974
mp 1069 1409 974
mp 1026 1057 1410
mp 1002 974 974
intro 1412
intro 1413
mp 1004 1411 1414
intro 1415
dne 1416
spec 928 1 974
mp 924 974 974
intro 1419
intro 1420
mp 927 1418 1421
intro 1422
dne 1423
= 877 686
imp 1425 89
imp 836 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 656 1431
imp 1432 89
imp 876 1433
imp 1434 89
imp 1435 917
spec 1436 1 974
mp 982 1437 974
mp 917 1424 1438
mp 923 1417 1439
mp 271 974 1440
intro 1441
gen 1442
mp 984 1000 1443
intro 1444
dne 1445
intro 1446
intro 1447
gen 1448
gen 1449
intro 1450
mp 973 974 1451
imp 931 445
= 7 933
imp 1454 89
all 1455
imp 1456 89
+ 942 5
= 1458 132
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1457 1463
imp 1464 89
imp 937 1465
imp 1466 89
imp 1453 1467
imp 1468 89
imp 1469 89
all 1470
= 1 132
imp 271 1472
= 474 391
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 385 1478
imp 1479 89
imp 303 1480
imp 1481 89
imp 1473 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
* 918 5
spec 506 17 974
spec 1487 1488 1489
= 17 913
imp 1491 89
all 1492
imp 1493 89
= 427 17
imp 1495 89
imp 426 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 831 1501
imp 1502 89
imp 975 1503
imp 1504 89
imp 1505 89
all 1506
spec 311 1 974
spec 310 17 1508
= 117 913
imp 1510 89
all 1511
imp 1512 89
= 919 117
imp 1514 89
all 1515
imp 1516 89
imp 1513 1517
imp 1517 1513
imp 1519 89
imp 1518 1520
spec 928 17 974
mp 1519 974 974
intro 1523
intro 1524
mp 1521 1522 1525
intro 1526
dne 1527
imp 196 1517
imp 1517 196
imp 1530 89
imp 1529 1531
imp 1005 445
= 1033 132
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1032 1538
imp 1539 89
imp 1010 1540
imp 1541 89
imp 1533 1542
imp 1543 89
= 919 132
imp 1545 89
all 1546
imp 1547 89
imp 196 1548
imp 1548 196
imp 1550 89
imp 1549 1551
imp 1552 89
imp 1544 1553
= 70 391
imp 1555 89
all 1556
imp 1557 89
imp 196 1558
imp 1558 196
imp 1560 89
imp 1559 1561
imp 1562 89
imp 1484 1563
all 1564
spec 754 17 974
spec 1565 918 1566
spec 1554 1 1567
= 5 132
imp 1070 1569
= 174 1073
imp 1571 89
all 1572
imp 1573 89
+ 1082 17
= 1575 391
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1581 89
imp 1077 1582
imp 1583 89
imp 1570 1584
imp 1585 89
imp 889 270
+ 417 1
= 1588 391
imp 1589 89
imp 426 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 831 1595
imp 1596 89
imp 1587 1597
imp 1598 89
imp 650 889
* 391 132
+ 1601 1
= 1602 686
imp 1603 89
imp 836 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 656 1609
imp 1610 89
imp 1600 1611
imp 1612 89
= 17 391
imp 1109 1614
= 412 1112
imp 1616 89
all 1617
imp 1618 89
+ 1121 117
= 1620 686
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1619 1625
imp 1626 89
imp 1116 1627
imp 1628 89
imp 1615 1629
imp 1630 89
= 877 117
imp 1632 89
imp 836 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 656 1638
imp 1639 89
imp 876 1640
imp 1641 89
imp 1642 1544
imp 1631 1643
imp 1613 1644
imp 1010 1645
imp 1149 650
* 686 391
+ 1648 1
= 1649 1155
imp 1650 89
imp 1159 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1154 1656
imp 1657 89
imp 1647 1658
imp 1659 89
imp 1005 1472
= 1033 391
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1032 1666
imp 1667 89
imp 1010 1668
imp 1669 89
imp 1661 1670
imp 1671 89
imp 1210 1672
imp 1197 1673
imp 1660 1674
imp 1010 1675
all 1676
spec 1296 17 1402
spec 1677 5 1678
spec 1646 1 1679
mp 1010 1680 1406
mp 1599 1681 974
mp 1586 1682 974
mp 1505 1683 974
mp 1222 1568 1684
mp 1529 974 974
intro 1686
intro 1687
mp 1532 1685 1688
intro 1689
dne 1690
imp 1642 196
imp 1631 1692
imp 1210 196
imp 1197 1694
all 1695
spec 1696 5 974
spec 1693 1 1697
mp 1586 1698 974
mp 1505 1699 974
mp 196 1691 1700
mp 1517 1528 1701
mp 1513 974 1702
intro 1703
gen 1704
mp 1507 1509 1705
intro 1706
dne 1707
mp 1494 974 1708
intro 1709
gen 1710
mp 1471 1490 1711
intro 1712
dne 1713
intro 1714
gen 1715
intro 1716
mp 972 1452 1717
intro 1718
gen 1719
gen 1720
intro 1721
spec 1046 1 974
= 1488 1
refl 5
law 1725
subst 472 5 913 974 1726
+ 51 51
* 1728 1
* 1728 5
= 1730 1
+ 55 55
* 51 5
+ 1733 1733
= 1734 1
+ 1 55
+ 5 1733
= 1737 8
spec 56 1 974
refl 1736
law 1740
subst 1738 55 1 1739 1741
+ 1 1733
= 1734 1743
refl 1732
law 1745
subst 1744 55 1 1739 1746
subst 1735 1736 913 1742 1747
= 1729 1732
+ 51 5
* 1750 1
+ 55 59
= 1751 1752
all 1753
spec 80 51 974
spec 1754 51 1755
spec 1749 1 1756
subst 1731 1732 913 1748 1757
= 1488 64
= 1 1728
= 1728 1
+ 51 0
s 1762
= 1763 198
add0 51
law 1765
refl 1763
law 1767
subst 1764 1762 51 1766 1768
addS 51 0
law 1770
subst 1761 1763 918 1769 1771
refl 1728
law 1773
subst 1760 1728 918 1772 1774
refl 919
law 1776
subst 1759 918 1728 1775 1777
subst 1724 1729 913 1758 1778
subst 1724 913 5 1727 1779
mp 920 1723 1780
intro 1781
mp 1048 974 1782
intro 1783
gen 1784
mp 916 974 1785
intro 1786
dne 1787
intro 1788
mp 924 974 1789
spec 1492 1 974
= 1 1488
subst 1792 919 5 974 1777
subst 433 919 913 1779 1793
mp 914 1791 1794
intro 1795
mp 1494 974 1796
intro 1797
gen 1798
mp 922 974 1799
intro 1800
dne 1801
intro 1802
mp 925 1790 1803
intro 1804
gen 1805
mp 929 1722 1806
intro 1807
imp 650 89
= 854 0
imp 1810 196
* 391 686
= 221 1812
imp 1813 89
all 1814
imp 1815 89
* 686 1155
= 7 1817
imp 1818 89
all 1819
imp 1820 89
* 1812 5
+ 1822 1
= 1823 1155
imp 1824 89
imp 1821 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1816 1830
imp 1831 89
imp 1811 1832
imp 1833 89
imp 1834 89
all 1835
= 256 1234
imp 1837 89
imp 255 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 303 1843
imp 1844 89
imp 299 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
spec 311 391 974
spec 1850 850 1851
* 686 17
+ 1853 1
= 1854 117
imp 1855 89
imp 1159 1856
imp 1857 89
imp 1858 89
all 1859
imp 1149 271
imp 1860 89
imp 1154 1862
imp 1863 89
imp 1861 1864
mp 1863 974 974
intro 1866
intro 1867
mp 1865 974 1868
intro 1869
dne 1870
= 0 391
imp 1872 89
= 2 686
imp 1874 89
all 1875
imp 1876 89
= 0 1
imp 1878 89
imp 1879 225
imp 102 1880
spec 215 0 974
spec 1881 391 1882
spec 102 391 974
mp 1877 1883 1884
refl 0
law 1886
subst 196 0 391 974 1887
mp 1149 974 1888
intro 1889
mp 1873 1885 1890
mp 1154 1871 1891
imp 1149 1071
= 412 686
imp 1894 89
all 1895
imp 1896 89
+ 689 117
= 1898 391
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1154 1905
imp 1906 89
imp 1893 1907
imp 1908 89
+ 520 17
= 1910 132
imp 1911 89
imp 1897 1912
imp 1913 89
= 1854 391
imp 1915 89
imp 1159 1916
imp 1917 89
= 1 391
imp 1228 1919
* 1155 1
+ 1921 5
= 1922 686
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1159 1927
imp 1928 89
imp 1233 1929
imp 1930 89
imp 1920 1931
imp 1932 89
imp 1918 1933
= 1279 686
imp 1935 89
imp 1238 1936
imp 1937 89
= 1 686
imp 1297 1939
* 1234 1
+ 1941 5
= 1942 1155
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1238 1947
imp 1948 89
imp 1302 1949
imp 1950 89
imp 1940 1951
imp 1952 89
imp 1938 1953
all 1954
= 256 1155
imp 1956 89
imp 255 1957
imp 1958 89
= 1 1155
imp 270 1960
= 447 1234
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 255 1966
imp 1967 89
imp 276 1968
imp 1969 89
imp 1961 1970
imp 1971 89
imp 1959 1972
all 1973
all 1974
spec 501 132 974
spec 1975 391 1976
spec 1955 5 1977
spec 1934 17 1978
+ 686 1
= 1980 117
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
+ 1155 1
= 1986 5
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1991 1159
spec 387 391 974
spec 1992 17 1993
= 390 132
imp 1995 89
all 1996
imp 1997 89
spec 186 117 974
+ 1817 1
= 2000 132
imp 2001 89
all 2002
imp 2003 89
= 390 1817
imp 2005 89
all 2006
imp 2007 89
+ 392 1
* 1155 1234
= 2009 2010
imp 2011 89
all 2012
imp 2013 89
+ 2010 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
= 2009 5
imp 2020 89
all 2021
imp 2022 89
imp 2019 2023
imp 2014 2024
s 686
+ 2026 1
= 2027 17
imp 2028 89
all 2029
imp 2030 89
= 2027 5
imp 2032 89
all 2033
imp 2034 89
imp 113 2035
imp 2031 2036
all 2037
spec 130 233 974
spec 2038 1812 2039
spec 2025 117 2040
* 1817 1
+ 2042 132
= 2043 1234
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2008 2048
= 221 1817
imp 2050 89
all 2051
imp 2052 89
= 1812 0
= 117 1155
imp 2054 2055
imp 2049 89
imp 2053 2057
imp 2058 89
imp 2056 2059
mp 2058 974 974
intro 2061
intro 2062
mp 2060 974 2063
intro 2064
dne 2065
= 221 1278
imp 2067 89
all 2068
imp 2069 89
imp 225 2070
imp 1233 2071
spec 762 391 974
spec 2072 686 2073
mp 1154 2074 974
= 0 686
imp 2076 89
= 2 1155
imp 2078 89
all 2079
imp 2080 89
spec 1881 686 1882
spec 102 686 974
mp 2081 2082 2083
subst 196 0 686 974 1887
mp 1228 974 2085
intro 2086
mp 2077 2084 2087
mp 1233 2075 2088
mp 2053 2066 2089
mp 2008 974 974
intro 2091
intro 2092
mp 2049 2090 2093
intro 2094
dne 2095
mp 2008 2041 2096
* 1155 686
+ 2098 1
= 2099 132
imp 2100 89
all 2101
imp 2102 89
= 2000 2098
imp 2104 89
all 2105
imp 2106 89
* 1234 1155
= 2015 2108
imp 2109 89
all 2110
imp 2111 89
+ 2108 1
= 2113 5
imp 2114 89
all 2115
imp 2116 89
imp 2117 2019
imp 2112 2118
* 1234 1303
+ 2120 1
= 2121 17
imp 2122 89
all 2123
imp 2124 89
= 2121 5
imp 2126 89
all 2127
imp 2128 89
imp 113 2129
imp 2125 2130
all 2131
spec 130 1812 974
spec 2132 1648 2133
spec 2119 117 2134
= 1812 1648
= 1817 1
imp 2137 2019
spec 115 1812 974
spec 2138 1648 2139
= 1 2098
* 1 1155
= 1921 2142
spec 66 686 974
spec 2143 391 2144
refl 1648
law 2146
subst 2141 1648 1812 2145 2147
mp 2136 2140 2148
mp 2107 2135 2149
= 133 132
imp 2151 89
all 2152
imp 2153 89
= 2113 391
imp 2155 89
all 2156
imp 2157 89
+ 391 1
= 2159 5
imp 2160 89
all 2161
imp 2162 89
imp 2163 2117
imp 2158 2164
* 1303 1234
+ 2166 1
= 2167 17
imp 2168 89
all 2169
imp 2170 89
= 2167 5
imp 2172 89
all 2173
imp 2174 89
imp 113 2175
imp 2171 2176
all 2177
spec 130 1648 974
spec 2178 117 2179
spec 2165 117 2180
imp 1984 2103
imp 2103 1984
imp 2183 89
imp 2182 2184
= 1240 132
imp 2186 89
imp 1238 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 1233 2192
imp 2193 89
imp 1229 2194
imp 2195 89
imp 1297 889
* 1234 132
+ 2198 1
= 2199 391
imp 2200 89
imp 1307 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 1302 2206
imp 2207 89
imp 2197 2208
imp 2209 89
= 8 132
imp 2211 89
all 2212
imp 2213 89
= 1349 391
imp 2215 89
all 2216
imp 2217 89
imp 2214 2218
imp 2218 2214
imp 2220 89
imp 2219 2221
imp 2222 89
imp 2210 2223
imp 1302 2224
= 221 1303
imp 2226 89
all 2227
imp 2228 89
= 1234 0
imp 2230 271
= 7 1368
imp 2232 89
all 2233
imp 2234 89
* 1303 17
+ 2236 1
= 2237 686
imp 2238 89
imp 2235 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2229 2244
imp 2245 89
imp 2231 2246
imp 2247 89
* 1303 5
+ 2249 1
= 2250 686
imp 2251 89
all 2252
imp 2253 89
imp 209 2254
imp 2254 209
imp 2256 89
imp 2255 2257
imp 2258 89
imp 2248 2259
imp 2229 2260
all 2261
= 282 1155
imp 2263 89
imp 280 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 276 2269
imp 2270 89
imp 272 2271
imp 2272 89
= 796 1155
imp 2274 89
all 2275
imp 2276 89
imp 209 2277
imp 2277 209
imp 2279 89
imp 2278 2280
imp 2281 89
imp 2273 2282
imp 276 2283
all 2284
all 2285
spec 810 117 974
spec 2286 686 2287
spec 2262 17 2288
spec 2225 391 2289
mp 1233 2290 2088
mp 2196 2291 974
mp 2182 974 974
intro 2293
intro 2294
mp 2185 2292 2295
intro 2296
dne 2297
mp 1984 2298 974
mp 2103 2181 2299
= 117 117
= 132 1
imp 2302 2163
spec 115 117 974
spec 2303 117 2304
refl 117
law 2306
mp 2301 2305 2307
mp 2154 2300 2308
mp 2103 2150 2309
mp 2004 2097 2310
mp 1998 1999 2311
intro 2312
mp 1985 1994 2313
mp 1897 974 2314
imp 1228 650
* 1155 391
+ 2317 1
= 2318 1234
imp 2319 89
imp 1238 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 1233 2325
imp 2326 89
imp 2316 2327
imp 2328 89
= 1910 0
imp 1228 2330
+ 1853 117
* 1155 2332
+ 2333 1
= 2334 1234
imp 2335 89
imp 1238 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1233 2341
imp 2342 89
imp 2331 2343
imp 2344 89
= 2332 0
imp 1297 2346
+ 1239 132
* 1234 2348
+ 2349 1
= 2350 1303
imp 2351 89
imp 1307 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 1302 2357
imp 2358 89
imp 2347 2359
imp 2360 89
= 1349 1303
imp 2362 89
imp 1307 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 1302 2368
imp 2369 89
imp 1347 2370
imp 2371 89
= 2332 1
imp 2372 2373
imp 2361 2374
= 2237 1368
imp 2376 89
imp 2235 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2229 2382
imp 2383 89
imp 2231 2384
imp 2385 89
imp 2230 196
= 2250 1368
imp 2388 89
imp 2235 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2229 2394
imp 2395 89
imp 2387 2396
imp 2397 89
imp 2398 109
imp 2386 2399
all 2400
v n11
= 282 2402
imp 2403 89
imp 280 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 276 2409
imp 2410 89
imp 272 2411
imp 2412 89
= 796 2402
imp 2414 89
imp 280 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 276 2420
imp 2421 89
imp 812 2422
imp 2423 89
imp 2424 109
imp 2413 2425
all 2426
all 2427
spec 826 1155 974
spec 2428 686 2429
spec 2401 1910 2430
spec 2375 132 2431
* 686 1910
+ 2433 1
= 2434 1155
imp 2435 89
imp 1159 2436
imp 2437 89
imp 2338 2361
imp 2365 2386
all 2440
= 256 1368
imp 2442 89
imp 255 2443
imp 2444 89
imp 2445 2413
all 2446
all 2447
spec 297 1155 974
spec 2448 686 2449
spec 2441 1910 2450
spec 2439 1 2451
mp 1159 974 974
+ 2333 5
= 2454 1
+ 1822 1854
* 1817 17
+ 1239 5
+ 2457 2458
= 2459 1
+ 1822 117
imp 2060 89
imp 2054 271
= 7 2010
imp 2464 89
all 2465
imp 2466 89
+ 2457 1
= 2468 1234
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2053 2475
imp 2476 89
imp 2463 2477
imp 2478 89
= 1817 0
imp 2480 270
= 221 2010
imp 2482 89
all 2483
imp 2484 89
= 7 2120
imp 2486 89
all 2487
imp 2488 89
* 2010 117
+ 2490 1
= 2491 1303
imp 2492 89
imp 2489 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2485 2498
imp 2499 89
imp 2481 2500
imp 2501 89
= 1 1234
imp 2480 2503
* 2010 1
+ 2505 5
= 2506 1303
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2467 2511
imp 2512 89
imp 2485 2513
imp 2514 89
imp 2504 2515
imp 2516 89
imp 2517 2469
imp 2502 2518
= 2010 0
imp 2520 271
= 221 2120
imp 2522 89
all 2523
imp 2524 89
* 1303 1368
= 7 2526
imp 2527 89
all 2528
imp 2529 89
* 2120 17
+ 2531 1
= 2532 1368
imp 2533 89
imp 2530 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2525 2539
imp 2540 89
imp 2521 2541
imp 2542 89
= 1 1303
imp 2520 2544
* 2120 1
+ 2546 5
= 2547 1368
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2489 2552
imp 2553 89
imp 2525 2554
imp 2555 89
imp 2545 2556
imp 2557 89
* 2010 5
+ 2559 1
= 2560 1303
imp 2558 2561
imp 2543 2562
all 2563
= 1 1368
imp 270 2565
= 447 2402
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 255 2571
imp 2572 89
imp 276 2573
imp 2574 89
imp 2566 2575
imp 2576 89
imp 2577 2442
imp 2413 2578
all 2579
all 2580
spec 470 1155 974
spec 2581 1812 2582
spec 2564 5 2583
spec 2519 117 2584
mp 2479 2585 974
mp 2462 2586 974
= 2459 2468
refl 2456
law 2589
subst 2588 1854 117 974 2590
subst 2460 2461 1155 2587 2591
* 5 1812
* 17 686
+ 2593 2594
+ 1 2595
= 1 2459
+ 1 2594
+ 2593 2598
* 17 1817
+ 2600 8
+ 2600 1
+ 5 2602
= 2601 2603
* 117 2010
+ 2605 8
+ 2605 1
+ 5 2607
= 2606 2608
all 2609
spec 34 2593 974
spec 2610 1 2611
spec 2604 2594 2612
+ 2593 1854
+ 2600 2458
= 2615 2602
= 2458 1
+ 2594 1
+ 1321 1
+ 1 1321
= 2619 2620
spec 15 2594 974
spec 2621 1 2622
= 2458 13
spec 2143 17 2144
refl 1854
law 2626
subst 2624 1853 2594 2625 2627
subst 2617 2618 2598 2623 2628
refl 2614
law 2630
subst 2616 1854 2598 2629 2631
+ 1 2458
= 2459 2633
= 2457 1
* 5 686
* 391 2636
* 17 1155
* 686 2638
= 2639 1
* 5 391
* 2641 686
* 2594 1
* 17 689
= 2643 2644
* 153 1
* 117 59
= 2646 2647
all 2648
spec 86 5 974
spec 2649 391 2650
spec 2645 686 2651
* 520 686
* 1853 1155
= 2654 2142
* 1 686
= 689 2656
spec 66 391 974
spec 2657 5 2658
refl 2653
law 2660
subst 2655 520 2641 2659 2661
= 1 2654
* 1853 1
* 686 70
= 2664 2665
* 1278 1
* 1155 59
= 2667 2668
all 2669
spec 86 391 974
spec 2670 5 2671
spec 2666 686 2672
subst 2663 2653 2637 2673 2661
subst 2640 2653 2642 2662 2674
subst 2640 2642 2593 2652 2675
* 391 687
* 1155 17
* 686 2678
= 2679 689
spec 2143 5 2144
refl 2677
law 2682
subst 2680 687 2636 2681 2683
* 686 1921
= 2042 2685
spec 2670 686 2671
spec 2686 5 2687
subst 2635 2677 2637 2684 2688
subst 2635 2637 2593 2676 2689
subst 2634 1822 2593 2690 2590
subst 2460 2614 2599 2632 2691
subst 2460 2599 2596 2613 2692
subst 2597 2456 2596 2693 2590
+ 2595 1
+ 2600 1321
+ 2696 5
= 2697 1
+ 2593 2618
+ 1321 5
+ 2600 2700
= 2701 2602
refl 2699
law 2703
subst 2702 2618 2598 2623 2704
+ 2696 1
+ 2600 2619
= 2706 2707
+ 2605 5
+ 2709 1
= 2710 2606
all 2711
spec 23 2593 974
spec 2712 2594 2713
spec 2708 1 2714
subst 2698 2699 2599 2705 2715
subst 2698 2599 2596 2613 2716
= 2454 13
= 2333 1
+ 2641 17
* 686 2720
+ 2594 117
* 1155 2722
= 2723 1
* 686 2641
+ 2725 1853
* 1155 2594
+ 2727 1239
= 2728 1
+ 2593 1853
+ 2600 1239
= 2731 2602
refl 2730
law 2733
subst 2732 1853 2594 2625 2734
+ 1 1239
= 2728 2736
= 2727 1
* 5 1648
* 17 2098
= 2740 70
refl 2739
law 2742
subst 2741 1648 1812 2145 2743
* 2636 391
* 2638 1
* 17 1921
= 2746 2747
spec 2649 686 2650
spec 2748 391 2749
* 687 391
* 2678 686
= 2752 2656
refl 2751
law 2754
subst 2753 687 2636 2681 2755
= 1 2752
* 2678 1
* 1155 70
= 2758 2759
* 1348 1
* 1234 59
= 2761 2762
all 2763
spec 86 686 974
spec 2764 5 2765
spec 2760 391 2766
subst 2757 2751 2725 2767 2755
subst 2738 2751 2745 2756 2768
subst 2738 2745 2739 2750 2769
subst 2738 2739 2593 2744 2770
refl 2726
law 2772
subst 2737 2725 2593 2771 2773
subst 2729 2730 2595 2735 2774
* 1155 2618
+ 2727 1921
= 2776 2777
* 1234 8
+ 1348 1941
= 2779 2780
all 2781
spec 74 686 974
spec 2782 2641 2783
spec 2778 17 2784
subst 2724 2726 2595 2775 2785
= 2333 1921
+ 1 117
= 2332 2788
refl 1910
law 2790
subst 2789 520 2641 2659 2791
refl 2433
law 2793
subst 2787 1910 2720 2792 2794
subst 2719 2721 2595 2786 2795
refl 2434
law 2797
subst 2718 2433 2595 2796 2798
subst 2455 2695 2596 2717 2799
subst 2455 2596 2456 2694 2800
subst 2455 2456 1155 2592 2801
mp 2435 2453 2802
intro 2803
mp 2438 2452 2804
mp 2345 2432 2805
mp 2329 2806 974
mp 1911 2315 2807
intro 2808
mp 1914 1979 2809
intro 2810
mp 1855 974 974
intro 2812
intro 2813
mp 1857 974 2814
intro 2815
dne 2816
mp 1855 2811 2817
intro 2818
intro 2453
intro 2820
mp 1857 974 2821
intro 2822
dne 2823
mp 1159 2819 2824
intro 2825
mp 1858 2826 974
mp 1909 974 2827
intro 2828
gen 2829
mp 1860 1892 2830
intro 2831
dne 2832
mp 672 974 2833
intro 2834
gen 2835
mp 1836 1852 2836
intro 2837
dne 2838
mp 902 974 2839
intro 2840
imp 650 109
= 661 5
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 660 2847
imp 2848 89
imp 656 2849
imp 2850 89
imp 2842 2851
imp 2852 89
mp 832 974 974
intro 2854
intro 2855
mp 848 974 2856
intro 2857
dne 2858
mp 650 2859 974
refl 17
law 2861
subst 445 17 0 2860 2862
= 674 0
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 426 2868
imp 2869 89
imp 656 2870
imp 2871 89
imp 876 2872
imp 2873 89
mp 876 974 974
intro 2875
intro 2876
mp 887 974 2877
intro 2878
dne 2879
mp 650 2880 974
refl 1
law 2882
subst 1027 1 0 2881 2883
* 117 0
+ 2885 0
= 2886 0
imp 2887 89
imp 831 2888
imp 2889 89
* 132 0
+ 2891 1
= 2892 0
imp 2893 89
imp 426 2894
imp 2895 89
imp 2896 2874
= 877 0
imp 2898 89
imp 836 2899
imp 2900 89
+ 689 5
= 2902 0
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 836 2907
imp 2908 89
imp 1154 2909
imp 2910 89
imp 1198 2911
imp 2912 89
imp 2901 2913
all 2914
= 256 0
imp 2916 89
imp 255 2917
imp 2918 89
= 447 0
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 255 2924
imp 2925 89
imp 276 2926
imp 2927 89
imp 812 2928
imp 2929 89
imp 2919 2930
all 2931
all 2932
spec 501 0 974
spec 2933 117 2934
spec 2915 0 2935
spec 2897 0 2936
mp 831 974 974
+ 2891 0
= 2939 1
+ 0 0
add0 0
law 2942
+ 1 0
= 2939 2944
mul0 117
law 2946
refl 2886
law 2948
subst 2945 2885 0 2947 2949
subst 2940 2941 0 2943 2950
mp 2887 2938 2951
intro 2952
mp 2890 2937 2953
subst 2874 0 1 2884 2954
subst 2853 0 17 2863 2955
mp 902 974 2956
intro 2957
mp 1809 2841 2958
intro 2959
dne 2960
intro 2961
intro 2962
intro 2963
intro 2964
gen 2965
gen 2966
gen 2967
gen 2968
gen 2969
gen 2970
mp 912 1808 2971
intro 2972
imp 270 89
mp 290 974 974
intro 2975
intro 2976
mp 292 974 2977
intro 2978
dne 2979
= 0 17
imp 2981 89
= 2 117
imp 2983 89
all 2984
imp 2985 89
spec 1881 17 1882
spec 102 17 974
mp 2986 2987 2988
subst 196 0 17 974 1887
mp 270 974 2990
intro 2991
mp 2982 2989 2992
mp 276 2980 2993
= 152 391
imp 2995 89
imp 426 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 831 3001
imp 3002 89
imp 1058 3003
mp 3002 974 974
intro 3005
intro 3006
mp 3004 974 3007
intro 3008
dne 3009
= 0 117
imp 3011 89
= 2 132
imp 3013 89
all 3014
imp 3015 89
spec 1881 117 1882
spec 102 117 974
mp 3016 3017 3018
subst 196 0 117 974 1887
mp 889 974 3020
intro 3021
mp 3012 3019 3022
mp 831 3010 3023
= 117 17
imp 3025 192
+ 417 5
= 3027 391
imp 3028 89
imp 660 3029
imp 3030 89
+ 1601 17
= 3032 686
imp 3033 89
imp 1897 3034
imp 3035 89
= 132 117
imp 3037 434
imp 3038 89
imp 842 3039
imp 3036 3040
= 390 1155
imp 3042 89
all 3043
imp 3044 89
+ 1648 117
= 3046 1155
imp 3047 89
imp 3045 3048
imp 3049 89
= 1199 1155
imp 3051 89
imp 1159 3052
imp 3053 89
= 391 5
= 117 1
imp 3056 89
imp 3055 3057
imp 3058 89
imp 3054 3059
imp 3050 3060
all 3061
= 412 1234
imp 3063 89
all 3064
imp 3065 89
+ 2098 17
= 3067 1234
imp 3068 89
imp 3066 3069
imp 3070 89
= 1279 1234
imp 3072 89
imp 1238 3073
imp 3074 89
= 686 5
imp 3076 434
imp 3077 89
imp 3075 3078
imp 3071 3079
all 3080
all 3081
= 412 1303
imp 3083 89
all 3084
imp 3085 89
+ 1308 17
= 3087 1303
imp 3088 89
imp 3086 3089
imp 3090 89
imp 2365 436
imp 3091 3092
all 3093
all 3094
all 3095
= 418 1368
imp 3097 89
imp 416 3098
imp 3099 89
= 427 1368
imp 3101 89
imp 426 3102
imp 3103 89
imp 3104 436
imp 3100 3105
all 3106
all 3107
all 3108
all 3109
spec 443 391 974
spec 3110 132 3111
spec 3096 117 3112
spec 3082 5 3113
spec 3062 17 3114
spec 3041 1 3115
mp 3031 3116 974
mp 2998 3117 974
mp 3025 974 974
intro 3119
intro 3120
mp 3026 3118 3121
intro 3122
dne 3123
intro 3124
mp 2995 974 974
intro 3126
intro 3127
mp 2997 974 3128
intro 3129
dne 3130
mp 2995 3125 3131
intro 3132
mp 426 974 974
intro 3134
intro 3135
mp 2997 974 3136
intro 3137
dne 3138
mp 426 3133 3139
intro 3140
mp 2998 3141 974
mp 3025 974 3142
intro 3143
gen 3144
mp 3000 3024 3145
intro 3146
dne 3147
intro 3148
mp 283 974 974
intro 3150
intro 3151
mp 285 974 3152
intro 3153
dne 3154
mp 283 3149 3155
intro 3156
mp 280 974 974
intro 3158
intro 3159
mp 285 974 3160
intro 3161
dne 3162
mp 280 3157 3163
intro 3164
mp 286 3165 974
mp 37 974 3166
intro 3167
gen 3168
mp 288 2994 3169
intro 3170
dne 3171
mp 109 974 3172
intro 3173
mp 812 974 974
intro 3175
intro 3176
mp 820 974 3177
intro 3178
dne 3179
mp 270 3180 974
subst 1027 1 0 3181 2883
mp 272 974 974
intro 3183
intro 3184
mp 292 974 3185
intro 3186
dne 3187
mp 270 3188 974
subst 433 0 1 3182 3189
mp 109 974 3190
intro 3191
mp 2974 3174 3192
intro 3193
dne 3194
intro 3195
intro 3196
gen 3197
gen 3198
gen 3199
gen 3200
mp 827 2973 3201
intro 3202
all 284
imp 3204 89
= 796 281
imp 3206 89
all 3207
imp 3208 89
= 152 417
imp 3210 89
all 3211
imp 3212 89
= 1588 5
imp 3214 89
all 3215
imp 3216 89
= 152 5
imp 3218 89
all 3219
imp 3220 89
imp 3217 3221
imp 3213 3222
= 838 17
imp 3224 89
all 3225
imp 3226 89
= 838 5
imp 3228 89
all 3229
imp 3230 89
imp 113 3231
imp 3227 3232
all 3233
spec 130 70 974
spec 3234 69 3235
spec 3223 117 3236
= 118 117
imp 3238 89
all 3239
imp 3240 89
= 152 358
imp 3242 89
all 3243
imp 3244 89
imp 113 3245
imp 2154 3246
= 2159 391
imp 3248 89
all 3249
imp 3250 89
= 1097 520
imp 3252 89
all 3253
imp 3254 89
imp 113 3255
imp 3251 3256
all 3257
= 1854 153
imp 3259 89
all 3260
imp 3261 89
imp 113 3262
imp 1984 3263
all 3264
all 3265
spec 162 17 974
spec 3266 17 3267
spec 3258 1 3268
spec 3247 5 3269
spec 97 17 974
mp 3241 3270 3271
mp 209 3272 974
mp 3209 3237 3273
all 429
imp 3275 89
imp 982 3276
all 986
imp 3278 89
imp 995 3279
all 3280
spec 768 117 974
spec 3281 17 3282
spec 3277 5 3283
mp 293 3284 974
mp 3205 3274 3285
intro 3286
mp 801 974 3287
= 390 153
imp 3289 89
all 3290
imp 3291 89
= 2009 151
imp 3293 89
all 3294
imp 3295 89
imp 3221 2023
imp 3296 3297
spec 2038 70 2039
spec 3298 117 3299
* 117 173
+ 3301 1
= 3302 153
imp 3303 89
all 3304
imp 3305 89
= 390 3301
imp 3307 89
all 3308
imp 3309 89
* 132 233
= 2009 3311
imp 3312 89
all 3313
imp 3314 89
+ 3311 1
= 3316 5
imp 3317 89
all 3318
imp 3319 89
imp 3320 2023
imp 3315 3321
spec 2038 786 2039
spec 3322 70 3323
* 132 6
= 2009 3325
imp 3326 89
all 3327
imp 3328 89
imp 982 3329
imp 831 3330
= 2027 786
imp 3332 89
all 3333
imp 3334 89
imp 995 3335
imp 303 3336
all 3337
spec 794 117 974
spec 3338 17 3339
spec 3331 5 3340
mp 276 3341 974
mp 293 3342 974
mp 3310 3324 3343
= 412 5
imp 3345 89
all 3346
imp 3347 89
= 3316 358
imp 3349 89
all 3350
imp 3351 89
imp 3348 3352
imp 2154 3353
spec 3258 6 3268
spec 3354 1 3355
mp 3241 3356 3271
imp 209 89
spec 387 1 974
spec 386 5 3359
mp 3358 3360 974
mp 191 3357 3361
mp 3306 3344 3362
mp 3292 3300 3363
mp 800 3364 974
mp 1998 1999 3365
intro 3366
dne 3367
intro 3368
mp 802 3288 3369
intro 3370
intro 3371
intro 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 811 3203 3377
intro 3378
mp 304 974 974
intro 3380
intro 3381
mp 306 974 3382
intro 3383
dne 3384
mp 303 3385 974
+ 5 281
s 3387
+ 3388 1
= 3389 3301
imp 3390 89
all 3391
imp 3392 89
= 390 3388
imp 3394 89
all 3395
imp 3396 89
+ 17 417
s 3398
= 2009 3399
imp 3400 89
all 3401
imp 3402 89
+ 3399 1
= 3404 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 2023
imp 3403 3409
+ 1 69
s 3411
spec 2038 3412 2039
spec 3410 786 3413
= 233 3412
= 389 1
imp 3416 2023
spec 115 233 974
spec 3417 3412 3418
= 389 198
+ 281 5
= 3421 1
* 5 17
+ 1 3423
= 1 3387
= 3387 8
* 1 117
= 319 3427
spec 66 17 974
spec 3428 5 3429
refl 3411
law 3431
subst 3426 69 3423 3430 3432
subst 3425 3411 3424 3433 3432
+ 3423 1
* 17 117
+ 3436 1
+ 1 3436
= 3437 3438
spec 15 3423 974
spec 3439 1 3440
= 3421 13
refl 256
law 3443
subst 3442 69 3423 3430 3444
subst 3422 3435 3424 3441 3445
subst 3422 3424 3411 3434 3446
= 1 3421
subst 3448 256 117 974 3444
subst 2302 256 3411 3447 3449
refl 233
law 3451
subst 3420 117 3411 3450 3452
mp 3415 3419 3453
mp 3397 3414 3454
+ 117 281
+ 3456 1
= 3457 3301
imp 3458 89
all 3459
imp 3460 89
= 3389 3456
imp 3462 89
all 3463
imp 3464 89
+ 132 417
= 3404 3466
imp 3467 89
all 3468
imp 3469 89
+ 3466 1
= 3471 5
imp 3472 89
all 3473
imp 3474 89
imp 3475 3408
imp 3470 3476
+ 117 1601
s 3478
+ 3479 1
= 3480 17
imp 3481 89
all 3482
imp 3483 89
= 3480 5
imp 3485 89
all 3486
imp 3487 89
imp 113 3488
imp 3484 3489
all 3490
+ 17 69
spec 130 3412 974
spec 3491 3492 3493
spec 3477 786 3494
= 282 281
imp 3496 89
all 3497
imp 3498 89
= 174 132
imp 3500 89
all 3501
imp 3502 89
+ 132 5
= 3404 3504
imp 3505 89
all 3506
imp 3507 89
imp 3217 3508
imp 3503 3509
s 554
+ 3511 1
+ 391 5
= 3512 3513
imp 3514 89
all 3515
imp 3516 89
imp 113 3517
imp 416 3518
all 3519
spec 784 1 974
spec 783 17 3521
spec 3520 69 3522
spec 3510 69 3523
mp 255 3524 974
spec 97 69 974
mp 3499 3525 3526
mp 3465 3495 3527
= 3492 786
= 3456 1
imp 3530 3475
spec 115 3492 974
spec 3531 786 3532
+ 3423 17
= 1 3301
= 3301 1
* 17 1750
+ 51 17
* 117 3538
= 3539 1
+ 17 3423
= 118 2788
spec 15 17 974
spec 3542 3423 3543
* 17 51
+ 3545 69
* 117 51
+ 3547 281
= 3548 1
= 3456 118
refl 3492
law 3551
subst 3550 69 3423 3430 3552
+ 1 281
= 3548 3554
spec 53 17 974
refl 3546
law 3557
subst 3555 3545 17 3556 3558
subst 3549 3492 3541 3553 3559
* 117 221
+ 3547 319
= 3561 3562
* 132 8
+ 358 360
= 3564 3565
all 3566
spec 74 17 974
spec 3567 51 3568
spec 3563 5 3569
subst 3540 3546 3541 3560 3570
subst 3540 3541 3534 3544 3571
= 3301 319
= 173 1
+ 5 51
= 25 42
spec 15 5 974
spec 3576 51 3577
+ 17 51
= 1 3579
= 3579 1
+ 5 0
s 3582
+ 17 0
s 3584
= 3585 198
add0 5
law 3587
refl 3583
law 3589
subst 3586 3582 5 3588 3590
addS 5 0
law 3592
subst 3581 3583 6 3591 3593
refl 3575
law 3595
subst 3580 3575 6 3594 3596
subst 3574 3575 1750 3578 3597
refl 786
law 3599
subst 3573 6 1750 3598 3600
subst 3536 3537 3534 3572 3601
subst 3535 786 3534 3602 3600
subst 3530 3541 3534 3544 3553
subst 3530 3534 786 3603 3604
mp 3529 3533 3605
mp 3461 3528 3606
mp 3393 3455 3607
intro 3608
mp 257 974 974
intro 3610
intro 3611
mp 259 974 3612
intro 3613
dne 3614
mp 257 3609 3615
intro 3616
mp 255 974 974
intro 3618
intro 3619
mp 259 974 3620
intro 3621
dne 3622
mp 255 3617 3623
intro 3624
mp 260 3625 974
mp 3310 974 3626
intro 3627
gen 3628
mp 262 3386 3629
intro 3630
dne 3631
intro 3632
intro 3633
gen 3634
gen 3635
gen 3636
mp 795 3379 3637
intro 3638
+ 389 17
+ 3640 1
= 3641 140
imp 3642 89
all 3643
imp 3644 89
= 775 3640
imp 3646 89
all 3647
imp 3648 89
+ 391 117
s 3650
+ 3651 1
+ 392 117
= 3652 3653
imp 3654 89
all 3655
imp 3656 89
+ 3653 1
= 3658 5
imp 3659 89
all 3660
imp 3661 89
= 3652 5
imp 3663 89
all 3664
imp 3665 89
imp 3662 3666
imp 3657 3667
+ 686 132
s 3669
+ 3670 1
= 3671 17
imp 3672 89
all 3673
imp 3674 89
= 3671 5
imp 3676 89
all 3677
imp 3678 89
imp 113 3679
imp 3675 3680
all 3681
+ 233 5
s 140
spec 130 3684 974
spec 3682 3683 3685
spec 3668 25 3686
= 3684 3683
= 774 1
imp 3689 3666
spec 115 3684 974
spec 3690 3683 3691
= 1 3640
s 133
= 390 3694
spec 11 117 974
spec 3695 5 3696
refl 3683
law 3698
subst 3693 3683 3684 3697 3699
mp 3688 3692 3700
mp 3649 3687 3701
= 2009 132
imp 3703 89
all 3704
imp 3705 89
= 3658 3504
imp 3707 89
all 3708
imp 3709 89
imp 126 3710
imp 3706 3711
= 2027 391
imp 3713 89
all 3714
imp 3715 89
+ 2026 17
+ 3717 1
= 3718 3513
imp 3719 89
all 3720
imp 3721 89
imp 113 3722
imp 3716 3723
all 3724
s 1155
+ 3726 1
= 3727 117
imp 3728 89
all 3729
imp 3730 89
+ 3726 17
+ 3732 1
= 3733 140
imp 3734 89
all 3735
imp 3736 89
imp 113 3737
imp 3731 3738
all 3739
all 3740
spec 149 233 974
spec 3741 17 3742
spec 3725 5 3743
spec 3712 1 3744
mp 773 3745 974
mp 113 3746 974
mp 3645 3702 3747
intro 3748
intro 3749
gen 3750
gen 3751
gen 3752
gen 3753
mp 785 3639 3754
intro 3755
imp 458 89
all 3757
spec 1487 5 1489
spec 284 1 974
imp 889 1472
= 891 391
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 280 3766
imp 3767 89
imp 831 3768
imp 3769 89
imp 3761 3770
imp 3771 89
imp 3772 283
imp 1599 3773
imp 650 1919
= 674 686
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 426 3780
imp 3781 89
imp 656 3782
imp 3783 89
imp 3775 3784
imp 3785 89
imp 3786 428
imp 1108 3787
all 3788
imp 270 1939
= 447 1155
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 255 3795
imp 3796 89
imp 276 3797
imp 3798 89
imp 3790 3799
imp 3800 89
imp 3801 985
imp 2273 3802
all 3803
all 3804
spec 470 117 974
spec 3805 17 3806
spec 3789 5 3807
spec 3774 1 3808
mp 293 3809 974
mp 458 3810 974
mp 257 3760 3811
intro 3812
mp 3205 974 3813
intro 3814
gen 3815
mp 3758 3759 3816
intro 3817
dne 3818
intro 3819
gen 3820
gen 3821
gen 3822
mp 769 3756 3823
intro 3824
* 51 51
+ 3826 1
= 3827 69
imp 3828 89
all 3829
imp 3830 89
= 221 3826
imp 3832 89
all 3833
imp 3834 89
= 3827 5
imp 3836 89
all 3837
imp 3838 89
imp 3839 225
imp 3835 3840
imp 113 225
imp 303 3842
all 3843
spec 130 51 974
spec 3844 3826 3845
spec 3841 59 3846
= 51 3826
= 51 1
imp 3849 225
spec 115 51 974
spec 3850 3826 3851
= 1 3826
spec 56 51 974
refl 3826
law 3855
subst 3853 3826 51 3854 3856
mp 3848 3852 3857
mp 3835 3847 3858
= 3827 153
imp 3860 89
all 3861
imp 3862 89
imp 225 3863
imp 276 3864
* 51 17
+ 3866 1
= 3867 358
imp 3868 89
all 3869
imp 3870 89
imp 113 3871
imp 831 3872
all 3873
= 3867 153
imp 3875 89
all 3876
imp 3877 89
imp 113 3878
imp 276 3879
all 3880
all 3881
spec 162 51 974
spec 3882 5 3883
spec 3874 51 3884
spec 3865 1 3885
mp 303 3886 974
mp 225 3887 974
mp 3831 3859 3888
intro 3889
intro 3890
gen 3891
gen 3892
mp 763 3825 3893
intro 3894
+ 132 153
= 3896 343
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
+ 0 360
= 369 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 331
spec 356 5 974
spec 3912 17 3913
+ 391 358
= 3915 361
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
+ 17 520
= 3923 533
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 609 3930
all 3931
spec 380 5 974
spec 3932 1 3933
spec 378 17 3934
+ 391 360
= 369 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 458 3943
+ 686 319
= 342 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 1484 3952
all 3953
spec 496 17 974
spec 3954 5 3955
spec 3944 1 3956
mp 485 3957 974
mp 493 3935 3958
subst 3922 1 0 974 3959
mp 3903 3914 3960
intro 3961
mp 747 974 3962
imp 2930 89
all 3964
imp 739 89
all 3966
imp 3967 89
spec 506 0 974
spec 3968 5 3969
= 891 0
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 280 3975
imp 3976 89
imp 831 3977
imp 3978 89
imp 975 3979
imp 3980 89
imp 3981 196
spec 741 17 974
spec 3982 1 3983
mp 2930 3984 974
= 3915 3904
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 109
imp 109 3992
imp 3994 89
imp 3993 3995
imp 889 1071
= 412 132
imp 3998 89
all 3999
imp 4000 89
+ 360 117
= 4002 391
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 831 4009
imp 4010 89
imp 3997 4011
imp 4012 89
+ 686 520
+ 0 523
= 4014 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 433
imp 433 4022
imp 4024 89
imp 4023 4025
imp 4026 89
imp 3981 4027
imp 4013 4028
imp 650 852
= 661 686
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 660 4035
imp 4036 89
imp 656 4037
imp 4038 89
imp 4030 4039
imp 4040 89
+ 1155 687
+ 0 689
= 4042 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 109
imp 109 4050
imp 4052 89
imp 4051 4053
imp 4054 89
imp 2874 4055
imp 4041 4056
all 4057
imp 1149 1174
= 174 686
imp 4060 89
all 4061
imp 4062 89
+ 689 17
= 4064 1155
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 1154 4071
imp 4072 89
imp 4059 4073
imp 4074 89
imp 1149 472
= 2902 117
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 836 4081
imp 4082 89
imp 1154 4083
imp 4084 89
imp 4076 4085
imp 4086 89
+ 1234 1278
+ 132 1921
= 4088 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 109
imp 109 4096
imp 4098 89
imp 4097 4099
imp 4100 89
imp 4087 4101
imp 4075 4102
all 4103
all 4104
imp 1228 651
= 174 1155
imp 4107 89
all 4108
imp 4109 89
+ 1921 17
= 4111 132
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 1233 4118
imp 4119 89
imp 4106 4120
imp 4121 89
imp 1228 472
= 1922 117
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 1159 4128
imp 4129 89
imp 1233 4130
imp 4131 89
imp 4123 4132
imp 4133 89
+ 391 1348
+ 132 1941
= 4135 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 109
imp 109 4143
imp 4145 89
imp 4144 4146
imp 4147 89
imp 4134 4148
imp 4122 4149
all 4150
all 4151
all 4152
spec 708 17 974
spec 4153 117 4154
spec 4105 0 4155
spec 4058 5 4156
spec 4029 1 4157
mp 722 4158 974
mp 2930 4159 974
mp 3993 974 974
intro 4161
intro 4162
mp 3996 4160 4163
intro 4164
dne 4165
= 319 132
imp 4167 89
all 4168
imp 4169 89
= 360 5
imp 4171 89
all 4172
imp 4173 89
= 3923 4015
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4174 4181
spec 552 17 974
spec 4182 117 4183
mp 4170 4184 974
mp 3992 4166 4185
subst 433 1 0 3985 4186
mp 271 974 4187
intro 4188
gen 4189
mp 3965 3970 4190
intro 4191
dne 4192
intro 4193
mp 748 3963 4194
intro 4195
intro 4196
gen 4197
gen 4198
gen 4199
mp 755 3895 4200
intro 4201
= 0 0
imp 271 4203
+ 70 0
= 4205 0
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 303 4210
imp 4211 89
imp 303 4212
imp 4213 89
imp 4204 4214
imp 4215 89
= 711 0
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 594 4221
imp 4222 89
imp 276 4223
imp 4224 89
imp 272 4225
imp 4226 89
imp 2930 109
imp 4227 4228
+ 360 17
= 4230 0
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 3503 4235
imp 4236 89
imp 831 4237
imp 4238 89
imp 1058 4239
imp 4240 89
imp 3981 109
imp 4241 4242
all 4243
all 4229
all 4245
spec 727 0 974
spec 4246 5 4247
spec 4244 1 4248
spec 4229 0 4249
mp 739 4250 974
intro 1887
mp 4204 974 4252
mp 303 974 974
* 5 0
+ 4255 0
= 4256 0
spec 4207 0 974
* 17 0
+ 4259 0
= 4260 1
= 4260 2944
mul0 5
law 4263
refl 4256
law 4265
subst 4262 4255 0 4264 4266
subst 4261 2941 0 2943 4267
mp 4257 4258 4268
intro 4269
mp 4209 4254 4270
intro 4271
intro 4272
mp 4213 4253 4273
intro 4274
mp 4216 4251 4275
intro 4276
gen 4277
gen 4278
mp 742 4202 4279
intro 4280
imp 4001 713
imp 4282 89
= 4230 391
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 3503 4288
imp 4289 89
imp 416 4285
imp 4291 89
imp 3025 89
imp 109 4293
= 390 391
imp 4295 89
all 4296
imp 4297 89
+ 358 117
= 4299 391
imp 4300 89
imp 4298 4301
imp 4302 89
= 2009 686
imp 4304 89
all 4305
imp 4306 89
+ 1096 132
= 4308 686
imp 4309 89
imp 4307 4310
imp 4311 89
imp 2302 89
imp 37 4313
imp 4314 89
imp 1428 4315
imp 4312 4316
= 2027 1155
imp 4318 89
all 4319
imp 4320 89
+ 1160 391
= 4322 1155
imp 4323 89
imp 4321 4324
imp 4325 89
= 391 1
imp 4327 89
imp 432 4328
imp 4329 89
imp 3054 4330
imp 4326 4331
all 4332
* 1155 132
+ 4334 17
= 4335 1234
imp 4336 89
imp 3066 4337
imp 4338 89
= 132 5
imp 4340 434
imp 4341 89
imp 3075 4342
imp 4339 4343
all 4344
all 4345
spec 3096 5 3112
spec 4346 117 4347
spec 4333 1 4348
spec 4317 17 4349
mp 4303 4350 974
mp 4292 4351 974
mp 4294 4352 3121
intro 4353
dne 4354
intro 4355
mp 416 974 974
mp 4284 4357 974
intro 4358
mp 4292 4356 4359
mp 3025 974 4360
intro 4361
gen 4362
mp 4286 974 4363
intro 4364
dne 4365
intro 4366
mp 4287 974 974
intro 4368
intro 4369
mp 4289 974 4370
intro 4371
dne 4372
mp 4287 4367 4373
intro 4374
mp 3503 974 974
intro 4376
intro 4377
mp 4289 974 4378
intro 4379
dne 4380
mp 3503 4375 4381
intro 4382
imp 889 1569
imp 831 4290
imp 4385 89
imp 4384 4386
mp 4385 974 974
intro 4388
intro 4389
mp 4387 974 4390
intro 4391
dne 4392
mp 831 4393 3023
mp 4290 4383 4394
intro 4395
mp 4001 974 974
mp 712 4397 974
intro 4398
mp 4283 4396 4399
mp 37 974 4400
intro 4401
gen 4402
mp 714 974 4403
intro 4404
dne 4405
intro 4406
mp 715 974 974
intro 4408
intro 4409
mp 717 974 4410
intro 4411
dne 4412
mp 715 4407 4413
intro 4414
mp 594 974 974
intro 4416
intro 4417
mp 717 974 4418
intro 4419
dne 4420
mp 594 4415 4421
intro 4422
mp 719 974 974
intro 4424
intro 4425
mp 721 974 4426
intro 4427
dne 4428
mp 276 4429 2993
mp 718 4423 4430
mp 109 974 4431
intro 4432
mp 446 974 974
intro 4434
intro 4435
mp 457 974 4436
intro 4437
dne 4438
mp 270 4439 974
subst 1027 1 117 4440 2883
mp 710 974 974
intro 4442
intro 4443
mp 721 974 4444
intro 4445
dne 4446
mp 270 4447 974
subst 433 117 1 4441 4448
mp 109 974 4449
intro 4450
mp 2974 4433 4451
intro 4452
dne 4453
intro 4454
intro 4455
gen 4456
gen 4457
gen 4458
gen 4459
mp 728 4281 4460
intro 4461
+ 117 687
+ 17 689
= 4463 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
+ 132 1278
+ 17 1921
= 4472 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 836 433
imp 1897 4481
imp 4480 4482
+ 117 1348
+ 17 1941
= 4484 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 1159 109
imp 4110 4493
imp 4492 4494
all 4495
spec 599 132 974
spec 4496 5 4497
spec 4483 1 4498
= 688 4464
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
+ 391 689
= 4463 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
+ 686 1921
= 4472 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
+ 686 1278
= 4523 4473
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 4480
imp 4522 4531
+ 117 1941
= 4135 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
= 4135 4485
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4492 4547
imp 4540 4548
all 4549
+ 132 2249
* 1303 1
+ 117 4552
= 4551 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
+ 117 2249
+ 17 4552
= 4561 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 4551 4562
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4569 4576
imp 4560 4577
all 4578
all 4579
spec 621 132 974
spec 4580 5 4581
spec 4550 117 4582
spec 4532 1 4583
imp 1149 1472
= 2902 391
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 836 4590
imp 4591 89
imp 1154 4592
imp 4593 89
imp 4585 4594
imp 4595 89
+ 17 1278
= 4597 4515
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4596 4604
imp 271 1919
= 474 686
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 385 4611
imp 4612 89
imp 303 4613
imp 4614 89
imp 4606 4615
imp 4616 89
+ 1155 319
= 342 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4617 4625
all 4626
spec 496 117 974
spec 4627 132 4628
spec 4605 5 4629
mp 672 4630 974
mp 4514 4584 4631
+ 132 687
= 4633 4464
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
+ 391 1921
= 4523 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
+ 391 1278
= 4649 4473
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 4530
imp 4648 4657
+ 1155 1348
= 4659 4533
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
= 4659 4485
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4492 4673
imp 4666 4674
all 4675
spec 4580 117 4581
spec 4676 17 4677
spec 4658 1 4678
mp 697 4679 974
+ 17 687
= 4681 690
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
+ 117 1278
= 4689 4473
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
+ 117 1921
= 4597 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4696 4704
+ 17 1348
= 4706 4533
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4492 4713
all 4714
spec 380 132 974
spec 4715 1 4716
spec 4705 17 4717
imp 1149 445
= 2902 132
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 836 4724
imp 4725 89
imp 1154 4726
imp 4727 89
imp 4719 4728
imp 4729 89
= 4597 4641
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4730 4737
spec 3954 132 3955
spec 4738 1 4739
mp 685 4740 974
mp 4688 4718 4741
mp 4640 4680 4742
mp 4506 4632 4743
mp 4471 4499 4744
mp 669 974 974
intro 4746
intro 4747
mp 671 974 4748
intro 4749
dne 4750
= 0 132
imp 4752 89
= 2 391
imp 4754 89
all 4755
imp 4756 89
spec 1881 132 1882
spec 102 132 974
mp 4757 4758 4759
subst 196 0 132 974 1887
mp 650 974 4761
intro 4762
mp 4753 4760 4763
mp 656 4751 4764
mp 660 974 974
intro 4766
intro 4767
mp 667 4765 4768
intro 4769
dne 4770
mp 660 4745 4771
mp 682 974 974
intro 4773
intro 4774
mp 684 974 4775
intro 4776
dne 4777
mp 656 4778 4764
mp 680 4779 3136
intro 4780
dne 4781
mp 426 4772 4782
mp 109 974 4783
intro 4784
mp 673 974 974
intro 4786
intro 4787
mp 684 974 4788
intro 4789
dne 4790
mp 650 4791 974
subst 1027 1 17 4792 2883
+ 391 633
+ 132 48
= 4794 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 3025
imp 3025 4802
imp 4804 89
imp 4803 4805
+ 686 633
= 4807 635
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 2302
imp 2302 4814
imp 4816 89
imp 4815 4817
imp 4818 89
spec 648 117 974
spec 4819 17 4820
mp 4803 974 974
intro 4822
intro 4823
mp 4806 4821 4824
intro 4825
dne 4826
+ 686 69
+ 391 70
= 4828 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
subst 4836 132 0 974 974
mp 4802 4827 4837
subst 2302 17 1 4793 4838
mp 652 974 974
intro 4840
intro 4841
mp 671 974 4842
intro 4843
dne 4844
mp 650 4845 974
subst 433 117 1 4839 4846
mp 109 974 4847
intro 4848
mp 1809 4785 4849
intro 4850
dne 4851
intro 4852
mp 698 974 4853
= 4463 690
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
+ 117 689
= 688 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
= 4523 4089
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4480 4530
imp 4876 4877
spec 4676 5 4677
spec 4878 17 4879
= 4597 4089
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4480 4887
spec 4715 5 4716
spec 4888 117 4889
mp 4514 4890 4631
mp 4869 4880 4891
subst 472 5 1 974 1726
subst 4737 1 5 4893 4741
mp 4861 4892 4894
intro 4895
mp 699 4854 4896
intro 4897
intro 4898
intro 4899
gen 4900
gen 4901
gen 4902
gen 4903
gen 4904
mp 709 4462 4905
intro 4906
* 0 17
+ 132 4908
= 4909 1
= 634 1
add0 17
law 4912
= 634 118
spec 49 1 974
refl 635
law 4916
subst 4914 48 0 4915 4917
subst 4911 3584 17 4913 4918
subst 4910 635 17 4919 974
= 1 4909
+ 117 0
add0 117
law 4923
= 4909 133
spec 49 5 974
refl 634
law 4927
subst 4925 633 0 4926 4928
subst 4910 4922 117 4924 4929
subst 4921 634 117 4930 4928
subst 2302 634 17 4920 4931
mp 3025 974 4932
intro 4933
gen 4934
mp 638 974 4935
intro 4936
dne 4937
mp 37 974 4938
intro 4939
gen 4940
mp 641 974 4941
intro 4942
dne 4943
intro 4944
mp 643 974 4945
+ 132 633
= 4947 635
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
+ 17 633
= 4955 635
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
spec 631 0 974
spec 4962 5 4963
subst 4954 5 1 974 4964
intro 4965
mp 644 4946 4966
intro 4967
gen 4968
gen 4969
mp 649 4907 4970
intro 4971
+ 5 4259
+ 5 70
= 4973 4974
imp 4975 89
all 4976
imp 4977 89
spec 628 0 974
+ 1 4255
= 4980 4980
spec 4976 0 974
refl 4980
law 4983
mp 4981 4982 4984
intro 4985
mp 4978 4979 4986
intro 4987
gen 4988
gen 4989
mp 632 4972 4990
intro 4991
= 4649 4089
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
+ 391 1941
= 4659 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
+ 1234 2249
+ 686 4552
= 5007 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
* 1234 138
+ 1155 5016
= 5017 4999
imp 5018 89
all 5019
imp 5020 89
spec 5013 140 974
* 1155 140
+ 686 5023
* 1155 25
+ 132 5025
= 5024 5026
spec 5019 25 974
= 5017 1
+ 686 1239
+ 5030 1278
+ 1155 2198
* 1234 17
+ 5032 5033
= 5034 1
+ 391 2678
+ 5036 1278
+ 686 1308
+ 5038 5033
= 5039 1
+ 4649 2678
+ 686 5033
+ 5042 1308
= 5043 1
+ 4089 2678
+ 4135 1308
= 5046 1
+ 2638 132
+ 2142 5048
* 1234 140
+ 391 5050
= 1 5051
= 5051 1
+ 2142 2638
+ 132 5054
* 5 1234
* 117 1234
+ 5056 5057
+ 391 5058
= 5059 1
+ 132 2638
+ 2142 5061
+ 391 5057
+ 5056 5063
+ 5056 1
= 5064 5065
+ 1 391
= 2159 5067
spec 15 132 974
spec 5068 2638 5069
refl 5062
law 5071
subst 5066 5061 5048 5070 5072
+ 391 5065
+ 5056 2159
= 5074 5075
+ 686 8
+ 5 1980
= 5077 5078
all 5079
spec 34 132 974
spec 5080 2142 5081
spec 5076 2638 5082
subst 5060 5062 5049 5073 5083
= 5051 2159
= 5050 1
* 1155 42
* 1234 581
= 5088 1
+ 1921 2678
+ 1348 1308
= 5091 1
+ 2142 2678
+ 5056 1308
= 5094 5065
* 1 1234
= 1941 5096
spec 66 1155 974
spec 5097 17 5098
refl 5093
law 5100
subst 5095 2678 2638 5099 5101
+ 1 1308
= 5091 5103
spec 5097 1 5098
refl 5090
law 5106
subst 5104 1921 2142 5105 5107
subst 5092 5093 5054 5102 5108
* 1303 8
+ 2249 4552
= 5110 5111
all 5112
spec 74 1155 974
spec 5113 1 5114
spec 2781 17 5115
subst 5089 5090 5054 5109 5116
= 5050 1941
spec 3542 1 3543
refl 5025
law 5120
subst 5118 25 42 5119 5121
subst 5086 5087 5054 5117 5122
refl 5026
law 5124
subst 5085 5025 5054 5123 5125
subst 5053 5055 5049 5084 5126
subst 5052 5026 5049 5127 5125
+ 2142 132
+ 5129 2638
+ 5056 391
+ 5131 5057
= 5132 1
+ 5131 1
= 5134 5075
* 17 1303
+ 5136 5
+ 5137 1
+ 5136 8
= 5138 5139
all 5140
spec 23 2142 974
spec 5141 132 5142
spec 5135 2638 5143
subst 5133 5062 5049 5073 5144
+ 5129 2678
+ 5131 1308
= 5147 5134
refl 5146
law 5149
subst 5148 2678 2638 5099 5150
= 5046 5103
= 4135 1
+ 132 2142
spec 5068 2142 5069
= 4135 2159
refl 4089
law 5157
subst 5156 1921 2142 5105 5158
subst 5153 5154 5129 5155 5159
refl 5045
law 5161
subst 5152 4089 5129 5160 5162
subst 5047 5146 5130 5151 5163
subst 5047 5130 5049 5145 5164
subst 5047 5049 5026 5128 5165
= 5043 5103
refl 5041
law 5168
subst 5167 4649 4089 974 5169
subst 5044 5045 5026 5166 5170
* 5 1155
+ 2638 391
+ 5172 5173
= 1 5043
+ 5172 391
+ 5176 2638
* 17 1234
+ 5178 686
+ 5179 5057
= 5180 1
+ 391 2638
+ 5172 5182
+ 686 5057
+ 5178 5184
+ 5178 1
= 5185 5186
+ 1 686
= 1980 5188
spec 15 391 974
spec 5189 2638 5190
refl 5183
law 5192
subst 5187 5182 5173 5191 5193
+ 5179 1
+ 5178 1980
= 5195 5196
* 117 1303
+ 5198 5
+ 5199 1
+ 5198 8
= 5200 5201
all 5202
spec 23 5172 974
spec 5203 391 5204
spec 5197 2638 5205
subst 5181 5183 5174 5194 5206
+ 5176 2678
+ 5179 1308
= 5209 5195
refl 5208
law 5211
subst 5210 2678 2638 5099 5212
= 5042 1
+ 391 5172
spec 5189 5172 5190
= 5042 1980
spec 5097 5 5098
refl 4649
law 5219
subst 5217 1278 5172 5218 5220
subst 5214 5215 5176 5216 5221
subst 5167 4649 5176 5222 5169
subst 5044 5208 5177 5213 5223
subst 5044 5177 5174 5207 5224
subst 5175 5041 5174 5225 5169
+ 5173 5172
+ 5057 686
+ 5228 5178
= 5229 1
+ 2638 5176
+ 5057 5186
+ 5057 1
+ 5178 5233
= 5232 5234
* 132 1303
+ 5236 8
+ 5236 1
+ 5 5238
= 5237 5239
all 5240
spec 34 2638 974
spec 5241 5172 5242
spec 5235 391 5243
+ 2638 5215
+ 686 5178
+ 5057 5246
= 5247 5233
refl 5245
law 5249
subst 5248 5215 5176 5216 5250
+ 5228 1
+ 5057 1980
= 5252 5253
+ 5236 5
+ 5255 1
= 5256 5237
all 5257
spec 23 2638 974
spec 5258 391 5259
spec 5254 5172 5260
subst 5230 5245 5231 5251 5261
subst 5230 5231 5174 5244 5262
+ 5173 1278
+ 5228 5033
= 5265 5252
refl 5264
law 5267
subst 5266 1278 5172 5218 5268
+ 1 5033
= 5039 5270
= 5038 1
= 5038 1980
refl 5036
law 5274
subst 5273 2678 2638 5099 5275
subst 5272 5182 5173 5191 5276
refl 5037
law 5278
subst 5271 5036 5173 5277 5279
subst 5040 5264 5227 5269 5280
subst 5040 5227 5174 5263 5281
subst 5040 5174 5041 5226 5282
subst 5040 5041 5026 5171 5283
= 5034 5270
refl 5031
law 5286
subst 5285 5030 5036 974 5287
subst 5035 5037 5026 5284 5288
+ 1321 686
+ 5172 5290
= 1 5034
+ 5290 5172
+ 1325 1155
+ 5294 5178
= 5295 1
+ 5172 686
+ 1321 5297
+ 1325 5186
+ 1325 1
+ 5178 5300
= 5299 5301
* 391 1303
+ 5303 8
+ 5303 1
+ 5 5305
= 5304 5306
all 5307
spec 34 1321 974
spec 5308 5172 5309
spec 5302 686 5310
+ 686 5172
+ 1321 5312
+ 1155 5178
+ 1325 5314
= 5315 5300
+ 1 1155
= 1986 5317
spec 15 686 974
spec 5318 5172 5319
refl 5313
law 5321
subst 5316 5312 5297 5320 5322
+ 5294 1
+ 1325 1986
= 5324 5325
+ 5303 5
+ 5327 1
= 5328 5304
all 5329
spec 23 1321 974
spec 5330 686 5331
spec 5326 5172 5332
subst 5296 5313 5298 5323 5333
subst 5296 5298 5291 5311 5334
+ 5290 1278
+ 5294 5033
= 5337 5324
refl 5336
law 5339
subst 5338 1278 5172 5218 5340
= 5032 1
+ 686 1321
spec 5318 1321 5319
= 5032 1986
spec 5097 117 5098
refl 5030
law 5347
subst 5345 1239 1321 5346 5348
subst 5342 5343 5290 5344 5349
subst 5285 5030 5290 5350 5287
subst 5035 5336 5293 5341 5351
subst 5035 5293 5291 5335 5352
subst 5292 5031 5291 5353 5287
+ 5172 1321
+ 686 5355
+ 5178 1325
+ 1155 5357
= 5358 1
+ 5172 5343
+ 1155 1325
+ 5178 5361
= 5362 5186
refl 5360
law 5364
subst 5363 5343 5290 5344 5365
+ 1155 5186
+ 5178 1986
= 5367 5368
+ 1234 8
+ 1234 1
+ 5 5371
= 5370 5372
all 5373
spec 34 686 974
spec 5374 5172 5375
spec 5369 1321 5376
subst 5359 5360 5291 5366 5377
= 5017 1986
= 5016 1
* 1155 581
* 1234 519
= 5382 1
+ 1278 1239
+ 5033 2198
= 5385 1
+ 5172 1239
+ 5178 2198
= 5388 5186
refl 5387
law 5390
subst 5389 1239 1321 5346 5391
+ 1 2198
= 5385 5393
refl 5384
law 5395
subst 5394 1278 5172 5218 5396
subst 5386 5387 5355 5392 5397
* 1234 25
+ 5033 1941
= 5399 5400
spec 5113 5 5114
spec 5401 117 5402
subst 5383 5384 5355 5398 5403
= 5016 1941
+ 1 132
= 133 5406
spec 15 117 974
spec 5407 5 5408
refl 5023
law 5410
subst 5405 140 581 5409 5411
subst 5380 5381 5355 5404 5412
refl 5024
law 5414
subst 5379 5023 5355 5413 5415
subst 5029 5356 5291 5378 5416
subst 5029 5291 5031 5354 5417
subst 5029 5031 5026 5289 5418
mp 5027 5028 5419
intro 5420
mp 5021 5022 5421
intro 5422
mp 5015 974 5423
intro 5424
gen 5425
mp 4995 974 5426
intro 5427
dne 5428
mp 5006 974 5429
intro 5430
gen 5431
mp 4998 974 5432
intro 5433
dne 5434
mp 4876 974 5435
intro 5436
gen 5437
mp 536 974 5438
intro 5439
dne 5440
mp 4869 974 5441
intro 5442
gen 5443
mp 539 974 5444
intro 5445
dne 5446
intro 5447
intro 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 622 4992 5453
intro 5454
= 8 117
imp 5456 89
all 5457
imp 5458 89
imp 5459 433
imp 126 5460
spec 219 5 974
spec 5461 1 5462
+ 5 132
= 412 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 126
imp 616 5469
+ 5 391
= 174 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 113
imp 4471 5476
all 5477
spec 589 17 974
spec 5478 5 5479
spec 5470 1 5480
mp 368 5481 974
= 118 581
imp 5483 89
all 5484
imp 5485 89
= 133 5
imp 5487 89
all 5488
imp 5489 89
imp 5490 3348
imp 4001 5491
= 390 17
imp 5493 89
all 5494
imp 5495 89
= 390 5
imp 5497 89
all 5498
imp 5499 89
imp 113 5500
imp 5496 5501
all 5502
spec 130 6 974
spec 5503 17 5504
spec 5492 42 5505
mp 594 5506 974
spec 5484 1 974
mp 3576 5508 5119
intro 5509
mp 5486 5507 5510
mp 585 5482 5511
mp 113 5463 5512
= 7 522
imp 5514 89
all 5515
imp 5516 89
= 174 5464
imp 5518 89
all 5519
imp 5520 89
imp 5521 113
imp 609 5522
spec 5478 1 5479
spec 5523 5 5524
+ 132 523
= 3923 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 616 5533
= 4681 4862
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 4471 5541
all 5542
spec 380 17 974
spec 5543 5 5544
spec 5534 1 5545
mp 368 5546 974
mp 377 5525 5547
= 118 522
imp 5549 89
all 5550
imp 5551 89
imp 5490 191
imp 3503 5553
+ 5 17
= 412 17
imp 5556 89
all 5557
imp 5558 89
imp 113 3348
imp 5559 5560
all 5561
spec 130 198 974
spec 5562 17 5563
spec 5554 5555 5564
mp 255 5565 974
= 18 5555
spec 5550 5 974
spec 3542 5 3543
mp 5567 5568 5569
intro 5570
mp 5552 5566 5571
mp 5517 5548 5572
mp 209 5513 5573
intro 5574
intro 5575
intro 5576
gen 5577
gen 5578
gen 5579
mp 600 5455 5580
intro 5581
= 174 17
imp 5583 89
all 5584
imp 5585 89
spec 186 5 974
+ 581 1
= 5588 17
imp 5589 89
all 5590
imp 5591 89
= 412 519
imp 5593 89
all 5594
imp 5595 89
+ 519 1
= 5597 5
imp 5598 89
all 5599
imp 5600 89
imp 5601 3348
imp 5596 5602
spec 5503 42 5504
spec 5603 5 5604
mp 585 5605 974
imp 191 5601
imp 609 5607
+ 17 391
+ 5609 1
= 5610 5
imp 5611 89
all 5612
imp 5613 89
imp 191 5614
imp 4471 5615
all 5616
spec 579 17 974
spec 5617 1 5618
spec 5608 5 5619
mp 377 5620 5547
imp 126 89
imp 5622 255
spec 387 5 974
spec 5623 1 5624
mp 205 5625 974
mp 385 5621 5626
mp 5592 5606 5627
mp 5586 5587 5628
intro 5629
dne 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
mp 590 5582 5636
intro 5637
= 25 173
imp 5639 89
all 5640
imp 5641 89
= 118 233
imp 5643 89
all 5644
imp 5645 89
imp 3348 126
imp 5646 5647
= 133 17
imp 5649 89
all 5650
imp 5651 89
imp 113 5490
imp 5652 5653
all 5654
spec 130 5 974
spec 5655 6 5656
spec 5648 1 5657
spec 107 5 974
mp 5642 5658 5659
mp 191 5660 974
+ 117 132
+ 5662 1
= 5663 17
imp 5664 89
all 5665
imp 5666 89
= 164 17
imp 5668 89
all 5669
imp 5670 89
= 5663 140
imp 5672 89
all 5673
imp 5674 89
+ 132 391
+ 5676 1
= 5677 138
imp 5678 89
all 5679
imp 5680 89
= 139 5
imp 5682 89
all 5683
imp 5684 89
= 5677 5
imp 5686 89
all 5687
imp 5688 89
imp 5685 5689
imp 5681 5690
+ 391 686
+ 5692 1
= 5693 17
imp 5694 89
all 5695
imp 5696 89
= 5693 5
imp 5698 89
all 5699
imp 5700 89
imp 113 5701
imp 5697 5702
all 5703
spec 130 522 974
spec 5704 25 5705
spec 5691 5 5706
= 5677 3504
imp 5708 89
all 5709
imp 5710 89
imp 2163 5711
imp 2154 5712
+ 391 17
+ 5714 1
= 5715 3513
imp 5716 89
all 5717
imp 5718 89
imp 113 5719
imp 3251 5720
all 5721
+ 686 17
+ 5723 1
= 5724 140
imp 5725 89
all 5726
imp 5727 89
imp 113 5728
imp 1984 5729
all 5730
all 5731
spec 149 17 974
spec 5732 17 5733
spec 5722 117 5734
spec 5713 1 5735
mp 3241 5736 3271
= 523 5
imp 5738 89
all 5739
imp 5740 89
imp 197 2163
imp 5741 5742
spec 517 117 974
spec 5743 1 5744
+ 138 523
= 532 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 4174
imp 4174 5753
imp 5755 89
imp 5754 5756
+ 5714 689
= 688 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 5741
imp 5741 5765
imp 5767 89
imp 5766 5768
imp 5769 89
+ 554 1921
= 4689 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
= 689 5
imp 5779 89
all 5780
imp 5781 89
imp 5778 5782
imp 5782 5778
imp 5784 89
imp 5783 5785
imp 5786 89
all 5787
spec 569 117 974
spec 5788 17 5789
spec 5770 1 5790
mp 5754 974 974
intro 5792
intro 5793
mp 5757 5791 5794
intro 5795
dne 5796
= 1 140
refl 25
law 5799
subst 5798 25 5 974 5800
subst 4506 5 25 5801 974
mp 5753 5797 5802
mp 4174 5745 5803
mp 197 5804 974
mp 5490 5737 5805
mp 5675 5707 5806
= 140 1
imp 5808 5685
spec 115 25 974
spec 5809 5 5810
mp 110 5811 974
mp 5671 5807 5812
intro 5813
imp 5500 3057
spec 194 17 974
spec 5815 5 5816
mp 5559 5817 974
= 4922 1
= 4922 118
subst 1027 1 0 974 2883
refl 3584
law 5822
subst 5820 0 1 5821 5823
subst 5819 25 5 974 5824
= 1 4922
subst 5826 3584 17 4913 5823
subst 3056 3584 5 5825 5827
mp 37 5818 5828
intro 5829
mp 197 5814 5830
mp 5667 974 5831
intro 5832
gen 5833
mp 112 5661 5834
intro 5835
dne 5836
intro 5837
intro 5838
gen 5839
gen 5840
gen 5841
mp 580 5638 5842
intro 5843
imp 4181 4174
spec 356 17 974
spec 5845 1 5846
+ 554 358
+ 4922 360
= 5848 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
+ 522 520
+ 3584 523
= 5857 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
= 601 4015
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5865 5872
+ 519 687
+ 522 689
= 5874 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
= 4633 4862
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5882 5889
all 5890
+ 519 1278
+ 522 1921
= 5892 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
= 4472 4697
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5900 5907
all 5908
all 5909
spec 544 17 974
spec 5910 1 5911
spec 5891 0 5912
spec 5873 5 5913
+ 132 117
+ 5915 520
= 5916 602
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 1 3584
refl 3582
law 5925
subst 5924 3582 5 3588 5926
refl 8
law 5928
spec 5534 8 5545
mp 562 5930 974
subst 5533 8 8 5929 5931
subst 5923 5 3582 5927 5932
mp 5856 5914 5933
mp 3911 5847 5934
intro 5935
mp 563 974 5936
= 5848 370
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
+ 5915 523
= 3923 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5923 5952
spec 5543 8 5544
spec 5953 5 5954
+ 132 0
+ 5956 523
= 3923 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5872 5865
imp 5889 5882
all 5966
imp 5907 5900
all 5968
all 5969
spec 549 17 974
spec 5970 1 5971
spec 5967 0 5972
spec 5965 5 5973
spec 4182 1 4183
mp 331 5975 974
mp 3911 5974 5976
subst 5964 8 8 5929 5977
subst 5923 3582 5 3588 5978
mp 5944 5955 5979
intro 5980
mp 564 5937 5981
intro 5982
gen 5983
gen 5984
gen 5985
mp 570 5844 5986
intro 5987
= 359 3904
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
+ 17 2885
= 5996 343
imp 5997 89
all 5998
imp 5999 89
spec 5993 0 974
+ 0 70
= 4973 6002
spec 5998 1 974
= 5996 1
= 153 1
* 1 17
+ 0 153
= 1 6008
= 6008 1
+ 0 6007
spec 3 6007 974
= 6008 2
spec 3428 1 3429
refl 6002
law 6015
subst 6013 70 6007 6014 6016
subst 6010 6011 6007 6012 6017
subst 6009 6002 6007 6018 6016
subst 6006 6007 6002 6019 6014
= 1 153
refl 70
law 6022
subst 6021 70 5 974 6023
subst 433 70 6002 6020 6024
= 5996 25
mul0 17
law 6027
refl 4973
law 6029
subst 6026 4259 0 6028 6030
subst 6005 3582 5 3588 6031
subst 6005 5 6002 6025 6032
mp 6003 6004 6033
intro 6034
mp 6000 6001 6035
intro 6036
mp 5995 974 6037
intro 6038
gen 6039
mp 353 974 6040
intro 6041
dne 6042
intro 6043
gen 6044
gen 6045
mp 553 5988 6046
intro 6047
+ 117 391
+ 6049 687
+ 5662 689
= 6050 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
+ 132 686
+ 6059 1278
+ 5676 1921
= 6060 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
+ 6049 1853
= 6069 6051
imp 6070 89
all 6071
imp 6072 89
spec 6066 5 974
spec 6071 1 974
= 6069 1
+ 17 532
+ 391 1853
+ 117 6078
= 6079 1
+ 17 533
+ 117 4633
= 6082 1
* 1 391
+ 6084 522
+ 5662 687
= 1 6086
= 6086 1
+ 522 6084
+ 5662 2636
= 6090 1
+ 6084 117
+ 17 6092
+ 2636 1
+ 117 6094
+ 2636 118
= 6095 6096
+ 132 8
+ 5 133
= 6098 6099
all 6100
spec 34 17 974
spec 6101 6084 6102
spec 6097 117 6103
+ 117 6084
+ 17 6105
+ 132 2636
+ 117 6107
= 6108 118
spec 5407 6084 5408
refl 6106
law 6111
subst 6109 6105 6092 6110 6112
+ 117 133
= 5663 6114
+ 3504 1
= 6116 6098
all 6117
spec 23 17 974
spec 6118 117 6119
spec 6115 6084 6120
subst 6091 6106 6093 6113 6121
subst 6091 6093 6085 6104 6122
= 6086 5663
spec 2657 1 2658
refl 524
law 6126
subst 6124 523 6084 6125 6127
subst 6088 6089 6085 6123 6128
subst 6087 524 6085 6129 6127
= 6082 118
= 4633 1
= 4633 133
refl 533
law 6134
subst 6133 523 6084 6125 6135
subst 6132 6105 6092 6110 6136
refl 6081
law 6138
subst 6131 533 6092 6137 6139
subst 6083 6093 6085 6104 6140
subst 6083 6085 524 6130 6141
= 6079 118
refl 6077
law 6144
subst 6143 532 533 974 6145
subst 6080 6081 524 6142 6146
+ 2641 519
= 1 6079
+ 2641 132
+ 17 6150
+ 117 2618
+ 2594 118
= 6152 6153
spec 6101 2641 6102
spec 6154 132 6155
= 6078 1
+ 132 2641
spec 5068 2641 5069
= 6078 2159
refl 532
law 6161
subst 6160 520 2641 2659 6162
subst 6157 6158 6150 6159 6163
subst 6143 532 6150 6164 6145
subst 6080 6151 6148 6156 6165
subst 6149 6077 6148 6166 6145
+ 519 2641
+ 6049 2594
= 6169 1
+ 17 6158
+ 391 2594
+ 117 6172
= 6173 118
refl 6171
law 6175
subst 6174 6158 6150 6159 6176
+ 6049 1
+ 117 2159
= 6178 6179
spec 6118 132 6119
spec 6180 2641 6181
subst 6170 6171 6151 6177 6182
subst 6170 6151 6148 6156 6183
= 6069 6178
refl 521
law 6186
subst 6185 520 2641 2659 6187
subst 6076 6168 6148 6184 6188
subst 6076 6148 6077 6167 6189
subst 6076 6077 524 6147 6190
mp 525 6075 6191
intro 6192
mp 6073 6074 6193
intro 6194
mp 6068 974 6195
intro 6196
gen 6197
mp 536 974 6198
intro 6199
dne 6200
mp 6058 974 6201
intro 6202
gen 6203
mp 539 974 6204
intro 6205
dne 6206
intro 6207
gen 6208
gen 6209
gen 6210
gen 6211
mp 550 6048 6212
intro 6213
= 6078 690
imp 6215 89
all 6216
imp 6217 89
spec 4646 5 974
spec 6216 1 974
= 6077 6081
+ 1 6078
+ 1 4633
= 6222 6223
= 6078 4633
imp 6224 6225
+ 1 5030
= 6227 13
= 5030 5
imp 6228 6229
all 6230
spec 46 532 974
spec 6231 533 6232
spec 6226 17 6233
= 1 6082
subst 6235 6081 6085 6141 6139
subst 6088 6085 6081 6236 6129
subst 6076 524 6081 6237 974
= 1 6069
subst 6239 521 6148 6189 6187
subst 6080 6148 521 6240 6166
subst 6080 521 6081 6238 6241
mp 6221 6234 6242
mp 534 6220 6243
intro 6244
mp 6218 6219 6245
intro 6246
mp 4648 974 6247
intro 6248
gen 6249
mp 527 974 6250
intro 6251
dne 6252
mp 697 974 6253
intro 6254
gen 6255
mp 530 974 6256
intro 6257
dne 6258
intro 6259
gen 6260
gen 6261
gen 6262
gen 6263
mp 545 6214 6264
intro 6265
all 956
imp 6267 89
= 118 153
imp 6269 89
all 6270
imp 6271 89
= 133 151
imp 6273 89
all 6274
imp 6275 89
imp 3221 5490
imp 6276 6277
= 2159 17
imp 6279 89
all 6280
imp 6281 89
imp 113 2163
imp 6282 6283
all 6284
spec 130 17 974
spec 6285 70 6286
spec 6278 5 6287
= 133 358
imp 6289 89
all 6290
imp 6291 89
imp 225 6292
spec 513 17 974
spec 6293 1 6294
spec 1881 1 1882
spec 102 1 974
mp 102 6296 6297
subst 196 0 1 974 1887
mp 196 974 6299
intro 6300
mp 1879 6298 6301
mp 225 6295 6302
mp 6272 6288 6303
imp 6006 3221
spec 115 70 974
spec 6305 5 6306
mp 351 6307 974
mp 6268 6304 6308
intro 6309
= 153 319
subst 6311 1 0 974 6023
subst 6006 4259 0 6028 6312
subst 433 70 0 6313 6024
mp 271 974 6314
intro 6315
mp 197 6310 6316
mp 122 974 6317
intro 6318
gen 6319
mp 353 974 6320
intro 6321
dne 6322
intro 6323
intro 6324
gen 6325
gen 6326
mp 518 6266 6327
intro 6328
+ 3545 1
= 6330 69
imp 6331 89
all 6332
imp 6333 89
= 25 3545
imp 6335 89
all 6336
imp 6337 89
= 118 3547
imp 6339 89
all 6340
imp 6341 89
+ 3547 1
= 6343 5
imp 6344 89
all 6345
imp 6346 89
imp 6347 126
imp 6342 6348
* 5 51
spec 5655 6350 5656
spec 6349 59 6351
= 5 6350
imp 433 126
spec 115 5 974
spec 6354 6350 6355
= 1 3545
spec 53 5 974
refl 6350
law 6359
subst 6357 6350 5 6358 6360
mp 6353 6356 6361
mp 6338 6352 6362
= 25 17
imp 6364 89
all 6365
imp 6366 89
= 6343 153
imp 6368 89
all 6369
imp 6370 89
imp 225 6371
imp 3241 6372
all 3247
= 2159 117
imp 6375 89
all 6376
imp 6377 89
= 1097 153
imp 6379 89
all 6380
imp 6381 89
imp 113 6382
imp 6378 6383
all 6384
all 6385
spec 162 5 974
spec 6386 5 6387
spec 6374 51 6388
spec 6373 1 6389
spec 97 5 974
mp 6367 6390 6391
mp 225 6392 974
mp 6334 6363 6393
intro 6394
gen 6395
gen 6396
mp 514 6329 6397
intro 6398
= 256 132
imp 6400 89
imp 255 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 225 6409
spec 268 5 974
spec 6410 1 6411
mp 225 6412 6302
imp 3758 89
imp 3772 89
all 6415
imp 6416 89
spec 6415 1 974
imp 286 3772
imp 431 3786
all 6420
imp 988 3801
all 6422
all 6423
spec 501 117 974
spec 6424 17 6425
spec 6421 5 6426
spec 6419 1 6427
mp 260 6428 974
mp 458 6418 6429
intro 6430
mp 6417 974 6431
intro 6432
gen 6433
mp 262 974 6434
intro 6435
dne 6436
mp 6414 974 6437
intro 6438
gen 6439
mp 265 6413 6440
intro 6441
dne 6442
mp 505 974 6443
intro 6444
= 5 5
imp 196 6446
+ 59 17
= 6448 17
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 191 6453
imp 6454 89
imp 225 6455
imp 6456 89
imp 6447 6457
imp 6458 89
spec 503 5 974
intro 1726
mp 6447 974 6461
imp 225 1879
spec 194 0 974
spec 6463 1 6464
mp 225 6465 974
mp 1878 6466 5821
intro 6467
dne 6468
intro 6469
mp 6456 6462 6470
intro 6471
mp 6459 6460 6472
intro 6473
mp 505 974 6474
intro 6475
mp 197 6445 6476
intro 6477
dne 6478
gen 6479
gen 6480
mp 507 6399 6481
intro 6482
spec 6463 17 6464
= 221 173
imp 6485 89
all 6486
imp 6487 89
imp 191 225
imp 6488 6489
spec 3844 198 3845
spec 6490 17 6491
imp 102 231
spec 180 0 974
spec 6493 1 6494
mp 102 6495 6297
mp 231 6492 6496
mp 255 6497 3623
mp 276 6484 6498
subst 445 17 0 974 2862
mp 2981 6499 6500
intro 6501
dne 6502
intro 6503
mp 446 974 6504
mp 255 974 3623
spec 449 5 974
mp 257 6507 3615
intro 6508
mp 451 6506 6509
intro 6510
intro 6511
mp 455 6505 6512
intro 6513
intro 6514
gen 6515
gen 6516
gen 6517
gen 6518
mp 502 6483 6519
intro 6520
imp 821 89
all 6522
= 256 391
imp 6524 89
imp 255 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 303 6530
imp 6531 89
imp 299 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
spec 311 17 974
spec 6537 5 6538
= 359 3936
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
spec 6544 1 974
+ 117 4259
= 4974 6548
spec 488 0 974
= 342 1
+ 153 17
= 6552 1
+ 132 2885
= 1 6554
= 6554 1
= 6554 133
refl 6548
law 6558
subst 6557 4259 0 6028 6559
subst 6556 4922 117 4924 6560
subst 6555 6548 117 6561 6559
imp 3004 89
imp 3772 797
imp 6563 6564
spec 3789 1 3807
spec 6565 5 6566
mp 821 6567 974
mp 722 6568 974
subst 6553 117 6548 6562 6569
+ 6007 5
= 1 6552
= 6552 42
refl 474
law 6574
subst 6573 70 6007 6014 6575
subst 6572 474 6571 6576 6575
+ 5 6007
spec 3576 6007 3577
= 342 25
refl 4974
law 6581
subst 6580 70 6007 6014 6582
subst 6551 6578 6571 6579 6583
subst 6551 6571 474 6577 6584
subst 6551 474 6548 6570 6585
mp 6549 6550 6586
intro 6587
mp 490 6547 6588
intro 6589
mp 6546 974 6590
intro 6591
gen 6592
mp 6523 6539 6593
intro 6594
dne 6595
intro 6596
gen 6597
gen 6598
gen 6599
mp 497 6521 6600
intro 6601
imp 3772 286
imp 1599 6603
imp 831 6604
imp 3786 431
imp 1108 6606
imp 656 6607
all 6608
imp 3801 988
imp 2273 6610
imp 276 6611
all 6612
all 6613
spec 464 117 974
spec 6614 17 6615
spec 6609 5 6616
spec 6605 1 6617
mp 276 6618 2993
mp 293 6619 974
mp 458 6620 974
mp 259 6621 3612
intro 6622
dne 6623
mp 257 974 6624
intro 6625
spec 3 1 974
= 281 1
= 281 6007
refl 69
law 6630
subst 6629 17 0 974 6631
subst 6628 633 0 4926 6632
subst 3442 69 0 6633 3444
subst 3422 2 1 6627 6634
subst 3422 1 117 4440 6635
mp 257 974 6636
intro 6637
mp 2974 6626 6638
intro 6639
dne 6640
intro 6641
intro 6642
gen 6643
gen 6644
gen 6645
gen 6646
mp 471 6602 6647
intro 6648
mp 276 2980 974
= 3421 132
imp 6651 89
imp 3503 6652
imp 6653 89
= 5 17
imp 6655 89
imp 3056 6656
imp 1428 4342
imp 3036 6658
spec 3062 1 3114
spec 6659 17 6660
mp 3031 6661 974
mp 4292 6662 974
mp 6655 974 974
intro 6664
intro 6665
mp 6657 6663 6666
intro 6667
dne 6668
subst 1606 5 17 6669 974
intro 6670
mp 4292 6671 4359
mp 422 974 6672
intro 6673
gen 6674
mp 4286 974 6675
intro 6676
dne 6677
intro 6678
mp 4287 6679 4373
intro 6680
mp 3503 6681 4381
intro 6682
mp 831 4393 974
mp 4290 6683 6684
intro 6685
mp 283 6686 3155
intro 6687
mp 280 6688 3163
intro 6689
mp 286 6690 974
mp 6654 974 6691
intro 6692
gen 6693
mp 288 6650 6694
intro 6695
dne 6696
intro 6697
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
mp 465 6649 6704
intro 6705
= 391 198
imp 6707 89
all 6708
spec 226 132 974
= 221 233
imp 6711 89
all 6712
imp 6713 89
= 221 389
imp 6715 89
all 6716
imp 6717 89
imp 5500 225
imp 6718 6719
spec 3844 173 3845
spec 6720 132 6721
spec 6493 17 6494
mp 2986 6723 2988
mp 6714 6722 6724
intro 4357
intro 6726
mp 421 974 6727
intro 6728
dne 6729
mp 416 6725 6730
mp 656 6710 6731
= 132 17
imp 432 89
imp 6733 6734
imp 6735 89
= 390 6
imp 6737 89
all 6738
imp 6739 89
* 198 132
+ 6741 117
= 6742 686
imp 6743 89
imp 6740 6744
imp 6745 89
* 198 17
+ 6747 5
= 6748 686
imp 6749 89
imp 178 6750
imp 6751 89
= 118 391
imp 6753 89
all 6754
imp 6755 89
= 1980 5
imp 6757 89
all 6758
imp 6759 89
= 8 686
imp 6761 89
all 6762
imp 6763 89
imp 6764 4327
imp 6760 6765
spec 219 132 974
spec 6766 17 6767
= 412 173
imp 6769 89
all 6770
imp 6771 89
* 6 117
+ 6773 17
= 6774 1155
+ 58 132
= 6776 1155
imp 6777 2214
imp 6775 6778
imp 6772 6779
= 390 233
imp 6781 89
all 6782
imp 6783 89
* 173 5
+ 6785 117
= 6786 1234
* 173 1
+ 6788 391
= 6789 1234
imp 6790 209
imp 6787 6791
imp 6784 6792
all 6793
= 2009 389
imp 6795 89
all 6796
imp 6797 89
* 233 5
+ 6799 132
= 6800 1303
+ 238 17
= 6802 1303
imp 6803 209
imp 6801 6804
imp 6798 6805
all 6806
all 6807
= 398 1368
= 401 1368
imp 6810 209
imp 6809 6811
imp 396 6812
all 6813
all 6814
all 6815
= 398 2402
= 401 2402
imp 6818 209
imp 6817 6819
imp 396 6820
all 6821
all 6822
all 6823
all 6824
spec 410 686 974
spec 6825 1 6826
spec 6816 5 6827
spec 6808 117 6828
spec 6794 17 6829
spec 6780 132 6830
mp 178 6831 974
mp 6749 6832 974
mp 6743 6833 974
mp 6378 6768 6834
= 2009 173
imp 6836 89
all 6837
imp 6838 89
* 6 391
+ 6840 132
= 6841 1155
+ 58 17
= 6843 1155
imp 6844 6764
imp 6842 6845
imp 6839 6846
= 2027 233
imp 6848 89
all 6849
imp 6850 89
+ 6785 391
= 6852 1234
+ 6788 117
= 6854 1234
imp 6855 209
imp 6853 6856
imp 6851 6857
all 6858
= 3727 389
imp 6860 89
all 6861
imp 6862 89
+ 6799 686
= 6864 1303
imp 6865 6804
imp 6863 6866
all 6867
all 6868
spec 6816 117 6827
spec 6869 5 6870
spec 6859 132 6871
spec 6847 17 6872
mp 6740 6873 974
mp 6743 6874 974
mp 6749 6875 974
mp 6756 6835 6876
mp 6733 974 6877
+ 6741 5
= 6742 6879
= 5406 42
imp 6881 6733
= 5067 13
imp 6883 3055
all 6884
spec 46 117 974
spec 6885 5 6886
spec 6882 6741 6887
= 6841 1
= 1155 1
= 6774 6843
refl 132
law 6892
subst 1919 132 17 6877 6893
refl 6748
law 6895
subst 6891 17 132 6894 6896
= 1 6774
subst 6898 6748 686 974 6896
subst 6890 6748 6879 6897 6899
subst 6889 686 6879 6900 974
mp 6880 6888 6901
mp 432 6878 6902
intro 6903
intro 6904
mp 6749 974 974
intro 6906
intro 6907
mp 6751 974 6908
intro 6909
dne 6910
mp 6749 6905 6911
intro 6912
mp 178 974 974
intro 6914
intro 6915
mp 6751 974 6916
intro 6917
dne 6918
mp 178 6913 6919
intro 6920
+ 3427 17
= 6922 1155
imp 6923 89
imp 3348 6924
imp 6925 89
subst 6926 391 198 974 974
mp 6752 6921 6927
intro 6928
mp 6743 974 974
intro 6930
intro 6931
mp 6745 974 6932
intro 6933
dne 6934
mp 6743 6929 6935
intro 6936
mp 6740 974 974
intro 6938
intro 6939
mp 6745 974 6940
intro 6941
dne 6942
mp 6740 6937 6943
intro 6944
+ 6084 132
= 6946 1155
imp 6947 89
imp 2023 6948
imp 6949 89
subst 6950 391 198 974 974
mp 6746 6945 6951
mp 6736 974 6952
intro 6953
gen 6954
mp 6709 6732 6955
intro 6956
dne 6957
intro 6958
intro 6959
gen 6960
gen 6961
gen 6962
gen 6963
gen 6964
gen 6965
mp 444 6706 6966
intro 6967
* 392 17
+ 6969 132
s 6970
+ 6971 1
= 6972 6970
imp 6973 89
all 6974
imp 6975 89
spec 186 398 974
* 392 5
+ 6978 117
+ 6979 1
= 6980 6970
imp 6981 89
all 6982
imp 6983 89
= 6972 6979
imp 6985 89
all 6986
imp 6987 89
* 2026 117
+ 6989 391
s 6990
+ 6991 1
* 2026 17
+ 6993 132
= 6992 6994
imp 6995 89
all 6996
imp 6997 89
+ 6994 1
= 6999 5
imp 7000 89
all 7001
imp 7002 89
= 6992 5
imp 7004 89
all 7005
imp 7006 89
imp 7003 7007
imp 6998 7008
* 3726 132
+ 7010 686
s 7011
+ 7012 1
= 7013 17
imp 7014 89
all 7015
imp 7016 89
= 7013 5
imp 7018 89
all 7019
imp 7020 89
imp 113 7021
imp 7017 7022
all 7023
s 398
spec 130 7025 974
spec 7024 401 7026
spec 7009 398 7027
+ 6969 392
+ 7029 1
= 7030 6979
imp 7031 89
all 7032
imp 7033 89
= 6972 7029
imp 7035 89
all 7036
imp 7037 89
+ 6989 2026
= 6992 7039
imp 7040 89
all 7041
imp 7042 89
+ 7039 1
= 7044 5
imp 7045 89
all 7046
imp 7047 89
imp 7048 7007
imp 7043 7049
+ 397 389
spec 7024 7051 7026
spec 7050 401 7052
+ 6969 389
+ 7054 1
= 7055 7029
imp 7056 89
all 7057
imp 7058 89
= 6972 7054
imp 7060 89
all 7061
imp 7062 89
+ 6989 392
= 6992 7064
imp 7065 89
all 7066
imp 7067 89
+ 7064 1
= 7069 5
imp 7070 89
all 7071
imp 7072 89
imp 7073 7007
imp 7068 7074
+ 397 233
spec 7024 7076 7026
spec 7075 7051 7077
= 7025 7076
= 6971 1
imp 7080 7007
spec 115 7025 974
spec 7081 7076 7082
= 1 7054
addS 397 117
law 7085
refl 7076
law 7087
subst 7084 7076 7025 7086 7088
mp 7079 7083 7089
mp 7063 7078 7090
+ 6969 1
= 7092 6969
imp 7093 89
all 7094
imp 7095 89
+ 6989 1
= 7097 6989
imp 7098 89
all 7099
imp 7100 89
+ 6989 5
= 7069 7102
imp 7103 89
all 7104
imp 7105 89
imp 2023 7106
imp 7101 7107
+ 7010 1
= 7109 7010
imp 7110 89
all 7111
imp 7112 89
+ 7010 17
+ 7114 1
+ 7010 5
= 7115 7116
imp 7117 89
all 7118
imp 7119 89
imp 113 7120
imp 7113 7121
all 7122
s 1234
* 7124 391
+ 7125 1
= 7126 117
imp 7127 89
all 7128
imp 7129 89
+ 7125 17
+ 7131 1
= 7132 140
imp 7133 89
all 7134
imp 7135 89
imp 113 7136
imp 7130 7137
all 7138
all 7139
spec 149 397 974
spec 7140 397 7141
spec 7123 233 7142
spec 7108 389 7143
spec 97 397 974
mp 7096 7144 7145
mp 396 7146 974
mp 7059 7091 7147
mp 7038 7053 7148
+ 6978 1
= 7150 6979
imp 7151 89
all 7152
imp 7153 89
= 7030 6978
imp 7155 89
all 7156
imp 7157 89
= 7044 6993
imp 7159 89
all 7160
imp 7161 89
+ 6993 1
= 7163 5
imp 7164 89
all 7165
imp 7166 89
imp 7167 7048
imp 7162 7168
+ 7010 3726
+ 7170 1
= 7171 17
imp 7172 89
all 7173
imp 7174 89
= 7171 5
imp 7176 89
all 7177
imp 7178 89
imp 113 7179
imp 7175 7180
all 7181
spec 130 7051 974
spec 7182 400 7183
spec 7169 401 7184
* 392 173
+ 7186 1
= 7187 6978
imp 7188 89
all 7189
imp 7190 89
= 7030 7186
imp 7192 89
all 7193
imp 7194 89
* 2026 233
= 7044 7196
imp 7197 89
all 7198
imp 7199 89
+ 7196 1
= 7201 5
imp 7202 89
all 7203
imp 7204 89
imp 7205 7048
imp 7200 7206
* 389 6
spec 7182 7208 7183
spec 7207 400 7209
= 7051 7208
= 7029 1
imp 7212 7048
spec 115 7051 974
spec 7213 7208 7214
= 1 7186
mulS 389 5
law 7217
refl 7208
law 7219
subst 7216 7208 7051 7218 7220
mp 7211 7215 7221
mp 7195 7210 7222
= 2009 392
imp 7224 89
all 7225
imp 7226 89
= 2027 2026
imp 7228 89
all 7229
imp 7230 89
* 2026 5
= 7201 7232
imp 7233 89
all 7234
imp 7235 89
imp 3348 7236
imp 7231 7237
= 3727 3726
imp 7239 89
all 7240
imp 7241 89
* 3726 17
+ 7243 1
* 3726 5
= 7244 7245
imp 7246 89
all 7247
imp 7248 89
imp 113 7249
imp 7242 7250
all 7251
+ 7124 1
= 7253 117
imp 7254 89
all 7255
imp 7256 89
* 7124 17
+ 7258 1
= 7259 153
imp 7260 89
all 7261
imp 7262 89
imp 113 7263
imp 7257 7264
all 7265
all 7266
spec 162 389 974
spec 7267 389 7268
spec 7252 6 7269
spec 7238 1 7270
spec 97 389 974
mp 7227 7271 7272
mp 191 7273 974
mp 7191 7223 7274
mp 7158 7185 7275
= 401 401
spec 7152 17 974
refl 401
law 7279
mp 7277 7278 7280
intro 7281
mp 7154 7276 7282
mp 7034 7149 7283
mp 6988 7028 7284
= 401 398
= 6979 1
imp 7287 7003
spec 115 401 974
spec 7288 398 7289
= 1 6970
refl 398
law 7292
subst 7291 398 391 974 7293
subst 7287 391 398 7294 974
mp 7286 7290 7295
mp 6984 7285 7296
mp 6976 6977 7297
intro 7298
mp 191 7299 3361
intro 7300
dne 7301
intro 7302
intro 7303
intro 7304
gen 7305
gen 7306
gen 7307
gen 7308
gen 7309
gen 7310
mp 411 6968 7311
intro 7312
imp 1027 89
spec 215 1 974
spec 214 5 7315
imp 5622 5459
spec 211 5 974
spec 7317 1 7318
mp 205 7319 974
mp 209 7316 7320
spec 6354 1 6355
subst 1027 1 5 974 2883
mp 109 7322 7323
mp 113 974 7324
intro 7325
mp 7314 7321 7326
intro 7327
gen 7328
gen 7329
mp 388 7313 7330
intro 7331
= 601 5526
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
= 4633 4507
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
spec 7344 1 974
= 361 359
spec 7334 5 974
+ 132 1096
= 1 7350
refl 359
law 7352
subst 7351 359 361 974 7353
mp 7348 7349 7354
intro 7355
mp 7336 7347 7356
intro 7357
mp 7346 974 7358
intro 7359
gen 7360
mp 364 974 7361
intro 7362
dne 7363
mp 7339 974 7364
intro 7365
gen 7366
mp 367 974 7367
intro 7368
dne 7369
intro 7370
gen 7371
gen 7372
gen 7373
mp 381 7332 7374
intro 7375
= 360 117
imp 7377 89
all 7378
imp 7379 89
+ 117 151
= 360 7381
imp 7382 89
all 7383
imp 7384 89
= 360 151
imp 7386 89
all 7387
imp 7388 89
= 523 3504
imp 7390 89
all 7391
imp 7392 89
= 523 132
imp 7394 89
all 7395
imp 7396 89
imp 7393 7397
imp 5741 7398
= 689 18
imp 7400 89
all 7401
imp 7402 89
= 689 17
imp 7404 89
all 7405
imp 7406 89
imp 7403 7407
imp 5782 7408
all 7409
spec 340 117 974
spec 7410 17 7411
spec 7399 153 7412
= 153 153
spec 7387 5 974
refl 153
law 7416
mp 7414 7415 7417
intro 7418
mp 7389 7413 7419
= 319 342
spec 7383 1 974
= 358 1
= 1 7381
refl 342
law 7425
subst 7424 342 343 974 7426
+ 0 358
= 1 7428
= 7428 1
+ 0 3427
spec 3 3427 974
= 7428 2
* 1 132
= 360 7434
spec 66 117 974
spec 7435 1 7436
refl 343
law 7438
subst 7433 319 3427 7437 7439
subst 7430 7431 3427 7432 7440
subst 7429 343 3427 7441 7439
subst 7423 3427 343 7442 7437
subst 7423 343 342 7427 7443
mp 7421 7422 7444
intro 7445
mp 7385 7420 7446
mp 7380 974 7447
intro 7448
gen 7449
mp 346 974 7450
intro 7451
dne 7452
mp 323 974 7453
intro 7454
gen 7455
mp 349 974 7456
intro 7457
dne 7458
intro 7459
gen 7460
gen 7461
mp 357 7376 7462
intro 7463
= 319 5555
imp 7465 89
all 7466
imp 7467 89
= 360 17
imp 7469 89
all 7470
imp 7471 89
= 360 18
imp 7473 89
all 7474
imp 7475 89
imp 7476 4174
imp 7472 7477
= 523 17
imp 7479 89
all 7480
imp 7481 89
= 523 18
imp 7483 89
all 7484
imp 7485 89
imp 7486 5741
imp 7482 7487
all 7488
spec 335 17 974
spec 7489 1 7490
spec 7478 5 7491
mp 331 7492 974
spec 3576 1 3577
subst 4174 8 13 7494 974
mp 7468 7493 7495
intro 7496
intro 7497
gen 7498
gen 7499
gen 7500
mp 341 7464 7501
intro 7502
= 360 554
imp 7504 89
all 7505
= 523 117
imp 7507 89
all 7508
imp 7509 89
+ 5915 1
= 7511 132
imp 7512 89
all 7513
imp 7514 89
spec 92 132 974
subst 5782 0 17 6500 7516
intro 7517
= 118 0
imp 7519 89
all 7520
imp 7521 89
spec 317 17 974
+ 0 132
= 5663 7524
imp 7525 89
all 7526
imp 7527 89
+ 0 5
= 6116 7529
imp 7530 89
all 7531
imp 7532 89
= 133 0
imp 7534 89
all 7535
imp 7536 89
imp 7533 7537
+ 3513 1
= 7539 18
imp 7540 89
all 7541
imp 7542 89
imp 7543 6282
all 7544
spec 171 17 974
spec 7545 0 7546
spec 7538 117 7547
= 7511 7524
imp 7549 89
all 7550
imp 7551 89
= 5663 5915
imp 7553 89
all 7554
imp 7555 89
+ 391 132
= 5677 7557
imp 7558 89
all 7559
imp 7560 89
+ 7557 1
= 7562 5
imp 7563 89
all 7564
imp 7565 89
imp 7566 5689
imp 7561 7567
+ 0 117
spec 5704 554 5705
spec 7568 7569 7570
= 522 554
= 5662 1
imp 7573 5689
spec 115 522 974
spec 7574 554 7575
= 1 5915
spec 5407 17 5408
refl 554
law 7579
subst 7577 554 522 7578 7580
mp 7572 7576 7581
mp 7556 7571 7582
= 133 7524
imp 7584 89
all 7585
imp 7586 89
= 7562 391
imp 7588 89
all 7589
imp 7590 89
imp 2163 7566
imp 7591 7592
+ 686 391
+ 7594 1
= 7595 17
imp 7596 89
all 7597
imp 7598 89
= 7595 5
imp 7600 89
all 7601
imp 7602 89
imp 113 7603
imp 7599 7604
all 7605
spec 130 554 974
spec 7606 117 7607
spec 7593 7569 7608
mp 7515 7609 974
= 117 7569
spec 2303 7569 2304
= 1 7524
spec 3 117 974
refl 7569
law 7615
subst 7613 7569 117 7614 7616
mp 7611 7612 7617
mp 7587 7610 7618
mp 7552 7583 7619
mp 7528 7548 7620
mp 7522 7523 7621
mp 270 7518 7622
intro 7623
all 1135
imp 7625 89
= 7511 520
imp 7627 89
all 7628
imp 7629 89
= 7562 1853
imp 7631 89
all 7632
imp 7633 89
= 1854 5
imp 7635 89
all 7636
imp 7637 89
imp 7638 7566
imp 7634 7639
spec 7606 360 7607
spec 7640 117 7641
= 554 360
= 5915 1
imp 7644 7566
spec 115 554 974
spec 7645 360 7646
= 1 520
refl 360
law 7649
subst 7648 360 554 974 7650
mp 7643 7647 7651
mp 7630 7642 7652
= 1097 132
imp 7654 89
all 7655
imp 7656 89
= 877 1096
imp 7658 89
all 7659
imp 7660 89
= 1854 1160
imp 7662 89
all 7663
imp 7664 89
= 1161 5
imp 7666 89
all 7667
imp 7668 89
imp 7669 7638
imp 7665 7670
= 1240 17
imp 7672 89
all 7673
imp 7674 89
= 1240 5
imp 7676 89
all 7677
imp 7678 89
imp 113 7679
imp 7675 7680
all 7681
spec 130 360 974
spec 7682 358 7683
spec 7671 117 7684
= 1980 686
imp 7686 89
all 7687
imp 7688 89
= 1854 687
imp 7690 89
all 7691
imp 7692 89
imp 113 7693
imp 7689 7694
= 1986 1155
imp 7696 89
all 7697
imp 7698 89
+ 2678 1
= 7700 1278
imp 7701 89
all 7702
imp 7703 89
imp 113 7704
imp 7699 7705
all 7706
= 5371 117
imp 7708 89
all 7709
imp 7710 89
+ 5033 1
= 7712 153
imp 7713 89
all 7714
imp 7715 89
imp 113 7716
imp 7711 7717
all 7718
all 7719
spec 162 132 974
spec 7720 132 7721
spec 7707 1 7722
spec 7695 5 7723
spec 97 132 974
mp 3251 7724 7725
mp 209 7726 7320
mp 7661 7685 7727
= 358 117
= 1096 1
imp 7730 7669
spec 115 358 974
spec 7731 117 7732
mp 7729 7733 974
mp 7657 7728 7734
mp 7626 7653 7735
mp 7515 7624 7736
mp 7510 974 7737
intro 7738
= 689 132
imp 7740 89
all 7741
imp 7742 89
spec 7741 1 974
= 5526 5915
+ 1 687
= 7746 5406
= 687 132
imp 7747 7748
+ 1 2678
= 7750 13
= 2678 5
imp 7751 7752
all 7753
spec 46 523 974
spec 7754 117 7755
spec 7749 132 7756
= 688 1
+ 1096 523
+ 1160 687
= 7760 1
* 391 25
* 686 140
= 7763 1
= 7763 689
refl 7762
law 7766
subst 7765 25 5 974 7767
subst 7764 520 5915 974 7768
= 1 7763
* 686 118
+ 1160 689
= 7771 7772
* 1155 8
+ 1278 1921
= 7774 7775
all 7776
spec 74 391 974
spec 7777 17 7778
spec 7773 1 7779
subst 7770 7762 7759 7780 7767
subst 7761 7762 5915 7769 7781
= 688 7746
= 1 1160
refl 1096
law 7785
subst 7784 1096 132 974 7786
refl 5526
law 7788
subst 7783 132 1096 7787 7789
subst 7758 7759 5915 7782 7790
mp 7745 7757 7791
mp 7507 7744 7792
intro 7793
mp 7743 974 7794
intro 7795
gen 7796
mp 112 974 7797
intro 7798
dne 7799
mp 7510 974 7800
intro 7801
mp 205 7739 7802
intro 7803
dne 7804
mp 7510 974 7805
intro 7806
gen 7807
mp 7506 974 7808
intro 7809
dne 7810
mp 7472 974 7811
intro 7812
gen 7813
mp 322 974 7814
intro 7815
dne 7816
intro 7817
intro 7818
gen 7819
gen 7820
gen 7821
mp 336 7503 7822
intro 7823
spec 219 1 974
spec 218 0 7825
mp 316 7826 974
mp 102 7827 6297
intro 7828
gen 7829
mp 318 7824 7830
intro 7831
imp 6523 89
imp 984 89
spec 983 5 974
imp 286 1599
imp 431 1108
all 7837
imp 988 2273
all 7839
all 7840
spec 297 117 974
spec 7841 17 7842
spec 7838 5 7843
spec 7836 1 7844
mp 260 7845 974
mp 293 7835 7846
intro 7847
mp 7834 974 7848
intro 7849
gen 7850
mp 262 974 7851
intro 7852
dne 7853
mp 7833 974 7854
intro 7855
gen 7856
mp 265 6413 7857
intro 7858
dne 7859
mp 310 974 7860
intro 7861
imp 196 4203
+ 4255 1
= 7864 17
imp 7865 89
imp 385 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 225 7871
imp 7872 89
imp 7863 7873
imp 7874 89
spec 308 0 974
mp 7863 974 4252
mp 7872 7877 6470
intro 7878
mp 7875 7876 7879
intro 7880
mp 310 974 7881
intro 7882
mp 197 7862 7883
intro 7884
dne 7885
gen 7886
gen 7887
mp 312 7832 7888
intro 7889
mp 272 974 6504
spec 287 1 974
mp 260 7892 974
intro 7893
intro 7894
mp 290 7891 7895
intro 7896
intro 7897
gen 7898
gen 7899
gen 7900
gen 7901
mp 298 7890 7902
intro 7903
spec 226 1 974
mp 225 7905 974
imp 817 89
all 7907
imp 7908 89
imp 6530 89
all 7910
imp 7911 89
subst 472 5 198 974 1726
= 7 173
imp 7914 89
all 7915
imp 7916 89
+ 6788 5
= 7918 132
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7917 7923
imp 7924 89
imp 7925 89
all 7926
spec 250 1 974
spec 249 17 7928
= 7 389
imp 7930 89
all 7931
imp 7932 89
+ 6799 1
= 7934 391
imp 7935 89
imp 7933 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
= 7 392
imp 7945 89
all 7946
imp 7947 89
+ 397 1
= 7949 686
imp 7950 89
imp 7948 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
spec 7957 1 974
= 174 233
imp 7961 89
all 7962
imp 7963 89
imp 7964 7920
imp 7965 89
spec 7939 5 974
mp 7964 974 974
mp 7919 7968 974
intro 7969
mp 7966 7967 7970
intro 7971
mp 7941 7960 7972
intro 7973
mp 7959 974 7974
intro 7975
gen 7976
mp 7921 974 7977
intro 7978
dne 7979
intro 7980
mp 7922 974 974
intro 7982
intro 7983
mp 7924 974 7984
intro 7985
dne 7986
mp 7922 7981 7987
intro 7988
mp 7917 974 974
intro 7990
intro 7991
mp 7924 974 7992
intro 7993
dne 7994
mp 7917 7989 7995
intro 7996
mp 7925 7997 974
mp 7944 974 7998
intro 7999
gen 8000
mp 7927 7929 8001
intro 8002
dne 8003
subst 7912 198 5 7913 8004
mp 7909 974 8005
intro 8006
gen 8007
mp 201 7906 8008
intro 8009
dne 8010
intro 8011
gen 8012
gen 8013
mp 269 7904 8014
intro 8015
= 239 173
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 237 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 249 8026
all 8027
= 7918 0
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 7917 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
ind 249
+ 58 0
= 8040 0
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 231 8045
imp 8046 89
spec 8036 0 974
spec 231 1 974
mp 231 974 8049
* 198 0
+ 8051 0
= 8052 0
spec 8042 0 974
* 6 0
+ 8055 0
= 8056 1
mul0 198
law 8058
add0 8051
law 8060
subst 8057 8051 0 8059 8061
mp 8053 8054 8062
intro 8063
mp 8044 8050 8064
intro 8065
mp 8047 8048 8066
intro 8067
mp 8038 8039 8068
+ 400 5
= 8070 233
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 7933 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
mp 243 974 974
intro 8081
intro 8082
mp 245 974 8083
intro 8084
dne 8085
* 392 1
+ 8087 5
= 8088 389
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 7948 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
= 6 233
imp 8099 89
s 173
+ 8101 1
= 8102 389
imp 8103 89
all 8104
imp 8105 89
+ 400 173
= 8107 233
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
spec 8096 6 974
= 174 389
imp 8116 89
all 8117
imp 8118 89
imp 3574 89
s 233
+ 8121 1
= 8122 5
imp 8123 89
all 8124
imp 8125 89
imp 8120 8126
imp 3348 8127
spec 215 6 974
spec 8128 233 8129
mp 8119 8130 974
mp 8100 8131 974
mp 8106 974 8132
+ 238 6
= 8134 173
spec 8109 1 974
+ 397 173
= 8137 1
s 239
+ 397 17
s 8140
= 8141 198
refl 8139
law 8143
subst 8142 239 17 974 8144
addS 238 5
law 8146
subst 8138 8139 173 8145 8147
mp 8135 8136 8148
intro 8149
mp 8111 8133 8150
intro 8151
mp 8114 8115 8152
intro 8153
mp 8098 974 8154
intro 8155
+ 400 0
= 8157 233
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 6718 8162
imp 8163 89
spec 8096 0 974
spec 231 117 974
mp 6718 974 8166
* 233 198
+ 8168 0
= 8169 173
spec 8159 198 974
+ 7208 0
= 8172 1
+ 238 233
= 7051 1
+ 64 1
+ 64 173
= 8176 8177
= 1 389
= 1 173
refl 6
law 8181
subst 8180 6 233 974 8182
subst 8179 233 6 8183 3452
+ 58 6
refl 8185
law 8186
subst 8178 6 233 8184 8187
subst 8175 8134 173 8148 8188
mulS 233 1
law 8190
add0 8168
law 8192
subst 8173 8168 8174 8191 8193
subst 8173 8174 173 8189 8194
mp 8170 8171 8195
intro 8196
mp 8161 8167 8197
intro 8198
mp 8164 8165 8199
intro 8200
mp 8098 974 8201
intro 8202
mp 8100 8156 8203
intro 8204
dne 8205
mp 8098 974 8206
intro 8207
gen 8208
mp 242 8086 8209
intro 8210
dne 8211
intro 8212
mp 237 974 974
intro 8214
intro 8215
mp 245 974 8216
intro 8217
dne 8218
mp 237 8213 8219
mp 8080 974 8220
intro 8221
gen 8222
mp 248 974 8223
intro 8224
dne 8225
intro 8226
gen 8227
mp 8028 8069 8228
gen 8229
mp 251 8016 8230
intro 8231
gen 6496
mp 232 8232 8233
intro 8234
spec 203 1 974
mp 197 8236 6468
intro 8237
gen 8238
mp 227 8235 8239
intro 8240
spec 5503 1 5504
spec 5561 5 8242
imp 434 3348
imp 126 8244
spec 215 5 974
spec 8245 1 8246
mp 113 8247 974
mp 192 8248 974
mp 191 8243 8249
mp 209 8250 974
mp 5586 5587 8251
intro 8252
dne 8253
intro 8254
intro 8255
gen 8256
gen 8257
mp 220 8241 8258
intro 8259
mp 197 8236 974
spec 771 1 974
+ 389 5
= 8263 1
= 1 138
refl 140
law 8266
subst 8265 140 17 974 8267
subst 445 17 140 8268 2862
= 8263 133
+ 51 2788
+ 117 198
+ 132 6
= 1 8273
= 8273 1
+ 117 221
+ 132 1750
= 8277 1
+ 51 118
+ 51 3504
= 8280 221
spec 5407 1 5408
refl 8279
law 8283
subst 8281 118 2788 8282 8284
+ 132 221
+ 51 133
= 8286 8287
+ 391 8
+ 5 2159
= 8289 8290
all 8291
spec 34 117 974
spec 8292 51 8293
spec 8288 1 8294
subst 8278 8279 8271 8285 8295
= 8273 133
= 6 1
+ 1 51
spec 15 1 974
spec 14 51 8300
= 1 3575
= 3575 1
s 2944
= 3583 198
add0 1
law 8306
refl 8304
law 8308
subst 8305 2944 1 8307 8309
addS 1 0
law 8311
subst 8303 8304 198 8310 8312
refl 8299
law 8314
subst 8302 8299 198 8313 8315
subst 8298 8299 221 8301 8316
refl 8272
law 8318
subst 8297 198 221 8317 8319
subst 8275 8276 8271 8296 8320
subst 8274 8272 8271 8321 8319
+ 51 117
+ 8323 1
+ 51 132
+ 8325 5
= 8326 1
+ 8325 1
= 8328 8287
+ 1750 1
+ 51 8
= 8330 8331
all 8332
spec 23 51 974
spec 8333 117 8334
spec 8329 1 8335
subst 8327 8279 8271 8285 8336
= 8263 13
+ 117 51
spec 5407 51 5408
+ 132 51
= 1 8341
= 8341 1
s 4922
s 5956
= 8345 198
refl 8344
law 8347
subst 8346 4922 117 4924 8348
addS 117 0
law 8350
subst 8343 8344 233 8349 8351
refl 8339
law 8353
subst 8342 8339 233 8352 8354
subst 3416 8339 8323 8340 8355
refl 412
law 8357
subst 8338 233 8323 8356 8358
subst 8264 8324 8271 8337 8359
subst 8264 8271 8272 8322 8360
subst 8270 198 5 7913 8361
subst 8264 140 17 8269 8362
mp 5556 8262 8363
intro 8364
mp 773 974 8365
intro 8366
gen 8367
mp 201 8261 8368
intro 8369
dne 8370
mp 5559 974 8371
intro 8372
= 117 118
subst 8374 0 1 5821 5827
subst 3056 25 5 974 8375
mp 37 974 8376
intro 8377
dne 8378
mp 5559 974 8379
intro 8380
mp 197 8373 8381
intro 8382
dne 8383
mp 5559 974 8384
intro 8385
gen 8386
mp 112 974 8387
intro 8388
dne 8389
intro 8390
intro 8391
gen 8392
gen 8393
mp 216 8260 8394
intro 8395
imp 191 89
= 8 173
imp 8398 89
all 8399
imp 8400 89
imp 8397 8401
all 8402
imp 211 8403
all 8404
imp 102 89
imp 8406 316
all 8407
ind 211
mp 102 974 6297
intro 8410
dne 8411
intro 8412
gen 8413
mp 8408 8409 8414
= 25 233
imp 8416 89
all 8417
imp 8418 89
= 8 389
imp 8420 89
all 8421
imp 8422 89
spec 180 1 974
spec 179 17 8424
imp 5490 89
imp 8426 2214
spec 8427 1 974
imp 5490 6740
spec 180 17 974
spec 8429 1 8430
mp 126 8431 974
subst 5500 198 5 7913 8432
mp 5559 974 8433
intro 8434
mp 5622 8428 8435
mp 5459 8425 8436
subst 8423 198 5 7913 8437
mp 8419 974 8438
intro 8439
gen 8440
mp 201 8261 8441
intro 8442
dne 8443
mp 8401 974 8444
intro 8445
= 8 233
imp 8447 89
all 8448
imp 8449 89
spec 102 6 974
subst 8450 0 1 5821 8451
mp 8401 974 8452
intro 8453
mp 197 8446 8454
intro 8455
dne 8456
intro 8457
gen 8458
intro 8459
gen 8460
mp 8405 8415 8461
mp 212 8396 8462
intro 8463
= 198 0
imp 8465 89
= 6 198
imp 8467 89
all 8468
imp 8469 89
imp 8466 8470
imp 203 8471
all 8472
imp 4203 89
= 0 198
imp 8475 89
all 8476
imp 8477 89
imp 8474 8478
ind 203
mp 4203 974 1887
intro 8481
dne 8482
intro 8483
mp 8479 8480 8484
= 198 198
spec 8468 1 974
refl 198
law 8488
mp 8486 8487 8489
intro 8490
intro 8491
intro 8492
gen 8493
mp 8473 8485 8494
mp 204 8464 8495
intro 8496
mp 191 8243 974
spec 115 1 974
spec 114 5 8499
mp 1027 8500 4893
mp 209 8498 8501
mp 5586 5587 8502
intro 8503
intro 8504
gen 8505
gen 8506
mp 195 8497 8507
intro 8508
nz 1
law 8510
+ 5 198
= 8512 3582
+ 1 6
= 8514 2944
= 6 0
imp 8515 8516
+ 1 173
= 8518 13
= 173 5
imp 8519 8520
all 8521
spec 46 198 974
spec 8522 0 8523
spec 8517 5 8524
+ 17 6
= 8526 1
+ 173 5
= 8528 1
subst 8529 5 3582 5927 974
+ 51 13
= 1 8528
+ 3538 5
= 8533 1
+ 51 18
= 8535 221
refl 8331
law 8537
subst 8536 8 13 7494 8538
+ 3538 1
+ 51 25
= 8540 8541
spec 8333 5 8334
spec 8542 1 8543
subst 8534 8331 8531 8539 8544
= 8528 13
refl 7
law 8547
subst 8546 6 1750 3598 8548
subst 8529 8330 8531 8545 8549
subst 8532 7 8531 8550 8548
+ 5 221
+ 17 1750
= 8553 1
+ 17 221
= 8555 8541
+ 117 8
+ 5 118
= 8557 8558
all 8559
spec 34 5 974
spec 8560 51 8561
spec 8556 1 8562
subst 8554 8331 8531 8539 8563
= 8526 25
refl 8512
law 8566
subst 8565 198 221 8317 8567
subst 8527 8552 8531 8564 8568
subst 8527 8531 7 8551 8569
subst 8527 7 3582 8530 8570
mp 8513 8525 8571
mp 8465 8511 8572
mp 89 974 8573
intro 8574
gen 8575
mp 184 974 8576
intro 8577
dne 8578
intro 8579
gen 8580
mp 187 8509 8581
intro 8582
spec 6770 1 974
= 3683 198
subst 472 5 25 5801 1726
= 3683 1
+ 51 42
s 25
= 1 3684
= 3684 1
+ 42 51
+ 581 51
= 8593 1
+ 1 3538
= 8552 8331
spec 34 1 974
spec 33 51 8597
spec 8596 17 8598
+ 1 3579
+ 5 8339
= 8601 8
spec 3542 51 3543
refl 8600
law 8604
subst 8602 3579 3538 8603 8605
= 5588 8558
spec 23 1 974
spec 22 17 8608
spec 8607 51 8609
subst 8594 8600 8595 8606 8610
subst 8594 8595 8588 8599 8611
s 42
= 1 8593
+ 42 0
s 8615
+ 581 0
s 8617
= 8618 198
add0 42
law 8620
refl 8616
law 8622
subst 8619 8615 42 8621 8623
addS 42 0
law 8625
subst 8594 8616 8613 8624 8626
refl 8592
law 8628
subst 8614 8592 8613 8627 8629
= 3684 198
refl 8589
law 8632
subst 8631 25 42 5119 8633
subst 8591 8613 8592 8630 8634
subst 8591 8592 8588 8612 8635
subst 8590 8589 8588 8636 8633
+ 8323 5
= 8638 1
+ 51 140
= 8640 221
refl 8541
law 8642
subst 8641 25 42 5119 8643
= 8324 8279
spec 8333 17 8334
spec 8645 1 8646
subst 8639 8541 8588 8644 8647
= 3683 13
= 233 1
= 1 8339
= 8339 1
= 8344 198
refl 3585
law 8654
subst 8653 3584 17 4913 8655
addS 17 0
law 8657
subst 8652 3585 173 8656 8658
refl 3579
law 8660
subst 8651 3579 173 8659 8661
subst 8650 3579 3538 8603 8662
refl 174
law 8664
subst 8649 173 3538 8663 8665
subst 8587 8540 8588 8648 8666
subst 8587 8588 8589 8637 8667
subst 8585 25 5 8586 8668
mp 175 8584 8669
intro 8670
mp 6772 974 8671
intro 8672
gen 8673
mp 112 974 8674
intro 8675
dne 8676
intro 8677
gen 8678
gen 8679
mp 181 8583 8680
intro 8681
spec 135 1 974
+ 118 5
= 8684 18
= 6116 118
= 3504 117
imp 8686 8687
= 5715 8
= 5714 5
imp 8689 8690
all 8691
spec 40 118 974
spec 8692 17 8693
spec 8688 5 8694
+ 3504 17
= 8696 1
+ 1 581
+ 138 5
= 1 8699
= 8699 1
+ 519 5
= 8702 1
+ 5 2788
spec 8560 1 8561
spec 32 117 8705
+ 17 3504
= 8707 25
refl 8558
law 8709
subst 8708 118 2788 8282 8710
+ 17 133
= 5597 8712
= 164 8557
all 8714
spec 23 5 974
spec 8715 117 8716
spec 8713 1 8717
subst 8703 8558 8704 8711 8718
subst 8703 8704 8698 8706 8719
= 8699 13
refl 164
law 8722
subst 8721 140 581 5409 8723
subst 8701 5588 8698 8720 8724
subst 8700 164 8698 8725 8723
+ 2788 5
+ 5464 17
= 8728 1
+ 1 140
+ 5 138
= 8731 8
refl 8730
law 8733
subst 8732 140 581 5409 8734
+ 5464 1
= 8736 6099
spec 22 117 8608
spec 8737 5 8738
subst 8729 8730 8698 8735 8739
= 8696 42
refl 8684
law 8742
subst 8741 118 2788 8282 8743
subst 8697 8727 8698 8740 8744
subst 8697 8698 164 8726 8745
subst 8697 164 18 974 8746
mp 8685 8695 8747
mp 119 8683 8748
intro 8749
mp 137 974 8750
intro 8751
gen 8752
mp 167 974 8753
intro 8754
dne 8755
intro 8756
gen 8757
gen 8758
gen 8759
mp 172 8682 8760
intro 8761
= 838 151
imp 8763 89
all 8764
imp 8765 89
* 686 132
+ 8767 1
= 8768 837
imp 8769 89
all 8770
imp 8771 89
* 5 117
+ 8773 360
+ 837 8774
= 8775 151
spec 8770 8774 974
* 17 132
+ 8778 64
+ 8767 8779
= 8780 3427
= 1 5723
refl 3513
law 8783
subst 8782 3513 132 974 8784
subst 1919 132 3513 8785 6893
* 5723 5
+ 8778 8787
+ 8767 8788
* 5723 1
= 8789 8790
= 1 3504
refl 118
law 8793
subst 8792 118 17 974 8794
subst 445 17 118 8795 2862
= 8789 1
* 117 391
+ 8773 8798
+ 6084 8799
+ 64 8800
* 3513 118
* 5723 3504
= 1 8803
= 8803 1
* 5471 2788
+ 17 686
* 8807 5464
= 8808 1
+ 64 8773
+ 6084 8798
+ 8810 8811
+ 3423 8778
* 132 686
+ 2636 8814
+ 8813 8815
= 8816 1
+ 8773 8811
+ 64 8818
+ 8778 8815
+ 3423 8820
= 8821 3435
+ 8778 6094
+ 8778 1
+ 2636 8824
= 8823 8825
+ 8798 8
+ 8798 1
+ 5 8828
= 8827 8829
all 8830
spec 34 8773 974
spec 8831 6084 8832
spec 8826 8798 8833
refl 8819
law 8835
subst 8822 8818 8800 8834 8836
+ 8813 1
+ 3423 8824
= 8838 8839
+ 3436 5
+ 8841 1
+ 3436 8
= 8842 8843
all 8844
spec 23 64 974
spec 8845 8773 8846
spec 8840 8811 8847
subst 8817 8819 8801 8837 8848
* 5 2788
* 391 2788
+ 8850 8851
* 17 5464
* 686 5464
+ 8853 8854
= 8855 1
+ 8810 8851
+ 8813 8854
= 8858 8838
= 8854 1
+ 523 837
+ 687 8767
= 8862 1
+ 6084 837
+ 2636 8767
= 8865 6094
spec 2657 117 2658
refl 8864
law 8868
subst 8866 837 8798 8867 8869
+ 1 8767
= 8862 8871
refl 8861
law 8873
subst 8872 523 6084 6125 8874
subst 8863 8864 8811 8870 8875
* 686 8
+ 687 689
= 8877 8878
spec 7777 1 7778
spec 8879 117 8880
subst 8860 8861 8811 8876 8881
refl 8857
law 8883
subst 8859 8851 8811 8882 8884
+ 1 8854
= 8855 8886
= 8853 1
+ 59 8773
+ 69 8778
+ 1 8778
= 8890 8891
= 70 6007
spec 66 5 974
spec 8893 1 8894
refl 8889
law 8896
subst 8892 59 64 8895 8897
* 117 8
+ 153 319
= 8899 8900
all 8901
spec 74 5 974
spec 8902 1 8903
spec 72 117 8904
subst 8888 8889 8810 8898 8905
refl 8852
law 8907
subst 8887 8850 8810 8906 8908
subst 8856 8857 8812 8885 8909
* 8807 1
+ 70 689
= 8911 8912
* 140 1
+ 319 59
= 8914 8915
all 8916
spec 80 5 974
spec 8917 391 8918
spec 8913 2788 8919
subst 8809 8852 8812 8910 8920
subst 8809 8812 8801 8849 8921
* 5471 118
* 8807 3504
= 8924 8911
refl 8923
law 8926
subst 8925 118 2788 8282 8927
* 1 3504
= 8803 8929
spec 5189 5 5190
refl 8802
law 8932
subst 8930 3513 5471 8931 8933
subst 8805 8923 8806 8928 8934
subst 8805 8806 8801 8922 8935
subst 8804 8802 8801 8936 8933
+ 6084 8773
+ 64 8938
+ 8798 8939
+ 2636 8778
+ 3423 8941
+ 8814 8942
= 8943 1
+ 8798 8938
+ 64 8945
+ 8814 8941
+ 3423 8947
= 8948 3435
= 8947 1
+ 8798 8773
+ 6084 8951
+ 8814 8778
+ 2636 8953
= 8954 6094
+ 8814 1
+ 1 8814
= 8956 8957
spec 15 8798 974
spec 8958 8773 8959
refl 8952
law 8961
subst 8955 8951 8799 8960 8962
+ 8814 6094
+ 2636 8956
= 8964 8965
* 391 1155
+ 8967 8
+ 8967 1
+ 5 8969
= 8968 8970
all 8971
spec 34 8798 974
spec 8972 6084 8973
spec 8966 8773 8974
subst 8950 8952 8800 8963 8975
refl 8946
law 8977
subst 8949 8945 8800 8976 8978
+ 8814 3435
+ 3423 8956
= 8980 8981
spec 8972 64 8973
spec 8982 8938 8983
subst 8944 8946 8801 8979 8984
* 3513 1
+ 8773 8986
+ 8798 8987
+ 8814 8788
= 8989 8956
= 8788 1
+ 64 6084
+ 8773 8992
+ 3423 2636
+ 8778 8994
= 8995 1
+ 8773 6084
+ 64 8997
+ 8778 2636
+ 3423 8999
= 9000 3435
= 8824 8891
spec 15 8773 974
spec 9002 6084 9003
refl 8998
law 9005
subst 9001 8997 8938 9004 9006
+ 8778 3435
= 9008 8839
spec 8831 64 8832
spec 9009 6084 9010
subst 8996 8998 8939 9007 9011
= 8788 8824
= 8787 1
* 5471 1
* 8807 5
= 9016 1
+ 59 523
+ 69 687
= 9019 1
+ 64 523
+ 3423 687
= 9022 3435
refl 9021
law 9024
subst 9023 523 6084 6125 9025
= 9019 7746
refl 9018
law 9028
subst 9027 59 64 8895 9029
subst 9020 9021 8992 9026 9030
spec 8913 1 8919
subst 9017 9018 8992 9031 9032
= 8787 64
refl 8986
law 9035
subst 9034 3513 5471 8931 9036
subst 9014 9015 8992 9033 9037
refl 8987
law 9039
subst 9013 8986 8992 9038 9040
subst 8991 8993 8939 9012 9041
refl 8988
law 9043
subst 8990 8987 8939 9042 9044
+ 1 8788
= 8789 9046
+ 837 8987
refl 9048
law 9049
subst 9047 837 8798 8867 9050
subst 8797 8988 8940 9045 9051
subst 8797 8940 8801 8985 9052
subst 8797 8801 8802 8937 9053
subst 8791 118 17 8796 9054
subst 8781 3513 132 8786 9055
mp 8776 8777 9056
intro 9057
mp 8772 974 9058
intro 9059
gen 9060
mp 121 974 9061
intro 9062
dne 9063
mp 8766 974 9064
intro 9065
gen 9066
mp 136 974 9067
intro 9068
dne 9069
intro 9070
intro 9071
gen 9072
gen 9073
gen 9074
gen 9075
mp 163 8762 9076
intro 9077
+ 3650 1
= 9079 138
imp 9080 89
all 9081
imp 9082 89
+ 3669 1
= 9084 3650
imp 9085 89
all 9086
imp 9087 89
+ 3650 8
= 9089 138
spec 9086 8 974
+ 3669 18
= 9092 2788
= 9092 5724
= 9092 1
+ 5 6049
+ 1 9096
+ 3513 118
+ 5723 3504
= 1 9099
= 9099 1
+ 5471 2788
+ 8807 5464
= 9103 1
+ 1 6049
+ 5 9105
spec 32 6049 8705
+ 391 2788
+ 5 9108
+ 686 5464
+ 17 9110
= 9111 25
= 9110 1
+ 1 3650
+ 5 3669
= 9115 8
spec 5189 117 5190
refl 9114
law 9118
subst 9116 3650 6049 9117 9119
+ 1155 8
+ 5 1986
= 9121 9122
all 9123
spec 34 391 974
spec 9124 1 9125
spec 5079 117 9126
subst 9113 9114 9105 9120 9127
refl 9109
law 9129
subst 9112 9108 9105 9128 9130
+ 8807 1
+ 17 1980
= 9132 9133
spec 8715 391 8716
spec 9134 2788 9135
subst 9104 9109 9106 9131 9136
subst 9104 9106 9097 9107 9137
+ 5471 118
+ 8807 3504
= 9140 9132
refl 9139
law 9142
subst 9141 118 2788 8282 9143
+ 1 3504
= 9099 9145
refl 9098
law 9147
subst 9146 3513 5471 8931 9148
subst 9101 9139 9102 9144 9149
subst 9101 9102 9097 9138 9150
subst 9100 9098 9097 9151 9148
+ 6049 13
+ 6059 5555
= 9154 1
+ 1 5471
+ 117 9156
+ 5 8807
+ 132 9158
= 9159 1
+ 117 5471
+ 1 9161
+ 132 8807
+ 5 9163
= 9164 8
+ 132 25
= 9166 8712
spec 8292 5 8293
spec 9167 391 9168
refl 9162
law 9170
subst 9165 9161 9096 9169 9171
spec 8292 1 8293
spec 6100 5471 9173
subst 9160 9162 9097 9172 9174
+ 391 13
+ 117 9176
+ 686 5555
+ 132 9178
= 9179 133
= 9178 1
+ 1 3513
+ 5 5723
= 9183 8
refl 9182
law 9185
subst 9184 3513 5471 8931 9186
spec 5079 5 9126
subst 9181 9182 9156 9187 9188
refl 9177
law 9190
subst 9180 9176 9156 9189 9191
+ 6059 1
+ 132 1980
= 9193 9194
= 7539 8289
all 9196
spec 23 117 974
spec 9197 391 9198
spec 9195 13 9199
subst 9155 9177 9157 9192 9200
subst 9155 9157 9097 9175 9201
+ 6049 8
+ 6059 18
= 9204 9193
refl 9203
law 9206
subst 9205 8 13 7494 9207
+ 1 18
= 9092 9209
refl 9089
law 9211
subst 9210 3650 6049 9117 9212
subst 9095 9203 9153 9208 9213
subst 9095 9153 9097 9202 9214
subst 9095 9097 9098 9152 9215
subst 9094 118 17 8796 9216
subst 9093 3513 132 8786 9217
mp 9090 9091 9218
intro 9219
mp 9088 974 9220
intro 9221
gen 9222
mp 121 974 9223
intro 9224
dne 9225
mp 9083 974 9226
intro 9227
gen 9228
mp 136 974 9229
intro 9230
dne 9231
intro 9232
intro 9233
gen 9234
gen 9235
gen 9236
gen 9237
mp 150 9078 9238
intro 9239
= 6098 17
spec 6376 8 974
+ 391 18
= 9243 1
= 9243 13
= 1 5714
refl 3504
law 9247
subst 9246 3504 117 974 9248
subst 1472 117 3504 9249 2307
+ 1 5464
+ 5714 5
= 1 9252
= 9252 1
+ 5609 5
= 9255 1
+ 5 5406
spec 32 132 8705
+ 17 3513
= 9259 25
spec 5068 1 5069
refl 6099
law 9262
subst 9260 133 5406 9261 9263
+ 17 2159
= 5610 9265
spec 8715 132 8716
spec 9266 1 9267
subst 9256 6099 9257 9264 9268
subst 9256 9257 9251 9258 9269
= 9252 13
spec 5068 5 5069
refl 6116
law 9273
subst 9271 3504 5464 9272 9274
subst 9254 8736 9251 9270 9275
subst 9253 6116 9251 9276 9274
+ 132 13
+ 391 5555
= 9279 1
+ 5 5714
= 9281 8
refl 9145
law 9283
subst 9282 3504 5464 9272 9284
spec 5080 1 5081
spec 8291 5 9286
subst 9280 9145 9251 9285 9287
= 9243 2159
refl 6098
law 9290
subst 9289 8 13 7494 9291
subst 9244 9278 9251 9288 9292
subst 9244 9251 6116 9277 9293
subst 9245 3504 117 9250 9294
subst 9244 118 17 8796 9295
mp 9241 9242 9296
intro 9297
mp 6378 974 9298
intro 9299
gen 9300
mp 121 974 9301
intro 9302
dne 9303
mp 5652 974 9304
intro 9305
gen 9306
mp 121 974 9307
intro 9308
dne 9309
intro 9310
intro 9311
gen 9312
gen 9313
gen 9314
mp 131 9240 9315
intro 9316
= 3582 1
spec 111 0 974
= 3584 1
subst 9320 5 1 974 3588
mp 9318 9319 9321
intro 9322
intro 9323
gen 9324
gen 9325
mp 116 9317 9326
intro 9327
= 8299 198
spec 105 51 974
= 1 6
subst 9331 198 221 8317 8489
subst 8303 221 198 9332 8301
mp 9329 9330 9333
intro 9334
gen 9335
mp 108 9328 9336
intro 9337
spec 100 1 974
mp 3 9339 6627
intro 9340
gen 9341
mp 103 9338 9342
intro 9343
= 2944 1
spec 95 0 974
mp 9345 9346 8307
intro 9347
gen 9348
mp 98 9344 9349
intro 9350
* 1 0
= 9352 0
spec 90 0 974
mul0 1
law 9355
mp 9353 9354 9356
intro 9357
gen 9358
mp 93 9351 9359
intro 9360
* 69 198
* 5 198
* 17 9363
= 9362 9364
imp 84 9365
all 9366
* 59 0
* 5 9352
= 9368 9369
ind 84
* 69 0
= 9372 1
= 4259 70
= 1 4255
refl 9352
law 9376
subst 9375 9352 0 9356 9377
refl 4255
law 9379
subst 9374 0 9352 9378 9380
= 1 4259
subst 9382 4255 0 4264 9380
subst 1878 4255 9369 9381 9383
mul0 59
law 9385
subst 9373 0 9369 9384 9386
mp 9370 9371 9387
* 281 6
= 9389 1
+ 82 69
* 281 5
+ 9392 281
= 9393 1
+ 83 69
* 117 69
+ 9396 281
= 9397 1
+ 59 5
* 17 9399
+ 69 17
* 117 9401
= 9402 319
= 1 786
mulS 5 1
law 9405
refl 9363
law 9407
subst 9404 9363 9399 9406 9408
refl 9400
law 9410
subst 9403 9399 9363 9409 9411
= 1 9402
* 117 256
+ 9396 319
= 9414 9415
spec 3567 59 3568
spec 9416 5 9417
subst 9413 9400 9395 9418 9411
subst 9398 9400 9364 9412 9419
= 9393 3554
refl 9391
law 9422
subst 9421 82 83 974 9423
subst 9394 9395 9364 9420 9424
mulS 69 1
law 9426
subst 9390 9391 9364 9425 9427
intro 9428
gen 9429
mp 9367 9388 9430
gen 9431
gen 9432
mp 87 9361 9433
intro 9434
* 554 5
= 9436 1
* 1 18
* 5 554
= 9439 1
+ 6007 64
+ 8773 3423
= 9442 1
+ 70 64
+ 153 3423
= 9445 796
spec 66 1 974
spec 65 5 9447
refl 9444
law 9449
subst 9446 64 59 9448 9450
= 9442 3424
spec 65 17 9447
refl 9441
law 9454
subst 9452 6007 70 9453 9455
subst 9443 9444 77 9451 9456
* 5 118
+ 8773 59
= 9458 9459
spec 74 1 974
spec 73 17 9461
spec 9460 5 9462
subst 9440 9441 77 9457 9463
* 554 1
* 1 554
= 9465 9466
spec 66 18 974
spec 9467 1 9468
subst 9437 9438 77 9464 9469
gen 9470
gen 9471
gen 9472
mp 81 9435 9473
intro 9474
* 17 8512
* 17 198
+ 69 9477
= 9476 9478
imp 72 9479
all 9480
* 5 2944
+ 59 4255
= 9482 9483
ind 72
* 17 3582
= 9486 1
= 69 1
+ 59 0
+ 69 0
= 9490 256
refl 9489
law 9492
subst 9491 0 4255 9383 9493
= 1 9490
add0 59
law 9496
subst 9495 9489 59 9497 9493
subst 9488 9489 9483 9494 9498
= 9486 70
refl 9482
law 9501
subst 9500 2944 1 8307 9502
subst 9487 59 9483 9499 9503
mp 9484 9485 9504
* 117 8526
= 9506 1
* 17 9
s 18
* 117 9509
= 9510 1
+ 68 17
* 117 18
+ 9513 117
= 9514 1
+ 71 17
+ 281 153
+ 9517 117
= 9518 1
+ 70 17
+ 69 9520
+ 153 117
+ 281 9522
= 9523 282
* 117 6
= 1 9525
mulS 17 1
law 9527
refl 9477
law 9529
subst 9526 9477 9520 9528 9530
refl 9521
law 9532
subst 9524 9520 9477 9531 9533
+ 9517 1
+ 281 796
= 9535 9536
+ 3027 1
+ 417 8
= 9538 9539
all 9540
spec 23 69 974
spec 9541 70 9542
spec 9537 17 9543
subst 9519 9521 9478 9534 9544
= 9514 2788
refl 9512
law 9547
subst 9546 68 71 974 9548
subst 9515 9516 9478 9545 9549
mulS 17 8
law 9551
subst 9511 9512 9478 9550 9552
= 9506 319
addS 5 1
law 9555
refl 9476
law 9557
subst 9554 8512 9 9556 9558
subst 9507 9508 9478 9553 9559
intro 9560
gen 9561
mp 9481 9505 9562
gen 9563
gen 9564
mp 75 9475 9565
intro 9566
* 198 5
= 9363 9568
imp 65 9569
all 9570
= 9352 48
ind 65
= 4255 1
= 1 633
refl 48
law 9576
subst 9575 48 0 4915 9577
subst 9574 0 48 9578 9356
mp 9572 9573 9579
= 786 1
= 9401 1
+ 64 5
* 6 17
= 1 9584
spec 62 1 974
spec 61 5 9586
refl 9568
law 9588
subst 9585 9568 9583 9587 9589
= 9401 42
refl 9399
law 9592
subst 9591 59 64 974 9593
subst 9582 9583 9568 9590 9594
subst 9581 9399 9568 9595 9406
intro 9596
gen 9597
mp 9571 9580 9598
gen 9599
mp 67 9567 9600
intro 9601
* 6 198
+ 9363 198
= 9603 9604
imp 61 9605
all 9606
+ 9352 0
= 8051 9608
ind 61
= 8055 1
= 1 4256
add0 9352
law 9613
refl 9608
law 9615
subst 9612 9608 9352 9614 9616
subst 1878 9352 9608 9617 9378
subst 9611 0 9608 9618 8059
mp 9609 9610 9619
* 173 6
= 9621 1
+ 6785 173
= 9623 1
+ 60 6
+ 69 5
+ 9626 173
= 9627 1
+ 60 5
s 9629
+ 9626 17
s 9631
= 9632 1
+ 9399 1
s 9634
+ 9401 5
s 9636
= 9637 1
+ 9399 198
+ 9401 6
= 9640 8514
refl 9639
law 9642
subst 9641 9399 9363 9409 9643
= 1 9640
addS 9399 1
law 9646
subst 9645 9639 9635 9647 9643
subst 9638 9639 9604 9644 9648
= 9632 198
+ 9626 1
+ 256 5
= 9651 9652
+ 3421 1
+ 282 5
= 9654 9655
all 9656
spec 29 59 974
spec 9657 1 9658
spec 9653 5 9659
refl 9630
law 9661
subst 9650 9629 9634 9660 9662
subst 9633 9635 9604 9649 9663
addS 60 5
law 9665
subst 9628 9630 9604 9664 9666
= 9623 8518
subst 9668 58 60 974 8187
subst 9624 9625 9604 9667 9669
mulS 6 1
law 9671
subst 9622 8185 9604 9670 9672
intro 9673
gen 9674
mp 9607 9620 9675
gen 9676
mp 63 9602 9677
intro 9678
* 51 198
= 9680 198
imp 56 9681
all 9682
* 51 0
= 9684 0
ind 56
mul0 51
law 9687
mp 9685 9686 9688
* 51 6
= 9690 1
+ 55 51
+ 1733 51
= 9693 1
+ 55 0
s 9695
+ 1733 0
s 9697
= 9698 1
s 55
s 1733
= 9701 198
refl 9700
law 9703
subst 9702 55 1 974 9704
= 9698 198
add0 55
law 9707
refl 9696
law 9709
subst 9706 9695 55 9708 9710
subst 9699 9700 198 9705 9711
addS 55 0
law 9713
subst 9694 9696 198 9712 9714
mulS 51 1
law 9716
subst 9691 9692 198 9715 9717
intro 9718
gen 9719
mp 9683 9689 9720
mp 57 9679 9721
intro 9722
= 6350 1
+ 9352 1
+ 4255 5
= 9726 1
= 9726 13
refl 9725
law 9729
subst 9728 9352 0 9356 9730
subst 9727 2 1 6627 9731
mulS 1 0
law 9733
subst 9724 9725 1 9732 9734
gen 9735
mp 54 9723 9736
intro 9737
* 0 198
= 9739 0
imp 49 9740
all 9741
* 0 0
= 9743 0
ind 49
mul0 0
law 9746
mp 9744 9745 9747
* 0 6
= 9749 1
+ 48 0
+ 633 0
= 9752 1
add0 48
law 9754
subst 9753 48 0 974 9755
mulS 0 1
law 9757
subst 9750 9751 0 9756 9758
intro 9759
gen 9760
mp 9742 9748 9761
mp 50 9738 9762
intro 9763
= 118 25
imp 9765 3025
= 133 8
imp 9767 4340
all 9768
spec 40 17 974
spec 9769 5 9770
spec 9766 1 9771
= 581 1
spec 14 5 8300
subst 9773 13 8 9774 974
subst 5808 42 8 9775 5119
mp 36 9772 9776
intro 9777
gen 9778
gen 9779
gen 9780
mp 47 9764 9781
intro 9782
+ 17 198
= 9784 8512
imp 9785 37
imp 38 9786
all 9787
= 3582 2944
imp 9789 109
ind 38
subst 9320 2944 1 8307 974
subst 433 3582 1 9792 5927
intro 9793
mp 9790 9791 9794
= 8589 9
inj 25 8
law 9797
+ 117 6
= 9799 1
subst 9800 8512 9 9556 974
= 1 9799
addS 17 1
law 9803
refl 9784
law 9805
subst 9802 9784 8589 9804 9806
subst 8591 9784 9 9801 9807
mp 9796 9798 9808
mp 36 974 9809
intro 9810
intro 9811
gen 9812
mp 9788 9795 9813
gen 9814
gen 9815
mp 41 9783 9816
intro 9817
+ 117 18
= 9819 1
+ 554 5
= 9821 1
+ 5555 1
+ 17 118
= 571 9824
spec 8715 17 8716
spec 9825 1 9826
= 9821 13
refl 19
law 9829
subst 9828 18 5555 5569 9830
subst 9822 9823 31 9827 9831
= 1 9821
+ 554 1
+ 117 25
= 9834 9835
spec 6118 5 6119
spec 9836 1 9837
subst 9833 19 20 9838 9830
subst 9820 19 31 9832 9839
gen 9840
gen 9841
gen 9842
mp 35 9818 9843
intro 9844
+ 17 13
+ 140 17
= 1 9847
spec 6118 1 6119
spec 8714 5 9849
refl 26
law 9851
subst 9848 26 9846 9850 9852
= 9819 118
refl 20
law 9855
subst 9854 8 13 7494 9856
subst 9820 9846 26 9853 9857
subst 9822 20 26 9858 9838
gen 9859
gen 9860
gen 9861
mp 30 9845 9862
intro 9863
+ 18 198
+ 17 8512
= 9865 9866
imp 21 9867
all 9868
+ 8 0
+ 5 2944
= 9870 9871
ind 21
+ 18 0
= 9874 1
= 18 25
= 1 3582
refl 2944
law 9878
subst 9877 2944 1 8307 9879
subst 9876 1 2944 9880 5929
add0 8
law 9882
subst 9875 8 9871 9881 9883
mp 9872 9873 9884
+ 554 6
= 9886 1
s 19
s 9821
= 9889 1
s 20
s 9819
= 9892 1
+ 17 9
+ 117 9509
= 9895 118
= 1 8526
subst 9897 8512 9 9556 8567
refl 9894
law 9899
subst 9896 9 8512 9898 9900
= 1 9895
addS 17 8
law 9903
subst 9902 9894 9891 9904 9900
subst 9893 9894 9866 9901 9905
= 9889 198
refl 9888
law 9908
subst 9907 19 20 974 9909
subst 9890 9891 9866 9906 9910
addS 18 1
law 9912
subst 9887 9888 9866 9911 9913
intro 9914
gen 9915
mp 9869 9885 9916
gen 9917
gen 9918
mp 24 9864 9919
intro 9920
+ 198 5
= 8512 9922
imp 14 9923
all 9924
= 2944 2
ind 14
= 1 7529
refl 2
law 9929
subst 9928 2 1 6627 9930
subst 9318 1 2 9931 8307
mp 9926 9927 9932
= 9509 1
s 13
+ 6 17
= 1 9936
spec 11 1 974
spec 10 5 9938
refl 9922
law 9940
subst 9937 9922 9935 9939 9941
= 9509 198
refl 9
law 9944
subst 9943 8 13 974 9945
subst 9934 9935 9922 9942 9946
subst 8527 9 9922 9947 9556
intro 9948
gen 9949
mp 9925 9933 9950
gen 9951
mp 16 9921 9952
intro 9953
+ 6 198
s 8512
= 9955 9956
imp 10 9957
all 9958
+ 198 0
= 9960 8304
ind 10
+ 6 0
= 9963 1
subst 8467 1 2944 9880 8489
add0 198
law 9966
subst 9964 198 8304 9965 9967
mp 9961 9962 9968
+ 173 6
= 9970 1
s 7
s 8528
= 9973 1
s 9
s 9509
= 9976 198
refl 9975
law 9978
subst 9977 9 8512 9898 9979
= 9973 198
refl 9972
law 9982
subst 9981 7 9 974 9983
subst 9974 9975 9956 9980 9984
addS 6 1
law 9986
subst 9971 9972 9956 9985 9987
intro 9988
gen 9989
mp 9959 9969 9990
gen 9991
mp 12 9954 9992
intro 9993
+ 0 198
= 9995 198
imp 3 9996
all 9997
= 2941 0
ind 3
mp 9999 10000 2943
+ 0 6
= 10002 1
s 2
s 7529
= 10005 198
refl 10004
law 10007
subst 10006 2 1 974 10008
addS 0 1
law 10010
subst 10003 10004 198 10009 10011
intro 10012
gen 10013
mp 9998 10001 10014
mp 4 9994 10015"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 2 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n1) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = 0)))))) → (((∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n1) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = 0))))) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ 0)) * n1))) ∧ (∃ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n2))))) → (n3 = 0)))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = ((Nat.succ (Nat.succ 0)) * n1))) ∧ (∃ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n2))))) → (n3 = 0))))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))) :=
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
