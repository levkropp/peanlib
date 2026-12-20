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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
s 9
= 10 8
= 1 0
imp 11 12
+ 9 1
= 14 10
imp 15 4
all 16
imp 17 4
s 0
+ 19 1
= 20 10
imp 21 4
all 22
imp 23 4
* 10 1
+ 25 0
v n2
= 26 27
imp 28 4
all 29
imp 30 4
imp 31 4
imp 24 32
imp 33 4
imp 18 34
imp 35 4
imp 13 36
imp 37 4
= 1 8
imp 38 39
all 40
imp 7 41
imp 41 7
imp 43 4
imp 42 44
imp 45 4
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
= 25 69
imp 220 83
all 221
imp 222 83
imp 219 223
all 224
all 225
= 70 5
imp 227 83
all 228
imp 229 83
imp 191 107
imp 230 231
all 232
all 233
= 8 0
imp 235 83
all 236
imp 237 83
imp 238 190
all 239
* 111 1
= 241 17
imp 242 83
all 243
imp 244 83
= 241 18
imp 246 83
all 247
imp 248 83
= 241 5
imp 250 83
all 251
imp 252 83
imp 249 253
imp 245 254
all 255
all 256
all 257
imp 249 245
imp 253 259
all 260
all 261
all 262
+ 17 147
+ 0 241
= 264 265
imp 266 83
all 267
imp 268 83
imp 269 83
all 270
imp 271 83
imp 272 230
all 273
all 274
+ 17 126
v n5
* 277 5
+ 276 278
+ 17 111
* 277 1
+ 280 281
= 279 282
imp 283 83
all 284
imp 285 83
imp 286 83
all 287
imp 288 83
+ 126 278
+ 111 281
= 290 291
imp 292 83
all 293
imp 294 83
imp 295 83
all 296
imp 297 83
imp 289 298
all 299
all 300
all 301
all 302
* 126 5
+ 111 304
* 126 1
+ 17 306
= 305 307
imp 308 83
all 309
imp 310 83
imp 311 83
all 312
imp 313 83
+ 17 304
+ 111 306
= 315 316
imp 317 83
all 318
imp 319 83
imp 320 83
all 321
imp 322 83
imp 314 323
all 324
all 325
all 326
imp 298 289
all 328
all 329
all 330
all 331
imp 230 272
all 333
all 334
+ 111 17
+ 336 306
= 305 337
imp 338 83
all 339
imp 340 83
imp 341 83
all 342
imp 343 83
imp 344 253
imp 253 344
imp 346 83
imp 345 347
imp 348 83
all 349
all 350
all 351
+ 280 1
= 353 5
imp 354 83
all 355
imp 356 83
imp 185 357
imp 314 358
all 359
all 360
all 361
= 7 17
imp 363 83
all 364
imp 365 83
imp 199 366
all 367
all 368
+ 5 111
= 168 370
imp 371 83
all 372
imp 373 83
imp 374 107
imp 314 375
all 376
all 377
all 378
= 168 111
imp 380 83
all 381
imp 382 83
= 7 111
imp 384 83
all 385
imp 386 83
imp 387 103
imp 383 388
imp 314 389
all 390
all 391
all 392
+ 111 278
+ 17 281
= 394 395
imp 396 83
all 397
imp 398 83
imp 399 83
all 400
imp 401 83
= 290 395
imp 403 83
all 404
imp 405 83
imp 406 83
all 407
imp 408 83
imp 402 409
imp 298 410
all 411
all 412
all 413
all 414
imp 219 196
all 416
= 215 6
imp 418 83
all 419
imp 420 83
all 421
s 111
= 7 423
imp 424 83
all 425
imp 426 83
* 423 1
+ 428 5
= 429 17
imp 430 83
all 431
imp 432 83
imp 433 83
imp 427 434
imp 435 83
imp 436 83
all 437
imp 438 83
all 439
all 440
+ 69 1
= 442 111
imp 443 83
imp 387 444
imp 445 83
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
imp 219 452
all 453
all 454
= 17 0
= 5 0
imp 456 457
= 215 111
imp 459 83
all 460
imp 461 83
= 7 126
imp 463 83
all 464
imp 465 83
* 111 17
+ 467 1
= 468 126
imp 469 83
imp 466 470
imp 471 83
imp 472 83
all 473
imp 474 83
imp 462 475
imp 476 83
imp 458 477
imp 478 83
imp 446 479
all 480
all 481
all 482
all 483
imp 457 190
= 215 17
imp 486 83
all 487
imp 488 83
imp 489 449
imp 490 83
imp 485 491
imp 492 83
imp 493 83
all 494
imp 495 83
all 496
all 497
s 126
+ 499 1
s 277
= 500 501
imp 502 83
all 503
imp 504 83
* 499 5
+ 506 111
= 507 277
* 499 1
+ 509 17
= 510 277
imp 511 203
imp 508 512
imp 505 513
all 514
all 515
all 516
all 517
all 518
all 519
+ 423 1
= 521 277
imp 522 83
all 523
imp 524 83
* 126 111
+ 526 17
= 527 277
imp 528 83
imp 525 529
imp 530 83
= 7 277
imp 532 83
all 533
imp 534 83
+ 304 1
= 536 277
imp 537 83
imp 535 538
imp 539 83
= 111 5
= 17 1
imp 542 83
imp 541 543
imp 544 83
imp 540 545
imp 531 546
all 547
all 548
all 549
all 550
all 551
all 552
= 1 111
imp 456 554
+ 241 5
= 556 126
imp 557 83
all 558
imp 559 83
imp 560 83
imp 387 561
imp 562 83
imp 462 563
imp 564 83
imp 555 565
imp 566 83
imp 567 446
imp 479 568
imp 462 569
all 570
all 571
all 572
all 573
imp 567 443
imp 479 575
all 576
all 577
all 578
all 579
= 1 17
imp 457 581
+ 70 5
= 583 111
imp 584 83
all 585
imp 586 83
imp 587 83
imp 366 588
imp 589 83
imp 489 590
imp 591 83
imp 582 592
imp 593 83
+ 126 241
= 264 595
imp 596 83
all 597
imp 598 83
imp 599 83
all 600
imp 601 83
imp 594 602
all 603
all 604
all 605
+ 126 69
+ 111 70
= 607 608
imp 609 83
all 610
imp 611 83
imp 612 83
all 613
imp 614 83
imp 457 554
= 583 126
imp 617 83
all 618
imp 619 83
imp 620 83
imp 366 621
imp 622 83
imp 489 623
imp 624 83
imp 616 625
imp 626 83
imp 627 581
all 628
imp 185 629
imp 615 630
all 631
all 632
all 633
+ 1 1
= 5 635
imp 636 83
all 637
imp 638 83
s 51
* 640 1
= 641 5
imp 642 83
all 643
imp 644 83
imp 639 645
imp 645 639
imp 647 83
imp 646 648
imp 649 83
all 650
imp 446 567
all 652
all 653
all 654
all 655
imp 594 83
all 657
imp 658 83
all 659
all 660
= 640 0
= 1 5
imp 662 663
= 215 640
imp 665 83
all 666
imp 667 83
= 7 640
imp 669 83
all 670
imp 671 83
+ 641 5
= 673 17
imp 674 83
all 675
imp 676 83
imp 677 83
imp 672 678
imp 679 83
imp 668 680
imp 681 83
imp 664 682
imp 683 83
imp 684 190
all 685
imp 686 639
imp 639 686
hyp
* 640 5
+ 17 690
+ 0 641
= 691 692
imp 693 83
all 694
imp 695 83
imp 696 83
all 697
imp 698 83
+ 111 69
+ 0 70
= 700 701
imp 702 83
all 703
imp 704 83
imp 705 83
all 706
imp 707 83
imp 594 190
all 709
imp 219 710
imp 708 711
spec 633 1 689
spec 632 0 713
spec 712 640 714
imp 645 699
spec 334 640 689
spec 716 1 717
spec 650 1 689
mp 646 689 689
intro 720
intro 721
mp 649 719 722
intro 723
dne 724
mp 639 725 689
mp 645 718 726
mp 699 715 727
+ 51 51
= 729 640
spec 666 51 689
= 1 640
= 1 729
= 729 1
+ 51 0
s 735
= 736 192
add0 51
law 738
refl 736
law 740
subst 737 735 51 739 741
addS 51 0
law 743
subst 734 736 640 742 744
refl 729
law 746
subst 733 729 640 745 747
refl 640
law 749
subst 732 640 729 748 750
mp 730 731 751
intro 752
mp 668 728 753
intro 754
mp 688 689 755
mp 647 689 689
intro 757
intro 758
mp 649 719 759
intro 760
dne 761
imp 699 645
spec 274 640 689
spec 763 1 764
imp 684 83
all 766
spec 660 1 689
spec 659 640 768
+ 111 690
= 770 692
imp 771 83
all 772
imp 773 83
imp 774 83
all 775
imp 776 83
+ 126 690
+ 17 641
= 778 779
imp 780 83
all 781
imp 782 83
imp 783 83
all 784
imp 785 83
imp 662 581
= 673 111
imp 788 83
all 789
imp 790 83
imp 791 83
imp 672 792
imp 793 83
imp 668 794
imp 795 83
imp 787 796
imp 797 83
imp 798 190
spec 799 1 689
mp 684 800 689
+ 111 641
= 691 802
imp 803 83
all 804
imp 805 83
imp 806 83
all 807
imp 808 83
= 770 779
imp 810 83
all 811
imp 812 83
imp 813 83
all 814
imp 815 83
imp 816 809
all 817
spec 326 640 689
spec 818 1 819
spec 817 5 820
+ 126 641
= 691 822
imp 823 83
all 824
imp 825 83
imp 826 83
all 827
imp 828 83
imp 798 829
+ 277 241
= 264 831
imp 832 83
all 833
imp 834 83
imp 835 83
all 836
imp 837 83
imp 627 838
all 839
spec 605 5 689
spec 840 640 841
spec 830 1 842
mp 684 843 689
mp 809 821 844
subst 786 1 0 801 845
mp 777 689 846
intro 847
gen 848
mp 767 769 849
intro 850
dne 851
mp 699 765 852
mp 645 762 853
intro 854
mp 687 756 855
intro 856
gen 857
intro 858
= 442 126
imp 860 83
imp 387 861
imp 862 83
imp 863 83
all 864
imp 865 83
imp 866 83
all 867
imp 868 83
imp 219 869
spec 454 5 689
spec 870 1 871
= 0 1
imp 873 83
imp 874 219
imp 96 875
spec 209 0 689
spec 876 1 877
spec 96 1 689
mp 96 878 879
refl 0
law 881
subst 190 0 1 689 882
mp 190 689 883
intro 884
mp 874 880 885
mp 219 872 886
imp 567 83
all 888
imp 889 83
= 111 0
= 1 126
imp 891 892
= 215 126
imp 894 83
all 895
imp 896 83
+ 306 5
= 898 277
imp 899 83
all 900
imp 901 83
imp 902 83
imp 466 903
imp 904 83
imp 897 905
imp 906 83
imp 893 907
imp 908 83
imp 909 83
all 910
imp 911 83
spec 910 1 689
imp 472 909
= 126 0
= 1 277
imp 915 916
= 215 277
imp 918 83
all 919
imp 920 83
+ 281 5
v n6
= 922 923
imp 924 83
all 925
imp 926 83
imp 927 83
imp 535 928
imp 929 83
imp 921 930
imp 931 83
imp 917 932
imp 933 83
imp 540 934
all 935
= 442 923
imp 937 83
imp 387 938
imp 939 83
= 1 923
imp 456 941
v n7
= 556 943
imp 944 83
all 945
imp 946 83
imp 947 83
imp 387 948
imp 949 83
imp 462 950
imp 951 83
imp 942 952
imp 953 83
imp 940 954
all 955
all 956
spec 655 111 689
spec 957 17 958
spec 936 5 959
spec 914 1 960
mp 446 961 689
mp 567 913 962
intro 963
mp 912 689 964
intro 965
gen 966
mp 448 689 967
intro 968
dne 969
mp 890 689 970
intro 971
gen 972
mp 451 887 973
intro 974
dne 975
mp 659 689 976
intro 977
= 5 5
imp 190 979
+ 59 17
= 981 17
imp 982 83
all 983
imp 984 83
imp 985 83
imp 185 986
imp 987 83
imp 219 988
imp 989 83
imp 980 990
imp 991 83
spec 657 5 689
refl 5
law 994
intro 995
mp 980 689 996
imp 219 874
spec 188 0 689
spec 998 1 999
mp 219 1000 689
refl 1
law 1002
subst 663 1 0 689 1003
mp 873 1001 1004
intro 1005
dne 1006
intro 1007
mp 989 997 1008
intro 1009
mp 992 993 1010
intro 1011
mp 659 689 1012
intro 1013
mp 191 978 1014
intro 1015
dne 1016
gen 1017
gen 1018
mp 661 859 1019
intro 1020
= 0 17
spec 998 17 999
= 215 167
imp 1024 83
all 1025
imp 1026 83
imp 185 219
imp 1027 1028
imp 107 219
imp 489 1030
all 1031
spec 124 51 689
spec 1032 192 1033
spec 1029 17 1034
imp 96 421
spec 174 0 689
spec 1036 1 1037
mp 96 1038 879
mp 421 1035 1039
mp 387 689 689
intro 1041
intro 1042
mp 445 689 1043
intro 1044
dne 1045
mp 387 1040 1046
mp 462 1023 1047
refl 17
law 1049
subst 554 17 0 689 1050
mp 1022 1048 1051
intro 1052
dne 1053
intro 1054
mp 555 689 1055
mp 387 689 1046
spec 558 5 689
mp 443 689 689
intro 1059
intro 1060
mp 445 689 1061
intro 1062
dne 1063
mp 443 1058 1064
intro 1065
mp 560 1057 1066
intro 1067
intro 1068
mp 564 1056 1069
intro 1070
intro 1071
gen 1072
gen 1073
gen 1074
gen 1075
mp 656 1021 1076
intro 1077
= 641 17
imp 1079 83
all 1080
imp 1081 83
spec 1080 1 689
= 690 1
subst 581 5 635 689 995
* 729 1
* 729 5
= 1087 1
+ 55 55
* 51 5
+ 1090 1090
= 1091 1
+ 1 55
+ 5 1090
= 1094 8
spec 56 1 689
refl 1093
law 1097
subst 1095 55 1 1096 1098
+ 1 1090
= 1091 1100
refl 1089
law 1102
subst 1101 55 1 1096 1103
subst 1092 1093 635 1099 1104
= 1086 1089
+ 51 5
* 1107 1
+ 55 59
= 1108 1109
all 1110
spec 80 51 689
spec 1111 51 1112
spec 1106 1 1113
subst 1088 1089 635 1105 1114
= 690 64
refl 641
law 1117
subst 1116 640 729 748 1118
subst 1084 1086 635 1115 1119
subst 1084 635 5 1085 1120
mp 642 1083 1121
intro 1122
mp 1082 689 1123
intro 1124
gen 1125
mp 638 689 1126
intro 1127
dne 1128
intro 1129
mp 646 689 1130
= 17 635
imp 1132 83
all 1133
imp 1134 83
spec 1133 1 689
= 1 690
subst 1137 641 5 689 1118
subst 542 641 635 1120 1138
mp 636 1136 1139
intro 1140
mp 1135 689 1141
intro 1142
gen 1143
mp 644 689 1144
intro 1145
dne 1146
intro 1147
mp 647 1131 1148
intro 1149
gen 1150
mp 651 1078 1151
intro 1152
= 521 17
imp 1154 83
all 1155
imp 1156 83
= 168 126
imp 1158 83
all 1159
imp 1160 83
imp 466 103
imp 1161 1162
imp 402 1163
all 1164
spec 392 5 689
spec 1165 1 1166
spec 390 17 1167
+ 277 147
= 1169 595
imp 1170 83
all 1171
imp 1172 83
imp 1173 83
all 1174
imp 1175 83
+ 923 306
= 305 1177
imp 1178 83
all 1179
imp 1180 83
imp 1181 83
all 1182
imp 1183 83
+ 923 304
= 1185 307
imp 1186 83
all 1187
imp 1188 83
imp 1189 83
all 1190
imp 1191 83
imp 1192 314
imp 1184 1193
* 923 5
+ 126 1195
* 923 1
+ 111 1197
= 1196 1198
imp 1199 83
all 1200
imp 1201 83
imp 1202 83
all 1203
imp 1204 83
+ 111 1195
+ 17 1197
= 1206 1207
imp 1208 83
all 1209
imp 1210 83
imp 1211 83
all 1212
imp 1213 83
= 1196 1207
imp 1215 83
all 1216
imp 1217 83
imp 1218 83
all 1219
imp 1220 83
imp 1214 1221
imp 1205 1222
all 1223
all 1224
spec 414 5 689
spec 1225 1 1226
spec 412 111 1227
spec 1194 17 1228
imp 456 892
= 556 277
imp 1231 83
all 1232
imp 1233 83
imp 1234 83
imp 387 1235
imp 1236 83
imp 462 1237
imp 1238 83
imp 1230 1239
imp 1240 83
= 315 1177
imp 1242 83
all 1243
imp 1244 83
imp 1245 83
all 1246
imp 1247 83
imp 1241 1248
imp 457 916
= 583 923
imp 1251 83
all 1252
imp 1253 83
imp 1254 83
imp 366 1255
imp 1256 83
imp 489 1257
imp 1258 83
imp 1250 1259
imp 1260 83
+ 943 241
= 264 1262
imp 1263 83
all 1264
imp 1265 83
imp 1266 83
all 1267
imp 1268 83
imp 1261 1269
all 1270
spec 605 111 689
spec 1271 5 1272
spec 1249 1 1273
mp 627 1274 689
mp 838 1229 1275
mp 1176 1276 689
mp 602 1168 1277
mp 624 689 689
intro 1279
intro 1280
mp 626 689 1281
intro 1282
dne 1283
= 215 423
imp 1285 83
all 1286
imp 1287 83
= 215 499
imp 1289 83
all 1290
imp 1291 83
= 500 5
imp 1293 83
all 1294
imp 1295 83
imp 1296 219
imp 1292 1297
spec 1032 167 1033
spec 1298 5 1299
= 2 111
imp 1301 83
all 1302
imp 1303 83
spec 1036 17 1037
spec 96 17 689
mp 1304 1305 1306
mp 1288 1300 1307
mp 1157 1308 689
mp 489 1284 1309
mp 366 689 689
intro 1311
intro 1312
mp 622 1310 1313
intro 1314
dne 1315
mp 366 1278 1316
mp 1157 1317 689
intro 1318
gen 1319
intro 1320
intro 1321
gen 1322
gen 1323
gen 1324
mp 634 1153 1325
intro 1326
imp 456 190
+ 147 1
= 1329 126
imp 1330 83
imp 466 1331
imp 1332 83
imp 1333 83
all 1334
imp 1335 83
imp 462 1336
imp 1337 83
imp 1328 1338
imp 1339 83
imp 1340 83
all 1341
= 442 277
imp 1343 83
imp 387 1344
imp 1345 83
imp 1346 83
all 1347
imp 1348 83
imp 489 1349
imp 1350 83
imp 485 1351
imp 1352 83
imp 1353 83
all 1354
imp 1355 83
spec 497 17 689
spec 1356 5 1357
+ 277 306
= 305 1359
imp 1360 83
all 1361
imp 1362 83
imp 1363 83
all 1364
imp 1365 83
spec 1364 1 689
+ 5 70
* 17 0
+ 111 1369
= 1368 1370
spec 597 0 689
= 264 1
+ 147 17
= 1374 1
* 111 0
+ 126 1376
= 1 1377
= 1377 1
+ 111 0
add0 111
law 1381
= 1377 127
mul0 17
law 1384
refl 1370
law 1386
subst 1383 1369 0 1385 1387
subst 1379 1380 111 1382 1388
subst 1378 1370 111 1389 1387
= 5 111
imp 456 1391
+ 241 17
= 1393 126
imp 1394 83
all 1395
imp 1396 83
imp 1397 83
imp 383 1398
imp 1399 83
imp 462 1400
imp 1401 83
imp 1392 1402
imp 1403 83
imp 891 457
= 146 277
imp 1406 83
imp 535 1407
imp 1408 83
imp 1409 83
all 1410
imp 1411 83
imp 897 1412
imp 1413 83
imp 1405 1414
imp 1415 83
imp 909 1330
imp 1416 1417
imp 915 457
= 7 923
imp 1420 83
all 1421
imp 1422 83
* 277 17
+ 1424 1
= 1425 923
imp 1426 83
imp 1423 1427
imp 1428 83
imp 1429 83
all 1430
imp 1431 83
imp 921 1432
imp 1433 83
imp 1419 1434
imp 1435 83
imp 934 537
imp 1436 1437
all 1438
= 468 943
imp 1440 83
imp 466 1441
imp 1442 83
imp 1443 83
all 1444
imp 1445 83
imp 462 1446
imp 1447 83
imp 458 1448
imp 1449 83
imp 954 937
imp 1450 1451
all 1452
all 1453
spec 579 111 689
spec 1454 17 1455
spec 1439 1 1456
spec 1418 5 1457
mp 1340 1458 689
mp 1404 1459 689
subst 1375 111 1370 1390 1460
* 1 17
+ 1462 5
= 1 1374
= 1374 42
* 1 111
= 241 1466
spec 66 17 689
spec 1467 1 1468
refl 583
law 1470
subst 1465 70 1462 1469 1471
subst 1464 583 1463 1472 1471
+ 5 1462
= 25 42
spec 15 5 689
spec 1475 1462 1476
= 264 25
refl 1368
law 1479
subst 1478 70 1462 1469 1480
subst 1373 1474 1463 1477 1481
subst 1373 1463 583 1473 1482
subst 1373 583 1370 1461 1483
mp 1371 1372 1484
intro 1485
mp 599 1367 1486
intro 1487
mp 1366 689 1488
intro 1489
gen 1490
mp 1342 1358 1491
intro 1492
dne 1493
intro 1494
gen 1495
gen 1496
gen 1497
mp 606 1327 1498
intro 1499
imp 456 83
imp 891 456
+ 526 1
= 1503 277
imp 1504 83
imp 535 1505
imp 1506 83
imp 1507 83
all 1508
imp 1509 83
imp 897 1510
imp 1511 83
imp 1502 1512
imp 1513 83
imp 909 472
imp 1514 1515
imp 897 1516
imp 934 540
imp 1436 1518
imp 921 1519
all 1520
imp 954 940
imp 1450 1522
imp 462 1523
all 1524
all 1525
spec 573 111 689
spec 1526 17 1527
spec 1521 5 1528
spec 1517 1 1529
imp 1022 83
spec 876 17 877
mp 1304 1532 1306
subst 190 0 17 689 882
mp 456 689 1534
intro 1535
mp 1531 1533 1536
mp 462 1530 1537
mp 479 1538 689
mp 567 1539 689
mp 445 1540 1061
intro 1541
dne 1542
mp 443 689 1543
intro 1544
+ 467 5
= 1546 1
mp 555 689 689
intro 1548
intro 1549
mp 566 689 1550
intro 1551
dne 1552
mp 456 1553 689
spec 3 1 689
= 1546 13
= 467 1
* 0 5
spec 49 5 689
= 467 1462
refl 69
law 1561
subst 1560 17 0 689 1562
subst 1557 1558 0 1559 1563
refl 442
law 1565
subst 1556 69 0 1564 1566
subst 1547 2 1 1555 1567
subst 1547 1 111 1554 1568
mp 443 689 1569
intro 1570
mp 1501 1545 1571
intro 1572
dne 1573
intro 1574
intro 1575
gen 1576
gen 1577
gen 1578
gen 1579
mp 580 1500 1580
intro 1581
mp 476 689 689
intro 1583
intro 1584
mp 478 689 1585
intro 1586
dne 1587
mp 462 1588 689
= 1546 126
imp 1590 83
imp 1161 1591
imp 1592 83
+ 306 17
= 1594 277
imp 1595 83
all 1596
imp 1597 83
imp 1598 83
imp 1161 1599
imp 1600 83
imp 525 1596
imp 1602 83
* 277 126
+ 1604 1
= 1605 923
imp 1606 83
imp 1423 1607
imp 1608 83
= 111 1
= 5 17
imp 1611 83
imp 1610 1612
= 168 277
imp 1614 83
all 1615
imp 1616 83
+ 526 5
= 1618 277
imp 1619 83
imp 1617 1620
imp 1621 83
= 521 923
imp 1623 83
all 1624
imp 1625 83
+ 1604 17
= 1627 923
imp 1628 83
imp 1626 1629
imp 1630 83
+ 278 1
= 1632 923
imp 1633 83
imp 1423 1634
imp 1635 83
= 126 5
imp 1637 543
imp 1638 83
imp 1636 1639
imp 1631 1640
= 500 943
imp 1642 83
all 1643
imp 1644 83
* 923 277
+ 1646 111
= 1647 943
imp 1648 83
imp 1645 1649
imp 1650 83
= 7 943
imp 1652 83
all 1653
imp 1654 83
+ 1195 1
= 1656 943
imp 1657 83
imp 1655 1658
imp 1659 83
= 277 5
imp 1610 83
imp 1661 1662
imp 1663 83
imp 1660 1664
imp 1651 1665
all 1666
v n8
= 521 1668
imp 1669 83
all 1670
imp 1671 83
* 943 923
+ 1673 17
= 1674 1668
imp 1675 83
imp 1672 1676
imp 1677 83
= 7 1668
imp 1679 83
all 1680
imp 1681 83
* 943 5
+ 1683 1
= 1684 1668
imp 1685 83
imp 1682 1686
imp 1687 83
= 923 5
imp 1689 543
imp 1690 83
imp 1688 1691
imp 1678 1692
all 1693
all 1694
v n9
= 521 1696
imp 1697 83
all 1698
imp 1699 83
* 1668 111
+ 1701 17
= 1702 1696
imp 1703 83
imp 1700 1704
imp 1705 83
= 7 1696
imp 1707 83
all 1708
imp 1709 83
* 1668 5
+ 1711 1
= 1712 1696
imp 1713 83
imp 1710 1714
imp 1715 83
imp 1716 545
imp 1706 1717
all 1718
all 1719
all 1720
v n10
= 527 1722
imp 1723 83
imp 525 1724
imp 1725 83
= 536 1722
imp 1727 83
imp 535 1728
imp 1729 83
imp 1730 545
imp 1726 1731
all 1732
all 1733
all 1734
all 1735
spec 552 277 689
spec 1736 126 1737
spec 1721 111 1738
spec 1695 5 1739
spec 1667 1 1740
spec 1641 17 1741
mp 1622 1742 689
mp 1603 1743 689
mp 1611 689 689
intro 1745
intro 1746
mp 1613 1744 1747
intro 1748
dne 1749
subst 1609 5 17 1750 689
intro 1751
mp 525 689 689
mp 1595 1753 689
intro 1754
mp 1603 1752 1755
mp 531 689 1756
intro 1757
gen 1758
mp 1597 689 1759
intro 1760
dne 1761
intro 1762
mp 1598 689 689
intro 1764
intro 1765
mp 1600 689 1766
intro 1767
dne 1768
mp 1598 1763 1769
intro 1770
mp 1161 689 689
intro 1772
intro 1773
mp 1600 689 1774
intro 1775
dne 1776
mp 1161 1771 1777
intro 1778
= 5 126
imp 891 1780
imp 897 1601
imp 1782 83
imp 1781 1783
mp 1782 689 689
intro 1785
intro 1786
mp 1784 689 1787
intro 1788
dne 1789
mp 897 1790 689
mp 1601 1779 1791
intro 1792
mp 469 689 689
intro 1794
intro 1795
mp 471 689 1796
intro 1797
dne 1798
mp 469 1793 1799
intro 1800
mp 466 689 689
intro 1802
intro 1803
mp 471 689 1804
intro 1805
dne 1806
mp 466 1801 1807
intro 1808
mp 472 1809 689
mp 1593 689 1810
intro 1811
gen 1812
mp 474 1589 1813
intro 1814
dne 1815
intro 1816
intro 1817
intro 1818
gen 1819
gen 1820
gen 1821
gen 1822
mp 574 1582 1823
intro 1824
= 277 192
imp 1826 83
all 1827
spec 416 126 689
spec 1298 126 1299
mp 1288 1830 1307
intro 1753
intro 1832
mp 530 689 1833
intro 1834
dne 1835
mp 525 1831 1836
mp 921 1829 1837
= 126 17
imp 541 83
imp 1839 1840
imp 1841 83
= 500 6
imp 1843 83
all 1844
imp 1845 83
* 192 126
+ 1847 111
= 1848 923
imp 1849 83
imp 1846 1850
imp 1851 83
* 192 17
+ 1853 5
= 1854 923
imp 1855 83
imp 172 1856
imp 1857 83
= 112 277
imp 1859 83
all 1860
imp 1861 83
+ 277 1
= 1863 111
imp 1864 83
all 1865
imp 1866 83
+ 923 1
= 1868 5
imp 1869 83
all 1870
imp 1871 83
= 8 923
imp 1873 83
all 1874
imp 1875 83
= 277 1
imp 1876 1877
imp 1872 1878
spec 213 126 689
spec 1879 17 1880
= 521 167
imp 1882 83
all 1883
imp 1884 83
* 6 111
+ 1886 17
= 1887 943
+ 58 126
= 1889 943
= 8 126
imp 1891 83
all 1892
imp 1893 83
imp 1890 1894
imp 1888 1895
imp 1885 1896
= 500 423
imp 1898 83
all 1899
imp 1900 83
* 167 5
+ 1902 111
= 1903 1668
* 167 1
+ 1905 277
= 1906 1668
imp 1907 203
imp 1904 1908
imp 1901 1909
all 1910
+ 501 1
= 1912 499
imp 1913 83
all 1914
imp 1915 83
* 423 5
+ 1917 126
= 1918 1696
+ 428 17
= 1920 1696
imp 1921 203
imp 1919 1922
imp 1916 1923
all 1924
all 1925
= 507 1722
= 510 1722
imp 1928 203
imp 1927 1929
imp 505 1930
all 1931
all 1932
all 1933
v n11
= 507 1935
= 510 1935
imp 1937 203
imp 1936 1938
imp 505 1939
all 1940
all 1941
all 1942
all 1943
spec 519 923 689
spec 1944 1 1945
spec 1934 5 1946
spec 1926 111 1947
spec 1911 17 1948
spec 1897 126 1949
mp 172 1950 689
mp 1855 1951 689
mp 1849 1952 689
mp 1867 1881 1953
= 1912 167
imp 1955 83
all 1956
imp 1957 83
* 6 277
+ 1959 126
= 1960 943
+ 58 17
= 1962 943
imp 1963 1876
imp 1961 1964
imp 1958 1965
s 923
+ 1967 1
= 1968 423
imp 1969 83
all 1970
imp 1971 83
+ 1902 277
= 1973 1668
+ 1905 111
= 1975 1668
imp 1976 203
imp 1974 1977
imp 1972 1978
all 1979
s 943
+ 1981 1
= 1982 499
imp 1983 83
all 1984
imp 1985 83
+ 1917 923
= 1987 1696
imp 1988 1922
imp 1986 1989
all 1990
all 1991
spec 1934 111 1946
spec 1992 5 1993
spec 1980 126 1994
spec 1966 17 1995
mp 1846 1996 689
mp 1849 1997 689
mp 1855 1998 689
mp 1862 1954 1999
mp 1839 689 2000
+ 1847 5
= 1848 2002
+ 1 126
= 2004 42
imp 2005 1839
+ 1 277
= 2007 13
imp 2008 1661
all 2009
spec 46 111 689
spec 2010 5 2011
spec 2006 1847 2012
= 1960 1
= 943 1
= 1887 1962
refl 126
law 2017
subst 916 126 17 2000 2018
refl 1854
law 2020
subst 2016 17 126 2019 2021
= 1 1887
subst 2023 1854 923 689 2021
subst 2015 1854 2002 2022 2024
subst 2014 923 2002 2025 689
mp 2003 2013 2026
mp 541 2001 2027
intro 2028
intro 2029
mp 1855 689 689
intro 2031
intro 2032
mp 1857 689 2033
intro 2034
dne 2035
mp 1855 2030 2036
intro 2037
mp 172 689 689
intro 2039
intro 2040
mp 1857 689 2041
intro 2042
dne 2043
mp 172 2038 2044
intro 2045
= 521 5
imp 2047 83
all 2048
imp 2049 83
+ 1466 17
= 2051 943
imp 2052 83
imp 2050 2053
imp 2054 83
subst 2055 277 192 689 689
mp 1858 2046 2056
intro 2057
mp 1849 689 689
intro 2059
intro 2060
mp 1851 689 2061
intro 2062
dne 2063
mp 1849 2058 2064
intro 2065
mp 1846 689 689
intro 2067
intro 2068
mp 1851 689 2069
intro 2070
dne 2071
mp 1846 2066 2072
intro 2073
= 1912 5
imp 2075 83
all 2076
imp 2077 83
* 1 277
+ 2079 126
= 2080 943
imp 2081 83
imp 2078 2082
imp 2083 83
subst 2084 277 192 689 689
mp 1852 2074 2085
mp 1842 689 2086
intro 2087
gen 2088
mp 1828 1838 2089
intro 2090
dne 2091
intro 2092
intro 2093
gen 2094
gen 2095
gen 2096
gen 2097
gen 2098
gen 2099
mp 553 1825 2100
intro 2101
* 501 17
+ 2103 126
s 2104
+ 2105 1
= 2106 2104
imp 2107 83
all 2108
imp 2109 83
spec 180 507 689
* 501 5
+ 2112 111
+ 2113 1
= 2114 2104
imp 2115 83
all 2116
imp 2117 83
= 2106 2113
imp 2119 83
all 2120
imp 2121 83
* 1967 111
+ 2123 277
s 2124
+ 2125 1
* 1967 17
+ 2127 126
= 2126 2128
imp 2129 83
all 2130
imp 2131 83
+ 2128 1
= 2133 5
imp 2134 83
all 2135
imp 2136 83
= 2126 5
imp 2138 83
all 2139
imp 2140 83
imp 2137 2141
imp 2132 2142
* 1981 126
+ 2144 923
s 2145
+ 2146 1
= 2147 17
imp 2148 83
all 2149
imp 2150 83
= 2147 5
imp 2152 83
all 2153
imp 2154 83
imp 107 2155
imp 2151 2156
all 2157
s 507
spec 124 2159 689
spec 2158 510 2160
spec 2143 507 2161
+ 2103 501
+ 2163 1
= 2164 2113
imp 2165 83
all 2166
imp 2167 83
= 2106 2163
imp 2169 83
all 2170
imp 2171 83
+ 2123 1967
= 2126 2173
imp 2174 83
all 2175
imp 2176 83
+ 2173 1
= 2178 5
imp 2179 83
all 2180
imp 2181 83
imp 2182 2141
imp 2177 2183
+ 506 499
spec 2158 2185 2160
spec 2184 510 2186
+ 2103 499
+ 2188 1
= 2189 2163
imp 2190 83
all 2191
imp 2192 83
= 2106 2188
imp 2194 83
all 2195
imp 2196 83
+ 2123 501
= 2126 2198
imp 2199 83
all 2200
imp 2201 83
+ 2198 1
= 2203 5
imp 2204 83
all 2205
imp 2206 83
imp 2207 2141
imp 2202 2208
+ 506 423
spec 2158 2210 2160
spec 2209 2185 2211
= 2159 2210
= 2105 1
imp 2214 2141
spec 109 2159 689
spec 2215 2210 2216
= 1 2188
addS 506 111
law 2219
refl 2210
law 2221
subst 2218 2210 2159 2220 2222
mp 2213 2217 2223
mp 2197 2212 2224
+ 2103 1
= 2226 2103
imp 2227 83
all 2228
imp 2229 83
+ 2123 1
= 2231 2123
imp 2232 83
all 2233
imp 2234 83
+ 2123 5
= 2203 2236
imp 2237 83
all 2238
imp 2239 83
imp 2078 2240
imp 2235 2241
+ 2144 1
= 2243 2144
imp 2244 83
all 2245
imp 2246 83
+ 2144 17
+ 2248 1
+ 2144 5
= 2249 2250
imp 2251 83
all 2252
imp 2253 83
imp 107 2254
imp 2247 2255
all 2256
s 1668
* 2258 277
+ 2259 1
= 2260 111
imp 2261 83
all 2262
imp 2263 83
+ 2259 17
+ 2265 1
= 2266 134
imp 2267 83
all 2268
imp 2269 83
imp 107 2270
imp 2264 2271
all 2272
all 2273
spec 143 506 689
spec 2274 506 2275
spec 2257 423 2276
spec 2242 499 2277
spec 91 506 689
mp 2230 2278 2279
mp 505 2280 689
mp 2193 2225 2281
mp 2172 2187 2282
+ 2112 1
= 2284 2113
imp 2285 83
all 2286
imp 2287 83
= 2164 2112
imp 2289 83
all 2290
imp 2291 83
= 2178 2127
imp 2293 83
all 2294
imp 2295 83
+ 2127 1
= 2297 5
imp 2298 83
all 2299
imp 2300 83
imp 2301 2182
imp 2296 2302
+ 2144 1981
+ 2304 1
= 2305 17
imp 2306 83
all 2307
imp 2308 83
= 2305 5
imp 2310 83
all 2311
imp 2312 83
imp 107 2313
imp 2309 2314
all 2315
spec 124 2185 689
spec 2316 509 2317
spec 2303 510 2318
* 501 167
+ 2320 1
= 2321 2112
imp 2322 83
all 2323
imp 2324 83
= 2164 2320
imp 2326 83
all 2327
imp 2328 83
* 1967 423
= 2178 2330
imp 2331 83
all 2332
imp 2333 83
+ 2330 1
= 2335 5
imp 2336 83
all 2337
imp 2338 83
imp 2339 2182
imp 2334 2340
* 499 6
spec 2316 2342 2317
spec 2341 509 2343
= 2185 2342
= 2163 1
imp 2346 2182
spec 109 2185 689
spec 2347 2342 2348
= 1 2320
mulS 499 5
law 2351
refl 2342
law 2353
subst 2350 2342 2185 2352 2354
mp 2345 2349 2355
mp 2329 2344 2356
= 1912 501
imp 2358 83
all 2359
imp 2360 83
= 1968 1967
imp 2362 83
all 2363
imp 2364 83
* 1967 5
= 2335 2366
imp 2367 83
all 2368
imp 2369 83
imp 2050 2370
imp 2365 2371
= 1982 1981
imp 2373 83
all 2374
imp 2375 83
* 1981 17
+ 2377 1
* 1981 5
= 2378 2379
imp 2380 83
all 2381
imp 2382 83
imp 107 2383
imp 2376 2384
all 2385
+ 2258 1
= 2387 111
imp 2388 83
all 2389
imp 2390 83
* 2258 17
+ 2392 1
= 2393 147
imp 2394 83
all 2395
imp 2396 83
imp 107 2397
imp 2391 2398
all 2399
all 2400
spec 156 499 689
spec 2401 499 2402
spec 2386 6 2403
spec 2372 1 2404
spec 91 499 689
mp 2361 2405 2406
mp 185 2407 689
mp 2325 2357 2408
mp 2292 2319 2409
= 510 510
spec 2286 17 689
refl 510
law 2413
mp 2411 2412 2414
intro 2415
mp 2288 2410 2416
mp 2168 2283 2417
mp 2122 2162 2418
= 510 507
= 2113 1
imp 2421 2137
spec 109 510 689
spec 2422 507 2423
= 1 2104
refl 507
law 2426
subst 2425 507 277 689 2427
subst 2421 277 507 2428 689
mp 2420 2424 2429
mp 2118 2419 2430
mp 2110 2111 2431
intro 2432
imp 203 83
spec 368 1 689
spec 367 5 2435
mp 2434 2436 689
mp 185 2433 2437
intro 2438
dne 2439
intro 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
gen 2446
gen 2447
gen 2448
mp 520 2102 2449
intro 2450
imp 1342 83
imp 891 190
imp 540 83
all 2454
imp 2455 83
imp 897 2456
imp 2457 83
imp 2453 2458
imp 2459 83
imp 2460 83
all 2461
imp 2462 83
spec 2461 5 689
imp 472 1514
imp 540 1436
all 2466
imp 940 1450
all 2468
all 2469
spec 483 111 689
spec 2470 17 2471
spec 2467 5 2472
spec 2465 1 2473
mp 446 2474 689
mp 479 2464 2475
intro 2476
mp 2463 689 2477
intro 2478
gen 2479
mp 448 689 2480
intro 2481
dne 2482
mp 2452 689 2483
intro 2484
gen 2485
mp 451 887 2486
intro 2487
dne 2488
mp 496 689 2489
intro 2490
= 0 0
imp 190 2492
* 5 0
+ 2494 1
= 2495 17
imp 2496 83
imp 366 2497
imp 2498 83
imp 2499 83
all 2500
imp 2501 83
imp 219 2502
imp 2503 83
imp 2493 2504
imp 2505 83
spec 494 0 689
intro 882
mp 2493 689 2508
mp 2503 2509 1008
intro 2510
mp 2506 2507 2511
intro 2512
mp 496 689 2513
intro 2514
mp 191 2491 2515
intro 2516
dne 2517
gen 2518
gen 2519
mp 498 2451 2520
intro 2521
mp 458 689 1055
spec 473 1 689
mp 446 2524 689
intro 2525
intro 2526
mp 476 2523 2527
intro 2528
intro 2529
gen 2530
gen 2531
gen 2532
gen 2533
mp 484 2522 2534
intro 2535
spec 416 1 689
mp 219 2537 689
imp 1336 83
all 2539
imp 2540 83
imp 1349 83
all 2542
imp 2543 83
subst 581 5 192 689 995
= 7 167
imp 2546 83
all 2547
imp 2548 83
+ 1905 5
= 2550 126
imp 2551 83
all 2552
imp 2553 83
imp 2554 83
imp 2549 2555
imp 2556 83
imp 2557 83
all 2558
spec 440 1 689
spec 439 17 2560
= 7 499
imp 2562 83
all 2563
imp 2564 83
+ 1917 1
= 2566 277
imp 2567 83
imp 2565 2568
imp 2569 83
imp 2570 83
all 2571
imp 2572 83
imp 2573 83
all 2574
imp 2575 83
= 7 501
imp 2577 83
all 2578
imp 2579 83
+ 506 1
= 2581 923
imp 2582 83
imp 2580 2583
imp 2584 83
imp 2585 83
all 2586
imp 2587 83
imp 2588 83
all 2589
imp 2590 83
spec 2589 1 689
= 168 423
imp 2593 83
all 2594
imp 2595 83
imp 2596 2552
imp 2597 83
spec 2571 5 689
mp 2596 689 689
mp 2551 2600 689
intro 2601
mp 2598 2599 2602
intro 2603
mp 2573 2592 2604
intro 2605
mp 2591 689 2606
intro 2607
gen 2608
mp 2553 689 2609
intro 2610
dne 2611
intro 2612
mp 2554 689 689
intro 2614
intro 2615
mp 2556 689 2616
intro 2617
dne 2618
mp 2554 2613 2619
intro 2620
mp 2549 689 689
intro 2622
intro 2623
mp 2556 689 2624
intro 2625
dne 2626
mp 2549 2621 2627
intro 2628
mp 2557 2629 689
mp 2576 689 2630
intro 2631
gen 2632
mp 2559 2561 2633
intro 2634
dne 2635
subst 2544 192 5 2545 2636
mp 2541 689 2637
intro 2638
gen 2639
mp 195 2538 2640
intro 2641
dne 2642
intro 2643
gen 2644
gen 2645
mp 455 2536 2646
intro 2647
= 429 167
imp 2649 83
all 2650
imp 2651 83
imp 2652 83
imp 427 2653
imp 2654 83
imp 2655 83
all 2656
imp 2657 83
imp 439 2658
all 2659
= 2550 0
imp 2661 83
all 2662
imp 2663 83
imp 2664 83
imp 2549 2665
imp 2666 83
imp 2667 83
all 2668
imp 2669 83
ind 439
+ 58 0
= 2672 0
imp 2673 83
all 2674
imp 2675 83
imp 2676 83
imp 421 2677
imp 2678 83
spec 2668 0 689
spec 421 1 689
mp 421 689 2681
* 192 0
+ 2683 0
= 2684 0
spec 2674 0 689
* 6 0
+ 2687 0
= 2688 1
mul0 192
law 2690
add0 2683
law 2692
subst 2689 2683 0 2691 2693
mp 2685 2686 2694
intro 2695
mp 2676 2682 2696
intro 2697
mp 2679 2680 2698
intro 2699
mp 2670 2671 2700
+ 509 5
= 2702 423
imp 2703 83
all 2704
imp 2705 83
imp 2706 83
imp 2565 2707
imp 2708 83
imp 2709 83
all 2710
imp 2711 83
mp 433 689 689
intro 2713
intro 2714
mp 435 689 2715
intro 2716
dne 2717
* 501 1
+ 2719 5
= 2720 499
imp 2721 83
all 2722
imp 2723 83
imp 2724 83
imp 2580 2725
imp 2726 83
imp 2727 83
all 2728
imp 2729 83
= 6 423
imp 2731 83
s 167
+ 2733 1
= 2734 499
imp 2735 83
all 2736
imp 2737 83
+ 509 167
= 2739 423
imp 2740 83
all 2741
imp 2742 83
imp 2743 83
imp 2738 2744
imp 2745 83
spec 2728 6 689
= 168 499
imp 2748 83
all 2749
imp 2750 83
= 167 1
imp 2752 83
s 423
+ 2754 1
= 2755 5
imp 2756 83
all 2757
imp 2758 83
imp 2753 2759
imp 2050 2760
spec 209 6 689
spec 2761 423 2762
mp 2751 2763 689
mp 2732 2764 689
mp 2738 689 2765
+ 428 6
= 2767 167
spec 2741 1 689
+ 506 167
= 2770 1
s 429
+ 506 17
s 2773
= 2774 192
refl 2772
law 2776
subst 2775 429 17 689 2777
addS 428 5
law 2779
subst 2771 2772 167 2778 2780
mp 2768 2769 2781
intro 2782
mp 2743 2766 2783
intro 2784
mp 2746 2747 2785
intro 2786
mp 2730 689 2787
intro 2788
+ 509 0
= 2790 423
imp 2791 83
all 2792
imp 2793 83
imp 2794 83
imp 1292 2795
imp 2796 83
spec 2728 0 689
spec 421 111 689
mp 1292 689 2799
* 423 192
+ 2801 0
= 2802 167
spec 2792 192 689
+ 2342 0
= 2805 1
+ 428 423
= 2185 1
+ 64 1
+ 64 167
= 2809 2810
= 1 499
= 1 167
refl 6
law 2814
subst 2813 6 423 689 2815
refl 423
law 2817
subst 2812 423 6 2816 2818
+ 58 6
refl 2820
law 2821
subst 2811 6 423 2819 2822
subst 2808 2767 167 2781 2823
mulS 423 1
law 2825
add0 2801
law 2827
subst 2806 2801 2807 2826 2828
subst 2806 2807 167 2824 2829
mp 2803 2804 2830
intro 2831
mp 2794 2800 2832
intro 2833
mp 2797 2798 2834
intro 2835
mp 2730 689 2836
intro 2837
mp 2732 2789 2838
intro 2839
dne 2840
mp 2730 689 2841
intro 2842
gen 2843
mp 432 2718 2844
intro 2845
dne 2846
intro 2847
mp 427 689 689
intro 2849
intro 2850
mp 435 689 2851
intro 2852
dne 2853
mp 427 2848 2854
mp 2712 689 2855
intro 2856
gen 2857
mp 438 689 2858
intro 2859
dne 2860
intro 2861
gen 2862
mp 2660 2701 2863
gen 2864
mp 441 2648 2865
intro 2866
gen 1039
mp 422 2867 2868
intro 2869
spec 197 1 689
mp 191 2871 1006
intro 2872
gen 2873
mp 417 2870 2874
intro 2875
+ 277 1195
= 2877 1198
imp 2878 83
all 2879
imp 2880 83
imp 2881 83
all 2882
imp 2883 83
+ 923 1683
* 943 1
+ 126 2886
= 2885 2887
imp 2888 83
all 2889
imp 2890 83
imp 2891 83
all 2892
imp 2893 83
+ 277 1683
= 2895 2887
imp 2896 83
all 2897
imp 2898 83
imp 2899 83
all 2900
+ 943 1711
* 1668 1
+ 277 2903
= 2902 2904
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
* 1696 5
+ 1668 2912
* 1696 1
+ 923 2914
= 2913 2915
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
all 2920
imp 2921 83
* 1668 132
+ 943 2923
= 2924 2904
imp 2925 83
all 2926
imp 2927 83
spec 2920 134 689
* 943 134
+ 923 2930
* 943 25
+ 126 2932
= 2931 2933
spec 2926 25 689
= 2924 1
* 943 111
+ 923 2937
+ 2938 1683
* 1668 126
+ 943 2940
* 1668 17
+ 2941 2942
= 2943 1
* 943 17
+ 277 2945
+ 2946 1683
+ 923 1701
+ 2948 2942
= 2949 1
+ 2895 2945
+ 923 2942
+ 2952 1701
= 2953 1
+ 2887 2945
+ 277 1711
+ 2956 1701
= 2957 1
* 1 943
* 17 943
+ 2960 126
+ 2959 2961
* 1668 134
+ 277 2963
= 1 2964
= 2964 1
+ 2959 2960
+ 126 2967
* 5 1668
* 111 1668
+ 2969 2970
+ 277 2971
= 2972 1
+ 126 2960
+ 2959 2974
+ 277 2970
+ 2969 2976
+ 2969 1
= 2977 2978
= 1863 2007
spec 15 126 689
spec 2980 2960 2981
refl 2975
law 2983
subst 2979 2974 2961 2982 2984
+ 277 2978
+ 2969 1863
= 2986 2987
+ 923 8
+ 5 1868
= 2989 2990
all 2991
spec 34 126 689
spec 2992 2959 2993
spec 2988 2960 2994
subst 2973 2975 2962 2985 2995
= 2964 1863
= 2963 1
* 943 42
* 1668 370
= 3000 1
+ 2886 2945
+ 1711 1701
= 3003 1
+ 2959 2945
+ 2969 1701
= 3006 2978
* 1 1668
= 2903 3008
spec 66 943 689
spec 3009 17 3010
refl 3005
law 3012
subst 3007 2945 2960 3011 3013
+ 1 1701
= 3003 3015
spec 3009 1 3010
refl 3002
law 3018
subst 3016 2886 2959 3017 3019
subst 3004 3005 2967 3014 3020
* 1668 8
+ 1711 2903
= 3022 3023
* 1696 8
+ 2912 2914
= 3025 3026
all 3027
spec 74 943 689
spec 3028 1 3029
spec 3024 17 3030
subst 3001 3002 2967 3021 3031
= 2963 2903
+ 1 111
= 112 3034
spec 15 17 689
spec 3035 1 3036
refl 2932
law 3038
subst 3033 25 42 3037 3039
subst 2998 2999 2967 3032 3040
refl 2933
law 3042
subst 2997 2932 2967 3041 3043
subst 2966 2968 2962 2996 3044
subst 2965 2933 2962 3045 3043
+ 2959 126
+ 3047 2960
+ 2969 277
+ 3049 2970
= 3050 1
+ 3049 1
= 3052 2987
* 17 1696
+ 3054 5
+ 3055 1
+ 3054 8
= 3056 3057
all 3058
spec 23 2959 689
spec 3059 126 3060
spec 3053 2960 3061
subst 3051 2975 2962 2985 3062
+ 3047 2945
+ 3049 1701
= 3065 3052
refl 3064
law 3067
subst 3066 2945 2960 3011 3068
= 2957 3015
= 2956 1
+ 126 2959
spec 2980 2959 2981
= 2956 1863
refl 2887
law 3075
subst 3074 2886 2959 3017 3076
subst 3071 3072 3047 3073 3077
refl 2955
law 3079
subst 3070 2887 3047 3078 3080
subst 2958 3064 3048 3069 3081
subst 2958 3048 2962 3063 3082
subst 2958 2962 2933 3046 3083
= 2953 3015
refl 2951
law 3086
subst 3085 2895 2887 689 3087
subst 2954 2955 2933 3084 3088
* 5 943
+ 2960 277
+ 3090 3091
= 1 2953
+ 3090 277
+ 3094 2960
* 17 1668
+ 3096 923
+ 3097 2970
= 3098 1
+ 277 2960
+ 3090 3100
+ 923 2970
+ 3096 3102
+ 3096 1
= 3103 3104
+ 1 923
= 1868 3106
spec 15 277 689
spec 3107 2960 3108
refl 3101
law 3110
subst 3105 3100 3091 3109 3111
+ 3097 1
+ 3096 1868
= 3113 3114
* 111 1696
+ 3116 5
+ 3117 1
+ 3116 8
= 3118 3119
all 3120
spec 23 3090 689
spec 3121 277 3122
spec 3115 2960 3123
subst 3099 3101 3092 3112 3124
+ 3094 2945
+ 3097 1701
= 3127 3113
refl 3126
law 3129
subst 3128 2945 2960 3011 3130
= 2952 1
+ 277 3090
spec 3107 3090 3108
= 2952 1868
spec 3009 5 3010
refl 2895
law 3137
subst 3135 1683 3090 3136 3138
subst 3132 3133 3094 3134 3139
subst 3085 2895 3094 3140 3087
subst 2954 3126 3095 3131 3141
subst 2954 3095 3092 3125 3142
subst 3093 2951 3092 3143 3087
+ 3091 3090
+ 2970 923
+ 3146 3096
= 3147 1
+ 2960 3094
+ 2970 3104
+ 2970 1
+ 3096 3151
= 3150 3152
* 126 1696
+ 3154 8
+ 3154 1
+ 5 3156
= 3155 3157
all 3158
spec 34 2960 689
spec 3159 3090 3160
spec 3153 277 3161
+ 2960 3133
+ 923 3096
+ 2970 3164
= 3165 3151
refl 3163
law 3167
subst 3166 3133 3094 3134 3168
+ 3146 1
+ 2970 1868
= 3170 3171
+ 3154 5
+ 3173 1
= 3174 3155
all 3175
spec 23 2960 689
spec 3176 277 3177
spec 3172 3090 3178
subst 3148 3163 3149 3169 3179
subst 3148 3149 3092 3162 3180
+ 3091 1683
+ 3146 2942
= 3183 3170
refl 3182
law 3185
subst 3184 1683 3090 3136 3186
+ 1 2942
= 2949 3188
= 2948 1
= 2948 1868
refl 2946
law 3192
subst 3191 2945 2960 3011 3193
subst 3190 3100 3091 3109 3194
refl 2947
law 3196
subst 3189 2946 3091 3195 3197
subst 2950 3182 3145 3187 3198
subst 2950 3145 3092 3181 3199
subst 2950 3092 2951 3144 3200
subst 2950 2951 2933 3089 3201
= 2943 3188
refl 2939
law 3204
subst 3203 2938 2946 689 3205
subst 2944 2947 2933 3202 3206
* 111 943
+ 3208 923
+ 3090 3209
= 1 2943
+ 3209 3090
* 126 1668
+ 3213 943
+ 3214 3096
= 3215 1
+ 3090 923
+ 3208 3217
+ 3213 3104
+ 3213 1
+ 3096 3220
= 3219 3221
* 277 1696
+ 3223 8
+ 3223 1
+ 5 3225
= 3224 3226
all 3227
spec 34 3208 689
spec 3228 3090 3229
spec 3222 923 3230
+ 923 3090
+ 3208 3232
+ 943 3096
+ 3213 3234
= 3235 3220
+ 943 1
+ 1 943
= 3237 3238
spec 15 923 689
spec 3239 3090 3240
refl 3233
law 3242
subst 3236 3232 3217 3241 3243
+ 3214 1
+ 3213 3237
= 3245 3246
+ 3223 5
+ 3248 1
= 3249 3224
all 3250
spec 23 3208 689
spec 3251 923 3252
spec 3247 3090 3253
subst 3216 3233 3218 3244 3254
subst 3216 3218 3210 3231 3255
+ 3209 1683
+ 3214 2942
= 3258 3245
refl 3257
law 3260
subst 3259 1683 3090 3136 3261
= 2941 1
+ 923 3208
spec 3239 3208 3240
= 2941 3237
spec 3009 111 3010
refl 2938
law 3268
subst 3266 2937 3208 3267 3269
subst 3263 3264 3209 3265 3270
subst 3203 2938 3209 3271 3205
subst 2944 3257 3212 3262 3272
subst 2944 3212 3210 3256 3273
subst 3211 2939 3210 3274 3205
+ 3090 3208
+ 923 3276
+ 3096 3213
+ 943 3278
= 3279 1
+ 3090 3264
+ 943 3213
+ 3096 3282
= 3283 3104
refl 3281
law 3285
subst 3284 3264 3209 3265 3286
+ 943 3104
+ 3096 3237
= 3288 3289
+ 1668 8
+ 1668 1
+ 5 3292
= 3291 3293
all 3294
spec 34 923 689
spec 3295 3090 3296
spec 3290 3208 3297
subst 3280 3281 3210 3287 3298
= 2924 3237
= 2923 1
* 943 370
* 1668 276
= 3303 1
+ 1683 2937
+ 2942 2940
= 3306 1
+ 3090 2937
+ 3096 2940
= 3309 3104
refl 3308
law 3311
subst 3310 2937 3208 3267 3312
+ 1 2940
= 3306 3314
refl 3305
law 3316
subst 3315 1683 3090 3136 3317
subst 3307 3308 3276 3313 3318
* 1668 25
+ 2942 2903
= 3320 3321
spec 3028 5 3029
spec 3322 111 3323
subst 3304 3305 3276 3319 3324
= 2923 2903
= 127 2004
spec 15 111 689
spec 3327 5 3328
refl 2930
law 3330
subst 3326 134 370 3329 3331
subst 3301 3302 3276 3325 3332
refl 2931
law 3334
subst 3300 2930 3276 3333 3335
subst 2936 3277 3210 3299 3336
subst 2936 3210 2939 3275 3337
subst 2936 2939 2933 3207 3338
mp 2934 2935 3339
intro 3340
mp 2928 2929 3341
intro 3342
mp 2922 689 3343
intro 3344
gen 3345
mp 2898 689 3346
intro 3347
dne 3348
mp 2911 689 3349
intro 3350
gen 3351
mp 2901 689 3352
intro 3353
dne 3354
mp 2894 689 3355
intro 3356
gen 3357
mp 294 689 3358
intro 3359
dne 3360
mp 2884 689 3361
intro 3362
gen 3363
mp 297 689 3364
intro 3365
dne 3366
intro 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
mp 415 2876 3373
intro 3374
= 8 111
imp 3376 83
all 3377
imp 3378 83
imp 3379 542
imp 120 3380
spec 213 5 689
spec 3381 1 3382
+ 5 126
= 521 3384
imp 3385 83
all 3386
imp 3387 83
imp 3388 120
imp 409 3389
+ 5 277
= 168 3391
imp 3392 83
all 3393
imp 3394 83
imp 3395 107
imp 1214 3396
all 3397
spec 378 17 689
spec 3398 5 3399
spec 3390 1 3400
mp 314 3401 689
= 112 370
imp 3403 83
all 3404
imp 3405 83
= 521 126
imp 3407 83
all 3408
imp 3409 83
= 127 5
imp 3411 83
all 3412
imp 3413 83
imp 3414 2050
imp 3410 3415
= 500 17
imp 3417 83
all 3418
imp 3419 83
imp 107 1296
imp 3420 3421
all 3422
spec 124 6 689
spec 3423 17 3424
spec 3416 42 3425
mp 383 3426 689
spec 3404 1 689
mp 1475 3428 3037
intro 3429
mp 3406 3427 3430
mp 374 3402 3431
mp 107 3383 3432
= 7 280
imp 3434 83
all 3435
imp 3436 83
= 168 3384
imp 3438 83
all 3439
imp 3440 83
imp 3441 107
imp 402 3442
spec 3398 1 3399
spec 3443 5 3444
+ 17 278
+ 126 281
= 3446 3447
imp 3448 83
all 3449
imp 3450 83
imp 3451 83
all 3452
imp 3453 83
imp 409 3454
+ 17 1195
= 3456 1198
imp 3457 83
all 3458
imp 3459 83
imp 3460 83
all 3461
imp 3462 83
imp 1214 3463
all 3464
spec 326 17 689
spec 3465 5 3466
spec 3455 1 3467
mp 314 3468 689
mp 323 3445 3469
= 112 280
imp 3471 83
all 3472
imp 3473 83
imp 3414 185
imp 1161 3475
+ 5 17
imp 107 2050
imp 1157 3478
all 3479
spec 124 192 689
spec 3480 17 3481
spec 3476 3477 3482
mp 387 3483 689
= 18 3477
spec 3472 5 689
spec 3035 5 3036
mp 3485 3486 3487
intro 3488
mp 3474 3484 3489
mp 3437 3470 3490
mp 203 3433 3491
intro 3492
intro 3493
intro 3494
gen 3495
gen 3496
gen 3497
mp 393 3375 3498
intro 3499
= 168 17
imp 3501 83
all 3502
imp 3503 83
spec 180 5 689
+ 370 1
= 3506 17
imp 3507 83
all 3508
imp 3509 83
= 521 276
imp 3511 83
all 3512
imp 3513 83
+ 276 1
= 3515 5
imp 3516 83
all 3517
imp 3518 83
imp 3519 2050
imp 3514 3520
spec 3423 42 3424
spec 3521 5 3522
mp 374 3523 689
imp 185 3519
imp 402 3525
+ 17 277
+ 3527 1
= 3528 5
imp 3529 83
all 3530
imp 3531 83
imp 185 3532
imp 1214 3533
all 3534
spec 361 17 689
spec 3535 1 3536
spec 3526 5 3537
mp 323 3538 3469
imp 120 83
imp 3540 387
spec 368 5 689
spec 3541 1 3542
mp 199 3543 689
mp 366 3539 3544
mp 3510 3524 3545
mp 3504 3505 3546
intro 3547
dne 3548
intro 3549
intro 3550
gen 3551
gen 3552
gen 3553
mp 379 3500 3554
intro 3555
imp 663 83
spec 209 1 689
spec 208 5 3558
imp 3540 3379
spec 205 5 689
spec 3560 1 3561
mp 199 3562 689
mp 203 3559 3563
imp 542 120
spec 109 5 689
spec 3565 1 3566
subst 663 1 5 689 1003
mp 103 3567 3568
mp 107 689 3569
intro 3570
mp 3557 3564 3571
intro 3572
gen 3573
gen 3574
mp 369 3556 3575
intro 3576
= 25 167
imp 3578 83
all 3579
imp 3580 83
= 112 423
imp 3582 83
all 3583
imp 3584 83
imp 2050 120
imp 3585 3586
= 127 17
imp 3588 83
all 3589
imp 3590 83
imp 107 3414
imp 3591 3592
all 3593
spec 124 5 689
spec 3594 6 3595
spec 3587 1 3596
spec 101 5 689
mp 3581 3597 3598
mp 185 3599 689
+ 111 126
+ 3601 1
= 3602 17
imp 3603 83
all 3604
imp 3605 83
= 158 17
imp 3607 83
all 3608
imp 3609 83
= 3602 134
imp 3611 83
all 3612
imp 3613 83
+ 126 277
+ 3615 1
= 3616 132
imp 3617 83
all 3618
imp 3619 83
= 133 5
imp 3621 83
all 3622
imp 3623 83
= 3616 5
imp 3625 83
all 3626
imp 3627 83
imp 3624 3628
imp 3620 3629
+ 277 923
+ 3631 1
= 3632 17
imp 3633 83
all 3634
imp 3635 83
= 3632 5
imp 3637 83
all 3638
imp 3639 83
imp 107 3640
imp 3636 3641
all 3642
spec 124 280 689
spec 3643 25 3644
spec 3630 5 3645
= 112 111
imp 3647 83
all 3648
imp 3649 83
= 127 126
imp 3651 83
all 3652
imp 3653 83
= 1863 5
imp 3655 83
all 3656
imp 3657 83
+ 126 5
= 3616 3659
imp 3660 83
all 3661
imp 3662 83
imp 3658 3663
imp 3654 3664
= 1863 277
imp 3666 83
all 3667
imp 3668 83
+ 277 17
+ 3670 1
+ 277 5
= 3671 3672
imp 3673 83
all 3674
imp 3675 83
imp 107 3676
imp 3669 3677
all 3678
= 1868 111
imp 3680 83
all 3681
imp 3682 83
+ 923 17
+ 3684 1
= 3685 134
imp 3686 83
all 3687
imp 3688 83
imp 107 3689
imp 3683 3690
all 3691
all 3692
spec 143 17 689
spec 3693 17 3694
spec 3679 111 3695
spec 3665 1 3696
spec 91 17 689
mp 3650 3697 3698
= 306 5
imp 3700 83
all 3701
imp 3702 83
= 281 5
imp 3704 83
all 3705
imp 3706 83
imp 191 3658
imp 3707 3708
spec 233 111 689
spec 3709 1 3710
+ 132 281
= 290 3712
imp 3713 83
all 3714
imp 3715 83
imp 3716 83
all 3717
imp 3718 83
imp 3719 3703
imp 3703 3719
imp 3721 83
imp 3720 3722
+ 3670 1197
= 2877 3724
imp 3725 83
all 3726
imp 3727 83
imp 3728 83
all 3729
imp 3730 83
imp 3731 3707
imp 3707 3731
imp 3733 83
imp 3732 3734
imp 3735 83
+ 111 1683
+ 336 2886
= 3737 3738
imp 3739 83
all 3740
imp 3741 83
imp 3742 83
all 3743
imp 3744 83
= 1197 5
imp 3746 83
all 3747
imp 3748 83
imp 3745 3749
imp 3749 3745
imp 3751 83
imp 3750 3752
imp 3753 83
all 3754
spec 351 111 689
spec 3755 17 3756
spec 3736 1 3757
mp 3720 689 689
intro 3759
intro 3760
mp 3723 3758 3761
intro 3762
dne 3763
= 2877 1207
imp 3765 83
all 3766
imp 3767 83
imp 3768 83
all 3769
imp 3770 83
= 1 134
refl 25
law 3773
subst 3772 25 5 689 3774
subst 3771 5 25 3775 689
mp 3719 3764 3776
mp 3703 3711 3777
mp 191 3778 689
mp 3414 3699 3779
mp 3614 3646 3780
= 134 1
imp 3782 3624
spec 109 25 689
spec 3783 5 3784
mp 104 3785 689
mp 3610 3781 3786
intro 3787
imp 1296 1662
spec 188 17 689
spec 3789 5 3790
mp 1157 3791 689
+ 17 0
= 1380 1
= 1380 112
refl 3793
law 3796
subst 3795 0 1 1004 3797
subst 3794 25 5 689 3798
= 1 1380
add0 17
law 3801
subst 3800 3793 17 3802 3797
subst 1610 3793 5 3799 3803
mp 37 3792 3804
intro 3805
mp 191 3788 3806
mp 3606 689 3807
intro 3808
gen 3809
mp 106 3600 3810
intro 3811
dne 3812
intro 3813
intro 3814
gen 3815
gen 3816
gen 3817
mp 362 3577 3818
intro 3819
+ 0 306
= 315 3821
imp 3822 83
all 3823
imp 3824 83
imp 3825 83
all 3826
imp 3827 83
+ 0 281
= 3446 3829
imp 3830 83
all 3831
imp 3832 83
imp 3833 83
all 3834
imp 3835 83
imp 3836 3703
spec 274 17 689
spec 3837 1 3838
+ 336 304
+ 1380 306
= 3840 3841
imp 3842 83
all 3843
imp 3844 83
imp 3845 83
all 3846
imp 3847 83
+ 280 278
+ 3793 281
= 3849 3850
imp 3851 83
all 3852
imp 3853 83
imp 3854 83
all 3855
imp 3856 83
= 394 3829
imp 3858 83
all 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
imp 3857 3864
+ 276 1195
+ 280 1197
= 3866 3867
imp 3868 83
all 3869
imp 3870 83
imp 3871 83
all 3872
imp 3873 83
imp 3874 1205
all 3875
+ 276 1683
+ 280 2886
= 3877 3878
imp 3879 83
all 3880
imp 3881 83
imp 3882 83
all 3883
imp 3884 83
+ 126 1683
+ 111 2886
= 3886 3887
imp 3888 83
all 3889
imp 3890 83
imp 3891 83
all 3892
imp 3893 83
imp 3885 3894
all 3895
all 3896
spec 302 17 689
spec 3897 1 3898
spec 3876 0 3899
spec 3865 5 3900
+ 126 111
+ 3902 278
= 3903 395
imp 3904 83
all 3905
imp 3906 83
imp 3907 83
all 3908
imp 3909 83
+ 5 0
= 1 3793
add0 5
law 3913
refl 3911
law 3915
subst 3912 3911 5 3914 3916
refl 8
law 3918
spec 3455 8 3467
mp 344 3920 689
subst 3454 8 8 3919 3921
subst 3910 5 3911 3917 3922
mp 3848 3901 3923
mp 3828 3839 3924
intro 3925
mp 345 689 3926
= 3840 316
imp 3928 83
all 3929
imp 3930 83
imp 3931 83
all 3932
imp 3933 83
+ 3902 281
= 3446 3935
imp 3936 83
all 3937
imp 3938 83
imp 3939 83
all 3940
imp 3941 83
imp 3910 3942
spec 3465 8 3466
spec 3943 5 3944
+ 126 0
+ 3946 281
= 3446 3947
imp 3948 83
all 3949
imp 3950 83
imp 3951 83
all 3952
imp 3953 83
imp 3864 3857
imp 1205 3874
all 3956
imp 3894 3885
all 3958
all 3959
spec 331 17 689
spec 3960 1 3961
spec 3957 0 3962
spec 3955 5 3963
imp 3703 3836
spec 334 17 689
spec 3965 1 3966
mp 253 3967 689
mp 3828 3964 3968
subst 3954 8 8 3919 3969
subst 3910 3911 5 3914 3970
mp 3934 3945 3971
intro 3972
mp 346 3927 3973
intro 3974
gen 3975
gen 3976
gen 3977
mp 352 3820 3978
intro 3979
= 305 3821
imp 3981 83
all 3982
imp 3983 83
imp 3984 83
all 3985
imp 3986 83
+ 17 1376
= 3988 265
imp 3989 83
all 3990
imp 3991 83
spec 3985 0 689
+ 5 1369
= 3994 701
spec 3990 1 689
= 3988 1
= 147 1
+ 0 147
= 1 3999
= 3999 1
+ 0 1462
spec 3 1462 689
= 3999 2
refl 701
law 4005
subst 4004 70 1462 1469 4006
subst 4001 4002 1462 4003 4007
subst 4000 701 1462 4008 4006
subst 3998 1462 701 4009 1469
= 1 147
refl 70
law 4012
subst 4011 70 5 689 4013
subst 542 70 701 4010 4014
= 3988 25
refl 3994
law 4017
subst 4016 1369 0 1385 4018
subst 3997 3911 5 3914 4019
subst 3997 5 701 4015 4020
mp 3995 3996 4021
intro 4022
mp 3992 3993 4023
intro 4024
mp 3987 689 4025
intro 4026
gen 4027
mp 229 689 4028
intro 4029
dne 4030
intro 4031
gen 4032
gen 4033
mp 335 3980 4034
intro 4035
+ 111 277
+ 4037 1195
+ 3601 1197
= 4038 4039
imp 4040 83
all 4041
imp 4042 83
imp 4043 83
all 4044
imp 4045 83
+ 126 923
+ 4047 1683
+ 3615 2886
= 4048 4049
imp 4050 83
all 4051
imp 4052 83
imp 4053 83
all 4054
imp 4055 83
* 923 17
+ 4037 4057
= 4058 4039
imp 4059 83
all 4060
imp 4061 83
spec 4054 5 689
spec 4060 1 689
= 4058 1
+ 17 290
+ 277 4057
+ 111 4067
= 4068 1
+ 17 291
+ 111 1196
= 4071 1
+ 2079 280
+ 3601 1195
= 1 4074
= 4074 1
+ 280 2079
* 5 923
+ 3601 4078
= 4079 1
+ 2079 111
+ 17 4081
+ 4078 1
+ 111 4083
+ 4078 112
= 4084 4085
+ 126 8
+ 5 127
= 4087 4088
all 4089
spec 34 17 689
spec 4090 2079 4091
spec 4086 111 4092
+ 111 2079
+ 17 4094
+ 126 4078
+ 111 4096
= 4097 112
spec 3327 2079 3328
refl 4095
law 4100
subst 4098 4094 4081 4099 4101
+ 111 127
= 3602 4103
+ 3659 1
= 4105 4087
all 4106
spec 23 17 689
spec 4107 111 4108
spec 4104 2079 4109
subst 4080 4095 4082 4102 4110
subst 4080 4082 4073 4093 4111
= 4074 3602
* 1 923
= 1197 4114
spec 66 277 689
spec 4115 1 4116
refl 282
law 4118
subst 4113 281 2079 4117 4119
subst 4076 4077 4073 4112 4120
subst 4075 282 4073 4121 4119
= 4071 112
= 1196 1
= 1196 127
refl 291
law 4126
subst 4125 281 2079 4117 4127
subst 4124 4094 4081 4099 4128
refl 4070
law 4130
subst 4123 291 4081 4129 4131
subst 4072 4082 4073 4093 4132
subst 4072 4073 282 4122 4133
= 4068 112
refl 4066
law 4136
subst 4135 290 291 689 4137
subst 4069 4070 282 4134 4138
* 5 277
+ 4140 276
= 1 4068
+ 4140 126
+ 17 4143
* 17 923
+ 4145 1
+ 111 4146
+ 4145 112
= 4147 4148
spec 4090 4140 4091
spec 4149 126 4150
= 4067 1
+ 126 4140
spec 2980 4140 2981
= 4067 1863
spec 4115 5 4116
refl 290
law 4157
subst 4155 278 4140 4156 4158
subst 4152 4153 4143 4154 4159
subst 4135 290 4143 4160 4137
subst 4069 4144 4141 4151 4161
subst 4142 4066 4141 4162 4137
+ 276 4140
+ 4037 4145
= 4165 1
+ 17 4153
+ 277 4145
+ 111 4168
= 4169 112
refl 4167
law 4171
subst 4170 4153 4143 4154 4172
+ 4037 1
+ 111 1863
= 4174 4175
spec 4107 126 4108
spec 4176 4140 4177
subst 4166 4167 4144 4173 4178
subst 4166 4144 4141 4151 4179
= 4058 4174
refl 279
law 4182
subst 4181 278 4140 4156 4183
subst 4065 4164 4141 4180 4184
subst 4065 4141 4066 4163 4185
subst 4065 4066 282 4139 4186
mp 283 4064 4187
intro 4188
mp 4062 4063 4189
intro 4190
mp 4056 689 4191
intro 4192
gen 4193
mp 294 689 4194
intro 4195
dne 4196
mp 4046 689 4197
intro 4198
gen 4199
mp 297 689 4200
intro 4201
dne 4202
intro 4203
gen 4204
gen 4205
gen 4206
gen 4207
mp 332 4036 4208
intro 4209
= 394 3447
imp 4211 83
all 4212
imp 4213 83
imp 4214 83
all 4215
imp 4216 83
+ 277 1197
= 1196 4218
imp 4219 83
all 4220
imp 4221 83
imp 4222 83
all 4223
imp 4224 83
spec 4223 1 689
= 307 305
spec 4212 5 689
+ 126 1424
= 1 4229
refl 305
law 4231
subst 4230 305 307 689 4232
mp 4227 4228 4233
intro 4234
mp 4214 4226 4235
intro 4236
mp 4225 689 4237
intro 4238
gen 4239
mp 310 689 4240
intro 4241
dne 4242
mp 4217 689 4243
intro 4244
gen 4245
mp 313 689 4246
intro 4247
dne 4248
intro 4249
gen 4250
gen 4251
gen 4252
mp 327 4210 4253
intro 4254
+ 126 1197
= 2877 4256
imp 4257 83
all 4258
imp 4259 83
imp 4260 83
all 4261
imp 4262 83
+ 277 2886
= 2885 4264
imp 4265 83
all 4266
imp 4267 83
imp 4268 83
all 4269
imp 4270 83
= 4067 4256
imp 4272 83
all 4273
imp 4274 83
spec 4269 5 689
spec 4273 1 689
= 4066 4070
+ 1 4067
+ 1 1196
= 4279 4280
= 4067 1196
imp 4281 4282
+ 1 2938
= 4284 13
= 2938 5
imp 4285 4286
all 4287
spec 46 290 689
spec 4288 291 4289
spec 4283 17 4290
= 1 4071
subst 4292 4070 4073 4133 4131
subst 4076 4073 4070 4293 4121
subst 4065 282 4070 4294 689
= 1 4058
subst 4296 279 4141 4185 4183
subst 4069 4141 279 4297 4162
subst 4069 279 4070 4295 4298
mp 4278 4291 4299
mp 292 4277 4300
intro 4301
mp 4275 4276 4302
intro 4303
mp 4271 689 4304
intro 4305
gen 4306
mp 285 689 4307
intro 4308
dne 4309
mp 4263 689 4310
intro 4311
gen 4312
mp 288 689 4313
intro 4314
dne 4315
intro 4316
gen 4317
gen 4318
gen 4319
gen 4320
mp 303 4255 4321
intro 4322
= 306 111
imp 4324 83
all 4325
imp 4326 83
+ 111 145
= 306 4328
imp 4329 83
all 4330
imp 4331 83
= 306 145
imp 4333 83
all 4334
imp 4335 83
= 281 3659
imp 4337 83
all 4338
imp 4339 83
= 281 126
imp 4341 83
all 4342
imp 4343 83
imp 4340 4344
imp 3707 4345
= 1197 18
imp 4347 83
all 4348
imp 4349 83
= 1197 17
imp 4351 83
all 4352
imp 4353 83
imp 4350 4354
imp 3749 4355
all 4356
spec 262 111 689
spec 4357 17 4358
spec 4346 147 4359
= 147 147
spec 4334 5 689
refl 147
law 4363
mp 4361 4362 4364
intro 4365
mp 4336 4360 4366
= 241 264
spec 4330 1 689
= 304 1
= 1 4328
refl 264
law 4372
subst 4371 264 265 689 4373
+ 0 304
= 1 4375
= 4375 1
+ 0 1466
spec 3 1466 689
= 4375 2
* 1 126
= 306 4381
spec 66 111 689
spec 4382 1 4383
refl 265
law 4385
subst 4380 241 1466 4384 4386
subst 4377 4378 1466 4379 4387
subst 4376 265 1466 4388 4386
subst 4370 1466 265 4389 4384
subst 4370 265 264 4374 4390
mp 4368 4369 4391
intro 4392
mp 4332 4367 4393
mp 4327 689 4394
intro 4395
gen 4396
mp 268 689 4397
intro 4398
dne 4399
mp 245 689 4400
intro 4401
gen 4402
mp 271 689 4403
intro 4404
dne 4405
intro 4406
gen 4407
gen 4408
mp 275 4323 4409
intro 4410
= 241 3477
imp 4412 83
all 4413
imp 4414 83
= 306 17
imp 4416 83
all 4417
imp 4418 83
= 306 18
imp 4420 83
all 4421
imp 4422 83
imp 4423 3703
imp 4419 4424
= 281 17
imp 4426 83
all 4427
imp 4428 83
= 281 18
imp 4430 83
all 4431
imp 4432 83
imp 4433 3707
imp 4429 4434
all 4435
spec 257 17 689
spec 4436 1 4437
spec 4425 5 4438
mp 253 4439 689
spec 1475 1 1476
subst 3703 8 13 4441 689
mp 4415 4440 4442
intro 4443
intro 4444
gen 4445
gen 4446
gen 4447
mp 263 4411 4448
intro 4449
= 306 336
imp 4451 83
all 4452
= 281 111
imp 4454 83
all 4455
imp 4456 83
+ 3902 1
= 4458 126
imp 4459 83
all 4460
imp 4461 83
spec 86 126 689
subst 3749 0 17 1051 4463
intro 4464
= 112 0
imp 4466 83
all 4467
imp 4468 83
spec 239 17 689
+ 0 126
= 3602 4471
imp 4472 83
all 4473
imp 4474 83
+ 0 5
= 4105 4476
imp 4477 83
all 4478
imp 4479 83
= 127 0
imp 4481 83
all 4482
imp 4483 83
imp 4480 4484
+ 3672 1
= 4486 18
imp 4487 83
all 4488
imp 4489 83
= 1863 17
imp 4491 83
all 4492
imp 4493 83
imp 4490 4494
all 4495
spec 165 17 689
spec 4496 0 4497
spec 4485 111 4498
= 4458 4471
imp 4500 83
all 4501
imp 4502 83
= 3602 3902
imp 4504 83
all 4505
imp 4506 83
+ 277 126
= 3616 4508
imp 4509 83
all 4510
imp 4511 83
+ 4508 1
= 4513 5
imp 4514 83
all 4515
imp 4516 83
imp 4517 3628
imp 4512 4518
+ 0 111
spec 3643 336 3644
spec 4519 4520 4521
= 280 336
= 3601 1
imp 4524 3628
spec 109 280 689
spec 4525 336 4526
= 1 3902
spec 3327 17 3328
refl 336
law 4530
subst 4528 336 280 4529 4531
mp 4523 4527 4532
mp 4507 4522 4533
= 127 4471
imp 4535 83
all 4536
imp 4537 83
= 4513 277
imp 4539 83
all 4540
imp 4541 83
imp 3658 4517
imp 4542 4543
+ 923 277
+ 4545 1
= 4546 17
imp 4547 83
all 4548
imp 4549 83
= 4546 5
imp 4551 83
all 4552
imp 4553 83
imp 107 4554
imp 4550 4555
all 4556
spec 124 336 689
spec 4557 111 4558
spec 4544 4520 4559
mp 4462 4560 689
= 111 4520
= 126 1
imp 4563 3658
spec 109 111 689
spec 4564 4520 4565
= 1 4471
spec 3 111 689
refl 4520
law 4569
subst 4567 4520 111 4568 4570
mp 4562 4566 4571
mp 4538 4561 4572
mp 4503 4534 4573
mp 4475 4499 4574
mp 4469 4470 4575
mp 456 4465 4576
intro 4577
= 1632 126
imp 4579 83
all 4580
imp 4581 83
= 4458 278
imp 4583 83
all 4584
imp 4585 83
= 4513 4057
imp 4587 83
all 4588
imp 4589 83
+ 4057 1
= 4591 5
imp 4592 83
all 4593
imp 4594 83
imp 4595 4517
imp 4590 4596
spec 4557 306 4558
spec 4597 111 4598
= 336 306
= 3902 1
imp 4601 4517
spec 109 336 689
spec 4602 306 4603
= 1 278
refl 306
law 4606
subst 4605 306 336 689 4607
mp 4600 4604 4608
mp 4586 4599 4609
= 1425 126
imp 4611 83
all 4612
imp 4613 83
= 1632 1424
imp 4615 83
all 4616
imp 4617 83
* 923 111
= 4591 4619
imp 4620 83
all 4621
imp 4622 83
+ 4619 1
= 4624 5
imp 4625 83
all 4626
imp 4627 83
imp 4628 4595
imp 4623 4629
+ 2937 1
= 4631 17
imp 4632 83
all 4633
imp 4634 83
= 4631 5
imp 4636 83
all 4637
imp 4638 83
imp 107 4639
imp 4635 4640
all 4641
spec 124 306 689
spec 4642 304 4643
spec 4630 111 4644
= 1868 923
imp 4646 83
all 4647
imp 4648 83
= 4591 1195
imp 4650 83
all 4651
imp 4652 83
imp 107 4653
imp 4649 4654
= 3237 943
imp 4656 83
all 4657
imp 4658 83
+ 2945 1
= 4660 1683
imp 4661 83
all 4662
imp 4663 83
imp 107 4664
imp 4659 4665
all 4666
= 3292 111
imp 4668 83
all 4669
imp 4670 83
+ 2942 1
= 4672 147
imp 4673 83
all 4674
imp 4675 83
imp 107 4676
imp 4671 4677
all 4678
all 4679
spec 156 126 689
spec 4680 126 4681
spec 4667 1 4682
spec 4655 5 4683
spec 91 126 689
mp 3669 4684 4685
mp 203 4686 3563
mp 4618 4645 4687
= 304 111
= 1424 1
imp 4690 4628
spec 109 304 689
spec 4691 111 4692
mp 4689 4693 689
mp 4614 4688 4694
mp 4582 4610 4695
mp 4462 4578 4696
mp 4457 689 4697
intro 4698
= 1197 126
imp 4700 83
all 4701
imp 4702 83
spec 4701 1 689
= 3447 3902
+ 1 1195
= 4706 2004
= 1195 126
imp 4707 4708
+ 1 2945
= 4710 13
= 2945 5
imp 4711 4712
all 4713
spec 46 281 689
spec 4714 111 4715
spec 4709 126 4716
= 2877 1
+ 1424 281
+ 4619 1195
= 4720 1
* 277 25
* 923 134
= 4723 1
= 4723 1197
refl 4722
law 4726
subst 4725 25 5 689 4727
subst 4724 278 3902 689 4728
= 1 4723
* 923 112
+ 4619 1197
= 4731 4732
* 943 8
+ 1683 2886
= 4734 4735
all 4736
spec 74 277 689
spec 4737 17 4738
spec 4733 1 4739
subst 4730 4722 4719 4740 4727
subst 4721 4722 3902 4729 4741
= 2877 4706
= 1 4619
refl 1424
law 4745
subst 4744 1424 126 689 4746
refl 3447
law 4748
subst 4743 126 1424 4747 4749
subst 4718 4719 3902 4742 4750
mp 4705 4717 4751
mp 4454 4704 4752
intro 4753
mp 4703 689 4754
intro 4755
gen 4756
mp 106 689 4757
intro 4758
dne 4759
mp 4457 689 4760
intro 4761
mp 199 4699 4762
intro 4763
dne 4764
mp 4457 689 4765
intro 4766
gen 4767
mp 4453 689 4768
intro 4769
dne 4770
mp 4419 689 4771
intro 4772
gen 4773
mp 244 689 4774
intro 4775
dne 4776
intro 4777
intro 4778
gen 4779
gen 4780
gen 4781
mp 258 4450 4782
intro 4783
spec 213 1 689
spec 212 0 4785
mp 238 4786 689
mp 96 4787 879
intro 4788
gen 4789
mp 240 4784 4790
intro 4791
= 1329 17
imp 4793 83
all 4794
imp 4795 83
= 112 147
imp 4797 83
all 4798
imp 4799 83
= 127 145
imp 4801 83
all 4802
imp 4803 83
= 146 5
imp 4805 83
all 4806
imp 4807 83
imp 4808 3414
imp 4804 4809
imp 107 3658
imp 4494 4811
all 4812
spec 124 17 689
spec 4813 70 4814
spec 4810 5 4815
= 127 304
imp 4817 83
all 4818
imp 4819 83
imp 219 4820
spec 225 17 689
spec 4821 1 4822
mp 219 4823 886
mp 4800 4816 4824
imp 3998 4808
spec 109 70 689
spec 4826 5 4827
mp 227 4828 689
mp 4796 4825 4829
intro 4830
= 147 241
subst 4832 1 0 689 4013
subst 3998 1369 0 1385 4833
subst 542 70 0 4834 4014
mp 457 689 4835
intro 4836
mp 191 4831 4837
mp 116 689 4838
intro 4839
gen 4840
mp 229 689 4841
intro 4842
dne 4843
intro 4844
intro 4845
gen 4846
gen 4847
mp 234 4792 4848
intro 4849
* 17 51
+ 4851 1
= 4852 69
imp 4853 83
all 4854
imp 4855 83
= 25 4851
imp 4857 83
all 4858
imp 4859 83
* 111 51
= 112 4861
imp 4862 83
all 4863
imp 4864 83
+ 4861 1
= 4866 5
imp 4867 83
all 4868
imp 4869 83
imp 4870 120
imp 4865 4871
* 5 51
spec 3594 4873 3595
spec 4872 59 4874
= 5 4873
spec 3565 4873 3566
= 1 4851
spec 53 5 689
refl 4873
law 4880
subst 4878 4873 5 4879 4881
mp 4876 4877 4882
mp 4860 4875 4883
= 25 17
imp 4885 83
all 4886
imp 4887 83
= 4866 147
imp 4889 83
all 4890
imp 4891 83
imp 219 4892
imp 3650 4893
= 146 304
imp 4895 83
all 4896
imp 4897 83
imp 107 4898
imp 3654 4899
all 4900
= 1425 147
imp 4902 83
all 4903
imp 4904 83
imp 107 4905
imp 1867 4906
all 4907
all 4908
spec 156 5 689
spec 4909 5 4910
spec 4901 51 4911
spec 4894 1 4912
spec 91 5 689
mp 4888 4913 4914
mp 219 4915 689
mp 4856 4884 4916
intro 4917
gen 4918
gen 4919
mp 226 4850 4920
intro 4921
spec 3423 1 3424
spec 3479 5 4923
imp 543 2050
imp 120 4925
spec 209 5 689
spec 4926 1 4927
mp 107 4928 689
mp 186 4929 689
mp 185 4924 4930
mp 203 4931 689
mp 3504 3505 4932
intro 4933
dne 4934
intro 4935
intro 4936
gen 4937
gen 4938
mp 214 4922 4939
intro 4940
mp 191 2871 689
= 500 111
imp 4943 83
all 4944
imp 4945 83
spec 4944 1 689
+ 499 5
= 4948 1
= 1 132
refl 134
law 4951
subst 4950 134 17 689 4952
subst 554 17 134 4953 1050
= 4948 127
+ 51 3034
+ 111 192
+ 126 6
= 1 4958
= 4958 1
+ 111 215
+ 126 1107
= 4962 1
+ 51 112
+ 51 3659
= 4965 215
spec 3327 1 3328
refl 4964
law 4968
subst 4966 112 3034 4967 4969
+ 126 215
+ 51 127
= 4971 4972
+ 277 8
+ 5 1863
= 4974 4975
all 4976
spec 34 111 689
spec 4977 51 4978
spec 4973 1 4979
subst 4963 4964 4956 4970 4980
= 4958 127
= 6 1
+ 1 51
spec 15 1 689
spec 14 51 4985
+ 5 51
= 1 4987
= 4987 1
+ 1 0
s 4990
s 3911
= 4992 192
add0 1
law 4994
refl 4991
law 4996
subst 4993 4990 1 4995 4997
addS 1 0
law 4999
subst 4989 4991 192 4998 5000
refl 4984
law 5002
subst 4988 4984 192 5001 5003
subst 4983 4984 215 4986 5004
refl 4957
law 5006
subst 4982 192 215 5005 5007
subst 4960 4961 4956 4981 5008
subst 4959 4957 4956 5009 5007
+ 51 111
+ 5011 1
+ 51 126
+ 5013 5
= 5014 1
+ 5013 1
= 5016 4972
+ 1107 1
+ 51 8
= 5018 5019
all 5020
spec 23 51 689
spec 5021 111 5022
spec 5017 1 5023
subst 5015 4964 4956 4970 5024
= 4948 13
= 499 1
+ 111 51
spec 3327 51 3328
+ 126 51
= 1 5030
= 5030 1
s 1380
s 3946
= 5034 192
refl 5033
law 5036
subst 5035 1380 111 1382 5037
addS 111 0
law 5039
subst 5032 5033 423 5038 5040
refl 5028
law 5042
subst 5031 5028 423 5041 5043
subst 5027 5028 5011 5029 5044
refl 521
law 5046
subst 5026 423 5011 5045 5047
subst 4949 5012 4956 5025 5048
subst 4949 4956 4957 5010 5049
subst 4955 192 5 2545 5050
subst 4949 134 17 4954 5051
mp 1154 4947 5052
intro 5053
mp 4946 689 5054
intro 5055
gen 5056
mp 195 4942 5057
intro 5058
dne 5059
mp 1157 689 5060
intro 5061
= 111 112
subst 5063 0 1 1004 3803
subst 1610 25 5 689 5064
mp 37 689 5065
intro 5066
dne 5067
mp 1157 689 5068
intro 5069
mp 191 5062 5070
intro 5071
dne 5072
mp 1157 689 5073
intro 5074
gen 5075
mp 106 689 5076
intro 5077
dne 5078
intro 5079
intro 5080
gen 5081
gen 5082
mp 210 4941 5083
intro 5084
imp 185 83
= 8 167
imp 5087 83
all 5088
imp 5089 83
imp 5086 5090
all 5091
imp 205 5092
all 5093
imp 96 83
imp 5095 238
all 5096
ind 205
mp 96 689 879
intro 5099
dne 5100
intro 5101
gen 5102
mp 5097 5098 5103
= 25 423
imp 5105 83
all 5106
imp 5107 83
= 8 499
imp 5109 83
all 5110
imp 5111 83
spec 174 1 689
spec 173 17 5113
imp 3414 83
imp 5115 1894
spec 5116 1 689
imp 3414 1846
spec 174 17 689
spec 5118 1 5119
mp 120 5120 689
subst 1296 192 5 2545 5121
mp 1157 689 5122
intro 5123
mp 3540 5117 5124
mp 3379 5114 5125
subst 5112 192 5 2545 5126
mp 5108 689 5127
intro 5128
gen 5129
mp 195 4942 5130
intro 5131
dne 5132
mp 5090 689 5133
intro 5134
= 8 423
imp 5136 83
all 5137
imp 5138 83
spec 96 6 689
subst 5139 0 1 1004 5140
mp 5090 689 5141
intro 5142
mp 191 5135 5143
intro 5144
dne 5145
intro 5146
gen 5147
intro 5148
gen 5149
mp 5094 5104 5150
mp 206 5085 5151
intro 5152
= 192 0
imp 5154 83
= 6 192
imp 5156 83
all 5157
imp 5158 83
imp 5155 5159
imp 197 5160
all 5161
imp 2492 83
= 0 192
imp 5164 83
all 5165
imp 5166 83
imp 5163 5167
ind 197
mp 2492 689 882
intro 5170
dne 5171
intro 5172
mp 5168 5169 5173
= 192 192
spec 5157 1 689
refl 192
law 5177
mp 5175 5176 5178
intro 5179
intro 5180
intro 5181
gen 5182
mp 5162 5174 5183
mp 198 5153 5184
intro 5185
mp 185 4924 689
spec 109 1 689
spec 108 5 5188
subst 581 5 1 689 995
mp 663 5189 5190
mp 203 5187 5191
mp 3504 3505 5192
intro 5193
intro 5194
gen 5195
gen 5196
mp 189 5186 5197
intro 5198
nz 1
law 5200
+ 5 192
= 5202 3911
+ 1 6
= 5204 4990
= 6 0
imp 5205 5206
+ 1 167
= 5208 13
= 167 5
imp 5209 5210
all 5211
spec 46 192 689
spec 5212 0 5213
spec 5207 5 5214
+ 17 6
= 5216 1
+ 167 5
= 5218 1
subst 5219 5 3911 3917 689
+ 51 13
= 1 5218
+ 51 17
+ 5223 5
= 5224 1
+ 51 18
= 5226 215
refl 5019
law 5228
subst 5227 8 13 4441 5229
+ 5223 1
+ 51 25
= 5231 5232
spec 5021 5 5022
spec 5233 1 5234
subst 5225 5019 5221 5230 5235
= 5218 13
spec 1475 51 1476
+ 17 51
= 1 5239
= 5239 1
s 3793
= 5242 192
refl 4992
law 5244
subst 5243 3911 5 3914 5245
addS 5 0
law 5247
subst 5241 4992 6 5246 5248
refl 4987
law 5250
subst 5240 4987 6 5249 5251
subst 2752 4987 1107 5238 5252
refl 7
law 5254
subst 5237 6 1107 5253 5255
subst 5219 5018 5221 5236 5256
subst 5222 7 5221 5257 5255
+ 5 215
+ 17 1107
= 5260 1
+ 17 215
= 5262 5232
+ 111 8
+ 5 112
= 5264 5265
all 5266
spec 34 5 689
spec 5267 51 5268
spec 5263 1 5269
subst 5261 5019 5221 5230 5270
= 5216 25
refl 5202
law 5273
subst 5272 192 215 5005 5274
subst 5217 5259 5221 5271 5275
subst 5217 5221 7 5258 5276
subst 5217 7 3911 5220 5277
mp 5203 5215 5278
mp 5154 5201 5279
mp 83 689 5280
intro 5281
gen 5282
mp 178 689 5283
intro 5284
dne 5285
intro 5286
gen 5287
mp 181 5199 5288
intro 5289
spec 1883 1 689
+ 423 5
= 5292 192
subst 581 5 25 3775 995
= 5292 1
+ 51 42
s 25
s 134
= 1 5298
= 5298 1
+ 42 51
+ 370 51
= 5302 1
+ 1 5223
= 5259 5019
spec 34 1 689
spec 33 51 5306
spec 5305 17 5307
+ 1 5239
+ 5 5028
= 5310 8
spec 3035 51 3036
refl 5309
law 5313
subst 5311 5239 5223 5312 5314
= 3506 5265
spec 23 1 689
spec 22 17 5317
spec 5316 51 5318
subst 5303 5309 5304 5315 5319
subst 5303 5304 5296 5308 5320
s 42
= 1 5302
+ 42 0
s 5324
+ 370 0
s 5326
= 5327 192
add0 42
law 5329
refl 5325
law 5331
subst 5328 5324 42 5330 5332
addS 42 0
law 5334
subst 5303 5325 5322 5333 5335
refl 5301
law 5337
subst 5323 5301 5322 5336 5338
= 5298 192
refl 5297
law 5341
subst 5340 25 42 3037 5342
subst 5300 5322 5301 5339 5343
subst 5300 5301 5296 5321 5344
subst 5299 5297 5296 5345 5342
+ 5011 5
= 5347 1
+ 51 134
= 5349 215
refl 5232
law 5351
subst 5350 25 42 3037 5352
= 5012 4964
spec 5021 17 5022
spec 5354 1 5355
subst 5348 5232 5296 5353 5356
= 5292 13
= 423 1
= 1 5028
= 5028 1
= 5033 192
refl 5242
law 5363
subst 5362 3793 17 3802 5364
addS 17 0
law 5366
subst 5361 5242 167 5365 5367
refl 5239
law 5369
subst 5360 5239 167 5368 5370
subst 5359 5239 5223 5312 5371
refl 168
law 5373
subst 5358 167 5223 5372 5374
subst 5295 5231 5296 5357 5375
subst 5295 5296 5297 5346 5376
subst 5293 25 5 5294 5377
mp 169 5291 5378
intro 5379
mp 1885 689 5380
intro 5381
gen 5382
mp 106 689 5383
intro 5384
dne 5385
intro 5386
gen 5387
gen 5388
mp 175 5290 5389
intro 5390
spec 129 1 689
+ 112 5
= 5393 18
= 4105 112
= 3659 111
imp 5395 5396
= 3671 8
= 3670 5
imp 5398 5399
all 5400
spec 40 112 689
spec 5401 17 5402
spec 5397 5 5403
+ 3659 17
= 5405 1
+ 1 370
+ 132 5
= 1 5408
= 5408 1
+ 276 5
= 5411 1
+ 5 3034
spec 5267 1 5268
spec 32 111 5414
+ 17 3659
= 5416 25
refl 5265
law 5418
subst 5417 112 3034 4967 5419
+ 17 127
= 3515 5421
= 158 5264
all 5423
spec 23 5 689
spec 5424 111 5425
spec 5422 1 5426
subst 5412 5265 5413 5420 5427
subst 5412 5413 5407 5415 5428
= 5408 13
refl 158
law 5431
subst 5430 134 370 3329 5432
subst 5410 3506 5407 5429 5433
subst 5409 158 5407 5434 5432
+ 3034 5
+ 3384 17
= 5437 1
+ 1 134
+ 5 132
= 5440 8
refl 5439
law 5442
subst 5441 134 370 3329 5443
+ 3384 1
= 5445 4088
spec 22 111 5317
spec 5446 5 5447
subst 5438 5439 5407 5444 5448
= 5405 42
refl 5393
law 5451
subst 5450 112 3034 4967 5452
subst 5406 5436 5407 5449 5453
subst 5406 5407 158 5435 5454
subst 5406 158 18 689 5455
mp 5394 5404 5456
mp 113 5392 5457
intro 5458
mp 131 689 5459
intro 5460
gen 5461
mp 161 689 5462
intro 5463
dne 5464
intro 5465
gen 5466
gen 5467
gen 5468
mp 166 5391 5469
intro 5470
* 277 111
+ 5472 1
= 5473 145
imp 5474 83
all 5475
imp 5476 83
* 923 126
+ 5478 1
= 5479 5472
imp 5480 83
all 5481
imp 5482 83
* 5 111
+ 5484 306
+ 5472 5485
= 5486 145
spec 5481 5485 689
* 17 126
+ 5489 64
+ 5478 5490
= 5491 1466
= 1 3684
refl 3672
law 5494
subst 5493 3672 126 689 5495
subst 916 126 3672 5496 2018
* 3684 5
+ 5489 5498
+ 5478 5499
* 3684 1
= 5500 5501
= 1 3659
refl 112
law 5504
subst 5503 112 17 689 5505
subst 554 17 112 5506 1050
= 5500 1
* 111 277
+ 5484 5509
+ 2079 5510
+ 64 5511
* 3672 112
* 3684 3659
= 1 5514
= 5514 1
* 3391 3034
+ 17 923
* 5518 3384
= 5519 1
+ 64 5484
+ 2079 5509
+ 5521 5522
* 5 17
+ 5524 5489
* 126 923
+ 4078 5526
+ 5525 5527
= 5528 1
+ 5484 5522
+ 64 5530
+ 5489 5527
+ 5524 5532
+ 5524 1
= 5533 5534
+ 5489 4083
+ 5489 1
+ 4078 5537
= 5536 5538
+ 5509 8
+ 5509 1
+ 5 5541
= 5540 5542
all 5543
spec 34 5484 689
spec 5544 2079 5545
spec 5539 5509 5546
refl 5531
law 5548
subst 5535 5530 5511 5547 5549
+ 5525 1
+ 5524 5537
= 5551 5552
* 17 111
+ 5554 5
+ 5555 1
+ 5554 8
= 5556 5557
all 5558
spec 23 64 689
spec 5559 5484 5560
spec 5553 5522 5561
subst 5529 5531 5512 5550 5562
* 5 3034
* 277 3034
+ 5564 5565
* 17 3384
* 923 3384
+ 5567 5568
= 5569 1
+ 5521 5565
+ 5525 5568
= 5572 5551
= 5568 1
+ 281 5472
+ 1195 5478
= 5576 1
+ 2079 5472
+ 4078 5478
= 5579 4083
spec 4115 111 4116
refl 5578
law 5582
subst 5580 5472 5509 5581 5583
+ 1 5478
= 5576 5585
refl 5575
law 5587
subst 5586 281 2079 4117 5588
subst 5577 5578 5522 5584 5589
* 923 8
+ 1195 1197
= 5591 5592
spec 4737 1 4738
spec 5593 111 5594
subst 5574 5575 5522 5590 5595
refl 5571
law 5597
subst 5573 5565 5522 5596 5598
+ 1 5568
= 5569 5600
= 5567 1
+ 59 5484
+ 69 5489
+ 1 5489
= 5604 5605
= 70 1462
spec 66 5 689
spec 5607 1 5608
refl 5603
law 5610
subst 5606 59 64 5609 5611
* 111 8
+ 147 241
= 5613 5614
all 5615
spec 74 5 689
spec 5616 1 5617
spec 72 111 5618
subst 5602 5603 5521 5612 5619
refl 5566
law 5621
subst 5601 5564 5521 5620 5622
subst 5570 5571 5523 5599 5623
* 5518 1
+ 70 1197
= 5625 5626
* 134 1
+ 241 59
= 5628 5629
all 5630
spec 80 5 689
spec 5631 277 5632
spec 5627 3034 5633
subst 5520 5566 5523 5624 5634
subst 5520 5523 5512 5563 5635
* 3391 112
* 5518 3659
= 5638 5625
refl 5637
law 5640
subst 5639 112 3034 4967 5641
* 1 3659
= 5514 5643
spec 3107 5 3108
refl 5513
law 5646
subst 5644 3672 3391 5645 5647
subst 5516 5637 5517 5642 5648
subst 5516 5517 5512 5636 5649
subst 5515 5513 5512 5650 5647
+ 2079 5484
+ 64 5652
+ 5509 5653
+ 4078 5489
+ 5524 5655
+ 5526 5656
= 5657 1
+ 5509 5652
+ 64 5659
+ 5526 5655
+ 5524 5661
= 5662 5534
= 5661 1
+ 5509 5484
+ 2079 5665
+ 5526 5489
+ 4078 5667
= 5668 4083
+ 5526 1
+ 1 5526
= 5670 5671
spec 15 5509 689
spec 5672 5484 5673
refl 5666
law 5675
subst 5669 5665 5510 5674 5676
+ 5526 4083
+ 4078 5670
= 5678 5679
* 277 943
+ 5681 8
+ 5681 1
+ 5 5683
= 5682 5684
all 5685
spec 34 5509 689
spec 5686 2079 5687
spec 5680 5484 5688
subst 5664 5666 5511 5677 5689
refl 5660
law 5691
subst 5663 5659 5511 5690 5692
+ 5526 5534
+ 5524 5670
= 5694 5695
spec 5686 64 5687
spec 5696 5652 5697
subst 5658 5660 5512 5693 5698
* 3672 1
+ 5484 5700
+ 5509 5701
+ 5526 5499
= 5703 5670
= 5499 1
+ 64 2079
+ 5484 5706
+ 5524 4078
+ 5489 5708
= 5709 1
+ 5484 2079
+ 64 5711
+ 5489 4078
+ 5524 5713
= 5714 5534
= 5537 5605
spec 15 5484 689
spec 5716 2079 5717
refl 5712
law 5719
subst 5715 5711 5652 5718 5720
+ 5489 5534
= 5722 5552
spec 5544 64 5545
spec 5723 2079 5724
subst 5710 5712 5653 5721 5725
= 5499 5537
= 5498 1
* 3391 1
* 5518 5
= 5730 1
+ 59 281
+ 69 1195
= 5733 1
+ 64 281
+ 5524 1195
= 5736 5534
refl 5735
law 5738
subst 5737 281 2079 4117 5739
= 5733 4706
refl 5732
law 5742
subst 5741 59 64 5609 5743
subst 5734 5735 5706 5740 5744
spec 5627 1 5633
subst 5731 5732 5706 5745 5746
= 5498 64
refl 5700
law 5749
subst 5748 3672 3391 5645 5750
subst 5728 5729 5706 5747 5751
refl 5701
law 5753
subst 5727 5700 5706 5752 5754
subst 5705 5707 5653 5726 5755
refl 5702
law 5757
subst 5704 5701 5653 5756 5758
+ 1 5499
= 5500 5760
+ 5472 5701
refl 5762
law 5763
subst 5761 5472 5509 5581 5764
subst 5508 5702 5654 5759 5765
subst 5508 5654 5512 5699 5766
subst 5508 5512 5513 5651 5767
subst 5502 112 17 5507 5768
subst 5492 3672 126 5497 5769
mp 5487 5488 5770
intro 5771
mp 5483 689 5772
intro 5773
gen 5774
mp 115 689 5775
intro 5776
dne 5777
mp 5477 689 5778
intro 5779
gen 5780
mp 130 689 5781
intro 5782
dne 5783
intro 5784
intro 5785
gen 5786
gen 5787
gen 5788
gen 5789
mp 157 5471 5790
intro 5791
+ 277 111
+ 5793 1
= 5794 132
imp 5795 83
all 5796
imp 5797 83
+ 923 126
+ 5799 1
= 5800 5793
imp 5801 83
all 5802
imp 5803 83
+ 5793 8
= 5805 132
spec 5802 8 689
+ 5799 18
= 5808 3034
= 5808 3685
= 5808 1
+ 5 4037
+ 1 5812
+ 3672 112
+ 3684 3659
= 1 5815
= 5815 1
+ 3391 3034
+ 5518 3384
= 5819 1
+ 1 4037
+ 5 5821
spec 32 4037 5414
+ 277 3034
+ 5 5824
+ 923 3384
+ 17 5826
= 5827 25
= 5826 1
+ 1 5793
+ 5 5799
= 5831 8
spec 3107 111 3108
refl 5830
law 5834
subst 5832 5793 4037 5833 5835
+ 943 8
+ 5 3237
= 5837 5838
all 5839
spec 34 277 689
spec 5840 1 5841
spec 2991 111 5842
subst 5829 5830 5821 5836 5843
refl 5825
law 5845
subst 5828 5824 5821 5844 5846
+ 5518 1
+ 17 1868
= 5848 5849
spec 5424 277 5425
spec 5850 3034 5851
subst 5820 5825 5822 5847 5852
subst 5820 5822 5813 5823 5853
+ 3391 112
+ 5518 3659
= 5856 5848
refl 5855
law 5858
subst 5857 112 3034 4967 5859
+ 1 3659
= 5815 5861
refl 5814
law 5863
subst 5862 3672 3391 5645 5864
subst 5817 5855 5818 5860 5865
subst 5817 5818 5813 5854 5866
subst 5816 5814 5813 5867 5864
+ 4037 13
+ 4047 3477
= 5870 1
+ 1 3391
+ 111 5872
+ 5 5518
+ 126 5874
= 5875 1
+ 111 3391
+ 1 5877
+ 126 5518
+ 5 5879
= 5880 8
+ 126 25
= 5882 5421
spec 4977 5 4978
spec 5883 277 5884
refl 5878
law 5886
subst 5881 5877 5812 5885 5887
spec 4977 1 4978
spec 4089 3391 5889
subst 5876 5878 5813 5888 5890
+ 277 13
+ 111 5892
+ 923 3477
+ 126 5894
= 5895 127
= 5894 1
+ 1 3672
+ 5 3684
= 5899 8
refl 5898
law 5901
subst 5900 3672 3391 5645 5902
spec 2991 5 5842
subst 5897 5898 5872 5903 5904
refl 5893
law 5906
subst 5896 5892 5872 5905 5907
+ 4047 1
+ 126 1868
= 5909 5910
= 4486 4974
all 5912
spec 23 111 689
spec 5913 277 5914
spec 5911 13 5915
subst 5871 5893 5873 5908 5916
subst 5871 5873 5813 5891 5917
+ 4037 8
+ 4047 18
= 5920 5909
refl 5919
law 5922
subst 5921 8 13 4441 5923
+ 1 18
= 5808 5925
refl 5805
law 5927
subst 5926 5793 4037 5833 5928
subst 5811 5919 5869 5924 5929
subst 5811 5869 5813 5918 5930
subst 5811 5813 5814 5868 5931
subst 5810 112 17 5507 5932
subst 5809 3672 126 5497 5933
mp 5806 5807 5934
intro 5935
mp 5804 689 5936
intro 5937
gen 5938
mp 115 689 5939
intro 5940
dne 5941
mp 5798 689 5942
intro 5943
gen 5944
mp 130 689 5945
intro 5946
dne 5947
intro 5948
intro 5949
gen 5950
gen 5951
gen 5952
gen 5953
mp 144 5792 5954
intro 5955
= 4087 17
spec 1865 8 689
+ 277 18
= 5959 1
= 5959 13
= 1 3670
refl 3659
law 5963
subst 5962 3659 111 689 5964
refl 111
law 5966
subst 892 111 3659 5965 5967
+ 1 3384
+ 3670 5
= 1 5970
= 5970 1
+ 3527 5
= 5973 1
+ 5 2004
spec 32 126 5414
+ 17 3672
= 5977 25
spec 2980 1 2981
refl 4088
law 5980
subst 5978 127 2004 5979 5981
+ 17 1863
= 3528 5983
spec 5424 126 5425
spec 5984 1 5985
subst 5974 4088 5975 5982 5986
subst 5974 5975 5969 5976 5987
= 5970 13
spec 2980 5 2981
refl 4105
law 5991
subst 5989 3659 3384 5990 5992
subst 5972 5445 5969 5988 5993
subst 5971 4105 5969 5994 5992
+ 126 13
+ 277 3477
= 5997 1
+ 5 3670
= 5999 8
refl 5861
law 6001
subst 6000 3659 3384 5990 6002
spec 2992 1 2993
spec 4976 5 6004
subst 5998 5861 5969 6003 6005
= 5959 1863
refl 4087
law 6008
subst 6007 8 13 4441 6009
subst 5960 5996 5969 6006 6010
subst 5960 5969 4105 5995 6011
subst 5961 3659 111 5968 6012
subst 5960 112 17 5507 6013
mp 5957 5958 6014
intro 6015
mp 1867 689 6016
intro 6017
gen 6018
mp 115 689 6019
intro 6020
dne 6021
mp 3591 689 6022
intro 6023
gen 6024
mp 115 689 6025
intro 6026
dne 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
mp 125 5956 6033
intro 6034
= 3911 1
spec 105 0 689
= 3793 1
subst 6038 5 1 689 3914
mp 6036 6037 6039
intro 6040
intro 6041
gen 6042
gen 6043
mp 110 6035 6044
intro 6045
= 4984 192
spec 99 51 689
= 1 6
subst 6049 192 215 5005 5178
subst 4989 215 192 6050 4986
mp 6047 6048 6051
intro 6052
gen 6053
mp 102 6046 6054
intro 6055
spec 94 1 689
mp 3 6057 1555
intro 6058
gen 6059
mp 97 6056 6060
intro 6061
= 4990 1
spec 89 0 689
mp 6063 6064 4995
intro 6065
gen 6066
mp 92 6062 6067
intro 6068
* 1 0
= 6070 0
spec 84 0 689
mul0 1
law 6073
mp 6071 6072 6074
intro 6075
gen 6076
mp 87 6069 6077
intro 6078
* 336 5
= 6080 1
* 1 18
* 5 336
= 6083 1
+ 1462 64
+ 5484 5524
= 6086 1
+ 70 64
+ 147 5524
= 6089 1329
spec 66 1 689
spec 65 5 6091
refl 6088
law 6093
subst 6090 64 59 6092 6094
+ 1 5524
= 6086 6096
spec 65 17 6091
refl 6085
law 6099
subst 6097 1462 70 6098 6100
subst 6087 6088 77 6095 6101
* 5 112
+ 5484 59
= 6103 6104
spec 74 1 689
spec 73 17 6106
spec 6105 5 6107
subst 6084 6085 77 6102 6108
* 336 1
* 1 336
= 6110 6111
spec 66 18 689
spec 6112 1 6113
subst 6081 6082 77 6109 6114
gen 6115
gen 6116
gen 6117
mp 81 6079 6118
intro 6119
* 17 5202
* 17 192
+ 69 6122
= 6121 6123
imp 72 6124
all 6125
* 5 4990
+ 59 2494
= 6127 6128
ind 72
* 17 3911
= 6131 1
= 69 1
+ 59 0
+ 69 0
= 6135 442
= 1 1369
mul0 5
law 6138
refl 2494
law 6140
subst 6137 2494 0 6139 6141
refl 6134
law 6143
subst 6136 0 2494 6142 6144
= 1 6135
add0 59
law 6147
subst 6146 6134 59 6148 6144
subst 6133 6134 6128 6145 6149
= 6131 70
refl 6127
law 6152
subst 6151 4990 1 4995 6153
subst 6132 59 6128 6150 6154
mp 6129 6130 6155
* 111 5216
= 6157 1
* 17 9
s 18
* 111 6160
= 6161 1
+ 68 17
* 111 18
+ 6164 111
= 6165 1
+ 71 17
+ 467 147
+ 6168 111
= 6169 1
+ 70 17
+ 69 6171
+ 147 111
+ 467 6173
= 6174 468
* 111 6
= 1 6176
mulS 17 1
law 6178
refl 6122
law 6180
subst 6177 6122 6171 6179 6181
refl 6172
law 6183
subst 6175 6171 6122 6182 6184
+ 6168 1
+ 467 1329
= 6186 6187
+ 1618 1
+ 526 8
= 6189 6190
all 6191
spec 23 69 689
spec 6192 70 6193
spec 6188 17 6194
subst 6170 6172 6123 6185 6195
= 6165 3034
refl 6163
law 6198
subst 6197 68 71 689 6199
subst 6166 6167 6123 6196 6200
mulS 17 8
law 6202
subst 6162 6163 6123 6201 6203
= 6157 241
addS 5 1
law 6206
refl 6121
law 6208
subst 6205 5202 9 6207 6209
subst 6158 6159 6123 6204 6210
intro 6211
gen 6212
mp 6126 6156 6213
gen 6214
gen 6215
mp 75 6120 6216
intro 6217
* 5 192
* 192 5
= 6219 6220
imp 65 6221
all 6222
= 6070 48
ind 65
= 2494 1
= 1 1558
spec 49 1 689
refl 48
law 6229
subst 6227 48 0 6228 6230
subst 6226 0 48 6231 6074
mp 6224 6225 6232
* 17 6
= 6234 1
+ 59 5
+ 69 17
= 6237 1
+ 64 5
* 6 17
= 1 6240
spec 62 1 689
spec 61 5 6242
refl 6220
law 6244
subst 6241 6220 6239 6243 6245
= 6237 42
refl 6236
law 6248
subst 6247 59 64 689 6249
subst 6238 6239 6220 6246 6250
mulS 5 1
law 6252
subst 6235 6236 6220 6251 6253
intro 6254
gen 6255
mp 6223 6233 6256
gen 6257
mp 67 6218 6258
intro 6259
* 6 192
+ 6219 192
= 6261 6262
imp 61 6263
all 6264
+ 6070 0
= 2683 6266
ind 61
= 2687 1
+ 2494 0
= 1 6270
add0 6070
law 6272
refl 6266
law 6274
subst 6271 6266 6070 6273 6275
= 1 2494
refl 6070
law 6278
subst 6277 6070 0 6074 6279
subst 873 6070 6266 6276 6280
subst 6269 0 6266 6281 2691
mp 6267 6268 6282
* 167 6
= 6284 1
+ 1902 167
= 6286 1
+ 60 6
+ 69 5
+ 6289 167
= 6290 1
+ 60 5
s 6292
+ 6289 17
s 6294
= 6295 1
+ 6236 1
s 6297
+ 6237 5
s 6299
= 6300 1
+ 6236 192
+ 6237 6
= 6303 5204
= 1 6234
refl 6219
law 6306
subst 6305 6219 6236 6253 6307
refl 6302
law 6309
subst 6304 6236 6219 6308 6310
= 1 6303
addS 6236 1
law 6313
subst 6312 6302 6298 6314 6310
subst 6301 6302 6262 6311 6315
= 6295 192
+ 6289 1
+ 442 5
= 6318 6319
+ 1546 1
+ 468 5
= 6321 6322
all 6323
spec 29 59 689
spec 6324 1 6325
spec 6320 5 6326
refl 6293
law 6328
subst 6317 6292 6297 6327 6329
subst 6296 6298 6262 6316 6330
addS 60 5
law 6332
subst 6291 6293 6262 6331 6333
= 6286 5208
subst 6335 58 60 689 2822
subst 6287 6288 6262 6334 6336
mulS 6 1
law 6338
subst 6285 2820 6262 6337 6339
intro 6340
gen 6341
mp 6265 6283 6342
gen 6343
mp 63 6260 6344
intro 6345
* 51 192
= 6347 192
imp 56 6348
all 6349
* 51 0
= 6351 0
ind 56
mul0 51
law 6354
mp 6352 6353 6355
* 51 6
= 6357 1
+ 55 51
+ 1090 51
= 6360 1
+ 55 0
s 6362
+ 1090 0
s 6364
= 6365 1
s 55
s 1090
= 6368 192
refl 6367
law 6370
subst 6369 55 1 689 6371
= 6365 192
add0 55
law 6374
refl 6363
law 6376
subst 6373 6362 55 6375 6377
subst 6366 6367 192 6372 6378
addS 55 0
law 6380
subst 6361 6363 192 6379 6381
mulS 51 1
law 6383
subst 6358 6359 192 6382 6384
intro 6385
gen 6386
mp 6350 6356 6387
mp 57 6346 6388
intro 6389
= 4873 1
+ 6070 1
+ 2494 5
= 6393 1
= 6393 13
refl 6392
law 6396
subst 6395 6070 0 6074 6397
subst 6394 2 1 1555 6398
mulS 1 0
law 6400
subst 6391 6392 1 6399 6401
gen 6402
mp 54 6390 6403
intro 6404
* 0 192
= 6406 0
imp 49 6407
all 6408
* 0 0
= 6410 0
ind 49
mul0 0
law 6413
mp 6411 6412 6414
* 0 6
= 6416 1
+ 48 0
+ 1558 0
= 6419 1
add0 48
law 6421
subst 6420 48 0 689 6422
mulS 0 1
law 6424
subst 6417 6418 0 6423 6425
intro 6426
gen 6427
mp 6409 6415 6428
mp 50 6405 6429
intro 6430
= 112 25
= 111 17
imp 6432 6433
= 127 8
imp 6435 1637
all 6436
spec 40 17 689
spec 6437 5 6438
spec 6434 1 6439
= 370 1
spec 14 5 4985
subst 6441 13 8 6442 689
subst 3782 42 8 6443 3037
mp 36 6440 6444
intro 6445
gen 6446
gen 6447
gen 6448
mp 47 6431 6449
intro 6450
+ 17 192
= 6452 5202
imp 6453 37
imp 38 6454
all 6455
= 3911 4990
imp 6457 103
ind 38
subst 6038 4990 1 4995 689
subst 542 3911 1 6460 3917
intro 6461
mp 6458 6459 6462
= 5297 9
inj 25 8
law 6465
+ 111 6
= 6467 1
subst 6468 5202 9 6207 689
= 1 6467
addS 17 1
law 6471
refl 6452
law 6473
subst 6470 6452 5297 6472 6474
subst 5300 6452 9 6469 6475
mp 6464 6466 6476
mp 36 689 6477
intro 6478
intro 6479
gen 6480
mp 6456 6463 6481
gen 6482
gen 6483
mp 41 6451 6484
intro 6485
+ 111 18
= 6487 1
+ 336 5
= 6489 1
+ 3477 1
+ 17 112
= 353 6492
spec 5424 17 5425
spec 6493 1 6494
= 6489 13
refl 19
law 6497
subst 6496 18 3477 3487 6498
subst 6490 6491 31 6495 6499
= 1 6489
+ 336 1
+ 111 25
= 6502 6503
spec 4107 5 4108
spec 6504 1 6505
subst 6501 19 20 6506 6498
subst 6488 19 31 6500 6507
gen 6508
gen 6509
gen 6510
mp 35 6486 6511
intro 6512
+ 17 13
+ 134 17
= 1 6515
spec 4107 1 4108
spec 5423 5 6517
refl 26
law 6519
subst 6516 26 6514 6518 6520
= 6487 112
refl 20
law 6523
subst 6522 8 13 4441 6524
subst 6488 6514 26 6521 6525
subst 6490 20 26 6526 6506
gen 6527
gen 6528
gen 6529
mp 30 6513 6530
intro 6531
+ 18 192
+ 17 5202
= 6533 6534
imp 21 6535
all 6536
+ 8 0
+ 5 4990
= 6538 6539
ind 21
+ 18 0
= 6542 1
= 18 25
= 1 3911
refl 4990
law 6546
subst 6545 4990 1 4995 6547
subst 6544 1 4990 6548 3919
add0 8
law 6550
subst 6543 8 6539 6549 6551
mp 6540 6541 6552
+ 336 6
= 6554 1
s 19
s 6489
= 6557 1
s 20
s 6487
= 6560 1
+ 17 9
+ 111 6160
= 6563 112
= 1 5216
subst 6565 5202 9 6207 5274
refl 6562
law 6567
subst 6564 9 5202 6566 6568
= 1 6563
addS 17 8
law 6571
subst 6570 6562 6559 6572 6568
subst 6561 6562 6534 6569 6573
= 6557 192
refl 6556
law 6576
subst 6575 19 20 689 6577
subst 6558 6559 6534 6574 6578
addS 18 1
law 6580
subst 6555 6556 6534 6579 6581
intro 6582
gen 6583
mp 6537 6553 6584
gen 6585
gen 6586
mp 24 6532 6587
intro 6588
+ 192 5
= 5202 6590
imp 14 6591
all 6592
= 4990 2
ind 14
= 1 4476
refl 2
law 6597
subst 6596 2 1 1555 6598
subst 6036 1 2 6599 4995
mp 6594 6595 6600
= 6160 1
s 13
+ 6 17
= 1 6604
spec 11 1 689
spec 10 5 6606
refl 6590
law 6608
subst 6605 6590 6603 6607 6609
= 6160 192
refl 9
law 6612
subst 6611 8 13 689 6613
subst 6602 6603 6590 6610 6614
subst 5217 9 6590 6615 6207
intro 6616
gen 6617
mp 6593 6601 6618
gen 6619
mp 16 6589 6620
intro 6621
+ 6 192
s 5202
= 6623 6624
imp 10 6625
all 6626
+ 192 0
= 6628 4991
ind 10
+ 6 0
= 6631 1
subst 5156 1 4990 6548 5178
add0 192
law 6634
subst 6632 192 4991 6633 6635
mp 6629 6630 6636
+ 167 6
= 6638 1
s 7
s 5218
= 6641 1
s 9
s 6160
= 6644 192
refl 6643
law 6646
subst 6645 9 5202 6566 6647
= 6641 192
refl 6640
law 6650
subst 6649 7 9 689 6651
subst 6642 6643 6624 6648 6652
addS 6 1
law 6654
subst 6639 6640 6624 6653 6655
intro 6656
gen 6657
mp 6627 6637 6658
gen 6659
mp 12 6622 6660
intro 6661
+ 0 192
= 6663 192
imp 3 6664
all 6665
+ 0 0
= 6667 0
ind 3
add0 0
law 6670
mp 6668 6669 6671
+ 0 6
= 6673 1
s 2
s 4476
= 6676 192
refl 6675
law 6678
subst 6677 2 1 689 6679
addS 0 1
law 6681
subst 6674 6675 192 6680 6682
intro 6683
gen 6684
mp 6666 6672 6685
mp 4 6662 6686"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0)))) ∧ ((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = 0))) → (∃ n1 : Nat, (n0 = (n1 + n1)))))) :=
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
