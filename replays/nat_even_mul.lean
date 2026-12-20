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
* 0 1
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
imp 13 6
= 1 4
imp 15 6
all 16
imp 17 6
imp 14 18
imp 9 19
imp 19 9
imp 21 6
imp 20 22
imp 23 6
all 24
all 25"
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
imp 178 113
all 221
all 222
+ 51 1
= 224 6
imp 225 89
all 226
imp 227 89
all 228
s 51
= 230 0
= 1 5
imp 231 232
= 224 230
imp 234 89
all 235
imp 236 89
= 7 230
imp 238 89
all 239
imp 240 89
* 230 1
+ 242 5
= 243 17
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
imp 237 250
imp 251 89
imp 233 252
imp 253 89
= 1 51
imp 197 255
imp 254 256
all 257
all 258
+ 1 1
= 5 260
imp 261 89
all 262
imp 263 89
= 242 5
imp 265 89
all 266
imp 267 89
imp 264 268
imp 268 264
imp 270 89
imp 269 271
imp 272 89
all 273
= 8 0
imp 275 89
all 276
imp 277 89
imp 278 196
all 279
* 117 1
= 281 17
imp 282 89
all 283
imp 284 89
= 281 18
imp 286 89
all 287
imp 288 89
= 281 5
imp 290 89
all 291
imp 292 89
imp 289 293
imp 285 294
all 295
all 296
all 297
imp 289 285
imp 293 299
all 300
all 301
all 302
+ 17 153
+ 0 281
= 304 305
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
= 70 5
imp 313 89
all 314
imp 315 89
imp 312 316
all 317
all 318
* 132 5
+ 117 320
* 132 1
+ 17 322
= 321 323
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
+ 17 320
+ 117 322
= 331 332
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
imp 330 339
all 340
all 341
all 342
= 224 5
imp 344 89
all 345
imp 346 89
imp 347 202
all 348
s 117
= 7 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 5
= 356 17
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
= 7 117
imp 369 89
all 370
imp 371 89
+ 69 1
= 373 117
imp 374 89
imp 372 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 347 383
all 384
all 385
= 17 0
= 5 0
imp 387 388
= 224 117
imp 390 89
all 391
imp 392 89
= 7 132
imp 394 89
all 395
imp 396 89
* 117 17
+ 398 1
= 399 132
imp 400 89
imp 397 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 393 406
imp 407 89
imp 389 408
imp 409 89
imp 377 410
all 411
all 412
all 413
all 414
imp 388 196
= 224 17
imp 417 89
all 418
imp 419 89
imp 420 380
imp 421 89
imp 416 422
imp 423 89
imp 424 89
all 425
imp 426 89
all 427
all 428
= 7 17
imp 430 89
all 431
imp 432 89
imp 205 433
all 434
all 435
s 132
+ 437 1
v n5
s 439
= 438 440
imp 441 89
all 442
imp 443 89
* 437 5
+ 445 117
= 446 439
* 437 1
+ 448 17
= 449 439
imp 450 209
imp 447 451
imp 444 452
all 453
all 454
all 455
all 456
all 457
all 458
+ 350 1
= 460 439
imp 461 89
all 462
imp 463 89
* 132 117
+ 465 17
= 466 439
imp 467 89
imp 464 468
imp 469 89
= 7 439
imp 471 89
all 472
imp 473 89
+ 320 1
= 475 439
imp 476 89
imp 474 477
imp 478 89
= 117 5
= 17 1
imp 481 89
imp 480 482
imp 483 89
imp 479 484
imp 470 485
all 486
all 487
all 488
all 489
all 490
all 491
= 1 117
imp 387 493
+ 281 5
= 495 132
imp 496 89
all 497
imp 498 89
imp 499 89
imp 372 500
imp 501 89
imp 393 502
imp 503 89
imp 494 504
imp 505 89
imp 506 377
imp 410 507
imp 393 508
all 509
all 510
all 511
all 512
imp 506 374
imp 410 514
all 515
all 516
all 517
all 518
= 1 17
imp 388 520
+ 70 5
= 522 117
imp 523 89
all 524
imp 525 89
imp 526 89
imp 433 527
imp 528 89
imp 420 529
imp 530 89
imp 521 531
imp 532 89
+ 132 281
= 304 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 533 541
all 542
all 543
all 544
imp 377 506
all 546
all 547
all 548
all 549
imp 533 89
all 551
imp 552 89
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 347 559
all 560
all 561
imp 197 113
imp 316 563
all 564
all 565
+ 17 132
* 439 5
+ 567 568
+ 17 117
* 439 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 316 312
all 599
all 600
+ 117 17
+ 602 322
= 321 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 293
imp 293 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 330 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 330 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 372 109
imp 642 643
imp 330 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 281
= 304 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 224 439
imp 701 89
all 702
imp 703 89
= 174 439
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 520
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 474 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 439 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 387 699
+ 281 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 393 766
imp 767 89
imp 758 768
imp 769 89
imp 506 109
imp 770 771
all 772
all 773
all 774
all 775
= 522 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 433 781
imp 782 89
imp 420 783
imp 784 89
imp 416 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 533 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 388 493
= 522 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 433 818
imp 819 89
imp 420 820
imp 821 89
imp 813 822
imp 823 89
imp 824 520
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 254 196
all 832
imp 264 833
imp 833 264
imp 835 89
imp 834 836
imp 837 89
all 838
imp 264 89
imp 254 255
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
+ 151 568
+ 398 571
= 849 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 588 857
all 858
all 859
all 860
all 861
* 17 132
+ 863 568
* 17 117
+ 865 571
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 588 873
all 874
all 875
all 876
all 877
+ 117 735
+ 17 737
= 879 880
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
* 439 117
+ 888 735
+ 151 737
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 887 897
imp 745 898
all 899
all 900
all 901
all 902
all 903
imp 231 520
= 243 117
imp 906 89
all 907
imp 908 89
imp 909 89
imp 241 910
imp 911 89
imp 237 912
imp 913 89
imp 905 914
imp 915 89
imp 916 255
all 917
= 1 69
imp 231 919
= 243 398
imp 921 89
all 922
imp 923 89
imp 924 89
imp 241 925
imp 926 89
imp 237 927
imp 928 89
imp 920 929
imp 930 89
imp 931 255
all 932
imp 842 933
imp 918 934
all 935
all 936
= 17 260
imp 938 89
all 939
imp 940 89
imp 941 89
imp 942 264
= 69 260
imp 944 89
all 945
imp 946 89
imp 943 947
imp 947 943
hyp
imp 947 89
imp 951 933
imp 933 951
imp 953 89
imp 952 954
spec 847 59 950
mp 953 950 950
intro 957
intro 958
mp 955 956 959
intro 960
dne 961
imp 231 493
= 243 132
imp 964 89
all 965
imp 966 89
imp 967 89
imp 241 968
imp 969 89
imp 237 970
imp 971 89
imp 963 972
imp 973 89
imp 974 255
all 975
= 1 153
imp 231 977
= 243 151
imp 979 89
all 980
imp 981 89
imp 982 89
imp 241 983
imp 984 89
imp 237 985
imp 986 89
imp 978 987
imp 988 89
imp 989 255
all 990
imp 842 991
imp 976 992
spec 936 5 950
spec 993 1 994
imp 942 918
imp 918 942
imp 997 89
imp 996 998
spec 847 5 950
mp 996 950 950
intro 1001
intro 1002
mp 999 1000 1003
intro 1004
dne 1005
mp 942 1006 950
mp 918 995 1007
spec 847 1 950
mp 843 950 950
intro 1010
intro 1011
mp 846 1009 1012
intro 1013
dne 1014
mp 840 1015 950
mp 842 1008 1016
mp 933 962 1017
mp 947 1018 950
intro 1019
dne 1020
intro 1021
intro 1022
mp 949 950 1023
spec 273 1 950
mp 269 950 950
intro 1026
intro 1027
mp 272 1025 1028
intro 1029
dne 1030
mp 264 1031 950
= 398 260
imp 1033 89
all 1034
imp 1035 89
= 242 398
imp 1037 89
all 1038
imp 1039 89
imp 1036 1040
imp 1040 1036
imp 1042 89
imp 1041 1043
spec 273 69 950
mp 1042 950 950
intro 1046
intro 1047
mp 1044 1045 1048
intro 1049
dne 1050
* 1 17
* 230 1052
= 1053 69
spec 1038 1052 950
* 5 117
* 230 1056
= 1057 1
* 17 242
* 230 5
* 117 1060
= 1061 281
refl 1059
law 1063
subst 1062 242 5 950 1064
+ 1052 1052
= 1 1061
= 1061 1
* 17 260
+ 5 5
* 117 1070
= 1071 1
+ 70 70
+ 153 153
= 1074 1
+ 1052 70
+ 1056 153
+ 1056 1
= 1077 1078
* 1 117
= 281 1080
spec 66 17 950
spec 1081 1 1082
refl 1076
law 1084
subst 1079 70 1052 1083 1085
+ 1 153
= 1074 1087
refl 1073
law 1089
subst 1088 70 1052 1083 1090
subst 1075 1076 1066 1086 1091
* 117 8
+ 153 281
= 1093 1094
* 132 8
+ 320 322
= 1096 1097
all 1098
spec 74 17 950
spec 1099 1 1100
spec 1095 1 1101
subst 1072 1073 1066 1092 1102
= 1060 1
+ 51 51
* 1105 1
* 1105 5
= 1107 1
+ 55 55
* 51 5
+ 1110 1110
= 1111 1
+ 1 55
+ 5 1110
= 1114 8
spec 56 1 950
refl 1113
law 1117
subst 1115 55 1 1116 1118
+ 1 1110
= 1111 1120
refl 1109
law 1122
subst 1121 55 1 1116 1123
subst 1112 1113 260 1119 1124
= 1106 1109
+ 51 5
* 1127 1
+ 55 59
= 1128 1129
all 1130
spec 80 51 950
spec 1131 51 1132
spec 1126 1 1133
subst 1108 1109 260 1125 1134
= 1060 64
= 1 1105
= 1105 1
+ 51 0
s 1139
= 1140 198
add0 51
law 1142
refl 1140
law 1144
subst 1141 1139 51 1143 1145
addS 51 0
law 1147
subst 1138 1140 230 1146 1148
refl 1105
law 1150
subst 1137 1105 230 1149 1151
refl 242
law 1153
subst 1136 230 1105 1152 1154
subst 1104 1106 260 1135 1155
subst 1062 242 260 1156 1064
subst 1068 1069 1066 1103 1157
subst 1067 1059 1066 1158 1064
* 1105 1052
* 1105 1056
= 1161 1
* 51 1052
+ 1163 1163
* 51 1056
+ 1165 1165
= 1166 1
+ 1052 1163
+ 1056 1165
= 1169 1078
spec 56 1052 950
refl 1168
law 1172
subst 1170 1163 1052 1171 1173
+ 1 1165
= 1166 1175
refl 1164
law 1177
subst 1176 1163 1052 1171 1178
subst 1167 1168 1066 1174 1179
spec 1126 1052 1133
subst 1162 1164 1066 1180 1181
* 1 1056
= 1057 1183
refl 1053
law 1185
subst 1184 230 1105 1152 1186
subst 1058 1160 1066 1182 1187
subst 1058 1066 1059 1159 1188
subst 1058 1059 69 1065 1189
mp 1054 1055 1190
intro 1191
mp 1040 1051 1192
mp 1036 950 1193
intro 1194
gen 1195
mp 267 1032 1196
intro 1197
dne 1198
intro 1199
mp 942 950 950
mp 264 1200 1201
mp 947 950 1202
intro 1203
= 242 17
imp 1205 89
all 1206
imp 1207 89
imp 941 1208
imp 1208 941
imp 1210 89
imp 1209 1211
spec 273 5 950
mp 1209 950 950
intro 1214
intro 1215
mp 1212 1213 1216
intro 1217
dne 1218
mp 941 1219 950
* 230 64
= 1221 69
spec 1038 64 950
* 5 17
* 230 1224
= 1225 1
* 242 5
* 1060 17
= 1228 1052
refl 1227
law 1230
subst 1229 242 17 950 1231
+ 64 64
= 1 1228
= 1228 1
* 260 5
* 1070 1
+ 59 59
= 1237 1238
spec 80 1 950
spec 79 1 1240
spec 1239 5 1241
subst 1229 242 260 1156 1231
subst 1235 1236 1233 1242 1243
subst 1234 1227 1233 1244 1231
* 1105 64
* 1105 1224
= 1247 1
* 51 64
+ 1249 1249
* 51 1224
+ 1251 1251
= 1252 1
+ 64 1249
+ 1224 1251
+ 1224 1
= 1255 1256
spec 56 64 950
refl 1254
law 1259
subst 1257 1249 64 1258 1260
+ 1 1251
= 1252 1262
refl 1250
law 1264
subst 1263 1249 64 1258 1265
subst 1253 1254 1233 1261 1266
spec 1126 64 1133
subst 1248 1250 1233 1267 1268
* 1 1224
= 1225 1270
refl 1221
law 1272
subst 1271 230 1105 1152 1273
subst 1226 1246 1233 1269 1274
subst 1226 1233 1227 1245 1275
subst 1226 1227 69 1232 1276
mp 1222 1223 1277
intro 1278
mp 1040 1051 1279
mp 1036 950 1280
intro 1281
gen 1282
mp 1207 1220 1283
intro 1284
dne 1285
mp 947 950 1286
intro 1287
mp 942 1204 1288
intro 1289
dne 1290
intro 1291
mp 948 1024 1292
intro 1293
gen 1294
gen 1295
intro 1296
+ 230 1
= 1298 230
imp 1299 89
all 1300
imp 1301 89
+ 398 1060
+ 51 242
= 1303 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
+ 465 69
+ 51 70
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1298 5
imp 1321 89
all 1322
imp 1323 89
= 1 398
imp 388 1325
= 522 465
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 433 1331
imp 1332 89
imp 420 1333
imp 1334 89
imp 1326 1335
imp 1336 89
imp 1337 255
all 1338
imp 1324 1339
imp 1320 1340
* 439 132
+ 1342 69
= 1343 805
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
= 1 465
imp 388 1351
= 522 1342
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 433 1357
imp 1358 89
imp 420 1359
imp 1360 89
imp 1352 1361
imp 1362 89
imp 1363 520
all 1364
imp 191 1365
imp 1350 1366
all 1367
spec 830 59 950
spec 1368 51 1369
spec 1341 230 1370
+ 465 1060
+ 17 242
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
* 51 51
spec 56 51 950
+ 17 1060
+ 1381 242
= 1383 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
refl 59
law 1392
= 1383 1304
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
+ 117 1060
= 1401 1304
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
+ 132 1060
= 1409 1304
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 1401 1373
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
* 51 17
+ 1424 242
= 1372 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1423 1432
imp 1416 1433
+ 439 1060
= 1435 1304
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
+ 888 1060
= 1443 1425
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1423 1450
imp 1442 1451
all 1452
+ 734 1060
+ 132 242
= 1454 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 734 117
+ 1463 1060
+ 151 242
= 1464 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1423 1472
imp 1462 1473
all 1474
all 1475
= 1435 1455
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 1443 1465
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1423 1490
imp 1483 1491
all 1492
all 1493
all 1494
spec 903 230 950
spec 1495 5 1496
spec 1476 51 1497
spec 1453 1 1498
spec 1434 51 1499
imp 916 89
all 1501
imp 824 89
all 1503
imp 1504 89
spec 554 5 950
spec 1505 230 1506
= 1435 1373
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
spec 975 1 950
mp 916 1515 950
= 1383 1455
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
+ 117 242
= 1383 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1423 1531
all 1532
spec 342 230 950
spec 1533 1 1534
spec 1532 17 1535
+ 439 242
= 1383 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 974 1544
= 1 132
imp 388 1546
= 522 439
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 433 1552
imp 1553 89
imp 420 1554
imp 1555 89
imp 1547 1556
imp 1557 89
+ 734 281
= 304 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1558 1566
all 1567
spec 544 17 950
spec 1568 230 1569
spec 1545 1 1570
mp 916 1571 950
mp 1523 1536 1572
subst 1514 1 51 1516 1573
mp 1416 950 1574
intro 1575
gen 1576
mp 1502 1507 1577
intro 1578
dne 1579
mp 1408 1500 1580
imp 254 89
all 1582
spec 554 1 950
spec 553 230 1584
= 1409 1373
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
spec 917 1 950
mp 254 1593 950
spec 1532 5 1535
imp 916 1523
+ 439 281
= 304 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 824 1604
all 1605
spec 544 5 950
spec 1606 230 1607
spec 1596 1 1608
mp 254 1609 950
mp 1531 1595 1610
subst 1592 1 51 1594 1611
mp 1408 950 1612
intro 1613
gen 1614
mp 1583 1585 1615
intro 1616
dne 1617
mp 1400 1581 1618
subst 1391 59 59 1393 1619
subst 1380 1381 51 1382 1620
mp 1311 1371 1621
+ 230 0
= 1623 230
spec 1300 0 950
= 1623 1
= 1 230
refl 230
law 1628
subst 1627 230 1105 1152 1629
+ 1105 0
add0 1105
law 1632
+ 1 0
= 1623 1634
refl 1623
law 1636
subst 1635 230 1105 1152 1637
subst 1626 1631 1105 1633 1638
subst 1626 1105 230 1630 1639
mp 1624 1625 1640
intro 1641
mp 1302 1622 1642
intro 1643
intro 1644
gen 1645
gen 1646
mp 937 1297 1647
intro 1648
+ 465 735
= 1650 890
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
+ 465 737
= 889 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
* 734 132
v n7
* 1667 5
+ 1666 1668
* 1667 1
+ 1342 1670
= 1669 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
+ 1342 1668
+ 17 1670
= 1679 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 1669 1680
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1687 1694
imp 1678 1695
* 1667 439
v n8
* 1698 5
+ 1697 1699
* 1698 1
+ 117 1701
= 1700 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
+ 117 1699
+ 17 1701
= 1710 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
= 1700 1711
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1718 1725
imp 1709 1726
all 1727
v n9
* 1729 5
+ 132 1730
* 1729 1
+ 117 1732
= 1731 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
+ 117 1730
+ 17 1732
= 1741 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 1731 1742
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1749 1756
imp 1740 1757
all 1758
all 1759
spec 669 132 950
spec 1760 153 1761
spec 1728 69 1762
spec 1696 70 1763
+ 734 1668
+ 439 1670
= 1765 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
* 734 17
+ 1774 1668
* 439 17
+ 1776 1670
= 1775 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1773 1784
+ 1667 1699
= 1786 1702
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
* 1667 17
+ 1794 1699
+ 398 1701
= 1795 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1793 1803
all 1804
+ 151 1730
+ 398 1732
= 1806 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1740 1814
all 1815
all 1816
spec 861 132 950
spec 1817 117 1818
spec 1805 17 1819
spec 1785 5 1820
mp 745 1821 950
mp 1665 1764 1822
+ 132 1668
+ 117 1670
= 1824 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
+ 863 1668
+ 865 1670
= 1833 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1832 1841
+ 439 1699
= 1843 1702
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 17 439
+ 1851 1699
+ 865 1701
= 1852 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1850 1860
all 1861
+ 863 1730
+ 865 1732
= 1863 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1740 1871
all 1872
all 1873
spec 877 132 950
spec 1874 5 1875
spec 1862 1 1876
spec 1842 17 1877
mp 887 1878 950
mp 1657 1823 1879
intro 1880
intro 1881
gen 1882
gen 1883
gen 1884
gen 1885
gen 1886
mp 904 1649 1887
intro 1888
* 117 439
+ 1890 735
* 117 132
+ 1892 737
= 1891 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
* 132 734
+ 1901 1668
* 132 439
+ 1903 1670
= 1902 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
* 734 398
+ 1890 1912
= 1913 1893
imp 1914 89
all 1915
imp 1916 89
spec 1909 69 950
* 439 69
+ 863 1919
* 439 70
+ 865 1921
= 1920 1922
spec 1915 70 950
= 1913 1
* 17 580
+ 439 1774
* 117 1927
= 1928 1
* 17 581
+ 132 735
* 117 1931
= 1932 1
* 1 1851
+ 1934 865
* 734 153
+ 1892 1936
= 1 1937
= 1937 1
+ 865 1934
+ 1892 1
+ 1 1892
= 1941 1942
spec 15 865 950
spec 1943 1934 1944
= 1937 1941
= 1936 1
* 439 1052
* 734 1056
= 1949 1
* 1 1776
* 5 1463
= 1952 59
* 1 734
= 737 1954
spec 66 439 950
spec 1955 17 1956
refl 1951
law 1958
subst 1953 1776 1851 1957 1959
* 1 439
* 1961 17
* 5 734
* 1963 1
* 5 737
= 1964 1965
spec 86 1 950
spec 85 439 1967
spec 1966 17 1968
* 571 17
* 735 117
= 1971 1080
spec 1955 1 1956
refl 1970
law 1974
subst 1972 571 1961 1973 1975
= 1 1971
* 735 1
* 734 59
= 1978 1979
* 1668 1
* 1667 59
= 1981 1982
all 1983
spec 86 439 950
spec 1984 1 1985
spec 1980 17 1986
subst 1977 1970 1948 1987 1975
subst 1950 1970 1962 1976 1988
subst 1950 1962 1951 1969 1989
subst 1950 1951 1934 1960 1990
= 1936 737
refl 1921
law 1993
subst 1992 70 1052 1083 1994
subst 1947 1948 1934 1991 1995
refl 1922
law 1997
subst 1946 1921 1934 1996 1998
subst 1939 1940 1935 1945 1999
subst 1938 1922 1935 2000 1998
+ 1961 117
* 17 2002
+ 1963 132
* 117 2004
= 2005 1
* 17 1961
+ 2007 865
* 117 1963
+ 2009 1892
= 2010 1942
= 2009 1
* 1052 439
* 1056 1
* 5 281
= 2014 2015
spec 85 17 1967
spec 2016 439 2017
* 70 439
* 153 734
= 2020 1954
refl 2019
law 2022
subst 2021 70 1052 1083 2023
= 1 2020
* 153 1
* 117 59
= 2026 2027
* 320 1
* 132 59
= 2029 2030
all 2031
spec 86 17 950
spec 2032 1 2033
spec 2028 439 2034
subst 2025 2019 2007 2035 2023
subst 2012 2019 2013 2024 2036
subst 2012 2013 1934 2018 2037
refl 2008
law 2039
subst 2011 2007 1934 2038 2040
+ 1963 1
* 117 2042
+ 2009 281
= 2043 2044
spec 1099 1961 1100
spec 2045 117 2046
subst 2006 2008 1935 2041 2047
= 1932 281
= 1931 1
+ 117 1961
+ 1 132
= 133 2052
spec 15 117 950
spec 2053 1961 2054
= 1931 133
refl 581
law 2057
subst 2056 571 1961 1973 2058
subst 2050 2051 2002 2055 2059
refl 1930
law 2061
subst 2049 581 2002 2060 2062
subst 1933 2003 1935 2048 2063
subst 1933 1935 1922 2001 2064
= 1928 281
refl 1926
law 2067
subst 2066 580 581 950 2068
subst 1929 1930 1922 2065 2069
* 5 1851
+ 2071 863
= 1 1928
* 5 439
+ 2074 132
* 17 2075
* 17 734
+ 2077 439
* 117 2078
= 2079 1
* 17 2074
+ 2081 863
* 117 2077
+ 2083 1890
+ 1 1890
= 2084 2085
= 2083 1
* 1224 439
* 865 1
* 17 281
= 2089 2090
all 2028
spec 86 5 950
spec 2092 17 2093
spec 2091 439 2094
* 69 439
* 398 734
= 2097 1954
spec 1081 5 1082
refl 2096
law 2100
subst 2098 69 1224 2099 2101
= 1 2097
* 398 1
* 117 70
= 2104 2105
spec 2032 5 2033
spec 2106 439 2107
subst 2103 2096 2081 2108 2101
subst 2087 2096 2088 2102 2109
subst 2087 2088 2071 2095 2110
refl 2082
law 2112
subst 2086 2081 2071 2111 2113
+ 2077 1
* 117 2115
+ 2083 281
= 2116 2117
spec 1099 2074 1100
spec 2118 132 2119
subst 2080 2082 2072 2114 2120
= 1927 1
+ 132 2074
+ 439 1
+ 1 439
= 2124 2125
spec 15 132 950
spec 2126 2074 2127
= 1927 2124
spec 1955 5 1956
refl 580
law 2131
subst 2129 568 2074 2130 2132
subst 2122 2123 2075 2128 2133
subst 2066 580 2075 2134 2068
subst 1929 2076 2072 2121 2135
subst 2073 1926 2072 2136 2068
+ 863 2071
+ 1890 1
= 2139 2085
spec 15 863 950
spec 2140 2071 2141
= 1913 2139
= 1912 1
* 439 1224
* 734 865
= 2146 1
* 5 1776
* 17 1463
= 2149 70
refl 2148
law 2151
subst 2150 1776 1851 1957 2152
* 2074 17
* 2077 1
* 17 737
= 2155 2156
spec 2092 439 2093
spec 2157 17 2158
* 568 17
* 1774 117
= 2161 1080
refl 2160
law 2163
subst 2162 568 2074 2130 2164
= 1 2161
* 1774 1
* 734 70
= 2167 2168
spec 1984 5 1985
spec 2169 17 2170
subst 2166 2160 2145 2171 2164
subst 2147 2160 2154 2165 2172
subst 2147 2154 2148 2159 2173
subst 2147 2148 2071 2153 2174
= 1912 737
refl 1919
law 2177
subst 2176 69 1224 2099 2178
subst 2144 2145 2071 2175 2179
refl 1920
law 2181
subst 2143 1919 2071 2180 2182
subst 1925 2138 2072 2142 2183
subst 1925 2072 1926 2137 2184
subst 1925 1926 1922 2070 2185
mp 1923 1924 2186
intro 2187
mp 1917 1918 2188
intro 2189
mp 1911 950 2190
intro 2191
gen 2192
mp 584 950 2193
intro 2194
dne 2195
mp 1900 950 2196
intro 2197
gen 2198
mp 587 950 2199
intro 2200
dne 2201
intro 2202
gen 2203
gen 2204
gen 2205
gen 2206
mp 878 1889 2207
intro 2208
+ 888 1912
= 2210 1658
imp 2211 89
all 2212
imp 2213 89
spec 1676 69 950
+ 151 1919
+ 398 1921
= 2216 2217
spec 2212 70 950
= 2210 1
* 580 17
* 1927 117
= 2222 1
* 581 17
* 1931 117
= 2225 1
+ 465 1936
= 1 2227
= 2227 1
+ 1 1936
= 2227 2230
* 1 132
= 322 2232
spec 66 117 950
spec 2233 17 2234
refl 2217
law 2236
subst 2231 398 865 2235 2237
subst 2229 1922 1940 1999 2238
subst 2229 1940 1935 1945 2239
subst 2228 2217 1935 2240 2237
* 2002 17
* 2004 117
= 2243 1
+ 1962 398
* 1963 117
+ 2246 465
= 2247 1
+ 1934 398
* 117 734
* 5 2250
+ 2251 465
+ 2251 1
= 2252 2253
refl 2249
law 2255
subst 2254 398 865 2235 2256
+ 1 465
= 2247 2258
= 2246 1
subst 2260 1951 1934 1960 1969
refl 2245
law 2262
subst 2259 1962 1934 2261 2263
subst 2248 2249 1935 2257 2264
* 2004 1
+ 1964 322
= 2266 2267
* 17 1667
+ 2269 5
* 2270 1
* 2269 1
+ 2272 59
= 2271 2273
all 2274
spec 80 1961 950
spec 2275 117 2276
spec 2268 17 2277
subst 2244 2245 1935 2265 2278
= 2225 1080
refl 2224
law 2281
subst 2280 581 2002 2060 2282
subst 2226 2242 1935 2279 2283
subst 2226 1935 2217 2241 2284
= 2222 1080
refl 2221
law 2287
subst 2286 580 581 950 2288
subst 2223 2224 2217 2285 2289
= 1 2222
* 2075 17
* 2078 117
= 2293 1
+ 2154 151
* 2077 117
+ 2296 888
= 2297 1
+ 2071 151
* 17 2250
+ 2300 888
+ 2300 1
= 2301 2302
= 571 1961
spec 66 132 950
spec 2304 17 2305
refl 2299
law 2307
subst 2303 151 863 2306 2308
+ 1 888
= 2297 2310
= 2296 1
subst 2312 2148 2071 2153 2159
refl 2295
law 2314
subst 2311 2154 2071 2313 2315
subst 2298 2299 2072 2309 2316
* 2078 1
+ 2155 571
= 2318 2319
* 117 1667
+ 2321 5
* 2322 1
* 2321 1
+ 2324 59
= 2323 2325
all 2326
spec 80 2074 950
spec 2327 132 2328
spec 2320 17 2329
subst 2294 2295 2072 2317 2330
subst 2286 580 2075 2134 2288
subst 2223 2292 2072 2331 2332
subst 2291 2221 2072 2333 2288
+ 1 1912
= 2210 2335
refl 2216
law 2337
subst 2336 151 863 2306 2338
subst 2220 1920 2138 2183 2339
subst 2220 2138 2072 2142 2340
subst 2220 2072 2221 2334 2341
subst 2220 2221 2217 2290 2342
mp 2218 2219 2343
intro 2344
mp 2214 2215 2345
intro 2346
mp 1678 950 2347
intro 2348
gen 2349
mp 584 950 2350
intro 2351
dne 2352
mp 1665 950 2353
intro 2354
gen 2355
mp 587 950 2356
intro 2357
dne 2358
intro 2359
gen 2360
gen 2361
gen 2362
gen 2363
mp 862 2209 2364
intro 2365
imp 916 256
spec 258 5 950
spec 2367 1 2368
mp 254 2369 950
mp 1210 950 950
intro 2371
intro 2372
mp 1212 1213 2373
intro 2374
dne 2375
imp 196 1208
imp 1208 196
imp 2378 89
imp 2377 2379
= 242 117
imp 2381 89
all 2382
imp 2383 89
imp 196 2384
imp 2384 196
imp 2386 89
imp 2385 2387
imp 2388 89
imp 916 2389
= 70 132
imp 2391 89
all 2392
imp 2393 89
imp 196 2394
imp 2394 196
imp 2396 89
imp 2395 2397
imp 2398 89
imp 824 2399
all 2400
spec 802 5 950
spec 2401 230 2402
spec 2390 1 2403
mp 254 2404 950
mp 2377 950 950
intro 2406
intro 2407
mp 2380 2405 2408
intro 2409
dne 2410
mp 196 2411 950
mp 1208 2376 2412
mp 941 950 2413
intro 2414
mp 197 2370 2415
intro 2416
gen 2417
intro 2418
mp 843 950 2419
= 0 51
= 224 51
imp 2422 89
all 2423
imp 2424 89
= 0 1
imp 2426 89
imp 347 2427
spec 194 0 950
spec 2428 51 2429
spec 228 0 950
mp 2425 2430 2431
imp 916 196
all 2433
imp 941 2434
imp 2434 941
imp 2436 89
imp 2435 2437
spec 838 5 950
mp 2435 950 950
intro 2440
intro 2441
mp 2438 2439 2442
intro 2443
dne 2444
mp 941 2445 950
spec 2433 1 2446
mp 254 2447 950
refl 1
law 2449
subst 232 1 0 2448 2450
subst 2426 1 51 1594 2451
mp 2421 2432 2452
mp 89 950 2453
intro 2454
gen 2455
mp 1583 1585 2456
intro 2457
dne 2458
intro 2459
intro 2460
mp 844 2420 2461
intro 2462
gen 2463
mp 848 2366 2464
intro 2465
+ 0 242
= 1383 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
+ 117 69
+ 0 70
= 2475 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 533 196
all 2484
imp 347 2485
imp 2483 2486
spec 830 1 950
spec 829 0 2488
spec 2487 230 2489
imp 268 2474
spec 600 230 950
spec 2491 1 2492
mp 268 2493 1032
mp 2474 2490 2494
= 1105 230
spec 235 51 950
mp 2496 2497 1630
intro 2498
mp 237 2495 2499
intro 2500
mp 834 950 2501
mp 270 950 950
intro 2503
intro 2504
mp 272 1025 2505
intro 2506
dne 2507
imp 2474 268
spec 318 230 950
spec 2509 1 2510
= 1401 2467
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
spec 2433 1 950
mp 254 2519 950
subst 1592 1 0 2520 1611
mp 2518 950 2521
intro 2522
gen 2523
mp 1583 1585 2524
intro 2525
dne 2526
mp 2474 2511 2527
mp 268 2508 2528
intro 2529
mp 835 2502 2530
intro 2531
gen 2532
mp 839 2466 2533
intro 2534
= 460 17
imp 2536 89
all 2537
imp 2538 89
= 174 132
imp 2540 89
all 2541
imp 2542 89
imp 397 109
imp 2543 2544
imp 657 2545
all 2546
spec 647 5 950
spec 2547 1 2548
spec 645 17 2549
+ 439 153
= 2551 534
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
+ 734 322
= 321 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
+ 734 320
= 2567 323
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 330
imp 2566 2575
+ 117 737
= 1931 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 1931 880
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 887 2591
imp 2584 2592
all 2593
all 2594
spec 669 5 950
spec 2595 1 2596
spec 667 117 2597
spec 2576 17 2598
imp 387 1546
= 495 439
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 372 2605
imp 2606 89
imp 393 2607
imp 2608 89
imp 2600 2609
imp 2610 89
= 331 2559
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2611 2618
= 1 439
imp 388 2620
= 522 734
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 433 2626
imp 2627 89
imp 420 2628
imp 2629 89
imp 2621 2630
imp 2631 89
+ 1667 281
= 304 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2632 2640
all 2641
spec 544 117 950
spec 2642 5 2643
spec 2619 1 2644
mp 824 2645 950
mp 1604 2599 2646
mp 2558 2647 950
mp 541 2550 2648
mp 821 950 950
intro 2650
intro 2651
mp 823 950 2652
intro 2653
dne 2654
= 224 350
imp 2656 89
all 2657
imp 2658 89
= 224 437
imp 2660 89
all 2661
imp 2662 89
= 438 5
imp 2664 89
all 2665
imp 2666 89
imp 2667 347
imp 2663 2668
imp 113 347
imp 420 2670
all 2671
spec 130 51 950
spec 2672 173 2673
spec 2669 5 2674
= 2 117
imp 2676 89
all 2677
imp 2678 89
imp 102 228
spec 180 0 950
spec 2680 17 2681
spec 102 17 950
mp 2679 2682 2683
mp 2659 2675 2684
mp 2539 2685 950
mp 420 2655 2686
mp 433 950 950
intro 2688
intro 2689
mp 819 2687 2690
intro 2691
dne 2692
mp 433 2649 2693
mp 2539 2694 950
intro 2695
gen 2696
intro 2697
intro 2698
gen 2699
gen 2700
gen 2701
mp 831 2535 2702
intro 2703
+ 132 153
= 2705 305
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
+ 0 322
= 331 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 293
spec 318 5 950
spec 2721 17 2722
+ 439 320
= 2724 323
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
+ 17 568
= 2732 581
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 657 2739
all 2740
spec 342 5 950
spec 2741 1 2742
spec 340 17 2743
+ 439 322
= 331 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 506 2752
spec 1568 5 1569
spec 2753 1 2754
mp 533 2755 950
mp 541 2744 2756
subst 2731 1 0 950 2757
mp 2712 2723 2758
intro 2759
mp 795 950 2760
imp 387 196
= 495 0
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 372 2767
imp 2768 89
imp 393 2769
imp 2770 89
imp 2762 2771
imp 2772 89
imp 2773 89
all 2774
imp 787 89
all 2776
imp 2777 89
spec 554 0 950
spec 2778 5 2779
= 117 0
imp 2781 196
= 224 132
imp 2783 89
all 2784
imp 2785 89
+ 322 5
= 2787 0
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 397 2792
imp 2793 89
imp 2786 2794
imp 2795 89
imp 2782 2796
imp 2797 89
imp 2798 196
spec 789 17 950
spec 2799 1 2800
mp 2773 2801 950
= 2724 2713
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 109
imp 109 2809
imp 2811 89
imp 2810 2812
= 17 132
imp 2781 2814
= 460 132
imp 2816 89
all 2817
imp 2818 89
+ 322 117
= 2820 439
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 2786 2827
imp 2828 89
imp 2815 2829
imp 2830 89
+ 734 568
+ 0 571
= 2832 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 481
imp 481 2840
imp 2842 89
imp 2841 2843
imp 2844 89
imp 2798 2845
imp 2831 2846
= 5 439
imp 698 2848
= 709 734
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 708 2854
imp 2855 89
imp 704 2856
imp 2857 89
imp 2849 2858
imp 2859 89
imp 698 196
= 722 0
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 474 2866
imp 2867 89
imp 704 2868
imp 2869 89
imp 2861 2870
imp 2871 89
+ 1667 735
+ 0 737
= 2873 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 109
imp 109 2881
imp 2883 89
imp 2882 2884
imp 2885 89
imp 2872 2886
imp 2860 2887
all 2888
= 439 0
= 5 734
imp 2890 2891
= 224 734
imp 2893 89
all 2894
imp 2895 89
= 174 734
imp 2897 89
all 2898
imp 2899 89
+ 737 17
= 2901 1667
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
imp 2896 2908
imp 2909 89
imp 2892 2910
imp 2911 89
imp 2890 520
= 7 734
imp 2914 89
all 2915
imp 2916 89
+ 737 5
= 2918 117
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 2896 2925
imp 2926 89
imp 2913 2927
imp 2928 89
+ 1698 1668
+ 132 1670
= 2930 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 109
imp 109 2938
imp 2940 89
imp 2939 2941
imp 2942 89
imp 2929 2943
imp 2912 2944
all 2945
all 2946
= 734 0
imp 2948 699
= 224 1667
imp 2950 89
all 2951
imp 2952 89
= 174 1667
imp 2954 89
all 2955
imp 2956 89
+ 1670 17
= 2958 132
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2953 2965
imp 2966 89
imp 2949 2967
imp 2968 89
imp 2948 520
= 7 1667
imp 2971 89
all 2972
imp 2973 89
+ 1670 5
= 2975 117
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2953 2982
imp 2983 89
imp 2970 2984
imp 2985 89
+ 132 1701
= 1843 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 109
imp 109 2994
imp 2996 89
imp 2995 2997
imp 2998 89
imp 2986 2999
imp 2969 3000
all 3001
all 3002
all 3003
spec 756 17 950
spec 3004 117 3005
spec 2947 0 3006
spec 2889 5 3007
spec 2847 1 3008
mp 770 3009 950
mp 2773 3010 950
mp 2810 950 950
intro 3012
intro 3013
mp 2813 3011 3014
intro 3015
dne 3016
= 281 132
imp 3018 89
all 3019
imp 3020 89
= 322 5
imp 3022 89
all 3023
imp 3024 89
= 2732 2833
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3025 3032
spec 600 17 950
spec 3033 117 3034
mp 3021 3035 950
mp 2809 3017 3036
subst 481 1 0 2802 3037
mp 388 950 3038
intro 3039
gen 3040
mp 2775 2780 3041
intro 3042
dne 3043
intro 3044
mp 796 2761 3045
intro 3046
intro 3047
gen 3048
gen 3049
gen 3050
mp 803 2704 3051
intro 3052
= 0 0
imp 388 3054
+ 70 0
= 3056 0
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 420 3061
imp 3062 89
imp 420 3063
imp 3064 89
imp 3055 3065
imp 3066 89
= 759 0
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 642 3072
imp 3073 89
imp 393 3074
imp 3075 89
imp 389 3076
imp 3077 89
imp 2773 109
imp 3078 3079
imp 2781 388
+ 322 17
= 3082 0
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 2543 3087
imp 3088 89
imp 2786 3089
imp 3090 89
imp 3081 3091
imp 3092 89
imp 2798 109
imp 3093 3094
all 3095
all 3080
all 3097
spec 775 0 950
spec 3098 5 3099
spec 3096 1 3100
spec 3080 0 3101
mp 787 3102 950
refl 0
law 3104
intro 3105
mp 3055 950 3106
mp 420 950 950
* 5 0
+ 3109 0
= 3110 0
spec 3058 0 950
* 17 0
+ 3113 0
= 3114 1
+ 0 0
add0 0
law 3117
= 3114 1634
mul0 5
law 3120
refl 3110
law 3122
subst 3119 3109 0 3121 3123
subst 3115 3116 0 3118 3124
mp 3111 3112 3125
intro 3126
mp 3060 3108 3127
intro 3128
intro 3129
mp 3064 3107 3130
intro 3131
mp 3067 3103 3132
intro 3133
gen 3134
gen 3135
mp 790 3053 3136
intro 3137
imp 387 89
imp 2819 761
imp 3140 89
= 3082 439
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 2543 3146
imp 3147 89
= 117 17
imp 464 3143
imp 3150 89
imp 3149 89
imp 109 3152
= 438 439
imp 3154 89
all 3155
imp 3156 89
+ 320 117
= 3158 439
imp 3159 89
imp 3157 3160
imp 3161 89
+ 440 1
= 3163 734
imp 3164 89
all 3165
imp 3166 89
+ 1776 132
= 3168 734
imp 3169 89
imp 3167 3170
imp 3171 89
+ 568 1
= 3173 734
imp 3174 89
imp 2917 3175
imp 3176 89
= 132 1
imp 3178 89
imp 37 3179
imp 3180 89
imp 3177 3181
imp 3172 3182
s 734
+ 3184 1
= 3185 1667
imp 3186 89
all 3187
imp 3188 89
+ 1463 439
= 3190 1667
imp 3191 89
imp 3189 3192
imp 3193 89
+ 735 1
= 3195 1667
imp 3196 89
imp 2974 3197
imp 3198 89
= 439 1
imp 3200 89
imp 480 3201
imp 3202 89
imp 3199 3203
imp 3194 3204
all 3205
= 460 1698
imp 3207 89
all 3208
imp 3209 89
* 1667 132
+ 3211 17
= 3212 1698
imp 3213 89
imp 3210 3214
imp 3215 89
= 7 1698
imp 3217 89
all 3218
imp 3219 89
+ 1668 1
= 3221 1698
imp 3222 89
imp 3220 3223
imp 3224 89
= 132 5
imp 3226 482
imp 3227 89
imp 3225 3228
imp 3216 3229
all 3230
all 3231
= 460 1729
imp 3233 89
all 3234
imp 3235 89
* 1698 117
+ 3237 17
= 3238 1729
imp 3239 89
imp 3236 3240
imp 3241 89
= 7 1729
imp 3243 89
all 3244
imp 3245 89
+ 1699 1
= 3247 1729
imp 3248 89
imp 3246 3249
imp 3250 89
imp 3251 484
imp 3242 3252
all 3253
all 3254
all 3255
v n10
= 466 3257
imp 3258 89
imp 464 3259
imp 3260 89
= 475 3257
imp 3262 89
imp 474 3263
imp 3264 89
imp 3265 484
imp 3261 3266
all 3267
all 3268
all 3269
all 3270
spec 491 439 950
spec 3271 132 3272
spec 3256 5 3273
spec 3232 117 3274
spec 3206 1 3275
spec 3183 17 3276
mp 3162 3277 950
mp 3151 3278 950
mp 3149 950 950
intro 3280
intro 3281
mp 3153 3279 3282
intro 3283
dne 3284
intro 3285
mp 464 950 950
mp 3142 3287 950
intro 3288
mp 3151 3286 3289
mp 3149 950 3290
intro 3291
gen 3292
mp 3144 950 3293
intro 3294
dne 3295
intro 3296
mp 3145 950 950
intro 3298
intro 3299
mp 3147 950 3300
intro 3301
dne 3302
mp 3145 3297 3303
intro 3304
mp 2543 950 950
intro 3306
intro 3307
mp 3147 950 3308
intro 3309
dne 3310
mp 2543 3305 3311
intro 3312
= 5 132
imp 2781 3314
imp 2786 3148
imp 3316 89
imp 3315 3317
mp 3316 950 950
intro 3319
intro 3320
mp 3318 950 3321
intro 3322
dne 3323
= 0 117
imp 3325 89
= 2 132
imp 3327 89
all 3328
imp 3329 89
imp 2427 347
imp 102 3331
spec 215 0 950
spec 3332 117 3333
spec 102 117 950
mp 3330 3334 3335
subst 196 0 117 950 3105
mp 2781 950 3337
intro 3338
mp 3326 3336 3339
mp 2786 3324 3340
mp 3148 3313 3341
intro 3342
mp 2819 950 950
mp 760 3344 950
intro 3345
mp 3141 3343 3346
mp 37 950 3347
intro 3348
gen 3349
mp 762 950 3350
intro 3351
dne 3352
intro 3353
mp 763 950 950
intro 3355
intro 3356
mp 765 950 3357
intro 3358
dne 3359
mp 763 3354 3360
intro 3361
mp 642 950 950
intro 3363
intro 3364
mp 765 950 3365
intro 3366
dne 3367
mp 642 3362 3368
intro 3369
mp 767 950 950
intro 3371
intro 3372
mp 769 950 3373
intro 3374
dne 3375
= 0 17
imp 3377 89
spec 3332 17 3333
mp 2679 3379 2683
subst 196 0 17 950 3105
mp 387 950 3381
intro 3382
mp 3378 3380 3383
mp 393 3376 3384
mp 766 3370 3385
mp 109 950 3386
intro 3387
mp 494 950 950
intro 3389
intro 3390
mp 505 950 3391
intro 3392
dne 3393
mp 387 3394 950
subst 232 1 117 3395 2450
mp 758 950 950
intro 3397
intro 3398
mp 769 950 3399
intro 3400
dne 3401
mp 387 3402 950
subst 481 117 1 3396 3403
mp 109 950 3404
intro 3405
mp 3139 3388 3406
intro 3407
dne 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
gen 3414
mp 776 3138 3415
intro 3416
imp 698 89
= 1824 1680
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 460 734
imp 3426 89
all 3427
imp 3428 89
imp 2917 481
imp 3429 3430
imp 3425 3431
imp 2974 109
imp 2957 3433
imp 1718 3434
all 3435
spec 647 132 950
spec 3436 5 3437
spec 3432 1 3438
= 736 880
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
+ 439 737
= 879 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
+ 734 1670
= 1824 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
= 1765 1680
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 3425
imp 3462 3470
= 1843 1711
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 1718 3478
imp 1850 3479
all 3480
spec 1760 5 1761
spec 3481 117 3482
spec 3471 1 3483
imp 2890 1546
= 2918 439
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 2917 3490
imp 3491 89
imp 2896 3492
imp 3493 89
imp 3485 3494
imp 3495 89
+ 17 1668
= 3497 3455
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3496 3504
spec 2642 132 2643
spec 3505 5 3506
mp 720 3507 950
mp 3454 3484 3508
+ 439 1668
= 3510 1680
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 3469
imp 1773 3518
= 1786 1711
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 1718 3526
imp 1793 3527
all 3528
spec 1760 117 1761
spec 3529 17 3530
spec 3519 1 3531
mp 745 3532 950
+ 17 735
= 3534 738
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
+ 117 1668
= 3542 1680
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
= 3497 1825
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3549 3556
+ 17 1699
= 3558 1702
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 1718 3565
all 3566
spec 342 132 950
spec 3567 1 3568
spec 3557 17 3569
imp 2890 493
= 2918 132
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 2917 3576
imp 3577 89
imp 2896 3578
imp 3579 89
imp 3571 3580
imp 3581 89
= 3497 1766
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3582 3589
spec 1568 132 1569
spec 3590 1 3591
mp 733 3592 950
mp 3541 3570 3593
mp 2591 3533 3594
mp 3446 3509 3595
mp 887 3439 3596
mp 717 950 950
intro 3598
intro 3599
mp 719 950 3600
intro 3601
dne 3602
= 0 132
imp 3604 89
= 2 439
imp 3606 89
all 3607
imp 3608 89
spec 3332 132 3333
spec 102 132 950
mp 3609 3610 3611
subst 196 0 132 950 3105
mp 698 950 3613
intro 3614
mp 3605 3612 3615
mp 704 3603 3616
mp 708 950 950
intro 3618
intro 3619
mp 715 3617 3620
intro 3621
dne 3622
mp 708 3597 3623
mp 730 950 950
intro 3625
intro 3626
mp 732 950 3627
intro 3628
dne 3629
mp 704 3630 3616
mp 474 950 950
intro 3632
intro 3633
mp 728 3631 3634
intro 3635
dne 3636
mp 474 3624 3637
mp 109 950 3638
intro 3639
mp 721 950 950
intro 3641
intro 3642
mp 732 950 3643
intro 3644
dne 3645
mp 698 3646 950
subst 232 1 17 3647 2450
+ 439 681
+ 132 48
= 3649 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 3149
imp 3149 3657
imp 3659 89
imp 3658 3660
+ 734 681
= 3662 683
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 3178
imp 3178 3669
imp 3671 89
imp 3670 3672
imp 3673 89
spec 696 117 950
spec 3674 17 3675
mp 3658 950 950
intro 3677
intro 3678
mp 3661 3676 3679
intro 3680
dne 3681
+ 734 69
+ 439 70
= 3683 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
subst 3691 132 0 950 950
mp 3657 3682 3692
subst 3178 17 1 3648 3693
mp 700 950 950
intro 3695
intro 3696
mp 719 950 3697
intro 3698
dne 3699
mp 698 3700 950
subst 481 117 1 3694 3701
mp 109 950 3702
intro 3703
mp 3418 3640 3704
intro 3705
dne 3706
intro 3707
mp 746 950 3708
= 879 738
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 736 2577
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
= 1765 2931
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3425 3469
imp 3730 3731
spec 3529 5 3530
spec 3732 17 3733
= 3497 2931
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3425 3741
spec 3567 5 3568
spec 3742 117 3743
mp 3454 3744 3508
mp 3723 3734 3745
refl 5
law 3747
subst 520 5 1 950 3748
subst 3589 1 5 3749 3593
mp 3716 3746 3750
intro 3751
mp 747 3709 3752
intro 3753
intro 3754
intro 3755
gen 3756
gen 3757
gen 3758
gen 3759
gen 3760
mp 757 3417 3761
intro 3762
* 0 17
+ 132 3764
= 3765 1
= 682 1
+ 17 0
add0 17
law 3769
= 682 118
spec 49 1 950
refl 683
law 3773
subst 3771 48 0 3772 3774
subst 3767 3768 17 3770 3775
subst 3766 683 17 3776 950
= 1 3765
+ 117 0
add0 117
law 3780
= 3765 133
spec 49 5 950
refl 682
law 3784
subst 3782 681 0 3783 3785
subst 3766 3779 117 3781 3786
subst 3778 682 117 3787 3785
subst 3178 682 17 3777 3788
mp 3149 950 3789
intro 3790
gen 3791
mp 686 950 3792
intro 3793
dne 3794
mp 37 950 3795
intro 3796
gen 3797
mp 689 950 3798
intro 3799
dne 3800
intro 3801
mp 691 950 3802
+ 132 681
= 3804 683
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
+ 17 681
= 3812 683
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
spec 679 0 950
spec 3819 5 3820
subst 3811 5 1 950 3821
intro 3822
mp 692 3803 3823
intro 3824
gen 3825
gen 3826
mp 697 3763 3827
intro 3828
+ 5 3113
+ 5 70
= 3830 3831
imp 3832 89
all 3833
imp 3834 89
spec 676 0 950
+ 1 3109
= 3837 3837
spec 3833 0 950
refl 3837
law 3840
mp 3838 3839 3841
intro 3842
mp 3835 3836 3843
intro 3844
gen 3845
gen 3846
mp 680 3829 3847
intro 3848
= 3510 2931
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
+ 439 1701
= 1786 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
+ 1698 1730
+ 734 1732
= 3864 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
* 1698 138
+ 1667 3873
= 3874 3856
imp 3875 89
all 3876
imp 3877 89
spec 3870 140 950
* 1667 140
+ 734 3880
* 1667 25
+ 132 3882
= 3881 3883
spec 3876 25 950
= 3874 1
* 1667 117
+ 734 3887
+ 3888 1668
* 1698 132
+ 1667 3890
* 1698 17
+ 3891 3892
= 3893 1
+ 439 1794
+ 3895 1668
+ 734 3237
+ 3897 3892
= 3898 1
+ 3510 1794
+ 734 3892
+ 3901 3237
= 3902 1
+ 2931 1794
+ 1843 3237
= 3905 1
* 1 1667
+ 2269 132
+ 3907 3908
* 1698 140
+ 439 3910
= 1 3911
= 3911 1
+ 3907 2269
+ 132 3914
* 5 1698
* 117 1698
+ 3916 3917
+ 439 3918
= 3919 1
+ 132 2269
+ 3907 3921
+ 439 3917
+ 3916 3923
+ 3916 1
= 3924 3925
spec 2126 2269 2127
refl 3922
law 3928
subst 3926 3921 3908 3927 3929
+ 439 3925
+ 3916 2124
= 3931 3932
+ 734 8
+ 734 1
+ 5 3935
= 3934 3936
all 3937
spec 34 132 950
spec 3938 3907 3939
spec 3933 2269 3940
subst 3920 3922 3909 3930 3941
= 3911 2124
= 3910 1
* 1667 42
* 1698 629
= 3946 1
+ 1670 1794
+ 1699 3237
= 3949 1
+ 3907 1794
+ 3916 3237
= 3952 3925
* 1 1698
= 1701 3954
spec 66 1667 950
spec 3955 17 3956
refl 3951
law 3958
subst 3953 1794 2269 3957 3959
+ 1 3237
= 3949 3961
spec 3955 1 3956
refl 3948
law 3964
subst 3962 1670 3907 3963 3965
subst 3950 3951 3914 3960 3966
* 1698 8
+ 1699 1701
= 3968 3969
* 1729 8
+ 1730 1732
= 3971 3972
all 3973
spec 74 1667 950
spec 3974 1 3975
spec 3970 17 3976
subst 3947 3948 3914 3967 3977
= 3910 1701
+ 1 117
= 118 3980
spec 15 17 950
spec 3981 1 3982
refl 3882
law 3984
subst 3979 25 42 3983 3985
subst 3944 3945 3914 3978 3986
refl 3883
law 3988
subst 3943 3882 3914 3987 3989
subst 3913 3915 3909 3942 3990
subst 3912 3883 3909 3991 3989
+ 3907 132
+ 3993 2269
+ 3916 439
+ 3995 3917
= 3996 1
+ 3995 1
= 3998 3932
* 17 1729
+ 4000 5
+ 4001 1
+ 4000 8
= 4002 4003
all 4004
spec 23 3907 950
spec 4005 132 4006
spec 3999 2269 4007
subst 3997 3922 3909 3930 4008
+ 3993 1794
+ 3995 3237
= 4011 3998
refl 4010
law 4013
subst 4012 1794 2269 3957 4014
= 3905 3961
= 1843 1
+ 132 3907
spec 2126 3907 2127
= 1843 2124
refl 2931
law 4021
subst 4020 1670 3907 3963 4022
subst 4017 4018 3993 4019 4023
refl 3904
law 4025
subst 4016 2931 3993 4024 4026
subst 3906 4010 3994 4015 4027
subst 3906 3994 3909 4009 4028
subst 3906 3909 3883 3992 4029
= 3902 3961
refl 3900
law 4032
subst 4031 3510 2931 950 4033
subst 3903 3904 3883 4030 4034
* 5 1667
+ 2269 439
+ 4036 4037
= 1 3902
+ 4036 439
+ 4040 2269
* 17 1698
+ 4042 734
+ 4043 3917
= 4044 1
+ 439 2269
+ 4036 4046
+ 734 3917
+ 4042 4048
+ 4042 1
= 4049 4050
+ 1 734
= 3935 4052
spec 15 439 950
spec 4053 2269 4054
refl 4047
law 4056
subst 4051 4046 4037 4055 4057
+ 4043 1
+ 4042 3935
= 4059 4060
* 117 1729
+ 4062 5
+ 4063 1
+ 4062 8
= 4064 4065
all 4066
spec 23 4036 950
spec 4067 439 4068
spec 4061 2269 4069
subst 4045 4047 4038 4058 4070
+ 4040 1794
+ 4043 3237
= 4073 4059
refl 4072
law 4075
subst 4074 1794 2269 3957 4076
= 3901 1
+ 439 4036
spec 4053 4036 4054
= 3901 3935
spec 3955 5 3956
refl 3510
law 4083
subst 4081 1668 4036 4082 4084
subst 4078 4079 4040 4080 4085
subst 4031 3510 4040 4086 4033
subst 3903 4072 4041 4077 4087
subst 3903 4041 4038 4071 4088
subst 4039 3900 4038 4089 4033
+ 4037 4036
+ 3917 734
+ 4092 4042
= 4093 1
+ 2269 4040
+ 3917 4050
+ 3917 1
+ 4042 4097
= 4096 4098
* 132 1729
+ 4100 8
+ 4100 1
+ 5 4102
= 4101 4103
all 4104
spec 34 2269 950
spec 4105 4036 4106
spec 4099 439 4107
+ 2269 4079
+ 734 4042
+ 3917 4110
= 4111 4097
refl 4109
law 4113
subst 4112 4079 4040 4080 4114
+ 4092 1
+ 3917 3935
= 4116 4117
+ 4100 5
+ 4119 1
= 4120 4101
all 4121
spec 23 2269 950
spec 4122 439 4123
spec 4118 4036 4124
subst 4094 4109 4095 4115 4125
subst 4094 4095 4038 4108 4126
+ 4037 1668
+ 4092 3892
= 4129 4116
refl 4128
law 4131
subst 4130 1668 4036 4082 4132
+ 1 3892
= 3898 4134
= 3897 1
= 3897 3935
refl 3895
law 4138
subst 4137 1794 2269 3957 4139
subst 4136 4046 4037 4055 4140
refl 3896
law 4142
subst 4135 3895 4037 4141 4143
subst 3899 4128 4091 4133 4144
subst 3899 4091 4038 4127 4145
subst 3899 4038 3900 4090 4146
subst 3899 3900 3883 4035 4147
= 3893 4134
refl 3889
law 4150
subst 4149 3888 3895 950 4151
subst 3894 3896 3883 4148 4152
+ 2321 734
+ 4036 4154
= 1 3893
+ 4154 4036
* 132 1698
+ 4158 1667
+ 4159 4042
= 4160 1
+ 4036 734
+ 2321 4162
+ 4158 4050
+ 4158 1
+ 4042 4165
= 4164 4166
* 439 1729
+ 4168 8
+ 4168 1
+ 5 4170
= 4169 4171
all 4172
spec 34 2321 950
spec 4173 4036 4174
spec 4167 734 4175
+ 734 4036
+ 2321 4177
+ 1667 4042
+ 4158 4179
= 4180 4165
+ 1667 1
+ 1 1667
= 4182 4183
spec 15 734 950
spec 4184 4036 4185
refl 4178
law 4187
subst 4181 4177 4162 4186 4188
+ 4159 1
+ 4158 4182
= 4190 4191
+ 4168 5
+ 4193 1
= 4194 4169
all 4195
spec 23 2321 950
spec 4196 734 4197
spec 4192 4036 4198
subst 4161 4178 4163 4189 4199
subst 4161 4163 4155 4176 4200
+ 4154 1668
+ 4159 3892
= 4203 4190
refl 4202
law 4205
subst 4204 1668 4036 4082 4206
= 3891 1
+ 734 2321
spec 4184 2321 4185
= 3891 4182
spec 3955 117 3956
refl 3888
law 4213
subst 4211 3887 2321 4212 4214
subst 4208 4209 4154 4210 4215
subst 4149 3888 4154 4216 4151
subst 3894 4202 4157 4207 4217
subst 3894 4157 4155 4201 4218
subst 4156 3889 4155 4219 4151
+ 4036 2321
+ 734 4221
+ 4042 4158
+ 1667 4223
= 4224 1
+ 4036 4209
+ 1667 4158
+ 4042 4227
= 4228 4050
refl 4226
law 4230
subst 4229 4209 4154 4210 4231
+ 1667 4050
+ 4042 4182
= 4233 4234
+ 1698 8
+ 1698 1
+ 5 4237
= 4236 4238
all 4239
spec 34 734 950
spec 4240 4036 4241
spec 4235 2321 4242
subst 4225 4226 4155 4232 4243
= 3874 4182
= 3873 1
* 1667 629
* 1698 567
= 4248 1
+ 1668 3887
+ 3892 3890
= 4251 1
+ 4036 3887
+ 4042 3890
= 4254 4050
refl 4253
law 4256
subst 4255 3887 2321 4212 4257
+ 1 3890
= 4251 4259
refl 4250
law 4261
subst 4260 1668 4036 4082 4262
subst 4252 4253 4221 4258 4263
* 1698 25
+ 3892 1701
= 4265 4266
spec 3974 5 3975
spec 4267 117 4268
subst 4249 4250 4221 4264 4269
= 3873 1701
spec 2053 5 2054
refl 3880
law 4273
subst 4271 140 629 4272 4274
subst 4246 4247 4221 4270 4275
refl 3881
law 4277
subst 4245 3880 4221 4276 4278
subst 3886 4222 4155 4244 4279
subst 3886 4155 3889 4220 4280
subst 3886 3889 3883 4153 4281
mp 3884 3885 4282
intro 4283
mp 3878 3879 4284
intro 4285
mp 3872 950 4286
intro 4287
gen 4288
mp 3852 950 4289
intro 4290
dne 4291
mp 3863 950 4292
intro 4293
gen 4294
mp 3855 950 4295
intro 4296
dne 4297
mp 3730 950 4298
intro 4299
gen 4300
mp 584 950 4301
intro 4302
dne 4303
mp 3723 950 4304
intro 4305
gen 4306
mp 587 950 4307
intro 4308
dne 4309
intro 4310
intro 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 670 3849 4316
intro 4317
= 8 117
imp 4319 89
all 4320
imp 4321 89
imp 4322 481
imp 126 4323
spec 219 5 950
spec 4324 1 4325
+ 5 132
= 460 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 126
imp 664 4332
+ 5 439
= 174 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 113
imp 887 4339
all 4340
spec 637 17 950
spec 4341 5 4342
spec 4333 1 4343
mp 330 4344 950
= 118 629
imp 4346 89
all 4347
imp 4348 89
= 133 5
imp 4350 89
all 4351
imp 4352 89
= 460 5
imp 4354 89
all 4355
imp 4356 89
imp 4353 4357
imp 2819 4358
= 438 17
imp 4360 89
all 4361
imp 4362 89
imp 113 2667
imp 4363 4364
all 4365
spec 130 6 950
spec 4366 17 4367
spec 4359 42 4368
mp 642 4369 950
= 25 42
spec 4347 1 950
mp 4371 4372 3983
intro 4373
mp 4349 4370 4374
mp 633 4345 4375
mp 113 4326 4376
= 7 570
imp 4378 89
all 4379
imp 4380 89
= 174 4327
imp 4382 89
all 4383
imp 4384 89
imp 4385 113
imp 657 4386
spec 4341 1 4342
spec 4387 5 4388
+ 132 571
= 2732 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 664 4397
= 3534 2577
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 887 4405
all 4406
spec 342 17 950
spec 4407 5 4408
spec 4398 1 4409
mp 330 4410 950
mp 339 4389 4411
= 118 570
imp 4413 89
all 4414
imp 4415 89
imp 4353 191
imp 2543 4417
+ 5 17
imp 113 4357
imp 2539 4420
all 4421
spec 130 198 950
spec 4422 17 4423
spec 4418 4419 4424
mp 372 4425 950
= 18 4419
spec 4414 5 950
spec 3981 5 3982
mp 4427 4428 4429
intro 4430
mp 4416 4426 4431
mp 4381 4412 4432
mp 209 4377 4433
intro 4434
intro 4435
intro 4436
gen 4437
gen 4438
gen 4439
mp 648 4318 4440
intro 4441
= 174 17
imp 4443 89
all 4444
imp 4445 89
spec 186 5 950
+ 629 1
= 4448 17
imp 4449 89
all 4450
imp 4451 89
= 460 567
imp 4453 89
all 4454
imp 4455 89
+ 567 1
= 4457 5
imp 4458 89
all 4459
imp 4460 89
imp 4461 4357
imp 4456 4462
spec 4366 42 4367
spec 4463 5 4464
mp 633 4465 950
imp 191 4461
imp 657 4467
+ 17 439
+ 4469 1
= 4470 5
imp 4471 89
all 4472
imp 4473 89
imp 191 4474
imp 887 4475
all 4476
spec 627 17 950
spec 4477 1 4478
spec 4468 5 4479
mp 339 4480 4411
imp 126 89
imp 4482 372
spec 435 5 950
spec 4483 1 4484
mp 205 4485 950
mp 433 4481 4486
mp 4452 4466 4487
mp 4446 4447 4488
intro 4489
dne 4490
intro 4491
intro 4492
gen 4493
gen 4494
gen 4495
mp 638 4442 4496
intro 4497
= 25 173
imp 4499 89
all 4500
imp 4501 89
= 118 350
imp 4503 89
all 4504
imp 4505 89
imp 4357 126
imp 4506 4507
= 133 17
imp 4509 89
all 4510
imp 4511 89
imp 113 4353
imp 4512 4513
all 4514
spec 130 5 950
spec 4515 6 4516
spec 4508 1 4517
spec 107 5 950
mp 4502 4518 4519
mp 191 4520 950
+ 117 132
+ 4522 1
= 4523 17
imp 4524 89
all 4525
imp 4526 89
= 164 17
imp 4528 89
all 4529
imp 4530 89
= 4523 140
imp 4532 89
all 4533
imp 4534 89
+ 132 439
+ 4536 1
= 4537 138
imp 4538 89
all 4539
imp 4540 89
= 139 5
imp 4542 89
all 4543
imp 4544 89
= 4537 5
imp 4546 89
all 4547
imp 4548 89
imp 4545 4549
imp 4541 4550
+ 439 734
+ 4552 1
= 4553 17
imp 4554 89
all 4555
imp 4556 89
= 4553 5
imp 4558 89
all 4559
imp 4560 89
imp 113 4561
imp 4557 4562
all 4563
spec 130 570 950
spec 4564 25 4565
spec 4551 5 4566
= 118 117
imp 4568 89
all 4569
imp 4570 89
= 133 132
imp 4572 89
all 4573
imp 4574 89
= 2124 5
imp 4576 89
all 4577
imp 4578 89
+ 132 5
= 4537 4580
imp 4581 89
all 4582
imp 4583 89
imp 4579 4584
imp 4575 4585
= 2124 439
imp 4587 89
all 4588
imp 4589 89
+ 439 17
+ 4591 1
+ 439 5
= 4592 4593
imp 4594 89
all 4595
imp 4596 89
imp 113 4597
imp 4590 4598
all 4599
= 3935 117
imp 4601 89
all 4602
imp 4603 89
+ 734 17
+ 4605 1
= 4606 140
imp 4607 89
all 4608
imp 4609 89
imp 113 4610
imp 4604 4611
all 4612
all 4613
spec 149 17 950
spec 4614 17 4615
spec 4600 117 4616
spec 4586 1 4617
spec 97 17 950
mp 4571 4618 4619
= 571 5
imp 4621 89
all 4622
imp 4623 89
imp 197 4579
imp 4624 4625
spec 565 117 950
spec 4626 1 4627
+ 138 571
= 580 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 3025
imp 3025 4636
imp 4638 89
imp 4637 4639
+ 4591 737
= 736 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 4624
imp 4624 4648
imp 4650 89
imp 4649 4651
imp 4652 89
+ 602 1670
= 3542 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 737 5
imp 4662 89
all 4663
imp 4664 89
imp 4661 4665
imp 4665 4661
imp 4667 89
imp 4666 4668
imp 4669 89
all 4670
spec 617 117 950
spec 4671 17 4672
spec 4653 1 4673
mp 4637 950 950
intro 4675
intro 4676
mp 4640 4674 4677
intro 4678
dne 4679
= 1 140
refl 25
law 4682
subst 4681 25 5 950 4683
subst 3446 5 25 4684 950
mp 4636 4680 4685
mp 3025 4628 4686
mp 197 4687 950
mp 4353 4620 4688
mp 4535 4567 4689
= 140 1
imp 4691 4545
spec 115 25 950
spec 4692 5 4693
mp 110 4694 950
mp 4531 4690 4695
intro 4696
= 117 1
imp 4698 89
imp 2667 4699
spec 194 17 950
spec 4700 5 4701
mp 2539 4702 950
= 3779 1
= 3779 118
subst 232 1 0 950 2450
refl 3768
law 4707
subst 4705 0 1 4706 4708
subst 4704 25 5 950 4709
= 1 3779
subst 4711 3768 17 3770 4708
subst 4698 3768 5 4710 4712
mp 37 4703 4713
intro 4714
mp 197 4697 4715
mp 4527 950 4716
intro 4717
gen 4718
mp 112 4521 4719
intro 4720
dne 4721
intro 4722
intro 4723
gen 4724
gen 4725
gen 4726
mp 628 4498 4727
intro 4728
imp 3032 3025
spec 318 17 950
spec 4730 1 4731
+ 602 320
+ 3779 322
= 4733 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
+ 570 568
+ 3768 571
= 4742 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
= 649 2833
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4750 4757
+ 567 735
+ 570 737
= 4759 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 2584
all 4768
+ 567 1668
+ 570 1670
= 4770 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 1832
all 4779
all 4780
spec 592 17 950
spec 4781 1 4782
spec 4769 0 4783
spec 4758 5 4784
+ 132 117
+ 4786 568
= 4787 650
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
+ 5 0
= 1 3768
add0 5
law 4797
refl 4795
law 4799
subst 4796 4795 5 4798 4800
refl 8
law 4802
spec 4398 8 4409
mp 610 4804 950
subst 4397 8 8 4803 4805
subst 4794 5 4795 4801 4806
mp 4741 4785 4807
mp 2720 4732 4808
intro 4809
mp 611 950 4810
= 4733 332
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
+ 4786 571
= 2732 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4794 4826
spec 4407 8 4408
spec 4827 5 4828
+ 132 0
+ 4830 571
= 2732 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4757 4750
imp 2584 4767
all 4840
imp 1832 4778
all 4842
all 4843
spec 597 17 950
spec 4844 1 4845
spec 4841 0 4846
spec 4839 5 4847
spec 3033 1 3034
mp 293 4849 950
mp 2720 4848 4850
subst 4838 8 8 4803 4851
subst 4794 4795 5 4798 4852
mp 4818 4829 4853
intro 4854
mp 612 4811 4855
intro 4856
gen 4857
gen 4858
gen 4859
mp 618 4729 4860
intro 4861
= 321 2713
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
* 117 0
+ 17 4870
= 4871 305
imp 4872 89
all 4873
imp 4874 89
spec 4867 0 950
= 3830 2476
spec 4873 1 950
= 4871 1
= 153 1
+ 0 153
= 1 4881
= 4881 1
+ 0 1052
spec 3 1052 950
= 4881 2
refl 2476
law 4887
subst 4886 70 1052 1083 4888
subst 4883 4884 1052 4885 4889
subst 4882 2476 1052 4890 4888
subst 4880 1052 2476 4891 1083
refl 70
law 4893
subst 977 70 5 950 4894
subst 481 70 2476 4892 4895
= 4871 25
mul0 17
law 4898
refl 3830
law 4900
subst 4897 3113 0 4899 4901
subst 4879 4795 5 4798 4902
subst 4879 5 2476 4896 4903
mp 4877 4878 4904
intro 4905
mp 4875 4876 4906
intro 4907
mp 4869 950 4908
intro 4909
gen 4910
mp 315 950 4911
intro 4912
dne 4913
intro 4914
gen 4915
gen 4916
mp 601 4862 4917
intro 4918
+ 117 439
+ 4920 735
+ 4522 737
= 4921 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
+ 132 734
+ 4930 1668
+ 4536 1670
= 4931 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
+ 4920 1774
= 4940 4922
imp 4941 89
all 4942
imp 4943 89
spec 4937 5 950
spec 4942 1 950
= 4940 1
+ 17 580
+ 117 1927
= 4949 1
+ 17 581
+ 117 1931
= 4952 1
+ 1961 570
+ 4522 735
= 1 4955
= 4955 1
+ 570 1961
+ 4522 1963
= 4959 1
+ 17 2002
+ 117 2042
+ 1963 118
= 4962 4963
+ 132 8
+ 5 133
= 4965 4966
all 4967
spec 34 17 950
spec 4968 1961 4969
spec 4964 117 4970
+ 17 2051
+ 132 1963
+ 117 4973
= 4974 118
refl 4972
law 4976
subst 4975 2051 2002 2055 4977
+ 117 133
= 4523 4979
+ 4580 1
= 4981 4965
all 4982
spec 23 17 950
spec 4983 117 4984
spec 4980 1961 4985
subst 4960 4972 4961 4978 4986
subst 4960 4961 4954 4971 4987
= 4955 4523
refl 572
law 4990
subst 4989 571 1961 1973 4991
subst 4957 4958 4954 4988 4992
subst 4956 572 4954 4993 4991
= 4952 118
refl 4951
law 4996
subst 4995 581 2002 2060 4997
subst 4953 4961 4954 4971 4998
subst 4953 4954 572 4994 4999
= 4949 118
refl 4948
law 5002
subst 5001 580 581 950 5003
subst 4950 4951 572 5000 5004
+ 2074 567
= 1 4949
+ 17 2075
+ 117 2115
+ 2077 118
= 5009 5010
spec 4968 2074 4969
spec 5011 132 5012
subst 5001 580 2075 2134 5003
subst 4950 5008 5006 5013 5014
subst 5007 4948 5006 5015 5003
+ 567 2074
+ 4920 2077
= 5018 1
+ 17 2123
+ 439 2077
+ 117 5021
= 5022 118
refl 5020
law 5024
subst 5023 2123 2075 2128 5025
+ 4920 1
+ 117 2124
= 5027 5028
spec 4983 132 4984
spec 5029 2074 5030
subst 5019 5020 5008 5026 5031
subst 5019 5008 5006 5013 5032
= 4940 5027
refl 569
law 5035
subst 5034 568 2074 2130 5036
subst 4947 5017 5006 5033 5037
subst 4947 5006 4948 5016 5038
subst 4947 4948 572 5005 5039
mp 573 4946 5040
intro 5041
mp 4944 4945 5042
intro 5043
mp 4939 950 5044
intro 5045
gen 5046
mp 584 950 5047
intro 5048
dne 5049
mp 4929 950 5050
intro 5051
gen 5052
mp 587 950 5053
intro 5054
dne 5055
intro 5056
gen 5057
gen 5058
gen 5059
gen 5060
mp 598 4919 5061
intro 5062
= 1927 738
imp 5064 89
all 5065
imp 5066 89
spec 1771 5 950
spec 5065 1 950
= 4948 4951
+ 1 1927
+ 1 1931
= 5071 5072
= 1927 1931
imp 5073 5074
+ 1 3888
= 5076 13
= 3888 5
imp 5077 5078
all 5079
spec 46 580 950
spec 5080 581 5081
spec 5075 17 5082
= 1 4952
subst 5084 4951 4954 4999 4997
subst 4957 4954 4951 5085 4993
subst 4947 572 4951 5086 950
= 1 4940
subst 5088 569 5006 5038 5036
subst 4950 5006 569 5089 5015
subst 4950 569 4951 5087 5090
mp 5070 5083 5091
mp 582 5069 5092
intro 5093
mp 5067 5068 5094
intro 5095
mp 1773 950 5096
intro 5097
gen 5098
mp 575 950 5099
intro 5100
dne 5101
mp 745 950 5102
intro 5103
gen 5104
mp 578 950 5105
intro 5106
dne 5107
intro 5108
gen 5109
gen 5110
gen 5111
gen 5112
mp 593 5063 5113
intro 5114
+ 153 1
= 5116 17
imp 5117 89
all 5118
imp 5119 89
= 118 153
imp 5121 89
all 5122
imp 5123 89
= 133 151
imp 5125 89
all 5126
imp 5127 89
= 152 5
imp 5129 89
all 5130
imp 5131 89
imp 5132 4353
imp 5128 5133
= 2124 17
imp 5135 89
all 5136
imp 5137 89
imp 113 4579
imp 5138 5139
all 5140
spec 130 17 950
spec 5141 70 5142
spec 5134 5 5143
= 133 320
imp 5145 89
all 5146
imp 5147 89
imp 347 5148
spec 561 17 950
spec 5149 1 5150
spec 3332 1 3333
spec 102 1 950
mp 102 5152 5153
subst 196 0 1 950 3105
mp 196 950 5155
intro 5156
mp 2427 5154 5157
mp 347 5151 5158
mp 5124 5144 5159
imp 4880 5132
spec 115 70 950
spec 5161 5 5162
mp 313 5163 950
mp 5120 5160 5164
intro 5165
= 153 281
subst 5167 1 0 950 4894
subst 4880 3113 0 4899 5168
subst 481 70 0 5169 4895
mp 388 950 5170
intro 5171
mp 197 5166 5172
mp 122 950 5173
intro 5174
gen 5175
mp 315 950 5176
intro 5177
dne 5178
intro 5179
intro 5180
gen 5181
gen 5182
mp 566 5115 5183
intro 5184
* 17 51
+ 5186 1
= 5187 69
imp 5188 89
all 5189
imp 5190 89
= 25 5186
imp 5192 89
all 5193
imp 5194 89
* 117 51
= 118 5196
imp 5197 89
all 5198
imp 5199 89
+ 5196 1
= 5201 5
imp 5202 89
all 5203
imp 5204 89
imp 5205 126
imp 5200 5206
* 5 51
spec 4515 5208 4516
spec 5207 59 5209
= 5 5208
imp 481 126
spec 115 5 950
spec 5212 5208 5213
= 1 5186
spec 53 5 950
refl 5208
law 5217
subst 5215 5208 5 5216 5218
mp 5211 5214 5219
mp 5195 5210 5220
= 25 17
imp 5222 89
all 5223
imp 5224 89
= 5201 153
imp 5226 89
all 5227
imp 5228 89
imp 347 5229
imp 4571 5230
= 152 320
imp 5232 89
all 5233
imp 5234 89
imp 113 5235
imp 4575 5236
all 5237
= 2124 117
imp 5239 89
all 5240
imp 5241 89
+ 1776 1
= 5243 153
imp 5244 89
all 5245
imp 5246 89
imp 113 5247
imp 5242 5248
all 5249
all 5250
spec 162 5 950
spec 5251 5 5252
spec 5238 51 5253
spec 5231 1 5254
spec 97 5 950
mp 5225 5255 5256
mp 347 5257 950
mp 5191 5221 5258
intro 5259
gen 5260
gen 5261
mp 562 5185 5262
intro 5263
= 373 132
imp 5265 89
imp 372 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 347 5274
spec 385 5 950
spec 5275 1 5276
mp 347 5277 5158
imp 506 89
all 5279
imp 5280 89
imp 2781 1546
= 2787 439
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 397 5287
imp 5288 89
imp 2786 5289
imp 5290 89
imp 5282 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
spec 5294 1 950
imp 403 5293
imp 698 2620
= 722 734
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 474 5304
imp 5305 89
imp 704 5306
imp 5307 89
imp 5299 5308
imp 5309 89
imp 479 5310
all 5311
= 373 734
imp 5313 89
imp 372 5314
imp 5315 89
= 1 734
imp 387 5317
= 495 1667
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 372 5323
imp 5324 89
imp 393 5325
imp 5326 89
imp 5318 5327
imp 5328 89
imp 5316 5329
all 5330
all 5331
spec 549 117 950
spec 5332 17 5333
spec 5312 5 5334
spec 5298 1 5335
mp 377 5336 950
mp 506 5297 5337
intro 5338
mp 5296 950 5339
intro 5340
gen 5341
mp 379 950 5342
intro 5343
dne 5344
mp 5281 950 5345
intro 5346
gen 5347
mp 382 5278 5348
intro 5349
dne 5350
mp 553 950 5351
intro 5352
= 5 5
imp 196 5354
+ 59 17
= 5356 17
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 191 5361
imp 5362 89
imp 347 5363
imp 5364 89
imp 5355 5365
imp 5366 89
spec 551 5 950
intro 3748
mp 5355 950 5369
spec 2428 1 2429
mp 347 5371 950
mp 2426 5372 4706
intro 5373
dne 5374
intro 5375
mp 5364 5370 5376
intro 5377
mp 5367 5368 5378
intro 5379
mp 553 950 5380
intro 5381
mp 197 5353 5382
intro 5383
dne 5384
gen 5385
gen 5386
mp 555 5264 5387
intro 5388
spec 2428 17 2429
= 224 173
imp 5391 89
all 5392
imp 5393 89
imp 191 347
imp 5394 5395
spec 2672 198 2673
spec 5396 17 5397
spec 2680 1 2681
mp 102 5399 5153
mp 228 5398 5400
mp 372 950 950
intro 5402
intro 5403
mp 376 950 5404
intro 5405
dne 5406
mp 372 5401 5407
mp 393 5390 5408
refl 17
law 5410
subst 493 17 0 950 5411
mp 3377 5409 5412
intro 5413
dne 5414
intro 5415
mp 494 950 5416
mp 372 950 5407
spec 497 5 950
mp 374 950 950
intro 5420
intro 5421
mp 376 950 5422
intro 5423
dne 5424
mp 374 5419 5425
intro 5426
mp 499 5418 5427
intro 5428
intro 5429
mp 503 5417 5430
intro 5431
intro 5432
gen 5433
gen 5434
gen 5435
gen 5436
mp 550 5389 5437
intro 5438
= 5116 132
imp 5440 89
imp 397 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 393 5446
imp 5447 89
imp 2762 5448
imp 5449 89
imp 5450 89
all 5451
= 373 439
imp 5453 89
imp 372 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 420 5459
imp 5460 89
imp 416 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
spec 428 17 950
spec 5466 5 5467
= 321 2745
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
spec 5473 1 950
+ 117 3113
= 3831 5477
spec 536 0 950
= 304 1
+ 153 17
= 5481 1
+ 132 4870
= 1 5483
= 5483 1
= 5483 133
refl 5477
law 5487
subst 5486 3113 0 4899 5488
subst 5485 3779 117 3781 5489
subst 5484 5477 117 5490 5488
= 152 439
imp 5492 89
imp 474 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 2786 5498
imp 5499 89
imp 3081 5500
imp 5501 89
imp 5293 5440
imp 5502 5503
imp 698 388
= 5243 734
imp 5506 89
imp 2917 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 704 5512
imp 5513 89
imp 5505 5514
imp 5515 89
imp 5310 476
imp 5516 5517
all 5518
= 399 1667
imp 5520 89
imp 397 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 393 5526
imp 5527 89
imp 389 5528
imp 5529 89
imp 5329 5313
imp 5530 5531
all 5532
all 5533
spec 518 117 950
spec 5534 17 5535
spec 5519 1 5536
spec 5504 5 5537
mp 5450 5538 950
mp 770 5539 950
subst 5482 117 5477 5491 5540
+ 1052 5
= 1 5481
= 5481 42
refl 522
law 5545
subst 5544 70 1052 1083 5546
subst 5543 522 5542 5547 5546
+ 5 1052
spec 15 5 950
spec 4371 1052 5550
= 304 25
refl 3831
law 5553
subst 5552 70 1052 1083 5554
subst 5480 5549 5542 5551 5555
subst 5480 5542 522 5548 5556
subst 5480 522 5477 5541 5557
mp 5478 5479 5558
intro 5559
mp 538 5476 5560
intro 5561
mp 5475 950 5562
intro 5563
gen 5564
mp 5452 5468 5565
intro 5566
dne 5567
intro 5568
gen 5569
gen 5570
gen 5571
mp 545 5439 5572
intro 5573
imp 2781 387
+ 465 1
= 5576 439
imp 5577 89
imp 474 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 2786 5583
imp 5584 89
imp 5575 5585
imp 5586 89
imp 5293 403
imp 5587 5588
imp 2786 5589
imp 5310 479
imp 5516 5591
imp 704 5592
all 5593
imp 5329 5316
imp 5530 5595
imp 393 5596
all 5597
all 5598
spec 512 117 950
spec 5599 17 5600
spec 5594 5 5601
spec 5590 1 5602
mp 393 5603 3384
mp 410 5604 950
mp 506 5605 950
mp 376 5606 5422
intro 5607
dne 5608
mp 374 950 5609
intro 5610
+ 398 5
= 5612 1
spec 3 1 950
= 5612 13
= 398 1
= 398 1052
refl 69
law 5618
subst 5617 17 0 950 5619
subst 5616 681 0 3783 5620
refl 373
law 5622
subst 5615 69 0 5621 5623
subst 5613 2 1 5614 5624
subst 5613 1 117 3395 5625
mp 374 950 5626
intro 5627
mp 3139 5611 5628
intro 5629
dne 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
gen 5636
mp 519 5574 5637
intro 5638
mp 407 950 950
intro 5640
intro 5641
mp 409 950 5642
intro 5643
dne 5644
mp 393 5645 950
= 5612 132
imp 5647 89
imp 2543 5648
imp 5649 89
+ 1342 1
= 5651 734
imp 5652 89
imp 2917 5653
imp 5654 89
= 5 17
imp 5656 89
imp 4698 5657
+ 465 5
= 5659 439
imp 5660 89
imp 708 5661
imp 5662 89
+ 1342 17
= 5664 734
imp 5665 89
imp 3429 5666
imp 5667 89
imp 3177 3228
imp 5668 5669
= 438 1667
imp 5671 89
all 5672
imp 5673 89
* 734 439
+ 5675 117
= 5676 1667
imp 5677 89
imp 5674 5678
imp 5679 89
= 439 5
imp 5681 4699
imp 5682 89
imp 3199 5683
imp 5680 5684
all 5685
* 1667 734
+ 5687 17
= 5688 1698
imp 5689 89
imp 3210 5690
imp 5691 89
= 734 5
imp 5693 482
imp 5694 89
imp 3225 5695
imp 5692 5696
all 5697
all 5698
spec 3256 117 3273
spec 5699 5 5700
spec 5686 1 5701
spec 5670 17 5702
mp 5663 5703 950
mp 3151 5704 950
mp 5656 950 950
intro 5706
intro 5707
mp 5658 5705 5708
intro 5709
dne 5710
subst 5655 5 17 5711 950
intro 5712
mp 3151 5713 3289
mp 470 950 5714
intro 5715
gen 5716
mp 3144 950 5717
intro 5718
dne 5719
intro 5720
mp 3145 5721 3303
intro 5722
mp 2543 5723 3311
intro 5724
mp 2786 3324 950
mp 3148 5725 5726
intro 5727
mp 400 950 950
intro 5729
intro 5730
mp 402 950 5731
intro 5732
dne 5733
mp 400 5728 5734
intro 5735
mp 397 950 950
intro 5737
intro 5738
mp 402 950 5739
intro 5740
dne 5741
mp 397 5736 5742
intro 5743
mp 403 5744 950
mp 5650 950 5745
intro 5746
gen 5747
mp 405 5646 5748
intro 5749
dne 5750
intro 5751
intro 5752
intro 5753
gen 5754
gen 5755
gen 5756
gen 5757
mp 513 5639 5758
intro 5759
= 439 198
imp 5761 89
all 5762
spec 348 132 950
spec 2669 132 2674
mp 2659 5765 2684
intro 3287
intro 5767
mp 469 950 5768
intro 5769
dne 5770
mp 464 5766 5771
mp 704 5764 5772
= 132 17
imp 480 89
imp 5774 5775
imp 5776 89
= 438 6
imp 5778 89
all 5779
imp 5780 89
* 198 132
+ 5782 117
= 5783 734
imp 5784 89
imp 5781 5785
imp 5786 89
* 198 17
+ 5788 5
= 5789 734
imp 5790 89
imp 178 5791
imp 5792 89
= 118 439
imp 5794 89
all 5795
imp 5796 89
= 3935 5
imp 5798 89
all 5799
imp 5800 89
= 8 734
imp 5802 89
all 5803
imp 5804 89
imp 5805 3200
imp 5801 5806
spec 219 132 950
spec 5807 17 5808
= 460 173
imp 5810 89
all 5811
imp 5812 89
* 6 117
+ 5814 17
= 5815 1667
+ 58 132
= 5817 1667
= 8 132
imp 5819 89
all 5820
imp 5821 89
imp 5818 5822
imp 5816 5823
imp 5813 5824
= 438 350
imp 5826 89
all 5827
imp 5828 89
* 173 5
+ 5830 117
= 5831 1698
* 173 1
+ 5833 439
= 5834 1698
imp 5835 209
imp 5832 5836
imp 5829 5837
all 5838
= 3163 437
imp 5840 89
all 5841
imp 5842 89
* 350 5
+ 5844 132
= 5845 1729
+ 355 17
= 5847 1729
imp 5848 209
imp 5846 5849
imp 5843 5850
all 5851
all 5852
= 446 3257
= 449 3257
imp 5855 209
imp 5854 5856
imp 444 5857
all 5858
all 5859
all 5860
v n11
= 446 5862
= 449 5862
imp 5864 209
imp 5863 5865
imp 444 5866
all 5867
all 5868
all 5869
all 5870
spec 458 734 950
spec 5871 1 5872
spec 5861 5 5873
spec 5853 117 5874
spec 5839 17 5875
spec 5825 132 5876
mp 178 5877 950
mp 5790 5878 950
mp 5784 5879 950
mp 5242 5809 5880
= 3163 173
imp 5882 89
all 5883
imp 5884 89
* 6 439
+ 5886 132
= 5887 1667
+ 58 17
= 5889 1667
imp 5890 5805
imp 5888 5891
imp 5885 5892
= 3185 350
imp 5894 89
all 5895
imp 5896 89
+ 5830 439
= 5898 1698
+ 5833 117
= 5900 1698
imp 5901 209
imp 5899 5902
imp 5897 5903
all 5904
s 1667
+ 5906 1
= 5907 437
imp 5908 89
all 5909
imp 5910 89
+ 5844 734
= 5912 1729
imp 5913 5849
imp 5911 5914
all 5915
all 5916
spec 5861 117 5873
spec 5917 5 5918
spec 5905 132 5919
spec 5893 17 5920
mp 5781 5921 950
mp 5784 5922 950
mp 5790 5923 950
mp 5797 5881 5924
mp 5774 950 5925
+ 5782 5
= 5783 5927
= 2052 42
imp 5929 5774
= 2125 13
imp 5931 5681
all 5932
spec 46 117 950
spec 5933 5 5934
spec 5930 5782 5935
= 5887 1
= 1667 1
= 5815 5889
refl 132
law 5940
subst 2620 132 17 5925 5941
refl 5789
law 5943
subst 5939 17 132 5942 5944
= 1 5815
subst 5946 5789 734 950 5944
subst 5938 5789 5927 5945 5947
subst 5937 734 5927 5948 950
mp 5928 5936 5949
mp 480 5926 5950
intro 5951
intro 5952
mp 5790 950 950
intro 5954
intro 5955
mp 5792 950 5956
intro 5957
dne 5958
mp 5790 5953 5959
intro 5960
mp 178 950 950
intro 5962
intro 5963
mp 5792 950 5964
intro 5965
dne 5966
mp 178 5961 5967
intro 5968
+ 1080 17
= 5970 1667
imp 5971 89
imp 4357 5972
imp 5973 89
subst 5974 439 198 950 950
mp 5793 5969 5975
intro 5976
mp 5784 950 950
intro 5978
intro 5979
mp 5786 950 5980
intro 5981
dne 5982
mp 5784 5977 5983
intro 5984
mp 5781 950 950
intro 5986
intro 5987
mp 5786 950 5988
intro 5989
dne 5990
mp 5781 5985 5991
intro 5992
= 3163 5
imp 5994 89
all 5995
imp 5996 89
+ 1961 132
= 5998 1667
imp 5999 89
imp 5997 6000
imp 6001 89
subst 6002 439 198 950 950
mp 5787 5993 6003
mp 5777 950 6004
intro 6005
gen 6006
mp 5763 5773 6007
intro 6008
dne 6009
intro 6010
intro 6011
gen 6012
gen 6013
gen 6014
gen 6015
gen 6016
gen 6017
mp 492 5760 6018
intro 6019
* 440 17
+ 6021 132
s 6022
+ 6023 1
= 6024 6022
imp 6025 89
all 6026
imp 6027 89
spec 186 446 950
* 440 5
+ 6030 117
+ 6031 1
= 6032 6022
imp 6033 89
all 6034
imp 6035 89
= 6024 6031
imp 6037 89
all 6038
imp 6039 89
* 3184 117
+ 6041 439
s 6042
+ 6043 1
* 3184 17
+ 6045 132
= 6044 6046
imp 6047 89
all 6048
imp 6049 89
+ 6046 1
= 6051 5
imp 6052 89
all 6053
imp 6054 89
= 6044 5
imp 6056 89
all 6057
imp 6058 89
imp 6055 6059
imp 6050 6060
* 5906 132
+ 6062 734
s 6063
+ 6064 1
= 6065 17
imp 6066 89
all 6067
imp 6068 89
= 6065 5
imp 6070 89
all 6071
imp 6072 89
imp 113 6073
imp 6069 6074
all 6075
s 446
spec 130 6077 950
spec 6076 449 6078
spec 6061 446 6079
+ 6021 440
+ 6081 1
= 6082 6031
imp 6083 89
all 6084
imp 6085 89
= 6024 6081
imp 6087 89
all 6088
imp 6089 89
+ 6041 3184
= 6044 6091
imp 6092 89
all 6093
imp 6094 89
+ 6091 1
= 6096 5
imp 6097 89
all 6098
imp 6099 89
imp 6100 6059
imp 6095 6101
+ 445 437
spec 6076 6103 6078
spec 6102 449 6104
+ 6021 437
+ 6106 1
= 6107 6081
imp 6108 89
all 6109
imp 6110 89
= 6024 6106
imp 6112 89
all 6113
imp 6114 89
+ 6041 440
= 6044 6116
imp 6117 89
all 6118
imp 6119 89
+ 6116 1
= 6121 5
imp 6122 89
all 6123
imp 6124 89
imp 6125 6059
imp 6120 6126
+ 445 350
spec 6076 6128 6078
spec 6127 6103 6129
= 6077 6128
= 6023 1
imp 6132 6059
spec 115 6077 950
spec 6133 6128 6134
= 1 6106
addS 445 117
law 6137
refl 6128
law 6139
subst 6136 6128 6077 6138 6140
mp 6131 6135 6141
mp 6115 6130 6142
+ 6021 1
= 6144 6021
imp 6145 89
all 6146
imp 6147 89
+ 6041 1
= 6149 6041
imp 6150 89
all 6151
imp 6152 89
+ 6041 5
= 6121 6154
imp 6155 89
all 6156
imp 6157 89
imp 5997 6158
imp 6153 6159
+ 6062 1
= 6161 6062
imp 6162 89
all 6163
imp 6164 89
+ 6062 17
+ 6166 1
+ 6062 5
= 6167 6168
imp 6169 89
all 6170
imp 6171 89
imp 113 6172
imp 6165 6173
all 6174
s 1698
* 6176 439
+ 6177 1
= 6178 117
imp 6179 89
all 6180
imp 6181 89
+ 6177 17
+ 6183 1
= 6184 140
imp 6185 89
all 6186
imp 6187 89
imp 113 6188
imp 6182 6189
all 6190
all 6191
spec 149 445 950
spec 6192 445 6193
spec 6175 350 6194
spec 6160 437 6195
spec 97 445 950
mp 6148 6196 6197
mp 444 6198 950
mp 6111 6143 6199
mp 6090 6105 6200
+ 6030 1
= 6202 6031
imp 6203 89
all 6204
imp 6205 89
= 6082 6030
imp 6207 89
all 6208
imp 6209 89
= 6096 6045
imp 6211 89
all 6212
imp 6213 89
+ 6045 1
= 6215 5
imp 6216 89
all 6217
imp 6218 89
imp 6219 6100
imp 6214 6220
+ 6062 5906
+ 6222 1
= 6223 17
imp 6224 89
all 6225
imp 6226 89
= 6223 5
imp 6228 89
all 6229
imp 6230 89
imp 113 6231
imp 6227 6232
all 6233
spec 130 6103 950
spec 6234 448 6235
spec 6221 449 6236
* 440 173
+ 6238 1
= 6239 6030
imp 6240 89
all 6241
imp 6242 89
= 6082 6238
imp 6244 89
all 6245
imp 6246 89
* 3184 350
= 6096 6248
imp 6249 89
all 6250
imp 6251 89
+ 6248 1
= 6253 5
imp 6254 89
all 6255
imp 6256 89
imp 6257 6100
imp 6252 6258
* 437 6
spec 6234 6260 6235
spec 6259 448 6261
= 6103 6260
= 6081 1
imp 6264 6100
spec 115 6103 950
spec 6265 6260 6266
= 1 6238
mulS 437 5
law 6269
refl 6260
law 6271
subst 6268 6260 6103 6270 6272
mp 6263 6267 6273
mp 6247 6262 6274
= 3163 440
imp 6276 89
all 6277
imp 6278 89
= 3185 3184
imp 6280 89
all 6281
imp 6282 89
* 3184 5
= 6253 6284
imp 6285 89
all 6286
imp 6287 89
imp 4357 6288
imp 6283 6289
= 5907 5906
imp 6291 89
all 6292
imp 6293 89
* 5906 17
+ 6295 1
* 5906 5
= 6296 6297
imp 6298 89
all 6299
imp 6300 89
imp 113 6301
imp 6294 6302
all 6303
+ 6176 1
= 6305 117
imp 6306 89
all 6307
imp 6308 89
* 6176 17
+ 6310 1
= 6311 153
imp 6312 89
all 6313
imp 6314 89
imp 113 6315
imp 6309 6316
all 6317
all 6318
spec 162 437 950
spec 6319 437 6320
spec 6304 6 6321
spec 6290 1 6322
spec 97 437 950
mp 6279 6323 6324
mp 191 6325 950
mp 6243 6275 6326
mp 6210 6237 6327
= 449 449
spec 6204 17 950
refl 449
law 6331
mp 6329 6330 6332
intro 6333
mp 6206 6328 6334
mp 6086 6201 6335
mp 6040 6080 6336
= 449 446
= 6031 1
imp 6339 6055
spec 115 449 950
spec 6340 446 6341
= 1 6022
refl 446
law 6344
subst 6343 446 439 950 6345
subst 6339 439 446 6346 950
mp 6338 6342 6347
mp 6036 6337 6348
mp 6028 6029 6349
intro 6350
imp 209 89
spec 435 1 950
spec 434 5 6353
mp 6352 6354 950
mp 191 6351 6355
intro 6356
dne 6357
intro 6358
intro 6359
intro 6360
gen 6361
gen 6362
gen 6363
gen 6364
gen 6365
gen 6366
mp 459 6020 6367
intro 6368
imp 232 89
spec 215 1 950
spec 214 5 6371
imp 4482 4322
spec 211 5 950
spec 6373 1 6374
mp 205 6375 950
mp 209 6372 6376
spec 5212 1 5213
subst 232 1 5 950 2450
mp 109 6378 6379
mp 113 950 6380
intro 6381
mp 6370 6377 6382
intro 6383
gen 6384
gen 6385
mp 436 6369 6386
intro 6387
imp 5452 89
imp 479 89
all 6390
imp 6391 89
imp 2786 6392
imp 6393 89
imp 2782 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
spec 6397 5 950
imp 403 5587
imp 479 5516
all 6402
imp 5316 5530
all 6404
all 6405
spec 414 117 950
spec 6406 17 6407
spec 6403 5 6408
spec 6401 1 6409
mp 377 6410 950
mp 410 6400 6411
intro 6412
mp 6399 950 6413
intro 6414
gen 6415
mp 379 950 6416
intro 6417
dne 6418
mp 6389 950 6419
intro 6420
gen 6421
mp 382 5278 6422
intro 6423
dne 6424
mp 427 950 6425
intro 6426
imp 196 3054
+ 3109 1
= 6429 17
imp 6430 89
imp 433 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 347 6436
imp 6437 89
imp 6428 6438
imp 6439 89
spec 425 0 950
mp 6428 950 3106
mp 6437 6442 5376
intro 6443
mp 6440 6441 6444
intro 6445
mp 427 950 6446
intro 6447
mp 197 6427 6448
intro 6449
dne 6450
gen 6451
gen 6452
mp 429 6388 6453
intro 6454
mp 389 950 5416
spec 404 1 950
mp 377 6457 950
intro 6458
intro 6459
mp 407 6456 6460
intro 6461
intro 6462
gen 6463
gen 6464
gen 6465
gen 6466
mp 415 6455 6467
intro 6468
spec 348 1 950
mp 347 6470 950
imp 5446 89
all 6472
imp 6473 89
imp 5459 89
all 6475
imp 6476 89
subst 520 5 198 950 3748
= 7 173
imp 6479 89
all 6480
imp 6481 89
+ 5833 5
= 6483 132
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 89
all 6491
spec 367 1 950
spec 366 17 6493
= 7 437
imp 6495 89
all 6496
imp 6497 89
+ 5844 1
= 6499 439
imp 6500 89
imp 6498 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
= 7 440
imp 6510 89
all 6511
imp 6512 89
+ 445 1
= 6514 734
imp 6515 89
imp 6513 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
spec 6522 1 950
= 174 350
imp 6526 89
all 6527
imp 6528 89
imp 6529 6485
imp 6530 89
spec 6504 5 950
mp 6529 950 950
mp 6484 6533 950
intro 6534
mp 6531 6532 6535
intro 6536
mp 6506 6525 6537
intro 6538
mp 6524 950 6539
intro 6540
gen 6541
mp 6486 950 6542
intro 6543
dne 6544
intro 6545
mp 6487 950 950
intro 6547
intro 6548
mp 6489 950 6549
intro 6550
dne 6551
mp 6487 6546 6552
intro 6553
mp 6482 950 950
intro 6555
intro 6556
mp 6489 950 6557
intro 6558
dne 6559
mp 6482 6554 6560
intro 6561
mp 6490 6562 950
mp 6509 950 6563
intro 6564
gen 6565
mp 6492 6494 6566
intro 6567
dne 6568
subst 6477 198 5 6478 6569
mp 6474 950 6570
intro 6571
gen 6572
mp 201 6471 6573
intro 6574
dne 6575
intro 6576
gen 6577
gen 6578
mp 386 6469 6579
intro 6580
= 356 173
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 354 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 366 6591
all 6592
= 6483 0
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 6482 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
ind 366
+ 58 0
= 6605 0
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 228 6610
imp 6611 89
spec 6601 0 950
spec 228 1 950
mp 228 950 6614
* 198 0
+ 6616 0
= 6617 0
spec 6607 0 950
* 6 0
+ 6620 0
= 6621 1
mul0 198
law 6623
add0 6616
law 6625
subst 6622 6616 0 6624 6626
mp 6618 6619 6627
intro 6628
mp 6609 6615 6629
intro 6630
mp 6612 6613 6631
intro 6632
mp 6603 6604 6633
+ 448 5
= 6635 350
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6498 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
mp 360 950 950
intro 6646
intro 6647
mp 362 950 6648
intro 6649
dne 6650
* 440 1
+ 6652 5
= 6653 437
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6513 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 6 350
imp 6664 89
s 173
+ 6666 1
= 6667 437
imp 6668 89
all 6669
imp 6670 89
+ 448 173
= 6672 350
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
spec 6661 6 950
= 174 437
imp 6681 89
all 6682
imp 6683 89
= 173 1
imp 6685 89
s 350
+ 6687 1
= 6688 5
imp 6689 89
all 6690
imp 6691 89
imp 6686 6692
imp 4357 6693
spec 215 6 950
spec 6694 350 6695
mp 6684 6696 950
mp 6665 6697 950
mp 6671 950 6698
+ 355 6
= 6700 173
spec 6674 1 950
+ 445 173
= 6703 1
s 356
+ 445 17
s 6706
= 6707 198
refl 6705
law 6709
subst 6708 356 17 950 6710
addS 355 5
law 6712
subst 6704 6705 173 6711 6713
mp 6701 6702 6714
intro 6715
mp 6676 6699 6716
intro 6717
mp 6679 6680 6718
intro 6719
mp 6663 950 6720
intro 6721
+ 448 0
= 6723 350
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 2663 6728
imp 6729 89
spec 6661 0 950
spec 228 117 950
mp 2663 950 6732
* 350 198
+ 6734 0
= 6735 173
spec 6725 198 950
+ 6260 0
= 6738 1
+ 355 350
= 6103 1
+ 64 1
+ 64 173
= 6742 6743
= 1 437
= 1 173
refl 6
law 6747
subst 6746 6 350 950 6748
refl 350
law 6750
subst 6745 350 6 6749 6751
+ 58 6
refl 6753
law 6754
subst 6744 6 350 6752 6755
subst 6741 6700 173 6714 6756
mulS 350 1
law 6758
add0 6734
law 6760
subst 6739 6734 6740 6759 6761
subst 6739 6740 173 6757 6762
mp 6736 6737 6763
intro 6764
mp 6727 6733 6765
intro 6766
mp 6730 6731 6767
intro 6768
mp 6663 950 6769
intro 6770
mp 6665 6722 6771
intro 6772
dne 6773
mp 6663 950 6774
intro 6775
gen 6776
mp 359 6651 6777
intro 6778
dne 6779
intro 6780
mp 354 950 950
intro 6782
intro 6783
mp 362 950 6784
intro 6785
dne 6786
mp 354 6781 6787
mp 6645 950 6788
intro 6789
gen 6790
mp 365 950 6791
intro 6792
dne 6793
intro 6794
gen 6795
mp 6593 6634 6796
gen 6797
mp 368 6581 6798
intro 6799
spec 203 1 950
mp 197 6801 5374
intro 6802
gen 6803
mp 349 6800 6804
intro 6805
= 649 4390
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
= 1931 3447
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
spec 6818 1 950
= 323 321
spec 6808 5 950
+ 132 1776
= 1 6824
refl 321
law 6826
subst 6825 321 323 950 6827
mp 6822 6823 6828
intro 6829
mp 6810 6821 6830
intro 6831
mp 6820 950 6832
intro 6833
gen 6834
mp 326 950 6835
intro 6836
dne 6837
mp 6813 950 6838
intro 6839
gen 6840
mp 329 950 6841
intro 6842
dne 6843
intro 6844
gen 6845
gen 6846
gen 6847
mp 343 6806 6848
intro 6849
= 322 117
imp 6851 89
all 6852
imp 6853 89
+ 117 151
= 322 6855
imp 6856 89
all 6857
imp 6858 89
= 322 151
imp 6860 89
all 6861
imp 6862 89
= 571 4580
imp 6864 89
all 6865
imp 6866 89
= 571 132
imp 6868 89
all 6869
imp 6870 89
imp 6867 6871
imp 4624 6872
= 737 18
imp 6874 89
all 6875
imp 6876 89
= 737 17
imp 6878 89
all 6879
imp 6880 89
imp 6877 6881
imp 4665 6882
all 6883
spec 302 117 950
spec 6884 17 6885
spec 6873 153 6886
= 153 153
spec 6861 5 950
refl 153
law 6890
mp 6888 6889 6891
intro 6892
mp 6863 6887 6893
= 281 304
spec 6857 1 950
= 320 1
= 1 6855
refl 304
law 6899
subst 6898 304 305 950 6900
+ 0 320
= 1 6902
= 6902 1
+ 0 1080
spec 3 1080 950
= 6902 2
spec 2233 1 2234
refl 305
law 6909
subst 6907 281 1080 6908 6910
subst 6904 6905 1080 6906 6911
subst 6903 305 1080 6912 6910
subst 6897 1080 305 6913 6908
subst 6897 305 304 6901 6914
mp 6895 6896 6915
intro 6916
mp 6859 6894 6917
mp 6854 950 6918
intro 6919
gen 6920
mp 308 950 6921
intro 6922
dne 6923
mp 285 950 6924
intro 6925
gen 6926
mp 311 950 6927
intro 6928
dne 6929
intro 6930
gen 6931
gen 6932
mp 319 6850 6933
intro 6934
= 281 4419
imp 6936 89
all 6937
imp 6938 89
= 322 17
imp 6940 89
all 6941
imp 6942 89
= 322 18
imp 6944 89
all 6945
imp 6946 89
imp 6947 3025
imp 6943 6948
= 571 17
imp 6950 89
all 6951
imp 6952 89
= 571 18
imp 6954 89
all 6955
imp 6956 89
imp 6957 4624
imp 6953 6958
all 6959
spec 297 17 950
spec 6960 1 6961
spec 6949 5 6962
mp 293 6963 950
spec 4371 1 5550
subst 3025 8 13 6965 950
mp 6939 6964 6966
intro 6967
intro 6968
gen 6969
gen 6970
gen 6971
mp 303 6935 6972
intro 6973
= 322 602
imp 6975 89
all 6976
= 571 117
imp 6978 89
all 6979
imp 6980 89
+ 4786 1
= 6982 132
imp 6983 89
all 6984
imp 6985 89
spec 92 132 950
subst 4665 0 17 5412 6987
intro 6988
= 118 0
imp 6990 89
all 6991
imp 6992 89
spec 279 17 950
+ 0 132
= 4523 6995
imp 6996 89
all 6997
imp 6998 89
+ 0 5
= 4981 7000
imp 7001 89
all 7002
imp 7003 89
= 133 0
imp 7005 89
all 7006
imp 7007 89
imp 7004 7008
+ 4593 1
= 7010 18
imp 7011 89
all 7012
imp 7013 89
imp 7014 5138
all 7015
spec 171 17 950
spec 7016 0 7017
spec 7009 117 7018
= 6982 6995
imp 7020 89
all 7021
imp 7022 89
= 4523 4786
imp 7024 89
all 7025
imp 7026 89
+ 439 132
= 4537 7028
imp 7029 89
all 7030
imp 7031 89
+ 7028 1
= 7033 5
imp 7034 89
all 7035
imp 7036 89
imp 7037 4549
imp 7032 7038
+ 0 117
spec 4564 602 4565
spec 7039 7040 7041
= 570 602
= 4522 1
imp 7044 4549
spec 115 570 950
spec 7045 602 7046
= 1 4786
spec 2053 17 2054
refl 602
law 7050
subst 7048 602 570 7049 7051
mp 7043 7047 7052
mp 7027 7042 7053
= 133 6995
imp 7055 89
all 7056
imp 7057 89
= 7033 439
imp 7059 89
all 7060
imp 7061 89
imp 4579 7037
imp 7062 7063
+ 734 439
+ 7065 1
= 7066 17
imp 7067 89
all 7068
imp 7069 89
= 7066 5
imp 7071 89
all 7072
imp 7073 89
imp 113 7074
imp 7070 7075
all 7076
spec 130 602 950
spec 7077 117 7078
spec 7064 7040 7079
mp 6986 7080 950
= 117 7040
imp 3178 4579
spec 115 117 950
spec 7083 7040 7084
= 1 6995
spec 3 117 950
refl 7040
law 7088
subst 7086 7040 117 7087 7089
mp 7082 7085 7090
mp 7058 7081 7091
mp 7023 7054 7092
mp 6999 7019 7093
mp 6993 6994 7094
mp 387 6989 7095
intro 7096
= 3173 132
imp 7098 89
all 7099
imp 7100 89
= 6982 568
imp 7102 89
all 7103
imp 7104 89
= 7033 1774
imp 7106 89
all 7107
imp 7108 89
+ 1774 1
= 7110 5
imp 7111 89
all 7112
imp 7113 89
imp 7114 7037
imp 7109 7115
spec 7077 322 7078
spec 7116 117 7117
= 602 322
= 4786 1
imp 7120 7037
spec 115 602 950
spec 7121 322 7122
= 1 568
refl 322
law 7125
subst 7124 322 602 950 7126
mp 7119 7123 7127
mp 7105 7118 7128
= 5243 132
imp 7130 89
all 7131
imp 7132 89
= 3173 1776
imp 7134 89
all 7135
imp 7136 89
= 7110 1463
imp 7138 89
all 7139
imp 7140 89
+ 1463 1
= 7142 5
imp 7143 89
all 7144
imp 7145 89
imp 7146 7114
imp 7141 7147
+ 3887 1
= 7149 17
imp 7150 89
all 7151
imp 7152 89
= 7149 5
imp 7154 89
all 7155
imp 7156 89
imp 113 7157
imp 7153 7158
all 7159
spec 130 322 950
spec 7160 320 7161
spec 7148 117 7162
= 3935 734
imp 7164 89
all 7165
imp 7166 89
= 7110 735
imp 7168 89
all 7169
imp 7170 89
imp 113 7171
imp 7167 7172
= 4182 1667
imp 7174 89
all 7175
imp 7176 89
+ 1794 1
= 7178 1668
imp 7179 89
all 7180
imp 7181 89
imp 113 7182
imp 7177 7183
all 7184
= 4237 117
imp 7186 89
all 7187
imp 7188 89
+ 3892 1
= 7190 153
imp 7191 89
all 7192
imp 7193 89
imp 113 7194
imp 7189 7195
all 7196
all 7197
spec 162 132 950
spec 7198 132 7199
spec 7185 1 7200
spec 7173 5 7201
spec 97 132 950
mp 4590 7202 7203
mp 209 7204 6376
mp 7137 7163 7205
= 320 117
= 1776 1
imp 7208 7146
spec 115 320 950
spec 7209 117 7210
mp 7207 7211 950
mp 7133 7206 7212
mp 7101 7129 7213
mp 6986 7097 7214
mp 6981 950 7215
intro 7216
= 737 132
imp 7218 89
all 7219
imp 7220 89
spec 7219 1 950
= 4390 4786
+ 1 735
= 7224 2052
= 735 132
imp 7225 7226
+ 1 1794
= 7228 13
= 1794 5
imp 7229 7230
all 7231
spec 46 571 950
spec 7232 117 7233
spec 7227 132 7234
= 736 1
+ 1776 571
+ 1463 735
= 7238 1
* 439 25
* 734 140
= 7241 1
= 7241 737
refl 7240
law 7244
subst 7243 25 5 950 7245
subst 7242 568 4786 950 7246
= 1 7241
* 734 118
+ 1463 737
= 7249 7250
* 1667 8
+ 1668 1670
= 7252 7253
all 7254
spec 74 439 950
spec 7255 17 7256
spec 7251 1 7257
subst 7248 7240 7237 7258 7245
subst 7239 7240 4786 7247 7259
= 736 7224
= 1 1463
refl 1776
law 7263
subst 7262 1776 132 950 7264
refl 4390
law 7266
subst 7261 132 1776 7265 7267
subst 7236 7237 4786 7260 7268
mp 7223 7235 7269
mp 6978 7222 7270
intro 7271
mp 7221 950 7272
intro 7273
gen 7274
mp 112 950 7275
intro 7276
dne 7277
mp 6981 950 7278
intro 7279
mp 205 7217 7280
intro 7281
dne 7282
mp 6981 950 7283
intro 7284
gen 7285
mp 6977 950 7286
intro 7287
dne 7288
mp 6943 950 7289
intro 7290
gen 7291
mp 284 950 7292
intro 7293
dne 7294
intro 7295
intro 7296
gen 7297
gen 7298
gen 7299
mp 298 6974 7300
intro 7301
spec 219 1 950
spec 218 0 7303
mp 278 7304 950
mp 102 7305 5153
intro 7306
gen 7307
mp 280 7302 7308
intro 7309
spec 1206 1 950
subst 520 5 260 950 3748
subst 1104 260 5 7312 1156
mp 265 7311 7313
intro 7314
mp 1208 950 7315
intro 7316
gen 7317
mp 263 950 7318
intro 7319
dne 7320
intro 7321
mp 269 950 7322
spec 939 1 950
= 1 1060
subst 7325 242 5 950 1154
subst 481 242 260 1156 7326
mp 261 7324 7327
intro 7328
mp 941 950 7329
intro 7330
gen 7331
mp 267 950 7332
intro 7333
dne 7334
intro 7335
mp 270 7323 7336
intro 7337
gen 7338
mp 274 7310 7339
intro 7340
= 8 51
imp 7342 89
all 7343
imp 7344 89
spec 218 51 7303
spec 222 1 950
spec 221 51 7347
mp 251 950 950
intro 7349
intro 7350
mp 253 950 7351
intro 7352
dne 7353
spec 228 51 950
mp 237 7354 7355
mp 241 950 950
intro 7357
intro 7358
mp 249 7356 7359
intro 7360
dne 7361
mp 241 7348 7362
mp 7345 7346 7363
mp 347 7364 5158
intro 7365
intro 7366
gen 7367
gen 7368
mp 259 7341 7369
intro 7370
gen 5400
mp 229 7371 7372
intro 7373
+ 17 51
+ 7375 1
+ 5 51
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
= 4981 18
imp 7382 89
all 7383
imp 7384 89
imp 7385 4512
all 7386
spec 171 5 950
spec 7387 1 7388
spec 169 51 7389
= 174 7377
imp 7391 89
all 7392
imp 7393 89
= 7376 173
imp 7395 89
all 7396
imp 7397 89
+ 117 51
+ 7399 1
= 7400 350
imp 7401 89
all 7402
imp 7403 89
= 7400 5
imp 7405 89
all 7406
imp 7407 89
imp 4357 7408
imp 7404 7409
+ 1 51
+ 132 51
+ 7412 1
= 7413 17
imp 7414 89
all 7415
imp 7416 89
= 7413 5
imp 7418 89
all 7419
imp 7420 89
imp 113 7421
imp 7417 7422
all 7423
spec 130 7377 950
spec 7424 6 7425
spec 7410 7411 7426
= 7377 6
= 7375 1
imp 7429 7408
spec 115 7377 950
spec 7430 6 7431
spec 4371 51 5550
= 1 7375
s 4795
s 3768
= 7436 198
refl 7435
law 7438
subst 7437 4795 5 4798 7439
addS 5 0
law 7441
subst 7429 7435 6 7440 7442
refl 7377
law 7444
subst 7434 7377 6 7443 7445
subst 6685 7377 1127 7433 7446
subst 6746 6 1127 7447 6748
subst 7429 1127 6 7448 7433
mp 7428 7432 7449
mp 7398 7427 7450
= 7 7377
imp 7452 89
all 7453
imp 7454 89
imp 191 4357
imp 5813 7456
spec 4366 198 4367
spec 7457 7411 7458
mp 178 7459 950
= 198 7411
= 6 1
imp 7462 191
spec 115 198 950
spec 7463 7411 7464
= 1 7377
spec 15 1 950
spec 14 51 7467
refl 7411
law 7469
subst 7466 7411 224 7468 7470
= 7377 1
s 1634
= 7435 198
add0 1
law 7475
refl 7473
law 7477
subst 7474 1634 1 7476 7478
addS 1 0
law 7480
subst 7472 7473 198 7479 7481
subst 7466 7411 198 7482 7470
subst 7462 7411 224 7468 7483
subst 7462 224 7411 7471 7484
mp 7461 7465 7485
mp 7455 7460 7486
mp 7394 7451 7487
mp 7381 7390 7488
intro 7489
gen 7490
gen 7491
mp 223 7374 7492
intro 7493
spec 4366 1 4367
spec 4421 5 7495
imp 482 4357
imp 126 7497
spec 215 5 950
spec 7498 1 7499
mp 113 7500 950
mp 192 7501 950
mp 191 7496 7502
mp 209 7503 950
mp 4446 4447 7504
intro 7505
dne 7506
intro 7507
intro 7508
gen 7509
gen 7510
mp 220 7494 7511
intro 7512
mp 197 6801 950
= 438 117
imp 7515 89
all 7516
imp 7517 89
spec 7516 1 950
+ 437 5
= 7520 1
= 1 138
refl 140
law 7523
subst 7522 140 17 950 7524
subst 493 17 140 7525 5411
= 7520 133
+ 51 3980
+ 117 198
+ 132 6
= 1 7530
= 7530 1
+ 117 224
+ 132 1127
= 7534 1
+ 51 118
+ 51 4580
= 7537 224
spec 2053 1 2054
refl 7536
law 7540
subst 7538 118 3980 7539 7541
+ 132 224
+ 51 133
= 7543 7544
+ 439 8
+ 5 2124
= 7546 7547
all 7548
spec 34 117 950
spec 7549 51 7550
spec 7545 1 7551
subst 7535 7536 7528 7542 7552
= 7530 133
refl 7529
law 7555
subst 7554 198 224 7484 7556
subst 7532 7533 7528 7553 7557
subst 7531 7529 7528 7558 7556
+ 51 117
+ 7560 1
+ 51 132
+ 7562 5
= 7563 1
+ 7562 1
= 7565 7544
+ 1127 1
+ 51 8
= 7567 7568
all 7569
spec 23 51 950
spec 7570 117 7571
spec 7566 1 7572
subst 7564 7536 7528 7542 7573
= 7520 13
= 437 1
spec 2053 51 2054
= 1 7412
= 7412 1
s 3779
s 4830
= 7581 198
refl 7580
law 7583
subst 7582 3779 117 3781 7584
addS 117 0
law 7586
subst 7579 7580 350 7585 7587
refl 7399
law 7589
subst 7578 7399 350 7588 7590
subst 7576 7399 7560 7577 7591
refl 460
law 7593
subst 7575 350 7560 7592 7594
subst 7521 7561 7528 7574 7595
subst 7521 7528 7529 7559 7596
subst 7527 198 5 6478 7597
subst 7521 140 17 7526 7598
mp 2536 7519 7599
intro 7600
mp 7518 950 7601
intro 7602
gen 7603
mp 201 7514 7604
intro 7605
dne 7606
mp 2539 950 7607
intro 7608
= 117 118
subst 7610 0 1 4706 4712
subst 4698 25 5 950 7611
mp 37 950 7612
intro 7613
dne 7614
mp 2539 950 7615
intro 7616
mp 197 7609 7617
intro 7618
dne 7619
mp 2539 950 7620
intro 7621
gen 7622
mp 112 950 7623
intro 7624
dne 7625
intro 7626
intro 7627
gen 7628
gen 7629
mp 216 7513 7630
intro 7631
imp 191 89
= 8 173
imp 7634 89
all 7635
imp 7636 89
imp 7633 7637
all 7638
imp 211 7639
all 7640
imp 102 89
imp 7642 278
all 7643
ind 211
mp 102 950 5153
intro 7646
dne 7647
intro 7648
gen 7649
mp 7644 7645 7650
= 25 350
imp 7652 89
all 7653
imp 7654 89
= 8 437
imp 7656 89
all 7657
imp 7658 89
spec 180 1 950
spec 179 17 7660
imp 4353 89
imp 7662 5822
spec 7663 1 950
imp 4353 5781
spec 180 17 950
spec 7665 1 7666
mp 126 7667 950
subst 2667 198 5 6478 7668
mp 2539 950 7669
intro 7670
mp 4482 7664 7671
mp 4322 7661 7672
subst 7659 198 5 6478 7673
mp 7655 950 7674
intro 7675
gen 7676
mp 201 7514 7677
intro 7678
dne 7679
mp 7637 950 7680
intro 7681
= 8 350
imp 7683 89
all 7684
imp 7685 89
spec 102 6 950
subst 7686 0 1 4706 7687
mp 7637 950 7688
intro 7689
mp 197 7682 7690
intro 7691
dne 7692
intro 7693
gen 7694
intro 7695
gen 7696
mp 7641 7651 7697
mp 212 7632 7698
intro 7699
= 198 0
imp 7701 89
= 6 198
imp 7703 89
all 7704
imp 7705 89
imp 7702 7706
imp 203 7707
all 7708
imp 3054 89
= 0 198
imp 7711 89
all 7712
imp 7713 89
imp 7710 7714
ind 203
mp 3054 950 3105
intro 7717
dne 7718
intro 7719
mp 7715 7716 7720
= 198 198
spec 7704 1 950
refl 198
law 7724
mp 7722 7723 7725
intro 7726
intro 7727
intro 7728
gen 7729
mp 7709 7721 7730
mp 204 7700 7731
intro 7732
mp 191 7496 950
spec 115 1 950
spec 114 5 7735
mp 232 7736 3749
mp 209 7734 7737
mp 4446 4447 7738
intro 7739
intro 7740
gen 7741
gen 7742
mp 195 7733 7743
intro 7744
nz 1
law 7746
+ 5 198
= 7748 4795
+ 1 6
= 7750 1634
= 6 0
imp 7751 7752
+ 1 173
= 7754 13
= 173 5
imp 7755 7756
all 7757
spec 46 198 950
spec 7758 0 7759
spec 7753 5 7760
+ 17 6
= 7762 1
+ 173 5
= 7764 1
subst 7765 5 4795 4801 950
+ 51 13
= 1 7764
+ 51 17
+ 7769 5
= 7770 1
+ 51 18
= 7772 224
refl 7568
law 7774
subst 7773 8 13 6965 7775
+ 7769 1
+ 51 25
= 7777 7778
spec 7570 5 7571
spec 7779 1 7780
subst 7771 7568 7767 7776 7781
= 7764 13
refl 7
law 7784
subst 7783 6 1127 7447 7785
subst 7765 7567 7767 7782 7786
subst 7768 7 7767 7787 7785
+ 5 224
+ 17 1127
= 7790 1
+ 17 224
= 7792 7778
+ 117 8
+ 5 118
= 7794 7795
all 7796
spec 34 5 950
spec 7797 51 7798
spec 7793 1 7799
subst 7791 7568 7767 7776 7800
= 7762 25
refl 7748
law 7803
subst 7802 198 224 7484 7804
subst 7763 7789 7767 7801 7805
subst 7763 7767 7 7788 7806
subst 7763 7 4795 7766 7807
mp 7749 7761 7808
mp 7701 7747 7809
mp 89 950 7810
intro 7811
gen 7812
mp 184 950 7813
intro 7814
dne 7815
intro 7816
gen 7817
mp 187 7745 7818
intro 7819
spec 5811 1 950
+ 350 5
= 7822 198
subst 520 5 25 4684 3748
= 7822 1
+ 51 42
s 25
s 140
= 1 7828
= 7828 1
+ 42 51
+ 629 51
= 7832 1
+ 1 7769
= 7789 7568
spec 34 1 950
spec 33 51 7836
spec 7835 17 7837
+ 1 7375
+ 5 7399
= 7840 8
spec 3981 51 3982
refl 7839
law 7843
subst 7841 7375 7769 7842 7844
= 4448 7795
spec 23 1 950
spec 22 17 7847
spec 7846 51 7848
subst 7833 7839 7834 7845 7849
subst 7833 7834 7826 7838 7850
s 42
= 1 7832
+ 42 0
s 7854
+ 629 0
s 7856
= 7857 198
add0 42
law 7859
refl 7855
law 7861
subst 7858 7854 42 7860 7862
addS 42 0
law 7864
subst 7833 7855 7852 7863 7865
refl 7831
law 7867
subst 7853 7831 7852 7866 7868
= 7828 198
refl 7827
law 7871
subst 7870 25 42 3983 7872
subst 7830 7852 7831 7869 7873
subst 7830 7831 7826 7851 7874
subst 7829 7827 7826 7875 7872
+ 7560 5
= 7877 1
+ 51 140
= 7879 224
refl 7778
law 7881
subst 7880 25 42 3983 7882
= 7561 7536
spec 7570 17 7571
spec 7884 1 7885
subst 7878 7778 7826 7883 7886
= 7822 13
= 350 1
= 1 7399
= 7399 1
= 7580 198
refl 7436
law 7893
subst 7892 3768 17 3770 7894
addS 17 0
law 7896
subst 7891 7436 173 7895 7897
refl 7375
law 7899
subst 7890 7375 173 7898 7900
subst 7889 7375 7769 7842 7901
refl 174
law 7903
subst 7888 173 7769 7902 7904
subst 7825 7777 7826 7887 7905
subst 7825 7826 7827 7876 7906
subst 7823 25 5 7824 7907
mp 175 7821 7908
intro 7909
mp 5813 950 7910
intro 7911
gen 7912
mp 112 950 7913
intro 7914
dne 7915
intro 7916
gen 7917
gen 7918
mp 181 7820 7919
intro 7920
spec 135 1 950
+ 118 5
= 7923 18
= 4981 118
= 4580 117
imp 7925 7926
= 4592 8
= 4591 5
imp 7928 7929
all 7930
spec 40 118 950
spec 7931 17 7932
spec 7927 5 7933
+ 4580 17
= 7935 1
+ 1 629
+ 138 5
= 1 7938
= 7938 1
+ 567 5
= 7941 1
+ 5 3980
spec 7797 1 7798
spec 32 117 7944
+ 17 4580
= 7946 25
refl 7795
law 7948
subst 7947 118 3980 7539 7949
+ 17 133
= 4457 7951
= 164 7794
all 7953
spec 23 5 950
spec 7954 117 7955
spec 7952 1 7956
subst 7942 7795 7943 7950 7957
subst 7942 7943 7937 7945 7958
= 7938 13
refl 164
law 7961
subst 7960 140 629 4272 7962
subst 7940 4448 7937 7959 7963
subst 7939 164 7937 7964 7962
+ 3980 5
+ 4327 17
= 7967 1
+ 1 140
+ 5 138
= 7970 8
refl 7969
law 7972
subst 7971 140 629 4272 7973
+ 4327 1
= 7975 4966
spec 22 117 7847
spec 7976 5 7977
subst 7968 7969 7937 7974 7978
= 7935 42
refl 7923
law 7981
subst 7980 118 3980 7539 7982
subst 7936 7966 7937 7979 7983
subst 7936 7937 164 7965 7984
subst 7936 164 18 950 7985
mp 7924 7934 7986
mp 119 7922 7987
intro 7988
mp 137 950 7989
intro 7990
gen 7991
mp 167 950 7992
intro 7993
dne 7994
intro 7995
gen 7996
gen 7997
gen 7998
mp 172 7921 7999
intro 8000
+ 888 1
= 8002 151
imp 8003 89
all 8004
imp 8005 89
+ 1666 1
= 8007 888
imp 8008 89
all 8009
imp 8010 89
+ 1056 322
+ 888 8012
= 8013 151
spec 8009 8012 950
+ 863 64
+ 1666 8016
= 8017 1080
= 1 4605
refl 4593
law 8020
subst 8019 4593 132 950 8021
subst 2620 132 4593 8022 5941
* 4605 5
+ 863 8024
+ 1666 8025
* 4605 1
= 8026 8027
= 1 4580
refl 118
law 8030
subst 8029 118 17 950 8031
subst 493 17 118 8032 5411
= 8026 1
+ 1056 1890
+ 1961 8035
+ 64 8036
* 4593 118
* 4605 4580
= 1 8039
= 8039 1
* 4334 3980
+ 17 734
* 8043 4327
= 8044 1
+ 64 1056
+ 1961 1890
+ 8046 8047
+ 1224 863
+ 1963 1901
+ 8049 8050
= 8051 1
+ 1056 8047
+ 64 8053
+ 863 8050
+ 1224 8055
= 8056 1256
+ 863 2042
+ 863 1
+ 1963 8059
= 8058 8060
+ 1890 8
+ 5 2139
= 8062 8063
all 8064
spec 34 1056 950
spec 8065 1961 8066
spec 8061 1890 8067
refl 8054
law 8069
subst 8057 8053 8036 8068 8070
+ 8049 1
+ 1224 8059
= 8072 8073
+ 865 5
+ 8075 1
+ 865 8
= 8076 8077
all 8078
spec 23 64 950
spec 8079 1056 8080
spec 8074 8047 8081
subst 8052 8054 8037 8071 8082
* 5 3980
* 439 3980
+ 8084 8085
* 17 4327
* 734 4327
+ 8087 8088
= 8089 1
+ 8046 8085
+ 8049 8088
= 8092 8072
= 8088 1
+ 571 888
+ 735 1666
= 8096 1
+ 1961 888
+ 1963 1666
= 8099 2042
spec 1955 117 1956
refl 8098
law 8102
subst 8100 888 1890 8101 8103
+ 1 1666
= 8096 8105
refl 8095
law 8107
subst 8106 571 1961 1973 8108
subst 8097 8098 8047 8104 8109
* 734 8
+ 735 737
= 8111 8112
spec 7255 1 7256
spec 8113 117 8114
subst 8094 8095 8047 8110 8115
refl 8091
law 8117
subst 8093 8085 8047 8116 8118
+ 1 8088
= 8089 8120
= 8087 1
+ 59 1056
+ 69 863
+ 1 863
= 8124 8125
= 70 1052
spec 66 5 950
spec 8127 1 8128
refl 8123
law 8130
subst 8126 59 64 8129 8131
all 1095
spec 74 5 950
spec 8133 1 8134
spec 72 117 8135
subst 8122 8123 8046 8132 8136
refl 8086
law 8138
subst 8121 8084 8046 8137 8139
subst 8090 8091 8048 8119 8140
* 8043 1
+ 70 737
= 8142 8143
* 140 1
+ 281 59
= 8145 8146
all 8147
spec 80 5 950
spec 8148 439 8149
spec 8144 3980 8150
subst 8045 8086 8048 8141 8151
subst 8045 8048 8037 8083 8152
* 4334 118
* 8043 4580
= 8155 8142
refl 8154
law 8157
subst 8156 118 3980 7539 8158
* 1 4580
= 8039 8160
spec 4053 5 4054
refl 8038
law 8163
subst 8161 4593 4334 8162 8164
subst 8041 8154 8042 8159 8165
subst 8041 8042 8037 8153 8166
subst 8040 8038 8037 8167 8164
+ 1961 1056
+ 64 8169
+ 1890 8170
+ 1963 863
+ 1224 8172
+ 1901 8173
= 8174 1
+ 1890 8169
+ 64 8176
+ 1901 8172
+ 1224 8178
= 8179 1256
= 8178 1
+ 1890 1056
+ 1961 8182
+ 1901 863
+ 1963 8184
= 8185 2042
+ 1901 1
+ 1 1901
= 8187 8188
spec 15 1890 950
spec 8189 1056 8190
refl 8183
law 8192
subst 8186 8182 8035 8191 8193
+ 1901 2042
+ 1963 8187
= 8195 8196
* 439 1667
+ 8198 8
+ 8198 1
+ 5 8200
= 8199 8201
all 8202
spec 34 1890 950
spec 8203 1961 8204
spec 8197 1056 8205
subst 8181 8183 8036 8194 8206
refl 8177
law 8208
subst 8180 8176 8036 8207 8209
+ 1901 1256
+ 1224 8187
= 8211 8212
spec 8203 64 8204
spec 8213 8169 8214
subst 8175 8177 8037 8210 8215
* 4593 1
+ 1056 8217
+ 1890 8218
+ 1901 8025
= 8220 8187
= 8025 1
+ 64 1961
+ 1056 8223
+ 1224 1963
+ 863 8225
= 8226 1
+ 1056 1961
+ 64 8228
+ 863 1963
+ 1224 8230
= 8231 1256
= 8059 8125
spec 15 1056 950
spec 8233 1961 8234
refl 8229
law 8236
subst 8232 8228 8169 8235 8237
+ 863 1256
= 8239 8073
spec 8065 64 8066
spec 8240 1961 8241
subst 8227 8229 8170 8238 8242
= 8025 8059
= 8024 1
* 4334 1
* 8043 5
= 8247 1
+ 59 571
+ 69 735
= 8250 1
+ 64 571
+ 1224 735
= 8253 1256
refl 8252
law 8255
subst 8254 571 1961 1973 8256
= 8250 7224
refl 8249
law 8259
subst 8258 59 64 8129 8260
subst 8251 8252 8223 8257 8261
spec 8144 1 8150
subst 8248 8249 8223 8262 8263
= 8024 64
refl 8217
law 8266
subst 8265 4593 4334 8162 8267
subst 8245 8246 8223 8264 8268
refl 8218
law 8270
subst 8244 8217 8223 8269 8271
subst 8222 8224 8170 8243 8272
refl 8219
law 8274
subst 8221 8218 8170 8273 8275
+ 1 8025
= 8026 8277
+ 888 8218
refl 8279
law 8280
subst 8278 888 1890 8101 8281
subst 8034 8219 8171 8276 8282
subst 8034 8171 8037 8216 8283
subst 8034 8037 8038 8168 8284
subst 8028 118 17 8033 8285
subst 8018 4593 132 8023 8286
mp 8014 8015 8287
intro 8288
mp 8011 950 8289
intro 8290
gen 8291
mp 121 950 8292
intro 8293
dne 8294
mp 8006 950 8295
intro 8296
gen 8297
mp 136 950 8298
intro 8299
dne 8300
intro 8301
intro 8302
gen 8303
gen 8304
gen 8305
gen 8306
mp 163 8001 8307
intro 8308
+ 439 117
+ 8310 1
= 8311 138
imp 8312 89
all 8313
imp 8314 89
+ 734 132
+ 8316 1
= 8317 8310
imp 8318 89
all 8319
imp 8320 89
+ 8310 8
= 8322 138
spec 8319 8 950
+ 8316 18
= 8325 3980
= 8325 4606
= 8325 1
+ 5 4920
+ 1 8329
+ 4593 118
+ 4605 4580
= 1 8332
= 8332 1
+ 4334 3980
+ 8043 4327
= 8336 1
+ 1 4920
+ 5 8338
spec 32 4920 7944
+ 439 3980
+ 5 8341
+ 734 4327
+ 17 8343
= 8344 25
= 8343 1
+ 1 8310
+ 5 8316
= 8348 8
spec 4053 117 4054
refl 8347
law 8351
subst 8349 8310 4920 8350 8352
+ 1667 8
+ 5 4182
= 8354 8355
all 8356
spec 34 439 950
spec 8357 1 8358
spec 3937 117 8359
subst 8346 8347 8338 8353 8360
refl 8342
law 8362
subst 8345 8341 8338 8361 8363
+ 8043 1
+ 17 3935
= 8365 8366
spec 7954 439 7955
spec 8367 3980 8368
subst 8337 8342 8339 8364 8369
subst 8337 8339 8330 8340 8370
+ 4334 118
+ 8043 4580
= 8373 8365
refl 8372
law 8375
subst 8374 118 3980 7539 8376
+ 1 4580
= 8332 8378
refl 8331
law 8380
subst 8379 4593 4334 8162 8381
subst 8334 8372 8335 8377 8382
subst 8334 8335 8330 8371 8383
subst 8333 8331 8330 8384 8381
+ 4920 13
+ 4930 4419
= 8387 1
+ 1 4334
+ 117 8389
+ 5 8043
+ 132 8391
= 8392 1
+ 117 4334
+ 1 8394
+ 132 8043
+ 5 8396
= 8397 8
+ 132 25
= 8399 7951
spec 7549 5 7550
spec 8400 439 8401
refl 8395
law 8403
subst 8398 8394 8329 8402 8404
spec 7549 1 7550
spec 4967 4334 8406
subst 8393 8395 8330 8405 8407
+ 439 13
+ 117 8409
+ 734 4419
+ 132 8411
= 8412 133
= 8411 1
+ 1 4593
+ 5 4605
= 8416 8
refl 8415
law 8418
subst 8417 4593 4334 8162 8419
spec 3937 5 8359
subst 8414 8415 8389 8420 8421
refl 8410
law 8423
subst 8413 8409 8389 8422 8424
+ 4930 1
+ 132 3935
= 8426 8427
= 7010 7546
all 8429
spec 23 117 950
spec 8430 439 8431
spec 8428 13 8432
subst 8388 8410 8390 8425 8433
subst 8388 8390 8330 8408 8434
+ 4920 8
+ 4930 18
= 8437 8426
refl 8436
law 8439
subst 8438 8 13 6965 8440
+ 1 18
= 8325 8442
refl 8322
law 8444
subst 8443 8310 4920 8350 8445
subst 8328 8436 8386 8441 8446
subst 8328 8386 8330 8435 8447
subst 8328 8330 8331 8385 8448
subst 8327 118 17 8033 8449
subst 8326 4593 132 8023 8450
mp 8323 8324 8451
intro 8452
mp 8321 950 8453
intro 8454
gen 8455
mp 121 950 8456
intro 8457
dne 8458
mp 8315 950 8459
intro 8460
gen 8461
mp 136 950 8462
intro 8463
dne 8464
intro 8465
intro 8466
gen 8467
gen 8468
gen 8469
gen 8470
mp 150 8309 8471
intro 8472
= 4965 17
spec 5240 8 950
+ 439 18
= 8476 1
= 8476 13
= 1 4591
refl 4580
law 8480
subst 8479 4580 117 950 8481
refl 117
law 8483
subst 1546 117 4580 8482 8484
+ 1 4327
+ 4591 5
= 1 8487
= 8487 1
+ 4469 5
= 8490 1
+ 5 2052
spec 32 132 7944
+ 17 4593
= 8494 25
spec 2126 1 2127
refl 4966
law 8497
subst 8495 133 2052 8496 8498
+ 17 2124
= 4470 8500
spec 7954 132 7955
spec 8501 1 8502
subst 8491 4966 8492 8499 8503
subst 8491 8492 8486 8493 8504
= 8487 13
spec 2126 5 2127
refl 4981
law 8508
subst 8506 4580 4327 8507 8509
subst 8489 7975 8486 8505 8510
subst 8488 4981 8486 8511 8509
+ 132 13
+ 439 4419
= 8514 1
+ 5 4591
= 8516 8
refl 8378
law 8518
subst 8517 4580 4327 8507 8519
spec 3938 1 3939
spec 7548 5 8521
subst 8515 8378 8486 8520 8522
= 8476 2124
refl 4965
law 8525
subst 8524 8 13 6965 8526
subst 8477 8513 8486 8523 8527
subst 8477 8486 4981 8512 8528
subst 8478 4580 117 8485 8529
subst 8477 118 17 8033 8530
mp 8474 8475 8531
intro 8532
mp 5242 950 8533
intro 8534
gen 8535
mp 121 950 8536
intro 8537
dne 8538
mp 4512 950 8539
intro 8540
gen 8541
mp 121 950 8542
intro 8543
dne 8544
intro 8545
intro 8546
gen 8547
gen 8548
gen 8549
mp 131 8473 8550
intro 8551
= 4795 1
spec 111 0 950
= 3768 1
subst 8555 5 1 950 4798
mp 8553 8554 8556
intro 8557
intro 8558
gen 8559
gen 8560
mp 116 8552 8561
intro 8562
= 7411 198
spec 105 51 950
= 1 6
subst 8566 198 224 7484 7725
subst 7472 224 198 8567 7468
mp 8564 8565 8568
intro 8569
gen 8570
mp 108 8563 8571
intro 8572
spec 100 1 950
mp 3 8574 5614
intro 8575
gen 8576
mp 103 8573 8577
intro 8578
= 1634 1
spec 95 0 950
mp 8580 8581 7476
intro 8582
gen 8583
mp 98 8579 8584
intro 8585
* 1 0
= 8587 0
spec 90 0 950
mul0 1
law 8590
mp 8588 8589 8591
intro 8592
gen 8593
mp 93 8586 8594
intro 8595
* 69 198
* 5 198
* 17 8598
= 8597 8599
imp 84 8600
all 8601
* 59 0
* 5 8587
= 8603 8604
ind 84
* 69 0
= 8607 1
= 3113 70
= 1 3109
refl 8587
law 8611
subst 8610 8587 0 8591 8612
refl 3109
law 8614
subst 8609 0 8587 8613 8615
= 1 3113
subst 8617 3109 0 3121 8615
subst 2426 3109 8604 8616 8618
mul0 59
law 8620
subst 8608 0 8604 8619 8621
mp 8605 8606 8622
* 398 6
= 8624 1
+ 82 69
* 398 5
+ 8627 398
= 8628 1
+ 83 69
* 117 69
+ 8631 398
= 8632 1
+ 59 5
* 17 8634
+ 69 17
* 117 8636
= 8637 281
* 17 6
= 1 8639
mulS 5 1
law 8641
refl 8598
law 8643
subst 8640 8598 8634 8642 8644
refl 8635
law 8646
subst 8638 8634 8598 8645 8647
= 1 8637
* 117 373
+ 8631 281
= 8650 8651
spec 1099 59 1100
spec 8652 5 8653
subst 8649 8635 8630 8654 8647
subst 8633 8635 8599 8648 8655
+ 1 398
= 8628 8657
refl 8626
law 8659
subst 8658 82 83 950 8660
subst 8629 8630 8599 8656 8661
mulS 69 1
law 8663
subst 8625 8626 8599 8662 8664
intro 8665
gen 8666
mp 8602 8623 8667
gen 8668
gen 8669
mp 87 8596 8670
intro 8671
* 602 5
= 8673 1
* 1 18
* 5 602
= 8676 1
+ 1052 64
+ 1056 1224
= 8679 1
+ 70 64
+ 153 1224
= 8682 5116
spec 66 1 950
spec 65 5 8684
refl 8681
law 8686
subst 8683 64 59 8685 8687
+ 1 1224
= 8679 8689
spec 65 17 8684
refl 8678
law 8692
subst 8690 1052 70 8691 8693
subst 8680 8681 77 8688 8694
* 5 118
+ 1056 59
= 8696 8697
spec 74 1 950
spec 73 17 8699
spec 8698 5 8700
subst 8677 8678 77 8695 8701
* 602 1
* 1 602
= 8703 8704
spec 66 18 950
spec 8705 1 8706
subst 8674 8675 77 8702 8707
gen 8708
gen 8709
gen 8710
mp 81 8672 8711
intro 8712
* 17 7748
* 17 198
+ 69 8715
= 8714 8716
imp 72 8717
all 8718
* 5 1634
+ 59 3109
= 8720 8721
ind 72
* 17 4795
= 8724 1
= 69 1
+ 59 0
+ 69 0
= 8728 373
refl 8727
law 8730
subst 8729 0 3109 8618 8731
= 1 8728
add0 59
law 8734
subst 8733 8727 59 8735 8731
subst 8726 8727 8721 8732 8736
= 8724 70
refl 8720
law 8739
subst 8738 1634 1 7476 8740
subst 8725 59 8721 8737 8741
mp 8722 8723 8742
* 117 7762
= 8744 1
* 17 9
s 18
* 117 8747
= 8748 1
+ 68 17
* 117 18
+ 8751 117
= 8752 1
+ 71 17
+ 398 153
+ 8755 117
= 8756 1
+ 70 17
+ 69 8758
+ 153 117
+ 398 8760
= 8761 399
* 117 6
= 1 8763
mulS 17 1
law 8765
refl 8715
law 8767
subst 8764 8715 8758 8766 8768
refl 8759
law 8770
subst 8762 8758 8715 8769 8771
+ 8755 1
+ 398 5116
= 8773 8774
+ 5659 1
+ 465 8
= 8776 8777
all 8778
spec 23 69 950
spec 8779 70 8780
spec 8775 17 8781
subst 8757 8759 8716 8772 8782
= 8752 3980
refl 8750
law 8785
subst 8784 68 71 950 8786
subst 8753 8754 8716 8783 8787
mulS 17 8
law 8789
subst 8749 8750 8716 8788 8790
= 8744 281
addS 5 1
law 8793
refl 8714
law 8795
subst 8792 7748 9 8794 8796
subst 8745 8746 8716 8791 8797
intro 8798
gen 8799
mp 8719 8743 8800
gen 8801
gen 8802
mp 75 8713 8803
intro 8804
* 198 5
= 8598 8806
imp 65 8807
all 8808
= 8587 48
ind 65
= 3109 1
= 1 681
refl 48
law 8814
subst 8813 48 0 3772 8815
subst 8812 0 48 8816 8591
mp 8810 8811 8817
= 8639 1
= 8636 1
+ 64 5
* 6 17
= 1 8822
spec 62 1 950
spec 61 5 8824
refl 8806
law 8826
subst 8823 8806 8821 8825 8827
= 8636 42
refl 8634
law 8830
subst 8829 59 64 950 8831
subst 8820 8821 8806 8828 8832
subst 8819 8634 8806 8833 8642
intro 8834
gen 8835
mp 8809 8818 8836
gen 8837
mp 67 8805 8838
intro 8839
* 6 198
+ 8598 198
= 8841 8842
imp 61 8843
all 8844
+ 8587 0
= 6616 8846
ind 61
= 6620 1
= 1 3110
add0 8587
law 8851
refl 8846
law 8853
subst 8850 8846 8587 8852 8854
subst 2426 8587 8846 8855 8613
subst 8849 0 8846 8856 6624
mp 8847 8848 8857
* 173 6
= 8859 1
+ 5830 173
= 8861 1
+ 60 6
+ 69 5
+ 8864 173
= 8865 1
+ 60 5
s 8867
+ 8864 17
s 8869
= 8870 1
+ 8634 1
s 8872
+ 8636 5
s 8874
= 8875 1
+ 8634 198
+ 8636 6
= 8878 7750
refl 8877
law 8880
subst 8879 8634 8598 8645 8881
= 1 8878
addS 8634 1
law 8884
subst 8883 8877 8873 8885 8881
subst 8876 8877 8842 8882 8886
= 8870 198
+ 8864 1
+ 373 5
= 8889 8890
+ 5612 1
+ 399 5
= 8892 8893
all 8894
spec 29 59 950
spec 8895 1 8896
spec 8891 5 8897
refl 8868
law 8899
subst 8888 8867 8872 8898 8900
subst 8871 8873 8842 8887 8901
addS 60 5
law 8903
subst 8866 8868 8842 8902 8904
= 8861 7754
subst 8906 58 60 950 6755
subst 8862 8863 8842 8905 8907
mulS 6 1
law 8909
subst 8860 6753 8842 8908 8910
intro 8911
gen 8912
mp 8845 8858 8913
gen 8914
mp 63 8840 8915
intro 8916
* 51 198
= 8918 198
imp 56 8919
all 8920
* 51 0
= 8922 0
ind 56
mul0 51
law 8925
mp 8923 8924 8926
* 51 6
= 8928 1
+ 55 51
+ 1110 51
= 8931 1
+ 55 0
s 8933
+ 1110 0
s 8935
= 8936 1
s 55
s 1110
= 8939 198
refl 8938
law 8941
subst 8940 55 1 950 8942
= 8936 198
add0 55
law 8945
refl 8934
law 8947
subst 8944 8933 55 8946 8948
subst 8937 8938 198 8943 8949
addS 55 0
law 8951
subst 8932 8934 198 8950 8952
mulS 51 1
law 8954
subst 8929 8930 198 8953 8955
intro 8956
gen 8957
mp 8921 8927 8958
mp 57 8917 8959
intro 8960
= 5208 1
+ 8587 1
+ 3109 5
= 8964 1
= 8964 13
refl 8963
law 8967
subst 8966 8587 0 8591 8968
subst 8965 2 1 5614 8969
mulS 1 0
law 8971
subst 8962 8963 1 8970 8972
gen 8973
mp 54 8961 8974
intro 8975
* 0 198
= 8977 0
imp 49 8978
all 8979
* 0 0
= 8981 0
ind 49
mul0 0
law 8984
mp 8982 8983 8985
* 0 6
= 8987 1
+ 48 0
+ 681 0
= 8990 1
add0 48
law 8992
subst 8991 48 0 950 8993
mulS 0 1
law 8995
subst 8988 8989 0 8994 8996
intro 8997
gen 8998
mp 8980 8986 8999
mp 50 8976 9000
intro 9001
= 118 25
imp 9003 3149
= 133 8
imp 9005 3226
all 9006
spec 40 17 950
spec 9007 5 9008
spec 9004 1 9009
= 629 1
spec 14 5 7467
subst 9011 13 8 9012 950
subst 4691 42 8 9013 3983
mp 36 9010 9014
intro 9015
gen 9016
gen 9017
gen 9018
mp 47 9002 9019
intro 9020
+ 17 198
= 9022 7748
imp 9023 37
imp 38 9024
all 9025
= 4795 1634
imp 9027 109
ind 38
subst 8555 1634 1 7476 950
subst 481 4795 1 9030 4801
intro 9031
mp 9028 9029 9032
= 7827 9
inj 25 8
law 9035
+ 117 6
= 9037 1
subst 9038 7748 9 8794 950
= 1 9037
addS 17 1
law 9041
refl 9022
law 9043
subst 9040 9022 7827 9042 9044
subst 7830 9022 9 9039 9045
mp 9034 9036 9046
mp 36 950 9047
intro 9048
intro 9049
gen 9050
mp 9026 9033 9051
gen 9052
gen 9053
mp 41 9021 9054
intro 9055
+ 117 18
= 9057 1
+ 602 5
= 9059 1
+ 4419 1
+ 17 118
= 619 9062
spec 7954 17 7955
spec 9063 1 9064
= 9059 13
refl 19
law 9067
subst 9066 18 4419 4429 9068
subst 9060 9061 31 9065 9069
= 1 9059
+ 602 1
+ 117 25
= 9072 9073
spec 4983 5 4984
spec 9074 1 9075
subst 9071 19 20 9076 9068
subst 9058 19 31 9070 9077
gen 9078
gen 9079
gen 9080
mp 35 9056 9081
intro 9082
+ 17 13
+ 140 17
= 1 9085
spec 4983 1 4984
spec 7953 5 9087
refl 26
law 9089
subst 9086 26 9084 9088 9090
= 9057 118
refl 20
law 9093
subst 9092 8 13 6965 9094
subst 9058 9084 26 9091 9095
subst 9060 20 26 9096 9076
gen 9097
gen 9098
gen 9099
mp 30 9083 9100
intro 9101
+ 18 198
+ 17 7748
= 9103 9104
imp 21 9105
all 9106
+ 8 0
+ 5 1634
= 9108 9109
ind 21
+ 18 0
= 9112 1
= 18 25
= 1 4795
refl 1634
law 9116
subst 9115 1634 1 7476 9117
subst 9114 1 1634 9118 4803
add0 8
law 9120
subst 9113 8 9109 9119 9121
mp 9110 9111 9122
+ 602 6
= 9124 1
s 19
s 9059
= 9127 1
s 20
s 9057
= 9130 1
+ 17 9
+ 117 8747
= 9133 118
= 1 7762
subst 9135 7748 9 8794 7804
refl 9132
law 9137
subst 9134 9 7748 9136 9138
= 1 9133
addS 17 8
law 9141
subst 9140 9132 9129 9142 9138
subst 9131 9132 9104 9139 9143
= 9127 198
refl 9126
law 9146
subst 9145 19 20 950 9147
subst 9128 9129 9104 9144 9148
addS 18 1
law 9150
subst 9125 9126 9104 9149 9151
intro 9152
gen 9153
mp 9107 9123 9154
gen 9155
gen 9156
mp 24 9102 9157
intro 9158
+ 198 5
= 7748 9160
imp 14 9161
all 9162
= 1634 2
ind 14
= 1 7000
refl 2
law 9167
subst 9166 2 1 5614 9168
subst 8553 1 2 9169 7476
mp 9164 9165 9170
= 8747 1
s 13
+ 6 17
= 1 9174
spec 11 1 950
spec 10 5 9176
refl 9160
law 9178
subst 9175 9160 9173 9177 9179
= 8747 198
refl 9
law 9182
subst 9181 8 13 950 9183
subst 9172 9173 9160 9180 9184
subst 7763 9 9160 9185 8794
intro 9186
gen 9187
mp 9163 9171 9188
gen 9189
mp 16 9159 9190
intro 9191
+ 6 198
s 7748
= 9193 9194
imp 10 9195
all 9196
+ 198 0
= 9198 7473
ind 10
+ 6 0
= 9201 1
subst 7703 1 1634 9118 7725
add0 198
law 9204
subst 9202 198 7473 9203 9205
mp 9199 9200 9206
+ 173 6
= 9208 1
s 7
s 7764
= 9211 1
s 9
s 8747
= 9214 198
refl 9213
law 9216
subst 9215 9 7748 9136 9217
= 9211 198
refl 9210
law 9220
subst 9219 7 9 950 9221
subst 9212 9213 9194 9218 9222
addS 6 1
law 9224
subst 9209 9210 9194 9223 9225
intro 9226
gen 9227
mp 9197 9207 9228
gen 9229
mp 12 9192 9230
intro 9231
+ 0 198
= 9233 198
imp 3 9234
all 9235
= 3116 0
ind 3
mp 9237 9238 3118
+ 0 6
= 9240 1
s 2
s 7000
= 9243 198
refl 9242
law 9245
subst 9244 2 1 950 9246
addS 0 1
law 9248
subst 9241 9242 198 9247 9249
intro 9250
gen 9251
mp 9236 9239 9252
mp 4 9232 9253"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 * n1) = (n2 + n2)) → False)) → False) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False))) → ((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((∀ n2 : Nat, (((n0 * n1) = (n2 + n2)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n1) = (n2 + n2))) → (((∃ n2 : Nat, (n0 = (n2 + n2))) → False) → (∃ n2 : Nat, (n1 = (n2 + n2))))) ∧ ((((∃ n2 : Nat, (n0 = (n2 + n2))) → False) → (∃ n2 : Nat, (n1 = (n2 + n2)))) → (∃ n2 : Nat, ((n0 * n1) = (n2 + n2))))))) :=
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
