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
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 9 11
+ 4 2
= 13 1
imp 14 6
all 15
imp 16 6
= 2 0
imp 17 18
imp 19 6
imp 12 20
imp 21 6
* 4 10
+ 2 2
= 23 24
imp 25 6
all 26
imp 27 6
imp 22 28
all 29
all 30"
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
= 69 260
imp 938 89
all 939
imp 940 89
= 17 260
imp 942 89
all 943
imp 944 89
imp 945 89
imp 946 264
imp 941 947
imp 947 941
imp 949 89
imp 948 950
imp 951 89
all 952
all 953
= 51 260
imp 955 89
all 956
imp 957 89
imp 958 89
* 230 5
+ 117 960
+ 17 242
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 945 264
imp 264 945
imp 971 89
imp 970 972
imp 973 89
imp 969 974
imp 974 969
imp 976 89
imp 975 977
imp 978 89
all 979
all 980
+ 138 568
+ 602 571
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 588
all 991
all 992
all 993
all 994
imp 588 990
all 996
all 997
all 998
all 999
= 18 260
imp 1001 89
all 1002
imp 1003 89
imp 1004 974
imp 974 1004
imp 1006 89
imp 1005 1007
imp 1008 89
all 1009
all 1010
+ 5 51
= 1012 260
imp 1013 89
all 1014
imp 1015 89
imp 1016 840
imp 840 1016
imp 1018 89
imp 1017 1019
imp 1020 89
all 1021
* 5 1012
= 1023 260
imp 1024 89
all 1025
imp 1026 89
all 1027
imp 420 89
hyp
= 0 1
* 5 0
* 17 0
= 1033 70
= 25 51
imp 1035 89
all 1036
imp 1037 89
imp 420 344
imp 1038 196
imp 1040 89
imp 1039 1041
mp 1040 1030 1030
intro 1043
intro 1044
mp 1042 1030 1045
intro 1046
dne 1047
imp 347 89
= 8 51
imp 1050 89
all 1051
imp 1052 89
imp 1049 1053
spec 211 51 1030
spec 1054 5 1055
mp 1029 1056 1030
mp 1038 1048 1057
refl 1
law 1059
subst 232 1 0 1058 1060
refl 1032
law 1062
subst 1034 0 1 1061 1063
= 1 1033
mul0 5
law 1066
subst 1065 1032 0 1067 1063
subst 1031 1032 59 1064 1068
+ 0 0
= 0 1070
= 0 260
imp 1072 89
spec 1073 0 1030
= 1 1070
add0 0
law 1076
refl 1070
law 1078
subst 1075 1070 0 1077 1079
mp 1071 1074 1080
intro 1081
subst 264 0 59 1069 1082
mp 941 1030 1083
intro 1084
+ 1 51
* 1 1086
= 1023 1
* 224 1
+ 51 5
* 1090 5
= 1091 64
mp 1039 1030 1030
intro 1093
intro 1094
mp 1042 1030 1095
intro 1096
dne 1097
mp 420 1098 1030
refl 1089
law 1100
subst 1092 224 5 1099 1101
* 1 1
+ 1 1103
= 1 1091
= 1091 1
+ 55 1103
* 51 5
* 5 5
+ 1108 1109
+ 1 1109
= 1110 1111
spec 56 1 1030
refl 1107
law 1114
subst 1112 55 1 1113 1115
* 1090 1
+ 55 59
= 1117 1118
all 1119
spec 80 51 1030
spec 1120 1 1121
spec 1119 1 1122
subst 1106 1107 1104 1116 1123
subst 1105 1089 1104 1124 1101
* 1 224
* 5 1090
= 1127 1
+ 52 1103
* 5 51
+ 1130 1109
= 1131 1111
spec 53 1 1030
refl 1129
law 1134
subst 1132 52 1 1133 1135
* 5 224
+ 1130 59
= 1137 1138
spec 74 1 1030
spec 73 51 1140
spec 1139 1 1141
subst 1128 1129 1104 1136 1142
= 1023 59
spec 15 1 1030
spec 14 51 1145
refl 1087
law 1147
subst 1144 1086 224 1146 1148
subst 1088 1126 1104 1143 1149
subst 1088 1104 1089 1125 1150
subst 1088 1089 59 1102 1151
spec 1027 1 1030
subst 264 1087 59 1152 1153
mp 941 1030 1154
intro 1155
mp 1029 1085 1156
intro 1157
dne 1158
intro 1159
gen 1160
gen 1161
intro 1162
imp 1027 1018
imp 1018 1027
imp 1165 89
imp 1164 1166
spec 953 1 1030
spec 952 1086 1168
mp 1165 1030 1030
intro 1170
intro 1171
mp 1167 1169 1172
intro 1173
dne 1174
spec 1021 1 1030
mp 1018 1030 1030
intro 1177
intro 1178
mp 1020 1176 1179
intro 1180
dne 1181
mp 840 1182 1030
intro 1183
mp 1018 1175 1184
gen 1185
mp 1028 1163 1186
intro 1187
imp 264 958
imp 958 264
imp 1190 89
imp 1189 1191
imp 1192 89
imp 1016 1193
imp 1193 1016
imp 1195 89
imp 1194 1196
spec 1010 1 1030
spec 1009 51 1198
mp 1194 1030 1030
intro 1200
intro 1201
mp 1197 1199 1202
intro 1203
dne 1204
mp 1016 1205 1030
mp 1189 1030 1030
intro 1207
intro 1208
mp 1192 1206 1209
intro 1210
dne 1211
mp 264 1212 1030
mp 958 1030 1213
intro 1214
intro 1215
mp 1017 1030 1216
mp 1195 1030 1030
intro 1218
intro 1219
mp 1197 1199 1220
intro 1221
dne 1222
mp 264 1030 1030
intro 1224
dne 1225
intro 1226
mp 1189 1030 1227
mp 958 1030 1030
intro 1229
dne 1230
intro 1231
mp 1190 1228 1232
intro 1233
mp 1193 1223 1234
intro 1235
mp 1018 1217 1236
intro 1237
gen 1238
mp 1022 1188 1239
intro 1240
+ 132 960
= 1242 962
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
= 117 260
imp 1250 89
all 1251
imp 1252 89
imp 1253 264
imp 264 1253
imp 1255 89
imp 1254 1256
imp 1257 89
imp 1249 1258
imp 1258 1249
imp 1260 89
imp 1259 1261
imp 1262 89
spec 980 5 1030
spec 1263 1 1264
mp 975 1030 1030
intro 1266
intro 1267
mp 978 1265 1268
intro 1269
dne 1270
+ 602 960
+ 17 17
+ 1273 242
= 1272 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
+ 138 960
+ 602 242
= 1282 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
+ 117 242
= 1242 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1290 1298
+ 439 17
+ 1300 960
= 1301 1283
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
+ 439 960
= 1309 1291
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1308 1316
all 1317
all 1299
all 1319
spec 994 230 1030
spec 1320 5 1321
spec 1318 1 1322
spec 1299 1 1323
+ 0 960
= 1325 1274
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
+ 0 242
= 1272 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
+ 132 117
+ 1341 960
= 1342 1333
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
= 1325 962
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1342 962
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1356 1363
imp 1349 1364
+ 439 132
+ 1366 960
= 1367 1291
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
= 1367 962
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 969 1381
imp 1374 1382
all 1383
imp 969 1249
imp 1298 1385
all 1386
all 1387
spec 669 230 1030
spec 1388 8 1389
spec 1384 0 1390
spec 1365 260 1391
= 242 18
imp 1393 89
all 1394
imp 1395 89
+ 17 960
= 1397 1333
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 268 1404
spec 600 230 1030
spec 1405 8 1406
imp 1004 1396
imp 1396 1004
imp 1409 89
imp 1408 1410
spec 273 8 1030
mp 1408 1030 1030
intro 1413
intro 1414
mp 1411 1412 1415
intro 1416
dne 1417
mp 1004 1418 1030
mp 1396 1407 1419
mp 1340 1392 1420
+ 1273 960
= 1422 1333
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
+ 117 117
+ 1430 960
= 1431 962
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
+ 1430 242
= 1397 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1438 1446
= 1397 1291
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 969 1454
all 1455
spec 342 230 1030
spec 1456 260 1457
spec 1447 0 1458
+ 5 5
= 242 1460
imp 1461 89
all 1462
imp 1463 89
spec 1405 260 1406
= 1460 260
imp 1466 89
all 1467
imp 1468 89
imp 1469 1464
imp 1464 1469
imp 1471 89
imp 1470 1472
spec 273 260 1030
mp 1470 1030 1030
intro 1475
intro 1476
mp 1473 1474 1477
intro 1478
dne 1479
= 260 260
spec 1467 1 1030
refl 260
law 1483
mp 1481 1482 1484
intro 1485
mp 1469 1480 1486
mp 1464 1465 1487
mp 1429 1459 1488
mp 1332 1421 1489
mp 1281 1324 1490
mp 969 1271 1491
intro 1492
mp 1005 1030 1493
mp 1409 1030 1030
intro 1495
intro 1496
mp 1411 1412 1497
intro 1498
dne 1499
imp 1404 268
spec 318 230 1030
spec 1501 8 1502
= 1342 1439
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1438 1363
imp 1510 1511
spec 1384 260 1390
spec 1512 0 1513
imp 1298 1290
imp 1316 1308
all 1516
all 1515
all 1518
spec 999 230 1030
spec 1519 5 1520
spec 1517 1 1521
spec 1515 1 1522
mp 976 1030 1030
intro 1524
intro 1525
mp 978 1265 1526
intro 1527
dne 1528
mp 974 1529 1030
mp 969 1523 1530
mp 1281 1514 1531
mp 1429 1532 1488
mp 1340 1503 1533
mp 1396 1500 1534
intro 1535
mp 1006 1494 1536
intro 1537
gen 1538
gen 1539
mp 1011 1241 1540
intro 1541
+ 439 117
+ 1543 735
+ 1341 737
= 1544 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
+ 734 132
v n7
* 1554 5
+ 1553 1555
* 1554 1
+ 1366 1557
= 1556 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
* 734 17
+ 1543 1566
= 1567 1545
imp 1568 89
all 1569
imp 1570 89
spec 1563 5 1030
spec 1569 1 1030
= 1567 1
+ 580 17
+ 439 1566
+ 1576 117
= 1577 1
+ 581 17
+ 132 735
+ 1580 117
= 1581 1
* 1 439
+ 1583 570
+ 1341 735
= 1 1585
= 1585 1
+ 570 1583
+ 117 132
* 5 734
+ 1589 1590
= 1591 1
+ 1583 117
+ 17 1593
+ 1590 1
+ 117 1595
+ 1590 118
= 1596 1597
+ 132 8
+ 5 133
= 1599 1600
all 1601
spec 34 17 1030
spec 1602 1583 1603
spec 1598 117 1604
+ 117 1583
+ 17 1606
+ 132 1590
+ 117 1608
= 1609 118
+ 1 132
= 133 1611
spec 15 117 1030
spec 1612 1583 1613
refl 1607
law 1615
subst 1610 1606 1593 1614 1616
+ 1589 1
+ 117 133
= 1618 1619
+ 132 5
+ 1621 1
= 1622 1599
all 1623
spec 23 17 1030
spec 1624 117 1625
spec 1620 1583 1626
subst 1592 1607 1594 1617 1627
subst 1592 1594 1584 1605 1628
+ 1589 735
= 1630 1618
* 1 734
= 737 1632
spec 66 439 1030
spec 1633 1 1634
refl 572
law 1636
subst 1631 571 1583 1635 1637
+ 1 735
= 1585 1639
spec 1612 17 1613
refl 983
law 1642
subst 1640 602 570 1641 1643
subst 1587 572 1588 1638 1644
subst 1587 1588 1584 1629 1645
subst 1586 983 1584 1646 1643
+ 1593 17
+ 1590 132
+ 1649 117
= 1650 1
+ 1583 602
+ 1590 1341
= 1653 1595
refl 1652
law 1655
subst 1654 602 570 1641 1656
+ 1649 1
+ 1590 133
= 1658 1659
* 17 1554
+ 1661 5
+ 1662 1
+ 1661 8
= 1663 1664
all 1665
spec 23 1583 1030
spec 1666 117 1667
spec 1660 17 1668
subst 1651 1652 1584 1657 1669
+ 1 117
= 1581 1671
= 1580 1
= 1580 133
refl 581
law 1675
subst 1674 571 1583 1635 1676
subst 1673 1606 1593 1614 1677
refl 1579
law 1679
subst 1672 581 1593 1678 1680
subst 1582 1648 1584 1670 1681
subst 1582 1584 983 1647 1682
= 1577 1671
refl 1575
law 1685
subst 1684 580 581 1030 1686
subst 1578 1579 983 1683 1687
* 5 439
+ 1689 567
= 1 1577
+ 1689 132
+ 1692 17
* 17 734
+ 1694 439
+ 1695 117
= 1696 1
+ 1689 138
+ 1694 1543
+ 1694 1
= 1699 1700
+ 439 1
+ 1 439
= 1702 1703
spec 15 132 1030
spec 1704 17 1705
refl 1698
law 1707
subst 1701 138 567 1706 1708
+ 1695 1
+ 1694 1702
= 1710 1711
* 117 1554
+ 1713 5
+ 1714 1
+ 1713 8
= 1715 1716
all 1717
spec 23 1689 1030
spec 1718 132 1719
spec 1712 17 1720
subst 1697 1698 1690 1709 1721
= 1576 1
+ 132 1689
spec 1704 1689 1705
= 1576 1702
spec 1633 5 1634
refl 580
law 1728
subst 1726 568 1689 1727 1729
subst 1723 1724 1692 1725 1730
subst 1684 580 1692 1731 1686
subst 1578 1693 1690 1722 1732
subst 1691 1575 1690 1733 1686
+ 567 1689
+ 117 439
+ 1736 1694
= 1737 1
+ 17 1692
+ 117 1700
+ 1694 118
= 1740 1741
spec 1602 1689 1603
spec 1742 132 1743
+ 17 1724
+ 439 1694
+ 117 1746
= 1747 118
refl 1745
law 1749
subst 1748 1724 1692 1725 1750
+ 1736 1
+ 117 1702
= 1752 1753
spec 1624 132 1625
spec 1754 1689 1755
subst 1738 1745 1739 1751 1756
subst 1738 1739 1690 1744 1757
+ 1736 1566
= 1759 1752
refl 569
law 1761
subst 1760 568 1689 1727 1762
+ 1 1566
= 1567 1764
refl 982
law 1766
subst 1765 138 567 1706 1767
subst 1574 569 1735 1763 1768
subst 1574 1735 1690 1758 1769
subst 1574 1690 1575 1734 1770
subst 1574 1575 983 1688 1771
mp 984 1573 1772
intro 1773
mp 1571 1572 1774
intro 1775
mp 1565 1030 1776
intro 1777
gen 1778
mp 584 1030 1779
intro 1780
dne 1781
mp 1552 1030 1782
intro 1783
gen 1784
mp 587 1030 1785
intro 1786
dne 1787
intro 1788
gen 1789
gen 1790
gen 1791
gen 1792
mp 1000 1542 1793
intro 1794
+ 734 1555
+ 439 1557
= 1796 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
= 1576 738
imp 1805 89
all 1806
imp 1807 89
spec 1802 5 1030
spec 1806 1 1030
+ 17 580
+ 17 581
= 1811 1812
+ 1 1576
+ 1 1580
= 1814 1815
= 1576 1580
imp 1816 1817
* 1554 117
+ 734 1819
+ 1 1820
= 1821 13
= 1820 5
imp 1822 1823
all 1824
spec 46 580 1030
spec 1825 581 1826
spec 1818 17 1827
+ 117 1576
= 1829 1
+ 117 1580
= 1 1831
= 1831 1
= 1831 118
refl 1812
law 1835
subst 1834 581 1593 1678 1836
subst 1833 1594 1584 1605 1837
subst 1832 1812 1584 1838 1836
subst 1587 1584 1812 1839 1646
subst 1574 983 1812 1840 1030
= 1 1567
subst 1842 982 1690 1770 1767
= 1829 118
refl 1811
law 1845
subst 1844 580 1692 1731 1846
subst 1830 1739 1690 1744 1847
subst 1830 1690 982 1843 1848
subst 1830 982 1812 1841 1849
mp 1813 1828 1850
mp 582 1810 1851
intro 1852
mp 1808 1809 1853
intro 1854
mp 1804 1030 1855
intro 1856
gen 1857
mp 986 1030 1858
intro 1859
dne 1860
mp 745 1030 1861
intro 1862
gen 1863
mp 989 1030 1864
intro 1865
dne 1866
intro 1867
gen 1868
gen 1869
gen 1870
gen 1871
mp 995 1795 1872
intro 1873
spec 273 1 1030
mp 270 1030 1030
intro 1876
intro 1877
mp 272 1875 1878
intro 1879
dne 1880
spec 1501 1 1502
= 961 1333
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
+ 132 242
= 961 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1249 969
imp 1897 1898
spec 1388 1 1389
spec 1387 5 1900
spec 1899 0 1901
= 1397 1890
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1249 1909
spec 1456 5 1457
spec 1910 1 1911
mp 969 1912 1030
mp 1454 1902 1913
= 242 17
imp 1915 89
all 1916
imp 1917 89
spec 1405 5 1406
imp 945 1918
imp 1918 945
imp 1921 89
imp 1920 1922
spec 273 5 1030
mp 1920 1030 1030
intro 1925
intro 1926
mp 1923 1924 1927
intro 1928
dne 1929
mp 945 1930 1030
mp 1918 1919 1931
mp 1889 1914 1932
mp 1404 1882 1933
mp 268 1881 1934
intro 1935
mp 970 1030 1936
mp 1921 1030 1030
intro 1938
intro 1939
mp 1923 1924 1940
intro 1941
dne 1942
spec 1501 5 1502
= 1309 962
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 969 1951
imp 1316 1952
all 1953
spec 1388 5 1389
spec 1954 1 1955
spec 1386 0 1956
spec 1456 1 1457
spec 1455 5 1958
mp 1454 1959 1913
mp 969 1957 1960
spec 1405 1 1406
mp 269 1030 1030
intro 1963
intro 1964
mp 272 1875 1965
intro 1966
dne 1967
mp 264 1968 1030
mp 268 1962 1969
mp 1404 1961 1970
mp 1889 1944 1971
mp 1918 1943 1972
intro 1973
mp 971 1937 1974
intro 1975
intro 1976
mp 975 1030 1977
+ 51 960
= 1979 962
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
+ 51 242
= 961 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
= 1242 1987
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1986 1249
imp 2001 2002
spec 1954 51 1955
spec 2003 1 2004
imp 916 89
all 2006
imp 824 89
all 2008
imp 2009 89
spec 554 5 1030
spec 2010 230 2011
imp 231 493
= 243 132
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 241 2018
imp 2019 89
imp 237 2020
imp 2021 89
imp 2013 2022
imp 2023 89
imp 2024 255
imp 1253 89
all 2025
imp 2026 2027
imp 2027 2026
imp 2029 89
imp 2028 2030
spec 847 17 1030
mp 2028 1030 1030
intro 2033
intro 2034
mp 2031 2032 2035
intro 2036
dne 2037
mp 2026 2038 1030
spec 2025 1 2039
mp 916 2040 1030
spec 1455 17 1958
+ 439 242
= 1397 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2024 2050
= 1 132
imp 388 2052
= 522 439
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 433 2058
imp 2059 89
imp 420 2060
imp 2061 89
imp 2053 2062
imp 2063 89
+ 734 281
= 304 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2064 2072
all 2073
spec 544 17 1030
spec 2074 230 2075
spec 2051 1 2076
mp 916 2077 1030
mp 1909 2042 2078
subst 1951 1 51 2041 2079
mp 2001 1030 2080
intro 2081
gen 2082
mp 2007 2012 2083
intro 2084
dne 2085
mp 1994 2005 2086
= 1397 1987
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
spec 1455 51 1958
imp 254 89
all 2096
spec 554 1 1030
spec 553 230 2098
imp 946 918
imp 918 946
imp 2101 89
imp 2100 2102
spec 847 5 1030
mp 2100 1030 1030
intro 2105
intro 2106
mp 2103 2104 2107
intro 2108
dne 2109
imp 1253 945
imp 945 1253
imp 2112 89
imp 2111 2113
mp 2112 1030 1030
intro 2115
intro 2116
mp 2114 1030 2117
intro 2118
dne 2119
mp 945 2120 1030
mp 1253 1030 2121
intro 2122
mp 946 2110 2123
spec 917 1 2124
mp 254 2125 1030
imp 916 1909
+ 439 281
= 304 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 824 2135
all 2136
spec 544 5 1030
spec 2137 230 2138
spec 2127 1 2139
mp 254 2140 1030
mp 1454 1959 2141
subst 1249 1 51 2126 2142
mp 1994 1030 2143
intro 2144
gen 2145
mp 2097 2099 2146
intro 2147
dne 2148
mp 2094 2095 2149
mp 1986 2087 2150
mp 969 1030 2151
intro 2152
= 1242 1333
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 1356 1249
imp 2160 2161
spec 1954 0 1955
spec 2162 1 2163
mp 1889 2164 1932
spec 1455 0 1958
mp 970 1030 1030
intro 2167
intro 2168
mp 973 1030 2169
intro 2170
dne 2171
mp 945 2172 1030
mp 264 1968 2173
mp 268 1962 2174
mp 1404 2166 2175
mp 1356 2165 2176
mp 969 1030 2177
intro 2178
mp 946 2153 2179
intro 2180
dne 2181
intro 2182
mp 976 1978 2183
intro 2184
gen 2185
gen 2186
mp 981 1874 2187
intro 2188
imp 231 255
= 243 51
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 241 2195
imp 2196 89
imp 237 2197
imp 2198 89
imp 2190 2199
imp 2200 89
imp 2201 255
all 2202
imp 959 2203
imp 2203 959
imp 2205 89
imp 2204 2206
spec 847 51 1030
mp 2205 1030 1030
intro 2209
intro 2210
mp 2207 2208 2211
intro 2212
dne 2213
+ 230 1
= 2215 230
imp 2216 89
all 2217
imp 2218 89
= 1979 1987
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 51 69
+ 51 70
= 2227 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
= 2215 5
imp 2236 89
all 2237
imp 2238 89
imp 388 255
= 522 51
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 433 2245
imp 2246 89
imp 420 2247
imp 2248 89
imp 2240 2249
imp 2250 89
imp 2251 255
all 2252
imp 2239 2253
imp 2235 2254
= 2227 805
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2251 520
all 2263
imp 191 2264
imp 2262 2265
all 2266
spec 830 51 1030
spec 2267 51 2268
spec 2255 230 2269
= 1397 962
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
spec 679 230 1030
spec 2277 51 2278
mp 2226 2270 2279
+ 230 0
= 2281 230
spec 2217 0 1030
= 2281 1
+ 51 51
= 1 230
= 1 2285
= 2285 1
+ 51 0
s 2289
= 2290 198
add0 51
law 2292
refl 2290
law 2294
subst 2291 2289 51 2293 2295
addS 51 0
law 2297
subst 2288 2290 230 2296 2298
refl 2285
law 2300
subst 2287 2285 230 2299 2301
refl 230
law 2303
subst 2286 230 2285 2302 2304
+ 2285 0
add0 2285
law 2307
+ 1 0
= 2281 2309
refl 2281
law 2311
subst 2310 230 2285 2302 2312
subst 2284 2306 2285 2308 2313
subst 2284 2285 230 2305 2314
mp 2282 2283 2315
intro 2316
mp 2219 2280 2317
mp 2203 2214 2318
mp 959 2189 2319
intro 2320
imp 941 89
imp 2322 933
imp 933 2322
imp 2324 89
imp 2323 2325
spec 847 59 1030
mp 2324 1030 1030
intro 2328
intro 2329
mp 2326 2327 2330
intro 2331
dne 2332
= 1 153
imp 231 2334
= 243 151
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 241 2340
imp 2341 89
imp 237 2342
imp 2343 89
imp 2335 2344
imp 2345 89
imp 2346 255
all 2347
imp 842 2348
imp 2027 2349
spec 936 5 1030
spec 2350 1 2351
mp 946 2110 1030
mp 918 2352 2353
spec 847 1 1030
mp 843 1030 1030
intro 2356
intro 2357
mp 846 2355 2358
intro 2359
dne 2360
mp 840 2361 1030
mp 842 2354 2362
mp 933 2333 2363
mp 941 2364 1030
intro 2365
dne 2366
intro 2367
intro 2368
mp 948 1030 2369
= 398 260
imp 2371 89
all 2372
imp 2373 89
= 242 398
imp 2375 89
all 2376
imp 2377 89
imp 2374 2378
imp 2378 2374
imp 2380 89
imp 2379 2381
spec 273 69 1030
mp 2380 1030 1030
intro 2384
intro 2385
mp 2382 2383 2386
intro 2387
dne 2388
* 1 17
* 230 2390
= 2391 69
spec 2376 2390 1030
* 5 117
* 230 2394
= 2395 1
* 17 242
* 117 960
= 2398 281
refl 2397
law 2400
subst 2399 242 5 1030 2401
+ 2390 2390
= 1 2398
= 2398 1
* 17 260
* 117 1460
= 2407 1
+ 70 70
+ 153 153
= 2410 1
+ 2390 70
+ 2394 153
+ 2394 1
= 2413 2414
* 1 117
= 281 2416
spec 66 17 1030
spec 2417 1 2418
refl 2412
law 2420
subst 2415 70 2390 2419 2421
+ 1 153
= 2410 2423
refl 2409
law 2425
subst 2424 70 2390 2419 2426
subst 2411 2412 2403 2422 2427
* 117 8
+ 153 281
= 2429 2430
* 132 8
+ 320 322
= 2432 2433
all 2434
spec 74 17 1030
spec 2435 1 2436
spec 2431 1 2437
subst 2408 2409 2403 2428 2438
= 960 1
* 2285 1
* 2285 5
= 2442 1
+ 55 55
+ 1108 1108
= 2445 1
+ 1 55
+ 5 1108
= 2448 8
refl 2447
law 2450
subst 2449 55 1 1113 2451
+ 1 1108
= 2445 2453
refl 2444
law 2455
subst 2454 55 1 1113 2456
subst 2446 2447 260 2452 2457
= 2441 2444
spec 1120 51 1121
spec 2459 1 2460
subst 2443 2444 260 2458 2461
= 960 64
refl 242
law 2464
subst 2463 230 2285 2302 2465
subst 2440 2441 260 2462 2466
subst 2399 242 260 2467 2401
subst 2405 2406 2403 2439 2468
subst 2404 2397 2403 2469 2401
* 2285 2390
* 2285 2394
= 2472 1
* 51 2390
+ 2474 2474
* 51 2394
+ 2476 2476
= 2477 1
+ 2390 2474
+ 2394 2476
= 2480 2414
spec 56 2390 1030
refl 2479
law 2483
subst 2481 2474 2390 2482 2484
+ 1 2476
= 2477 2486
refl 2475
law 2488
subst 2487 2474 2390 2482 2489
subst 2478 2479 2403 2485 2490
spec 2459 2390 2460
subst 2473 2475 2403 2491 2492
* 1 2394
= 2395 2494
refl 2391
law 2496
subst 2495 230 2285 2302 2497
subst 2396 2471 2403 2493 2498
subst 2396 2403 2397 2470 2499
subst 2396 2397 69 2402 2500
mp 2392 2393 2501
intro 2502
mp 2378 2389 2503
mp 2374 1030 2504
intro 2505
gen 2506
mp 267 1969 2507
intro 2508
dne 2509
intro 2510
mp 946 1030 1030
mp 264 2511 2512
mp 941 1030 2513
intro 2514
* 230 64
= 2516 69
spec 2376 64 1030
* 5 17
* 230 2519
= 2520 1
* 242 5
* 960 17
= 2523 2390
refl 2522
law 2525
subst 2524 242 17 1030 2526
+ 64 64
= 1 2523
= 2523 1
* 260 5
* 1460 1
+ 59 59
= 2532 2533
spec 80 1 1030
spec 79 1 2535
spec 2534 5 2536
subst 2524 242 260 2467 2526
subst 2530 2531 2528 2537 2538
subst 2529 2522 2528 2539 2526
* 2285 64
* 2285 2519
= 2542 1
* 51 64
+ 2544 2544
* 51 2519
+ 2546 2546
= 2547 1
+ 64 2544
+ 2519 2546
+ 2519 1
= 2550 2551
spec 56 64 1030
refl 2549
law 2554
subst 2552 2544 64 2553 2555
+ 1 2546
= 2547 2557
refl 2545
law 2559
subst 2558 2544 64 2553 2560
subst 2548 2549 2528 2556 2561
spec 2459 64 2460
subst 2543 2545 2528 2562 2563
* 1 2519
= 2520 2565
refl 2516
law 2567
subst 2566 230 2285 2302 2568
subst 2521 2541 2528 2564 2569
subst 2521 2528 2522 2540 2570
subst 2521 2522 69 2527 2571
mp 2517 2518 2572
intro 2573
mp 2378 2389 2574
mp 2374 1030 2575
intro 2576
gen 2577
mp 1917 1931 2578
intro 2579
dne 2580
mp 941 1030 2581
intro 2582
mp 946 2515 2583
intro 2584
dne 2585
intro 2586
mp 949 2370 2587
intro 2588
gen 2589
gen 2590
mp 954 2321 2591
intro 2592
+ 398 960
= 2594 1987
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
+ 465 69
= 2602 2228
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 1 398
imp 388 2610
= 522 465
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 433 2616
imp 2617 89
imp 420 2618
imp 2619 89
imp 2611 2620
imp 2621 89
imp 2622 255
all 2623
imp 2239 2624
imp 2609 2625
* 439 132
+ 2627 69
= 2628 805
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
= 1 465
imp 388 2636
= 522 2627
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 433 2642
imp 2643 89
imp 420 2644
imp 2645 89
imp 2637 2646
imp 2647 89
imp 2648 520
all 2649
imp 191 2650
imp 2635 2651
all 2652
spec 830 59 1030
spec 2653 51 2654
spec 2626 230 2655
+ 465 960
= 2657 962
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
* 51 51
spec 56 51 1030
+ 2665 242
= 1397 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
refl 59
law 2675
* 51 17
+ 2677 242
= 2657 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 969 2685
imp 2001 2686
= 1309 1987
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
+ 888 960
= 2695 2678
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 969 2702
imp 2694 2703
all 2704
+ 734 960
= 2706 1890
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
* 734 117
+ 2714 960
+ 151 242
= 2715 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 969 2723
imp 2713 2724
all 2725
all 2726
= 1309 1890
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
= 2695 2716
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 969 2741
imp 2734 2742
all 2743
all 2744
all 2745
spec 903 230 1030
spec 2746 5 2747
spec 2727 51 2748
spec 2705 1 2749
spec 2687 51 2750
spec 2025 1 1030
mp 916 2752 1030
subst 1951 1 51 2753 2079
mp 2001 1030 2754
intro 2755
gen 2756
mp 2007 2012 2757
intro 2758
dne 2759
mp 1994 2751 2760
spec 917 1 1030
mp 254 2762 1030
subst 1249 1 51 2763 2142
mp 1994 1030 2764
intro 2765
gen 2766
mp 2097 2099 2767
intro 2768
dne 2769
mp 2094 2761 2770
subst 2674 59 59 2676 2771
subst 2664 2665 51 2666 2772
mp 2601 2656 2773
mp 2219 2774 2317
intro 2775
intro 2776
gen 2777
gen 2778
mp 937 2593 2779
intro 2780
+ 465 735
= 2782 890
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
+ 465 737
= 889 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 734 132
+ 2798 1555
+ 2627 1557
= 2799 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
+ 2627 1555
+ 17 1557
= 2808 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
= 2799 2809
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2816 2823
imp 2807 2824
* 1554 439
v n8
* 2827 5
+ 2826 2828
* 2827 1
+ 117 2830
= 2829 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
+ 117 2828
+ 17 2830
= 2839 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
= 2829 2840
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2847 2854
imp 2838 2855
all 2856
v n9
* 2858 5
+ 132 2859
* 2858 1
+ 117 2861
= 2860 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
+ 117 2859
+ 17 2861
= 2870 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 2860 2871
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2878 2885
imp 2869 2886
all 2887
all 2888
spec 669 132 1030
spec 2889 153 2890
spec 2857 69 2891
spec 2825 70 2892
+ 1566 1555
* 439 17
+ 2895 1557
= 2894 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 1804 2903
+ 1554 2828
= 2905 2831
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
* 1554 17
+ 2913 2828
+ 398 2830
= 2914 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2912 2922
all 2923
+ 151 2859
+ 398 2861
= 2925 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2869 2933
all 2934
all 2935
spec 861 132 1030
spec 2936 117 2937
spec 2924 17 2938
spec 2904 5 2939
mp 745 2940 1030
mp 2797 2893 2941
+ 132 1555
+ 117 1557
= 2943 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
+ 863 1555
+ 865 1557
= 2952 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2951 2960
+ 439 2828
= 2962 2831
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 17 439
+ 2970 2828
+ 865 2830
= 2971 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2969 2979
all 2980
+ 863 2859
+ 865 2861
= 2982 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2869 2990
all 2991
all 2992
spec 877 132 1030
spec 2993 5 2994
spec 2981 1 2995
spec 2961 17 2996
mp 887 2997 1030
mp 2789 2942 2998
intro 2999
intro 3000
gen 3001
gen 3002
gen 3003
gen 3004
gen 3005
mp 904 2781 3006
intro 3007
* 117 439
+ 3009 735
* 117 132
+ 3011 737
= 3010 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
* 132 734
+ 3020 1555
* 132 439
+ 3022 1557
= 3021 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
* 734 398
+ 3009 3031
= 3032 3012
imp 3033 89
all 3034
imp 3035 89
spec 3028 69 1030
* 439 69
+ 863 3038
* 439 70
+ 865 3040
= 3039 3041
spec 3034 70 1030
= 3032 1
* 17 580
* 117 1576
= 3046 1
* 17 581
* 117 1580
= 3049 1
* 1 2970
+ 3051 865
* 734 153
+ 3011 3053
= 1 3054
= 3054 1
+ 865 3051
+ 3011 1
+ 1 3011
= 3058 3059
spec 15 865 1030
spec 3060 3051 3061
= 3054 3058
= 3053 1
* 439 2390
* 734 2394
= 3066 1
* 1 2895
* 5 2714
= 3069 59
spec 1633 17 1634
refl 3068
law 3072
subst 3070 2895 2970 3071 3073
* 1583 17
* 1590 1
* 5 737
= 3076 3077
spec 86 1 1030
spec 85 439 3079
spec 3078 17 3080
* 571 17
* 735 117
= 3083 2416
refl 3082
law 3085
subst 3084 571 1583 1635 3086
= 1 3083
* 735 1
* 734 59
= 3089 3090
* 1555 1
* 1554 59
= 3092 3093
all 3094
spec 86 439 1030
spec 3095 1 3096
spec 3091 17 3097
subst 3088 3082 3065 3098 3086
subst 3067 3082 3075 3087 3099
subst 3067 3075 3068 3081 3100
subst 3067 3068 3051 3074 3101
= 3053 737
refl 3040
law 3104
subst 3103 70 2390 2419 3105
subst 3064 3065 3051 3102 3106
refl 3041
law 3108
subst 3063 3040 3051 3107 3109
subst 3056 3057 3052 3062 3110
subst 3055 3041 3052 3111 3109
* 17 1593
* 117 1649
= 3114 1
* 17 1583
+ 3116 865
* 117 1590
+ 3118 3011
= 3119 3059
= 3118 1
* 2390 439
* 2394 1
* 5 281
= 3123 3124
spec 85 17 3079
spec 3125 439 3126
* 70 439
* 153 734
= 3129 1632
refl 3128
law 3131
subst 3130 70 2390 2419 3132
= 1 3129
* 153 1
* 117 59
= 3135 3136
* 320 1
* 132 59
= 3138 3139
all 3140
spec 86 17 1030
spec 3141 1 3142
spec 3137 439 3143
subst 3134 3128 3116 3144 3132
subst 3121 3128 3122 3133 3145
subst 3121 3122 3051 3127 3146
refl 3117
law 3148
subst 3120 3116 3051 3147 3149
* 117 1595
+ 3118 281
= 3151 3152
spec 2435 1583 2436
spec 3153 117 3154
subst 3115 3117 3052 3150 3155
= 3049 281
refl 3048
law 3158
subst 3157 581 1593 1678 3159
subst 3050 3113 3052 3156 3160
subst 3050 3052 3041 3112 3161
= 3046 281
refl 3045
law 3164
subst 3163 580 581 1030 3165
subst 3047 3048 3041 3162 3166
* 5 2970
+ 3168 863
= 1 3046
* 17 1692
* 117 1695
= 3172 1
* 17 1689
+ 3174 863
* 117 1694
+ 3176 3009
+ 1 3009
= 3177 3178
= 3176 1
* 2519 439
* 865 1
* 17 281
= 3182 3183
all 3137
spec 86 5 1030
spec 3185 17 3186
spec 3184 439 3187
* 69 439
* 398 734
= 3190 1632
spec 2417 5 2418
refl 3189
law 3193
subst 3191 69 2519 3192 3194
= 1 3190
* 398 1
* 117 70
= 3197 3198
spec 3141 5 3142
spec 3199 439 3200
subst 3196 3189 3174 3201 3194
subst 3180 3189 3181 3195 3202
subst 3180 3181 3168 3188 3203
refl 3175
law 3205
subst 3179 3174 3168 3204 3206
* 117 1700
+ 3176 281
= 3208 3209
spec 2435 1689 2436
spec 3210 132 3211
subst 3173 3175 3169 3207 3212
subst 3163 580 1692 1731 3165
subst 3047 3171 3169 3213 3214
subst 3170 3045 3169 3215 3165
+ 863 3168
+ 3009 1
= 3218 3178
spec 15 863 1030
spec 3219 3168 3220
= 3032 3218
= 3031 1
* 439 2519
* 734 865
= 3225 1
* 5 2895
* 17 2714
= 3228 70
refl 3227
law 3230
subst 3229 2895 2970 3071 3231
* 1689 17
* 1694 1
* 17 737
= 3234 3235
spec 3185 439 3186
spec 3236 17 3237
* 568 17
* 1566 117
= 3240 2416
refl 3239
law 3242
subst 3241 568 1689 1727 3243
= 1 3240
* 1566 1
* 734 70
= 3246 3247
spec 3095 5 3096
spec 3248 17 3249
subst 3245 3239 3224 3250 3243
subst 3226 3239 3233 3244 3251
subst 3226 3233 3227 3238 3252
subst 3226 3227 3168 3232 3253
= 3031 737
refl 3038
law 3256
subst 3255 69 2519 3192 3257
subst 3223 3224 3168 3254 3258
refl 3039
law 3260
subst 3222 3038 3168 3259 3261
subst 3044 3217 3169 3221 3262
subst 3044 3169 3045 3216 3263
subst 3044 3045 3041 3167 3264
mp 3042 3043 3265
intro 3266
mp 3036 3037 3267
intro 3268
mp 3030 1030 3269
intro 3270
gen 3271
mp 584 1030 3272
intro 3273
dne 3274
mp 3019 1030 3275
intro 3276
gen 3277
mp 587 1030 3278
intro 3279
dne 3280
intro 3281
gen 3282
gen 3283
gen 3284
gen 3285
mp 878 3008 3286
intro 3287
+ 888 3031
= 3289 2790
imp 3290 89
all 3291
imp 3292 89
spec 2805 69 1030
+ 151 3038
+ 398 3040
= 3295 3296
spec 3291 70 1030
= 3289 1
* 580 17
* 1576 117
= 3301 1
* 581 17
* 1580 117
= 3304 1
+ 465 3053
= 1 3306
= 3306 1
+ 1 3053
= 3306 3309
* 1 132
= 322 3311
spec 66 117 1030
spec 3312 17 3313
refl 3296
law 3315
subst 3310 398 865 3314 3316
subst 3308 3041 3057 3110 3317
subst 3308 3057 3052 3062 3318
subst 3307 3296 3052 3319 3316
* 1593 17
* 1649 117
= 3322 1
+ 3075 398
* 1590 117
+ 3325 465
= 3326 1
+ 3051 398
* 117 734
* 5 3329
+ 3330 465
+ 3330 1
= 3331 3332
refl 3328
law 3334
subst 3333 398 865 3314 3335
+ 1 465
= 3326 3337
= 3325 1
subst 3339 3068 3051 3074 3081
refl 3324
law 3341
subst 3338 3075 3051 3340 3342
subst 3327 3328 3052 3336 3343
* 1649 1
+ 3076 322
= 3345 3346
* 1662 1
* 1661 1
+ 3349 59
= 3348 3350
all 3351
spec 80 1583 1030
spec 3352 117 3353
spec 3347 17 3354
subst 3323 3324 3052 3344 3355
= 3304 2416
refl 3303
law 3358
subst 3357 581 1593 1678 3359
subst 3305 3321 3052 3356 3360
subst 3305 3052 3296 3320 3361
= 3301 2416
refl 3300
law 3364
subst 3363 580 581 1030 3365
subst 3302 3303 3296 3362 3366
= 1 3301
* 1692 17
* 1695 117
= 3370 1
+ 3233 151
* 1694 117
+ 3373 888
= 3374 1
+ 3168 151
* 17 3329
+ 3377 888
+ 3377 1
= 3378 3379
= 571 1583
spec 66 132 1030
spec 3381 17 3382
refl 3376
law 3384
subst 3380 151 863 3383 3385
+ 1 888
= 3374 3387
= 3373 1
subst 3389 3227 3168 3232 3238
refl 3372
law 3391
subst 3388 3233 3168 3390 3392
subst 3375 3376 3169 3386 3393
* 1695 1
+ 3234 571
= 3395 3396
* 1714 1
* 1713 1
+ 3399 59
= 3398 3400
all 3401
spec 80 1689 1030
spec 3402 132 3403
spec 3397 17 3404
subst 3371 3372 3169 3394 3405
subst 3363 580 1692 1731 3365
subst 3302 3369 3169 3406 3407
subst 3368 3300 3169 3408 3365
+ 1 3031
= 3289 3410
refl 3295
law 3412
subst 3411 151 863 3383 3413
subst 3299 3039 3217 3262 3414
subst 3299 3217 3169 3221 3415
subst 3299 3169 3300 3409 3416
subst 3299 3300 3296 3367 3417
mp 3297 3298 3418
intro 3419
mp 3293 3294 3420
intro 3421
mp 2807 1030 3422
intro 3423
gen 3424
mp 584 1030 3425
intro 3426
dne 3427
mp 2797 1030 3428
intro 3429
gen 3430
mp 587 1030 3431
intro 3432
dne 3433
intro 3434
gen 3435
gen 3436
gen 3437
gen 3438
mp 862 3288 3439
intro 3440
imp 916 256
spec 258 5 1030
spec 3442 1 3443
mp 254 3444 1030
imp 196 1918
imp 1918 196
imp 3447 89
imp 3446 3448
= 242 117
imp 3450 89
all 3451
imp 3452 89
imp 196 3453
imp 3453 196
imp 3455 89
imp 3454 3456
imp 3457 89
imp 916 3458
= 70 132
imp 3460 89
all 3461
imp 3462 89
imp 196 3463
imp 3463 196
imp 3465 89
imp 3464 3466
imp 3467 89
imp 824 3468
all 3469
spec 802 5 1030
spec 3470 230 3471
spec 3459 1 3472
mp 254 3473 1030
mp 3446 1030 1030
intro 3475
intro 3476
mp 3449 3474 3477
intro 3478
dne 3479
mp 196 3480 1030
mp 1918 1943 3481
mp 945 1030 3482
intro 3483
mp 197 3445 3484
intro 3485
gen 3486
intro 3487
mp 843 1030 3488
= 0 51
= 224 51
imp 3491 89
all 3492
imp 3493 89
imp 1031 89
imp 347 3495
spec 194 0 1030
spec 3496 51 3497
spec 228 0 1030
mp 3494 3498 3499
imp 916 196
all 3501
imp 945 3502
imp 3502 945
imp 3504 89
imp 3503 3505
spec 838 5 1030
mp 3503 1030 1030
intro 3508
intro 3509
mp 3506 3507 3510
intro 3511
dne 3512
mp 945 3513 1030
spec 3501 1 3514
mp 254 3515 1030
subst 232 1 0 3516 1060
subst 1031 1 51 2763 3517
mp 3490 3500 3518
mp 89 1030 3519
intro 3520
gen 3521
mp 2097 2099 3522
intro 3523
dne 3524
intro 3525
intro 3526
mp 844 3489 3527
intro 3528
gen 3529
mp 848 3441 3530
intro 3531
+ 117 69
+ 0 70
= 3533 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 533 196
all 3542
imp 347 3543
imp 3541 3544
spec 830 1 1030
spec 829 0 3546
spec 3545 230 3547
mp 1404 3548 1970
= 2285 230
spec 235 51 1030
mp 3550 3551 2305
intro 3552
mp 237 3549 3553
intro 3554
mp 834 1030 3555
spec 3501 1 1030
mp 254 3557 1030
subst 1249 1 0 3558 2142
mp 1889 1030 3559
intro 3560
gen 3561
mp 2097 2099 3562
intro 3563
dne 3564
mp 1404 1882 3565
mp 268 1881 3566
intro 3567
mp 835 3556 3568
intro 3569
gen 3570
mp 839 3532 3571
intro 3572
= 460 17
imp 3574 89
all 3575
imp 3576 89
= 174 132
imp 3578 89
all 3579
imp 3580 89
imp 397 109
imp 3581 3582
imp 657 3583
all 3584
spec 647 5 1030
spec 3585 1 3586
spec 645 17 3587
+ 439 153
= 3589 534
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
+ 734 322
= 321 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
+ 734 320
= 3605 323
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 330
imp 3604 3613
+ 117 737
= 1580 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
= 1580 880
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 887 3629
imp 3622 3630
all 3631
all 3632
spec 669 5 1030
spec 3633 1 3634
spec 667 117 3635
spec 3614 17 3636
imp 387 2052
= 495 439
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 372 3643
imp 3644 89
imp 393 3645
imp 3646 89
imp 3638 3647
imp 3648 89
= 331 3597
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3649 3656
= 1 439
imp 388 3658
= 522 734
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 433 3664
imp 3665 89
imp 420 3666
imp 3667 89
imp 3659 3668
imp 3669 89
+ 1554 281
= 304 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3670 3678
all 3679
spec 544 117 1030
spec 3680 5 3681
spec 3657 1 3682
mp 824 3683 1030
mp 2135 3637 3684
mp 3596 3685 1030
mp 541 3588 3686
mp 821 1030 1030
intro 3688
intro 3689
mp 823 1030 3690
intro 3691
dne 3692
= 224 350
imp 3694 89
all 3695
imp 3696 89
= 224 437
imp 3698 89
all 3699
imp 3700 89
= 438 5
imp 3702 89
all 3703
imp 3704 89
imp 3705 347
imp 3701 3706
imp 113 347
imp 420 3708
all 3709
spec 130 51 1030
spec 3710 173 3711
spec 3707 5 3712
= 2 117
imp 3714 89
all 3715
imp 3716 89
imp 102 228
spec 180 0 1030
spec 3718 17 3719
spec 102 17 1030
mp 3717 3720 3721
mp 3697 3713 3722
mp 3577 3723 1030
mp 420 3693 3724
mp 433 1030 1030
intro 3726
intro 3727
mp 819 3725 3728
intro 3729
dne 3730
mp 433 3687 3731
mp 3577 3732 1030
intro 3733
gen 3734
intro 3735
intro 3736
gen 3737
gen 3738
gen 3739
mp 831 3573 3740
intro 3741
+ 132 153
= 3743 305
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
+ 0 322
= 331 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 293
spec 318 5 1030
spec 3759 17 3760
+ 439 320
= 3762 323
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
+ 17 568
= 3770 581
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 657 3777
all 3778
spec 342 5 1030
spec 3779 1 3780
spec 340 17 3781
+ 439 322
= 331 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 506 3790
spec 2074 5 2075
spec 3791 1 3792
mp 533 3793 1030
mp 541 3782 3794
subst 3769 1 0 1030 3795
mp 3750 3761 3796
intro 3797
mp 795 1030 3798
imp 387 196
= 495 0
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 372 3805
imp 3806 89
imp 393 3807
imp 3808 89
imp 3800 3809
imp 3810 89
imp 3811 89
all 3812
imp 787 89
all 3814
imp 3815 89
spec 554 0 1030
spec 3816 5 3817
= 117 0
imp 3819 196
= 224 132
imp 3821 89
all 3822
imp 3823 89
+ 322 5
= 3825 0
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 397 3830
imp 3831 89
imp 3824 3832
imp 3833 89
imp 3820 3834
imp 3835 89
imp 3836 196
spec 789 17 1030
spec 3837 1 3838
mp 3811 3839 1030
= 3762 3751
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 109
imp 109 3847
imp 3849 89
imp 3848 3850
= 17 132
imp 3819 3852
= 460 132
imp 3854 89
all 3855
imp 3856 89
+ 322 117
= 3858 439
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3824 3865
imp 3866 89
imp 3853 3867
imp 3868 89
+ 734 568
+ 0 571
= 3870 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 481
imp 481 3878
imp 3880 89
imp 3879 3881
imp 3882 89
imp 3836 3883
imp 3869 3884
= 5 439
imp 698 3886
= 709 734
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 708 3892
imp 3893 89
imp 704 3894
imp 3895 89
imp 3887 3896
imp 3897 89
imp 698 196
= 722 0
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 474 3904
imp 3905 89
imp 704 3906
imp 3907 89
imp 3899 3908
imp 3909 89
+ 1554 735
+ 0 737
= 3911 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 109
imp 109 3919
imp 3921 89
imp 3920 3922
imp 3923 89
imp 3910 3924
imp 3898 3925
all 3926
= 439 0
= 5 734
imp 3928 3929
= 224 734
imp 3931 89
all 3932
imp 3933 89
= 174 734
imp 3935 89
all 3936
imp 3937 89
+ 737 17
= 3939 1554
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3934 3946
imp 3947 89
imp 3930 3948
imp 3949 89
imp 3928 520
= 7 734
imp 3952 89
all 3953
imp 3954 89
+ 737 5
= 3956 117
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
imp 3934 3963
imp 3964 89
imp 3951 3965
imp 3966 89
+ 2827 1555
+ 132 1557
= 3968 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 109
imp 109 3976
imp 3978 89
imp 3977 3979
imp 3980 89
imp 3967 3981
imp 3950 3982
all 3983
all 3984
= 734 0
imp 3986 699
= 224 1554
imp 3988 89
all 3989
imp 3990 89
= 174 1554
imp 3992 89
all 3993
imp 3994 89
+ 1557 17
= 3996 132
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 3991 4003
imp 4004 89
imp 3987 4005
imp 4006 89
imp 3986 520
= 7 1554
imp 4009 89
all 4010
imp 4011 89
+ 1557 5
= 4013 117
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 3991 4020
imp 4021 89
imp 4008 4022
imp 4023 89
+ 132 2830
= 2962 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 109
imp 109 4032
imp 4034 89
imp 4033 4035
imp 4036 89
imp 4024 4037
imp 4007 4038
all 4039
all 4040
all 4041
spec 756 17 1030
spec 4042 117 4043
spec 3985 0 4044
spec 3927 5 4045
spec 3885 1 4046
mp 770 4047 1030
mp 3811 4048 1030
mp 3848 1030 1030
intro 4050
intro 4051
mp 3851 4049 4052
intro 4053
dne 4054
= 281 132
imp 4056 89
all 4057
imp 4058 89
= 322 5
imp 4060 89
all 4061
imp 4062 89
= 3770 3871
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4063 4070
spec 600 17 1030
spec 4071 117 4072
mp 4059 4073 1030
mp 3847 4055 4074
subst 481 1 0 3840 4075
mp 388 1030 4076
intro 4077
gen 4078
mp 3813 3818 4079
intro 4080
dne 4081
intro 4082
mp 796 3799 4083
intro 4084
intro 4085
gen 4086
gen 4087
gen 4088
mp 803 3742 4089
intro 4090
= 0 0
imp 388 4092
+ 70 0
= 4094 0
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 420 4099
imp 4100 89
imp 420 4101
imp 4102 89
imp 4093 4103
imp 4104 89
= 759 0
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 642 4110
imp 4111 89
imp 393 4112
imp 4113 89
imp 389 4114
imp 4115 89
imp 3811 109
imp 4116 4117
imp 3819 388
+ 322 17
= 4120 0
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 3581 4125
imp 4126 89
imp 3824 4127
imp 4128 89
imp 4119 4129
imp 4130 89
imp 3836 109
imp 4131 4132
all 4133
all 4118
all 4135
spec 775 0 1030
spec 4136 5 4137
spec 4134 1 4138
spec 4118 0 4139
mp 787 4140 1030
refl 0
law 4142
intro 4143
mp 4093 1030 4144
mp 420 1030 1030
+ 1032 0
= 4147 0
spec 4096 0 1030
+ 1033 0
= 4150 1
= 4150 2309
refl 4147
law 4153
subst 4152 1032 0 1067 4154
subst 4151 1070 0 1077 4155
mp 4148 4149 4156
intro 4157
mp 4098 4146 4158
intro 4159
intro 4160
mp 4102 4145 4161
intro 4162
mp 4105 4141 4163
intro 4164
gen 4165
gen 4166
mp 790 4091 4167
intro 4168
imp 387 89
imp 3857 761
imp 4171 89
= 4120 439
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 3581 4177
imp 4178 89
= 117 17
imp 464 4174
imp 4181 89
imp 4180 89
imp 109 4183
= 438 439
imp 4185 89
all 4186
imp 4187 89
+ 320 117
= 4189 439
imp 4190 89
imp 4188 4191
imp 4192 89
+ 440 1
= 4194 734
imp 4195 89
all 4196
imp 4197 89
+ 2895 132
= 4199 734
imp 4200 89
imp 4198 4201
imp 4202 89
+ 568 1
= 4204 734
imp 4205 89
imp 3955 4206
imp 4207 89
= 132 1
imp 4209 89
imp 37 4210
imp 4211 89
imp 4208 4212
imp 4203 4213
s 734
+ 4215 1
= 4216 1554
imp 4217 89
all 4218
imp 4219 89
+ 2714 439
= 4221 1554
imp 4222 89
imp 4220 4223
imp 4224 89
+ 735 1
= 4226 1554
imp 4227 89
imp 4012 4228
imp 4229 89
= 439 1
imp 4231 89
imp 480 4232
imp 4233 89
imp 4230 4234
imp 4225 4235
all 4236
= 460 2827
imp 4238 89
all 4239
imp 4240 89
* 1554 132
+ 4242 17
= 4243 2827
imp 4244 89
imp 4241 4245
imp 4246 89
= 7 2827
imp 4248 89
all 4249
imp 4250 89
+ 1555 1
= 4252 2827
imp 4253 89
imp 4251 4254
imp 4255 89
= 132 5
imp 4257 482
imp 4258 89
imp 4256 4259
imp 4247 4260
all 4261
all 4262
= 460 2858
imp 4264 89
all 4265
imp 4266 89
* 2827 117
+ 4268 17
= 4269 2858
imp 4270 89
imp 4267 4271
imp 4272 89
= 7 2858
imp 4274 89
all 4275
imp 4276 89
+ 2828 1
= 4278 2858
imp 4279 89
imp 4277 4280
imp 4281 89
imp 4282 484
imp 4273 4283
all 4284
all 4285
all 4286
v n10
= 466 4288
imp 4289 89
imp 464 4290
imp 4291 89
= 475 4288
imp 4293 89
imp 474 4294
imp 4295 89
imp 4296 484
imp 4292 4297
all 4298
all 4299
all 4300
all 4301
spec 491 439 1030
spec 4302 132 4303
spec 4287 5 4304
spec 4263 117 4305
spec 4237 1 4306
spec 4214 17 4307
mp 4193 4308 1030
mp 4182 4309 1030
mp 4180 1030 1030
intro 4311
intro 4312
mp 4184 4310 4313
intro 4314
dne 4315
intro 4316
mp 464 1030 1030
mp 4173 4318 1030
intro 4319
mp 4182 4317 4320
mp 4180 1030 4321
intro 4322
gen 4323
mp 4175 1030 4324
intro 4325
dne 4326
intro 4327
mp 4176 1030 1030
intro 4329
intro 4330
mp 4178 1030 4331
intro 4332
dne 4333
mp 4176 4328 4334
intro 4335
mp 3581 1030 1030
intro 4337
intro 4338
mp 4178 1030 4339
intro 4340
dne 4341
mp 3581 4336 4342
intro 4343
= 5 132
imp 3819 4345
imp 3824 4179
imp 4347 89
imp 4346 4348
mp 4347 1030 1030
intro 4350
intro 4351
mp 4349 1030 4352
intro 4353
dne 4354
= 0 117
imp 4356 89
= 2 132
imp 4358 89
all 4359
imp 4360 89
imp 3495 347
imp 102 4362
spec 215 0 1030
spec 4363 117 4364
spec 102 117 1030
mp 4361 4365 4366
subst 196 0 117 1030 4143
mp 3819 1030 4368
intro 4369
mp 4357 4367 4370
mp 3824 4355 4371
mp 4179 4344 4372
intro 4373
mp 3857 1030 1030
mp 760 4375 1030
intro 4376
mp 4172 4374 4377
mp 37 1030 4378
intro 4379
gen 4380
mp 762 1030 4381
intro 4382
dne 4383
intro 4384
mp 763 1030 1030
intro 4386
intro 4387
mp 765 1030 4388
intro 4389
dne 4390
mp 763 4385 4391
intro 4392
mp 642 1030 1030
intro 4394
intro 4395
mp 765 1030 4396
intro 4397
dne 4398
mp 642 4393 4399
intro 4400
mp 767 1030 1030
intro 4402
intro 4403
mp 769 1030 4404
intro 4405
dne 4406
= 0 17
imp 4408 89
spec 4363 17 4364
mp 3717 4410 3721
subst 196 0 17 1030 4143
mp 387 1030 4412
intro 4413
mp 4409 4411 4414
mp 393 4407 4415
mp 766 4401 4416
mp 109 1030 4417
intro 4418
mp 494 1030 1030
intro 4420
intro 4421
mp 505 1030 4422
intro 4423
dne 4424
mp 387 4425 1030
subst 232 1 117 4426 1060
mp 758 1030 1030
intro 4428
intro 4429
mp 769 1030 4430
intro 4431
dne 4432
mp 387 4433 1030
subst 481 117 1 4427 4434
mp 109 1030 4435
intro 4436
mp 4170 4419 4437
intro 4438
dne 4439
intro 4440
intro 4441
gen 4442
gen 4443
gen 4444
gen 4445
mp 776 4169 4446
intro 4447
imp 698 89
= 2943 2809
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
= 460 734
imp 4457 89
all 4458
imp 4459 89
imp 3955 481
imp 4460 4461
imp 4456 4462
imp 4012 109
imp 3995 4464
imp 2847 4465
all 4466
spec 647 132 1030
spec 4467 5 4468
spec 4463 1 4469
= 736 880
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
+ 439 737
= 879 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
+ 734 1557
= 2943 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 1796 2809
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 4456
imp 4493 4501
= 2962 2840
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 2847 4509
imp 2969 4510
all 4511
spec 2889 5 2890
spec 4512 117 4513
spec 4502 1 4514
imp 3928 2052
= 3956 439
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 3955 4521
imp 4522 89
imp 3934 4523
imp 4524 89
imp 4516 4525
imp 4526 89
+ 17 1555
= 4528 4486
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4527 4535
spec 3680 132 3681
spec 4536 5 4537
mp 720 4538 1030
mp 4485 4515 4539
+ 439 1555
= 4541 2809
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 4500
imp 1804 4549
= 2905 2840
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 2847 4557
imp 2912 4558
all 4559
spec 2889 117 2890
spec 4560 17 4561
spec 4550 1 4562
mp 745 4563 1030
+ 17 735
= 4565 738
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
+ 117 1555
= 4573 2809
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 4528 2944
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4580 4587
+ 17 2828
= 4589 2831
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 2847 4596
all 4597
spec 342 132 1030
spec 4598 1 4599
spec 4588 17 4600
imp 3928 493
= 3956 132
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 3955 4607
imp 4608 89
imp 3934 4609
imp 4610 89
imp 4602 4611
imp 4612 89
= 4528 1797
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4613 4620
spec 2074 132 2075
spec 4621 1 4622
mp 733 4623 1030
mp 4572 4601 4624
mp 3629 4564 4625
mp 4477 4540 4626
mp 887 4470 4627
mp 717 1030 1030
intro 4629
intro 4630
mp 719 1030 4631
intro 4632
dne 4633
= 0 132
imp 4635 89
= 2 439
imp 4637 89
all 4638
imp 4639 89
spec 4363 132 4364
spec 102 132 1030
mp 4640 4641 4642
subst 196 0 132 1030 4143
mp 698 1030 4644
intro 4645
mp 4636 4643 4646
mp 704 4634 4647
mp 708 1030 1030
intro 4649
intro 4650
mp 715 4648 4651
intro 4652
dne 4653
mp 708 4628 4654
mp 730 1030 1030
intro 4656
intro 4657
mp 732 1030 4658
intro 4659
dne 4660
mp 704 4661 4647
mp 474 1030 1030
intro 4663
intro 4664
mp 728 4662 4665
intro 4666
dne 4667
mp 474 4655 4668
mp 109 1030 4669
intro 4670
mp 721 1030 1030
intro 4672
intro 4673
mp 732 1030 4674
intro 4675
dne 4676
mp 698 4677 1030
subst 232 1 17 4678 1060
+ 439 681
+ 132 48
= 4680 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 4180
imp 4180 4688
imp 4690 89
imp 4689 4691
+ 734 681
= 4693 683
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 4209
imp 4209 4700
imp 4702 89
imp 4701 4703
imp 4704 89
spec 696 117 1030
spec 4705 17 4706
mp 4689 1030 1030
intro 4708
intro 4709
mp 4692 4707 4710
intro 4711
dne 4712
+ 734 69
+ 439 70
= 4714 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
subst 4722 132 0 1030 1030
mp 4688 4713 4723
subst 4209 17 1 4679 4724
mp 700 1030 1030
intro 4726
intro 4727
mp 719 1030 4728
intro 4729
dne 4730
mp 698 4731 1030
subst 481 117 1 4725 4732
mp 109 1030 4733
intro 4734
mp 4449 4671 4735
intro 4736
dne 4737
intro 4738
mp 746 1030 4739
= 879 738
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
= 736 3615
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
= 1796 3969
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4456 4500
imp 4761 4762
spec 4560 5 4561
spec 4763 17 4764
= 4528 3969
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4456 4772
spec 4598 5 4599
spec 4773 117 4774
mp 4485 4775 4539
mp 4754 4765 4776
refl 5
law 4778
subst 520 5 1 1030 4779
subst 4620 1 5 4780 4624
mp 4747 4777 4781
intro 4782
mp 747 4740 4783
intro 4784
intro 4785
intro 4786
gen 4787
gen 4788
gen 4789
gen 4790
gen 4791
mp 757 4448 4792
intro 4793
* 0 17
+ 132 4795
= 4796 1
= 682 1
+ 17 0
add0 17
law 4800
= 682 118
spec 49 1 1030
refl 683
law 4804
subst 4802 48 0 4803 4805
subst 4798 4799 17 4801 4806
subst 4797 683 17 4807 1030
= 1 4796
+ 117 0
add0 117
law 4811
= 4796 133
spec 49 5 1030
refl 682
law 4815
subst 4813 681 0 4814 4816
subst 4797 4810 117 4812 4817
subst 4809 682 117 4818 4816
subst 4209 682 17 4808 4819
mp 4180 1030 4820
intro 4821
gen 4822
mp 686 1030 4823
intro 4824
dne 4825
mp 37 1030 4826
intro 4827
gen 4828
mp 689 1030 4829
intro 4830
dne 4831
intro 4832
mp 691 1030 4833
+ 132 681
= 4835 683
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
+ 17 681
= 4843 683
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
spec 679 0 1030
spec 4850 5 4851
subst 4842 5 1 1030 4852
intro 4853
mp 692 4834 4854
intro 4855
gen 4856
gen 4857
mp 697 4794 4858
intro 4859
+ 5 1033
+ 5 70
= 4861 4862
imp 4863 89
all 4864
imp 4865 89
spec 676 0 1030
+ 1 1032
= 4868 4868
spec 4864 0 1030
refl 4868
law 4871
mp 4869 4870 4872
intro 4873
mp 4866 4867 4874
intro 4875
gen 4876
gen 4877
mp 680 4860 4878
intro 4879
= 4541 3969
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
+ 439 2830
= 2905 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
+ 2827 2859
+ 734 2861
= 4895 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
* 2827 138
+ 1554 4904
= 4905 4887
imp 4906 89
all 4907
imp 4908 89
spec 4901 140 1030
* 1554 140
+ 734 4911
* 1554 25
+ 132 4913
= 4912 4914
spec 4907 25 1030
= 4905 1
+ 1820 1555
* 2827 132
+ 1554 4919
* 2827 17
+ 4920 4921
= 4922 1
+ 439 2913
+ 4924 1555
+ 734 4268
+ 4926 4921
= 4927 1
+ 4541 2913
+ 734 4921
+ 4930 4268
= 4931 1
+ 3969 2913
+ 2962 4268
= 4934 1
* 1 1554
+ 1661 132
+ 4936 4937
* 2827 140
+ 439 4939
= 1 4940
= 4940 1
+ 4936 1661
+ 132 4943
* 5 2827
* 117 2827
+ 4945 4946
+ 439 4947
= 4948 1
+ 132 1661
+ 4936 4950
+ 439 4946
+ 4945 4952
+ 4945 1
= 4953 4954
spec 1704 1661 1705
refl 4951
law 4957
subst 4955 4950 4937 4956 4958
+ 439 4954
+ 4945 1702
= 4960 4961
+ 734 8
+ 734 1
+ 5 4964
= 4963 4965
all 4966
spec 34 132 1030
spec 4967 4936 4968
spec 4962 1661 4969
subst 4949 4951 4938 4959 4970
= 4940 1702
= 4939 1
* 1554 42
* 2827 629
= 4975 1
+ 1557 2913
+ 2828 4268
= 4978 1
+ 4936 2913
+ 4945 4268
= 4981 4954
* 1 2827
= 2830 4983
spec 66 1554 1030
spec 4984 17 4985
refl 4980
law 4987
subst 4982 2913 1661 4986 4988
+ 1 4268
= 4978 4990
spec 4984 1 4985
refl 4977
law 4993
subst 4991 1557 4936 4992 4994
subst 4979 4980 4943 4989 4995
* 2827 8
+ 2828 2830
= 4997 4998
* 2858 8
+ 2859 2861
= 5000 5001
all 5002
spec 74 1554 1030
spec 5003 1 5004
spec 4999 17 5005
subst 4976 4977 4943 4996 5006
= 4939 2830
= 118 1671
spec 15 17 1030
spec 5009 1 5010
refl 4913
law 5012
subst 5008 25 42 5011 5013
subst 4973 4974 4943 5007 5014
refl 4914
law 5016
subst 4972 4913 4943 5015 5017
subst 4942 4944 4938 4971 5018
subst 4941 4914 4938 5019 5017
+ 4936 132
+ 5021 1661
+ 4945 439
+ 5023 4946
= 5024 1
+ 5023 1
= 5026 4961
* 17 2858
+ 5028 5
+ 5029 1
+ 5028 8
= 5030 5031
all 5032
spec 23 4936 1030
spec 5033 132 5034
spec 5027 1661 5035
subst 5025 4951 4938 4959 5036
+ 5021 2913
+ 5023 4268
= 5039 5026
refl 5038
law 5041
subst 5040 2913 1661 4986 5042
= 4934 4990
= 2962 1
+ 132 4936
spec 1704 4936 1705
= 2962 1702
refl 3969
law 5049
subst 5048 1557 4936 4992 5050
subst 5045 5046 5021 5047 5051
refl 4933
law 5053
subst 5044 3969 5021 5052 5054
subst 4935 5038 5022 5043 5055
subst 4935 5022 4938 5037 5056
subst 4935 4938 4914 5020 5057
= 4931 4990
refl 4929
law 5060
subst 5059 4541 3969 1030 5061
subst 4932 4933 4914 5058 5062
* 5 1554
+ 1661 439
+ 5064 5065
= 1 4931
+ 5064 439
+ 5068 1661
* 17 2827
+ 5070 734
+ 5071 4946
= 5072 1
+ 439 1661
+ 5064 5074
+ 734 4946
+ 5070 5076
+ 5070 1
= 5077 5078
+ 1 734
= 4964 5080
spec 15 439 1030
spec 5081 1661 5082
refl 5075
law 5084
subst 5079 5074 5065 5083 5085
+ 5071 1
+ 5070 4964
= 5087 5088
* 117 2858
+ 5090 5
+ 5091 1
+ 5090 8
= 5092 5093
all 5094
spec 23 5064 1030
spec 5095 439 5096
spec 5089 1661 5097
subst 5073 5075 5066 5086 5098
+ 5068 2913
+ 5071 4268
= 5101 5087
refl 5100
law 5103
subst 5102 2913 1661 4986 5104
= 4930 1
+ 439 5064
spec 5081 5064 5082
= 4930 4964
spec 4984 5 4985
refl 4541
law 5111
subst 5109 1555 5064 5110 5112
subst 5106 5107 5068 5108 5113
subst 5059 4541 5068 5114 5061
subst 4932 5100 5069 5105 5115
subst 4932 5069 5066 5099 5116
subst 5067 4929 5066 5117 5061
+ 5065 5064
+ 4946 734
+ 5120 5070
= 5121 1
+ 1661 5068
+ 4946 5078
+ 4946 1
+ 5070 5125
= 5124 5126
* 132 2858
+ 5128 8
+ 5128 1
+ 5 5130
= 5129 5131
all 5132
spec 34 1661 1030
spec 5133 5064 5134
spec 5127 439 5135
+ 1661 5107
+ 734 5070
+ 4946 5138
= 5139 5125
refl 5137
law 5141
subst 5140 5107 5068 5108 5142
+ 5120 1
+ 4946 4964
= 5144 5145
+ 5128 5
+ 5147 1
= 5148 5129
all 5149
spec 23 1661 1030
spec 5150 439 5151
spec 5146 5064 5152
subst 5122 5137 5123 5143 5153
subst 5122 5123 5066 5136 5154
+ 5065 1555
+ 5120 4921
= 5157 5144
refl 5156
law 5159
subst 5158 1555 5064 5110 5160
+ 1 4921
= 4927 5162
= 4926 1
= 4926 4964
refl 4924
law 5166
subst 5165 2913 1661 4986 5167
subst 5164 5074 5065 5083 5168
refl 4925
law 5170
subst 5163 4924 5065 5169 5171
subst 4928 5156 5119 5161 5172
subst 4928 5119 5066 5155 5173
subst 4928 5066 4929 5118 5174
subst 4928 4929 4914 5063 5175
= 4922 5162
refl 4918
law 5178
subst 5177 1820 4924 1030 5179
subst 4923 4925 4914 5176 5180
+ 1713 734
+ 5064 5182
= 1 4922
+ 5182 5064
* 132 2827
+ 5186 1554
+ 5187 5070
= 5188 1
+ 5064 734
+ 1713 5190
+ 5186 5078
+ 5186 1
+ 5070 5193
= 5192 5194
* 439 2858
+ 5196 8
+ 5196 1
+ 5 5198
= 5197 5199
all 5200
spec 34 1713 1030
spec 5201 5064 5202
spec 5195 734 5203
+ 734 5064
+ 1713 5205
+ 1554 5070
+ 5186 5207
= 5208 5193
+ 1554 1
+ 1 1554
= 5210 5211
spec 15 734 1030
spec 5212 5064 5213
refl 5206
law 5215
subst 5209 5205 5190 5214 5216
+ 5187 1
+ 5186 5210
= 5218 5219
+ 5196 5
+ 5221 1
= 5222 5197
all 5223
spec 23 1713 1030
spec 5224 734 5225
spec 5220 5064 5226
subst 5189 5206 5191 5217 5227
subst 5189 5191 5183 5204 5228
+ 5182 1555
+ 5187 4921
= 5231 5218
refl 5230
law 5233
subst 5232 1555 5064 5110 5234
= 4920 1
+ 734 1713
spec 5212 1713 5213
= 4920 5210
spec 4984 117 4985
refl 1820
law 5241
subst 5239 1819 1713 5240 5242
subst 5236 5237 5182 5238 5243
subst 5177 1820 5182 5244 5179
subst 4923 5230 5185 5235 5245
subst 4923 5185 5183 5229 5246
subst 5184 4918 5183 5247 5179
+ 5064 1713
+ 734 5249
+ 5070 5186
+ 1554 5251
= 5252 1
+ 5064 5237
+ 1554 5186
+ 5070 5255
= 5256 5078
refl 5254
law 5258
subst 5257 5237 5182 5238 5259
+ 1554 5078
+ 5070 5210
= 5261 5262
+ 2827 8
+ 2827 1
+ 5 5265
= 5264 5266
all 5267
spec 34 734 1030
spec 5268 5064 5269
spec 5263 1713 5270
subst 5253 5254 5183 5260 5271
= 4905 5210
= 4904 1
* 1554 629
* 2827 567
= 5276 1
+ 1555 1819
+ 4921 4919
= 5279 1
+ 5064 1819
+ 5070 4919
= 5282 5078
refl 5281
law 5284
subst 5283 1819 1713 5240 5285
+ 1 4919
= 5279 5287
refl 5278
law 5289
subst 5288 1555 5064 5110 5290
subst 5280 5281 5249 5286 5291
* 2827 25
+ 4921 2830
= 5293 5294
spec 5003 5 5004
spec 5295 117 5296
subst 5277 5278 5249 5292 5297
= 4904 2830
spec 1612 5 1613
refl 4911
law 5301
subst 5299 140 629 5300 5302
subst 5274 5275 5249 5298 5303
refl 4912
law 5305
subst 5273 4911 5249 5304 5306
subst 4917 5250 5183 5272 5307
subst 4917 5183 4918 5248 5308
subst 4917 4918 4914 5181 5309
mp 4915 4916 5310
intro 5311
mp 4909 4910 5312
intro 5313
mp 4903 1030 5314
intro 5315
gen 5316
mp 4883 1030 5317
intro 5318
dne 5319
mp 4894 1030 5320
intro 5321
gen 5322
mp 4886 1030 5323
intro 5324
dne 5325
mp 4761 1030 5326
intro 5327
gen 5328
mp 584 1030 5329
intro 5330
dne 5331
mp 4754 1030 5332
intro 5333
gen 5334
mp 587 1030 5335
intro 5336
dne 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
mp 670 4880 5344
intro 5345
= 8 117
imp 5347 89
all 5348
imp 5349 89
imp 5350 481
imp 126 5351
spec 219 5 1030
spec 5352 1 5353
+ 5 132
= 460 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 126
imp 664 5360
+ 5 439
= 174 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 113
imp 887 5367
all 5368
spec 637 17 1030
spec 5369 5 5370
spec 5361 1 5371
mp 330 5372 1030
= 118 629
imp 5374 89
all 5375
imp 5376 89
= 133 5
imp 5378 89
all 5379
imp 5380 89
= 460 5
imp 5382 89
all 5383
imp 5384 89
imp 5381 5385
imp 3857 5386
= 438 17
imp 5388 89
all 5389
imp 5390 89
imp 113 3705
imp 5391 5392
all 5393
spec 130 6 1030
spec 5394 17 5395
spec 5387 42 5396
mp 642 5397 1030
= 25 42
spec 5375 1 1030
mp 5399 5400 5011
intro 5401
mp 5377 5398 5402
mp 633 5373 5403
mp 113 5354 5404
= 7 570
imp 5406 89
all 5407
imp 5408 89
= 174 5355
imp 5410 89
all 5411
imp 5412 89
imp 5413 113
imp 657 5414
spec 5369 1 5370
spec 5415 5 5416
+ 132 571
= 3770 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 664 5425
= 4565 3615
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 887 5433
all 5434
spec 342 17 1030
spec 5435 5 5436
spec 5426 1 5437
mp 330 5438 1030
mp 339 5417 5439
= 118 570
imp 5441 89
all 5442
imp 5443 89
imp 5381 191
imp 3581 5445
+ 5 17
imp 113 5385
imp 3577 5448
all 5449
spec 130 198 1030
spec 5450 17 5451
spec 5446 5447 5452
mp 372 5453 1030
= 18 5447
spec 5442 5 1030
spec 5009 5 5010
mp 5455 5456 5457
intro 5458
mp 5444 5454 5459
mp 5409 5440 5460
mp 209 5405 5461
intro 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
mp 648 5346 5468
intro 5469
= 174 17
imp 5471 89
all 5472
imp 5473 89
spec 186 5 1030
+ 629 1
= 5476 17
imp 5477 89
all 5478
imp 5479 89
= 460 567
imp 5481 89
all 5482
imp 5483 89
+ 567 1
= 5485 5
imp 5486 89
all 5487
imp 5488 89
imp 5489 5385
imp 5484 5490
spec 5394 42 5395
spec 5491 5 5492
mp 633 5493 1030
imp 191 5489
imp 657 5495
+ 17 439
+ 5497 1
= 5498 5
imp 5499 89
all 5500
imp 5501 89
imp 191 5502
imp 887 5503
all 5504
spec 627 17 1030
spec 5505 1 5506
spec 5496 5 5507
mp 339 5508 5439
imp 126 89
imp 5510 372
spec 435 5 1030
spec 5511 1 5512
mp 205 5513 1030
mp 433 5509 5514
mp 5480 5494 5515
mp 5474 5475 5516
intro 5517
dne 5518
intro 5519
intro 5520
gen 5521
gen 5522
gen 5523
mp 638 5470 5524
intro 5525
= 25 173
imp 5527 89
all 5528
imp 5529 89
= 118 350
imp 5531 89
all 5532
imp 5533 89
imp 5385 126
imp 5534 5535
= 133 17
imp 5537 89
all 5538
imp 5539 89
imp 113 5381
imp 5540 5541
all 5542
spec 130 5 1030
spec 5543 6 5544
spec 5536 1 5545
spec 107 5 1030
mp 5530 5546 5547
mp 191 5548 1030
= 1618 17
imp 5550 89
all 5551
imp 5552 89
= 164 17
imp 5554 89
all 5555
imp 5556 89
= 1618 140
imp 5558 89
all 5559
imp 5560 89
+ 132 439
+ 5562 1
= 5563 138
imp 5564 89
all 5565
imp 5566 89
= 139 5
imp 5568 89
all 5569
imp 5570 89
= 5563 5
imp 5572 89
all 5573
imp 5574 89
imp 5571 5575
imp 5567 5576
+ 439 734
+ 5578 1
= 5579 17
imp 5580 89
all 5581
imp 5582 89
= 5579 5
imp 5584 89
all 5585
imp 5586 89
imp 113 5587
imp 5583 5588
all 5589
spec 130 570 1030
spec 5590 25 5591
spec 5577 5 5592
= 118 117
imp 5594 89
all 5595
imp 5596 89
= 133 132
imp 5598 89
all 5599
imp 5600 89
= 1702 5
imp 5602 89
all 5603
imp 5604 89
= 5563 1621
imp 5606 89
all 5607
imp 5608 89
imp 5605 5609
imp 5601 5610
= 1702 439
imp 5612 89
all 5613
imp 5614 89
+ 1300 1
+ 439 5
= 5616 5617
imp 5618 89
all 5619
imp 5620 89
imp 113 5621
imp 5615 5622
all 5623
= 4964 117
imp 5625 89
all 5626
imp 5627 89
+ 734 17
+ 5629 1
= 5630 140
imp 5631 89
all 5632
imp 5633 89
imp 113 5634
imp 5628 5635
all 5636
all 5637
spec 149 17 1030
spec 5638 17 5639
spec 5624 117 5640
spec 5611 1 5641
spec 97 17 1030
mp 5597 5642 5643
= 571 5
imp 5645 89
all 5646
imp 5647 89
imp 197 5605
imp 5648 5649
spec 565 117 1030
spec 5650 1 5651
+ 138 571
= 580 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 4063
imp 4063 5660
imp 5662 89
imp 5661 5663
+ 1300 737
= 736 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 5648
imp 5648 5672
imp 5674 89
imp 5673 5675
imp 5676 89
+ 602 1557
= 4573 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
= 737 5
imp 5686 89
all 5687
imp 5688 89
imp 5685 5689
imp 5689 5685
imp 5691 89
imp 5690 5692
imp 5693 89
all 5694
spec 617 117 1030
spec 5695 17 5696
spec 5677 1 5697
mp 5661 1030 1030
intro 5699
intro 5700
mp 5664 5698 5701
intro 5702
dne 5703
= 1 140
refl 25
law 5706
subst 5705 25 5 1030 5707
subst 4477 5 25 5708 1030
mp 5660 5704 5709
mp 4063 5652 5710
mp 197 5711 1030
mp 5381 5644 5712
mp 5561 5593 5713
= 140 1
imp 5715 5571
spec 115 25 1030
spec 5716 5 5717
mp 110 5718 1030
mp 5557 5714 5719
intro 5720
= 117 1
imp 5722 89
imp 3705 5723
spec 194 17 1030
spec 5724 5 5725
mp 3577 5726 1030
= 4810 1
= 4810 118
subst 232 1 0 1030 1060
refl 4799
law 5731
subst 5729 0 1 5730 5732
subst 5728 25 5 1030 5733
= 1 4810
subst 5735 4799 17 4801 5732
subst 5722 4799 5 5734 5736
mp 37 5727 5737
intro 5738
mp 197 5721 5739
mp 5553 1030 5740
intro 5741
gen 5742
mp 112 5549 5743
intro 5744
dne 5745
intro 5746
intro 5747
gen 5748
gen 5749
gen 5750
mp 628 5526 5751
intro 5752
imp 4070 4063
spec 318 17 1030
spec 5754 1 5755
+ 602 320
+ 4810 322
= 5757 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
+ 570 568
+ 4799 571
= 5766 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
= 649 3871
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5774 5781
+ 567 735
+ 570 737
= 5783 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 3622
all 5792
+ 567 1555
+ 570 1557
= 5794 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 2951
all 5803
all 5804
spec 592 17 1030
spec 5805 1 5806
spec 5793 0 5807
spec 5782 5 5808
+ 1341 568
= 5810 650
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
+ 5 0
= 1 4799
add0 5
law 5820
refl 5818
law 5822
subst 5819 5818 5 5821 5823
refl 8
law 5825
spec 5426 8 5437
mp 610 5827 1030
subst 5425 8 8 5826 5828
subst 5817 5 5818 5824 5829
mp 5765 5809 5830
mp 3758 5756 5831
intro 5832
mp 611 1030 5833
= 5757 332
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
+ 1341 571
= 3770 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5817 5849
spec 5435 8 5436
spec 5850 5 5851
+ 132 0
+ 5853 571
= 3770 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5781 5774
imp 3622 5791
all 5863
imp 2951 5802
all 5865
all 5866
spec 597 17 1030
spec 5867 1 5868
spec 5864 0 5869
spec 5862 5 5870
spec 4071 1 4072
mp 293 5872 1030
mp 3758 5871 5873
subst 5861 8 8 5826 5874
subst 5817 5818 5 5821 5875
mp 5841 5852 5876
intro 5877
mp 612 5834 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 618 5753 5883
intro 5884
= 321 3751
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
* 117 0
+ 17 5893
= 5894 305
imp 5895 89
all 5896
imp 5897 89
spec 5890 0 1030
= 4861 3534
spec 5896 1 1030
= 5894 1
= 153 1
+ 0 153
= 1 5904
= 5904 1
+ 0 2390
spec 3 2390 1030
= 5904 2
refl 3534
law 5910
subst 5909 70 2390 2419 5911
subst 5906 5907 2390 5908 5912
subst 5905 3534 2390 5913 5911
subst 5903 2390 3534 5914 2419
refl 70
law 5916
subst 2334 70 5 1030 5917
subst 481 70 3534 5915 5918
= 5894 25
mul0 17
law 5921
refl 4861
law 5923
subst 5920 1033 0 5922 5924
subst 5902 5818 5 5821 5925
subst 5902 5 3534 5919 5926
mp 5900 5901 5927
intro 5928
mp 5898 5899 5929
intro 5930
mp 5892 1030 5931
intro 5932
gen 5933
mp 315 1030 5934
intro 5935
dne 5936
intro 5937
gen 5938
gen 5939
mp 601 5885 5940
intro 5941
+ 1736 735
+ 1589 737
= 5943 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
+ 132 734
+ 5952 1555
+ 5562 1557
= 5953 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
= 1759 5944
imp 5962 89
all 5963
imp 5964 89
spec 5959 5 1030
spec 5963 1 1030
= 1759 1
= 1 1630
= 1630 1
subst 5970 1588 1584 1629 1638
subst 5969 572 1584 5971 1637
subst 1833 1584 572 5972 1838
subst 1844 580 581 1030 1846
subst 1830 1812 572 5973 5974
= 1 1829
subst 5976 1811 1690 1848 1846
subst 5968 1735 1690 1758 1763
subst 5968 1690 1811 5977 5978
subst 5968 1811 572 5975 5979
mp 573 5967 5980
intro 5981
mp 5965 5966 5982
intro 5983
mp 5961 1030 5984
intro 5985
gen 5986
mp 584 1030 5987
intro 5988
dne 5989
mp 5951 1030 5990
intro 5991
gen 5992
mp 587 1030 5993
intro 5994
dne 5995
intro 5996
gen 5997
gen 5998
gen 5999
gen 6000
mp 598 5942 6001
intro 6002
subst 5970 1584 1812 1839 5971
subst 5968 572 1812 6004 1030
= 1 1759
subst 6006 569 1690 5978 1762
subst 1830 1690 569 6007 1848
subst 1830 569 1812 6005 6008
mp 1813 1828 6009
mp 582 1810 6010
intro 6011
mp 1808 1809 6012
intro 6013
mp 1804 1030 6014
intro 6015
gen 6016
mp 575 1030 6017
intro 6018
dne 6019
mp 745 1030 6020
intro 6021
gen 6022
mp 578 1030 6023
intro 6024
dne 6025
intro 6026
gen 6027
gen 6028
gen 6029
gen 6030
mp 593 6003 6031
intro 6032
+ 153 1
= 6034 17
imp 6035 89
all 6036
imp 6037 89
= 118 153
imp 6039 89
all 6040
imp 6041 89
= 133 151
imp 6043 89
all 6044
imp 6045 89
= 152 5
imp 6047 89
all 6048
imp 6049 89
imp 6050 5381
imp 6046 6051
= 1702 17
imp 6053 89
all 6054
imp 6055 89
imp 113 5605
imp 6056 6057
all 6058
spec 130 17 1030
spec 6059 70 6060
spec 6052 5 6061
= 133 320
imp 6063 89
all 6064
imp 6065 89
imp 347 6066
spec 561 17 1030
spec 6067 1 6068
spec 4363 1 4364
spec 102 1 1030
mp 102 6070 6071
subst 196 0 1 1030 4143
mp 196 1030 6073
intro 6074
mp 3495 6072 6075
mp 347 6069 6076
mp 6042 6062 6077
imp 5903 6050
spec 115 70 1030
spec 6079 5 6080
mp 313 6081 1030
mp 6038 6078 6082
intro 6083
= 153 281
subst 6085 1 0 1030 5917
subst 5903 1033 0 5922 6086
subst 481 70 0 6087 5918
mp 388 1030 6088
intro 6089
mp 197 6084 6090
mp 122 1030 6091
intro 6092
gen 6093
mp 315 1030 6094
intro 6095
dne 6096
intro 6097
intro 6098
gen 6099
gen 6100
mp 566 6033 6101
intro 6102
* 17 51
+ 6104 1
= 6105 69
imp 6106 89
all 6107
imp 6108 89
= 25 6104
imp 6110 89
all 6111
imp 6112 89
* 117 51
= 118 6114
imp 6115 89
all 6116
imp 6117 89
+ 6114 1
= 6119 5
imp 6120 89
all 6121
imp 6122 89
imp 6123 126
imp 6118 6124
spec 5543 1130 5544
spec 6125 59 6126
= 5 1130
imp 481 126
spec 115 5 1030
spec 6129 1130 6130
= 1 6104
spec 53 5 1030
refl 1130
law 6134
subst 6132 1130 5 6133 6135
mp 6128 6131 6136
mp 6113 6127 6137
= 25 17
imp 6139 89
all 6140
imp 6141 89
= 6119 153
imp 6143 89
all 6144
imp 6145 89
imp 347 6146
imp 5597 6147
= 152 320
imp 6149 89
all 6150
imp 6151 89
imp 113 6152
imp 5601 6153
all 6154
= 1702 117
imp 6156 89
all 6157
imp 6158 89
+ 2895 1
= 6160 153
imp 6161 89
all 6162
imp 6163 89
imp 113 6164
imp 6159 6165
all 6166
all 6167
spec 162 5 1030
spec 6168 5 6169
spec 6155 51 6170
spec 6148 1 6171
spec 97 5 1030
mp 6142 6172 6173
mp 347 6174 1030
mp 6109 6138 6175
intro 6176
gen 6177
gen 6178
mp 562 6103 6179
intro 6180
= 373 132
imp 6182 89
imp 372 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 347 6191
spec 385 5 1030
spec 6192 1 6193
mp 347 6194 6076
imp 506 89
all 6196
imp 6197 89
imp 3819 2052
= 3825 439
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 397 6204
imp 6205 89
imp 3824 6206
imp 6207 89
imp 6199 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
spec 6211 1 1030
imp 403 6210
imp 698 3658
= 722 734
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 474 6221
imp 6222 89
imp 704 6223
imp 6224 89
imp 6216 6225
imp 6226 89
imp 479 6227
all 6228
= 373 734
imp 6230 89
imp 372 6231
imp 6232 89
= 1 734
imp 387 6234
= 495 1554
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 372 6240
imp 6241 89
imp 393 6242
imp 6243 89
imp 6235 6244
imp 6245 89
imp 6233 6246
all 6247
all 6248
spec 549 117 1030
spec 6249 17 6250
spec 6229 5 6251
spec 6215 1 6252
mp 377 6253 1030
mp 506 6214 6254
intro 6255
mp 6213 1030 6256
intro 6257
gen 6258
mp 379 1030 6259
intro 6260
dne 6261
mp 6198 1030 6262
intro 6263
gen 6264
mp 382 6195 6265
intro 6266
dne 6267
mp 553 1030 6268
intro 6269
= 5 5
imp 196 6271
+ 59 17
= 6273 17
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 191 6278
imp 6279 89
imp 347 6280
imp 6281 89
imp 6272 6282
imp 6283 89
spec 551 5 1030
intro 4779
mp 6272 1030 6286
spec 3496 1 3497
mp 347 6288 1030
mp 1031 6289 5730
intro 6290
dne 6291
intro 6292
mp 6281 6287 6293
intro 6294
mp 6284 6285 6295
intro 6296
mp 553 1030 6297
intro 6298
mp 197 6270 6299
intro 6300
dne 6301
gen 6302
gen 6303
mp 555 6181 6304
intro 6305
spec 3496 17 3497
= 224 173
imp 6308 89
all 6309
imp 6310 89
imp 191 347
imp 6311 6312
spec 3710 198 3711
spec 6313 17 6314
spec 3718 1 3719
mp 102 6316 6071
mp 228 6315 6317
mp 372 1030 1030
intro 6319
intro 6320
mp 376 1030 6321
intro 6322
dne 6323
mp 372 6318 6324
mp 393 6307 6325
refl 17
law 6327
subst 493 17 0 1030 6328
mp 4408 6326 6329
intro 6330
dne 6331
intro 6332
mp 494 1030 6333
mp 372 1030 6324
spec 497 5 1030
mp 374 1030 1030
intro 6337
intro 6338
mp 376 1030 6339
intro 6340
dne 6341
mp 374 6336 6342
intro 6343
mp 499 6335 6344
intro 6345
intro 6346
mp 503 6334 6347
intro 6348
intro 6349
gen 6350
gen 6351
gen 6352
gen 6353
mp 550 6306 6354
intro 6355
= 6034 132
imp 6357 89
imp 397 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 393 6363
imp 6364 89
imp 3800 6365
imp 6366 89
imp 6367 89
all 6368
= 373 439
imp 6370 89
imp 372 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 420 6376
imp 6377 89
imp 416 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
spec 428 17 1030
spec 6383 5 6384
= 321 3783
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
spec 6390 1 1030
+ 117 1033
= 4862 6394
spec 536 0 1030
= 304 1
+ 153 17
= 6398 1
+ 132 5893
= 1 6400
= 6400 1
= 6400 133
refl 6394
law 6404
subst 6403 1033 0 5922 6405
subst 6402 4810 117 4812 6406
subst 6401 6394 117 6407 6405
= 152 439
imp 6409 89
imp 474 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 3824 6415
imp 6416 89
imp 4119 6417
imp 6418 89
imp 6210 6357
imp 6419 6420
imp 698 388
= 6160 734
imp 6423 89
imp 3955 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 704 6429
imp 6430 89
imp 6422 6431
imp 6432 89
imp 6227 476
imp 6433 6434
all 6435
= 399 1554
imp 6437 89
imp 397 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 393 6443
imp 6444 89
imp 389 6445
imp 6446 89
imp 6246 6230
imp 6447 6448
all 6449
all 6450
spec 518 117 1030
spec 6451 17 6452
spec 6436 1 6453
spec 6421 5 6454
mp 6367 6455 1030
mp 770 6456 1030
subst 6399 117 6394 6408 6457
+ 2390 5
= 1 6398
= 6398 42
refl 522
law 6462
subst 6461 70 2390 2419 6463
subst 6460 522 6459 6464 6463
+ 5 2390
spec 15 5 1030
spec 5399 2390 6467
= 304 25
refl 4862
law 6470
subst 6469 70 2390 2419 6471
subst 6397 6466 6459 6468 6472
subst 6397 6459 522 6465 6473
subst 6397 522 6394 6458 6474
mp 6395 6396 6475
intro 6476
mp 538 6393 6477
intro 6478
mp 6392 1030 6479
intro 6480
gen 6481
mp 6369 6385 6482
intro 6483
dne 6484
intro 6485
gen 6486
gen 6487
gen 6488
mp 545 6356 6489
intro 6490
imp 3819 387
+ 465 1
= 6493 439
imp 6494 89
imp 474 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 3824 6500
imp 6501 89
imp 6492 6502
imp 6503 89
imp 6210 403
imp 6504 6505
imp 3824 6506
imp 6227 479
imp 6433 6508
imp 704 6509
all 6510
imp 6246 6233
imp 6447 6512
imp 393 6513
all 6514
all 6515
spec 512 117 1030
spec 6516 17 6517
spec 6511 5 6518
spec 6507 1 6519
mp 393 6520 4415
mp 410 6521 1030
mp 506 6522 1030
mp 376 6523 6339
intro 6524
dne 6525
mp 374 1030 6526
intro 6527
+ 398 5
= 6529 1
spec 3 1 1030
= 6529 13
= 398 1
= 398 2390
refl 69
law 6535
subst 6534 17 0 1030 6536
subst 6533 681 0 4814 6537
refl 373
law 6539
subst 6532 69 0 6538 6540
subst 6530 2 1 6531 6541
subst 6530 1 117 4426 6542
mp 374 1030 6543
intro 6544
mp 4170 6528 6545
intro 6546
dne 6547
intro 6548
intro 6549
gen 6550
gen 6551
gen 6552
gen 6553
mp 519 6491 6554
intro 6555
mp 407 1030 1030
intro 6557
intro 6558
mp 409 1030 6559
intro 6560
dne 6561
mp 393 6562 1030
= 6529 132
imp 6564 89
imp 3581 6565
imp 6566 89
+ 2627 1
= 6568 734
imp 6569 89
imp 3955 6570
imp 6571 89
= 5 17
imp 6573 89
imp 5722 6574
+ 465 5
= 6576 439
imp 6577 89
imp 708 6578
imp 6579 89
+ 2627 17
= 6581 734
imp 6582 89
imp 4460 6583
imp 6584 89
imp 4208 4259
imp 6585 6586
= 438 1554
imp 6588 89
all 6589
imp 6590 89
* 734 439
+ 6592 117
= 6593 1554
imp 6594 89
imp 6591 6595
imp 6596 89
= 439 5
imp 6598 5723
imp 6599 89
imp 4230 6600
imp 6597 6601
all 6602
* 1554 734
+ 6604 17
= 6605 2827
imp 6606 89
imp 4241 6607
imp 6608 89
= 734 5
imp 6610 482
imp 6611 89
imp 4256 6612
imp 6609 6613
all 6614
all 6615
spec 4287 117 4304
spec 6616 5 6617
spec 6603 1 6618
spec 6587 17 6619
mp 6580 6620 1030
mp 4182 6621 1030
mp 6573 1030 1030
intro 6623
intro 6624
mp 6575 6622 6625
intro 6626
dne 6627
subst 6572 5 17 6628 1030
intro 6629
mp 4182 6630 4320
mp 470 1030 6631
intro 6632
gen 6633
mp 4175 1030 6634
intro 6635
dne 6636
intro 6637
mp 4176 6638 4334
intro 6639
mp 3581 6640 4342
intro 6641
mp 3824 4355 1030
mp 4179 6642 6643
intro 6644
mp 400 1030 1030
intro 6646
intro 6647
mp 402 1030 6648
intro 6649
dne 6650
mp 400 6645 6651
intro 6652
mp 397 1030 1030
intro 6654
intro 6655
mp 402 1030 6656
intro 6657
dne 6658
mp 397 6653 6659
intro 6660
mp 403 6661 1030
mp 6567 1030 6662
intro 6663
gen 6664
mp 405 6563 6665
intro 6666
dne 6667
intro 6668
intro 6669
intro 6670
gen 6671
gen 6672
gen 6673
gen 6674
mp 513 6556 6675
intro 6676
= 439 198
imp 6678 89
all 6679
spec 348 132 1030
spec 3707 132 3712
mp 3697 6682 3722
intro 4318
intro 6684
mp 469 1030 6685
intro 6686
dne 6687
mp 464 6683 6688
mp 704 6681 6689
= 132 17
imp 480 89
imp 6691 6692
imp 6693 89
= 438 6
imp 6695 89
all 6696
imp 6697 89
* 198 132
+ 6699 117
= 6700 734
imp 6701 89
imp 6698 6702
imp 6703 89
* 198 17
+ 6705 5
= 6706 734
imp 6707 89
imp 178 6708
imp 6709 89
= 118 439
imp 6711 89
all 6712
imp 6713 89
= 4964 5
imp 6715 89
all 6716
imp 6717 89
= 8 734
imp 6719 89
all 6720
imp 6721 89
imp 6722 4231
imp 6718 6723
spec 219 132 1030
spec 6724 17 6725
= 460 173
imp 6727 89
all 6728
imp 6729 89
* 6 117
+ 6731 17
= 6732 1554
+ 58 132
= 6734 1554
= 8 132
imp 6736 89
all 6737
imp 6738 89
imp 6735 6739
imp 6733 6740
imp 6730 6741
= 438 350
imp 6743 89
all 6744
imp 6745 89
* 173 5
+ 6747 117
= 6748 2827
* 173 1
+ 6750 439
= 6751 2827
imp 6752 209
imp 6749 6753
imp 6746 6754
all 6755
= 4194 437
imp 6757 89
all 6758
imp 6759 89
* 350 5
+ 6761 132
= 6762 2858
+ 355 17
= 6764 2858
imp 6765 209
imp 6763 6766
imp 6760 6767
all 6768
all 6769
= 446 4288
= 449 4288
imp 6772 209
imp 6771 6773
imp 444 6774
all 6775
all 6776
all 6777
v n11
= 446 6779
= 449 6779
imp 6781 209
imp 6780 6782
imp 444 6783
all 6784
all 6785
all 6786
all 6787
spec 458 734 1030
spec 6788 1 6789
spec 6778 5 6790
spec 6770 117 6791
spec 6756 17 6792
spec 6742 132 6793
mp 178 6794 1030
mp 6707 6795 1030
mp 6701 6796 1030
mp 6159 6726 6797
= 4194 173
imp 6799 89
all 6800
imp 6801 89
* 6 439
+ 6803 132
= 6804 1554
+ 58 17
= 6806 1554
imp 6807 6722
imp 6805 6808
imp 6802 6809
= 4216 350
imp 6811 89
all 6812
imp 6813 89
+ 6747 439
= 6815 2827
+ 6750 117
= 6817 2827
imp 6818 209
imp 6816 6819
imp 6814 6820
all 6821
s 1554
+ 6823 1
= 6824 437
imp 6825 89
all 6826
imp 6827 89
+ 6761 734
= 6829 2858
imp 6830 6766
imp 6828 6831
all 6832
all 6833
spec 6778 117 6790
spec 6834 5 6835
spec 6822 132 6836
spec 6810 17 6837
mp 6698 6838 1030
mp 6701 6839 1030
mp 6707 6840 1030
mp 6714 6798 6841
mp 6691 1030 6842
+ 6699 5
= 6700 6844
= 1611 42
imp 6846 6691
= 1703 13
imp 6848 6598
all 6849
spec 46 117 1030
spec 6850 5 6851
spec 6847 6699 6852
= 6804 1
= 1554 1
= 6732 6806
refl 132
law 6857
subst 3658 132 17 6842 6858
refl 6706
law 6860
subst 6856 17 132 6859 6861
= 1 6732
subst 6863 6706 734 1030 6861
subst 6855 6706 6844 6862 6864
subst 6854 734 6844 6865 1030
mp 6845 6853 6866
mp 480 6843 6867
intro 6868
intro 6869
mp 6707 1030 1030
intro 6871
intro 6872
mp 6709 1030 6873
intro 6874
dne 6875
mp 6707 6870 6876
intro 6877
mp 178 1030 1030
intro 6879
intro 6880
mp 6709 1030 6881
intro 6882
dne 6883
mp 178 6878 6884
intro 6885
+ 2416 17
= 6887 1554
imp 6888 89
imp 5385 6889
imp 6890 89
subst 6891 439 198 1030 1030
mp 6710 6886 6892
intro 6893
mp 6701 1030 1030
intro 6895
intro 6896
mp 6703 1030 6897
intro 6898
dne 6899
mp 6701 6894 6900
intro 6901
mp 6698 1030 1030
intro 6903
intro 6904
mp 6703 1030 6905
intro 6906
dne 6907
mp 6698 6902 6908
intro 6909
= 4194 5
imp 6911 89
all 6912
imp 6913 89
+ 1583 132
= 6915 1554
imp 6916 89
imp 6914 6917
imp 6918 89
subst 6919 439 198 1030 1030
mp 6704 6910 6920
mp 6694 1030 6921
intro 6922
gen 6923
mp 6680 6690 6924
intro 6925
dne 6926
intro 6927
intro 6928
gen 6929
gen 6930
gen 6931
gen 6932
gen 6933
gen 6934
mp 492 6677 6935
intro 6936
* 440 17
+ 6938 132
s 6939
+ 6940 1
= 6941 6939
imp 6942 89
all 6943
imp 6944 89
spec 186 446 1030
* 440 5
+ 6947 117
+ 6948 1
= 6949 6939
imp 6950 89
all 6951
imp 6952 89
= 6941 6948
imp 6954 89
all 6955
imp 6956 89
* 4215 117
+ 6958 439
s 6959
+ 6960 1
* 4215 17
+ 6962 132
= 6961 6963
imp 6964 89
all 6965
imp 6966 89
+ 6963 1
= 6968 5
imp 6969 89
all 6970
imp 6971 89
= 6961 5
imp 6973 89
all 6974
imp 6975 89
imp 6972 6976
imp 6967 6977
* 6823 132
+ 6979 734
s 6980
+ 6981 1
= 6982 17
imp 6983 89
all 6984
imp 6985 89
= 6982 5
imp 6987 89
all 6988
imp 6989 89
imp 113 6990
imp 6986 6991
all 6992
s 446
spec 130 6994 1030
spec 6993 449 6995
spec 6978 446 6996
+ 6938 440
+ 6998 1
= 6999 6948
imp 7000 89
all 7001
imp 7002 89
= 6941 6998
imp 7004 89
all 7005
imp 7006 89
+ 6958 4215
= 6961 7008
imp 7009 89
all 7010
imp 7011 89
+ 7008 1
= 7013 5
imp 7014 89
all 7015
imp 7016 89
imp 7017 6976
imp 7012 7018
+ 445 437
spec 6993 7020 6995
spec 7019 449 7021
+ 6938 437
+ 7023 1
= 7024 6998
imp 7025 89
all 7026
imp 7027 89
= 6941 7023
imp 7029 89
all 7030
imp 7031 89
+ 6958 440
= 6961 7033
imp 7034 89
all 7035
imp 7036 89
+ 7033 1
= 7038 5
imp 7039 89
all 7040
imp 7041 89
imp 7042 6976
imp 7037 7043
+ 445 350
spec 6993 7045 6995
spec 7044 7020 7046
= 6994 7045
= 6940 1
imp 7049 6976
spec 115 6994 1030
spec 7050 7045 7051
= 1 7023
addS 445 117
law 7054
refl 7045
law 7056
subst 7053 7045 6994 7055 7057
mp 7048 7052 7058
mp 7032 7047 7059
+ 6938 1
= 7061 6938
imp 7062 89
all 7063
imp 7064 89
+ 6958 1
= 7066 6958
imp 7067 89
all 7068
imp 7069 89
+ 6958 5
= 7038 7071
imp 7072 89
all 7073
imp 7074 89
imp 6914 7075
imp 7070 7076
+ 6979 1
= 7078 6979
imp 7079 89
all 7080
imp 7081 89
+ 6979 17
+ 7083 1
+ 6979 5
= 7084 7085
imp 7086 89
all 7087
imp 7088 89
imp 113 7089
imp 7082 7090
all 7091
s 2827
* 7093 439
+ 7094 1
= 7095 117
imp 7096 89
all 7097
imp 7098 89
+ 7094 17
+ 7100 1
= 7101 140
imp 7102 89
all 7103
imp 7104 89
imp 113 7105
imp 7099 7106
all 7107
all 7108
spec 149 445 1030
spec 7109 445 7110
spec 7092 350 7111
spec 7077 437 7112
spec 97 445 1030
mp 7065 7113 7114
mp 444 7115 1030
mp 7028 7060 7116
mp 7007 7022 7117
+ 6947 1
= 7119 6948
imp 7120 89
all 7121
imp 7122 89
= 6999 6947
imp 7124 89
all 7125
imp 7126 89
= 7013 6962
imp 7128 89
all 7129
imp 7130 89
+ 6962 1
= 7132 5
imp 7133 89
all 7134
imp 7135 89
imp 7136 7017
imp 7131 7137
+ 6979 6823
+ 7139 1
= 7140 17
imp 7141 89
all 7142
imp 7143 89
= 7140 5
imp 7145 89
all 7146
imp 7147 89
imp 113 7148
imp 7144 7149
all 7150
spec 130 7020 1030
spec 7151 448 7152
spec 7138 449 7153
* 440 173
+ 7155 1
= 7156 6947
imp 7157 89
all 7158
imp 7159 89
= 6999 7155
imp 7161 89
all 7162
imp 7163 89
* 4215 350
= 7013 7165
imp 7166 89
all 7167
imp 7168 89
+ 7165 1
= 7170 5
imp 7171 89
all 7172
imp 7173 89
imp 7174 7017
imp 7169 7175
* 437 6
spec 7151 7177 7152
spec 7176 448 7178
= 7020 7177
= 6998 1
imp 7181 7017
spec 115 7020 1030
spec 7182 7177 7183
= 1 7155
mulS 437 5
law 7186
refl 7177
law 7188
subst 7185 7177 7020 7187 7189
mp 7180 7184 7190
mp 7164 7179 7191
= 4194 440
imp 7193 89
all 7194
imp 7195 89
= 4216 4215
imp 7197 89
all 7198
imp 7199 89
* 4215 5
= 7170 7201
imp 7202 89
all 7203
imp 7204 89
imp 5385 7205
imp 7200 7206
= 6824 6823
imp 7208 89
all 7209
imp 7210 89
* 6823 17
+ 7212 1
* 6823 5
= 7213 7214
imp 7215 89
all 7216
imp 7217 89
imp 113 7218
imp 7211 7219
all 7220
+ 7093 1
= 7222 117
imp 7223 89
all 7224
imp 7225 89
* 7093 17
+ 7227 1
= 7228 153
imp 7229 89
all 7230
imp 7231 89
imp 113 7232
imp 7226 7233
all 7234
all 7235
spec 162 437 1030
spec 7236 437 7237
spec 7221 6 7238
spec 7207 1 7239
spec 97 437 1030
mp 7196 7240 7241
mp 191 7242 1030
mp 7160 7192 7243
mp 7127 7154 7244
= 449 449
spec 7121 17 1030
refl 449
law 7248
mp 7246 7247 7249
intro 7250
mp 7123 7245 7251
mp 7003 7118 7252
mp 6957 6997 7253
= 449 446
= 6948 1
imp 7256 6972
spec 115 449 1030
spec 7257 446 7258
= 1 6939
refl 446
law 7261
subst 7260 446 439 1030 7262
subst 7256 439 446 7263 1030
mp 7255 7259 7264
mp 6953 7254 7265
mp 6945 6946 7266
intro 7267
imp 209 89
spec 435 1 1030
spec 434 5 7270
mp 7269 7271 1030
mp 191 7268 7272
intro 7273
dne 7274
intro 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
gen 7281
gen 7282
gen 7283
mp 459 6937 7284
intro 7285
imp 232 89
spec 215 1 1030
spec 214 5 7288
imp 5510 5350
spec 211 5 1030
spec 7290 1 7291
mp 205 7292 1030
mp 209 7289 7293
spec 6129 1 6130
subst 232 1 5 1030 1060
mp 109 7295 7296
mp 113 1030 7297
intro 7298
mp 7287 7294 7299
intro 7300
gen 7301
gen 7302
mp 436 7286 7303
intro 7304
imp 6369 89
imp 479 89
all 7307
imp 7308 89
imp 3824 7309
imp 7310 89
imp 3820 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
spec 7314 5 1030
imp 403 6504
imp 479 6433
all 7319
imp 6233 6447
all 7321
all 7322
spec 414 117 1030
spec 7323 17 7324
spec 7320 5 7325
spec 7318 1 7326
mp 377 7327 1030
mp 410 7317 7328
intro 7329
mp 7316 1030 7330
intro 7331
gen 7332
mp 379 1030 7333
intro 7334
dne 7335
mp 7306 1030 7336
intro 7337
gen 7338
mp 382 6195 7339
intro 7340
dne 7341
mp 427 1030 7342
intro 7343
imp 196 4092
+ 1032 1
= 7346 17
imp 7347 89
imp 433 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 347 7353
imp 7354 89
imp 7345 7355
imp 7356 89
spec 425 0 1030
mp 7345 1030 4144
mp 7354 7359 6293
intro 7360
mp 7357 7358 7361
intro 7362
mp 427 1030 7363
intro 7364
mp 197 7344 7365
intro 7366
dne 7367
gen 7368
gen 7369
mp 429 7305 7370
intro 7371
mp 389 1030 6333
spec 404 1 1030
mp 377 7374 1030
intro 7375
intro 7376
mp 407 7373 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
mp 415 7372 7384
intro 7385
spec 348 1 1030
mp 347 7387 1030
imp 6363 89
all 7389
imp 7390 89
imp 6376 89
all 7392
imp 7393 89
subst 520 5 198 1030 4779
= 7 173
imp 7396 89
all 7397
imp 7398 89
+ 6750 5
= 7400 132
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7399 7405
imp 7406 89
imp 7407 89
all 7408
spec 367 1 1030
spec 366 17 7410
= 7 437
imp 7412 89
all 7413
imp 7414 89
+ 6761 1
= 7416 439
imp 7417 89
imp 7415 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
= 7 440
imp 7427 89
all 7428
imp 7429 89
+ 445 1
= 7431 734
imp 7432 89
imp 7430 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
spec 7439 1 1030
= 174 350
imp 7443 89
all 7444
imp 7445 89
imp 7446 7402
imp 7447 89
spec 7421 5 1030
mp 7446 1030 1030
mp 7401 7450 1030
intro 7451
mp 7448 7449 7452
intro 7453
mp 7423 7442 7454
intro 7455
mp 7441 1030 7456
intro 7457
gen 7458
mp 7403 1030 7459
intro 7460
dne 7461
intro 7462
mp 7404 1030 1030
intro 7464
intro 7465
mp 7406 1030 7466
intro 7467
dne 7468
mp 7404 7463 7469
intro 7470
mp 7399 1030 1030
intro 7472
intro 7473
mp 7406 1030 7474
intro 7475
dne 7476
mp 7399 7471 7477
intro 7478
mp 7407 7479 1030
mp 7426 1030 7480
intro 7481
gen 7482
mp 7409 7411 7483
intro 7484
dne 7485
subst 7394 198 5 7395 7486
mp 7391 1030 7487
intro 7488
gen 7489
mp 201 7388 7490
intro 7491
dne 7492
intro 7493
gen 7494
gen 7495
mp 386 7386 7496
intro 7497
= 356 173
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 354 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 366 7508
all 7509
= 7400 0
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7399 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
ind 366
+ 58 0
= 7522 0
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 228 7527
imp 7528 89
spec 7518 0 1030
spec 228 1 1030
mp 228 1030 7531
* 198 0
+ 7533 0
= 7534 0
spec 7524 0 1030
* 6 0
+ 7537 0
= 7538 1
mul0 198
law 7540
add0 7533
law 7542
subst 7539 7533 0 7541 7543
mp 7535 7536 7544
intro 7545
mp 7526 7532 7546
intro 7547
mp 7529 7530 7548
intro 7549
mp 7520 7521 7550
+ 448 5
= 7552 350
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7415 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
mp 360 1030 1030
intro 7563
intro 7564
mp 362 1030 7565
intro 7566
dne 7567
* 440 1
+ 7569 5
= 7570 437
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7430 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
= 6 350
imp 7581 89
s 173
+ 7583 1
= 7584 437
imp 7585 89
all 7586
imp 7587 89
+ 448 173
= 7589 350
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
spec 7578 6 1030
= 174 437
imp 7598 89
all 7599
imp 7600 89
= 173 1
imp 7602 89
s 350
+ 7604 1
= 7605 5
imp 7606 89
all 7607
imp 7608 89
imp 7603 7609
imp 5385 7610
spec 215 6 1030
spec 7611 350 7612
mp 7601 7613 1030
mp 7582 7614 1030
mp 7588 1030 7615
+ 355 6
= 7617 173
spec 7591 1 1030
+ 445 173
= 7620 1
s 356
+ 445 17
s 7623
= 7624 198
refl 7622
law 7626
subst 7625 356 17 1030 7627
addS 355 5
law 7629
subst 7621 7622 173 7628 7630
mp 7618 7619 7631
intro 7632
mp 7593 7616 7633
intro 7634
mp 7596 7597 7635
intro 7636
mp 7580 1030 7637
intro 7638
+ 448 0
= 7640 350
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 3701 7645
imp 7646 89
spec 7578 0 1030
spec 228 117 1030
mp 3701 1030 7649
* 350 198
+ 7651 0
= 7652 173
spec 7642 198 1030
+ 7177 0
= 7655 1
+ 355 350
= 7020 1
+ 64 1
+ 64 173
= 7659 7660
= 1 437
= 1 173
refl 6
law 7664
subst 7663 6 350 1030 7665
refl 350
law 7667
subst 7662 350 6 7666 7668
+ 58 6
refl 7670
law 7671
subst 7661 6 350 7669 7672
subst 7658 7617 173 7631 7673
mulS 350 1
law 7675
add0 7651
law 7677
subst 7656 7651 7657 7676 7678
subst 7656 7657 173 7674 7679
mp 7653 7654 7680
intro 7681
mp 7644 7650 7682
intro 7683
mp 7647 7648 7684
intro 7685
mp 7580 1030 7686
intro 7687
mp 7582 7639 7688
intro 7689
dne 7690
mp 7580 1030 7691
intro 7692
gen 7693
mp 359 7568 7694
intro 7695
dne 7696
intro 7697
mp 354 1030 1030
intro 7699
intro 7700
mp 362 1030 7701
intro 7702
dne 7703
mp 354 7698 7704
mp 7562 1030 7705
intro 7706
gen 7707
mp 365 1030 7708
intro 7709
dne 7710
intro 7711
gen 7712
mp 7510 7551 7713
gen 7714
mp 368 7498 7715
intro 7716
spec 203 1 1030
mp 197 7718 6291
intro 7719
gen 7720
mp 349 7717 7721
intro 7722
= 649 5418
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
= 1580 4478
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
spec 7735 1 1030
= 323 321
spec 7725 5 1030
+ 132 2895
= 1 7741
refl 321
law 7743
subst 7742 321 323 1030 7744
mp 7739 7740 7745
intro 7746
mp 7727 7738 7747
intro 7748
mp 7737 1030 7749
intro 7750
gen 7751
mp 326 1030 7752
intro 7753
dne 7754
mp 7730 1030 7755
intro 7756
gen 7757
mp 329 1030 7758
intro 7759
dne 7760
intro 7761
gen 7762
gen 7763
gen 7764
mp 343 7723 7765
intro 7766
= 322 117
imp 7768 89
all 7769
imp 7770 89
+ 117 151
= 322 7772
imp 7773 89
all 7774
imp 7775 89
= 322 151
imp 7777 89
all 7778
imp 7779 89
= 571 1621
imp 7781 89
all 7782
imp 7783 89
= 571 132
imp 7785 89
all 7786
imp 7787 89
imp 7784 7788
imp 5648 7789
= 737 18
imp 7791 89
all 7792
imp 7793 89
= 737 17
imp 7795 89
all 7796
imp 7797 89
imp 7794 7798
imp 5689 7799
all 7800
spec 302 117 1030
spec 7801 17 7802
spec 7790 153 7803
= 153 153
spec 7778 5 1030
refl 153
law 7807
mp 7805 7806 7808
intro 7809
mp 7780 7804 7810
= 281 304
spec 7774 1 1030
= 320 1
= 1 7772
refl 304
law 7816
subst 7815 304 305 1030 7817
+ 0 320
= 1 7819
= 7819 1
+ 0 2416
spec 3 2416 1030
= 7819 2
spec 3312 1 3313
refl 305
law 7826
subst 7824 281 2416 7825 7827
subst 7821 7822 2416 7823 7828
subst 7820 305 2416 7829 7827
subst 7814 2416 305 7830 7825
subst 7814 305 304 7818 7831
mp 7812 7813 7832
intro 7833
mp 7776 7811 7834
mp 7771 1030 7835
intro 7836
gen 7837
mp 308 1030 7838
intro 7839
dne 7840
mp 285 1030 7841
intro 7842
gen 7843
mp 311 1030 7844
intro 7845
dne 7846
intro 7847
gen 7848
gen 7849
mp 319 7767 7850
intro 7851
= 281 5447
imp 7853 89
all 7854
imp 7855 89
= 322 17
imp 7857 89
all 7858
imp 7859 89
= 322 18
imp 7861 89
all 7862
imp 7863 89
imp 7864 4063
imp 7860 7865
= 571 17
imp 7867 89
all 7868
imp 7869 89
= 571 18
imp 7871 89
all 7872
imp 7873 89
imp 7874 5648
imp 7870 7875
all 7876
spec 297 17 1030
spec 7877 1 7878
spec 7866 5 7879
mp 293 7880 1030
spec 5399 1 6467
subst 4063 8 13 7882 1030
mp 7856 7881 7883
intro 7884
intro 7885
gen 7886
gen 7887
gen 7888
mp 303 7852 7889
intro 7890
= 322 602
imp 7892 89
all 7893
= 571 117
imp 7895 89
all 7896
imp 7897 89
+ 1341 1
= 7899 132
imp 7900 89
all 7901
imp 7902 89
spec 92 132 1030
subst 5689 0 17 6329 7904
intro 7905
= 118 0
imp 7907 89
all 7908
imp 7909 89
spec 279 17 1030
+ 0 132
= 1618 7912
imp 7913 89
all 7914
imp 7915 89
+ 0 5
= 1622 7917
imp 7918 89
all 7919
imp 7920 89
= 133 0
imp 7922 89
all 7923
imp 7924 89
imp 7921 7925
+ 5617 1
= 7927 18
imp 7928 89
all 7929
imp 7930 89
imp 7931 6056
all 7932
spec 171 17 1030
spec 7933 0 7934
spec 7926 117 7935
= 7899 7912
imp 7937 89
all 7938
imp 7939 89
= 1618 1341
imp 7941 89
all 7942
imp 7943 89
= 5563 1366
imp 7945 89
all 7946
imp 7947 89
+ 1366 1
= 7949 5
imp 7950 89
all 7951
imp 7952 89
imp 7953 5575
imp 7948 7954
+ 0 117
spec 5590 602 5591
spec 7955 7956 7957
= 570 602
= 1589 1
imp 7960 5575
spec 115 570 1030
spec 7961 602 7962
= 1 1341
refl 602
law 7965
subst 7964 602 570 1641 7966
mp 7959 7963 7967
mp 7944 7958 7968
= 133 7912
imp 7970 89
all 7971
imp 7972 89
= 7949 439
imp 7974 89
all 7975
imp 7976 89
imp 5605 7953
imp 7977 7978
+ 734 439
+ 7980 1
= 7981 17
imp 7982 89
all 7983
imp 7984 89
= 7981 5
imp 7986 89
all 7987
imp 7988 89
imp 113 7989
imp 7985 7990
all 7991
spec 130 602 1030
spec 7992 117 7993
spec 7979 7956 7994
mp 7903 7995 1030
= 117 7956
imp 4209 5605
spec 115 117 1030
spec 7998 7956 7999
= 1 7912
spec 3 117 1030
refl 7956
law 8003
subst 8001 7956 117 8002 8004
mp 7997 8000 8005
mp 7973 7996 8006
mp 7940 7969 8007
mp 7916 7936 8008
mp 7910 7911 8009
mp 387 7906 8010
intro 8011
= 4204 132
imp 8013 89
all 8014
imp 8015 89
= 7899 568
imp 8017 89
all 8018
imp 8019 89
= 7949 1566
imp 8021 89
all 8022
imp 8023 89
+ 1566 1
= 8025 5
imp 8026 89
all 8027
imp 8028 89
imp 8029 7953
imp 8024 8030
spec 7992 322 7993
spec 8031 117 8032
= 602 322
= 1341 1
imp 8035 7953
spec 115 602 1030
spec 8036 322 8037
= 1 568
refl 322
law 8040
subst 8039 322 602 1030 8041
mp 8034 8038 8042
mp 8020 8033 8043
= 6160 132
imp 8045 89
all 8046
imp 8047 89
= 4204 2895
imp 8049 89
all 8050
imp 8051 89
= 8025 2714
imp 8053 89
all 8054
imp 8055 89
+ 2714 1
= 8057 5
imp 8058 89
all 8059
imp 8060 89
imp 8061 8029
imp 8056 8062
+ 1819 1
= 8064 17
imp 8065 89
all 8066
imp 8067 89
= 8064 5
imp 8069 89
all 8070
imp 8071 89
imp 113 8072
imp 8068 8073
all 8074
spec 130 322 1030
spec 8075 320 8076
spec 8063 117 8077
= 4964 734
imp 8079 89
all 8080
imp 8081 89
= 8025 735
imp 8083 89
all 8084
imp 8085 89
imp 113 8086
imp 8082 8087
= 5210 1554
imp 8089 89
all 8090
imp 8091 89
+ 2913 1
= 8093 1555
imp 8094 89
all 8095
imp 8096 89
imp 113 8097
imp 8092 8098
all 8099
= 5265 117
imp 8101 89
all 8102
imp 8103 89
+ 4921 1
= 8105 153
imp 8106 89
all 8107
imp 8108 89
imp 113 8109
imp 8104 8110
all 8111
all 8112
spec 162 132 1030
spec 8113 132 8114
spec 8100 1 8115
spec 8088 5 8116
spec 97 132 1030
mp 5615 8117 8118
mp 209 8119 7293
mp 8052 8078 8120
= 320 117
= 2895 1
imp 8123 8061
spec 115 320 1030
spec 8124 117 8125
mp 8122 8126 1030
mp 8048 8121 8127
mp 8016 8044 8128
mp 7903 8012 8129
mp 7898 1030 8130
intro 8131
= 737 132
imp 8133 89
all 8134
imp 8135 89
spec 8134 1 1030
= 5418 1341
= 1639 1611
= 735 132
imp 8139 8140
+ 1 2913
= 8142 13
= 2913 5
imp 8143 8144
all 8145
spec 46 571 1030
spec 8146 117 8147
spec 8141 132 8148
= 736 1
+ 2895 571
+ 2714 735
= 8152 1
* 439 25
* 734 140
= 8155 1
= 8155 737
refl 8154
law 8158
subst 8157 25 5 1030 8159
subst 8156 568 1341 1030 8160
= 1 8155
* 734 118
+ 2714 737
= 8163 8164
* 1554 8
+ 1555 1557
= 8166 8167
all 8168
spec 74 439 1030
spec 8169 17 8170
spec 8165 1 8171
subst 8162 8154 8151 8172 8159
subst 8153 8154 1341 8161 8173
= 736 1639
= 1 2714
refl 2895
law 8177
subst 8176 2895 132 1030 8178
refl 5418
law 8180
subst 8175 132 2895 8179 8181
subst 8150 8151 1341 8174 8182
mp 8138 8149 8183
mp 7895 8137 8184
intro 8185
mp 8136 1030 8186
intro 8187
gen 8188
mp 112 1030 8189
intro 8190
dne 8191
mp 7898 1030 8192
intro 8193
mp 205 8132 8194
intro 8195
dne 8196
mp 7898 1030 8197
intro 8198
gen 8199
mp 7894 1030 8200
intro 8201
dne 8202
mp 7860 1030 8203
intro 8204
gen 8205
mp 284 1030 8206
intro 8207
dne 8208
intro 8209
intro 8210
gen 8211
gen 8212
gen 8213
mp 298 7891 8214
intro 8215
spec 219 1 1030
spec 218 0 8217
mp 278 8218 1030
mp 102 8219 6071
intro 8220
gen 8221
mp 280 8216 8222
intro 8223
spec 1916 1 1030
subst 520 5 260 1030 4779
subst 2440 260 5 8226 2467
mp 265 8225 8227
intro 8228
mp 1918 1030 8229
intro 8230
gen 8231
mp 263 1030 8232
intro 8233
dne 8234
intro 8235
mp 269 1030 8236
spec 943 1 1030
= 1 960
subst 8239 242 5 1030 2465
subst 481 242 260 2467 8240
mp 261 8238 8241
intro 8242
mp 945 1030 8243
intro 8244
gen 8245
mp 267 1030 8246
intro 8247
dne 8248
intro 8249
mp 270 8237 8250
intro 8251
gen 8252
mp 274 8224 8253
intro 8254
spec 218 51 8217
spec 222 1 1030
spec 221 51 8257
mp 251 1030 1030
intro 8259
intro 8260
mp 253 1030 8261
intro 8262
dne 8263
spec 228 51 1030
mp 237 8264 8265
mp 241 1030 1030
intro 8267
intro 8268
mp 249 8266 8269
intro 8270
dne 8271
mp 241 8258 8272
mp 1053 8256 8273
mp 347 8274 6076
intro 8275
intro 8276
gen 8277
gen 8278
mp 259 8255 8279
intro 8280
gen 6317
mp 229 8281 8282
intro 8283
+ 17 51
+ 8285 1
= 8286 1012
imp 8287 89
all 8288
imp 8289 89
= 1622 18
imp 8291 89
all 8292
imp 8293 89
imp 8294 5540
all 8295
spec 171 5 1030
spec 8296 1 8297
spec 169 51 8298
= 174 1012
imp 8300 89
all 8301
imp 8302 89
= 8286 173
imp 8304 89
all 8305
imp 8306 89
+ 117 51
+ 8308 1
= 8309 350
imp 8310 89
all 8311
imp 8312 89
= 8309 5
imp 8314 89
all 8315
imp 8316 89
imp 5385 8317
imp 8313 8318
+ 132 51
+ 8320 1
= 8321 17
imp 8322 89
all 8323
imp 8324 89
= 8321 5
imp 8326 89
all 8327
imp 8328 89
imp 113 8329
imp 8325 8330
all 8331
spec 130 1012 1030
spec 8332 6 8333
spec 8319 1086 8334
= 1012 6
= 8285 1
imp 8337 8317
spec 115 1012 1030
spec 8338 6 8339
spec 5399 51 6467
= 1 8285
s 5818
s 4799
= 8344 198
refl 8343
law 8346
subst 8345 5818 5 5821 8347
addS 5 0
law 8349
subst 8337 8343 6 8348 8350
refl 1012
law 8352
subst 8342 1012 6 8351 8353
subst 7602 1012 1090 8341 8354
subst 7663 6 1090 8355 7665
subst 8337 1090 6 8356 8341
mp 8336 8340 8357
mp 8307 8335 8358
= 7 1012
imp 8360 89
all 8361
imp 8362 89
imp 191 5385
imp 6730 8364
spec 5394 198 5395
spec 8365 1086 8366
mp 178 8367 1030
= 198 1086
= 6 1
imp 8370 191
spec 115 198 1030
spec 8371 1086 8372
= 1 1012
refl 1086
law 8375
subst 8374 1086 224 1146 8376
= 1012 1
s 2309
= 8343 198
add0 1
law 8381
refl 8379
law 8383
subst 8380 2309 1 8382 8384
addS 1 0
law 8386
subst 8378 8379 198 8385 8387
subst 8374 1086 198 8388 8376
subst 8370 1086 224 1146 8389
subst 8370 224 1086 8377 8390
mp 8369 8373 8391
mp 8363 8368 8392
mp 8303 8359 8393
mp 8290 8299 8394
intro 8395
gen 8396
gen 8397
mp 223 8284 8398
intro 8399
spec 5394 1 5395
spec 5449 5 8401
imp 482 5385
imp 126 8403
spec 215 5 1030
spec 8404 1 8405
mp 113 8406 1030
mp 192 8407 1030
mp 191 8402 8408
mp 209 8409 1030
mp 5474 5475 8410
intro 8411
dne 8412
intro 8413
intro 8414
gen 8415
gen 8416
mp 220 8400 8417
intro 8418
mp 197 7718 1030
= 438 117
imp 8421 89
all 8422
imp 8423 89
spec 8422 1 1030
+ 437 5
= 8426 1
= 1 138
refl 140
law 8429
subst 8428 140 17 1030 8430
subst 493 17 140 8431 6328
= 8426 133
+ 51 1671
+ 117 198
+ 132 6
= 1 8436
= 8436 1
+ 117 224
+ 132 1090
= 8440 1
+ 51 118
+ 51 1621
= 8443 224
spec 1612 1 1613
refl 8442
law 8446
subst 8444 118 1671 8445 8447
+ 132 224
+ 51 133
= 8449 8450
+ 439 8
+ 5 1702
= 8452 8453
all 8454
spec 34 117 1030
spec 8455 51 8456
spec 8451 1 8457
subst 8441 8442 8434 8448 8458
= 8436 133
refl 8435
law 8461
subst 8460 198 224 8390 8462
subst 8438 8439 8434 8459 8463
subst 8437 8435 8434 8464 8462
+ 51 117
+ 8466 1
+ 51 132
+ 8468 5
= 8469 1
+ 8468 1
= 8471 8450
+ 1090 1
+ 51 8
= 8473 8474
all 8475
spec 23 51 1030
spec 8476 117 8477
spec 8472 1 8478
subst 8470 8442 8434 8448 8479
= 8426 13
= 437 1
spec 1612 51 1613
= 1 8320
= 8320 1
s 4810
s 5853
= 8487 198
refl 8486
law 8489
subst 8488 4810 117 4812 8490
addS 117 0
law 8492
subst 8485 8486 350 8491 8493
refl 8308
law 8495
subst 8484 8308 350 8494 8496
subst 8482 8308 8466 8483 8497
refl 460
law 8499
subst 8481 350 8466 8498 8500
subst 8427 8467 8434 8480 8501
subst 8427 8434 8435 8465 8502
subst 8433 198 5 7395 8503
subst 8427 140 17 8432 8504
mp 3574 8425 8505
intro 8506
mp 8424 1030 8507
intro 8508
gen 8509
mp 201 8420 8510
intro 8511
dne 8512
mp 3577 1030 8513
intro 8514
= 117 118
subst 8516 0 1 5730 5736
subst 5722 25 5 1030 8517
mp 37 1030 8518
intro 8519
dne 8520
mp 3577 1030 8521
intro 8522
mp 197 8515 8523
intro 8524
dne 8525
mp 3577 1030 8526
intro 8527
gen 8528
mp 112 1030 8529
intro 8530
dne 8531
intro 8532
intro 8533
gen 8534
gen 8535
mp 216 8419 8536
intro 8537
imp 191 89
= 8 173
imp 8540 89
all 8541
imp 8542 89
imp 8539 8543
all 8544
imp 211 8545
all 8546
imp 102 89
imp 8548 278
all 8549
ind 211
mp 102 1030 6071
intro 8552
dne 8553
intro 8554
gen 8555
mp 8550 8551 8556
= 25 350
imp 8558 89
all 8559
imp 8560 89
= 8 437
imp 8562 89
all 8563
imp 8564 89
spec 180 1 1030
spec 179 17 8566
imp 5381 89
imp 8568 6739
spec 8569 1 1030
imp 5381 6698
spec 180 17 1030
spec 8571 1 8572
mp 126 8573 1030
subst 3705 198 5 7395 8574
mp 3577 1030 8575
intro 8576
mp 5510 8570 8577
mp 5350 8567 8578
subst 8565 198 5 7395 8579
mp 8561 1030 8580
intro 8581
gen 8582
mp 201 8420 8583
intro 8584
dne 8585
mp 8543 1030 8586
intro 8587
= 8 350
imp 8589 89
all 8590
imp 8591 89
spec 102 6 1030
subst 8592 0 1 5730 8593
mp 8543 1030 8594
intro 8595
mp 197 8588 8596
intro 8597
dne 8598
intro 8599
gen 8600
intro 8601
gen 8602
mp 8547 8557 8603
mp 212 8538 8604
intro 8605
= 198 0
imp 8607 89
= 6 198
imp 8609 89
all 8610
imp 8611 89
imp 8608 8612
imp 203 8613
all 8614
imp 4092 89
= 0 198
imp 8617 89
all 8618
imp 8619 89
imp 8616 8620
ind 203
mp 4092 1030 4143
intro 8623
dne 8624
intro 8625
mp 8621 8622 8626
= 198 198
spec 8610 1 1030
refl 198
law 8630
mp 8628 8629 8631
intro 8632
intro 8633
intro 8634
gen 8635
mp 8615 8627 8636
mp 204 8606 8637
intro 8638
mp 191 8402 1030
spec 115 1 1030
spec 114 5 8641
mp 232 8642 4780
mp 209 8640 8643
mp 5474 5475 8644
intro 8645
intro 8646
gen 8647
gen 8648
mp 195 8639 8649
intro 8650
nz 1
law 8652
+ 5 198
= 8654 5818
+ 1 6
= 8656 2309
= 6 0
imp 8657 8658
+ 1 173
= 8660 13
= 173 5
imp 8661 8662
all 8663
spec 46 198 1030
spec 8664 0 8665
spec 8659 5 8666
+ 17 6
= 8668 1
+ 173 5
= 8670 1
subst 8671 5 5818 5824 1030
+ 51 13
= 1 8670
+ 51 17
+ 8675 5
= 8676 1
+ 51 18
= 8678 224
refl 8474
law 8680
subst 8679 8 13 7882 8681
+ 8675 1
+ 51 25
= 8683 8684
spec 8476 5 8477
spec 8685 1 8686
subst 8677 8474 8673 8682 8687
= 8670 13
refl 7
law 8690
subst 8689 6 1090 8355 8691
subst 8671 8473 8673 8688 8692
subst 8674 7 8673 8693 8691
+ 5 224
+ 17 1090
= 8696 1
+ 17 224
= 8698 8684
+ 117 8
+ 5 118
= 8700 8701
all 8702
spec 34 5 1030
spec 8703 51 8704
spec 8699 1 8705
subst 8697 8474 8673 8682 8706
= 8668 25
refl 8654
law 8709
subst 8708 198 224 8390 8710
subst 8669 8695 8673 8707 8711
subst 8669 8673 7 8694 8712
subst 8669 7 5818 8672 8713
mp 8655 8667 8714
mp 8607 8653 8715
mp 89 1030 8716
intro 8717
gen 8718
mp 184 1030 8719
intro 8720
dne 8721
intro 8722
gen 8723
mp 187 8651 8724
intro 8725
spec 6728 1 1030
+ 350 5
= 8728 198
subst 520 5 25 5708 4779
= 8728 1
+ 51 42
s 25
s 140
= 1 8734
= 8734 1
+ 42 51
+ 629 51
= 8738 1
+ 1 8675
= 8695 8474
spec 34 1 1030
spec 33 51 8742
spec 8741 17 8743
+ 1 8285
+ 5 8308
= 8746 8
spec 5009 51 5010
refl 8745
law 8749
subst 8747 8285 8675 8748 8750
= 5476 8701
spec 23 1 1030
spec 22 17 8753
spec 8752 51 8754
subst 8739 8745 8740 8751 8755
subst 8739 8740 8732 8744 8756
s 42
= 1 8738
+ 42 0
s 8760
+ 629 0
s 8762
= 8763 198
add0 42
law 8765
refl 8761
law 8767
subst 8764 8760 42 8766 8768
addS 42 0
law 8770
subst 8739 8761 8758 8769 8771
refl 8737
law 8773
subst 8759 8737 8758 8772 8774
= 8734 198
refl 8733
law 8777
subst 8776 25 42 5011 8778
subst 8736 8758 8737 8775 8779
subst 8736 8737 8732 8757 8780
subst 8735 8733 8732 8781 8778
+ 8466 5
= 8783 1
+ 51 140
= 8785 224
refl 8684
law 8787
subst 8786 25 42 5011 8788
= 8467 8442
spec 8476 17 8477
spec 8790 1 8791
subst 8784 8684 8732 8789 8792
= 8728 13
= 350 1
= 1 8308
= 8308 1
= 8486 198
refl 8344
law 8799
subst 8798 4799 17 4801 8800
addS 17 0
law 8802
subst 8797 8344 173 8801 8803
refl 8285
law 8805
subst 8796 8285 173 8804 8806
subst 8795 8285 8675 8748 8807
refl 174
law 8809
subst 8794 173 8675 8808 8810
subst 8731 8683 8732 8793 8811
subst 8731 8732 8733 8782 8812
subst 8729 25 5 8730 8813
mp 175 8727 8814
intro 8815
mp 6730 1030 8816
intro 8817
gen 8818
mp 112 1030 8819
intro 8820
dne 8821
intro 8822
gen 8823
gen 8824
mp 181 8726 8825
intro 8826
spec 135 1 1030
+ 118 5
= 8829 18
= 1622 118
= 1621 117
imp 8831 8832
= 5616 8
= 1300 5
imp 8834 8835
all 8836
spec 40 118 1030
spec 8837 17 8838
spec 8833 5 8839
+ 1621 17
= 8841 1
+ 1 629
+ 138 5
= 1 8844
= 8844 1
+ 567 5
= 8847 1
+ 5 1671
spec 8703 1 8704
spec 32 117 8850
+ 17 1621
= 8852 25
refl 8701
law 8854
subst 8853 118 1671 8445 8855
+ 17 133
= 5485 8857
= 164 8700
all 8859
spec 23 5 1030
spec 8860 117 8861
spec 8858 1 8862
subst 8848 8701 8849 8856 8863
subst 8848 8849 8843 8851 8864
= 8844 13
refl 164
law 8867
subst 8866 140 629 5300 8868
subst 8846 5476 8843 8865 8869
subst 8845 164 8843 8870 8868
+ 1671 5
+ 5355 17
= 8873 1
+ 1 140
+ 5 138
= 8876 8
refl 8875
law 8878
subst 8877 140 629 5300 8879
+ 5355 1
= 8881 1600
spec 22 117 8753
spec 8882 5 8883
subst 8874 8875 8843 8880 8884
= 8841 42
refl 8829
law 8887
subst 8886 118 1671 8445 8888
subst 8842 8872 8843 8885 8889
subst 8842 8843 164 8871 8890
subst 8842 164 18 1030 8891
mp 8830 8840 8892
mp 119 8828 8893
intro 8894
mp 137 1030 8895
intro 8896
gen 8897
mp 167 1030 8898
intro 8899
dne 8900
intro 8901
gen 8902
gen 8903
gen 8904
mp 172 8827 8905
intro 8906
+ 888 1
= 8908 151
imp 8909 89
all 8910
imp 8911 89
+ 2798 1
= 8913 888
imp 8914 89
all 8915
imp 8916 89
+ 2394 322
+ 888 8918
= 8919 151
spec 8915 8918 1030
+ 863 64
+ 2798 8922
= 8923 2416
= 1 5629
refl 5617
law 8926
subst 8925 5617 132 1030 8927
subst 3658 132 5617 8928 6858
* 5629 5
+ 863 8930
+ 2798 8931
* 5629 1
= 8932 8933
= 1 1621
refl 118
law 8936
subst 8935 118 17 1030 8937
subst 493 17 118 8938 6328
= 8932 1
+ 2394 3009
+ 1583 8941
+ 64 8942
* 5617 118
* 5629 1621
= 1 8945
= 8945 1
* 5362 1671
+ 17 734
* 8949 5355
= 8950 1
+ 64 2394
+ 1583 3009
+ 8952 8953
+ 2519 863
+ 1590 3020
+ 8955 8956
= 8957 1
+ 2394 8953
+ 64 8959
+ 863 8956
+ 2519 8961
= 8962 2551
+ 863 1595
+ 863 1
+ 1590 8965
= 8964 8966
+ 3009 8
+ 5 3218
= 8968 8969
all 8970
spec 34 2394 1030
spec 8971 1583 8972
spec 8967 3009 8973
refl 8960
law 8975
subst 8963 8959 8942 8974 8976
+ 8955 1
+ 2519 8965
= 8978 8979
+ 865 5
+ 8981 1
+ 865 8
= 8982 8983
all 8984
spec 23 64 1030
spec 8985 2394 8986
spec 8980 8953 8987
subst 8958 8960 8943 8977 8988
* 5 1671
* 439 1671
+ 8990 8991
* 17 5355
* 734 5355
+ 8993 8994
= 8995 1
+ 8952 8991
+ 8955 8994
= 8998 8978
= 8994 1
+ 571 888
+ 735 2798
= 9002 1
+ 1583 888
+ 1590 2798
= 9005 1595
spec 1633 117 1634
refl 9004
law 9008
subst 9006 888 3009 9007 9009
+ 1 2798
= 9002 9011
refl 9001
law 9013
subst 9012 571 1583 1635 9014
subst 9003 9004 8953 9010 9015
* 734 8
+ 735 737
= 9017 9018
spec 8169 1 8170
spec 9019 117 9020
subst 9000 9001 8953 9016 9021
refl 8997
law 9023
subst 8999 8991 8953 9022 9024
+ 1 8994
= 8995 9026
= 8993 1
+ 59 2394
+ 69 863
+ 1 863
= 9030 9031
= 70 2390
spec 66 5 1030
spec 9033 1 9034
refl 9029
law 9036
subst 9032 59 64 9035 9037
all 2431
spec 74 5 1030
spec 9039 1 9040
spec 72 117 9041
subst 9028 9029 8952 9038 9042
refl 8992
law 9044
subst 9027 8990 8952 9043 9045
subst 8996 8997 8954 9025 9046
* 8949 1
+ 70 737
= 9048 9049
* 140 1
+ 281 59
= 9051 9052
all 9053
spec 80 5 1030
spec 9054 439 9055
spec 9050 1671 9056
subst 8951 8992 8954 9047 9057
subst 8951 8954 8943 8989 9058
* 5362 118
* 8949 1621
= 9061 9048
refl 9060
law 9063
subst 9062 118 1671 8445 9064
* 1 1621
= 8945 9066
spec 5081 5 5082
refl 8944
law 9069
subst 9067 5617 5362 9068 9070
subst 8947 9060 8948 9065 9071
subst 8947 8948 8943 9059 9072
subst 8946 8944 8943 9073 9070
+ 1583 2394
+ 64 9075
+ 3009 9076
+ 1590 863
+ 2519 9078
+ 3020 9079
= 9080 1
+ 3009 9075
+ 64 9082
+ 3020 9078
+ 2519 9084
= 9085 2551
= 9084 1
+ 3009 2394
+ 1583 9088
+ 3020 863
+ 1590 9090
= 9091 1595
+ 3020 1
+ 1 3020
= 9093 9094
spec 15 3009 1030
spec 9095 2394 9096
refl 9089
law 9098
subst 9092 9088 8941 9097 9099
+ 3020 1595
+ 1590 9093
= 9101 9102
* 439 1554
+ 9104 8
+ 9104 1
+ 5 9106
= 9105 9107
all 9108
spec 34 3009 1030
spec 9109 1583 9110
spec 9103 2394 9111
subst 9087 9089 8942 9100 9112
refl 9083
law 9114
subst 9086 9082 8942 9113 9115
+ 3020 2551
+ 2519 9093
= 9117 9118
spec 9109 64 9110
spec 9119 9075 9120
subst 9081 9083 8943 9116 9121
* 5617 1
+ 2394 9123
+ 3009 9124
+ 3020 8931
= 9126 9093
= 8931 1
+ 64 1583
+ 2394 9129
+ 2519 1590
+ 863 9131
= 9132 1
+ 2394 1583
+ 64 9134
+ 863 1590
+ 2519 9136
= 9137 2551
= 8965 9031
spec 15 2394 1030
spec 9139 1583 9140
refl 9135
law 9142
subst 9138 9134 9075 9141 9143
+ 863 2551
= 9145 8979
spec 8971 64 8972
spec 9146 1583 9147
subst 9133 9135 9076 9144 9148
= 8931 8965
= 8930 1
* 5362 1
* 8949 5
= 9153 1
+ 59 571
+ 69 735
= 9156 1
+ 64 571
+ 2519 735
= 9159 2551
refl 9158
law 9161
subst 9160 571 1583 1635 9162
= 9156 1639
refl 9155
law 9165
subst 9164 59 64 9035 9166
subst 9157 9158 9129 9163 9167
spec 9050 1 9056
subst 9154 9155 9129 9168 9169
= 8930 64
refl 9123
law 9172
subst 9171 5617 5362 9068 9173
subst 9151 9152 9129 9170 9174
refl 9124
law 9176
subst 9150 9123 9129 9175 9177
subst 9128 9130 9076 9149 9178
refl 9125
law 9180
subst 9127 9124 9076 9179 9181
+ 1 8931
= 8932 9183
+ 888 9124
refl 9185
law 9186
subst 9184 888 3009 9007 9187
subst 8940 9125 9077 9182 9188
subst 8940 9077 8943 9122 9189
subst 8940 8943 8944 9074 9190
subst 8934 118 17 8939 9191
subst 8924 5617 132 8929 9192
mp 8920 8921 9193
intro 9194
mp 8917 1030 9195
intro 9196
gen 9197
mp 121 1030 9198
intro 9199
dne 9200
mp 8912 1030 9201
intro 9202
gen 9203
mp 136 1030 9204
intro 9205
dne 9206
intro 9207
intro 9208
gen 9209
gen 9210
gen 9211
gen 9212
mp 163 8907 9213
intro 9214
+ 1543 1
= 9216 138
imp 9217 89
all 9218
imp 9219 89
+ 1553 1
= 9221 1543
imp 9222 89
all 9223
imp 9224 89
+ 1543 8
= 9226 138
spec 9223 8 1030
+ 1553 18
= 9229 1671
= 9229 5630
= 9229 1
+ 5 1736
+ 1 9233
+ 5617 118
+ 5629 1621
= 1 9236
= 9236 1
+ 5362 1671
+ 8949 5355
= 9240 1
+ 1 1736
+ 5 9242
spec 32 1736 8850
+ 439 1671
+ 5 9245
+ 734 5355
+ 17 9247
= 9248 25
= 9247 1
+ 1 1543
+ 5 1553
= 9252 8
spec 5081 117 5082
refl 9251
law 9255
subst 9253 1543 1736 9254 9256
+ 1554 8
+ 5 5210
= 9258 9259
all 9260
spec 34 439 1030
spec 9261 1 9262
spec 4966 117 9263
subst 9250 9251 9242 9257 9264
refl 9246
law 9266
subst 9249 9245 9242 9265 9267
+ 8949 1
+ 17 4964
= 9269 9270
spec 8860 439 8861
spec 9271 1671 9272
subst 9241 9246 9243 9268 9273
subst 9241 9243 9234 9244 9274
+ 5362 118
+ 8949 1621
= 9277 9269
refl 9276
law 9279
subst 9278 118 1671 8445 9280
+ 1 1621
= 9236 9282
refl 9235
law 9284
subst 9283 5617 5362 9068 9285
subst 9238 9276 9239 9281 9286
subst 9238 9239 9234 9275 9287
subst 9237 9235 9234 9288 9285
+ 1736 13
+ 5952 5447
= 9291 1
+ 1 5362
+ 117 9293
+ 5 8949
+ 132 9295
= 9296 1
+ 117 5362
+ 1 9298
+ 132 8949
+ 5 9300
= 9301 8
+ 132 25
= 9303 8857
spec 8455 5 8456
spec 9304 439 9305
refl 9299
law 9307
subst 9302 9298 9233 9306 9308
spec 8455 1 8456
spec 1601 5362 9310
subst 9297 9299 9234 9309 9311
+ 439 13
+ 117 9313
+ 734 5447
+ 132 9315
= 9316 133
= 9315 1
+ 1 5617
+ 5 5629
= 9320 8
refl 9319
law 9322
subst 9321 5617 5362 9068 9323
spec 4966 5 9263
subst 9318 9319 9293 9324 9325
refl 9314
law 9327
subst 9317 9313 9293 9326 9328
+ 5952 1
+ 132 4964
= 9330 9331
= 7927 8452
all 9333
spec 23 117 1030
spec 9334 439 9335
spec 9332 13 9336
subst 9292 9314 9294 9329 9337
subst 9292 9294 9234 9312 9338
+ 1736 8
+ 5952 18
= 9341 9330
refl 9340
law 9343
subst 9342 8 13 7882 9344
+ 1 18
= 9229 9346
refl 9226
law 9348
subst 9347 1543 1736 9254 9349
subst 9232 9340 9290 9345 9350
subst 9232 9290 9234 9339 9351
subst 9232 9234 9235 9289 9352
subst 9231 118 17 8939 9353
subst 9230 5617 132 8929 9354
mp 9227 9228 9355
intro 9356
mp 9225 1030 9357
intro 9358
gen 9359
mp 121 1030 9360
intro 9361
dne 9362
mp 9220 1030 9363
intro 9364
gen 9365
mp 136 1030 9366
intro 9367
dne 9368
intro 9369
intro 9370
gen 9371
gen 9372
gen 9373
gen 9374
mp 150 9215 9375
intro 9376
= 1599 17
spec 6157 8 1030
+ 439 18
= 9380 1
= 9380 13
= 1 1300
refl 1621
law 9384
subst 9383 1621 117 1030 9385
refl 117
law 9387
subst 2052 117 1621 9386 9388
+ 1 5355
+ 1300 5
= 1 9391
= 9391 1
+ 5497 5
= 9394 1
+ 5 1611
spec 32 132 8850
+ 17 5617
= 9398 25
spec 1704 1 1705
refl 1600
law 9401
subst 9399 133 1611 9400 9402
+ 17 1702
= 5498 9404
spec 8860 132 8861
spec 9405 1 9406
subst 9395 1600 9396 9403 9407
subst 9395 9396 9390 9397 9408
= 9391 13
spec 1704 5 1705
refl 1622
law 9412
subst 9410 1621 5355 9411 9413
subst 9393 8881 9390 9409 9414
subst 9392 1622 9390 9415 9413
+ 132 13
+ 439 5447
= 9418 1
+ 5 1300
= 9420 8
refl 9282
law 9422
subst 9421 1621 5355 9411 9423
spec 4967 1 4968
spec 8454 5 9425
subst 9419 9282 9390 9424 9426
= 9380 1702
refl 1599
law 9429
subst 9428 8 13 7882 9430
subst 9381 9417 9390 9427 9431
subst 9381 9390 1622 9416 9432
subst 9382 1621 117 9389 9433
subst 9381 118 17 8939 9434
mp 9378 9379 9435
intro 9436
mp 6159 1030 9437
intro 9438
gen 9439
mp 121 1030 9440
intro 9441
dne 9442
mp 5540 1030 9443
intro 9444
gen 9445
mp 121 1030 9446
intro 9447
dne 9448
intro 9449
intro 9450
gen 9451
gen 9452
gen 9453
mp 131 9377 9454
intro 9455
= 5818 1
spec 111 0 1030
= 4799 1
subst 9459 5 1 1030 5821
mp 9457 9458 9460
intro 9461
intro 9462
gen 9463
gen 9464
mp 116 9456 9465
intro 9466
= 1086 198
spec 105 51 1030
= 1 6
subst 9470 198 224 8390 8631
subst 8378 224 198 9471 1146
mp 9468 9469 9472
intro 9473
gen 9474
mp 108 9467 9475
intro 9476
spec 100 1 1030
mp 3 9478 6531
intro 9479
gen 9480
mp 103 9477 9481
intro 9482
= 2309 1
spec 95 0 1030
mp 9484 9485 8382
intro 9486
gen 9487
mp 98 9483 9488
intro 9489
* 1 0
= 9491 0
spec 90 0 1030
mul0 1
law 9494
mp 9492 9493 9495
intro 9496
gen 9497
mp 93 9490 9498
intro 9499
* 69 198
* 5 198
* 17 9502
= 9501 9503
imp 84 9504
all 9505
* 59 0
* 5 9491
= 9507 9508
ind 84
* 69 0
= 9511 1
= 1 1032
refl 9491
law 9514
subst 9513 9491 0 9495 9515
subst 1034 0 9491 9516 1063
subst 1031 1032 9508 9517 1068
mul0 59
law 9519
subst 9512 0 9508 9518 9520
mp 9509 9510 9521
* 398 6
= 9523 1
+ 82 69
* 398 5
+ 9526 398
= 9527 1
+ 83 69
* 117 69
+ 9530 398
= 9531 1
+ 59 5
* 17 9533
+ 69 17
* 117 9535
= 9536 281
* 17 6
= 1 9538
mulS 5 1
law 9540
refl 9502
law 9542
subst 9539 9502 9533 9541 9543
refl 9534
law 9545
subst 9537 9533 9502 9544 9546
= 1 9536
* 117 373
+ 9530 281
= 9549 9550
spec 2435 59 2436
spec 9551 5 9552
subst 9548 9534 9529 9553 9546
subst 9532 9534 9503 9547 9554
+ 1 398
= 9527 9556
refl 9525
law 9558
subst 9557 82 83 1030 9559
subst 9528 9529 9503 9555 9560
mulS 69 1
law 9562
subst 9524 9525 9503 9561 9563
intro 9564
gen 9565
mp 9506 9522 9566
gen 9567
gen 9568
mp 87 9500 9569
intro 9570
* 602 5
= 9572 1
* 1 18
* 5 602
= 9575 1
+ 2390 64
+ 2394 2519
= 9578 1
+ 70 64
+ 153 2519
= 9581 6034
spec 66 1 1030
spec 65 5 9583
refl 9580
law 9585
subst 9582 64 59 9584 9586
+ 1 2519
= 9578 9588
spec 65 17 9583
refl 9577
law 9591
subst 9589 2390 70 9590 9592
subst 9579 9580 77 9587 9593
* 5 118
+ 2394 59
= 9595 9596
spec 73 17 1140
spec 9597 5 9598
subst 9576 9577 77 9594 9599
* 602 1
* 1 602
= 9601 9602
spec 66 18 1030
spec 9603 1 9604
subst 9573 9574 77 9600 9605
gen 9606
gen 9607
gen 9608
mp 81 9571 9609
intro 9610
* 17 8654
* 17 198
+ 69 9613
= 9612 9614
imp 72 9615
all 9616
* 5 2309
+ 59 1032
= 9618 9619
ind 72
* 17 5818
= 9622 1
= 69 1
+ 59 0
+ 69 0
= 9626 373
refl 9625
law 9628
subst 9627 0 1032 1068 9629
= 1 9626
add0 59
law 9632
subst 9631 9625 59 9633 9629
subst 9624 9625 9619 9630 9634
= 9622 70
refl 9618
law 9637
subst 9636 2309 1 8382 9638
subst 9623 59 9619 9635 9639
mp 9620 9621 9640
* 117 8668
= 9642 1
* 17 9
s 18
* 117 9645
= 9646 1
+ 68 17
* 117 18
+ 9649 117
= 9650 1
+ 71 17
+ 398 153
+ 9653 117
= 9654 1
+ 70 17
+ 69 9656
+ 153 117
+ 398 9658
= 9659 399
* 117 6
= 1 9661
mulS 17 1
law 9663
refl 9613
law 9665
subst 9662 9613 9656 9664 9666
refl 9657
law 9668
subst 9660 9656 9613 9667 9669
+ 9653 1
+ 398 6034
= 9671 9672
+ 6576 1
+ 465 8
= 9674 9675
all 9676
spec 23 69 1030
spec 9677 70 9678
spec 9673 17 9679
subst 9655 9657 9614 9670 9680
= 9650 1671
refl 9648
law 9683
subst 9682 68 71 1030 9684
subst 9651 9652 9614 9681 9685
mulS 17 8
law 9687
subst 9647 9648 9614 9686 9688
= 9642 281
addS 5 1
law 9691
refl 9612
law 9693
subst 9690 8654 9 9692 9694
subst 9643 9644 9614 9689 9695
intro 9696
gen 9697
mp 9617 9641 9698
gen 9699
gen 9700
mp 75 9611 9701
intro 9702
* 198 5
= 9502 9704
imp 65 9705
all 9706
= 9491 48
ind 65
= 1032 1
= 1 681
refl 48
law 9712
subst 9711 48 0 4803 9713
subst 9710 0 48 9714 9495
mp 9708 9709 9715
= 9538 1
= 9535 1
+ 64 5
* 6 17
= 1 9720
spec 62 1 1030
spec 61 5 9722
refl 9704
law 9724
subst 9721 9704 9719 9723 9725
= 9535 42
refl 9533
law 9728
subst 9727 59 64 1030 9729
subst 9718 9719 9704 9726 9730
subst 9717 9533 9704 9731 9541
intro 9732
gen 9733
mp 9707 9716 9734
gen 9735
mp 67 9703 9736
intro 9737
* 6 198
+ 9502 198
= 9739 9740
imp 61 9741
all 9742
+ 9491 0
= 7533 9744
ind 61
= 7537 1
= 1 4147
add0 9491
law 9749
refl 9744
law 9751
subst 9748 9744 9491 9750 9752
subst 1031 9491 9744 9753 9516
subst 9747 0 9744 9754 7541
mp 9745 9746 9755
* 173 6
= 9757 1
+ 6747 173
= 9759 1
+ 60 6
+ 69 5
+ 9762 173
= 9763 1
+ 60 5
s 9765
+ 9762 17
s 9767
= 9768 1
+ 9533 1
s 9770
+ 9535 5
s 9772
= 9773 1
+ 9533 198
+ 9535 6
= 9776 8656
refl 9775
law 9778
subst 9777 9533 9502 9544 9779
= 1 9776
addS 9533 1
law 9782
subst 9781 9775 9771 9783 9779
subst 9774 9775 9740 9780 9784
= 9768 198
+ 9762 1
+ 373 5
= 9787 9788
+ 6529 1
+ 399 5
= 9790 9791
all 9792
spec 29 59 1030
spec 9793 1 9794
spec 9789 5 9795
refl 9766
law 9797
subst 9786 9765 9770 9796 9798
subst 9769 9771 9740 9785 9799
addS 60 5
law 9801
subst 9764 9766 9740 9800 9802
= 9759 8660
subst 9804 58 60 1030 7672
subst 9760 9761 9740 9803 9805
mulS 6 1
law 9807
subst 9758 7670 9740 9806 9808
intro 9809
gen 9810
mp 9743 9756 9811
gen 9812
mp 63 9738 9813
intro 9814
* 51 198
= 9816 198
imp 56 9817
all 9818
* 51 0
= 9820 0
ind 56
mul0 51
law 9823
mp 9821 9822 9824
* 51 6
= 9826 1
+ 55 51
+ 1108 51
= 9829 1
+ 55 0
s 9831
+ 1108 0
s 9833
= 9834 1
s 55
s 1108
= 9837 198
refl 9836
law 9839
subst 9838 55 1 1030 9840
= 9834 198
add0 55
law 9843
refl 9832
law 9845
subst 9842 9831 55 9844 9846
subst 9835 9836 198 9841 9847
addS 55 0
law 9849
subst 9830 9832 198 9848 9850
mulS 51 1
law 9852
subst 9827 9828 198 9851 9853
intro 9854
gen 9855
mp 9819 9825 9856
mp 57 9815 9857
intro 9858
= 1130 1
+ 9491 1
+ 1032 5
= 9862 1
= 9862 13
refl 9861
law 9865
subst 9864 9491 0 9495 9866
subst 9863 2 1 6531 9867
mulS 1 0
law 9869
subst 9860 9861 1 9868 9870
gen 9871
mp 54 9859 9872
intro 9873
* 0 198
= 9875 0
imp 49 9876
all 9877
* 0 0
= 9879 0
ind 49
mul0 0
law 9882
mp 9880 9881 9883
* 0 6
= 9885 1
+ 48 0
+ 681 0
= 9888 1
add0 48
law 9890
subst 9889 48 0 1030 9891
mulS 0 1
law 9893
subst 9886 9887 0 9892 9894
intro 9895
gen 9896
mp 9878 9884 9897
mp 50 9874 9898
intro 9899
= 118 25
imp 9901 4180
= 133 8
imp 9903 4257
all 9904
spec 40 17 1030
spec 9905 5 9906
spec 9902 1 9907
= 629 1
spec 14 5 1145
subst 9909 13 8 9910 1030
subst 5715 42 8 9911 5011
mp 36 9908 9912
intro 9913
gen 9914
gen 9915
gen 9916
mp 47 9900 9917
intro 9918
+ 17 198
= 9920 8654
imp 9921 37
imp 38 9922
all 9923
= 5818 2309
imp 9925 109
ind 38
subst 9459 2309 1 8382 1030
subst 481 5818 1 9928 5824
intro 9929
mp 9926 9927 9930
= 8733 9
inj 25 8
law 9933
+ 117 6
= 9935 1
subst 9936 8654 9 9692 1030
= 1 9935
addS 17 1
law 9939
refl 9920
law 9941
subst 9938 9920 8733 9940 9942
subst 8736 9920 9 9937 9943
mp 9932 9934 9944
mp 36 1030 9945
intro 9946
intro 9947
gen 9948
mp 9924 9931 9949
gen 9950
gen 9951
mp 41 9919 9952
intro 9953
+ 117 18
= 9955 1
+ 602 5
= 9957 1
+ 5447 1
+ 17 118
= 619 9960
spec 8860 17 8861
spec 9961 1 9962
= 9957 13
refl 19
law 9965
subst 9964 18 5447 5457 9966
subst 9958 9959 31 9963 9967
= 1 9957
+ 602 1
+ 117 25
= 9970 9971
spec 1624 5 1625
spec 9972 1 9973
subst 9969 19 20 9974 9966
subst 9956 19 31 9968 9975
gen 9976
gen 9977
gen 9978
mp 35 9954 9979
intro 9980
+ 17 13
+ 140 17
= 1 9983
spec 1624 1 1625
spec 8859 5 9985
refl 26
law 9987
subst 9984 26 9982 9986 9988
= 9955 118
refl 20
law 9991
subst 9990 8 13 7882 9992
subst 9956 9982 26 9989 9993
subst 9958 20 26 9994 9974
gen 9995
gen 9996
gen 9997
mp 30 9981 9998
intro 9999
+ 18 198
+ 17 8654
= 10001 10002
imp 21 10003
all 10004
+ 8 0
+ 5 2309
= 10006 10007
ind 21
+ 18 0
= 10010 1
= 18 25
= 1 5818
refl 2309
law 10014
subst 10013 2309 1 8382 10015
subst 10012 1 2309 10016 5826
add0 8
law 10018
subst 10011 8 10007 10017 10019
mp 10008 10009 10020
+ 602 6
= 10022 1
s 19
s 9957
= 10025 1
s 20
s 9955
= 10028 1
+ 17 9
+ 117 9645
= 10031 118
= 1 8668
subst 10033 8654 9 9692 8710
refl 10030
law 10035
subst 10032 9 8654 10034 10036
= 1 10031
addS 17 8
law 10039
subst 10038 10030 10027 10040 10036
subst 10029 10030 10002 10037 10041
= 10025 198
refl 10024
law 10044
subst 10043 19 20 1030 10045
subst 10026 10027 10002 10042 10046
addS 18 1
law 10048
subst 10023 10024 10002 10047 10049
intro 10050
gen 10051
mp 10005 10021 10052
gen 10053
gen 10054
mp 24 10000 10055
intro 10056
+ 198 5
= 8654 10058
imp 14 10059
all 10060
= 2309 2
ind 14
= 1 7917
refl 2
law 10065
subst 10064 2 1 6531 10066
subst 9457 1 2 10067 8382
mp 10062 10063 10068
= 9645 1
s 13
+ 6 17
= 1 10072
spec 11 1 1030
spec 10 5 10074
refl 10058
law 10076
subst 10073 10058 10071 10075 10077
= 9645 198
refl 9
law 10080
subst 10079 8 13 1030 10081
subst 10070 10071 10058 10078 10082
subst 8669 9 10058 10083 9692
intro 10084
gen 10085
mp 10061 10069 10086
gen 10087
mp 16 10057 10088
intro 10089
+ 6 198
s 8654
= 10091 10092
imp 10 10093
all 10094
+ 198 0
= 10096 8379
ind 10
+ 6 0
= 10099 1
subst 8609 1 2309 10016 8631
add0 198
law 10102
subst 10100 198 8379 10101 10103
mp 10097 10098 10104
+ 173 6
= 10106 1
s 7
s 8670
= 10109 1
s 9
s 9645
= 10112 198
refl 10111
law 10114
subst 10113 9 8654 10034 10115
= 10109 198
refl 10108
law 10118
subst 10117 7 9 1030 10119
subst 10110 10111 10092 10116 10120
addS 6 1
law 10122
subst 10107 10108 10092 10121 10123
intro 10124
gen 10125
mp 10095 10105 10126
gen 10127
mp 12 10090 10128
intro 10129
+ 0 198
= 10131 198
imp 3 10132
all 10133
= 1070 0
ind 3
mp 10135 10136 1077
+ 0 6
= 10138 1
s 2
s 7917
= 10141 198
refl 10140
law 10143
subst 10142 2 1 1030 10144
addS 0 1
law 10146
subst 10139 10140 198 10145 10147
intro 10148
gen 10149
mp 10134 10137 10150
mp 4 10130 10151"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n1) = (n2 + n2)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, ((n0 * n1) = (n2 + n2)))))) :=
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
