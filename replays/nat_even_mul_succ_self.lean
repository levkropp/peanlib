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
* 0 3
v n0
+ 5 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
all 11"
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
imp 1027 1018
imp 1018 1027
imp 1029 89
imp 1028 1030
+ 1 51
hyp
spec 953 1 1033
spec 952 1032 1034
mp 1029 1033 1033
intro 1036
intro 1037
mp 1031 1035 1038
intro 1039
dne 1040
spec 1021 1 1033
mp 1018 1033 1033
intro 1043
intro 1044
mp 1020 1042 1045
intro 1046
dne 1047
mp 840 1048 1033
intro 1049
mp 1018 1041 1050
gen 1051
intro 1052
imp 264 958
imp 958 264
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1016 1058
imp 1058 1016
imp 1060 89
imp 1059 1061
spec 1010 1 1033
spec 1009 51 1063
mp 1059 1033 1033
intro 1065
intro 1066
mp 1062 1064 1067
intro 1068
dne 1069
mp 1016 1070 1033
mp 1054 1033 1033
intro 1072
intro 1073
mp 1057 1071 1074
intro 1075
dne 1076
mp 264 1077 1033
mp 958 1033 1078
intro 1079
intro 1080
mp 1017 1033 1081
mp 1060 1033 1033
intro 1083
intro 1084
mp 1062 1064 1085
intro 1086
dne 1087
mp 264 1033 1033
intro 1089
dne 1090
intro 1091
mp 1054 1033 1092
mp 958 1033 1033
intro 1094
dne 1095
intro 1096
mp 1055 1093 1097
intro 1098
mp 1058 1088 1099
intro 1100
mp 1018 1082 1101
intro 1102
gen 1103
mp 1022 1053 1104
intro 1105
+ 132 960
= 1107 962
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
= 117 260
imp 1115 89
all 1116
imp 1117 89
imp 1118 264
imp 264 1118
imp 1120 89
imp 1119 1121
imp 1122 89
imp 1114 1123
imp 1123 1114
imp 1125 89
imp 1124 1126
imp 1127 89
spec 980 5 1033
spec 1128 1 1129
mp 975 1033 1033
intro 1131
intro 1132
mp 978 1130 1133
intro 1134
dne 1135
+ 602 960
+ 17 17
+ 1138 242
= 1137 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
+ 138 960
+ 602 242
= 1147 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 117 242
= 1107 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1155 1163
+ 439 17
+ 1165 960
= 1166 1148
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
+ 439 960
= 1174 1156
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1173 1181
all 1182
all 1164
all 1184
spec 994 230 1033
spec 1185 5 1186
spec 1183 1 1187
spec 1164 1 1188
+ 0 960
= 1190 1139
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
+ 0 242
= 1137 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 132 117
+ 1206 960
= 1207 1198
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 1190 962
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
= 1207 962
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1221 1228
imp 1214 1229
+ 439 132
+ 1231 960
= 1232 1156
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 1232 962
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 969 1246
imp 1239 1247
all 1248
imp 969 1114
imp 1163 1250
all 1251
all 1252
spec 669 230 1033
spec 1253 8 1254
spec 1249 0 1255
spec 1230 260 1256
= 242 18
imp 1258 89
all 1259
imp 1260 89
+ 17 960
= 1262 1198
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 268 1269
spec 600 230 1033
spec 1270 8 1271
imp 1004 1261
imp 1261 1004
imp 1274 89
imp 1273 1275
spec 273 8 1033
mp 1273 1033 1033
intro 1278
intro 1279
mp 1276 1277 1280
intro 1281
dne 1282
mp 1004 1283 1033
mp 1261 1272 1284
mp 1205 1257 1285
+ 1138 960
= 1287 1198
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
+ 117 117
+ 1295 960
= 1296 962
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
+ 1295 242
= 1262 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1303 1311
= 1262 1156
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 969 1319
all 1320
spec 342 230 1033
spec 1321 260 1322
spec 1312 0 1323
+ 5 5
= 242 1325
imp 1326 89
all 1327
imp 1328 89
spec 1270 260 1271
= 1325 260
imp 1331 89
all 1332
imp 1333 89
imp 1334 1329
imp 1329 1334
imp 1336 89
imp 1335 1337
spec 273 260 1033
mp 1335 1033 1033
intro 1340
intro 1341
mp 1338 1339 1342
intro 1343
dne 1344
= 260 260
spec 1332 1 1033
refl 260
law 1348
mp 1346 1347 1349
intro 1350
mp 1334 1345 1351
mp 1329 1330 1352
mp 1294 1324 1353
mp 1197 1286 1354
mp 1146 1189 1355
mp 969 1136 1356
intro 1357
mp 1005 1033 1358
mp 1274 1033 1033
intro 1360
intro 1361
mp 1276 1277 1362
intro 1363
dne 1364
imp 1269 268
spec 318 230 1033
spec 1366 8 1367
= 1207 1304
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1303 1228
imp 1375 1376
spec 1249 260 1255
spec 1377 0 1378
imp 1163 1155
imp 1181 1173
all 1381
all 1380
all 1383
spec 999 230 1033
spec 1384 5 1385
spec 1382 1 1386
spec 1380 1 1387
mp 976 1033 1033
intro 1389
intro 1390
mp 978 1130 1391
intro 1392
dne 1393
mp 974 1394 1033
mp 969 1388 1395
mp 1146 1379 1396
mp 1294 1397 1353
mp 1205 1368 1398
mp 1261 1365 1399
intro 1400
mp 1006 1359 1401
intro 1402
gen 1403
gen 1404
mp 1011 1106 1405
intro 1406
+ 439 117
+ 1408 735
+ 1206 737
= 1409 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
+ 734 132
v n7
* 1419 5
+ 1418 1420
* 1419 1
+ 1231 1422
= 1421 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
* 734 17
+ 1408 1431
= 1432 1410
imp 1433 89
all 1434
imp 1435 89
spec 1428 5 1033
spec 1434 1 1033
= 1432 1
+ 580 17
+ 439 1431
+ 1441 117
= 1442 1
+ 581 17
+ 132 735
+ 1445 117
= 1446 1
* 1 439
+ 1448 570
+ 1206 735
= 1 1450
= 1450 1
+ 570 1448
+ 117 132
* 5 734
+ 1454 1455
= 1456 1
+ 1448 117
+ 17 1458
+ 1455 1
+ 117 1460
+ 1455 118
= 1461 1462
+ 132 8
+ 5 133
= 1464 1465
all 1466
spec 34 17 1033
spec 1467 1448 1468
spec 1463 117 1469
+ 117 1448
+ 17 1471
+ 132 1455
+ 117 1473
= 1474 118
+ 1 132
= 133 1476
spec 15 117 1033
spec 1477 1448 1478
refl 1472
law 1480
subst 1475 1471 1458 1479 1481
+ 1454 1
+ 117 133
= 1483 1484
+ 132 5
+ 1486 1
= 1487 1464
all 1488
spec 23 17 1033
spec 1489 117 1490
spec 1485 1448 1491
subst 1457 1472 1459 1482 1492
subst 1457 1459 1449 1470 1493
+ 1454 735
= 1495 1483
* 1 734
= 737 1497
spec 66 439 1033
spec 1498 1 1499
refl 572
law 1501
subst 1496 571 1448 1500 1502
+ 1 735
= 1450 1504
spec 1477 17 1478
refl 983
law 1507
subst 1505 602 570 1506 1508
subst 1452 572 1453 1503 1509
subst 1452 1453 1449 1494 1510
subst 1451 983 1449 1511 1508
+ 1458 17
+ 1455 132
+ 1514 117
= 1515 1
+ 1448 602
+ 1455 1206
= 1518 1460
refl 1517
law 1520
subst 1519 602 570 1506 1521
+ 1514 1
+ 1455 133
= 1523 1524
* 17 1419
+ 1526 5
+ 1527 1
+ 1526 8
= 1528 1529
all 1530
spec 23 1448 1033
spec 1531 117 1532
spec 1525 17 1533
subst 1516 1517 1449 1522 1534
+ 1 117
= 1446 1536
= 1445 1
= 1445 133
refl 581
law 1540
subst 1539 571 1448 1500 1541
subst 1538 1471 1458 1479 1542
refl 1444
law 1544
subst 1537 581 1458 1543 1545
subst 1447 1513 1449 1535 1546
subst 1447 1449 983 1512 1547
= 1442 1536
refl 1440
law 1550
subst 1549 580 581 1033 1551
subst 1443 1444 983 1548 1552
* 5 439
+ 1554 567
= 1 1442
+ 1554 132
+ 1557 17
* 17 734
+ 1559 439
+ 1560 117
= 1561 1
+ 1554 138
+ 1559 1408
+ 1559 1
= 1564 1565
+ 439 1
+ 1 439
= 1567 1568
spec 15 132 1033
spec 1569 17 1570
refl 1563
law 1572
subst 1566 138 567 1571 1573
+ 1560 1
+ 1559 1567
= 1575 1576
* 117 1419
+ 1578 5
+ 1579 1
+ 1578 8
= 1580 1581
all 1582
spec 23 1554 1033
spec 1583 132 1584
spec 1577 17 1585
subst 1562 1563 1555 1574 1586
= 1441 1
+ 132 1554
spec 1569 1554 1570
= 1441 1567
spec 1498 5 1499
refl 580
law 1593
subst 1591 568 1554 1592 1594
subst 1588 1589 1557 1590 1595
subst 1549 580 1557 1596 1551
subst 1443 1558 1555 1587 1597
subst 1556 1440 1555 1598 1551
+ 567 1554
+ 117 439
+ 1601 1559
= 1602 1
+ 17 1557
+ 117 1565
+ 1559 118
= 1605 1606
spec 1467 1554 1468
spec 1607 132 1608
+ 17 1589
+ 439 1559
+ 117 1611
= 1612 118
refl 1610
law 1614
subst 1613 1589 1557 1590 1615
+ 1601 1
+ 117 1567
= 1617 1618
spec 1489 132 1490
spec 1619 1554 1620
subst 1603 1610 1604 1616 1621
subst 1603 1604 1555 1609 1622
+ 1601 1431
= 1624 1617
refl 569
law 1626
subst 1625 568 1554 1592 1627
+ 1 1431
= 1432 1629
refl 982
law 1631
subst 1630 138 567 1571 1632
subst 1439 569 1600 1628 1633
subst 1439 1600 1555 1623 1634
subst 1439 1555 1440 1599 1635
subst 1439 1440 983 1553 1636
mp 984 1438 1637
intro 1638
mp 1436 1437 1639
intro 1640
mp 1430 1033 1641
intro 1642
gen 1643
mp 584 1033 1644
intro 1645
dne 1646
mp 1417 1033 1647
intro 1648
gen 1649
mp 587 1033 1650
intro 1651
dne 1652
intro 1653
gen 1654
gen 1655
gen 1656
gen 1657
mp 1000 1407 1658
intro 1659
+ 734 1420
+ 439 1422
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
= 1441 738
imp 1670 89
all 1671
imp 1672 89
spec 1667 5 1033
spec 1671 1 1033
+ 17 580
+ 17 581
= 1676 1677
+ 1 1441
+ 1 1445
= 1679 1680
= 1441 1445
imp 1681 1682
* 1419 117
+ 734 1684
+ 1 1685
= 1686 13
= 1685 5
imp 1687 1688
all 1689
spec 46 580 1033
spec 1690 581 1691
spec 1683 17 1692
+ 117 1441
= 1694 1
+ 117 1445
= 1 1696
= 1696 1
= 1696 118
refl 1677
law 1700
subst 1699 581 1458 1543 1701
subst 1698 1459 1449 1470 1702
subst 1697 1677 1449 1703 1701
subst 1452 1449 1677 1704 1511
subst 1439 983 1677 1705 1033
= 1 1432
subst 1707 982 1555 1635 1632
= 1694 118
refl 1676
law 1710
subst 1709 580 1557 1596 1711
subst 1695 1604 1555 1609 1712
subst 1695 1555 982 1708 1713
subst 1695 982 1677 1706 1714
mp 1678 1693 1715
mp 582 1675 1716
intro 1717
mp 1673 1674 1718
intro 1719
mp 1669 1033 1720
intro 1721
gen 1722
mp 986 1033 1723
intro 1724
dne 1725
mp 745 1033 1726
intro 1727
gen 1728
mp 989 1033 1729
intro 1730
dne 1731
intro 1732
gen 1733
gen 1734
gen 1735
gen 1736
mp 995 1660 1737
intro 1738
spec 273 1 1033
mp 270 1033 1033
intro 1741
intro 1742
mp 272 1740 1743
intro 1744
dne 1745
spec 1366 1 1367
= 961 1198
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
+ 132 242
= 961 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1114 969
imp 1762 1763
spec 1253 1 1254
spec 1252 5 1765
spec 1764 0 1766
= 1262 1755
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1114 1774
spec 1321 5 1322
spec 1775 1 1776
mp 969 1777 1033
mp 1319 1767 1778
= 242 17
imp 1780 89
all 1781
imp 1782 89
spec 1270 5 1271
imp 945 1783
imp 1783 945
imp 1786 89
imp 1785 1787
spec 273 5 1033
mp 1785 1033 1033
intro 1790
intro 1791
mp 1788 1789 1792
intro 1793
dne 1794
mp 945 1795 1033
mp 1783 1784 1796
mp 1754 1779 1797
mp 1269 1747 1798
mp 268 1746 1799
intro 1800
mp 970 1033 1801
mp 1786 1033 1033
intro 1803
intro 1804
mp 1788 1789 1805
intro 1806
dne 1807
spec 1366 5 1367
= 1174 962
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 969 1816
imp 1181 1817
all 1818
spec 1253 5 1254
spec 1819 1 1820
spec 1251 0 1821
spec 1321 1 1322
spec 1320 5 1823
mp 1319 1824 1778
mp 969 1822 1825
spec 1270 1 1271
mp 269 1033 1033
intro 1828
intro 1829
mp 272 1740 1830
intro 1831
dne 1832
mp 264 1833 1033
mp 268 1827 1834
mp 1269 1826 1835
mp 1754 1809 1836
mp 1783 1808 1837
intro 1838
mp 971 1802 1839
intro 1840
intro 1841
mp 975 1033 1842
+ 51 960
= 1844 962
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
+ 51 242
= 961 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 1107 1852
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1851 1114
imp 1866 1867
spec 1819 51 1820
spec 1868 1 1869
imp 916 89
all 1871
imp 824 89
all 1873
imp 1874 89
spec 554 5 1033
spec 1875 230 1876
imp 231 493
= 243 132
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 241 1883
imp 1884 89
imp 237 1885
imp 1886 89
imp 1878 1887
imp 1888 89
imp 1889 255
imp 1118 89
all 1890
imp 1891 1892
imp 1892 1891
imp 1894 89
imp 1893 1895
spec 847 17 1033
mp 1893 1033 1033
intro 1898
intro 1899
mp 1896 1897 1900
intro 1901
dne 1902
mp 1891 1903 1033
spec 1890 1 1904
mp 916 1905 1033
spec 1320 17 1823
+ 439 242
= 1262 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1889 1915
= 1 132
imp 388 1917
= 522 439
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 433 1923
imp 1924 89
imp 420 1925
imp 1926 89
imp 1918 1927
imp 1928 89
+ 734 281
= 304 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1929 1937
all 1938
spec 544 17 1033
spec 1939 230 1940
spec 1916 1 1941
mp 916 1942 1033
mp 1774 1907 1943
subst 1816 1 51 1906 1944
mp 1866 1033 1945
intro 1946
gen 1947
mp 1872 1877 1948
intro 1949
dne 1950
mp 1859 1870 1951
= 1262 1852
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
spec 1320 51 1823
imp 254 89
all 1961
spec 554 1 1033
spec 553 230 1963
imp 946 918
imp 918 946
imp 1966 89
imp 1965 1967
spec 847 5 1033
mp 1965 1033 1033
intro 1970
intro 1971
mp 1968 1969 1972
intro 1973
dne 1974
imp 1118 945
imp 945 1118
imp 1977 89
imp 1976 1978
mp 1977 1033 1033
intro 1980
intro 1981
mp 1979 1033 1982
intro 1983
dne 1984
mp 945 1985 1033
mp 1118 1033 1986
intro 1987
mp 946 1975 1988
spec 917 1 1989
mp 254 1990 1033
imp 916 1774
+ 439 281
= 304 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 824 2000
all 2001
spec 544 5 1033
spec 2002 230 2003
spec 1992 1 2004
mp 254 2005 1033
mp 1319 1824 2006
subst 1114 1 51 1991 2007
mp 1859 1033 2008
intro 2009
gen 2010
mp 1962 1964 2011
intro 2012
dne 2013
mp 1959 1960 2014
mp 1851 1952 2015
mp 969 1033 2016
intro 2017
= 1107 1198
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1221 1114
imp 2025 2026
spec 1819 0 1820
spec 2027 1 2028
mp 1754 2029 1797
spec 1320 0 1823
mp 970 1033 1033
intro 2032
intro 2033
mp 973 1033 2034
intro 2035
dne 2036
mp 945 2037 1033
mp 264 1833 2038
mp 268 1827 2039
mp 1269 2031 2040
mp 1221 2030 2041
mp 969 1033 2042
intro 2043
mp 946 2018 2044
intro 2045
dne 2046
intro 2047
mp 976 1843 2048
intro 2049
gen 2050
gen 2051
mp 981 1739 2052
intro 2053
imp 231 255
= 243 51
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 241 2060
imp 2061 89
imp 237 2062
imp 2063 89
imp 2055 2064
imp 2065 89
imp 2066 255
all 2067
imp 959 2068
imp 2068 959
imp 2070 89
imp 2069 2071
spec 847 51 1033
mp 2070 1033 1033
intro 2074
intro 2075
mp 2072 2073 2076
intro 2077
dne 2078
+ 230 1
= 2080 230
imp 2081 89
all 2082
imp 2083 89
= 1844 1852
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
+ 51 69
+ 51 70
= 2092 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 2080 5
imp 2101 89
all 2102
imp 2103 89
imp 388 255
= 522 51
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 433 2110
imp 2111 89
imp 420 2112
imp 2113 89
imp 2105 2114
imp 2115 89
imp 2116 255
all 2117
imp 2104 2118
imp 2100 2119
= 2092 805
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2116 520
all 2128
imp 191 2129
imp 2127 2130
all 2131
spec 830 51 1033
spec 2132 51 2133
spec 2120 230 2134
= 1262 962
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
spec 679 230 1033
spec 2142 51 2143
mp 2091 2135 2144
+ 230 0
= 2146 230
spec 2082 0 1033
= 2146 1
+ 51 51
= 1 230
= 1 2150
= 2150 1
+ 51 0
s 2154
= 2155 198
add0 51
law 2157
refl 2155
law 2159
subst 2156 2154 51 2158 2160
addS 51 0
law 2162
subst 2153 2155 230 2161 2163
refl 2150
law 2165
subst 2152 2150 230 2164 2166
refl 230
law 2168
subst 2151 230 2150 2167 2169
+ 2150 0
add0 2150
law 2172
+ 1 0
= 2146 2174
refl 2146
law 2176
subst 2175 230 2150 2167 2177
subst 2149 2171 2150 2173 2178
subst 2149 2150 230 2170 2179
mp 2147 2148 2180
intro 2181
mp 2084 2145 2182
mp 2068 2079 2183
mp 959 2054 2184
intro 2185
imp 941 89
imp 2187 933
imp 933 2187
imp 2189 89
imp 2188 2190
spec 847 59 1033
mp 2189 1033 1033
intro 2193
intro 2194
mp 2191 2192 2195
intro 2196
dne 2197
= 1 153
imp 231 2199
= 243 151
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 241 2205
imp 2206 89
imp 237 2207
imp 2208 89
imp 2200 2209
imp 2210 89
imp 2211 255
all 2212
imp 842 2213
imp 1892 2214
spec 936 5 1033
spec 2215 1 2216
mp 946 1975 1033
mp 918 2217 2218
spec 847 1 1033
mp 843 1033 1033
intro 2221
intro 2222
mp 846 2220 2223
intro 2224
dne 2225
mp 840 2226 1033
mp 842 2219 2227
mp 933 2198 2228
mp 941 2229 1033
intro 2230
dne 2231
intro 2232
intro 2233
mp 948 1033 2234
= 398 260
imp 2236 89
all 2237
imp 2238 89
= 242 398
imp 2240 89
all 2241
imp 2242 89
imp 2239 2243
imp 2243 2239
imp 2245 89
imp 2244 2246
spec 273 69 1033
mp 2245 1033 1033
intro 2249
intro 2250
mp 2247 2248 2251
intro 2252
dne 2253
* 1 17
* 230 2255
= 2256 69
spec 2241 2255 1033
* 5 117
* 230 2259
= 2260 1
* 17 242
* 117 960
= 2263 281
refl 2262
law 2265
subst 2264 242 5 1033 2266
+ 2255 2255
= 1 2263
= 2263 1
* 17 260
* 117 1325
= 2272 1
+ 70 70
+ 153 153
= 2275 1
+ 2255 70
+ 2259 153
+ 2259 1
= 2278 2279
* 1 117
= 281 2281
spec 66 17 1033
spec 2282 1 2283
refl 2277
law 2285
subst 2280 70 2255 2284 2286
+ 1 153
= 2275 2288
refl 2274
law 2290
subst 2289 70 2255 2284 2291
subst 2276 2277 2268 2287 2292
* 117 8
+ 153 281
= 2294 2295
* 132 8
+ 320 322
= 2297 2298
all 2299
spec 74 17 1033
spec 2300 1 2301
spec 2296 1 2302
subst 2273 2274 2268 2293 2303
= 960 1
* 2150 1
* 2150 5
= 2307 1
+ 55 55
* 51 5
+ 2310 2310
= 2311 1
+ 1 55
+ 5 2310
= 2314 8
spec 56 1 1033
refl 2313
law 2317
subst 2315 55 1 2316 2318
+ 1 2310
= 2311 2320
refl 2309
law 2322
subst 2321 55 1 2316 2323
subst 2312 2313 260 2319 2324
= 2306 2309
+ 51 5
* 2327 1
+ 55 59
= 2328 2329
all 2330
spec 80 51 1033
spec 2331 51 2332
spec 2326 1 2333
subst 2308 2309 260 2325 2334
= 960 64
refl 242
law 2337
subst 2336 230 2150 2167 2338
subst 2305 2306 260 2335 2339
subst 2264 242 260 2340 2266
subst 2270 2271 2268 2304 2341
subst 2269 2262 2268 2342 2266
* 2150 2255
* 2150 2259
= 2345 1
* 51 2255
+ 2347 2347
* 51 2259
+ 2349 2349
= 2350 1
+ 2255 2347
+ 2259 2349
= 2353 2279
spec 56 2255 1033
refl 2352
law 2356
subst 2354 2347 2255 2355 2357
+ 1 2349
= 2350 2359
refl 2348
law 2361
subst 2360 2347 2255 2355 2362
subst 2351 2352 2268 2358 2363
spec 2326 2255 2333
subst 2346 2348 2268 2364 2365
* 1 2259
= 2260 2367
refl 2256
law 2369
subst 2368 230 2150 2167 2370
subst 2261 2344 2268 2366 2371
subst 2261 2268 2262 2343 2372
subst 2261 2262 69 2267 2373
mp 2257 2258 2374
intro 2375
mp 2243 2254 2376
mp 2239 1033 2377
intro 2378
gen 2379
mp 267 1834 2380
intro 2381
dne 2382
intro 2383
mp 946 1033 1033
mp 264 2384 2385
mp 941 1033 2386
intro 2387
* 230 64
= 2389 69
spec 2241 64 1033
* 5 17
* 230 2392
= 2393 1
* 242 5
* 960 17
= 2396 2255
refl 2395
law 2398
subst 2397 242 17 1033 2399
+ 64 64
= 1 2396
= 2396 1
* 260 5
* 1325 1
+ 59 59
= 2405 2406
spec 80 1 1033
spec 79 1 2408
spec 2407 5 2409
subst 2397 242 260 2340 2399
subst 2403 2404 2401 2410 2411
subst 2402 2395 2401 2412 2399
* 2150 64
* 2150 2392
= 2415 1
* 51 64
+ 2417 2417
* 51 2392
+ 2419 2419
= 2420 1
+ 64 2417
+ 2392 2419
+ 2392 1
= 2423 2424
spec 56 64 1033
refl 2422
law 2427
subst 2425 2417 64 2426 2428
+ 1 2419
= 2420 2430
refl 2418
law 2432
subst 2431 2417 64 2426 2433
subst 2421 2422 2401 2429 2434
spec 2326 64 2333
subst 2416 2418 2401 2435 2436
* 1 2392
= 2393 2438
refl 2389
law 2440
subst 2439 230 2150 2167 2441
subst 2394 2414 2401 2437 2442
subst 2394 2401 2395 2413 2443
subst 2394 2395 69 2400 2444
mp 2390 2391 2445
intro 2446
mp 2243 2254 2447
mp 2239 1033 2448
intro 2449
gen 2450
mp 1782 1796 2451
intro 2452
dne 2453
mp 941 1033 2454
intro 2455
mp 946 2388 2456
intro 2457
dne 2458
intro 2459
mp 949 2235 2460
intro 2461
gen 2462
gen 2463
mp 954 2186 2464
intro 2465
+ 398 960
= 2467 1852
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
+ 465 69
= 2475 2093
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 1 398
imp 388 2483
= 522 465
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 433 2489
imp 2490 89
imp 420 2491
imp 2492 89
imp 2484 2493
imp 2494 89
imp 2495 255
all 2496
imp 2104 2497
imp 2482 2498
* 439 132
+ 2500 69
= 2501 805
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
= 1 465
imp 388 2509
= 522 2500
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 433 2515
imp 2516 89
imp 420 2517
imp 2518 89
imp 2510 2519
imp 2520 89
imp 2521 520
all 2522
imp 191 2523
imp 2508 2524
all 2525
spec 830 59 1033
spec 2526 51 2527
spec 2499 230 2528
+ 465 960
= 2530 962
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
* 51 51
spec 56 51 1033
+ 2538 242
= 1262 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
refl 59
law 2548
* 51 17
+ 2550 242
= 2530 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 969 2558
imp 1866 2559
= 1174 1852
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
+ 888 960
= 2568 2551
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 969 2575
imp 2567 2576
all 2577
+ 734 960
= 2579 1755
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
* 734 117
+ 2587 960
+ 151 242
= 2588 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 969 2596
imp 2586 2597
all 2598
all 2599
= 1174 1755
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
= 2568 2589
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 969 2614
imp 2607 2615
all 2616
all 2617
all 2618
spec 903 230 1033
spec 2619 5 2620
spec 2600 51 2621
spec 2578 1 2622
spec 2560 51 2623
spec 1890 1 1033
mp 916 2625 1033
subst 1816 1 51 2626 1944
mp 1866 1033 2627
intro 2628
gen 2629
mp 1872 1877 2630
intro 2631
dne 2632
mp 1859 2624 2633
spec 917 1 1033
mp 254 2635 1033
subst 1114 1 51 2636 2007
mp 1859 1033 2637
intro 2638
gen 2639
mp 1962 1964 2640
intro 2641
dne 2642
mp 1959 2634 2643
subst 2547 59 59 2549 2644
subst 2537 2538 51 2539 2645
mp 2474 2529 2646
mp 2084 2647 2182
intro 2648
intro 2649
gen 2650
gen 2651
mp 937 2466 2652
intro 2653
+ 465 735
= 2655 890
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
+ 465 737
= 889 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
* 734 132
+ 2671 1420
+ 2500 1422
= 2672 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
+ 2500 1420
+ 17 1422
= 2681 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 2672 2682
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2689 2696
imp 2680 2697
* 1419 439
v n8
* 2700 5
+ 2699 2701
* 2700 1
+ 117 2703
= 2702 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
+ 117 2701
+ 17 2703
= 2712 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 2702 2713
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2720 2727
imp 2711 2728
all 2729
v n9
* 2731 5
+ 132 2732
* 2731 1
+ 117 2734
= 2733 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
+ 117 2732
+ 17 2734
= 2743 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 2733 2744
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2751 2758
imp 2742 2759
all 2760
all 2761
spec 669 132 1033
spec 2762 153 2763
spec 2730 69 2764
spec 2698 70 2765
+ 1431 1420
* 439 17
+ 2768 1422
= 2767 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 1669 2776
+ 1419 2701
= 2778 2704
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
* 1419 17
+ 2786 2701
+ 398 2703
= 2787 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2785 2795
all 2796
+ 151 2732
+ 398 2734
= 2798 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2742 2806
all 2807
all 2808
spec 861 132 1033
spec 2809 117 2810
spec 2797 17 2811
spec 2777 5 2812
mp 745 2813 1033
mp 2670 2766 2814
+ 132 1420
+ 117 1422
= 2816 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
+ 863 1420
+ 865 1422
= 2825 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2824 2833
+ 439 2701
= 2835 2704
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
* 17 439
+ 2843 2701
+ 865 2703
= 2844 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2842 2852
all 2853
+ 863 2732
+ 865 2734
= 2855 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2742 2863
all 2864
all 2865
spec 877 132 1033
spec 2866 5 2867
spec 2854 1 2868
spec 2834 17 2869
mp 887 2870 1033
mp 2662 2815 2871
intro 2872
intro 2873
gen 2874
gen 2875
gen 2876
gen 2877
gen 2878
mp 904 2654 2879
intro 2880
* 117 439
+ 2882 735
* 117 132
+ 2884 737
= 2883 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
* 132 734
+ 2893 1420
* 132 439
+ 2895 1422
= 2894 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
* 734 398
+ 2882 2904
= 2905 2885
imp 2906 89
all 2907
imp 2908 89
spec 2901 69 1033
* 439 69
+ 863 2911
* 439 70
+ 865 2913
= 2912 2914
spec 2907 70 1033
= 2905 1
* 17 580
* 117 1441
= 2919 1
* 17 581
* 117 1445
= 2922 1
* 1 2843
+ 2924 865
* 734 153
+ 2884 2926
= 1 2927
= 2927 1
+ 865 2924
+ 2884 1
+ 1 2884
= 2931 2932
spec 15 865 1033
spec 2933 2924 2934
= 2927 2931
= 2926 1
* 439 2255
* 734 2259
= 2939 1
* 1 2768
* 5 2587
= 2942 59
spec 1498 17 1499
refl 2941
law 2945
subst 2943 2768 2843 2944 2946
* 1448 17
* 1455 1
* 5 737
= 2949 2950
spec 86 1 1033
spec 85 439 2952
spec 2951 17 2953
* 571 17
* 735 117
= 2956 2281
refl 2955
law 2958
subst 2957 571 1448 1500 2959
= 1 2956
* 735 1
* 734 59
= 2962 2963
* 1420 1
* 1419 59
= 2965 2966
all 2967
spec 86 439 1033
spec 2968 1 2969
spec 2964 17 2970
subst 2961 2955 2938 2971 2959
subst 2940 2955 2948 2960 2972
subst 2940 2948 2941 2954 2973
subst 2940 2941 2924 2947 2974
= 2926 737
refl 2913
law 2977
subst 2976 70 2255 2284 2978
subst 2937 2938 2924 2975 2979
refl 2914
law 2981
subst 2936 2913 2924 2980 2982
subst 2929 2930 2925 2935 2983
subst 2928 2914 2925 2984 2982
* 17 1458
* 117 1514
= 2987 1
* 17 1448
+ 2989 865
* 117 1455
+ 2991 2884
= 2992 2932
= 2991 1
* 2255 439
* 2259 1
* 5 281
= 2996 2997
spec 85 17 2952
spec 2998 439 2999
* 70 439
* 153 734
= 3002 1497
refl 3001
law 3004
subst 3003 70 2255 2284 3005
= 1 3002
* 153 1
* 117 59
= 3008 3009
* 320 1
* 132 59
= 3011 3012
all 3013
spec 86 17 1033
spec 3014 1 3015
spec 3010 439 3016
subst 3007 3001 2989 3017 3005
subst 2994 3001 2995 3006 3018
subst 2994 2995 2924 3000 3019
refl 2990
law 3021
subst 2993 2989 2924 3020 3022
* 117 1460
+ 2991 281
= 3024 3025
spec 2300 1448 2301
spec 3026 117 3027
subst 2988 2990 2925 3023 3028
= 2922 281
refl 2921
law 3031
subst 3030 581 1458 1543 3032
subst 2923 2986 2925 3029 3033
subst 2923 2925 2914 2985 3034
= 2919 281
refl 2918
law 3037
subst 3036 580 581 1033 3038
subst 2920 2921 2914 3035 3039
* 5 2843
+ 3041 863
= 1 2919
* 17 1557
* 117 1560
= 3045 1
* 17 1554
+ 3047 863
* 117 1559
+ 3049 2882
+ 1 2882
= 3050 3051
= 3049 1
* 2392 439
* 865 1
* 17 281
= 3055 3056
all 3010
spec 86 5 1033
spec 3058 17 3059
spec 3057 439 3060
* 69 439
* 398 734
= 3063 1497
spec 2282 5 2283
refl 3062
law 3066
subst 3064 69 2392 3065 3067
= 1 3063
* 398 1
* 117 70
= 3070 3071
spec 3014 5 3015
spec 3072 439 3073
subst 3069 3062 3047 3074 3067
subst 3053 3062 3054 3068 3075
subst 3053 3054 3041 3061 3076
refl 3048
law 3078
subst 3052 3047 3041 3077 3079
* 117 1565
+ 3049 281
= 3081 3082
spec 2300 1554 2301
spec 3083 132 3084
subst 3046 3048 3042 3080 3085
subst 3036 580 1557 1596 3038
subst 2920 3044 3042 3086 3087
subst 3043 2918 3042 3088 3038
+ 863 3041
+ 2882 1
= 3091 3051
spec 15 863 1033
spec 3092 3041 3093
= 2905 3091
= 2904 1
* 439 2392
* 734 865
= 3098 1
* 5 2768
* 17 2587
= 3101 70
refl 3100
law 3103
subst 3102 2768 2843 2944 3104
* 1554 17
* 1559 1
* 17 737
= 3107 3108
spec 3058 439 3059
spec 3109 17 3110
* 568 17
* 1431 117
= 3113 2281
refl 3112
law 3115
subst 3114 568 1554 1592 3116
= 1 3113
* 1431 1
* 734 70
= 3119 3120
spec 2968 5 2969
spec 3121 17 3122
subst 3118 3112 3097 3123 3116
subst 3099 3112 3106 3117 3124
subst 3099 3106 3100 3111 3125
subst 3099 3100 3041 3105 3126
= 2904 737
refl 2911
law 3129
subst 3128 69 2392 3065 3130
subst 3096 3097 3041 3127 3131
refl 2912
law 3133
subst 3095 2911 3041 3132 3134
subst 2917 3090 3042 3094 3135
subst 2917 3042 2918 3089 3136
subst 2917 2918 2914 3040 3137
mp 2915 2916 3138
intro 3139
mp 2909 2910 3140
intro 3141
mp 2903 1033 3142
intro 3143
gen 3144
mp 584 1033 3145
intro 3146
dne 3147
mp 2892 1033 3148
intro 3149
gen 3150
mp 587 1033 3151
intro 3152
dne 3153
intro 3154
gen 3155
gen 3156
gen 3157
gen 3158
mp 878 2881 3159
intro 3160
+ 888 2904
= 3162 2663
imp 3163 89
all 3164
imp 3165 89
spec 2678 69 1033
+ 151 2911
+ 398 2913
= 3168 3169
spec 3164 70 1033
= 3162 1
* 580 17
* 1441 117
= 3174 1
* 581 17
* 1445 117
= 3177 1
+ 465 2926
= 1 3179
= 3179 1
+ 1 2926
= 3179 3182
* 1 132
= 322 3184
spec 66 117 1033
spec 3185 17 3186
refl 3169
law 3188
subst 3183 398 865 3187 3189
subst 3181 2914 2930 2983 3190
subst 3181 2930 2925 2935 3191
subst 3180 3169 2925 3192 3189
* 1458 17
* 1514 117
= 3195 1
+ 2948 398
* 1455 117
+ 3198 465
= 3199 1
+ 2924 398
* 117 734
* 5 3202
+ 3203 465
+ 3203 1
= 3204 3205
refl 3201
law 3207
subst 3206 398 865 3187 3208
+ 1 465
= 3199 3210
= 3198 1
subst 3212 2941 2924 2947 2954
refl 3197
law 3214
subst 3211 2948 2924 3213 3215
subst 3200 3201 2925 3209 3216
* 1514 1
+ 2949 322
= 3218 3219
* 1527 1
* 1526 1
+ 3222 59
= 3221 3223
all 3224
spec 80 1448 1033
spec 3225 117 3226
spec 3220 17 3227
subst 3196 3197 2925 3217 3228
= 3177 2281
refl 3176
law 3231
subst 3230 581 1458 1543 3232
subst 3178 3194 2925 3229 3233
subst 3178 2925 3169 3193 3234
= 3174 2281
refl 3173
law 3237
subst 3236 580 581 1033 3238
subst 3175 3176 3169 3235 3239
= 1 3174
* 1557 17
* 1560 117
= 3243 1
+ 3106 151
* 1559 117
+ 3246 888
= 3247 1
+ 3041 151
* 17 3202
+ 3250 888
+ 3250 1
= 3251 3252
= 571 1448
spec 66 132 1033
spec 3254 17 3255
refl 3249
law 3257
subst 3253 151 863 3256 3258
+ 1 888
= 3247 3260
= 3246 1
subst 3262 3100 3041 3105 3111
refl 3245
law 3264
subst 3261 3106 3041 3263 3265
subst 3248 3249 3042 3259 3266
* 1560 1
+ 3107 571
= 3268 3269
* 1579 1
* 1578 1
+ 3272 59
= 3271 3273
all 3274
spec 80 1554 1033
spec 3275 132 3276
spec 3270 17 3277
subst 3244 3245 3042 3267 3278
subst 3236 580 1557 1596 3238
subst 3175 3242 3042 3279 3280
subst 3241 3173 3042 3281 3238
+ 1 2904
= 3162 3283
refl 3168
law 3285
subst 3284 151 863 3256 3286
subst 3172 2912 3090 3135 3287
subst 3172 3090 3042 3094 3288
subst 3172 3042 3173 3282 3289
subst 3172 3173 3169 3240 3290
mp 3170 3171 3291
intro 3292
mp 3166 3167 3293
intro 3294
mp 2680 1033 3295
intro 3296
gen 3297
mp 584 1033 3298
intro 3299
dne 3300
mp 2670 1033 3301
intro 3302
gen 3303
mp 587 1033 3304
intro 3305
dne 3306
intro 3307
gen 3308
gen 3309
gen 3310
gen 3311
mp 862 3161 3312
intro 3313
imp 916 256
spec 258 5 1033
spec 3315 1 3316
mp 254 3317 1033
imp 196 1783
imp 1783 196
imp 3320 89
imp 3319 3321
= 242 117
imp 3323 89
all 3324
imp 3325 89
imp 196 3326
imp 3326 196
imp 3328 89
imp 3327 3329
imp 3330 89
imp 916 3331
= 70 132
imp 3333 89
all 3334
imp 3335 89
imp 196 3336
imp 3336 196
imp 3338 89
imp 3337 3339
imp 3340 89
imp 824 3341
all 3342
spec 802 5 1033
spec 3343 230 3344
spec 3332 1 3345
mp 254 3346 1033
mp 3319 1033 1033
intro 3348
intro 3349
mp 3322 3347 3350
intro 3351
dne 3352
mp 196 3353 1033
mp 1783 1808 3354
mp 945 1033 3355
intro 3356
mp 197 3318 3357
intro 3358
gen 3359
intro 3360
mp 843 1033 3361
= 0 51
= 224 51
imp 3364 89
all 3365
imp 3366 89
= 0 1
imp 3368 89
imp 347 3369
spec 194 0 1033
spec 3370 51 3371
spec 228 0 1033
mp 3367 3372 3373
imp 916 196
all 3375
imp 945 3376
imp 3376 945
imp 3378 89
imp 3377 3379
spec 838 5 1033
mp 3377 1033 1033
intro 3382
intro 3383
mp 3380 3381 3384
intro 3385
dne 3386
mp 945 3387 1033
spec 3375 1 3388
mp 254 3389 1033
refl 1
law 3391
subst 232 1 0 3390 3392
subst 3368 1 51 2636 3393
mp 3363 3374 3394
mp 89 1033 3395
intro 3396
gen 3397
mp 1962 1964 3398
intro 3399
dne 3400
intro 3401
intro 3402
mp 844 3362 3403
intro 3404
gen 3405
mp 848 3314 3406
intro 3407
+ 117 69
+ 0 70
= 3409 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 533 196
all 3418
imp 347 3419
imp 3417 3420
spec 830 1 1033
spec 829 0 3422
spec 3421 230 3423
mp 1269 3424 1835
= 2150 230
spec 235 51 1033
mp 3426 3427 2170
intro 3428
mp 237 3425 3429
intro 3430
mp 834 1033 3431
spec 3375 1 1033
mp 254 3433 1033
subst 1114 1 0 3434 2007
mp 1754 1033 3435
intro 3436
gen 3437
mp 1962 1964 3438
intro 3439
dne 3440
mp 1269 1747 3441
mp 268 1746 3442
intro 3443
mp 835 3432 3444
intro 3445
gen 3446
mp 839 3408 3447
intro 3448
= 460 17
imp 3450 89
all 3451
imp 3452 89
= 174 132
imp 3454 89
all 3455
imp 3456 89
imp 397 109
imp 3457 3458
imp 657 3459
all 3460
spec 647 5 1033
spec 3461 1 3462
spec 645 17 3463
+ 439 153
= 3465 534
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
+ 734 322
= 321 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
+ 734 320
= 3481 323
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 330
imp 3480 3489
+ 117 737
= 1445 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
= 1445 880
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 887 3505
imp 3498 3506
all 3507
all 3508
spec 669 5 1033
spec 3509 1 3510
spec 667 117 3511
spec 3490 17 3512
imp 387 1917
= 495 439
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 372 3519
imp 3520 89
imp 393 3521
imp 3522 89
imp 3514 3523
imp 3524 89
= 331 3473
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3525 3532
= 1 439
imp 388 3534
= 522 734
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 433 3540
imp 3541 89
imp 420 3542
imp 3543 89
imp 3535 3544
imp 3545 89
+ 1419 281
= 304 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3546 3554
all 3555
spec 544 117 1033
spec 3556 5 3557
spec 3533 1 3558
mp 824 3559 1033
mp 2000 3513 3560
mp 3472 3561 1033
mp 541 3464 3562
mp 821 1033 1033
intro 3564
intro 3565
mp 823 1033 3566
intro 3567
dne 3568
= 224 350
imp 3570 89
all 3571
imp 3572 89
= 224 437
imp 3574 89
all 3575
imp 3576 89
= 438 5
imp 3578 89
all 3579
imp 3580 89
imp 3581 347
imp 3577 3582
imp 113 347
imp 420 3584
all 3585
spec 130 51 1033
spec 3586 173 3587
spec 3583 5 3588
= 2 117
imp 3590 89
all 3591
imp 3592 89
imp 102 228
spec 180 0 1033
spec 3594 17 3595
spec 102 17 1033
mp 3593 3596 3597
mp 3573 3589 3598
mp 3453 3599 1033
mp 420 3569 3600
mp 433 1033 1033
intro 3602
intro 3603
mp 819 3601 3604
intro 3605
dne 3606
mp 433 3563 3607
mp 3453 3608 1033
intro 3609
gen 3610
intro 3611
intro 3612
gen 3613
gen 3614
gen 3615
mp 831 3449 3616
intro 3617
+ 132 153
= 3619 305
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
+ 0 322
= 331 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 293
spec 318 5 1033
spec 3635 17 3636
+ 439 320
= 3638 323
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
+ 17 568
= 3646 581
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 657 3653
all 3654
spec 342 5 1033
spec 3655 1 3656
spec 340 17 3657
+ 439 322
= 331 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 506 3666
spec 1939 5 1940
spec 3667 1 3668
mp 533 3669 1033
mp 541 3658 3670
subst 3645 1 0 1033 3671
mp 3626 3637 3672
intro 3673
mp 795 1033 3674
imp 387 196
= 495 0
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 372 3681
imp 3682 89
imp 393 3683
imp 3684 89
imp 3676 3685
imp 3686 89
imp 3687 89
all 3688
imp 787 89
all 3690
imp 3691 89
spec 554 0 1033
spec 3692 5 3693
= 117 0
imp 3695 196
= 224 132
imp 3697 89
all 3698
imp 3699 89
+ 322 5
= 3701 0
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 397 3706
imp 3707 89
imp 3700 3708
imp 3709 89
imp 3696 3710
imp 3711 89
imp 3712 196
spec 789 17 1033
spec 3713 1 3714
mp 3687 3715 1033
= 3638 3627
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 109
imp 109 3723
imp 3725 89
imp 3724 3726
= 17 132
imp 3695 3728
= 460 132
imp 3730 89
all 3731
imp 3732 89
+ 322 117
= 3734 439
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3700 3741
imp 3742 89
imp 3729 3743
imp 3744 89
+ 734 568
+ 0 571
= 3746 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 481
imp 481 3754
imp 3756 89
imp 3755 3757
imp 3758 89
imp 3712 3759
imp 3745 3760
= 5 439
imp 698 3762
= 709 734
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 708 3768
imp 3769 89
imp 704 3770
imp 3771 89
imp 3763 3772
imp 3773 89
imp 698 196
= 722 0
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 474 3780
imp 3781 89
imp 704 3782
imp 3783 89
imp 3775 3784
imp 3785 89
+ 1419 735
+ 0 737
= 3787 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 109
imp 109 3795
imp 3797 89
imp 3796 3798
imp 3799 89
imp 3786 3800
imp 3774 3801
all 3802
= 439 0
= 5 734
imp 3804 3805
= 224 734
imp 3807 89
all 3808
imp 3809 89
= 174 734
imp 3811 89
all 3812
imp 3813 89
+ 737 17
= 3815 1419
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3810 3822
imp 3823 89
imp 3806 3824
imp 3825 89
imp 3804 520
= 7 734
imp 3828 89
all 3829
imp 3830 89
+ 737 5
= 3832 117
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3831 3837
imp 3838 89
imp 3810 3839
imp 3840 89
imp 3827 3841
imp 3842 89
+ 2700 1420
+ 132 1422
= 3844 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 109
imp 109 3852
imp 3854 89
imp 3853 3855
imp 3856 89
imp 3843 3857
imp 3826 3858
all 3859
all 3860
= 734 0
imp 3862 699
= 224 1419
imp 3864 89
all 3865
imp 3866 89
= 174 1419
imp 3868 89
all 3869
imp 3870 89
+ 1422 17
= 3872 132
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 3867 3879
imp 3880 89
imp 3863 3881
imp 3882 89
imp 3862 520
= 7 1419
imp 3885 89
all 3886
imp 3887 89
+ 1422 5
= 3889 117
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3888 3894
imp 3895 89
imp 3867 3896
imp 3897 89
imp 3884 3898
imp 3899 89
+ 132 2703
= 2835 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 109
imp 109 3908
imp 3910 89
imp 3909 3911
imp 3912 89
imp 3900 3913
imp 3883 3914
all 3915
all 3916
all 3917
spec 756 17 1033
spec 3918 117 3919
spec 3861 0 3920
spec 3803 5 3921
spec 3761 1 3922
mp 770 3923 1033
mp 3687 3924 1033
mp 3724 1033 1033
intro 3926
intro 3927
mp 3727 3925 3928
intro 3929
dne 3930
= 281 132
imp 3932 89
all 3933
imp 3934 89
= 322 5
imp 3936 89
all 3937
imp 3938 89
= 3646 3747
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3939 3946
spec 600 17 1033
spec 3947 117 3948
mp 3935 3949 1033
mp 3723 3931 3950
subst 481 1 0 3716 3951
mp 388 1033 3952
intro 3953
gen 3954
mp 3689 3694 3955
intro 3956
dne 3957
intro 3958
mp 796 3675 3959
intro 3960
intro 3961
gen 3962
gen 3963
gen 3964
mp 803 3618 3965
intro 3966
= 0 0
imp 388 3968
+ 70 0
= 3970 0
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 420 3975
imp 3976 89
imp 420 3977
imp 3978 89
imp 3969 3979
imp 3980 89
= 759 0
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 642 3986
imp 3987 89
imp 393 3988
imp 3989 89
imp 389 3990
imp 3991 89
imp 3687 109
imp 3992 3993
imp 3695 388
+ 322 17
= 3996 0
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3457 4001
imp 4002 89
imp 3700 4003
imp 4004 89
imp 3995 4005
imp 4006 89
imp 3712 109
imp 4007 4008
all 4009
all 3994
all 4011
spec 775 0 1033
spec 4012 5 4013
spec 4010 1 4014
spec 3994 0 4015
mp 787 4016 1033
refl 0
law 4018
intro 4019
mp 3969 1033 4020
mp 420 1033 1033
* 5 0
+ 4023 0
= 4024 0
spec 3972 0 1033
* 17 0
+ 4027 0
= 4028 1
+ 0 0
add0 0
law 4031
= 4028 2174
mul0 5
law 4034
refl 4024
law 4036
subst 4033 4023 0 4035 4037
subst 4029 4030 0 4032 4038
mp 4025 4026 4039
intro 4040
mp 3974 4022 4041
intro 4042
intro 4043
mp 3978 4021 4044
intro 4045
mp 3981 4017 4046
intro 4047
gen 4048
gen 4049
mp 790 3967 4050
intro 4051
imp 387 89
imp 3733 761
imp 4054 89
= 3996 439
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 3457 4060
imp 4061 89
= 117 17
imp 464 4057
imp 4064 89
imp 4063 89
imp 109 4066
= 438 439
imp 4068 89
all 4069
imp 4070 89
+ 320 117
= 4072 439
imp 4073 89
imp 4071 4074
imp 4075 89
+ 440 1
= 4077 734
imp 4078 89
all 4079
imp 4080 89
+ 2768 132
= 4082 734
imp 4083 89
imp 4081 4084
imp 4085 89
+ 568 1
= 4087 734
imp 4088 89
imp 3831 4089
imp 4090 89
= 132 1
imp 4092 89
imp 37 4093
imp 4094 89
imp 4091 4095
imp 4086 4096
s 734
+ 4098 1
= 4099 1419
imp 4100 89
all 4101
imp 4102 89
+ 2587 439
= 4104 1419
imp 4105 89
imp 4103 4106
imp 4107 89
+ 735 1
= 4109 1419
imp 4110 89
imp 3888 4111
imp 4112 89
= 439 1
imp 4114 89
imp 480 4115
imp 4116 89
imp 4113 4117
imp 4108 4118
all 4119
= 460 2700
imp 4121 89
all 4122
imp 4123 89
* 1419 132
+ 4125 17
= 4126 2700
imp 4127 89
imp 4124 4128
imp 4129 89
= 7 2700
imp 4131 89
all 4132
imp 4133 89
+ 1420 1
= 4135 2700
imp 4136 89
imp 4134 4137
imp 4138 89
= 132 5
imp 4140 482
imp 4141 89
imp 4139 4142
imp 4130 4143
all 4144
all 4145
= 460 2731
imp 4147 89
all 4148
imp 4149 89
* 2700 117
+ 4151 17
= 4152 2731
imp 4153 89
imp 4150 4154
imp 4155 89
= 7 2731
imp 4157 89
all 4158
imp 4159 89
+ 2701 1
= 4161 2731
imp 4162 89
imp 4160 4163
imp 4164 89
imp 4165 484
imp 4156 4166
all 4167
all 4168
all 4169
v n10
= 466 4171
imp 4172 89
imp 464 4173
imp 4174 89
= 475 4171
imp 4176 89
imp 474 4177
imp 4178 89
imp 4179 484
imp 4175 4180
all 4181
all 4182
all 4183
all 4184
spec 491 439 1033
spec 4185 132 4186
spec 4170 5 4187
spec 4146 117 4188
spec 4120 1 4189
spec 4097 17 4190
mp 4076 4191 1033
mp 4065 4192 1033
mp 4063 1033 1033
intro 4194
intro 4195
mp 4067 4193 4196
intro 4197
dne 4198
intro 4199
mp 464 1033 1033
mp 4056 4201 1033
intro 4202
mp 4065 4200 4203
mp 4063 1033 4204
intro 4205
gen 4206
mp 4058 1033 4207
intro 4208
dne 4209
intro 4210
mp 4059 1033 1033
intro 4212
intro 4213
mp 4061 1033 4214
intro 4215
dne 4216
mp 4059 4211 4217
intro 4218
mp 3457 1033 1033
intro 4220
intro 4221
mp 4061 1033 4222
intro 4223
dne 4224
mp 3457 4219 4225
intro 4226
= 5 132
imp 3695 4228
imp 3700 4062
imp 4230 89
imp 4229 4231
mp 4230 1033 1033
intro 4233
intro 4234
mp 4232 1033 4235
intro 4236
dne 4237
= 0 117
imp 4239 89
= 2 132
imp 4241 89
all 4242
imp 4243 89
imp 3369 347
imp 102 4245
spec 215 0 1033
spec 4246 117 4247
spec 102 117 1033
mp 4244 4248 4249
subst 196 0 117 1033 4019
mp 3695 1033 4251
intro 4252
mp 4240 4250 4253
mp 3700 4238 4254
mp 4062 4227 4255
intro 4256
mp 3733 1033 1033
mp 760 4258 1033
intro 4259
mp 4055 4257 4260
mp 37 1033 4261
intro 4262
gen 4263
mp 762 1033 4264
intro 4265
dne 4266
intro 4267
mp 763 1033 1033
intro 4269
intro 4270
mp 765 1033 4271
intro 4272
dne 4273
mp 763 4268 4274
intro 4275
mp 642 1033 1033
intro 4277
intro 4278
mp 765 1033 4279
intro 4280
dne 4281
mp 642 4276 4282
intro 4283
mp 767 1033 1033
intro 4285
intro 4286
mp 769 1033 4287
intro 4288
dne 4289
= 0 17
imp 4291 89
spec 4246 17 4247
mp 3593 4293 3597
subst 196 0 17 1033 4019
mp 387 1033 4295
intro 4296
mp 4292 4294 4297
mp 393 4290 4298
mp 766 4284 4299
mp 109 1033 4300
intro 4301
mp 494 1033 1033
intro 4303
intro 4304
mp 505 1033 4305
intro 4306
dne 4307
mp 387 4308 1033
subst 232 1 117 4309 3392
mp 758 1033 1033
intro 4311
intro 4312
mp 769 1033 4313
intro 4314
dne 4315
mp 387 4316 1033
subst 481 117 1 4310 4317
mp 109 1033 4318
intro 4319
mp 4053 4302 4320
intro 4321
dne 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
gen 4328
mp 776 4052 4329
intro 4330
imp 698 89
= 2816 2682
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
= 460 734
imp 4340 89
all 4341
imp 4342 89
imp 3831 481
imp 4343 4344
imp 4339 4345
imp 3888 109
imp 3871 4347
imp 2720 4348
all 4349
spec 647 132 1033
spec 4350 5 4351
spec 4346 1 4352
= 736 880
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
+ 439 737
= 879 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
+ 734 1422
= 2816 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
= 1661 2682
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 4339
imp 4376 4384
= 2835 2713
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 2720 4392
imp 2842 4393
all 4394
spec 2762 5 2763
spec 4395 117 4396
spec 4385 1 4397
imp 3804 1917
= 3832 439
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 3831 4404
imp 4405 89
imp 3810 4406
imp 4407 89
imp 4399 4408
imp 4409 89
+ 17 1420
= 4411 4369
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4410 4418
spec 3556 132 3557
spec 4419 5 4420
mp 720 4421 1033
mp 4368 4398 4422
+ 439 1420
= 4424 2682
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 4383
imp 1669 4432
= 2778 2713
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 2720 4440
imp 2785 4441
all 4442
spec 2762 117 2763
spec 4443 17 4444
spec 4433 1 4445
mp 745 4446 1033
+ 17 735
= 4448 738
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
+ 117 1420
= 4456 2682
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
= 4411 2817
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4463 4470
+ 17 2701
= 4472 2704
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 2720 4479
all 4480
spec 342 132 1033
spec 4481 1 4482
spec 4471 17 4483
imp 3804 493
= 3832 132
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 3831 4490
imp 4491 89
imp 3810 4492
imp 4493 89
imp 4485 4494
imp 4495 89
= 4411 1662
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4496 4503
spec 1939 132 1940
spec 4504 1 4505
mp 733 4506 1033
mp 4455 4484 4507
mp 3505 4447 4508
mp 4360 4423 4509
mp 887 4353 4510
mp 717 1033 1033
intro 4512
intro 4513
mp 719 1033 4514
intro 4515
dne 4516
= 0 132
imp 4518 89
= 2 439
imp 4520 89
all 4521
imp 4522 89
spec 4246 132 4247
spec 102 132 1033
mp 4523 4524 4525
subst 196 0 132 1033 4019
mp 698 1033 4527
intro 4528
mp 4519 4526 4529
mp 704 4517 4530
mp 708 1033 1033
intro 4532
intro 4533
mp 715 4531 4534
intro 4535
dne 4536
mp 708 4511 4537
mp 730 1033 1033
intro 4539
intro 4540
mp 732 1033 4541
intro 4542
dne 4543
mp 704 4544 4530
mp 474 1033 1033
intro 4546
intro 4547
mp 728 4545 4548
intro 4549
dne 4550
mp 474 4538 4551
mp 109 1033 4552
intro 4553
mp 721 1033 1033
intro 4555
intro 4556
mp 732 1033 4557
intro 4558
dne 4559
mp 698 4560 1033
subst 232 1 17 4561 3392
+ 439 681
+ 132 48
= 4563 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 4063
imp 4063 4571
imp 4573 89
imp 4572 4574
+ 734 681
= 4576 683
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 4092
imp 4092 4583
imp 4585 89
imp 4584 4586
imp 4587 89
spec 696 117 1033
spec 4588 17 4589
mp 4572 1033 1033
intro 4591
intro 4592
mp 4575 4590 4593
intro 4594
dne 4595
+ 734 69
+ 439 70
= 4597 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
subst 4605 132 0 1033 1033
mp 4571 4596 4606
subst 4092 17 1 4562 4607
mp 700 1033 1033
intro 4609
intro 4610
mp 719 1033 4611
intro 4612
dne 4613
mp 698 4614 1033
subst 481 117 1 4608 4615
mp 109 1033 4616
intro 4617
mp 4332 4554 4618
intro 4619
dne 4620
intro 4621
mp 746 1033 4622
= 879 738
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
= 736 3491
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
= 1661 3845
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4339 4383
imp 4644 4645
spec 4443 5 4444
spec 4646 17 4647
= 4411 3845
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4339 4655
spec 4481 5 4482
spec 4656 117 4657
mp 4368 4658 4422
mp 4637 4648 4659
refl 5
law 4661
subst 520 5 1 1033 4662
subst 4503 1 5 4663 4507
mp 4630 4660 4664
intro 4665
mp 747 4623 4666
intro 4667
intro 4668
intro 4669
gen 4670
gen 4671
gen 4672
gen 4673
gen 4674
mp 757 4331 4675
intro 4676
* 0 17
+ 132 4678
= 4679 1
= 682 1
+ 17 0
add0 17
law 4683
= 682 118
spec 49 1 1033
refl 683
law 4687
subst 4685 48 0 4686 4688
subst 4681 4682 17 4684 4689
subst 4680 683 17 4690 1033
= 1 4679
+ 117 0
add0 117
law 4694
= 4679 133
spec 49 5 1033
refl 682
law 4698
subst 4696 681 0 4697 4699
subst 4680 4693 117 4695 4700
subst 4692 682 117 4701 4699
subst 4092 682 17 4691 4702
mp 4063 1033 4703
intro 4704
gen 4705
mp 686 1033 4706
intro 4707
dne 4708
mp 37 1033 4709
intro 4710
gen 4711
mp 689 1033 4712
intro 4713
dne 4714
intro 4715
mp 691 1033 4716
+ 132 681
= 4718 683
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
+ 17 681
= 4726 683
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
spec 679 0 1033
spec 4733 5 4734
subst 4725 5 1 1033 4735
intro 4736
mp 692 4717 4737
intro 4738
gen 4739
gen 4740
mp 697 4677 4741
intro 4742
+ 5 4027
+ 5 70
= 4744 4745
imp 4746 89
all 4747
imp 4748 89
spec 676 0 1033
+ 1 4023
= 4751 4751
spec 4747 0 1033
refl 4751
law 4754
mp 4752 4753 4755
intro 4756
mp 4749 4750 4757
intro 4758
gen 4759
gen 4760
mp 680 4743 4761
intro 4762
= 4424 3845
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
+ 439 2703
= 2778 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
+ 2700 2732
+ 734 2734
= 4778 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
* 2700 138
+ 1419 4787
= 4788 4770
imp 4789 89
all 4790
imp 4791 89
spec 4784 140 1033
* 1419 140
+ 734 4794
* 1419 25
+ 132 4796
= 4795 4797
spec 4790 25 1033
= 4788 1
+ 1685 1420
* 2700 132
+ 1419 4802
* 2700 17
+ 4803 4804
= 4805 1
+ 439 2786
+ 4807 1420
+ 734 4151
+ 4809 4804
= 4810 1
+ 4424 2786
+ 734 4804
+ 4813 4151
= 4814 1
+ 3845 2786
+ 2835 4151
= 4817 1
* 1 1419
+ 1526 132
+ 4819 4820
* 2700 140
+ 439 4822
= 1 4823
= 4823 1
+ 4819 1526
+ 132 4826
* 5 2700
* 117 2700
+ 4828 4829
+ 439 4830
= 4831 1
+ 132 1526
+ 4819 4833
+ 439 4829
+ 4828 4835
+ 4828 1
= 4836 4837
spec 1569 1526 1570
refl 4834
law 4840
subst 4838 4833 4820 4839 4841
+ 439 4837
+ 4828 1567
= 4843 4844
+ 734 8
+ 734 1
+ 5 4847
= 4846 4848
all 4849
spec 34 132 1033
spec 4850 4819 4851
spec 4845 1526 4852
subst 4832 4834 4821 4842 4853
= 4823 1567
= 4822 1
* 1419 42
* 2700 629
= 4858 1
+ 1422 2786
+ 2701 4151
= 4861 1
+ 4819 2786
+ 4828 4151
= 4864 4837
* 1 2700
= 2703 4866
spec 66 1419 1033
spec 4867 17 4868
refl 4863
law 4870
subst 4865 2786 1526 4869 4871
+ 1 4151
= 4861 4873
spec 4867 1 4868
refl 4860
law 4876
subst 4874 1422 4819 4875 4877
subst 4862 4863 4826 4872 4878
* 2700 8
+ 2701 2703
= 4880 4881
* 2731 8
+ 2732 2734
= 4883 4884
all 4885
spec 74 1419 1033
spec 4886 1 4887
spec 4882 17 4888
subst 4859 4860 4826 4879 4889
= 4822 2703
= 118 1536
spec 15 17 1033
spec 4892 1 4893
refl 4796
law 4895
subst 4891 25 42 4894 4896
subst 4856 4857 4826 4890 4897
refl 4797
law 4899
subst 4855 4796 4826 4898 4900
subst 4825 4827 4821 4854 4901
subst 4824 4797 4821 4902 4900
+ 4819 132
+ 4904 1526
+ 4828 439
+ 4906 4829
= 4907 1
+ 4906 1
= 4909 4844
* 17 2731
+ 4911 5
+ 4912 1
+ 4911 8
= 4913 4914
all 4915
spec 23 4819 1033
spec 4916 132 4917
spec 4910 1526 4918
subst 4908 4834 4821 4842 4919
+ 4904 2786
+ 4906 4151
= 4922 4909
refl 4921
law 4924
subst 4923 2786 1526 4869 4925
= 4817 4873
= 2835 1
+ 132 4819
spec 1569 4819 1570
= 2835 1567
refl 3845
law 4932
subst 4931 1422 4819 4875 4933
subst 4928 4929 4904 4930 4934
refl 4816
law 4936
subst 4927 3845 4904 4935 4937
subst 4818 4921 4905 4926 4938
subst 4818 4905 4821 4920 4939
subst 4818 4821 4797 4903 4940
= 4814 4873
refl 4812
law 4943
subst 4942 4424 3845 1033 4944
subst 4815 4816 4797 4941 4945
* 5 1419
+ 1526 439
+ 4947 4948
= 1 4814
+ 4947 439
+ 4951 1526
* 17 2700
+ 4953 734
+ 4954 4829
= 4955 1
+ 439 1526
+ 4947 4957
+ 734 4829
+ 4953 4959
+ 4953 1
= 4960 4961
+ 1 734
= 4847 4963
spec 15 439 1033
spec 4964 1526 4965
refl 4958
law 4967
subst 4962 4957 4948 4966 4968
+ 4954 1
+ 4953 4847
= 4970 4971
* 117 2731
+ 4973 5
+ 4974 1
+ 4973 8
= 4975 4976
all 4977
spec 23 4947 1033
spec 4978 439 4979
spec 4972 1526 4980
subst 4956 4958 4949 4969 4981
+ 4951 2786
+ 4954 4151
= 4984 4970
refl 4983
law 4986
subst 4985 2786 1526 4869 4987
= 4813 1
+ 439 4947
spec 4964 4947 4965
= 4813 4847
spec 4867 5 4868
refl 4424
law 4994
subst 4992 1420 4947 4993 4995
subst 4989 4990 4951 4991 4996
subst 4942 4424 4951 4997 4944
subst 4815 4983 4952 4988 4998
subst 4815 4952 4949 4982 4999
subst 4950 4812 4949 5000 4944
+ 4948 4947
+ 4829 734
+ 5003 4953
= 5004 1
+ 1526 4951
+ 4829 4961
+ 4829 1
+ 4953 5008
= 5007 5009
* 132 2731
+ 5011 8
+ 5011 1
+ 5 5013
= 5012 5014
all 5015
spec 34 1526 1033
spec 5016 4947 5017
spec 5010 439 5018
+ 1526 4990
+ 734 4953
+ 4829 5021
= 5022 5008
refl 5020
law 5024
subst 5023 4990 4951 4991 5025
+ 5003 1
+ 4829 4847
= 5027 5028
+ 5011 5
+ 5030 1
= 5031 5012
all 5032
spec 23 1526 1033
spec 5033 439 5034
spec 5029 4947 5035
subst 5005 5020 5006 5026 5036
subst 5005 5006 4949 5019 5037
+ 4948 1420
+ 5003 4804
= 5040 5027
refl 5039
law 5042
subst 5041 1420 4947 4993 5043
+ 1 4804
= 4810 5045
= 4809 1
= 4809 4847
refl 4807
law 5049
subst 5048 2786 1526 4869 5050
subst 5047 4957 4948 4966 5051
refl 4808
law 5053
subst 5046 4807 4948 5052 5054
subst 4811 5039 5002 5044 5055
subst 4811 5002 4949 5038 5056
subst 4811 4949 4812 5001 5057
subst 4811 4812 4797 4946 5058
= 4805 5045
refl 4801
law 5061
subst 5060 1685 4807 1033 5062
subst 4806 4808 4797 5059 5063
+ 1578 734
+ 4947 5065
= 1 4805
+ 5065 4947
* 132 2700
+ 5069 1419
+ 5070 4953
= 5071 1
+ 4947 734
+ 1578 5073
+ 5069 4961
+ 5069 1
+ 4953 5076
= 5075 5077
* 439 2731
+ 5079 8
+ 5079 1
+ 5 5081
= 5080 5082
all 5083
spec 34 1578 1033
spec 5084 4947 5085
spec 5078 734 5086
+ 734 4947
+ 1578 5088
+ 1419 4953
+ 5069 5090
= 5091 5076
+ 1419 1
+ 1 1419
= 5093 5094
spec 15 734 1033
spec 5095 4947 5096
refl 5089
law 5098
subst 5092 5088 5073 5097 5099
+ 5070 1
+ 5069 5093
= 5101 5102
+ 5079 5
+ 5104 1
= 5105 5080
all 5106
spec 23 1578 1033
spec 5107 734 5108
spec 5103 4947 5109
subst 5072 5089 5074 5100 5110
subst 5072 5074 5066 5087 5111
+ 5065 1420
+ 5070 4804
= 5114 5101
refl 5113
law 5116
subst 5115 1420 4947 4993 5117
= 4803 1
+ 734 1578
spec 5095 1578 5096
= 4803 5093
spec 4867 117 4868
refl 1685
law 5124
subst 5122 1684 1578 5123 5125
subst 5119 5120 5065 5121 5126
subst 5060 1685 5065 5127 5062
subst 4806 5113 5068 5118 5128
subst 4806 5068 5066 5112 5129
subst 5067 4801 5066 5130 5062
+ 4947 1578
+ 734 5132
+ 4953 5069
+ 1419 5134
= 5135 1
+ 4947 5120
+ 1419 5069
+ 4953 5138
= 5139 4961
refl 5137
law 5141
subst 5140 5120 5065 5121 5142
+ 1419 4961
+ 4953 5093
= 5144 5145
+ 2700 8
+ 2700 1
+ 5 5148
= 5147 5149
all 5150
spec 34 734 1033
spec 5151 4947 5152
spec 5146 1578 5153
subst 5136 5137 5066 5143 5154
= 4788 5093
= 4787 1
* 1419 629
* 2700 567
= 5159 1
+ 1420 1684
+ 4804 4802
= 5162 1
+ 4947 1684
+ 4953 4802
= 5165 4961
refl 5164
law 5167
subst 5166 1684 1578 5123 5168
+ 1 4802
= 5162 5170
refl 5161
law 5172
subst 5171 1420 4947 4993 5173
subst 5163 5164 5132 5169 5174
* 2700 25
+ 4804 2703
= 5176 5177
spec 4886 5 4887
spec 5178 117 5179
subst 5160 5161 5132 5175 5180
= 4787 2703
spec 1477 5 1478
refl 4794
law 5184
subst 5182 140 629 5183 5185
subst 5157 5158 5132 5181 5186
refl 4795
law 5188
subst 5156 4794 5132 5187 5189
subst 4800 5133 5066 5155 5190
subst 4800 5066 4801 5131 5191
subst 4800 4801 4797 5064 5192
mp 4798 4799 5193
intro 5194
mp 4792 4793 5195
intro 5196
mp 4786 1033 5197
intro 5198
gen 5199
mp 4766 1033 5200
intro 5201
dne 5202
mp 4777 1033 5203
intro 5204
gen 5205
mp 4769 1033 5206
intro 5207
dne 5208
mp 4644 1033 5209
intro 5210
gen 5211
mp 584 1033 5212
intro 5213
dne 5214
mp 4637 1033 5215
intro 5216
gen 5217
mp 587 1033 5218
intro 5219
dne 5220
intro 5221
intro 5222
gen 5223
gen 5224
gen 5225
gen 5226
mp 670 4763 5227
intro 5228
= 8 117
imp 5230 89
all 5231
imp 5232 89
imp 5233 481
imp 126 5234
spec 219 5 1033
spec 5235 1 5236
+ 5 132
= 460 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 126
imp 664 5243
+ 5 439
= 174 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 113
imp 887 5250
all 5251
spec 637 17 1033
spec 5252 5 5253
spec 5244 1 5254
mp 330 5255 1033
= 118 629
imp 5257 89
all 5258
imp 5259 89
= 133 5
imp 5261 89
all 5262
imp 5263 89
= 460 5
imp 5265 89
all 5266
imp 5267 89
imp 5264 5268
imp 3733 5269
= 438 17
imp 5271 89
all 5272
imp 5273 89
imp 113 3581
imp 5274 5275
all 5276
spec 130 6 1033
spec 5277 17 5278
spec 5270 42 5279
mp 642 5280 1033
= 25 42
spec 5258 1 1033
mp 5282 5283 4894
intro 5284
mp 5260 5281 5285
mp 633 5256 5286
mp 113 5237 5287
= 7 570
imp 5289 89
all 5290
imp 5291 89
= 174 5238
imp 5293 89
all 5294
imp 5295 89
imp 5296 113
imp 657 5297
spec 5252 1 5253
spec 5298 5 5299
+ 132 571
= 3646 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 664 5308
= 4448 3491
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 887 5316
all 5317
spec 342 17 1033
spec 5318 5 5319
spec 5309 1 5320
mp 330 5321 1033
mp 339 5300 5322
= 118 570
imp 5324 89
all 5325
imp 5326 89
imp 5264 191
imp 3457 5328
+ 5 17
imp 113 5268
imp 3453 5331
all 5332
spec 130 198 1033
spec 5333 17 5334
spec 5329 5330 5335
mp 372 5336 1033
= 18 5330
spec 5325 5 1033
spec 4892 5 4893
mp 5338 5339 5340
intro 5341
mp 5327 5337 5342
mp 5292 5323 5343
mp 209 5288 5344
intro 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
mp 648 5229 5351
intro 5352
= 174 17
imp 5354 89
all 5355
imp 5356 89
spec 186 5 1033
+ 629 1
= 5359 17
imp 5360 89
all 5361
imp 5362 89
= 460 567
imp 5364 89
all 5365
imp 5366 89
+ 567 1
= 5368 5
imp 5369 89
all 5370
imp 5371 89
imp 5372 5268
imp 5367 5373
spec 5277 42 5278
spec 5374 5 5375
mp 633 5376 1033
imp 191 5372
imp 657 5378
+ 17 439
+ 5380 1
= 5381 5
imp 5382 89
all 5383
imp 5384 89
imp 191 5385
imp 887 5386
all 5387
spec 627 17 1033
spec 5388 1 5389
spec 5379 5 5390
mp 339 5391 5322
imp 126 89
imp 5393 372
spec 435 5 1033
spec 5394 1 5395
mp 205 5396 1033
mp 433 5392 5397
mp 5363 5377 5398
mp 5357 5358 5399
intro 5400
dne 5401
intro 5402
intro 5403
gen 5404
gen 5405
gen 5406
mp 638 5353 5407
intro 5408
= 25 173
imp 5410 89
all 5411
imp 5412 89
= 118 350
imp 5414 89
all 5415
imp 5416 89
imp 5268 126
imp 5417 5418
= 133 17
imp 5420 89
all 5421
imp 5422 89
imp 113 5264
imp 5423 5424
all 5425
spec 130 5 1033
spec 5426 6 5427
spec 5419 1 5428
spec 107 5 1033
mp 5413 5429 5430
mp 191 5431 1033
= 1483 17
imp 5433 89
all 5434
imp 5435 89
= 164 17
imp 5437 89
all 5438
imp 5439 89
= 1483 140
imp 5441 89
all 5442
imp 5443 89
+ 132 439
+ 5445 1
= 5446 138
imp 5447 89
all 5448
imp 5449 89
= 139 5
imp 5451 89
all 5452
imp 5453 89
= 5446 5
imp 5455 89
all 5456
imp 5457 89
imp 5454 5458
imp 5450 5459
+ 439 734
+ 5461 1
= 5462 17
imp 5463 89
all 5464
imp 5465 89
= 5462 5
imp 5467 89
all 5468
imp 5469 89
imp 113 5470
imp 5466 5471
all 5472
spec 130 570 1033
spec 5473 25 5474
spec 5460 5 5475
= 118 117
imp 5477 89
all 5478
imp 5479 89
= 133 132
imp 5481 89
all 5482
imp 5483 89
= 1567 5
imp 5485 89
all 5486
imp 5487 89
= 5446 1486
imp 5489 89
all 5490
imp 5491 89
imp 5488 5492
imp 5484 5493
= 1567 439
imp 5495 89
all 5496
imp 5497 89
+ 1165 1
+ 439 5
= 5499 5500
imp 5501 89
all 5502
imp 5503 89
imp 113 5504
imp 5498 5505
all 5506
= 4847 117
imp 5508 89
all 5509
imp 5510 89
+ 734 17
+ 5512 1
= 5513 140
imp 5514 89
all 5515
imp 5516 89
imp 113 5517
imp 5511 5518
all 5519
all 5520
spec 149 17 1033
spec 5521 17 5522
spec 5507 117 5523
spec 5494 1 5524
spec 97 17 1033
mp 5480 5525 5526
= 571 5
imp 5528 89
all 5529
imp 5530 89
imp 197 5488
imp 5531 5532
spec 565 117 1033
spec 5533 1 5534
+ 138 571
= 580 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 3939
imp 3939 5543
imp 5545 89
imp 5544 5546
+ 1165 737
= 736 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 5531
imp 5531 5555
imp 5557 89
imp 5556 5558
imp 5559 89
+ 602 1422
= 4456 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
= 737 5
imp 5569 89
all 5570
imp 5571 89
imp 5568 5572
imp 5572 5568
imp 5574 89
imp 5573 5575
imp 5576 89
all 5577
spec 617 117 1033
spec 5578 17 5579
spec 5560 1 5580
mp 5544 1033 1033
intro 5582
intro 5583
mp 5547 5581 5584
intro 5585
dne 5586
= 1 140
refl 25
law 5589
subst 5588 25 5 1033 5590
subst 4360 5 25 5591 1033
mp 5543 5587 5592
mp 3939 5535 5593
mp 197 5594 1033
mp 5264 5527 5595
mp 5444 5476 5596
= 140 1
imp 5598 5454
spec 115 25 1033
spec 5599 5 5600
mp 110 5601 1033
mp 5440 5597 5602
intro 5603
= 117 1
imp 5605 89
imp 3581 5606
spec 194 17 1033
spec 5607 5 5608
mp 3453 5609 1033
= 4693 1
= 4693 118
subst 232 1 0 1033 3392
refl 4682
law 5614
subst 5612 0 1 5613 5615
subst 5611 25 5 1033 5616
= 1 4693
subst 5618 4682 17 4684 5615
subst 5605 4682 5 5617 5619
mp 37 5610 5620
intro 5621
mp 197 5604 5622
mp 5436 1033 5623
intro 5624
gen 5625
mp 112 5432 5626
intro 5627
dne 5628
intro 5629
intro 5630
gen 5631
gen 5632
gen 5633
mp 628 5409 5634
intro 5635
imp 3946 3939
spec 318 17 1033
spec 5637 1 5638
+ 602 320
+ 4693 322
= 5640 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
+ 570 568
+ 4682 571
= 5649 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 649 3747
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5657 5664
+ 567 735
+ 570 737
= 5666 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 3498
all 5675
+ 567 1420
+ 570 1422
= 5677 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 2824
all 5686
all 5687
spec 592 17 1033
spec 5688 1 5689
spec 5676 0 5690
spec 5665 5 5691
+ 1206 568
= 5693 650
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
+ 5 0
= 1 4682
add0 5
law 5703
refl 5701
law 5705
subst 5702 5701 5 5704 5706
refl 8
law 5708
spec 5309 8 5320
mp 610 5710 1033
subst 5308 8 8 5709 5711
subst 5700 5 5701 5707 5712
mp 5648 5692 5713
mp 3634 5639 5714
intro 5715
mp 611 1033 5716
= 5640 332
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
+ 1206 571
= 3646 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5700 5732
spec 5318 8 5319
spec 5733 5 5734
+ 132 0
+ 5736 571
= 3646 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5664 5657
imp 3498 5674
all 5746
imp 2824 5685
all 5748
all 5749
spec 597 17 1033
spec 5750 1 5751
spec 5747 0 5752
spec 5745 5 5753
spec 3947 1 3948
mp 293 5755 1033
mp 3634 5754 5756
subst 5744 8 8 5709 5757
subst 5700 5701 5 5704 5758
mp 5724 5735 5759
intro 5760
mp 612 5717 5761
intro 5762
gen 5763
gen 5764
gen 5765
mp 618 5636 5766
intro 5767
= 321 3627
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
* 117 0
+ 17 5776
= 5777 305
imp 5778 89
all 5779
imp 5780 89
spec 5773 0 1033
= 4744 3410
spec 5779 1 1033
= 5777 1
= 153 1
+ 0 153
= 1 5787
= 5787 1
+ 0 2255
spec 3 2255 1033
= 5787 2
refl 3410
law 5793
subst 5792 70 2255 2284 5794
subst 5789 5790 2255 5791 5795
subst 5788 3410 2255 5796 5794
subst 5786 2255 3410 5797 2284
refl 70
law 5799
subst 2199 70 5 1033 5800
subst 481 70 3410 5798 5801
= 5777 25
mul0 17
law 5804
refl 4744
law 5806
subst 5803 4027 0 5805 5807
subst 5785 5701 5 5704 5808
subst 5785 5 3410 5802 5809
mp 5783 5784 5810
intro 5811
mp 5781 5782 5812
intro 5813
mp 5775 1033 5814
intro 5815
gen 5816
mp 315 1033 5817
intro 5818
dne 5819
intro 5820
gen 5821
gen 5822
mp 601 5768 5823
intro 5824
+ 1601 735
+ 1454 737
= 5826 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
+ 132 734
+ 5835 1420
+ 5445 1422
= 5836 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
= 1624 5827
imp 5845 89
all 5846
imp 5847 89
spec 5842 5 1033
spec 5846 1 1033
= 1624 1
= 1 1495
= 1495 1
subst 5853 1453 1449 1494 1503
subst 5852 572 1449 5854 1502
subst 1698 1449 572 5855 1703
subst 1709 580 581 1033 1711
subst 1695 1677 572 5856 5857
= 1 1694
subst 5859 1676 1555 1713 1711
subst 5851 1600 1555 1623 1628
subst 5851 1555 1676 5860 5861
subst 5851 1676 572 5858 5862
mp 573 5850 5863
intro 5864
mp 5848 5849 5865
intro 5866
mp 5844 1033 5867
intro 5868
gen 5869
mp 584 1033 5870
intro 5871
dne 5872
mp 5834 1033 5873
intro 5874
gen 5875
mp 587 1033 5876
intro 5877
dne 5878
intro 5879
gen 5880
gen 5881
gen 5882
gen 5883
mp 598 5825 5884
intro 5885
subst 5853 1449 1677 1704 5854
subst 5851 572 1677 5887 1033
= 1 1624
subst 5889 569 1555 5861 1627
subst 1695 1555 569 5890 1713
subst 1695 569 1677 5888 5891
mp 1678 1693 5892
mp 582 1675 5893
intro 5894
mp 1673 1674 5895
intro 5896
mp 1669 1033 5897
intro 5898
gen 5899
mp 575 1033 5900
intro 5901
dne 5902
mp 745 1033 5903
intro 5904
gen 5905
mp 578 1033 5906
intro 5907
dne 5908
intro 5909
gen 5910
gen 5911
gen 5912
gen 5913
mp 593 5886 5914
intro 5915
+ 153 1
= 5917 17
imp 5918 89
all 5919
imp 5920 89
= 118 153
imp 5922 89
all 5923
imp 5924 89
= 133 151
imp 5926 89
all 5927
imp 5928 89
= 152 5
imp 5930 89
all 5931
imp 5932 89
imp 5933 5264
imp 5929 5934
= 1567 17
imp 5936 89
all 5937
imp 5938 89
imp 113 5488
imp 5939 5940
all 5941
spec 130 17 1033
spec 5942 70 5943
spec 5935 5 5944
= 133 320
imp 5946 89
all 5947
imp 5948 89
imp 347 5949
spec 561 17 1033
spec 5950 1 5951
spec 4246 1 4247
spec 102 1 1033
mp 102 5953 5954
subst 196 0 1 1033 4019
mp 196 1033 5956
intro 5957
mp 3369 5955 5958
mp 347 5952 5959
mp 5925 5945 5960
imp 5786 5933
spec 115 70 1033
spec 5962 5 5963
mp 313 5964 1033
mp 5921 5961 5965
intro 5966
= 153 281
subst 5968 1 0 1033 5800
subst 5786 4027 0 5805 5969
subst 481 70 0 5970 5801
mp 388 1033 5971
intro 5972
mp 197 5967 5973
mp 122 1033 5974
intro 5975
gen 5976
mp 315 1033 5977
intro 5978
dne 5979
intro 5980
intro 5981
gen 5982
gen 5983
mp 566 5916 5984
intro 5985
* 17 51
+ 5987 1
= 5988 69
imp 5989 89
all 5990
imp 5991 89
= 25 5987
imp 5993 89
all 5994
imp 5995 89
* 117 51
= 118 5997
imp 5998 89
all 5999
imp 6000 89
+ 5997 1
= 6002 5
imp 6003 89
all 6004
imp 6005 89
imp 6006 126
imp 6001 6007
* 5 51
spec 5426 6009 5427
spec 6008 59 6010
= 5 6009
imp 481 126
spec 115 5 1033
spec 6013 6009 6014
= 1 5987
spec 53 5 1033
refl 6009
law 6018
subst 6016 6009 5 6017 6019
mp 6012 6015 6020
mp 5996 6011 6021
= 25 17
imp 6023 89
all 6024
imp 6025 89
= 6002 153
imp 6027 89
all 6028
imp 6029 89
imp 347 6030
imp 5480 6031
= 152 320
imp 6033 89
all 6034
imp 6035 89
imp 113 6036
imp 5484 6037
all 6038
= 1567 117
imp 6040 89
all 6041
imp 6042 89
+ 2768 1
= 6044 153
imp 6045 89
all 6046
imp 6047 89
imp 113 6048
imp 6043 6049
all 6050
all 6051
spec 162 5 1033
spec 6052 5 6053
spec 6039 51 6054
spec 6032 1 6055
spec 97 5 1033
mp 6026 6056 6057
mp 347 6058 1033
mp 5992 6022 6059
intro 6060
gen 6061
gen 6062
mp 562 5986 6063
intro 6064
= 373 132
imp 6066 89
imp 372 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 347 6075
spec 385 5 1033
spec 6076 1 6077
mp 347 6078 5959
imp 506 89
all 6080
imp 6081 89
imp 3695 1917
= 3701 439
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 397 6088
imp 6089 89
imp 3700 6090
imp 6091 89
imp 6083 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
spec 6095 1 1033
imp 403 6094
imp 698 3534
= 722 734
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 474 6105
imp 6106 89
imp 704 6107
imp 6108 89
imp 6100 6109
imp 6110 89
imp 479 6111
all 6112
= 373 734
imp 6114 89
imp 372 6115
imp 6116 89
= 1 734
imp 387 6118
= 495 1419
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 372 6124
imp 6125 89
imp 393 6126
imp 6127 89
imp 6119 6128
imp 6129 89
imp 6117 6130
all 6131
all 6132
spec 549 117 1033
spec 6133 17 6134
spec 6113 5 6135
spec 6099 1 6136
mp 377 6137 1033
mp 506 6098 6138
intro 6139
mp 6097 1033 6140
intro 6141
gen 6142
mp 379 1033 6143
intro 6144
dne 6145
mp 6082 1033 6146
intro 6147
gen 6148
mp 382 6079 6149
intro 6150
dne 6151
mp 553 1033 6152
intro 6153
= 5 5
imp 196 6155
+ 59 17
= 6157 17
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 191 6162
imp 6163 89
imp 347 6164
imp 6165 89
imp 6156 6166
imp 6167 89
spec 551 5 1033
intro 4662
mp 6156 1033 6170
spec 3370 1 3371
mp 347 6172 1033
mp 3368 6173 5613
intro 6174
dne 6175
intro 6176
mp 6165 6171 6177
intro 6178
mp 6168 6169 6179
intro 6180
mp 553 1033 6181
intro 6182
mp 197 6154 6183
intro 6184
dne 6185
gen 6186
gen 6187
mp 555 6065 6188
intro 6189
spec 3370 17 3371
= 224 173
imp 6192 89
all 6193
imp 6194 89
imp 191 347
imp 6195 6196
spec 3586 198 3587
spec 6197 17 6198
spec 3594 1 3595
mp 102 6200 5954
mp 228 6199 6201
mp 372 1033 1033
intro 6203
intro 6204
mp 376 1033 6205
intro 6206
dne 6207
mp 372 6202 6208
mp 393 6191 6209
refl 17
law 6211
subst 493 17 0 1033 6212
mp 4291 6210 6213
intro 6214
dne 6215
intro 6216
mp 494 1033 6217
mp 372 1033 6208
spec 497 5 1033
mp 374 1033 1033
intro 6221
intro 6222
mp 376 1033 6223
intro 6224
dne 6225
mp 374 6220 6226
intro 6227
mp 499 6219 6228
intro 6229
intro 6230
mp 503 6218 6231
intro 6232
intro 6233
gen 6234
gen 6235
gen 6236
gen 6237
mp 550 6190 6238
intro 6239
= 5917 132
imp 6241 89
imp 397 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 393 6247
imp 6248 89
imp 3676 6249
imp 6250 89
imp 6251 89
all 6252
= 373 439
imp 6254 89
imp 372 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 420 6260
imp 6261 89
imp 416 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
spec 428 17 1033
spec 6267 5 6268
= 321 3659
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
spec 6274 1 1033
+ 117 4027
= 4745 6278
spec 536 0 1033
= 304 1
+ 153 17
= 6282 1
+ 132 5776
= 1 6284
= 6284 1
= 6284 133
refl 6278
law 6288
subst 6287 4027 0 5805 6289
subst 6286 4693 117 4695 6290
subst 6285 6278 117 6291 6289
= 152 439
imp 6293 89
imp 474 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 3700 6299
imp 6300 89
imp 3995 6301
imp 6302 89
imp 6094 6241
imp 6303 6304
imp 698 388
= 6044 734
imp 6307 89
imp 3831 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 704 6313
imp 6314 89
imp 6306 6315
imp 6316 89
imp 6111 476
imp 6317 6318
all 6319
= 399 1419
imp 6321 89
imp 397 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 393 6327
imp 6328 89
imp 389 6329
imp 6330 89
imp 6130 6114
imp 6331 6332
all 6333
all 6334
spec 518 117 1033
spec 6335 17 6336
spec 6320 1 6337
spec 6305 5 6338
mp 6251 6339 1033
mp 770 6340 1033
subst 6283 117 6278 6292 6341
+ 2255 5
= 1 6282
= 6282 42
refl 522
law 6346
subst 6345 70 2255 2284 6347
subst 6344 522 6343 6348 6347
+ 5 2255
spec 15 5 1033
spec 5282 2255 6351
= 304 25
refl 4745
law 6354
subst 6353 70 2255 2284 6355
subst 6281 6350 6343 6352 6356
subst 6281 6343 522 6349 6357
subst 6281 522 6278 6342 6358
mp 6279 6280 6359
intro 6360
mp 538 6277 6361
intro 6362
mp 6276 1033 6363
intro 6364
gen 6365
mp 6253 6269 6366
intro 6367
dne 6368
intro 6369
gen 6370
gen 6371
gen 6372
mp 545 6240 6373
intro 6374
imp 3695 387
+ 465 1
= 6377 439
imp 6378 89
imp 474 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 3700 6384
imp 6385 89
imp 6376 6386
imp 6387 89
imp 6094 403
imp 6388 6389
imp 3700 6390
imp 6111 479
imp 6317 6392
imp 704 6393
all 6394
imp 6130 6117
imp 6331 6396
imp 393 6397
all 6398
all 6399
spec 512 117 1033
spec 6400 17 6401
spec 6395 5 6402
spec 6391 1 6403
mp 393 6404 4298
mp 410 6405 1033
mp 506 6406 1033
mp 376 6407 6223
intro 6408
dne 6409
mp 374 1033 6410
intro 6411
+ 398 5
= 6413 1
spec 3 1 1033
= 6413 13
= 398 1
= 398 2255
refl 69
law 6419
subst 6418 17 0 1033 6420
subst 6417 681 0 4697 6421
refl 373
law 6423
subst 6416 69 0 6422 6424
subst 6414 2 1 6415 6425
subst 6414 1 117 4309 6426
mp 374 1033 6427
intro 6428
mp 4053 6412 6429
intro 6430
dne 6431
intro 6432
intro 6433
gen 6434
gen 6435
gen 6436
gen 6437
mp 519 6375 6438
intro 6439
mp 407 1033 1033
intro 6441
intro 6442
mp 409 1033 6443
intro 6444
dne 6445
mp 393 6446 1033
= 6413 132
imp 6448 89
imp 3457 6449
imp 6450 89
+ 2500 1
= 6452 734
imp 6453 89
imp 3831 6454
imp 6455 89
= 5 17
imp 6457 89
imp 5605 6458
+ 465 5
= 6460 439
imp 6461 89
imp 708 6462
imp 6463 89
+ 2500 17
= 6465 734
imp 6466 89
imp 4343 6467
imp 6468 89
imp 4091 4142
imp 6469 6470
= 438 1419
imp 6472 89
all 6473
imp 6474 89
* 734 439
+ 6476 117
= 6477 1419
imp 6478 89
imp 6475 6479
imp 6480 89
= 439 5
imp 6482 5606
imp 6483 89
imp 4113 6484
imp 6481 6485
all 6486
* 1419 734
+ 6488 17
= 6489 2700
imp 6490 89
imp 4124 6491
imp 6492 89
= 734 5
imp 6494 482
imp 6495 89
imp 4139 6496
imp 6493 6497
all 6498
all 6499
spec 4170 117 4187
spec 6500 5 6501
spec 6487 1 6502
spec 6471 17 6503
mp 6464 6504 1033
mp 4065 6505 1033
mp 6457 1033 1033
intro 6507
intro 6508
mp 6459 6506 6509
intro 6510
dne 6511
subst 6456 5 17 6512 1033
intro 6513
mp 4065 6514 4203
mp 470 1033 6515
intro 6516
gen 6517
mp 4058 1033 6518
intro 6519
dne 6520
intro 6521
mp 4059 6522 4217
intro 6523
mp 3457 6524 4225
intro 6525
mp 3700 4238 1033
mp 4062 6526 6527
intro 6528
mp 400 1033 1033
intro 6530
intro 6531
mp 402 1033 6532
intro 6533
dne 6534
mp 400 6529 6535
intro 6536
mp 397 1033 1033
intro 6538
intro 6539
mp 402 1033 6540
intro 6541
dne 6542
mp 397 6537 6543
intro 6544
mp 403 6545 1033
mp 6451 1033 6546
intro 6547
gen 6548
mp 405 6447 6549
intro 6550
dne 6551
intro 6552
intro 6553
intro 6554
gen 6555
gen 6556
gen 6557
gen 6558
mp 513 6440 6559
intro 6560
= 439 198
imp 6562 89
all 6563
spec 348 132 1033
spec 3583 132 3588
mp 3573 6566 3598
intro 4201
intro 6568
mp 469 1033 6569
intro 6570
dne 6571
mp 464 6567 6572
mp 704 6565 6573
= 132 17
imp 480 89
imp 6575 6576
imp 6577 89
= 438 6
imp 6579 89
all 6580
imp 6581 89
* 198 132
+ 6583 117
= 6584 734
imp 6585 89
imp 6582 6586
imp 6587 89
* 198 17
+ 6589 5
= 6590 734
imp 6591 89
imp 178 6592
imp 6593 89
= 118 439
imp 6595 89
all 6596
imp 6597 89
= 4847 5
imp 6599 89
all 6600
imp 6601 89
= 8 734
imp 6603 89
all 6604
imp 6605 89
imp 6606 4114
imp 6602 6607
spec 219 132 1033
spec 6608 17 6609
= 460 173
imp 6611 89
all 6612
imp 6613 89
* 6 117
+ 6615 17
= 6616 1419
+ 58 132
= 6618 1419
= 8 132
imp 6620 89
all 6621
imp 6622 89
imp 6619 6623
imp 6617 6624
imp 6614 6625
= 438 350
imp 6627 89
all 6628
imp 6629 89
* 173 5
+ 6631 117
= 6632 2700
* 173 1
+ 6634 439
= 6635 2700
imp 6636 209
imp 6633 6637
imp 6630 6638
all 6639
= 4077 437
imp 6641 89
all 6642
imp 6643 89
* 350 5
+ 6645 132
= 6646 2731
+ 355 17
= 6648 2731
imp 6649 209
imp 6647 6650
imp 6644 6651
all 6652
all 6653
= 446 4171
= 449 4171
imp 6656 209
imp 6655 6657
imp 444 6658
all 6659
all 6660
all 6661
v n11
= 446 6663
= 449 6663
imp 6665 209
imp 6664 6666
imp 444 6667
all 6668
all 6669
all 6670
all 6671
spec 458 734 1033
spec 6672 1 6673
spec 6662 5 6674
spec 6654 117 6675
spec 6640 17 6676
spec 6626 132 6677
mp 178 6678 1033
mp 6591 6679 1033
mp 6585 6680 1033
mp 6043 6610 6681
= 4077 173
imp 6683 89
all 6684
imp 6685 89
* 6 439
+ 6687 132
= 6688 1419
+ 58 17
= 6690 1419
imp 6691 6606
imp 6689 6692
imp 6686 6693
= 4099 350
imp 6695 89
all 6696
imp 6697 89
+ 6631 439
= 6699 2700
+ 6634 117
= 6701 2700
imp 6702 209
imp 6700 6703
imp 6698 6704
all 6705
s 1419
+ 6707 1
= 6708 437
imp 6709 89
all 6710
imp 6711 89
+ 6645 734
= 6713 2731
imp 6714 6650
imp 6712 6715
all 6716
all 6717
spec 6662 117 6674
spec 6718 5 6719
spec 6706 132 6720
spec 6694 17 6721
mp 6582 6722 1033
mp 6585 6723 1033
mp 6591 6724 1033
mp 6598 6682 6725
mp 6575 1033 6726
+ 6583 5
= 6584 6728
= 1476 42
imp 6730 6575
= 1568 13
imp 6732 6482
all 6733
spec 46 117 1033
spec 6734 5 6735
spec 6731 6583 6736
= 6688 1
= 1419 1
= 6616 6690
refl 132
law 6741
subst 3534 132 17 6726 6742
refl 6590
law 6744
subst 6740 17 132 6743 6745
= 1 6616
subst 6747 6590 734 1033 6745
subst 6739 6590 6728 6746 6748
subst 6738 734 6728 6749 1033
mp 6729 6737 6750
mp 480 6727 6751
intro 6752
intro 6753
mp 6591 1033 1033
intro 6755
intro 6756
mp 6593 1033 6757
intro 6758
dne 6759
mp 6591 6754 6760
intro 6761
mp 178 1033 1033
intro 6763
intro 6764
mp 6593 1033 6765
intro 6766
dne 6767
mp 178 6762 6768
intro 6769
+ 2281 17
= 6771 1419
imp 6772 89
imp 5268 6773
imp 6774 89
subst 6775 439 198 1033 1033
mp 6594 6770 6776
intro 6777
mp 6585 1033 1033
intro 6779
intro 6780
mp 6587 1033 6781
intro 6782
dne 6783
mp 6585 6778 6784
intro 6785
mp 6582 1033 1033
intro 6787
intro 6788
mp 6587 1033 6789
intro 6790
dne 6791
mp 6582 6786 6792
intro 6793
= 4077 5
imp 6795 89
all 6796
imp 6797 89
+ 1448 132
= 6799 1419
imp 6800 89
imp 6798 6801
imp 6802 89
subst 6803 439 198 1033 1033
mp 6588 6794 6804
mp 6578 1033 6805
intro 6806
gen 6807
mp 6564 6574 6808
intro 6809
dne 6810
intro 6811
intro 6812
gen 6813
gen 6814
gen 6815
gen 6816
gen 6817
gen 6818
mp 492 6561 6819
intro 6820
* 440 17
+ 6822 132
s 6823
+ 6824 1
= 6825 6823
imp 6826 89
all 6827
imp 6828 89
spec 186 446 1033
* 440 5
+ 6831 117
+ 6832 1
= 6833 6823
imp 6834 89
all 6835
imp 6836 89
= 6825 6832
imp 6838 89
all 6839
imp 6840 89
* 4098 117
+ 6842 439
s 6843
+ 6844 1
* 4098 17
+ 6846 132
= 6845 6847
imp 6848 89
all 6849
imp 6850 89
+ 6847 1
= 6852 5
imp 6853 89
all 6854
imp 6855 89
= 6845 5
imp 6857 89
all 6858
imp 6859 89
imp 6856 6860
imp 6851 6861
* 6707 132
+ 6863 734
s 6864
+ 6865 1
= 6866 17
imp 6867 89
all 6868
imp 6869 89
= 6866 5
imp 6871 89
all 6872
imp 6873 89
imp 113 6874
imp 6870 6875
all 6876
s 446
spec 130 6878 1033
spec 6877 449 6879
spec 6862 446 6880
+ 6822 440
+ 6882 1
= 6883 6832
imp 6884 89
all 6885
imp 6886 89
= 6825 6882
imp 6888 89
all 6889
imp 6890 89
+ 6842 4098
= 6845 6892
imp 6893 89
all 6894
imp 6895 89
+ 6892 1
= 6897 5
imp 6898 89
all 6899
imp 6900 89
imp 6901 6860
imp 6896 6902
+ 445 437
spec 6877 6904 6879
spec 6903 449 6905
+ 6822 437
+ 6907 1
= 6908 6882
imp 6909 89
all 6910
imp 6911 89
= 6825 6907
imp 6913 89
all 6914
imp 6915 89
+ 6842 440
= 6845 6917
imp 6918 89
all 6919
imp 6920 89
+ 6917 1
= 6922 5
imp 6923 89
all 6924
imp 6925 89
imp 6926 6860
imp 6921 6927
+ 445 350
spec 6877 6929 6879
spec 6928 6904 6930
= 6878 6929
= 6824 1
imp 6933 6860
spec 115 6878 1033
spec 6934 6929 6935
= 1 6907
addS 445 117
law 6938
refl 6929
law 6940
subst 6937 6929 6878 6939 6941
mp 6932 6936 6942
mp 6916 6931 6943
+ 6822 1
= 6945 6822
imp 6946 89
all 6947
imp 6948 89
+ 6842 1
= 6950 6842
imp 6951 89
all 6952
imp 6953 89
+ 6842 5
= 6922 6955
imp 6956 89
all 6957
imp 6958 89
imp 6798 6959
imp 6954 6960
+ 6863 1
= 6962 6863
imp 6963 89
all 6964
imp 6965 89
+ 6863 17
+ 6967 1
+ 6863 5
= 6968 6969
imp 6970 89
all 6971
imp 6972 89
imp 113 6973
imp 6966 6974
all 6975
s 2700
* 6977 439
+ 6978 1
= 6979 117
imp 6980 89
all 6981
imp 6982 89
+ 6978 17
+ 6984 1
= 6985 140
imp 6986 89
all 6987
imp 6988 89
imp 113 6989
imp 6983 6990
all 6991
all 6992
spec 149 445 1033
spec 6993 445 6994
spec 6976 350 6995
spec 6961 437 6996
spec 97 445 1033
mp 6949 6997 6998
mp 444 6999 1033
mp 6912 6944 7000
mp 6891 6906 7001
+ 6831 1
= 7003 6832
imp 7004 89
all 7005
imp 7006 89
= 6883 6831
imp 7008 89
all 7009
imp 7010 89
= 6897 6846
imp 7012 89
all 7013
imp 7014 89
+ 6846 1
= 7016 5
imp 7017 89
all 7018
imp 7019 89
imp 7020 6901
imp 7015 7021
+ 6863 6707
+ 7023 1
= 7024 17
imp 7025 89
all 7026
imp 7027 89
= 7024 5
imp 7029 89
all 7030
imp 7031 89
imp 113 7032
imp 7028 7033
all 7034
spec 130 6904 1033
spec 7035 448 7036
spec 7022 449 7037
* 440 173
+ 7039 1
= 7040 6831
imp 7041 89
all 7042
imp 7043 89
= 6883 7039
imp 7045 89
all 7046
imp 7047 89
* 4098 350
= 6897 7049
imp 7050 89
all 7051
imp 7052 89
+ 7049 1
= 7054 5
imp 7055 89
all 7056
imp 7057 89
imp 7058 6901
imp 7053 7059
* 437 6
spec 7035 7061 7036
spec 7060 448 7062
= 6904 7061
= 6882 1
imp 7065 6901
spec 115 6904 1033
spec 7066 7061 7067
= 1 7039
mulS 437 5
law 7070
refl 7061
law 7072
subst 7069 7061 6904 7071 7073
mp 7064 7068 7074
mp 7048 7063 7075
= 4077 440
imp 7077 89
all 7078
imp 7079 89
= 4099 4098
imp 7081 89
all 7082
imp 7083 89
* 4098 5
= 7054 7085
imp 7086 89
all 7087
imp 7088 89
imp 5268 7089
imp 7084 7090
= 6708 6707
imp 7092 89
all 7093
imp 7094 89
* 6707 17
+ 7096 1
* 6707 5
= 7097 7098
imp 7099 89
all 7100
imp 7101 89
imp 113 7102
imp 7095 7103
all 7104
+ 6977 1
= 7106 117
imp 7107 89
all 7108
imp 7109 89
* 6977 17
+ 7111 1
= 7112 153
imp 7113 89
all 7114
imp 7115 89
imp 113 7116
imp 7110 7117
all 7118
all 7119
spec 162 437 1033
spec 7120 437 7121
spec 7105 6 7122
spec 7091 1 7123
spec 97 437 1033
mp 7080 7124 7125
mp 191 7126 1033
mp 7044 7076 7127
mp 7011 7038 7128
= 449 449
spec 7005 17 1033
refl 449
law 7132
mp 7130 7131 7133
intro 7134
mp 7007 7129 7135
mp 6887 7002 7136
mp 6841 6881 7137
= 449 446
= 6832 1
imp 7140 6856
spec 115 449 1033
spec 7141 446 7142
= 1 6823
refl 446
law 7145
subst 7144 446 439 1033 7146
subst 7140 439 446 7147 1033
mp 7139 7143 7148
mp 6837 7138 7149
mp 6829 6830 7150
intro 7151
imp 209 89
spec 435 1 1033
spec 434 5 7154
mp 7153 7155 1033
mp 191 7152 7156
intro 7157
dne 7158
intro 7159
intro 7160
intro 7161
gen 7162
gen 7163
gen 7164
gen 7165
gen 7166
gen 7167
mp 459 6821 7168
intro 7169
imp 232 89
spec 215 1 1033
spec 214 5 7172
imp 5393 5233
spec 211 5 1033
spec 7174 1 7175
mp 205 7176 1033
mp 209 7173 7177
spec 6013 1 6014
subst 232 1 5 1033 3392
mp 109 7179 7180
mp 113 1033 7181
intro 7182
mp 7171 7178 7183
intro 7184
gen 7185
gen 7186
mp 436 7170 7187
intro 7188
imp 6253 89
imp 479 89
all 7191
imp 7192 89
imp 3700 7193
imp 7194 89
imp 3696 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
spec 7198 5 1033
imp 403 6388
imp 479 6317
all 7203
imp 6117 6331
all 7205
all 7206
spec 414 117 1033
spec 7207 17 7208
spec 7204 5 7209
spec 7202 1 7210
mp 377 7211 1033
mp 410 7201 7212
intro 7213
mp 7200 1033 7214
intro 7215
gen 7216
mp 379 1033 7217
intro 7218
dne 7219
mp 7190 1033 7220
intro 7221
gen 7222
mp 382 6079 7223
intro 7224
dne 7225
mp 427 1033 7226
intro 7227
imp 196 3968
+ 4023 1
= 7230 17
imp 7231 89
imp 433 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 347 7237
imp 7238 89
imp 7229 7239
imp 7240 89
spec 425 0 1033
mp 7229 1033 4020
mp 7238 7243 6177
intro 7244
mp 7241 7242 7245
intro 7246
mp 427 1033 7247
intro 7248
mp 197 7228 7249
intro 7250
dne 7251
gen 7252
gen 7253
mp 429 7189 7254
intro 7255
mp 389 1033 6217
spec 404 1 1033
mp 377 7258 1033
intro 7259
intro 7260
mp 407 7257 7261
intro 7262
intro 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 415 7256 7268
intro 7269
spec 348 1 1033
mp 347 7271 1033
imp 6247 89
all 7273
imp 7274 89
imp 6260 89
all 7276
imp 7277 89
subst 520 5 198 1033 4662
= 7 173
imp 7280 89
all 7281
imp 7282 89
+ 6634 5
= 7284 132
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 89
all 7292
spec 367 1 1033
spec 366 17 7294
= 7 437
imp 7296 89
all 7297
imp 7298 89
+ 6645 1
= 7300 439
imp 7301 89
imp 7299 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
= 7 440
imp 7311 89
all 7312
imp 7313 89
+ 445 1
= 7315 734
imp 7316 89
imp 7314 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
spec 7323 1 1033
= 174 350
imp 7327 89
all 7328
imp 7329 89
imp 7330 7286
imp 7331 89
spec 7305 5 1033
mp 7330 1033 1033
mp 7285 7334 1033
intro 7335
mp 7332 7333 7336
intro 7337
mp 7307 7326 7338
intro 7339
mp 7325 1033 7340
intro 7341
gen 7342
mp 7287 1033 7343
intro 7344
dne 7345
intro 7346
mp 7288 1033 1033
intro 7348
intro 7349
mp 7290 1033 7350
intro 7351
dne 7352
mp 7288 7347 7353
intro 7354
mp 7283 1033 1033
intro 7356
intro 7357
mp 7290 1033 7358
intro 7359
dne 7360
mp 7283 7355 7361
intro 7362
mp 7291 7363 1033
mp 7310 1033 7364
intro 7365
gen 7366
mp 7293 7295 7367
intro 7368
dne 7369
subst 7278 198 5 7279 7370
mp 7275 1033 7371
intro 7372
gen 7373
mp 201 7272 7374
intro 7375
dne 7376
intro 7377
gen 7378
gen 7379
mp 386 7270 7380
intro 7381
= 356 173
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 354 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 366 7392
all 7393
= 7284 0
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7283 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
ind 366
+ 58 0
= 7406 0
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 228 7411
imp 7412 89
spec 7402 0 1033
spec 228 1 1033
mp 228 1033 7415
* 198 0
+ 7417 0
= 7418 0
spec 7408 0 1033
* 6 0
+ 7421 0
= 7422 1
mul0 198
law 7424
add0 7417
law 7426
subst 7423 7417 0 7425 7427
mp 7419 7420 7428
intro 7429
mp 7410 7416 7430
intro 7431
mp 7413 7414 7432
intro 7433
mp 7404 7405 7434
+ 448 5
= 7436 350
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7299 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
mp 360 1033 1033
intro 7447
intro 7448
mp 362 1033 7449
intro 7450
dne 7451
* 440 1
+ 7453 5
= 7454 437
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7314 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
= 6 350
imp 7465 89
s 173
+ 7467 1
= 7468 437
imp 7469 89
all 7470
imp 7471 89
+ 448 173
= 7473 350
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
spec 7462 6 1033
= 174 437
imp 7482 89
all 7483
imp 7484 89
= 173 1
imp 7486 89
s 350
+ 7488 1
= 7489 5
imp 7490 89
all 7491
imp 7492 89
imp 7487 7493
imp 5268 7494
spec 215 6 1033
spec 7495 350 7496
mp 7485 7497 1033
mp 7466 7498 1033
mp 7472 1033 7499
+ 355 6
= 7501 173
spec 7475 1 1033
+ 445 173
= 7504 1
s 356
+ 445 17
s 7507
= 7508 198
refl 7506
law 7510
subst 7509 356 17 1033 7511
addS 355 5
law 7513
subst 7505 7506 173 7512 7514
mp 7502 7503 7515
intro 7516
mp 7477 7500 7517
intro 7518
mp 7480 7481 7519
intro 7520
mp 7464 1033 7521
intro 7522
+ 448 0
= 7524 350
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 3577 7529
imp 7530 89
spec 7462 0 1033
spec 228 117 1033
mp 3577 1033 7533
* 350 198
+ 7535 0
= 7536 173
spec 7526 198 1033
+ 7061 0
= 7539 1
+ 355 350
= 6904 1
+ 64 1
+ 64 173
= 7543 7544
= 1 437
= 1 173
refl 6
law 7548
subst 7547 6 350 1033 7549
refl 350
law 7551
subst 7546 350 6 7550 7552
+ 58 6
refl 7554
law 7555
subst 7545 6 350 7553 7556
subst 7542 7501 173 7515 7557
mulS 350 1
law 7559
add0 7535
law 7561
subst 7540 7535 7541 7560 7562
subst 7540 7541 173 7558 7563
mp 7537 7538 7564
intro 7565
mp 7528 7534 7566
intro 7567
mp 7531 7532 7568
intro 7569
mp 7464 1033 7570
intro 7571
mp 7466 7523 7572
intro 7573
dne 7574
mp 7464 1033 7575
intro 7576
gen 7577
mp 359 7452 7578
intro 7579
dne 7580
intro 7581
mp 354 1033 1033
intro 7583
intro 7584
mp 362 1033 7585
intro 7586
dne 7587
mp 354 7582 7588
mp 7446 1033 7589
intro 7590
gen 7591
mp 365 1033 7592
intro 7593
dne 7594
intro 7595
gen 7596
mp 7394 7435 7597
gen 7598
mp 368 7382 7599
intro 7600
spec 203 1 1033
mp 197 7602 6175
intro 7603
gen 7604
mp 349 7601 7605
intro 7606
= 649 5301
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
= 1445 4361
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
spec 7619 1 1033
= 323 321
spec 7609 5 1033
+ 132 2768
= 1 7625
refl 321
law 7627
subst 7626 321 323 1033 7628
mp 7623 7624 7629
intro 7630
mp 7611 7622 7631
intro 7632
mp 7621 1033 7633
intro 7634
gen 7635
mp 326 1033 7636
intro 7637
dne 7638
mp 7614 1033 7639
intro 7640
gen 7641
mp 329 1033 7642
intro 7643
dne 7644
intro 7645
gen 7646
gen 7647
gen 7648
mp 343 7607 7649
intro 7650
= 322 117
imp 7652 89
all 7653
imp 7654 89
+ 117 151
= 322 7656
imp 7657 89
all 7658
imp 7659 89
= 322 151
imp 7661 89
all 7662
imp 7663 89
= 571 1486
imp 7665 89
all 7666
imp 7667 89
= 571 132
imp 7669 89
all 7670
imp 7671 89
imp 7668 7672
imp 5531 7673
= 737 18
imp 7675 89
all 7676
imp 7677 89
= 737 17
imp 7679 89
all 7680
imp 7681 89
imp 7678 7682
imp 5572 7683
all 7684
spec 302 117 1033
spec 7685 17 7686
spec 7674 153 7687
= 153 153
spec 7662 5 1033
refl 153
law 7691
mp 7689 7690 7692
intro 7693
mp 7664 7688 7694
= 281 304
spec 7658 1 1033
= 320 1
= 1 7656
refl 304
law 7700
subst 7699 304 305 1033 7701
+ 0 320
= 1 7703
= 7703 1
+ 0 2281
spec 3 2281 1033
= 7703 2
spec 3185 1 3186
refl 305
law 7710
subst 7708 281 2281 7709 7711
subst 7705 7706 2281 7707 7712
subst 7704 305 2281 7713 7711
subst 7698 2281 305 7714 7709
subst 7698 305 304 7702 7715
mp 7696 7697 7716
intro 7717
mp 7660 7695 7718
mp 7655 1033 7719
intro 7720
gen 7721
mp 308 1033 7722
intro 7723
dne 7724
mp 285 1033 7725
intro 7726
gen 7727
mp 311 1033 7728
intro 7729
dne 7730
intro 7731
gen 7732
gen 7733
mp 319 7651 7734
intro 7735
= 281 5330
imp 7737 89
all 7738
imp 7739 89
= 322 17
imp 7741 89
all 7742
imp 7743 89
= 322 18
imp 7745 89
all 7746
imp 7747 89
imp 7748 3939
imp 7744 7749
= 571 17
imp 7751 89
all 7752
imp 7753 89
= 571 18
imp 7755 89
all 7756
imp 7757 89
imp 7758 5531
imp 7754 7759
all 7760
spec 297 17 1033
spec 7761 1 7762
spec 7750 5 7763
mp 293 7764 1033
spec 5282 1 6351
subst 3939 8 13 7766 1033
mp 7740 7765 7767
intro 7768
intro 7769
gen 7770
gen 7771
gen 7772
mp 303 7736 7773
intro 7774
= 322 602
imp 7776 89
all 7777
= 571 117
imp 7779 89
all 7780
imp 7781 89
+ 1206 1
= 7783 132
imp 7784 89
all 7785
imp 7786 89
spec 92 132 1033
subst 5572 0 17 6213 7788
intro 7789
= 118 0
imp 7791 89
all 7792
imp 7793 89
spec 279 17 1033
+ 0 132
= 1483 7796
imp 7797 89
all 7798
imp 7799 89
+ 0 5
= 1487 7801
imp 7802 89
all 7803
imp 7804 89
= 133 0
imp 7806 89
all 7807
imp 7808 89
imp 7805 7809
+ 5500 1
= 7811 18
imp 7812 89
all 7813
imp 7814 89
imp 7815 5939
all 7816
spec 171 17 1033
spec 7817 0 7818
spec 7810 117 7819
= 7783 7796
imp 7821 89
all 7822
imp 7823 89
= 1483 1206
imp 7825 89
all 7826
imp 7827 89
= 5446 1231
imp 7829 89
all 7830
imp 7831 89
+ 1231 1
= 7833 5
imp 7834 89
all 7835
imp 7836 89
imp 7837 5458
imp 7832 7838
+ 0 117
spec 5473 602 5474
spec 7839 7840 7841
= 570 602
= 1454 1
imp 7844 5458
spec 115 570 1033
spec 7845 602 7846
= 1 1206
refl 602
law 7849
subst 7848 602 570 1506 7850
mp 7843 7847 7851
mp 7828 7842 7852
= 133 7796
imp 7854 89
all 7855
imp 7856 89
= 7833 439
imp 7858 89
all 7859
imp 7860 89
imp 5488 7837
imp 7861 7862
+ 734 439
+ 7864 1
= 7865 17
imp 7866 89
all 7867
imp 7868 89
= 7865 5
imp 7870 89
all 7871
imp 7872 89
imp 113 7873
imp 7869 7874
all 7875
spec 130 602 1033
spec 7876 117 7877
spec 7863 7840 7878
mp 7787 7879 1033
= 117 7840
imp 4092 5488
spec 115 117 1033
spec 7882 7840 7883
= 1 7796
spec 3 117 1033
refl 7840
law 7887
subst 7885 7840 117 7886 7888
mp 7881 7884 7889
mp 7857 7880 7890
mp 7824 7853 7891
mp 7800 7820 7892
mp 7794 7795 7893
mp 387 7790 7894
intro 7895
= 4087 132
imp 7897 89
all 7898
imp 7899 89
= 7783 568
imp 7901 89
all 7902
imp 7903 89
= 7833 1431
imp 7905 89
all 7906
imp 7907 89
+ 1431 1
= 7909 5
imp 7910 89
all 7911
imp 7912 89
imp 7913 7837
imp 7908 7914
spec 7876 322 7877
spec 7915 117 7916
= 602 322
= 1206 1
imp 7919 7837
spec 115 602 1033
spec 7920 322 7921
= 1 568
refl 322
law 7924
subst 7923 322 602 1033 7925
mp 7918 7922 7926
mp 7904 7917 7927
= 6044 132
imp 7929 89
all 7930
imp 7931 89
= 4087 2768
imp 7933 89
all 7934
imp 7935 89
= 7909 2587
imp 7937 89
all 7938
imp 7939 89
+ 2587 1
= 7941 5
imp 7942 89
all 7943
imp 7944 89
imp 7945 7913
imp 7940 7946
+ 1684 1
= 7948 17
imp 7949 89
all 7950
imp 7951 89
= 7948 5
imp 7953 89
all 7954
imp 7955 89
imp 113 7956
imp 7952 7957
all 7958
spec 130 322 1033
spec 7959 320 7960
spec 7947 117 7961
= 4847 734
imp 7963 89
all 7964
imp 7965 89
= 7909 735
imp 7967 89
all 7968
imp 7969 89
imp 113 7970
imp 7966 7971
= 5093 1419
imp 7973 89
all 7974
imp 7975 89
+ 2786 1
= 7977 1420
imp 7978 89
all 7979
imp 7980 89
imp 113 7981
imp 7976 7982
all 7983
= 5148 117
imp 7985 89
all 7986
imp 7987 89
+ 4804 1
= 7989 153
imp 7990 89
all 7991
imp 7992 89
imp 113 7993
imp 7988 7994
all 7995
all 7996
spec 162 132 1033
spec 7997 132 7998
spec 7984 1 7999
spec 7972 5 8000
spec 97 132 1033
mp 5498 8001 8002
mp 209 8003 7177
mp 7936 7962 8004
= 320 117
= 2768 1
imp 8007 7945
spec 115 320 1033
spec 8008 117 8009
mp 8006 8010 1033
mp 7932 8005 8011
mp 7900 7928 8012
mp 7787 7896 8013
mp 7782 1033 8014
intro 8015
= 737 132
imp 8017 89
all 8018
imp 8019 89
spec 8018 1 1033
= 5301 1206
= 1504 1476
= 735 132
imp 8023 8024
+ 1 2786
= 8026 13
= 2786 5
imp 8027 8028
all 8029
spec 46 571 1033
spec 8030 117 8031
spec 8025 132 8032
= 736 1
+ 2768 571
+ 2587 735
= 8036 1
* 439 25
* 734 140
= 8039 1
= 8039 737
refl 8038
law 8042
subst 8041 25 5 1033 8043
subst 8040 568 1206 1033 8044
= 1 8039
* 734 118
+ 2587 737
= 8047 8048
* 1419 8
+ 1420 1422
= 8050 8051
all 8052
spec 74 439 1033
spec 8053 17 8054
spec 8049 1 8055
subst 8046 8038 8035 8056 8043
subst 8037 8038 1206 8045 8057
= 736 1504
= 1 2587
refl 2768
law 8061
subst 8060 2768 132 1033 8062
refl 5301
law 8064
subst 8059 132 2768 8063 8065
subst 8034 8035 1206 8058 8066
mp 8022 8033 8067
mp 7779 8021 8068
intro 8069
mp 8020 1033 8070
intro 8071
gen 8072
mp 112 1033 8073
intro 8074
dne 8075
mp 7782 1033 8076
intro 8077
mp 205 8016 8078
intro 8079
dne 8080
mp 7782 1033 8081
intro 8082
gen 8083
mp 7778 1033 8084
intro 8085
dne 8086
mp 7744 1033 8087
intro 8088
gen 8089
mp 284 1033 8090
intro 8091
dne 8092
intro 8093
intro 8094
gen 8095
gen 8096
gen 8097
mp 298 7775 8098
intro 8099
spec 219 1 1033
spec 218 0 8101
mp 278 8102 1033
mp 102 8103 5954
intro 8104
gen 8105
mp 280 8100 8106
intro 8107
spec 1781 1 1033
subst 520 5 260 1033 4662
subst 2305 260 5 8110 2340
mp 265 8109 8111
intro 8112
mp 1783 1033 8113
intro 8114
gen 8115
mp 263 1033 8116
intro 8117
dne 8118
intro 8119
mp 269 1033 8120
spec 943 1 1033
= 1 960
subst 8123 242 5 1033 2338
subst 481 242 260 2340 8124
mp 261 8122 8125
intro 8126
mp 945 1033 8127
intro 8128
gen 8129
mp 267 1033 8130
intro 8131
dne 8132
intro 8133
mp 270 8121 8134
intro 8135
gen 8136
mp 274 8108 8137
intro 8138
= 8 51
imp 8140 89
all 8141
imp 8142 89
spec 218 51 8101
spec 222 1 1033
spec 221 51 8145
mp 251 1033 1033
intro 8147
intro 8148
mp 253 1033 8149
intro 8150
dne 8151
spec 228 51 1033
mp 237 8152 8153
mp 241 1033 1033
intro 8155
intro 8156
mp 249 8154 8157
intro 8158
dne 8159
mp 241 8146 8160
mp 8143 8144 8161
mp 347 8162 5959
intro 8163
intro 8164
gen 8165
gen 8166
mp 259 8139 8167
intro 8168
gen 6201
mp 229 8169 8170
intro 8171
+ 17 51
+ 8173 1
= 8174 1012
imp 8175 89
all 8176
imp 8177 89
= 1487 18
imp 8179 89
all 8180
imp 8181 89
imp 8182 5423
all 8183
spec 171 5 1033
spec 8184 1 8185
spec 169 51 8186
= 174 1012
imp 8188 89
all 8189
imp 8190 89
= 8174 173
imp 8192 89
all 8193
imp 8194 89
+ 117 51
+ 8196 1
= 8197 350
imp 8198 89
all 8199
imp 8200 89
= 8197 5
imp 8202 89
all 8203
imp 8204 89
imp 5268 8205
imp 8201 8206
+ 132 51
+ 8208 1
= 8209 17
imp 8210 89
all 8211
imp 8212 89
= 8209 5
imp 8214 89
all 8215
imp 8216 89
imp 113 8217
imp 8213 8218
all 8219
spec 130 1012 1033
spec 8220 6 8221
spec 8207 1032 8222
= 1012 6
= 8173 1
imp 8225 8205
spec 115 1012 1033
spec 8226 6 8227
spec 5282 51 6351
= 1 8173
s 5701
s 4682
= 8232 198
refl 8231
law 8234
subst 8233 5701 5 5704 8235
addS 5 0
law 8237
subst 8225 8231 6 8236 8238
refl 1012
law 8240
subst 8230 1012 6 8239 8241
subst 7486 1012 2327 8229 8242
subst 7547 6 2327 8243 7549
subst 8225 2327 6 8244 8229
mp 8224 8228 8245
mp 8195 8223 8246
= 7 1012
imp 8248 89
all 8249
imp 8250 89
imp 191 5268
imp 6614 8252
spec 5277 198 5278
spec 8253 1032 8254
mp 178 8255 1033
= 198 1032
= 6 1
imp 8258 191
spec 115 198 1033
spec 8259 1032 8260
= 1 1012
spec 15 1 1033
spec 14 51 8263
refl 1032
law 8265
subst 8262 1032 224 8264 8266
= 1012 1
s 2174
= 8231 198
add0 1
law 8271
refl 8269
law 8273
subst 8270 2174 1 8272 8274
addS 1 0
law 8276
subst 8268 8269 198 8275 8277
subst 8262 1032 198 8278 8266
subst 8258 1032 224 8264 8279
subst 8258 224 1032 8267 8280
mp 8257 8261 8281
mp 8251 8256 8282
mp 8191 8247 8283
mp 8178 8187 8284
intro 8285
gen 8286
gen 8287
mp 223 8172 8288
intro 8289
spec 5277 1 5278
spec 5332 5 8291
imp 482 5268
imp 126 8293
spec 215 5 1033
spec 8294 1 8295
mp 113 8296 1033
mp 192 8297 1033
mp 191 8292 8298
mp 209 8299 1033
mp 5357 5358 8300
intro 8301
dne 8302
intro 8303
intro 8304
gen 8305
gen 8306
mp 220 8290 8307
intro 8308
mp 197 7602 1033
= 438 117
imp 8311 89
all 8312
imp 8313 89
spec 8312 1 1033
+ 437 5
= 8316 1
= 1 138
refl 140
law 8319
subst 8318 140 17 1033 8320
subst 493 17 140 8321 6212
= 8316 133
+ 51 1536
+ 117 198
+ 132 6
= 1 8326
= 8326 1
+ 117 224
+ 132 2327
= 8330 1
+ 51 118
+ 51 1486
= 8333 224
spec 1477 1 1478
refl 8332
law 8336
subst 8334 118 1536 8335 8337
+ 132 224
+ 51 133
= 8339 8340
+ 439 8
+ 5 1567
= 8342 8343
all 8344
spec 34 117 1033
spec 8345 51 8346
spec 8341 1 8347
subst 8331 8332 8324 8338 8348
= 8326 133
refl 8325
law 8351
subst 8350 198 224 8280 8352
subst 8328 8329 8324 8349 8353
subst 8327 8325 8324 8354 8352
+ 51 117
+ 8356 1
+ 51 132
+ 8358 5
= 8359 1
+ 8358 1
= 8361 8340
+ 2327 1
+ 51 8
= 8363 8364
all 8365
spec 23 51 1033
spec 8366 117 8367
spec 8362 1 8368
subst 8360 8332 8324 8338 8369
= 8316 13
= 437 1
spec 1477 51 1478
= 1 8208
= 8208 1
s 4693
s 5736
= 8377 198
refl 8376
law 8379
subst 8378 4693 117 4695 8380
addS 117 0
law 8382
subst 8375 8376 350 8381 8383
refl 8196
law 8385
subst 8374 8196 350 8384 8386
subst 8372 8196 8356 8373 8387
refl 460
law 8389
subst 8371 350 8356 8388 8390
subst 8317 8357 8324 8370 8391
subst 8317 8324 8325 8355 8392
subst 8323 198 5 7279 8393
subst 8317 140 17 8322 8394
mp 3450 8315 8395
intro 8396
mp 8314 1033 8397
intro 8398
gen 8399
mp 201 8310 8400
intro 8401
dne 8402
mp 3453 1033 8403
intro 8404
= 117 118
subst 8406 0 1 5613 5619
subst 5605 25 5 1033 8407
mp 37 1033 8408
intro 8409
dne 8410
mp 3453 1033 8411
intro 8412
mp 197 8405 8413
intro 8414
dne 8415
mp 3453 1033 8416
intro 8417
gen 8418
mp 112 1033 8419
intro 8420
dne 8421
intro 8422
intro 8423
gen 8424
gen 8425
mp 216 8309 8426
intro 8427
imp 191 89
= 8 173
imp 8430 89
all 8431
imp 8432 89
imp 8429 8433
all 8434
imp 211 8435
all 8436
imp 102 89
imp 8438 278
all 8439
ind 211
mp 102 1033 5954
intro 8442
dne 8443
intro 8444
gen 8445
mp 8440 8441 8446
= 25 350
imp 8448 89
all 8449
imp 8450 89
= 8 437
imp 8452 89
all 8453
imp 8454 89
spec 180 1 1033
spec 179 17 8456
imp 5264 89
imp 8458 6623
spec 8459 1 1033
imp 5264 6582
spec 180 17 1033
spec 8461 1 8462
mp 126 8463 1033
subst 3581 198 5 7279 8464
mp 3453 1033 8465
intro 8466
mp 5393 8460 8467
mp 5233 8457 8468
subst 8455 198 5 7279 8469
mp 8451 1033 8470
intro 8471
gen 8472
mp 201 8310 8473
intro 8474
dne 8475
mp 8433 1033 8476
intro 8477
= 8 350
imp 8479 89
all 8480
imp 8481 89
spec 102 6 1033
subst 8482 0 1 5613 8483
mp 8433 1033 8484
intro 8485
mp 197 8478 8486
intro 8487
dne 8488
intro 8489
gen 8490
intro 8491
gen 8492
mp 8437 8447 8493
mp 212 8428 8494
intro 8495
= 198 0
imp 8497 89
= 6 198
imp 8499 89
all 8500
imp 8501 89
imp 8498 8502
imp 203 8503
all 8504
imp 3968 89
= 0 198
imp 8507 89
all 8508
imp 8509 89
imp 8506 8510
ind 203
mp 3968 1033 4019
intro 8513
dne 8514
intro 8515
mp 8511 8512 8516
= 198 198
spec 8500 1 1033
refl 198
law 8520
mp 8518 8519 8521
intro 8522
intro 8523
intro 8524
gen 8525
mp 8505 8517 8526
mp 204 8496 8527
intro 8528
mp 191 8292 1033
spec 115 1 1033
spec 114 5 8531
mp 232 8532 4663
mp 209 8530 8533
mp 5357 5358 8534
intro 8535
intro 8536
gen 8537
gen 8538
mp 195 8529 8539
intro 8540
nz 1
law 8542
+ 5 198
= 8544 5701
+ 1 6
= 8546 2174
= 6 0
imp 8547 8548
+ 1 173
= 8550 13
= 173 5
imp 8551 8552
all 8553
spec 46 198 1033
spec 8554 0 8555
spec 8549 5 8556
+ 17 6
= 8558 1
+ 173 5
= 8560 1
subst 8561 5 5701 5707 1033
+ 51 13
= 1 8560
+ 51 17
+ 8565 5
= 8566 1
+ 51 18
= 8568 224
refl 8364
law 8570
subst 8569 8 13 7766 8571
+ 8565 1
+ 51 25
= 8573 8574
spec 8366 5 8367
spec 8575 1 8576
subst 8567 8364 8563 8572 8577
= 8560 13
refl 7
law 8580
subst 8579 6 2327 8243 8581
subst 8561 8363 8563 8578 8582
subst 8564 7 8563 8583 8581
+ 5 224
+ 17 2327
= 8586 1
+ 17 224
= 8588 8574
+ 117 8
+ 5 118
= 8590 8591
all 8592
spec 34 5 1033
spec 8593 51 8594
spec 8589 1 8595
subst 8587 8364 8563 8572 8596
= 8558 25
refl 8544
law 8599
subst 8598 198 224 8280 8600
subst 8559 8585 8563 8597 8601
subst 8559 8563 7 8584 8602
subst 8559 7 5701 8562 8603
mp 8545 8557 8604
mp 8497 8543 8605
mp 89 1033 8606
intro 8607
gen 8608
mp 184 1033 8609
intro 8610
dne 8611
intro 8612
gen 8613
mp 187 8541 8614
intro 8615
spec 6612 1 1033
+ 350 5
= 8618 198
subst 520 5 25 5591 4662
= 8618 1
+ 51 42
s 25
s 140
= 1 8624
= 8624 1
+ 42 51
+ 629 51
= 8628 1
+ 1 8565
= 8585 8364
spec 34 1 1033
spec 33 51 8632
spec 8631 17 8633
+ 1 8173
+ 5 8196
= 8636 8
spec 4892 51 4893
refl 8635
law 8639
subst 8637 8173 8565 8638 8640
= 5359 8591
spec 23 1 1033
spec 22 17 8643
spec 8642 51 8644
subst 8629 8635 8630 8641 8645
subst 8629 8630 8622 8634 8646
s 42
= 1 8628
+ 42 0
s 8650
+ 629 0
s 8652
= 8653 198
add0 42
law 8655
refl 8651
law 8657
subst 8654 8650 42 8656 8658
addS 42 0
law 8660
subst 8629 8651 8648 8659 8661
refl 8627
law 8663
subst 8649 8627 8648 8662 8664
= 8624 198
refl 8623
law 8667
subst 8666 25 42 4894 8668
subst 8626 8648 8627 8665 8669
subst 8626 8627 8622 8647 8670
subst 8625 8623 8622 8671 8668
+ 8356 5
= 8673 1
+ 51 140
= 8675 224
refl 8574
law 8677
subst 8676 25 42 4894 8678
= 8357 8332
spec 8366 17 8367
spec 8680 1 8681
subst 8674 8574 8622 8679 8682
= 8618 13
= 350 1
= 1 8196
= 8196 1
= 8376 198
refl 8232
law 8689
subst 8688 4682 17 4684 8690
addS 17 0
law 8692
subst 8687 8232 173 8691 8693
refl 8173
law 8695
subst 8686 8173 173 8694 8696
subst 8685 8173 8565 8638 8697
refl 174
law 8699
subst 8684 173 8565 8698 8700
subst 8621 8573 8622 8683 8701
subst 8621 8622 8623 8672 8702
subst 8619 25 5 8620 8703
mp 175 8617 8704
intro 8705
mp 6614 1033 8706
intro 8707
gen 8708
mp 112 1033 8709
intro 8710
dne 8711
intro 8712
gen 8713
gen 8714
mp 181 8616 8715
intro 8716
spec 135 1 1033
+ 118 5
= 8719 18
= 1487 118
= 1486 117
imp 8721 8722
= 5499 8
= 1165 5
imp 8724 8725
all 8726
spec 40 118 1033
spec 8727 17 8728
spec 8723 5 8729
+ 1486 17
= 8731 1
+ 1 629
+ 138 5
= 1 8734
= 8734 1
+ 567 5
= 8737 1
+ 5 1536
spec 8593 1 8594
spec 32 117 8740
+ 17 1486
= 8742 25
refl 8591
law 8744
subst 8743 118 1536 8335 8745
+ 17 133
= 5368 8747
= 164 8590
all 8749
spec 23 5 1033
spec 8750 117 8751
spec 8748 1 8752
subst 8738 8591 8739 8746 8753
subst 8738 8739 8733 8741 8754
= 8734 13
refl 164
law 8757
subst 8756 140 629 5183 8758
subst 8736 5359 8733 8755 8759
subst 8735 164 8733 8760 8758
+ 1536 5
+ 5238 17
= 8763 1
+ 1 140
+ 5 138
= 8766 8
refl 8765
law 8768
subst 8767 140 629 5183 8769
+ 5238 1
= 8771 1465
spec 22 117 8643
spec 8772 5 8773
subst 8764 8765 8733 8770 8774
= 8731 42
refl 8719
law 8777
subst 8776 118 1536 8335 8778
subst 8732 8762 8733 8775 8779
subst 8732 8733 164 8761 8780
subst 8732 164 18 1033 8781
mp 8720 8730 8782
mp 119 8718 8783
intro 8784
mp 137 1033 8785
intro 8786
gen 8787
mp 167 1033 8788
intro 8789
dne 8790
intro 8791
gen 8792
gen 8793
gen 8794
mp 172 8717 8795
intro 8796
+ 888 1
= 8798 151
imp 8799 89
all 8800
imp 8801 89
+ 2671 1
= 8803 888
imp 8804 89
all 8805
imp 8806 89
+ 2259 322
+ 888 8808
= 8809 151
spec 8805 8808 1033
+ 863 64
+ 2671 8812
= 8813 2281
= 1 5512
refl 5500
law 8816
subst 8815 5500 132 1033 8817
subst 3534 132 5500 8818 6742
* 5512 5
+ 863 8820
+ 2671 8821
* 5512 1
= 8822 8823
= 1 1486
refl 118
law 8826
subst 8825 118 17 1033 8827
subst 493 17 118 8828 6212
= 8822 1
+ 2259 2882
+ 1448 8831
+ 64 8832
* 5500 118
* 5512 1486
= 1 8835
= 8835 1
* 5245 1536
+ 17 734
* 8839 5238
= 8840 1
+ 64 2259
+ 1448 2882
+ 8842 8843
+ 2392 863
+ 1455 2893
+ 8845 8846
= 8847 1
+ 2259 8843
+ 64 8849
+ 863 8846
+ 2392 8851
= 8852 2424
+ 863 1460
+ 863 1
+ 1455 8855
= 8854 8856
+ 2882 8
+ 5 3091
= 8858 8859
all 8860
spec 34 2259 1033
spec 8861 1448 8862
spec 8857 2882 8863
refl 8850
law 8865
subst 8853 8849 8832 8864 8866
+ 8845 1
+ 2392 8855
= 8868 8869
+ 865 5
+ 8871 1
+ 865 8
= 8872 8873
all 8874
spec 23 64 1033
spec 8875 2259 8876
spec 8870 8843 8877
subst 8848 8850 8833 8867 8878
* 5 1536
* 439 1536
+ 8880 8881
* 17 5238
* 734 5238
+ 8883 8884
= 8885 1
+ 8842 8881
+ 8845 8884
= 8888 8868
= 8884 1
+ 571 888
+ 735 2671
= 8892 1
+ 1448 888
+ 1455 2671
= 8895 1460
spec 1498 117 1499
refl 8894
law 8898
subst 8896 888 2882 8897 8899
+ 1 2671
= 8892 8901
refl 8891
law 8903
subst 8902 571 1448 1500 8904
subst 8893 8894 8843 8900 8905
* 734 8
+ 735 737
= 8907 8908
spec 8053 1 8054
spec 8909 117 8910
subst 8890 8891 8843 8906 8911
refl 8887
law 8913
subst 8889 8881 8843 8912 8914
+ 1 8884
= 8885 8916
= 8883 1
+ 59 2259
+ 69 863
+ 1 863
= 8920 8921
= 70 2255
spec 66 5 1033
spec 8923 1 8924
refl 8919
law 8926
subst 8922 59 64 8925 8927
all 2296
spec 74 5 1033
spec 8929 1 8930
spec 72 117 8931
subst 8918 8919 8842 8928 8932
refl 8882
law 8934
subst 8917 8880 8842 8933 8935
subst 8886 8887 8844 8915 8936
* 8839 1
+ 70 737
= 8938 8939
* 140 1
+ 281 59
= 8941 8942
all 8943
spec 80 5 1033
spec 8944 439 8945
spec 8940 1536 8946
subst 8841 8882 8844 8937 8947
subst 8841 8844 8833 8879 8948
* 5245 118
* 8839 1486
= 8951 8938
refl 8950
law 8953
subst 8952 118 1536 8335 8954
* 1 1486
= 8835 8956
spec 4964 5 4965
refl 8834
law 8959
subst 8957 5500 5245 8958 8960
subst 8837 8950 8838 8955 8961
subst 8837 8838 8833 8949 8962
subst 8836 8834 8833 8963 8960
+ 1448 2259
+ 64 8965
+ 2882 8966
+ 1455 863
+ 2392 8968
+ 2893 8969
= 8970 1
+ 2882 8965
+ 64 8972
+ 2893 8968
+ 2392 8974
= 8975 2424
= 8974 1
+ 2882 2259
+ 1448 8978
+ 2893 863
+ 1455 8980
= 8981 1460
+ 2893 1
+ 1 2893
= 8983 8984
spec 15 2882 1033
spec 8985 2259 8986
refl 8979
law 8988
subst 8982 8978 8831 8987 8989
+ 2893 1460
+ 1455 8983
= 8991 8992
* 439 1419
+ 8994 8
+ 8994 1
+ 5 8996
= 8995 8997
all 8998
spec 34 2882 1033
spec 8999 1448 9000
spec 8993 2259 9001
subst 8977 8979 8832 8990 9002
refl 8973
law 9004
subst 8976 8972 8832 9003 9005
+ 2893 2424
+ 2392 8983
= 9007 9008
spec 8999 64 9000
spec 9009 8965 9010
subst 8971 8973 8833 9006 9011
* 5500 1
+ 2259 9013
+ 2882 9014
+ 2893 8821
= 9016 8983
= 8821 1
+ 64 1448
+ 2259 9019
+ 2392 1455
+ 863 9021
= 9022 1
+ 2259 1448
+ 64 9024
+ 863 1455
+ 2392 9026
= 9027 2424
= 8855 8921
spec 15 2259 1033
spec 9029 1448 9030
refl 9025
law 9032
subst 9028 9024 8965 9031 9033
+ 863 2424
= 9035 8869
spec 8861 64 8862
spec 9036 1448 9037
subst 9023 9025 8966 9034 9038
= 8821 8855
= 8820 1
* 5245 1
* 8839 5
= 9043 1
+ 59 571
+ 69 735
= 9046 1
+ 64 571
+ 2392 735
= 9049 2424
refl 9048
law 9051
subst 9050 571 1448 1500 9052
= 9046 1504
refl 9045
law 9055
subst 9054 59 64 8925 9056
subst 9047 9048 9019 9053 9057
spec 8940 1 8946
subst 9044 9045 9019 9058 9059
= 8820 64
refl 9013
law 9062
subst 9061 5500 5245 8958 9063
subst 9041 9042 9019 9060 9064
refl 9014
law 9066
subst 9040 9013 9019 9065 9067
subst 9018 9020 8966 9039 9068
refl 9015
law 9070
subst 9017 9014 8966 9069 9071
+ 1 8821
= 8822 9073
+ 888 9014
refl 9075
law 9076
subst 9074 888 2882 8897 9077
subst 8830 9015 8967 9072 9078
subst 8830 8967 8833 9012 9079
subst 8830 8833 8834 8964 9080
subst 8824 118 17 8829 9081
subst 8814 5500 132 8819 9082
mp 8810 8811 9083
intro 9084
mp 8807 1033 9085
intro 9086
gen 9087
mp 121 1033 9088
intro 9089
dne 9090
mp 8802 1033 9091
intro 9092
gen 9093
mp 136 1033 9094
intro 9095
dne 9096
intro 9097
intro 9098
gen 9099
gen 9100
gen 9101
gen 9102
mp 163 8797 9103
intro 9104
+ 1408 1
= 9106 138
imp 9107 89
all 9108
imp 9109 89
+ 1418 1
= 9111 1408
imp 9112 89
all 9113
imp 9114 89
+ 1408 8
= 9116 138
spec 9113 8 1033
+ 1418 18
= 9119 1536
= 9119 5513
= 9119 1
+ 5 1601
+ 1 9123
+ 5500 118
+ 5512 1486
= 1 9126
= 9126 1
+ 5245 1536
+ 8839 5238
= 9130 1
+ 1 1601
+ 5 9132
spec 32 1601 8740
+ 439 1536
+ 5 9135
+ 734 5238
+ 17 9137
= 9138 25
= 9137 1
+ 1 1408
+ 5 1418
= 9142 8
spec 4964 117 4965
refl 9141
law 9145
subst 9143 1408 1601 9144 9146
+ 1419 8
+ 5 5093
= 9148 9149
all 9150
spec 34 439 1033
spec 9151 1 9152
spec 4849 117 9153
subst 9140 9141 9132 9147 9154
refl 9136
law 9156
subst 9139 9135 9132 9155 9157
+ 8839 1
+ 17 4847
= 9159 9160
spec 8750 439 8751
spec 9161 1536 9162
subst 9131 9136 9133 9158 9163
subst 9131 9133 9124 9134 9164
+ 5245 118
+ 8839 1486
= 9167 9159
refl 9166
law 9169
subst 9168 118 1536 8335 9170
+ 1 1486
= 9126 9172
refl 9125
law 9174
subst 9173 5500 5245 8958 9175
subst 9128 9166 9129 9171 9176
subst 9128 9129 9124 9165 9177
subst 9127 9125 9124 9178 9175
+ 1601 13
+ 5835 5330
= 9181 1
+ 1 5245
+ 117 9183
+ 5 8839
+ 132 9185
= 9186 1
+ 117 5245
+ 1 9188
+ 132 8839
+ 5 9190
= 9191 8
+ 132 25
= 9193 8747
spec 8345 5 8346
spec 9194 439 9195
refl 9189
law 9197
subst 9192 9188 9123 9196 9198
spec 8345 1 8346
spec 1466 5245 9200
subst 9187 9189 9124 9199 9201
+ 439 13
+ 117 9203
+ 734 5330
+ 132 9205
= 9206 133
= 9205 1
+ 1 5500
+ 5 5512
= 9210 8
refl 9209
law 9212
subst 9211 5500 5245 8958 9213
spec 4849 5 9153
subst 9208 9209 9183 9214 9215
refl 9204
law 9217
subst 9207 9203 9183 9216 9218
+ 5835 1
+ 132 4847
= 9220 9221
= 7811 8342
all 9223
spec 23 117 1033
spec 9224 439 9225
spec 9222 13 9226
subst 9182 9204 9184 9219 9227
subst 9182 9184 9124 9202 9228
+ 1601 8
+ 5835 18
= 9231 9220
refl 9230
law 9233
subst 9232 8 13 7766 9234
+ 1 18
= 9119 9236
refl 9116
law 9238
subst 9237 1408 1601 9144 9239
subst 9122 9230 9180 9235 9240
subst 9122 9180 9124 9229 9241
subst 9122 9124 9125 9179 9242
subst 9121 118 17 8829 9243
subst 9120 5500 132 8819 9244
mp 9117 9118 9245
intro 9246
mp 9115 1033 9247
intro 9248
gen 9249
mp 121 1033 9250
intro 9251
dne 9252
mp 9110 1033 9253
intro 9254
gen 9255
mp 136 1033 9256
intro 9257
dne 9258
intro 9259
intro 9260
gen 9261
gen 9262
gen 9263
gen 9264
mp 150 9105 9265
intro 9266
= 1464 17
spec 6041 8 1033
+ 439 18
= 9270 1
= 9270 13
= 1 1165
refl 1486
law 9274
subst 9273 1486 117 1033 9275
refl 117
law 9277
subst 1917 117 1486 9276 9278
+ 1 5238
+ 1165 5
= 1 9281
= 9281 1
+ 5380 5
= 9284 1
+ 5 1476
spec 32 132 8740
+ 17 5500
= 9288 25
spec 1569 1 1570
refl 1465
law 9291
subst 9289 133 1476 9290 9292
+ 17 1567
= 5381 9294
spec 8750 132 8751
spec 9295 1 9296
subst 9285 1465 9286 9293 9297
subst 9285 9286 9280 9287 9298
= 9281 13
spec 1569 5 1570
refl 1487
law 9302
subst 9300 1486 5238 9301 9303
subst 9283 8771 9280 9299 9304
subst 9282 1487 9280 9305 9303
+ 132 13
+ 439 5330
= 9308 1
+ 5 1165
= 9310 8
refl 9172
law 9312
subst 9311 1486 5238 9301 9313
spec 4850 1 4851
spec 8344 5 9315
subst 9309 9172 9280 9314 9316
= 9270 1567
refl 1464
law 9319
subst 9318 8 13 7766 9320
subst 9271 9307 9280 9317 9321
subst 9271 9280 1487 9306 9322
subst 9272 1486 117 9279 9323
subst 9271 118 17 8829 9324
mp 9268 9269 9325
intro 9326
mp 6043 1033 9327
intro 9328
gen 9329
mp 121 1033 9330
intro 9331
dne 9332
mp 5423 1033 9333
intro 9334
gen 9335
mp 121 1033 9336
intro 9337
dne 9338
intro 9339
intro 9340
gen 9341
gen 9342
gen 9343
mp 131 9267 9344
intro 9345
= 5701 1
spec 111 0 1033
= 4682 1
subst 9349 5 1 1033 5704
mp 9347 9348 9350
intro 9351
intro 9352
gen 9353
gen 9354
mp 116 9346 9355
intro 9356
= 1032 198
spec 105 51 1033
= 1 6
subst 9360 198 224 8280 8521
subst 8268 224 198 9361 8264
mp 9358 9359 9362
intro 9363
gen 9364
mp 108 9357 9365
intro 9366
spec 100 1 1033
mp 3 9368 6415
intro 9369
gen 9370
mp 103 9367 9371
intro 9372
= 2174 1
spec 95 0 1033
mp 9374 9375 8272
intro 9376
gen 9377
mp 98 9373 9378
intro 9379
* 1 0
= 9381 0
spec 90 0 1033
mul0 1
law 9384
mp 9382 9383 9385
intro 9386
gen 9387
mp 93 9380 9388
intro 9389
* 69 198
* 5 198
* 17 9392
= 9391 9393
imp 84 9394
all 9395
* 59 0
* 5 9381
= 9397 9398
ind 84
* 69 0
= 9401 1
= 4027 70
= 1 4023
refl 9381
law 9405
subst 9404 9381 0 9385 9406
refl 4023
law 9408
subst 9403 0 9381 9407 9409
= 1 4027
subst 9411 4023 0 4035 9409
subst 3368 4023 9398 9410 9412
mul0 59
law 9414
subst 9402 0 9398 9413 9415
mp 9399 9400 9416
* 398 6
= 9418 1
+ 82 69
* 398 5
+ 9421 398
= 9422 1
+ 83 69
* 117 69
+ 9425 398
= 9426 1
+ 59 5
* 17 9428
+ 69 17
* 117 9430
= 9431 281
* 17 6
= 1 9433
mulS 5 1
law 9435
refl 9392
law 9437
subst 9434 9392 9428 9436 9438
refl 9429
law 9440
subst 9432 9428 9392 9439 9441
= 1 9431
* 117 373
+ 9425 281
= 9444 9445
spec 2300 59 2301
spec 9446 5 9447
subst 9443 9429 9424 9448 9441
subst 9427 9429 9393 9442 9449
+ 1 398
= 9422 9451
refl 9420
law 9453
subst 9452 82 83 1033 9454
subst 9423 9424 9393 9450 9455
mulS 69 1
law 9457
subst 9419 9420 9393 9456 9458
intro 9459
gen 9460
mp 9396 9417 9461
gen 9462
gen 9463
mp 87 9390 9464
intro 9465
* 602 5
= 9467 1
* 1 18
* 5 602
= 9470 1
+ 2255 64
+ 2259 2392
= 9473 1
+ 70 64
+ 153 2392
= 9476 5917
spec 66 1 1033
spec 65 5 9478
refl 9475
law 9480
subst 9477 64 59 9479 9481
+ 1 2392
= 9473 9483
spec 65 17 9478
refl 9472
law 9486
subst 9484 2255 70 9485 9487
subst 9474 9475 77 9482 9488
* 5 118
+ 2259 59
= 9490 9491
spec 74 1 1033
spec 73 17 9493
spec 9492 5 9494
subst 9471 9472 77 9489 9495
* 602 1
* 1 602
= 9497 9498
spec 66 18 1033
spec 9499 1 9500
subst 9468 9469 77 9496 9501
gen 9502
gen 9503
gen 9504
mp 81 9466 9505
intro 9506
* 17 8544
* 17 198
+ 69 9509
= 9508 9510
imp 72 9511
all 9512
* 5 2174
+ 59 4023
= 9514 9515
ind 72
* 17 5701
= 9518 1
= 69 1
+ 59 0
+ 69 0
= 9522 373
refl 9521
law 9524
subst 9523 0 4023 9412 9525
= 1 9522
add0 59
law 9528
subst 9527 9521 59 9529 9525
subst 9520 9521 9515 9526 9530
= 9518 70
refl 9514
law 9533
subst 9532 2174 1 8272 9534
subst 9519 59 9515 9531 9535
mp 9516 9517 9536
* 117 8558
= 9538 1
* 17 9
s 18
* 117 9541
= 9542 1
+ 68 17
* 117 18
+ 9545 117
= 9546 1
+ 71 17
+ 398 153
+ 9549 117
= 9550 1
+ 70 17
+ 69 9552
+ 153 117
+ 398 9554
= 9555 399
* 117 6
= 1 9557
mulS 17 1
law 9559
refl 9509
law 9561
subst 9558 9509 9552 9560 9562
refl 9553
law 9564
subst 9556 9552 9509 9563 9565
+ 9549 1
+ 398 5917
= 9567 9568
+ 6460 1
+ 465 8
= 9570 9571
all 9572
spec 23 69 1033
spec 9573 70 9574
spec 9569 17 9575
subst 9551 9553 9510 9566 9576
= 9546 1536
refl 9544
law 9579
subst 9578 68 71 1033 9580
subst 9547 9548 9510 9577 9581
mulS 17 8
law 9583
subst 9543 9544 9510 9582 9584
= 9538 281
addS 5 1
law 9587
refl 9508
law 9589
subst 9586 8544 9 9588 9590
subst 9539 9540 9510 9585 9591
intro 9592
gen 9593
mp 9513 9537 9594
gen 9595
gen 9596
mp 75 9507 9597
intro 9598
* 198 5
= 9392 9600
imp 65 9601
all 9602
= 9381 48
ind 65
= 4023 1
= 1 681
refl 48
law 9608
subst 9607 48 0 4686 9609
subst 9606 0 48 9610 9385
mp 9604 9605 9611
= 9433 1
= 9430 1
+ 64 5
* 6 17
= 1 9616
spec 62 1 1033
spec 61 5 9618
refl 9600
law 9620
subst 9617 9600 9615 9619 9621
= 9430 42
refl 9428
law 9624
subst 9623 59 64 1033 9625
subst 9614 9615 9600 9622 9626
subst 9613 9428 9600 9627 9436
intro 9628
gen 9629
mp 9603 9612 9630
gen 9631
mp 67 9599 9632
intro 9633
* 6 198
+ 9392 198
= 9635 9636
imp 61 9637
all 9638
+ 9381 0
= 7417 9640
ind 61
= 7421 1
= 1 4024
add0 9381
law 9645
refl 9640
law 9647
subst 9644 9640 9381 9646 9648
subst 3368 9381 9640 9649 9407
subst 9643 0 9640 9650 7425
mp 9641 9642 9651
* 173 6
= 9653 1
+ 6631 173
= 9655 1
+ 60 6
+ 69 5
+ 9658 173
= 9659 1
+ 60 5
s 9661
+ 9658 17
s 9663
= 9664 1
+ 9428 1
s 9666
+ 9430 5
s 9668
= 9669 1
+ 9428 198
+ 9430 6
= 9672 8546
refl 9671
law 9674
subst 9673 9428 9392 9439 9675
= 1 9672
addS 9428 1
law 9678
subst 9677 9671 9667 9679 9675
subst 9670 9671 9636 9676 9680
= 9664 198
+ 9658 1
+ 373 5
= 9683 9684
+ 6413 1
+ 399 5
= 9686 9687
all 9688
spec 29 59 1033
spec 9689 1 9690
spec 9685 5 9691
refl 9662
law 9693
subst 9682 9661 9666 9692 9694
subst 9665 9667 9636 9681 9695
addS 60 5
law 9697
subst 9660 9662 9636 9696 9698
= 9655 8550
subst 9700 58 60 1033 7556
subst 9656 9657 9636 9699 9701
mulS 6 1
law 9703
subst 9654 7554 9636 9702 9704
intro 9705
gen 9706
mp 9639 9652 9707
gen 9708
mp 63 9634 9709
intro 9710
* 51 198
= 9712 198
imp 56 9713
all 9714
* 51 0
= 9716 0
ind 56
mul0 51
law 9719
mp 9717 9718 9720
* 51 6
= 9722 1
+ 55 51
+ 2310 51
= 9725 1
+ 55 0
s 9727
+ 2310 0
s 9729
= 9730 1
s 55
s 2310
= 9733 198
refl 9732
law 9735
subst 9734 55 1 1033 9736
= 9730 198
add0 55
law 9739
refl 9728
law 9741
subst 9738 9727 55 9740 9742
subst 9731 9732 198 9737 9743
addS 55 0
law 9745
subst 9726 9728 198 9744 9746
mulS 51 1
law 9748
subst 9723 9724 198 9747 9749
intro 9750
gen 9751
mp 9715 9721 9752
mp 57 9711 9753
intro 9754
= 6009 1
+ 9381 1
+ 4023 5
= 9758 1
= 9758 13
refl 9757
law 9761
subst 9760 9381 0 9385 9762
subst 9759 2 1 6415 9763
mulS 1 0
law 9765
subst 9756 9757 1 9764 9766
gen 9767
mp 54 9755 9768
intro 9769
* 0 198
= 9771 0
imp 49 9772
all 9773
* 0 0
= 9775 0
ind 49
mul0 0
law 9778
mp 9776 9777 9779
* 0 6
= 9781 1
+ 48 0
+ 681 0
= 9784 1
add0 48
law 9786
subst 9785 48 0 1033 9787
mulS 0 1
law 9789
subst 9782 9783 0 9788 9790
intro 9791
gen 9792
mp 9774 9780 9793
mp 50 9770 9794
intro 9795
= 118 25
imp 9797 4063
= 133 8
imp 9799 4140
all 9800
spec 40 17 1033
spec 9801 5 9802
spec 9798 1 9803
= 629 1
spec 14 5 8263
subst 9805 13 8 9806 1033
subst 5598 42 8 9807 4894
mp 36 9804 9808
intro 9809
gen 9810
gen 9811
gen 9812
mp 47 9796 9813
intro 9814
+ 17 198
= 9816 8544
imp 9817 37
imp 38 9818
all 9819
= 5701 2174
imp 9821 109
ind 38
subst 9349 2174 1 8272 1033
subst 481 5701 1 9824 5707
intro 9825
mp 9822 9823 9826
= 8623 9
inj 25 8
law 9829
+ 117 6
= 9831 1
subst 9832 8544 9 9588 1033
= 1 9831
addS 17 1
law 9835
refl 9816
law 9837
subst 9834 9816 8623 9836 9838
subst 8626 9816 9 9833 9839
mp 9828 9830 9840
mp 36 1033 9841
intro 9842
intro 9843
gen 9844
mp 9820 9827 9845
gen 9846
gen 9847
mp 41 9815 9848
intro 9849
+ 117 18
= 9851 1
+ 602 5
= 9853 1
+ 5330 1
+ 17 118
= 619 9856
spec 8750 17 8751
spec 9857 1 9858
= 9853 13
refl 19
law 9861
subst 9860 18 5330 5340 9862
subst 9854 9855 31 9859 9863
= 1 9853
+ 602 1
+ 117 25
= 9866 9867
spec 1489 5 1490
spec 9868 1 9869
subst 9865 19 20 9870 9862
subst 9852 19 31 9864 9871
gen 9872
gen 9873
gen 9874
mp 35 9850 9875
intro 9876
+ 17 13
+ 140 17
= 1 9879
spec 1489 1 1490
spec 8749 5 9881
refl 26
law 9883
subst 9880 26 9878 9882 9884
= 9851 118
refl 20
law 9887
subst 9886 8 13 7766 9888
subst 9852 9878 26 9885 9889
subst 9854 20 26 9890 9870
gen 9891
gen 9892
gen 9893
mp 30 9877 9894
intro 9895
+ 18 198
+ 17 8544
= 9897 9898
imp 21 9899
all 9900
+ 8 0
+ 5 2174
= 9902 9903
ind 21
+ 18 0
= 9906 1
= 18 25
= 1 5701
refl 2174
law 9910
subst 9909 2174 1 8272 9911
subst 9908 1 2174 9912 5709
add0 8
law 9914
subst 9907 8 9903 9913 9915
mp 9904 9905 9916
+ 602 6
= 9918 1
s 19
s 9853
= 9921 1
s 20
s 9851
= 9924 1
+ 17 9
+ 117 9541
= 9927 118
= 1 8558
subst 9929 8544 9 9588 8600
refl 9926
law 9931
subst 9928 9 8544 9930 9932
= 1 9927
addS 17 8
law 9935
subst 9934 9926 9923 9936 9932
subst 9925 9926 9898 9933 9937
= 9921 198
refl 9920
law 9940
subst 9939 19 20 1033 9941
subst 9922 9923 9898 9938 9942
addS 18 1
law 9944
subst 9919 9920 9898 9943 9945
intro 9946
gen 9947
mp 9901 9917 9948
gen 9949
gen 9950
mp 24 9896 9951
intro 9952
+ 198 5
= 8544 9954
imp 14 9955
all 9956
= 2174 2
ind 14
= 1 7801
refl 2
law 9961
subst 9960 2 1 6415 9962
subst 9347 1 2 9963 8272
mp 9958 9959 9964
= 9541 1
s 13
+ 6 17
= 1 9968
spec 11 1 1033
spec 10 5 9970
refl 9954
law 9972
subst 9969 9954 9967 9971 9973
= 9541 198
refl 9
law 9976
subst 9975 8 13 1033 9977
subst 9966 9967 9954 9974 9978
subst 8559 9 9954 9979 9588
intro 9980
gen 9981
mp 9957 9965 9982
gen 9983
mp 16 9953 9984
intro 9985
+ 6 198
s 8544
= 9987 9988
imp 10 9989
all 9990
+ 198 0
= 9992 8269
ind 10
+ 6 0
= 9995 1
subst 8499 1 2174 9912 8521
add0 198
law 9998
subst 9996 198 8269 9997 9999
mp 9993 9994 10000
+ 173 6
= 10002 1
s 7
s 8560
= 10005 1
s 9
s 9541
= 10008 198
refl 10007
law 10010
subst 10009 9 8544 9930 10011
= 10005 198
refl 10004
law 10014
subst 10013 7 9 1033 10015
subst 10006 10007 9988 10012 10016
addS 6 1
law 10018
subst 10003 10004 9988 10017 10019
intro 10020
gen 10021
mp 9991 10001 10022
gen 10023
mp 12 9986 10024
intro 10025
+ 0 198
= 10027 198
imp 3 10028
all 10029
= 4030 0
ind 3
mp 10031 10032 4032
+ 0 6
= 10034 1
s 2
s 7801
= 10037 198
refl 10036
law 10039
subst 10038 2 1 1033 10040
addS 0 1
law 10042
subst 10035 10036 198 10041 10043
intro 10044
gen 10045
mp 10030 10033 10046
mp 4 10026 10047"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * (n0 + (Nat.succ 0))) = (n1 + n1)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((n0 * (n0 + (Nat.succ 0))) = (n1 + n1)))) :=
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
