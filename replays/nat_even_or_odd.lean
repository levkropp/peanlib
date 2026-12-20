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
imp 7 4
z
s 9
s 10
* 11 1
+ 12 10
= 0 13
imp 14 4
all 15
imp 16 4
imp 8 17
all 18"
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
hyp
spec 867 1 869
mp 863 869 869
intro 871
intro 872
mp 866 870 873
intro 874
dne 875
mp 834 876 869
intro 877
gen 878
intro 879
imp 354 190
+ 843 1
= 882 17
imp 883 83
imp 364 884
imp 885 83
imp 886 83
all 887
imp 888 83
imp 360 889
imp 890 83
imp 881 891
imp 892 83
imp 893 83
all 894
spec 305 1 869
spec 304 353 896
= 17 858
imp 898 83
all 899
imp 900 83
imp 354 327
= 366 111
imp 903 83
all 904
imp 905 83
imp 906 83
imp 364 907
imp 908 83
imp 360 909
imp 910 83
imp 902 911
imp 912 83
imp 913 83
all 914
imp 818 83
all 916
imp 917 83
spec 348 5 869
spec 918 353 919
= 111 858
imp 921 83
all 922
imp 923 83
= 17 844
spec 922 5 869
* 353 17
+ 927 51
= 1 928
= 928 1
imp 354 265
+ 927 1
= 932 111
imp 933 83
imp 364 934
imp 935 83
imp 936 83
all 937
imp 938 83
imp 360 939
imp 940 83
imp 931 941
imp 942 83
imp 354 264
* 353 111
+ 945 1
= 946 126
imp 947 83
imp 364 948
imp 949 83
imp 950 83
all 951
imp 952 83
imp 360 953
imp 954 83
imp 944 955
imp 956 83
imp 354 307
= 366 126
imp 959 83
all 960
imp 961 83
imp 962 83
imp 364 963
imp 964 83
imp 360 965
imp 966 83
imp 958 967
imp 968 83
imp 969 933
imp 957 970
= 932 471
imp 972 83
imp 364 973
imp 974 83
imp 975 83
all 976
imp 977 83
imp 360 978
imp 979 83
imp 931 980
imp 981 83
= 1 126
imp 354 983
= 366 471
imp 985 83
all 986
imp 987 83
imp 988 83
imp 364 989
imp 990 83
imp 360 991
imp 992 83
imp 984 993
imp 994 83
= 882 126
imp 995 996
imp 982 997
all 998
= 276 728
imp 1000 83
imp 274 1001
imp 1002 83
imp 1003 83
all 1004
imp 1005 83
imp 270 1006
imp 1007 83
imp 266 1008
imp 1009 83
= 1 471
imp 264 1011
= 310 728
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
imp 249 1017
imp 1018 83
imp 270 1019
imp 1020 83
imp 1012 1021
imp 1022 83
= 250 471
imp 1023 1024
imp 1010 1025
all 1026
all 1027
spec 536 17 869
spec 1028 353 1029
spec 999 5 1030
spec 971 1 1031
mp 943 1032 869
mp 913 1033 869
= 928 932
imp 969 378
= 111 383
imp 1037 83
all 1038
imp 1039 83
imp 1040 83
all 1036
imp 1041 1042
imp 1042 1041
imp 1044 83
imp 1043 1045
spec 841 17 869
mp 1043 869 869
intro 1048
intro 1049
mp 1046 1047 1050
intro 1051
dne 1052
mp 1041 1053 869
spec 1036 1 1054
mp 913 1055 869
refl 1
law 1057
subst 355 1 51 1056 1058
refl 844
law 1060
subst 1035 51 1 1059 1061
subst 930 882 17 1034 1062
subst 929 844 17 1063 1061
mp 925 926 1064
intro 1065
mp 924 869 1066
intro 1067
gen 1068
mp 915 920 1069
intro 1070
dne 1071
mp 901 869 1072
intro 1073
gen 1074
mp 895 897 1075
intro 1076
dne 1077
intro 1078
mp 863 869 1079
= 17 383
imp 1081 83
all 1082
imp 1083 83
imp 1084 83
refl 5
law 1086
subst 327 5 858 869 1087
spec 856 1 869
subst 834 858 5 1088 1089
mp 1085 869 1090
intro 1091
gen 1092
mp 861 869 1093
intro 1094
dne 1095
intro 1096
mp 864 1080 1097
intro 1098
gen 1099
mp 868 880 1100
intro 1101
spec 850 1 869
imp 855 849
imp 849 855
imp 1105 83
imp 1104 1106
spec 396 858 869
mp 1104 869 869
intro 1109
intro 1110
mp 1107 1108 1111
intro 1112
dne 1113
mp 855 1114 869
mp 849 1103 1115
intro 1116
gen 1117
mp 857 1102 1118
intro 1119
= 365 928
imp 1121 83
spec 847 5 869
spec 1122 1 1123
mp 845 1124 869
mp 83 869 1125
intro 1126
gen 1127
mp 847 869 1128
intro 1129
dne 1130
intro 1131
gen 1132
mp 851 1120 1133
intro 1134
imp 203 83
s 928
+ 1137 1
= 1138 928
imp 1139 83
all 1140
imp 1141 83
spec 180 844 869
+ 928 1
= 1144 928
imp 1145 83
all 1146
imp 1147 83
+ 945 51
s 1149
+ 1150 1
= 1151 1149
imp 1152 83
all 1153
imp 1154 83
+ 1149 1
= 1156 5
imp 1157 83
all 1158
imp 1159 83
= 1151 5
imp 1161 83
all 1162
imp 1163 83
imp 1160 1164
imp 1155 1165
* 353 126
+ 1167 51
s 1168
+ 1169 1
= 1170 17
imp 1171 83
all 1172
imp 1173 83
= 1170 5
imp 1175 83
all 1176
imp 1177 83
imp 107 1178
imp 1174 1179
all 1180
s 844
spec 124 1182 869
spec 1181 844 1183
spec 1166 844 1184
* 353 167
+ 1186 1
= 1187 928
imp 1188 83
all 1189
imp 1190 83
= 1138 1186
imp 1192 83
all 1193
imp 1194 83
* 353 227
= 1151 1196
imp 1197 83
all 1198
imp 1199 83
+ 1196 1
= 1201 5
imp 1202 83
all 1203
imp 1204 83
imp 1205 1164
imp 1200 1206
* 353 6
spec 1181 1208 1183
spec 1207 844 1209
= 1182 1208
= 1137 1
imp 1212 1164
spec 109 1182 869
spec 1213 1208 1214
+ 5 5
+ 51 1216
+ 51 1217
= 1 1186
= 1186 1
+ 51 51
+ 51 5
* 1221 1222
+ 51 17
* 1221 1224
= 1225 1
+ 1222 1222
+ 1224 1224
= 1228 1
+ 5 1222
+ 51 1230
+ 17 1224
+ 51 1232
= 1233 215
+ 17 215
+ 51 25
= 1235 1236
+ 111 8
+ 5 112
= 1238 1239
all 1240
spec 34 5 869
spec 1241 51 1242
spec 1237 5 1243
refl 1231
law 1245
subst 1234 1230 1217 1244 1246
+ 1224 1
= 1248 1236
+ 1222 1
+ 51 8
= 1250 1251
all 1252
spec 23 51 869
spec 1253 5 1254
spec 1249 1222 1255
subst 1229 1231 1218 1247 1256
* 51 1222
+ 1258 1258
* 51 1224
+ 1260 1260
= 1261 1
+ 1222 1258
+ 1224 1260
= 1264 1248
= 1260 1
* 51 51
* 51 5
+ 1267 1268
* 51 17
+ 1267 1270
= 1271 1
+ 51 1268
+ 51 1270
= 1274 215
spec 56 5 869
refl 1273
law 1277
subst 1275 1268 5 1276 1278
+ 1 1270
= 1271 1280
spec 56 51 869
refl 1269
law 1283
subst 1281 1267 51 1282 1284
subst 1272 1273 1222 1279 1285
* 51 215
+ 1267 55
= 1287 1288
* 51 8
+ 1268 55
= 1290 1291
all 1292
spec 74 51 869
spec 1293 51 1294
spec 1289 5 1295
subst 1266 1269 1222 1286 1296
refl 1263
law 1298
subst 1265 1258 1222 1297 1299
+ 1 1260
= 1261 1301
refl 1259
law 1303
subst 1302 1258 1222 1297 1304
subst 1262 1263 1227 1300 1305
* 1221 1
+ 55 55
= 1307 1308
* 1222 1
+ 55 59
= 1310 1311
all 1312
spec 80 51 869
spec 1313 51 1314
spec 1309 1222 1315
subst 1226 1259 1227 1306 1316
subst 1226 1227 1218 1257 1317
* 1221 6
* 1221 167
= 1320 1307
= 167 1
+ 5 51
= 25 42
spec 15 5 869
spec 1324 51 1325
+ 17 51
= 1 1327
= 1327 1
+ 5 0
s 1330
+ 17 0
s 1332
= 1333 192
add0 5
law 1335
refl 1331
law 1337
subst 1334 1330 5 1336 1338
addS 5 0
law 1340
subst 1329 1331 6 1339 1341
refl 1323
law 1343
subst 1328 1323 6 1342 1344
subst 1322 1323 1222 1326 1345
refl 1319
law 1347
subst 1321 6 1222 1346 1348
* 1 167
= 1186 1350
= 1 1221
= 1221 1
+ 51 0
s 1354
= 1355 192
add0 51
law 1357
refl 1355
law 1359
subst 1356 1354 51 1358 1360
addS 51 0
law 1362
subst 1353 1355 353 1361 1363
refl 1221
law 1365
subst 1352 1221 353 1364 1366
refl 1208
law 1368
subst 1351 353 1221 1367 1369
subst 1220 1319 1223 1349 1370
subst 1220 1223 1218 1318 1371
subst 1219 1208 1218 1372 1369
+ 1217 51
+ 17 17
+ 51 1375
+ 1376 51
= 1377 1
+ 1216 51
+ 51 1379
+ 1375 51
+ 51 1381
= 1382 215
= 1381 1
+ 5 1323
+ 17 1327
= 1386 25
refl 1385
law 1388
subst 1387 1323 1222 1326 1389
+ 1375 1
+ 17 25
= 1391 1392
= 158 1238
all 1394
spec 23 5 869
spec 1395 5 1396
spec 1393 51 1397
subst 1384 1385 1230 1390 1398
subst 1384 1230 1217 1244 1399
refl 1380
law 1401
subst 1383 1379 1217 1400 1402
+ 1376 1
+ 51 1391
= 1404 1405
spec 1253 1216 1254
spec 1406 51 1407
subst 1378 1380 1218 1403 1408
s 1217
= 1 1377
+ 1217 0
s 1412
+ 1376 0
s 1414
= 1415 192
add0 1217
law 1417
refl 1413
law 1419
subst 1416 1412 1217 1418 1420
addS 1217 0
law 1422
subst 1378 1413 1410 1421 1423
refl 1374
law 1425
subst 1411 1374 1410 1424 1426
= 1137 192
+ 1 51
= 928 1429
= 927 1
* 1221 5
* 1221 17
= 1433 1
+ 1268 1268
+ 1270 1270
= 1436 1
+ 5 1268
+ 17 1270
= 1439 25
refl 1438
law 1441
subst 1440 1268 5 1276 1442
= 1436 1280
refl 1435
law 1445
subst 1444 1268 5 1276 1446
subst 1437 1438 1216 1443 1447
spec 1309 5 1315
subst 1434 1435 1216 1448 1449
* 1 17
= 927 1451
refl 843
law 1453
subst 1452 353 1221 1367 1454
subst 1431 1432 1216 1450 1455
subst 1430 843 1216 1456 1061
subst 930 1379 1217 1400 1457
refl 1182
law 1459
subst 1428 844 1217 1458 1460
subst 1212 1410 1374 1427 1461
subst 1212 1374 1218 1409 1462
subst 1212 1218 1208 1373 1463
mp 1211 1215 1464
mp 1195 1210 1465
= 882 928
imp 1467 83
all 1468
imp 1469 83
= 1187 843
imp 1471 83
all 1472
imp 1473 83
= 1201 927
imp 1475 83
all 1476
imp 1477 83
= 932 5
imp 1479 83
all 1480
imp 1481 83
imp 1482 1205
imp 1478 1483
* 353 469
+ 1485 1
= 1486 17
imp 1487 83
all 1488
imp 1489 83
= 1486 5
imp 1491 83
all 1492
imp 1493 83
imp 107 1494
imp 1490 1495
all 1496
spec 124 1208 869
spec 1497 365 1498
spec 1484 844 1499
+ 353 1
= 1501 353
imp 1502 83
all 1503
imp 1504 83
= 492 5
imp 1506 83
all 1507
imp 1508 83
= 1201 843
imp 1510 83
all 1511
imp 1512 83
imp 1509 1513
imp 1505 1514
= 932 843
imp 1516 83
all 1517
imp 1518 83
imp 107 1519
imp 1505 1520
all 1521
= 1501 111
imp 1523 83
all 1524
imp 1525 83
= 932 147
imp 1527 83
all 1528
imp 1529 83
imp 107 1530
imp 1526 1531
all 1532
all 1533
spec 156 353 869
spec 1534 353 1535
spec 1522 6 1536
spec 1515 1 1537
spec 91 353 869
mp 1505 1538 1539
spec 467 1 869
spec 466 5 1541
mp 1136 1542 869
mp 185 1540 1543
mp 1474 1500 1544
= 843 1
imp 1546 1482
spec 109 365 869
spec 1547 844 1548
mp 845 1549 869
mp 1470 1545 1550
mp 1191 1466 1551
mp 1142 1185 1552
spec 91 844 869
mp 1148 1553 1554
mp 1142 1143 1555
mp 83 869 1556
intro 1557
s 927
+ 1559 1
= 1560 927
imp 1561 83
all 1562
imp 1563 83
spec 180 843 869
= 932 927
imp 1566 83
all 1567
imp 1568 83
s 945
+ 1570 1
= 1571 945
imp 1572 83
all 1573
imp 1574 83
= 946 5
imp 1576 83
all 1577
imp 1578 83
= 1571 5
imp 1580 83
all 1581
imp 1582 83
imp 1579 1583
imp 1575 1584
s 1167
+ 1586 1
= 1587 17
imp 1588 83
all 1589
imp 1590 83
= 1587 5
imp 1592 83
all 1593
imp 1594 83
imp 107 1595
imp 1591 1596
all 1597
s 843
spec 124 1599 869
spec 1598 843 1600
spec 1585 843 1601
= 882 927
imp 1603 83
all 1604
imp 1605 83
= 1560 843
imp 1607 83
all 1608
imp 1609 83
= 1571 927
imp 1611 83
all 1612
imp 1613 83
imp 1482 1583
imp 1614 1615
spec 1598 365 1600
spec 1616 843 1617
= 1599 365
= 1559 1
imp 1620 1583
spec 109 1599 869
spec 1621 365 1622
= 1 843
refl 365
law 1625
subst 1624 365 844 869 1626
subst 929 844 1217 1458 1061
s 1216
= 1 1381
+ 1216 0
s 1631
+ 1375 0
s 1633
= 1634 192
add0 1216
law 1636
refl 1632
law 1638
subst 1635 1631 1216 1637 1639
addS 1216 0
law 1641
subst 1384 1632 1629 1640 1642
refl 1379
law 1644
subst 1630 1379 1629 1643 1645
= 1559 192
refl 1599
law 1648
subst 1647 843 1216 1456 1649
subst 1620 1629 1379 1646 1650
subst 1620 1379 1217 1400 1651
subst 1620 1217 844 1628 1652
subst 1620 844 365 1627 1653
mp 1619 1623 1654
mp 1610 1618 1655
spec 1522 1 1536
spec 1521 5 1657
mp 1505 1658 1539
mp 203 1659 869
mp 1606 1656 1660
mp 1564 1602 1661
spec 91 843 869
mp 1569 1662 1663
mp 1564 1565 1664
mp 83 869 1665
intro 1666
mp 1136 1558 1667
intro 1668
dne 1669
intro 1670
gen 1671
gen 1672
mp 848 1135 1673
intro 1674
imp 913 379
spec 381 5 869
spec 1676 1 1677
mp 377 1678 869
= 365 17
imp 1680 83
all 1681
imp 1682 83
imp 1084 1683
imp 1683 1084
imp 1685 83
imp 1684 1686
spec 396 5 869
mp 1685 869 869
intro 1689
intro 1690
mp 1687 1688 1691
intro 1692
dne 1693
imp 190 1683
imp 1683 190
imp 1696 83
imp 1695 1697
= 365 111
imp 1699 83
all 1700
imp 1701 83
imp 190 1702
imp 1702 190
imp 1704 83
imp 1703 1705
imp 1706 83
imp 913 1707
= 70 126
imp 1709 83
all 1710
imp 1711 83
imp 190 1712
imp 1712 190
imp 1714 83
imp 1713 1715
imp 1716 83
imp 818 1717
all 1718
spec 796 5 869
spec 1719 353 1720
spec 1708 1 1721
mp 377 1722 869
mp 1695 869 869
intro 1724
intro 1725
mp 1698 1723 1726
intro 1727
dne 1728
mp 190 1729 869
mp 1683 1694 1730
mp 1084 869 1731
intro 1732
mp 191 1679 1733
intro 1734
gen 1735
intro 1736
mp 837 869 1737
imp 377 83
all 1739
spec 348 1 869
spec 347 353 1741
= 0 51
= 215 51
imp 1744 83
all 1745
imp 1746 83
= 0 1
imp 1748 83
imp 219 1749
spec 188 0 869
spec 1750 51 1751
spec 225 0 869
mp 1747 1752 1753
imp 913 378
spec 1755 1 869
mp 377 1756 869
imp 913 190
all 1758
imp 1084 1759
imp 1759 1084
imp 1761 83
imp 1760 1762
spec 832 5 869
mp 1760 869 869
intro 1765
intro 1766
mp 1763 1764 1767
intro 1768
dne 1769
mp 1084 1770 869
spec 1758 1 1771
mp 377 1772 869
subst 355 1 0 1773 1058
subst 1748 1 51 1757 1774
mp 1743 1754 1775
mp 83 869 1776
intro 1777
gen 1778
mp 1740 1742 1779
intro 1780
dne 1781
intro 1782
intro 1783
mp 838 1738 1784
intro 1785
gen 1786
mp 842 1675 1787
intro 1788
+ 17 843
+ 0 365
= 1790 1791
imp 1792 83
all 1793
imp 1794 83
imp 1795 83
all 1796
imp 1797 83
+ 111 69
+ 0 70
= 1799 1800
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
all 1805
imp 1806 83
imp 344 190
all 1808
imp 219 1809
imp 1807 1810
spec 824 1 869
spec 823 0 1812
spec 1811 353 1813
imp 391 1798
spec 594 353 869
spec 1815 1 1816
spec 396 1 869
mp 392 869 869
intro 1819
intro 1820
mp 395 1818 1821
intro 1822
dne 1823
mp 387 1824 869
mp 391 1817 1825
mp 1798 1814 1826
= 1221 353
spec 358 51 869
= 1 353
refl 353
law 1831
subst 1830 353 1221 1367 1832
mp 1828 1829 1833
intro 1834
mp 360 1827 1835
intro 1836
mp 828 869 1837
mp 393 869 869
intro 1839
intro 1840
mp 395 1818 1841
intro 1842
dne 1843
imp 1798 391
spec 440 353 869
spec 1845 1 1846
+ 111 843
= 1848 1791
imp 1849 83
all 1850
imp 1851 83
imp 1852 83
all 1853
imp 1854 83
+ 126 843
+ 17 365
= 1856 1857
imp 1858 83
all 1859
imp 1860 83
imp 1861 83
all 1862
imp 1863 83
spec 1758 1 869
mp 377 1865 869
+ 111 365
= 1790 1867
imp 1868 83
all 1869
imp 1870 83
imp 1871 83
all 1872
imp 1873 83
= 1848 1857
imp 1875 83
all 1876
imp 1877 83
imp 1878 83
all 1879
imp 1880 83
imp 1881 1874
all 1882
spec 464 353 869
spec 1883 1 1884
spec 1882 5 1885
+ 126 365
= 1790 1887
imp 1888 83
all 1889
imp 1890 83
imp 1891 83
all 1892
imp 1893 83
imp 913 1894
+ 471 309
= 426 1896
imp 1897 83
all 1898
imp 1899 83
imp 1900 83
all 1901
imp 1902 83
imp 818 1903
all 1904
spec 548 5 869
spec 1905 353 1906
spec 1895 1 1907
mp 377 1908 869
mp 1874 1886 1909
subst 1864 1 0 1866 1910
mp 1855 869 1911
intro 1912
gen 1913
mp 1740 1742 1914
intro 1915
dne 1916
mp 1798 1847 1917
mp 391 1844 1918
intro 1919
mp 829 1838 1920
intro 1921
gen 1922
mp 833 1789 1923
intro 1924
= 492 17
imp 1926 83
all 1927
imp 1928 83
= 168 126
imp 1930 83
all 1931
imp 1932 83
imp 274 103
imp 1933 1934
imp 651 1935
all 1936
spec 641 5 869
spec 1937 1 1938
spec 639 17 1939
+ 471 147
= 1941 538
imp 1942 83
all 1943
imp 1944 83
imp 1945 83
all 1946
imp 1947 83
+ 728 444
= 443 1949
imp 1950 83
all 1951
imp 1952 83
imp 1953 83
all 1954
imp 1955 83
+ 728 442
= 1957 445
imp 1958 83
all 1959
imp 1960 83
imp 1961 83
all 1962
imp 1963 83
imp 1964 452
imp 1956 1965
+ 126 729
+ 111 731
= 1967 1968
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
all 1973
imp 1974 83
+ 111 729
+ 17 731
= 1976 1977
imp 1978 83
all 1979
imp 1980 83
imp 1981 83
all 1982
imp 1983 83
= 1967 1977
imp 1985 83
all 1986
imp 1987 83
imp 1988 83
all 1989
imp 1990 83
imp 1984 1991
imp 1975 1992
all 1993
all 1994
spec 663 5 869
spec 1995 1 1996
spec 661 111 1997
spec 1966 17 1998
imp 264 983
= 310 471
imp 2001 83
all 2002
imp 2003 83
imp 2004 83
imp 249 2005
imp 2006 83
imp 270 2007
imp 2008 83
imp 2000 2009
imp 2010 83
= 453 1949
imp 2012 83
all 2013
imp 2014 83
imp 2015 83
all 2016
imp 2017 83
imp 2011 2018
imp 265 1011
= 333 728
imp 2021 83
all 2022
imp 2023 83
imp 2024 83
imp 332 2025
imp 2026 83
imp 297 2027
imp 2028 83
imp 2020 2029
imp 2030 83
v n7
+ 2032 309
= 426 2033
imp 2034 83
all 2035
imp 2036 83
imp 2037 83
all 2038
imp 2039 83
imp 2031 2040
all 2041
spec 548 111 869
spec 2042 5 2043
spec 2019 1 2044
mp 818 2045 869
mp 1903 1999 2046
mp 1948 2047 869
mp 545 1940 2048
mp 815 869 869
intro 2050
intro 2051
mp 817 869 2052
intro 2053
dne 2054
= 215 227
imp 2056 83
all 2057
imp 2058 83
= 215 469
imp 2060 83
all 2061
imp 2062 83
= 470 5
imp 2064 83
all 2065
imp 2066 83
imp 2067 219
imp 2063 2068
imp 107 219
imp 297 2070
all 2071
spec 124 51 869
spec 2072 167 2073
spec 2069 5 2074
= 2 111
imp 2076 83
all 2077
imp 2078 83
imp 96 225
spec 174 0 869
spec 2080 17 2081
spec 96 17 869
mp 2079 2082 2083
mp 2059 2075 2084
mp 1929 2085 869
mp 297 2055 2086
mp 332 869 869
intro 2088
intro 2089
mp 813 2087 2090
intro 2091
dne 2092
mp 332 2049 2093
mp 1929 2094 869
intro 2095
gen 2096
intro 2097
intro 2098
gen 2099
gen 2100
gen 2101
mp 825 1925 2102
intro 2103
+ 126 147
= 2105 427
imp 2106 83
all 2107
imp 2108 83
imp 2109 83
all 2110
imp 2111 83
+ 0 444
= 453 2113
imp 2114 83
all 2115
imp 2116 83
imp 2117 83
all 2118
imp 2119 83
imp 2120 415
spec 440 5 869
spec 2121 17 2122
+ 471 442
= 2124 445
imp 2125 83
all 2126
imp 2127 83
imp 2128 83
all 2129
imp 2130 83
+ 17 562
= 2132 575
imp 2133 83
all 2134
imp 2135 83
imp 2136 83
all 2137
imp 2138 83
imp 651 2139
all 2140
spec 464 5 869
spec 2141 1 2142
spec 462 17 2143
+ 471 444
= 453 2145
imp 2146 83
all 2147
imp 2148 83
imp 2149 83
all 2150
imp 2151 83
imp 321 2152
imp 265 983
= 333 471
imp 2155 83
all 2156
imp 2157 83
imp 2158 83
imp 332 2159
imp 2160 83
imp 297 2161
imp 2162 83
imp 2154 2163
imp 2164 83
+ 728 309
= 426 2166
imp 2167 83
all 2168
imp 2169 83
imp 2170 83
all 2171
imp 2172 83
imp 2165 2173
all 2174
spec 548 17 869
spec 2175 5 2176
spec 2153 1 2177
mp 344 2178 869
mp 545 2144 2179
subst 2131 1 0 869 2180
mp 2112 2123 2181
intro 2182
mp 789 869 2183
imp 264 190
= 310 0
imp 2186 83
all 2187
imp 2188 83
imp 2189 83
imp 249 2190
imp 2191 83
imp 270 2192
imp 2193 83
imp 2185 2194
imp 2195 83
imp 2196 83
all 2197
imp 781 83
all 2199
imp 2200 83
spec 348 0 869
spec 2201 5 2202
= 111 0
imp 2204 190
= 215 126
imp 2206 83
all 2207
imp 2208 83
+ 444 5
= 2210 0
imp 2211 83
all 2212
imp 2213 83
imp 2214 83
imp 274 2215
imp 2216 83
imp 2209 2217
imp 2218 83
imp 2205 2219
imp 2220 83
imp 2221 190
spec 783 17 869
spec 2222 1 2223
mp 2196 2224 869
= 2124 2113
imp 2226 83
all 2227
imp 2228 83
imp 2229 83
all 2230
imp 2231 83
imp 2232 103
imp 103 2232
imp 2234 83
imp 2233 2235
= 17 126
imp 2204 2237
= 492 126
imp 2239 83
all 2240
imp 2241 83
+ 444 111
= 2243 471
imp 2244 83
all 2245
imp 2246 83
imp 2247 83
imp 2242 2248
imp 2249 83
imp 2209 2250
imp 2251 83
imp 2238 2252
imp 2253 83
+ 728 562
+ 0 565
= 2255 2256
imp 2257 83
all 2258
imp 2259 83
imp 2260 83
all 2261
imp 2262 83
imp 2263 513
imp 513 2263
imp 2265 83
imp 2264 2266
imp 2267 83
imp 2221 2268
imp 2254 2269
= 5 471
imp 692 2271
= 703 728
imp 2273 83
all 2274
imp 2275 83
imp 2276 83
imp 702 2277
imp 2278 83
imp 698 2279
imp 2280 83
imp 2272 2281
imp 2282 83
imp 692 190
= 716 0
imp 2285 83
all 2286
imp 2287 83
imp 2288 83
imp 506 2289
imp 2290 83
imp 698 2291
imp 2292 83
imp 2284 2293
imp 2294 83
+ 2032 729
+ 0 731
= 2296 2297
imp 2298 83
all 2299
imp 2300 83
imp 2301 83
all 2302
imp 2303 83
imp 2304 103
imp 103 2304
imp 2306 83
imp 2305 2307
imp 2308 83
imp 2295 2309
imp 2283 2310
all 2311
= 471 0
= 5 728
imp 2313 2314
= 215 728
imp 2316 83
all 2317
imp 2318 83
= 168 728
imp 2320 83
all 2321
imp 2322 83
+ 731 17
= 2324 2032
imp 2325 83
all 2326
imp 2327 83
imp 2328 83
imp 2323 2329
imp 2330 83
imp 2319 2331
imp 2332 83
imp 2315 2333
imp 2334 83
imp 2313 327
= 7 728
imp 2337 83
all 2338
imp 2339 83
+ 731 5
= 2341 111
imp 2342 83
all 2343
imp 2344 83
imp 2345 83
imp 2340 2346
imp 2347 83
imp 2319 2348
imp 2349 83
imp 2336 2350
imp 2351 83
v n8
* 2032 5
+ 2353 2354
* 2032 1
+ 126 2356
= 2355 2357
imp 2358 83
all 2359
imp 2360 83
imp 2361 83
all 2362
imp 2363 83
imp 2364 103
imp 103 2364
imp 2366 83
imp 2365 2367
imp 2368 83
imp 2352 2369
imp 2335 2370
all 2371
all 2372
= 728 0
imp 2374 693
= 215 2032
imp 2376 83
all 2377
imp 2378 83
= 168 2032
imp 2380 83
all 2381
imp 2382 83
+ 2356 17
= 2384 126
imp 2385 83
all 2386
imp 2387 83
imp 2388 83
imp 2383 2389
imp 2390 83
imp 2379 2391
imp 2392 83
imp 2375 2393
imp 2394 83
imp 2374 327
= 7 2032
imp 2397 83
all 2398
imp 2399 83
+ 2356 5
= 2401 111
imp 2402 83
all 2403
imp 2404 83
imp 2405 83
imp 2400 2406
imp 2407 83
imp 2379 2408
imp 2409 83
imp 2396 2410
imp 2411 83
* 2353 5
+ 471 2413
* 2353 1
+ 126 2415
= 2414 2416
imp 2417 83
all 2418
imp 2419 83
imp 2420 83
all 2421
imp 2422 83
imp 2423 103
imp 103 2423
imp 2425 83
imp 2424 2426
imp 2427 83
imp 2412 2428
imp 2395 2429
all 2430
all 2431
all 2432
spec 750 17 869
spec 2433 111 2434
spec 2373 0 2435
spec 2312 5 2436
spec 2270 1 2437
mp 764 2438 869
mp 2196 2439 869
mp 2233 869 869
intro 2441
intro 2442
mp 2236 2440 2443
intro 2444
dne 2445
= 309 126
imp 2447 83
all 2448
imp 2449 83
= 444 5
imp 2451 83
all 2452
imp 2453 83
= 2132 2256
imp 2455 83
all 2456
imp 2457 83
imp 2458 83
all 2459
imp 2460 83
imp 2454 2461
spec 594 17 869
spec 2462 111 2463
mp 2450 2464 869
mp 2232 2446 2465
subst 513 1 0 2225 2466
mp 265 869 2467
intro 2468
gen 2469
mp 2198 2203 2470
intro 2471
dne 2472
intro 2473
mp 790 2184 2474
intro 2475
intro 2476
gen 2477
gen 2478
gen 2479
mp 797 2104 2480
intro 2481
= 0 0
imp 265 2483
+ 70 0
= 2485 0
imp 2486 83
all 2487
imp 2488 83
imp 2489 83
imp 297 2490
imp 2491 83
imp 297 2492
imp 2493 83
imp 2484 2494
imp 2495 83
= 753 0
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
imp 636 2501
imp 2502 83
imp 270 2503
imp 2504 83
imp 266 2505
imp 2506 83
imp 2196 103
imp 2507 2508
imp 2204 265
+ 444 17
= 2511 0
imp 2512 83
all 2513
imp 2514 83
imp 2515 83
imp 1933 2516
imp 2517 83
imp 2209 2518
imp 2519 83
imp 2510 2520
imp 2521 83
imp 2221 103
imp 2522 2523
all 2524
all 2509
all 2526
spec 769 0 869
spec 2527 5 2528
spec 2525 1 2529
spec 2509 0 2530
mp 781 2531 869
refl 0
law 2533
intro 2534
mp 2484 869 2535
mp 297 869 869
* 5 0
+ 2538 0
= 2539 0
spec 2487 0 869
* 17 0
+ 2542 0
= 2543 1
+ 0 0
add0 0
law 2546
+ 1 0
= 2543 2548
mul0 5
law 2550
refl 2539
law 2552
subst 2549 2538 0 2551 2553
subst 2544 2545 0 2547 2554
mp 2540 2541 2555
intro 2556
mp 2489 2537 2557
intro 2558
intro 2559
mp 2493 2536 2560
intro 2561
mp 2496 2532 2562
intro 2563
gen 2564
gen 2565
mp 784 2482 2566
intro 2567
imp 264 83
imp 2242 755
imp 2570 83
= 2511 471
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
imp 1933 2576
imp 2577 83
= 111 17
imp 496 2573
imp 2580 83
imp 2579 83
imp 103 2582
= 470 471
imp 2584 83
all 2585
imp 2586 83
+ 442 111
= 2588 471
imp 2589 83
imp 2587 2590
imp 2591 83
+ 472 1
= 2593 728
imp 2594 83
all 2595
imp 2596 83
* 471 17
+ 2598 126
= 2599 728
imp 2600 83
imp 2597 2601
imp 2602 83
+ 562 1
= 2604 728
imp 2605 83
imp 2340 2606
imp 2607 83
= 126 1
imp 2609 83
imp 37 2610
imp 2611 83
imp 2608 2612
imp 2603 2613
s 728
+ 2615 1
= 2616 2032
imp 2617 83
all 2618
imp 2619 83
* 728 111
+ 2621 471
= 2622 2032
imp 2623 83
imp 2620 2624
imp 2625 83
+ 729 1
= 2627 2032
imp 2628 83
imp 2400 2629
imp 2630 83
= 471 1
imp 2632 83
imp 512 2633
imp 2634 83
imp 2631 2635
imp 2626 2636
all 2637
= 492 2353
imp 2639 83
all 2640
imp 2641 83
* 2032 126
+ 2643 17
= 2644 2353
imp 2645 83
imp 2642 2646
imp 2647 83
= 7 2353
imp 2649 83
all 2650
imp 2651 83
+ 2354 1
= 2653 2353
imp 2654 83
imp 2652 2655
imp 2656 83
= 126 5
imp 2658 514
imp 2659 83
imp 2657 2660
imp 2648 2661
all 2662
all 2663
v n9
= 492 2665
imp 2666 83
all 2667
imp 2668 83
* 2353 111
+ 2670 17
= 2671 2665
imp 2672 83
imp 2669 2673
imp 2674 83
= 7 2665
imp 2676 83
all 2677
imp 2678 83
+ 2413 1
= 2680 2665
imp 2681 83
imp 2679 2682
imp 2683 83
imp 2684 516
imp 2675 2685
all 2686
all 2687
all 2688
v n10
= 498 2690
imp 2691 83
imp 496 2692
imp 2693 83
= 507 2690
imp 2695 83
imp 506 2696
imp 2697 83
imp 2698 516
imp 2694 2699
all 2700
all 2701
all 2702
all 2703
spec 523 471 869
spec 2704 126 2705
spec 2689 5 2706
spec 2664 111 2707
spec 2638 1 2708
spec 2614 17 2709
mp 2592 2710 869
mp 2581 2711 869
mp 2579 869 869
intro 2713
intro 2714
mp 2583 2712 2715
intro 2716
dne 2717
intro 2718
mp 496 869 869
mp 2572 2720 869
intro 2721
mp 2581 2719 2722
mp 2579 869 2723
intro 2724
gen 2725
mp 2574 869 2726
intro 2727
dne 2728
intro 2729
mp 2575 869 869
intro 2731
intro 2732
mp 2577 869 2733
intro 2734
dne 2735
mp 2575 2730 2736
intro 2737
mp 1933 869 869
intro 2739
intro 2740
mp 2577 869 2741
intro 2742
dne 2743
mp 1933 2738 2744
intro 2745
= 5 126
imp 2204 2747
imp 2209 2578
imp 2749 83
imp 2748 2750
mp 2749 869 869
intro 2752
intro 2753
mp 2751 869 2754
intro 2755
dne 2756
= 0 111
imp 2758 83
= 2 126
imp 2760 83
all 2761
imp 2762 83
imp 1749 219
imp 96 2764
spec 209 0 869
spec 2765 111 2766
spec 96 111 869
mp 2763 2767 2768
subst 190 0 111 869 2534
mp 2204 869 2770
intro 2771
mp 2759 2769 2772
mp 2209 2757 2773
mp 2578 2746 2774
intro 2775
mp 2242 869 869
mp 754 2777 869
intro 2778
mp 2571 2776 2779
mp 37 869 2780
intro 2781
gen 2782
mp 756 869 2783
intro 2784
dne 2785
intro 2786
mp 757 869 869
intro 2788
intro 2789
mp 759 869 2790
intro 2791
dne 2792
mp 757 2787 2793
intro 2794
mp 636 869 869
intro 2796
intro 2797
mp 759 869 2798
intro 2799
dne 2800
mp 636 2795 2801
intro 2802
mp 761 869 869
intro 2804
intro 2805
mp 763 869 2806
intro 2807
dne 2808
= 0 17
imp 2810 83
spec 2765 17 2766
mp 2079 2812 2083
subst 190 0 17 869 2534
mp 264 869 2814
intro 2815
mp 2811 2813 2816
mp 270 2809 2817
mp 760 2803 2818
mp 103 869 2819
intro 2820
mp 308 869 869
intro 2822
intro 2823
mp 320 869 2824
intro 2825
dne 2826
mp 264 2827 869
subst 355 1 111 2828 1058
mp 752 869 869
intro 2830
intro 2831
mp 763 869 2832
intro 2833
dne 2834
mp 264 2835 869
subst 513 111 1 2829 2836
mp 103 869 2837
intro 2838
mp 2569 2821 2839
intro 2840
dne 2841
intro 2842
intro 2843
gen 2844
gen 2845
gen 2846
gen 2847
mp 770 2568 2848
intro 2849
imp 692 83
+ 126 2354
+ 17 2356
= 2852 2853
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
= 492 728
imp 2861 83
all 2862
imp 2863 83
imp 2340 513
imp 2864 2865
imp 2860 2866
+ 111 2413
+ 17 2415
= 2868 2869
imp 2870 83
all 2871
imp 2872 83
imp 2873 83
all 2874
imp 2875 83
imp 2400 103
imp 2383 2877
imp 2876 2878
all 2879
spec 641 126 869
spec 2880 5 2881
spec 2867 1 2882
= 730 1977
imp 2884 83
all 2885
imp 2886 83
imp 2887 83
all 2888
imp 2889 83
+ 471 731
= 1976 2891
imp 2892 83
all 2893
imp 2894 83
imp 2895 83
all 2896
imp 2897 83
+ 728 2356
= 2852 2899
imp 2900 83
all 2901
imp 2902 83
imp 2903 83
all 2904
imp 2905 83
+ 728 2354
= 2907 2853
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
imp 2914 2860
imp 2906 2915
+ 111 2415
= 2414 2917
imp 2918 83
all 2919
imp 2920 83
imp 2921 83
all 2922
imp 2923 83
= 2414 2869
imp 2925 83
all 2926
imp 2927 83
imp 2928 83
all 2929
imp 2930 83
imp 2876 2931
imp 2924 2932
all 2933
* 2665 5
+ 126 2935
* 2665 1
+ 111 2937
= 2936 2938
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
+ 111 2935
+ 17 2937
= 2946 2947
imp 2948 83
all 2949
imp 2950 83
imp 2951 83
all 2952
imp 2953 83
= 2936 2947
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
imp 2954 2961
imp 2945 2962
all 2963
all 2964
spec 663 126 869
spec 2965 5 2966
spec 2934 111 2967
spec 2916 1 2968
imp 2313 983
= 2341 471
imp 2971 83
all 2972
imp 2973 83
imp 2974 83
imp 2340 2975
imp 2976 83
imp 2319 2977
imp 2978 83
imp 2970 2979
imp 2980 83
+ 17 2354
= 2982 2899
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
imp 2981 2989
spec 2042 126 2043
spec 2990 5 2991
mp 714 2992 869
mp 2898 2969 2993
+ 471 2356
= 2907 2995
imp 2996 83
all 2997
imp 2998 83
imp 2999 83
all 3000
imp 3001 83
+ 471 2354
= 3003 2853
imp 3004 83
all 3005
imp 3006 83
imp 3007 83
all 3008
imp 3009 83
imp 3010 2914
imp 3002 3011
+ 2032 2413
= 3013 2917
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
all 3018
imp 3019 83
= 3013 2869
imp 3021 83
all 3022
imp 3023 83
imp 3024 83
all 3025
imp 3026 83
imp 2876 3027
imp 3020 3028
all 3029
spec 2965 111 2966
spec 3030 17 3031
spec 3012 1 3032
mp 739 3033 869
+ 17 729
= 3035 732
imp 3036 83
all 3037
imp 3038 83
imp 3039 83
all 3040
imp 3041 83
+ 111 2354
= 3043 2853
imp 3044 83
all 3045
imp 3046 83
imp 3047 83
all 3048
imp 3049 83
+ 111 2356
= 2982 3051
imp 3052 83
all 3053
imp 3054 83
imp 3055 83
all 3056
imp 3057 83
imp 3050 3058
+ 17 2413
= 3060 2917
imp 3061 83
all 3062
imp 3063 83
imp 3064 83
all 3065
imp 3066 83
imp 2876 3067
all 3068
spec 464 126 869
spec 3069 1 3070
spec 3059 17 3071
imp 2313 307
= 2341 126
imp 3074 83
all 3075
imp 3076 83
imp 3077 83
imp 2340 3078
imp 3079 83
imp 2319 3080
imp 3081 83
imp 3073 3082
imp 3083 83
= 2982 2995
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
imp 3084 3091
spec 2175 126 2176
spec 3092 1 3093
mp 727 3094 869
mp 3042 3072 3095
mp 1991 3034 3096
mp 2890 2994 3097
mp 1984 2883 3098
mp 711 869 869
intro 3100
intro 3101
mp 713 869 3102
intro 3103
dne 3104
= 0 126
imp 3106 83
= 2 471
imp 3108 83
all 3109
imp 3110 83
spec 2765 126 2766
spec 96 126 869
mp 3111 3112 3113
subst 190 0 126 869 2534
mp 692 869 3115
intro 3116
mp 3107 3114 3117
mp 698 3105 3118
mp 702 869 869
intro 3120
intro 3121
mp 709 3119 3122
intro 3123
dne 3124
mp 702 3099 3125
mp 724 869 869
intro 3127
intro 3128
mp 726 869 3129
intro 3130
dne 3131
mp 698 3132 3118
mp 506 869 869
intro 3134
intro 3135
mp 722 3133 3136
intro 3137
dne 3138
mp 506 3126 3139
mp 103 869 3140
intro 3141
mp 715 869 869
intro 3143
intro 3144
mp 726 869 3145
intro 3146
dne 3147
mp 692 3148 869
subst 355 1 17 3149 1058
+ 471 675
+ 126 48
= 3151 3152
imp 3153 83
all 3154
imp 3155 83
imp 3156 83
all 3157
imp 3158 83
imp 3159 2579
imp 2579 3159
imp 3161 83
imp 3160 3162
+ 728 675
= 3164 677
imp 3165 83
all 3166
imp 3167 83
imp 3168 83
all 3169
imp 3170 83
imp 3171 2609
imp 2609 3171
imp 3173 83
imp 3172 3174
imp 3175 83
spec 690 111 869
spec 3176 17 3177
mp 3160 869 869
intro 3179
intro 3180
mp 3163 3178 3181
intro 3182
dne 3183
+ 728 69
+ 471 70
= 3185 3186
imp 3187 83
all 3188
imp 3189 83
imp 3190 83
all 3191
imp 3192 83
subst 3193 126 0 869 869
mp 3159 3184 3194
subst 2609 17 1 3150 3195
mp 694 869 869
intro 3197
intro 3198
mp 713 869 3199
intro 3200
dne 3201
mp 692 3202 869
subst 513 111 1 3196 3203
mp 103 869 3204
intro 3205
mp 2851 3142 3206
intro 3207
dne 3208
intro 3209
mp 740 869 3210
= 1976 732
imp 3212 83
all 3213
imp 3214 83
imp 3215 83
all 3216
imp 3217 83
= 730 1968
imp 3219 83
all 3220
imp 3221 83
imp 3222 83
all 3223
imp 3224 83
= 2907 2357
imp 3226 83
all 3227
imp 3228 83
imp 3229 83
all 3230
imp 3231 83
imp 2860 2914
imp 3232 3233
spec 3030 5 3031
spec 3234 17 3235
= 2982 2357
imp 3237 83
all 3238
imp 3239 83
imp 3240 83
all 3241
imp 3242 83
imp 2860 3243
spec 3069 5 3070
spec 3244 111 3245
mp 2898 3246 2993
mp 3225 3236 3247
subst 327 5 1 869 1087
subst 3091 1 5 3249 3095
mp 3218 3248 3250
intro 3251
mp 741 3211 3252
intro 3253
intro 3254
intro 3255
gen 3256
gen 3257
gen 3258
gen 3259
gen 3260
mp 751 2850 3261
intro 3262
* 0 17
+ 126 3264
= 3265 1
= 676 1
add0 17
law 3268
= 676 112
spec 49 1 869
refl 677
law 3272
subst 3270 48 0 3271 3273
subst 3267 1332 17 3269 3274
subst 3266 677 17 3275 869
= 1 3265
+ 111 0
add0 111
law 3279
= 3265 127
spec 49 5 869
refl 676
law 3283
subst 3281 675 0 3282 3284
subst 3266 3278 111 3280 3285
subst 3277 676 111 3286 3284
subst 2609 676 17 3276 3287
mp 2579 869 3288
intro 3289
gen 3290
mp 680 869 3291
intro 3292
dne 3293
mp 37 869 3294
intro 3295
gen 3296
mp 683 869 3297
intro 3298
dne 3299
intro 3300
mp 685 869 3301
+ 126 675
= 3303 677
imp 3304 83
all 3305
imp 3306 83
imp 3307 83
all 3308
imp 3309 83
+ 17 675
= 3311 677
imp 3312 83
all 3313
imp 3314 83
imp 3315 83
all 3316
imp 3317 83
spec 673 0 869
spec 3318 5 3319
subst 3310 5 1 869 3320
intro 3321
mp 686 3302 3322
intro 3323
gen 3324
gen 3325
mp 691 3263 3326
intro 3327
+ 5 2542
+ 5 70
= 3329 3330
imp 3331 83
all 3332
imp 3333 83
spec 670 0 869
+ 1 2538
= 3336 3336
spec 3332 0 869
refl 3336
law 3339
mp 3337 3338 3340
intro 3341
mp 3334 3335 3342
intro 3343
gen 3344
gen 3345
mp 674 3328 3346
intro 3347
= 3003 2357
imp 3349 83
all 3350
imp 3351 83
imp 3352 83
all 3353
+ 471 2415
= 3013 3355
imp 3356 83
all 3357
imp 3358 83
imp 3359 83
all 3360
imp 3361 83
+ 2353 2935
+ 728 2937
= 3363 3364
imp 3365 83
all 3366
imp 3367 83
imp 3368 83
all 3369
imp 3370 83
* 2353 132
+ 2032 3372
= 3373 3355
imp 3374 83
all 3375
imp 3376 83
spec 3369 134 869
* 2032 134
+ 728 3379
* 2032 25
+ 126 3381
= 3380 3382
spec 3375 25 869
= 3373 1
* 2032 111
+ 728 3386
+ 3387 2354
* 2353 126
+ 2032 3389
* 2353 17
+ 3390 3391
= 3392 1
* 2032 17
+ 471 3394
+ 3395 2354
+ 728 2670
+ 3397 3391
= 3398 1
+ 3003 3394
+ 728 3391
+ 3401 2670
= 3402 1
+ 2357 3394
+ 2414 2670
= 3405 1
* 1 2032
* 17 2032
+ 3408 126
+ 3407 3409
* 2353 134
+ 471 3411
= 1 3412
= 3412 1
+ 3407 3408
+ 126 3415
* 5 2353
* 111 2353
+ 3417 3418
+ 471 3419
= 3420 1
+ 126 3408
+ 3407 3422
+ 471 3418
+ 3417 3424
+ 3417 1
= 3425 3426
+ 471 1
+ 1 471
= 3428 3429
spec 15 126 869
spec 3430 3408 3431
refl 3423
law 3433
subst 3427 3422 3409 3432 3434
+ 471 3426
+ 3417 3428
= 3436 3437
+ 728 8
+ 728 1
+ 5 3440
= 3439 3441
all 3442
spec 34 126 869
spec 3443 3407 3444
spec 3438 3408 3445
subst 3421 3423 3410 3435 3446
= 3412 3428
= 3411 1
* 2032 42
* 2353 623
= 3451 1
+ 2356 3394
+ 2413 2670
= 3454 1
+ 3407 3394
+ 3417 2670
= 3457 3426
* 1 2353
= 2415 3459
spec 66 2032 869
spec 3460 17 3461
refl 3456
law 3463
subst 3458 3394 3408 3462 3464
+ 1 2670
= 3454 3466
spec 3460 1 3461
refl 3453
law 3469
subst 3467 2356 3407 3468 3470
subst 3455 3456 3415 3465 3471
* 2353 8
+ 2413 2415
= 3473 3474
* 2665 8
+ 2935 2937
= 3476 3477
all 3478
spec 74 2032 869
spec 3479 1 3480
spec 3475 17 3481
subst 3452 3453 3415 3472 3482
= 3411 2415
+ 1 111
= 112 3485
spec 15 17 869
spec 3486 1 3487
refl 3381
law 3489
subst 3484 25 42 3488 3490
subst 3449 3450 3415 3483 3491
refl 3382
law 3493
subst 3448 3381 3415 3492 3494
subst 3414 3416 3410 3447 3495
subst 3413 3382 3410 3496 3494
+ 3407 126
+ 3498 3408
+ 3417 471
+ 3500 3418
= 3501 1
+ 3500 1
= 3503 3437
* 17 2665
+ 3505 5
+ 3506 1
+ 3505 8
= 3507 3508
all 3509
spec 23 3407 869
spec 3510 126 3511
spec 3504 3408 3512
subst 3502 3423 3410 3435 3513
+ 3498 3394
+ 3500 2670
= 3516 3503
refl 3515
law 3518
subst 3517 3394 3408 3462 3519
= 3405 3466
= 2414 1
+ 126 3407
spec 3430 3407 3431
= 2414 3428
refl 2357
law 3526
subst 3525 2356 3407 3468 3527
subst 3522 3523 3498 3524 3528
refl 3404
law 3530
subst 3521 2357 3498 3529 3531
subst 3406 3515 3499 3520 3532
subst 3406 3499 3410 3514 3533
subst 3406 3410 3382 3497 3534
= 3402 3466
refl 3400
law 3537
subst 3536 3003 2357 869 3538
subst 3403 3404 3382 3535 3539
* 5 2032
+ 3408 471
+ 3541 3542
= 1 3402
+ 3541 471
+ 3545 3408
* 17 2353
+ 3547 728
+ 3548 3418
= 3549 1
+ 471 3408
+ 3541 3551
+ 728 3418
+ 3547 3553
+ 3547 1
= 3554 3555
+ 1 728
= 3440 3557
spec 15 471 869
spec 3558 3408 3559
refl 3552
law 3561
subst 3556 3551 3542 3560 3562
+ 3548 1
+ 3547 3440
= 3564 3565
* 111 2665
+ 3567 5
+ 3568 1
+ 3567 8
= 3569 3570
all 3571
spec 23 3541 869
spec 3572 471 3573
spec 3566 3408 3574
subst 3550 3552 3543 3563 3575
+ 3545 3394
+ 3548 2670
= 3578 3564
refl 3577
law 3580
subst 3579 3394 3408 3462 3581
= 3401 1
+ 471 3541
spec 3558 3541 3559
= 3401 3440
spec 3460 5 3461
refl 3003
law 3588
subst 3586 2354 3541 3587 3589
subst 3583 3584 3545 3585 3590
subst 3536 3003 3545 3591 3538
subst 3403 3577 3546 3582 3592
subst 3403 3546 3543 3576 3593
subst 3544 3400 3543 3594 3538
+ 3542 3541
+ 3418 728
+ 3597 3547
= 3598 1
+ 3408 3545
+ 3418 3555
+ 3418 1
+ 3547 3602
= 3601 3603
* 126 2665
+ 3605 8
+ 3605 1
+ 5 3607
= 3606 3608
all 3609
spec 34 3408 869
spec 3610 3541 3611
spec 3604 471 3612
+ 3408 3584
+ 728 3547
+ 3418 3615
= 3616 3602
refl 3614
law 3618
subst 3617 3584 3545 3585 3619
+ 3597 1
+ 3418 3440
= 3621 3622
+ 3605 5
+ 3624 1
= 3625 3606
all 3626
spec 23 3408 869
spec 3627 471 3628
spec 3623 3541 3629
subst 3599 3614 3600 3620 3630
subst 3599 3600 3543 3613 3631
+ 3542 2354
+ 3597 3391
= 3634 3621
refl 3633
law 3636
subst 3635 2354 3541 3587 3637
+ 1 3391
= 3398 3639
= 3397 1
= 3397 3440
refl 3395
law 3643
subst 3642 3394 3408 3462 3644
subst 3641 3551 3542 3560 3645
refl 3396
law 3647
subst 3640 3395 3542 3646 3648
subst 3399 3633 3596 3638 3649
subst 3399 3596 3543 3632 3650
subst 3399 3543 3400 3595 3651
subst 3399 3400 3382 3540 3652
= 3392 3639
refl 3388
law 3655
subst 3654 3387 3395 869 3656
subst 3393 3396 3382 3653 3657
* 111 2032
+ 3659 728
+ 3541 3660
= 1 3392
+ 3660 3541
* 126 2353
+ 3664 2032
+ 3665 3547
= 3666 1
+ 3541 728
+ 3659 3668
+ 3664 3555
+ 3664 1
+ 3547 3671
= 3670 3672
* 471 2665
+ 3674 8
+ 3674 1
+ 5 3676
= 3675 3677
all 3678
spec 34 3659 869
spec 3679 3541 3680
spec 3673 728 3681
+ 728 3541
+ 3659 3683
+ 2032 3547
+ 3664 3685
= 3686 3671
+ 2032 1
+ 1 2032
= 3688 3689
spec 15 728 869
spec 3690 3541 3691
refl 3684
law 3693
subst 3687 3683 3668 3692 3694
+ 3665 1
+ 3664 3688
= 3696 3697
+ 3674 5
+ 3699 1
= 3700 3675
all 3701
spec 23 3659 869
spec 3702 728 3703
spec 3698 3541 3704
subst 3667 3684 3669 3695 3705
subst 3667 3669 3661 3682 3706
+ 3660 2354
+ 3665 3391
= 3709 3696
refl 3708
law 3711
subst 3710 2354 3541 3587 3712
= 3390 1
+ 728 3659
spec 3690 3659 3691
= 3390 3688
spec 3460 111 3461
refl 3387
law 3719
subst 3717 3386 3659 3718 3720
subst 3714 3715 3660 3716 3721
subst 3654 3387 3660 3722 3656
subst 3393 3708 3663 3713 3723
subst 3393 3663 3661 3707 3724
subst 3662 3388 3661 3725 3656
+ 3541 3659
+ 728 3727
+ 3547 3664
+ 2032 3729
= 3730 1
+ 3541 3715
+ 2032 3664
+ 3547 3733
= 3734 3555
refl 3732
law 3736
subst 3735 3715 3660 3716 3737
+ 2032 3555
+ 3547 3688
= 3739 3740
+ 2353 8
+ 2353 1
+ 5 3743
= 3742 3744
all 3745
spec 34 728 869
spec 3746 3541 3747
spec 3741 3659 3748
subst 3731 3732 3661 3738 3749
= 3373 3688
= 3372 1
* 2032 623
* 2353 561
= 3754 1
+ 2354 3386
+ 3391 3389
= 3757 1
+ 3541 3386
+ 3547 3389
= 3760 3555
refl 3759
law 3762
subst 3761 3386 3659 3718 3763
+ 1 3389
= 3757 3765
refl 3756
law 3767
subst 3766 2354 3541 3587 3768
subst 3758 3759 3727 3764 3769
* 2353 25
+ 3391 2415
= 3771 3772
spec 3479 5 3480
spec 3773 111 3774
subst 3755 3756 3727 3770 3775
= 3372 2415
+ 1 126
= 127 3778
spec 15 111 869
spec 3779 5 3780
refl 3379
law 3782
subst 3777 134 623 3781 3783
subst 3752 3753 3727 3776 3784
refl 3380
law 3786
subst 3751 3379 3727 3785 3787
subst 3385 3728 3661 3750 3788
subst 3385 3661 3388 3726 3789
subst 3385 3388 3382 3658 3790
mp 3383 3384 3791
intro 3792
mp 3377 3378 3793
intro 3794
mp 3371 869 3795
intro 3796
gen 3797
mp 3351 869 3798
intro 3799
dne 3800
mp 3362 869 3801
intro 3802
gen 3803
mp 3354 869 3804
intro 3805
dne 3806
mp 3232 869 3807
intro 3808
gen 3809
mp 578 869 3810
intro 3811
dne 3812
mp 3225 869 3813
intro 3814
gen 3815
mp 581 869 3816
intro 3817
dne 3818
intro 3819
intro 3820
gen 3821
gen 3822
gen 3823
gen 3824
mp 664 3348 3825
intro 3826
= 8 111
imp 3828 83
all 3829
imp 3830 83
imp 3831 513
imp 120 3832
spec 213 5 869
spec 3833 1 3834
+ 5 126
= 492 3836
imp 3837 83
all 3838
imp 3839 83
imp 3840 120
imp 658 3841
+ 5 471
= 168 3843
imp 3844 83
all 3845
imp 3846 83
imp 3847 107
imp 1984 3848
all 3849
spec 631 17 869
spec 3850 5 3851
spec 3842 1 3852
mp 452 3853 869
= 112 623
imp 3855 83
all 3856
imp 3857 83
= 127 5
imp 3859 83
all 3860
imp 3861 83
imp 3862 1509
imp 2242 3863
= 470 17
imp 3865 83
all 3866
imp 3867 83
imp 107 2067
imp 3868 3869
all 3870
spec 124 6 869
spec 3871 17 3872
spec 3864 42 3873
mp 636 3874 869
spec 3856 1 869
mp 1324 3876 3488
intro 3877
mp 3858 3875 3878
mp 627 3854 3879
mp 107 3835 3880
= 7 564
imp 3882 83
all 3883
imp 3884 83
= 168 3836
imp 3886 83
all 3887
imp 3888 83
imp 3889 107
imp 651 3890
spec 3850 1 3851
spec 3891 5 3892
+ 126 565
= 2132 3894
imp 3895 83
all 3896
imp 3897 83
imp 3898 83
all 3899
imp 3900 83
imp 658 3901
= 3035 1968
imp 3903 83
all 3904
imp 3905 83
imp 3906 83
all 3907
imp 3908 83
imp 1984 3909
all 3910
spec 464 17 869
spec 3911 5 3912
spec 3902 1 3913
mp 452 3914 869
mp 461 3893 3915
= 112 564
imp 3917 83
all 3918
imp 3919 83
imp 3862 185
imp 1933 3921
+ 5 17
imp 107 1509
imp 1929 3924
all 3925
spec 124 192 869
spec 3926 17 3927
spec 3922 3923 3928
mp 249 3929 869
= 18 3923
spec 3918 5 869
spec 3486 5 3487
mp 3931 3932 3933
intro 3934
mp 3920 3930 3935
mp 3885 3916 3936
mp 203 3881 3937
intro 3938
intro 3939
intro 3940
gen 3941
gen 3942
gen 3943
mp 642 3827 3944
intro 3945
= 168 17
imp 3947 83
all 3948
imp 3949 83
spec 180 5 869
+ 623 1
= 3952 17
imp 3953 83
all 3954
imp 3955 83
= 492 561
imp 3957 83
all 3958
imp 3959 83
+ 561 1
= 3961 5
imp 3962 83
all 3963
imp 3964 83
imp 3965 1509
imp 3960 3966
spec 3871 42 3872
spec 3967 5 3968
mp 627 3969 869
imp 185 3965
imp 651 3971
+ 17 471
+ 3973 1
= 3974 5
imp 3975 83
all 3976
imp 3977 83
imp 185 3978
imp 1984 3979
all 3980
spec 621 17 869
spec 3981 1 3982
spec 3972 5 3983
mp 461 3984 3915
imp 120 83
imp 3986 249
spec 467 5 869
spec 3987 1 3988
mp 199 3989 869
mp 332 3985 3990
mp 3956 3970 3991
mp 3950 3951 3992
intro 3993
dne 3994
intro 3995
intro 3996
gen 3997
gen 3998
gen 3999
mp 632 3946 4000
intro 4001
= 25 167
imp 4003 83
all 4004
imp 4005 83
= 112 227
imp 4007 83
all 4008
imp 4009 83
imp 1509 120
imp 4010 4011
= 127 17
imp 4013 83
all 4014
imp 4015 83
imp 107 3862
imp 4016 4017
all 4018
spec 124 5 869
spec 4019 6 4020
spec 4012 1 4021
spec 101 5 869
mp 4006 4022 4023
mp 185 4024 869
+ 111 126
+ 4026 1
= 4027 17
imp 4028 83
all 4029
imp 4030 83
= 158 17
imp 4032 83
all 4033
imp 4034 83
= 4027 134
imp 4036 83
all 4037
imp 4038 83
+ 126 471
+ 4040 1
= 4041 132
imp 4042 83
all 4043
imp 4044 83
= 133 5
imp 4046 83
all 4047
imp 4048 83
= 4041 5
imp 4050 83
all 4051
imp 4052 83
imp 4049 4053
imp 4045 4054
+ 471 728
+ 4056 1
= 4057 17
imp 4058 83
all 4059
imp 4060 83
= 4057 5
imp 4062 83
all 4063
imp 4064 83
imp 107 4065
imp 4061 4066
all 4067
spec 124 564 869
spec 4068 25 4069
spec 4055 5 4070
= 112 111
imp 4072 83
all 4073
imp 4074 83
= 127 126
imp 4076 83
all 4077
imp 4078 83
= 3428 5
imp 4080 83
all 4081
imp 4082 83
+ 126 5
= 4041 4084
imp 4085 83
all 4086
imp 4087 83
imp 4083 4088
imp 4079 4089
= 3428 471
imp 4091 83
all 4092
imp 4093 83
+ 471 17
+ 4095 1
+ 471 5
= 4096 4097
imp 4098 83
all 4099
imp 4100 83
imp 107 4101
imp 4094 4102
all 4103
= 3440 111
imp 4105 83
all 4106
imp 4107 83
+ 728 17
+ 4109 1
= 4110 134
imp 4111 83
all 4112
imp 4113 83
imp 107 4114
imp 4108 4115
all 4116
all 4117
spec 143 17 869
spec 4118 17 4119
spec 4104 111 4120
spec 4090 1 4121
spec 91 17 869
mp 4075 4122 4123
= 565 5
imp 4125 83
all 4126
imp 4127 83
imp 191 4083
imp 4128 4129
spec 559 111 869
spec 4130 1 4131
+ 132 565
= 574 4133
imp 4134 83
all 4135
imp 4136 83
imp 4137 83
all 4138
imp 4139 83
imp 4140 2454
imp 2454 4140
imp 4142 83
imp 4141 4143
+ 4095 731
= 730 4145
imp 4146 83
all 4147
imp 4148 83
imp 4149 83
all 4150
imp 4151 83
imp 4152 4128
imp 4128 4152
imp 4154 83
imp 4153 4155
imp 4156 83
+ 596 2356
= 3043 4158
imp 4159 83
all 4160
imp 4161 83
imp 4162 83
all 4163
imp 4164 83
= 731 5
imp 4166 83
all 4167
imp 4168 83
imp 4165 4169
imp 4169 4165
imp 4171 83
imp 4170 4172
imp 4173 83
all 4174
spec 611 111 869
spec 4175 17 4176
spec 4157 1 4177
mp 4141 869 869
intro 4179
intro 4180
mp 4144 4178 4181
intro 4182
dne 4183
= 1 134
refl 25
law 4186
subst 4185 25 5 869 4187
subst 2890 5 25 4188 869
mp 4140 4184 4189
mp 2454 4132 4190
mp 191 4191 869
mp 3862 4124 4192
mp 4039 4071 4193
= 134 1
imp 4195 4049
spec 109 25 869
spec 4196 5 4197
mp 104 4198 869
mp 4035 4194 4199
intro 4200
= 111 1
imp 4202 83
imp 2067 4203
spec 188 17 869
spec 4204 5 4205
mp 1929 4206 869
= 3278 1
= 3278 112
subst 355 1 0 869 1058
refl 1332
law 4211
subst 4209 0 1 4210 4212
subst 4208 25 5 869 4213
= 1 3278
subst 4215 1332 17 3269 4212
subst 4202 1332 5 4214 4216
mp 37 4207 4217
intro 4218
mp 191 4201 4219
mp 4031 869 4220
intro 4221
gen 4222
mp 106 4025 4223
intro 4224
dne 4225
intro 4226
intro 4227
gen 4228
gen 4229
gen 4230
mp 622 4002 4231
intro 4232
imp 2461 2454
spec 440 17 869
spec 4234 1 4235
+ 596 442
+ 3278 444
= 4237 4238
imp 4239 83
all 4240
imp 4241 83
imp 4242 83
all 4243
imp 4244 83
+ 564 562
+ 1332 565
= 4246 4247
imp 4248 83
all 4249
imp 4250 83
imp 4251 83
all 4252
imp 4253 83
= 643 2256
imp 4255 83
all 4256
imp 4257 83
imp 4258 83
all 4259
imp 4260 83
imp 4254 4261
+ 561 729
+ 564 731
= 4263 4264
imp 4265 83
all 4266
imp 4267 83
imp 4268 83
all 4269
imp 4270 83
imp 4271 1975
all 4272
+ 561 2354
+ 564 2356
= 4274 4275
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
= 2852 3051
imp 4283 83
all 4284
imp 4285 83
imp 4286 83
all 4287
imp 4288 83
imp 4282 4289
all 4290
all 4291
spec 586 17 869
spec 4292 1 4293
spec 4273 0 4294
spec 4262 5 4295
+ 126 111
+ 4297 562
= 4298 644
imp 4299 83
all 4300
imp 4301 83
imp 4302 83
all 4303
imp 4304 83
= 1 1332
refl 1330
law 4307
subst 4306 1330 5 1336 4308
refl 8
law 4310
spec 3902 8 3913
mp 604 4312 869
subst 3901 8 8 4311 4313
subst 4305 5 1330 4309 4314
mp 4245 4296 4315
mp 2120 4236 4316
intro 4317
mp 605 869 4318
= 4237 454
imp 4320 83
all 4321
imp 4322 83
imp 4323 83
all 4324
imp 4325 83
+ 4297 565
= 2132 4327
imp 4328 83
all 4329
imp 4330 83
imp 4331 83
all 4332
imp 4333 83
imp 4305 4334
spec 3911 8 3912
spec 4335 5 4336
+ 126 0
+ 4338 565
= 2132 4339
imp 4340 83
all 4341
imp 4342 83
imp 4343 83
all 4344
imp 4345 83
imp 4261 4254
imp 1975 4271
all 4348
imp 4289 4282
all 4350
all 4351
spec 591 17 869
spec 4352 1 4353
spec 4349 0 4354
spec 4347 5 4355
spec 2462 1 2463
mp 415 4357 869
mp 2120 4356 4358
subst 4346 8 8 4311 4359
subst 4305 1330 5 1336 4360
mp 4326 4337 4361
intro 4362
mp 606 4319 4363
intro 4364
gen 4365
gen 4366
gen 4367
mp 612 4233 4368
intro 4369
= 443 2113
imp 4371 83
all 4372
imp 4373 83
imp 4374 83
all 4375
imp 4376 83
* 111 0
+ 17 4378
= 4379 427
imp 4380 83
all 4381
imp 4382 83
spec 4375 0 869
= 3329 1800
spec 4381 1 869
= 4379 1
= 147 1
+ 0 147
= 1 4389
= 4389 1
+ 0 1451
spec 3 1451 869
= 4389 2
* 1 111
= 309 4395
spec 66 17 869
spec 4396 1 4397
refl 1800
law 4399
subst 4394 70 1451 4398 4400
subst 4391 4392 1451 4393 4401
subst 4390 1800 1451 4402 4400
subst 4388 1451 1800 4403 4398
= 1 147
refl 70
law 4406
subst 4405 70 5 869 4407
subst 513 70 1800 4404 4408
= 4379 25
mul0 17
law 4411
refl 3329
law 4413
subst 4410 2542 0 4412 4414
subst 4387 1330 5 1336 4415
subst 4387 5 1800 4409 4416
mp 4385 4386 4417
intro 4418
mp 4383 4384 4419
intro 4420
mp 4377 869 4421
intro 4422
gen 4423
mp 437 869 4424
intro 4425
dne 4426
intro 4427
gen 4428
gen 4429
mp 595 4370 4430
intro 4431
+ 111 471
+ 4433 729
+ 4026 731
= 4434 4435
imp 4436 83
all 4437
imp 4438 83
imp 4439 83
all 4440
imp 4441 83
+ 126 728
+ 4443 2354
+ 4040 2356
= 4444 4445
imp 4446 83
all 4447
imp 4448 83
imp 4449 83
all 4450
imp 4451 83
* 728 17
+ 4433 4453
= 4454 4435
imp 4455 83
all 4456
imp 4457 83
spec 4450 5 869
spec 4456 1 869
= 4454 1
+ 17 574
+ 471 4453
+ 111 4463
= 4464 1
+ 17 575
+ 111 1967
= 4467 1
* 1 471
+ 4469 564
+ 4026 729
= 1 4471
= 4471 1
+ 564 4469
* 5 728
+ 4026 4475
= 4476 1
+ 4469 111
+ 17 4478
+ 4475 1
+ 111 4480
+ 4475 112
= 4481 4482
+ 126 8
+ 5 127
= 4484 4485
all 4486
spec 34 17 869
spec 4487 4469 4488
spec 4483 111 4489
+ 111 4469
+ 17 4491
+ 126 4475
+ 111 4493
= 4494 112
spec 3779 4469 3780
refl 4492
law 4497
subst 4495 4491 4478 4496 4498
+ 111 127
= 4027 4500
+ 4084 1
= 4502 4484
all 4503
spec 23 17 869
spec 4504 111 4505
spec 4501 4469 4506
subst 4477 4492 4479 4499 4507
subst 4477 4479 4470 4490 4508
= 4471 4027
* 1 728
= 731 4511
spec 66 471 869
spec 4512 1 4513
refl 566
law 4515
subst 4510 565 4469 4514 4516
subst 4473 4474 4470 4509 4517
subst 4472 566 4470 4518 4516
= 4467 112
= 1967 1
= 1967 127
refl 575
law 4523
subst 4522 565 4469 4514 4524
subst 4521 4491 4478 4496 4525
refl 4466
law 4527
subst 4520 575 4478 4526 4528
subst 4468 4479 4470 4490 4529
subst 4468 4470 566 4519 4530
= 4464 112
refl 4462
law 4533
subst 4532 574 575 869 4534
subst 4465 4466 566 4531 4535
* 5 471
+ 4537 561
= 1 4464
+ 4537 126
+ 17 4540
* 17 728
+ 4542 1
+ 111 4543
+ 4542 112
= 4544 4545
spec 4487 4537 4488
spec 4546 126 4547
= 4463 1
+ 126 4537
spec 3430 4537 3431
= 4463 3428
spec 4512 5 4513
refl 574
law 4554
subst 4552 562 4537 4553 4555
subst 4549 4550 4540 4551 4556
subst 4532 574 4540 4557 4534
subst 4465 4541 4538 4548 4558
subst 4539 4462 4538 4559 4534
+ 561 4537
+ 4433 4542
= 4562 1
+ 17 4550
+ 471 4542
+ 111 4565
= 4566 112
refl 4564
law 4568
subst 4567 4550 4540 4551 4569
+ 4433 1
+ 111 3428
= 4571 4572
spec 4504 126 4505
spec 4573 4537 4574
subst 4563 4564 4541 4570 4575
subst 4563 4541 4538 4548 4576
= 4454 4571
refl 563
law 4579
subst 4578 562 4537 4553 4580
subst 4461 4561 4538 4577 4581
subst 4461 4538 4462 4560 4582
subst 4461 4462 566 4536 4583
mp 567 4460 4584
intro 4585
mp 4458 4459 4586
intro 4587
mp 4452 869 4588
intro 4589
gen 4590
mp 578 869 4591
intro 4592
dne 4593
mp 4442 869 4594
intro 4595
gen 4596
mp 581 869 4597
intro 4598
dne 4599
intro 4600
gen 4601
gen 4602
gen 4603
gen 4604
mp 592 4432 4605
intro 4606
= 4463 732
imp 4608 83
all 4609
imp 4610 83
spec 3000 5 869
spec 4609 1 869
= 4462 4466
+ 1 4463
+ 1 1967
= 4615 4616
= 4463 1967
imp 4617 4618
+ 1 3387
= 4620 13
= 3387 5
imp 4621 4622
all 4623
spec 46 574 869
spec 4624 575 4625
spec 4619 17 4626
= 1 4467
subst 4628 4466 4470 4530 4528
subst 4473 4470 4466 4629 4518
subst 4461 566 4466 4630 869
= 1 4454
subst 4632 563 4538 4582 4580
subst 4465 4538 563 4633 4559
subst 4465 563 4466 4631 4634
mp 4614 4627 4635
mp 576 4613 4636
intro 4637
mp 4611 4612 4638
intro 4639
mp 3002 869 4640
intro 4641
gen 4642
mp 569 869 4643
intro 4644
dne 4645
mp 739 869 4646
intro 4647
gen 4648
mp 572 869 4649
intro 4650
dne 4651
intro 4652
gen 4653
gen 4654
gen 4655
gen 4656
mp 587 4607 4657
intro 4658
+ 147 1
= 4660 17
imp 4661 83
all 4662
imp 4663 83
= 112 147
imp 4665 83
all 4666
imp 4667 83
= 127 145
imp 4669 83
all 4670
imp 4671 83
= 146 5
imp 4673 83
all 4674
imp 4675 83
imp 4676 3862
imp 4672 4677
= 3428 17
imp 4679 83
all 4680
imp 4681 83
imp 107 4083
imp 4682 4683
all 4684
spec 124 17 869
spec 4685 70 4686
spec 4678 5 4687
= 127 442
imp 4689 83
all 4690
imp 4691 83
imp 219 4692
spec 555 17 869
spec 4693 1 4694
spec 2765 1 2766
spec 96 1 869
mp 96 4696 4697
subst 190 0 1 869 2534
mp 190 869 4699
intro 4700
mp 1749 4698 4701
mp 219 4695 4702
mp 4668 4688 4703
imp 4388 4676
spec 109 70 869
spec 4705 5 4706
mp 435 4707 869
mp 4664 4704 4708
intro 4709
= 147 309
subst 4711 1 0 869 4407
subst 4388 2542 0 4412 4712
subst 513 70 0 4713 4408
mp 265 869 4714
intro 4715
mp 191 4710 4716
mp 116 869 4717
intro 4718
gen 4719
mp 437 869 4720
intro 4721
dne 4722
intro 4723
intro 4724
gen 4725
gen 4726
mp 560 4659 4727
intro 4728
* 17 51
+ 4730 1
= 4731 69
imp 4732 83
all 4733
imp 4734 83
= 25 4730
imp 4736 83
all 4737
imp 4738 83
* 111 51
= 112 4740
imp 4741 83
all 4742
imp 4743 83
+ 4740 1
= 4745 5
imp 4746 83
all 4747
imp 4748 83
imp 4749 120
imp 4744 4750
* 5 51
spec 4019 4752 4020
spec 4751 59 4753
= 5 4752
imp 513 120
spec 109 5 869
spec 4756 4752 4757
= 1 4730
spec 53 5 869
refl 4752
law 4761
subst 4759 4752 5 4760 4762
mp 4755 4758 4763
mp 4739 4754 4764
= 25 17
imp 4766 83
all 4767
imp 4768 83
= 4745 147
imp 4770 83
all 4771
imp 4772 83
imp 219 4773
imp 4075 4774
= 146 442
imp 4776 83
all 4777
imp 4778 83
imp 107 4779
imp 4079 4780
all 4781
= 3428 111
imp 4783 83
all 4784
imp 4785 83
+ 2598 1
= 4787 147
imp 4788 83
all 4789
imp 4790 83
imp 107 4791
imp 4786 4792
all 4793
all 4794
spec 156 5 869
spec 4795 5 4796
spec 4782 51 4797
spec 4775 1 4798
spec 91 5 869
mp 4769 4799 4800
mp 219 4801 869
mp 4735 4765 4802
intro 4803
gen 4804
gen 4805
mp 556 4729 4806
intro 4807
= 4660 126
imp 4809 83
imp 274 4810
imp 4811 83
imp 4812 83
all 4813
imp 4814 83
imp 270 4815
imp 4816 83
imp 2185 4817
imp 4818 83
imp 4819 83
all 4820
imp 1024 83
imp 249 4822
imp 4823 83
imp 4824 83
all 4825
imp 4826 83
imp 297 4827
imp 4828 83
imp 293 4829
imp 4830 83
imp 4831 83
all 4832
imp 4833 83
spec 305 17 869
spec 4834 5 4835
= 443 2145
imp 4837 83
all 4838
imp 4839 83
imp 4840 83
all 4841
imp 4842 83
spec 4841 1 869
+ 111 2542
= 3330 4845
spec 540 0 869
= 426 1
+ 147 17
= 4849 1
+ 126 4378
= 1 4851
= 4851 1
= 4851 127
refl 4845
law 4855
subst 4854 2542 0 4412 4856
subst 4853 3278 111 3280 4857
subst 4852 4845 111 4858 4856
= 146 471
imp 4860 83
imp 506 4861
imp 4862 83
imp 4863 83
all 4864
imp 4865 83
imp 2209 4866
imp 4867 83
imp 2510 4868
imp 4869 83
imp 2204 983
= 2210 471
imp 4872 83
all 4873
imp 4874 83
imp 4875 83
imp 274 4876
imp 4877 83
imp 2209 4878
imp 4879 83
imp 4871 4880
imp 4881 83
imp 4882 4809
imp 4870 4883
imp 692 265
= 4787 728
imp 4886 83
imp 2340 4887
imp 4888 83
imp 4889 83
all 4890
imp 4891 83
imp 698 4892
imp 4893 83
imp 4885 4894
imp 4895 83
imp 692 1011
= 716 728
imp 4898 83
all 4899
imp 4900 83
imp 4901 83
imp 506 4902
imp 4903 83
imp 698 4904
imp 4905 83
imp 4897 4906
imp 4907 83
imp 4908 508
imp 4896 4909
all 4910
= 276 2032
imp 4912 83
imp 274 4913
imp 4914 83
imp 4915 83
all 4916
imp 4917 83
imp 270 4918
imp 4919 83
imp 266 4920
imp 4921 83
= 1 728
imp 264 4923
= 310 2032
imp 4925 83
all 4926
imp 4927 83
imp 4928 83
imp 249 4929
imp 4930 83
imp 270 4931
imp 4932 83
imp 4924 4933
imp 4934 83
= 250 728
imp 4935 4936
imp 4922 4937
all 4938
all 4939
spec 536 111 869
spec 4940 17 4941
spec 4911 1 4942
spec 4884 5 4943
mp 4819 4944 869
mp 764 4945 869
subst 4850 111 4845 4859 4946
+ 1451 5
= 1 4849
= 4849 42
refl 333
law 4951
subst 4950 70 1451 4398 4952
subst 4949 333 4948 4953 4952
+ 5 1451
spec 1324 1451 1325
= 426 25
refl 3330
law 4958
subst 4957 70 1451 4398 4959
subst 4848 4955 4948 4956 4960
subst 4848 4948 333 4954 4961
subst 4848 333 4845 4947 4962
mp 4846 4847 4963
intro 4964
mp 542 4844 4965
intro 4966
mp 4843 869 4967
intro 4968
gen 4969
mp 4821 4836 4970
intro 4971
dne 4972
intro 4973
gen 4974
gen 4975
gen 4976
mp 549 4808 4977
intro 4978
imp 2204 264
+ 497 1
= 4981 471
imp 4982 83
imp 506 4983
imp 4984 83
imp 4985 83
all 4986
imp 4987 83
imp 2209 4988
imp 4989 83
imp 4980 4990
imp 4991 83
imp 4882 280
imp 4992 4993
imp 2209 4994
imp 4908 511
imp 4896 4996
imp 698 4997
all 4998
imp 4936 83
imp 249 5000
imp 5001 83
imp 4935 5002
imp 4922 5003
imp 270 5004
all 5005
all 5006
spec 530 111 869
spec 5007 17 5008
spec 4999 5 5009
spec 4995 1 5010
mp 270 5011 2817
mp 287 5012 869
mp 321 5013 869
mp 251 869 869
intro 5015
intro 5016
mp 253 5014 5017
intro 5018
dne 5019
mp 251 869 5020
intro 5021
+ 275 5
= 5023 1
spec 3 1 869
= 5023 13
= 275 1
= 275 1451
refl 69
law 5029
subst 5028 17 0 869 5030
subst 5027 675 0 3282 5031
refl 250
law 5033
subst 5026 69 0 5032 5034
subst 5024 2 1 5025 5035
subst 5024 1 111 2828 5036
mp 251 869 5037
intro 5038
mp 2569 5022 5039
intro 5040
dne 5041
intro 5042
intro 5043
gen 5044
gen 5045
gen 5046
gen 5047
mp 537 4979 5048
intro 5049
mp 284 869 869
intro 5051
intro 5052
mp 286 869 5053
intro 5054
dne 5055
mp 270 5056 869
= 5023 126
imp 5058 83
imp 1933 5059
imp 5060 83
* 471 126
+ 5062 1
= 5063 728
imp 5064 83
imp 2340 5065
imp 5066 83
= 5 17
imp 5068 83
imp 4202 5069
+ 497 5
= 5071 471
imp 5072 83
imp 702 5073
imp 5074 83
+ 5062 17
= 5076 728
imp 5077 83
imp 2864 5078
imp 5079 83
imp 2608 2660
imp 5080 5081
= 470 2032
imp 5083 83
all 5084
imp 5085 83
* 728 471
+ 5087 111
= 5088 2032
imp 5089 83
imp 5086 5090
imp 5091 83
= 471 5
imp 5093 4203
imp 5094 83
imp 2631 5095
imp 5092 5096
all 5097
* 2032 728
+ 5099 17
= 5100 2353
imp 5101 83
imp 2642 5102
imp 5103 83
= 728 5
imp 5105 514
imp 5106 83
imp 2657 5107
imp 5104 5108
all 5109
all 5110
spec 2689 111 2706
spec 5111 5 5112
spec 5098 1 5113
spec 5082 17 5114
mp 5075 5115 869
mp 2581 5116 869
mp 5068 869 869
intro 5118
intro 5119
mp 5070 5117 5120
intro 5121
dne 5122
subst 5067 5 17 5123 869
intro 5124
mp 2581 5125 2722
mp 502 869 5126
intro 5127
gen 5128
mp 2574 869 5129
intro 5130
dne 5131
intro 5132
mp 2575 5133 2736
intro 5134
mp 1933 5135 2744
intro 5136
mp 2209 2757 869
mp 2578 5137 5138
intro 5139
mp 277 869 869
intro 5141
intro 5142
mp 279 869 5143
intro 5144
dne 5145
mp 277 5140 5146
intro 5147
mp 274 869 869
intro 5149
intro 5150
mp 279 869 5151
intro 5152
dne 5153
mp 274 5148 5154
intro 5155
mp 280 5156 869
mp 5061 869 5157
intro 5158
gen 5159
mp 282 5057 5160
intro 5161
dne 5162
intro 5163
intro 5164
intro 5165
gen 5166
gen 5167
gen 5168
gen 5169
mp 531 5050 5170
intro 5171
= 471 192
imp 5173 83
all 5174
spec 220 126 869
spec 2069 126 2074
mp 2059 5177 2084
intro 2720
intro 5179
mp 501 869 5180
intro 5181
dne 5182
mp 496 5178 5183
mp 698 5176 5184
= 126 17
imp 512 83
imp 5186 5187
imp 5188 83
= 470 6
imp 5190 83
all 5191
imp 5192 83
* 192 126
+ 5194 111
= 5195 728
imp 5196 83
imp 5193 5197
imp 5198 83
* 192 17
+ 5200 5
= 5201 728
imp 5202 83
imp 172 5203
imp 5204 83
= 112 471
imp 5206 83
all 5207
imp 5208 83
= 3440 5
imp 5210 83
all 5211
imp 5212 83
= 8 728
imp 5214 83
all 5215
imp 5216 83
imp 5217 2632
imp 5213 5218
spec 213 126 869
spec 5219 17 5220
= 492 167
imp 5222 83
all 5223
imp 5224 83
* 6 111
+ 5226 17
= 5227 2032
+ 58 126
= 5229 2032
= 8 126
imp 5231 83
all 5232
imp 5233 83
imp 5230 5234
imp 5228 5235
imp 5225 5236
= 470 227
imp 5238 83
all 5239
imp 5240 83
* 167 5
+ 5242 111
= 5243 2353
* 167 1
+ 5245 471
= 5246 2353
imp 5247 203
imp 5244 5248
imp 5241 5249
all 5250
= 2593 469
imp 5252 83
all 5253
imp 5254 83
* 227 5
+ 5256 126
= 5257 2665
+ 232 17
= 5259 2665
imp 5260 203
imp 5258 5261
imp 5255 5262
all 5263
all 5264
= 478 2690
= 481 2690
imp 5267 203
imp 5266 5268
imp 476 5269
all 5270
all 5271
all 5272
v n11
= 478 5274
= 481 5274
imp 5276 203
imp 5275 5277
imp 476 5278
all 5279
all 5280
all 5281
all 5282
spec 490 728 869
spec 5283 1 5284
spec 5273 5 5285
spec 5265 111 5286
spec 5251 17 5287
spec 5237 126 5288
mp 172 5289 869
mp 5202 5290 869
mp 5196 5291 869
mp 4786 5221 5292
= 2593 167
imp 5294 83
all 5295
imp 5296 83
* 6 471
+ 5298 126
= 5299 2032
+ 58 17
= 5301 2032
imp 5302 5217
imp 5300 5303
imp 5297 5304
= 2616 227
imp 5306 83
all 5307
imp 5308 83
+ 5242 471
= 5310 2353
+ 5245 111
= 5312 2353
imp 5313 203
imp 5311 5314
imp 5309 5315
all 5316
s 2032
+ 5318 1
= 5319 469
imp 5320 83
all 5321
imp 5322 83
+ 5256 728
= 5324 2665
imp 5325 5261
imp 5323 5326
all 5327
all 5328
spec 5273 111 5285
spec 5329 5 5330
spec 5317 126 5331
spec 5305 17 5332
mp 5193 5333 869
mp 5196 5334 869
mp 5202 5335 869
mp 5209 5293 5336
mp 5186 869 5337
+ 5194 5
= 5195 5339
= 3778 42
imp 5341 5186
= 3429 13
imp 5343 5093
all 5344
spec 46 111 869
spec 5345 5 5346
spec 5342 5194 5347
= 5299 1
= 2032 1
= 5227 5301
refl 126
law 5352
subst 1011 126 17 5337 5353
refl 5201
law 5355
subst 5351 17 126 5354 5356
= 1 5227
subst 5358 5201 728 869 5356
subst 5350 5201 5339 5357 5359
subst 5349 728 5339 5360 869
mp 5340 5348 5361
mp 512 5338 5362
intro 5363
intro 5364
mp 5202 869 869
intro 5366
intro 5367
mp 5204 869 5368
intro 5369
dne 5370
mp 5202 5365 5371
intro 5372
mp 172 869 869
intro 5374
intro 5375
mp 5204 869 5376
intro 5377
dne 5378
mp 172 5373 5379
intro 5380
+ 4395 17
= 5382 2032
imp 5383 83
imp 1509 5384
imp 5385 83
subst 5386 471 192 869 869
mp 5205 5381 5387
intro 5388
mp 5196 869 869
intro 5390
intro 5391
mp 5198 869 5392
intro 5393
dne 5394
mp 5196 5389 5395
intro 5396
mp 5193 869 869
intro 5398
intro 5399
mp 5198 869 5400
intro 5401
dne 5402
mp 5193 5397 5403
intro 5404
= 2593 5
imp 5406 83
all 5407
imp 5408 83
+ 4469 126
= 5410 2032
imp 5411 83
imp 5409 5412
imp 5413 83
subst 5414 471 192 869 869
mp 5199 5405 5415
mp 5189 869 5416
intro 5417
gen 5418
mp 5175 5185 5419
intro 5420
dne 5421
intro 5422
intro 5423
gen 5424
gen 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 524 5172 5430
intro 5431
* 472 17
+ 5433 126
s 5434
+ 5435 1
= 5436 5434
imp 5437 83
all 5438
imp 5439 83
spec 180 478 869
* 472 5
+ 5442 111
+ 5443 1
= 5444 5434
imp 5445 83
all 5446
imp 5447 83
= 5436 5443
imp 5449 83
all 5450
imp 5451 83
* 2615 111
+ 5453 471
s 5454
+ 5455 1
* 2615 17
+ 5457 126
= 5456 5458
imp 5459 83
all 5460
imp 5461 83
+ 5458 1
= 5463 5
imp 5464 83
all 5465
imp 5466 83
= 5456 5
imp 5468 83
all 5469
imp 5470 83
imp 5467 5471
imp 5462 5472
* 5318 126
+ 5474 728
s 5475
+ 5476 1
= 5477 17
imp 5478 83
all 5479
imp 5480 83
= 5477 5
imp 5482 83
all 5483
imp 5484 83
imp 107 5485
imp 5481 5486
all 5487
s 478
spec 124 5489 869
spec 5488 481 5490
spec 5473 478 5491
+ 5433 472
+ 5493 1
= 5494 5443
imp 5495 83
all 5496
imp 5497 83
= 5436 5493
imp 5499 83
all 5500
imp 5501 83
+ 5453 2615
= 5456 5503
imp 5504 83
all 5505
imp 5506 83
+ 5503 1
= 5508 5
imp 5509 83
all 5510
imp 5511 83
imp 5512 5471
imp 5507 5513
+ 477 469
spec 5488 5515 5490
spec 5514 481 5516
+ 5433 469
+ 5518 1
= 5519 5493
imp 5520 83
all 5521
imp 5522 83
= 5436 5518
imp 5524 83
all 5525
imp 5526 83
+ 5453 472
= 5456 5528
imp 5529 83
all 5530
imp 5531 83
+ 5528 1
= 5533 5
imp 5534 83
all 5535
imp 5536 83
imp 5537 5471
imp 5532 5538
+ 477 227
spec 5488 5540 5490
spec 5539 5515 5541
= 5489 5540
= 5435 1
imp 5544 5471
spec 109 5489 869
spec 5545 5540 5546
= 1 5518
addS 477 111
law 5549
refl 5540
law 5551
subst 5548 5540 5489 5550 5552
mp 5543 5547 5553
mp 5527 5542 5554
+ 5433 1
= 5556 5433
imp 5557 83
all 5558
imp 5559 83
+ 5453 1
= 5561 5453
imp 5562 83
all 5563
imp 5564 83
+ 5453 5
= 5533 5566
imp 5567 83
all 5568
imp 5569 83
imp 5409 5570
imp 5565 5571
+ 5474 1
= 5573 5474
imp 5574 83
all 5575
imp 5576 83
+ 5474 17
+ 5578 1
+ 5474 5
= 5579 5580
imp 5581 83
all 5582
imp 5583 83
imp 107 5584
imp 5577 5585
all 5586
s 2353
* 5588 471
+ 5589 1
= 5590 111
imp 5591 83
all 5592
imp 5593 83
+ 5589 17
+ 5595 1
= 5596 134
imp 5597 83
all 5598
imp 5599 83
imp 107 5600
imp 5594 5601
all 5602
all 5603
spec 143 477 869
spec 5604 477 5605
spec 5587 227 5606
spec 5572 469 5607
spec 91 477 869
mp 5560 5608 5609
mp 476 5610 869
mp 5523 5555 5611
mp 5502 5517 5612
+ 5442 1
= 5614 5443
imp 5615 83
all 5616
imp 5617 83
= 5494 5442
imp 5619 83
all 5620
imp 5621 83
= 5508 5457
imp 5623 83
all 5624
imp 5625 83
+ 5457 1
= 5627 5
imp 5628 83
all 5629
imp 5630 83
imp 5631 5512
imp 5626 5632
+ 5474 5318
+ 5634 1
= 5635 17
imp 5636 83
all 5637
imp 5638 83
= 5635 5
imp 5640 83
all 5641
imp 5642 83
imp 107 5643
imp 5639 5644
all 5645
spec 124 5515 869
spec 5646 480 5647
spec 5633 481 5648
* 472 167
+ 5650 1
= 5651 5442
imp 5652 83
all 5653
imp 5654 83
= 5494 5650
imp 5656 83
all 5657
imp 5658 83
* 2615 227
= 5508 5660
imp 5661 83
all 5662
imp 5663 83
+ 5660 1
= 5665 5
imp 5666 83
all 5667
imp 5668 83
imp 5669 5512
imp 5664 5670
* 469 6
spec 5646 5672 5647
spec 5671 480 5673
= 5515 5672
= 5493 1
imp 5676 5512
spec 109 5515 869
spec 5677 5672 5678
= 1 5650
mulS 469 5
law 5681
refl 5672
law 5683
subst 5680 5672 5515 5682 5684
mp 5675 5679 5685
mp 5659 5674 5686
= 2593 472
imp 5688 83
all 5689
imp 5690 83
= 2616 2615
imp 5692 83
all 5693
imp 5694 83
* 2615 5
= 5665 5696
imp 5697 83
all 5698
imp 5699 83
imp 1509 5700
imp 5695 5701
= 5319 5318
imp 5703 83
all 5704
imp 5705 83
* 5318 17
+ 5707 1
* 5318 5
= 5708 5709
imp 5710 83
all 5711
imp 5712 83
imp 107 5713
imp 5706 5714
all 5715
+ 5588 1
= 5717 111
imp 5718 83
all 5719
imp 5720 83
* 5588 17
+ 5722 1
= 5723 147
imp 5724 83
all 5725
imp 5726 83
imp 107 5727
imp 5721 5728
all 5729
all 5730
spec 156 469 869
spec 5731 469 5732
spec 5716 6 5733
spec 5702 1 5734
spec 91 469 869
mp 5691 5735 5736
mp 185 5737 869
mp 5655 5687 5738
mp 5622 5649 5739
= 481 481
spec 5616 17 869
refl 481
law 5743
mp 5741 5742 5744
intro 5745
mp 5618 5740 5746
mp 5498 5613 5747
mp 5452 5492 5748
= 481 478
= 5443 1
imp 5751 5467
spec 109 481 869
spec 5752 478 5753
= 1 5434
refl 478
law 5756
subst 5755 478 471 869 5757
subst 5751 471 478 5758 869
mp 5750 5754 5759
mp 5448 5749 5760
mp 5440 5441 5761
intro 5762
mp 185 5763 1543
intro 5764
dne 5765
intro 5766
intro 5767
intro 5768
gen 5769
gen 5770
gen 5771
gen 5772
gen 5773
gen 5774
mp 491 5432 5775
intro 5776
imp 355 83
spec 209 1 869
spec 208 5 5779
imp 3986 3831
spec 205 5 869
spec 5781 1 5782
mp 199 5783 869
mp 203 5780 5784
spec 4756 1 4757
subst 355 1 5 869 1058
mp 103 5786 5787
mp 107 869 5788
intro 5789
mp 5778 5785 5790
intro 5791
gen 5792
gen 5793
mp 468 5777 5794
intro 5795
= 643 3894
imp 5797 83
all 5798
imp 5799 83
imp 5800 83
all 5801
imp 5802 83
= 1967 2891
imp 5804 83
all 5805
imp 5806 83
imp 5807 83
all 5808
imp 5809 83
spec 5808 1 869
= 445 443
spec 5798 5 869
+ 126 2598
= 1 5814
refl 443
law 5816
subst 5815 443 445 869 5817
mp 5812 5813 5818
intro 5819
mp 5800 5811 5820
intro 5821
mp 5810 869 5822
intro 5823
gen 5824
mp 448 869 5825
intro 5826
dne 5827
mp 5803 869 5828
intro 5829
gen 5830
mp 451 869 5831
intro 5832
dne 5833
intro 5834
gen 5835
gen 5836
gen 5837
mp 465 5796 5838
intro 5839
= 444 111
imp 5841 83
all 5842
imp 5843 83
+ 111 145
= 444 5845
imp 5846 83
all 5847
imp 5848 83
= 444 145
imp 5850 83
all 5851
imp 5852 83
= 565 4084
imp 5854 83
all 5855
imp 5856 83
= 565 126
imp 5858 83
all 5859
imp 5860 83
imp 5857 5861
imp 4128 5862
= 731 18
imp 5864 83
all 5865
imp 5866 83
= 731 17
imp 5868 83
all 5869
imp 5870 83
imp 5867 5871
imp 4169 5872
all 5873
spec 424 111 869
spec 5874 17 5875
spec 5863 147 5876
= 147 147
spec 5851 5 869
refl 147
law 5880
mp 5878 5879 5881
intro 5882
mp 5853 5877 5883
= 309 426
spec 5847 1 869
= 442 1
= 1 5845
refl 426
law 5889
subst 5888 426 427 869 5890
+ 0 442
= 1 5892
= 5892 1
+ 0 4395
spec 3 4395 869
= 5892 2
* 1 126
= 444 5898
spec 66 111 869
spec 5899 1 5900
refl 427
law 5902
subst 5897 309 4395 5901 5903
subst 5894 5895 4395 5896 5904
subst 5893 427 4395 5905 5903
subst 5887 4395 427 5906 5901
subst 5887 427 426 5891 5907
mp 5885 5886 5908
intro 5909
mp 5849 5884 5910
mp 5844 869 5911
intro 5912
gen 5913
mp 430 869 5914
intro 5915
dne 5916
mp 407 869 5917
intro 5918
gen 5919
mp 433 869 5920
intro 5921
dne 5922
intro 5923
gen 5924
gen 5925
mp 441 5840 5926
intro 5927
= 309 3923
imp 5929 83
all 5930
imp 5931 83
= 444 17
imp 5933 83
all 5934
imp 5935 83
= 444 18
imp 5937 83
all 5938
imp 5939 83
imp 5940 2454
imp 5936 5941
= 565 17
imp 5943 83
all 5944
imp 5945 83
= 565 18
imp 5947 83
all 5948
imp 5949 83
imp 5950 4128
imp 5946 5951
all 5952
spec 419 17 869
spec 5953 1 5954
spec 5942 5 5955
mp 415 5956 869
spec 1324 1 1325
subst 2454 8 13 5958 869
mp 5932 5957 5959
intro 5960
intro 5961
gen 5962
gen 5963
gen 5964
mp 425 5928 5965
intro 5966
= 444 596
imp 5968 83
all 5969
= 565 111
imp 5971 83
all 5972
imp 5973 83
+ 4297 1
= 5975 126
imp 5976 83
all 5977
imp 5978 83
refl 17
law 5980
subst 307 17 0 869 5981
spec 86 126 869
subst 4169 0 17 5982 5983
intro 5984
= 112 0
imp 5986 83
all 5987
imp 5988 83
spec 402 17 869
+ 0 126
= 4027 5991
imp 5992 83
all 5993
imp 5994 83
+ 0 5
= 4502 5996
imp 5997 83
all 5998
imp 5999 83
= 127 0
imp 6001 83
all 6002
imp 6003 83
imp 6000 6004
+ 4097 1
= 6006 18
imp 6007 83
all 6008
imp 6009 83
imp 6010 4682
all 6011
spec 165 17 869
spec 6012 0 6013
spec 6005 111 6014
= 5975 5991
imp 6016 83
all 6017
imp 6018 83
= 4027 4297
imp 6020 83
all 6021
imp 6022 83
+ 471 126
= 4041 6024
imp 6025 83
all 6026
imp 6027 83
+ 6024 1
= 6029 5
imp 6030 83
all 6031
imp 6032 83
imp 6033 4053
imp 6028 6034
+ 0 111
spec 4068 596 4069
spec 6035 6036 6037
= 564 596
= 4026 1
imp 6040 4053
spec 109 564 869
spec 6041 596 6042
= 1 4297
spec 3779 17 3780
refl 596
law 6046
subst 6044 596 564 6045 6047
mp 6039 6043 6048
mp 6023 6038 6049
= 127 5991
imp 6051 83
all 6052
imp 6053 83
= 6029 471
imp 6055 83
all 6056
imp 6057 83
imp 4083 6033
imp 6058 6059
+ 728 471
+ 6061 1
= 6062 17
imp 6063 83
all 6064
imp 6065 83
= 6062 5
imp 6067 83
all 6068
imp 6069 83
imp 107 6070
imp 6066 6071
all 6072
spec 124 596 869
spec 6073 111 6074
spec 6060 6036 6075
mp 5979 6076 869
= 111 6036
imp 2609 4083
spec 109 111 869
spec 6079 6036 6080
= 1 5991
spec 3 111 869
refl 6036
law 6084
subst 6082 6036 111 6083 6085
mp 6078 6081 6086
mp 6054 6077 6087
mp 6019 6050 6088
mp 5995 6015 6089
mp 5989 5990 6090
mp 264 5985 6091
intro 6092
= 2604 126
imp 6094 83
all 6095
imp 6096 83
= 5975 562
imp 6098 83
all 6099
imp 6100 83
= 6029 4453
imp 6102 83
all 6103
imp 6104 83
+ 4453 1
= 6106 5
imp 6107 83
all 6108
imp 6109 83
imp 6110 6033
imp 6105 6111
spec 6073 444 6074
spec 6112 111 6113
= 596 444
= 4297 1
imp 6116 6033
spec 109 596 869
spec 6117 444 6118
= 1 562
refl 444
law 6121
subst 6120 444 596 869 6122
mp 6115 6119 6123
mp 6101 6114 6124
= 4787 126
imp 6126 83
all 6127
imp 6128 83
= 2604 2598
imp 6130 83
all 6131
imp 6132 83
= 6106 2621
imp 6134 83
all 6135
imp 6136 83
+ 2621 1
= 6138 5
imp 6139 83
all 6140
imp 6141 83
imp 6142 6110
imp 6137 6143
+ 3386 1
= 6145 17
imp 6146 83
all 6147
imp 6148 83
= 6145 5
imp 6150 83
all 6151
imp 6152 83
imp 107 6153
imp 6149 6154
all 6155
spec 124 444 869
spec 6156 442 6157
spec 6144 111 6158
= 3440 728
imp 6160 83
all 6161
imp 6162 83
= 6106 729
imp 6164 83
all 6165
imp 6166 83
imp 107 6167
imp 6163 6168
= 3688 2032
imp 6170 83
all 6171
imp 6172 83
+ 3394 1
= 6174 2354
imp 6175 83
all 6176
imp 6177 83
imp 107 6178
imp 6173 6179
all 6180
= 3743 111
imp 6182 83
all 6183
imp 6184 83
+ 3391 1
= 6186 147
imp 6187 83
all 6188
imp 6189 83
imp 107 6190
imp 6185 6191
all 6192
all 6193
spec 156 126 869
spec 6194 126 6195
spec 6181 1 6196
spec 6169 5 6197
spec 91 126 869
mp 4094 6198 6199
mp 203 6200 5784
mp 6133 6159 6201
= 442 111
= 2598 1
imp 6204 6142
spec 109 442 869
spec 6205 111 6206
mp 6203 6207 869
mp 6129 6202 6208
mp 6097 6125 6209
mp 5979 6093 6210
mp 5974 869 6211
intro 6212
= 731 126
imp 6214 83
all 6215
imp 6216 83
spec 6215 1 869
= 3894 4297
+ 1 729
= 6220 3778
= 729 126
imp 6221 6222
+ 1 3394
= 6224 13
= 3394 5
imp 6225 6226
all 6227
spec 46 565 869
spec 6228 111 6229
spec 6223 126 6230
= 730 1
+ 2598 565
+ 2621 729
= 6234 1
* 471 25
* 728 134
= 6237 1
= 6237 731
refl 6236
law 6240
subst 6239 25 5 869 6241
subst 6238 562 4297 869 6242
= 1 6237
* 728 112
+ 2621 731
= 6245 6246
* 2032 8
+ 2354 2356
= 6248 6249
all 6250
spec 74 471 869
spec 6251 17 6252
spec 6247 1 6253
subst 6244 6236 6233 6254 6241
subst 6235 6236 4297 6243 6255
= 730 6220
= 1 2621
refl 2598
law 6259
subst 6258 2598 126 869 6260
refl 3894
law 6262
subst 6257 126 2598 6261 6263
subst 6232 6233 4297 6256 6264
mp 6219 6231 6265
mp 5971 6218 6266
intro 6267
mp 6217 869 6268
intro 6269
gen 6270
mp 106 869 6271
intro 6272
dne 6273
mp 5974 869 6274
intro 6275
mp 199 6213 6276
intro 6277
dne 6278
mp 5974 869 6279
intro 6280
gen 6281
mp 5970 869 6282
intro 6283
dne 6284
mp 5936 869 6285
intro 6286
gen 6287
mp 406 869 6288
intro 6289
dne 6290
intro 6291
intro 6292
gen 6293
gen 6294
gen 6295
mp 420 5967 6296
intro 6297
spec 213 1 869
spec 212 0 6299
mp 401 6300 869
mp 96 6301 4697
intro 6302
gen 6303
mp 403 6298 6304
intro 6305
spec 1681 1 869
subst 327 5 383 869 1087
= 1432 1
= 1435 1
+ 1 55
= 1438 8
spec 56 1 869
refl 6311
law 6314
subst 6312 55 1 6313 6315
+ 1 1268
= 1435 6317
refl 1308
law 6319
subst 6318 55 1 6313 6320
subst 6310 6311 383 6316 6321
spec 1309 1 1315
subst 6309 1308 383 6322 6323
= 843 64
subst 6325 353 1221 1367 1626
subst 1546 1307 383 6324 6326
subst 1546 383 5 6308 6327
mp 388 6307 6328
intro 6329
mp 1683 869 6330
intro 6331
gen 6332
mp 386 869 6333
intro 6334
dne 6335
intro 6336
mp 392 869 6337
spec 1082 1 869
subst 1624 365 5 869 1626
subst 513 365 383 6327 6340
mp 384 6339 6341
intro 6342
mp 1084 869 6343
intro 6344
gen 6345
mp 390 869 6346
intro 6347
dne 6348
intro 6349
mp 393 6338 6350
intro 6351
gen 6352
mp 397 6306 6353
intro 6354
= 8 51
imp 6356 83
all 6357
imp 6358 83
spec 212 51 6299
spec 351 1 869
spec 350 51 6361
mp 374 869 869
intro 6363
intro 6364
mp 376 869 6365
intro 6366
dne 6367
spec 225 51 869
mp 360 6368 6369
mp 364 869 869
intro 6371
intro 6372
mp 372 6370 6373
intro 6374
dne 6375
mp 364 6362 6376
mp 6359 6360 6377
mp 219 6378 4702
intro 6379
intro 6380
gen 6381
gen 6382
mp 382 6355 6383
intro 6384
+ 1327 1
= 6386 1323
imp 6387 83
all 6388
imp 6389 83
= 4502 18
imp 6391 83
all 6392
imp 6393 83
imp 6394 4016
all 6395
spec 165 5 869
spec 6396 1 6397
spec 163 51 6398
= 168 1323
imp 6400 83
all 6401
imp 6402 83
= 6386 167
imp 6404 83
all 6405
imp 6406 83
+ 111 51
+ 6408 1
= 6409 227
imp 6410 83
all 6411
imp 6412 83
= 6409 5
imp 6414 83
all 6415
imp 6416 83
imp 1509 6417
imp 6413 6418
+ 126 51
+ 6420 1
= 6421 17
imp 6422 83
all 6423
imp 6424 83
= 6421 5
imp 6426 83
all 6427
imp 6428 83
imp 107 6429
imp 6425 6430
all 6431
spec 124 1323 869
spec 6432 6 6433
spec 6419 1429 6434
= 1323 6
imp 1329 6417
spec 109 1323 869
spec 6437 6 6438
= 1 167
refl 6
law 6441
subst 6440 6 1222 1346 6442
subst 1329 1222 6 6443 1326
mp 6436 6439 6444
mp 6407 6435 6445
= 7 1323
imp 6447 83
all 6448
imp 6449 83
imp 185 1509
imp 5225 6451
spec 3871 192 3872
spec 6452 1429 6453
mp 172 6454 869
= 192 1429
= 6 1
imp 6457 185
spec 109 192 869
spec 6458 1429 6459
= 1 1323
spec 15 1 869
spec 14 51 6462
refl 1429
law 6464
subst 6461 1429 215 6463 6465
= 1323 1
s 2548
= 1331 192
add0 1
law 6470
refl 6468
law 6472
subst 6469 2548 1 6471 6473
addS 1 0
law 6475
subst 6467 6468 192 6474 6476
subst 6461 1429 192 6477 6465
subst 6457 1429 215 6463 6478
subst 6457 215 1429 6466 6479
mp 6456 6460 6480
mp 6450 6455 6481
mp 6403 6446 6482
mp 6390 6399 6483
intro 6484
gen 6485
gen 6486
mp 352 6385 6487
intro 6488
= 250 126
imp 6490 83
imp 249 6491
imp 6492 83
imp 6493 83
all 6494
imp 6495 83
imp 6496 83
all 6497
imp 6498 83
imp 219 6499
spec 262 5 869
spec 6500 1 6501
mp 219 6502 4702
imp 321 83
all 6504
imp 6505 83
imp 4882 83
all 6507
imp 6508 83
spec 6507 1 869
imp 280 4882
imp 511 4908
all 6512
imp 5002 4935
all 6514
all 6515
spec 325 111 869
spec 6516 17 6517
spec 6513 5 6518
spec 6511 1 6519
mp 254 6520 869
mp 321 6510 6521
intro 6522
mp 6509 869 6523
intro 6524
gen 6525
mp 256 869 6526
intro 6527
dne 6528
mp 6506 869 6529
intro 6530
gen 6531
mp 259 6503 6532
intro 6533
dne 6534
mp 347 869 6535
intro 6536
= 5 5
imp 190 6538
+ 59 17
= 6540 17
imp 6541 83
all 6542
imp 6543 83
imp 6544 83
imp 185 6545
imp 6546 83
imp 219 6547
imp 6548 83
imp 6539 6549
imp 6550 83
spec 345 5 869
intro 1087
mp 6539 869 6553
spec 1750 1 1751
mp 219 6555 869
mp 1748 6556 4210
intro 6557
dne 6558
intro 6559
mp 6548 6554 6560
intro 6561
mp 6551 6552 6562
intro 6563
mp 347 869 6564
intro 6565
mp 191 6537 6566
intro 6567
dne 6568
gen 6569
gen 6570
mp 349 6489 6571
intro 6572
spec 1750 17 1751
= 215 167
imp 6575 83
all 6576
imp 6577 83
imp 185 219
imp 6578 6579
spec 2072 192 2073
spec 6580 17 6581
spec 2080 1 2081
mp 96 6583 4697
mp 225 6582 6584
mp 249 869 869
intro 6586
intro 6587
mp 253 869 6588
intro 6589
dne 6590
mp 249 6585 6591
mp 270 6574 6592
mp 2810 6593 5982
intro 6594
dne 6595
intro 6596
mp 308 869 6597
mp 249 869 6591
spec 312 5 869
mp 253 869 5017
intro 6601
dne 6602
mp 251 6600 6603
intro 6604
mp 314 6599 6605
intro 6606
intro 6607
mp 318 6598 6608
intro 6609
intro 6610
gen 6611
gen 6612
gen 6613
gen 6614
mp 326 6573 6615
intro 6616
imp 4821 83
imp 511 83
all 6619
imp 6620 83
imp 2209 6621
imp 6622 83
imp 2205 6623
imp 6624 83
imp 6625 83
all 6626
imp 6627 83
spec 6626 5 869
imp 280 4992
imp 511 4896
all 6631
imp 5002 4922
all 6633
all 6634
spec 291 111 869
spec 6635 17 6636
spec 6632 5 6637
spec 6630 1 6638
mp 254 6639 869
mp 287 6629 6640
intro 6641
mp 6628 869 6642
intro 6643
gen 6644
mp 256 869 6645
intro 6646
dne 6647
mp 6618 869 6648
intro 6649
gen 6650
mp 259 6503 6651
intro 6652
dne 6653
mp 304 869 6654
intro 6655
imp 190 2483
+ 2538 1
= 6658 17
imp 6659 83
imp 332 6660
imp 6661 83
imp 6662 83
all 6663
imp 6664 83
imp 219 6665
imp 6666 83
imp 6657 6667
imp 6668 83
spec 302 0 869
mp 6657 869 2535
mp 6666 6671 6560
intro 6672
mp 6669 6670 6673
intro 6674
mp 304 869 6675
intro 6676
mp 191 6656 6677
intro 6678
dne 6679
gen 6680
gen 6681
mp 306 6617 6682
intro 6683
mp 266 869 6597
spec 281 1 869
mp 254 6686 869
intro 6687
intro 6688
mp 284 6685 6689
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 292 6684 6696
intro 6697
spec 220 1 869
mp 219 6699 869
imp 4815 83
all 6701
imp 6702 83
imp 4827 83
all 6704
imp 6705 83
subst 327 5 192 869 1087
= 7 167
imp 6708 83
all 6709
imp 6710 83
+ 5245 5
= 6712 126
imp 6713 83
all 6714
imp 6715 83
imp 6716 83
imp 6711 6717
imp 6718 83
imp 6719 83
all 6720
spec 244 1 869
spec 243 17 6722
= 7 469
imp 6724 83
all 6725
imp 6726 83
+ 5256 1
= 6728 471
imp 6729 83
imp 6727 6730
imp 6731 83
imp 6732 83
all 6733
imp 6734 83
imp 6735 83
all 6736
imp 6737 83
= 7 472
imp 6739 83
all 6740
imp 6741 83
+ 477 1
= 6743 728
imp 6744 83
imp 6742 6745
imp 6746 83
imp 6747 83
all 6748
imp 6749 83
imp 6750 83
all 6751
imp 6752 83
spec 6751 1 869
= 168 227
imp 6755 83
all 6756
imp 6757 83
imp 6758 6714
imp 6759 83
spec 6733 5 869
mp 6758 869 869
mp 6713 6762 869
intro 6763
mp 6760 6761 6764
intro 6765
mp 6735 6754 6766
intro 6767
mp 6753 869 6768
intro 6769
gen 6770
mp 6715 869 6771
intro 6772
dne 6773
intro 6774
mp 6716 869 869
intro 6776
intro 6777
mp 6718 869 6778
intro 6779
dne 6780
mp 6716 6775 6781
intro 6782
mp 6711 869 869
intro 6784
intro 6785
mp 6718 869 6786
intro 6787
dne 6788
mp 6711 6783 6789
intro 6790
mp 6719 6791 869
mp 6738 869 6792
intro 6793
gen 6794
mp 6721 6723 6795
intro 6796
dne 6797
subst 6706 192 5 6707 6798
mp 6703 869 6799
intro 6800
gen 6801
mp 195 6700 6802
intro 6803
dne 6804
intro 6805
gen 6806
gen 6807
mp 263 6698 6808
intro 6809
= 233 167
imp 6811 83
all 6812
imp 6813 83
imp 6814 83
imp 231 6815
imp 6816 83
imp 6817 83
all 6818
imp 6819 83
imp 243 6820
all 6821
= 6712 0
imp 6823 83
all 6824
imp 6825 83
imp 6826 83
imp 6711 6827
imp 6828 83
imp 6829 83
all 6830
imp 6831 83
ind 243
+ 58 0
= 6834 0
imp 6835 83
all 6836
imp 6837 83
imp 6838 83
imp 225 6839
imp 6840 83
spec 6830 0 869
spec 225 1 869
mp 225 869 6843
* 192 0
+ 6845 0
= 6846 0
spec 6836 0 869
* 6 0
+ 6849 0
= 6850 1
mul0 192
law 6852
add0 6845
law 6854
subst 6851 6845 0 6853 6855
mp 6847 6848 6856
intro 6857
mp 6838 6844 6858
intro 6859
mp 6841 6842 6860
intro 6861
mp 6832 6833 6862
+ 480 5
= 6864 227
imp 6865 83
all 6866
imp 6867 83
imp 6868 83
imp 6727 6869
imp 6870 83
imp 6871 83
all 6872
imp 6873 83
mp 237 869 869
intro 6875
intro 6876
mp 239 869 6877
intro 6878
dne 6879
* 472 1
+ 6881 5
= 6882 469
imp 6883 83
all 6884
imp 6885 83
imp 6886 83
imp 6742 6887
imp 6888 83
imp 6889 83
all 6890
imp 6891 83
= 6 227
imp 6893 83
s 167
+ 6895 1
= 6896 469
imp 6897 83
all 6898
imp 6899 83
+ 480 167
= 6901 227
imp 6902 83
all 6903
imp 6904 83
imp 6905 83
imp 6900 6906
imp 6907 83
spec 6890 6 869
= 168 469
imp 6910 83
all 6911
imp 6912 83
imp 1322 83
s 227
+ 6915 1
= 6916 5
imp 6917 83
all 6918
imp 6919 83
imp 6914 6920
imp 1509 6921
spec 209 6 869
spec 6922 227 6923
mp 6913 6924 869
mp 6894 6925 869
mp 6900 869 6926
+ 232 6
= 6928 167
spec 6903 1 869
+ 477 167
= 6931 1
s 233
+ 477 17
s 6934
= 6935 192
refl 6933
law 6937
subst 6936 233 17 869 6938
addS 232 5
law 6940
subst 6932 6933 167 6939 6941
mp 6929 6930 6942
intro 6943
mp 6905 6927 6944
intro 6945
mp 6908 6909 6946
intro 6947
mp 6892 869 6948
intro 6949
+ 480 0
= 6951 227
imp 6952 83
all 6953
imp 6954 83
imp 6955 83
imp 2063 6956
imp 6957 83
spec 6890 0 869
spec 225 111 869
mp 2063 869 6960
* 227 192
+ 6962 0
= 6963 167
spec 6953 192 869
+ 5672 0
= 6966 1
+ 232 227
= 5515 1
+ 64 1
+ 64 167
= 6970 6971
= 1 469
subst 6440 6 227 869 6442
refl 227
law 6975
subst 6973 227 6 6974 6976
+ 58 6
refl 6978
law 6979
subst 6972 6 227 6977 6980
subst 6969 6928 167 6942 6981
mulS 227 1
law 6983
add0 6962
law 6985
subst 6967 6962 6968 6984 6986
subst 6967 6968 167 6982 6987
mp 6964 6965 6988
intro 6989
mp 6955 6961 6990
intro 6991
mp 6958 6959 6992
intro 6993
mp 6892 869 6994
intro 6995
mp 6894 6950 6996
intro 6997
dne 6998
mp 6892 869 6999
intro 7000
gen 7001
mp 236 6880 7002
intro 7003
dne 7004
intro 7005
mp 231 869 869
intro 7007
intro 7008
mp 239 869 7009
intro 7010
dne 7011
mp 231 7006 7012
mp 6874 869 7013
intro 7014
gen 7015
mp 242 869 7016
intro 7017
dne 7018
intro 7019
gen 7020
mp 6822 6863 7021
gen 7022
mp 245 6810 7023
intro 7024
gen 6584
mp 226 7025 7026
intro 7027
spec 197 1 869
mp 191 7029 6558
intro 7030
gen 7031
mp 221 7028 7032
intro 7033
spec 3871 1 3872
spec 3925 5 7035
imp 514 1509
imp 120 7037
spec 209 5 869
spec 7038 1 7039
mp 107 7040 869
mp 186 7041 869
mp 185 7036 7042
mp 203 7043 869
mp 3950 3951 7044
intro 7045
dne 7046
intro 7047
intro 7048
gen 7049
gen 7050
mp 214 7034 7051
intro 7052
mp 191 7029 869
= 470 111
imp 7055 83
all 7056
imp 7057 83
spec 7056 1 869
+ 469 5
= 7060 1
= 1 132
refl 134
law 7063
subst 7062 134 17 869 7064
subst 307 17 134 7065 5981
= 7060 127
+ 51 3485
+ 111 192
+ 126 6
= 1 7070
= 7070 1
+ 111 215
+ 126 1222
= 7074 1
+ 51 112
+ 51 4084
= 7077 215
spec 3779 1 3780
refl 7076
law 7080
subst 7078 112 3485 7079 7081
+ 126 215
+ 51 127
= 7083 7084
+ 471 8
+ 5 3428
= 7086 7087
all 7088
spec 34 111 869
spec 7089 51 7090
spec 7085 1 7091
subst 7075 7076 7068 7082 7092
= 7070 127
refl 7069
law 7095
subst 7094 192 215 6479 7096
subst 7072 7073 7068 7093 7097
subst 7071 7069 7068 7098 7096
+ 51 111
+ 7100 1
+ 51 126
+ 7102 5
= 7103 1
+ 7102 1
= 7105 7084
spec 1253 111 1254
spec 7106 1 7107
subst 7104 7076 7068 7082 7108
= 7060 13
= 469 1
spec 3779 51 3780
= 1 6420
= 6420 1
s 3278
s 4338
= 7116 192
refl 7115
law 7118
subst 7117 3278 111 3280 7119
addS 111 0
law 7121
subst 7114 7115 227 7120 7122
refl 6408
law 7124
subst 7113 6408 227 7123 7125
subst 7111 6408 7100 7112 7126
refl 492
law 7128
subst 7110 227 7100 7127 7129
subst 7061 7101 7068 7109 7130
subst 7061 7068 7069 7099 7131
subst 7067 192 5 6707 7132
subst 7061 134 17 7066 7133
mp 1926 7059 7134
intro 7135
mp 7058 869 7136
intro 7137
gen 7138
mp 195 7054 7139
intro 7140
dne 7141
mp 1929 869 7142
intro 7143
= 111 112
subst 7145 0 1 4210 4216
subst 4202 25 5 869 7146
mp 37 869 7147
intro 7148
dne 7149
mp 1929 869 7150
intro 7151
mp 191 7144 7152
intro 7153
dne 7154
mp 1929 869 7155
intro 7156
gen 7157
mp 106 869 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
gen 7164
mp 210 7053 7165
intro 7166
imp 185 83
= 8 167
imp 7169 83
all 7170
imp 7171 83
imp 7168 7172
all 7173
imp 205 7174
all 7175
imp 96 83
imp 7177 401
all 7178
ind 205
mp 96 869 4697
intro 7181
dne 7182
intro 7183
gen 7184
mp 7179 7180 7185
= 25 227
imp 7187 83
all 7188
imp 7189 83
= 8 469
imp 7191 83
all 7192
imp 7193 83
spec 174 1 869
spec 173 17 7195
imp 3862 83
imp 7197 5234
spec 7198 1 869
imp 3862 5193
spec 174 17 869
spec 7200 1 7201
mp 120 7202 869
subst 2067 192 5 6707 7203
mp 1929 869 7204
intro 7205
mp 3986 7199 7206
mp 3831 7196 7207
subst 7194 192 5 6707 7208
mp 7190 869 7209
intro 7210
gen 7211
mp 195 7054 7212
intro 7213
dne 7214
mp 7172 869 7215
intro 7216
= 8 227
imp 7218 83
all 7219
imp 7220 83
spec 96 6 869
subst 7221 0 1 4210 7222
mp 7172 869 7223
intro 7224
mp 191 7217 7225
intro 7226
dne 7227
intro 7228
gen 7229
intro 7230
gen 7231
mp 7176 7186 7232
mp 206 7167 7233
intro 7234
= 192 0
imp 7236 83
= 6 192
imp 7238 83
all 7239
imp 7240 83
imp 7237 7241
imp 197 7242
all 7243
imp 2483 83
= 0 192
imp 7246 83
all 7247
imp 7248 83
imp 7245 7249
ind 197
mp 2483 869 2534
intro 7252
dne 7253
intro 7254
mp 7250 7251 7255
= 192 192
spec 7239 1 869
refl 192
law 7259
mp 7257 7258 7260
intro 7261
intro 7262
intro 7263
gen 7264
mp 7244 7256 7265
mp 198 7235 7266
intro 7267
mp 185 7036 869
spec 109 1 869
spec 108 5 7270
mp 355 7271 3249
mp 203 7269 7272
mp 3950 3951 7273
intro 7274
intro 7275
gen 7276
gen 7277
mp 189 7268 7278
intro 7279
nz 1
law 7281
+ 5 192
= 7283 1330
+ 1 6
= 7285 2548
= 6 0
imp 7286 7287
+ 1 167
= 7289 13
= 167 5
imp 7290 7291
all 7292
spec 46 192 869
spec 7293 0 7294
spec 7288 5 7295
+ 17 6
= 7297 1
+ 167 5
= 7299 1
subst 7300 5 1330 4309 869
+ 51 13
= 1 7299
+ 1224 5
= 7304 1
+ 51 18
= 7306 215
refl 1251
law 7308
subst 7307 8 13 5958 7309
spec 1249 1 1255
subst 7305 1251 7302 7310 7311
= 7299 13
refl 7
law 7314
subst 7313 6 1222 1346 7315
subst 7300 1250 7302 7312 7316
subst 7303 7 7302 7317 7315
+ 5 215
+ 17 1222
= 7320 1
spec 1237 1 1243
subst 7321 1251 7302 7310 7322
= 7297 25
refl 7283
law 7325
subst 7324 192 215 6479 7326
subst 7298 7319 7302 7323 7327
subst 7298 7302 7 7318 7328
subst 7298 7 1330 7301 7329
mp 7284 7296 7330
mp 7236 7282 7331
mp 83 869 7332
intro 7333
gen 7334
mp 178 869 7335
intro 7336
dne 7337
intro 7338
gen 7339
mp 181 7280 7340
intro 7341
spec 5223 1 869
+ 227 5
= 7344 192
subst 327 5 25 4188 1087
= 7344 1
+ 51 42
s 25
s 134
= 1 7350
= 7350 1
+ 42 51
+ 623 51
= 7354 1
+ 1 1224
= 7319 1251
spec 34 1 869
spec 33 51 7358
spec 7357 17 7359
+ 1 1327
+ 5 6408
= 7362 8
spec 3486 51 3487
refl 7361
law 7365
subst 7363 1327 1224 7364 7366
= 3952 1239
spec 23 1 869
spec 22 17 7369
spec 7368 51 7370
subst 7355 7361 7356 7367 7371
subst 7355 7356 7348 7360 7372
s 42
= 1 7354
+ 42 0
s 7376
+ 623 0
s 7378
= 7379 192
add0 42
law 7381
refl 7377
law 7383
subst 7380 7376 42 7382 7384
addS 42 0
law 7386
subst 7355 7377 7374 7385 7387
refl 7353
law 7389
subst 7375 7353 7374 7388 7390
= 7350 192
refl 7349
law 7393
subst 7392 25 42 3488 7394
subst 7352 7374 7353 7391 7395
subst 7352 7353 7348 7373 7396
subst 7351 7349 7348 7397 7394
+ 7100 5
= 7399 1
+ 51 134
= 7401 215
refl 1236
law 7403
subst 7402 25 42 3488 7404
= 7101 7076
spec 1253 17 1254
spec 7406 1 7407
subst 7400 1236 7348 7405 7408
= 7344 13
= 227 1
= 1 6408
= 6408 1
= 7115 192
refl 1333
law 7415
subst 7414 1332 17 3269 7416
addS 17 0
law 7418
subst 7413 1333 167 7417 7419
refl 1327
law 7421
subst 7412 1327 167 7420 7422
subst 7411 1327 1224 7364 7423
refl 168
law 7425
subst 7410 167 1224 7424 7426
subst 7347 1248 7348 7409 7427
subst 7347 7348 7349 7398 7428
subst 7345 25 5 7346 7429
mp 169 7343 7430
intro 7431
mp 5225 869 7432
intro 7433
gen 7434
mp 106 869 7435
intro 7436
dne 7437
intro 7438
gen 7439
gen 7440
mp 175 7342 7441
intro 7442
spec 129 1 869
+ 112 5
= 7445 18
= 4502 112
= 4084 111
imp 7447 7448
= 4096 8
= 4095 5
imp 7450 7451
all 7452
spec 40 112 869
spec 7453 17 7454
spec 7449 5 7455
+ 4084 17
= 7457 1
+ 1 623
+ 132 5
= 1 7460
= 7460 1
+ 561 5
= 7463 1
+ 5 3485
spec 1241 1 1242
spec 32 111 7466
+ 17 4084
= 7468 25
refl 1239
law 7470
subst 7469 112 3485 7079 7471
+ 17 127
= 3961 7473
spec 1395 111 1396
spec 7474 1 7475
subst 7464 1239 7465 7472 7476
subst 7464 7465 7459 7467 7477
= 7460 13
refl 158
law 7480
subst 7479 134 623 3781 7481
subst 7462 3952 7459 7478 7482
subst 7461 158 7459 7483 7481
+ 3485 5
+ 3836 17
= 7486 1
+ 1 134
+ 5 132
= 7489 8
refl 7488
law 7491
subst 7490 134 623 3781 7492
+ 3836 1
= 7494 4485
spec 22 111 7369
spec 7495 5 7496
subst 7487 7488 7459 7493 7497
= 7457 42
refl 7445
law 7500
subst 7499 112 3485 7079 7501
subst 7458 7485 7459 7498 7502
subst 7458 7459 158 7484 7503
subst 7458 158 18 869 7504
mp 7446 7456 7505
mp 113 7444 7506
intro 7507
mp 131 869 7508
intro 7509
gen 7510
mp 161 869 7511
intro 7512
dne 7513
intro 7514
gen 7515
gen 7516
gen 7517
mp 166 7443 7518
intro 7519
* 471 111
+ 7521 1
= 7522 145
imp 7523 83
all 7524
imp 7525 83
* 728 126
+ 7527 1
= 7528 7521
imp 7529 83
all 7530
imp 7531 83
* 5 111
+ 7533 444
+ 7521 7534
= 7535 145
spec 7530 7534 869
* 17 126
+ 7538 64
+ 7527 7539
= 7540 4395
= 1 4109
refl 4097
law 7543
subst 7542 4097 126 869 7544
subst 1011 126 4097 7545 5353
* 4109 5
+ 7538 7547
+ 7527 7548
* 4109 1
= 7549 7550
= 1 4084
refl 112
law 7553
subst 7552 112 17 869 7554
subst 307 17 112 7555 5981
= 7549 1
* 111 471
+ 7533 7558
+ 4469 7559
+ 64 7560
* 4097 112
* 4109 4084
= 1 7563
= 7563 1
* 3843 3485
+ 17 728
* 7567 3836
= 7568 1
+ 64 7533
+ 4469 7558
+ 7570 7571
* 5 17
+ 7573 7538
* 126 728
+ 4475 7575
+ 7574 7576
= 7577 1
+ 7533 7571
+ 64 7579
+ 7538 7576
+ 7573 7581
+ 7573 1
= 7582 7583
+ 7538 4480
+ 7538 1
+ 4475 7586
= 7585 7587
+ 7558 8
+ 7558 1
+ 5 7590
= 7589 7591
all 7592
spec 34 7533 869
spec 7593 4469 7594
spec 7588 7558 7595
refl 7580
law 7597
subst 7584 7579 7560 7596 7598
+ 7574 1
+ 7573 7586
= 7600 7601
* 17 111
+ 7603 5
+ 7604 1
+ 7603 8
= 7605 7606
all 7607
spec 23 64 869
spec 7608 7533 7609
spec 7602 7571 7610
subst 7578 7580 7561 7599 7611
* 5 3485
* 471 3485
+ 7613 7614
* 17 3836
* 728 3836
+ 7616 7617
= 7618 1
+ 7570 7614
+ 7574 7617
= 7621 7600
= 7617 1
+ 565 7521
+ 729 7527
= 7625 1
+ 4469 7521
+ 4475 7527
= 7628 4480
spec 4512 111 4513
refl 7627
law 7631
subst 7629 7521 7558 7630 7632
+ 1 7527
= 7625 7634
refl 7624
law 7636
subst 7635 565 4469 4514 7637
subst 7626 7627 7571 7633 7638
* 728 8
+ 729 731
= 7640 7641
spec 6251 1 6252
spec 7642 111 7643
subst 7623 7624 7571 7639 7644
refl 7620
law 7646
subst 7622 7614 7571 7645 7647
+ 1 7617
= 7618 7649
= 7616 1
+ 59 7533
+ 69 7538
+ 1 7538
= 7653 7654
= 70 1451
spec 66 5 869
spec 7656 1 7657
refl 7652
law 7659
subst 7655 59 64 7658 7660
* 111 8
+ 147 309
= 7662 7663
all 7664
spec 74 5 869
spec 7665 1 7666
spec 72 111 7667
subst 7651 7652 7570 7661 7668
refl 7615
law 7670
subst 7650 7613 7570 7669 7671
subst 7619 7620 7572 7648 7672
* 7567 1
+ 70 731
= 7674 7675
* 134 1
+ 309 59
= 7677 7678
all 7679
spec 80 5 869
spec 7680 471 7681
spec 7676 3485 7682
subst 7569 7615 7572 7673 7683
subst 7569 7572 7561 7612 7684
* 3843 112
* 7567 4084
= 7687 7674
refl 7686
law 7689
subst 7688 112 3485 7079 7690
* 1 4084
= 7563 7692
spec 3558 5 3559
refl 7562
law 7695
subst 7693 4097 3843 7694 7696
subst 7565 7686 7566 7691 7697
subst 7565 7566 7561 7685 7698
subst 7564 7562 7561 7699 7696
+ 4469 7533
+ 64 7701
+ 7558 7702
+ 4475 7538
+ 7573 7704
+ 7575 7705
= 7706 1
+ 7558 7701
+ 64 7708
+ 7575 7704
+ 7573 7710
= 7711 7583
= 7710 1
+ 7558 7533
+ 4469 7714
+ 7575 7538
+ 4475 7716
= 7717 4480
+ 7575 1
+ 1 7575
= 7719 7720
spec 15 7558 869
spec 7721 7533 7722
refl 7715
law 7724
subst 7718 7714 7559 7723 7725
+ 7575 4480
+ 4475 7719
= 7727 7728
* 471 2032
+ 7730 8
+ 7730 1
+ 5 7732
= 7731 7733
all 7734
spec 34 7558 869
spec 7735 4469 7736
spec 7729 7533 7737
subst 7713 7715 7560 7726 7738
refl 7709
law 7740
subst 7712 7708 7560 7739 7741
+ 7575 7583
+ 7573 7719
= 7743 7744
spec 7735 64 7736
spec 7745 7701 7746
subst 7707 7709 7561 7742 7747
* 4097 1
+ 7533 7749
+ 7558 7750
+ 7575 7548
= 7752 7719
= 7548 1
+ 64 4469
+ 7533 7755
+ 7573 4475
+ 7538 7757
= 7758 1
+ 7533 4469
+ 64 7760
+ 7538 4475
+ 7573 7762
= 7763 7583
= 7586 7654
spec 15 7533 869
spec 7765 4469 7766
refl 7761
law 7768
subst 7764 7760 7701 7767 7769
+ 7538 7583
= 7771 7601
spec 7593 64 7594
spec 7772 4469 7773
subst 7759 7761 7702 7770 7774
= 7548 7586
= 7547 1
* 3843 1
* 7567 5
= 7779 1
+ 59 565
+ 69 729
= 7782 1
+ 64 565
+ 7573 729
= 7785 7583
refl 7784
law 7787
subst 7786 565 4469 4514 7788
= 7782 6220
refl 7781
law 7791
subst 7790 59 64 7658 7792
subst 7783 7784 7755 7789 7793
spec 7676 1 7682
subst 7780 7781 7755 7794 7795
= 7547 64
refl 7749
law 7798
subst 7797 4097 3843 7694 7799
subst 7777 7778 7755 7796 7800
refl 7750
law 7802
subst 7776 7749 7755 7801 7803
subst 7754 7756 7702 7775 7804
refl 7751
law 7806
subst 7753 7750 7702 7805 7807
+ 1 7548
= 7549 7809
+ 7521 7750
refl 7811
law 7812
subst 7810 7521 7558 7630 7813
subst 7557 7751 7703 7808 7814
subst 7557 7703 7561 7748 7815
subst 7557 7561 7562 7700 7816
subst 7551 112 17 7556 7817
subst 7541 4097 126 7546 7818
mp 7536 7537 7819
intro 7820
mp 7532 869 7821
intro 7822
gen 7823
mp 115 869 7824
intro 7825
dne 7826
mp 7526 869 7827
intro 7828
gen 7829
mp 130 869 7830
intro 7831
dne 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
mp 157 7520 7839
intro 7840
+ 471 111
+ 7842 1
= 7843 132
imp 7844 83
all 7845
imp 7846 83
+ 728 126
+ 7848 1
= 7849 7842
imp 7850 83
all 7851
imp 7852 83
+ 7842 8
= 7854 132
spec 7851 8 869
+ 7848 18
= 7857 3485
= 7857 4110
= 7857 1
+ 5 4433
+ 1 7861
+ 4097 112
+ 4109 4084
= 1 7864
= 7864 1
+ 3843 3485
+ 7567 3836
= 7868 1
+ 1 4433
+ 5 7870
spec 32 4433 7466
+ 471 3485
+ 5 7873
+ 728 3836
+ 17 7875
= 7876 25
= 7875 1
+ 1 7842
+ 5 7848
= 7880 8
spec 3558 111 3559
refl 7879
law 7883
subst 7881 7842 4433 7882 7884
+ 2032 8
+ 5 3688
= 7886 7887
all 7888
spec 34 471 869
spec 7889 1 7890
spec 3442 111 7891
subst 7878 7879 7870 7885 7892
refl 7874
law 7894
subst 7877 7873 7870 7893 7895
+ 7567 1
+ 17 3440
= 7897 7898
spec 1395 471 1396
spec 7899 3485 7900
subst 7869 7874 7871 7896 7901
subst 7869 7871 7862 7872 7902
+ 3843 112
+ 7567 4084
= 7905 7897
refl 7904
law 7907
subst 7906 112 3485 7079 7908
+ 1 4084
= 7864 7910
refl 7863
law 7912
subst 7911 4097 3843 7694 7913
subst 7866 7904 7867 7909 7914
subst 7866 7867 7862 7903 7915
subst 7865 7863 7862 7916 7913
+ 4433 13
+ 4443 3923
= 7919 1
+ 1 3843
+ 111 7921
+ 5 7567
+ 126 7923
= 7924 1
+ 111 3843
+ 1 7926
+ 126 7567
+ 5 7928
= 7929 8
+ 126 25
= 7931 7473
spec 7089 5 7090
spec 7932 471 7933
refl 7927
law 7935
subst 7930 7926 7861 7934 7936
spec 7089 1 7090
spec 4486 3843 7938
subst 7925 7927 7862 7937 7939
+ 471 13
+ 111 7941
+ 728 3923
+ 126 7943
= 7944 127
= 7943 1
+ 1 4097
+ 5 4109
= 7948 8
refl 7947
law 7950
subst 7949 4097 3843 7694 7951
spec 3442 5 7891
subst 7946 7947 7921 7952 7953
refl 7942
law 7955
subst 7945 7941 7921 7954 7956
+ 4443 1
+ 126 3440
= 7958 7959
= 6006 7086
all 7961
spec 23 111 869
spec 7962 471 7963
spec 7960 13 7964
subst 7920 7942 7922 7957 7965
subst 7920 7922 7862 7940 7966
+ 4433 8
+ 4443 18
= 7969 7958
refl 7968
law 7971
subst 7970 8 13 5958 7972
+ 1 18
= 7857 7974
refl 7854
law 7976
subst 7975 7842 4433 7882 7977
subst 7860 7968 7918 7973 7978
subst 7860 7918 7862 7967 7979
subst 7860 7862 7863 7917 7980
subst 7859 112 17 7556 7981
subst 7858 4097 126 7546 7982
mp 7855 7856 7983
intro 7984
mp 7853 869 7985
intro 7986
gen 7987
mp 115 869 7988
intro 7989
dne 7990
mp 7847 869 7991
intro 7992
gen 7993
mp 130 869 7994
intro 7995
dne 7996
intro 7997
intro 7998
gen 7999
gen 8000
gen 8001
gen 8002
mp 144 7841 8003
intro 8004
= 4484 17
spec 4784 8 869
+ 471 18
= 8008 1
= 8008 13
= 1 4095
refl 4084
law 8012
subst 8011 4084 111 869 8013
refl 111
law 8015
subst 983 111 4084 8014 8016
+ 1 3836
+ 4095 5
= 1 8019
= 8019 1
+ 3973 5
= 8022 1
+ 5 3778
spec 32 126 7466
+ 17 4097
= 8026 25
spec 3430 1 3431
refl 4485
law 8029
subst 8027 127 3778 8028 8030
+ 17 3428
= 3974 8032
spec 1395 126 1396
spec 8033 1 8034
subst 8023 4485 8024 8031 8035
subst 8023 8024 8018 8025 8036
= 8019 13
spec 3430 5 3431
refl 4502
law 8040
subst 8038 4084 3836 8039 8041
subst 8021 7494 8018 8037 8042
subst 8020 4502 8018 8043 8041
+ 126 13
+ 471 3923
= 8046 1
+ 5 4095
= 8048 8
refl 7910
law 8050
subst 8049 4084 3836 8039 8051
spec 3443 1 3444
spec 7088 5 8053
subst 8047 7910 8018 8052 8054
= 8008 3428
refl 4484
law 8057
subst 8056 8 13 5958 8058
subst 8009 8045 8018 8055 8059
subst 8009 8018 4502 8044 8060
subst 8010 4084 111 8017 8061
subst 8009 112 17 7556 8062
mp 8006 8007 8063
intro 8064
mp 4786 869 8065
intro 8066
gen 8067
mp 115 869 8068
intro 8069
dne 8070
mp 4016 869 8071
intro 8072
gen 8073
mp 115 869 8074
intro 8075
dne 8076
intro 8077
intro 8078
gen 8079
gen 8080
gen 8081
mp 125 8005 8082
intro 8083
= 1330 1
spec 105 0 869
= 1332 1
subst 8087 5 1 869 1336
mp 8085 8086 8088
intro 8089
intro 8090
gen 8091
gen 8092
mp 110 8084 8093
intro 8094
= 1429 192
spec 99 51 869
= 1 6
subst 8098 192 215 6479 7260
subst 6467 215 192 8099 6463
mp 8096 8097 8100
intro 8101
gen 8102
mp 102 8095 8103
intro 8104
spec 94 1 869
mp 3 8106 5025
intro 8107
gen 8108
mp 97 8105 8109
intro 8110
= 2548 1
spec 89 0 869
mp 8112 8113 6471
intro 8114
gen 8115
mp 92 8111 8116
intro 8117
* 1 0
= 8119 0
spec 84 0 869
mul0 1
law 8122
mp 8120 8121 8123
intro 8124
gen 8125
mp 87 8118 8126
intro 8127
* 596 5
= 8129 1
* 1 18
* 5 596
= 8132 1
+ 1451 64
+ 7533 7573
= 8135 1
+ 70 64
+ 147 7573
= 8138 4660
spec 66 1 869
spec 65 5 8140
refl 8137
law 8142
subst 8139 64 59 8141 8143
+ 1 7573
= 8135 8145
spec 65 17 8140
refl 8134
law 8148
subst 8146 1451 70 8147 8149
subst 8136 8137 77 8144 8150
* 5 112
+ 7533 59
= 8152 8153
spec 74 1 869
spec 73 17 8155
spec 8154 5 8156
subst 8133 8134 77 8151 8157
* 596 1
* 1 596
= 8159 8160
spec 66 18 869
spec 8161 1 8162
subst 8130 8131 77 8158 8163
gen 8164
gen 8165
gen 8166
mp 81 8128 8167
intro 8168
* 17 7283
* 17 192
+ 69 8171
= 8170 8172
imp 72 8173
all 8174
* 5 2548
+ 59 2538
= 8176 8177
ind 72
* 17 1330
= 8180 1
= 69 1
+ 59 0
+ 69 0
= 8184 250
= 1 2542
refl 2538
law 8187
subst 8186 2538 0 2551 8188
refl 8183
law 8190
subst 8185 0 2538 8189 8191
= 1 8184
add0 59
law 8194
subst 8193 8183 59 8195 8191
subst 8182 8183 8177 8192 8196
= 8180 70
refl 8176
law 8199
subst 8198 2548 1 6471 8200
subst 8181 59 8177 8197 8201
mp 8178 8179 8202
* 111 7297
= 8204 1
* 17 9
s 18
* 111 8207
= 8208 1
+ 68 17
* 111 18
+ 8211 111
= 8212 1
+ 71 17
+ 275 147
+ 8215 111
= 8216 1
+ 70 17
+ 69 8218
+ 147 111
+ 275 8220
= 8221 276
* 111 6
= 1 8223
mulS 17 1
law 8225
refl 8171
law 8227
subst 8224 8171 8218 8226 8228
refl 8219
law 8230
subst 8222 8218 8171 8229 8231
+ 8215 1
+ 275 4660
= 8233 8234
+ 5071 1
+ 497 8
= 8236 8237
all 8238
spec 23 69 869
spec 8239 70 8240
spec 8235 17 8241
subst 8217 8219 8172 8232 8242
= 8212 3485
refl 8210
law 8245
subst 8244 68 71 869 8246
subst 8213 8214 8172 8243 8247
mulS 17 8
law 8249
subst 8209 8210 8172 8248 8250
= 8204 309
addS 5 1
law 8253
refl 8170
law 8255
subst 8252 7283 9 8254 8256
subst 8205 8206 8172 8251 8257
intro 8258
gen 8259
mp 8175 8203 8260
gen 8261
gen 8262
mp 75 8169 8263
intro 8264
* 5 192
* 192 5
= 8266 8267
imp 65 8268
all 8269
= 8119 48
ind 65
= 2538 1
= 1 675
refl 48
law 8275
subst 8274 48 0 3271 8276
subst 8273 0 48 8277 8123
mp 8271 8272 8278
* 17 6
= 8280 1
+ 59 5
+ 69 17
= 8283 1
+ 64 5
* 6 17
= 1 8286
spec 62 1 869
spec 61 5 8288
refl 8267
law 8290
subst 8287 8267 8285 8289 8291
= 8283 42
refl 8282
law 8294
subst 8293 59 64 869 8295
subst 8284 8285 8267 8292 8296
mulS 5 1
law 8298
subst 8281 8282 8267 8297 8299
intro 8300
gen 8301
mp 8270 8279 8302
gen 8303
mp 67 8265 8304
intro 8305
* 6 192
+ 8266 192
= 8307 8308
imp 61 8309
all 8310
+ 8119 0
= 6845 8312
ind 61
= 6849 1
= 1 2539
add0 8119
law 8317
refl 8312
law 8319
subst 8316 8312 8119 8318 8320
= 1 2538
refl 8119
law 8323
subst 8322 8119 0 8123 8324
subst 1748 8119 8312 8321 8325
subst 8315 0 8312 8326 6853
mp 8313 8314 8327
* 167 6
= 8329 1
+ 5242 167
= 8331 1
+ 60 6
+ 69 5
+ 8334 167
= 8335 1
+ 60 5
s 8337
+ 8334 17
s 8339
= 8340 1
+ 8282 1
s 8342
+ 8283 5
s 8344
= 8345 1
+ 8282 192
+ 8283 6
= 8348 7285
= 1 8280
refl 8266
law 8351
subst 8350 8266 8282 8299 8352
refl 8347
law 8354
subst 8349 8282 8266 8353 8355
= 1 8348
addS 8282 1
law 8358
subst 8357 8347 8343 8359 8355
subst 8346 8347 8308 8356 8360
= 8340 192
+ 8334 1
+ 250 5
= 8363 8364
+ 5023 1
+ 276 5
= 8366 8367
all 8368
spec 29 59 869
spec 8369 1 8370
spec 8365 5 8371
refl 8338
law 8373
subst 8362 8337 8342 8372 8374
subst 8341 8343 8308 8361 8375
addS 60 5
law 8377
subst 8336 8338 8308 8376 8378
= 8331 7289
subst 8380 58 60 869 6980
subst 8332 8333 8308 8379 8381
mulS 6 1
law 8383
subst 8330 6978 8308 8382 8384
intro 8385
gen 8386
mp 8311 8328 8387
gen 8388
mp 63 8306 8389
intro 8390
* 51 192
= 8392 192
imp 56 8393
all 8394
* 51 0
= 8396 0
ind 56
mul0 51
law 8399
mp 8397 8398 8400
* 51 6
= 8402 1
+ 55 51
+ 1268 51
= 8405 1
+ 55 0
s 8407
+ 1268 0
s 8409
= 8410 1
s 55
s 1268
= 8413 192
refl 8412
law 8415
subst 8414 55 1 869 8416
= 8410 192
add0 55
law 8419
refl 8408
law 8421
subst 8418 8407 55 8420 8422
subst 8411 8412 192 8417 8423
addS 55 0
law 8425
subst 8406 8408 192 8424 8426
mulS 51 1
law 8428
subst 8403 8404 192 8427 8429
intro 8430
gen 8431
mp 8395 8401 8432
mp 57 8391 8433
intro 8434
= 4752 1
+ 8119 1
+ 2538 5
= 8438 1
= 8438 13
refl 8437
law 8441
subst 8440 8119 0 8123 8442
subst 8439 2 1 5025 8443
mulS 1 0
law 8445
subst 8436 8437 1 8444 8446
gen 8447
mp 54 8435 8448
intro 8449
* 0 192
= 8451 0
imp 49 8452
all 8453
* 0 0
= 8455 0
ind 49
mul0 0
law 8458
mp 8456 8457 8459
* 0 6
= 8461 1
+ 48 0
+ 675 0
= 8464 1
add0 48
law 8466
subst 8465 48 0 869 8467
mulS 0 1
law 8469
subst 8462 8463 0 8468 8470
intro 8471
gen 8472
mp 8454 8460 8473
mp 50 8450 8474
intro 8475
= 112 25
imp 8477 2579
= 127 8
imp 8479 2658
all 8480
spec 40 17 869
spec 8481 5 8482
spec 8478 1 8483
= 623 1
spec 14 5 6462
subst 8485 13 8 8486 869
subst 4195 42 8 8487 3488
mp 36 8484 8488
intro 8489
gen 8490
gen 8491
gen 8492
mp 47 8476 8493
intro 8494
+ 17 192
= 8496 7283
imp 8497 37
imp 38 8498
all 8499
= 1330 2548
imp 8501 103
ind 38
subst 8087 2548 1 6471 869
subst 513 1330 1 8504 4309
intro 8505
mp 8502 8503 8506
= 7349 9
inj 25 8
law 8509
+ 111 6
= 8511 1
subst 8512 7283 9 8254 869
= 1 8511
addS 17 1
law 8515
refl 8496
law 8517
subst 8514 8496 7349 8516 8518
subst 7352 8496 9 8513 8519
mp 8508 8510 8520
mp 36 869 8521
intro 8522
intro 8523
gen 8524
mp 8500 8507 8525
gen 8526
gen 8527
mp 41 8495 8528
intro 8529
+ 111 18
= 8531 1
+ 596 5
= 8533 1
+ 3923 1
+ 17 112
= 613 8536
spec 1395 17 1396
spec 8537 1 8538
= 8533 13
refl 19
law 8541
subst 8540 18 3923 3933 8542
subst 8534 8535 31 8539 8543
= 1 8533
+ 596 1
+ 111 25
= 8546 8547
spec 4504 5 4505
spec 8548 1 8549
subst 8545 19 20 8550 8542
subst 8532 19 31 8544 8551
gen 8552
gen 8553
gen 8554
mp 35 8530 8555
intro 8556
+ 17 13
+ 134 17
= 1 8559
spec 4504 1 4505
spec 1394 5 8561
refl 26
law 8563
subst 8560 26 8558 8562 8564
= 8531 112
refl 20
law 8567
subst 8566 8 13 5958 8568
subst 8532 8558 26 8565 8569
subst 8534 20 26 8570 8550
gen 8571
gen 8572
gen 8573
mp 30 8557 8574
intro 8575
+ 18 192
+ 17 7283
= 8577 8578
imp 21 8579
all 8580
+ 8 0
+ 5 2548
= 8582 8583
ind 21
+ 18 0
= 8586 1
= 18 25
= 1 1330
refl 2548
law 8590
subst 8589 2548 1 6471 8591
subst 8588 1 2548 8592 4311
add0 8
law 8594
subst 8587 8 8583 8593 8595
mp 8584 8585 8596
+ 596 6
= 8598 1
s 19
s 8533
= 8601 1
s 20
s 8531
= 8604 1
+ 17 9
+ 111 8207
= 8607 112
= 1 7297
subst 8609 7283 9 8254 7326
refl 8606
law 8611
subst 8608 9 7283 8610 8612
= 1 8607
addS 17 8
law 8615
subst 8614 8606 8603 8616 8612
subst 8605 8606 8578 8613 8617
= 8601 192
refl 8600
law 8620
subst 8619 19 20 869 8621
subst 8602 8603 8578 8618 8622
addS 18 1
law 8624
subst 8599 8600 8578 8623 8625
intro 8626
gen 8627
mp 8581 8597 8628
gen 8629
gen 8630
mp 24 8576 8631
intro 8632
+ 192 5
= 7283 8634
imp 14 8635
all 8636
= 2548 2
ind 14
= 1 5996
refl 2
law 8641
subst 8640 2 1 5025 8642
subst 8085 1 2 8643 6471
mp 8638 8639 8644
= 8207 1
s 13
+ 6 17
= 1 8648
spec 11 1 869
spec 10 5 8650
refl 8634
law 8652
subst 8649 8634 8647 8651 8653
= 8207 192
refl 9
law 8656
subst 8655 8 13 869 8657
subst 8646 8647 8634 8654 8658
subst 7298 9 8634 8659 8254
intro 8660
gen 8661
mp 8637 8645 8662
gen 8663
mp 16 8633 8664
intro 8665
+ 6 192
s 7283
= 8667 8668
imp 10 8669
all 8670
+ 192 0
= 8672 6468
ind 10
+ 6 0
= 8675 1
subst 7238 1 2548 8592 7260
add0 192
law 8678
subst 8676 192 6468 8677 8679
mp 8673 8674 8680
+ 167 6
= 8682 1
s 7
s 7299
= 8685 1
s 9
s 8207
= 8688 192
refl 8687
law 8690
subst 8689 9 7283 8610 8691
= 8685 192
refl 8684
law 8694
subst 8693 7 9 869 8695
subst 8686 8687 8668 8692 8696
addS 6 1
law 8698
subst 8683 8684 8668 8697 8699
intro 8700
gen 8701
mp 8671 8681 8702
gen 8703
mp 12 8666 8704
intro 8705
+ 0 192
= 8707 192
imp 3 8708
all 8709
= 2545 0
ind 3
mp 8711 8712 2547
+ 0 6
= 8714 1
s 2
s 5996
= 8717 192
refl 8716
law 8719
subst 8718 2 1 869 8720
addS 0 1
law 8722
subst 8715 8716 192 8721 8723
intro 8724
gen 8725
mp 8710 8713 8726
mp 4 8706 8727"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) :=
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
