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
s 2
v n0
* 3 4
= 0 5
bot
imp 6 7
+ 5 2
= 0 9
imp 8 10
imp 11 7
all 12
imp 13 7
all 14"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
+ 121 1
= 145 18
imp 146 80
all 147
imp 148 80
imp 149 103
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 80
all 157
imp 158 80
imp 94 159
all 160
all 161
= 7 5
imp 163 80
all 164
imp 165 80
imp 166 80
all 167
= 155 5
imp 169 80
all 170
imp 171 80
imp 90 80
imp 172 173
all 174
all 175
= 1 0
imp 177 80
s 1
= 5 179
imp 180 80
all 181
imp 182 80
imp 178 183
all 184
imp 94 80
= 8 17
imp 187 80
all 188
imp 189 80
imp 186 190
all 191
all 192
imp 173 172
imp 94 194
all 195
all 196
imp 190 90
imp 94 198
all 199
all 200
+ 51 1
= 202 5
imp 203 80
all 204
imp 205 80
imp 206 183
all 207
= 202 6
imp 209 80
all 210
imp 211 80
all 212
s 98
= 7 214
imp 215 80
all 216
imp 217 80
* 214 1
+ 219 5
= 220 17
imp 221 80
all 222
imp 223 80
imp 224 80
imp 218 225
imp 226 80
imp 227 80
all 228
imp 229 80
all 230
all 231
= 7 98
imp 233 80
all 234
imp 235 80
+ 66 1
= 237 98
imp 238 80
imp 236 239
imp 240 80
imp 241 80
all 242
imp 243 80
imp 244 80
all 245
imp 246 80
imp 206 247
all 248
all 249
= 17 0
= 5 0
imp 251 252
= 202 98
imp 254 80
all 255
imp 256 80
= 7 113
imp 258 80
all 259
imp 260 80
* 98 17
+ 262 1
= 263 113
imp 264 80
imp 261 265
imp 266 80
imp 267 80
all 268
imp 269 80
imp 257 270
imp 271 80
imp 253 272
imp 273 80
imp 241 274
all 275
all 276
all 277
all 278
imp 252 177
= 202 17
imp 281 80
all 282
imp 283 80
imp 284 244
imp 285 80
imp 280 286
imp 287 80
imp 288 80
all 289
imp 290 80
all 291
all 292
= 1 98
imp 251 294
* 98 1
+ 296 5
= 297 113
imp 298 80
all 299
imp 300 80
imp 301 80
imp 236 302
imp 303 80
imp 257 304
imp 305 80
imp 295 306
imp 307 80
imp 241 308
all 309
all 310
all 311
all 312
= 1 17
imp 252 314
= 7 17
imp 316 80
all 317
imp 318 80
+ 67 5
= 320 98
imp 321 80
all 322
imp 323 80
imp 324 80
imp 319 325
imp 326 80
imp 284 327
imp 328 80
imp 315 329
imp 330 80
imp 331 80
all 332
imp 333 80
all 334
all 335
imp 159 94
all 337
all 338
s 51
= 340 0
= 1 5
imp 341 342
= 202 340
imp 344 80
all 345
imp 346 80
= 7 340
imp 348 80
all 349
imp 350 80
* 340 1
+ 352 5
= 353 17
imp 354 80
all 355
imp 356 80
imp 357 80
imp 351 358
imp 359 80
imp 347 360
imp 361 80
imp 343 362
imp 363 80
= 1 51
imp 178 365
imp 364 366
all 367
all 368
imp 186 319
all 370
all 371
s 113
+ 373 1
v n5
s 375
= 374 376
imp 377 80
all 378
imp 379 80
* 373 5
+ 381 98
= 382 375
* 373 1
+ 384 17
= 385 375
imp 386 190
imp 383 387
imp 380 388
all 389
all 390
all 391
all 392
all 393
all 394
+ 214 1
= 396 375
imp 397 80
all 398
imp 399 80
* 113 98
+ 401 17
= 402 375
imp 403 80
imp 400 404
imp 405 80
= 7 375
imp 407 80
all 408
imp 409 80
* 113 5
+ 411 1
= 412 375
imp 413 80
imp 410 414
imp 415 80
= 98 5
= 17 1
imp 418 80
imp 417 419
imp 420 80
imp 416 421
imp 406 422
all 423
all 424
all 425
all 426
all 427
all 428
imp 308 241
imp 274 430
imp 257 431
all 432
all 433
all 434
all 435
imp 308 238
imp 274 437
all 438
all 439
all 440
all 441
imp 341 177
* 340 5
+ 444 1
= 445 17
imp 446 80
imp 351 447
imp 448 80
imp 449 80
all 450
imp 451 80
imp 347 452
imp 453 80
imp 443 454
imp 455 80
imp 456 80
all 457
hyp
spec 292 1 459
spec 291 340 460
= 17 352
imp 462 80
+ 352 51
= 17 464
imp 463 465
imp 466 80
all 467
imp 468 80
imp 341 314
= 353 98
imp 471 80
all 472
imp 473 80
imp 474 80
imp 351 475
imp 476 80
imp 347 477
imp 478 80
imp 470 479
imp 480 80
imp 481 80
all 482
imp 252 294
= 320 113
imp 485 80
all 486
imp 487 80
imp 488 80
imp 319 489
imp 490 80
imp 284 491
imp 492 80
imp 484 493
imp 494 80
imp 495 80
all 496
imp 497 80
spec 335 5 459
spec 498 340 499
= 98 352
imp 501 80
= 98 464
imp 502 503
imp 504 80
all 505
imp 506 80
= 17 444
imp 508 80
+ 444 51
= 17 510
imp 509 511
spec 505 5 459
= 98 1
* 340 17
+ 515 1
+ 515 51
= 516 517
refl 1
law 519
subst 342 1 51 459 520
refl 510
law 522
subst 518 51 1 521 523
+ 515 5
= 1 525
imp 341 252
= 516 98
imp 528 80
imp 351 529
imp 530 80
imp 531 80
all 532
imp 533 80
imp 347 534
imp 535 80
imp 527 536
imp 537 80
imp 341 251
* 340 98
+ 540 1
= 541 113
imp 542 80
imp 351 543
imp 544 80
imp 545 80
all 546
imp 547 80
imp 347 548
imp 549 80
imp 539 550
imp 551 80
imp 341 294
= 353 113
imp 554 80
all 555
imp 556 80
imp 557 80
imp 351 558
imp 559 80
imp 347 560
imp 561 80
imp 553 562
imp 563 80
imp 564 528
imp 552 565
= 516 375
imp 567 80
imp 351 568
imp 569 80
imp 570 80
all 571
imp 572 80
imp 347 573
imp 574 80
imp 527 575
imp 576 80
= 1 113
imp 341 578
= 353 375
imp 580 80
all 581
imp 582 80
imp 583 80
imp 351 584
imp 585 80
imp 347 586
imp 587 80
imp 579 588
imp 589 80
= 445 113
imp 590 591
imp 577 592
all 593
v n6
= 263 595
imp 596 80
imp 261 597
imp 598 80
imp 599 80
all 600
imp 601 80
imp 257 602
imp 603 80
imp 253 604
imp 605 80
= 1 375
imp 251 607
= 297 595
imp 609 80
all 610
imp 611 80
imp 612 80
imp 236 613
imp 614 80
imp 257 615
imp 616 80
imp 608 617
imp 618 80
= 237 375
imp 619 620
imp 606 621
all 622
all 623
spec 441 17 459
spec 624 340 625
spec 594 5 626
spec 566 1 627
mp 538 628 459
mp 481 629 459
refl 445
law 631
subst 526 445 17 630 632
subst 514 445 510 524 633
intro 634
imp 564 366
spec 368 17 459
spec 636 1 637
mp 481 638 459
= 516 515
subst 342 1 0 459 520
+ 515 0
= 642 1
+ 5 5
= 1 515
= 515 1
+ 51 51
* 647 5
* 647 17
= 649 1
* 51 5
+ 651 651
* 51 17
+ 653 653
= 654 1
+ 5 651
+ 17 653
= 657 25
spec 53 5 459
refl 656
law 660
subst 658 651 5 659 661
+ 1 653
= 654 663
refl 652
law 665
subst 664 651 5 659 666
subst 655 656 644 662 667
* 647 1
+ 52 52
= 669 670
+ 51 5
* 672 1
+ 52 56
= 673 674
all 675
spec 77 51 459
spec 676 51 677
spec 671 5 678
subst 650 652 644 668 679
* 1 17
= 515 681
= 1 647
= 647 1
+ 51 0
s 685
= 686 179
add0 51
law 688
refl 686
law 690
subst 687 685 51 689 691
addS 51 0
law 693
subst 684 686 340 692 694
refl 647
law 696
subst 683 647 340 695 697
refl 444
law 699
subst 682 340 647 698 700
subst 646 648 644 680 701
subst 645 444 644 702 700
+ 644 0
add0 644
law 705
+ 1 0
= 642 707
+ 444 0
refl 709
law 710
subst 708 444 644 702 711
subst 643 704 644 706 712
subst 643 644 444 703 713
subst 640 0 1 641 714
subst 514 445 444 715 633
mp 508 459 716
intro 717
mp 178 639 718
mp 365 635 719
intro 720
mp 512 513 721
intro 722
mp 507 459 723
intro 724
gen 725
mp 483 500 726
intro 727
dne 728
mp 469 459 729
intro 730
gen 731
mp 458 461 732
intro 733
dne 734
gen 735
intro 736
imp 251 80
= 202 113
imp 739 80
all 740
imp 741 80
= 98 0
imp 743 251
+ 401 1
= 745 375
imp 746 80
imp 410 747
imp 748 80
imp 749 80
all 750
imp 751 80
imp 742 752
imp 753 80
imp 744 754
imp 755 80
imp 743 578
* 113 1
+ 758 5
= 759 375
imp 760 80
all 761
imp 762 80
imp 763 80
imp 261 764
imp 765 80
imp 742 766
imp 767 80
imp 757 768
imp 769 80
imp 770 267
imp 756 771
imp 742 772
= 202 375
imp 774 80
all 775
imp 776 80
= 113 0
imp 778 252
= 7 595
imp 780 80
all 781
imp 782 80
* 375 17
+ 784 1
= 785 595
imp 786 80
imp 783 787
imp 788 80
imp 789 80
all 790
imp 791 80
imp 777 792
imp 793 80
imp 779 794
imp 795 80
imp 778 607
* 375 1
+ 798 5
= 799 595
imp 800 80
all 801
imp 802 80
imp 803 80
imp 410 804
imp 805 80
imp 777 806
imp 807 80
imp 797 808
imp 809 80
imp 810 416
imp 796 811
imp 777 812
all 813
v n7
= 263 815
imp 816 80
imp 261 817
imp 818 80
imp 819 80
all 820
imp 821 80
imp 257 822
imp 823 80
imp 253 824
imp 825 80
= 1 595
imp 251 827
= 297 815
imp 829 80
all 830
imp 831 80
imp 832 80
imp 236 833
imp 834 80
imp 257 835
imp 836 80
imp 828 837
imp 838 80
= 237 595
imp 840 80
imp 236 841
imp 842 80
imp 839 843
imp 826 844
imp 257 845
all 846
all 847
spec 435 98 459
spec 848 17 849
spec 814 5 850
spec 773 1 851
= 0 17
imp 853 80
= 2 98
imp 855 80
all 856
imp 857 80
= 0 1
imp 859 80
imp 860 206
imp 88 861
spec 196 0 459
spec 862 17 863
spec 88 17 459
mp 858 864 865
refl 0
law 867
subst 177 0 17 459 868
mp 251 459 869
intro 870
mp 854 866 871
mp 257 852 872
mp 274 873 459
mp 308 874 459
mp 238 459 459
intro 876
intro 877
mp 240 875 878
intro 879
dne 880
mp 238 459 881
intro 882
+ 262 5
= 884 1
mp 295 459 459
intro 886
intro 887
mp 307 459 888
intro 889
dne 890
mp 251 891 459
spec 3 1 459
= 884 13
= 262 1
* 0 5
spec 49 5 459
= 262 681
refl 66
law 899
subst 898 17 0 459 900
subst 895 896 0 897 901
refl 237
law 903
subst 894 66 0 902 904
subst 885 2 1 893 905
subst 885 1 98 892 906
mp 238 459 907
intro 908
mp 738 883 909
intro 910
dne 911
intro 912
intro 913
gen 914
gen 915
gen 916
gen 917
mp 442 737 918
intro 919
mp 271 459 459
intro 921
intro 922
mp 273 459 923
intro 924
dne 925
mp 257 926 459
= 155 113
imp 928 80
all 929
imp 930 80
= 884 113
imp 932 80
imp 931 933
imp 934 80
+ 758 17
= 936 375
imp 937 80
all 938
imp 939 80
imp 940 80
imp 931 941
imp 942 80
imp 400 938
imp 944 80
* 375 113
+ 946 1
= 947 595
imp 948 80
imp 783 949
imp 950 80
= 5 17
imp 952 80
imp 514 953
= 155 375
imp 955 80
all 956
imp 957 80
+ 401 5
= 959 375
imp 960 80
imp 958 961
imp 962 80
= 396 595
imp 964 80
all 965
imp 966 80
+ 946 17
= 968 595
imp 969 80
imp 967 970
imp 971 80
* 375 5
+ 973 1
= 974 595
imp 975 80
imp 783 976
imp 977 80
= 113 5
imp 979 419
imp 980 80
imp 978 981
imp 972 982
= 374 815
imp 984 80
all 985
imp 986 80
* 595 375
+ 988 98
= 989 815
imp 990 80
imp 987 991
imp 992 80
= 7 815
imp 994 80
all 995
imp 996 80
* 595 5
+ 998 1
= 999 815
imp 1000 80
imp 997 1001
imp 1002 80
= 375 5
imp 514 80
imp 1004 1005
imp 1006 80
imp 1003 1007
imp 993 1008
all 1009
v n8
= 396 1011
imp 1012 80
all 1013
imp 1014 80
* 815 595
+ 1016 17
= 1017 1011
imp 1018 80
imp 1015 1019
imp 1020 80
= 7 1011
imp 1022 80
all 1023
imp 1024 80
* 815 5
+ 1026 1
= 1027 1011
imp 1028 80
imp 1025 1029
imp 1030 80
= 595 5
imp 1032 419
imp 1033 80
imp 1031 1034
imp 1021 1035
all 1036
all 1037
v n9
= 396 1039
imp 1040 80
all 1041
imp 1042 80
* 1011 98
+ 1044 17
= 1045 1039
imp 1046 80
imp 1043 1047
imp 1048 80
= 7 1039
imp 1050 80
all 1051
imp 1052 80
* 1011 5
+ 1054 1
= 1055 1039
imp 1056 80
imp 1053 1057
imp 1058 80
imp 1059 421
imp 1049 1060
all 1061
all 1062
all 1063
v n10
= 402 1065
imp 1066 80
imp 400 1067
imp 1068 80
= 412 1065
imp 1070 80
imp 410 1071
imp 1072 80
imp 1073 421
imp 1069 1074
all 1075
all 1076
all 1077
all 1078
spec 428 375 459
spec 1079 113 1080
spec 1064 98 1081
spec 1038 5 1082
spec 1010 1 1083
spec 983 17 1084
mp 963 1085 459
mp 945 1086 459
mp 952 459 459
intro 1088
intro 1089
mp 954 1087 1090
intro 1091
dne 1092
subst 951 5 17 1093 459
intro 1094
mp 400 459 459
mp 937 1096 459
intro 1097
mp 945 1095 1098
mp 406 459 1099
intro 1100
gen 1101
mp 939 459 1102
intro 1103
dne 1104
intro 1105
mp 940 459 459
intro 1107
intro 1108
mp 942 459 1109
intro 1110
dne 1111
mp 940 1106 1112
intro 1113
mp 931 459 459
intro 1115
intro 1116
mp 942 459 1117
intro 1118
dne 1119
mp 931 1114 1120
intro 1121
= 5 113
imp 743 1123
imp 742 943
imp 1125 80
imp 1124 1126
mp 1125 459 459
intro 1128
intro 1129
mp 1127 459 1130
intro 1131
dne 1132
mp 742 1133 459
mp 943 1122 1134
intro 1135
mp 264 459 459
intro 1137
intro 1138
mp 266 459 1139
intro 1140
dne 1141
mp 264 1136 1142
intro 1143
mp 261 459 459
intro 1145
intro 1146
mp 266 459 1147
intro 1148
dne 1149
mp 261 1144 1150
intro 1151
mp 267 1152 459
mp 935 459 1153
intro 1154
gen 1155
mp 269 927 1156
intro 1157
dne 1158
intro 1159
intro 1160
intro 1161
gen 1162
gen 1163
gen 1164
gen 1165
mp 436 920 1166
intro 1167
= 375 179
imp 1169 80
all 1170
spec 207 113 459
= 202 214
imp 1173 80
all 1174
imp 1175 80
= 202 373
imp 1177 80
all 1178
imp 1179 80
= 374 5
imp 1181 80
all 1182
imp 1183 80
imp 1184 206
imp 1180 1185
imp 94 206
imp 284 1187
all 1188
spec 111 51 459
spec 1189 154 1190
spec 1186 113 1191
imp 88 212
spec 161 0 459
spec 1193 17 1194
mp 858 1195 865
mp 1176 1192 1196
intro 1096
intro 1198
mp 405 459 1199
intro 1200
dne 1201
mp 400 1197 1202
mp 777 1172 1203
= 113 17
imp 417 80
imp 1205 1206
imp 1207 80
= 374 6
imp 1209 80
all 1210
imp 1211 80
* 179 113
+ 1213 98
= 1214 595
imp 1215 80
imp 1212 1216
imp 1217 80
* 179 17
+ 1219 5
= 1220 595
imp 1221 80
imp 159 1222
imp 1223 80
= 99 375
imp 1225 80
all 1226
imp 1227 80
+ 375 1
= 1229 98
imp 1230 80
all 1231
imp 1232 80
+ 595 1
= 1234 5
imp 1235 80
all 1236
imp 1237 80
= 8 595
imp 1239 80
all 1240
imp 1241 80
= 375 1
imp 1242 1243
imp 1238 1244
spec 200 113 459
spec 1245 17 1246
= 396 154
imp 1248 80
all 1249
imp 1250 80
* 6 98
+ 1252 17
= 1253 815
+ 55 113
= 1255 815
= 8 113
imp 1257 80
all 1258
imp 1259 80
imp 1256 1260
imp 1254 1261
imp 1251 1262
= 374 214
imp 1264 80
all 1265
imp 1266 80
* 154 5
+ 1268 98
= 1269 1011
* 154 1
+ 1271 375
= 1272 1011
imp 1273 190
imp 1270 1274
imp 1267 1275
all 1276
+ 376 1
= 1278 373
imp 1279 80
all 1280
imp 1281 80
* 214 5
+ 1283 113
= 1284 1039
+ 219 17
= 1286 1039
imp 1287 190
imp 1285 1288
imp 1282 1289
all 1290
all 1291
= 382 1065
= 385 1065
imp 1294 190
imp 1293 1295
imp 380 1296
all 1297
all 1298
all 1299
v n11
= 382 1301
= 385 1301
imp 1303 190
imp 1302 1304
imp 380 1305
all 1306
all 1307
all 1308
all 1309
spec 394 595 459
spec 1310 1 1311
spec 1300 5 1312
spec 1292 98 1313
spec 1277 17 1314
spec 1263 113 1315
mp 159 1316 459
mp 1221 1317 459
mp 1215 1318 459
mp 1233 1247 1319
= 1278 154
imp 1321 80
all 1322
imp 1323 80
* 6 375
+ 1325 113
= 1326 815
+ 55 17
= 1328 815
imp 1329 1242
imp 1327 1330
imp 1324 1331
s 595
+ 1333 1
= 1334 214
imp 1335 80
all 1336
imp 1337 80
+ 1268 375
= 1339 1011
+ 1271 98
= 1341 1011
imp 1342 190
imp 1340 1343
imp 1338 1344
all 1345
s 815
+ 1347 1
= 1348 373
imp 1349 80
all 1350
imp 1351 80
+ 1283 595
= 1353 1039
imp 1354 1288
imp 1352 1355
all 1356
all 1357
spec 1300 98 1312
spec 1358 5 1359
spec 1346 113 1360
spec 1332 17 1361
mp 1212 1362 459
mp 1215 1363 459
mp 1221 1364 459
mp 1228 1320 1365
mp 1205 459 1366
+ 1213 5
= 1214 1368
+ 1 113
= 1370 42
imp 1371 1205
+ 1 375
= 1373 13
imp 1374 1004
all 1375
spec 46 98 459
spec 1376 5 1377
spec 1372 1213 1378
= 1326 1
= 815 1
= 1253 1328
refl 113
law 1383
subst 607 113 17 1366 1384
refl 1220
law 1386
subst 1382 17 113 1385 1387
= 1 1253
subst 1389 1220 595 459 1387
subst 1381 1220 1368 1388 1390
subst 1380 595 1368 1391 459
mp 1369 1379 1392
mp 417 1367 1393
intro 1394
intro 1395
mp 1221 459 459
intro 1397
intro 1398
mp 1223 459 1399
intro 1400
dne 1401
mp 1221 1396 1402
intro 1403
mp 159 459 459
intro 1405
intro 1406
mp 1223 459 1407
intro 1408
dne 1409
mp 159 1404 1410
intro 1411
= 396 5
imp 1413 80
all 1414
imp 1415 80
* 1 98
+ 1417 17
= 1418 815
imp 1419 80
imp 1416 1420
imp 1421 80
subst 1422 375 179 459 459
mp 1224 1412 1423
intro 1424
mp 1215 459 459
intro 1426
intro 1427
mp 1217 459 1428
intro 1429
dne 1430
mp 1215 1425 1431
intro 1432
mp 1212 459 459
intro 1434
intro 1435
mp 1217 459 1436
intro 1437
dne 1438
mp 1212 1433 1439
intro 1440
= 1278 5
imp 1442 80
all 1443
imp 1444 80
* 1 375
+ 1446 113
= 1447 815
imp 1448 80
imp 1445 1449
imp 1450 80
subst 1451 375 179 459 459
mp 1218 1441 1452
mp 1208 459 1453
intro 1454
gen 1455
mp 1171 1204 1456
intro 1457
dne 1458
intro 1459
intro 1460
gen 1461
gen 1462
gen 1463
gen 1464
gen 1465
gen 1466
mp 429 1168 1467
intro 1468
* 376 17
+ 1470 113
s 1471
+ 1472 1
= 1473 1471
imp 1474 80
all 1475
imp 1476 80
spec 167 382 459
* 376 5
+ 1479 98
+ 1480 1
= 1481 1471
imp 1482 80
all 1483
imp 1484 80
= 1473 1480
imp 1486 80
all 1487
imp 1488 80
* 1333 98
+ 1490 375
s 1491
+ 1492 1
* 1333 17
+ 1494 113
= 1493 1495
imp 1496 80
all 1497
imp 1498 80
+ 1495 1
= 1500 5
imp 1501 80
all 1502
imp 1503 80
= 1493 5
imp 1505 80
all 1506
imp 1507 80
imp 1504 1508
imp 1499 1509
* 1347 113
+ 1511 595
s 1512
+ 1513 1
= 1514 17
imp 1515 80
all 1516
imp 1517 80
= 1514 5
imp 1519 80
all 1520
imp 1521 80
imp 94 1522
imp 1518 1523
all 1524
s 382
spec 111 1526 459
spec 1525 385 1527
spec 1510 382 1528
+ 1470 376
+ 1530 1
= 1531 1480
imp 1532 80
all 1533
imp 1534 80
= 1473 1530
imp 1536 80
all 1537
imp 1538 80
+ 1490 1333
= 1493 1540
imp 1541 80
all 1542
imp 1543 80
+ 1540 1
= 1545 5
imp 1546 80
all 1547
imp 1548 80
imp 1549 1508
imp 1544 1550
+ 381 373
spec 1525 1552 1527
spec 1551 385 1553
+ 1470 373
+ 1555 1
= 1556 1530
imp 1557 80
all 1558
imp 1559 80
= 1473 1555
imp 1561 80
all 1562
imp 1563 80
+ 1490 376
= 1493 1565
imp 1566 80
all 1567
imp 1568 80
+ 1565 1
= 1570 5
imp 1571 80
all 1572
imp 1573 80
imp 1574 1508
imp 1569 1575
+ 381 214
spec 1525 1577 1527
spec 1576 1552 1578
= 1526 1577
= 1472 1
imp 1581 1508
spec 96 1526 459
spec 1582 1577 1583
= 1 1555
addS 381 98
law 1586
refl 1577
law 1588
subst 1585 1577 1526 1587 1589
mp 1580 1584 1590
mp 1564 1579 1591
+ 1470 1
= 1593 1470
imp 1594 80
all 1595
imp 1596 80
+ 1490 1
= 1598 1490
imp 1599 80
all 1600
imp 1601 80
+ 1490 5
= 1570 1603
imp 1604 80
all 1605
imp 1606 80
imp 1445 1607
imp 1602 1608
+ 1511 1
= 1610 1511
imp 1611 80
all 1612
imp 1613 80
+ 1511 17
+ 1615 1
+ 1511 5
= 1616 1617
imp 1618 80
all 1619
imp 1620 80
imp 94 1621
imp 1614 1622
all 1623
s 1011
* 1625 375
+ 1626 1
= 1627 98
imp 1628 80
all 1629
imp 1630 80
+ 1626 17
+ 1632 1
= 1633 121
imp 1634 80
all 1635
imp 1636 80
imp 94 1637
imp 1631 1638
all 1639
all 1640
spec 130 381 459
spec 1641 381 1642
spec 1624 214 1643
spec 1609 373 1644
spec 83 381 459
mp 1597 1645 1646
mp 380 1647 459
mp 1560 1592 1648
mp 1539 1554 1649
+ 1479 1
= 1651 1480
imp 1652 80
all 1653
imp 1654 80
= 1531 1479
imp 1656 80
all 1657
imp 1658 80
= 1545 1494
imp 1660 80
all 1661
imp 1662 80
+ 1494 1
= 1664 5
imp 1665 80
all 1666
imp 1667 80
imp 1668 1549
imp 1663 1669
+ 1511 1347
+ 1671 1
= 1672 17
imp 1673 80
all 1674
imp 1675 80
= 1672 5
imp 1677 80
all 1678
imp 1679 80
imp 94 1680
imp 1676 1681
all 1682
spec 111 1552 459
spec 1683 384 1684
spec 1670 385 1685
* 376 154
+ 1687 1
= 1688 1479
imp 1689 80
all 1690
imp 1691 80
= 1531 1687
imp 1693 80
all 1694
imp 1695 80
* 1333 214
= 1545 1697
imp 1698 80
all 1699
imp 1700 80
+ 1697 1
= 1702 5
imp 1703 80
all 1704
imp 1705 80
imp 1706 1549
imp 1701 1707
* 373 6
spec 1683 1709 1684
spec 1708 384 1710
= 1552 1709
= 1530 1
imp 1713 1549
spec 96 1552 459
spec 1714 1709 1715
= 1 1687
mulS 373 5
law 1718
refl 1709
law 1720
subst 1717 1709 1552 1719 1721
mp 1712 1716 1722
mp 1696 1711 1723
= 1278 376
imp 1725 80
all 1726
imp 1727 80
= 1334 1333
imp 1729 80
all 1730
imp 1731 80
* 1333 5
= 1702 1733
imp 1734 80
all 1735
imp 1736 80
imp 1416 1737
imp 1732 1738
= 1348 1347
imp 1740 80
all 1741
imp 1742 80
* 1347 17
+ 1744 1
* 1347 5
= 1745 1746
imp 1747 80
all 1748
imp 1749 80
imp 94 1750
imp 1743 1751
all 1752
+ 1625 1
= 1754 98
imp 1755 80
all 1756
imp 1757 80
* 1625 17
+ 1759 1
= 1760 134
imp 1761 80
all 1762
imp 1763 80
imp 94 1764
imp 1758 1765
all 1766
all 1767
spec 143 373 459
spec 1768 373 1769
spec 1753 6 1770
spec 1739 1 1771
spec 83 373 459
mp 1728 1772 1773
mp 172 1774 459
mp 1692 1724 1775
mp 1659 1686 1776
= 385 385
spec 1653 17 459
refl 385
law 1780
mp 1778 1779 1781
intro 1782
mp 1655 1777 1783
mp 1535 1650 1784
mp 1489 1529 1785
= 385 382
= 1480 1
imp 1788 1504
spec 96 385 459
spec 1789 382 1790
= 1 1471
refl 382
law 1793
subst 1792 382 375 459 1794
subst 1788 375 382 1795 459
mp 1787 1791 1796
mp 1485 1786 1797
mp 1477 1478 1798
intro 1799
imp 190 80
spec 371 1 459
spec 370 5 1802
mp 1801 1803 459
mp 172 1800 1804
intro 1805
dne 1806
intro 1807
intro 1808
intro 1809
gen 1810
gen 1811
gen 1812
gen 1813
gen 1814
gen 1815
mp 395 1469 1816
intro 1817
imp 342 80
spec 196 1 459
spec 195 5 1820
imp 107 80
= 8 98
imp 1823 80
all 1824
imp 1825 80
imp 1822 1826
spec 192 5 459
spec 1827 1 1828
mp 186 1829 459
mp 190 1821 1830
imp 418 107
spec 96 5 459
spec 1832 1 1833
subst 342 1 5 459 520
mp 90 1834 1835
mp 94 459 1836
intro 1837
mp 1819 1831 1838
intro 1839
gen 1840
gen 1841
mp 372 1818 1842
intro 1843
= 8 51
imp 1845 80
all 1846
imp 1847 80
spec 200 1 459
spec 199 51 1849
spec 338 1 459
spec 337 51 1851
mp 361 459 459
intro 1853
intro 1854
mp 363 459 1855
intro 1856
dne 1857
spec 212 51 459
mp 347 1858 1859
mp 351 459 459
intro 1861
intro 1862
mp 359 1860 1863
intro 1864
dne 1865
mp 351 1852 1866
mp 1848 1850 1867
spec 862 1 863
spec 88 1 459
mp 88 1869 1870
subst 177 0 1 459 868
mp 177 459 1872
intro 1873
mp 860 1871 1874
mp 206 1868 1875
intro 1876
intro 1877
gen 1878
gen 1879
mp 369 1844 1880
intro 1881
+ 17 51
+ 1883 1
+ 5 51
= 1884 1885
imp 1886 80
all 1887
imp 1888 80
+ 113 5
+ 1890 1
= 1891 18
imp 1892 80
all 1893
imp 1894 80
= 114 17
imp 1896 80
all 1897
imp 1898 80
imp 1895 1899
all 1900
spec 152 5 459
spec 1901 1 1902
spec 150 51 1903
= 155 1885
imp 1905 80
all 1906
imp 1907 80
= 1884 154
imp 1909 80
all 1910
imp 1911 80
+ 98 51
+ 1913 1
= 1914 214
imp 1915 80
all 1916
imp 1917 80
= 1914 5
imp 1919 80
all 1920
imp 1921 80
imp 1416 1922
imp 1918 1923
+ 1 51
+ 113 51
+ 1926 1
= 1927 17
imp 1928 80
all 1929
imp 1930 80
= 1927 5
imp 1932 80
all 1933
imp 1934 80
imp 94 1935
imp 1931 1936
all 1937
spec 111 1885 459
spec 1938 6 1939
spec 1924 1925 1940
= 1885 6
= 1883 1
imp 1943 1922
spec 96 1885 459
spec 1944 6 1945
= 1 154
= 154 1
= 25 42
spec 15 5 459
spec 1949 51 1950
= 1 1883
+ 5 0
s 1953
+ 17 0
s 1955
= 1956 179
add0 5
law 1958
refl 1954
law 1960
subst 1957 1953 5 1959 1961
addS 5 0
law 1963
subst 1943 1954 6 1962 1964
refl 1885
law 1966
subst 1952 1885 6 1965 1967
subst 1948 1885 672 1951 1968
refl 6
law 1970
subst 1947 6 672 1969 1971
subst 1943 672 6 1972 1951
mp 1942 1946 1973
mp 1912 1941 1974
= 7 1885
imp 1976 80
all 1977
imp 1978 80
imp 172 1416
imp 1251 1980
= 374 17
imp 1982 80
all 1983
imp 1984 80
imp 94 1184
imp 1985 1986
all 1987
spec 111 6 459
spec 1988 179 1989
spec 1981 1925 1990
mp 159 1991 459
= 179 1925
= 6 1
imp 1994 172
spec 96 179 459
spec 1995 1925 1996
= 1 1885
spec 15 1 459
spec 14 51 1999
refl 1925
law 2001
subst 1998 1925 202 2000 2002
= 1885 1
s 707
= 1954 179
add0 1
law 2007
refl 2005
law 2009
subst 2006 707 1 2008 2010
addS 1 0
law 2012
subst 2004 2005 179 2011 2013
subst 1998 1925 179 2014 2002
subst 1994 1925 202 2000 2015
subst 1994 202 1925 2003 2016
mp 1993 1997 2017
mp 1979 1992 2018
mp 1908 1975 2019
mp 1889 1904 2020
intro 2021
gen 2022
gen 2023
mp 339 1882 2024
intro 2025
= 237 113
imp 2027 80
imp 236 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
imp 2033 80
all 2034
imp 2035 80
imp 206 2036
spec 249 5 459
spec 2037 1 2038
mp 206 2039 1875
imp 308 80
all 2041
imp 2042 80
imp 770 80
all 2044
imp 2045 80
spec 2044 1 459
imp 267 770
imp 416 810
all 2049
imp 843 839
all 2051
all 2052
spec 312 98 459
spec 2053 17 2054
spec 2050 5 2055
spec 2048 1 2056
mp 241 2057 459
mp 308 2047 2058
intro 2059
mp 2046 459 2060
intro 2061
gen 2062
mp 243 459 2063
intro 2064
dne 2065
mp 2043 459 2066
intro 2067
gen 2068
mp 246 2040 2069
intro 2070
dne 2071
mp 334 459 2072
intro 2073
= 5 5
imp 177 2075
+ 56 17
= 2077 17
imp 2078 80
all 2079
imp 2080 80
imp 2081 80
imp 172 2082
imp 2083 80
imp 206 2084
imp 2085 80
imp 2076 2086
imp 2087 80
spec 332 5 459
refl 5
law 2090
intro 2091
mp 2076 459 2092
imp 206 860
spec 175 0 459
spec 2094 1 2095
mp 206 2096 459
mp 859 2097 641
intro 2098
dne 2099
intro 2100
mp 2085 2093 2101
intro 2102
mp 2088 2089 2103
intro 2104
mp 334 459 2105
intro 2106
mp 178 2074 2107
intro 2108
dne 2109
gen 2110
gen 2111
mp 336 2026 2112
intro 2113
spec 2094 17 2095
= 202 154
imp 2116 80
all 2117
imp 2118 80
imp 172 206
imp 2119 2120
spec 1189 179 1190
spec 2121 17 2122
spec 1193 1 1194
mp 88 2124 1870
mp 212 2123 2125
mp 236 459 459
intro 2127
intro 2128
mp 240 459 2129
intro 2130
dne 2131
mp 236 2126 2132
mp 257 2115 2133
refl 17
law 2135
subst 294 17 0 459 2136
mp 853 2134 2137
intro 2138
dne 2139
intro 2140
mp 295 459 2141
mp 236 459 2132
spec 299 5 459
mp 240 459 878
intro 2145
dne 2146
mp 238 2144 2147
intro 2148
mp 301 2143 2149
intro 2150
intro 2151
mp 305 2142 2152
intro 2153
intro 2154
gen 2155
gen 2156
gen 2157
gen 2158
mp 313 2114 2159
intro 2160
imp 251 177
+ 134 1
= 2163 113
imp 2164 80
imp 261 2165
imp 2166 80
imp 2167 80
all 2168
imp 2169 80
imp 257 2170
imp 2171 80
imp 2162 2172
imp 2173 80
imp 2174 80
all 2175
imp 2176 80
imp 743 177
imp 416 80
all 2179
imp 2180 80
imp 742 2181
imp 2182 80
imp 2178 2183
imp 2184 80
imp 2185 80
all 2186
imp 2187 80
spec 2186 5 459
imp 267 756
imp 416 796
all 2191
imp 843 826
all 2193
all 2194
spec 278 98 459
spec 2195 17 2196
spec 2192 5 2197
spec 2190 1 2198
mp 241 2199 459
mp 274 2189 2200
intro 2201
mp 2188 459 2202
intro 2203
gen 2204
mp 243 459 2205
intro 2206
dne 2207
mp 2177 459 2208
intro 2209
gen 2210
mp 246 2040 2211
intro 2212
dne 2213
mp 291 459 2214
intro 2215
= 0 0
imp 177 2217
* 5 0
+ 2219 1
= 2220 17
imp 2221 80
imp 319 2222
imp 2223 80
imp 2224 80
all 2225
imp 2226 80
imp 206 2227
imp 2228 80
imp 2218 2229
imp 2230 80
spec 289 0 459
intro 868
mp 2218 459 2233
mp 2228 2234 2101
intro 2235
mp 2231 2232 2236
intro 2237
mp 291 459 2238
intro 2239
mp 178 2216 2240
intro 2241
dne 2242
gen 2243
gen 2244
mp 293 2161 2245
intro 2246
mp 253 459 2141
spec 268 1 459
mp 241 2249 459
intro 2250
intro 2251
mp 271 2248 2252
intro 2253
intro 2254
gen 2255
gen 2256
gen 2257
gen 2258
mp 279 2247 2259
intro 2260
spec 207 1 459
mp 206 2262 459
imp 2170 80
all 2264
imp 2265 80
imp 620 80
imp 236 2267
imp 2268 80
imp 2269 80
all 2270
imp 2271 80
imp 2272 80
all 2273
imp 2274 80
subst 314 5 179 459 2091
= 7 154
imp 2277 80
all 2278
imp 2279 80
+ 1271 5
= 2281 113
imp 2282 80
all 2283
imp 2284 80
imp 2285 80
imp 2280 2286
imp 2287 80
imp 2288 80
all 2289
spec 231 1 459
spec 230 17 2291
= 7 373
imp 2293 80
all 2294
imp 2295 80
+ 1283 1
= 2297 375
imp 2298 80
imp 2296 2299
imp 2300 80
imp 2301 80
all 2302
imp 2303 80
imp 2304 80
all 2305
imp 2306 80
= 7 376
imp 2308 80
all 2309
imp 2310 80
+ 381 1
= 2312 595
imp 2313 80
imp 2311 2314
imp 2315 80
imp 2316 80
all 2317
imp 2318 80
imp 2319 80
all 2320
imp 2321 80
spec 2320 1 459
= 155 214
imp 2324 80
all 2325
imp 2326 80
imp 2327 2283
imp 2328 80
spec 2302 5 459
mp 2327 459 459
mp 2282 2331 459
intro 2332
mp 2329 2330 2333
intro 2334
mp 2304 2323 2335
intro 2336
mp 2322 459 2337
intro 2338
gen 2339
mp 2284 459 2340
intro 2341
dne 2342
intro 2343
mp 2285 459 459
intro 2345
intro 2346
mp 2287 459 2347
intro 2348
dne 2349
mp 2285 2344 2350
intro 2351
mp 2280 459 459
intro 2353
intro 2354
mp 2287 459 2355
intro 2356
dne 2357
mp 2280 2352 2358
intro 2359
mp 2288 2360 459
mp 2307 459 2361
intro 2362
gen 2363
mp 2290 2292 2364
intro 2365
dne 2366
subst 2275 179 5 2276 2367
mp 2266 459 2368
intro 2369
gen 2370
mp 182 2263 2371
intro 2372
dne 2373
intro 2374
gen 2375
gen 2376
mp 250 2261 2377
intro 2378
= 220 154
imp 2380 80
all 2381
imp 2382 80
imp 2383 80
imp 218 2384
imp 2385 80
imp 2386 80
all 2387
imp 2388 80
imp 230 2389
all 2390
= 2281 0
imp 2392 80
all 2393
imp 2394 80
imp 2395 80
imp 2280 2396
imp 2397 80
imp 2398 80
all 2399
imp 2400 80
ind 230
+ 55 0
= 2403 0
imp 2404 80
all 2405
imp 2406 80
imp 2407 80
imp 212 2408
imp 2409 80
spec 2399 0 459
spec 212 1 459
mp 212 459 2412
* 179 0
+ 2414 0
= 2415 0
spec 2405 0 459
* 6 0
+ 2418 0
= 2419 1
mul0 179
law 2421
add0 2414
law 2423
subst 2420 2414 0 2422 2424
mp 2416 2417 2425
intro 2426
mp 2407 2413 2427
intro 2428
mp 2410 2411 2429
intro 2430
mp 2401 2402 2431
+ 384 5
= 2433 214
imp 2434 80
all 2435
imp 2436 80
imp 2437 80
imp 2296 2438
imp 2439 80
imp 2440 80
all 2441
imp 2442 80
mp 224 459 459
intro 2444
intro 2445
mp 226 459 2446
intro 2447
dne 2448
* 376 1
+ 2450 5
= 2451 373
imp 2452 80
all 2453
imp 2454 80
imp 2455 80
imp 2311 2456
imp 2457 80
imp 2458 80
all 2459
imp 2460 80
= 6 214
imp 2462 80
s 154
+ 2464 1
= 2465 373
imp 2466 80
all 2467
imp 2468 80
+ 384 154
= 2470 214
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
imp 2469 2475
imp 2476 80
spec 2459 6 459
= 155 373
imp 2479 80
all 2480
imp 2481 80
imp 1948 80
s 214
+ 2484 1
= 2485 5
imp 2486 80
all 2487
imp 2488 80
imp 2483 2489
imp 1416 2490
spec 196 6 459
spec 2491 214 2492
mp 2482 2493 459
mp 2463 2494 459
mp 2469 459 2495
+ 219 6
= 2497 154
spec 2472 1 459
+ 381 154
= 2500 1
s 220
+ 381 17
s 2503
= 2504 179
refl 2502
law 2506
subst 2505 220 17 459 2507
addS 219 5
law 2509
subst 2501 2502 154 2508 2510
mp 2498 2499 2511
intro 2512
mp 2474 2496 2513
intro 2514
mp 2477 2478 2515
intro 2516
mp 2461 459 2517
intro 2518
+ 384 0
= 2520 214
imp 2521 80
all 2522
imp 2523 80
imp 2524 80
imp 1180 2525
imp 2526 80
spec 2459 0 459
spec 212 98 459
mp 1180 459 2529
* 214 179
+ 2531 0
= 2532 154
spec 2522 179 459
+ 1709 0
= 2535 1
+ 219 214
= 1552 1
+ 61 1
+ 61 154
= 2539 2540
= 1 373
subst 1947 6 214 459 1971
refl 214
law 2544
subst 2542 214 6 2543 2545
+ 55 6
refl 2547
law 2548
subst 2541 6 214 2546 2549
subst 2538 2497 154 2511 2550
mulS 214 1
law 2552
add0 2531
law 2554
subst 2536 2531 2537 2553 2555
subst 2536 2537 154 2551 2556
mp 2533 2534 2557
intro 2558
mp 2524 2530 2559
intro 2560
mp 2527 2528 2561
intro 2562
mp 2461 459 2563
intro 2564
mp 2463 2519 2565
intro 2566
dne 2567
mp 2461 459 2568
intro 2569
gen 2570
mp 223 2449 2571
intro 2572
dne 2573
intro 2574
mp 218 459 459
intro 2576
intro 2577
mp 226 459 2578
intro 2579
dne 2580
mp 218 2575 2581
mp 2443 459 2582
intro 2583
gen 2584
mp 229 459 2585
intro 2586
dne 2587
intro 2588
gen 2589
mp 2391 2432 2590
gen 2591
mp 232 2379 2592
intro 2593
gen 2125
mp 213 2594 2595
intro 2596
spec 184 1 459
mp 178 2598 2099
intro 2599
gen 2600
mp 208 2597 2601
intro 2602
= 155 17
imp 2604 80
all 2605
imp 2606 80
spec 167 5 459
= 396 17
imp 2609 80
all 2610
imp 2611 80
imp 94 1416
imp 2612 2613
spec 1988 1 1989
spec 2614 5 2615
imp 419 1416
imp 107 2617
spec 196 5 459
spec 2618 1 2619
mp 94 2620 459
mp 173 2621 459
mp 172 2616 2622
mp 190 2623 459
mp 2607 2608 2624
intro 2625
dne 2626
intro 2627
intro 2628
gen 2629
gen 2630
mp 201 2603 2631
intro 2632
mp 178 2598 459
= 374 98
imp 2635 80
all 2636
imp 2637 80
spec 2636 1 459
+ 373 5
= 2640 1
= 1 119
refl 121
law 2643
subst 2642 121 17 459 2644
subst 294 17 121 2645 2136
= 2640 114
+ 1 98
+ 51 2648
+ 98 179
+ 113 6
= 1 2651
= 2651 1
+ 98 202
+ 113 672
= 2655 1
+ 51 99
+ 51 1890
= 2658 202
= 114 1370
spec 15 98 459
spec 2660 1 2661
refl 2657
law 2663
subst 2659 99 2648 2662 2664
+ 113 202
+ 51 114
= 2666 2667
+ 375 8
+ 5 1229
= 2669 2670
all 2671
spec 34 98 459
spec 2672 51 2673
spec 2668 1 2674
subst 2656 2657 2649 2665 2675
= 2651 114
refl 2650
law 2678
subst 2677 179 202 2016 2679
subst 2653 2654 2649 2676 2680
subst 2652 2650 2649 2681 2679
+ 51 98
+ 2683 1
+ 51 113
+ 2685 5
= 2686 1
+ 2685 1
= 2688 2667
+ 672 1
+ 51 8
= 2690 2691
all 2692
spec 23 51 459
spec 2693 98 2694
spec 2689 1 2695
subst 2687 2657 2649 2665 2696
= 2640 13
= 373 1
spec 2660 51 2661
= 1 1926
= 1926 1
+ 98 0
s 2703
+ 113 0
s 2705
= 2706 179
add0 98
law 2708
refl 2704
law 2710
subst 2707 2703 98 2709 2711
addS 98 0
law 2713
subst 2702 2704 214 2712 2714
refl 1913
law 2716
subst 2701 1913 214 2715 2717
subst 2699 1913 2683 2700 2718
refl 396
law 2720
subst 2698 214 2683 2719 2721
subst 2641 2684 2649 2697 2722
subst 2641 2649 2650 2682 2723
subst 2647 179 5 2276 2724
subst 2641 121 17 2646 2725
mp 2609 2639 2726
intro 2727
mp 2638 459 2728
intro 2729
gen 2730
mp 182 2634 2731
intro 2732
dne 2733
mp 2612 459 2734
intro 2735
= 98 99
= 1 2703
add0 17
law 2739
refl 1955
law 2741
subst 2738 1955 17 2740 2742
subst 2737 0 1 641 2743
subst 514 25 5 459 2744
mp 37 459 2745
intro 2746
dne 2747
mp 2612 459 2748
intro 2749
mp 178 2736 2750
intro 2751
dne 2752
mp 2612 459 2753
intro 2754
gen 2755
mp 93 459 2756
intro 2757
dne 2758
intro 2759
intro 2760
gen 2761
gen 2762
mp 197 2633 2763
intro 2764
imp 172 80
= 8 154
imp 2767 80
all 2768
imp 2769 80
imp 2766 2770
all 2771
imp 192 2772
all 2773
imp 88 80
= 8 0
imp 2776 80
all 2777
imp 2778 80
imp 2775 2779
all 2780
ind 192
mp 88 459 1870
intro 2783
dne 2784
intro 2785
gen 2786
mp 2781 2782 2787
= 25 214
imp 2789 80
all 2790
imp 2791 80
= 8 373
imp 2793 80
all 2794
imp 2795 80
spec 161 1 459
spec 160 17 2797
= 114 5
imp 2799 80
all 2800
imp 2801 80
imp 2802 80
imp 2803 1260
spec 2804 1 459
imp 2802 1212
spec 161 17 459
spec 2806 1 2807
mp 107 2808 459
subst 1184 179 5 2276 2809
mp 2612 459 2810
intro 2811
mp 1822 2805 2812
mp 1826 2798 2813
subst 2796 179 5 2276 2814
mp 2792 459 2815
intro 2816
gen 2817
mp 182 2634 2818
intro 2819
dne 2820
mp 2770 459 2821
intro 2822
= 8 214
imp 2824 80
all 2825
imp 2826 80
spec 88 6 459
subst 2827 0 1 641 2828
mp 2770 459 2829
intro 2830
mp 178 2823 2831
intro 2832
dne 2833
intro 2834
gen 2835
intro 2836
gen 2837
mp 2774 2788 2838
mp 193 2765 2839
intro 2840
= 179 0
imp 2842 80
= 6 179
imp 2844 80
all 2845
imp 2846 80
imp 2843 2847
imp 184 2848
all 2849
imp 2217 80
= 0 179
imp 2852 80
all 2853
imp 2854 80
imp 2851 2855
ind 184
mp 2217 459 868
intro 2858
dne 2859
intro 2860
mp 2856 2857 2861
= 179 179
spec 2845 1 459
refl 179
law 2865
mp 2863 2864 2866
intro 2867
intro 2868
intro 2869
gen 2870
mp 2850 2862 2871
mp 185 2841 2872
intro 2873
mp 172 2616 459
spec 96 1 459
spec 95 5 2876
subst 314 5 1 459 2091
mp 342 2877 2878
mp 190 2875 2879
mp 2607 2608 2880
intro 2881
intro 2882
gen 2883
gen 2884
mp 176 2874 2885
intro 2886
nz 1
law 2888
+ 5 179
= 2890 1953
+ 1 6
= 2892 707
= 6 0
imp 2893 2894
+ 1 154
= 2896 13
= 154 5
imp 2897 2898
all 2899
spec 46 179 459
spec 2900 0 2901
spec 2895 5 2902
+ 17 6
= 2904 1
+ 154 5
= 2906 1
= 1 1955
refl 1953
law 2909
subst 2908 1953 5 1959 2910
subst 2907 5 1953 2911 459
+ 51 13
= 1 2906
+ 51 17
+ 2915 5
= 2916 1
+ 51 18
= 2918 202
spec 1949 1 1950
refl 2691
law 2921
subst 2919 8 13 2920 2922
+ 2915 1
+ 51 25
= 2924 2925
spec 2693 5 2694
spec 2926 1 2927
subst 2917 2691 2913 2923 2928
= 2906 13
refl 7
law 2931
subst 2930 6 672 1969 2932
subst 2907 2690 2913 2929 2933
subst 2914 7 2913 2934 2932
+ 5 202
+ 17 672
= 2937 1
+ 17 202
= 2939 2925
+ 98 8
+ 5 99
= 2941 2942
all 2943
spec 34 5 459
spec 2944 51 2945
spec 2940 1 2946
subst 2938 2691 2913 2923 2947
= 2904 25
refl 2890
law 2950
subst 2949 179 202 2016 2951
subst 2905 2936 2913 2948 2952
subst 2905 2913 7 2935 2953
subst 2905 7 1953 2912 2954
mp 2891 2903 2955
mp 2842 2889 2956
mp 80 459 2957
intro 2958
gen 2959
mp 165 459 2960
intro 2961
dne 2962
intro 2963
gen 2964
mp 168 2887 2965
intro 2966
spec 1249 1 459
+ 214 5
= 2969 179
= 1 121
refl 25
law 2972
subst 2971 25 5 459 2973
subst 314 5 25 2974 2091
= 2969 1
+ 51 42
s 25
s 121
= 1 2979
= 2979 1
+ 42 51
+ 5 98
+ 2983 51
= 2984 1
+ 1 2915
= 2936 2691
spec 34 1 459
spec 33 51 2988
spec 2987 17 2989
+ 1 1883
+ 5 1913
= 2992 8
= 99 2648
spec 15 17 459
spec 2994 51 2995
refl 2991
law 2997
subst 2993 1883 2915 2996 2998
+ 2983 1
= 3000 2942
spec 23 1 459
spec 22 17 3002
spec 3001 51 3003
subst 2985 2991 2986 2999 3004
subst 2985 2986 2977 2990 3005
s 42
= 1 2984
+ 42 0
s 3009
+ 2983 0
s 3011
= 3012 179
add0 42
law 3014
refl 3010
law 3016
subst 3013 3009 42 3015 3017
addS 42 0
law 3019
subst 2985 3010 3007 3018 3020
refl 2982
law 3022
subst 3008 2982 3007 3021 3023
= 2979 179
spec 2994 1 2995
refl 2978
law 3027
subst 3025 25 42 3026 3028
subst 2981 3007 2982 3024 3029
subst 2981 2982 2977 3006 3030
subst 2980 2978 2977 3031 3028
+ 2683 5
= 3033 1
+ 51 121
= 3035 202
refl 2925
law 3037
subst 3036 25 42 3026 3038
= 2684 2657
spec 2693 17 2694
spec 3040 1 3041
subst 3034 2925 2977 3039 3042
= 2969 13
= 214 1
= 1 1913
= 1913 1
= 2704 179
refl 1956
law 3049
subst 3048 1955 17 2740 3050
addS 17 0
law 3052
subst 3047 1956 154 3051 3053
refl 1883
law 3055
subst 3046 1883 154 3054 3056
subst 3045 1883 2915 2996 3057
refl 155
law 3059
subst 3044 154 2915 3058 3060
subst 2976 2924 2977 3043 3061
subst 2976 2977 2978 3032 3062
subst 2970 25 5 2975 3063
mp 156 2968 3064
intro 3065
mp 1251 459 3066
intro 3067
gen 3068
mp 93 459 3069
intro 3070
dne 3071
intro 3072
gen 3073
gen 3074
mp 162 2967 3075
intro 3076
spec 116 1 459
+ 99 5
= 3079 18
= 1891 99
= 1890 98
imp 3081 3082
+ 375 17
+ 3084 1
= 3085 8
= 3084 5
imp 3086 3087
all 3088
spec 40 99 459
spec 3089 17 3090
spec 3083 5 3091
+ 1890 17
= 3093 1
+ 1 2983
+ 119 5
= 1 3096
= 3096 1
+ 17 113
+ 3099 5
= 3100 1
+ 5 2648
spec 2944 1 2945
spec 32 98 3103
+ 17 1890
= 3105 25
refl 2942
law 3107
subst 3106 99 2648 2662 3108
+ 3099 1
+ 17 114
= 3110 3111
= 145 2941
all 3113
spec 23 5 459
spec 3114 98 3115
spec 3112 1 3116
subst 3101 2942 3102 3109 3117
subst 3101 3102 3095 3104 3118
= 3096 13
spec 2660 5 2661
refl 145
law 3122
subst 3120 121 2983 3121 3123
subst 3098 3000 3095 3119 3124
subst 3097 145 3095 3125 3123
+ 2648 5
+ 5 113
+ 3128 17
= 3129 1
+ 1 121
+ 5 119
= 3132 8
refl 3131
law 3134
subst 3133 121 2983 3121 3135
+ 3128 1
+ 5 114
= 3137 3138
spec 22 98 3002
spec 3139 5 3140
subst 3130 3131 3095 3136 3141
= 3093 42
refl 3079
law 3144
subst 3143 99 2648 2662 3145
subst 3094 3127 3095 3142 3146
subst 3094 3095 145 3126 3147
subst 3094 145 18 459 3148
mp 3080 3092 3149
mp 100 3078 3150
intro 3151
mp 118 459 3152
intro 3153
gen 3154
mp 148 459 3155
intro 3156
dne 3157
intro 3158
gen 3159
gen 3160
gen 3161
mp 153 3077 3162
intro 3163
* 375 98
+ 3165 1
= 3166 132
imp 3167 80
all 3168
imp 3169 80
* 595 113
+ 3171 1
= 3172 3165
imp 3173 80
all 3174
imp 3175 80
* 5 98
+ 3177 758
+ 3165 3178
= 3179 132
spec 3174 3178 459
* 17 113
+ 3182 61
+ 3171 3183
= 3184 1417
+ 375 5
+ 595 17
= 1 3187
refl 3186
law 3189
subst 3188 3186 113 459 3190
subst 607 113 3186 3191 1384
* 3187 5
+ 3182 3193
+ 3171 3194
* 3187 1
= 3195 3196
= 1 1890
refl 99
law 3199
subst 3198 99 17 459 3200
subst 294 17 99 3201 2136
= 3195 1
* 98 375
+ 3177 3204
+ 1446 3205
+ 61 3206
* 3186 99
* 3187 1890
= 1 3209
= 3209 1
+ 5 375
* 3212 2648
+ 17 595
* 3214 3128
= 3215 1
+ 61 3177
+ 1446 3204
+ 3217 3218
* 5 17
+ 3220 3182
* 5 595
* 113 595
+ 3222 3223
+ 3221 3224
= 3225 1
+ 3177 3218
+ 61 3227
+ 3182 3224
+ 3220 3229
+ 3220 1
= 3230 3231
+ 3222 1
+ 3182 3233
+ 3182 1
+ 3222 3235
= 3234 3236
+ 3204 8
+ 3204 1
+ 5 3239
= 3238 3240
all 3241
spec 34 3177 459
spec 3242 1446 3243
spec 3237 3204 3244
refl 3228
law 3246
subst 3232 3227 3206 3245 3247
+ 3221 1
+ 3220 3235
= 3249 3250
* 17 98
+ 3252 5
+ 3253 1
+ 3252 8
= 3254 3255
all 3256
spec 23 61 459
spec 3257 3177 3258
spec 3251 3218 3259
subst 3226 3228 3207 3248 3260
* 5 2648
* 375 2648
+ 3262 3263
* 17 3128
* 595 3128
+ 3265 3266
= 3267 1
+ 3217 3263
+ 3221 3266
= 3270 3249
= 3266 1
+ 798 3165
+ 998 3171
= 3274 1
+ 1446 3165
+ 3222 3171
= 3277 3233
* 595 1
* 1 595
= 3279 3280
spec 63 375 459
spec 3281 98 3282
refl 3276
law 3284
subst 3278 3165 3204 3283 3285
+ 1 3171
= 3274 3287
spec 3281 1 3282
refl 3273
law 3290
subst 3288 798 1446 3289 3291
subst 3275 3276 3218 3286 3292
* 595 8
+ 998 3279
= 3294 3295
* 815 8
* 815 1
+ 1026 3298
= 3297 3299
all 3300
spec 71 375 459
spec 3301 1 3302
spec 3296 98 3303
subst 3272 3273 3218 3293 3304
refl 3269
law 3306
subst 3271 3263 3218 3305 3307
+ 1 3266
= 3267 3309
= 3265 1
+ 56 3177
+ 66 3182
+ 1 3182
= 3313 3314
= 67 681
spec 63 5 459
spec 3316 1 3317
refl 3312
law 3319
subst 3315 56 61 3318 3320
* 98 8
+ 134 296
= 3322 3323
all 3324
spec 71 5 459
spec 3325 1 3326
spec 69 98 3327
subst 3311 3312 3217 3321 3328
refl 3264
law 3330
subst 3310 3262 3217 3329 3331
subst 3268 3269 3219 3308 3332
* 3214 1
+ 67 3279
= 3334 3335
* 121 1
+ 296 56
= 3337 3338
all 3339
spec 77 5 459
spec 3340 375 3341
spec 3336 2648 3342
subst 3216 3264 3219 3333 3343
subst 3216 3219 3207 3261 3344
* 3212 99
* 3214 1890
= 3347 3334
refl 3346
law 3349
subst 3348 99 2648 2662 3350
* 1 1890
= 3209 3352
+ 1 595
= 1234 3354
spec 15 375 459
spec 3355 5 3356
refl 3208
law 3358
subst 3353 3186 3212 3357 3359
subst 3211 3346 3213 3351 3360
subst 3211 3213 3207 3345 3361
subst 3210 3208 3207 3362 3359
+ 1446 3177
+ 61 3364
+ 3204 3365
+ 3222 3182
+ 3220 3367
+ 3223 3368
= 3369 1
+ 3204 3364
+ 61 3371
+ 3223 3367
+ 3220 3373
= 3374 3231
= 3373 1
+ 3204 3177
+ 1446 3377
+ 3223 3182
+ 3222 3379
= 3380 3233
+ 3223 1
+ 1 3223
= 3382 3383
spec 15 3204 459
spec 3384 3177 3385
refl 3378
law 3387
subst 3381 3377 3205 3386 3388
+ 3223 3233
+ 3222 3382
= 3390 3391
* 375 815
+ 3393 8
+ 3393 1
+ 5 3395
= 3394 3396
all 3397
spec 34 3204 459
spec 3398 1446 3399
spec 3392 3177 3400
subst 3376 3378 3206 3389 3401
refl 3372
law 3403
subst 3375 3371 3206 3402 3404
+ 3223 3231
+ 3220 3382
= 3406 3407
spec 3398 61 3399
spec 3408 3364 3409
subst 3370 3372 3207 3405 3410
* 3186 1
+ 3177 3412
+ 3204 3413
+ 3223 3194
= 3415 3382
= 3194 1
+ 61 1446
+ 3177 3418
+ 3220 3222
+ 3182 3420
= 3421 1
+ 3177 1446
+ 61 3423
+ 3182 3222
+ 3220 3425
= 3426 3231
= 3235 3314
spec 15 3177 459
spec 3428 1446 3429
refl 3424
law 3431
subst 3427 3423 3364 3430 3432
+ 3182 3231
= 3434 3250
spec 3242 61 3243
spec 3435 1446 3436
subst 3422 3424 3365 3433 3437
= 3194 3235
= 3193 1
* 3212 1
* 3214 5
= 3442 1
+ 56 798
+ 66 998
= 3445 1
+ 61 798
+ 3220 998
= 3448 3231
refl 3447
law 3450
subst 3449 798 1446 3289 3451
+ 1 998
= 3445 3453
refl 3444
law 3455
subst 3454 56 61 3318 3456
subst 3446 3447 3418 3452 3457
spec 3336 1 3342
subst 3443 3444 3418 3458 3459
= 3193 61
refl 3412
law 3462
subst 3461 3186 3212 3357 3463
subst 3440 3441 3418 3460 3464
refl 3413
law 3466
subst 3439 3412 3418 3465 3467
subst 3417 3419 3365 3438 3468
refl 3414
law 3470
subst 3416 3413 3365 3469 3471
+ 1 3194
= 3195 3473
+ 3165 3413
refl 3475
law 3476
subst 3474 3165 3204 3283 3477
subst 3203 3414 3366 3472 3478
subst 3203 3366 3207 3411 3479
subst 3203 3207 3208 3363 3480
subst 3197 99 17 3202 3481
subst 3185 3186 113 3192 3482
mp 3180 3181 3483
intro 3484
mp 3176 459 3485
intro 3486
gen 3487
mp 102 459 3488
intro 3489
dne 3490
mp 3170 459 3491
intro 3492
gen 3493
mp 117 459 3494
intro 3495
dne 3496
intro 3497
intro 3498
gen 3499
gen 3500
gen 3501
gen 3502
mp 144 3164 3503
intro 3504
+ 375 98
+ 3506 1
= 3507 119
imp 3508 80
all 3509
imp 3510 80
+ 595 113
+ 3512 1
= 3513 3506
imp 3514 80
all 3515
imp 3516 80
+ 3506 8
= 3518 119
spec 3515 8 459
+ 3512 18
= 3521 2648
+ 3187 1
= 3521 3523
= 3521 1
+ 98 375
+ 5 3526
+ 1 3527
+ 3186 99
+ 3187 1890
= 1 3530
= 3530 1
+ 3212 2648
+ 3214 3128
= 3534 1
+ 1 3526
+ 5 3536
spec 32 3526 3103
+ 375 2648
+ 5 3539
+ 595 3128
+ 17 3541
= 3542 25
= 3541 1
+ 1 3506
+ 5 3512
= 3546 8
spec 3355 98 3356
refl 3545
law 3549
subst 3547 3506 3526 3548 3550
+ 595 8
+ 5 1234
= 3552 3553
+ 815 8
+ 815 1
+ 5 3556
= 3555 3557
all 3558
spec 34 375 459
spec 3559 1 3560
spec 3554 98 3561
subst 3544 3545 3536 3551 3562
refl 3540
law 3564
subst 3543 3539 3536 3563 3565
+ 3214 1
+ 17 1234
= 3567 3568
spec 3114 375 3115
spec 3569 2648 3570
subst 3535 3540 3537 3566 3571
subst 3535 3537 3528 3538 3572
+ 3212 99
+ 3214 1890
= 3575 3567
refl 3574
law 3577
subst 3576 99 2648 2662 3578
+ 1 1890
= 3530 3580
refl 3529
law 3582
subst 3581 3186 3212 3357 3583
subst 3532 3574 3533 3579 3584
subst 3532 3533 3528 3573 3585
subst 3531 3529 3528 3586 3583
+ 3526 13
+ 113 595
+ 5 17
+ 3589 3590
= 3591 1
+ 1 3212
+ 98 3593
+ 5 3214
+ 113 3595
= 3596 1
+ 98 3212
+ 1 3598
+ 113 3214
+ 5 3600
= 3601 8
+ 113 25
= 3603 3111
spec 2672 5 2673
spec 3604 375 3605
refl 3599
law 3607
subst 3602 3598 3527 3606 3608
+ 113 8
= 3610 3138
spec 2672 1 2673
spec 3611 3212 3612
subst 3597 3599 3528 3609 3613
+ 375 13
+ 98 3615
+ 595 3590
+ 113 3617
= 3618 114
= 3617 1
+ 1 3186
+ 5 3187
= 3622 8
refl 3621
law 3624
subst 3623 3186 3212 3357 3625
spec 3554 5 3561
subst 3620 3621 3593 3626 3627
refl 3616
law 3629
subst 3619 3615 3593 3628 3630
+ 3589 1
+ 113 1234
= 3632 3633
+ 3186 1
= 3635 2669
all 3636
spec 23 98 459
spec 3637 375 3638
spec 3634 13 3639
subst 3592 3616 3594 3631 3640
subst 3592 3594 3528 3614 3641
+ 3526 8
+ 3589 18
= 3644 3632
refl 3643
law 3646
subst 3645 8 13 2920 3647
+ 1 18
= 3521 3649
refl 3518
law 3651
subst 3650 3506 3526 3548 3652
subst 3525 3643 3588 3648 3653
subst 3525 3588 3528 3642 3654
subst 3525 3528 3529 3587 3655
subst 3524 99 17 3202 3656
subst 3522 3186 113 3192 3657
mp 3519 3520 3658
intro 3659
mp 3517 459 3660
intro 3661
gen 3662
mp 102 459 3663
intro 3664
dne 3665
mp 3511 459 3666
intro 3667
gen 3668
mp 117 459 3669
intro 3670
dne 3671
intro 3672
intro 3673
gen 3674
gen 3675
gen 3676
gen 3677
mp 131 3505 3678
intro 3679
= 3610 17
spec 1231 8 459
+ 375 18
= 3683 1
= 3683 13
= 1 3084
refl 1890
law 3687
subst 3686 1890 98 459 3688
refl 98
law 3690
subst 578 98 1890 3689 3691
+ 1 3128
+ 3084 5
= 1 3694
= 3694 1
+ 17 375
+ 3697 5
= 3698 1
+ 5 1370
spec 32 113 3103
+ 17 3186
= 3702 25
= 1229 1373
spec 15 113 459
spec 3704 1 3705
refl 3138
law 3707
subst 3703 114 1370 3706 3708
+ 3697 1
+ 17 1229
= 3710 3711
spec 3114 113 3115
spec 3712 1 3713
subst 3699 3138 3700 3709 3714
subst 3699 3700 3693 3701 3715
= 3694 13
spec 3704 5 3705
refl 1891
law 3719
subst 3717 1890 3128 3718 3720
subst 3696 3137 3693 3716 3721
subst 3695 1891 3693 3722 3720
+ 113 13
+ 375 3590
= 3725 1
+ 5 3084
= 3727 8
refl 3580
law 3729
subst 3728 1890 3128 3718 3730
all 3554
spec 34 113 459
spec 3732 1 3733
spec 2671 5 3734
subst 3726 3580 3693 3731 3735
= 3683 1229
refl 3610
law 3738
subst 3737 8 13 2920 3739
subst 3684 3724 3693 3736 3740
subst 3684 3693 1891 3723 3741
subst 3685 1890 98 3692 3742
subst 3684 99 17 3202 3743
mp 3681 3682 3744
intro 3745
mp 1233 459 3746
intro 3747
gen 3748
mp 102 459 3749
intro 3750
dne 3751
mp 1899 459 3752
intro 3753
gen 3754
mp 102 459 3755
intro 3756
dne 3757
intro 3758
intro 3759
gen 3760
gen 3761
gen 3762
mp 112 3680 3763
intro 3764
= 1953 1
spec 92 0 459
= 1955 1
subst 3768 5 1 459 1959
mp 3766 3767 3769
intro 3770
intro 3771
gen 3772
gen 3773
mp 97 3765 3774
intro 3775
spec 86 1 459
mp 3 3777 893
intro 3778
gen 3779
mp 89 3776 3780
intro 3781
= 707 1
spec 81 0 459
mp 3783 3784 2008
intro 3785
gen 3786
mp 84 3782 3787
intro 3788
+ 98 17
* 3790 5
= 3791 1
* 1 18
* 5 3790
= 3794 1
+ 681 61
+ 3177 3220
= 3797 1
+ 67 61
+ 134 3220
= 3800 2163
spec 63 1 459
spec 62 5 3802
refl 3799
law 3804
subst 3801 61 56 3803 3805
+ 1 3220
= 3797 3807
spec 62 17 3802
refl 3796
law 3810
subst 3808 681 67 3809 3811
subst 3798 3799 74 3806 3812
* 5 99
+ 3177 56
= 3814 3815
spec 71 1 459
spec 70 17 3817
spec 3816 5 3818
subst 3795 3796 74 3813 3819
* 3790 1
* 1 3790
= 3821 3822
spec 63 18 459
spec 3823 1 3824
subst 3792 3793 74 3820 3825
gen 3826
gen 3827
gen 3828
mp 78 3789 3829
intro 3830
* 17 2890
* 17 179
+ 66 3833
= 3832 3834
imp 69 3835
all 3836
* 5 707
+ 56 2219
= 3838 3839
ind 69
* 17 1953
= 3842 1
= 66 1
+ 56 0
+ 66 0
= 3846 237
* 17 0
= 1 3848
mul0 5
law 3850
refl 2219
law 3852
subst 3849 2219 0 3851 3853
refl 3845
law 3855
subst 3847 0 2219 3854 3856
= 1 3846
add0 56
law 3859
subst 3858 3845 56 3860 3856
subst 3844 3845 3839 3857 3861
= 3842 67
refl 3838
law 3864
subst 3863 707 1 2008 3865
subst 3843 56 3839 3862 3866
mp 3840 3841 3867
* 98 2904
= 3869 1
* 17 9
s 18
* 98 3872
= 3873 1
+ 65 17
* 98 18
+ 3876 98
= 3877 1
+ 68 17
+ 262 134
+ 3880 98
= 3881 1
+ 67 17
+ 66 3883
+ 134 98
+ 262 3885
= 3886 263
* 98 6
= 1 3888
mulS 17 1
law 3890
refl 3833
law 3892
subst 3889 3833 3883 3891 3893
refl 3884
law 3895
subst 3887 3883 3833 3894 3896
+ 3880 1
+ 262 2163
= 3898 3899
+ 959 1
+ 401 8
= 3901 3902
all 3903
spec 23 66 459
spec 3904 67 3905
spec 3900 17 3906
subst 3882 3884 3834 3897 3907
= 3877 2648
refl 3875
law 3910
subst 3909 65 68 459 3911
subst 3878 3879 3834 3908 3912
mulS 17 8
law 3914
subst 3874 3875 3834 3913 3915
= 3869 296
addS 5 1
law 3918
refl 3832
law 3920
subst 3917 2890 9 3919 3921
subst 3870 3871 3834 3916 3922
intro 3923
gen 3924
mp 3837 3868 3925
gen 3926
gen 3927
mp 72 3831 3928
intro 3929
* 5 179
* 179 5
= 3931 3932
imp 62 3933
all 3934
* 1 0
= 3936 48
ind 62
= 2219 1
= 1 896
spec 49 1 459
refl 48
law 3942
subst 3940 48 0 3941 3943
mul0 1
law 3945
subst 3939 0 48 3944 3946
mp 3937 3938 3947
* 17 6
= 3949 1
+ 56 5
+ 66 17
= 3952 1
+ 61 5
* 6 17
= 1 3955
spec 59 1 459
spec 58 5 3957
refl 3932
law 3959
subst 3956 3932 3954 3958 3960
= 3952 42
refl 3951
law 3963
subst 3962 56 61 459 3964
subst 3953 3954 3932 3961 3965
mulS 5 1
law 3967
subst 3950 3951 3932 3966 3968
intro 3969
gen 3970
mp 3935 3948 3971
gen 3972
mp 64 3930 3973
intro 3974
* 6 179
+ 3931 179
= 3976 3977
imp 58 3978
all 3979
+ 3936 0
= 2414 3981
ind 58
= 2418 1
+ 2219 0
= 1 3985
add0 3936
law 3987
refl 3981
law 3989
subst 3986 3981 3936 3988 3990
= 1 2219
refl 3936
law 3993
subst 3992 3936 0 3946 3994
subst 859 3936 3981 3991 3995
subst 3984 0 3981 3996 2422
mp 3982 3983 3997
* 154 6
= 3999 1
+ 1268 154
= 4001 1
+ 57 6
+ 66 5
+ 4004 154
= 4005 1
+ 57 5
s 4007
+ 4004 17
s 4009
= 4010 1
+ 3951 1
s 4012
+ 3952 5
s 4014
= 4015 1
+ 3951 179
+ 3952 6
= 4018 2892
= 1 3949
refl 3931
law 4021
subst 4020 3931 3951 3968 4022
refl 4017
law 4024
subst 4019 3951 3931 4023 4025
= 1 4018
addS 3951 1
law 4028
subst 4027 4017 4013 4029 4025
subst 4016 4017 3977 4026 4030
= 4010 179
+ 4004 1
+ 237 5
= 4033 4034
+ 884 1
+ 263 5
= 4036 4037
all 4038
spec 29 56 459
spec 4039 1 4040
spec 4035 5 4041
refl 4008
law 4043
subst 4032 4007 4012 4042 4044
subst 4011 4013 3977 4031 4045
addS 57 5
law 4047
subst 4006 4008 3977 4046 4048
= 4001 2896
subst 4050 55 57 459 2549
subst 4002 4003 3977 4049 4051
mulS 6 1
law 4053
subst 4000 2547 3977 4052 4054
intro 4055
gen 4056
mp 3980 3998 4057
gen 4058
mp 60 3975 4059
intro 4060
* 51 179
= 4062 179
imp 53 4063
all 4064
* 51 0
= 4066 0
ind 53
mul0 51
law 4069
mp 4067 4068 4070
* 51 6
= 4072 1
+ 52 51
+ 651 51
= 4075 1
+ 52 0
s 4077
+ 651 0
s 4079
= 4080 1
s 52
s 651
= 4083 179
refl 4082
law 4085
subst 4084 52 1 459 4086
= 4080 179
add0 52
law 4089
refl 4078
law 4091
subst 4088 4077 52 4090 4092
subst 4081 4082 179 4087 4093
addS 52 0
law 4095
subst 4076 4078 179 4094 4096
mulS 51 1
law 4098
subst 4073 4074 179 4097 4099
intro 4100
gen 4101
mp 4065 4071 4102
mp 54 4061 4103
intro 4104
* 0 179
= 4106 0
imp 49 4107
all 4108
* 0 0
= 4110 0
ind 49
mul0 0
law 4113
mp 4111 4112 4114
* 0 6
= 4116 1
+ 48 0
+ 896 0
= 4119 1
add0 48
law 4121
subst 4120 48 0 459 4122
mulS 0 1
law 4124
subst 4117 4118 0 4123 4125
intro 4126
gen 4127
mp 4109 4115 4128
mp 50 4105 4129
intro 4130
= 99 25
= 98 17
imp 4132 4133
= 114 8
imp 4135 979
all 4136
spec 40 17 459
spec 4137 5 4138
spec 4134 1 4139
= 121 1
= 2983 1
spec 14 5 1999
subst 4142 13 8 4143 459
subst 4141 42 8 4144 3026
mp 36 4140 4145
intro 4146
gen 4147
gen 4148
gen 4149
mp 47 4131 4150
intro 4151
+ 17 179
= 4153 2890
imp 4154 37
imp 38 4155
all 4156
= 1953 707
imp 4158 90
ind 38
subst 3768 707 1 2008 459
subst 418 1953 1 4161 2911
intro 4162
mp 4159 4160 4163
= 2978 9
inj 25 8
law 4166
+ 98 6
= 4168 1
subst 4169 2890 9 3919 459
= 1 4168
addS 17 1
law 4172
refl 4153
law 4174
subst 4171 4153 2978 4173 4175
subst 2981 4153 9 4170 4176
mp 4165 4167 4177
mp 36 459 4178
intro 4179
intro 4180
gen 4181
mp 4157 4164 4182
gen 4183
gen 4184
mp 41 4152 4185
intro 4186
+ 98 18
= 4188 1
+ 3790 5
= 4190 1
+ 3590 1
+ 17 98
+ 4193 1
+ 17 99
= 4194 4195
spec 3114 17 3115
spec 4196 1 4197
= 4190 13
spec 2994 5 2995
refl 19
law 4201
subst 4199 18 3590 4200 4202
subst 4191 4192 31 4198 4203
= 1 4190
+ 3790 1
+ 98 25
= 4206 4207
= 1891 3610
all 4209
spec 23 17 459
spec 4210 5 4211
spec 4208 1 4212
subst 4205 19 20 4213 4202
subst 4189 19 31 4204 4214
gen 4215
gen 4216
gen 4217
mp 35 4187 4218
intro 4219
+ 17 13
+ 121 17
= 1 4222
spec 4210 1 4211
spec 3113 5 4224
refl 26
law 4226
subst 4223 26 4221 4225 4227
= 4188 99
refl 20
law 4230
subst 4229 8 13 2920 4231
subst 4189 4221 26 4228 4232
subst 4191 20 26 4233 4213
gen 4234
gen 4235
gen 4236
mp 30 4220 4237
intro 4238
+ 18 179
+ 17 2890
= 4240 4241
imp 21 4242
all 4243
+ 8 0
+ 5 707
= 4245 4246
ind 21
+ 18 0
= 4249 1
= 18 25
= 1 1953
refl 707
law 4253
subst 4252 707 1 2008 4254
refl 8
law 4256
subst 4251 1 707 4255 4257
add0 8
law 4259
subst 4250 8 4246 4258 4260
mp 4247 4248 4261
+ 3790 6
= 4263 1
s 19
s 4190
= 4266 1
s 20
s 4188
= 4269 1
+ 17 9
+ 98 3872
= 4272 99
= 1 2904
subst 4274 2890 9 3919 2951
refl 4271
law 4276
subst 4273 9 2890 4275 4277
= 1 4272
addS 17 8
law 4280
subst 4279 4271 4268 4281 4277
subst 4270 4271 4241 4278 4282
= 4266 179
refl 4265
law 4285
subst 4284 19 20 459 4286
subst 4267 4268 4241 4283 4287
addS 18 1
law 4289
subst 4264 4265 4241 4288 4290
intro 4291
gen 4292
mp 4244 4262 4293
gen 4294
gen 4295
mp 24 4239 4296
intro 4297
+ 179 5
= 2890 4299
imp 14 4300
all 4301
= 707 2
ind 14
+ 0 5
= 1 4305
refl 2
law 4307
subst 4306 2 1 893 4308
subst 3766 1 2 4309 2008
mp 4303 4304 4310
= 3872 1
s 13
+ 6 17
= 1 4314
spec 11 1 459
spec 10 5 4316
refl 4299
law 4318
subst 4315 4299 4313 4317 4319
= 3872 179
refl 9
law 4322
subst 4321 8 13 459 4323
subst 4312 4313 4299 4320 4324
subst 2905 9 4299 4325 3919
intro 4326
gen 4327
mp 4302 4311 4328
gen 4329
mp 16 4298 4330
intro 4331
+ 6 179
s 2890
= 4333 4334
imp 10 4335
all 4336
+ 179 0
= 4338 2005
ind 10
+ 6 0
= 4341 1
subst 2844 1 707 4255 2866
add0 179
law 4344
subst 4342 179 2005 4343 4345
mp 4339 4340 4346
+ 154 6
= 4348 1
s 7
s 2906
= 4351 1
s 9
s 3872
= 4354 179
refl 4353
law 4356
subst 4355 9 2890 4275 4357
= 4351 179
refl 4350
law 4360
subst 4359 7 9 459 4361
subst 4352 4353 4334 4358 4362
addS 6 1
law 4364
subst 4349 4350 4334 4363 4365
intro 4366
gen 4367
mp 4337 4347 4368
gen 4369
mp 12 4332 4370
intro 4371
+ 0 179
= 4373 179
imp 3 4374
all 4375
+ 0 0
= 4377 0
ind 3
add0 0
law 4380
mp 4378 4379 4381
+ 0 6
= 4383 1
s 2
s 4305
= 4386 179
refl 4385
law 4388
subst 4387 2 1 459 4389
addS 0 1
law 4391
subst 4384 4385 179 4390 4392
intro 4393
gen 4394
mp 4376 4382 4395
mp 4 4372 4396"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) :=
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
