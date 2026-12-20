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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n3
= 9 10
imp 11 5
all 12
imp 13 5
imp 14 4
+ 10 1
= 16 3
imp 17 5
all 18
imp 19 5
z
= 1 21
imp 20 22
imp 23 5
imp 15 24
imp 25 5
+ 1 1
= 0 27
imp 28 5
all 29
imp 30 5
imp 26 31
all 32
= 3 27
imp 34 5
all 35
imp 36 5
imp 37 31
imp 31 37
imp 39 5
imp 38 40
imp 41 5
imp 33 42
imp 42 33
imp 44 5
imp 43 45
imp 46 5
imp 8 47
all 48
all 49"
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
= 25 111
imp 215 83
all 216
imp 217 83
imp 218 200
imp 116 190
imp 220 83
imp 219 221
imp 222 83
imp 223 83
all 224
imp 225 83
all 226
all 227
+ 1 1
= 5 229
imp 230 83
all 231
imp 232 83
s 51
* 234 1
= 235 5
imp 236 83
all 237
imp 238 83
imp 233 239
imp 239 233
imp 241 83
imp 240 242
imp 243 83
all 244
= 8 0
imp 246 83
all 247
imp 248 83
imp 249 190
all 250
* 111 1
= 252 17
imp 253 83
all 254
imp 255 83
= 252 18
imp 257 83
all 258
imp 259 83
= 252 5
imp 261 83
all 262
imp 263 83
imp 260 264
imp 256 265
all 266
all 267
all 268
imp 260 256
imp 264 270
all 271
all 272
all 273
+ 17 147
+ 0 252
= 275 276
imp 277 83
all 278
imp 279 83
imp 280 83
all 281
imp 282 83
= 70 5
imp 284 83
all 285
imp 286 83
imp 283 287
all 288
all 289
v n5
* 291 5
+ 126 292
* 291 1
+ 111 294
= 293 295
imp 296 83
all 297
imp 298 83
imp 299 83
all 300
imp 301 83
+ 111 292
+ 17 294
= 303 304
imp 305 83
all 306
imp 307 83
imp 308 83
all 309
imp 310 83
= 293 304
imp 312 83
all 313
imp 314 83
imp 315 83
all 316
imp 317 83
imp 311 318
imp 302 319
all 320
all 321
all 322
all 323
* 126 5
+ 111 325
* 126 1
+ 17 327
= 326 328
imp 329 83
all 330
imp 331 83
imp 332 83
all 333
imp 334 83
+ 17 325
+ 111 327
= 336 337
imp 338 83
all 339
imp 340 83
imp 341 83
all 342
imp 343 83
imp 335 344
all 345
all 346
all 347
imp 287 283
all 349
all 350
+ 51 1
= 352 5
imp 353 83
all 354
imp 355 83
imp 356 196
all 357
= 352 6
imp 359 83
all 360
imp 361 83
all 362
s 111
= 7 364
imp 365 83
all 366
imp 367 83
* 364 1
+ 369 5
= 370 17
imp 371 83
all 372
imp 373 83
imp 374 83
imp 368 375
imp 376 83
imp 377 83
all 378
imp 379 83
all 380
all 381
= 7 111
imp 383 83
all 384
imp 385 83
+ 69 1
= 387 111
imp 388 83
imp 386 389
imp 390 83
imp 391 83
all 392
imp 393 83
imp 394 83
all 395
imp 396 83
imp 356 397
all 398
all 399
= 17 0
= 1 111
imp 401 402
= 352 111
imp 404 83
all 405
imp 406 83
+ 252 5
= 408 126
imp 409 83
all 410
imp 411 83
imp 412 83
imp 386 413
imp 414 83
imp 407 415
imp 416 83
imp 403 417
imp 418 83
imp 391 419
all 420
all 421
all 422
all 423
= 5 0
= 1 17
imp 425 426
= 352 17
imp 428 83
all 429
imp 430 83
= 7 17
imp 432 83
all 433
imp 434 83
+ 70 5
= 436 111
imp 437 83
all 438
imp 439 83
imp 440 83
imp 435 441
imp 442 83
imp 431 443
imp 444 83
imp 427 445
imp 446 83
imp 447 83
all 448
imp 449 83
all 450
all 451
imp 172 107
all 453
all 454
= 234 0
= 1 5
imp 456 457
= 352 234
imp 459 83
all 460
imp 461 83
= 7 234
imp 463 83
all 464
imp 465 83
+ 235 5
= 467 17
imp 468 83
all 469
imp 470 83
imp 471 83
imp 466 472
imp 473 83
imp 462 474
imp 475 83
imp 458 476
imp 477 83
= 1 51
imp 191 479
imp 478 480
all 481
all 482
imp 401 425
= 7 126
imp 485 83
all 486
imp 487 83
* 111 17
+ 489 1
= 490 126
imp 491 83
imp 488 492
imp 493 83
imp 494 83
all 495
imp 496 83
imp 407 497
imp 498 83
imp 484 499
imp 500 83
imp 391 501
all 502
all 503
all 504
all 505
imp 425 190
imp 431 394
imp 508 83
imp 507 509
imp 510 83
imp 511 83
all 512
imp 513 83
all 514
all 515
imp 199 435
all 517
all 518
s 126
+ 520 1
s 291
= 521 522
imp 523 83
all 524
imp 525 83
* 520 5
+ 527 111
= 528 291
* 520 1
+ 530 17
= 531 291
imp 532 203
imp 529 533
imp 526 534
all 535
all 536
all 537
all 538
all 539
all 540
+ 364 1
= 542 291
imp 543 83
all 544
imp 545 83
* 126 111
+ 547 17
= 548 291
imp 549 83
imp 546 550
imp 551 83
= 7 291
imp 553 83
all 554
imp 555 83
+ 325 1
= 557 291
imp 558 83
imp 556 559
imp 560 83
= 111 5
= 17 1
imp 563 83
imp 562 564
imp 565 83
imp 561 566
imp 552 567
all 568
all 569
all 570
all 571
all 572
all 573
imp 419 391
imp 501 575
imp 407 576
all 577
all 578
all 579
all 580
imp 419 388
imp 501 582
all 583
all 584
all 585
all 586
+ 126 252
= 275 588
imp 589 83
all 590
imp 591 83
imp 592 83
all 593
imp 594 83
imp 447 595
all 596
all 597
all 598
= 25 69
imp 600 83
all 601
imp 602 83
imp 356 603
all 604
all 605
imp 191 107
imp 287 607
all 608
all 609
+ 17 126
+ 611 292
+ 17 111
+ 613 294
= 612 614
imp 615 83
all 616
imp 617 83
imp 618 83
all 619
imp 620 83
imp 621 302
all 622
all 623
all 624
all 625
imp 302 621
all 627
all 628
all 629
all 630
+ 111 17
+ 632 327
= 326 633
imp 634 83
all 635
imp 636 83
imp 637 83
all 638
imp 639 83
imp 640 264
imp 264 640
imp 642 83
imp 641 643
imp 644 83
all 645
all 646
all 647
+ 613 1
= 649 5
imp 650 83
all 651
imp 652 83
imp 185 653
imp 335 654
all 655
all 656
all 657
+ 5 111
= 168 659
imp 660 83
all 661
imp 662 83
imp 663 107
imp 335 664
all 665
all 666
all 667
= 168 111
imp 669 83
all 670
imp 671 83
imp 386 103
imp 672 673
imp 335 674
all 675
all 676
all 677
+ 17 252
= 275 679
imp 680 83
all 681
imp 682 83
imp 683 83
all 684
imp 685 83
all 686
all 687
* 0 5
+ 111 689
+ 17 48
= 690 691
imp 692 83
all 693
imp 694 83
imp 695 83
all 696
imp 697 83
imp 698 103
imp 103 698
imp 700 83
imp 699 701
imp 702 83
all 703
all 704
= 126 0
= 5 111
imp 706 707
= 352 291
imp 709 83
all 710
imp 711 83
= 168 291
imp 713 83
all 714
imp 715 83
+ 294 17
= 717 126
imp 718 83
all 719
imp 720 83
imp 721 83
imp 716 722
imp 723 83
imp 712 724
imp 725 83
imp 708 726
imp 727 83
imp 706 426
+ 294 5
= 730 111
imp 731 83
all 732
imp 733 83
imp 734 83
imp 556 735
imp 736 83
imp 712 737
imp 738 83
imp 729 739
imp 740 83
v n6
* 742 5
+ 291 743
* 742 1
+ 126 745
= 744 746
imp 747 83
all 748
imp 749 83
imp 750 83
all 751
imp 752 83
imp 753 103
imp 103 753
imp 755 83
imp 754 756
imp 757 83
imp 741 758
imp 728 759
all 760
all 761
all 762
all 763
all 764
imp 401 707
+ 252 17
= 767 126
imp 768 83
all 769
imp 770 83
imp 771 83
imp 672 772
imp 773 83
imp 407 774
imp 775 83
imp 766 776
imp 777 83
imp 419 103
imp 778 779
all 780
all 781
all 782
all 783
= 436 0
imp 785 83
all 786
imp 787 83
imp 788 83
imp 435 789
imp 790 83
imp 431 791
imp 792 83
imp 507 793
imp 794 83
imp 795 190
all 796
all 797
= 70 111
imp 799 83
all 800
imp 801 83
imp 190 802
imp 802 190
imp 804 83
imp 803 805
imp 806 83
imp 447 807
all 808
all 809
all 810
+ 126 69
+ 111 70
= 812 813
imp 814 83
all 815
imp 816 83
imp 817 83
all 818
imp 819 83
imp 425 402
= 436 126
imp 822 83
all 823
imp 824 83
imp 825 83
imp 435 826
imp 827 83
imp 431 828
imp 829 83
imp 821 830
imp 831 83
imp 832 426
all 833
imp 185 834
imp 820 835
all 836
all 837
all 838
imp 478 190
all 840
imp 233 841
imp 841 233
imp 843 83
imp 842 844
imp 845 83
all 846
imp 233 83
imp 478 479
all 849
imp 848 850
imp 850 848
imp 852 83
imp 851 853
imp 854 83
all 855
* 234 5
+ 111 857
+ 17 235
= 858 859
imp 860 83
all 861
imp 862 83
imp 863 83
all 864
imp 865 83
= 17 229
imp 867 83
all 868
imp 869 83
imp 870 233
imp 233 870
imp 872 83
imp 871 873
imp 874 83
imp 866 875
imp 875 866
imp 877 83
imp 876 878
imp 879 83
all 880
all 881
= 327 5
imp 883 83
all 884
imp 885 83
imp 302 886
imp 886 302
imp 888 83
imp 887 889
imp 890 83
imp 104 891
all 892
all 893
all 894
all 895
imp 223 233
all 897
imp 875 898
imp 898 875
hyp
= 25 126
imp 902 83
all 903
imp 904 83
= 8 111
imp 905 906
= 127 17
imp 908 83
all 909
imp 910 83
imp 911 190
imp 912 83
imp 907 913
imp 914 83
imp 915 83
all 916
imp 917 83
spec 227 5 901
spec 918 1 919
= 111 229
imp 921 83
all 922
imp 923 83
imp 924 870
imp 870 924
imp 926 83
imp 925 927
imp 928 83
+ 126 857
+ 111 235
= 930 931
imp 932 83
all 933
imp 934 83
imp 935 83
all 936
imp 937 83
imp 938 929
imp 929 938
imp 940 83
imp 939 941
+ 291 857
= 943 859
imp 944 83
all 945
imp 946 83
imp 947 83
all 948
imp 949 83
= 126 229
imp 951 83
all 952
imp 953 83
imp 954 233
imp 233 954
imp 956 83
imp 955 957
imp 958 83
imp 950 959
imp 959 950
imp 961 83
imp 960 962
imp 963 83
spec 881 17 901
spec 964 5 965
mp 939 901 901
intro 967
intro 968
mp 942 966 969
intro 970
dne 971
+ 126 235
= 858 973
imp 974 83
all 975
imp 976 83
imp 977 83
all 978
imp 979 83
= 930 859
imp 981 83
all 982
imp 983 83
imp 984 83
all 985
imp 986 83
+ 17 857
= 988 973
imp 989 83
all 990
imp 991 83
imp 992 83
all 993
imp 994 83
imp 987 995
= 988 931
imp 997 83
all 998
imp 999 83
imp 1000 83
all 1001
imp 1002 83
imp 866 1003
all 1004
spec 347 234 901
spec 1005 5 1006
spec 996 17 1007
imp 980 239
imp 239 980
imp 1010 83
imp 1009 1011
+ 291 235
= 930 1013
imp 1014 83
all 1015
imp 1016 83
imp 1017 83
all 1018
imp 1019 83
imp 1020 239
imp 239 1020
imp 1022 83
imp 1021 1023
imp 1024 83
imp 215 1025
= 943 931
imp 1027 83
all 1028
imp 1029 83
imp 1030 83
all 1031
imp 1032 83
imp 1033 239
imp 239 1033
imp 1035 83
imp 1034 1036
imp 1037 83
imp 117 1038
all 1039
imp 938 239
imp 239 938
imp 1042 83
imp 1041 1043
imp 1044 83
imp 104 1045
all 1046
all 1047
spec 895 234 901
spec 1048 5 1049
spec 1040 17 1050
spec 1026 1 1051
mp 219 901 901
intro 1053
intro 1054
mp 222 901 1055
intro 1056
dne 1057
mp 218 1058 901
mp 200 1052 1059
mp 1010 901 901
intro 1061
intro 1062
mp 1012 1060 1063
intro 1064
dne 1065
spec 244 1 901
mp 240 901 901
intro 1068
intro 1069
mp 243 1067 1070
intro 1071
dne 1072
= 112 126
imp 1074 83
all 1075
imp 1076 83
imp 1077 215
imp 131 190
imp 1079 83
imp 1078 1080
imp 1081 83
imp 1082 233
spec 1083 1 901
mp 223 1084 901
mp 233 1073 1085
mp 239 1066 1086
mp 980 1008 1087
mp 938 972 1088
mp 929 901 1089
intro 1090
gen 1091
mp 225 920 1092
intro 1093
dne 1094
intro 1095
mp 900 901 1096
mp 241 901 901
intro 1098
intro 1099
mp 243 1067 1100
intro 1101
dne 1102
mp 1009 901 901
intro 1104
intro 1105
mp 1012 1060 1106
intro 1107
dne 1108
= 988 1013
imp 1110 83
all 1111
imp 1112 83
imp 1113 83
all 1114
imp 1115 83
imp 950 1116
spec 1005 17 1006
spec 1117 5 1118
mp 940 901 901
intro 1120
intro 1121
mp 942 966 1122
intro 1123
dne 1124
mp 929 1125 901
mp 938 1119 1126
mp 980 1109 1127
mp 239 1103 1128
intro 1129
gen 1130
intro 1131
mp 899 1097 1132
intro 1133
intro 1134
gen 1135
gen 1136
intro 1137
+ 132 294
= 293 1139
imp 1140 83
all 1141
imp 1142 83
imp 1143 83
all 1144
imp 1145 83
imp 1146 886
imp 886 1146
imp 1148 83
imp 1147 1149
+ 291 17
+ 1151 745
= 744 1152
imp 1153 83
all 1154
imp 1155 83
imp 1156 83
all 1157
imp 1158 83
= 294 5
imp 1160 83
all 1161
imp 1162 83
imp 1159 1163
imp 1163 1159
imp 1165 83
imp 1164 1166
imp 1167 83
v n7
* 1169 5
+ 111 1170
* 1169 1
+ 632 1172
= 1171 1173
imp 1174 83
all 1175
imp 1176 83
imp 1177 83
all 1178
imp 1179 83
= 745 5
imp 1181 83
all 1182
imp 1183 83
imp 1180 1184
imp 1184 1180
imp 1186 83
imp 1185 1187
imp 1188 83
all 1189
spec 647 111 901
spec 1190 17 1191
spec 1168 1 1192
mp 1147 901 901
intro 1194
intro 1195
mp 1150 1193 1196
intro 1197
dne 1198
+ 17 745
= 744 1200
imp 1201 83
all 1202
imp 1203 83
imp 1204 83
all 1205
imp 1206 83
= 1 134
refl 25
law 1209
subst 1208 25 5 901 1210
subst 1207 5 25 1211 901
mp 1146 1199 1212
intro 1213
mp 887 901 1214
mp 1148 901 901
intro 1216
intro 1217
mp 1150 1193 1218
intro 1219
dne 1220
mp 886 1221 901
subst 1207 25 5 901 1222
intro 1223
mp 888 1215 1224
intro 1225
intro 1226
gen 1227
gen 1228
gen 1229
gen 1230
mp 896 1138 1231
intro 1232
+ 0 235
= 988 1234
imp 1235 83
all 1236
imp 1237 83
imp 1238 83
all 1239
imp 1240 83
imp 1241 239
spec 289 234 901
spec 1242 1 1243
= 858 1234
imp 1245 83
all 1246
imp 1247 83
imp 1248 83
all 1249
imp 1250 83
imp 987 866
imp 980 1252
imp 866 987
imp 938 1254
all 1255
all 1256
spec 323 234 901
spec 1257 1 1258
spec 1256 5 1259
spec 1253 0 1260
spec 996 1 1007
mp 866 1262 901
mp 1003 1261 1263
= 235 17
imp 1265 83
all 1266
imp 1267 83
imp 239 1241
spec 350 234 901
spec 1269 5 1270
imp 870 1268
imp 1268 870
imp 1273 83
imp 1272 1274
spec 244 5 901
mp 1272 901 901
intro 1277
intro 1278
mp 1275 1276 1279
intro 1280
dne 1281
mp 870 1282 901
mp 1268 1271 1283
mp 1251 1264 1284
mp 1241 1244 1285
mp 239 1103 1286
intro 1287
mp 871 901 1288
mp 1273 901 901
intro 1290
intro 1291
mp 1275 1276 1292
intro 1293
dne 1294
spec 1242 5 1243
imp 866 950
imp 1033 1297
all 1298
spec 1257 5 1258
spec 1299 1 1300
spec 1255 0 1301
spec 1005 1 1006
spec 1004 5 1303
mp 1003 1304 1263
mp 866 1302 1305
spec 1269 1 1270
mp 233 1073 901
mp 239 1307 1308
mp 1241 1306 1309
mp 1251 1296 1310
mp 1268 1295 1311
intro 1312
mp 872 1289 1313
intro 1314
intro 1315
mp 876 901 1316
imp 870 83
+ 51 857
= 1319 859
imp 1320 83
all 1321
imp 1322 83
imp 1323 83
all 1324
imp 1325 83
+ 51 235
= 858 1327
imp 1328 83
all 1329
imp 1330 83
imp 1331 83
all 1332
imp 1333 83
= 930 1327
imp 1335 83
all 1336
imp 1337 83
imp 1338 83
all 1339
imp 1340 83
imp 1326 987
imp 1341 1342
spec 1299 51 1300
spec 1343 1 1344
imp 456 426
= 467 111
imp 1347 83
all 1348
imp 1349 83
imp 1350 83
imp 466 1351
imp 1352 83
imp 462 1353
imp 1354 83
imp 1346 1355
imp 1356 83
imp 1357 83
all 1358
imp 832 83
all 1360
imp 1361 83
spec 451 5 901
spec 1362 234 1363
imp 456 402
= 467 126
imp 1366 83
all 1367
imp 1368 83
imp 1369 83
imp 466 1370
imp 1371 83
imp 462 1372
imp 1373 83
imp 1365 1374
imp 1375 83
imp 1376 479
imp 924 83
all 1377
imp 1378 1379
imp 1379 1378
imp 1381 83
imp 1380 1382
spec 855 17 901
mp 1380 901 901
intro 1385
intro 1386
mp 1383 1384 1387
intro 1388
dne 1389
mp 1378 1390 901
spec 1377 1 1391
mp 1357 1392 901
spec 1004 17 1303
imp 1376 1116
= 1 126
imp 425 1396
= 436 291
imp 1398 83
all 1399
imp 1400 83
imp 1401 83
imp 435 1402
imp 1403 83
imp 431 1404
imp 1405 83
imp 1397 1406
imp 1407 83
+ 742 252
= 275 1409
imp 1410 83
all 1411
imp 1412 83
imp 1413 83
all 1414
imp 1415 83
imp 1408 1416
all 1417
spec 598 17 901
spec 1418 234 1419
spec 1395 1 1420
mp 1357 1421 901
mp 995 1394 1422
subst 950 1 51 1393 1423
mp 1341 901 1424
intro 1425
gen 1426
mp 1359 1364 1427
intro 1428
dne 1429
mp 1334 1345 1430
= 988 1327
imp 1432 83
all 1433
imp 1434 83
imp 1435 83
all 1436
imp 1437 83
spec 1004 51 1303
imp 478 83
all 1440
spec 451 1 901
spec 450 234 1442
imp 1357 479
all 1444
imp 1318 1445
imp 1445 1318
imp 1447 83
imp 1446 1448
spec 855 5 901
mp 1446 901 901
intro 1451
intro 1452
mp 1449 1450 1453
intro 1454
dne 1455
mp 926 901 901
intro 1457
intro 1458
mp 928 901 1459
intro 1460
dne 1461
mp 870 1462 901
mp 924 901 1463
intro 1464
mp 1318 1456 1465
spec 1444 1 1466
mp 478 1467 901
imp 1357 995
+ 291 252
= 275 1470
imp 1471 83
all 1472
imp 1473 83
imp 1474 83
all 1475
imp 1476 83
imp 832 1477
all 1478
spec 598 5 901
spec 1479 234 1480
spec 1469 1 1481
mp 478 1482 901
mp 1003 1304 1483
subst 987 1 51 1468 1484
mp 1334 901 1485
intro 1486
gen 1487
mp 1441 1443 1488
intro 1489
dne 1490
mp 1438 1439 1491
mp 1326 1431 1492
mp 866 901 1493
intro 1494
+ 0 857
= 1496 859
imp 1497 83
all 1498
imp 1499 83
imp 1500 83
all 1501
imp 1502 83
= 930 1234
imp 1504 83
all 1505
imp 1506 83
imp 1507 83
all 1508
imp 1509 83
imp 1503 987
imp 1510 1511
spec 1299 0 1300
spec 1512 1 1513
mp 1251 1514 1284
spec 1004 0 1303
mp 871 901 901
intro 1517
intro 1518
mp 874 901 1519
intro 1520
dne 1521
mp 870 1522 901
mp 233 1073 1523
mp 239 1307 1524
mp 1241 1516 1525
mp 1503 1515 1526
mp 866 901 1527
intro 1528
mp 1318 1495 1529
intro 1530
dne 1531
intro 1532
mp 877 1317 1533
intro 1534
gen 1535
gen 1536
mp 882 1233 1537
intro 1538
imp 1357 480
spec 482 5 901
spec 1540 1 1541
mp 478 1542 901
imp 190 1268
imp 1268 190
imp 1545 83
imp 1544 1546
= 235 111
imp 1548 83
all 1549
imp 1550 83
imp 190 1551
imp 1551 190
imp 1553 83
imp 1552 1554
imp 1555 83
imp 1357 1556
= 70 126
imp 1558 83
all 1559
imp 1560 83
imp 190 1561
imp 1561 190
imp 1563 83
imp 1562 1564
imp 1565 83
imp 832 1566
all 1567
spec 810 5 901
spec 1568 234 1569
spec 1557 1 1570
mp 478 1571 901
mp 1544 901 901
intro 1573
intro 1574
mp 1547 1572 1575
intro 1576
dne 1577
mp 190 1578 901
mp 1268 1295 1579
mp 870 901 1580
intro 1581
mp 191 1543 1582
intro 1583
gen 1584
intro 1585
mp 851 901 1586
= 0 51
= 352 51
imp 1589 83
all 1590
imp 1591 83
= 0 1
imp 1593 83
imp 356 1594
spec 188 0 901
spec 1595 51 1596
spec 362 0 901
mp 1592 1597 1598
spec 1444 1 901
mp 478 1600 901
imp 1357 190
all 1602
imp 870 1603
imp 1603 870
imp 1605 83
imp 1604 1606
spec 846 5 901
mp 1604 901 901
intro 1609
intro 1610
mp 1607 1608 1611
intro 1612
dne 1613
mp 870 1614 901
spec 1602 1 1615
mp 478 1616 901
refl 1
law 1618
subst 457 1 0 1617 1619
subst 1593 1 51 1601 1620
mp 1588 1599 1621
mp 83 901 1622
intro 1623
gen 1624
mp 1441 1443 1625
intro 1626
dne 1627
intro 1628
intro 1629
mp 852 1587 1630
intro 1631
gen 1632
mp 856 1539 1633
intro 1634
+ 111 69
+ 0 70
= 1636 1637
imp 1638 83
all 1639
imp 1640 83
imp 1641 83
all 1642
imp 1643 83
imp 447 190
all 1645
imp 356 1646
imp 1644 1647
spec 838 1 901
spec 837 0 1649
spec 1648 234 1650
mp 1241 1651 1309
+ 51 51
= 1653 234
spec 460 51 901
= 1 234
= 1 1653
= 1653 1
+ 51 0
s 1659
= 1660 192
add0 51
law 1662
refl 1660
law 1664
subst 1661 1659 51 1663 1665
addS 51 0
law 1667
subst 1658 1660 234 1666 1668
refl 1653
law 1670
subst 1657 1653 234 1669 1671
refl 234
law 1673
subst 1656 234 1653 1672 1674
mp 1654 1655 1675
intro 1676
mp 462 1652 1677
intro 1678
mp 842 901 1679
spec 1602 1 901
mp 478 1681 901
subst 987 1 0 1682 1484
mp 1251 901 1683
intro 1684
gen 1685
mp 1441 1443 1686
intro 1687
dne 1688
mp 1241 1244 1689
mp 239 1103 1690
intro 1691
mp 843 1680 1692
intro 1693
gen 1694
mp 847 1635 1695
intro 1696
= 542 17
imp 1698 83
all 1699
imp 1700 83
= 168 126
imp 1702 83
all 1703
imp 1704 83
imp 488 103
imp 1705 1706
imp 311 1707
all 1708
spec 677 5 901
spec 1709 1 1710
spec 675 17 1711
+ 291 147
= 1713 588
imp 1714 83
all 1715
imp 1716 83
imp 1717 83
all 1718
imp 1719 83
+ 742 327
= 326 1721
imp 1722 83
all 1723
imp 1724 83
imp 1725 83
all 1726
imp 1727 83
+ 742 325
= 1729 328
imp 1730 83
all 1731
imp 1732 83
imp 1733 83
all 1734
imp 1735 83
imp 1736 335
imp 1728 1737
+ 126 743
+ 111 745
= 1739 1740
imp 1741 83
all 1742
imp 1743 83
imp 1744 83
all 1745
imp 1746 83
+ 111 743
= 1748 1200
imp 1749 83
all 1750
imp 1751 83
imp 1752 83
all 1753
imp 1754 83
= 1739 1200
imp 1756 83
all 1757
imp 1758 83
imp 1759 83
all 1760
imp 1761 83
imp 1755 1762
imp 1747 1763
all 1764
all 1765
spec 323 5 901
spec 1766 1 1767
spec 321 111 1768
spec 1738 17 1769
imp 401 1396
= 408 291
imp 1772 83
all 1773
imp 1774 83
imp 1775 83
imp 386 1776
imp 1777 83
imp 407 1778
imp 1779 83
imp 1771 1780
imp 1781 83
= 336 1721
imp 1783 83
all 1784
imp 1785 83
imp 1786 83
all 1787
imp 1788 83
imp 1782 1789
= 1 291
imp 425 1791
= 436 742
imp 1793 83
all 1794
imp 1795 83
imp 1796 83
imp 435 1797
imp 1798 83
imp 431 1799
imp 1800 83
imp 1792 1801
imp 1802 83
+ 1169 252
= 275 1804
imp 1805 83
all 1806
imp 1807 83
imp 1808 83
all 1809
imp 1810 83
imp 1803 1811
all 1812
spec 598 111 901
spec 1813 5 1814
spec 1790 1 1815
mp 832 1816 901
mp 1477 1770 1817
mp 1720 1818 901
mp 595 1712 1819
mp 829 901 901
intro 1821
intro 1822
mp 831 901 1823
intro 1824
dne 1825
= 352 364
imp 1827 83
all 1828
imp 1829 83
= 352 520
imp 1831 83
all 1832
imp 1833 83
= 521 5
imp 1835 83
all 1836
imp 1837 83
imp 1838 356
imp 1834 1839
imp 107 356
imp 431 1841
all 1842
spec 124 51 901
spec 1843 167 1844
spec 1840 5 1845
= 2 111
imp 1847 83
all 1848
imp 1849 83
imp 96 362
spec 174 0 901
spec 1851 17 1852
spec 96 17 901
mp 1850 1853 1854
mp 1830 1846 1855
mp 1701 1856 901
mp 431 1826 1857
mp 435 901 901
intro 1859
intro 1860
mp 827 1858 1861
intro 1862
dne 1863
mp 435 1820 1864
mp 1701 1865 901
intro 1866
gen 1867
intro 1868
intro 1869
gen 1870
gen 1871
gen 1872
mp 839 1697 1873
intro 1874
+ 126 147
= 1876 276
imp 1877 83
all 1878
imp 1879 83
imp 1880 83
all 1881
imp 1882 83
+ 0 327
= 336 1884
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
all 1889
imp 1890 83
imp 1891 264
spec 289 5 901
spec 1892 17 1893
+ 291 325
= 1895 328
imp 1896 83
all 1897
imp 1898 83
imp 1899 83
all 1900
imp 1901 83
+ 17 292
= 1903 295
imp 1904 83
all 1905
imp 1906 83
imp 1907 83
all 1908
imp 1909 83
imp 311 1910
all 1911
spec 347 5 901
spec 1912 1 1913
spec 345 17 1914
+ 291 327
= 336 1916
imp 1917 83
all 1918
imp 1919 83
imp 1920 83
all 1921
imp 1922 83
imp 419 1923
spec 1418 5 1419
spec 1924 1 1925
mp 447 1926 901
mp 595 1915 1927
subst 1902 1 0 901 1928
mp 1883 1894 1929
intro 1930
mp 803 901 1931
imp 401 190
= 408 0
imp 1934 83
all 1935
imp 1936 83
imp 1937 83
imp 386 1938
imp 1939 83
imp 407 1940
imp 1941 83
imp 1933 1942
imp 1943 83
imp 1944 83
all 1945
imp 795 83
all 1947
imp 1948 83
spec 451 0 901
spec 1949 5 1950
= 111 0
imp 1952 190
= 352 126
imp 1954 83
all 1955
imp 1956 83
+ 327 5
= 1958 0
imp 1959 83
all 1960
imp 1961 83
imp 1962 83
imp 488 1963
imp 1964 83
imp 1957 1965
imp 1966 83
imp 1953 1967
imp 1968 83
imp 1969 190
spec 797 17 901
spec 1970 1 1971
mp 1944 1972 901
= 1895 1884
imp 1974 83
all 1975
imp 1976 83
imp 1977 83
all 1978
imp 1979 83
imp 1980 103
imp 103 1980
imp 1982 83
imp 1981 1983
= 17 126
imp 1952 1985
= 542 126
imp 1987 83
all 1988
imp 1989 83
+ 327 111
= 1991 291
imp 1992 83
all 1993
imp 1994 83
imp 1995 83
imp 1990 1996
imp 1997 83
imp 1957 1998
imp 1999 83
imp 1986 2000
imp 2001 83
+ 742 292
+ 0 294
= 2003 2004
imp 2005 83
all 2006
imp 2007 83
imp 2008 83
all 2009
imp 2010 83
imp 2011 563
imp 563 2011
imp 2013 83
imp 2012 2014
imp 2015 83
imp 1969 2016
imp 2002 2017
= 5 291
imp 706 2019
= 717 742
imp 2021 83
all 2022
imp 2023 83
imp 2024 83
imp 716 2025
imp 2026 83
imp 712 2027
imp 2028 83
imp 2020 2029
imp 2030 83
imp 706 190
= 730 0
imp 2033 83
all 2034
imp 2035 83
imp 2036 83
imp 556 2037
imp 2038 83
imp 712 2039
imp 2040 83
imp 2032 2041
imp 2042 83
+ 1169 743
+ 0 745
= 2044 2045
imp 2046 83
all 2047
imp 2048 83
imp 2049 83
all 2050
imp 2051 83
imp 2052 103
imp 103 2052
imp 2054 83
imp 2053 2055
imp 2056 83
imp 2043 2057
imp 2031 2058
all 2059
= 291 0
= 5 742
imp 2061 2062
= 352 742
imp 2064 83
all 2065
imp 2066 83
= 168 742
imp 2068 83
all 2069
imp 2070 83
+ 745 17
= 2072 1169
imp 2073 83
all 2074
imp 2075 83
imp 2076 83
imp 2071 2077
imp 2078 83
imp 2067 2079
imp 2080 83
imp 2063 2081
imp 2082 83
imp 2061 426
= 7 742
imp 2085 83
all 2086
imp 2087 83
+ 745 5
= 2089 111
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
imp 2088 2094
imp 2095 83
imp 2067 2096
imp 2097 83
imp 2084 2098
imp 2099 83
v n8
+ 2101 1170
+ 126 1172
= 2102 2103
imp 2104 83
all 2105
imp 2106 83
imp 2107 83
all 2108
imp 2109 83
imp 2110 103
imp 103 2110
imp 2112 83
imp 2111 2113
imp 2114 83
imp 2100 2115
imp 2083 2116
all 2117
all 2118
= 742 0
imp 2120 707
= 352 1169
imp 2122 83
all 2123
imp 2124 83
= 168 1169
imp 2126 83
all 2127
imp 2128 83
+ 1172 17
= 2130 126
imp 2131 83
all 2132
imp 2133 83
imp 2134 83
imp 2129 2135
imp 2136 83
imp 2125 2137
imp 2138 83
imp 2121 2139
imp 2140 83
imp 2120 426
= 7 1169
imp 2143 83
all 2144
imp 2145 83
+ 1172 5
= 2147 111
imp 2148 83
all 2149
imp 2150 83
imp 2151 83
imp 2146 2152
imp 2153 83
imp 2125 2154
imp 2155 83
imp 2142 2156
imp 2157 83
* 2101 5
+ 291 2159
* 2101 1
+ 126 2161
= 2160 2162
imp 2163 83
all 2164
imp 2165 83
imp 2166 83
all 2167
imp 2168 83
imp 2169 103
imp 103 2169
imp 2171 83
imp 2170 2172
imp 2173 83
imp 2158 2174
imp 2141 2175
all 2176
all 2177
all 2178
spec 764 17 901
spec 2179 111 2180
spec 2119 0 2181
spec 2060 5 2182
spec 2018 1 2183
mp 778 2184 901
mp 1944 2185 901
mp 1981 901 901
intro 2187
intro 2188
mp 1984 2186 2189
intro 2190
dne 2191
= 252 126
imp 2193 83
all 2194
imp 2195 83
= 1903 2004
imp 2197 83
all 2198
imp 2199 83
imp 2200 83
all 2201
imp 2202 83
imp 886 2203
spec 350 17 901
spec 2204 111 2205
mp 2196 2206 901
mp 1980 2192 2207
subst 563 1 0 1973 2208
mp 425 901 2209
intro 2210
gen 2211
mp 1946 1951 2212
intro 2213
dne 2214
intro 2215
mp 804 1932 2216
intro 2217
intro 2218
gen 2219
gen 2220
gen 2221
mp 811 1875 2222
intro 2223
= 0 0
imp 425 2225
+ 70 0
= 2227 0
imp 2228 83
all 2229
imp 2230 83
imp 2231 83
imp 431 2232
imp 2233 83
imp 431 2234
imp 2235 83
imp 2226 2236
imp 2237 83
= 767 0
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
imp 672 2243
imp 2244 83
imp 407 2245
imp 2246 83
imp 484 2247
imp 2248 83
imp 1944 103
imp 2249 2250
imp 1952 425
+ 327 17
= 2253 0
imp 2254 83
all 2255
imp 2256 83
imp 2257 83
imp 1705 2258
imp 2259 83
imp 1957 2260
imp 2261 83
imp 2252 2262
imp 2263 83
imp 1969 103
imp 2264 2265
all 2266
all 2251
all 2268
spec 783 0 901
spec 2269 5 2270
spec 2267 1 2271
spec 2251 0 2272
mp 795 2273 901
refl 0
law 2275
intro 2276
mp 2226 901 2277
mp 431 901 901
* 5 0
+ 2280 0
= 2281 0
spec 2229 0 901
* 17 0
+ 2284 0
= 2285 1
+ 0 0
add0 0
law 2288
+ 1 0
= 2285 2290
mul0 5
law 2292
refl 2281
law 2294
subst 2291 2280 0 2293 2295
subst 2286 2287 0 2289 2296
mp 2282 2283 2297
intro 2298
mp 2231 2279 2299
intro 2300
intro 2301
mp 2235 2278 2302
intro 2303
mp 2238 2274 2304
intro 2305
gen 2306
gen 2307
mp 798 2224 2308
intro 2309
imp 401 83
imp 1990 769
imp 2312 83
= 2253 291
imp 2314 83
all 2315
imp 2316 83
imp 2317 83
imp 1705 2318
imp 2319 83
= 111 17
imp 546 2315
imp 2322 83
imp 2321 83
imp 103 2324
= 521 291
imp 2326 83
all 2327
imp 2328 83
+ 325 111
= 2330 291
imp 2331 83
imp 2329 2332
imp 2333 83
+ 522 1
= 2335 742
imp 2336 83
all 2337
imp 2338 83
* 291 17
+ 2340 126
= 2341 742
imp 2342 83
imp 2339 2343
imp 2344 83
+ 292 1
= 2346 742
imp 2347 83
imp 2088 2348
imp 2349 83
= 126 1
imp 2351 83
imp 37 2352
imp 2353 83
imp 2350 2354
imp 2345 2355
s 742
+ 2357 1
= 2358 1169
imp 2359 83
all 2360
imp 2361 83
* 742 111
+ 2363 291
= 2364 1169
imp 2365 83
imp 2362 2366
imp 2367 83
+ 743 1
= 2369 1169
imp 2370 83
imp 2146 2371
imp 2372 83
= 291 1
imp 2374 83
imp 562 2375
imp 2376 83
imp 2373 2377
imp 2368 2378
all 2379
= 542 2101
imp 2381 83
all 2382
imp 2383 83
* 1169 126
+ 2385 17
= 2386 2101
imp 2387 83
imp 2384 2388
imp 2389 83
= 7 2101
imp 2391 83
all 2392
imp 2393 83
+ 1170 1
= 2395 2101
imp 2396 83
imp 2394 2397
imp 2398 83
= 126 5
imp 2400 564
imp 2401 83
imp 2399 2402
imp 2390 2403
all 2404
all 2405
v n9
= 542 2407
imp 2408 83
all 2409
imp 2410 83
* 2101 111
+ 2412 17
= 2413 2407
imp 2414 83
imp 2411 2415
imp 2416 83
= 7 2407
imp 2418 83
all 2419
imp 2420 83
+ 2159 1
= 2422 2407
imp 2423 83
imp 2421 2424
imp 2425 83
imp 2426 566
imp 2417 2427
all 2428
all 2429
all 2430
v n10
= 548 2432
imp 2433 83
imp 546 2434
imp 2435 83
= 557 2432
imp 2437 83
imp 556 2438
imp 2439 83
imp 2440 566
imp 2436 2441
all 2442
all 2443
all 2444
all 2445
spec 573 291 901
spec 2446 126 2447
spec 2431 5 2448
spec 2406 111 2449
spec 2380 1 2450
spec 2356 17 2451
mp 2334 2452 901
mp 2323 2453 901
mp 2321 901 901
intro 2455
intro 2456
mp 2325 2454 2457
intro 2458
dne 2459
intro 2460
mp 546 901 901
mp 2314 2462 901
intro 2463
mp 2323 2461 2464
mp 2321 901 2465
intro 2466
gen 2467
mp 2316 901 2468
intro 2469
dne 2470
intro 2471
mp 2317 901 901
intro 2473
intro 2474
mp 2319 901 2475
intro 2476
dne 2477
mp 2317 2472 2478
intro 2479
mp 1705 901 901
intro 2481
intro 2482
mp 2319 901 2483
intro 2484
dne 2485
mp 1705 2480 2486
intro 2487
= 5 126
imp 1952 2489
imp 1957 2320
imp 2491 83
imp 2490 2492
mp 2491 901 901
intro 2494
intro 2495
mp 2493 901 2496
intro 2497
dne 2498
= 0 111
imp 2500 83
= 2 126
imp 2502 83
all 2503
imp 2504 83
imp 1594 356
imp 96 2506
spec 209 0 901
spec 2507 111 2508
spec 96 111 901
mp 2505 2509 2510
subst 190 0 111 901 2276
mp 1952 901 2512
intro 2513
mp 2501 2511 2514
mp 1957 2499 2515
mp 2320 2488 2516
intro 2517
mp 1990 901 901
mp 768 2519 901
intro 2520
mp 2313 2518 2521
mp 37 901 2522
intro 2523
gen 2524
mp 770 901 2525
intro 2526
dne 2527
intro 2528
mp 771 901 901
intro 2530
intro 2531
mp 773 901 2532
intro 2533
dne 2534
mp 771 2529 2535
intro 2536
mp 672 901 901
intro 2538
intro 2539
mp 773 901 2540
intro 2541
dne 2542
mp 672 2537 2543
intro 2544
mp 775 901 901
intro 2546
intro 2547
mp 777 901 2548
intro 2549
dne 2550
= 0 17
imp 2552 83
spec 2507 17 2508
mp 1850 2554 1854
subst 190 0 17 901 2276
mp 401 901 2556
intro 2557
mp 2553 2555 2558
mp 407 2551 2559
mp 774 2545 2560
mp 103 901 2561
intro 2562
mp 403 901 901
intro 2564
intro 2565
mp 418 901 2566
intro 2567
dne 2568
mp 401 2569 901
subst 457 1 111 2570 1619
mp 766 901 901
intro 2572
intro 2573
mp 777 901 2574
intro 2575
dne 2576
mp 401 2577 901
subst 563 111 1 2571 2578
mp 103 901 2579
intro 2580
mp 2311 2563 2581
intro 2582
dne 2583
intro 2584
intro 2585
gen 2586
gen 2587
gen 2588
gen 2589
mp 784 2310 2590
intro 2591
imp 706 83
+ 126 1170
+ 17 1172
= 2594 2595
imp 2596 83
all 2597
imp 2598 83
imp 2599 83
all 2600
imp 2601 83
= 542 742
imp 2603 83
all 2604
imp 2605 83
imp 2088 563
imp 2606 2607
imp 2602 2608
+ 111 2159
+ 17 2161
= 2610 2611
imp 2612 83
all 2613
imp 2614 83
imp 2615 83
all 2616
imp 2617 83
imp 2146 103
imp 2129 2619
imp 2618 2620
all 2621
spec 677 126 901
spec 2622 5 2623
spec 2609 1 2624
+ 291 745
= 1748 2626
imp 2627 83
all 2628
imp 2629 83
imp 2630 83
all 2631
imp 2632 83
+ 742 1172
= 2594 2634
imp 2635 83
all 2636
imp 2637 83
imp 2638 83
all 2639
imp 2640 83
+ 742 1170
= 2642 2595
imp 2643 83
all 2644
imp 2645 83
imp 2646 83
all 2647
imp 2648 83
imp 2649 2602
imp 2641 2650
+ 111 2161
= 2160 2652
imp 2653 83
all 2654
imp 2655 83
imp 2656 83
all 2657
imp 2658 83
= 2160 2611
imp 2660 83
all 2661
imp 2662 83
imp 2663 83
all 2664
imp 2665 83
imp 2618 2666
imp 2659 2667
all 2668
* 2407 5
+ 126 2670
* 2407 1
+ 111 2672
= 2671 2673
imp 2674 83
all 2675
imp 2676 83
imp 2677 83
all 2678
imp 2679 83
+ 111 2670
+ 17 2672
= 2681 2682
imp 2683 83
all 2684
imp 2685 83
imp 2686 83
all 2687
imp 2688 83
= 2671 2682
imp 2690 83
all 2691
imp 2692 83
imp 2693 83
all 2694
imp 2695 83
imp 2689 2696
imp 2680 2697
all 2698
all 2699
spec 323 126 901
spec 2700 5 2701
spec 2669 111 2702
spec 2651 1 2703
imp 2061 1396
= 2089 291
imp 2706 83
all 2707
imp 2708 83
imp 2709 83
imp 2088 2710
imp 2711 83
imp 2067 2712
imp 2713 83
imp 2705 2714
imp 2715 83
+ 17 1170
= 2717 2634
imp 2718 83
all 2719
imp 2720 83
imp 2721 83
all 2722
imp 2723 83
imp 2716 2724
spec 1813 126 1814
spec 2725 5 2726
mp 728 2727 901
mp 2633 2704 2728
+ 291 1172
= 2642 2730
imp 2731 83
all 2732
imp 2733 83
imp 2734 83
all 2735
imp 2736 83
+ 291 1170
= 2738 2595
imp 2739 83
all 2740
imp 2741 83
imp 2742 83
all 2743
imp 2744 83
imp 2745 2649
imp 2737 2746
+ 1169 2159
= 2748 2652
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
all 2753
imp 2754 83
= 2748 2611
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
all 2760
imp 2761 83
imp 2618 2762
imp 2755 2763
all 2764
spec 2700 111 2701
spec 2765 17 2766
spec 2747 1 2767
mp 753 2768 901
+ 17 743
= 2770 746
imp 2771 83
all 2772
imp 2773 83
imp 2774 83
all 2775
imp 2776 83
= 1171 2595
imp 2778 83
all 2779
imp 2780 83
imp 2781 83
all 2782
imp 2783 83
+ 111 1172
= 2717 2785
imp 2786 83
all 2787
imp 2788 83
imp 2789 83
all 2790
imp 2791 83
imp 2784 2792
+ 17 2159
= 2794 2652
imp 2795 83
all 2796
imp 2797 83
imp 2798 83
all 2799
imp 2800 83
imp 2618 2801
all 2802
spec 347 126 901
spec 2803 1 2804
spec 2793 17 2805
imp 2061 402
= 2089 126
imp 2808 83
all 2809
imp 2810 83
imp 2811 83
imp 2088 2812
imp 2813 83
imp 2067 2814
imp 2815 83
imp 2807 2816
imp 2817 83
= 2717 2730
imp 2819 83
all 2820
imp 2821 83
imp 2822 83
all 2823
imp 2824 83
imp 2818 2825
spec 1418 126 1419
spec 2826 1 2827
mp 741 2828 901
mp 2777 2806 2829
mp 1762 2769 2830
mp 1207 2729 2831
mp 1755 2625 2832
mp 725 901 901
intro 2834
intro 2835
mp 727 901 2836
intro 2837
dne 2838
= 0 126
imp 2840 83
= 2 291
imp 2842 83
all 2843
imp 2844 83
spec 2507 126 2508
spec 96 126 901
mp 2845 2846 2847
subst 190 0 126 901 2276
mp 706 901 2849
intro 2850
mp 2841 2848 2851
mp 712 2839 2852
mp 716 901 901
intro 2854
intro 2855
mp 723 2853 2856
intro 2857
dne 2858
mp 716 2833 2859
mp 738 901 901
intro 2861
intro 2862
mp 740 901 2863
intro 2864
dne 2865
mp 712 2866 2852
mp 556 901 901
intro 2868
intro 2869
mp 736 2867 2870
intro 2871
dne 2872
mp 556 2860 2873
mp 103 901 2874
intro 2875
mp 729 901 901
intro 2877
intro 2878
mp 740 901 2879
intro 2880
dne 2881
mp 706 2882 901
subst 457 1 17 2883 1619
+ 291 689
+ 126 48
= 2885 2886
imp 2887 83
all 2888
imp 2889 83
imp 2890 83
all 2891
imp 2892 83
imp 2893 2321
imp 2321 2893
imp 2895 83
imp 2894 2896
+ 742 689
= 2898 691
imp 2899 83
all 2900
imp 2901 83
imp 2902 83
all 2903
imp 2904 83
imp 2905 2351
imp 2351 2905
imp 2907 83
imp 2906 2908
imp 2909 83
spec 704 111 901
spec 2910 17 2911
mp 2894 901 901
intro 2913
intro 2914
mp 2897 2912 2915
intro 2916
dne 2917
+ 742 69
+ 291 70
= 2919 2920
imp 2921 83
all 2922
imp 2923 83
imp 2924 83
all 2925
imp 2926 83
subst 2927 126 0 901 901
mp 2893 2918 2928
subst 2351 17 1 2884 2929
mp 708 901 901
intro 2931
intro 2932
mp 727 901 2933
intro 2934
dne 2935
mp 706 2936 901
subst 563 111 1 2930 2937
mp 103 901 2938
intro 2939
mp 2593 2876 2940
intro 2941
dne 2942
intro 2943
mp 754 901 2944
= 1748 746
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
all 2950
imp 2951 83
= 744 1740
imp 2953 83
all 2954
imp 2955 83
imp 2956 83
all 2957
imp 2958 83
= 2642 2103
imp 2960 83
all 2961
imp 2962 83
imp 2963 83
all 2964
imp 2965 83
imp 2602 2649
imp 2966 2967
spec 2765 5 2766
spec 2968 17 2969
= 2717 2103
imp 2971 83
all 2972
imp 2973 83
imp 2974 83
all 2975
imp 2976 83
imp 2602 2977
spec 2803 5 2804
spec 2978 111 2979
mp 2633 2980 2728
mp 2959 2970 2981
refl 5
law 2983
subst 426 5 1 901 2984
subst 2825 1 5 2985 2829
mp 2952 2982 2986
intro 2987
mp 755 2945 2988
intro 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
gen 2996
mp 765 2592 2997
intro 2998
* 0 17
+ 126 3000
= 3001 1
= 690 1
+ 17 0
add0 17
law 3005
= 690 112
spec 49 1 901
refl 691
law 3009
subst 3007 48 0 3008 3010
subst 3003 3004 17 3006 3011
subst 3002 691 17 3012 901
= 1 3001
+ 111 0
add0 111
law 3016
= 3001 127
spec 49 5 901
refl 690
law 3020
subst 3018 689 0 3019 3021
subst 3002 3015 111 3017 3022
subst 3014 690 111 3023 3021
subst 2351 690 17 3013 3024
mp 2321 901 3025
intro 3026
gen 3027
mp 694 901 3028
intro 3029
dne 3030
mp 37 901 3031
intro 3032
gen 3033
mp 697 901 3034
intro 3035
dne 3036
intro 3037
mp 699 901 3038
+ 126 689
= 3040 691
imp 3041 83
all 3042
imp 3043 83
imp 3044 83
all 3045
imp 3046 83
+ 17 689
= 3048 691
imp 3049 83
all 3050
imp 3051 83
imp 3052 83
all 3053
imp 3054 83
spec 687 0 901
spec 3055 5 3056
subst 3047 5 1 901 3057
intro 3058
mp 700 3039 3059
intro 3060
gen 3061
gen 3062
mp 705 2999 3063
intro 3064
+ 5 2284
+ 5 70
= 3066 3067
imp 3068 83
all 3069
imp 3070 83
spec 684 0 901
+ 1 2280
= 3073 3073
spec 3069 0 901
refl 3073
law 3076
mp 3074 3075 3077
intro 3078
mp 3071 3072 3079
intro 3080
gen 3081
gen 3082
mp 688 3065 3083
intro 3084
imp 906 83
all 3086
imp 3087 83
imp 3088 563
imp 120 3089
spec 213 5 901
spec 3090 1 3091
+ 5 126
= 542 3093
imp 3094 83
all 3095
imp 3096 83
imp 3097 120
imp 318 3098
+ 5 291
= 168 3100
imp 3101 83
all 3102
imp 3103 83
imp 3104 107
imp 1755 3105
all 3106
spec 667 17 901
spec 3107 5 3108
spec 3099 1 3109
mp 335 3110 901
= 112 659
imp 3112 83
all 3113
imp 3114 83
= 127 5
imp 3116 83
all 3117
imp 3118 83
= 542 5
imp 3120 83
all 3121
imp 3122 83
imp 3119 3123
imp 1990 3124
= 521 17
imp 3126 83
all 3127
imp 3128 83
imp 107 1838
imp 3129 3130
all 3131
spec 124 6 901
spec 3132 17 3133
spec 3125 42 3134
mp 672 3135 901
= 25 42
spec 3113 1 901
+ 1 111
= 112 3139
spec 15 17 901
spec 3140 1 3141
mp 3137 3138 3142
intro 3143
mp 3115 3136 3144
mp 663 3111 3145
mp 107 3092 3146
= 7 613
imp 3148 83
all 3149
imp 3150 83
= 168 3093
imp 3152 83
all 3153
imp 3154 83
imp 3155 107
imp 311 3156
spec 3107 1 3108
spec 3157 5 3158
+ 126 294
= 1903 3160
imp 3161 83
all 3162
imp 3163 83
imp 3164 83
all 3165
imp 3166 83
imp 318 3167
= 2770 1740
imp 3169 83
all 3170
imp 3171 83
imp 3172 83
all 3173
imp 3174 83
imp 1755 3175
all 3176
spec 347 17 901
spec 3177 5 3178
spec 3168 1 3179
mp 335 3180 901
mp 344 3159 3181
= 112 613
imp 3183 83
all 3184
imp 3185 83
imp 3119 185
imp 1705 3187
+ 5 17
imp 107 3123
imp 1701 3190
all 3191
spec 124 192 901
spec 3192 17 3193
spec 3188 3189 3194
mp 386 3195 901
= 18 3189
spec 3184 5 901
spec 3140 5 3141
mp 3197 3198 3199
intro 3200
mp 3186 3196 3201
mp 3151 3182 3202
mp 203 3147 3203
intro 3204
intro 3205
intro 3206
gen 3207
gen 3208
gen 3209
mp 678 3085 3210
intro 3211
= 168 17
imp 3213 83
all 3214
imp 3215 83
spec 180 5 901
+ 659 1
= 3218 17
imp 3219 83
all 3220
imp 3221 83
= 542 611
imp 3223 83
all 3224
imp 3225 83
+ 611 1
= 3227 5
imp 3228 83
all 3229
imp 3230 83
imp 3231 3123
imp 3226 3232
spec 3132 42 3133
spec 3233 5 3234
mp 663 3235 901
imp 185 3231
imp 311 3237
+ 17 291
+ 3239 1
= 3240 5
imp 3241 83
all 3242
imp 3243 83
imp 185 3244
imp 1755 3245
all 3246
spec 657 17 901
spec 3247 1 3248
spec 3238 5 3249
mp 344 3250 3181
imp 120 83
imp 3252 386
spec 518 5 901
spec 3253 1 3254
mp 199 3255 901
mp 435 3251 3256
mp 3222 3236 3257
mp 3216 3217 3258
intro 3259
dne 3260
intro 3261
intro 3262
gen 3263
gen 3264
gen 3265
mp 668 3212 3266
intro 3267
= 25 167
imp 3269 83
all 3270
imp 3271 83
= 112 364
imp 3273 83
all 3274
imp 3275 83
imp 3123 120
imp 3276 3277
imp 107 3119
imp 911 3279
all 3280
spec 124 5 901
spec 3281 6 3282
spec 3278 1 3283
spec 101 5 901
mp 3272 3284 3285
mp 185 3286 901
+ 111 126
+ 3288 1
= 3289 17
imp 3290 83
all 3291
imp 3292 83
= 158 17
imp 3294 83
all 3295
imp 3296 83
= 3289 134
imp 3298 83
all 3299
imp 3300 83
+ 126 291
+ 3302 1
= 3303 132
imp 3304 83
all 3305
imp 3306 83
= 133 5
imp 3308 83
all 3309
imp 3310 83
= 3303 5
imp 3312 83
all 3313
imp 3314 83
imp 3311 3315
imp 3307 3316
+ 291 742
+ 3318 1
= 3319 17
imp 3320 83
all 3321
imp 3322 83
= 3319 5
imp 3324 83
all 3325
imp 3326 83
imp 107 3327
imp 3323 3328
all 3329
spec 124 613 901
spec 3330 25 3331
spec 3317 5 3332
= 112 111
imp 3334 83
all 3335
imp 3336 83
= 127 126
imp 3338 83
all 3339
imp 3340 83
+ 291 1
= 3342 5
imp 3343 83
all 3344
imp 3345 83
+ 126 5
= 3303 3347
imp 3348 83
all 3349
imp 3350 83
imp 3346 3351
imp 3341 3352
= 3342 291
imp 3354 83
all 3355
imp 3356 83
+ 1151 1
+ 291 5
= 3358 3359
imp 3360 83
all 3361
imp 3362 83
imp 107 3363
imp 3357 3364
all 3365
+ 742 1
= 3367 111
imp 3368 83
all 3369
imp 3370 83
+ 742 17
+ 3372 1
= 3373 134
imp 3374 83
all 3375
imp 3376 83
imp 107 3377
imp 3371 3378
all 3379
all 3380
spec 143 17 901
spec 3381 17 3382
spec 3366 111 3383
spec 3353 1 3384
spec 91 17 901
mp 3337 3385 3386
imp 191 3346
imp 1163 3388
spec 609 111 901
spec 3389 1 3390
mp 886 3391 1213
mp 191 3392 901
mp 3119 3387 3393
mp 3301 3333 3394
= 134 1
imp 3396 3311
spec 109 25 901
spec 3397 5 3398
mp 104 3399 901
mp 3297 3395 3400
intro 3401
= 111 1
imp 3403 83
imp 1838 3404
spec 188 17 901
spec 3405 5 3406
mp 1701 3407 901
= 3015 1
= 3015 112
subst 457 1 0 901 1619
refl 3004
law 3412
subst 3410 0 1 3411 3413
subst 3409 25 5 901 3414
= 1 3015
subst 3416 3004 17 3006 3413
subst 3403 3004 5 3415 3417
mp 37 3408 3418
intro 3419
mp 191 3402 3420
mp 3293 901 3421
intro 3422
gen 3423
mp 106 3287 3424
intro 3425
dne 3426
intro 3427
intro 3428
gen 3429
gen 3430
gen 3431
mp 658 3268 3432
intro 3433
imp 2203 886
spec 289 17 901
spec 3435 1 3436
+ 632 325
+ 3015 327
= 3438 3439
imp 3440 83
all 3441
imp 3442 83
imp 3443 83
all 3444
imp 3445 83
+ 613 292
+ 3004 294
= 3447 3448
imp 3449 83
all 3450
imp 3451 83
imp 3452 83
all 3453
imp 3454 83
= 303 2004
imp 3456 83
all 3457
imp 3458 83
imp 3459 83
all 3460
imp 3461 83
imp 3455 3462
+ 611 743
+ 613 745
= 3464 3465
imp 3466 83
all 3467
imp 3468 83
imp 3469 83
all 3470
imp 3471 83
imp 3472 1747
all 3473
+ 611 1170
+ 613 1172
= 3475 3476
imp 3477 83
all 3478
imp 3479 83
imp 3480 83
all 3481
imp 3482 83
= 2594 2785
imp 3484 83
all 3485
imp 3486 83
imp 3487 83
all 3488
imp 3489 83
imp 3483 3490
all 3491
all 3492
spec 625 17 901
spec 3493 1 3494
spec 3474 0 3495
spec 3463 5 3496
+ 126 111
+ 3498 292
= 3499 304
imp 3500 83
all 3501
imp 3502 83
imp 3503 83
all 3504
imp 3505 83
+ 5 0
= 1 3004
add0 5
law 3509
refl 3507
law 3511
subst 3508 3507 5 3510 3512
refl 8
law 3514
spec 3168 8 3179
mp 640 3516 901
subst 3167 8 8 3515 3517
subst 3506 5 3507 3513 3518
mp 3446 3497 3519
mp 1891 3437 3520
intro 3521
mp 641 901 3522
= 3438 337
imp 3524 83
all 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
+ 3498 294
= 1903 3531
imp 3532 83
all 3533
imp 3534 83
imp 3535 83
all 3536
imp 3537 83
imp 3506 3538
spec 3177 8 3178
spec 3539 5 3540
+ 126 0
+ 3542 294
= 1903 3543
imp 3544 83
all 3545
imp 3546 83
imp 3547 83
all 3548
imp 3549 83
imp 3462 3455
imp 1747 3472
all 3552
imp 3490 3483
all 3554
all 3555
spec 630 17 901
spec 3556 1 3557
spec 3553 0 3558
spec 3551 5 3559
spec 2204 1 2205
mp 264 3561 901
mp 1891 3560 3562
subst 3550 8 8 3515 3563
subst 3506 3507 5 3510 3564
mp 3530 3541 3565
intro 3566
mp 642 3523 3567
intro 3568
gen 3569
gen 3570
gen 3571
mp 648 3434 3572
intro 3573
+ 111 291
+ 3575 743
+ 3288 745
= 3576 3577
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
all 3582
imp 3583 83
+ 126 742
+ 3585 1170
+ 3302 1172
= 3586 3587
imp 3588 83
all 3589
imp 3590 83
imp 3591 83
all 3592
imp 3593 83
* 742 17
+ 3575 3595
= 3596 3577
imp 3597 83
all 3598
imp 3599 83
spec 3592 5 901
spec 3598 1 901
= 3596 1
+ 17 293
+ 291 3595
+ 111 3605
= 3606 1
+ 17 295
+ 111 1739
= 3609 1
* 1 291
+ 3611 613
+ 3288 743
= 1 3613
= 3613 1
+ 613 3611
* 5 742
+ 3288 3617
= 3618 1
+ 3611 111
+ 17 3620
+ 3617 1
+ 111 3622
+ 3617 112
= 3623 3624
+ 126 8
+ 5 127
= 3626 3627
all 3628
spec 34 17 901
spec 3629 3611 3630
spec 3625 111 3631
+ 111 3611
+ 17 3633
+ 126 3617
+ 111 3635
= 3636 112
+ 1 126
= 127 3638
spec 15 111 901
spec 3639 3611 3640
refl 3634
law 3642
subst 3637 3633 3620 3641 3643
+ 111 127
= 3289 3645
+ 3347 1
= 3647 3626
all 3648
spec 23 17 901
spec 3649 111 3650
spec 3646 3611 3651
subst 3619 3634 3621 3644 3652
subst 3619 3621 3612 3632 3653
= 3613 3289
* 1 742
= 745 3656
spec 66 291 901
spec 3657 1 3658
refl 614
law 3660
subst 3655 294 3611 3659 3661
subst 3615 3616 3612 3654 3662
subst 3614 614 3612 3663 3661
= 3609 112
= 1739 1
= 1739 127
refl 295
law 3668
subst 3667 294 3611 3659 3669
subst 3666 3633 3620 3641 3670
refl 3608
law 3672
subst 3665 295 3620 3671 3673
subst 3610 3621 3612 3632 3674
subst 3610 3612 614 3664 3675
= 3606 112
refl 3604
law 3678
subst 3677 293 295 901 3679
subst 3607 3608 614 3676 3680
* 5 291
+ 3682 611
= 1 3606
+ 3682 126
+ 17 3685
* 17 742
+ 3687 1
+ 111 3688
+ 3687 112
= 3689 3690
spec 3629 3682 3630
spec 3691 126 3692
= 3605 1
+ 126 3682
+ 1 291
= 3342 3696
spec 15 126 901
spec 3697 3682 3698
= 3605 3342
spec 3657 5 3658
refl 293
law 3702
subst 3700 292 3682 3701 3703
subst 3694 3695 3685 3699 3704
subst 3677 293 3685 3705 3679
subst 3607 3686 3683 3693 3706
subst 3684 3604 3683 3707 3679
+ 611 3682
+ 3575 3687
= 3710 1
+ 17 3695
+ 291 3687
+ 111 3713
= 3714 112
refl 3712
law 3716
subst 3715 3695 3685 3699 3717
+ 3575 1
+ 111 3342
= 3719 3720
spec 3649 126 3650
spec 3721 3682 3722
subst 3711 3712 3686 3718 3723
subst 3711 3686 3683 3693 3724
= 3596 3719
refl 612
law 3727
subst 3726 292 3682 3701 3728
subst 3603 3709 3683 3725 3729
subst 3603 3683 3604 3708 3730
subst 3603 3604 614 3681 3731
mp 615 3602 3732
intro 3733
mp 3600 3601 3734
intro 3735
mp 3594 901 3736
intro 3737
gen 3738
mp 298 901 3739
intro 3740
dne 3741
mp 3584 901 3742
intro 3743
gen 3744
mp 301 901 3745
intro 3746
dne 3747
intro 3748
gen 3749
gen 3750
gen 3751
gen 3752
mp 631 3574 3753
intro 3754
= 3605 746
imp 3756 83
all 3757
imp 3758 83
spec 2735 5 901
spec 3757 1 901
= 3604 3608
+ 1 3605
+ 1 1739
= 3763 3764
= 3605 1739
imp 3765 3766
* 1169 111
+ 742 3768
+ 1 3769
= 3770 13
= 3769 5
imp 3771 3772
all 3773
spec 46 293 901
spec 3774 295 3775
spec 3767 17 3776
= 1 3609
subst 3778 3608 3612 3675 3673
subst 3615 3612 3608 3779 3663
subst 3603 614 3608 3780 901
= 1 3596
subst 3782 612 3683 3730 3728
subst 3607 3683 612 3783 3707
subst 3607 612 3608 3781 3784
mp 3762 3777 3785
mp 296 3761 3786
intro 3787
mp 3759 3760 3788
intro 3789
mp 2737 901 3790
intro 3791
gen 3792
mp 617 901 3793
intro 3794
dne 3795
mp 753 901 3796
intro 3797
gen 3798
mp 620 901 3799
intro 3800
dne 3801
intro 3802
gen 3803
gen 3804
gen 3805
gen 3806
mp 626 3755 3807
intro 3808
+ 147 1
= 3810 17
imp 3811 83
all 3812
imp 3813 83
= 112 147
imp 3815 83
all 3816
imp 3817 83
= 127 145
imp 3819 83
all 3820
imp 3821 83
= 146 5
imp 3823 83
all 3824
imp 3825 83
imp 3826 3119
imp 3822 3827
= 3342 17
imp 3829 83
all 3830
imp 3831 83
imp 107 3346
imp 3832 3833
all 3834
spec 124 17 901
spec 3835 70 3836
spec 3828 5 3837
= 127 325
imp 3839 83
all 3840
imp 3841 83
imp 356 3842
spec 605 17 901
spec 3843 1 3844
spec 2507 1 2508
spec 96 1 901
mp 96 3846 3847
subst 190 0 1 901 2276
mp 190 901 3849
intro 3850
mp 1594 3848 3851
mp 356 3845 3852
mp 3818 3838 3853
= 147 1
imp 3855 3826
spec 109 70 901
spec 3856 5 3857
mp 284 3858 901
mp 3814 3854 3859
intro 3860
mul0 17
law 3862
= 147 252
refl 70
law 3865
subst 3864 1 0 901 3866
subst 3855 2284 0 3863 3867
= 1 147
subst 3869 70 5 901 3866
subst 563 70 0 3868 3870
mp 425 901 3871
intro 3872
mp 191 3861 3873
mp 116 901 3874
intro 3875
gen 3876
mp 286 901 3877
intro 3878
dne 3879
intro 3880
intro 3881
gen 3882
gen 3883
mp 610 3809 3884
intro 3885
* 17 51
+ 3887 1
= 3888 69
imp 3889 83
all 3890
imp 3891 83
= 25 3887
imp 3893 83
all 3894
imp 3895 83
* 111 51
= 112 3897
imp 3898 83
all 3899
imp 3900 83
+ 3897 1
= 3902 5
imp 3903 83
all 3904
imp 3905 83
imp 3906 120
imp 3901 3907
* 5 51
spec 3281 3909 3282
spec 3908 59 3910
= 5 3909
imp 563 120
spec 109 5 901
spec 3913 3909 3914
= 1 3887
spec 53 5 901
refl 3909
law 3918
subst 3916 3909 5 3917 3919
mp 3912 3915 3920
mp 3896 3911 3921
= 25 17
imp 3923 83
all 3924
imp 3925 83
= 3902 147
imp 3927 83
all 3928
imp 3929 83
imp 356 3930
imp 3337 3931
= 146 325
imp 3933 83
all 3934
imp 3935 83
imp 107 3936
imp 3341 3937
all 3938
= 3342 111
imp 3940 83
all 3941
imp 3942 83
+ 2340 1
= 3944 147
imp 3945 83
all 3946
imp 3947 83
imp 107 3948
imp 3943 3949
all 3950
all 3951
spec 156 5 901
spec 3952 5 3953
spec 3939 51 3954
spec 3932 1 3955
spec 91 5 901
mp 3926 3956 3957
mp 356 3958 901
mp 3892 3922 3959
intro 3960
gen 3961
gen 3962
mp 606 3886 3963
intro 3964
= 3810 126
imp 3966 83
imp 488 3967
imp 3968 83
imp 3969 83
all 3970
imp 3971 83
imp 407 3972
imp 3973 83
imp 1933 3974
imp 3975 83
imp 3976 83
all 3977
= 387 291
imp 3979 83
imp 386 3980
imp 3981 83
imp 3982 83
all 3983
imp 3984 83
imp 431 3985
imp 3986 83
imp 507 3987
imp 3988 83
imp 3989 83
all 3990
imp 3991 83
spec 515 17 901
spec 3992 5 3993
= 326 1916
imp 3995 83
all 3996
imp 3997 83
imp 3998 83
all 3999
imp 4000 83
spec 3999 1 901
+ 111 2284
= 3067 4003
spec 590 0 901
= 275 1
+ 147 17
= 4007 1
* 111 0
+ 126 4009
= 1 4010
= 4010 1
= 4010 127
refl 4003
law 4014
subst 4013 2284 0 3863 4015
subst 4012 3015 111 3017 4016
subst 4011 4003 111 4017 4015
= 146 291
imp 4019 83
imp 556 4020
imp 4021 83
imp 4022 83
all 4023
imp 4024 83
imp 1957 4025
imp 4026 83
imp 2252 4027
imp 4028 83
imp 1952 1396
= 1958 291
imp 4031 83
all 4032
imp 4033 83
imp 4034 83
imp 488 4035
imp 4036 83
imp 1957 4037
imp 4038 83
imp 4030 4039
imp 4040 83
imp 4041 3966
imp 4029 4042
imp 706 425
= 3944 742
imp 4045 83
imp 2088 4046
imp 4047 83
imp 4048 83
all 4049
imp 4050 83
imp 712 4051
imp 4052 83
imp 4044 4053
imp 4054 83
imp 706 1791
= 730 742
imp 4057 83
all 4058
imp 4059 83
imp 4060 83
imp 556 4061
imp 4062 83
imp 712 4063
imp 4064 83
imp 4056 4065
imp 4066 83
imp 4067 558
imp 4055 4068
all 4069
= 490 1169
imp 4071 83
imp 488 4072
imp 4073 83
imp 4074 83
all 4075
imp 4076 83
imp 407 4077
imp 4078 83
imp 484 4079
imp 4080 83
= 1 742
imp 401 4082
= 408 1169
imp 4084 83
all 4085
imp 4086 83
imp 4087 83
imp 386 4088
imp 4089 83
imp 407 4090
imp 4091 83
imp 4083 4092
imp 4093 83
= 387 742
imp 4094 4095
imp 4081 4096
all 4097
all 4098
spec 586 111 901
spec 4099 17 4100
spec 4070 1 4101
spec 4043 5 4102
mp 3976 4103 901
mp 778 4104 901
subst 4008 111 4003 4018 4105
* 1 17
+ 4107 5
= 1 4007
= 4007 42
* 1 111
= 252 4111
spec 66 17 901
spec 4112 1 4113
refl 436
law 4115
subst 4110 70 4107 4114 4116
subst 4109 436 4108 4117 4116
+ 5 4107
spec 15 5 901
spec 3137 4107 4120
= 275 25
refl 3067
law 4123
subst 4122 70 4107 4114 4124
subst 4006 4119 4108 4121 4125
subst 4006 4108 436 4118 4126
subst 4006 436 4003 4106 4127
mp 4004 4005 4128
intro 4129
mp 592 4002 4130
intro 4131
mp 4001 901 4132
intro 4133
gen 4134
mp 3978 3994 4135
intro 4136
dne 4137
intro 4138
gen 4139
gen 4140
gen 4141
mp 599 3965 4142
intro 4143
imp 1952 401
+ 547 1
= 4146 291
imp 4147 83
imp 556 4148
imp 4149 83
imp 4150 83
all 4151
imp 4152 83
imp 1957 4153
imp 4154 83
imp 4145 4155
imp 4156 83
imp 4041 494
imp 4157 4158
imp 1957 4159
imp 4067 561
imp 4055 4161
imp 712 4162
all 4163
imp 4095 83
imp 386 4165
imp 4166 83
imp 4094 4167
imp 4081 4168
imp 407 4169
all 4170
all 4171
spec 580 111 901
spec 4172 17 4173
spec 4164 5 4174
spec 4160 1 4175
mp 407 4176 2559
mp 501 4177 901
mp 419 4178 901
mp 388 901 901
intro 4180
intro 4181
mp 390 4179 4182
intro 4183
dne 4184
mp 388 901 4185
intro 4186
+ 489 5
= 4188 1
spec 3 1 901
= 4188 13
= 489 1
= 489 4107
refl 69
law 4194
subst 4193 17 0 901 4195
subst 4192 689 0 3019 4196
refl 387
law 4198
subst 4191 69 0 4197 4199
subst 4189 2 1 4190 4200
subst 4189 1 111 2570 4201
mp 388 901 4202
intro 4203
mp 2311 4187 4204
intro 4205
dne 4206
intro 4207
intro 4208
gen 4209
gen 4210
gen 4211
gen 4212
mp 587 4144 4213
intro 4214
mp 498 901 901
intro 4216
intro 4217
mp 500 901 4218
intro 4219
dne 4220
mp 407 4221 901
= 4188 126
imp 4223 83
imp 1705 4224
imp 4225 83
* 291 126
+ 4227 1
= 4228 742
imp 4229 83
imp 2088 4230
imp 4231 83
= 5 17
imp 4233 83
imp 3403 4234
+ 547 5
= 4236 291
imp 4237 83
imp 716 4238
imp 4239 83
+ 4227 17
= 4241 742
imp 4242 83
imp 2606 4243
imp 4244 83
imp 2350 2402
imp 4245 4246
= 521 1169
imp 4248 83
all 4249
imp 4250 83
* 742 291
+ 4252 111
= 4253 1169
imp 4254 83
imp 4251 4255
imp 4256 83
= 291 5
imp 4258 3404
imp 4259 83
imp 2373 4260
imp 4257 4261
all 4262
* 1169 742
+ 4264 17
= 4265 2101
imp 4266 83
imp 2384 4267
imp 4268 83
= 742 5
imp 4270 564
imp 4271 83
imp 2399 4272
imp 4269 4273
all 4274
all 4275
spec 2431 111 2448
spec 4276 5 4277
spec 4263 1 4278
spec 4247 17 4279
mp 4240 4280 901
mp 2323 4281 901
mp 4233 901 901
intro 4283
intro 4284
mp 4235 4282 4285
intro 4286
dne 4287
subst 4232 5 17 4288 901
intro 4289
mp 2323 4290 2464
mp 552 901 4291
intro 4292
gen 4293
mp 2316 901 4294
intro 4295
dne 4296
intro 4297
mp 2317 4298 2478
intro 4299
mp 1705 4300 2486
intro 4301
mp 1957 2499 901
mp 2320 4302 4303
intro 4304
mp 491 901 901
intro 4306
intro 4307
mp 493 901 4308
intro 4309
dne 4310
mp 491 4305 4311
intro 4312
mp 488 901 901
intro 4314
intro 4315
mp 493 901 4316
intro 4317
dne 4318
mp 488 4313 4319
intro 4320
mp 494 4321 901
mp 4226 901 4322
intro 4323
gen 4324
mp 496 4222 4325
intro 4326
dne 4327
intro 4328
intro 4329
intro 4330
gen 4331
gen 4332
gen 4333
gen 4334
mp 581 4215 4335
intro 4336
= 291 192
imp 4338 83
all 4339
spec 357 126 901
spec 1840 126 1845
mp 1830 4342 1855
intro 2462
intro 4344
mp 551 901 4345
intro 4346
dne 4347
mp 546 4343 4348
mp 712 4341 4349
= 126 17
imp 562 83
imp 4351 4352
imp 4353 83
= 521 6
imp 4355 83
all 4356
imp 4357 83
* 192 126
+ 4359 111
= 4360 742
imp 4361 83
imp 4358 4362
imp 4363 83
* 192 17
+ 4365 5
= 4366 742
imp 4367 83
imp 172 4368
imp 4369 83
= 112 291
imp 4371 83
all 4372
imp 4373 83
= 3367 5
imp 4375 83
all 4376
imp 4377 83
= 8 742
imp 4379 83
all 4380
imp 4381 83
imp 4382 2374
imp 4378 4383
spec 213 126 901
spec 4384 17 4385
= 542 167
imp 4387 83
all 4388
imp 4389 83
* 6 111
+ 4391 17
= 4392 1169
+ 58 126
= 4394 1169
= 8 126
imp 4396 83
all 4397
imp 4398 83
imp 4395 4399
imp 4393 4400
imp 4390 4401
= 521 364
imp 4403 83
all 4404
imp 4405 83
* 167 5
+ 4407 111
= 4408 2101
* 167 1
+ 4410 291
= 4411 2101
imp 4412 203
imp 4409 4413
imp 4406 4414
all 4415
= 2335 520
imp 4417 83
all 4418
imp 4419 83
* 364 5
+ 4421 126
= 4422 2407
+ 369 17
= 4424 2407
imp 4425 203
imp 4423 4426
imp 4420 4427
all 4428
all 4429
= 528 2432
= 531 2432
imp 4432 203
imp 4431 4433
imp 526 4434
all 4435
all 4436
all 4437
v n11
= 528 4439
= 531 4439
imp 4441 203
imp 4440 4442
imp 526 4443
all 4444
all 4445
all 4446
all 4447
spec 540 742 901
spec 4448 1 4449
spec 4438 5 4450
spec 4430 111 4451
spec 4416 17 4452
spec 4402 126 4453
mp 172 4454 901
mp 4367 4455 901
mp 4361 4456 901
mp 3943 4386 4457
= 2335 167
imp 4459 83
all 4460
imp 4461 83
* 6 291
+ 4463 126
= 4464 1169
+ 58 17
= 4466 1169
imp 4467 4382
imp 4465 4468
imp 4462 4469
= 2358 364
imp 4471 83
all 4472
imp 4473 83
+ 4407 291
= 4475 2101
+ 4410 111
= 4477 2101
imp 4478 203
imp 4476 4479
imp 4474 4480
all 4481
s 1169
+ 4483 1
= 4484 520
imp 4485 83
all 4486
imp 4487 83
+ 4421 742
= 4489 2407
imp 4490 4426
imp 4488 4491
all 4492
all 4493
spec 4438 111 4450
spec 4494 5 4495
spec 4482 126 4496
spec 4470 17 4497
mp 4358 4498 901
mp 4361 4499 901
mp 4367 4500 901
mp 4374 4458 4501
mp 4351 901 4502
+ 4359 5
= 4360 4504
= 3638 42
imp 4506 4351
= 3696 13
imp 4508 4258
all 4509
spec 46 111 901
spec 4510 5 4511
spec 4507 4359 4512
= 4464 1
= 1169 1
= 4392 4466
refl 126
law 4517
subst 1791 126 17 4502 4518
refl 4366
law 4520
subst 4516 17 126 4519 4521
= 1 4392
subst 4523 4366 742 901 4521
subst 4515 4366 4504 4522 4524
subst 4514 742 4504 4525 901
mp 4505 4513 4526
mp 562 4503 4527
intro 4528
intro 4529
mp 4367 901 901
intro 4531
intro 4532
mp 4369 901 4533
intro 4534
dne 4535
mp 4367 4530 4536
intro 4537
mp 172 901 901
intro 4539
intro 4540
mp 4369 901 4541
intro 4542
dne 4543
mp 172 4538 4544
intro 4545
+ 4111 17
= 4547 1169
imp 4548 83
imp 3123 4549
imp 4550 83
subst 4551 291 192 901 901
mp 4370 4546 4552
intro 4553
mp 4361 901 901
intro 4555
intro 4556
mp 4363 901 4557
intro 4558
dne 4559
mp 4361 4554 4560
intro 4561
mp 4358 901 901
intro 4563
intro 4564
mp 4363 901 4565
intro 4566
dne 4567
mp 4358 4562 4568
intro 4569
= 2335 5
imp 4571 83
all 4572
imp 4573 83
+ 3611 126
= 4575 1169
imp 4576 83
imp 4574 4577
imp 4578 83
subst 4579 291 192 901 901
mp 4364 4570 4580
mp 4354 901 4581
intro 4582
gen 4583
mp 4340 4350 4584
intro 4585
dne 4586
intro 4587
intro 4588
gen 4589
gen 4590
gen 4591
gen 4592
gen 4593
gen 4594
mp 574 4337 4595
intro 4596
* 522 17
+ 4598 126
s 4599
+ 4600 1
= 4601 4599
imp 4602 83
all 4603
imp 4604 83
spec 180 528 901
* 522 5
+ 4607 111
+ 4608 1
= 4609 4599
imp 4610 83
all 4611
imp 4612 83
= 4601 4608
imp 4614 83
all 4615
imp 4616 83
* 2357 111
+ 4618 291
s 4619
+ 4620 1
* 2357 17
+ 4622 126
= 4621 4623
imp 4624 83
all 4625
imp 4626 83
+ 4623 1
= 4628 5
imp 4629 83
all 4630
imp 4631 83
= 4621 5
imp 4633 83
all 4634
imp 4635 83
imp 4632 4636
imp 4627 4637
* 4483 126
+ 4639 742
s 4640
+ 4641 1
= 4642 17
imp 4643 83
all 4644
imp 4645 83
= 4642 5
imp 4647 83
all 4648
imp 4649 83
imp 107 4650
imp 4646 4651
all 4652
s 528
spec 124 4654 901
spec 4653 531 4655
spec 4638 528 4656
+ 4598 522
+ 4658 1
= 4659 4608
imp 4660 83
all 4661
imp 4662 83
= 4601 4658
imp 4664 83
all 4665
imp 4666 83
+ 4618 2357
= 4621 4668
imp 4669 83
all 4670
imp 4671 83
+ 4668 1
= 4673 5
imp 4674 83
all 4675
imp 4676 83
imp 4677 4636
imp 4672 4678
+ 527 520
spec 4653 4680 4655
spec 4679 531 4681
+ 4598 520
+ 4683 1
= 4684 4658
imp 4685 83
all 4686
imp 4687 83
= 4601 4683
imp 4689 83
all 4690
imp 4691 83
+ 4618 522
= 4621 4693
imp 4694 83
all 4695
imp 4696 83
+ 4693 1
= 4698 5
imp 4699 83
all 4700
imp 4701 83
imp 4702 4636
imp 4697 4703
+ 527 364
spec 4653 4705 4655
spec 4704 4680 4706
= 4654 4705
= 4600 1
imp 4709 4636
spec 109 4654 901
spec 4710 4705 4711
= 1 4683
addS 527 111
law 4714
refl 4705
law 4716
subst 4713 4705 4654 4715 4717
mp 4708 4712 4718
mp 4692 4707 4719
+ 4598 1
= 4721 4598
imp 4722 83
all 4723
imp 4724 83
+ 4618 1
= 4726 4618
imp 4727 83
all 4728
imp 4729 83
+ 4618 5
= 4698 4731
imp 4732 83
all 4733
imp 4734 83
imp 4574 4735
imp 4730 4736
+ 4639 1
= 4738 4639
imp 4739 83
all 4740
imp 4741 83
+ 4639 17
+ 4743 1
+ 4639 5
= 4744 4745
imp 4746 83
all 4747
imp 4748 83
imp 107 4749
imp 4742 4750
all 4751
s 2101
* 4753 291
+ 4754 1
= 4755 111
imp 4756 83
all 4757
imp 4758 83
+ 4754 17
+ 4760 1
= 4761 134
imp 4762 83
all 4763
imp 4764 83
imp 107 4765
imp 4759 4766
all 4767
all 4768
spec 143 527 901
spec 4769 527 4770
spec 4752 364 4771
spec 4737 520 4772
spec 91 527 901
mp 4725 4773 4774
mp 526 4775 901
mp 4688 4720 4776
mp 4667 4682 4777
+ 4607 1
= 4779 4608
imp 4780 83
all 4781
imp 4782 83
= 4659 4607
imp 4784 83
all 4785
imp 4786 83
= 4673 4622
imp 4788 83
all 4789
imp 4790 83
+ 4622 1
= 4792 5
imp 4793 83
all 4794
imp 4795 83
imp 4796 4677
imp 4791 4797
+ 4639 4483
+ 4799 1
= 4800 17
imp 4801 83
all 4802
imp 4803 83
= 4800 5
imp 4805 83
all 4806
imp 4807 83
imp 107 4808
imp 4804 4809
all 4810
spec 124 4680 901
spec 4811 530 4812
spec 4798 531 4813
* 522 167
+ 4815 1
= 4816 4607
imp 4817 83
all 4818
imp 4819 83
= 4659 4815
imp 4821 83
all 4822
imp 4823 83
* 2357 364
= 4673 4825
imp 4826 83
all 4827
imp 4828 83
+ 4825 1
= 4830 5
imp 4831 83
all 4832
imp 4833 83
imp 4834 4677
imp 4829 4835
* 520 6
spec 4811 4837 4812
spec 4836 530 4838
= 4680 4837
= 4658 1
imp 4841 4677
spec 109 4680 901
spec 4842 4837 4843
= 1 4815
mulS 520 5
law 4846
refl 4837
law 4848
subst 4845 4837 4680 4847 4849
mp 4840 4844 4850
mp 4824 4839 4851
= 2335 522
imp 4853 83
all 4854
imp 4855 83
= 2358 2357
imp 4857 83
all 4858
imp 4859 83
* 2357 5
= 4830 4861
imp 4862 83
all 4863
imp 4864 83
imp 3123 4865
imp 4860 4866
= 4484 4483
imp 4868 83
all 4869
imp 4870 83
* 4483 17
+ 4872 1
* 4483 5
= 4873 4874
imp 4875 83
all 4876
imp 4877 83
imp 107 4878
imp 4871 4879
all 4880
+ 4753 1
= 4882 111
imp 4883 83
all 4884
imp 4885 83
* 4753 17
+ 4887 1
= 4888 147
imp 4889 83
all 4890
imp 4891 83
imp 107 4892
imp 4886 4893
all 4894
all 4895
spec 156 520 901
spec 4896 520 4897
spec 4881 6 4898
spec 4867 1 4899
spec 91 520 901
mp 4856 4900 4901
mp 185 4902 901
mp 4820 4852 4903
mp 4787 4814 4904
= 531 531
spec 4781 17 901
refl 531
law 4908
mp 4906 4907 4909
intro 4910
mp 4783 4905 4911
mp 4663 4778 4912
mp 4617 4657 4913
= 531 528
= 4608 1
imp 4916 4632
spec 109 531 901
spec 4917 528 4918
= 1 4599
refl 528
law 4921
subst 4920 528 291 901 4922
subst 4916 291 528 4923 901
mp 4915 4919 4924
mp 4613 4914 4925
mp 4605 4606 4926
intro 4927
imp 203 83
spec 518 1 901
spec 517 5 4930
mp 4929 4931 901
mp 185 4928 4932
intro 4933
dne 4934
intro 4935
intro 4936
intro 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 541 4597 4944
intro 4945
imp 457 83
spec 209 1 901
spec 208 5 4948
imp 3252 3088
spec 205 5 901
spec 4950 1 4951
mp 199 4952 901
mp 203 4949 4953
spec 3913 1 3914
subst 457 1 5 901 1619
mp 103 4955 4956
mp 107 901 4957
intro 4958
mp 4947 4954 4959
intro 4960
gen 4961
gen 4962
mp 519 4946 4963
intro 4964
= 387 126
imp 4966 83
imp 386 4967
imp 4968 83
imp 4969 83
all 4970
imp 4971 83
imp 4972 83
all 4973
imp 4974 83
imp 356 4975
spec 399 5 901
spec 4976 1 4977
mp 356 4978 3852
imp 3978 83
imp 561 83
all 4981
imp 4982 83
imp 1957 4983
imp 4984 83
imp 1953 4985
imp 4986 83
imp 4987 83
all 4988
imp 4989 83
spec 4988 5 901
imp 494 4157
imp 561 4055
all 4993
imp 4167 4081
all 4995
all 4996
spec 505 111 901
spec 4997 17 4998
spec 4994 5 4999
spec 4992 1 5000
mp 391 5001 901
mp 501 4991 5002
intro 5003
mp 4990 901 5004
intro 5005
gen 5006
mp 393 901 5007
intro 5008
dne 5009
mp 4980 901 5010
intro 5011
gen 5012
mp 396 4979 5013
intro 5014
dne 5015
mp 514 901 5016
intro 5017
imp 190 2225
+ 2280 1
= 5020 17
imp 5021 83
imp 435 5022
imp 5023 83
imp 5024 83
all 5025
imp 5026 83
imp 356 5027
imp 5028 83
imp 5019 5029
imp 5030 83
spec 512 0 901
mp 5019 901 2277
spec 1595 1 1596
mp 356 5034 901
mp 1593 5035 3411
intro 5036
dne 5037
intro 5038
mp 5028 5033 5039
intro 5040
mp 5031 5032 5041
intro 5042
mp 514 901 5043
intro 5044
mp 191 5018 5045
intro 5046
dne 5047
gen 5048
gen 5049
mp 516 4965 5050
intro 5051
spec 1595 17 1596
= 352 167
imp 5054 83
all 5055
imp 5056 83
imp 185 356
imp 5057 5058
spec 1843 192 1844
spec 5059 17 5060
spec 1851 1 1852
mp 96 5062 3847
mp 362 5061 5063
mp 386 901 901
intro 5065
intro 5066
mp 390 901 5067
intro 5068
dne 5069
mp 386 5064 5070
mp 407 5053 5071
refl 17
law 5073
subst 402 17 0 901 5074
mp 2552 5072 5075
intro 5076
dne 5077
intro 5078
mp 484 901 5079
spec 495 1 901
mp 391 5081 901
intro 5082
intro 5083
mp 498 5080 5084
intro 5085
intro 5086
gen 5087
gen 5088
gen 5089
gen 5090
mp 506 5052 5091
intro 5092
= 8 51
imp 5094 83
all 5095
imp 5096 83
spec 213 1 901
spec 212 51 5098
spec 454 1 901
spec 453 51 5100
mp 475 901 901
intro 5102
intro 5103
mp 477 901 5104
intro 5105
dne 5106
spec 362 51 901
mp 462 5107 5108
mp 466 901 901
intro 5110
intro 5111
mp 473 5109 5112
intro 5113
dne 5114
mp 466 5101 5115
mp 5097 5099 5116
mp 356 5117 3852
intro 5118
intro 5119
gen 5120
gen 5121
mp 483 5093 5122
intro 5123
+ 17 51
+ 5125 1
+ 5 51
= 5126 5127
imp 5128 83
all 5129
imp 5130 83
= 3647 18
imp 5132 83
all 5133
imp 5134 83
imp 5135 911
all 5136
spec 165 5 901
spec 5137 1 5138
spec 163 51 5139
= 168 5127
imp 5141 83
all 5142
imp 5143 83
= 5126 167
imp 5145 83
all 5146
imp 5147 83
+ 111 51
+ 5149 1
= 5150 364
imp 5151 83
all 5152
imp 5153 83
= 5150 5
imp 5155 83
all 5156
imp 5157 83
imp 3123 5158
imp 5154 5159
+ 1 51
+ 126 51
+ 5162 1
= 5163 17
imp 5164 83
all 5165
imp 5166 83
= 5163 5
imp 5168 83
all 5169
imp 5170 83
imp 107 5171
imp 5167 5172
all 5173
spec 124 5127 901
spec 5174 6 5175
spec 5160 5161 5176
= 5127 6
= 5125 1
imp 5179 5158
spec 109 5127 901
spec 5180 6 5181
+ 51 5
= 1 167
= 167 1
spec 3137 51 4120
= 1 5125
s 3507
s 3004
= 5189 192
refl 5188
law 5191
subst 5190 3507 5 3510 5192
addS 5 0
law 5194
subst 5179 5188 6 5193 5195
refl 5127
law 5197
subst 5187 5127 6 5196 5198
subst 5185 5127 5183 5186 5199
refl 6
law 5201
subst 5184 6 5183 5200 5202
subst 5179 5183 6 5203 5186
mp 5178 5182 5204
mp 5148 5177 5205
= 7 5127
imp 5207 83
all 5208
imp 5209 83
imp 185 3123
imp 4390 5211
spec 3132 192 3133
spec 5212 5161 5213
mp 172 5214 901
= 192 5161
= 6 1
imp 5217 185
spec 109 192 901
spec 5218 5161 5219
= 1 5127
spec 15 1 901
spec 14 51 5222
refl 5161
law 5224
subst 5221 5161 352 5223 5225
= 5127 1
s 2290
= 5188 192
add0 1
law 5230
refl 5228
law 5232
subst 5229 2290 1 5231 5233
addS 1 0
law 5235
subst 5227 5228 192 5234 5236
subst 5221 5161 192 5237 5225
subst 5217 5161 352 5223 5238
subst 5217 352 5161 5226 5239
mp 5216 5220 5240
mp 5210 5215 5241
mp 5144 5206 5242
mp 5131 5140 5243
intro 5244
gen 5245
gen 5246
mp 455 5124 5247
intro 5248
imp 419 83
all 5250
imp 5251 83
imp 4041 83
all 5253
imp 5254 83
spec 5253 1 901
imp 494 4041
imp 561 4067
all 5258
imp 4167 4094
all 5260
all 5261
spec 423 111 901
spec 5262 17 5263
spec 5259 5 5264
spec 5257 1 5265
mp 391 5266 901
mp 419 5256 5267
intro 5268
mp 5255 901 5269
intro 5270
gen 5271
mp 393 901 5272
intro 5273
dne 5274
mp 5252 901 5275
intro 5276
gen 5277
mp 396 4979 5278
intro 5279
dne 5280
mp 450 901 5281
intro 5282
= 5 5
imp 190 5284
+ 59 17
= 5286 17
imp 5287 83
all 5288
imp 5289 83
imp 5290 83
imp 185 5291
imp 5292 83
imp 356 5293
imp 5294 83
imp 5285 5295
imp 5296 83
spec 448 5 901
intro 2984
mp 5285 901 5299
mp 5294 5300 5039
intro 5301
mp 5297 5298 5302
intro 5303
mp 450 901 5304
intro 5305
mp 191 5283 5306
intro 5307
dne 5308
gen 5309
gen 5310
mp 452 5249 5311
intro 5312
mp 403 901 5079
mp 386 901 5070
spec 410 5 901
mp 390 901 4182
intro 5317
dne 5318
mp 388 5316 5319
intro 5320
mp 412 5315 5321
intro 5322
intro 5323
mp 416 5314 5324
intro 5325
intro 5326
gen 5327
gen 5328
gen 5329
gen 5330
mp 424 5313 5331
intro 5332
spec 357 1 901
mp 356 5334 901
imp 3972 83
all 5336
imp 5337 83
imp 3985 83
all 5339
imp 5340 83
subst 426 5 192 901 2984
= 7 167
imp 5343 83
all 5344
imp 5345 83
+ 4410 5
= 5347 126
imp 5348 83
all 5349
imp 5350 83
imp 5351 83
imp 5346 5352
imp 5353 83
imp 5354 83
all 5355
spec 381 1 901
spec 380 17 5357
= 7 520
imp 5359 83
all 5360
imp 5361 83
+ 4421 1
= 5363 291
imp 5364 83
imp 5362 5365
imp 5366 83
imp 5367 83
all 5368
imp 5369 83
imp 5370 83
all 5371
imp 5372 83
= 7 522
imp 5374 83
all 5375
imp 5376 83
+ 527 1
= 5378 742
imp 5379 83
imp 5377 5380
imp 5381 83
imp 5382 83
all 5383
imp 5384 83
imp 5385 83
all 5386
imp 5387 83
spec 5386 1 901
= 168 364
imp 5390 83
all 5391
imp 5392 83
imp 5393 5349
imp 5394 83
spec 5368 5 901
mp 5393 901 901
mp 5348 5397 901
intro 5398
mp 5395 5396 5399
intro 5400
mp 5370 5389 5401
intro 5402
mp 5388 901 5403
intro 5404
gen 5405
mp 5350 901 5406
intro 5407
dne 5408
intro 5409
mp 5351 901 901
intro 5411
intro 5412
mp 5353 901 5413
intro 5414
dne 5415
mp 5351 5410 5416
intro 5417
mp 5346 901 901
intro 5419
intro 5420
mp 5353 901 5421
intro 5422
dne 5423
mp 5346 5418 5424
intro 5425
mp 5354 5426 901
mp 5373 901 5427
intro 5428
gen 5429
mp 5356 5358 5430
intro 5431
dne 5432
subst 5341 192 5 5342 5433
mp 5338 901 5434
intro 5435
gen 5436
mp 195 5335 5437
intro 5438
dne 5439
intro 5440
gen 5441
gen 5442
mp 400 5333 5443
intro 5444
= 370 167
imp 5446 83
all 5447
imp 5448 83
imp 5449 83
imp 368 5450
imp 5451 83
imp 5452 83
all 5453
imp 5454 83
imp 380 5455
all 5456
= 5347 0
imp 5458 83
all 5459
imp 5460 83
imp 5461 83
imp 5346 5462
imp 5463 83
imp 5464 83
all 5465
imp 5466 83
ind 380
+ 58 0
= 5469 0
imp 5470 83
all 5471
imp 5472 83
imp 5473 83
imp 362 5474
imp 5475 83
spec 5465 0 901
spec 362 1 901
mp 362 901 5478
* 192 0
+ 5480 0
= 5481 0
spec 5471 0 901
* 6 0
+ 5484 0
= 5485 1
mul0 192
law 5487
add0 5480
law 5489
subst 5486 5480 0 5488 5490
mp 5482 5483 5491
intro 5492
mp 5473 5479 5493
intro 5494
mp 5476 5477 5495
intro 5496
mp 5467 5468 5497
+ 530 5
= 5499 364
imp 5500 83
all 5501
imp 5502 83
imp 5503 83
imp 5362 5504
imp 5505 83
imp 5506 83
all 5507
imp 5508 83
mp 374 901 901
intro 5510
intro 5511
mp 376 901 5512
intro 5513
dne 5514
* 522 1
+ 5516 5
= 5517 520
imp 5518 83
all 5519
imp 5520 83
imp 5521 83
imp 5377 5522
imp 5523 83
imp 5524 83
all 5525
imp 5526 83
= 6 364
imp 5528 83
s 167
+ 5530 1
= 5531 520
imp 5532 83
all 5533
imp 5534 83
+ 530 167
= 5536 364
imp 5537 83
all 5538
imp 5539 83
imp 5540 83
imp 5535 5541
imp 5542 83
spec 5525 6 901
= 168 520
imp 5545 83
all 5546
imp 5547 83
imp 5185 83
s 364
+ 5550 1
= 5551 5
imp 5552 83
all 5553
imp 5554 83
imp 5549 5555
imp 3123 5556
spec 209 6 901
spec 5557 364 5558
mp 5548 5559 901
mp 5529 5560 901
mp 5535 901 5561
+ 369 6
= 5563 167
spec 5538 1 901
+ 527 167
= 5566 1
s 370
+ 527 17
s 5569
= 5570 192
refl 5568
law 5572
subst 5571 370 17 901 5573
addS 369 5
law 5575
subst 5567 5568 167 5574 5576
mp 5564 5565 5577
intro 5578
mp 5540 5562 5579
intro 5580
mp 5543 5544 5581
intro 5582
mp 5527 901 5583
intro 5584
+ 530 0
= 5586 364
imp 5587 83
all 5588
imp 5589 83
imp 5590 83
imp 1834 5591
imp 5592 83
spec 5525 0 901
spec 362 111 901
mp 1834 901 5595
* 364 192
+ 5597 0
= 5598 167
spec 5588 192 901
+ 4837 0
= 5601 1
+ 369 364
= 4680 1
+ 64 1
+ 64 167
= 5605 5606
= 1 520
subst 5184 6 364 901 5202
refl 364
law 5610
subst 5608 364 6 5609 5611
+ 58 6
refl 5613
law 5614
subst 5607 6 364 5612 5615
subst 5604 5563 167 5577 5616
mulS 364 1
law 5618
add0 5597
law 5620
subst 5602 5597 5603 5619 5621
subst 5602 5603 167 5617 5622
mp 5599 5600 5623
intro 5624
mp 5590 5596 5625
intro 5626
mp 5593 5594 5627
intro 5628
mp 5527 901 5629
intro 5630
mp 5529 5585 5631
intro 5632
dne 5633
mp 5527 901 5634
intro 5635
gen 5636
mp 373 5515 5637
intro 5638
dne 5639
intro 5640
mp 368 901 901
intro 5642
intro 5643
mp 376 901 5644
intro 5645
dne 5646
mp 368 5641 5647
mp 5509 901 5648
intro 5649
gen 5650
mp 379 901 5651
intro 5652
dne 5653
intro 5654
gen 5655
mp 5457 5498 5656
gen 5657
mp 382 5445 5658
intro 5659
gen 5063
mp 363 5660 5661
intro 5662
spec 197 1 901
mp 191 5664 5037
intro 5665
gen 5666
mp 358 5663 5667
intro 5668
= 326 1884
imp 5670 83
all 5671
imp 5672 83
imp 5673 83
all 5674
imp 5675 83
+ 17 4009
= 5677 276
imp 5678 83
all 5679
imp 5680 83
spec 5674 0 901
= 3066 1637
spec 5679 1 901
= 5677 1
+ 0 147
= 1 5686
= 5686 1
+ 0 4107
spec 3 4107 901
= 5686 2
refl 1637
law 5692
subst 5691 70 4107 4114 5693
subst 5688 5689 4107 5690 5694
subst 5687 1637 4107 5695 5693
subst 3855 4107 1637 5696 4114
subst 563 70 1637 5697 3870
= 5677 25
refl 3066
law 5700
subst 5699 2284 0 3863 5701
subst 5685 3507 5 3510 5702
subst 5685 5 1637 5698 5703
mp 5683 5684 5704
intro 5705
mp 5681 5682 5706
intro 5707
mp 5676 901 5708
intro 5709
gen 5710
mp 286 901 5711
intro 5712
dne 5713
intro 5714
gen 5715
gen 5716
mp 351 5669 5717
intro 5718
= 303 3160
imp 5720 83
all 5721
imp 5722 83
imp 5723 83
all 5724
imp 5725 83
= 1739 2626
imp 5727 83
all 5728
imp 5729 83
imp 5730 83
all 5731
imp 5732 83
spec 5731 1 901
= 328 326
spec 5721 5 901
+ 126 2340
= 1 5737
refl 326
law 5739
subst 5738 326 328 901 5740
mp 5735 5736 5741
intro 5742
mp 5723 5734 5743
intro 5744
mp 5733 901 5745
intro 5746
gen 5747
mp 331 901 5748
intro 5749
dne 5750
mp 5726 901 5751
intro 5752
gen 5753
mp 334 901 5754
intro 5755
dne 5756
intro 5757
gen 5758
gen 5759
gen 5760
mp 348 5719 5761
intro 5762
= 2738 2103
imp 5764 83
all 5765
imp 5766 83
imp 5767 83
all 5768
+ 291 2161
= 2748 5770
imp 5771 83
all 5772
imp 5773 83
imp 5774 83
all 5775
imp 5776 83
+ 2101 2670
+ 742 2672
= 5778 5779
imp 5780 83
all 5781
imp 5782 83
imp 5783 83
all 5784
imp 5785 83
* 2101 132
+ 1169 5787
= 5788 5770
imp 5789 83
all 5790
imp 5791 83
spec 5784 134 901
* 1169 134
+ 742 5794
* 1169 25
+ 126 5796
= 5795 5797
spec 5790 25 901
= 5788 1
+ 3769 1170
* 2101 126
+ 1169 5802
* 2101 17
+ 5803 5804
= 5805 1
* 1169 17
+ 291 5807
+ 5808 1170
+ 742 2412
+ 5810 5804
= 5811 1
+ 2738 5807
+ 742 5804
+ 5814 2412
= 5815 1
+ 2103 5807
+ 2160 2412
= 5818 1
* 1 1169
* 17 1169
+ 5821 126
+ 5820 5822
* 2101 134
+ 291 5824
= 1 5825
= 5825 1
+ 5820 5821
+ 126 5828
* 5 2101
* 111 2101
+ 5830 5831
+ 291 5832
= 5833 1
+ 126 5821
+ 5820 5835
+ 291 5831
+ 5830 5837
+ 5830 1
= 5838 5839
spec 3697 5821 3698
refl 5836
law 5842
subst 5840 5835 5822 5841 5843
+ 291 5839
+ 5830 3342
= 5845 5846
+ 742 8
+ 5 3367
= 5848 5849
all 5850
spec 34 126 901
spec 5851 5820 5852
spec 5847 5821 5853
subst 5834 5836 5823 5844 5854
= 5825 3342
= 5824 1
* 1169 42
* 2101 659
= 5859 1
+ 1172 5807
+ 2159 2412
= 5862 1
+ 5820 5807
+ 5830 2412
= 5865 5839
* 1 2101
= 2161 5867
spec 66 1169 901
spec 5868 17 5869
refl 5864
law 5871
subst 5866 5807 5821 5870 5872
+ 1 2412
= 5862 5874
spec 5868 1 5869
refl 5861
law 5877
subst 5875 1172 5820 5876 5878
subst 5863 5864 5828 5873 5879
* 2101 8
+ 2159 2161
= 5881 5882
* 2407 8
+ 2670 2672
= 5884 5885
all 5886
spec 74 1169 901
spec 5887 1 5888
spec 5883 17 5889
subst 5860 5861 5828 5880 5890
= 5824 2161
refl 5796
law 5893
subst 5892 25 42 3142 5894
subst 5857 5858 5828 5891 5895
refl 5797
law 5897
subst 5856 5796 5828 5896 5898
subst 5827 5829 5823 5855 5899
subst 5826 5797 5823 5900 5898
+ 5820 126
+ 5902 5821
+ 5830 291
+ 5904 5831
= 5905 1
+ 5904 1
= 5907 5846
* 17 2407
+ 5909 5
+ 5910 1
+ 5909 8
= 5911 5912
all 5913
spec 23 5820 901
spec 5914 126 5915
spec 5908 5821 5916
subst 5906 5836 5823 5844 5917
+ 5902 5807
+ 5904 2412
= 5920 5907
refl 5919
law 5922
subst 5921 5807 5821 5870 5923
= 5818 5874
= 2160 1
+ 126 5820
spec 3697 5820 3698
= 2160 3342
refl 2103
law 5930
subst 5929 1172 5820 5876 5931
subst 5926 5927 5902 5928 5932
refl 5817
law 5934
subst 5925 2103 5902 5933 5935
subst 5819 5919 5903 5924 5936
subst 5819 5903 5823 5918 5937
subst 5819 5823 5797 5901 5938
= 5815 5874
refl 5813
law 5941
subst 5940 2738 2103 901 5942
subst 5816 5817 5797 5939 5943
* 5 1169
+ 5821 291
+ 5945 5946
= 1 5815
+ 5945 291
+ 5949 5821
* 17 2101
+ 5951 742
+ 5952 5831
= 5953 1
+ 291 5821
+ 5945 5955
+ 742 5831
+ 5951 5957
+ 5951 1
= 5958 5959
+ 1 742
= 3367 5961
spec 15 291 901
spec 5962 5821 5963
refl 5956
law 5965
subst 5960 5955 5946 5964 5966
+ 5952 1
+ 5951 3367
= 5968 5969
* 111 2407
+ 5971 5
+ 5972 1
+ 5971 8
= 5973 5974
all 5975
spec 23 5945 901
spec 5976 291 5977
spec 5970 5821 5978
subst 5954 5956 5947 5967 5979
+ 5949 5807
+ 5952 2412
= 5982 5968
refl 5981
law 5984
subst 5983 5807 5821 5870 5985
= 5814 1
+ 291 5945
spec 5962 5945 5963
= 5814 3367
spec 5868 5 5869
refl 2738
law 5992
subst 5990 1170 5945 5991 5993
subst 5987 5988 5949 5989 5994
subst 5940 2738 5949 5995 5942
subst 5816 5981 5950 5986 5996
subst 5816 5950 5947 5980 5997
subst 5948 5813 5947 5998 5942
+ 5946 5945
+ 5831 742
+ 6001 5951
= 6002 1
+ 5821 5949
+ 5831 5959
+ 5831 1
+ 5951 6006
= 6005 6007
* 126 2407
+ 6009 8
+ 6009 1
+ 5 6011
= 6010 6012
all 6013
spec 34 5821 901
spec 6014 5945 6015
spec 6008 291 6016
+ 5821 5988
+ 742 5951
+ 5831 6019
= 6020 6006
refl 6018
law 6022
subst 6021 5988 5949 5989 6023
+ 6001 1
+ 5831 3367
= 6025 6026
+ 6009 5
+ 6028 1
= 6029 6010
all 6030
spec 23 5821 901
spec 6031 291 6032
spec 6027 5945 6033
subst 6003 6018 6004 6024 6034
subst 6003 6004 5947 6017 6035
+ 5946 1170
+ 6001 5804
= 6038 6025
refl 6037
law 6040
subst 6039 1170 5945 5991 6041
+ 1 5804
= 5811 6043
= 5810 1
= 5810 3367
refl 5808
law 6047
subst 6046 5807 5821 5870 6048
subst 6045 5955 5946 5964 6049
refl 5809
law 6051
subst 6044 5808 5946 6050 6052
subst 5812 6037 6000 6042 6053
subst 5812 6000 5947 6036 6054
subst 5812 5947 5813 5999 6055
subst 5812 5813 5797 5944 6056
= 5805 6043
refl 5801
law 6059
subst 6058 3769 5808 901 6060
subst 5806 5809 5797 6057 6061
* 111 1169
+ 6063 742
+ 5945 6064
= 1 5805
+ 6064 5945
* 126 2101
+ 6068 1169
+ 6069 5951
= 6070 1
+ 5945 742
+ 6063 6072
+ 6068 5959
+ 6068 1
+ 5951 6075
= 6074 6076
* 291 2407
+ 6078 8
+ 6078 1
+ 5 6080
= 6079 6081
all 6082
spec 34 6063 901
spec 6083 5945 6084
spec 6077 742 6085
+ 742 5945
+ 6063 6087
+ 1169 5951
+ 6068 6089
= 6090 6075
+ 1169 1
+ 1 1169
= 6092 6093
spec 15 742 901
spec 6094 5945 6095
refl 6088
law 6097
subst 6091 6087 6072 6096 6098
+ 6069 1
+ 6068 6092
= 6100 6101
+ 6078 5
+ 6103 1
= 6104 6079
all 6105
spec 23 6063 901
spec 6106 742 6107
spec 6102 5945 6108
subst 6071 6088 6073 6099 6109
subst 6071 6073 6065 6086 6110
+ 6064 1170
+ 6069 5804
= 6113 6100
refl 6112
law 6115
subst 6114 1170 5945 5991 6116
= 5803 1
+ 742 6063
spec 6094 6063 6095
= 5803 6092
spec 5868 111 5869
refl 3769
law 6123
subst 6121 3768 6063 6122 6124
subst 6118 6119 6064 6120 6125
subst 6058 3769 6064 6126 6060
subst 5806 6112 6067 6117 6127
subst 5806 6067 6065 6111 6128
subst 6066 5801 6065 6129 6060
+ 5945 6063
+ 742 6131
+ 5951 6068
+ 1169 6133
= 6134 1
+ 5945 6119
+ 1169 6068
+ 5951 6137
= 6138 5959
refl 6136
law 6140
subst 6139 6119 6064 6120 6141
+ 1169 5959
+ 5951 6092
= 6143 6144
+ 2101 8
+ 2101 1
+ 5 6147
= 6146 6148
all 6149
spec 34 742 901
spec 6150 5945 6151
spec 6145 6063 6152
subst 6135 6136 6065 6142 6153
= 5788 6092
= 5787 1
* 1169 659
* 2101 611
= 6158 1
+ 1170 3768
+ 5804 5802
= 6161 1
+ 5945 3768
+ 5951 5802
= 6164 5959
refl 6163
law 6166
subst 6165 3768 6063 6122 6167
+ 1 5802
= 6161 6169
refl 6160
law 6171
subst 6170 1170 5945 5991 6172
subst 6162 6163 6131 6168 6173
* 2101 25
+ 5804 2161
= 6175 6176
spec 5887 5 5888
spec 6177 111 6178
subst 6159 6160 6131 6174 6179
= 5787 2161
spec 3639 5 3640
refl 5794
law 6183
subst 6181 134 659 6182 6184
subst 6156 6157 6131 6180 6185
refl 5795
law 6187
subst 6155 5794 6131 6186 6188
subst 5800 6132 6065 6154 6189
subst 5800 6065 5801 6130 6190
subst 5800 5801 5797 6062 6191
mp 5798 5799 6192
intro 6193
mp 5792 5793 6194
intro 6195
mp 5786 901 6196
intro 6197
gen 6198
mp 5766 901 6199
intro 6200
dne 6201
mp 5777 901 6202
intro 6203
gen 6204
mp 5769 901 6205
intro 6206
dne 6207
mp 2966 901 6208
intro 6209
gen 6210
mp 298 901 6211
intro 6212
dne 6213
mp 2959 901 6214
intro 6215
gen 6216
mp 301 901 6217
intro 6218
dne 6219
intro 6220
intro 6221
gen 6222
gen 6223
gen 6224
gen 6225
mp 324 5763 6226
intro 6227
= 327 111
imp 6229 83
all 6230
imp 6231 83
+ 111 145
= 327 6233
imp 6234 83
all 6235
imp 6236 83
= 327 145
imp 6238 83
all 6239
imp 6240 83
= 294 3347
imp 6242 83
all 6243
imp 6244 83
= 294 126
imp 6246 83
all 6247
imp 6248 83
imp 6245 6249
imp 1163 6250
= 745 18
imp 6252 83
all 6253
imp 6254 83
= 745 17
imp 6256 83
all 6257
imp 6258 83
imp 6255 6259
imp 1184 6260
all 6261
spec 273 111 901
spec 6262 17 6263
spec 6251 147 6264
= 147 147
spec 6239 5 901
refl 147
law 6268
mp 6266 6267 6269
intro 6270
mp 6241 6265 6271
= 252 275
spec 6235 1 901
= 325 1
= 1 6233
refl 275
law 6277
subst 6276 275 276 901 6278
+ 0 325
= 1 6280
= 6280 1
+ 0 4111
spec 3 4111 901
= 6280 2
* 1 126
= 327 6286
spec 66 111 901
spec 6287 1 6288
refl 276
law 6290
subst 6285 252 4111 6289 6291
subst 6282 6283 4111 6284 6292
subst 6281 276 4111 6293 6291
subst 6275 4111 276 6294 6289
subst 6275 276 275 6279 6295
mp 6273 6274 6296
intro 6297
mp 6237 6272 6298
mp 6232 901 6299
intro 6300
gen 6301
mp 279 901 6302
intro 6303
dne 6304
mp 256 901 6305
intro 6306
gen 6307
mp 282 901 6308
intro 6309
dne 6310
intro 6311
gen 6312
gen 6313
mp 290 6228 6314
intro 6315
= 252 3189
imp 6317 83
all 6318
imp 6319 83
= 327 17
imp 6321 83
all 6322
imp 6323 83
= 327 18
imp 6325 83
all 6326
imp 6327 83
imp 6328 886
imp 6324 6329
= 294 17
imp 6331 83
all 6332
imp 6333 83
= 294 18
imp 6335 83
all 6336
imp 6337 83
imp 6338 1163
imp 6334 6339
all 6340
spec 268 17 901
spec 6341 1 6342
spec 6330 5 6343
mp 264 6344 901
spec 3137 1 4120
subst 886 8 13 6346 901
mp 6320 6345 6347
intro 6348
intro 6349
gen 6350
gen 6351
gen 6352
mp 274 6316 6353
intro 6354
= 327 632
imp 6356 83
all 6357
= 294 111
imp 6359 83
all 6360
imp 6361 83
+ 3498 1
= 6363 126
imp 6364 83
all 6365
imp 6366 83
spec 86 126 901
subst 1184 0 17 5075 6368
intro 6369
= 112 0
imp 6371 83
all 6372
imp 6373 83
spec 250 17 901
+ 0 126
= 3289 6376
imp 6377 83
all 6378
imp 6379 83
+ 0 5
= 3647 6381
imp 6382 83
all 6383
imp 6384 83
= 127 0
imp 6386 83
all 6387
imp 6388 83
imp 6385 6389
+ 3359 1
= 6391 18
imp 6392 83
all 6393
imp 6394 83
imp 6395 3832
all 6396
spec 165 17 901
spec 6397 0 6398
spec 6390 111 6399
= 6363 6376
imp 6401 83
all 6402
imp 6403 83
= 3289 3498
imp 6405 83
all 6406
imp 6407 83
+ 291 126
= 3303 6409
imp 6410 83
all 6411
imp 6412 83
+ 6409 1
= 6414 5
imp 6415 83
all 6416
imp 6417 83
imp 6418 3315
imp 6413 6419
+ 0 111
spec 3330 632 3331
spec 6420 6421 6422
= 613 632
= 3288 1
imp 6425 3315
spec 109 613 901
spec 6426 632 6427
= 1 3498
spec 3639 17 3640
refl 632
law 6431
subst 6429 632 613 6430 6432
mp 6424 6428 6433
mp 6408 6423 6434
= 127 6376
imp 6436 83
all 6437
imp 6438 83
= 6414 291
imp 6440 83
all 6441
imp 6442 83
imp 3346 6418
imp 6443 6444
+ 742 291
+ 6446 1
= 6447 17
imp 6448 83
all 6449
imp 6450 83
= 6447 5
imp 6452 83
all 6453
imp 6454 83
imp 107 6455
imp 6451 6456
all 6457
spec 124 632 901
spec 6458 111 6459
spec 6445 6421 6460
mp 6367 6461 901
= 111 6421
imp 2351 3346
spec 109 111 901
spec 6464 6421 6465
= 1 6376
spec 3 111 901
refl 6421
law 6469
subst 6467 6421 111 6468 6470
mp 6463 6466 6471
mp 6439 6462 6472
mp 6404 6435 6473
mp 6380 6400 6474
mp 6374 6375 6475
mp 401 6370 6476
intro 6477
= 2346 126
imp 6479 83
all 6480
imp 6481 83
= 6363 292
imp 6483 83
all 6484
imp 6485 83
= 6414 3595
imp 6487 83
all 6488
imp 6489 83
+ 3595 1
= 6491 5
imp 6492 83
all 6493
imp 6494 83
imp 6495 6418
imp 6490 6496
spec 6458 327 6459
spec 6497 111 6498
= 632 327
= 3498 1
imp 6501 6418
spec 109 632 901
spec 6502 327 6503
= 1 292
refl 327
law 6506
subst 6505 327 632 901 6507
mp 6500 6504 6508
mp 6486 6499 6509
= 3944 126
imp 6511 83
all 6512
imp 6513 83
= 2346 2340
imp 6515 83
all 6516
imp 6517 83
= 6491 2363
imp 6519 83
all 6520
imp 6521 83
+ 2363 1
= 6523 5
imp 6524 83
all 6525
imp 6526 83
imp 6527 6495
imp 6522 6528
+ 3768 1
= 6530 17
imp 6531 83
all 6532
imp 6533 83
= 6530 5
imp 6535 83
all 6536
imp 6537 83
imp 107 6538
imp 6534 6539
all 6540
spec 124 327 901
spec 6541 325 6542
spec 6529 111 6543
= 3367 742
imp 6545 83
all 6546
imp 6547 83
= 6491 743
imp 6549 83
all 6550
imp 6551 83
imp 107 6552
imp 6548 6553
= 6092 1169
imp 6555 83
all 6556
imp 6557 83
+ 5807 1
= 6559 1170
imp 6560 83
all 6561
imp 6562 83
imp 107 6563
imp 6558 6564
all 6565
= 6147 111
imp 6567 83
all 6568
imp 6569 83
+ 5804 1
= 6571 147
imp 6572 83
all 6573
imp 6574 83
imp 107 6575
imp 6570 6576
all 6577
all 6578
spec 156 126 901
spec 6579 126 6580
spec 6566 1 6581
spec 6554 5 6582
spec 91 126 901
mp 3357 6583 6584
mp 203 6585 4953
mp 6518 6544 6586
= 325 111
= 2340 1
imp 6589 6527
spec 109 325 901
spec 6590 111 6591
mp 6588 6592 901
mp 6514 6587 6593
mp 6482 6510 6594
mp 6367 6478 6595
mp 6362 901 6596
intro 6597
= 745 126
imp 6599 83
all 6600
imp 6601 83
spec 6600 1 901
= 3160 3498
+ 1 743
= 6605 3638
= 743 126
imp 6606 6607
+ 1 5807
= 6609 13
= 5807 5
imp 6610 6611
all 6612
spec 46 294 901
spec 6613 111 6614
spec 6608 126 6615
= 744 1
+ 2340 294
+ 2363 743
= 6619 1
* 291 25
* 742 134
= 6622 1
= 6622 745
refl 6621
law 6625
subst 6624 25 5 901 6626
subst 6623 292 3498 901 6627
= 1 6622
* 742 112
+ 2363 745
= 6630 6631
* 1169 8
+ 1170 1172
= 6633 6634
all 6635
spec 74 291 901
spec 6636 17 6637
spec 6632 1 6638
subst 6629 6621 6618 6639 6626
subst 6620 6621 3498 6628 6640
= 744 6605
= 1 2363
refl 2340
law 6644
subst 6643 2340 126 901 6645
refl 3160
law 6647
subst 6642 126 2340 6646 6648
subst 6617 6618 3498 6641 6649
mp 6604 6616 6650
mp 6359 6603 6651
intro 6652
mp 6602 901 6653
intro 6654
gen 6655
mp 106 901 6656
intro 6657
dne 6658
mp 6362 901 6659
intro 6660
mp 199 6598 6661
intro 6662
dne 6663
mp 6362 901 6664
intro 6665
gen 6666
mp 6358 901 6667
intro 6668
dne 6669
mp 6324 901 6670
intro 6671
gen 6672
mp 255 901 6673
intro 6674
dne 6675
intro 6676
intro 6677
gen 6678
gen 6679
gen 6680
mp 269 6355 6681
intro 6682
spec 212 0 5098
mp 249 6684 901
mp 96 6685 3847
intro 6686
gen 6687
mp 251 6683 6688
intro 6689
spec 1266 1 901
= 857 1
subst 426 5 229 901 2984
* 1653 1
* 1653 5
= 6695 1
+ 55 55
* 51 5
+ 6698 6698
= 6699 1
+ 1 55
+ 5 6698
= 6702 8
spec 56 1 901
refl 6701
law 6705
subst 6703 55 1 6704 6706
+ 1 6698
= 6699 6708
refl 6697
law 6710
subst 6709 55 1 6704 6711
subst 6700 6701 229 6707 6712
= 6694 6697
* 5183 1
+ 55 59
= 6715 6716
all 6717
spec 80 51 901
spec 6718 51 6719
spec 6714 1 6720
subst 6696 6697 229 6713 6721
= 857 64
refl 235
law 6724
subst 6723 234 1653 1672 6725
subst 6692 6694 229 6722 6726
subst 6692 229 5 6693 6727
mp 236 6691 6728
intro 6729
mp 1268 901 6730
intro 6731
gen 6732
mp 232 901 6733
intro 6734
dne 6735
intro 6736
mp 240 901 6737
spec 868 1 901
= 1 857
subst 6740 235 5 901 6725
subst 563 235 229 6727 6741
mp 230 6739 6742
intro 6743
mp 870 901 6744
intro 6745
gen 6746
mp 238 901 6747
intro 6748
dne 6749
intro 6750
mp 241 6738 6751
intro 6752
gen 6753
mp 245 6690 6754
intro 6755
imp 1082 83
all 6757
imp 6758 83
spec 6757 1 901
intro 901
mp 219 901 6761
mp 116 901 901
intro 6763
dne 6764
intro 6765
mp 220 6762 6766
intro 6767
mp 223 6760 6768
intro 6769
mp 6759 901 6770
intro 6771
gen 6772
mp 202 4953 6773
intro 6774
dne 6775
mp 226 901 6776
intro 6777
= 2290 5
imp 203 6779
imp 107 2225
imp 6781 83
imp 6780 6782
imp 6783 83
spec 224 0 901
= 3507 1
spec 212 5 5098
mp 203 6787 901
mp 107 6788 901
subst 6786 1 5 6789 5231
intro 6790
mp 6780 901 6791
mp 6781 6792 2277
intro 6793
mp 6784 6785 6794
intro 6795
mp 226 901 6796
intro 6797
mp 199 6778 6798
intro 6799
dne 6800
gen 6801
gen 6802
mp 228 6756 6803
intro 6804
spec 3132 1 3133
spec 3191 5 6806
imp 564 3123
imp 120 6808
spec 209 5 901
spec 6809 1 6810
mp 107 6811 901
mp 186 6812 901
mp 185 6807 6813
mp 203 6814 901
mp 3216 3217 6815
intro 6816
dne 6817
intro 6818
intro 6819
gen 6820
gen 6821
mp 214 6805 6822
intro 6823
mp 191 5664 901
= 521 111
imp 6826 83
all 6827
imp 6828 83
spec 6827 1 901
+ 520 5
= 6831 1
= 1 132
refl 134
law 6834
subst 6833 134 17 901 6835
subst 402 17 134 6836 5074
= 6831 127
+ 51 3139
+ 111 192
+ 126 6
= 1 6841
= 6841 1
+ 111 352
+ 126 5183
= 6845 1
+ 51 112
+ 51 3347
= 6848 352
spec 3639 1 3640
refl 6847
law 6851
subst 6849 112 3139 6850 6852
+ 126 352
+ 51 127
= 6854 6855
+ 291 8
+ 5 3342
= 6857 6858
all 6859
spec 34 111 901
spec 6860 51 6861
spec 6856 1 6862
subst 6846 6847 6839 6853 6863
= 6841 127
refl 6840
law 6866
subst 6865 192 352 5239 6867
subst 6843 6844 6839 6864 6868
subst 6842 6840 6839 6869 6867
+ 51 111
+ 6871 1
+ 51 126
+ 6873 5
= 6874 1
+ 6873 1
= 6876 6855
+ 5183 1
+ 51 8
= 6878 6879
all 6880
spec 23 51 901
spec 6881 111 6882
spec 6877 1 6883
subst 6875 6847 6839 6853 6884
= 6831 13
= 520 1
spec 3639 51 3640
= 1 5162
= 5162 1
s 3015
s 3542
= 6892 192
refl 6891
law 6894
subst 6893 3015 111 3017 6895
addS 111 0
law 6897
subst 6890 6891 364 6896 6898
refl 5149
law 6900
subst 6889 5149 364 6899 6901
subst 6887 5149 6871 6888 6902
refl 542
law 6904
subst 6886 364 6871 6903 6905
subst 6832 6872 6839 6885 6906
subst 6832 6839 6840 6870 6907
subst 6838 192 5 5342 6908
subst 6832 134 17 6837 6909
mp 1698 6830 6910
intro 6911
mp 6829 901 6912
intro 6913
gen 6914
mp 195 6825 6915
intro 6916
dne 6917
mp 1701 901 6918
intro 6919
= 111 112
subst 6921 0 1 3411 3417
subst 3403 25 5 901 6922
mp 37 901 6923
intro 6924
dne 6925
mp 1701 901 6926
intro 6927
mp 191 6920 6928
intro 6929
dne 6930
mp 1701 901 6931
intro 6932
gen 6933
mp 106 901 6934
intro 6935
dne 6936
intro 6937
intro 6938
gen 6939
gen 6940
mp 210 6824 6941
intro 6942
imp 185 83
= 8 167
imp 6945 83
all 6946
imp 6947 83
imp 6944 6948
all 6949
imp 205 6950
all 6951
imp 96 83
imp 6953 249
all 6954
ind 205
mp 96 901 3847
intro 6957
dne 6958
intro 6959
gen 6960
mp 6955 6956 6961
= 25 364
imp 6963 83
all 6964
imp 6965 83
= 8 520
imp 6967 83
all 6968
imp 6969 83
spec 174 1 901
spec 173 17 6971
imp 3119 83
imp 6973 4399
spec 6974 1 901
imp 3119 4358
spec 174 17 901
spec 6976 1 6977
mp 120 6978 901
subst 1838 192 5 5342 6979
mp 1701 901 6980
intro 6981
mp 3252 6975 6982
mp 3088 6972 6983
subst 6970 192 5 5342 6984
mp 6966 901 6985
intro 6986
gen 6987
mp 195 6825 6988
intro 6989
dne 6990
mp 6948 901 6991
intro 6992
= 8 364
imp 6994 83
all 6995
imp 6996 83
spec 96 6 901
subst 6997 0 1 3411 6998
mp 6948 901 6999
intro 7000
mp 191 6993 7001
intro 7002
dne 7003
intro 7004
gen 7005
intro 7006
gen 7007
mp 6952 6962 7008
mp 206 6943 7009
intro 7010
= 192 0
imp 7012 83
= 6 192
imp 7014 83
all 7015
imp 7016 83
imp 7013 7017
imp 197 7018
all 7019
imp 2225 83
= 0 192
imp 7022 83
all 7023
imp 7024 83
imp 7021 7025
ind 197
mp 2225 901 2276
intro 7028
dne 7029
intro 7030
mp 7026 7027 7031
= 192 192
spec 7015 1 901
refl 192
law 7035
mp 7033 7034 7036
intro 7037
intro 7038
intro 7039
gen 7040
mp 7020 7032 7041
mp 198 7011 7042
intro 7043
mp 185 6807 901
spec 109 1 901
spec 108 5 7046
mp 457 7047 2985
mp 203 7045 7048
mp 3216 3217 7049
intro 7050
intro 7051
gen 7052
gen 7053
mp 189 7044 7054
intro 7055
nz 1
law 7057
+ 5 192
= 7059 3507
+ 1 6
= 7061 2290
= 6 0
imp 7062 7063
+ 1 167
= 7065 13
= 167 5
imp 7066 7067
all 7068
spec 46 192 901
spec 7069 0 7070
spec 7064 5 7071
+ 17 6
= 7073 1
+ 167 5
= 7075 1
subst 7076 5 3507 3513 901
+ 51 13
= 1 7075
+ 51 17
+ 7080 5
= 7081 1
+ 51 18
= 7083 352
refl 6879
law 7085
subst 7084 8 13 6346 7086
+ 7080 1
+ 51 25
= 7088 7089
spec 6881 5 6882
spec 7090 1 7091
subst 7082 6879 7078 7087 7092
= 7075 13
refl 7
law 7095
subst 7094 6 5183 5200 7096
subst 7076 6878 7078 7093 7097
subst 7079 7 7078 7098 7096
+ 5 352
+ 17 5183
= 7101 1
+ 17 352
= 7103 7089
+ 111 8
+ 5 112
= 7105 7106
all 7107
spec 34 5 901
spec 7108 51 7109
spec 7104 1 7110
subst 7102 6879 7078 7087 7111
= 7073 25
refl 7059
law 7114
subst 7113 192 352 5239 7115
subst 7074 7100 7078 7112 7116
subst 7074 7078 7 7099 7117
subst 7074 7 3507 7077 7118
mp 7060 7072 7119
mp 7012 7058 7120
mp 83 901 7121
intro 7122
gen 7123
mp 178 901 7124
intro 7125
dne 7126
intro 7127
gen 7128
mp 181 7056 7129
intro 7130
spec 4388 1 901
+ 364 5
= 7133 192
subst 426 5 25 1211 2984
= 7133 1
+ 51 42
s 25
s 134
= 1 7139
= 7139 1
+ 42 51
+ 659 51
= 7143 1
+ 1 7080
= 7100 6879
spec 34 1 901
spec 33 51 7147
spec 7146 17 7148
+ 1 5125
+ 5 5149
= 7151 8
spec 3140 51 3141
refl 7150
law 7154
subst 7152 5125 7080 7153 7155
= 3218 7106
spec 23 1 901
spec 22 17 7158
spec 7157 51 7159
subst 7144 7150 7145 7156 7160
subst 7144 7145 7137 7149 7161
s 42
= 1 7143
+ 42 0
s 7165
+ 659 0
s 7167
= 7168 192
add0 42
law 7170
refl 7166
law 7172
subst 7169 7165 42 7171 7173
addS 42 0
law 7175
subst 7144 7166 7163 7174 7176
refl 7142
law 7178
subst 7164 7142 7163 7177 7179
= 7139 192
refl 7138
law 7182
subst 7181 25 42 3142 7183
subst 7141 7163 7142 7180 7184
subst 7141 7142 7137 7162 7185
subst 7140 7138 7137 7186 7183
+ 6871 5
= 7188 1
+ 51 134
= 7190 352
refl 7089
law 7192
subst 7191 25 42 3142 7193
= 6872 6847
spec 6881 17 6882
spec 7195 1 7196
subst 7189 7089 7137 7194 7197
= 7133 13
= 364 1
= 1 5149
= 5149 1
= 6891 192
refl 5189
law 7204
subst 7203 3004 17 3006 7205
addS 17 0
law 7207
subst 7202 5189 167 7206 7208
refl 5125
law 7210
subst 7201 5125 167 7209 7211
subst 7200 5125 7080 7153 7212
refl 168
law 7214
subst 7199 167 7080 7213 7215
subst 7136 7088 7137 7198 7216
subst 7136 7137 7138 7187 7217
subst 7134 25 5 7135 7218
mp 169 7132 7219
intro 7220
mp 4390 901 7221
intro 7222
gen 7223
mp 106 901 7224
intro 7225
dne 7226
intro 7227
gen 7228
gen 7229
mp 175 7131 7230
intro 7231
spec 129 1 901
+ 112 5
= 7234 18
= 3647 112
= 3347 111
imp 7236 7237
= 3358 8
= 1151 5
imp 7239 7240
all 7241
spec 40 112 901
spec 7242 17 7243
spec 7238 5 7244
+ 3347 17
= 7246 1
+ 1 659
+ 132 5
= 1 7249
= 7249 1
+ 611 5
= 7252 1
+ 5 3139
spec 7108 1 7109
spec 32 111 7255
+ 17 3347
= 7257 25
refl 7106
law 7259
subst 7258 112 3139 6850 7260
+ 17 127
= 3227 7262
= 158 7105
all 7264
spec 23 5 901
spec 7265 111 7266
spec 7263 1 7267
subst 7253 7106 7254 7261 7268
subst 7253 7254 7248 7256 7269
= 7249 13
refl 158
law 7272
subst 7271 134 659 6182 7273
subst 7251 3218 7248 7270 7274
subst 7250 158 7248 7275 7273
+ 3139 5
+ 3093 17
= 7278 1
+ 1 134
+ 5 132
= 7281 8
refl 7280
law 7283
subst 7282 134 659 6182 7284
+ 3093 1
= 7286 3627
spec 22 111 7158
spec 7287 5 7288
subst 7279 7280 7248 7285 7289
= 7246 42
refl 7234
law 7292
subst 7291 112 3139 6850 7293
subst 7247 7277 7248 7290 7294
subst 7247 7248 158 7276 7295
subst 7247 158 18 901 7296
mp 7235 7245 7297
mp 113 7233 7298
intro 7299
mp 131 901 7300
intro 7301
gen 7302
mp 161 901 7303
intro 7304
dne 7305
intro 7306
gen 7307
gen 7308
gen 7309
mp 166 7232 7310
intro 7311
* 291 111
+ 7313 1
= 7314 145
imp 7315 83
all 7316
imp 7317 83
* 742 126
+ 7319 1
= 7320 7313
imp 7321 83
all 7322
imp 7323 83
* 5 111
+ 7325 327
+ 7313 7326
= 7327 145
spec 7322 7326 901
* 17 126
+ 7330 64
+ 7319 7331
= 7332 4111
= 1 3372
refl 3359
law 7335
subst 7334 3359 126 901 7336
subst 1791 126 3359 7337 4518
* 3372 5
+ 7330 7339
+ 7319 7340
* 3372 1
= 7341 7342
= 1 3347
refl 112
law 7345
subst 7344 112 17 901 7346
subst 402 17 112 7347 5074
= 7341 1
* 111 291
+ 7325 7350
+ 3611 7351
+ 64 7352
* 3359 112
* 3372 3347
= 1 7355
= 7355 1
* 3100 3139
+ 17 742
* 7359 3093
= 7360 1
+ 64 7325
+ 3611 7350
+ 7362 7363
* 5 17
+ 7365 7330
* 126 742
+ 3617 7367
+ 7366 7368
= 7369 1
+ 7325 7363
+ 64 7371
+ 7330 7368
+ 7365 7373
+ 7365 1
= 7374 7375
+ 7330 3622
+ 7330 1
+ 3617 7378
= 7377 7379
+ 7350 8
+ 7350 1
+ 5 7382
= 7381 7383
all 7384
spec 34 7325 901
spec 7385 3611 7386
spec 7380 7350 7387
refl 7372
law 7389
subst 7376 7371 7352 7388 7390
+ 7366 1
+ 7365 7378
= 7392 7393
* 17 111
+ 7395 5
+ 7396 1
+ 7395 8
= 7397 7398
all 7399
spec 23 64 901
spec 7400 7325 7401
spec 7394 7363 7402
subst 7370 7372 7353 7391 7403
* 5 3139
* 291 3139
+ 7405 7406
* 17 3093
* 742 3093
+ 7408 7409
= 7410 1
+ 7362 7406
+ 7366 7409
= 7413 7392
= 7409 1
+ 294 7313
+ 743 7319
= 7417 1
+ 3611 7313
+ 3617 7319
= 7420 3622
spec 3657 111 3658
refl 7419
law 7423
subst 7421 7313 7350 7422 7424
+ 1 7319
= 7417 7426
refl 7416
law 7428
subst 7427 294 3611 3659 7429
subst 7418 7419 7363 7425 7430
* 742 8
+ 743 745
= 7432 7433
spec 6636 1 6637
spec 7434 111 7435
subst 7415 7416 7363 7431 7436
refl 7412
law 7438
subst 7414 7406 7363 7437 7439
+ 1 7409
= 7410 7441
= 7408 1
+ 59 7325
+ 69 7330
+ 1 7330
= 7445 7446
= 70 4107
spec 66 5 901
spec 7448 1 7449
refl 7444
law 7451
subst 7447 59 64 7450 7452
* 111 8
+ 147 252
= 7454 7455
all 7456
spec 74 5 901
spec 7457 1 7458
spec 72 111 7459
subst 7443 7444 7362 7453 7460
refl 7407
law 7462
subst 7442 7405 7362 7461 7463
subst 7411 7412 7364 7440 7464
* 7359 1
+ 70 745
= 7466 7467
* 134 1
+ 252 59
= 7469 7470
all 7471
spec 80 5 901
spec 7472 291 7473
spec 7468 3139 7474
subst 7361 7407 7364 7465 7475
subst 7361 7364 7353 7404 7476
* 3100 112
* 7359 3347
= 7479 7466
refl 7478
law 7481
subst 7480 112 3139 6850 7482
* 1 3347
= 7355 7484
spec 5962 5 5963
refl 7354
law 7487
subst 7485 3359 3100 7486 7488
subst 7357 7478 7358 7483 7489
subst 7357 7358 7353 7477 7490
subst 7356 7354 7353 7491 7488
+ 3611 7325
+ 64 7493
+ 7350 7494
+ 3617 7330
+ 7365 7496
+ 7367 7497
= 7498 1
+ 7350 7493
+ 64 7500
+ 7367 7496
+ 7365 7502
= 7503 7375
= 7502 1
+ 7350 7325
+ 3611 7506
+ 7367 7330
+ 3617 7508
= 7509 3622
+ 7367 1
+ 1 7367
= 7511 7512
spec 15 7350 901
spec 7513 7325 7514
refl 7507
law 7516
subst 7510 7506 7351 7515 7517
+ 7367 3622
+ 3617 7511
= 7519 7520
* 291 1169
+ 7522 8
+ 7522 1
+ 5 7524
= 7523 7525
all 7526
spec 34 7350 901
spec 7527 3611 7528
spec 7521 7325 7529
subst 7505 7507 7352 7518 7530
refl 7501
law 7532
subst 7504 7500 7352 7531 7533
+ 7367 7375
+ 7365 7511
= 7535 7536
spec 7527 64 7528
spec 7537 7493 7538
subst 7499 7501 7353 7534 7539
* 3359 1
+ 7325 7541
+ 7350 7542
+ 7367 7340
= 7544 7511
= 7340 1
+ 64 3611
+ 7325 7547
+ 7365 3617
+ 7330 7549
= 7550 1
+ 7325 3611
+ 64 7552
+ 7330 3617
+ 7365 7554
= 7555 7375
= 7378 7446
spec 15 7325 901
spec 7557 3611 7558
refl 7553
law 7560
subst 7556 7552 7493 7559 7561
+ 7330 7375
= 7563 7393
spec 7385 64 7386
spec 7564 3611 7565
subst 7551 7553 7494 7562 7566
= 7340 7378
= 7339 1
* 3100 1
* 7359 5
= 7571 1
+ 59 294
+ 69 743
= 7574 1
+ 64 294
+ 7365 743
= 7577 7375
refl 7576
law 7579
subst 7578 294 3611 3659 7580
= 7574 6605
refl 7573
law 7583
subst 7582 59 64 7450 7584
subst 7575 7576 7547 7581 7585
spec 7468 1 7474
subst 7572 7573 7547 7586 7587
= 7339 64
refl 7541
law 7590
subst 7589 3359 3100 7486 7591
subst 7569 7570 7547 7588 7592
refl 7542
law 7594
subst 7568 7541 7547 7593 7595
subst 7546 7548 7494 7567 7596
refl 7543
law 7598
subst 7545 7542 7494 7597 7599
+ 1 7340
= 7341 7601
+ 7313 7542
refl 7603
law 7604
subst 7602 7313 7350 7422 7605
subst 7349 7543 7495 7600 7606
subst 7349 7495 7353 7540 7607
subst 7349 7353 7354 7492 7608
subst 7343 112 17 7348 7609
subst 7333 3359 126 7338 7610
mp 7328 7329 7611
intro 7612
mp 7324 901 7613
intro 7614
gen 7615
mp 115 901 7616
intro 7617
dne 7618
mp 7318 901 7619
intro 7620
gen 7621
mp 130 901 7622
intro 7623
dne 7624
intro 7625
intro 7626
gen 7627
gen 7628
gen 7629
gen 7630
mp 157 7312 7631
intro 7632
+ 291 111
+ 7634 1
= 7635 132
imp 7636 83
all 7637
imp 7638 83
+ 742 126
+ 7640 1
= 7641 7634
imp 7642 83
all 7643
imp 7644 83
+ 7634 8
= 7646 132
spec 7643 8 901
+ 7640 18
= 7649 3139
= 7649 3373
= 7649 1
+ 5 3575
+ 1 7653
+ 3359 112
+ 3372 3347
= 1 7656
= 7656 1
+ 3100 3139
+ 7359 3093
= 7660 1
+ 1 3575
+ 5 7662
spec 32 3575 7255
+ 291 3139
+ 5 7665
+ 742 3093
+ 17 7667
= 7668 25
= 7667 1
+ 1 7634
+ 5 7640
= 7672 8
spec 5962 111 5963
refl 7671
law 7675
subst 7673 7634 3575 7674 7676
+ 1169 8
+ 5 6092
= 7678 7679
all 7680
spec 34 291 901
spec 7681 1 7682
spec 5850 111 7683
subst 7670 7671 7662 7677 7684
refl 7666
law 7686
subst 7669 7665 7662 7685 7687
+ 7359 1
+ 17 3367
= 7689 7690
spec 7265 291 7266
spec 7691 3139 7692
subst 7661 7666 7663 7688 7693
subst 7661 7663 7654 7664 7694
+ 3100 112
+ 7359 3347
= 7697 7689
refl 7696
law 7699
subst 7698 112 3139 6850 7700
+ 1 3347
= 7656 7702
refl 7655
law 7704
subst 7703 3359 3100 7486 7705
subst 7658 7696 7659 7701 7706
subst 7658 7659 7654 7695 7707
subst 7657 7655 7654 7708 7705
+ 3575 13
+ 3585 3189
= 7711 1
+ 1 3100
+ 111 7713
+ 5 7359
+ 126 7715
= 7716 1
+ 111 3100
+ 1 7718
+ 126 7359
+ 5 7720
= 7721 8
+ 126 25
= 7723 7262
spec 6860 5 6861
spec 7724 291 7725
refl 7719
law 7727
subst 7722 7718 7653 7726 7728
spec 6860 1 6861
spec 3628 3100 7730
subst 7717 7719 7654 7729 7731
+ 291 13
+ 111 7733
+ 742 3189
+ 126 7735
= 7736 127
= 7735 1
+ 1 3359
+ 5 3372
= 7740 8
refl 7739
law 7742
subst 7741 3359 3100 7486 7743
spec 5850 5 7683
subst 7738 7739 7713 7744 7745
refl 7734
law 7747
subst 7737 7733 7713 7746 7748
+ 3585 1
+ 126 3367
= 7750 7751
= 6391 6857
all 7753
spec 23 111 901
spec 7754 291 7755
spec 7752 13 7756
subst 7712 7734 7714 7749 7757
subst 7712 7714 7654 7732 7758
+ 3575 8
+ 3585 18
= 7761 7750
refl 7760
law 7763
subst 7762 8 13 6346 7764
+ 1 18
= 7649 7766
refl 7646
law 7768
subst 7767 7634 3575 7674 7769
subst 7652 7760 7710 7765 7770
subst 7652 7710 7654 7759 7771
subst 7652 7654 7655 7709 7772
subst 7651 112 17 7348 7773
subst 7650 3359 126 7338 7774
mp 7647 7648 7775
intro 7776
mp 7645 901 7777
intro 7778
gen 7779
mp 115 901 7780
intro 7781
dne 7782
mp 7639 901 7783
intro 7784
gen 7785
mp 130 901 7786
intro 7787
dne 7788
intro 7789
intro 7790
gen 7791
gen 7792
gen 7793
gen 7794
mp 144 7633 7795
intro 7796
= 3626 17
spec 3941 8 901
+ 291 18
= 7800 1
= 7800 13
= 1 1151
refl 3347
law 7804
subst 7803 3347 111 901 7805
refl 111
law 7807
subst 1396 111 3347 7806 7808
+ 1 3093
+ 1151 5
= 1 7811
= 7811 1
+ 3239 5
= 7814 1
+ 5 3638
spec 32 126 7255
+ 17 3359
= 7818 25
spec 3697 1 3698
refl 3627
law 7821
subst 7819 127 3638 7820 7822
+ 17 3342
= 3240 7824
spec 7265 126 7266
spec 7825 1 7826
subst 7815 3627 7816 7823 7827
subst 7815 7816 7810 7817 7828
= 7811 13
spec 3697 5 3698
refl 3647
law 7832
subst 7830 3347 3093 7831 7833
subst 7813 7286 7810 7829 7834
subst 7812 3647 7810 7835 7833
+ 126 13
+ 291 3189
= 7838 1
+ 5 1151
= 7840 8
refl 7702
law 7842
subst 7841 3347 3093 7831 7843
spec 5851 1 5852
spec 6859 5 7845
subst 7839 7702 7810 7844 7846
= 7800 3342
refl 3626
law 7849
subst 7848 8 13 6346 7850
subst 7801 7837 7810 7847 7851
subst 7801 7810 3647 7836 7852
subst 7802 3347 111 7809 7853
subst 7801 112 17 7348 7854
mp 7798 7799 7855
intro 7856
mp 3943 901 7857
intro 7858
gen 7859
mp 115 901 7860
intro 7861
dne 7862
mp 911 901 7863
intro 7864
gen 7865
mp 115 901 7866
intro 7867
dne 7868
intro 7869
intro 7870
gen 7871
gen 7872
gen 7873
mp 125 7797 7874
intro 7875
spec 105 0 901
= 3004 1
subst 7878 5 1 901 3510
mp 6786 7877 7879
intro 7880
intro 7881
gen 7882
gen 7883
mp 110 7876 7884
intro 7885
= 5161 192
spec 99 51 901
= 1 6
subst 7889 192 352 5239 7036
subst 5227 352 192 7890 5223
mp 7887 7888 7891
intro 7892
gen 7893
mp 102 7886 7894
intro 7895
spec 94 1 901
mp 3 7897 4190
intro 7898
gen 7899
mp 97 7896 7900
intro 7901
= 2290 1
spec 89 0 901
mp 7903 7904 5231
intro 7905
gen 7906
mp 92 7902 7907
intro 7908
* 1 0
= 7910 0
spec 84 0 901
mul0 1
law 7913
mp 7911 7912 7914
intro 7915
gen 7916
mp 87 7909 7917
intro 7918
* 632 5
= 7920 1
* 1 18
* 5 632
= 7923 1
+ 4107 64
+ 7325 7365
= 7926 1
+ 70 64
+ 147 7365
= 7929 3810
spec 66 1 901
spec 65 5 7931
refl 7928
law 7933
subst 7930 64 59 7932 7934
+ 1 7365
= 7926 7936
spec 65 17 7931
refl 7925
law 7939
subst 7937 4107 70 7938 7940
subst 7927 7928 77 7935 7941
* 5 112
+ 7325 59
= 7943 7944
spec 74 1 901
spec 73 17 7946
spec 7945 5 7947
subst 7924 7925 77 7942 7948
* 632 1
* 1 632
= 7950 7951
spec 66 18 901
spec 7952 1 7953
subst 7921 7922 77 7949 7954
gen 7955
gen 7956
gen 7957
mp 81 7919 7958
intro 7959
* 17 7059
* 17 192
+ 69 7962
= 7961 7963
imp 72 7964
all 7965
* 5 2290
+ 59 2280
= 7967 7968
ind 72
* 17 3507
= 7971 1
= 69 1
+ 59 0
+ 69 0
= 7975 387
= 1 2284
refl 2280
law 7978
subst 7977 2280 0 2293 7979
refl 7974
law 7981
subst 7976 0 2280 7980 7982
= 1 7975
add0 59
law 7985
subst 7984 7974 59 7986 7982
subst 7973 7974 7968 7983 7987
= 7971 70
refl 7967
law 7990
subst 7989 2290 1 5231 7991
subst 7972 59 7968 7988 7992
mp 7969 7970 7993
* 111 7073
= 7995 1
* 17 9
s 18
* 111 7998
= 7999 1
+ 68 17
* 111 18
+ 8002 111
= 8003 1
+ 71 17
+ 489 147
+ 8006 111
= 8007 1
+ 70 17
+ 69 8009
+ 147 111
+ 489 8011
= 8012 490
* 111 6
= 1 8014
mulS 17 1
law 8016
refl 7962
law 8018
subst 8015 7962 8009 8017 8019
refl 8010
law 8021
subst 8013 8009 7962 8020 8022
+ 8006 1
+ 489 3810
= 8024 8025
+ 4236 1
+ 547 8
= 8027 8028
all 8029
spec 23 69 901
spec 8030 70 8031
spec 8026 17 8032
subst 8008 8010 7963 8023 8033
= 8003 3139
refl 8001
law 8036
subst 8035 68 71 901 8037
subst 8004 8005 7963 8034 8038
mulS 17 8
law 8040
subst 8000 8001 7963 8039 8041
= 7995 252
addS 5 1
law 8044
refl 7961
law 8046
subst 8043 7059 9 8045 8047
subst 7996 7997 7963 8042 8048
intro 8049
gen 8050
mp 7966 7994 8051
gen 8052
gen 8053
mp 75 7960 8054
intro 8055
* 5 192
* 192 5
= 8057 8058
imp 65 8059
all 8060
= 7910 48
ind 65
= 2280 1
= 1 689
refl 48
law 8066
subst 8065 48 0 3008 8067
subst 8064 0 48 8068 7914
mp 8062 8063 8069
* 17 6
= 8071 1
+ 59 5
+ 69 17
= 8074 1
+ 64 5
* 6 17
= 1 8077
spec 62 1 901
spec 61 5 8079
refl 8058
law 8081
subst 8078 8058 8076 8080 8082
= 8074 42
refl 8073
law 8085
subst 8084 59 64 901 8086
subst 8075 8076 8058 8083 8087
mulS 5 1
law 8089
subst 8072 8073 8058 8088 8090
intro 8091
gen 8092
mp 8061 8070 8093
gen 8094
mp 67 8056 8095
intro 8096
* 6 192
+ 8057 192
= 8098 8099
imp 61 8100
all 8101
+ 7910 0
= 5480 8103
ind 61
= 5484 1
= 1 2281
add0 7910
law 8108
refl 8103
law 8110
subst 8107 8103 7910 8109 8111
= 1 2280
refl 7910
law 8114
subst 8113 7910 0 7914 8115
subst 1593 7910 8103 8112 8116
subst 8106 0 8103 8117 5488
mp 8104 8105 8118
* 167 6
= 8120 1
+ 4407 167
= 8122 1
+ 60 6
+ 69 5
+ 8125 167
= 8126 1
+ 60 5
s 8128
+ 8125 17
s 8130
= 8131 1
+ 8073 1
s 8133
+ 8074 5
s 8135
= 8136 1
+ 8073 192
+ 8074 6
= 8139 7061
= 1 8071
refl 8057
law 8142
subst 8141 8057 8073 8090 8143
refl 8138
law 8145
subst 8140 8073 8057 8144 8146
= 1 8139
addS 8073 1
law 8149
subst 8148 8138 8134 8150 8146
subst 8137 8138 8099 8147 8151
= 8131 192
+ 8125 1
+ 387 5
= 8154 8155
+ 4188 1
+ 490 5
= 8157 8158
all 8159
spec 29 59 901
spec 8160 1 8161
spec 8156 5 8162
refl 8129
law 8164
subst 8153 8128 8133 8163 8165
subst 8132 8134 8099 8152 8166
addS 60 5
law 8168
subst 8127 8129 8099 8167 8169
= 8122 7065
subst 8171 58 60 901 5615
subst 8123 8124 8099 8170 8172
mulS 6 1
law 8174
subst 8121 5613 8099 8173 8175
intro 8176
gen 8177
mp 8102 8119 8178
gen 8179
mp 63 8097 8180
intro 8181
* 51 192
= 8183 192
imp 56 8184
all 8185
* 51 0
= 8187 0
ind 56
mul0 51
law 8190
mp 8188 8189 8191
* 51 6
= 8193 1
+ 55 51
+ 6698 51
= 8196 1
+ 55 0
s 8198
+ 6698 0
s 8200
= 8201 1
s 55
s 6698
= 8204 192
refl 8203
law 8206
subst 8205 55 1 901 8207
= 8201 192
add0 55
law 8210
refl 8199
law 8212
subst 8209 8198 55 8211 8213
subst 8202 8203 192 8208 8214
addS 55 0
law 8216
subst 8197 8199 192 8215 8217
mulS 51 1
law 8219
subst 8194 8195 192 8218 8220
intro 8221
gen 8222
mp 8186 8192 8223
mp 57 8182 8224
intro 8225
= 3909 1
+ 7910 1
+ 2280 5
= 8229 1
= 8229 13
refl 8228
law 8232
subst 8231 7910 0 7914 8233
subst 8230 2 1 4190 8234
mulS 1 0
law 8236
subst 8227 8228 1 8235 8237
gen 8238
mp 54 8226 8239
intro 8240
* 0 192
= 8242 0
imp 49 8243
all 8244
* 0 0
= 8246 0
ind 49
mul0 0
law 8249
mp 8247 8248 8250
* 0 6
= 8252 1
+ 48 0
+ 689 0
= 8255 1
add0 48
law 8257
subst 8256 48 0 901 8258
mulS 0 1
law 8260
subst 8253 8254 0 8259 8261
intro 8262
gen 8263
mp 8245 8251 8264
mp 50 8241 8265
intro 8266
= 112 25
imp 8268 2321
= 127 8
imp 8270 2400
all 8271
spec 40 17 901
spec 8272 5 8273
spec 8269 1 8274
= 659 1
spec 14 5 5222
subst 8276 13 8 8277 901
subst 3396 42 8 8278 3142
mp 36 8275 8279
intro 8280
gen 8281
gen 8282
gen 8283
mp 47 8267 8284
intro 8285
+ 17 192
= 8287 7059
imp 8288 37
imp 38 8289
all 8290
= 3507 2290
imp 8292 103
ind 38
subst 7878 2290 1 5231 901
subst 563 3507 1 8295 3513
intro 8296
mp 8293 8294 8297
= 7138 9
inj 25 8
law 8300
+ 111 6
= 8302 1
subst 8303 7059 9 8045 901
= 1 8302
addS 17 1
law 8306
refl 8287
law 8308
subst 8305 8287 7138 8307 8309
subst 7141 8287 9 8304 8310
mp 8299 8301 8311
mp 36 901 8312
intro 8313
intro 8314
gen 8315
mp 8291 8298 8316
gen 8317
gen 8318
mp 41 8286 8319
intro 8320
+ 111 18
= 8322 1
+ 632 5
= 8324 1
+ 3189 1
+ 17 112
= 649 8327
spec 7265 17 7266
spec 8328 1 8329
= 8324 13
refl 19
law 8332
subst 8331 18 3189 3199 8333
subst 8325 8326 31 8330 8334
= 1 8324
+ 632 1
+ 111 25
= 8337 8338
spec 3649 5 3650
spec 8339 1 8340
subst 8336 19 20 8341 8333
subst 8323 19 31 8335 8342
gen 8343
gen 8344
gen 8345
mp 35 8321 8346
intro 8347
+ 17 13
+ 134 17
= 1 8350
spec 3649 1 3650
spec 7264 5 8352
refl 26
law 8354
subst 8351 26 8349 8353 8355
= 8322 112
refl 20
law 8358
subst 8357 8 13 6346 8359
subst 8323 8349 26 8356 8360
subst 8325 20 26 8361 8341
gen 8362
gen 8363
gen 8364
mp 30 8348 8365
intro 8366
+ 18 192
+ 17 7059
= 8368 8369
imp 21 8370
all 8371
+ 8 0
+ 5 2290
= 8373 8374
ind 21
+ 18 0
= 8377 1
= 18 25
= 1 3507
refl 2290
law 8381
subst 8380 2290 1 5231 8382
subst 8379 1 2290 8383 3515
add0 8
law 8385
subst 8378 8 8374 8384 8386
mp 8375 8376 8387
+ 632 6
= 8389 1
s 19
s 8324
= 8392 1
s 20
s 8322
= 8395 1
+ 17 9
+ 111 7998
= 8398 112
= 1 7073
subst 8400 7059 9 8045 7115
refl 8397
law 8402
subst 8399 9 7059 8401 8403
= 1 8398
addS 17 8
law 8406
subst 8405 8397 8394 8407 8403
subst 8396 8397 8369 8404 8408
= 8392 192
refl 8391
law 8411
subst 8410 19 20 901 8412
subst 8393 8394 8369 8409 8413
addS 18 1
law 8415
subst 8390 8391 8369 8414 8416
intro 8417
gen 8418
mp 8372 8388 8419
gen 8420
gen 8421
mp 24 8367 8422
intro 8423
+ 192 5
= 7059 8425
imp 14 8426
all 8427
= 2290 2
ind 14
= 1 6381
refl 2
law 8432
subst 8431 2 1 4190 8433
subst 6786 1 2 8434 5231
mp 8429 8430 8435
= 7998 1
s 13
+ 6 17
= 1 8439
spec 11 1 901
spec 10 5 8441
refl 8425
law 8443
subst 8440 8425 8438 8442 8444
= 7998 192
refl 9
law 8447
subst 8446 8 13 901 8448
subst 8437 8438 8425 8445 8449
subst 7074 9 8425 8450 8045
intro 8451
gen 8452
mp 8428 8436 8453
gen 8454
mp 16 8424 8455
intro 8456
+ 6 192
s 7059
= 8458 8459
imp 10 8460
all 8461
+ 192 0
= 8463 5228
ind 10
+ 6 0
= 8466 1
subst 7014 1 2290 8383 7036
add0 192
law 8469
subst 8467 192 5228 8468 8470
mp 8464 8465 8471
+ 167 6
= 8473 1
s 7
s 7075
= 8476 1
s 9
s 7998
= 8479 192
refl 8478
law 8481
subst 8480 9 7059 8401 8482
= 8476 192
refl 8475
law 8485
subst 8484 7 9 901 8486
subst 8477 8478 8459 8483 8487
addS 6 1
law 8489
subst 8474 8475 8459 8488 8490
intro 8491
gen 8492
mp 8462 8472 8493
gen 8494
mp 12 8457 8495
intro 8496
+ 0 192
= 8498 192
imp 3 8499
all 8500
= 2287 0
ind 3
mp 8502 8503 2289
+ 0 6
= 8505 1
s 2
s 6381
= 8508 192
refl 8507
law 8510
subst 8509 2 1 901 8511
addS 0 1
law 8513
subst 8506 8507 192 8512 8514
intro 8515
gen 8516
mp 8501 8504 8517
mp 4 8497 8518"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))) → (((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (n3 + n3))))) → (((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2)))))) ∧ ((((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) :=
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
