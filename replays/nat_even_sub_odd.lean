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
+ 1 1
= 3 9
imp 10 5
all 11
imp 12 5
z
s 14
s 15
* 16 1
+ 17 15
= 0 18
imp 19 5
all 20
imp 21 5
+ 3 1
v n3
= 23 24
imp 25 5
all 26
imp 27 5
imp 28 4
+ 24 1
= 30 3
imp 31 5
all 32
imp 33 5
= 1 14
imp 34 35
imp 36 5
imp 29 37
imp 38 5
imp 39 22
all 40
imp 22 41
imp 13 42
imp 8 43
all 44
all 45"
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
= 17 383
imp 869 83
all 870
imp 871 83
imp 872 387
imp 387 872
imp 874 83
imp 873 875
imp 876 83
imp 877 83
= 17 858
imp 879 83
all 880
imp 881 83
imp 882 387
imp 387 882
imp 884 83
imp 883 885
imp 886 83
imp 878 887
imp 887 878
imp 889 83
imp 888 890
imp 891 83
all 892
all 893
= 25 111
imp 895 83
all 896
imp 897 83
imp 898 200
imp 116 190
imp 900 83
imp 899 901
imp 902 83
imp 903 83
all 904
imp 905 83
all 906
all 907
+ 111 843
+ 17 365
= 909 910
imp 911 83
all 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 917 877
imp 877 917
imp 919 83
imp 918 920
imp 921 83
all 922
all 923
= 444 5
imp 925 83
all 926
imp 927 83
imp 582 928
imp 928 582
imp 930 83
imp 929 931
imp 932 83
imp 104 933
all 934
all 935
all 936
all 937
imp 903 387
all 939
imp 940 877
imp 877 940
imp 942 83
imp 941 943
imp 944 83
imp 203 945
all 946
all 947
= 112 126
imp 949 83
all 950
imp 951 83
= 18 111
imp 952 953
imp 131 265
imp 955 83
imp 954 956
imp 957 83
imp 952 895
imp 131 190
imp 960 83
imp 959 961
imp 962 83
imp 963 103
imp 958 964
all 965
all 966
all 967
all 968
imp 903 862
all 970
imp 971 887
imp 887 971
imp 973 83
imp 972 974
imp 975 83
imp 203 976
all 977
all 978
imp 862 83
imp 980 387
imp 387 980
imp 982 83
imp 981 983
imp 984 83
all 985
imp 862 872
imp 872 862
imp 988 83
imp 987 989
imp 990 83
imp 971 991
imp 991 971
imp 993 83
imp 992 994
imp 995 83
imp 203 996
all 997
all 998
= 8 111
imp 1000 83
all 1001
imp 1002 83
= 25 126
imp 1004 83
all 1005
imp 1006 83
imp 1007 1000
= 127 17
imp 1009 83
all 1010
imp 1011 83
imp 1012 190
imp 1013 83
imp 1008 1014
imp 1015 83
imp 1016 862
all 1017
= 111 383
imp 1019 83
all 1020
imp 1021 83
imp 862 1022
imp 1022 862
imp 1024 83
imp 1023 1025
imp 1026 83
imp 1018 1027
imp 1027 1018
imp 1029 83
imp 1028 1030
imp 1031 83
imp 1003 1032
hyp
spec 998 5 1034
spec 1033 1 1035
mp 203 1036 1034
mp 993 1034 1034
intro 1038
intro 1039
mp 995 1037 1040
intro 1041
dne 1042
intro 1034
mp 987 1034 1044
mp 988 1045 1044
intro 1046
mp 991 1043 1047
intro 1048
intro 1049
intro 1050
gen 1051
gen 1052
intro 1053
imp 882 83
imp 1055 872
imp 872 1055
imp 1057 83
imp 1056 1058
spec 985 5 1034
mp 1056 1034 1034
intro 1061
intro 1062
mp 1059 1060 1063
intro 1064
dne 1065
spec 867 1 1034
mp 864 1034 1034
intro 1068
intro 1069
mp 866 1067 1070
intro 1071
dne 1072
mp 862 1073 1034
mp 972 1034 1034
intro 1075
intro 1076
mp 975 1034 1077
intro 1078
dne 1079
mp 971 1080 1034
mp 883 1034 1034
intro 1082
intro 1083
mp 886 1081 1084
intro 1085
dne 1086
mp 882 1087 1034
mp 387 1074 1088
intro 1089
mp 1055 1066 1090
intro 1091
mp 987 1034 1092
mp 863 1034 1034
intro 1094
intro 1095
mp 866 1067 1096
intro 1097
dne 1098
imp 872 83
imp 1100 882
imp 882 1100
imp 1102 83
imp 1101 1103
spec 867 5 1034
mp 1102 1034 1034
intro 1106
intro 1107
mp 1104 1105 1108
intro 1109
dne 1110
mp 882 1111 1034
mp 872 1112 1034
intro 1113
mp 884 1034 1034
intro 1115
intro 1116
mp 886 1081 1117
intro 1118
dne 1119
mp 387 1120 1034
mp 882 1114 1121
intro 1122
mp 834 1099 1123
intro 1124
mp 988 1093 1125
intro 1126
intro 1127
mp 992 1034 1128
mp 973 1034 1034
intro 1130
intro 1131
mp 975 1034 1132
intro 1133
dne 1134
spec 985 1 1034
mp 981 1034 1034
intro 1137
intro 1138
mp 984 1136 1139
intro 1140
dne 1141
mp 987 1034 1034
intro 1143
intro 1144
mp 990 1034 1145
intro 1146
dne 1147
mp 862 1148 1034
mp 872 1112 1149
intro 1150
mp 980 1142 1151
intro 1152
mp 883 1034 1153
mp 1101 1034 1034
intro 1155
intro 1156
mp 1104 1105 1157
intro 1158
dne 1159
mp 387 1074 1034
intro 1161
mp 988 1034 1034
intro 1163
intro 1164
mp 990 1034 1165
intro 1166
dne 1167
mp 872 1168 1034
mp 862 1162 1169
intro 1170
mp 1100 1160 1171
intro 1172
mp 884 1154 1173
intro 1174
mp 887 1135 1175
intro 1176
mp 993 1129 1177
intro 1178
intro 1179
= 111 858
imp 1181 83
all 1182
imp 1183 83
imp 1184 387
imp 387 1184
imp 1186 83
imp 1185 1187
imp 1188 83
imp 1018 1189
imp 1189 1018
imp 1191 83
imp 1190 1192
imp 1193 83
imp 1003 1194
spec 978 5 1034
spec 1195 1 1196
mp 203 1197 1034
mp 976 1180 1198
intro 1199
gen 1200
gen 1201
mp 999 1054 1202
intro 1203
mp 834 1099 1034
mp 862 1034 1205
intro 1206
dne 1207
intro 1208
mp 981 1034 1209
intro 1162
mp 982 1210 1211
intro 1212
gen 1213
mp 986 1204 1214
intro 1215
imp 1022 387
imp 387 1022
imp 1218 83
imp 1217 1219
imp 1220 83
imp 1221 83
imp 1222 1189
imp 1189 1222
imp 1224 83
imp 1223 1225
imp 1226 83
spec 893 5 1034
spec 1227 1 1228
mp 888 1034 1034
intro 1230
intro 1231
mp 891 1229 1232
intro 1233
dne 1234
imp 1016 83
all 1236
imp 1237 83
spec 907 5 1034
spec 1238 1 1239
imp 963 862
spec 1241 1 1034
mp 903 1242 1034
mp 862 1073 1243
imp 963 387
imp 1022 872
imp 872 1022
imp 1247 83
imp 1246 1248
imp 1249 83
all 1245
imp 1251 1250
imp 1250 1251
imp 1253 83
imp 1252 1254
= 8 126
imp 1256 83
all 1257
imp 1258 83
= 25 471
imp 1260 83
all 1261
imp 1262 83
imp 1263 1256
+ 471 1
= 1265 17
imp 1266 83
all 1267
imp 1268 83
imp 1269 190
imp 1270 83
imp 1264 1271
imp 1272 83
imp 1273 387
all 1274
= 126 383
imp 1276 83
all 1277
imp 1278 83
imp 1279 387
imp 387 1279
imp 1281 83
imp 1280 1282
imp 1283 83
imp 1275 1284
imp 1284 1275
imp 1286 83
imp 1285 1287
imp 1288 83
imp 1259 1289
spec 947 17 1034
spec 1290 5 1291
mp 898 1292 1034
mp 1253 1034 1034
intro 1294
intro 1295
mp 1255 1293 1296
intro 1297
dne 1298
mp 1250 1299 1034
spec 1245 1 1300
mp 903 1301 1034
mp 387 1244 1302
mp 83 1034 1303
intro 1304
gen 1305
mp 905 1240 1306
intro 1307
dne 1308
intro 1309
mp 878 1235 1310
intro 1311
mp 972 1034 1312
imp 1184 872
imp 872 1184
imp 1315 83
imp 1314 1316
imp 1317 83
imp 1250 83
imp 1319 1318
imp 1318 1319
imp 1321 83
imp 1320 1322
imp 1284 83
= 126 858
imp 1325 83
all 1326
imp 1327 83
imp 1328 387
imp 387 1328
imp 1330 83
imp 1329 1331
imp 1332 83
imp 1324 1333
imp 1333 1324
imp 1335 83
imp 1334 1336
imp 1337 83
spec 893 17 1034
spec 1338 5 1339
mp 1321 1034 1034
intro 1341
intro 1342
mp 1323 1340 1343
intro 1344
dne 1345
mp 1318 1346 1034
mp 1252 1034 1034
intro 1348
intro 1349
mp 1255 1293 1350
intro 1351
dne 1352
= 127 471
imp 1354 83
all 1355
imp 1356 83
= 596 126
imp 1357 1358
= 1265 126
imp 1360 83
all 1361
imp 1362 83
imp 1363 264
imp 1364 83
imp 1359 1365
imp 1366 83
imp 1357 949
imp 1363 190
imp 1369 83
imp 1368 1370
imp 1371 83
imp 1372 513
imp 1367 1373
= 1265 728
imp 1375 83
all 1376
imp 1377 83
+ 126 5
= 1379 471
imp 1378 1380
+ 728 1
= 1382 471
imp 1383 83
all 1384
imp 1385 83
imp 1386 265
imp 1387 83
imp 1381 1388
imp 1389 83
imp 1378 1354
imp 1386 190
imp 1392 83
imp 1391 1393
imp 1394 83
imp 1395 103
imp 1390 1396
all 1397
v n7
= 112 1399
imp 1400 83
all 1401
imp 1402 83
= 18 728
imp 1403 1404
+ 1399 1
= 1406 111
imp 1407 83
all 1408
imp 1409 83
imp 1410 265
imp 1411 83
imp 1405 1412
imp 1413 83
= 25 728
imp 1403 1415
imp 1410 190
imp 1417 83
imp 1416 1418
imp 1419 83
imp 1420 103
imp 1414 1421
all 1422
all 1423
spec 968 111 1034
spec 1424 17 1425
spec 1398 5 1426
spec 1374 1 1427
mp 958 1428 1034
mp 963 1429 1034
subst 387 5 1 1430 1034
intro 1431
gen 1432
mp 1251 1353 1433
mp 1250 1347 1434
intro 1435
mp 834 1099 1436
intro 1437
gen 1438
intro 1439
mp 973 1313 1440
intro 1441
intro 1442
gen 1443
gen 1444
mp 979 1216 1445
intro 1446
imp 131 83
= 18 25
+ 1 111
= 1450 13
imp 1451 512
all 1452
spec 46 5 1034
spec 1453 1 1454
spec 44 17 1455
= 596 1
= 1 134
mp 959 1034 1034
intro 1459
intro 1460
mp 962 1034 1461
intro 1462
dne 1463
= 1265 5
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
= 8 471
imp 1470 83
all 1471
imp 1472 83
imp 1469 1473
spec 205 111 1034
spec 1474 17 1475
mp 1448 1476 1034
mp 952 1464 1477
refl 25
law 1479
subst 1458 25 111 1478 1480
mp 954 1034 1034
intro 1482
intro 1483
mp 957 1034 1484
intro 1485
dne 1486
mp 952 1487 1477
subst 1457 111 25 1481 1488
mp 1449 1456 1489
mp 103 1034 1490
intro 1491
mp 960 1034 1034
intro 1493
intro 1494
mp 962 1034 1495
intro 1496
dne 1497
mp 131 1498 1034
refl 1
law 1500
subst 355 1 0 1499 1501
mp 955 1034 1034
intro 1503
intro 1504
mp 957 1034 1505
intro 1506
dne 1507
mp 131 1508 1034
subst 513 0 1 1502 1509
mp 103 1034 1510
intro 1511
mp 1448 1492 1512
intro 1513
dne 1514
intro 1515
intro 1516
gen 1517
gen 1518
gen 1519
gen 1520
mp 969 1447 1521
intro 1522
+ 126 843
+ 111 365
= 1524 1525
imp 1526 83
all 1527
imp 1528 83
imp 1529 83
all 1530
imp 1531 83
imp 1532 1250
imp 1250 1532
imp 1534 83
imp 1533 1535
+ 471 843
= 1537 910
imp 1538 83
all 1539
imp 1540 83
imp 1541 83
all 1542
imp 1543 83
imp 1544 1284
imp 1284 1544
imp 1546 83
imp 1545 1547
imp 1548 83
spec 923 17 1034
spec 1549 5 1550
mp 1533 1034 1034
intro 1552
intro 1553
mp 1536 1551 1554
intro 1555
dne 1556
+ 126 365
= 909 1558
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
all 1563
imp 1564 83
= 1524 910
imp 1566 83
all 1567
imp 1568 83
imp 1569 83
all 1570
imp 1571 83
+ 17 843
= 1573 1558
imp 1574 83
all 1575
imp 1576 83
imp 1577 83
all 1578
imp 1579 83
imp 1572 1580
= 1573 1525
imp 1582 83
all 1583
imp 1584 83
imp 1585 83
all 1586
imp 1587 83
imp 917 1588
all 1589
spec 464 353 1034
spec 1590 5 1591
spec 1581 17 1592
imp 1565 391
imp 391 1565
imp 1595 83
imp 1594 1596
+ 471 365
= 1524 1598
imp 1599 83
all 1600
imp 1601 83
imp 1602 83
all 1603
imp 1604 83
imp 1605 391
imp 391 1605
imp 1607 83
imp 1606 1608
imp 1609 83
imp 895 1610
= 1537 1525
imp 1612 83
all 1613
imp 1614 83
imp 1615 83
all 1616
imp 1617 83
imp 1618 391
imp 391 1618
imp 1620 83
imp 1619 1621
imp 1622 83
imp 117 1623
all 1624
imp 1532 391
imp 391 1532
imp 1627 83
imp 1626 1628
imp 1629 83
imp 104 1630
all 1631
all 1632
spec 937 353 1034
spec 1633 5 1634
spec 1625 17 1635
spec 1611 1 1636
mp 899 1034 1034
intro 1638
intro 1639
mp 902 1034 1640
intro 1641
dne 1642
mp 898 1643 1034
mp 200 1637 1644
mp 1595 1034 1034
intro 1646
intro 1647
mp 1597 1645 1648
intro 1649
dne 1650
spec 396 1 1034
mp 392 1034 1034
intro 1653
intro 1654
mp 395 1652 1655
intro 1656
dne 1657
spec 1245 1 1034
mp 903 1659 1034
mp 387 1658 1660
mp 391 1651 1661
mp 1565 1593 1662
mp 1532 1557 1663
mp 1250 1034 1664
intro 1665
gen 1666
mp 905 1240 1667
intro 1668
dne 1669
intro 1670
mp 941 1034 1671
mp 393 1034 1034
intro 1673
intro 1674
mp 395 1652 1675
intro 1676
dne 1677
mp 1594 1034 1034
intro 1679
intro 1680
mp 1597 1645 1681
intro 1682
dne 1683
= 1573 1598
imp 1685 83
all 1686
imp 1687 83
imp 1688 83
all 1689
imp 1690 83
imp 1544 1691
spec 1590 17 1591
spec 1692 5 1693
mp 1534 1034 1034
intro 1695
intro 1696
mp 1536 1551 1697
intro 1698
dne 1699
mp 1250 1700 1034
mp 1532 1694 1701
mp 1565 1684 1702
mp 391 1678 1703
intro 1704
gen 1705
intro 1706
mp 942 1672 1707
intro 1708
intro 1709
gen 1710
gen 1711
mp 948 1523 1712
intro 1713
+ 132 565
= 574 1715
imp 1716 83
all 1717
imp 1718 83
imp 1719 83
all 1720
imp 1721 83
imp 1722 928
imp 928 1722
imp 1724 83
imp 1723 1725
+ 471 17
+ 1727 731
= 730 1728
imp 1729 83
all 1730
imp 1731 83
imp 1732 83
all 1733
imp 1734 83
= 565 5
imp 1736 83
all 1737
imp 1738 83
imp 1735 1739
imp 1739 1735
imp 1741 83
imp 1740 1742
imp 1743 83
* 1399 5
+ 111 1745
* 1399 1
+ 596 1747
= 1746 1748
imp 1749 83
all 1750
imp 1751 83
imp 1752 83
all 1753
imp 1754 83
= 731 5
imp 1756 83
all 1757
imp 1758 83
imp 1755 1759
imp 1759 1755
imp 1761 83
imp 1760 1762
imp 1763 83
all 1764
spec 611 111 1034
spec 1765 17 1766
spec 1744 1 1767
mp 1723 1034 1034
intro 1769
intro 1770
mp 1726 1768 1771
intro 1772
dne 1773
+ 17 731
= 730 1775
imp 1776 83
all 1777
imp 1778 83
imp 1779 83
all 1780
imp 1781 83
subst 1458 25 5 1034 1480
subst 1782 5 25 1783 1034
mp 1722 1774 1784
intro 1785
mp 929 1034 1786
mp 1724 1034 1034
intro 1788
intro 1789
mp 1726 1768 1790
intro 1791
dne 1792
mp 928 1793 1034
subst 1782 25 5 1034 1794
intro 1795
mp 930 1787 1796
intro 1797
intro 1798
gen 1799
gen 1800
gen 1801
gen 1802
mp 938 1714 1803
intro 1804
+ 0 365
= 1573 1806
imp 1807 83
all 1808
imp 1809 83
imp 1810 83
all 1811
imp 1812 83
imp 1813 391
spec 440 353 1034
spec 1814 1 1815
= 909 1806
imp 1817 83
all 1818
imp 1819 83
imp 1820 83
all 1821
imp 1822 83
imp 1572 917
imp 1565 1824
imp 917 1572
imp 1532 1826
all 1827
all 1828
spec 663 353 1034
spec 1829 1 1830
spec 1828 5 1831
spec 1825 0 1832
spec 1581 1 1592
mp 917 1834 1034
mp 1588 1833 1835
= 365 17
imp 1837 83
all 1838
imp 1839 83
imp 391 1813
spec 594 353 1034
spec 1841 5 1842
imp 872 1840
imp 1840 872
imp 1845 83
imp 1844 1846
spec 396 5 1034
mp 1844 1034 1034
intro 1849
intro 1850
mp 1847 1848 1851
intro 1852
dne 1853
mp 872 1854 1034
mp 1840 1843 1855
mp 1823 1836 1856
mp 1813 1816 1857
mp 391 1678 1858
intro 1859
mp 873 1034 1860
mp 1845 1034 1034
intro 1862
intro 1863
mp 1847 1848 1864
intro 1865
dne 1866
spec 1814 5 1815
imp 917 1544
imp 1618 1869
all 1870
spec 1829 5 1830
spec 1871 1 1872
spec 1827 0 1873
spec 1590 1 1591
spec 1589 5 1875
mp 1588 1876 1835
mp 917 1874 1877
spec 1841 1 1842
mp 387 1658 1034
mp 391 1879 1880
mp 1813 1878 1881
mp 1823 1868 1882
mp 1840 1867 1883
intro 1884
mp 874 1861 1885
intro 1886
intro 1887
mp 918 1034 1888
+ 51 843
= 1890 910
imp 1891 83
all 1892
imp 1893 83
imp 1894 83
all 1895
imp 1896 83
+ 51 365
= 909 1898
imp 1899 83
all 1900
imp 1901 83
imp 1902 83
all 1903
imp 1904 83
= 1524 1898
imp 1906 83
all 1907
imp 1908 83
imp 1909 83
all 1910
imp 1911 83
imp 1897 1572
imp 1912 1913
spec 1871 51 1872
spec 1914 1 1915
imp 354 327
= 366 111
imp 1918 83
all 1919
imp 1920 83
imp 1921 83
imp 364 1922
imp 1923 83
imp 360 1924
imp 1925 83
imp 1917 1926
imp 1927 83
imp 1928 83
all 1929
imp 818 83
all 1931
imp 1932 83
spec 348 5 1034
spec 1933 353 1934
imp 354 307
= 366 126
imp 1937 83
all 1938
imp 1939 83
imp 1940 83
imp 364 1941
imp 1942 83
imp 360 1943
imp 1944 83
imp 1936 1945
imp 1946 83
imp 1947 378
imp 1022 83
all 1948
imp 1949 1950
imp 1950 1949
imp 1952 83
imp 1951 1953
spec 841 17 1034
mp 1951 1034 1034
intro 1956
intro 1957
mp 1954 1955 1958
intro 1959
dne 1960
mp 1949 1961 1034
spec 1948 1 1962
mp 1928 1963 1034
spec 1589 17 1875
imp 1947 1691
= 1 126
imp 265 1967
= 333 471
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
imp 332 1973
imp 1974 83
imp 297 1975
imp 1976 83
imp 1968 1977
imp 1978 83
+ 728 309
= 426 1980
imp 1981 83
all 1982
imp 1983 83
imp 1984 83
all 1985
imp 1986 83
imp 1979 1987
all 1988
spec 548 17 1034
spec 1989 353 1990
spec 1966 1 1991
mp 1928 1992 1034
mp 1580 1965 1993
subst 1544 1 51 1964 1994
mp 1912 1034 1995
intro 1996
gen 1997
mp 1930 1935 1998
intro 1999
dne 2000
mp 1905 1916 2001
= 1573 1898
imp 2003 83
all 2004
imp 2005 83
imp 2006 83
all 2007
imp 2008 83
spec 1589 51 1875
imp 377 83
all 2011
spec 348 1 1034
spec 347 353 2013
imp 1928 378
all 2015
imp 1100 2016
imp 2016 1100
imp 2018 83
imp 2017 2019
spec 841 5 1034
mp 2017 1034 1034
intro 2022
intro 2023
mp 2020 2021 2024
intro 2025
dne 2026
mp 1247 1034 1034
intro 2028
intro 2029
mp 1249 1034 2030
intro 2031
dne 2032
mp 872 2033 1034
mp 1022 1034 2034
intro 2035
mp 1100 2027 2036
spec 2015 1 2037
mp 377 2038 1034
imp 1928 1580
+ 471 309
= 426 2041
imp 2042 83
all 2043
imp 2044 83
imp 2045 83
all 2046
imp 2047 83
imp 818 2048
all 2049
spec 548 5 1034
spec 2050 353 2051
spec 2040 1 2052
mp 377 2053 1034
mp 1588 1876 2054
subst 1572 1 51 2039 2055
mp 1905 1034 2056
intro 2057
gen 2058
mp 2012 2014 2059
intro 2060
dne 2061
mp 2009 2010 2062
mp 1897 2002 2063
mp 917 1034 2064
intro 2065
+ 0 843
= 2067 910
imp 2068 83
all 2069
imp 2070 83
imp 2071 83
all 2072
imp 2073 83
= 1524 1806
imp 2075 83
all 2076
imp 2077 83
imp 2078 83
all 2079
imp 2080 83
imp 2074 1572
imp 2081 2082
spec 1871 0 1872
spec 2083 1 2084
mp 1823 2085 1856
spec 1589 0 1875
mp 873 1034 1034
intro 2088
intro 2089
mp 876 1034 2090
intro 2091
dne 2092
mp 872 2093 1034
mp 387 1658 2094
mp 391 1879 2095
mp 1813 2087 2096
mp 2074 2086 2097
mp 917 1034 2098
intro 2099
mp 1100 2066 2100
intro 2101
dne 2102
intro 2103
mp 919 1889 2104
intro 2105
gen 2106
gen 2107
mp 924 1805 2108
intro 2109
imp 120 83
imp 2111 1003
spec 205 5 1034
spec 2112 1 2113
mp 199 2114 1034
imp 963 83
all 2116
imp 2117 83
spec 2116 1 1034
mp 899 1034 1044
mp 116 1034 1034
intro 2121
dne 2122
intro 2123
mp 900 2120 2124
intro 2125
mp 903 2119 2126
intro 2127
mp 2118 1034 2128
intro 2129
gen 2130
mp 202 2115 2131
intro 2132
dne 2133
mp 906 1034 2134
intro 2135
+ 1 0
= 2137 5
imp 203 2138
= 0 0
imp 107 2140
imp 2141 83
imp 2139 2142
imp 2143 83
spec 904 0 1034
+ 5 0
= 2146 1
spec 213 1 1034
spec 212 5 2148
mp 203 2149 1034
mp 107 2150 1034
add0 1
law 2152
subst 2147 1 5 2151 2153
intro 2154
mp 2139 1034 2155
refl 0
law 2157
intro 2158
mp 2141 2156 2159
intro 2160
mp 2144 2145 2161
intro 2162
mp 906 1034 2163
intro 2164
mp 199 2136 2165
intro 2166
dne 2167
gen 2168
gen 2169
mp 908 2110 2170
intro 2171
dne 1114
intro 2173
mp 873 1034 2174
mp 387 1034 1034
intro 2176
dne 2177
intro 2178
mp 874 2175 2179
intro 2180
mp 877 1034 2181
intro 2182
dne 2183
intro 2184
mp 883 1034 2185
mp 873 1034 1044
mp 874 2187 1044
intro 2188
mp 877 1034 2189
intro 2190
mp 1100 1160 2191
intro 2192
mp 884 2186 2193
intro 2194
intro 2195
mp 888 1034 2196
mp 874 1034 1034
intro 2198
intro 2199
mp 876 1034 2200
intro 2201
dne 2202
mp 886 1034 1084
intro 2204
dne 2205
mp 1100 1160 1034
mp 882 2206 2207
mp 387 2203 2208
mp 872 1034 2209
mp 83 1034 2210
intro 2211
mp 886 1034 1117
intro 2213
dne 2214
mp 387 2215 2094
mp 882 1111 2216
mp 872 2217 1034
mp 83 1034 2218
intro 2219
mp 1100 2212 2220
intro 2221
dne 2222
intro 2223
intro 2224
mp 889 2197 2225
intro 2226
gen 2227
gen 2228
mp 894 2172 2229
intro 2230
imp 354 190
+ 843 1
= 2233 17
imp 2234 83
imp 364 2235
imp 2236 83
imp 2237 83
all 2238
imp 2239 83
imp 360 2240
imp 2241 83
imp 2232 2242
imp 2243 83
imp 2244 83
all 2245
spec 305 1 1034
spec 304 353 2247
= 17 844
spec 1182 5 1034
* 353 17
+ 2251 51
= 1 2252
= 2252 1
imp 354 265
+ 2251 1
= 2256 111
imp 2257 83
imp 364 2258
imp 2259 83
imp 2260 83
all 2261
imp 2262 83
imp 360 2263
imp 2264 83
imp 2255 2265
imp 2266 83
imp 354 264
* 353 111
+ 2269 1
= 2270 126
imp 2271 83
imp 364 2272
imp 2273 83
imp 2274 83
all 2275
imp 2276 83
imp 360 2277
imp 2278 83
imp 2268 2279
imp 2280 83
imp 1947 2257
imp 2281 2282
= 2256 471
imp 2284 83
imp 364 2285
imp 2286 83
imp 2287 83
all 2288
imp 2289 83
imp 360 2290
imp 2291 83
imp 2255 2292
imp 2293 83
imp 354 1967
= 366 471
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
imp 364 2300
imp 2301 83
imp 360 2302
imp 2303 83
imp 2295 2304
imp 2305 83
= 2233 126
imp 2306 2307
imp 2294 2308
all 2309
= 276 728
imp 2311 83
imp 274 2312
imp 2313 83
imp 2314 83
all 2315
imp 2316 83
imp 270 2317
imp 2318 83
imp 266 2319
imp 2320 83
= 1 471
imp 264 2322
= 310 728
imp 2324 83
all 2325
imp 2326 83
imp 2327 83
imp 249 2328
imp 2329 83
imp 270 2330
imp 2331 83
imp 2323 2332
imp 2333 83
= 250 471
imp 2334 2335
imp 2321 2336
all 2337
all 2338
spec 536 17 1034
spec 2339 353 2340
spec 2310 5 2341
spec 2283 1 2342
mp 2267 2343 1034
mp 1928 2344 1034
= 2252 2256
subst 355 1 51 1964 1501
refl 844
law 2348
subst 2346 51 1 2347 2349
subst 2254 2233 17 2345 2350
subst 2253 844 17 2351 2349
mp 2249 2250 2352
intro 2353
mp 1184 1034 2354
intro 2355
gen 2356
mp 1930 1935 2357
intro 2358
dne 2359
mp 882 1034 2360
intro 2361
gen 2362
mp 2246 2248 2363
intro 2364
dne 2365
intro 2366
mp 863 1034 2367
refl 5
law 2369
subst 327 5 858 1034 2370
spec 856 1 1034
subst 834 858 5 2371 2372
mp 1100 1034 2373
intro 2374
gen 2375
mp 861 1034 2376
intro 2377
dne 2378
intro 2379
mp 864 2368 2380
intro 2381
gen 2382
mp 868 2231 2383
intro 2384
spec 850 1 1034
imp 855 849
imp 849 855
imp 2388 83
imp 2387 2389
spec 396 858 1034
mp 2387 1034 1034
intro 2392
intro 2393
mp 2390 2391 2394
intro 2395
dne 2396
mp 855 2397 1034
mp 849 2386 2398
intro 2399
gen 2400
mp 857 2385 2401
intro 2402
= 365 2252
imp 2404 83
spec 847 5 1034
spec 2405 1 2406
mp 845 2407 1034
mp 83 1034 2408
intro 2409
gen 2410
mp 847 1034 2411
intro 2412
dne 2413
intro 2414
gen 2415
mp 851 2403 2416
intro 2417
imp 203 83
s 2252
+ 2420 1
= 2421 2252
imp 2422 83
all 2423
imp 2424 83
spec 180 844 1034
+ 2252 1
= 2427 2252
imp 2428 83
all 2429
imp 2430 83
+ 2269 51
s 2432
+ 2433 1
= 2434 2432
imp 2435 83
all 2436
imp 2437 83
+ 2432 1
= 2439 5
imp 2440 83
all 2441
imp 2442 83
= 2434 5
imp 2444 83
all 2445
imp 2446 83
imp 2443 2447
imp 2438 2448
* 353 126
+ 2450 51
s 2451
+ 2452 1
= 2453 17
imp 2454 83
all 2455
imp 2456 83
= 2453 5
imp 2458 83
all 2459
imp 2460 83
imp 107 2461
imp 2457 2462
all 2463
s 844
spec 124 2465 1034
spec 2464 844 2466
spec 2449 844 2467
* 353 167
+ 2469 1
= 2470 2252
imp 2471 83
all 2472
imp 2473 83
= 2421 2469
imp 2475 83
all 2476
imp 2477 83
* 353 227
= 2434 2479
imp 2480 83
all 2481
imp 2482 83
+ 2479 1
= 2484 5
imp 2485 83
all 2486
imp 2487 83
imp 2488 2447
imp 2483 2489
* 353 6
spec 2464 2491 2466
spec 2490 844 2492
= 2465 2491
= 2420 1
imp 2495 2447
spec 109 2465 1034
spec 2496 2491 2497
+ 5 5
+ 51 2499
+ 51 2500
= 1 2469
= 2469 1
+ 51 51
+ 51 5
* 2504 2505
+ 51 17
* 2504 2507
= 2508 1
+ 2505 2505
+ 2507 2507
= 2511 1
+ 5 2505
+ 51 2513
+ 17 2507
+ 51 2515
= 2516 215
+ 17 215
+ 51 25
= 2518 2519
+ 111 8
+ 5 112
= 2521 2522
all 2523
spec 34 5 1034
spec 2524 51 2525
spec 2520 5 2526
refl 2514
law 2528
subst 2517 2513 2500 2527 2529
+ 2507 1
= 2531 2519
+ 2505 1
+ 51 8
= 2533 2534
all 2535
spec 23 51 1034
spec 2536 5 2537
spec 2532 2505 2538
subst 2512 2514 2501 2530 2539
* 51 2505
+ 2541 2541
* 51 2507
+ 2543 2543
= 2544 1
+ 2505 2541
+ 2507 2543
= 2547 2531
= 2543 1
* 51 51
* 51 5
+ 2550 2551
* 51 17
+ 2550 2553
= 2554 1
+ 51 2551
+ 51 2553
= 2557 215
spec 56 5 1034
refl 2556
law 2560
subst 2558 2551 5 2559 2561
+ 1 2553
= 2554 2563
spec 56 51 1034
refl 2552
law 2566
subst 2564 2550 51 2565 2567
subst 2555 2556 2505 2562 2568
* 51 215
+ 2550 55
= 2570 2571
* 51 8
+ 2551 55
= 2573 2574
all 2575
spec 74 51 1034
spec 2576 51 2577
spec 2572 5 2578
subst 2549 2552 2505 2569 2579
refl 2546
law 2581
subst 2548 2541 2505 2580 2582
+ 1 2543
= 2544 2584
refl 2542
law 2586
subst 2585 2541 2505 2580 2587
subst 2545 2546 2510 2583 2588
* 2504 1
+ 55 55
= 2590 2591
* 2505 1
+ 55 59
= 2593 2594
all 2595
spec 80 51 1034
spec 2596 51 2597
spec 2592 2505 2598
subst 2509 2542 2510 2589 2599
subst 2509 2510 2501 2540 2600
* 2504 6
* 2504 167
= 2603 2590
= 167 1
+ 5 51
= 25 42
spec 15 5 1034
spec 2607 51 2608
+ 17 51
= 1 2610
= 2610 1
s 2146
+ 17 0
s 2614
= 2615 192
add0 5
law 2617
refl 2613
law 2619
subst 2616 2146 5 2618 2620
addS 5 0
law 2622
subst 2612 2613 6 2621 2623
refl 2606
law 2625
subst 2611 2606 6 2624 2626
subst 2605 2606 2505 2609 2627
refl 2602
law 2629
subst 2604 6 2505 2628 2630
* 1 167
= 2469 2632
= 1 2504
= 2504 1
+ 51 0
s 2636
= 2637 192
add0 51
law 2639
refl 2637
law 2641
subst 2638 2636 51 2640 2642
addS 51 0
law 2644
subst 2635 2637 353 2643 2645
refl 2504
law 2647
subst 2634 2504 353 2646 2648
refl 2491
law 2650
subst 2633 353 2504 2649 2651
subst 2503 2602 2506 2631 2652
subst 2503 2506 2501 2601 2653
subst 2502 2491 2501 2654 2651
+ 2500 51
+ 17 17
+ 51 2657
+ 2658 51
= 2659 1
+ 2499 51
+ 51 2661
+ 2657 51
+ 51 2663
= 2664 215
= 2663 1
+ 5 2606
+ 17 2610
= 2668 25
refl 2667
law 2670
subst 2669 2606 2505 2609 2671
+ 2657 1
+ 17 25
= 2673 2674
= 158 2521
all 2676
spec 23 5 1034
spec 2677 5 2678
spec 2675 51 2679
subst 2666 2667 2513 2672 2680
subst 2666 2513 2500 2527 2681
refl 2662
law 2683
subst 2665 2661 2500 2682 2684
+ 2658 1
+ 51 2673
= 2686 2687
spec 2536 2499 2537
spec 2688 51 2689
subst 2660 2662 2501 2685 2690
s 2500
= 1 2659
+ 2500 0
s 2694
+ 2658 0
s 2696
= 2697 192
add0 2500
law 2699
refl 2695
law 2701
subst 2698 2694 2500 2700 2702
addS 2500 0
law 2704
subst 2660 2695 2692 2703 2705
refl 2656
law 2707
subst 2693 2656 2692 2706 2708
= 2420 192
+ 1 51
= 2252 2711
= 2251 1
* 2504 5
* 2504 17
= 2715 1
+ 2551 2551
+ 2553 2553
= 2718 1
+ 5 2551
+ 17 2553
= 2721 25
refl 2720
law 2723
subst 2722 2551 5 2559 2724
= 2718 2563
refl 2717
law 2727
subst 2726 2551 5 2559 2728
subst 2719 2720 2499 2725 2729
spec 2592 5 2598
subst 2716 2717 2499 2730 2731
* 1 17
= 2251 2733
refl 843
law 2735
subst 2734 353 2504 2649 2736
subst 2713 2714 2499 2732 2737
subst 2712 843 2499 2738 2349
subst 2254 2661 2500 2682 2739
refl 2465
law 2741
subst 2710 844 2500 2740 2742
subst 2495 2692 2656 2709 2743
subst 2495 2656 2501 2691 2744
subst 2495 2501 2491 2655 2745
mp 2494 2498 2746
mp 2478 2493 2747
= 2233 2252
imp 2749 83
all 2750
imp 2751 83
= 2470 843
imp 2753 83
all 2754
imp 2755 83
= 2484 2251
imp 2757 83
all 2758
imp 2759 83
= 2256 5
imp 2761 83
all 2762
imp 2763 83
imp 2764 2488
imp 2760 2765
* 353 469
+ 2767 1
= 2768 17
imp 2769 83
all 2770
imp 2771 83
= 2768 5
imp 2773 83
all 2774
imp 2775 83
imp 107 2776
imp 2772 2777
all 2778
spec 124 2491 1034
spec 2779 365 2780
spec 2766 844 2781
+ 353 1
= 2783 353
imp 2784 83
all 2785
imp 2786 83
= 492 5
imp 2788 83
all 2789
imp 2790 83
= 2484 843
imp 2792 83
all 2793
imp 2794 83
imp 2791 2795
imp 2787 2796
= 2256 843
imp 2798 83
all 2799
imp 2800 83
imp 107 2801
imp 2787 2802
all 2803
= 2783 111
imp 2805 83
all 2806
imp 2807 83
= 2256 147
imp 2809 83
all 2810
imp 2811 83
imp 107 2812
imp 2808 2813
all 2814
all 2815
spec 156 353 1034
spec 2816 353 2817
spec 2804 6 2818
spec 2797 1 2819
spec 91 353 1034
mp 2787 2820 2821
spec 467 1 1034
spec 466 5 2823
mp 2419 2824 1034
mp 185 2822 2825
mp 2756 2782 2826
= 843 1
imp 2828 2764
spec 109 365 1034
spec 2829 844 2830
mp 845 2831 1034
mp 2752 2827 2832
mp 2474 2748 2833
mp 2425 2468 2834
spec 91 844 1034
mp 2431 2835 2836
mp 2425 2426 2837
mp 83 1034 2838
intro 2839
s 2251
+ 2841 1
= 2842 2251
imp 2843 83
all 2844
imp 2845 83
spec 180 843 1034
= 2256 2251
imp 2848 83
all 2849
imp 2850 83
s 2269
+ 2852 1
= 2853 2269
imp 2854 83
all 2855
imp 2856 83
= 2270 5
imp 2858 83
all 2859
imp 2860 83
= 2853 5
imp 2862 83
all 2863
imp 2864 83
imp 2861 2865
imp 2857 2866
s 2450
+ 2868 1
= 2869 17
imp 2870 83
all 2871
imp 2872 83
= 2869 5
imp 2874 83
all 2875
imp 2876 83
imp 107 2877
imp 2873 2878
all 2879
s 843
spec 124 2881 1034
spec 2880 843 2882
spec 2867 843 2883
= 2233 2251
imp 2885 83
all 2886
imp 2887 83
= 2842 843
imp 2889 83
all 2890
imp 2891 83
= 2853 2251
imp 2893 83
all 2894
imp 2895 83
imp 2764 2865
imp 2896 2897
spec 2880 365 2882
spec 2898 843 2899
= 2881 365
= 2841 1
imp 2902 2865
spec 109 2881 1034
spec 2903 365 2904
= 1 843
refl 365
law 2907
subst 2906 365 844 1034 2908
subst 2253 844 2500 2740 2349
s 2499
= 1 2663
+ 2499 0
s 2913
+ 2657 0
s 2915
= 2916 192
add0 2499
law 2918
refl 2914
law 2920
subst 2917 2913 2499 2919 2921
addS 2499 0
law 2923
subst 2666 2914 2911 2922 2924
refl 2661
law 2926
subst 2912 2661 2911 2925 2927
= 2841 192
refl 2881
law 2930
subst 2929 843 2499 2738 2931
subst 2902 2911 2661 2928 2932
subst 2902 2661 2500 2682 2933
subst 2902 2500 844 2910 2934
subst 2902 844 365 2909 2935
mp 2901 2905 2936
mp 2892 2900 2937
spec 2804 1 2818
spec 2803 5 2939
mp 2787 2940 2821
mp 203 2941 1034
mp 2888 2938 2942
mp 2846 2884 2943
spec 91 843 1034
mp 2851 2944 2945
mp 2846 2847 2946
mp 83 1034 2947
intro 2948
mp 2419 2840 2949
intro 2950
dne 2951
intro 2952
gen 2953
gen 2954
mp 848 2418 2955
intro 2956
imp 1928 379
spec 381 5 1034
spec 2958 1 2959
mp 377 2960 1034
imp 190 1840
imp 1840 190
imp 2963 83
imp 2962 2964
= 365 111
imp 2966 83
all 2967
imp 2968 83
imp 190 2969
imp 2969 190
imp 2971 83
imp 2970 2972
imp 2973 83
imp 1928 2974
= 70 126
imp 2976 83
all 2977
imp 2978 83
imp 190 2979
imp 2979 190
imp 2981 83
imp 2980 2982
imp 2983 83
imp 818 2984
all 2985
spec 796 5 1034
spec 2986 353 2987
spec 2975 1 2988
mp 377 2989 1034
mp 2962 1034 1034
intro 2991
intro 2992
mp 2965 2990 2993
intro 2994
dne 2995
mp 190 2996 1034
mp 1840 1867 2997
mp 872 1034 2998
intro 2999
mp 191 2961 3000
intro 3001
gen 3002
intro 3003
mp 837 1034 3004
= 0 51
= 215 51
imp 3007 83
all 3008
imp 3009 83
= 0 1
imp 3011 83
imp 219 3012
spec 188 0 1034
spec 3013 51 3014
spec 225 0 1034
mp 3010 3015 3016
spec 2015 1 1034
mp 377 3018 1034
imp 1928 190
all 3020
imp 872 3021
imp 3021 872
imp 3023 83
imp 3022 3024
spec 832 5 1034
mp 3022 1034 1034
intro 3027
intro 3028
mp 3025 3026 3029
intro 3030
dne 3031
mp 872 3032 1034
spec 3020 1 3033
mp 377 3034 1034
subst 355 1 0 3035 1501
subst 3011 1 51 3019 3036
mp 3006 3017 3037
mp 83 1034 3038
intro 3039
gen 3040
mp 2012 2014 3041
intro 3042
dne 3043
intro 3044
intro 3045
mp 838 3005 3046
intro 3047
gen 3048
mp 842 2957 3049
intro 3050
+ 111 69
+ 0 70
= 3052 3053
imp 3054 83
all 3055
imp 3056 83
imp 3057 83
all 3058
imp 3059 83
imp 344 190
all 3061
imp 219 3062
imp 3060 3063
spec 824 1 1034
spec 823 0 3065
spec 3064 353 3066
mp 1813 3067 1881
= 2504 353
spec 358 51 1034
= 1 353
refl 353
law 3072
subst 3071 353 2504 2649 3073
mp 3069 3070 3074
intro 3075
mp 360 3068 3076
intro 3077
mp 828 1034 3078
spec 3020 1 1034
mp 377 3080 1034
subst 1572 1 0 3081 2055
mp 1823 1034 3082
intro 3083
gen 3084
mp 2012 2014 3085
intro 3086
dne 3087
mp 1813 1816 3088
mp 391 1678 3089
intro 3090
mp 829 3079 3091
intro 3092
gen 3093
mp 833 3051 3094
intro 3095
= 492 17
imp 3097 83
all 3098
imp 3099 83
= 168 126
imp 3101 83
all 3102
imp 3103 83
imp 274 103
imp 3104 3105
imp 651 3106
all 3107
spec 641 5 1034
spec 3108 1 3109
spec 639 17 3110
+ 471 147
= 3112 538
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
all 3117
imp 3118 83
+ 728 444
= 443 3120
imp 3121 83
all 3122
imp 3123 83
imp 3124 83
all 3125
imp 3126 83
+ 728 442
= 3128 445
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
all 3133
imp 3134 83
imp 3135 452
imp 3127 3136
+ 126 729
+ 111 731
= 3138 3139
imp 3140 83
all 3141
imp 3142 83
imp 3143 83
all 3144
imp 3145 83
+ 111 729
= 3147 1775
imp 3148 83
all 3149
imp 3150 83
imp 3151 83
all 3152
imp 3153 83
= 3138 1775
imp 3155 83
all 3156
imp 3157 83
imp 3158 83
all 3159
imp 3160 83
imp 3154 3161
imp 3146 3162
all 3163
all 3164
spec 663 5 1034
spec 3165 1 3166
spec 661 111 3167
spec 3137 17 3168
imp 264 1967
= 310 471
imp 3171 83
all 3172
imp 3173 83
imp 3174 83
imp 249 3175
imp 3176 83
imp 270 3177
imp 3178 83
imp 3170 3179
imp 3180 83
= 453 3120
imp 3182 83
all 3183
imp 3184 83
imp 3185 83
all 3186
imp 3187 83
imp 3181 3188
imp 265 2322
= 333 728
imp 3191 83
all 3192
imp 3193 83
imp 3194 83
imp 332 3195
imp 3196 83
imp 297 3197
imp 3198 83
imp 3190 3199
imp 3200 83
+ 1399 309
= 426 3202
imp 3203 83
all 3204
imp 3205 83
imp 3206 83
all 3207
imp 3208 83
imp 3201 3209
all 3210
spec 548 111 1034
spec 3211 5 3212
spec 3189 1 3213
mp 818 3214 1034
mp 2048 3169 3215
mp 3119 3216 1034
mp 545 3111 3217
mp 815 1034 1034
intro 3219
intro 3220
mp 817 1034 3221
intro 3222
dne 3223
= 215 227
imp 3225 83
all 3226
imp 3227 83
= 215 469
imp 3229 83
all 3230
imp 3231 83
= 470 5
imp 3233 83
all 3234
imp 3235 83
imp 3236 219
imp 3232 3237
imp 107 219
imp 297 3239
all 3240
spec 124 51 1034
spec 3241 167 3242
spec 3238 5 3243
= 2 111
imp 3245 83
all 3246
imp 3247 83
imp 96 225
spec 174 0 1034
spec 3249 17 3250
spec 96 17 1034
mp 3248 3251 3252
mp 3228 3244 3253
mp 3100 3254 1034
mp 297 3224 3255
mp 332 1034 1034
intro 3257
intro 3258
mp 813 3256 3259
intro 3260
dne 3261
mp 332 3218 3262
mp 3100 3263 1034
intro 3264
gen 3265
intro 3266
intro 3267
gen 3268
gen 3269
gen 3270
mp 825 3096 3271
intro 3272
+ 126 147
= 3274 427
imp 3275 83
all 3276
imp 3277 83
imp 3278 83
all 3279
imp 3280 83
+ 0 444
= 453 3282
imp 3283 83
all 3284
imp 3285 83
imp 3286 83
all 3287
imp 3288 83
imp 3289 415
spec 440 5 1034
spec 3290 17 3291
+ 471 442
= 3293 445
imp 3294 83
all 3295
imp 3296 83
imp 3297 83
all 3298
imp 3299 83
+ 17 562
= 3301 575
imp 3302 83
all 3303
imp 3304 83
imp 3305 83
all 3306
imp 3307 83
imp 651 3308
all 3309
spec 464 5 1034
spec 3310 1 3311
spec 462 17 3312
+ 471 444
= 453 3314
imp 3315 83
all 3316
imp 3317 83
imp 3318 83
all 3319
imp 3320 83
imp 321 3321
spec 1989 5 1990
spec 3322 1 3323
mp 344 3324 1034
mp 545 3313 3325
subst 3300 1 0 1034 3326
mp 3281 3292 3327
intro 3328
mp 789 1034 3329
imp 264 190
= 310 0
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
imp 249 3336
imp 3337 83
imp 270 3338
imp 3339 83
imp 3331 3340
imp 3341 83
imp 3342 83
all 3343
imp 781 83
all 3345
imp 3346 83
spec 348 0 1034
spec 3347 5 3348
= 111 0
imp 3350 190
= 215 126
imp 3352 83
all 3353
imp 3354 83
+ 444 5
= 3356 0
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
imp 274 3361
imp 3362 83
imp 3355 3363
imp 3364 83
imp 3351 3365
imp 3366 83
imp 3367 190
spec 783 17 1034
spec 3368 1 3369
mp 3342 3370 1034
= 3293 3282
imp 3372 83
all 3373
imp 3374 83
imp 3375 83
all 3376
imp 3377 83
imp 3378 103
imp 103 3378
imp 3380 83
imp 3379 3381
= 17 126
imp 3350 3383
= 492 126
imp 3385 83
all 3386
imp 3387 83
+ 444 111
= 3389 471
imp 3390 83
all 3391
imp 3392 83
imp 3393 83
imp 3388 3394
imp 3395 83
imp 3355 3396
imp 3397 83
imp 3384 3398
imp 3399 83
+ 728 562
+ 0 565
= 3401 3402
imp 3403 83
all 3404
imp 3405 83
imp 3406 83
all 3407
imp 3408 83
imp 3409 513
imp 513 3409
imp 3411 83
imp 3410 3412
imp 3413 83
imp 3367 3414
imp 3400 3415
= 5 471
imp 692 3417
= 703 728
imp 3419 83
all 3420
imp 3421 83
imp 3422 83
imp 702 3423
imp 3424 83
imp 698 3425
imp 3426 83
imp 3418 3427
imp 3428 83
imp 692 190
= 716 0
imp 3431 83
all 3432
imp 3433 83
imp 3434 83
imp 506 3435
imp 3436 83
imp 698 3437
imp 3438 83
imp 3430 3439
imp 3440 83
+ 1399 729
+ 0 731
= 3442 3443
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
all 3448
imp 3449 83
imp 3450 103
imp 103 3450
imp 3452 83
imp 3451 3453
imp 3454 83
imp 3441 3455
imp 3429 3456
all 3457
= 471 0
= 5 728
imp 3459 3460
= 215 728
imp 3462 83
all 3463
imp 3464 83
= 168 728
imp 3466 83
all 3467
imp 3468 83
+ 731 17
= 3470 1399
imp 3471 83
all 3472
imp 3473 83
imp 3474 83
imp 3469 3475
imp 3476 83
imp 3465 3477
imp 3478 83
imp 3461 3479
imp 3480 83
imp 3459 327
= 7 728
imp 3483 83
all 3484
imp 3485 83
+ 731 5
= 3487 111
imp 3488 83
all 3489
imp 3490 83
imp 3491 83
imp 3486 3492
imp 3493 83
imp 3465 3494
imp 3495 83
imp 3482 3496
imp 3497 83
v n8
+ 3499 1745
+ 126 1747
= 3500 3501
imp 3502 83
all 3503
imp 3504 83
imp 3505 83
all 3506
imp 3507 83
imp 3508 103
imp 103 3508
imp 3510 83
imp 3509 3511
imp 3512 83
imp 3498 3513
imp 3481 3514
all 3515
all 3516
= 728 0
imp 3518 693
= 215 1399
imp 3520 83
all 3521
imp 3522 83
= 168 1399
imp 3524 83
all 3525
imp 3526 83
+ 1747 17
= 3528 126
imp 3529 83
all 3530
imp 3531 83
imp 3532 83
imp 3527 3533
imp 3534 83
imp 3523 3535
imp 3536 83
imp 3519 3537
imp 3538 83
imp 3518 327
= 7 1399
imp 3541 83
all 3542
imp 3543 83
+ 1747 5
= 3545 111
imp 3546 83
all 3547
imp 3548 83
imp 3549 83
imp 3544 3550
imp 3551 83
imp 3523 3552
imp 3553 83
imp 3540 3554
imp 3555 83
* 3499 5
+ 471 3557
* 3499 1
+ 126 3559
= 3558 3560
imp 3561 83
all 3562
imp 3563 83
imp 3564 83
all 3565
imp 3566 83
imp 3567 103
imp 103 3567
imp 3569 83
imp 3568 3570
imp 3571 83
imp 3556 3572
imp 3539 3573
all 3574
all 3575
all 3576
spec 750 17 1034
spec 3577 111 3578
spec 3517 0 3579
spec 3458 5 3580
spec 3416 1 3581
mp 764 3582 1034
mp 3342 3583 1034
mp 3379 1034 1034
intro 3585
intro 3586
mp 3382 3584 3587
intro 3588
dne 3589
= 309 126
imp 3591 83
all 3592
imp 3593 83
= 3301 3402
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
all 3599
imp 3600 83
imp 928 3601
spec 594 17 1034
spec 3602 111 3603
mp 3594 3604 1034
mp 3378 3590 3605
subst 513 1 0 3371 3606
mp 265 1034 3607
intro 3608
gen 3609
mp 3344 3349 3610
intro 3611
dne 3612
intro 3613
mp 790 3330 3614
intro 3615
intro 3616
gen 3617
gen 3618
gen 3619
mp 797 3273 3620
intro 3621
imp 265 2140
+ 70 0
= 3624 0
imp 3625 83
all 3626
imp 3627 83
imp 3628 83
imp 297 3629
imp 3630 83
imp 297 3631
imp 3632 83
imp 3623 3633
imp 3634 83
= 753 0
imp 3636 83
all 3637
imp 3638 83
imp 3639 83
imp 636 3640
imp 3641 83
imp 270 3642
imp 3643 83
imp 266 3644
imp 3645 83
imp 3342 103
imp 3646 3647
imp 3350 265
+ 444 17
= 3650 0
imp 3651 83
all 3652
imp 3653 83
imp 3654 83
imp 3104 3655
imp 3656 83
imp 3355 3657
imp 3658 83
imp 3649 3659
imp 3660 83
imp 3367 103
imp 3661 3662
all 3663
all 3648
all 3665
spec 769 0 1034
spec 3666 5 3667
spec 3664 1 3668
spec 3648 0 3669
mp 781 3670 1034
mp 3623 1034 2159
mp 297 1034 1034
* 5 0
+ 3674 0
= 3675 0
spec 3626 0 1034
* 17 0
+ 3678 0
= 3679 1
+ 0 0
add0 0
law 3682
= 3679 2137
mul0 5
law 3685
refl 3675
law 3687
subst 3684 3674 0 3686 3688
subst 3680 3681 0 3683 3689
mp 3676 3677 3690
intro 3691
mp 3628 3673 3692
intro 3693
intro 3694
mp 3632 3672 3695
intro 3696
mp 3635 3671 3697
intro 3698
gen 3699
gen 3700
mp 784 3622 3701
intro 3702
imp 264 83
imp 3388 755
imp 3705 83
= 3650 471
imp 3707 83
all 3708
imp 3709 83
imp 3710 83
imp 3104 3711
imp 3712 83
= 111 17
imp 496 3708
imp 3715 83
imp 3714 83
imp 103 3717
= 470 471
imp 3719 83
all 3720
imp 3721 83
+ 442 111
= 3723 471
imp 3724 83
imp 3722 3725
imp 3726 83
+ 472 1
= 3728 728
imp 3729 83
all 3730
imp 3731 83
* 471 17
+ 3733 126
= 3734 728
imp 3735 83
imp 3732 3736
imp 3737 83
+ 562 1
= 3739 728
imp 3740 83
imp 3486 3741
imp 3742 83
= 126 1
imp 3744 83
imp 37 3745
imp 3746 83
imp 3743 3747
imp 3738 3748
s 728
+ 3750 1
= 3751 1399
imp 3752 83
all 3753
imp 3754 83
* 728 111
+ 3756 471
= 3757 1399
imp 3758 83
imp 3755 3759
imp 3760 83
+ 729 1
= 3762 1399
imp 3763 83
imp 3544 3764
imp 3765 83
= 471 1
imp 3767 83
imp 512 3768
imp 3769 83
imp 3766 3770
imp 3761 3771
all 3772
= 492 3499
imp 3774 83
all 3775
imp 3776 83
* 1399 126
+ 3778 17
= 3779 3499
imp 3780 83
imp 3777 3781
imp 3782 83
= 7 3499
imp 3784 83
all 3785
imp 3786 83
+ 1745 1
= 3788 3499
imp 3789 83
imp 3787 3790
imp 3791 83
= 126 5
imp 3793 514
imp 3794 83
imp 3792 3795
imp 3783 3796
all 3797
all 3798
v n9
= 492 3800
imp 3801 83
all 3802
imp 3803 83
* 3499 111
+ 3805 17
= 3806 3800
imp 3807 83
imp 3804 3808
imp 3809 83
= 7 3800
imp 3811 83
all 3812
imp 3813 83
+ 3557 1
= 3815 3800
imp 3816 83
imp 3814 3817
imp 3818 83
imp 3819 516
imp 3810 3820
all 3821
all 3822
all 3823
v n10
= 498 3825
imp 3826 83
imp 496 3827
imp 3828 83
= 507 3825
imp 3830 83
imp 506 3831
imp 3832 83
imp 3833 516
imp 3829 3834
all 3835
all 3836
all 3837
all 3838
spec 523 471 1034
spec 3839 126 3840
spec 3824 5 3841
spec 3799 111 3842
spec 3773 1 3843
spec 3749 17 3844
mp 3727 3845 1034
mp 3716 3846 1034
mp 3714 1034 1034
intro 3848
intro 3849
mp 3718 3847 3850
intro 3851
dne 3852
intro 3853
mp 496 1034 1034
mp 3707 3855 1034
intro 3856
mp 3716 3854 3857
mp 3714 1034 3858
intro 3859
gen 3860
mp 3709 1034 3861
intro 3862
dne 3863
intro 3864
mp 3710 1034 1034
intro 3866
intro 3867
mp 3712 1034 3868
intro 3869
dne 3870
mp 3710 3865 3871
intro 3872
mp 3104 1034 1034
intro 3874
intro 3875
mp 3712 1034 3876
intro 3877
dne 3878
mp 3104 3873 3879
intro 3880
= 5 126
imp 3350 3882
imp 3355 3713
imp 3884 83
imp 3883 3885
mp 3884 1034 1034
intro 3887
intro 3888
mp 3886 1034 3889
intro 3890
dne 3891
= 0 111
imp 3893 83
= 2 126
imp 3895 83
all 3896
imp 3897 83
imp 3012 219
imp 96 3899
spec 209 0 1034
spec 3900 111 3901
spec 96 111 1034
mp 3898 3902 3903
subst 190 0 111 1034 2158
mp 3350 1034 3905
intro 3906
mp 3894 3904 3907
mp 3355 3892 3908
mp 3713 3881 3909
intro 3910
mp 3388 1034 1034
mp 754 3912 1034
intro 3913
mp 3706 3911 3914
mp 37 1034 3915
intro 3916
gen 3917
mp 756 1034 3918
intro 3919
dne 3920
intro 3921
mp 757 1034 1034
intro 3923
intro 3924
mp 759 1034 3925
intro 3926
dne 3927
mp 757 3922 3928
intro 3929
mp 636 1034 1034
intro 3931
intro 3932
mp 759 1034 3933
intro 3934
dne 3935
mp 636 3930 3936
intro 3937
mp 761 1034 1034
intro 3939
intro 3940
mp 763 1034 3941
intro 3942
dne 3943
= 0 17
imp 3945 83
spec 3900 17 3901
mp 3248 3947 3252
subst 190 0 17 1034 2158
mp 264 1034 3949
intro 3950
mp 3946 3948 3951
mp 270 3944 3952
mp 760 3938 3953
mp 103 1034 3954
intro 3955
mp 308 1034 1034
intro 3957
intro 3958
mp 320 1034 3959
intro 3960
dne 3961
mp 264 3962 1034
subst 355 1 111 3963 1501
mp 752 1034 1034
intro 3965
intro 3966
mp 763 1034 3967
intro 3968
dne 3969
mp 264 3970 1034
subst 513 111 1 3964 3971
mp 103 1034 3972
intro 3973
mp 3704 3956 3974
intro 3975
dne 3976
intro 3977
intro 3978
gen 3979
gen 3980
gen 3981
gen 3982
mp 770 3703 3983
intro 3984
imp 692 83
+ 126 1745
+ 17 1747
= 3987 3988
imp 3989 83
all 3990
imp 3991 83
imp 3992 83
all 3993
imp 3994 83
= 492 728
imp 3996 83
all 3997
imp 3998 83
imp 3486 513
imp 3999 4000
imp 3995 4001
+ 111 3557
+ 17 3559
= 4003 4004
imp 4005 83
all 4006
imp 4007 83
imp 4008 83
all 4009
imp 4010 83
imp 3544 103
imp 3527 4012
imp 4011 4013
all 4014
spec 641 126 1034
spec 4015 5 4016
spec 4002 1 4017
+ 471 731
= 3147 4019
imp 4020 83
all 4021
imp 4022 83
imp 4023 83
all 4024
imp 4025 83
+ 728 1747
= 3987 4027
imp 4028 83
all 4029
imp 4030 83
imp 4031 83
all 4032
imp 4033 83
+ 728 1745
= 4035 3988
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
all 4040
imp 4041 83
imp 4042 3995
imp 4034 4043
+ 111 3559
= 3558 4045
imp 4046 83
all 4047
imp 4048 83
imp 4049 83
all 4050
imp 4051 83
= 3558 4004
imp 4053 83
all 4054
imp 4055 83
imp 4056 83
all 4057
imp 4058 83
imp 4011 4059
imp 4052 4060
all 4061
* 3800 5
+ 126 4063
* 3800 1
+ 111 4065
= 4064 4066
imp 4067 83
all 4068
imp 4069 83
imp 4070 83
all 4071
imp 4072 83
+ 111 4063
+ 17 4065
= 4074 4075
imp 4076 83
all 4077
imp 4078 83
imp 4079 83
all 4080
imp 4081 83
= 4064 4075
imp 4083 83
all 4084
imp 4085 83
imp 4086 83
all 4087
imp 4088 83
imp 4082 4089
imp 4073 4090
all 4091
all 4092
spec 663 126 1034
spec 4093 5 4094
spec 4062 111 4095
spec 4044 1 4096
imp 3459 1967
= 3487 471
imp 4099 83
all 4100
imp 4101 83
imp 4102 83
imp 3486 4103
imp 4104 83
imp 3465 4105
imp 4106 83
imp 4098 4107
imp 4108 83
+ 17 1745
= 4110 4027
imp 4111 83
all 4112
imp 4113 83
imp 4114 83
all 4115
imp 4116 83
imp 4109 4117
spec 3211 126 3212
spec 4118 5 4119
mp 714 4120 1034
mp 4026 4097 4121
+ 471 1747
= 4035 4123
imp 4124 83
all 4125
imp 4126 83
imp 4127 83
all 4128
imp 4129 83
+ 471 1745
= 4131 3988
imp 4132 83
all 4133
imp 4134 83
imp 4135 83
all 4136
imp 4137 83
imp 4138 4042
imp 4130 4139
+ 1399 3557
= 4141 4045
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
= 4141 4004
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
all 4153
imp 4154 83
imp 4011 4155
imp 4148 4156
all 4157
spec 4093 111 4094
spec 4158 17 4159
spec 4140 1 4160
mp 739 4161 1034
+ 17 729
= 4163 732
imp 4164 83
all 4165
imp 4166 83
imp 4167 83
all 4168
imp 4169 83
= 1746 3988
imp 4171 83
all 4172
imp 4173 83
imp 4174 83
all 4175
imp 4176 83
+ 111 1747
= 4110 4178
imp 4179 83
all 4180
imp 4181 83
imp 4182 83
all 4183
imp 4184 83
imp 4177 4185
+ 17 3557
= 4187 4045
imp 4188 83
all 4189
imp 4190 83
imp 4191 83
all 4192
imp 4193 83
imp 4011 4194
all 4195
spec 464 126 1034
spec 4196 1 4197
spec 4186 17 4198
imp 3459 307
= 3487 126
imp 4201 83
all 4202
imp 4203 83
imp 4204 83
imp 3486 4205
imp 4206 83
imp 3465 4207
imp 4208 83
imp 4200 4209
imp 4210 83
= 4110 4123
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
all 4216
imp 4217 83
imp 4211 4218
spec 1989 126 1990
spec 4219 1 4220
mp 727 4221 1034
mp 4170 4199 4222
mp 3161 4162 4223
mp 1782 4122 4224
mp 3154 4018 4225
mp 711 1034 1034
intro 4227
intro 4228
mp 713 1034 4229
intro 4230
dne 4231
= 0 126
imp 4233 83
= 2 471
imp 4235 83
all 4236
imp 4237 83
spec 3900 126 3901
spec 96 126 1034
mp 4238 4239 4240
subst 190 0 126 1034 2158
mp 692 1034 4242
intro 4243
mp 4234 4241 4244
mp 698 4232 4245
mp 702 1034 1034
intro 4247
intro 4248
mp 709 4246 4249
intro 4250
dne 4251
mp 702 4226 4252
mp 724 1034 1034
intro 4254
intro 4255
mp 726 1034 4256
intro 4257
dne 4258
mp 698 4259 4245
mp 506 1034 1034
intro 4261
intro 4262
mp 722 4260 4263
intro 4264
dne 4265
mp 506 4253 4266
mp 103 1034 4267
intro 4268
mp 715 1034 1034
intro 4270
intro 4271
mp 726 1034 4272
intro 4273
dne 4274
mp 692 4275 1034
subst 355 1 17 4276 1501
+ 471 675
+ 126 48
= 4278 4279
imp 4280 83
all 4281
imp 4282 83
imp 4283 83
all 4284
imp 4285 83
imp 4286 3714
imp 3714 4286
imp 4288 83
imp 4287 4289
+ 728 675
= 4291 677
imp 4292 83
all 4293
imp 4294 83
imp 4295 83
all 4296
imp 4297 83
imp 4298 3744
imp 3744 4298
imp 4300 83
imp 4299 4301
imp 4302 83
spec 690 111 1034
spec 4303 17 4304
mp 4287 1034 1034
intro 4306
intro 4307
mp 4290 4305 4308
intro 4309
dne 4310
+ 728 69
+ 471 70
= 4312 4313
imp 4314 83
all 4315
imp 4316 83
imp 4317 83
all 4318
imp 4319 83
subst 4320 126 0 1034 1034
mp 4286 4311 4321
subst 3744 17 1 4277 4322
mp 694 1034 1034
intro 4324
intro 4325
mp 713 1034 4326
intro 4327
dne 4328
mp 692 4329 1034
subst 513 111 1 4323 4330
mp 103 1034 4331
intro 4332
mp 3986 4269 4333
intro 4334
dne 4335
intro 4336
mp 740 1034 4337
= 3147 732
imp 4339 83
all 4340
imp 4341 83
imp 4342 83
all 4343
imp 4344 83
= 730 3139
imp 4346 83
all 4347
imp 4348 83
imp 4349 83
all 4350
imp 4351 83
= 4035 3501
imp 4353 83
all 4354
imp 4355 83
imp 4356 83
all 4357
imp 4358 83
imp 3995 4042
imp 4359 4360
spec 4158 5 4159
spec 4361 17 4362
= 4110 3501
imp 4364 83
all 4365
imp 4366 83
imp 4367 83
all 4368
imp 4369 83
imp 3995 4370
spec 4196 5 4197
spec 4371 111 4372
mp 4026 4373 4121
mp 4352 4363 4374
subst 327 5 1 1034 2370
subst 4218 1 5 4376 4222
mp 4345 4375 4377
intro 4378
mp 741 4338 4379
intro 4380
intro 4381
intro 4382
gen 4383
gen 4384
gen 4385
gen 4386
gen 4387
mp 751 3985 4388
intro 4389
* 0 17
+ 126 4391
= 4392 1
= 676 1
add0 17
law 4395
= 676 112
spec 49 1 1034
refl 677
law 4399
subst 4397 48 0 4398 4400
subst 4394 2614 17 4396 4401
subst 4393 677 17 4402 1034
= 1 4392
+ 111 0
add0 111
law 4406
= 4392 127
spec 49 5 1034
refl 676
law 4410
subst 4408 675 0 4409 4411
subst 4393 4405 111 4407 4412
subst 4404 676 111 4413 4411
subst 3744 676 17 4403 4414
mp 3714 1034 4415
intro 4416
gen 4417
mp 680 1034 4418
intro 4419
dne 4420
mp 37 1034 4421
intro 4422
gen 4423
mp 683 1034 4424
intro 4425
dne 4426
intro 4427
mp 685 1034 4428
+ 126 675
= 4430 677
imp 4431 83
all 4432
imp 4433 83
imp 4434 83
all 4435
imp 4436 83
+ 17 675
= 4438 677
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
all 4443
imp 4444 83
spec 673 0 1034
spec 4445 5 4446
subst 4437 5 1 1034 4447
intro 4448
mp 686 4429 4449
intro 4450
gen 4451
gen 4452
mp 691 4390 4453
intro 4454
+ 5 3678
+ 5 70
= 4456 4457
imp 4458 83
all 4459
imp 4460 83
spec 670 0 1034
+ 1 3674
= 4463 4463
spec 4459 0 1034
refl 4463
law 4466
mp 4464 4465 4467
intro 4468
mp 4461 4462 4469
intro 4470
gen 4471
gen 4472
mp 674 4455 4473
intro 4474
= 4131 3501
imp 4476 83
all 4477
imp 4478 83
imp 4479 83
all 4480
+ 471 3559
= 4141 4482
imp 4483 83
all 4484
imp 4485 83
imp 4486 83
all 4487
imp 4488 83
+ 3499 4063
+ 728 4065
= 4490 4491
imp 4492 83
all 4493
imp 4494 83
imp 4495 83
all 4496
imp 4497 83
* 3499 132
+ 1399 4499
= 4500 4482
imp 4501 83
all 4502
imp 4503 83
spec 4496 134 1034
* 1399 134
+ 728 4506
* 1399 25
+ 126 4508
= 4507 4509
spec 4502 25 1034
= 4500 1
* 1399 111
+ 728 4513
+ 4514 1745
* 3499 126
+ 1399 4516
* 3499 17
+ 4517 4518
= 4519 1
* 1399 17
+ 471 4521
+ 4522 1745
+ 728 3805
+ 4524 4518
= 4525 1
+ 4131 4521
+ 728 4518
+ 4528 3805
= 4529 1
+ 3501 4521
+ 3558 3805
= 4532 1
* 1 1399
* 17 1399
+ 4535 126
+ 4534 4536
* 3499 134
+ 471 4538
= 1 4539
= 4539 1
+ 4534 4535
+ 126 4542
* 5 3499
* 111 3499
+ 4544 4545
+ 471 4546
= 4547 1
+ 126 4535
+ 4534 4549
+ 471 4545
+ 4544 4551
+ 4544 1
= 4552 4553
+ 1 471
= 1265 4555
spec 15 126 1034
spec 4556 4535 4557
refl 4550
law 4559
subst 4554 4549 4536 4558 4560
+ 471 4553
+ 4544 1265
= 4562 4563
+ 728 8
+ 5 1382
= 4565 4566
all 4567
spec 34 126 1034
spec 4568 4534 4569
spec 4564 4535 4570
subst 4548 4550 4537 4561 4571
= 4539 1265
= 4538 1
* 1399 42
* 3499 623
= 4576 1
+ 1747 4521
+ 3557 3805
= 4579 1
+ 4534 4521
+ 4544 3805
= 4582 4553
* 1 3499
= 3559 4584
spec 66 1399 1034
spec 4585 17 4586
refl 4581
law 4588
subst 4583 4521 4535 4587 4589
+ 1 3805
= 4579 4591
spec 4585 1 4586
refl 4578
law 4594
subst 4592 1747 4534 4593 4595
subst 4580 4581 4542 4590 4596
* 3499 8
+ 3557 3559
= 4598 4599
* 3800 8
+ 4063 4065
= 4601 4602
all 4603
spec 74 1399 1034
spec 4604 1 4605
spec 4600 17 4606
subst 4577 4578 4542 4597 4607
= 4538 3559
= 112 1450
spec 15 17 1034
spec 4610 1 4611
refl 4508
law 4613
subst 4609 25 42 4612 4614
subst 4574 4575 4542 4608 4615
refl 4509
law 4617
subst 4573 4508 4542 4616 4618
subst 4541 4543 4537 4572 4619
subst 4540 4509 4537 4620 4618
+ 4534 126
+ 4622 4535
+ 4544 471
+ 4624 4545
= 4625 1
+ 4624 1
= 4627 4563
* 17 3800
+ 4629 5
+ 4630 1
+ 4629 8
= 4631 4632
all 4633
spec 23 4534 1034
spec 4634 126 4635
spec 4628 4535 4636
subst 4626 4550 4537 4561 4637
+ 4622 4521
+ 4624 3805
= 4640 4627
refl 4639
law 4642
subst 4641 4521 4535 4587 4643
= 4532 4591
= 3558 1
+ 126 4534
spec 4556 4534 4557
= 3558 1265
refl 3501
law 4650
subst 4649 1747 4534 4593 4651
subst 4646 4647 4622 4648 4652
refl 4531
law 4654
subst 4645 3501 4622 4653 4655
subst 4533 4639 4623 4644 4656
subst 4533 4623 4537 4638 4657
subst 4533 4537 4509 4621 4658
= 4529 4591
refl 4527
law 4661
subst 4660 4131 3501 1034 4662
subst 4530 4531 4509 4659 4663
* 5 1399
+ 4535 471
+ 4665 4666
= 1 4529
+ 4665 471
+ 4669 4535
* 17 3499
+ 4671 728
+ 4672 4545
= 4673 1
+ 471 4535
+ 4665 4675
+ 728 4545
+ 4671 4677
+ 4671 1
= 4678 4679
+ 1 728
= 1382 4681
spec 15 471 1034
spec 4682 4535 4683
refl 4676
law 4685
subst 4680 4675 4666 4684 4686
+ 4672 1
+ 4671 1382
= 4688 4689
* 111 3800
+ 4691 5
+ 4692 1
+ 4691 8
= 4693 4694
all 4695
spec 23 4665 1034
spec 4696 471 4697
spec 4690 4535 4698
subst 4674 4676 4667 4687 4699
+ 4669 4521
+ 4672 3805
= 4702 4688
refl 4701
law 4704
subst 4703 4521 4535 4587 4705
= 4528 1
+ 471 4665
spec 4682 4665 4683
= 4528 1382
spec 4585 5 4586
refl 4131
law 4712
subst 4710 1745 4665 4711 4713
subst 4707 4708 4669 4709 4714
subst 4660 4131 4669 4715 4662
subst 4530 4701 4670 4706 4716
subst 4530 4670 4667 4700 4717
subst 4668 4527 4667 4718 4662
+ 4666 4665
+ 4545 728
+ 4721 4671
= 4722 1
+ 4535 4669
+ 4545 4679
+ 4545 1
+ 4671 4726
= 4725 4727
* 126 3800
+ 4729 8
+ 4729 1
+ 5 4731
= 4730 4732
all 4733
spec 34 4535 1034
spec 4734 4665 4735
spec 4728 471 4736
+ 4535 4708
+ 728 4671
+ 4545 4739
= 4740 4726
refl 4738
law 4742
subst 4741 4708 4669 4709 4743
+ 4721 1
+ 4545 1382
= 4745 4746
+ 4729 5
+ 4748 1
= 4749 4730
all 4750
spec 23 4535 1034
spec 4751 471 4752
spec 4747 4665 4753
subst 4723 4738 4724 4744 4754
subst 4723 4724 4667 4737 4755
+ 4666 1745
+ 4721 4518
= 4758 4745
refl 4757
law 4760
subst 4759 1745 4665 4711 4761
+ 1 4518
= 4525 4763
= 4524 1
= 4524 1382
refl 4522
law 4767
subst 4766 4521 4535 4587 4768
subst 4765 4675 4666 4684 4769
refl 4523
law 4771
subst 4764 4522 4666 4770 4772
subst 4526 4757 4720 4762 4773
subst 4526 4720 4667 4756 4774
subst 4526 4667 4527 4719 4775
subst 4526 4527 4509 4664 4776
= 4519 4763
refl 4515
law 4779
subst 4778 4514 4522 1034 4780
subst 4520 4523 4509 4777 4781
* 111 1399
+ 4783 728
+ 4665 4784
= 1 4519
+ 4784 4665
* 126 3499
+ 4788 1399
+ 4789 4671
= 4790 1
+ 4665 728
+ 4783 4792
+ 4788 4679
+ 4788 1
+ 4671 4795
= 4794 4796
* 471 3800
+ 4798 8
+ 4798 1
+ 5 4800
= 4799 4801
all 4802
spec 34 4783 1034
spec 4803 4665 4804
spec 4797 728 4805
+ 728 4665
+ 4783 4807
+ 1399 4671
+ 4788 4809
= 4810 4795
+ 1 1399
= 1406 4812
spec 15 728 1034
spec 4813 4665 4814
refl 4808
law 4816
subst 4811 4807 4792 4815 4817
+ 4789 1
+ 4788 1406
= 4819 4820
+ 4798 5
+ 4822 1
= 4823 4799
all 4824
spec 23 4783 1034
spec 4825 728 4826
spec 4821 4665 4827
subst 4791 4808 4793 4818 4828
subst 4791 4793 4785 4806 4829
+ 4784 1745
+ 4789 4518
= 4832 4819
refl 4831
law 4834
subst 4833 1745 4665 4711 4835
= 4517 1
+ 728 4783
spec 4813 4783 4814
= 4517 1406
spec 4585 111 4586
refl 4514
law 4842
subst 4840 4513 4783 4841 4843
subst 4837 4838 4784 4839 4844
subst 4778 4514 4784 4845 4780
subst 4520 4831 4787 4836 4846
subst 4520 4787 4785 4830 4847
subst 4786 4515 4785 4848 4780
+ 4665 4783
+ 728 4850
+ 4671 4788
+ 1399 4852
= 4853 1
+ 4665 4838
+ 1399 4788
+ 4671 4856
= 4857 4679
refl 4855
law 4859
subst 4858 4838 4784 4839 4860
+ 1399 4679
+ 4671 1406
= 4862 4863
+ 3499 8
+ 3499 1
+ 5 4866
= 4865 4867
all 4868
spec 34 728 1034
spec 4869 4665 4870
spec 4864 4783 4871
subst 4854 4855 4785 4861 4872
= 4500 1406
= 4499 1
* 1399 623
* 3499 561
= 4877 1
+ 1745 4513
+ 4518 4516
= 4880 1
+ 4665 4513
+ 4671 4516
= 4883 4679
refl 4882
law 4885
subst 4884 4513 4783 4841 4886
+ 1 4516
= 4880 4888
refl 4879
law 4890
subst 4889 1745 4665 4711 4891
subst 4881 4882 4850 4887 4892
* 3499 25
+ 4518 3559
= 4894 4895
spec 4604 5 4605
spec 4896 111 4897
subst 4878 4879 4850 4893 4898
= 4499 3559
+ 1 126
= 127 4901
spec 15 111 1034
spec 4902 5 4903
refl 4506
law 4905
subst 4900 134 623 4904 4906
subst 4875 4876 4850 4899 4907
refl 4507
law 4909
subst 4874 4506 4850 4908 4910
subst 4512 4851 4785 4873 4911
subst 4512 4785 4515 4849 4912
subst 4512 4515 4509 4782 4913
mp 4510 4511 4914
intro 4915
mp 4504 4505 4916
intro 4917
mp 4498 1034 4918
intro 4919
gen 4920
mp 4478 1034 4921
intro 4922
dne 4923
mp 4489 1034 4924
intro 4925
gen 4926
mp 4481 1034 4927
intro 4928
dne 4929
mp 4359 1034 4930
intro 4931
gen 4932
mp 578 1034 4933
intro 4934
dne 4935
mp 4352 1034 4936
intro 4937
gen 4938
mp 581 1034 4939
intro 4940
dne 4941
intro 4942
intro 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 664 4475 4948
intro 4949
imp 1003 513
imp 120 4951
spec 213 5 1034
spec 4952 1 4953
+ 5 126
= 492 4955
imp 4956 83
all 4957
imp 4958 83
imp 4959 120
imp 658 4960
+ 5 471
= 168 4962
imp 4963 83
all 4964
imp 4965 83
imp 4966 107
imp 3154 4967
all 4968
spec 631 17 1034
spec 4969 5 4970
spec 4961 1 4971
mp 452 4972 1034
= 112 623
imp 4974 83
all 4975
imp 4976 83
= 127 5
imp 4978 83
all 4979
imp 4980 83
imp 4981 2791
imp 3388 4982
= 470 17
imp 4984 83
all 4985
imp 4986 83
imp 107 3236
imp 4987 4988
all 4989
spec 124 6 1034
spec 4990 17 4991
spec 4983 42 4992
mp 636 4993 1034
spec 4975 1 1034
mp 2607 4995 4612
intro 4996
mp 4977 4994 4997
mp 627 4973 4998
mp 107 4954 4999
= 7 564
imp 5001 83
all 5002
imp 5003 83
= 168 4955
imp 5005 83
all 5006
imp 5007 83
imp 5008 107
imp 651 5009
spec 4969 1 4970
spec 5010 5 5011
+ 126 565
= 3301 5013
imp 5014 83
all 5015
imp 5016 83
imp 5017 83
all 5018
imp 5019 83
imp 658 5020
= 4163 3139
imp 5022 83
all 5023
imp 5024 83
imp 5025 83
all 5026
imp 5027 83
imp 3154 5028
all 5029
spec 464 17 1034
spec 5030 5 5031
spec 5021 1 5032
mp 452 5033 1034
mp 461 5012 5034
= 112 564
imp 5036 83
all 5037
imp 5038 83
imp 4981 185
imp 3104 5040
+ 5 17
imp 107 2791
imp 3100 5043
all 5044
spec 124 192 1034
spec 5045 17 5046
spec 5041 5042 5047
mp 249 5048 1034
= 18 5042
spec 5037 5 1034
spec 4610 5 4611
mp 5050 5051 5052
intro 5053
mp 5039 5049 5054
mp 5004 5035 5055
mp 203 5000 5056
intro 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
mp 642 4950 5063
intro 5064
= 168 17
imp 5066 83
all 5067
imp 5068 83
spec 180 5 1034
+ 623 1
= 5071 17
imp 5072 83
all 5073
imp 5074 83
= 492 561
imp 5076 83
all 5077
imp 5078 83
+ 561 1
= 5080 5
imp 5081 83
all 5082
imp 5083 83
imp 5084 2791
imp 5079 5085
spec 4990 42 4991
spec 5086 5 5087
mp 627 5088 1034
imp 185 5084
imp 651 5090
+ 17 471
+ 5092 1
= 5093 5
imp 5094 83
all 5095
imp 5096 83
imp 185 5097
imp 3154 5098
all 5099
spec 621 17 1034
spec 5100 1 5101
spec 5091 5 5102
mp 461 5103 5034
imp 2111 249
spec 467 5 1034
spec 5105 1 5106
mp 199 5107 1034
mp 332 5104 5108
mp 5075 5089 5109
mp 5069 5070 5110
intro 5111
dne 5112
intro 5113
intro 5114
gen 5115
gen 5116
gen 5117
mp 632 5065 5118
intro 5119
= 25 167
imp 5121 83
all 5122
imp 5123 83
= 112 227
imp 5125 83
all 5126
imp 5127 83
imp 2791 120
imp 5128 5129
imp 107 4981
imp 1012 5131
all 5132
spec 124 5 1034
spec 5133 6 5134
spec 5130 1 5135
spec 101 5 1034
mp 5124 5136 5137
mp 185 5138 1034
+ 111 126
+ 5140 1
= 5141 17
imp 5142 83
all 5143
imp 5144 83
= 158 17
imp 5146 83
all 5147
imp 5148 83
= 5141 134
imp 5150 83
all 5151
imp 5152 83
+ 126 471
+ 5154 1
= 5155 132
imp 5156 83
all 5157
imp 5158 83
= 133 5
imp 5160 83
all 5161
imp 5162 83
= 5155 5
imp 5164 83
all 5165
imp 5166 83
imp 5163 5167
imp 5159 5168
+ 471 728
+ 5170 1
= 5171 17
imp 5172 83
all 5173
imp 5174 83
= 5171 5
imp 5176 83
all 5177
imp 5178 83
imp 107 5179
imp 5175 5180
all 5181
spec 124 564 1034
spec 5182 25 5183
spec 5169 5 5184
= 112 111
imp 5186 83
all 5187
imp 5188 83
= 127 126
imp 5190 83
all 5191
imp 5192 83
= 5155 1379
imp 5194 83
all 5195
imp 5196 83
imp 1468 5197
imp 5193 5198
= 1265 471
imp 5200 83
all 5201
imp 5202 83
+ 1727 1
+ 471 5
= 5204 5205
imp 5206 83
all 5207
imp 5208 83
imp 107 5209
imp 5203 5210
all 5211
= 1382 111
imp 5213 83
all 5214
imp 5215 83
+ 728 17
+ 5217 1
= 5218 134
imp 5219 83
all 5220
imp 5221 83
imp 107 5222
imp 5216 5223
all 5224
all 5225
spec 143 17 1034
spec 5226 17 5227
spec 5212 111 5228
spec 5199 1 5229
spec 91 17 1034
mp 5189 5230 5231
imp 191 1468
imp 1739 5233
spec 559 111 1034
spec 5234 1 5235
mp 928 5236 1785
mp 191 5237 1034
mp 4981 5232 5238
mp 5153 5185 5239
= 134 1
imp 5241 5163
spec 109 25 1034
spec 5242 5 5243
mp 104 5244 1034
mp 5149 5240 5245
intro 5246
= 111 1
imp 5248 83
imp 3236 5249
spec 188 17 1034
spec 5250 5 5251
mp 3100 5252 1034
= 4405 1
= 4405 112
subst 355 1 0 1034 1501
refl 2614
law 5257
subst 5255 0 1 5256 5258
subst 5254 25 5 1034 5259
= 1 4405
subst 5261 2614 17 4396 5258
subst 5248 2614 5 5260 5262
mp 37 5253 5263
intro 5264
mp 191 5247 5265
mp 5145 1034 5266
intro 5267
gen 5268
mp 106 5139 5269
intro 5270
dne 5271
intro 5272
intro 5273
gen 5274
gen 5275
gen 5276
mp 622 5120 5277
intro 5278
imp 3601 928
spec 440 17 1034
spec 5280 1 5281
+ 596 442
+ 4405 444
= 5283 5284
imp 5285 83
all 5286
imp 5287 83
imp 5288 83
all 5289
imp 5290 83
+ 564 562
+ 2614 565
= 5292 5293
imp 5294 83
all 5295
imp 5296 83
imp 5297 83
all 5298
imp 5299 83
= 643 3402
imp 5301 83
all 5302
imp 5303 83
imp 5304 83
all 5305
imp 5306 83
imp 5300 5307
+ 561 729
+ 564 731
= 5309 5310
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
all 5315
imp 5316 83
imp 5317 3146
all 5318
+ 561 1745
+ 564 1747
= 5320 5321
imp 5322 83
all 5323
imp 5324 83
imp 5325 83
all 5326
imp 5327 83
= 3987 4178
imp 5329 83
all 5330
imp 5331 83
imp 5332 83
all 5333
imp 5334 83
imp 5328 5335
all 5336
all 5337
spec 586 17 1034
spec 5338 1 5339
spec 5319 0 5340
spec 5308 5 5341
+ 126 111
+ 5343 562
= 5344 644
imp 5345 83
all 5346
imp 5347 83
imp 5348 83
all 5349
imp 5350 83
= 1 2614
refl 2146
law 5353
subst 5352 2146 5 2618 5354
refl 8
law 5356
spec 5021 8 5032
mp 604 5358 1034
subst 5020 8 8 5357 5359
subst 5351 5 2146 5355 5360
mp 5291 5342 5361
mp 3289 5282 5362
intro 5363
mp 605 1034 5364
= 5283 454
imp 5366 83
all 5367
imp 5368 83
imp 5369 83
all 5370
imp 5371 83
+ 5343 565
= 3301 5373
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
all 5378
imp 5379 83
imp 5351 5380
spec 5030 8 5031
spec 5381 5 5382
+ 126 0
+ 5384 565
= 3301 5385
imp 5386 83
all 5387
imp 5388 83
imp 5389 83
all 5390
imp 5391 83
imp 5307 5300
imp 3146 5317
all 5394
imp 5335 5328
all 5396
all 5397
spec 591 17 1034
spec 5398 1 5399
spec 5395 0 5400
spec 5393 5 5401
spec 3602 1 3603
mp 415 5403 1034
mp 3289 5402 5404
subst 5392 8 8 5357 5405
subst 5351 2146 5 2618 5406
mp 5372 5383 5407
intro 5408
mp 606 5365 5409
intro 5410
gen 5411
gen 5412
gen 5413
mp 612 5279 5414
intro 5415
= 443 3282
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
all 5421
imp 5422 83
* 111 0
+ 17 5424
= 5425 427
imp 5426 83
all 5427
imp 5428 83
spec 5421 0 1034
= 4456 3053
spec 5427 1 1034
= 5425 1
= 147 1
+ 0 147
= 1 5435
= 5435 1
+ 0 2733
spec 3 2733 1034
= 5435 2
* 1 111
= 309 5441
spec 66 17 1034
spec 5442 1 5443
refl 3053
law 5445
subst 5440 70 2733 5444 5446
subst 5437 5438 2733 5439 5447
subst 5436 3053 2733 5448 5446
subst 5434 2733 3053 5449 5444
= 1 147
refl 70
law 5452
subst 5451 70 5 1034 5453
subst 513 70 3053 5450 5454
= 5425 25
mul0 17
law 5457
refl 4456
law 5459
subst 5456 3678 0 5458 5460
subst 5433 2146 5 2618 5461
subst 5433 5 3053 5455 5462
mp 5431 5432 5463
intro 5464
mp 5429 5430 5465
intro 5466
mp 5423 1034 5467
intro 5468
gen 5469
mp 437 1034 5470
intro 5471
dne 5472
intro 5473
gen 5474
gen 5475
mp 595 5416 5476
intro 5477
+ 111 471
+ 5479 729
+ 5140 731
= 5480 5481
imp 5482 83
all 5483
imp 5484 83
imp 5485 83
all 5486
imp 5487 83
+ 126 728
+ 5489 1745
+ 5154 1747
= 5490 5491
imp 5492 83
all 5493
imp 5494 83
imp 5495 83
all 5496
imp 5497 83
* 728 17
+ 5479 5499
= 5500 5481
imp 5501 83
all 5502
imp 5503 83
spec 5496 5 1034
spec 5502 1 1034
= 5500 1
+ 17 574
+ 471 5499
+ 111 5509
= 5510 1
+ 17 575
+ 111 3138
= 5513 1
* 1 471
+ 5515 564
+ 5140 729
= 1 5517
= 5517 1
+ 564 5515
* 5 728
+ 5140 5521
= 5522 1
+ 5515 111
+ 17 5524
+ 5521 1
+ 111 5526
+ 5521 112
= 5527 5528
+ 126 8
+ 5 127
= 5530 5531
all 5532
spec 34 17 1034
spec 5533 5515 5534
spec 5529 111 5535
+ 111 5515
+ 17 5537
+ 126 5521
+ 111 5539
= 5540 112
spec 4902 5515 4903
refl 5538
law 5543
subst 5541 5537 5524 5542 5544
+ 111 127
= 5141 5546
+ 1379 1
= 5548 5530
all 5549
spec 23 17 1034
spec 5550 111 5551
spec 5547 5515 5552
subst 5523 5538 5525 5545 5553
subst 5523 5525 5516 5536 5554
= 5517 5141
* 1 728
= 731 5557
spec 66 471 1034
spec 5558 1 5559
refl 566
law 5561
subst 5556 565 5515 5560 5562
subst 5519 5520 5516 5555 5563
subst 5518 566 5516 5564 5562
= 5513 112
= 3138 1
= 3138 127
refl 575
law 5569
subst 5568 565 5515 5560 5570
subst 5567 5537 5524 5542 5571
refl 5512
law 5573
subst 5566 575 5524 5572 5574
subst 5514 5525 5516 5536 5575
subst 5514 5516 566 5565 5576
= 5510 112
refl 5508
law 5579
subst 5578 574 575 1034 5580
subst 5511 5512 566 5577 5581
* 5 471
+ 5583 561
= 1 5510
+ 5583 126
+ 17 5586
* 17 728
+ 5588 1
+ 111 5589
+ 5588 112
= 5590 5591
spec 5533 5583 5534
spec 5592 126 5593
= 5509 1
+ 126 5583
spec 4556 5583 4557
= 5509 1265
spec 5558 5 5559
refl 574
law 5600
subst 5598 562 5583 5599 5601
subst 5595 5596 5586 5597 5602
subst 5578 574 5586 5603 5580
subst 5511 5587 5584 5594 5604
subst 5585 5508 5584 5605 5580
+ 561 5583
+ 5479 5588
= 5608 1
+ 17 5596
+ 471 5588
+ 111 5611
= 5612 112
refl 5610
law 5614
subst 5613 5596 5586 5597 5615
+ 5479 1
+ 111 1265
= 5617 5618
spec 5550 126 5551
spec 5619 5583 5620
subst 5609 5610 5587 5616 5621
subst 5609 5587 5584 5594 5622
= 5500 5617
refl 563
law 5625
subst 5624 562 5583 5599 5626
subst 5507 5607 5584 5623 5627
subst 5507 5584 5508 5606 5628
subst 5507 5508 566 5582 5629
mp 567 5506 5630
intro 5631
mp 5504 5505 5632
intro 5633
mp 5498 1034 5634
intro 5635
gen 5636
mp 578 1034 5637
intro 5638
dne 5639
mp 5488 1034 5640
intro 5641
gen 5642
mp 581 1034 5643
intro 5644
dne 5645
intro 5646
gen 5647
gen 5648
gen 5649
gen 5650
mp 592 5478 5651
intro 5652
= 5509 732
imp 5654 83
all 5655
imp 5656 83
spec 4128 5 1034
spec 5655 1 1034
= 5508 5512
+ 1 5509
+ 1 3138
= 5661 5662
= 5509 3138
imp 5663 5664
+ 1 4514
= 5666 13
= 4514 5
imp 5667 5668
all 5669
spec 46 574 1034
spec 5670 575 5671
spec 5665 17 5672
= 1 5513
subst 5674 5512 5516 5576 5574
subst 5519 5516 5512 5675 5564
subst 5507 566 5512 5676 1034
= 1 5500
subst 5678 563 5584 5628 5626
subst 5511 5584 563 5679 5605
subst 5511 563 5512 5677 5680
mp 5660 5673 5681
mp 576 5659 5682
intro 5683
mp 5657 5658 5684
intro 5685
mp 4130 1034 5686
intro 5687
gen 5688
mp 569 1034 5689
intro 5690
dne 5691
mp 739 1034 5692
intro 5693
gen 5694
mp 572 1034 5695
intro 5696
dne 5697
intro 5698
gen 5699
gen 5700
gen 5701
gen 5702
mp 587 5653 5703
intro 5704
+ 147 1
= 5706 17
imp 5707 83
all 5708
imp 5709 83
= 112 147
imp 5711 83
all 5712
imp 5713 83
= 127 145
imp 5715 83
all 5716
imp 5717 83
= 146 5
imp 5719 83
all 5720
imp 5721 83
imp 5722 4981
imp 5718 5723
imp 107 1468
imp 1269 5725
all 5726
spec 124 17 1034
spec 5727 70 5728
spec 5724 5 5729
= 127 442
imp 5731 83
all 5732
imp 5733 83
imp 219 5734
spec 555 17 1034
spec 5735 1 5736
spec 3900 1 3901
spec 96 1 1034
mp 96 5738 5739
subst 190 0 1 1034 2158
mp 190 1034 5741
intro 5742
mp 3012 5740 5743
mp 219 5737 5744
mp 5714 5730 5745
imp 5434 5722
spec 109 70 1034
spec 5747 5 5748
mp 435 5749 1034
mp 5710 5746 5750
intro 5751
= 147 309
subst 5753 1 0 1034 5453
subst 5434 3678 0 5458 5754
subst 513 70 0 5755 5454
mp 265 1034 5756
intro 5757
mp 191 5752 5758
mp 116 1034 5759
intro 5760
gen 5761
mp 437 1034 5762
intro 5763
dne 5764
intro 5765
intro 5766
gen 5767
gen 5768
mp 560 5705 5769
intro 5770
* 17 51
+ 5772 1
= 5773 69
imp 5774 83
all 5775
imp 5776 83
= 25 5772
imp 5778 83
all 5779
imp 5780 83
* 111 51
= 112 5782
imp 5783 83
all 5784
imp 5785 83
+ 5782 1
= 5787 5
imp 5788 83
all 5789
imp 5790 83
imp 5791 120
imp 5786 5792
* 5 51
spec 5133 5794 5134
spec 5793 59 5795
= 5 5794
imp 513 120
spec 109 5 1034
spec 5798 5794 5799
= 1 5772
spec 53 5 1034
refl 5794
law 5803
subst 5801 5794 5 5802 5804
mp 5797 5800 5805
mp 5781 5796 5806
= 25 17
imp 5808 83
all 5809
imp 5810 83
= 5787 147
imp 5812 83
all 5813
imp 5814 83
imp 219 5815
imp 5189 5816
= 146 442
imp 5818 83
all 5819
imp 5820 83
imp 107 5821
imp 5193 5822
all 5823
= 1265 111
imp 5825 83
all 5826
imp 5827 83
+ 3733 1
= 5829 147
imp 5830 83
all 5831
imp 5832 83
imp 107 5833
imp 5828 5834
all 5835
all 5836
spec 156 5 1034
spec 5837 5 5838
spec 5824 51 5839
spec 5817 1 5840
spec 91 5 1034
mp 5811 5841 5842
mp 219 5843 1034
mp 5777 5807 5844
intro 5845
gen 5846
gen 5847
mp 556 5771 5848
intro 5849
= 5706 126
imp 5851 83
imp 274 5852
imp 5853 83
imp 5854 83
all 5855
imp 5856 83
imp 270 5857
imp 5858 83
imp 3331 5859
imp 5860 83
imp 5861 83
all 5862
imp 2335 83
imp 249 5864
imp 5865 83
imp 5866 83
all 5867
imp 5868 83
imp 297 5869
imp 5870 83
imp 293 5871
imp 5872 83
imp 5873 83
all 5874
imp 5875 83
spec 305 17 1034
spec 5876 5 5877
= 443 3314
imp 5879 83
all 5880
imp 5881 83
imp 5882 83
all 5883
imp 5884 83
spec 5883 1 1034
+ 111 3678
= 4457 5887
spec 540 0 1034
= 426 1
+ 147 17
= 5891 1
+ 126 5424
= 1 5893
= 5893 1
= 5893 127
refl 5887
law 5897
subst 5896 3678 0 5458 5898
subst 5895 4405 111 4407 5899
subst 5894 5887 111 5900 5898
= 146 471
imp 5902 83
imp 506 5903
imp 5904 83
imp 5905 83
all 5906
imp 5907 83
imp 3355 5908
imp 5909 83
imp 3649 5910
imp 5911 83
imp 3350 1967
= 3356 471
imp 5914 83
all 5915
imp 5916 83
imp 5917 83
imp 274 5918
imp 5919 83
imp 3355 5920
imp 5921 83
imp 5913 5922
imp 5923 83
imp 5924 5851
imp 5912 5925
imp 692 265
= 5829 728
imp 5928 83
imp 3486 5929
imp 5930 83
imp 5931 83
all 5932
imp 5933 83
imp 698 5934
imp 5935 83
imp 5927 5936
imp 5937 83
imp 692 2322
= 716 728
imp 5940 83
all 5941
imp 5942 83
imp 5943 83
imp 506 5944
imp 5945 83
imp 698 5946
imp 5947 83
imp 5939 5948
imp 5949 83
imp 5950 508
imp 5938 5951
all 5952
= 276 1399
imp 5954 83
imp 274 5955
imp 5956 83
imp 5957 83
all 5958
imp 5959 83
imp 270 5960
imp 5961 83
imp 266 5962
imp 5963 83
= 1 728
imp 264 5965
= 310 1399
imp 5967 83
all 5968
imp 5969 83
imp 5970 83
imp 249 5971
imp 5972 83
imp 270 5973
imp 5974 83
imp 5966 5975
imp 5976 83
= 250 728
imp 5977 5978
imp 5964 5979
all 5980
all 5981
spec 536 111 1034
spec 5982 17 5983
spec 5953 1 5984
spec 5926 5 5985
mp 5861 5986 1034
mp 764 5987 1034
subst 5892 111 5887 5901 5988
+ 2733 5
= 1 5891
= 5891 42
refl 333
law 5993
subst 5992 70 2733 5444 5994
subst 5991 333 5990 5995 5994
+ 5 2733
spec 2607 2733 2608
= 426 25
refl 4457
law 6000
subst 5999 70 2733 5444 6001
subst 5890 5997 5990 5998 6002
subst 5890 5990 333 5996 6003
subst 5890 333 5887 5989 6004
mp 5888 5889 6005
intro 6006
mp 542 5886 6007
intro 6008
mp 5885 1034 6009
intro 6010
gen 6011
mp 5863 5878 6012
intro 6013
dne 6014
intro 6015
gen 6016
gen 6017
gen 6018
mp 549 5850 6019
intro 6020
imp 3350 264
+ 497 1
= 6023 471
imp 6024 83
imp 506 6025
imp 6026 83
imp 6027 83
all 6028
imp 6029 83
imp 3355 6030
imp 6031 83
imp 6022 6032
imp 6033 83
imp 5924 280
imp 6034 6035
imp 3355 6036
imp 5950 511
imp 5938 6038
imp 698 6039
all 6040
imp 5978 83
imp 249 6042
imp 6043 83
imp 5977 6044
imp 5964 6045
imp 270 6046
all 6047
all 6048
spec 530 111 1034
spec 6049 17 6050
spec 6041 5 6051
spec 6037 1 6052
mp 270 6053 3952
mp 287 6054 1034
mp 321 6055 1034
mp 251 1034 1034
intro 6057
intro 6058
mp 253 6056 6059
intro 6060
dne 6061
mp 251 1034 6062
intro 6063
+ 275 5
= 6065 1
spec 3 1 1034
= 6065 13
= 275 1
= 275 2733
refl 69
law 6071
subst 6070 17 0 1034 6072
subst 6069 675 0 4409 6073
refl 250
law 6075
subst 6068 69 0 6074 6076
subst 6066 2 1 6067 6077
subst 6066 1 111 3963 6078
mp 251 1034 6079
intro 6080
mp 3704 6064 6081
intro 6082
dne 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
gen 6089
mp 537 6021 6090
intro 6091
mp 284 1034 1034
intro 6093
intro 6094
mp 286 1034 6095
intro 6096
dne 6097
mp 270 6098 1034
= 6065 126
imp 6100 83
imp 3104 6101
imp 6102 83
* 471 126
+ 6104 1
= 6105 728
imp 6106 83
imp 3486 6107
imp 6108 83
= 5 17
imp 6110 83
imp 5248 6111
+ 497 5
= 6113 471
imp 6114 83
imp 702 6115
imp 6116 83
+ 6104 17
= 6118 728
imp 6119 83
imp 3999 6120
imp 6121 83
imp 3743 3795
imp 6122 6123
= 470 1399
imp 6125 83
all 6126
imp 6127 83
* 728 471
+ 6129 111
= 6130 1399
imp 6131 83
imp 6128 6132
imp 6133 83
= 471 5
imp 6135 5249
imp 6136 83
imp 3766 6137
imp 6134 6138
all 6139
* 1399 728
+ 6141 17
= 6142 3499
imp 6143 83
imp 3777 6144
imp 6145 83
= 728 5
imp 6147 514
imp 6148 83
imp 3792 6149
imp 6146 6150
all 6151
all 6152
spec 3824 111 3841
spec 6153 5 6154
spec 6140 1 6155
spec 6124 17 6156
mp 6117 6157 1034
mp 3716 6158 1034
mp 6110 1034 1034
intro 6160
intro 6161
mp 6112 6159 6162
intro 6163
dne 6164
subst 6109 5 17 6165 1034
intro 6166
mp 3716 6167 3857
mp 502 1034 6168
intro 6169
gen 6170
mp 3709 1034 6171
intro 6172
dne 6173
intro 6174
mp 3710 6175 3871
intro 6176
mp 3104 6177 3879
intro 6178
mp 3355 3892 1034
mp 3713 6179 6180
intro 6181
mp 277 1034 1034
intro 6183
intro 6184
mp 279 1034 6185
intro 6186
dne 6187
mp 277 6182 6188
intro 6189
mp 274 1034 1034
intro 6191
intro 6192
mp 279 1034 6193
intro 6194
dne 6195
mp 274 6190 6196
intro 6197
mp 280 6198 1034
mp 6103 1034 6199
intro 6200
gen 6201
mp 282 6099 6202
intro 6203
dne 6204
intro 6205
intro 6206
intro 6207
gen 6208
gen 6209
gen 6210
gen 6211
mp 531 6092 6212
intro 6213
= 471 192
imp 6215 83
all 6216
spec 220 126 1034
spec 3238 126 3243
mp 3228 6219 3253
intro 3855
intro 6221
mp 501 1034 6222
intro 6223
dne 6224
mp 496 6220 6225
mp 698 6218 6226
= 126 17
imp 512 83
imp 6228 6229
imp 6230 83
= 470 6
imp 6232 83
all 6233
imp 6234 83
* 192 126
+ 6236 111
= 6237 728
imp 6238 83
imp 6235 6239
imp 6240 83
* 192 17
+ 6242 5
= 6243 728
imp 6244 83
imp 172 6245
imp 6246 83
= 112 471
imp 6248 83
all 6249
imp 6250 83
= 1382 5
imp 6252 83
all 6253
imp 6254 83
= 8 728
imp 6256 83
all 6257
imp 6258 83
imp 6259 3767
imp 6255 6260
spec 213 126 1034
spec 6261 17 6262
= 492 167
imp 6264 83
all 6265
imp 6266 83
* 6 111
+ 6268 17
= 6269 1399
+ 58 126
= 6271 1399
imp 6272 1259
imp 6270 6273
imp 6267 6274
= 470 227
imp 6276 83
all 6277
imp 6278 83
* 167 5
+ 6280 111
= 6281 3499
* 167 1
+ 6283 471
= 6284 3499
imp 6285 203
imp 6282 6286
imp 6279 6287
all 6288
= 3728 469
imp 6290 83
all 6291
imp 6292 83
* 227 5
+ 6294 126
= 6295 3800
+ 232 17
= 6297 3800
imp 6298 203
imp 6296 6299
imp 6293 6300
all 6301
all 6302
= 478 3825
= 481 3825
imp 6305 203
imp 6304 6306
imp 476 6307
all 6308
all 6309
all 6310
v n11
= 478 6312
= 481 6312
imp 6314 203
imp 6313 6315
imp 476 6316
all 6317
all 6318
all 6319
all 6320
spec 490 728 1034
spec 6321 1 6322
spec 6311 5 6323
spec 6303 111 6324
spec 6289 17 6325
spec 6275 126 6326
mp 172 6327 1034
mp 6244 6328 1034
mp 6238 6329 1034
mp 5828 6263 6330
= 3728 167
imp 6332 83
all 6333
imp 6334 83
* 6 471
+ 6336 126
= 6337 1399
+ 58 17
= 6339 1399
imp 6340 6259
imp 6338 6341
imp 6335 6342
= 3751 227
imp 6344 83
all 6345
imp 6346 83
+ 6280 471
= 6348 3499
+ 6283 111
= 6350 3499
imp 6351 203
imp 6349 6352
imp 6347 6353
all 6354
s 1399
+ 6356 1
= 6357 469
imp 6358 83
all 6359
imp 6360 83
+ 6294 728
= 6362 3800
imp 6363 6299
imp 6361 6364
all 6365
all 6366
spec 6311 111 6323
spec 6367 5 6368
spec 6355 126 6369
spec 6343 17 6370
mp 6235 6371 1034
mp 6238 6372 1034
mp 6244 6373 1034
mp 6251 6331 6374
mp 6228 1034 6375
+ 6236 5
= 6237 6377
= 4901 42
imp 6379 6228
= 4555 13
imp 6381 6135
all 6382
spec 46 111 1034
spec 6383 5 6384
spec 6380 6236 6385
= 6337 1
= 1399 1
= 6269 6339
refl 126
law 6390
subst 2322 126 17 6375 6391
refl 6243
law 6393
subst 6389 17 126 6392 6394
= 1 6269
subst 6396 6243 728 1034 6394
subst 6388 6243 6377 6395 6397
subst 6387 728 6377 6398 1034
mp 6378 6386 6399
mp 512 6376 6400
intro 6401
intro 6402
mp 6244 1034 1034
intro 6404
intro 6405
mp 6246 1034 6406
intro 6407
dne 6408
mp 6244 6403 6409
intro 6410
mp 172 1034 1034
intro 6412
intro 6413
mp 6246 1034 6414
intro 6415
dne 6416
mp 172 6411 6417
intro 6418
+ 5441 17
= 6420 1399
imp 6421 83
imp 2791 6422
imp 6423 83
subst 6424 471 192 1034 1034
mp 6247 6419 6425
intro 6426
mp 6238 1034 1034
intro 6428
intro 6429
mp 6240 1034 6430
intro 6431
dne 6432
mp 6238 6427 6433
intro 6434
mp 6235 1034 1034
intro 6436
intro 6437
mp 6240 1034 6438
intro 6439
dne 6440
mp 6235 6435 6441
intro 6442
= 3728 5
imp 6444 83
all 6445
imp 6446 83
+ 5515 126
= 6448 1399
imp 6449 83
imp 6447 6450
imp 6451 83
subst 6452 471 192 1034 1034
mp 6241 6443 6453
mp 6231 1034 6454
intro 6455
gen 6456
mp 6217 6227 6457
intro 6458
dne 6459
intro 6460
intro 6461
gen 6462
gen 6463
gen 6464
gen 6465
gen 6466
gen 6467
mp 524 6214 6468
intro 6469
* 472 17
+ 6471 126
s 6472
+ 6473 1
= 6474 6472
imp 6475 83
all 6476
imp 6477 83
spec 180 478 1034
* 472 5
+ 6480 111
+ 6481 1
= 6482 6472
imp 6483 83
all 6484
imp 6485 83
= 6474 6481
imp 6487 83
all 6488
imp 6489 83
* 3750 111
+ 6491 471
s 6492
+ 6493 1
* 3750 17
+ 6495 126
= 6494 6496
imp 6497 83
all 6498
imp 6499 83
+ 6496 1
= 6501 5
imp 6502 83
all 6503
imp 6504 83
= 6494 5
imp 6506 83
all 6507
imp 6508 83
imp 6505 6509
imp 6500 6510
* 6356 126
+ 6512 728
s 6513
+ 6514 1
= 6515 17
imp 6516 83
all 6517
imp 6518 83
= 6515 5
imp 6520 83
all 6521
imp 6522 83
imp 107 6523
imp 6519 6524
all 6525
s 478
spec 124 6527 1034
spec 6526 481 6528
spec 6511 478 6529
+ 6471 472
+ 6531 1
= 6532 6481
imp 6533 83
all 6534
imp 6535 83
= 6474 6531
imp 6537 83
all 6538
imp 6539 83
+ 6491 3750
= 6494 6541
imp 6542 83
all 6543
imp 6544 83
+ 6541 1
= 6546 5
imp 6547 83
all 6548
imp 6549 83
imp 6550 6509
imp 6545 6551
+ 477 469
spec 6526 6553 6528
spec 6552 481 6554
+ 6471 469
+ 6556 1
= 6557 6531
imp 6558 83
all 6559
imp 6560 83
= 6474 6556
imp 6562 83
all 6563
imp 6564 83
+ 6491 472
= 6494 6566
imp 6567 83
all 6568
imp 6569 83
+ 6566 1
= 6571 5
imp 6572 83
all 6573
imp 6574 83
imp 6575 6509
imp 6570 6576
+ 477 227
spec 6526 6578 6528
spec 6577 6553 6579
= 6527 6578
= 6473 1
imp 6582 6509
spec 109 6527 1034
spec 6583 6578 6584
= 1 6556
addS 477 111
law 6587
refl 6578
law 6589
subst 6586 6578 6527 6588 6590
mp 6581 6585 6591
mp 6565 6580 6592
+ 6471 1
= 6594 6471
imp 6595 83
all 6596
imp 6597 83
+ 6491 1
= 6599 6491
imp 6600 83
all 6601
imp 6602 83
+ 6491 5
= 6571 6604
imp 6605 83
all 6606
imp 6607 83
imp 6447 6608
imp 6603 6609
+ 6512 1
= 6611 6512
imp 6612 83
all 6613
imp 6614 83
+ 6512 17
+ 6616 1
+ 6512 5
= 6617 6618
imp 6619 83
all 6620
imp 6621 83
imp 107 6622
imp 6615 6623
all 6624
s 3499
* 6626 471
+ 6627 1
= 6628 111
imp 6629 83
all 6630
imp 6631 83
+ 6627 17
+ 6633 1
= 6634 134
imp 6635 83
all 6636
imp 6637 83
imp 107 6638
imp 6632 6639
all 6640
all 6641
spec 143 477 1034
spec 6642 477 6643
spec 6625 227 6644
spec 6610 469 6645
spec 91 477 1034
mp 6598 6646 6647
mp 476 6648 1034
mp 6561 6593 6649
mp 6540 6555 6650
+ 6480 1
= 6652 6481
imp 6653 83
all 6654
imp 6655 83
= 6532 6480
imp 6657 83
all 6658
imp 6659 83
= 6546 6495
imp 6661 83
all 6662
imp 6663 83
+ 6495 1
= 6665 5
imp 6666 83
all 6667
imp 6668 83
imp 6669 6550
imp 6664 6670
+ 6512 6356
+ 6672 1
= 6673 17
imp 6674 83
all 6675
imp 6676 83
= 6673 5
imp 6678 83
all 6679
imp 6680 83
imp 107 6681
imp 6677 6682
all 6683
spec 124 6553 1034
spec 6684 480 6685
spec 6671 481 6686
* 472 167
+ 6688 1
= 6689 6480
imp 6690 83
all 6691
imp 6692 83
= 6532 6688
imp 6694 83
all 6695
imp 6696 83
* 3750 227
= 6546 6698
imp 6699 83
all 6700
imp 6701 83
+ 6698 1
= 6703 5
imp 6704 83
all 6705
imp 6706 83
imp 6707 6550
imp 6702 6708
* 469 6
spec 6684 6710 6685
spec 6709 480 6711
= 6553 6710
= 6531 1
imp 6714 6550
spec 109 6553 1034
spec 6715 6710 6716
= 1 6688
mulS 469 5
law 6719
refl 6710
law 6721
subst 6718 6710 6553 6720 6722
mp 6713 6717 6723
mp 6697 6712 6724
= 3728 472
imp 6726 83
all 6727
imp 6728 83
= 3751 3750
imp 6730 83
all 6731
imp 6732 83
* 3750 5
= 6703 6734
imp 6735 83
all 6736
imp 6737 83
imp 2791 6738
imp 6733 6739
= 6357 6356
imp 6741 83
all 6742
imp 6743 83
* 6356 17
+ 6745 1
* 6356 5
= 6746 6747
imp 6748 83
all 6749
imp 6750 83
imp 107 6751
imp 6744 6752
all 6753
+ 6626 1
= 6755 111
imp 6756 83
all 6757
imp 6758 83
* 6626 17
+ 6760 1
= 6761 147
imp 6762 83
all 6763
imp 6764 83
imp 107 6765
imp 6759 6766
all 6767
all 6768
spec 156 469 1034
spec 6769 469 6770
spec 6754 6 6771
spec 6740 1 6772
spec 91 469 1034
mp 6729 6773 6774
mp 185 6775 1034
mp 6693 6725 6776
mp 6660 6687 6777
= 481 481
spec 6654 17 1034
refl 481
law 6781
mp 6779 6780 6782
intro 6783
mp 6656 6778 6784
mp 6536 6651 6785
mp 6490 6530 6786
= 481 478
= 6481 1
imp 6789 6505
spec 109 481 1034
spec 6790 478 6791
= 1 6472
refl 478
law 6794
subst 6793 478 471 1034 6795
subst 6789 471 478 6796 1034
mp 6788 6792 6797
mp 6486 6787 6798
mp 6478 6479 6799
intro 6800
mp 185 6801 2825
intro 6802
dne 6803
intro 6804
intro 6805
intro 6806
gen 6807
gen 6808
gen 6809
gen 6810
gen 6811
gen 6812
mp 491 6470 6813
intro 6814
imp 355 83
spec 209 1 1034
spec 208 5 6817
mp 203 6818 2115
spec 5798 1 5799
subst 355 1 5 1034 1501
mp 103 6820 6821
mp 107 1034 6822
intro 6823
mp 6816 6819 6824
intro 6825
gen 6826
gen 6827
mp 468 6815 6828
intro 6829
= 643 5013
imp 6831 83
all 6832
imp 6833 83
imp 6834 83
all 6835
imp 6836 83
= 3138 4019
imp 6838 83
all 6839
imp 6840 83
imp 6841 83
all 6842
imp 6843 83
spec 6842 1 1034
= 445 443
spec 6832 5 1034
+ 126 3733
= 1 6848
refl 443
law 6850
subst 6849 443 445 1034 6851
mp 6846 6847 6852
intro 6853
mp 6834 6845 6854
intro 6855
mp 6844 1034 6856
intro 6857
gen 6858
mp 448 1034 6859
intro 6860
dne 6861
mp 6837 1034 6862
intro 6863
gen 6864
mp 451 1034 6865
intro 6866
dne 6867
intro 6868
gen 6869
gen 6870
gen 6871
mp 465 6830 6872
intro 6873
= 444 111
imp 6875 83
all 6876
imp 6877 83
+ 111 145
= 444 6879
imp 6880 83
all 6881
imp 6882 83
= 444 145
imp 6884 83
all 6885
imp 6886 83
= 565 1379
imp 6888 83
all 6889
imp 6890 83
= 565 126
imp 6892 83
all 6893
imp 6894 83
imp 6891 6895
imp 1739 6896
= 731 18
imp 6898 83
all 6899
imp 6900 83
= 731 17
imp 6902 83
all 6903
imp 6904 83
imp 6901 6905
imp 1759 6906
all 6907
spec 424 111 1034
spec 6908 17 6909
spec 6897 147 6910
= 147 147
spec 6885 5 1034
refl 147
law 6914
mp 6912 6913 6915
intro 6916
mp 6887 6911 6917
= 309 426
spec 6881 1 1034
= 442 1
= 1 6879
refl 426
law 6923
subst 6922 426 427 1034 6924
+ 0 442
= 1 6926
= 6926 1
+ 0 5441
spec 3 5441 1034
= 6926 2
* 1 126
= 444 6932
spec 66 111 1034
spec 6933 1 6934
refl 427
law 6936
subst 6931 309 5441 6935 6937
subst 6928 6929 5441 6930 6938
subst 6927 427 5441 6939 6937
subst 6921 5441 427 6940 6935
subst 6921 427 426 6925 6941
mp 6919 6920 6942
intro 6943
mp 6883 6918 6944
mp 6878 1034 6945
intro 6946
gen 6947
mp 430 1034 6948
intro 6949
dne 6950
mp 407 1034 6951
intro 6952
gen 6953
mp 433 1034 6954
intro 6955
dne 6956
intro 6957
gen 6958
gen 6959
mp 441 6874 6960
intro 6961
= 309 5042
imp 6963 83
all 6964
imp 6965 83
= 444 17
imp 6967 83
all 6968
imp 6969 83
= 444 18
imp 6971 83
all 6972
imp 6973 83
imp 6974 928
imp 6970 6975
= 565 17
imp 6977 83
all 6978
imp 6979 83
= 565 18
imp 6981 83
all 6982
imp 6983 83
imp 6984 1739
imp 6980 6985
all 6986
spec 419 17 1034
spec 6987 1 6988
spec 6976 5 6989
mp 415 6990 1034
spec 2607 1 2608
subst 928 8 13 6992 1034
mp 6966 6991 6993
intro 6994
intro 6995
gen 6996
gen 6997
gen 6998
mp 425 6962 6999
intro 7000
= 444 596
imp 7002 83
all 7003
= 565 111
imp 7005 83
all 7006
imp 7007 83
+ 5343 1
= 7009 126
imp 7010 83
all 7011
imp 7012 83
refl 17
law 7014
subst 307 17 0 1034 7015
spec 86 126 1034
subst 1759 0 17 7016 7017
intro 7018
= 112 0
imp 7020 83
all 7021
imp 7022 83
spec 402 17 1034
+ 0 126
= 5141 7025
imp 7026 83
all 7027
imp 7028 83
+ 0 5
= 5548 7030
imp 7031 83
all 7032
imp 7033 83
= 127 0
imp 7035 83
all 7036
imp 7037 83
imp 7034 7038
+ 5205 1
= 7040 18
imp 7041 83
all 7042
imp 7043 83
imp 7044 1269
all 7045
spec 165 17 1034
spec 7046 0 7047
spec 7039 111 7048
= 7009 7025
imp 7050 83
all 7051
imp 7052 83
= 5141 5343
imp 7054 83
all 7055
imp 7056 83
+ 471 126
= 5155 7058
imp 7059 83
all 7060
imp 7061 83
+ 7058 1
= 7063 5
imp 7064 83
all 7065
imp 7066 83
imp 7067 5167
imp 7062 7068
+ 0 111
spec 5182 596 5183
spec 7069 7070 7071
= 564 596
= 5140 1
imp 7074 5167
spec 109 564 1034
spec 7075 596 7076
= 1 5343
spec 4902 17 4903
refl 596
law 7080
subst 7078 596 564 7079 7081
mp 7073 7077 7082
mp 7057 7072 7083
= 127 7025
imp 7085 83
all 7086
imp 7087 83
= 7063 471
imp 7089 83
all 7090
imp 7091 83
imp 1468 7067
imp 7092 7093
+ 728 471
+ 7095 1
= 7096 17
imp 7097 83
all 7098
imp 7099 83
= 7096 5
imp 7101 83
all 7102
imp 7103 83
imp 107 7104
imp 7100 7105
all 7106
spec 124 596 1034
spec 7107 111 7108
spec 7094 7070 7109
mp 7013 7110 1034
= 111 7070
imp 3744 1468
spec 109 111 1034
spec 7113 7070 7114
= 1 7025
spec 3 111 1034
refl 7070
law 7118
subst 7116 7070 111 7117 7119
mp 7112 7115 7120
mp 7088 7111 7121
mp 7053 7084 7122
mp 7029 7049 7123
mp 7023 7024 7124
mp 264 7019 7125
intro 7126
= 3739 126
imp 7128 83
all 7129
imp 7130 83
= 7009 562
imp 7132 83
all 7133
imp 7134 83
= 7063 5499
imp 7136 83
all 7137
imp 7138 83
+ 5499 1
= 7140 5
imp 7141 83
all 7142
imp 7143 83
imp 7144 7067
imp 7139 7145
spec 7107 444 7108
spec 7146 111 7147
= 596 444
= 5343 1
imp 7150 7067
spec 109 596 1034
spec 7151 444 7152
= 1 562
refl 444
law 7155
subst 7154 444 596 1034 7156
mp 7149 7153 7157
mp 7135 7148 7158
= 5829 126
imp 7160 83
all 7161
imp 7162 83
= 3739 3733
imp 7164 83
all 7165
imp 7166 83
= 7140 3756
imp 7168 83
all 7169
imp 7170 83
+ 3756 1
= 7172 5
imp 7173 83
all 7174
imp 7175 83
imp 7176 7144
imp 7171 7177
+ 4513 1
= 7179 17
imp 7180 83
all 7181
imp 7182 83
= 7179 5
imp 7184 83
all 7185
imp 7186 83
imp 107 7187
imp 7183 7188
all 7189
spec 124 444 1034
spec 7190 442 7191
spec 7178 111 7192
= 1382 728
imp 7194 83
all 7195
imp 7196 83
= 7140 729
imp 7198 83
all 7199
imp 7200 83
imp 107 7201
imp 7197 7202
= 1406 1399
imp 7204 83
all 7205
imp 7206 83
+ 4521 1
= 7208 1745
imp 7209 83
all 7210
imp 7211 83
imp 107 7212
imp 7207 7213
all 7214
= 4866 111
imp 7216 83
all 7217
imp 7218 83
+ 4518 1
= 7220 147
imp 7221 83
all 7222
imp 7223 83
imp 107 7224
imp 7219 7225
all 7226
all 7227
spec 156 126 1034
spec 7228 126 7229
spec 7215 1 7230
spec 7203 5 7231
spec 91 126 1034
mp 5203 7232 7233
mp 203 7234 2115
mp 7167 7193 7235
= 442 111
= 3733 1
imp 7238 7176
spec 109 442 1034
spec 7239 111 7240
mp 7237 7241 1034
mp 7163 7236 7242
mp 7131 7159 7243
mp 7013 7127 7244
mp 7008 1034 7245
intro 7246
= 731 126
imp 7248 83
all 7249
imp 7250 83
spec 7249 1 1034
= 5013 5343
+ 1 729
= 7254 4901
= 729 126
imp 7255 7256
+ 1 4521
= 7258 13
= 4521 5
imp 7259 7260
all 7261
spec 46 565 1034
spec 7262 111 7263
spec 7257 126 7264
= 730 1
+ 3733 565
+ 3756 729
= 7268 1
* 471 25
* 728 134
= 7271 1
= 7271 731
refl 7270
law 7274
subst 7273 25 5 1034 7275
subst 7272 562 5343 1034 7276
= 1 7271
* 728 112
+ 3756 731
= 7279 7280
* 1399 8
+ 1745 1747
= 7282 7283
all 7284
spec 74 471 1034
spec 7285 17 7286
spec 7281 1 7287
subst 7278 7270 7267 7288 7275
subst 7269 7270 5343 7277 7289
= 730 7254
= 1 3756
refl 3733
law 7293
subst 7292 3733 126 1034 7294
refl 5013
law 7296
subst 7291 126 3733 7295 7297
subst 7266 7267 5343 7290 7298
mp 7253 7265 7299
mp 7005 7252 7300
intro 7301
mp 7251 1034 7302
intro 7303
gen 7304
mp 106 1034 7305
intro 7306
dne 7307
mp 7008 1034 7308
intro 7309
mp 199 7247 7310
intro 7311
dne 7312
mp 7008 1034 7313
intro 7314
gen 7315
mp 7004 1034 7316
intro 7317
dne 7318
mp 6970 1034 7319
intro 7320
gen 7321
mp 406 1034 7322
intro 7323
dne 7324
intro 7325
intro 7326
gen 7327
gen 7328
gen 7329
mp 420 7001 7330
intro 7331
spec 212 0 2148
mp 401 7333 1034
mp 96 7334 5739
intro 7335
gen 7336
mp 403 7332 7337
intro 7338
spec 1838 1 1034
subst 327 5 383 1034 2370
= 2714 1
= 2717 1
+ 1 55
= 2720 8
spec 56 1 1034
refl 7344
law 7347
subst 7345 55 1 7346 7348
+ 1 2551
= 2717 7350
refl 2591
law 7352
subst 7351 55 1 7346 7353
subst 7343 7344 383 7349 7354
spec 2592 1 2598
subst 7342 2591 383 7355 7356
= 843 64
subst 7358 353 2504 2649 2908
subst 2828 2590 383 7357 7359
subst 2828 383 5 7341 7360
mp 388 7340 7361
intro 7362
mp 1840 1034 7363
intro 7364
gen 7365
mp 386 1034 7366
intro 7367
dne 7368
intro 7369
mp 392 1034 7370
spec 870 1 1034
subst 2906 365 5 1034 2908
subst 513 365 383 7360 7373
mp 384 7372 7374
intro 7375
mp 872 1034 7376
intro 7377
gen 7378
mp 390 1034 7379
intro 7380
dne 7381
intro 7382
mp 393 7371 7383
intro 7384
gen 7385
mp 397 7339 7386
intro 7387
= 8 51
imp 7389 83
all 7390
imp 7391 83
spec 212 51 2148
spec 351 1 1034
spec 350 51 7394
mp 374 1034 1034
intro 7396
intro 7397
mp 376 1034 7398
intro 7399
dne 7400
spec 225 51 1034
mp 360 7401 7402
mp 364 1034 1034
intro 7404
intro 7405
mp 372 7403 7406
intro 7407
dne 7408
mp 364 7395 7409
mp 7392 7393 7410
mp 219 7411 5744
intro 7412
intro 7413
gen 7414
gen 7415
mp 382 7388 7416
intro 7417
+ 2610 1
= 7419 2606
imp 7420 83
all 7421
imp 7422 83
= 5548 18
imp 7424 83
all 7425
imp 7426 83
imp 7427 1012
all 7428
spec 165 5 1034
spec 7429 1 7430
spec 163 51 7431
= 168 2606
imp 7433 83
all 7434
imp 7435 83
= 7419 167
imp 7437 83
all 7438
imp 7439 83
+ 111 51
+ 7441 1
= 7442 227
imp 7443 83
all 7444
imp 7445 83
= 7442 5
imp 7447 83
all 7448
imp 7449 83
imp 2791 7450
imp 7446 7451
+ 126 51
+ 7453 1
= 7454 17
imp 7455 83
all 7456
imp 7457 83
= 7454 5
imp 7459 83
all 7460
imp 7461 83
imp 107 7462
imp 7458 7463
all 7464
spec 124 2606 1034
spec 7465 6 7466
spec 7452 2711 7467
= 2606 6
imp 2612 7450
spec 109 2606 1034
spec 7470 6 7471
= 1 167
refl 6
law 7474
subst 7473 6 2505 2628 7475
subst 2612 2505 6 7476 2609
mp 7469 7472 7477
mp 7440 7468 7478
= 7 2606
imp 7480 83
all 7481
imp 7482 83
imp 185 2791
imp 6267 7484
spec 4990 192 4991
spec 7485 2711 7486
mp 172 7487 1034
= 192 2711
= 6 1
imp 7490 185
spec 109 192 1034
spec 7491 2711 7492
= 1 2606
spec 15 1 1034
spec 14 51 7495
refl 2711
law 7497
subst 7494 2711 215 7496 7498
= 2606 1
s 2137
= 2613 192
refl 7501
law 7503
subst 7502 2137 1 2153 7504
addS 1 0
law 7506
subst 7500 7501 192 7505 7507
subst 7494 2711 192 7508 7498
subst 7490 2711 215 7496 7509
subst 7490 215 2711 7499 7510
mp 7489 7493 7511
mp 7483 7488 7512
mp 7436 7479 7513
mp 7423 7432 7514
intro 7515
gen 7516
gen 7517
mp 352 7418 7518
intro 7519
= 250 126
imp 7521 83
imp 249 7522
imp 7523 83
imp 7524 83
all 7525
imp 7526 83
imp 7527 83
all 7528
imp 7529 83
imp 219 7530
spec 262 5 1034
spec 7531 1 7532
mp 219 7533 5744
imp 321 83
all 7535
imp 7536 83
imp 5924 83
all 7538
imp 7539 83
spec 7538 1 1034
imp 280 5924
imp 511 5950
all 7543
imp 6044 5977
all 7545
all 7546
spec 325 111 1034
spec 7547 17 7548
spec 7544 5 7549
spec 7542 1 7550
mp 254 7551 1034
mp 321 7541 7552
intro 7553
mp 7540 1034 7554
intro 7555
gen 7556
mp 256 1034 7557
intro 7558
dne 7559
mp 7537 1034 7560
intro 7561
gen 7562
mp 259 7534 7563
intro 7564
dne 7565
mp 347 1034 7566
intro 7567
= 5 5
imp 190 7569
+ 59 17
= 7571 17
imp 7572 83
all 7573
imp 7574 83
imp 7575 83
imp 185 7576
imp 7577 83
imp 219 7578
imp 7579 83
imp 7570 7580
imp 7581 83
spec 345 5 1034
intro 2370
mp 7570 1034 7584
spec 3013 1 3014
mp 219 7586 1034
mp 3011 7587 5256
intro 7588
dne 7589
intro 7590
mp 7579 7585 7591
intro 7592
mp 7582 7583 7593
intro 7594
mp 347 1034 7595
intro 7596
mp 191 7568 7597
intro 7598
dne 7599
gen 7600
gen 7601
mp 349 7520 7602
intro 7603
spec 3013 17 3014
= 215 167
imp 7606 83
all 7607
imp 7608 83
imp 185 219
imp 7609 7610
spec 3241 192 3242
spec 7611 17 7612
spec 3249 1 3250
mp 96 7614 5739
mp 225 7613 7615
mp 249 1034 1034
intro 7617
intro 7618
mp 253 1034 7619
intro 7620
dne 7621
mp 249 7616 7622
mp 270 7605 7623
mp 3945 7624 7016
intro 7625
dne 7626
intro 7627
mp 308 1034 7628
mp 249 1034 7622
spec 312 5 1034
mp 253 1034 6059
intro 7632
dne 7633
mp 251 7631 7634
intro 7635
mp 314 7630 7636
intro 7637
intro 7638
mp 318 7629 7639
intro 7640
intro 7641
gen 7642
gen 7643
gen 7644
gen 7645
mp 326 7604 7646
intro 7647
imp 5863 83
imp 511 83
all 7650
imp 7651 83
imp 3355 7652
imp 7653 83
imp 3351 7654
imp 7655 83
imp 7656 83
all 7657
imp 7658 83
spec 7657 5 1034
imp 280 6034
imp 511 5938
all 7662
imp 6044 5964
all 7664
all 7665
spec 291 111 1034
spec 7666 17 7667
spec 7663 5 7668
spec 7661 1 7669
mp 254 7670 1034
mp 287 7660 7671
intro 7672
mp 7659 1034 7673
intro 7674
gen 7675
mp 256 1034 7676
intro 7677
dne 7678
mp 7649 1034 7679
intro 7680
gen 7681
mp 259 7534 7682
intro 7683
dne 7684
mp 304 1034 7685
intro 7686
imp 190 2140
+ 3674 1
= 7689 17
imp 7690 83
imp 332 7691
imp 7692 83
imp 7693 83
all 7694
imp 7695 83
imp 219 7696
imp 7697 83
imp 7688 7698
imp 7699 83
spec 302 0 1034
mp 7688 1034 2159
mp 7697 7702 7591
intro 7703
mp 7700 7701 7704
intro 7705
mp 304 1034 7706
intro 7707
mp 191 7687 7708
intro 7709
dne 7710
gen 7711
gen 7712
mp 306 7648 7713
intro 7714
mp 266 1034 7628
spec 281 1 1034
mp 254 7717 1034
intro 7718
intro 7719
mp 284 7716 7720
intro 7721
intro 7722
gen 7723
gen 7724
gen 7725
gen 7726
mp 292 7715 7727
intro 7728
spec 220 1 1034
mp 219 7730 1034
imp 5857 83
all 7732
imp 7733 83
imp 5869 83
all 7735
imp 7736 83
subst 327 5 192 1034 2370
= 7 167
imp 7739 83
all 7740
imp 7741 83
+ 6283 5
= 7743 126
imp 7744 83
all 7745
imp 7746 83
imp 7747 83
imp 7742 7748
imp 7749 83
imp 7750 83
all 7751
spec 244 1 1034
spec 243 17 7753
= 7 469
imp 7755 83
all 7756
imp 7757 83
+ 6294 1
= 7759 471
imp 7760 83
imp 7758 7761
imp 7762 83
imp 7763 83
all 7764
imp 7765 83
imp 7766 83
all 7767
imp 7768 83
= 7 472
imp 7770 83
all 7771
imp 7772 83
+ 477 1
= 7774 728
imp 7775 83
imp 7773 7776
imp 7777 83
imp 7778 83
all 7779
imp 7780 83
imp 7781 83
all 7782
imp 7783 83
spec 7782 1 1034
= 168 227
imp 7786 83
all 7787
imp 7788 83
imp 7789 7745
imp 7790 83
spec 7764 5 1034
mp 7789 1034 1034
mp 7744 7793 1034
intro 7794
mp 7791 7792 7795
intro 7796
mp 7766 7785 7797
intro 7798
mp 7784 1034 7799
intro 7800
gen 7801
mp 7746 1034 7802
intro 7803
dne 7804
intro 7805
mp 7747 1034 1034
intro 7807
intro 7808
mp 7749 1034 7809
intro 7810
dne 7811
mp 7747 7806 7812
intro 7813
mp 7742 1034 1034
intro 7815
intro 7816
mp 7749 1034 7817
intro 7818
dne 7819
mp 7742 7814 7820
intro 7821
mp 7750 7822 1034
mp 7769 1034 7823
intro 7824
gen 7825
mp 7752 7754 7826
intro 7827
dne 7828
subst 7737 192 5 7738 7829
mp 7734 1034 7830
intro 7831
gen 7832
mp 195 7731 7833
intro 7834
dne 7835
intro 7836
gen 7837
gen 7838
mp 263 7729 7839
intro 7840
= 233 167
imp 7842 83
all 7843
imp 7844 83
imp 7845 83
imp 231 7846
imp 7847 83
imp 7848 83
all 7849
imp 7850 83
imp 243 7851
all 7852
= 7743 0
imp 7854 83
all 7855
imp 7856 83
imp 7857 83
imp 7742 7858
imp 7859 83
imp 7860 83
all 7861
imp 7862 83
ind 243
+ 58 0
= 7865 0
imp 7866 83
all 7867
imp 7868 83
imp 7869 83
imp 225 7870
imp 7871 83
spec 7861 0 1034
spec 225 1 1034
mp 225 1034 7874
* 192 0
+ 7876 0
= 7877 0
spec 7867 0 1034
* 6 0
+ 7880 0
= 7881 1
mul0 192
law 7883
add0 7876
law 7885
subst 7882 7876 0 7884 7886
mp 7878 7879 7887
intro 7888
mp 7869 7875 7889
intro 7890
mp 7872 7873 7891
intro 7892
mp 7863 7864 7893
+ 480 5
= 7895 227
imp 7896 83
all 7897
imp 7898 83
imp 7899 83
imp 7758 7900
imp 7901 83
imp 7902 83
all 7903
imp 7904 83
mp 237 1034 1034
intro 7906
intro 7907
mp 239 1034 7908
intro 7909
dne 7910
* 472 1
+ 7912 5
= 7913 469
imp 7914 83
all 7915
imp 7916 83
imp 7917 83
imp 7773 7918
imp 7919 83
imp 7920 83
all 7921
imp 7922 83
= 6 227
imp 7924 83
s 167
+ 7926 1
= 7927 469
imp 7928 83
all 7929
imp 7930 83
+ 480 167
= 7932 227
imp 7933 83
all 7934
imp 7935 83
imp 7936 83
imp 7931 7937
imp 7938 83
spec 7921 6 1034
= 168 469
imp 7941 83
all 7942
imp 7943 83
imp 2605 83
s 227
+ 7946 1
= 7947 5
imp 7948 83
all 7949
imp 7950 83
imp 7945 7951
imp 2791 7952
spec 209 6 1034
spec 7953 227 7954
mp 7944 7955 1034
mp 7925 7956 1034
mp 7931 1034 7957
+ 232 6
= 7959 167
spec 7934 1 1034
+ 477 167
= 7962 1
s 233
+ 477 17
s 7965
= 7966 192
refl 7964
law 7968
subst 7967 233 17 1034 7969
addS 232 5
law 7971
subst 7963 7964 167 7970 7972
mp 7960 7961 7973
intro 7974
mp 7936 7958 7975
intro 7976
mp 7939 7940 7977
intro 7978
mp 7923 1034 7979
intro 7980
+ 480 0
= 7982 227
imp 7983 83
all 7984
imp 7985 83
imp 7986 83
imp 3232 7987
imp 7988 83
spec 7921 0 1034
spec 225 111 1034
mp 3232 1034 7991
* 227 192
+ 7993 0
= 7994 167
spec 7984 192 1034
+ 6710 0
= 7997 1
+ 232 227
= 6553 1
+ 64 1
+ 64 167
= 8001 8002
= 1 469
subst 7473 6 227 1034 7475
refl 227
law 8006
subst 8004 227 6 8005 8007
+ 58 6
refl 8009
law 8010
subst 8003 6 227 8008 8011
subst 8000 7959 167 7973 8012
mulS 227 1
law 8014
add0 7993
law 8016
subst 7998 7993 7999 8015 8017
subst 7998 7999 167 8013 8018
mp 7995 7996 8019
intro 8020
mp 7986 7992 8021
intro 8022
mp 7989 7990 8023
intro 8024
mp 7923 1034 8025
intro 8026
mp 7925 7981 8027
intro 8028
dne 8029
mp 7923 1034 8030
intro 8031
gen 8032
mp 236 7911 8033
intro 8034
dne 8035
intro 8036
mp 231 1034 1034
intro 8038
intro 8039
mp 239 1034 8040
intro 8041
dne 8042
mp 231 8037 8043
mp 7905 1034 8044
intro 8045
gen 8046
mp 242 1034 8047
intro 8048
dne 8049
intro 8050
gen 8051
mp 7853 7894 8052
gen 8053
mp 245 7841 8054
intro 8055
gen 7615
mp 226 8056 8057
intro 8058
spec 197 1 1034
mp 191 8060 7589
intro 8061
gen 8062
mp 221 8059 8063
intro 8064
spec 4990 1 4991
spec 5044 5 8066
imp 514 2791
imp 120 8068
spec 209 5 1034
spec 8069 1 8070
mp 107 8071 1034
mp 186 8072 1034
mp 185 8067 8073
mp 203 8074 1034
mp 5069 5070 8075
intro 8076
dne 8077
intro 8078
intro 8079
gen 8080
gen 8081
mp 214 8065 8082
intro 8083
mp 191 8060 1034
= 470 111
imp 8086 83
all 8087
imp 8088 83
spec 8087 1 1034
+ 469 5
= 8091 1
= 1 132
refl 134
law 8094
subst 8093 134 17 1034 8095
subst 307 17 134 8096 7015
= 8091 127
+ 51 1450
+ 111 192
+ 126 6
= 1 8101
= 8101 1
+ 111 215
+ 126 2505
= 8105 1
+ 51 112
+ 51 1379
= 8108 215
spec 4902 1 4903
refl 8107
law 8111
subst 8109 112 1450 8110 8112
+ 126 215
+ 51 127
= 8114 8115
+ 471 8
+ 5 1265
= 8117 8118
all 8119
spec 34 111 1034
spec 8120 51 8121
spec 8116 1 8122
subst 8106 8107 8099 8113 8123
= 8101 127
refl 8100
law 8126
subst 8125 192 215 7510 8127
subst 8103 8104 8099 8124 8128
subst 8102 8100 8099 8129 8127
+ 51 111
+ 8131 1
+ 51 126
+ 8133 5
= 8134 1
+ 8133 1
= 8136 8115
spec 2536 111 2537
spec 8137 1 8138
subst 8135 8107 8099 8113 8139
= 8091 13
= 469 1
spec 4902 51 4903
= 1 7453
= 7453 1
s 4405
s 5384
= 8147 192
refl 8146
law 8149
subst 8148 4405 111 4407 8150
addS 111 0
law 8152
subst 8145 8146 227 8151 8153
refl 7441
law 8155
subst 8144 7441 227 8154 8156
subst 8142 7441 8131 8143 8157
refl 492
law 8159
subst 8141 227 8131 8158 8160
subst 8092 8132 8099 8140 8161
subst 8092 8099 8100 8130 8162
subst 8098 192 5 7738 8163
subst 8092 134 17 8097 8164
mp 3097 8090 8165
intro 8166
mp 8089 1034 8167
intro 8168
gen 8169
mp 195 8085 8170
intro 8171
dne 8172
mp 3100 1034 8173
intro 8174
= 111 112
subst 8176 0 1 5256 5262
subst 5248 25 5 1034 8177
mp 37 1034 8178
intro 8179
dne 8180
mp 3100 1034 8181
intro 8182
mp 191 8175 8183
intro 8184
dne 8185
mp 3100 1034 8186
intro 8187
gen 8188
mp 106 1034 8189
intro 8190
dne 8191
intro 8192
intro 8193
gen 8194
gen 8195
mp 210 8084 8196
intro 8197
imp 185 83
= 8 167
imp 8200 83
all 8201
imp 8202 83
imp 8199 8203
all 8204
imp 205 8205
all 8206
imp 96 83
imp 8208 401
all 8209
ind 205
mp 96 1034 5739
intro 8212
dne 8213
intro 8214
gen 8215
mp 8210 8211 8216
= 25 227
imp 8218 83
all 8219
imp 8220 83
= 8 469
imp 8222 83
all 8223
imp 8224 83
spec 174 1 1034
spec 173 17 8226
imp 4981 83
imp 8228 1259
spec 8229 1 1034
imp 4981 6235
spec 174 17 1034
spec 8231 1 8232
mp 120 8233 1034
subst 3236 192 5 7738 8234
mp 3100 1034 8235
intro 8236
mp 2111 8230 8237
mp 1003 8227 8238
subst 8225 192 5 7738 8239
mp 8221 1034 8240
intro 8241
gen 8242
mp 195 8085 8243
intro 8244
dne 8245
mp 8203 1034 8246
intro 8247
= 8 227
imp 8249 83
all 8250
imp 8251 83
spec 96 6 1034
subst 8252 0 1 5256 8253
mp 8203 1034 8254
intro 8255
mp 191 8248 8256
intro 8257
dne 8258
intro 8259
gen 8260
intro 8261
gen 8262
mp 8207 8217 8263
mp 206 8198 8264
intro 8265
= 192 0
imp 8267 83
= 6 192
imp 8269 83
all 8270
imp 8271 83
imp 8268 8272
imp 197 8273
all 8274
imp 2140 83
= 0 192
imp 8277 83
all 8278
imp 8279 83
imp 8276 8280
ind 197
mp 2140 1034 2158
intro 8283
dne 8284
intro 8285
mp 8281 8282 8286
= 192 192
spec 8270 1 1034
refl 192
law 8290
mp 8288 8289 8291
intro 8292
intro 8293
intro 8294
gen 8295
mp 8275 8287 8296
mp 198 8266 8297
intro 8298
mp 185 8067 1034
spec 109 1 1034
spec 108 5 8301
mp 355 8302 4376
mp 203 8300 8303
mp 5069 5070 8304
intro 8305
intro 8306
gen 8307
gen 8308
mp 189 8299 8309
intro 8310
nz 1
law 8312
+ 5 192
= 8314 2146
+ 1 6
= 8316 2137
= 6 0
imp 8317 8318
+ 1 167
= 8320 13
= 167 5
imp 8321 8322
all 8323
spec 46 192 1034
spec 8324 0 8325
spec 8319 5 8326
+ 17 6
= 8328 1
+ 167 5
= 8330 1
subst 8331 5 2146 5355 1034
+ 51 13
= 1 8330
+ 2507 5
= 8335 1
+ 51 18
= 8337 215
refl 2534
law 8339
subst 8338 8 13 6992 8340
spec 2532 1 2538
subst 8336 2534 8333 8341 8342
= 8330 13
refl 7
law 8345
subst 8344 6 2505 2628 8346
subst 8331 2533 8333 8343 8347
subst 8334 7 8333 8348 8346
+ 5 215
+ 17 2505
= 8351 1
spec 2520 1 2526
subst 8352 2534 8333 8341 8353
= 8328 25
refl 8314
law 8356
subst 8355 192 215 7510 8357
subst 8329 8350 8333 8354 8358
subst 8329 8333 7 8349 8359
subst 8329 7 2146 8332 8360
mp 8315 8327 8361
mp 8267 8313 8362
mp 83 1034 8363
intro 8364
gen 8365
mp 178 1034 8366
intro 8367
dne 8368
intro 8369
gen 8370
mp 181 8311 8371
intro 8372
spec 6265 1 1034
+ 227 5
= 8375 192
subst 327 5 25 1783 2370
= 8375 1
+ 51 42
s 25
s 134
= 1 8381
= 8381 1
+ 42 51
+ 623 51
= 8385 1
+ 1 2507
= 8350 2534
spec 34 1 1034
spec 33 51 8389
spec 8388 17 8390
+ 1 2610
+ 5 7441
= 8393 8
spec 4610 51 4611
refl 8392
law 8396
subst 8394 2610 2507 8395 8397
= 5071 2522
spec 23 1 1034
spec 22 17 8400
spec 8399 51 8401
subst 8386 8392 8387 8398 8402
subst 8386 8387 8379 8391 8403
s 42
= 1 8385
+ 42 0
s 8407
+ 623 0
s 8409
= 8410 192
add0 42
law 8412
refl 8408
law 8414
subst 8411 8407 42 8413 8415
addS 42 0
law 8417
subst 8386 8408 8405 8416 8418
refl 8384
law 8420
subst 8406 8384 8405 8419 8421
= 8381 192
refl 8380
law 8424
subst 8423 25 42 4612 8425
subst 8383 8405 8384 8422 8426
subst 8383 8384 8379 8404 8427
subst 8382 8380 8379 8428 8425
+ 8131 5
= 8430 1
+ 51 134
= 8432 215
refl 2519
law 8434
subst 8433 25 42 4612 8435
= 8132 8107
spec 2536 17 2537
spec 8437 1 8438
subst 8431 2519 8379 8436 8439
= 8375 13
= 227 1
= 1 7441
= 7441 1
= 8146 192
refl 2615
law 8446
subst 8445 2614 17 4396 8447
addS 17 0
law 8449
subst 8444 2615 167 8448 8450
refl 2610
law 8452
subst 8443 2610 167 8451 8453
subst 8442 2610 2507 8395 8454
refl 168
law 8456
subst 8441 167 2507 8455 8457
subst 8378 2531 8379 8440 8458
subst 8378 8379 8380 8429 8459
subst 8376 25 5 8377 8460
mp 169 8374 8461
intro 8462
mp 6267 1034 8463
intro 8464
gen 8465
mp 106 1034 8466
intro 8467
dne 8468
intro 8469
gen 8470
gen 8471
mp 175 8373 8472
intro 8473
spec 129 1 1034
+ 112 5
= 8476 18
= 5548 112
= 1379 111
imp 8478 8479
= 5204 8
= 1727 5
imp 8481 8482
all 8483
spec 40 112 1034
spec 8484 17 8485
spec 8480 5 8486
+ 1379 17
= 8488 1
+ 1 623
+ 132 5
= 1 8491
= 8491 1
+ 561 5
= 8494 1
+ 5 1450
spec 2524 1 2525
spec 32 111 8497
+ 17 1379
= 8499 25
refl 2522
law 8501
subst 8500 112 1450 8110 8502
+ 17 127
= 5080 8504
spec 2677 111 2678
spec 8505 1 8506
subst 8495 2522 8496 8503 8507
subst 8495 8496 8490 8498 8508
= 8491 13
refl 158
law 8511
subst 8510 134 623 4904 8512
subst 8493 5071 8490 8509 8513
subst 8492 158 8490 8514 8512
+ 1450 5
+ 4955 17
= 8517 1
+ 1 134
+ 5 132
= 8520 8
refl 8519
law 8522
subst 8521 134 623 4904 8523
+ 4955 1
= 8525 5531
spec 22 111 8400
spec 8526 5 8527
subst 8518 8519 8490 8524 8528
= 8488 42
refl 8476
law 8531
subst 8530 112 1450 8110 8532
subst 8489 8516 8490 8529 8533
subst 8489 8490 158 8515 8534
subst 8489 158 18 1034 8535
mp 8477 8487 8536
mp 113 8475 8537
intro 8538
mp 131 1034 8539
intro 8540
gen 8541
mp 161 1034 8542
intro 8543
dne 8544
intro 8545
gen 8546
gen 8547
gen 8548
mp 166 8474 8549
intro 8550
* 471 111
+ 8552 1
= 8553 145
imp 8554 83
all 8555
imp 8556 83
* 728 126
+ 8558 1
= 8559 8552
imp 8560 83
all 8561
imp 8562 83
* 5 111
+ 8564 444
+ 8552 8565
= 8566 145
spec 8561 8565 1034
* 17 126
+ 8569 64
+ 8558 8570
= 8571 5441
= 1 5217
refl 5205
law 8574
subst 8573 5205 126 1034 8575
subst 2322 126 5205 8576 6391
* 5217 5
+ 8569 8578
+ 8558 8579
* 5217 1
= 8580 8581
= 1 1379
refl 112
law 8584
subst 8583 112 17 1034 8585
subst 307 17 112 8586 7015
= 8580 1
* 111 471
+ 8564 8589
+ 5515 8590
+ 64 8591
* 5205 112
* 5217 1379
= 1 8594
= 8594 1
* 4962 1450
+ 17 728
* 8598 4955
= 8599 1
+ 64 8564
+ 5515 8589
+ 8601 8602
* 5 17
+ 8604 8569
* 126 728
+ 5521 8606
+ 8605 8607
= 8608 1
+ 8564 8602
+ 64 8610
+ 8569 8607
+ 8604 8612
+ 8604 1
= 8613 8614
+ 8569 5526
+ 8569 1
+ 5521 8617
= 8616 8618
+ 8589 8
+ 8589 1
+ 5 8621
= 8620 8622
all 8623
spec 34 8564 1034
spec 8624 5515 8625
spec 8619 8589 8626
refl 8611
law 8628
subst 8615 8610 8591 8627 8629
+ 8605 1
+ 8604 8617
= 8631 8632
* 17 111
+ 8634 5
+ 8635 1
+ 8634 8
= 8636 8637
all 8638
spec 23 64 1034
spec 8639 8564 8640
spec 8633 8602 8641
subst 8609 8611 8592 8630 8642
* 5 1450
* 471 1450
+ 8644 8645
* 17 4955
* 728 4955
+ 8647 8648
= 8649 1
+ 8601 8645
+ 8605 8648
= 8652 8631
= 8648 1
+ 565 8552
+ 729 8558
= 8656 1
+ 5515 8552
+ 5521 8558
= 8659 5526
spec 5558 111 5559
refl 8658
law 8662
subst 8660 8552 8589 8661 8663
+ 1 8558
= 8656 8665
refl 8655
law 8667
subst 8666 565 5515 5560 8668
subst 8657 8658 8602 8664 8669
* 728 8
+ 729 731
= 8671 8672
spec 7285 1 7286
spec 8673 111 8674
subst 8654 8655 8602 8670 8675
refl 8651
law 8677
subst 8653 8645 8602 8676 8678
+ 1 8648
= 8649 8680
= 8647 1
+ 59 8564
+ 69 8569
+ 1 8569
= 8684 8685
= 70 2733
spec 66 5 1034
spec 8687 1 8688
refl 8683
law 8690
subst 8686 59 64 8689 8691
* 111 8
+ 147 309
= 8693 8694
all 8695
spec 74 5 1034
spec 8696 1 8697
spec 72 111 8698
subst 8682 8683 8601 8692 8699
refl 8646
law 8701
subst 8681 8644 8601 8700 8702
subst 8650 8651 8603 8679 8703
* 8598 1
+ 70 731
= 8705 8706
* 134 1
+ 309 59
= 8708 8709
all 8710
spec 80 5 1034
spec 8711 471 8712
spec 8707 1450 8713
subst 8600 8646 8603 8704 8714
subst 8600 8603 8592 8643 8715
* 4962 112
* 8598 1379
= 8718 8705
refl 8717
law 8720
subst 8719 112 1450 8110 8721
* 1 1379
= 8594 8723
spec 4682 5 4683
refl 8593
law 8726
subst 8724 5205 4962 8725 8727
subst 8596 8717 8597 8722 8728
subst 8596 8597 8592 8716 8729
subst 8595 8593 8592 8730 8727
+ 5515 8564
+ 64 8732
+ 8589 8733
+ 5521 8569
+ 8604 8735
+ 8606 8736
= 8737 1
+ 8589 8732
+ 64 8739
+ 8606 8735
+ 8604 8741
= 8742 8614
= 8741 1
+ 8589 8564
+ 5515 8745
+ 8606 8569
+ 5521 8747
= 8748 5526
+ 8606 1
+ 1 8606
= 8750 8751
spec 15 8589 1034
spec 8752 8564 8753
refl 8746
law 8755
subst 8749 8745 8590 8754 8756
+ 8606 5526
+ 5521 8750
= 8758 8759
* 471 1399
+ 8761 8
+ 8761 1
+ 5 8763
= 8762 8764
all 8765
spec 34 8589 1034
spec 8766 5515 8767
spec 8760 8564 8768
subst 8744 8746 8591 8757 8769
refl 8740
law 8771
subst 8743 8739 8591 8770 8772
+ 8606 8614
+ 8604 8750
= 8774 8775
spec 8766 64 8767
spec 8776 8732 8777
subst 8738 8740 8592 8773 8778
* 5205 1
+ 8564 8780
+ 8589 8781
+ 8606 8579
= 8783 8750
= 8579 1
+ 64 5515
+ 8564 8786
+ 8604 5521
+ 8569 8788
= 8789 1
+ 8564 5515
+ 64 8791
+ 8569 5521
+ 8604 8793
= 8794 8614
= 8617 8685
spec 15 8564 1034
spec 8796 5515 8797
refl 8792
law 8799
subst 8795 8791 8732 8798 8800
+ 8569 8614
= 8802 8632
spec 8624 64 8625
spec 8803 5515 8804
subst 8790 8792 8733 8801 8805
= 8579 8617
= 8578 1
* 4962 1
* 8598 5
= 8810 1
+ 59 565
+ 69 729
= 8813 1
+ 64 565
+ 8604 729
= 8816 8614
refl 8815
law 8818
subst 8817 565 5515 5560 8819
= 8813 7254
refl 8812
law 8822
subst 8821 59 64 8689 8823
subst 8814 8815 8786 8820 8824
spec 8707 1 8713
subst 8811 8812 8786 8825 8826
= 8578 64
refl 8780
law 8829
subst 8828 5205 4962 8725 8830
subst 8808 8809 8786 8827 8831
refl 8781
law 8833
subst 8807 8780 8786 8832 8834
subst 8785 8787 8733 8806 8835
refl 8782
law 8837
subst 8784 8781 8733 8836 8838
+ 1 8579
= 8580 8840
+ 8552 8781
refl 8842
law 8843
subst 8841 8552 8589 8661 8844
subst 8588 8782 8734 8839 8845
subst 8588 8734 8592 8779 8846
subst 8588 8592 8593 8731 8847
subst 8582 112 17 8587 8848
subst 8572 5205 126 8577 8849
mp 8567 8568 8850
intro 8851
mp 8563 1034 8852
intro 8853
gen 8854
mp 115 1034 8855
intro 8856
dne 8857
mp 8557 1034 8858
intro 8859
gen 8860
mp 130 1034 8861
intro 8862
dne 8863
intro 8864
intro 8865
gen 8866
gen 8867
gen 8868
gen 8869
mp 157 8551 8870
intro 8871
+ 471 111
+ 8873 1
= 8874 132
imp 8875 83
all 8876
imp 8877 83
+ 728 126
+ 8879 1
= 8880 8873
imp 8881 83
all 8882
imp 8883 83
+ 8873 8
= 8885 132
spec 8882 8 1034
+ 8879 18
= 8888 1450
= 8888 5218
= 8888 1
+ 5 5479
+ 1 8892
+ 5205 112
+ 5217 1379
= 1 8895
= 8895 1
+ 4962 1450
+ 8598 4955
= 8899 1
+ 1 5479
+ 5 8901
spec 32 5479 8497
+ 471 1450
+ 5 8904
+ 728 4955
+ 17 8906
= 8907 25
= 8906 1
+ 1 8873
+ 5 8879
= 8911 8
spec 4682 111 4683
refl 8910
law 8914
subst 8912 8873 5479 8913 8915
+ 1399 8
+ 5 1406
= 8917 8918
all 8919
spec 34 471 1034
spec 8920 1 8921
spec 4567 111 8922
subst 8909 8910 8901 8916 8923
refl 8905
law 8925
subst 8908 8904 8901 8924 8926
+ 8598 1
+ 17 1382
= 8928 8929
spec 2677 471 2678
spec 8930 1450 8931
subst 8900 8905 8902 8927 8932
subst 8900 8902 8893 8903 8933
+ 4962 112
+ 8598 1379
= 8936 8928
refl 8935
law 8938
subst 8937 112 1450 8110 8939
+ 1 1379
= 8895 8941
refl 8894
law 8943
subst 8942 5205 4962 8725 8944
subst 8897 8935 8898 8940 8945
subst 8897 8898 8893 8934 8946
subst 8896 8894 8893 8947 8944
+ 5479 13
+ 5489 5042
= 8950 1
+ 1 4962
+ 111 8952
+ 5 8598
+ 126 8954
= 8955 1
+ 111 4962
+ 1 8957
+ 126 8598
+ 5 8959
= 8960 8
+ 126 25
= 8962 8504
spec 8120 5 8121
spec 8963 471 8964
refl 8958
law 8966
subst 8961 8957 8892 8965 8967
spec 8120 1 8121
spec 5532 4962 8969
subst 8956 8958 8893 8968 8970
+ 471 13
+ 111 8972
+ 728 5042
+ 126 8974
= 8975 127
= 8974 1
+ 1 5205
+ 5 5217
= 8979 8
refl 8978
law 8981
subst 8980 5205 4962 8725 8982
spec 4567 5 8922
subst 8977 8978 8952 8983 8984
refl 8973
law 8986
subst 8976 8972 8952 8985 8987
+ 5489 1
+ 126 1382
= 8989 8990
= 7040 8117
all 8992
spec 23 111 1034
spec 8993 471 8994
spec 8991 13 8995
subst 8951 8973 8953 8988 8996
subst 8951 8953 8893 8971 8997
+ 5479 8
+ 5489 18
= 9000 8989
refl 8999
law 9002
subst 9001 8 13 6992 9003
+ 1 18
= 8888 9005
refl 8885
law 9007
subst 9006 8873 5479 8913 9008
subst 8891 8999 8949 9004 9009
subst 8891 8949 8893 8998 9010
subst 8891 8893 8894 8948 9011
subst 8890 112 17 8587 9012
subst 8889 5205 126 8577 9013
mp 8886 8887 9014
intro 9015
mp 8884 1034 9016
intro 9017
gen 9018
mp 115 1034 9019
intro 9020
dne 9021
mp 8878 1034 9022
intro 9023
gen 9024
mp 130 1034 9025
intro 9026
dne 9027
intro 9028
intro 9029
gen 9030
gen 9031
gen 9032
gen 9033
mp 144 8872 9034
intro 9035
= 5530 17
spec 5826 8 1034
+ 471 18
= 9039 1
= 9039 13
= 1 1727
refl 1379
law 9043
subst 9042 1379 111 1034 9044
refl 111
law 9046
subst 1967 111 1379 9045 9047
+ 1 4955
+ 1727 5
= 1 9050
= 9050 1
+ 5092 5
= 9053 1
+ 5 4901
spec 32 126 8497
+ 17 5205
= 9057 25
spec 4556 1 4557
refl 5531
law 9060
subst 9058 127 4901 9059 9061
+ 17 1265
= 5093 9063
spec 2677 126 2678
spec 9064 1 9065
subst 9054 5531 9055 9062 9066
subst 9054 9055 9049 9056 9067
= 9050 13
spec 4556 5 4557
refl 5548
law 9071
subst 9069 1379 4955 9070 9072
subst 9052 8525 9049 9068 9073
subst 9051 5548 9049 9074 9072
+ 126 13
+ 471 5042
= 9077 1
+ 5 1727
= 9079 8
refl 8941
law 9081
subst 9080 1379 4955 9070 9082
spec 4568 1 4569
spec 8119 5 9084
subst 9078 8941 9049 9083 9085
= 9039 1265
refl 5530
law 9088
subst 9087 8 13 6992 9089
subst 9040 9076 9049 9086 9090
subst 9040 9049 5548 9075 9091
subst 9041 1379 111 9048 9092
subst 9040 112 17 8587 9093
mp 9037 9038 9094
intro 9095
mp 5828 1034 9096
intro 9097
gen 9098
mp 115 1034 9099
intro 9100
dne 9101
mp 1012 1034 9102
intro 9103
gen 9104
mp 115 1034 9105
intro 9106
dne 9107
intro 9108
intro 9109
gen 9110
gen 9111
gen 9112
mp 125 9036 9113
intro 9114
spec 105 0 1034
= 2614 1
subst 9117 5 1 1034 2618
mp 2147 9116 9118
intro 9119
intro 9120
gen 9121
gen 9122
mp 110 9115 9123
intro 9124
= 2711 192
spec 99 51 1034
= 1 6
subst 9128 192 215 7510 8291
subst 7500 215 192 9129 7496
mp 9126 9127 9130
intro 9131
gen 9132
mp 102 9125 9133
intro 9134
spec 94 1 1034
mp 3 9136 6067
intro 9137
gen 9138
mp 97 9135 9139
intro 9140
= 2137 1
spec 89 0 1034
mp 9142 9143 2153
intro 9144
gen 9145
mp 92 9141 9146
intro 9147
* 1 0
= 9149 0
spec 84 0 1034
mul0 1
law 9152
mp 9150 9151 9153
intro 9154
gen 9155
mp 87 9148 9156
intro 9157
* 596 5
= 9159 1
* 1 18
* 5 596
= 9162 1
+ 2733 64
+ 8564 8604
= 9165 1
+ 70 64
+ 147 8604
= 9168 5706
spec 66 1 1034
spec 65 5 9170
refl 9167
law 9172
subst 9169 64 59 9171 9173
+ 1 8604
= 9165 9175
spec 65 17 9170
refl 9164
law 9178
subst 9176 2733 70 9177 9179
subst 9166 9167 77 9174 9180
* 5 112
+ 8564 59
= 9182 9183
spec 74 1 1034
spec 73 17 9185
spec 9184 5 9186
subst 9163 9164 77 9181 9187
* 596 1
* 1 596
= 9189 9190
spec 66 18 1034
spec 9191 1 9192
subst 9160 9161 77 9188 9193
gen 9194
gen 9195
gen 9196
mp 81 9158 9197
intro 9198
* 17 8314
* 17 192
+ 69 9201
= 9200 9202
imp 72 9203
all 9204
* 5 2137
+ 59 3674
= 9206 9207
ind 72
* 17 2146
= 9210 1
= 69 1
+ 59 0
+ 69 0
= 9214 250
= 1 3678
refl 3674
law 9217
subst 9216 3674 0 3686 9218
refl 9213
law 9220
subst 9215 0 3674 9219 9221
= 1 9214
add0 59
law 9224
subst 9223 9213 59 9225 9221
subst 9212 9213 9207 9222 9226
= 9210 70
refl 9206
law 9229
subst 9228 2137 1 2153 9230
subst 9211 59 9207 9227 9231
mp 9208 9209 9232
* 111 8328
= 9234 1
* 17 9
s 18
* 111 9237
= 9238 1
+ 68 17
* 111 18
+ 9241 111
= 9242 1
+ 71 17
+ 275 147
+ 9245 111
= 9246 1
+ 70 17
+ 69 9248
+ 147 111
+ 275 9250
= 9251 276
* 111 6
= 1 9253
mulS 17 1
law 9255
refl 9201
law 9257
subst 9254 9201 9248 9256 9258
refl 9249
law 9260
subst 9252 9248 9201 9259 9261
+ 9245 1
+ 275 5706
= 9263 9264
+ 6113 1
+ 497 8
= 9266 9267
all 9268
spec 23 69 1034
spec 9269 70 9270
spec 9265 17 9271
subst 9247 9249 9202 9262 9272
= 9242 1450
refl 9240
law 9275
subst 9274 68 71 1034 9276
subst 9243 9244 9202 9273 9277
mulS 17 8
law 9279
subst 9239 9240 9202 9278 9280
= 9234 309
addS 5 1
law 9283
refl 9200
law 9285
subst 9282 8314 9 9284 9286
subst 9235 9236 9202 9281 9287
intro 9288
gen 9289
mp 9205 9233 9290
gen 9291
gen 9292
mp 75 9199 9293
intro 9294
* 5 192
* 192 5
= 9296 9297
imp 65 9298
all 9299
= 9149 48
ind 65
= 3674 1
= 1 675
refl 48
law 9305
subst 9304 48 0 4398 9306
subst 9303 0 48 9307 9153
mp 9301 9302 9308
* 17 6
= 9310 1
+ 59 5
+ 69 17
= 9313 1
+ 64 5
* 6 17
= 1 9316
spec 62 1 1034
spec 61 5 9318
refl 9297
law 9320
subst 9317 9297 9315 9319 9321
= 9313 42
refl 9312
law 9324
subst 9323 59 64 1034 9325
subst 9314 9315 9297 9322 9326
mulS 5 1
law 9328
subst 9311 9312 9297 9327 9329
intro 9330
gen 9331
mp 9300 9309 9332
gen 9333
mp 67 9295 9334
intro 9335
* 6 192
+ 9296 192
= 9337 9338
imp 61 9339
all 9340
+ 9149 0
= 7876 9342
ind 61
= 7880 1
= 1 3675
add0 9149
law 9347
refl 9342
law 9349
subst 9346 9342 9149 9348 9350
= 1 3674
refl 9149
law 9353
subst 9352 9149 0 9153 9354
subst 3011 9149 9342 9351 9355
subst 9345 0 9342 9356 7884
mp 9343 9344 9357
* 167 6
= 9359 1
+ 6280 167
= 9361 1
+ 60 6
+ 69 5
+ 9364 167
= 9365 1
+ 60 5
s 9367
+ 9364 17
s 9369
= 9370 1
+ 9312 1
s 9372
+ 9313 5
s 9374
= 9375 1
+ 9312 192
+ 9313 6
= 9378 8316
= 1 9310
refl 9296
law 9381
subst 9380 9296 9312 9329 9382
refl 9377
law 9384
subst 9379 9312 9296 9383 9385
= 1 9378
addS 9312 1
law 9388
subst 9387 9377 9373 9389 9385
subst 9376 9377 9338 9386 9390
= 9370 192
+ 9364 1
+ 250 5
= 9393 9394
+ 6065 1
+ 276 5
= 9396 9397
all 9398
spec 29 59 1034
spec 9399 1 9400
spec 9395 5 9401
refl 9368
law 9403
subst 9392 9367 9372 9402 9404
subst 9371 9373 9338 9391 9405
addS 60 5
law 9407
subst 9366 9368 9338 9406 9408
= 9361 8320
subst 9410 58 60 1034 8011
subst 9362 9363 9338 9409 9411
mulS 6 1
law 9413
subst 9360 8009 9338 9412 9414
intro 9415
gen 9416
mp 9341 9358 9417
gen 9418
mp 63 9336 9419
intro 9420
* 51 192
= 9422 192
imp 56 9423
all 9424
* 51 0
= 9426 0
ind 56
mul0 51
law 9429
mp 9427 9428 9430
* 51 6
= 9432 1
+ 55 51
+ 2551 51
= 9435 1
+ 55 0
s 9437
+ 2551 0
s 9439
= 9440 1
s 55
s 2551
= 9443 192
refl 9442
law 9445
subst 9444 55 1 1034 9446
= 9440 192
add0 55
law 9449
refl 9438
law 9451
subst 9448 9437 55 9450 9452
subst 9441 9442 192 9447 9453
addS 55 0
law 9455
subst 9436 9438 192 9454 9456
mulS 51 1
law 9458
subst 9433 9434 192 9457 9459
intro 9460
gen 9461
mp 9425 9431 9462
mp 57 9421 9463
intro 9464
= 5794 1
+ 9149 1
+ 3674 5
= 9468 1
= 9468 13
refl 9467
law 9471
subst 9470 9149 0 9153 9472
subst 9469 2 1 6067 9473
mulS 1 0
law 9475
subst 9466 9467 1 9474 9476
gen 9477
mp 54 9465 9478
intro 9479
* 0 192
= 9481 0
imp 49 9482
all 9483
* 0 0
= 9485 0
ind 49
mul0 0
law 9488
mp 9486 9487 9489
* 0 6
= 9491 1
+ 48 0
+ 675 0
= 9494 1
add0 48
law 9496
subst 9495 48 0 1034 9497
mulS 0 1
law 9499
subst 9492 9493 0 9498 9500
intro 9501
gen 9502
mp 9484 9490 9503
mp 50 9480 9504
intro 9505
= 112 25
imp 9507 3714
= 127 8
imp 9509 3793
all 9510
spec 40 17 1034
spec 9511 5 9512
spec 9508 1 9513
= 623 1
spec 14 5 7495
subst 9515 13 8 9516 1034
subst 5241 42 8 9517 4612
mp 36 9514 9518
intro 9519
gen 9520
gen 9521
gen 9522
mp 47 9506 9523
intro 9524
+ 17 192
= 9526 8314
imp 9527 37
imp 38 9528
all 9529
= 2146 2137
imp 9531 103
ind 38
subst 9117 2137 1 2153 1034
subst 513 2146 1 9534 5355
intro 9535
mp 9532 9533 9536
= 8380 9
inj 25 8
law 9539
+ 111 6
= 9541 1
subst 9542 8314 9 9284 1034
= 1 9541
addS 17 1
law 9545
refl 9526
law 9547
subst 9544 9526 8380 9546 9548
subst 8383 9526 9 9543 9549
mp 9538 9540 9550
mp 36 1034 9551
intro 9552
intro 9553
gen 9554
mp 9530 9537 9555
gen 9556
gen 9557
mp 41 9525 9558
intro 9559
+ 111 18
= 9561 1
+ 596 5
= 9563 1
+ 5042 1
+ 17 112
= 613 9566
spec 2677 17 2678
spec 9567 1 9568
= 9563 13
refl 19
law 9571
subst 9570 18 5042 5052 9572
subst 9564 9565 31 9569 9573
= 1 9563
+ 596 1
+ 111 25
= 9576 9577
spec 5550 5 5551
spec 9578 1 9579
subst 9575 19 20 9580 9572
subst 9562 19 31 9574 9581
gen 9582
gen 9583
gen 9584
mp 35 9560 9585
intro 9586
+ 17 13
+ 134 17
= 1 9589
spec 5550 1 5551
spec 2676 5 9591
refl 26
law 9593
subst 9590 26 9588 9592 9594
= 9561 112
refl 20
law 9597
subst 9596 8 13 6992 9598
subst 9562 9588 26 9595 9599
subst 9564 20 26 9600 9580
gen 9601
gen 9602
gen 9603
mp 30 9587 9604
intro 9605
+ 18 192
+ 17 8314
= 9607 9608
imp 21 9609
all 9610
+ 8 0
+ 5 2137
= 9612 9613
ind 21
+ 18 0
= 9616 1
= 1 2146
refl 2137
law 9619
subst 9618 2137 1 2153 9620
subst 1449 1 2137 9621 5357
add0 8
law 9623
subst 9617 8 9613 9622 9624
mp 9614 9615 9625
+ 596 6
= 9627 1
s 19
s 9563
= 9630 1
s 20
s 9561
= 9633 1
+ 17 9
+ 111 9237
= 9636 112
= 1 8328
subst 9638 8314 9 9284 8357
refl 9635
law 9640
subst 9637 9 8314 9639 9641
= 1 9636
addS 17 8
law 9644
subst 9643 9635 9632 9645 9641
subst 9634 9635 9608 9642 9646
= 9630 192
refl 9629
law 9649
subst 9648 19 20 1034 9650
subst 9631 9632 9608 9647 9651
addS 18 1
law 9653
subst 9628 9629 9608 9652 9654
intro 9655
gen 9656
mp 9611 9626 9657
gen 9658
gen 9659
mp 24 9606 9660
intro 9661
+ 192 5
= 8314 9663
imp 14 9664
all 9665
= 2137 2
ind 14
= 1 7030
refl 2
law 9670
subst 9669 2 1 6067 9671
subst 2147 1 2 9672 2153
mp 9667 9668 9673
= 9237 1
s 13
+ 6 17
= 1 9677
spec 11 1 1034
spec 10 5 9679
refl 9663
law 9681
subst 9678 9663 9676 9680 9682
= 9237 192
refl 9
law 9685
subst 9684 8 13 1034 9686
subst 9675 9676 9663 9683 9687
subst 8329 9 9663 9688 9284
intro 9689
gen 9690
mp 9666 9674 9691
gen 9692
mp 16 9662 9693
intro 9694
+ 6 192
s 8314
= 9696 9697
imp 10 9698
all 9699
+ 192 0
= 9701 7501
ind 10
+ 6 0
= 9704 1
subst 8269 1 2137 9621 8291
add0 192
law 9707
subst 9705 192 7501 9706 9708
mp 9702 9703 9709
+ 167 6
= 9711 1
s 7
s 8330
= 9714 1
s 9
s 9237
= 9717 192
refl 9716
law 9719
subst 9718 9 8314 9639 9720
= 9714 192
refl 9713
law 9723
subst 9722 7 9 1034 9724
subst 9715 9716 9697 9721 9725
addS 6 1
law 9727
subst 9712 9713 9697 9726 9728
intro 9729
gen 9730
mp 9700 9710 9731
gen 9732
mp 12 9695 9733
intro 9734
+ 0 192
= 9736 192
imp 3 9737
all 9738
= 3681 0
ind 3
mp 9740 9741 3683
+ 0 6
= 9743 1
s 2
s 7030
= 9746 192
refl 9745
law 9748
subst 9747 2 1 1034 9749
addS 0 1
law 9751
subst 9744 9745 192 9750 9752
intro 9753
gen 9754
mp 9739 9742 9755
mp 4 9735 9756"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) :=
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
