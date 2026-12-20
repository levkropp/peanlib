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
s 21
s 34
* 35 1
+ 36 34
= 3 37
imp 38 5
all 39
imp 40 5
= 0 37
imp 42 5
all 43
imp 44 5
imp 41 45
imp 45 41
imp 47 5
imp 46 48
imp 49 5
imp 33 50
imp 50 33
imp 52 5
imp 51 53
imp 54 5
imp 8 55
all 56
all 57"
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
= 25 111
imp 869 83
all 870
imp 871 83
imp 872 200
imp 116 190
imp 874 83
imp 873 875
imp 876 83
imp 877 83
all 878
imp 879 83
all 880
all 881
+ 111 843
+ 17 365
= 883 884
imp 885 83
all 886
imp 887 83
imp 888 83
all 889
imp 890 83
= 17 383
imp 892 83
all 893
imp 894 83
imp 895 387
imp 387 895
imp 897 83
imp 896 898
imp 899 83
imp 891 900
imp 900 891
imp 902 83
imp 901 903
imp 904 83
all 905
all 906
= 444 5
imp 908 83
all 909
imp 910 83
imp 582 911
imp 911 582
imp 913 83
imp 912 914
imp 915 83
imp 104 916
all 917
all 918
all 919
all 920
imp 877 387
all 922
imp 923 900
imp 900 923
imp 925 83
imp 924 926
imp 927 83
imp 203 928
all 929
all 930
imp 862 83
imp 932 387
imp 387 932
imp 934 83
imp 933 935
imp 936 83
all 937
= 17 858
imp 939 83
all 940
imp 941 83
imp 942 862
imp 862 942
imp 944 83
imp 943 945
imp 946 83
imp 947 923
imp 923 947
hyp
spec 867 1 950
mp 863 950 950
intro 952
intro 953
mp 866 951 954
intro 955
dne 956
imp 895 83
imp 958 942
imp 942 958
imp 960 83
imp 959 961
spec 867 5 950
mp 960 950 950
intro 964
intro 965
mp 962 963 966
intro 967
dne 968
mp 942 969 950
= 8 111
imp 971 83
all 972
imp 973 83
= 25 126
imp 975 83
all 976
imp 977 83
imp 978 971
= 127 17
imp 980 83
all 981
imp 982 83
imp 983 190
imp 984 83
imp 979 985
imp 986 83
imp 987 387
all 988
= 111 383
imp 990 83
all 991
imp 992 83
imp 993 387
imp 387 993
imp 995 83
imp 994 996
imp 997 83
imp 989 998
imp 998 989
imp 1000 83
imp 999 1001
imp 1002 83
imp 974 1003
spec 930 5 950
spec 1004 1 1005
mp 203 1006 950
mp 924 950 950
intro 1008
intro 1009
mp 927 1007 1010
intro 1011
dne 1012
mp 923 1013 950
mp 897 950 950
intro 1015
intro 1016
mp 899 1014 1017
intro 1018
dne 1019
mp 387 1020 950
mp 895 970 1021
intro 1022
mp 834 957 1023
intro 1024
mp 943 950 1025
mp 959 950 950
intro 1027
intro 1028
mp 962 963 1029
intro 1030
dne 1031
mp 864 950 950
intro 1033
intro 1034
mp 866 951 1035
intro 1036
dne 1037
mp 862 1038 950
mp 896 950 950
intro 1040
intro 1041
mp 899 1014 1042
intro 1043
dne 1044
mp 895 1045 950
mp 387 1039 1046
intro 1047
mp 958 1032 1048
intro 1049
mp 944 1026 1050
intro 1051
intro 1052
mp 949 950 1053
mp 925 950 950
intro 1055
intro 1056
mp 927 1007 1057
intro 1058
dne 1059
spec 937 1 950
mp 933 950 950
intro 1062
intro 1063
mp 936 1061 1064
intro 1065
dne 1066
mp 895 970 950
intro 1068
mp 944 950 950
intro 1070
intro 1071
mp 946 950 1072
intro 1073
dne 1074
mp 862 1075 950
mp 942 1069 1076
intro 1077
mp 932 1067 1078
intro 1079
mp 896 950 1080
imp 942 83
imp 1082 895
imp 895 1082
imp 1084 83
imp 1083 1085
spec 937 5 950
mp 1083 950 950
intro 1088
intro 1089
mp 1086 1087 1090
intro 1091
dne 1092
mp 387 1039 950
intro 1094
mp 943 950 950
intro 1096
intro 1097
mp 946 950 1098
intro 1099
dne 1100
mp 942 1101 950
mp 862 1095 1102
intro 1103
mp 1082 1093 1104
intro 1105
mp 897 1081 1106
intro 1107
mp 900 1060 1108
intro 1109
mp 948 1054 1110
intro 1111
intro 1112
gen 1113
gen 1114
intro 1115
mp 834 957 950
mp 862 950 1117
intro 1118
dne 1119
intro 1120
mp 933 950 1121
intro 1095
mp 934 1122 1123
intro 1124
gen 1125
mp 938 1116 1126
intro 1127
imp 987 83
all 1129
imp 1130 83
spec 881 5 950
spec 1131 1 1132
imp 993 895
imp 895 993
imp 1135 83
imp 1134 1136
imp 1137 83
+ 126 843
+ 111 365
= 1139 1140
imp 1141 83
all 1142
imp 1143 83
imp 1144 83
all 1145
imp 1146 83
imp 1147 1138
imp 1138 1147
imp 1149 83
imp 1148 1150
+ 471 843
= 1152 884
imp 1153 83
all 1154
imp 1155 83
imp 1156 83
all 1157
imp 1158 83
= 126 383
imp 1160 83
all 1161
imp 1162 83
imp 1163 387
imp 387 1163
imp 1165 83
imp 1164 1166
imp 1167 83
imp 1159 1168
imp 1168 1159
imp 1170 83
imp 1169 1171
imp 1172 83
spec 906 17 950
spec 1173 5 1174
mp 1148 950 950
intro 1176
intro 1177
mp 1151 1175 1178
intro 1179
dne 1180
+ 126 365
= 883 1182
imp 1183 83
all 1184
imp 1185 83
imp 1186 83
all 1187
imp 1188 83
= 1139 884
imp 1190 83
all 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
+ 17 843
= 1197 1182
imp 1198 83
all 1199
imp 1200 83
imp 1201 83
all 1202
imp 1203 83
imp 1196 1204
= 1197 1140
imp 1206 83
all 1207
imp 1208 83
imp 1209 83
all 1210
imp 1211 83
imp 891 1212
all 1213
spec 464 353 950
spec 1214 5 1215
spec 1205 17 1216
imp 1189 391
imp 391 1189
imp 1219 83
imp 1218 1220
+ 471 365
= 1139 1222
imp 1223 83
all 1224
imp 1225 83
imp 1226 83
all 1227
imp 1228 83
imp 1229 391
imp 391 1229
imp 1231 83
imp 1230 1232
imp 1233 83
imp 869 1234
= 1152 1140
imp 1236 83
all 1237
imp 1238 83
imp 1239 83
all 1240
imp 1241 83
imp 1242 391
imp 391 1242
imp 1244 83
imp 1243 1245
imp 1246 83
imp 117 1247
all 1248
imp 1147 391
imp 391 1147
imp 1251 83
imp 1250 1252
imp 1253 83
imp 104 1254
all 1255
all 1256
spec 920 353 950
spec 1257 5 1258
spec 1249 17 1259
spec 1235 1 1260
mp 873 950 950
intro 1262
intro 1263
mp 876 950 1264
intro 1265
dne 1266
mp 872 1267 950
mp 200 1261 1268
mp 1219 950 950
intro 1270
intro 1271
mp 1221 1269 1272
intro 1273
dne 1274
spec 396 1 950
mp 392 950 950
intro 1277
intro 1278
mp 395 1276 1279
intro 1280
dne 1281
= 112 126
imp 1283 83
all 1284
imp 1285 83
imp 1286 869
imp 131 190
imp 1288 83
imp 1287 1289
imp 1290 83
imp 1291 387
spec 1292 1 950
mp 877 1293 950
mp 387 1282 1294
mp 391 1275 1295
mp 1189 1217 1296
mp 1147 1181 1297
mp 1138 950 1298
intro 1299
gen 1300
mp 879 1133 1301
intro 1302
dne 1303
intro 1304
mp 924 950 1305
mp 393 950 950
intro 1307
intro 1308
mp 395 1276 1309
intro 1310
dne 1311
mp 1218 950 950
intro 1313
intro 1314
mp 1221 1269 1315
intro 1316
dne 1317
= 1197 1222
imp 1319 83
all 1320
imp 1321 83
imp 1322 83
all 1323
imp 1324 83
imp 1159 1325
spec 1214 17 1215
spec 1326 5 1327
mp 1149 950 950
intro 1329
intro 1330
mp 1151 1175 1331
intro 1332
dne 1333
mp 1138 1334 950
mp 1147 1328 1335
mp 1189 1318 1336
mp 391 1312 1337
intro 1338
gen 1339
intro 1340
mp 925 1306 1341
intro 1342
intro 1343
gen 1344
gen 1345
mp 931 1128 1346
intro 1347
+ 132 565
= 574 1349
imp 1350 83
all 1351
imp 1352 83
imp 1353 83
all 1354
imp 1355 83
imp 1356 911
imp 911 1356
imp 1358 83
imp 1357 1359
+ 471 17
+ 1361 731
= 730 1362
imp 1363 83
all 1364
imp 1365 83
imp 1366 83
all 1367
imp 1368 83
= 565 5
imp 1370 83
all 1371
imp 1372 83
imp 1369 1373
imp 1373 1369
imp 1375 83
imp 1374 1376
imp 1377 83
v n7
* 1379 5
+ 111 1380
* 1379 1
+ 596 1382
= 1381 1383
imp 1384 83
all 1385
imp 1386 83
imp 1387 83
all 1388
imp 1389 83
= 731 5
imp 1391 83
all 1392
imp 1393 83
imp 1390 1394
imp 1394 1390
imp 1396 83
imp 1395 1397
imp 1398 83
all 1399
spec 611 111 950
spec 1400 17 1401
spec 1378 1 1402
mp 1357 950 950
intro 1404
intro 1405
mp 1360 1403 1406
intro 1407
dne 1408
+ 17 731
= 730 1410
imp 1411 83
all 1412
imp 1413 83
imp 1414 83
all 1415
imp 1416 83
= 1 134
refl 25
law 1419
subst 1418 25 5 950 1420
subst 1417 5 25 1421 950
mp 1356 1409 1422
intro 1423
mp 912 950 1424
mp 1358 950 950
intro 1426
intro 1427
mp 1360 1403 1428
intro 1429
dne 1430
mp 911 1431 950
subst 1417 25 5 950 1432
intro 1433
mp 913 1425 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
mp 921 1348 1441
intro 1442
+ 0 365
= 1197 1444
imp 1445 83
all 1446
imp 1447 83
imp 1448 83
all 1449
imp 1450 83
imp 1451 391
spec 440 353 950
spec 1452 1 1453
= 883 1444
imp 1455 83
all 1456
imp 1457 83
imp 1458 83
all 1459
imp 1460 83
imp 1196 891
imp 1189 1462
imp 891 1196
imp 1147 1464
all 1465
all 1466
spec 663 353 950
spec 1467 1 1468
spec 1466 5 1469
spec 1463 0 1470
spec 1205 1 1216
mp 891 1472 950
mp 1212 1471 1473
= 365 17
imp 1475 83
all 1476
imp 1477 83
imp 391 1451
spec 594 353 950
spec 1479 5 1480
imp 895 1478
imp 1478 895
imp 1483 83
imp 1482 1484
spec 396 5 950
mp 1482 950 950
intro 1487
intro 1488
mp 1485 1486 1489
intro 1490
dne 1491
mp 895 1492 950
mp 1478 1481 1493
mp 1461 1474 1494
mp 1451 1454 1495
mp 391 1312 1496
intro 1497
mp 896 950 1498
mp 1483 950 950
intro 1500
intro 1501
mp 1485 1486 1502
intro 1503
dne 1504
spec 1452 5 1453
imp 891 1159
imp 1242 1507
all 1508
spec 1467 5 1468
spec 1509 1 1510
spec 1465 0 1511
spec 1214 1 1215
spec 1213 5 1513
mp 1212 1514 1473
mp 891 1512 1515
spec 1479 1 1480
mp 387 1282 950
mp 391 1517 1518
mp 1451 1516 1519
mp 1461 1506 1520
mp 1478 1505 1521
intro 1522
mp 897 1499 1523
intro 1524
intro 1525
mp 901 950 1526
+ 51 843
= 1528 884
imp 1529 83
all 1530
imp 1531 83
imp 1532 83
all 1533
imp 1534 83
+ 51 365
= 883 1536
imp 1537 83
all 1538
imp 1539 83
imp 1540 83
all 1541
imp 1542 83
= 1139 1536
imp 1544 83
all 1545
imp 1546 83
imp 1547 83
all 1548
imp 1549 83
imp 1535 1196
imp 1550 1551
spec 1509 51 1510
spec 1552 1 1553
imp 354 327
= 366 111
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
imp 364 1560
imp 1561 83
imp 360 1562
imp 1563 83
imp 1555 1564
imp 1565 83
imp 1566 83
all 1567
imp 818 83
all 1569
imp 1570 83
spec 348 5 950
spec 1571 353 1572
imp 354 307
= 366 126
imp 1575 83
all 1576
imp 1577 83
imp 1578 83
imp 364 1579
imp 1580 83
imp 360 1581
imp 1582 83
imp 1574 1583
imp 1584 83
imp 1585 378
imp 993 83
all 1586
imp 1587 1588
imp 1588 1587
imp 1590 83
imp 1589 1591
spec 841 17 950
mp 1589 950 950
intro 1594
intro 1595
mp 1592 1593 1596
intro 1597
dne 1598
mp 1587 1599 950
spec 1586 1 1600
mp 1566 1601 950
spec 1213 17 1513
imp 1585 1325
= 1 126
imp 265 1605
= 333 471
imp 1607 83
all 1608
imp 1609 83
imp 1610 83
imp 332 1611
imp 1612 83
imp 297 1613
imp 1614 83
imp 1606 1615
imp 1616 83
+ 728 309
= 426 1618
imp 1619 83
all 1620
imp 1621 83
imp 1622 83
all 1623
imp 1624 83
imp 1617 1625
all 1626
spec 548 17 950
spec 1627 353 1628
spec 1604 1 1629
mp 1566 1630 950
mp 1204 1603 1631
subst 1159 1 51 1602 1632
mp 1550 950 1633
intro 1634
gen 1635
mp 1568 1573 1636
intro 1637
dne 1638
mp 1543 1554 1639
= 1197 1536
imp 1641 83
all 1642
imp 1643 83
imp 1644 83
all 1645
imp 1646 83
spec 1213 51 1513
imp 377 83
all 1649
spec 348 1 950
spec 347 353 1651
imp 1566 378
all 1653
imp 958 1654
imp 1654 958
imp 1656 83
imp 1655 1657
spec 841 5 950
mp 1655 950 950
intro 1660
intro 1661
mp 1658 1659 1662
intro 1663
dne 1664
mp 1135 950 950
intro 1666
intro 1667
mp 1137 950 1668
intro 1669
dne 1670
mp 895 1671 950
mp 993 950 1672
intro 1673
mp 958 1665 1674
spec 1653 1 1675
mp 377 1676 950
imp 1566 1204
+ 471 309
= 426 1679
imp 1680 83
all 1681
imp 1682 83
imp 1683 83
all 1684
imp 1685 83
imp 818 1686
all 1687
spec 548 5 950
spec 1688 353 1689
spec 1678 1 1690
mp 377 1691 950
mp 1212 1514 1692
subst 1196 1 51 1677 1693
mp 1543 950 1694
intro 1695
gen 1696
mp 1650 1652 1697
intro 1698
dne 1699
mp 1647 1648 1700
mp 1535 1640 1701
mp 891 950 1702
intro 1703
+ 0 843
= 1705 884
imp 1706 83
all 1707
imp 1708 83
imp 1709 83
all 1710
imp 1711 83
= 1139 1444
imp 1713 83
all 1714
imp 1715 83
imp 1716 83
all 1717
imp 1718 83
imp 1712 1196
imp 1719 1720
spec 1509 0 1510
spec 1721 1 1722
mp 1461 1723 1494
spec 1213 0 1513
mp 899 950 1042
intro 1726
dne 1727
mp 895 1728 950
mp 387 1282 1729
mp 391 1517 1730
mp 1451 1725 1731
mp 1712 1724 1732
mp 891 950 1733
intro 1734
mp 958 1704 1735
intro 1736
dne 1737
intro 1738
mp 902 1527 1739
intro 1740
gen 1741
gen 1742
mp 907 1443 1743
intro 1744
imp 120 83
imp 1746 974
spec 205 5 950
spec 1747 1 1748
mp 199 1749 950
imp 1291 83
all 1751
imp 1752 83
spec 1751 1 950
intro 950
mp 873 950 1755
mp 116 950 950
intro 1757
dne 1758
intro 1759
mp 874 1756 1760
intro 1761
mp 877 1754 1762
intro 1763
mp 1753 950 1764
intro 1765
gen 1766
mp 202 1750 1767
intro 1768
dne 1769
mp 880 950 1770
intro 1771
+ 1 0
= 1773 5
imp 203 1774
= 0 0
imp 107 1776
imp 1777 83
imp 1775 1778
imp 1779 83
spec 878 0 950
+ 5 0
= 1782 1
spec 213 1 950
spec 212 5 1784
mp 203 1785 950
mp 107 1786 950
add0 1
law 1788
subst 1783 1 5 1787 1789
intro 1790
mp 1775 950 1791
refl 0
law 1793
intro 1794
mp 1777 1792 1795
intro 1796
mp 1780 1781 1797
intro 1798
mp 880 950 1799
intro 1800
mp 199 1772 1801
intro 1802
dne 1803
gen 1804
gen 1805
mp 882 1745 1806
intro 1807
imp 354 190
+ 843 1
= 1810 17
imp 1811 83
imp 364 1812
imp 1813 83
imp 1814 83
all 1815
imp 1816 83
imp 360 1817
imp 1818 83
imp 1809 1819
imp 1820 83
imp 1821 83
all 1822
spec 305 1 950
spec 304 353 1824
= 111 858
imp 1826 83
all 1827
imp 1828 83
= 17 844
spec 1827 5 950
* 353 17
+ 1832 51
= 1 1833
= 1833 1
imp 354 265
+ 1832 1
= 1837 111
imp 1838 83
imp 364 1839
imp 1840 83
imp 1841 83
all 1842
imp 1843 83
imp 360 1844
imp 1845 83
imp 1836 1846
imp 1847 83
imp 354 264
* 353 111
+ 1850 1
= 1851 126
imp 1852 83
imp 364 1853
imp 1854 83
imp 1855 83
all 1856
imp 1857 83
imp 360 1858
imp 1859 83
imp 1849 1860
imp 1861 83
imp 1585 1838
imp 1862 1863
= 1837 471
imp 1865 83
imp 364 1866
imp 1867 83
imp 1868 83
all 1869
imp 1870 83
imp 360 1871
imp 1872 83
imp 1836 1873
imp 1874 83
imp 354 1605
= 366 471
imp 1877 83
all 1878
imp 1879 83
imp 1880 83
imp 364 1881
imp 1882 83
imp 360 1883
imp 1884 83
imp 1876 1885
imp 1886 83
= 1810 126
imp 1887 1888
imp 1875 1889
all 1890
= 276 728
imp 1892 83
imp 274 1893
imp 1894 83
imp 1895 83
all 1896
imp 1897 83
imp 270 1898
imp 1899 83
imp 266 1900
imp 1901 83
= 1 471
imp 264 1903
= 310 728
imp 1905 83
all 1906
imp 1907 83
imp 1908 83
imp 249 1909
imp 1910 83
imp 270 1911
imp 1912 83
imp 1904 1913
imp 1914 83
= 250 471
imp 1915 1916
imp 1902 1917
all 1918
all 1919
spec 536 17 950
spec 1920 353 1921
spec 1891 5 1922
spec 1864 1 1923
mp 1848 1924 950
mp 1566 1925 950
= 1833 1837
refl 1
law 1928
subst 355 1 51 1602 1929
refl 844
law 1931
subst 1927 51 1 1930 1932
subst 1835 1810 17 1926 1933
subst 1834 844 17 1934 1932
mp 1830 1831 1935
intro 1936
mp 1829 950 1937
intro 1938
gen 1939
mp 1568 1573 1940
intro 1941
dne 1942
mp 942 950 1943
intro 1944
gen 1945
mp 1823 1825 1946
intro 1947
dne 1948
intro 1949
mp 863 950 1950
refl 5
law 1952
subst 327 5 858 950 1953
spec 856 1 950
subst 834 858 5 1954 1955
mp 958 950 1956
intro 1957
gen 1958
mp 861 950 1959
intro 1960
dne 1961
intro 1962
mp 864 1951 1963
intro 1964
gen 1965
mp 868 1808 1966
intro 1967
spec 850 1 950
imp 855 849
imp 849 855
imp 1971 83
imp 1970 1972
spec 396 858 950
mp 1970 950 950
intro 1975
intro 1976
mp 1973 1974 1977
intro 1978
dne 1979
mp 855 1980 950
mp 849 1969 1981
intro 1982
gen 1983
mp 857 1968 1984
intro 1985
= 365 1833
imp 1987 83
spec 847 5 950
spec 1988 1 1989
mp 845 1990 950
mp 83 950 1991
intro 1992
gen 1993
mp 847 950 1994
intro 1995
dne 1996
intro 1997
gen 1998
mp 851 1986 1999
intro 2000
imp 203 83
s 1833
+ 2003 1
= 2004 1833
imp 2005 83
all 2006
imp 2007 83
spec 180 844 950
+ 1833 1
= 2010 1833
imp 2011 83
all 2012
imp 2013 83
+ 1850 51
s 2015
+ 2016 1
= 2017 2015
imp 2018 83
all 2019
imp 2020 83
+ 2015 1
= 2022 5
imp 2023 83
all 2024
imp 2025 83
= 2017 5
imp 2027 83
all 2028
imp 2029 83
imp 2026 2030
imp 2021 2031
* 353 126
+ 2033 51
s 2034
+ 2035 1
= 2036 17
imp 2037 83
all 2038
imp 2039 83
= 2036 5
imp 2041 83
all 2042
imp 2043 83
imp 107 2044
imp 2040 2045
all 2046
s 844
spec 124 2048 950
spec 2047 844 2049
spec 2032 844 2050
* 353 167
+ 2052 1
= 2053 1833
imp 2054 83
all 2055
imp 2056 83
= 2004 2052
imp 2058 83
all 2059
imp 2060 83
* 353 227
= 2017 2062
imp 2063 83
all 2064
imp 2065 83
+ 2062 1
= 2067 5
imp 2068 83
all 2069
imp 2070 83
imp 2071 2030
imp 2066 2072
* 353 6
spec 2047 2074 2049
spec 2073 844 2075
= 2048 2074
= 2003 1
imp 2078 2030
spec 109 2048 950
spec 2079 2074 2080
+ 5 5
+ 51 2082
+ 51 2083
= 1 2052
= 2052 1
+ 51 51
+ 51 5
* 2087 2088
+ 51 17
* 2087 2090
= 2091 1
+ 2088 2088
+ 2090 2090
= 2094 1
+ 5 2088
+ 51 2096
+ 17 2090
+ 51 2098
= 2099 215
+ 17 215
+ 51 25
= 2101 2102
+ 111 8
+ 5 112
= 2104 2105
all 2106
spec 34 5 950
spec 2107 51 2108
spec 2103 5 2109
refl 2097
law 2111
subst 2100 2096 2083 2110 2112
+ 2090 1
= 2114 2102
+ 2088 1
+ 51 8
= 2116 2117
all 2118
spec 23 51 950
spec 2119 5 2120
spec 2115 2088 2121
subst 2095 2097 2084 2113 2122
* 51 2088
+ 2124 2124
* 51 2090
+ 2126 2126
= 2127 1
+ 2088 2124
+ 2090 2126
= 2130 2114
= 2126 1
* 51 51
* 51 5
+ 2133 2134
* 51 17
+ 2133 2136
= 2137 1
+ 51 2134
+ 51 2136
= 2140 215
spec 56 5 950
refl 2139
law 2143
subst 2141 2134 5 2142 2144
+ 1 2136
= 2137 2146
spec 56 51 950
refl 2135
law 2149
subst 2147 2133 51 2148 2150
subst 2138 2139 2088 2145 2151
* 51 215
+ 2133 55
= 2153 2154
* 51 8
+ 2134 55
= 2156 2157
all 2158
spec 74 51 950
spec 2159 51 2160
spec 2155 5 2161
subst 2132 2135 2088 2152 2162
refl 2129
law 2164
subst 2131 2124 2088 2163 2165
+ 1 2126
= 2127 2167
refl 2125
law 2169
subst 2168 2124 2088 2163 2170
subst 2128 2129 2093 2166 2171
* 2087 1
+ 55 55
= 2173 2174
* 2088 1
+ 55 59
= 2176 2177
all 2178
spec 80 51 950
spec 2179 51 2180
spec 2175 2088 2181
subst 2092 2125 2093 2172 2182
subst 2092 2093 2084 2123 2183
* 2087 6
* 2087 167
= 2186 2173
= 167 1
+ 5 51
= 25 42
spec 15 5 950
spec 2190 51 2191
+ 17 51
= 1 2193
= 2193 1
s 1782
+ 17 0
s 2197
= 2198 192
add0 5
law 2200
refl 2196
law 2202
subst 2199 1782 5 2201 2203
addS 5 0
law 2205
subst 2195 2196 6 2204 2206
refl 2189
law 2208
subst 2194 2189 6 2207 2209
subst 2188 2189 2088 2192 2210
refl 2185
law 2212
subst 2187 6 2088 2211 2213
* 1 167
= 2052 2215
= 1 2087
= 2087 1
+ 51 0
s 2219
= 2220 192
add0 51
law 2222
refl 2220
law 2224
subst 2221 2219 51 2223 2225
addS 51 0
law 2227
subst 2218 2220 353 2226 2228
refl 2087
law 2230
subst 2217 2087 353 2229 2231
refl 2074
law 2233
subst 2216 353 2087 2232 2234
subst 2086 2185 2089 2214 2235
subst 2086 2089 2084 2184 2236
subst 2085 2074 2084 2237 2234
+ 2083 51
+ 17 17
+ 51 2240
+ 2241 51
= 2242 1
+ 2082 51
+ 51 2244
+ 2240 51
+ 51 2246
= 2247 215
= 2246 1
+ 5 2189
+ 17 2193
= 2251 25
refl 2250
law 2253
subst 2252 2189 2088 2192 2254
+ 2240 1
+ 17 25
= 2256 2257
= 158 2104
all 2259
spec 23 5 950
spec 2260 5 2261
spec 2258 51 2262
subst 2249 2250 2096 2255 2263
subst 2249 2096 2083 2110 2264
refl 2245
law 2266
subst 2248 2244 2083 2265 2267
+ 2241 1
+ 51 2256
= 2269 2270
spec 2119 2082 2120
spec 2271 51 2272
subst 2243 2245 2084 2268 2273
s 2083
= 1 2242
+ 2083 0
s 2277
+ 2241 0
s 2279
= 2280 192
add0 2083
law 2282
refl 2278
law 2284
subst 2281 2277 2083 2283 2285
addS 2083 0
law 2287
subst 2243 2278 2275 2286 2288
refl 2239
law 2290
subst 2276 2239 2275 2289 2291
= 2003 192
+ 1 51
= 1833 2294
= 1832 1
* 2087 5
* 2087 17
= 2298 1
+ 2134 2134
+ 2136 2136
= 2301 1
+ 5 2134
+ 17 2136
= 2304 25
refl 2303
law 2306
subst 2305 2134 5 2142 2307
= 2301 2146
refl 2300
law 2310
subst 2309 2134 5 2142 2311
subst 2302 2303 2082 2308 2312
spec 2175 5 2181
subst 2299 2300 2082 2313 2314
* 1 17
= 1832 2316
refl 843
law 2318
subst 2317 353 2087 2232 2319
subst 2296 2297 2082 2315 2320
subst 2295 843 2082 2321 1932
subst 1835 2244 2083 2265 2322
refl 2048
law 2324
subst 2293 844 2083 2323 2325
subst 2078 2275 2239 2292 2326
subst 2078 2239 2084 2274 2327
subst 2078 2084 2074 2238 2328
mp 2077 2081 2329
mp 2061 2076 2330
= 1810 1833
imp 2332 83
all 2333
imp 2334 83
= 2053 843
imp 2336 83
all 2337
imp 2338 83
= 2067 1832
imp 2340 83
all 2341
imp 2342 83
= 1837 5
imp 2344 83
all 2345
imp 2346 83
imp 2347 2071
imp 2343 2348
* 353 469
+ 2350 1
= 2351 17
imp 2352 83
all 2353
imp 2354 83
= 2351 5
imp 2356 83
all 2357
imp 2358 83
imp 107 2359
imp 2355 2360
all 2361
spec 124 2074 950
spec 2362 365 2363
spec 2349 844 2364
+ 353 1
= 2366 353
imp 2367 83
all 2368
imp 2369 83
= 492 5
imp 2371 83
all 2372
imp 2373 83
= 2067 843
imp 2375 83
all 2376
imp 2377 83
imp 2374 2378
imp 2370 2379
= 1837 843
imp 2381 83
all 2382
imp 2383 83
imp 107 2384
imp 2370 2385
all 2386
= 2366 111
imp 2388 83
all 2389
imp 2390 83
= 1837 147
imp 2392 83
all 2393
imp 2394 83
imp 107 2395
imp 2391 2396
all 2397
all 2398
spec 156 353 950
spec 2399 353 2400
spec 2387 6 2401
spec 2380 1 2402
spec 91 353 950
mp 2370 2403 2404
spec 467 1 950
spec 466 5 2406
mp 2002 2407 950
mp 185 2405 2408
mp 2339 2365 2409
= 843 1
imp 2411 2347
spec 109 365 950
spec 2412 844 2413
mp 845 2414 950
mp 2335 2410 2415
mp 2057 2331 2416
mp 2008 2051 2417
spec 91 844 950
mp 2014 2418 2419
mp 2008 2009 2420
mp 83 950 2421
intro 2422
s 1832
+ 2424 1
= 2425 1832
imp 2426 83
all 2427
imp 2428 83
spec 180 843 950
= 1837 1832
imp 2431 83
all 2432
imp 2433 83
s 1850
+ 2435 1
= 2436 1850
imp 2437 83
all 2438
imp 2439 83
= 1851 5
imp 2441 83
all 2442
imp 2443 83
= 2436 5
imp 2445 83
all 2446
imp 2447 83
imp 2444 2448
imp 2440 2449
s 2033
+ 2451 1
= 2452 17
imp 2453 83
all 2454
imp 2455 83
= 2452 5
imp 2457 83
all 2458
imp 2459 83
imp 107 2460
imp 2456 2461
all 2462
s 843
spec 124 2464 950
spec 2463 843 2465
spec 2450 843 2466
= 1810 1832
imp 2468 83
all 2469
imp 2470 83
= 2425 843
imp 2472 83
all 2473
imp 2474 83
= 2436 1832
imp 2476 83
all 2477
imp 2478 83
imp 2347 2448
imp 2479 2480
spec 2463 365 2465
spec 2481 843 2482
= 2464 365
= 2424 1
imp 2485 2448
spec 109 2464 950
spec 2486 365 2487
= 1 843
refl 365
law 2490
subst 2489 365 844 950 2491
subst 1834 844 2083 2323 1932
s 2082
= 1 2246
+ 2082 0
s 2496
+ 2240 0
s 2498
= 2499 192
add0 2082
law 2501
refl 2497
law 2503
subst 2500 2496 2082 2502 2504
addS 2082 0
law 2506
subst 2249 2497 2494 2505 2507
refl 2244
law 2509
subst 2495 2244 2494 2508 2510
= 2424 192
refl 2464
law 2513
subst 2512 843 2082 2321 2514
subst 2485 2494 2244 2511 2515
subst 2485 2244 2083 2265 2516
subst 2485 2083 844 2493 2517
subst 2485 844 365 2492 2518
mp 2484 2488 2519
mp 2475 2483 2520
spec 2387 1 2401
spec 2386 5 2522
mp 2370 2523 2404
mp 203 2524 950
mp 2471 2521 2525
mp 2429 2467 2526
spec 91 843 950
mp 2434 2527 2528
mp 2429 2430 2529
mp 83 950 2530
intro 2531
mp 2002 2423 2532
intro 2533
dne 2534
intro 2535
gen 2536
gen 2537
mp 848 2001 2538
intro 2539
imp 1566 379
spec 381 5 950
spec 2541 1 2542
mp 377 2543 950
imp 190 1478
imp 1478 190
imp 2546 83
imp 2545 2547
= 365 111
imp 2549 83
all 2550
imp 2551 83
imp 190 2552
imp 2552 190
imp 2554 83
imp 2553 2555
imp 2556 83
imp 1566 2557
= 70 126
imp 2559 83
all 2560
imp 2561 83
imp 190 2562
imp 2562 190
imp 2564 83
imp 2563 2565
imp 2566 83
imp 818 2567
all 2568
spec 796 5 950
spec 2569 353 2570
spec 2558 1 2571
mp 377 2572 950
mp 2545 950 950
intro 2574
intro 2575
mp 2548 2573 2576
intro 2577
dne 2578
mp 190 2579 950
mp 1478 1505 2580
mp 895 950 2581
intro 2582
mp 191 2544 2583
intro 2584
gen 2585
intro 2586
mp 837 950 2587
= 0 51
= 215 51
imp 2590 83
all 2591
imp 2592 83
= 0 1
imp 2594 83
imp 219 2595
spec 188 0 950
spec 2596 51 2597
spec 225 0 950
mp 2593 2598 2599
spec 1653 1 950
mp 377 2601 950
imp 1566 190
all 2603
imp 895 2604
imp 2604 895
imp 2606 83
imp 2605 2607
spec 832 5 950
mp 2605 950 950
intro 2610
intro 2611
mp 2608 2609 2612
intro 2613
dne 2614
mp 895 2615 950
spec 2603 1 2616
mp 377 2617 950
subst 355 1 0 2618 1929
subst 2594 1 51 2602 2619
mp 2589 2600 2620
mp 83 950 2621
intro 2622
gen 2623
mp 1650 1652 2624
intro 2625
dne 2626
intro 2627
intro 2628
mp 838 2588 2629
intro 2630
gen 2631
mp 842 2540 2632
intro 2633
+ 111 69
+ 0 70
= 2635 2636
imp 2637 83
all 2638
imp 2639 83
imp 2640 83
all 2641
imp 2642 83
imp 344 190
all 2644
imp 219 2645
imp 2643 2646
spec 824 1 950
spec 823 0 2648
spec 2647 353 2649
mp 1451 2650 1519
= 2087 353
spec 358 51 950
= 1 353
refl 353
law 2655
subst 2654 353 2087 2232 2656
mp 2652 2653 2657
intro 2658
mp 360 2651 2659
intro 2660
mp 828 950 2661
spec 2603 1 950
mp 377 2663 950
subst 1196 1 0 2664 1693
mp 1461 950 2665
intro 2666
gen 2667
mp 1650 1652 2668
intro 2669
dne 2670
mp 1451 1454 2671
mp 391 1312 2672
intro 2673
mp 829 2662 2674
intro 2675
gen 2676
mp 833 2634 2677
intro 2678
= 492 17
imp 2680 83
all 2681
imp 2682 83
= 168 126
imp 2684 83
all 2685
imp 2686 83
imp 274 103
imp 2687 2688
imp 651 2689
all 2690
spec 641 5 950
spec 2691 1 2692
spec 639 17 2693
+ 471 147
= 2695 538
imp 2696 83
all 2697
imp 2698 83
imp 2699 83
all 2700
imp 2701 83
+ 728 444
= 443 2703
imp 2704 83
all 2705
imp 2706 83
imp 2707 83
all 2708
imp 2709 83
+ 728 442
= 2711 445
imp 2712 83
all 2713
imp 2714 83
imp 2715 83
all 2716
imp 2717 83
imp 2718 452
imp 2710 2719
+ 126 729
+ 111 731
= 2721 2722
imp 2723 83
all 2724
imp 2725 83
imp 2726 83
all 2727
imp 2728 83
+ 111 729
= 2730 1410
imp 2731 83
all 2732
imp 2733 83
imp 2734 83
all 2735
imp 2736 83
= 2721 1410
imp 2738 83
all 2739
imp 2740 83
imp 2741 83
all 2742
imp 2743 83
imp 2737 2744
imp 2729 2745
all 2746
all 2747
spec 663 5 950
spec 2748 1 2749
spec 661 111 2750
spec 2720 17 2751
imp 264 1605
= 310 471
imp 2754 83
all 2755
imp 2756 83
imp 2757 83
imp 249 2758
imp 2759 83
imp 270 2760
imp 2761 83
imp 2753 2762
imp 2763 83
= 453 2703
imp 2765 83
all 2766
imp 2767 83
imp 2768 83
all 2769
imp 2770 83
imp 2764 2771
imp 265 1903
= 333 728
imp 2774 83
all 2775
imp 2776 83
imp 2777 83
imp 332 2778
imp 2779 83
imp 297 2780
imp 2781 83
imp 2773 2782
imp 2783 83
+ 1379 309
= 426 2785
imp 2786 83
all 2787
imp 2788 83
imp 2789 83
all 2790
imp 2791 83
imp 2784 2792
all 2793
spec 548 111 950
spec 2794 5 2795
spec 2772 1 2796
mp 818 2797 950
mp 1686 2752 2798
mp 2702 2799 950
mp 545 2694 2800
mp 815 950 950
intro 2802
intro 2803
mp 817 950 2804
intro 2805
dne 2806
= 215 227
imp 2808 83
all 2809
imp 2810 83
= 215 469
imp 2812 83
all 2813
imp 2814 83
= 470 5
imp 2816 83
all 2817
imp 2818 83
imp 2819 219
imp 2815 2820
imp 107 219
imp 297 2822
all 2823
spec 124 51 950
spec 2824 167 2825
spec 2821 5 2826
= 2 111
imp 2828 83
all 2829
imp 2830 83
imp 96 225
spec 174 0 950
spec 2832 17 2833
spec 96 17 950
mp 2831 2834 2835
mp 2811 2827 2836
mp 2683 2837 950
mp 297 2807 2838
mp 332 950 950
intro 2840
intro 2841
mp 813 2839 2842
intro 2843
dne 2844
mp 332 2801 2845
mp 2683 2846 950
intro 2847
gen 2848
intro 2849
intro 2850
gen 2851
gen 2852
gen 2853
mp 825 2679 2854
intro 2855
+ 126 147
= 2857 427
imp 2858 83
all 2859
imp 2860 83
imp 2861 83
all 2862
imp 2863 83
+ 0 444
= 453 2865
imp 2866 83
all 2867
imp 2868 83
imp 2869 83
all 2870
imp 2871 83
imp 2872 415
spec 440 5 950
spec 2873 17 2874
+ 471 442
= 2876 445
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
+ 17 562
= 2884 575
imp 2885 83
all 2886
imp 2887 83
imp 2888 83
all 2889
imp 2890 83
imp 651 2891
all 2892
spec 464 5 950
spec 2893 1 2894
spec 462 17 2895
+ 471 444
= 453 2897
imp 2898 83
all 2899
imp 2900 83
imp 2901 83
all 2902
imp 2903 83
imp 321 2904
spec 1627 5 1628
spec 2905 1 2906
mp 344 2907 950
mp 545 2896 2908
subst 2883 1 0 950 2909
mp 2864 2875 2910
intro 2911
mp 789 950 2912
imp 264 190
= 310 0
imp 2915 83
all 2916
imp 2917 83
imp 2918 83
imp 249 2919
imp 2920 83
imp 270 2921
imp 2922 83
imp 2914 2923
imp 2924 83
imp 2925 83
all 2926
imp 781 83
all 2928
imp 2929 83
spec 348 0 950
spec 2930 5 2931
= 111 0
imp 2933 190
= 215 126
imp 2935 83
all 2936
imp 2937 83
+ 444 5
= 2939 0
imp 2940 83
all 2941
imp 2942 83
imp 2943 83
imp 274 2944
imp 2945 83
imp 2938 2946
imp 2947 83
imp 2934 2948
imp 2949 83
imp 2950 190
spec 783 17 950
spec 2951 1 2952
mp 2925 2953 950
= 2876 2865
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
imp 2961 103
imp 103 2961
imp 2963 83
imp 2962 2964
= 17 126
imp 2933 2966
= 492 126
imp 2968 83
all 2969
imp 2970 83
+ 444 111
= 2972 471
imp 2973 83
all 2974
imp 2975 83
imp 2976 83
imp 2971 2977
imp 2978 83
imp 2938 2979
imp 2980 83
imp 2967 2981
imp 2982 83
+ 728 562
+ 0 565
= 2984 2985
imp 2986 83
all 2987
imp 2988 83
imp 2989 83
all 2990
imp 2991 83
imp 2992 513
imp 513 2992
imp 2994 83
imp 2993 2995
imp 2996 83
imp 2950 2997
imp 2983 2998
= 5 471
imp 692 3000
= 703 728
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
imp 702 3006
imp 3007 83
imp 698 3008
imp 3009 83
imp 3001 3010
imp 3011 83
imp 692 190
= 716 0
imp 3014 83
all 3015
imp 3016 83
imp 3017 83
imp 506 3018
imp 3019 83
imp 698 3020
imp 3021 83
imp 3013 3022
imp 3023 83
+ 1379 729
+ 0 731
= 3025 3026
imp 3027 83
all 3028
imp 3029 83
imp 3030 83
all 3031
imp 3032 83
imp 3033 103
imp 103 3033
imp 3035 83
imp 3034 3036
imp 3037 83
imp 3024 3038
imp 3012 3039
all 3040
= 471 0
= 5 728
imp 3042 3043
= 215 728
imp 3045 83
all 3046
imp 3047 83
= 168 728
imp 3049 83
all 3050
imp 3051 83
+ 731 17
= 3053 1379
imp 3054 83
all 3055
imp 3056 83
imp 3057 83
imp 3052 3058
imp 3059 83
imp 3048 3060
imp 3061 83
imp 3044 3062
imp 3063 83
imp 3042 327
= 7 728
imp 3066 83
all 3067
imp 3068 83
+ 731 5
= 3070 111
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
imp 3069 3075
imp 3076 83
imp 3048 3077
imp 3078 83
imp 3065 3079
imp 3080 83
v n8
+ 3082 1380
+ 126 1382
= 3083 3084
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
imp 3091 103
imp 103 3091
imp 3093 83
imp 3092 3094
imp 3095 83
imp 3081 3096
imp 3064 3097
all 3098
all 3099
= 728 0
imp 3101 693
= 215 1379
imp 3103 83
all 3104
imp 3105 83
= 168 1379
imp 3107 83
all 3108
imp 3109 83
+ 1382 17
= 3111 126
imp 3112 83
all 3113
imp 3114 83
imp 3115 83
imp 3110 3116
imp 3117 83
imp 3106 3118
imp 3119 83
imp 3102 3120
imp 3121 83
imp 3101 327
= 7 1379
imp 3124 83
all 3125
imp 3126 83
+ 1382 5
= 3128 111
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
imp 3127 3133
imp 3134 83
imp 3106 3135
imp 3136 83
imp 3123 3137
imp 3138 83
* 3082 5
+ 471 3140
* 3082 1
+ 126 3142
= 3141 3143
imp 3144 83
all 3145
imp 3146 83
imp 3147 83
all 3148
imp 3149 83
imp 3150 103
imp 103 3150
imp 3152 83
imp 3151 3153
imp 3154 83
imp 3139 3155
imp 3122 3156
all 3157
all 3158
all 3159
spec 750 17 950
spec 3160 111 3161
spec 3100 0 3162
spec 3041 5 3163
spec 2999 1 3164
mp 764 3165 950
mp 2925 3166 950
mp 2962 950 950
intro 3168
intro 3169
mp 2965 3167 3170
intro 3171
dne 3172
= 309 126
imp 3174 83
all 3175
imp 3176 83
= 2884 2985
imp 3178 83
all 3179
imp 3180 83
imp 3181 83
all 3182
imp 3183 83
imp 911 3184
spec 594 17 950
spec 3185 111 3186
mp 3177 3187 950
mp 2961 3173 3188
subst 513 1 0 2954 3189
mp 265 950 3190
intro 3191
gen 3192
mp 2927 2932 3193
intro 3194
dne 3195
intro 3196
mp 790 2913 3197
intro 3198
intro 3199
gen 3200
gen 3201
gen 3202
mp 797 2856 3203
intro 3204
imp 265 1776
+ 70 0
= 3207 0
imp 3208 83
all 3209
imp 3210 83
imp 3211 83
imp 297 3212
imp 3213 83
imp 297 3214
imp 3215 83
imp 3206 3216
imp 3217 83
= 753 0
imp 3219 83
all 3220
imp 3221 83
imp 3222 83
imp 636 3223
imp 3224 83
imp 270 3225
imp 3226 83
imp 266 3227
imp 3228 83
imp 2925 103
imp 3229 3230
imp 2933 265
+ 444 17
= 3233 0
imp 3234 83
all 3235
imp 3236 83
imp 3237 83
imp 2687 3238
imp 3239 83
imp 2938 3240
imp 3241 83
imp 3232 3242
imp 3243 83
imp 2950 103
imp 3244 3245
all 3246
all 3231
all 3248
spec 769 0 950
spec 3249 5 3250
spec 3247 1 3251
spec 3231 0 3252
mp 781 3253 950
mp 3206 950 1795
mp 297 950 950
* 5 0
+ 3257 0
= 3258 0
spec 3209 0 950
* 17 0
+ 3261 0
= 3262 1
+ 0 0
add0 0
law 3265
= 3262 1773
mul0 5
law 3268
refl 3258
law 3270
subst 3267 3257 0 3269 3271
subst 3263 3264 0 3266 3272
mp 3259 3260 3273
intro 3274
mp 3211 3256 3275
intro 3276
intro 3277
mp 3215 3255 3278
intro 3279
mp 3218 3254 3280
intro 3281
gen 3282
gen 3283
mp 784 3205 3284
intro 3285
imp 264 83
imp 2971 755
imp 3288 83
= 3233 471
imp 3290 83
all 3291
imp 3292 83
imp 3293 83
imp 2687 3294
imp 3295 83
= 111 17
imp 496 3291
imp 3298 83
imp 3297 83
imp 103 3300
= 470 471
imp 3302 83
all 3303
imp 3304 83
+ 442 111
= 3306 471
imp 3307 83
imp 3305 3308
imp 3309 83
+ 472 1
= 3311 728
imp 3312 83
all 3313
imp 3314 83
* 471 17
+ 3316 126
= 3317 728
imp 3318 83
imp 3315 3319
imp 3320 83
+ 562 1
= 3322 728
imp 3323 83
imp 3069 3324
imp 3325 83
= 126 1
imp 3327 83
imp 37 3328
imp 3329 83
imp 3326 3330
imp 3321 3331
s 728
+ 3333 1
= 3334 1379
imp 3335 83
all 3336
imp 3337 83
* 728 111
+ 3339 471
= 3340 1379
imp 3341 83
imp 3338 3342
imp 3343 83
+ 729 1
= 3345 1379
imp 3346 83
imp 3127 3347
imp 3348 83
= 471 1
imp 3350 83
imp 512 3351
imp 3352 83
imp 3349 3353
imp 3344 3354
all 3355
= 492 3082
imp 3357 83
all 3358
imp 3359 83
* 1379 126
+ 3361 17
= 3362 3082
imp 3363 83
imp 3360 3364
imp 3365 83
= 7 3082
imp 3367 83
all 3368
imp 3369 83
+ 1380 1
= 3371 3082
imp 3372 83
imp 3370 3373
imp 3374 83
= 126 5
imp 3376 514
imp 3377 83
imp 3375 3378
imp 3366 3379
all 3380
all 3381
v n9
= 492 3383
imp 3384 83
all 3385
imp 3386 83
* 3082 111
+ 3388 17
= 3389 3383
imp 3390 83
imp 3387 3391
imp 3392 83
= 7 3383
imp 3394 83
all 3395
imp 3396 83
+ 3140 1
= 3398 3383
imp 3399 83
imp 3397 3400
imp 3401 83
imp 3402 516
imp 3393 3403
all 3404
all 3405
all 3406
v n10
= 498 3408
imp 3409 83
imp 496 3410
imp 3411 83
= 507 3408
imp 3413 83
imp 506 3414
imp 3415 83
imp 3416 516
imp 3412 3417
all 3418
all 3419
all 3420
all 3421
spec 523 471 950
spec 3422 126 3423
spec 3407 5 3424
spec 3382 111 3425
spec 3356 1 3426
spec 3332 17 3427
mp 3310 3428 950
mp 3299 3429 950
mp 3297 950 950
intro 3431
intro 3432
mp 3301 3430 3433
intro 3434
dne 3435
intro 3436
mp 496 950 950
mp 3290 3438 950
intro 3439
mp 3299 3437 3440
mp 3297 950 3441
intro 3442
gen 3443
mp 3292 950 3444
intro 3445
dne 3446
intro 3447
mp 3293 950 950
intro 3449
intro 3450
mp 3295 950 3451
intro 3452
dne 3453
mp 3293 3448 3454
intro 3455
mp 2687 950 950
intro 3457
intro 3458
mp 3295 950 3459
intro 3460
dne 3461
mp 2687 3456 3462
intro 3463
= 5 126
imp 2933 3465
imp 2938 3296
imp 3467 83
imp 3466 3468
mp 3467 950 950
intro 3470
intro 3471
mp 3469 950 3472
intro 3473
dne 3474
= 0 111
imp 3476 83
= 2 126
imp 3478 83
all 3479
imp 3480 83
imp 2595 219
imp 96 3482
spec 209 0 950
spec 3483 111 3484
spec 96 111 950
mp 3481 3485 3486
subst 190 0 111 950 1794
mp 2933 950 3488
intro 3489
mp 3477 3487 3490
mp 2938 3475 3491
mp 3296 3464 3492
intro 3493
mp 2971 950 950
mp 754 3495 950
intro 3496
mp 3289 3494 3497
mp 37 950 3498
intro 3499
gen 3500
mp 756 950 3501
intro 3502
dne 3503
intro 3504
mp 757 950 950
intro 3506
intro 3507
mp 759 950 3508
intro 3509
dne 3510
mp 757 3505 3511
intro 3512
mp 636 950 950
intro 3514
intro 3515
mp 759 950 3516
intro 3517
dne 3518
mp 636 3513 3519
intro 3520
mp 761 950 950
intro 3522
intro 3523
mp 763 950 3524
intro 3525
dne 3526
= 0 17
imp 3528 83
spec 3483 17 3484
mp 2831 3530 2835
subst 190 0 17 950 1794
mp 264 950 3532
intro 3533
mp 3529 3531 3534
mp 270 3527 3535
mp 760 3521 3536
mp 103 950 3537
intro 3538
mp 308 950 950
intro 3540
intro 3541
mp 320 950 3542
intro 3543
dne 3544
mp 264 3545 950
subst 355 1 111 3546 1929
mp 752 950 950
intro 3548
intro 3549
mp 763 950 3550
intro 3551
dne 3552
mp 264 3553 950
subst 513 111 1 3547 3554
mp 103 950 3555
intro 3556
mp 3287 3539 3557
intro 3558
dne 3559
intro 3560
intro 3561
gen 3562
gen 3563
gen 3564
gen 3565
mp 770 3286 3566
intro 3567
imp 692 83
+ 126 1380
+ 17 1382
= 3570 3571
imp 3572 83
all 3573
imp 3574 83
imp 3575 83
all 3576
imp 3577 83
= 492 728
imp 3579 83
all 3580
imp 3581 83
imp 3069 513
imp 3582 3583
imp 3578 3584
+ 111 3140
+ 17 3142
= 3586 3587
imp 3588 83
all 3589
imp 3590 83
imp 3591 83
all 3592
imp 3593 83
imp 3127 103
imp 3110 3595
imp 3594 3596
all 3597
spec 641 126 950
spec 3598 5 3599
spec 3585 1 3600
+ 471 731
= 2730 3602
imp 3603 83
all 3604
imp 3605 83
imp 3606 83
all 3607
imp 3608 83
+ 728 1382
= 3570 3610
imp 3611 83
all 3612
imp 3613 83
imp 3614 83
all 3615
imp 3616 83
+ 728 1380
= 3618 3571
imp 3619 83
all 3620
imp 3621 83
imp 3622 83
all 3623
imp 3624 83
imp 3625 3578
imp 3617 3626
+ 111 3142
= 3141 3628
imp 3629 83
all 3630
imp 3631 83
imp 3632 83
all 3633
imp 3634 83
= 3141 3587
imp 3636 83
all 3637
imp 3638 83
imp 3639 83
all 3640
imp 3641 83
imp 3594 3642
imp 3635 3643
all 3644
* 3383 5
+ 126 3646
* 3383 1
+ 111 3648
= 3647 3649
imp 3650 83
all 3651
imp 3652 83
imp 3653 83
all 3654
imp 3655 83
+ 111 3646
+ 17 3648
= 3657 3658
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
= 3647 3658
imp 3666 83
all 3667
imp 3668 83
imp 3669 83
all 3670
imp 3671 83
imp 3665 3672
imp 3656 3673
all 3674
all 3675
spec 663 126 950
spec 3676 5 3677
spec 3645 111 3678
spec 3627 1 3679
imp 3042 1605
= 3070 471
imp 3682 83
all 3683
imp 3684 83
imp 3685 83
imp 3069 3686
imp 3687 83
imp 3048 3688
imp 3689 83
imp 3681 3690
imp 3691 83
+ 17 1380
= 3693 3610
imp 3694 83
all 3695
imp 3696 83
imp 3697 83
all 3698
imp 3699 83
imp 3692 3700
spec 2794 126 2795
spec 3701 5 3702
mp 714 3703 950
mp 3609 3680 3704
+ 471 1382
= 3618 3706
imp 3707 83
all 3708
imp 3709 83
imp 3710 83
all 3711
imp 3712 83
+ 471 1380
= 3714 3571
imp 3715 83
all 3716
imp 3717 83
imp 3718 83
all 3719
imp 3720 83
imp 3721 3625
imp 3713 3722
+ 1379 3140
= 3724 3628
imp 3725 83
all 3726
imp 3727 83
imp 3728 83
all 3729
imp 3730 83
= 3724 3587
imp 3732 83
all 3733
imp 3734 83
imp 3735 83
all 3736
imp 3737 83
imp 3594 3738
imp 3731 3739
all 3740
spec 3676 111 3677
spec 3741 17 3742
spec 3723 1 3743
mp 739 3744 950
+ 17 729
= 3746 732
imp 3747 83
all 3748
imp 3749 83
imp 3750 83
all 3751
imp 3752 83
= 1381 3571
imp 3754 83
all 3755
imp 3756 83
imp 3757 83
all 3758
imp 3759 83
+ 111 1382
= 3693 3761
imp 3762 83
all 3763
imp 3764 83
imp 3765 83
all 3766
imp 3767 83
imp 3760 3768
+ 17 3140
= 3770 3628
imp 3771 83
all 3772
imp 3773 83
imp 3774 83
all 3775
imp 3776 83
imp 3594 3777
all 3778
spec 464 126 950
spec 3779 1 3780
spec 3769 17 3781
imp 3042 307
= 3070 126
imp 3784 83
all 3785
imp 3786 83
imp 3787 83
imp 3069 3788
imp 3789 83
imp 3048 3790
imp 3791 83
imp 3783 3792
imp 3793 83
= 3693 3706
imp 3795 83
all 3796
imp 3797 83
imp 3798 83
all 3799
imp 3800 83
imp 3794 3801
spec 1627 126 1628
spec 3802 1 3803
mp 727 3804 950
mp 3753 3782 3805
mp 2744 3745 3806
mp 1417 3705 3807
mp 2737 3601 3808
mp 711 950 950
intro 3810
intro 3811
mp 713 950 3812
intro 3813
dne 3814
= 0 126
imp 3816 83
= 2 471
imp 3818 83
all 3819
imp 3820 83
spec 3483 126 3484
spec 96 126 950
mp 3821 3822 3823
subst 190 0 126 950 1794
mp 692 950 3825
intro 3826
mp 3817 3824 3827
mp 698 3815 3828
mp 702 950 950
intro 3830
intro 3831
mp 709 3829 3832
intro 3833
dne 3834
mp 702 3809 3835
mp 724 950 950
intro 3837
intro 3838
mp 726 950 3839
intro 3840
dne 3841
mp 698 3842 3828
mp 506 950 950
intro 3844
intro 3845
mp 722 3843 3846
intro 3847
dne 3848
mp 506 3836 3849
mp 103 950 3850
intro 3851
mp 715 950 950
intro 3853
intro 3854
mp 726 950 3855
intro 3856
dne 3857
mp 692 3858 950
subst 355 1 17 3859 1929
+ 471 675
+ 126 48
= 3861 3862
imp 3863 83
all 3864
imp 3865 83
imp 3866 83
all 3867
imp 3868 83
imp 3869 3297
imp 3297 3869
imp 3871 83
imp 3870 3872
+ 728 675
= 3874 677
imp 3875 83
all 3876
imp 3877 83
imp 3878 83
all 3879
imp 3880 83
imp 3881 3327
imp 3327 3881
imp 3883 83
imp 3882 3884
imp 3885 83
spec 690 111 950
spec 3886 17 3887
mp 3870 950 950
intro 3889
intro 3890
mp 3873 3888 3891
intro 3892
dne 3893
+ 728 69
+ 471 70
= 3895 3896
imp 3897 83
all 3898
imp 3899 83
imp 3900 83
all 3901
imp 3902 83
subst 3903 126 0 950 950
mp 3869 3894 3904
subst 3327 17 1 3860 3905
mp 694 950 950
intro 3907
intro 3908
mp 713 950 3909
intro 3910
dne 3911
mp 692 3912 950
subst 513 111 1 3906 3913
mp 103 950 3914
intro 3915
mp 3569 3852 3916
intro 3917
dne 3918
intro 3919
mp 740 950 3920
= 2730 732
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
= 730 2722
imp 3929 83
all 3930
imp 3931 83
imp 3932 83
all 3933
imp 3934 83
= 3618 3084
imp 3936 83
all 3937
imp 3938 83
imp 3939 83
all 3940
imp 3941 83
imp 3578 3625
imp 3942 3943
spec 3741 5 3742
spec 3944 17 3945
= 3693 3084
imp 3947 83
all 3948
imp 3949 83
imp 3950 83
all 3951
imp 3952 83
imp 3578 3953
spec 3779 5 3780
spec 3954 111 3955
mp 3609 3956 3704
mp 3935 3946 3957
subst 327 5 1 950 1953
subst 3801 1 5 3959 3805
mp 3928 3958 3960
intro 3961
mp 741 3921 3962
intro 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 751 3568 3971
intro 3972
* 0 17
+ 126 3974
= 3975 1
= 676 1
add0 17
law 3978
= 676 112
spec 49 1 950
refl 677
law 3982
subst 3980 48 0 3981 3983
subst 3977 2197 17 3979 3984
subst 3976 677 17 3985 950
= 1 3975
+ 111 0
add0 111
law 3989
= 3975 127
spec 49 5 950
refl 676
law 3993
subst 3991 675 0 3992 3994
subst 3976 3988 111 3990 3995
subst 3987 676 111 3996 3994
subst 3327 676 17 3986 3997
mp 3297 950 3998
intro 3999
gen 4000
mp 680 950 4001
intro 4002
dne 4003
mp 37 950 4004
intro 4005
gen 4006
mp 683 950 4007
intro 4008
dne 4009
intro 4010
mp 685 950 4011
+ 126 675
= 4013 677
imp 4014 83
all 4015
imp 4016 83
imp 4017 83
all 4018
imp 4019 83
+ 17 675
= 4021 677
imp 4022 83
all 4023
imp 4024 83
imp 4025 83
all 4026
imp 4027 83
spec 673 0 950
spec 4028 5 4029
subst 4020 5 1 950 4030
intro 4031
mp 686 4012 4032
intro 4033
gen 4034
gen 4035
mp 691 3973 4036
intro 4037
+ 5 3261
+ 5 70
= 4039 4040
imp 4041 83
all 4042
imp 4043 83
spec 670 0 950
+ 1 3257
= 4046 4046
spec 4042 0 950
refl 4046
law 4049
mp 4047 4048 4050
intro 4051
mp 4044 4045 4052
intro 4053
gen 4054
gen 4055
mp 674 4038 4056
intro 4057
= 3714 3084
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
all 4063
+ 471 3142
= 3724 4065
imp 4066 83
all 4067
imp 4068 83
imp 4069 83
all 4070
imp 4071 83
+ 3082 3646
+ 728 3648
= 4073 4074
imp 4075 83
all 4076
imp 4077 83
imp 4078 83
all 4079
imp 4080 83
* 3082 132
+ 1379 4082
= 4083 4065
imp 4084 83
all 4085
imp 4086 83
spec 4079 134 950
* 1379 134
+ 728 4089
* 1379 25
+ 126 4091
= 4090 4092
spec 4085 25 950
= 4083 1
* 1379 111
+ 728 4096
+ 4097 1380
* 3082 126
+ 1379 4099
* 3082 17
+ 4100 4101
= 4102 1
* 1379 17
+ 471 4104
+ 4105 1380
+ 728 3388
+ 4107 4101
= 4108 1
+ 3714 4104
+ 728 4101
+ 4111 3388
= 4112 1
+ 3084 4104
+ 3141 3388
= 4115 1
* 1 1379
* 17 1379
+ 4118 126
+ 4117 4119
* 3082 134
+ 471 4121
= 1 4122
= 4122 1
+ 4117 4118
+ 126 4125
* 5 3082
* 111 3082
+ 4127 4128
+ 471 4129
= 4130 1
+ 126 4118
+ 4117 4132
+ 471 4128
+ 4127 4134
+ 4127 1
= 4135 4136
+ 471 1
+ 1 471
= 4138 4139
spec 15 126 950
spec 4140 4118 4141
refl 4133
law 4143
subst 4137 4132 4119 4142 4144
+ 471 4136
+ 4127 4138
= 4146 4147
+ 728 8
+ 728 1
+ 5 4150
= 4149 4151
all 4152
spec 34 126 950
spec 4153 4117 4154
spec 4148 4118 4155
subst 4131 4133 4120 4145 4156
= 4122 4138
= 4121 1
* 1379 42
* 3082 623
= 4161 1
+ 1382 4104
+ 3140 3388
= 4164 1
+ 4117 4104
+ 4127 3388
= 4167 4136
* 1 3082
= 3142 4169
spec 66 1379 950
spec 4170 17 4171
refl 4166
law 4173
subst 4168 4104 4118 4172 4174
+ 1 3388
= 4164 4176
spec 4170 1 4171
refl 4163
law 4179
subst 4177 1382 4117 4178 4180
subst 4165 4166 4125 4175 4181
* 3082 8
+ 3140 3142
= 4183 4184
* 3383 8
+ 3646 3648
= 4186 4187
all 4188
spec 74 1379 950
spec 4189 1 4190
spec 4185 17 4191
subst 4162 4163 4125 4182 4192
= 4121 3142
+ 1 111
= 112 4195
spec 15 17 950
spec 4196 1 4197
refl 4091
law 4199
subst 4194 25 42 4198 4200
subst 4159 4160 4125 4193 4201
refl 4092
law 4203
subst 4158 4091 4125 4202 4204
subst 4124 4126 4120 4157 4205
subst 4123 4092 4120 4206 4204
+ 4117 126
+ 4208 4118
+ 4127 471
+ 4210 4128
= 4211 1
+ 4210 1
= 4213 4147
* 17 3383
+ 4215 5
+ 4216 1
+ 4215 8
= 4217 4218
all 4219
spec 23 4117 950
spec 4220 126 4221
spec 4214 4118 4222
subst 4212 4133 4120 4145 4223
+ 4208 4104
+ 4210 3388
= 4226 4213
refl 4225
law 4228
subst 4227 4104 4118 4172 4229
= 4115 4176
= 3141 1
+ 126 4117
spec 4140 4117 4141
= 3141 4138
refl 3084
law 4236
subst 4235 1382 4117 4178 4237
subst 4232 4233 4208 4234 4238
refl 4114
law 4240
subst 4231 3084 4208 4239 4241
subst 4116 4225 4209 4230 4242
subst 4116 4209 4120 4224 4243
subst 4116 4120 4092 4207 4244
= 4112 4176
refl 4110
law 4247
subst 4246 3714 3084 950 4248
subst 4113 4114 4092 4245 4249
* 5 1379
+ 4118 471
+ 4251 4252
= 1 4112
+ 4251 471
+ 4255 4118
* 17 3082
+ 4257 728
+ 4258 4128
= 4259 1
+ 471 4118
+ 4251 4261
+ 728 4128
+ 4257 4263
+ 4257 1
= 4264 4265
+ 1 728
= 4150 4267
spec 15 471 950
spec 4268 4118 4269
refl 4262
law 4271
subst 4266 4261 4252 4270 4272
+ 4258 1
+ 4257 4150
= 4274 4275
* 111 3383
+ 4277 5
+ 4278 1
+ 4277 8
= 4279 4280
all 4281
spec 23 4251 950
spec 4282 471 4283
spec 4276 4118 4284
subst 4260 4262 4253 4273 4285
+ 4255 4104
+ 4258 3388
= 4288 4274
refl 4287
law 4290
subst 4289 4104 4118 4172 4291
= 4111 1
+ 471 4251
spec 4268 4251 4269
= 4111 4150
spec 4170 5 4171
refl 3714
law 4298
subst 4296 1380 4251 4297 4299
subst 4293 4294 4255 4295 4300
subst 4246 3714 4255 4301 4248
subst 4113 4287 4256 4292 4302
subst 4113 4256 4253 4286 4303
subst 4254 4110 4253 4304 4248
+ 4252 4251
+ 4128 728
+ 4307 4257
= 4308 1
+ 4118 4255
+ 4128 4265
+ 4128 1
+ 4257 4312
= 4311 4313
* 126 3383
+ 4315 8
+ 4315 1
+ 5 4317
= 4316 4318
all 4319
spec 34 4118 950
spec 4320 4251 4321
spec 4314 471 4322
+ 4118 4294
+ 728 4257
+ 4128 4325
= 4326 4312
refl 4324
law 4328
subst 4327 4294 4255 4295 4329
+ 4307 1
+ 4128 4150
= 4331 4332
+ 4315 5
+ 4334 1
= 4335 4316
all 4336
spec 23 4118 950
spec 4337 471 4338
spec 4333 4251 4339
subst 4309 4324 4310 4330 4340
subst 4309 4310 4253 4323 4341
+ 4252 1380
+ 4307 4101
= 4344 4331
refl 4343
law 4346
subst 4345 1380 4251 4297 4347
+ 1 4101
= 4108 4349
= 4107 1
= 4107 4150
refl 4105
law 4353
subst 4352 4104 4118 4172 4354
subst 4351 4261 4252 4270 4355
refl 4106
law 4357
subst 4350 4105 4252 4356 4358
subst 4109 4343 4306 4348 4359
subst 4109 4306 4253 4342 4360
subst 4109 4253 4110 4305 4361
subst 4109 4110 4092 4250 4362
= 4102 4349
refl 4098
law 4365
subst 4364 4097 4105 950 4366
subst 4103 4106 4092 4363 4367
* 111 1379
+ 4369 728
+ 4251 4370
= 1 4102
+ 4370 4251
* 126 3082
+ 4374 1379
+ 4375 4257
= 4376 1
+ 4251 728
+ 4369 4378
+ 4374 4265
+ 4374 1
+ 4257 4381
= 4380 4382
* 471 3383
+ 4384 8
+ 4384 1
+ 5 4386
= 4385 4387
all 4388
spec 34 4369 950
spec 4389 4251 4390
spec 4383 728 4391
+ 728 4251
+ 4369 4393
+ 1379 4257
+ 4374 4395
= 4396 4381
+ 1379 1
+ 1 1379
= 4398 4399
spec 15 728 950
spec 4400 4251 4401
refl 4394
law 4403
subst 4397 4393 4378 4402 4404
+ 4375 1
+ 4374 4398
= 4406 4407
+ 4384 5
+ 4409 1
= 4410 4385
all 4411
spec 23 4369 950
spec 4412 728 4413
spec 4408 4251 4414
subst 4377 4394 4379 4405 4415
subst 4377 4379 4371 4392 4416
+ 4370 1380
+ 4375 4101
= 4419 4406
refl 4418
law 4421
subst 4420 1380 4251 4297 4422
= 4100 1
+ 728 4369
spec 4400 4369 4401
= 4100 4398
spec 4170 111 4171
refl 4097
law 4429
subst 4427 4096 4369 4428 4430
subst 4424 4425 4370 4426 4431
subst 4364 4097 4370 4432 4366
subst 4103 4418 4373 4423 4433
subst 4103 4373 4371 4417 4434
subst 4372 4098 4371 4435 4366
+ 4251 4369
+ 728 4437
+ 4257 4374
+ 1379 4439
= 4440 1
+ 4251 4425
+ 1379 4374
+ 4257 4443
= 4444 4265
refl 4442
law 4446
subst 4445 4425 4370 4426 4447
+ 1379 4265
+ 4257 4398
= 4449 4450
+ 3082 8
+ 3082 1
+ 5 4453
= 4452 4454
all 4455
spec 34 728 950
spec 4456 4251 4457
spec 4451 4369 4458
subst 4441 4442 4371 4448 4459
= 4083 4398
= 4082 1
* 1379 623
* 3082 561
= 4464 1
+ 1380 4096
+ 4101 4099
= 4467 1
+ 4251 4096
+ 4257 4099
= 4470 4265
refl 4469
law 4472
subst 4471 4096 4369 4428 4473
+ 1 4099
= 4467 4475
refl 4466
law 4477
subst 4476 1380 4251 4297 4478
subst 4468 4469 4437 4474 4479
* 3082 25
+ 4101 3142
= 4481 4482
spec 4189 5 4190
spec 4483 111 4484
subst 4465 4466 4437 4480 4485
= 4082 3142
+ 1 126
= 127 4488
spec 15 111 950
spec 4489 5 4490
refl 4089
law 4492
subst 4487 134 623 4491 4493
subst 4462 4463 4437 4486 4494
refl 4090
law 4496
subst 4461 4089 4437 4495 4497
subst 4095 4438 4371 4460 4498
subst 4095 4371 4098 4436 4499
subst 4095 4098 4092 4368 4500
mp 4093 4094 4501
intro 4502
mp 4087 4088 4503
intro 4504
mp 4081 950 4505
intro 4506
gen 4507
mp 4061 950 4508
intro 4509
dne 4510
mp 4072 950 4511
intro 4512
gen 4513
mp 4064 950 4514
intro 4515
dne 4516
mp 3942 950 4517
intro 4518
gen 4519
mp 578 950 4520
intro 4521
dne 4522
mp 3935 950 4523
intro 4524
gen 4525
mp 581 950 4526
intro 4527
dne 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
mp 664 4058 4535
intro 4536
imp 974 513
imp 120 4538
spec 213 5 950
spec 4539 1 4540
+ 5 126
= 492 4542
imp 4543 83
all 4544
imp 4545 83
imp 4546 120
imp 658 4547
+ 5 471
= 168 4549
imp 4550 83
all 4551
imp 4552 83
imp 4553 107
imp 2737 4554
all 4555
spec 631 17 950
spec 4556 5 4557
spec 4548 1 4558
mp 452 4559 950
= 112 623
imp 4561 83
all 4562
imp 4563 83
= 127 5
imp 4565 83
all 4566
imp 4567 83
imp 4568 2374
imp 2971 4569
= 470 17
imp 4571 83
all 4572
imp 4573 83
imp 107 2819
imp 4574 4575
all 4576
spec 124 6 950
spec 4577 17 4578
spec 4570 42 4579
mp 636 4580 950
spec 4562 1 950
mp 2190 4582 4198
intro 4583
mp 4564 4581 4584
mp 627 4560 4585
mp 107 4541 4586
= 7 564
imp 4588 83
all 4589
imp 4590 83
= 168 4542
imp 4592 83
all 4593
imp 4594 83
imp 4595 107
imp 651 4596
spec 4556 1 4557
spec 4597 5 4598
+ 126 565
= 2884 4600
imp 4601 83
all 4602
imp 4603 83
imp 4604 83
all 4605
imp 4606 83
imp 658 4607
= 3746 2722
imp 4609 83
all 4610
imp 4611 83
imp 4612 83
all 4613
imp 4614 83
imp 2737 4615
all 4616
spec 464 17 950
spec 4617 5 4618
spec 4608 1 4619
mp 452 4620 950
mp 461 4599 4621
= 112 564
imp 4623 83
all 4624
imp 4625 83
imp 4568 185
imp 2687 4627
+ 5 17
imp 107 2374
imp 2683 4630
all 4631
spec 124 192 950
spec 4632 17 4633
spec 4628 4629 4634
mp 249 4635 950
= 18 4629
spec 4624 5 950
spec 4196 5 4197
mp 4637 4638 4639
intro 4640
mp 4626 4636 4641
mp 4591 4622 4642
mp 203 4587 4643
intro 4644
intro 4645
intro 4646
gen 4647
gen 4648
gen 4649
mp 642 4537 4650
intro 4651
= 168 17
imp 4653 83
all 4654
imp 4655 83
spec 180 5 950
+ 623 1
= 4658 17
imp 4659 83
all 4660
imp 4661 83
= 492 561
imp 4663 83
all 4664
imp 4665 83
+ 561 1
= 4667 5
imp 4668 83
all 4669
imp 4670 83
imp 4671 2374
imp 4666 4672
spec 4577 42 4578
spec 4673 5 4674
mp 627 4675 950
imp 185 4671
imp 651 4677
+ 17 471
+ 4679 1
= 4680 5
imp 4681 83
all 4682
imp 4683 83
imp 185 4684
imp 2737 4685
all 4686
spec 621 17 950
spec 4687 1 4688
spec 4678 5 4689
mp 461 4690 4621
imp 1746 249
spec 467 5 950
spec 4692 1 4693
mp 199 4694 950
mp 332 4691 4695
mp 4662 4676 4696
mp 4656 4657 4697
intro 4698
dne 4699
intro 4700
intro 4701
gen 4702
gen 4703
gen 4704
mp 632 4652 4705
intro 4706
= 25 167
imp 4708 83
all 4709
imp 4710 83
= 112 227
imp 4712 83
all 4713
imp 4714 83
imp 2374 120
imp 4715 4716
imp 107 4568
imp 983 4718
all 4719
spec 124 5 950
spec 4720 6 4721
spec 4717 1 4722
spec 101 5 950
mp 4711 4723 4724
mp 185 4725 950
+ 111 126
+ 4727 1
= 4728 17
imp 4729 83
all 4730
imp 4731 83
= 158 17
imp 4733 83
all 4734
imp 4735 83
= 4728 134
imp 4737 83
all 4738
imp 4739 83
+ 126 471
+ 4741 1
= 4742 132
imp 4743 83
all 4744
imp 4745 83
= 133 5
imp 4747 83
all 4748
imp 4749 83
= 4742 5
imp 4751 83
all 4752
imp 4753 83
imp 4750 4754
imp 4746 4755
+ 471 728
+ 4757 1
= 4758 17
imp 4759 83
all 4760
imp 4761 83
= 4758 5
imp 4763 83
all 4764
imp 4765 83
imp 107 4766
imp 4762 4767
all 4768
spec 124 564 950
spec 4769 25 4770
spec 4756 5 4771
= 112 111
imp 4773 83
all 4774
imp 4775 83
= 127 126
imp 4777 83
all 4778
imp 4779 83
= 4138 5
imp 4781 83
all 4782
imp 4783 83
+ 126 5
= 4742 4785
imp 4786 83
all 4787
imp 4788 83
imp 4784 4789
imp 4780 4790
= 4138 471
imp 4792 83
all 4793
imp 4794 83
+ 1361 1
+ 471 5
= 4796 4797
imp 4798 83
all 4799
imp 4800 83
imp 107 4801
imp 4795 4802
all 4803
= 4150 111
imp 4805 83
all 4806
imp 4807 83
+ 728 17
+ 4809 1
= 4810 134
imp 4811 83
all 4812
imp 4813 83
imp 107 4814
imp 4808 4815
all 4816
all 4817
spec 143 17 950
spec 4818 17 4819
spec 4804 111 4820
spec 4791 1 4821
spec 91 17 950
mp 4776 4822 4823
imp 191 4784
imp 1373 4825
spec 559 111 950
spec 4826 1 4827
mp 911 4828 1423
mp 191 4829 950
mp 4568 4824 4830
mp 4740 4772 4831
= 134 1
imp 4833 4750
spec 109 25 950
spec 4834 5 4835
mp 104 4836 950
mp 4736 4832 4837
intro 4838
= 111 1
imp 4840 83
imp 2819 4841
spec 188 17 950
spec 4842 5 4843
mp 2683 4844 950
= 3988 1
= 3988 112
subst 355 1 0 950 1929
refl 2197
law 4849
subst 4847 0 1 4848 4850
subst 4846 25 5 950 4851
= 1 3988
subst 4853 2197 17 3979 4850
subst 4840 2197 5 4852 4854
mp 37 4845 4855
intro 4856
mp 191 4839 4857
mp 4732 950 4858
intro 4859
gen 4860
mp 106 4726 4861
intro 4862
dne 4863
intro 4864
intro 4865
gen 4866
gen 4867
gen 4868
mp 622 4707 4869
intro 4870
imp 3184 911
spec 440 17 950
spec 4872 1 4873
+ 596 442
+ 3988 444
= 4875 4876
imp 4877 83
all 4878
imp 4879 83
imp 4880 83
all 4881
imp 4882 83
+ 564 562
+ 2197 565
= 4884 4885
imp 4886 83
all 4887
imp 4888 83
imp 4889 83
all 4890
imp 4891 83
= 643 2985
imp 4893 83
all 4894
imp 4895 83
imp 4896 83
all 4897
imp 4898 83
imp 4892 4899
+ 561 729
+ 564 731
= 4901 4902
imp 4903 83
all 4904
imp 4905 83
imp 4906 83
all 4907
imp 4908 83
imp 4909 2729
all 4910
+ 561 1380
+ 564 1382
= 4912 4913
imp 4914 83
all 4915
imp 4916 83
imp 4917 83
all 4918
imp 4919 83
= 3570 3761
imp 4921 83
all 4922
imp 4923 83
imp 4924 83
all 4925
imp 4926 83
imp 4920 4927
all 4928
all 4929
spec 586 17 950
spec 4930 1 4931
spec 4911 0 4932
spec 4900 5 4933
+ 126 111
+ 4935 562
= 4936 644
imp 4937 83
all 4938
imp 4939 83
imp 4940 83
all 4941
imp 4942 83
= 1 2197
refl 1782
law 4945
subst 4944 1782 5 2201 4946
refl 8
law 4948
spec 4608 8 4619
mp 604 4950 950
subst 4607 8 8 4949 4951
subst 4943 5 1782 4947 4952
mp 4883 4934 4953
mp 2872 4874 4954
intro 4955
mp 605 950 4956
= 4875 454
imp 4958 83
all 4959
imp 4960 83
imp 4961 83
all 4962
imp 4963 83
+ 4935 565
= 2884 4965
imp 4966 83
all 4967
imp 4968 83
imp 4969 83
all 4970
imp 4971 83
imp 4943 4972
spec 4617 8 4618
spec 4973 5 4974
+ 126 0
+ 4976 565
= 2884 4977
imp 4978 83
all 4979
imp 4980 83
imp 4981 83
all 4982
imp 4983 83
imp 4899 4892
imp 2729 4909
all 4986
imp 4927 4920
all 4988
all 4989
spec 591 17 950
spec 4990 1 4991
spec 4987 0 4992
spec 4985 5 4993
spec 3185 1 3186
mp 415 4995 950
mp 2872 4994 4996
subst 4984 8 8 4949 4997
subst 4943 1782 5 2201 4998
mp 4964 4975 4999
intro 5000
mp 606 4957 5001
intro 5002
gen 5003
gen 5004
gen 5005
mp 612 4871 5006
intro 5007
= 443 2865
imp 5009 83
all 5010
imp 5011 83
imp 5012 83
all 5013
imp 5014 83
* 111 0
+ 17 5016
= 5017 427
imp 5018 83
all 5019
imp 5020 83
spec 5013 0 950
= 4039 2636
spec 5019 1 950
= 5017 1
= 147 1
+ 0 147
= 1 5027
= 5027 1
+ 0 2316
spec 3 2316 950
= 5027 2
* 1 111
= 309 5033
spec 66 17 950
spec 5034 1 5035
refl 2636
law 5037
subst 5032 70 2316 5036 5038
subst 5029 5030 2316 5031 5039
subst 5028 2636 2316 5040 5038
subst 5026 2316 2636 5041 5036
= 1 147
refl 70
law 5044
subst 5043 70 5 950 5045
subst 513 70 2636 5042 5046
= 5017 25
mul0 17
law 5049
refl 4039
law 5051
subst 5048 3261 0 5050 5052
subst 5025 1782 5 2201 5053
subst 5025 5 2636 5047 5054
mp 5023 5024 5055
intro 5056
mp 5021 5022 5057
intro 5058
mp 5015 950 5059
intro 5060
gen 5061
mp 437 950 5062
intro 5063
dne 5064
intro 5065
gen 5066
gen 5067
mp 595 5008 5068
intro 5069
+ 111 471
+ 5071 729
+ 4727 731
= 5072 5073
imp 5074 83
all 5075
imp 5076 83
imp 5077 83
all 5078
imp 5079 83
+ 126 728
+ 5081 1380
+ 4741 1382
= 5082 5083
imp 5084 83
all 5085
imp 5086 83
imp 5087 83
all 5088
imp 5089 83
* 728 17
+ 5071 5091
= 5092 5073
imp 5093 83
all 5094
imp 5095 83
spec 5088 5 950
spec 5094 1 950
= 5092 1
+ 17 574
+ 471 5091
+ 111 5101
= 5102 1
+ 17 575
+ 111 2721
= 5105 1
* 1 471
+ 5107 564
+ 4727 729
= 1 5109
= 5109 1
+ 564 5107
* 5 728
+ 4727 5113
= 5114 1
+ 5107 111
+ 17 5116
+ 5113 1
+ 111 5118
+ 5113 112
= 5119 5120
+ 126 8
+ 5 127
= 5122 5123
all 5124
spec 34 17 950
spec 5125 5107 5126
spec 5121 111 5127
+ 111 5107
+ 17 5129
+ 126 5113
+ 111 5131
= 5132 112
spec 4489 5107 4490
refl 5130
law 5135
subst 5133 5129 5116 5134 5136
+ 111 127
= 4728 5138
+ 4785 1
= 5140 5122
all 5141
spec 23 17 950
spec 5142 111 5143
spec 5139 5107 5144
subst 5115 5130 5117 5137 5145
subst 5115 5117 5108 5128 5146
= 5109 4728
* 1 728
= 731 5149
spec 66 471 950
spec 5150 1 5151
refl 566
law 5153
subst 5148 565 5107 5152 5154
subst 5111 5112 5108 5147 5155
subst 5110 566 5108 5156 5154
= 5105 112
= 2721 1
= 2721 127
refl 575
law 5161
subst 5160 565 5107 5152 5162
subst 5159 5129 5116 5134 5163
refl 5104
law 5165
subst 5158 575 5116 5164 5166
subst 5106 5117 5108 5128 5167
subst 5106 5108 566 5157 5168
= 5102 112
refl 5100
law 5171
subst 5170 574 575 950 5172
subst 5103 5104 566 5169 5173
* 5 471
+ 5175 561
= 1 5102
+ 5175 126
+ 17 5178
* 17 728
+ 5180 1
+ 111 5181
+ 5180 112
= 5182 5183
spec 5125 5175 5126
spec 5184 126 5185
= 5101 1
+ 126 5175
spec 4140 5175 4141
= 5101 4138
spec 5150 5 5151
refl 574
law 5192
subst 5190 562 5175 5191 5193
subst 5187 5188 5178 5189 5194
subst 5170 574 5178 5195 5172
subst 5103 5179 5176 5186 5196
subst 5177 5100 5176 5197 5172
+ 561 5175
+ 5071 5180
= 5200 1
+ 17 5188
+ 471 5180
+ 111 5203
= 5204 112
refl 5202
law 5206
subst 5205 5188 5178 5189 5207
+ 5071 1
+ 111 4138
= 5209 5210
spec 5142 126 5143
spec 5211 5175 5212
subst 5201 5202 5179 5208 5213
subst 5201 5179 5176 5186 5214
= 5092 5209
refl 563
law 5217
subst 5216 562 5175 5191 5218
subst 5099 5199 5176 5215 5219
subst 5099 5176 5100 5198 5220
subst 5099 5100 566 5174 5221
mp 567 5098 5222
intro 5223
mp 5096 5097 5224
intro 5225
mp 5090 950 5226
intro 5227
gen 5228
mp 578 950 5229
intro 5230
dne 5231
mp 5080 950 5232
intro 5233
gen 5234
mp 581 950 5235
intro 5236
dne 5237
intro 5238
gen 5239
gen 5240
gen 5241
gen 5242
mp 592 5070 5243
intro 5244
= 5101 732
imp 5246 83
all 5247
imp 5248 83
spec 3711 5 950
spec 5247 1 950
= 5100 5104
+ 1 5101
+ 1 2721
= 5253 5254
= 5101 2721
imp 5255 5256
+ 1 4097
= 5258 13
= 4097 5
imp 5259 5260
all 5261
spec 46 574 950
spec 5262 575 5263
spec 5257 17 5264
= 1 5105
subst 5266 5104 5108 5168 5166
subst 5111 5108 5104 5267 5156
subst 5099 566 5104 5268 950
= 1 5092
subst 5270 563 5176 5220 5218
subst 5103 5176 563 5271 5197
subst 5103 563 5104 5269 5272
mp 5252 5265 5273
mp 576 5251 5274
intro 5275
mp 5249 5250 5276
intro 5277
mp 3713 950 5278
intro 5279
gen 5280
mp 569 950 5281
intro 5282
dne 5283
mp 739 950 5284
intro 5285
gen 5286
mp 572 950 5287
intro 5288
dne 5289
intro 5290
gen 5291
gen 5292
gen 5293
gen 5294
mp 587 5245 5295
intro 5296
+ 147 1
= 5298 17
imp 5299 83
all 5300
imp 5301 83
= 112 147
imp 5303 83
all 5304
imp 5305 83
= 127 145
imp 5307 83
all 5308
imp 5309 83
= 146 5
imp 5311 83
all 5312
imp 5313 83
imp 5314 4568
imp 5310 5315
= 4138 17
imp 5317 83
all 5318
imp 5319 83
imp 107 4784
imp 5320 5321
all 5322
spec 124 17 950
spec 5323 70 5324
spec 5316 5 5325
= 127 442
imp 5327 83
all 5328
imp 5329 83
imp 219 5330
spec 555 17 950
spec 5331 1 5332
spec 3483 1 3484
spec 96 1 950
mp 96 5334 5335
subst 190 0 1 950 1794
mp 190 950 5337
intro 5338
mp 2595 5336 5339
mp 219 5333 5340
mp 5306 5326 5341
imp 5026 5314
spec 109 70 950
spec 5343 5 5344
mp 435 5345 950
mp 5302 5342 5346
intro 5347
= 147 309
subst 5349 1 0 950 5045
subst 5026 3261 0 5050 5350
subst 513 70 0 5351 5046
mp 265 950 5352
intro 5353
mp 191 5348 5354
mp 116 950 5355
intro 5356
gen 5357
mp 437 950 5358
intro 5359
dne 5360
intro 5361
intro 5362
gen 5363
gen 5364
mp 560 5297 5365
intro 5366
* 17 51
+ 5368 1
= 5369 69
imp 5370 83
all 5371
imp 5372 83
= 25 5368
imp 5374 83
all 5375
imp 5376 83
* 111 51
= 112 5378
imp 5379 83
all 5380
imp 5381 83
+ 5378 1
= 5383 5
imp 5384 83
all 5385
imp 5386 83
imp 5387 120
imp 5382 5388
* 5 51
spec 4720 5390 4721
spec 5389 59 5391
= 5 5390
imp 513 120
spec 109 5 950
spec 5394 5390 5395
= 1 5368
spec 53 5 950
refl 5390
law 5399
subst 5397 5390 5 5398 5400
mp 5393 5396 5401
mp 5377 5392 5402
= 25 17
imp 5404 83
all 5405
imp 5406 83
= 5383 147
imp 5408 83
all 5409
imp 5410 83
imp 219 5411
imp 4776 5412
= 146 442
imp 5414 83
all 5415
imp 5416 83
imp 107 5417
imp 4780 5418
all 5419
= 4138 111
imp 5421 83
all 5422
imp 5423 83
+ 3316 1
= 5425 147
imp 5426 83
all 5427
imp 5428 83
imp 107 5429
imp 5424 5430
all 5431
all 5432
spec 156 5 950
spec 5433 5 5434
spec 5420 51 5435
spec 5413 1 5436
spec 91 5 950
mp 5407 5437 5438
mp 219 5439 950
mp 5373 5403 5440
intro 5441
gen 5442
gen 5443
mp 556 5367 5444
intro 5445
= 5298 126
imp 5447 83
imp 274 5448
imp 5449 83
imp 5450 83
all 5451
imp 5452 83
imp 270 5453
imp 5454 83
imp 2914 5455
imp 5456 83
imp 5457 83
all 5458
imp 1916 83
imp 249 5460
imp 5461 83
imp 5462 83
all 5463
imp 5464 83
imp 297 5465
imp 5466 83
imp 293 5467
imp 5468 83
imp 5469 83
all 5470
imp 5471 83
spec 305 17 950
spec 5472 5 5473
= 443 2897
imp 5475 83
all 5476
imp 5477 83
imp 5478 83
all 5479
imp 5480 83
spec 5479 1 950
+ 111 3261
= 4040 5483
spec 540 0 950
= 426 1
+ 147 17
= 5487 1
+ 126 5016
= 1 5489
= 5489 1
= 5489 127
refl 5483
law 5493
subst 5492 3261 0 5050 5494
subst 5491 3988 111 3990 5495
subst 5490 5483 111 5496 5494
= 146 471
imp 5498 83
imp 506 5499
imp 5500 83
imp 5501 83
all 5502
imp 5503 83
imp 2938 5504
imp 5505 83
imp 3232 5506
imp 5507 83
imp 2933 1605
= 2939 471
imp 5510 83
all 5511
imp 5512 83
imp 5513 83
imp 274 5514
imp 5515 83
imp 2938 5516
imp 5517 83
imp 5509 5518
imp 5519 83
imp 5520 5447
imp 5508 5521
imp 692 265
= 5425 728
imp 5524 83
imp 3069 5525
imp 5526 83
imp 5527 83
all 5528
imp 5529 83
imp 698 5530
imp 5531 83
imp 5523 5532
imp 5533 83
imp 692 1903
= 716 728
imp 5536 83
all 5537
imp 5538 83
imp 5539 83
imp 506 5540
imp 5541 83
imp 698 5542
imp 5543 83
imp 5535 5544
imp 5545 83
imp 5546 508
imp 5534 5547
all 5548
= 276 1379
imp 5550 83
imp 274 5551
imp 5552 83
imp 5553 83
all 5554
imp 5555 83
imp 270 5556
imp 5557 83
imp 266 5558
imp 5559 83
= 1 728
imp 264 5561
= 310 1379
imp 5563 83
all 5564
imp 5565 83
imp 5566 83
imp 249 5567
imp 5568 83
imp 270 5569
imp 5570 83
imp 5562 5571
imp 5572 83
= 250 728
imp 5573 5574
imp 5560 5575
all 5576
all 5577
spec 536 111 950
spec 5578 17 5579
spec 5549 1 5580
spec 5522 5 5581
mp 5457 5582 950
mp 764 5583 950
subst 5488 111 5483 5497 5584
+ 2316 5
= 1 5487
= 5487 42
refl 333
law 5589
subst 5588 70 2316 5036 5590
subst 5587 333 5586 5591 5590
+ 5 2316
spec 2190 2316 2191
= 426 25
refl 4040
law 5596
subst 5595 70 2316 5036 5597
subst 5486 5593 5586 5594 5598
subst 5486 5586 333 5592 5599
subst 5486 333 5483 5585 5600
mp 5484 5485 5601
intro 5602
mp 542 5482 5603
intro 5604
mp 5481 950 5605
intro 5606
gen 5607
mp 5459 5474 5608
intro 5609
dne 5610
intro 5611
gen 5612
gen 5613
gen 5614
mp 549 5446 5615
intro 5616
imp 2933 264
+ 497 1
= 5619 471
imp 5620 83
imp 506 5621
imp 5622 83
imp 5623 83
all 5624
imp 5625 83
imp 2938 5626
imp 5627 83
imp 5618 5628
imp 5629 83
imp 5520 280
imp 5630 5631
imp 2938 5632
imp 5546 511
imp 5534 5634
imp 698 5635
all 5636
imp 5574 83
imp 249 5638
imp 5639 83
imp 5573 5640
imp 5560 5641
imp 270 5642
all 5643
all 5644
spec 530 111 950
spec 5645 17 5646
spec 5637 5 5647
spec 5633 1 5648
mp 270 5649 3535
mp 287 5650 950
mp 321 5651 950
mp 251 950 950
intro 5653
intro 5654
mp 253 5652 5655
intro 5656
dne 5657
mp 251 950 5658
intro 5659
+ 275 5
= 5661 1
spec 3 1 950
= 5661 13
= 275 1
= 275 2316
refl 69
law 5667
subst 5666 17 0 950 5668
subst 5665 675 0 3992 5669
refl 250
law 5671
subst 5664 69 0 5670 5672
subst 5662 2 1 5663 5673
subst 5662 1 111 3546 5674
mp 251 950 5675
intro 5676
mp 3287 5660 5677
intro 5678
dne 5679
intro 5680
intro 5681
gen 5682
gen 5683
gen 5684
gen 5685
mp 537 5617 5686
intro 5687
mp 284 950 950
intro 5689
intro 5690
mp 286 950 5691
intro 5692
dne 5693
mp 270 5694 950
= 5661 126
imp 5696 83
imp 2687 5697
imp 5698 83
* 471 126
+ 5700 1
= 5701 728
imp 5702 83
imp 3069 5703
imp 5704 83
= 5 17
imp 5706 83
imp 4840 5707
+ 497 5
= 5709 471
imp 5710 83
imp 702 5711
imp 5712 83
+ 5700 17
= 5714 728
imp 5715 83
imp 3582 5716
imp 5717 83
imp 3326 3378
imp 5718 5719
= 470 1379
imp 5721 83
all 5722
imp 5723 83
* 728 471
+ 5725 111
= 5726 1379
imp 5727 83
imp 5724 5728
imp 5729 83
= 471 5
imp 5731 4841
imp 5732 83
imp 3349 5733
imp 5730 5734
all 5735
* 1379 728
+ 5737 17
= 5738 3082
imp 5739 83
imp 3360 5740
imp 5741 83
= 728 5
imp 5743 514
imp 5744 83
imp 3375 5745
imp 5742 5746
all 5747
all 5748
spec 3407 111 3424
spec 5749 5 5750
spec 5736 1 5751
spec 5720 17 5752
mp 5713 5753 950
mp 3299 5754 950
mp 5706 950 950
intro 5756
intro 5757
mp 5708 5755 5758
intro 5759
dne 5760
subst 5705 5 17 5761 950
intro 5762
mp 3299 5763 3440
mp 502 950 5764
intro 5765
gen 5766
mp 3292 950 5767
intro 5768
dne 5769
intro 5770
mp 3293 5771 3454
intro 5772
mp 2687 5773 3462
intro 5774
mp 2938 3475 950
mp 3296 5775 5776
intro 5777
mp 277 950 950
intro 5779
intro 5780
mp 279 950 5781
intro 5782
dne 5783
mp 277 5778 5784
intro 5785
mp 274 950 950
intro 5787
intro 5788
mp 279 950 5789
intro 5790
dne 5791
mp 274 5786 5792
intro 5793
mp 280 5794 950
mp 5699 950 5795
intro 5796
gen 5797
mp 282 5695 5798
intro 5799
dne 5800
intro 5801
intro 5802
intro 5803
gen 5804
gen 5805
gen 5806
gen 5807
mp 531 5688 5808
intro 5809
= 471 192
imp 5811 83
all 5812
spec 220 126 950
spec 2821 126 2826
mp 2811 5815 2836
intro 3438
intro 5817
mp 501 950 5818
intro 5819
dne 5820
mp 496 5816 5821
mp 698 5814 5822
= 126 17
imp 512 83
imp 5824 5825
imp 5826 83
= 470 6
imp 5828 83
all 5829
imp 5830 83
* 192 126
+ 5832 111
= 5833 728
imp 5834 83
imp 5831 5835
imp 5836 83
* 192 17
+ 5838 5
= 5839 728
imp 5840 83
imp 172 5841
imp 5842 83
= 112 471
imp 5844 83
all 5845
imp 5846 83
= 4150 5
imp 5848 83
all 5849
imp 5850 83
= 8 728
imp 5852 83
all 5853
imp 5854 83
imp 5855 3350
imp 5851 5856
spec 213 126 950
spec 5857 17 5858
= 492 167
imp 5860 83
all 5861
imp 5862 83
* 6 111
+ 5864 17
= 5865 1379
+ 58 126
= 5867 1379
= 8 126
imp 5869 83
all 5870
imp 5871 83
imp 5868 5872
imp 5866 5873
imp 5863 5874
= 470 227
imp 5876 83
all 5877
imp 5878 83
* 167 5
+ 5880 111
= 5881 3082
* 167 1
+ 5883 471
= 5884 3082
imp 5885 203
imp 5882 5886
imp 5879 5887
all 5888
= 3311 469
imp 5890 83
all 5891
imp 5892 83
* 227 5
+ 5894 126
= 5895 3383
+ 232 17
= 5897 3383
imp 5898 203
imp 5896 5899
imp 5893 5900
all 5901
all 5902
= 478 3408
= 481 3408
imp 5905 203
imp 5904 5906
imp 476 5907
all 5908
all 5909
all 5910
v n11
= 478 5912
= 481 5912
imp 5914 203
imp 5913 5915
imp 476 5916
all 5917
all 5918
all 5919
all 5920
spec 490 728 950
spec 5921 1 5922
spec 5911 5 5923
spec 5903 111 5924
spec 5889 17 5925
spec 5875 126 5926
mp 172 5927 950
mp 5840 5928 950
mp 5834 5929 950
mp 5424 5859 5930
= 3311 167
imp 5932 83
all 5933
imp 5934 83
* 6 471
+ 5936 126
= 5937 1379
+ 58 17
= 5939 1379
imp 5940 5855
imp 5938 5941
imp 5935 5942
= 3334 227
imp 5944 83
all 5945
imp 5946 83
+ 5880 471
= 5948 3082
+ 5883 111
= 5950 3082
imp 5951 203
imp 5949 5952
imp 5947 5953
all 5954
s 1379
+ 5956 1
= 5957 469
imp 5958 83
all 5959
imp 5960 83
+ 5894 728
= 5962 3383
imp 5963 5899
imp 5961 5964
all 5965
all 5966
spec 5911 111 5923
spec 5967 5 5968
spec 5955 126 5969
spec 5943 17 5970
mp 5831 5971 950
mp 5834 5972 950
mp 5840 5973 950
mp 5847 5931 5974
mp 5824 950 5975
+ 5832 5
= 5833 5977
= 4488 42
imp 5979 5824
= 4139 13
imp 5981 5731
all 5982
spec 46 111 950
spec 5983 5 5984
spec 5980 5832 5985
= 5937 1
= 1379 1
= 5865 5939
refl 126
law 5990
subst 1903 126 17 5975 5991
refl 5839
law 5993
subst 5989 17 126 5992 5994
= 1 5865
subst 5996 5839 728 950 5994
subst 5988 5839 5977 5995 5997
subst 5987 728 5977 5998 950
mp 5978 5986 5999
mp 512 5976 6000
intro 6001
intro 6002
mp 5840 950 950
intro 6004
intro 6005
mp 5842 950 6006
intro 6007
dne 6008
mp 5840 6003 6009
intro 6010
mp 172 950 950
intro 6012
intro 6013
mp 5842 950 6014
intro 6015
dne 6016
mp 172 6011 6017
intro 6018
+ 5033 17
= 6020 1379
imp 6021 83
imp 2374 6022
imp 6023 83
subst 6024 471 192 950 950
mp 5843 6019 6025
intro 6026
mp 5834 950 950
intro 6028
intro 6029
mp 5836 950 6030
intro 6031
dne 6032
mp 5834 6027 6033
intro 6034
mp 5831 950 950
intro 6036
intro 6037
mp 5836 950 6038
intro 6039
dne 6040
mp 5831 6035 6041
intro 6042
= 3311 5
imp 6044 83
all 6045
imp 6046 83
+ 5107 126
= 6048 1379
imp 6049 83
imp 6047 6050
imp 6051 83
subst 6052 471 192 950 950
mp 5837 6043 6053
mp 5827 950 6054
intro 6055
gen 6056
mp 5813 5823 6057
intro 6058
dne 6059
intro 6060
intro 6061
gen 6062
gen 6063
gen 6064
gen 6065
gen 6066
gen 6067
mp 524 5810 6068
intro 6069
* 472 17
+ 6071 126
s 6072
+ 6073 1
= 6074 6072
imp 6075 83
all 6076
imp 6077 83
spec 180 478 950
* 472 5
+ 6080 111
+ 6081 1
= 6082 6072
imp 6083 83
all 6084
imp 6085 83
= 6074 6081
imp 6087 83
all 6088
imp 6089 83
* 3333 111
+ 6091 471
s 6092
+ 6093 1
* 3333 17
+ 6095 126
= 6094 6096
imp 6097 83
all 6098
imp 6099 83
+ 6096 1
= 6101 5
imp 6102 83
all 6103
imp 6104 83
= 6094 5
imp 6106 83
all 6107
imp 6108 83
imp 6105 6109
imp 6100 6110
* 5956 126
+ 6112 728
s 6113
+ 6114 1
= 6115 17
imp 6116 83
all 6117
imp 6118 83
= 6115 5
imp 6120 83
all 6121
imp 6122 83
imp 107 6123
imp 6119 6124
all 6125
s 478
spec 124 6127 950
spec 6126 481 6128
spec 6111 478 6129
+ 6071 472
+ 6131 1
= 6132 6081
imp 6133 83
all 6134
imp 6135 83
= 6074 6131
imp 6137 83
all 6138
imp 6139 83
+ 6091 3333
= 6094 6141
imp 6142 83
all 6143
imp 6144 83
+ 6141 1
= 6146 5
imp 6147 83
all 6148
imp 6149 83
imp 6150 6109
imp 6145 6151
+ 477 469
spec 6126 6153 6128
spec 6152 481 6154
+ 6071 469
+ 6156 1
= 6157 6131
imp 6158 83
all 6159
imp 6160 83
= 6074 6156
imp 6162 83
all 6163
imp 6164 83
+ 6091 472
= 6094 6166
imp 6167 83
all 6168
imp 6169 83
+ 6166 1
= 6171 5
imp 6172 83
all 6173
imp 6174 83
imp 6175 6109
imp 6170 6176
+ 477 227
spec 6126 6178 6128
spec 6177 6153 6179
= 6127 6178
= 6073 1
imp 6182 6109
spec 109 6127 950
spec 6183 6178 6184
= 1 6156
addS 477 111
law 6187
refl 6178
law 6189
subst 6186 6178 6127 6188 6190
mp 6181 6185 6191
mp 6165 6180 6192
+ 6071 1
= 6194 6071
imp 6195 83
all 6196
imp 6197 83
+ 6091 1
= 6199 6091
imp 6200 83
all 6201
imp 6202 83
+ 6091 5
= 6171 6204
imp 6205 83
all 6206
imp 6207 83
imp 6047 6208
imp 6203 6209
+ 6112 1
= 6211 6112
imp 6212 83
all 6213
imp 6214 83
+ 6112 17
+ 6216 1
+ 6112 5
= 6217 6218
imp 6219 83
all 6220
imp 6221 83
imp 107 6222
imp 6215 6223
all 6224
s 3082
* 6226 471
+ 6227 1
= 6228 111
imp 6229 83
all 6230
imp 6231 83
+ 6227 17
+ 6233 1
= 6234 134
imp 6235 83
all 6236
imp 6237 83
imp 107 6238
imp 6232 6239
all 6240
all 6241
spec 143 477 950
spec 6242 477 6243
spec 6225 227 6244
spec 6210 469 6245
spec 91 477 950
mp 6198 6246 6247
mp 476 6248 950
mp 6161 6193 6249
mp 6140 6155 6250
+ 6080 1
= 6252 6081
imp 6253 83
all 6254
imp 6255 83
= 6132 6080
imp 6257 83
all 6258
imp 6259 83
= 6146 6095
imp 6261 83
all 6262
imp 6263 83
+ 6095 1
= 6265 5
imp 6266 83
all 6267
imp 6268 83
imp 6269 6150
imp 6264 6270
+ 6112 5956
+ 6272 1
= 6273 17
imp 6274 83
all 6275
imp 6276 83
= 6273 5
imp 6278 83
all 6279
imp 6280 83
imp 107 6281
imp 6277 6282
all 6283
spec 124 6153 950
spec 6284 480 6285
spec 6271 481 6286
* 472 167
+ 6288 1
= 6289 6080
imp 6290 83
all 6291
imp 6292 83
= 6132 6288
imp 6294 83
all 6295
imp 6296 83
* 3333 227
= 6146 6298
imp 6299 83
all 6300
imp 6301 83
+ 6298 1
= 6303 5
imp 6304 83
all 6305
imp 6306 83
imp 6307 6150
imp 6302 6308
* 469 6
spec 6284 6310 6285
spec 6309 480 6311
= 6153 6310
= 6131 1
imp 6314 6150
spec 109 6153 950
spec 6315 6310 6316
= 1 6288
mulS 469 5
law 6319
refl 6310
law 6321
subst 6318 6310 6153 6320 6322
mp 6313 6317 6323
mp 6297 6312 6324
= 3311 472
imp 6326 83
all 6327
imp 6328 83
= 3334 3333
imp 6330 83
all 6331
imp 6332 83
* 3333 5
= 6303 6334
imp 6335 83
all 6336
imp 6337 83
imp 2374 6338
imp 6333 6339
= 5957 5956
imp 6341 83
all 6342
imp 6343 83
* 5956 17
+ 6345 1
* 5956 5
= 6346 6347
imp 6348 83
all 6349
imp 6350 83
imp 107 6351
imp 6344 6352
all 6353
+ 6226 1
= 6355 111
imp 6356 83
all 6357
imp 6358 83
* 6226 17
+ 6360 1
= 6361 147
imp 6362 83
all 6363
imp 6364 83
imp 107 6365
imp 6359 6366
all 6367
all 6368
spec 156 469 950
spec 6369 469 6370
spec 6354 6 6371
spec 6340 1 6372
spec 91 469 950
mp 6329 6373 6374
mp 185 6375 950
mp 6293 6325 6376
mp 6260 6287 6377
= 481 481
spec 6254 17 950
refl 481
law 6381
mp 6379 6380 6382
intro 6383
mp 6256 6378 6384
mp 6136 6251 6385
mp 6090 6130 6386
= 481 478
= 6081 1
imp 6389 6105
spec 109 481 950
spec 6390 478 6391
= 1 6072
refl 478
law 6394
subst 6393 478 471 950 6395
subst 6389 471 478 6396 950
mp 6388 6392 6397
mp 6086 6387 6398
mp 6078 6079 6399
intro 6400
mp 185 6401 2408
intro 6402
dne 6403
intro 6404
intro 6405
intro 6406
gen 6407
gen 6408
gen 6409
gen 6410
gen 6411
gen 6412
mp 491 6070 6413
intro 6414
imp 355 83
spec 209 1 950
spec 208 5 6417
mp 203 6418 1750
spec 5394 1 5395
subst 355 1 5 950 1929
mp 103 6420 6421
mp 107 950 6422
intro 6423
mp 6416 6419 6424
intro 6425
gen 6426
gen 6427
mp 468 6415 6428
intro 6429
= 643 4600
imp 6431 83
all 6432
imp 6433 83
imp 6434 83
all 6435
imp 6436 83
= 2721 3602
imp 6438 83
all 6439
imp 6440 83
imp 6441 83
all 6442
imp 6443 83
spec 6442 1 950
= 445 443
spec 6432 5 950
+ 126 3316
= 1 6448
refl 443
law 6450
subst 6449 443 445 950 6451
mp 6446 6447 6452
intro 6453
mp 6434 6445 6454
intro 6455
mp 6444 950 6456
intro 6457
gen 6458
mp 448 950 6459
intro 6460
dne 6461
mp 6437 950 6462
intro 6463
gen 6464
mp 451 950 6465
intro 6466
dne 6467
intro 6468
gen 6469
gen 6470
gen 6471
mp 465 6430 6472
intro 6473
= 444 111
imp 6475 83
all 6476
imp 6477 83
+ 111 145
= 444 6479
imp 6480 83
all 6481
imp 6482 83
= 444 145
imp 6484 83
all 6485
imp 6486 83
= 565 4785
imp 6488 83
all 6489
imp 6490 83
= 565 126
imp 6492 83
all 6493
imp 6494 83
imp 6491 6495
imp 1373 6496
= 731 18
imp 6498 83
all 6499
imp 6500 83
= 731 17
imp 6502 83
all 6503
imp 6504 83
imp 6501 6505
imp 1394 6506
all 6507
spec 424 111 950
spec 6508 17 6509
spec 6497 147 6510
= 147 147
spec 6485 5 950
refl 147
law 6514
mp 6512 6513 6515
intro 6516
mp 6487 6511 6517
= 309 426
spec 6481 1 950
= 442 1
= 1 6479
refl 426
law 6523
subst 6522 426 427 950 6524
+ 0 442
= 1 6526
= 6526 1
+ 0 5033
spec 3 5033 950
= 6526 2
* 1 126
= 444 6532
spec 66 111 950
spec 6533 1 6534
refl 427
law 6536
subst 6531 309 5033 6535 6537
subst 6528 6529 5033 6530 6538
subst 6527 427 5033 6539 6537
subst 6521 5033 427 6540 6535
subst 6521 427 426 6525 6541
mp 6519 6520 6542
intro 6543
mp 6483 6518 6544
mp 6478 950 6545
intro 6546
gen 6547
mp 430 950 6548
intro 6549
dne 6550
mp 407 950 6551
intro 6552
gen 6553
mp 433 950 6554
intro 6555
dne 6556
intro 6557
gen 6558
gen 6559
mp 441 6474 6560
intro 6561
= 309 4629
imp 6563 83
all 6564
imp 6565 83
= 444 17
imp 6567 83
all 6568
imp 6569 83
= 444 18
imp 6571 83
all 6572
imp 6573 83
imp 6574 911
imp 6570 6575
= 565 17
imp 6577 83
all 6578
imp 6579 83
= 565 18
imp 6581 83
all 6582
imp 6583 83
imp 6584 1373
imp 6580 6585
all 6586
spec 419 17 950
spec 6587 1 6588
spec 6576 5 6589
mp 415 6590 950
spec 2190 1 2191
subst 911 8 13 6592 950
mp 6566 6591 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
mp 425 6562 6599
intro 6600
= 444 596
imp 6602 83
all 6603
= 565 111
imp 6605 83
all 6606
imp 6607 83
+ 4935 1
= 6609 126
imp 6610 83
all 6611
imp 6612 83
refl 17
law 6614
subst 307 17 0 950 6615
spec 86 126 950
subst 1394 0 17 6616 6617
intro 6618
= 112 0
imp 6620 83
all 6621
imp 6622 83
spec 402 17 950
+ 0 126
= 4728 6625
imp 6626 83
all 6627
imp 6628 83
+ 0 5
= 5140 6630
imp 6631 83
all 6632
imp 6633 83
= 127 0
imp 6635 83
all 6636
imp 6637 83
imp 6634 6638
+ 4797 1
= 6640 18
imp 6641 83
all 6642
imp 6643 83
imp 6644 5320
all 6645
spec 165 17 950
spec 6646 0 6647
spec 6639 111 6648
= 6609 6625
imp 6650 83
all 6651
imp 6652 83
= 4728 4935
imp 6654 83
all 6655
imp 6656 83
+ 471 126
= 4742 6658
imp 6659 83
all 6660
imp 6661 83
+ 6658 1
= 6663 5
imp 6664 83
all 6665
imp 6666 83
imp 6667 4754
imp 6662 6668
+ 0 111
spec 4769 596 4770
spec 6669 6670 6671
= 564 596
= 4727 1
imp 6674 4754
spec 109 564 950
spec 6675 596 6676
= 1 4935
spec 4489 17 4490
refl 596
law 6680
subst 6678 596 564 6679 6681
mp 6673 6677 6682
mp 6657 6672 6683
= 127 6625
imp 6685 83
all 6686
imp 6687 83
= 6663 471
imp 6689 83
all 6690
imp 6691 83
imp 4784 6667
imp 6692 6693
+ 728 471
+ 6695 1
= 6696 17
imp 6697 83
all 6698
imp 6699 83
= 6696 5
imp 6701 83
all 6702
imp 6703 83
imp 107 6704
imp 6700 6705
all 6706
spec 124 596 950
spec 6707 111 6708
spec 6694 6670 6709
mp 6613 6710 950
= 111 6670
imp 3327 4784
spec 109 111 950
spec 6713 6670 6714
= 1 6625
spec 3 111 950
refl 6670
law 6718
subst 6716 6670 111 6717 6719
mp 6712 6715 6720
mp 6688 6711 6721
mp 6653 6684 6722
mp 6629 6649 6723
mp 6623 6624 6724
mp 264 6619 6725
intro 6726
= 3322 126
imp 6728 83
all 6729
imp 6730 83
= 6609 562
imp 6732 83
all 6733
imp 6734 83
= 6663 5091
imp 6736 83
all 6737
imp 6738 83
+ 5091 1
= 6740 5
imp 6741 83
all 6742
imp 6743 83
imp 6744 6667
imp 6739 6745
spec 6707 444 6708
spec 6746 111 6747
= 596 444
= 4935 1
imp 6750 6667
spec 109 596 950
spec 6751 444 6752
= 1 562
refl 444
law 6755
subst 6754 444 596 950 6756
mp 6749 6753 6757
mp 6735 6748 6758
= 5425 126
imp 6760 83
all 6761
imp 6762 83
= 3322 3316
imp 6764 83
all 6765
imp 6766 83
= 6740 3339
imp 6768 83
all 6769
imp 6770 83
+ 3339 1
= 6772 5
imp 6773 83
all 6774
imp 6775 83
imp 6776 6744
imp 6771 6777
+ 4096 1
= 6779 17
imp 6780 83
all 6781
imp 6782 83
= 6779 5
imp 6784 83
all 6785
imp 6786 83
imp 107 6787
imp 6783 6788
all 6789
spec 124 444 950
spec 6790 442 6791
spec 6778 111 6792
= 4150 728
imp 6794 83
all 6795
imp 6796 83
= 6740 729
imp 6798 83
all 6799
imp 6800 83
imp 107 6801
imp 6797 6802
= 4398 1379
imp 6804 83
all 6805
imp 6806 83
+ 4104 1
= 6808 1380
imp 6809 83
all 6810
imp 6811 83
imp 107 6812
imp 6807 6813
all 6814
= 4453 111
imp 6816 83
all 6817
imp 6818 83
+ 4101 1
= 6820 147
imp 6821 83
all 6822
imp 6823 83
imp 107 6824
imp 6819 6825
all 6826
all 6827
spec 156 126 950
spec 6828 126 6829
spec 6815 1 6830
spec 6803 5 6831
spec 91 126 950
mp 4795 6832 6833
mp 203 6834 1750
mp 6767 6793 6835
= 442 111
= 3316 1
imp 6838 6776
spec 109 442 950
spec 6839 111 6840
mp 6837 6841 950
mp 6763 6836 6842
mp 6731 6759 6843
mp 6613 6727 6844
mp 6608 950 6845
intro 6846
= 731 126
imp 6848 83
all 6849
imp 6850 83
spec 6849 1 950
= 4600 4935
+ 1 729
= 6854 4488
= 729 126
imp 6855 6856
+ 1 4104
= 6858 13
= 4104 5
imp 6859 6860
all 6861
spec 46 565 950
spec 6862 111 6863
spec 6857 126 6864
= 730 1
+ 3316 565
+ 3339 729
= 6868 1
* 471 25
* 728 134
= 6871 1
= 6871 731
refl 6870
law 6874
subst 6873 25 5 950 6875
subst 6872 562 4935 950 6876
= 1 6871
* 728 112
+ 3339 731
= 6879 6880
* 1379 8
+ 1380 1382
= 6882 6883
all 6884
spec 74 471 950
spec 6885 17 6886
spec 6881 1 6887
subst 6878 6870 6867 6888 6875
subst 6869 6870 4935 6877 6889
= 730 6854
= 1 3339
refl 3316
law 6893
subst 6892 3316 126 950 6894
refl 4600
law 6896
subst 6891 126 3316 6895 6897
subst 6866 6867 4935 6890 6898
mp 6853 6865 6899
mp 6605 6852 6900
intro 6901
mp 6851 950 6902
intro 6903
gen 6904
mp 106 950 6905
intro 6906
dne 6907
mp 6608 950 6908
intro 6909
mp 199 6847 6910
intro 6911
dne 6912
mp 6608 950 6913
intro 6914
gen 6915
mp 6604 950 6916
intro 6917
dne 6918
mp 6570 950 6919
intro 6920
gen 6921
mp 406 950 6922
intro 6923
dne 6924
intro 6925
intro 6926
gen 6927
gen 6928
gen 6929
mp 420 6601 6930
intro 6931
spec 212 0 1784
mp 401 6933 950
mp 96 6934 5335
intro 6935
gen 6936
mp 403 6932 6937
intro 6938
spec 1476 1 950
subst 327 5 383 950 1953
= 2297 1
= 2300 1
+ 1 55
= 2303 8
spec 56 1 950
refl 6944
law 6947
subst 6945 55 1 6946 6948
+ 1 2134
= 2300 6950
refl 2174
law 6952
subst 6951 55 1 6946 6953
subst 6943 6944 383 6949 6954
spec 2175 1 2181
subst 6942 2174 383 6955 6956
= 843 64
subst 6958 353 2087 2232 2491
subst 2411 2173 383 6957 6959
subst 2411 383 5 6941 6960
mp 388 6940 6961
intro 6962
mp 1478 950 6963
intro 6964
gen 6965
mp 386 950 6966
intro 6967
dne 6968
intro 6969
mp 392 950 6970
spec 893 1 950
subst 2489 365 5 950 2491
subst 513 365 383 6960 6973
mp 384 6972 6974
intro 6975
mp 895 950 6976
intro 6977
gen 6978
mp 390 950 6979
intro 6980
dne 6981
intro 6982
mp 393 6971 6983
intro 6984
gen 6985
mp 397 6939 6986
intro 6987
= 8 51
imp 6989 83
all 6990
imp 6991 83
spec 212 51 1784
spec 351 1 950
spec 350 51 6994
mp 374 950 950
intro 6996
intro 6997
mp 376 950 6998
intro 6999
dne 7000
spec 225 51 950
mp 360 7001 7002
mp 364 950 950
intro 7004
intro 7005
mp 372 7003 7006
intro 7007
dne 7008
mp 364 6995 7009
mp 6992 6993 7010
mp 219 7011 5340
intro 7012
intro 7013
gen 7014
gen 7015
mp 382 6988 7016
intro 7017
+ 2193 1
= 7019 2189
imp 7020 83
all 7021
imp 7022 83
= 5140 18
imp 7024 83
all 7025
imp 7026 83
imp 7027 983
all 7028
spec 165 5 950
spec 7029 1 7030
spec 163 51 7031
= 168 2189
imp 7033 83
all 7034
imp 7035 83
= 7019 167
imp 7037 83
all 7038
imp 7039 83
+ 111 51
+ 7041 1
= 7042 227
imp 7043 83
all 7044
imp 7045 83
= 7042 5
imp 7047 83
all 7048
imp 7049 83
imp 2374 7050
imp 7046 7051
+ 126 51
+ 7053 1
= 7054 17
imp 7055 83
all 7056
imp 7057 83
= 7054 5
imp 7059 83
all 7060
imp 7061 83
imp 107 7062
imp 7058 7063
all 7064
spec 124 2189 950
spec 7065 6 7066
spec 7052 2294 7067
= 2189 6
imp 2195 7050
spec 109 2189 950
spec 7070 6 7071
= 1 167
refl 6
law 7074
subst 7073 6 2088 2211 7075
subst 2195 2088 6 7076 2192
mp 7069 7072 7077
mp 7040 7068 7078
= 7 2189
imp 7080 83
all 7081
imp 7082 83
imp 185 2374
imp 5863 7084
spec 4577 192 4578
spec 7085 2294 7086
mp 172 7087 950
= 192 2294
= 6 1
imp 7090 185
spec 109 192 950
spec 7091 2294 7092
= 1 2189
spec 15 1 950
spec 14 51 7095
refl 2294
law 7097
subst 7094 2294 215 7096 7098
= 2189 1
s 1773
= 2196 192
refl 7101
law 7103
subst 7102 1773 1 1789 7104
addS 1 0
law 7106
subst 7100 7101 192 7105 7107
subst 7094 2294 192 7108 7098
subst 7090 2294 215 7096 7109
subst 7090 215 2294 7099 7110
mp 7089 7093 7111
mp 7083 7088 7112
mp 7036 7079 7113
mp 7023 7032 7114
intro 7115
gen 7116
gen 7117
mp 352 7018 7118
intro 7119
= 250 126
imp 7121 83
imp 249 7122
imp 7123 83
imp 7124 83
all 7125
imp 7126 83
imp 7127 83
all 7128
imp 7129 83
imp 219 7130
spec 262 5 950
spec 7131 1 7132
mp 219 7133 5340
imp 321 83
all 7135
imp 7136 83
imp 5520 83
all 7138
imp 7139 83
spec 7138 1 950
imp 280 5520
imp 511 5546
all 7143
imp 5640 5573
all 7145
all 7146
spec 325 111 950
spec 7147 17 7148
spec 7144 5 7149
spec 7142 1 7150
mp 254 7151 950
mp 321 7141 7152
intro 7153
mp 7140 950 7154
intro 7155
gen 7156
mp 256 950 7157
intro 7158
dne 7159
mp 7137 950 7160
intro 7161
gen 7162
mp 259 7134 7163
intro 7164
dne 7165
mp 347 950 7166
intro 7167
= 5 5
imp 190 7169
+ 59 17
= 7171 17
imp 7172 83
all 7173
imp 7174 83
imp 7175 83
imp 185 7176
imp 7177 83
imp 219 7178
imp 7179 83
imp 7170 7180
imp 7181 83
spec 345 5 950
intro 1953
mp 7170 950 7184
spec 2596 1 2597
mp 219 7186 950
mp 2594 7187 4848
intro 7188
dne 7189
intro 7190
mp 7179 7185 7191
intro 7192
mp 7182 7183 7193
intro 7194
mp 347 950 7195
intro 7196
mp 191 7168 7197
intro 7198
dne 7199
gen 7200
gen 7201
mp 349 7120 7202
intro 7203
spec 2596 17 2597
= 215 167
imp 7206 83
all 7207
imp 7208 83
imp 185 219
imp 7209 7210
spec 2824 192 2825
spec 7211 17 7212
spec 2832 1 2833
mp 96 7214 5335
mp 225 7213 7215
mp 249 950 950
intro 7217
intro 7218
mp 253 950 7219
intro 7220
dne 7221
mp 249 7216 7222
mp 270 7205 7223
mp 3528 7224 6616
intro 7225
dne 7226
intro 7227
mp 308 950 7228
mp 249 950 7222
spec 312 5 950
mp 253 950 5655
intro 7232
dne 7233
mp 251 7231 7234
intro 7235
mp 314 7230 7236
intro 7237
intro 7238
mp 318 7229 7239
intro 7240
intro 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 326 7204 7246
intro 7247
imp 5459 83
imp 511 83
all 7250
imp 7251 83
imp 2938 7252
imp 7253 83
imp 2934 7254
imp 7255 83
imp 7256 83
all 7257
imp 7258 83
spec 7257 5 950
imp 280 5630
imp 511 5534
all 7262
imp 5640 5560
all 7264
all 7265
spec 291 111 950
spec 7266 17 7267
spec 7263 5 7268
spec 7261 1 7269
mp 254 7270 950
mp 287 7260 7271
intro 7272
mp 7259 950 7273
intro 7274
gen 7275
mp 256 950 7276
intro 7277
dne 7278
mp 7249 950 7279
intro 7280
gen 7281
mp 259 7134 7282
intro 7283
dne 7284
mp 304 950 7285
intro 7286
imp 190 1776
+ 3257 1
= 7289 17
imp 7290 83
imp 332 7291
imp 7292 83
imp 7293 83
all 7294
imp 7295 83
imp 219 7296
imp 7297 83
imp 7288 7298
imp 7299 83
spec 302 0 950
mp 7288 950 1795
mp 7297 7302 7191
intro 7303
mp 7300 7301 7304
intro 7305
mp 304 950 7306
intro 7307
mp 191 7287 7308
intro 7309
dne 7310
gen 7311
gen 7312
mp 306 7248 7313
intro 7314
mp 266 950 7228
spec 281 1 950
mp 254 7317 950
intro 7318
intro 7319
mp 284 7316 7320
intro 7321
intro 7322
gen 7323
gen 7324
gen 7325
gen 7326
mp 292 7315 7327
intro 7328
spec 220 1 950
mp 219 7330 950
imp 5453 83
all 7332
imp 7333 83
imp 5465 83
all 7335
imp 7336 83
subst 327 5 192 950 1953
= 7 167
imp 7339 83
all 7340
imp 7341 83
+ 5883 5
= 7343 126
imp 7344 83
all 7345
imp 7346 83
imp 7347 83
imp 7342 7348
imp 7349 83
imp 7350 83
all 7351
spec 244 1 950
spec 243 17 7353
= 7 469
imp 7355 83
all 7356
imp 7357 83
+ 5894 1
= 7359 471
imp 7360 83
imp 7358 7361
imp 7362 83
imp 7363 83
all 7364
imp 7365 83
imp 7366 83
all 7367
imp 7368 83
= 7 472
imp 7370 83
all 7371
imp 7372 83
+ 477 1
= 7374 728
imp 7375 83
imp 7373 7376
imp 7377 83
imp 7378 83
all 7379
imp 7380 83
imp 7381 83
all 7382
imp 7383 83
spec 7382 1 950
= 168 227
imp 7386 83
all 7387
imp 7388 83
imp 7389 7345
imp 7390 83
spec 7364 5 950
mp 7389 950 950
mp 7344 7393 950
intro 7394
mp 7391 7392 7395
intro 7396
mp 7366 7385 7397
intro 7398
mp 7384 950 7399
intro 7400
gen 7401
mp 7346 950 7402
intro 7403
dne 7404
intro 7405
mp 7347 950 950
intro 7407
intro 7408
mp 7349 950 7409
intro 7410
dne 7411
mp 7347 7406 7412
intro 7413
mp 7342 950 950
intro 7415
intro 7416
mp 7349 950 7417
intro 7418
dne 7419
mp 7342 7414 7420
intro 7421
mp 7350 7422 950
mp 7369 950 7423
intro 7424
gen 7425
mp 7352 7354 7426
intro 7427
dne 7428
subst 7337 192 5 7338 7429
mp 7334 950 7430
intro 7431
gen 7432
mp 195 7331 7433
intro 7434
dne 7435
intro 7436
gen 7437
gen 7438
mp 263 7329 7439
intro 7440
= 233 167
imp 7442 83
all 7443
imp 7444 83
imp 7445 83
imp 231 7446
imp 7447 83
imp 7448 83
all 7449
imp 7450 83
imp 243 7451
all 7452
= 7343 0
imp 7454 83
all 7455
imp 7456 83
imp 7457 83
imp 7342 7458
imp 7459 83
imp 7460 83
all 7461
imp 7462 83
ind 243
+ 58 0
= 7465 0
imp 7466 83
all 7467
imp 7468 83
imp 7469 83
imp 225 7470
imp 7471 83
spec 7461 0 950
spec 225 1 950
mp 225 950 7474
* 192 0
+ 7476 0
= 7477 0
spec 7467 0 950
* 6 0
+ 7480 0
= 7481 1
mul0 192
law 7483
add0 7476
law 7485
subst 7482 7476 0 7484 7486
mp 7478 7479 7487
intro 7488
mp 7469 7475 7489
intro 7490
mp 7472 7473 7491
intro 7492
mp 7463 7464 7493
+ 480 5
= 7495 227
imp 7496 83
all 7497
imp 7498 83
imp 7499 83
imp 7358 7500
imp 7501 83
imp 7502 83
all 7503
imp 7504 83
mp 237 950 950
intro 7506
intro 7507
mp 239 950 7508
intro 7509
dne 7510
* 472 1
+ 7512 5
= 7513 469
imp 7514 83
all 7515
imp 7516 83
imp 7517 83
imp 7373 7518
imp 7519 83
imp 7520 83
all 7521
imp 7522 83
= 6 227
imp 7524 83
s 167
+ 7526 1
= 7527 469
imp 7528 83
all 7529
imp 7530 83
+ 480 167
= 7532 227
imp 7533 83
all 7534
imp 7535 83
imp 7536 83
imp 7531 7537
imp 7538 83
spec 7521 6 950
= 168 469
imp 7541 83
all 7542
imp 7543 83
imp 2188 83
s 227
+ 7546 1
= 7547 5
imp 7548 83
all 7549
imp 7550 83
imp 7545 7551
imp 2374 7552
spec 209 6 950
spec 7553 227 7554
mp 7544 7555 950
mp 7525 7556 950
mp 7531 950 7557
+ 232 6
= 7559 167
spec 7534 1 950
+ 477 167
= 7562 1
s 233
+ 477 17
s 7565
= 7566 192
refl 7564
law 7568
subst 7567 233 17 950 7569
addS 232 5
law 7571
subst 7563 7564 167 7570 7572
mp 7560 7561 7573
intro 7574
mp 7536 7558 7575
intro 7576
mp 7539 7540 7577
intro 7578
mp 7523 950 7579
intro 7580
+ 480 0
= 7582 227
imp 7583 83
all 7584
imp 7585 83
imp 7586 83
imp 2815 7587
imp 7588 83
spec 7521 0 950
spec 225 111 950
mp 2815 950 7591
* 227 192
+ 7593 0
= 7594 167
spec 7584 192 950
+ 6310 0
= 7597 1
+ 232 227
= 6153 1
+ 64 1
+ 64 167
= 7601 7602
= 1 469
subst 7073 6 227 950 7075
refl 227
law 7606
subst 7604 227 6 7605 7607
+ 58 6
refl 7609
law 7610
subst 7603 6 227 7608 7611
subst 7600 7559 167 7573 7612
mulS 227 1
law 7614
add0 7593
law 7616
subst 7598 7593 7599 7615 7617
subst 7598 7599 167 7613 7618
mp 7595 7596 7619
intro 7620
mp 7586 7592 7621
intro 7622
mp 7589 7590 7623
intro 7624
mp 7523 950 7625
intro 7626
mp 7525 7581 7627
intro 7628
dne 7629
mp 7523 950 7630
intro 7631
gen 7632
mp 236 7511 7633
intro 7634
dne 7635
intro 7636
mp 231 950 950
intro 7638
intro 7639
mp 239 950 7640
intro 7641
dne 7642
mp 231 7637 7643
mp 7505 950 7644
intro 7645
gen 7646
mp 242 950 7647
intro 7648
dne 7649
intro 7650
gen 7651
mp 7453 7494 7652
gen 7653
mp 245 7441 7654
intro 7655
gen 7215
mp 226 7656 7657
intro 7658
spec 197 1 950
mp 191 7660 7189
intro 7661
gen 7662
mp 221 7659 7663
intro 7664
spec 4577 1 4578
spec 4631 5 7666
imp 514 2374
imp 120 7668
spec 209 5 950
spec 7669 1 7670
mp 107 7671 950
mp 186 7672 950
mp 185 7667 7673
mp 203 7674 950
mp 4656 4657 7675
intro 7676
dne 7677
intro 7678
intro 7679
gen 7680
gen 7681
mp 214 7665 7682
intro 7683
mp 191 7660 950
= 470 111
imp 7686 83
all 7687
imp 7688 83
spec 7687 1 950
+ 469 5
= 7691 1
= 1 132
refl 134
law 7694
subst 7693 134 17 950 7695
subst 307 17 134 7696 6615
= 7691 127
+ 51 4195
+ 111 192
+ 126 6
= 1 7701
= 7701 1
+ 111 215
+ 126 2088
= 7705 1
+ 51 112
+ 51 4785
= 7708 215
spec 4489 1 4490
refl 7707
law 7711
subst 7709 112 4195 7710 7712
+ 126 215
+ 51 127
= 7714 7715
+ 471 8
+ 5 4138
= 7717 7718
all 7719
spec 34 111 950
spec 7720 51 7721
spec 7716 1 7722
subst 7706 7707 7699 7713 7723
= 7701 127
refl 7700
law 7726
subst 7725 192 215 7110 7727
subst 7703 7704 7699 7724 7728
subst 7702 7700 7699 7729 7727
+ 51 111
+ 7731 1
+ 51 126
+ 7733 5
= 7734 1
+ 7733 1
= 7736 7715
spec 2119 111 2120
spec 7737 1 7738
subst 7735 7707 7699 7713 7739
= 7691 13
= 469 1
spec 4489 51 4490
= 1 7053
= 7053 1
s 3988
s 4976
= 7747 192
refl 7746
law 7749
subst 7748 3988 111 3990 7750
addS 111 0
law 7752
subst 7745 7746 227 7751 7753
refl 7041
law 7755
subst 7744 7041 227 7754 7756
subst 7742 7041 7731 7743 7757
refl 492
law 7759
subst 7741 227 7731 7758 7760
subst 7692 7732 7699 7740 7761
subst 7692 7699 7700 7730 7762
subst 7698 192 5 7338 7763
subst 7692 134 17 7697 7764
mp 2680 7690 7765
intro 7766
mp 7689 950 7767
intro 7768
gen 7769
mp 195 7685 7770
intro 7771
dne 7772
mp 2683 950 7773
intro 7774
= 111 112
subst 7776 0 1 4848 4854
subst 4840 25 5 950 7777
mp 37 950 7778
intro 7779
dne 7780
mp 2683 950 7781
intro 7782
mp 191 7775 7783
intro 7784
dne 7785
mp 2683 950 7786
intro 7787
gen 7788
mp 106 950 7789
intro 7790
dne 7791
intro 7792
intro 7793
gen 7794
gen 7795
mp 210 7684 7796
intro 7797
imp 185 83
= 8 167
imp 7800 83
all 7801
imp 7802 83
imp 7799 7803
all 7804
imp 205 7805
all 7806
imp 96 83
imp 7808 401
all 7809
ind 205
mp 96 950 5335
intro 7812
dne 7813
intro 7814
gen 7815
mp 7810 7811 7816
= 25 227
imp 7818 83
all 7819
imp 7820 83
= 8 469
imp 7822 83
all 7823
imp 7824 83
spec 174 1 950
spec 173 17 7826
imp 4568 83
imp 7828 5872
spec 7829 1 950
imp 4568 5831
spec 174 17 950
spec 7831 1 7832
mp 120 7833 950
subst 2819 192 5 7338 7834
mp 2683 950 7835
intro 7836
mp 1746 7830 7837
mp 974 7827 7838
subst 7825 192 5 7338 7839
mp 7821 950 7840
intro 7841
gen 7842
mp 195 7685 7843
intro 7844
dne 7845
mp 7803 950 7846
intro 7847
= 8 227
imp 7849 83
all 7850
imp 7851 83
spec 96 6 950
subst 7852 0 1 4848 7853
mp 7803 950 7854
intro 7855
mp 191 7848 7856
intro 7857
dne 7858
intro 7859
gen 7860
intro 7861
gen 7862
mp 7807 7817 7863
mp 206 7798 7864
intro 7865
= 192 0
imp 7867 83
= 6 192
imp 7869 83
all 7870
imp 7871 83
imp 7868 7872
imp 197 7873
all 7874
imp 1776 83
= 0 192
imp 7877 83
all 7878
imp 7879 83
imp 7876 7880
ind 197
mp 1776 950 1794
intro 7883
dne 7884
intro 7885
mp 7881 7882 7886
= 192 192
spec 7870 1 950
refl 192
law 7890
mp 7888 7889 7891
intro 7892
intro 7893
intro 7894
gen 7895
mp 7875 7887 7896
mp 198 7866 7897
intro 7898
mp 185 7667 950
spec 109 1 950
spec 108 5 7901
mp 355 7902 3959
mp 203 7900 7903
mp 4656 4657 7904
intro 7905
intro 7906
gen 7907
gen 7908
mp 189 7899 7909
intro 7910
nz 1
law 7912
+ 5 192
= 7914 1782
+ 1 6
= 7916 1773
= 6 0
imp 7917 7918
+ 1 167
= 7920 13
= 167 5
imp 7921 7922
all 7923
spec 46 192 950
spec 7924 0 7925
spec 7919 5 7926
+ 17 6
= 7928 1
+ 167 5
= 7930 1
subst 7931 5 1782 4947 950
+ 51 13
= 1 7930
+ 2090 5
= 7935 1
+ 51 18
= 7937 215
refl 2117
law 7939
subst 7938 8 13 6592 7940
spec 2115 1 2121
subst 7936 2117 7933 7941 7942
= 7930 13
refl 7
law 7945
subst 7944 6 2088 2211 7946
subst 7931 2116 7933 7943 7947
subst 7934 7 7933 7948 7946
+ 5 215
+ 17 2088
= 7951 1
spec 2103 1 2109
subst 7952 2117 7933 7941 7953
= 7928 25
refl 7914
law 7956
subst 7955 192 215 7110 7957
subst 7929 7950 7933 7954 7958
subst 7929 7933 7 7949 7959
subst 7929 7 1782 7932 7960
mp 7915 7927 7961
mp 7867 7913 7962
mp 83 950 7963
intro 7964
gen 7965
mp 178 950 7966
intro 7967
dne 7968
intro 7969
gen 7970
mp 181 7911 7971
intro 7972
spec 5861 1 950
+ 227 5
= 7975 192
subst 327 5 25 1421 1953
= 7975 1
+ 51 42
s 25
s 134
= 1 7981
= 7981 1
+ 42 51
+ 623 51
= 7985 1
+ 1 2090
= 7950 2117
spec 34 1 950
spec 33 51 7989
spec 7988 17 7990
+ 1 2193
+ 5 7041
= 7993 8
spec 4196 51 4197
refl 7992
law 7996
subst 7994 2193 2090 7995 7997
= 4658 2105
spec 23 1 950
spec 22 17 8000
spec 7999 51 8001
subst 7986 7992 7987 7998 8002
subst 7986 7987 7979 7991 8003
s 42
= 1 7985
+ 42 0
s 8007
+ 623 0
s 8009
= 8010 192
add0 42
law 8012
refl 8008
law 8014
subst 8011 8007 42 8013 8015
addS 42 0
law 8017
subst 7986 8008 8005 8016 8018
refl 7984
law 8020
subst 8006 7984 8005 8019 8021
= 7981 192
refl 7980
law 8024
subst 8023 25 42 4198 8025
subst 7983 8005 7984 8022 8026
subst 7983 7984 7979 8004 8027
subst 7982 7980 7979 8028 8025
+ 7731 5
= 8030 1
+ 51 134
= 8032 215
refl 2102
law 8034
subst 8033 25 42 4198 8035
= 7732 7707
spec 2119 17 2120
spec 8037 1 8038
subst 8031 2102 7979 8036 8039
= 7975 13
= 227 1
= 1 7041
= 7041 1
= 7746 192
refl 2198
law 8046
subst 8045 2197 17 3979 8047
addS 17 0
law 8049
subst 8044 2198 167 8048 8050
refl 2193
law 8052
subst 8043 2193 167 8051 8053
subst 8042 2193 2090 7995 8054
refl 168
law 8056
subst 8041 167 2090 8055 8057
subst 7978 2114 7979 8040 8058
subst 7978 7979 7980 8029 8059
subst 7976 25 5 7977 8060
mp 169 7974 8061
intro 8062
mp 5863 950 8063
intro 8064
gen 8065
mp 106 950 8066
intro 8067
dne 8068
intro 8069
gen 8070
gen 8071
mp 175 7973 8072
intro 8073
spec 129 1 950
+ 112 5
= 8076 18
= 5140 112
= 4785 111
imp 8078 8079
= 4796 8
= 1361 5
imp 8081 8082
all 8083
spec 40 112 950
spec 8084 17 8085
spec 8080 5 8086
+ 4785 17
= 8088 1
+ 1 623
+ 132 5
= 1 8091
= 8091 1
+ 561 5
= 8094 1
+ 5 4195
spec 2107 1 2108
spec 32 111 8097
+ 17 4785
= 8099 25
refl 2105
law 8101
subst 8100 112 4195 7710 8102
+ 17 127
= 4667 8104
spec 2260 111 2261
spec 8105 1 8106
subst 8095 2105 8096 8103 8107
subst 8095 8096 8090 8098 8108
= 8091 13
refl 158
law 8111
subst 8110 134 623 4491 8112
subst 8093 4658 8090 8109 8113
subst 8092 158 8090 8114 8112
+ 4195 5
+ 4542 17
= 8117 1
+ 1 134
+ 5 132
= 8120 8
refl 8119
law 8122
subst 8121 134 623 4491 8123
+ 4542 1
= 8125 5123
spec 22 111 8000
spec 8126 5 8127
subst 8118 8119 8090 8124 8128
= 8088 42
refl 8076
law 8131
subst 8130 112 4195 7710 8132
subst 8089 8116 8090 8129 8133
subst 8089 8090 158 8115 8134
subst 8089 158 18 950 8135
mp 8077 8087 8136
mp 113 8075 8137
intro 8138
mp 131 950 8139
intro 8140
gen 8141
mp 161 950 8142
intro 8143
dne 8144
intro 8145
gen 8146
gen 8147
gen 8148
mp 166 8074 8149
intro 8150
* 471 111
+ 8152 1
= 8153 145
imp 8154 83
all 8155
imp 8156 83
* 728 126
+ 8158 1
= 8159 8152
imp 8160 83
all 8161
imp 8162 83
* 5 111
+ 8164 444
+ 8152 8165
= 8166 145
spec 8161 8165 950
* 17 126
+ 8169 64
+ 8158 8170
= 8171 5033
= 1 4809
refl 4797
law 8174
subst 8173 4797 126 950 8175
subst 1903 126 4797 8176 5991
* 4809 5
+ 8169 8178
+ 8158 8179
* 4809 1
= 8180 8181
= 1 4785
refl 112
law 8184
subst 8183 112 17 950 8185
subst 307 17 112 8186 6615
= 8180 1
* 111 471
+ 8164 8189
+ 5107 8190
+ 64 8191
* 4797 112
* 4809 4785
= 1 8194
= 8194 1
* 4549 4195
+ 17 728
* 8198 4542
= 8199 1
+ 64 8164
+ 5107 8189
+ 8201 8202
* 5 17
+ 8204 8169
* 126 728
+ 5113 8206
+ 8205 8207
= 8208 1
+ 8164 8202
+ 64 8210
+ 8169 8207
+ 8204 8212
+ 8204 1
= 8213 8214
+ 8169 5118
+ 8169 1
+ 5113 8217
= 8216 8218
+ 8189 8
+ 8189 1
+ 5 8221
= 8220 8222
all 8223
spec 34 8164 950
spec 8224 5107 8225
spec 8219 8189 8226
refl 8211
law 8228
subst 8215 8210 8191 8227 8229
+ 8205 1
+ 8204 8217
= 8231 8232
* 17 111
+ 8234 5
+ 8235 1
+ 8234 8
= 8236 8237
all 8238
spec 23 64 950
spec 8239 8164 8240
spec 8233 8202 8241
subst 8209 8211 8192 8230 8242
* 5 4195
* 471 4195
+ 8244 8245
* 17 4542
* 728 4542
+ 8247 8248
= 8249 1
+ 8201 8245
+ 8205 8248
= 8252 8231
= 8248 1
+ 565 8152
+ 729 8158
= 8256 1
+ 5107 8152
+ 5113 8158
= 8259 5118
spec 5150 111 5151
refl 8258
law 8262
subst 8260 8152 8189 8261 8263
+ 1 8158
= 8256 8265
refl 8255
law 8267
subst 8266 565 5107 5152 8268
subst 8257 8258 8202 8264 8269
* 728 8
+ 729 731
= 8271 8272
spec 6885 1 6886
spec 8273 111 8274
subst 8254 8255 8202 8270 8275
refl 8251
law 8277
subst 8253 8245 8202 8276 8278
+ 1 8248
= 8249 8280
= 8247 1
+ 59 8164
+ 69 8169
+ 1 8169
= 8284 8285
= 70 2316
spec 66 5 950
spec 8287 1 8288
refl 8283
law 8290
subst 8286 59 64 8289 8291
* 111 8
+ 147 309
= 8293 8294
all 8295
spec 74 5 950
spec 8296 1 8297
spec 72 111 8298
subst 8282 8283 8201 8292 8299
refl 8246
law 8301
subst 8281 8244 8201 8300 8302
subst 8250 8251 8203 8279 8303
* 8198 1
+ 70 731
= 8305 8306
* 134 1
+ 309 59
= 8308 8309
all 8310
spec 80 5 950
spec 8311 471 8312
spec 8307 4195 8313
subst 8200 8246 8203 8304 8314
subst 8200 8203 8192 8243 8315
* 4549 112
* 8198 4785
= 8318 8305
refl 8317
law 8320
subst 8319 112 4195 7710 8321
* 1 4785
= 8194 8323
spec 4268 5 4269
refl 8193
law 8326
subst 8324 4797 4549 8325 8327
subst 8196 8317 8197 8322 8328
subst 8196 8197 8192 8316 8329
subst 8195 8193 8192 8330 8327
+ 5107 8164
+ 64 8332
+ 8189 8333
+ 5113 8169
+ 8204 8335
+ 8206 8336
= 8337 1
+ 8189 8332
+ 64 8339
+ 8206 8335
+ 8204 8341
= 8342 8214
= 8341 1
+ 8189 8164
+ 5107 8345
+ 8206 8169
+ 5113 8347
= 8348 5118
+ 8206 1
+ 1 8206
= 8350 8351
spec 15 8189 950
spec 8352 8164 8353
refl 8346
law 8355
subst 8349 8345 8190 8354 8356
+ 8206 5118
+ 5113 8350
= 8358 8359
* 471 1379
+ 8361 8
+ 8361 1
+ 5 8363
= 8362 8364
all 8365
spec 34 8189 950
spec 8366 5107 8367
spec 8360 8164 8368
subst 8344 8346 8191 8357 8369
refl 8340
law 8371
subst 8343 8339 8191 8370 8372
+ 8206 8214
+ 8204 8350
= 8374 8375
spec 8366 64 8367
spec 8376 8332 8377
subst 8338 8340 8192 8373 8378
* 4797 1
+ 8164 8380
+ 8189 8381
+ 8206 8179
= 8383 8350
= 8179 1
+ 64 5107
+ 8164 8386
+ 8204 5113
+ 8169 8388
= 8389 1
+ 8164 5107
+ 64 8391
+ 8169 5113
+ 8204 8393
= 8394 8214
= 8217 8285
spec 15 8164 950
spec 8396 5107 8397
refl 8392
law 8399
subst 8395 8391 8332 8398 8400
+ 8169 8214
= 8402 8232
spec 8224 64 8225
spec 8403 5107 8404
subst 8390 8392 8333 8401 8405
= 8179 8217
= 8178 1
* 4549 1
* 8198 5
= 8410 1
+ 59 565
+ 69 729
= 8413 1
+ 64 565
+ 8204 729
= 8416 8214
refl 8415
law 8418
subst 8417 565 5107 5152 8419
= 8413 6854
refl 8412
law 8422
subst 8421 59 64 8289 8423
subst 8414 8415 8386 8420 8424
spec 8307 1 8313
subst 8411 8412 8386 8425 8426
= 8178 64
refl 8380
law 8429
subst 8428 4797 4549 8325 8430
subst 8408 8409 8386 8427 8431
refl 8381
law 8433
subst 8407 8380 8386 8432 8434
subst 8385 8387 8333 8406 8435
refl 8382
law 8437
subst 8384 8381 8333 8436 8438
+ 1 8179
= 8180 8440
+ 8152 8381
refl 8442
law 8443
subst 8441 8152 8189 8261 8444
subst 8188 8382 8334 8439 8445
subst 8188 8334 8192 8379 8446
subst 8188 8192 8193 8331 8447
subst 8182 112 17 8187 8448
subst 8172 4797 126 8177 8449
mp 8167 8168 8450
intro 8451
mp 8163 950 8452
intro 8453
gen 8454
mp 115 950 8455
intro 8456
dne 8457
mp 8157 950 8458
intro 8459
gen 8460
mp 130 950 8461
intro 8462
dne 8463
intro 8464
intro 8465
gen 8466
gen 8467
gen 8468
gen 8469
mp 157 8151 8470
intro 8471
+ 471 111
+ 8473 1
= 8474 132
imp 8475 83
all 8476
imp 8477 83
+ 728 126
+ 8479 1
= 8480 8473
imp 8481 83
all 8482
imp 8483 83
+ 8473 8
= 8485 132
spec 8482 8 950
+ 8479 18
= 8488 4195
= 8488 4810
= 8488 1
+ 5 5071
+ 1 8492
+ 4797 112
+ 4809 4785
= 1 8495
= 8495 1
+ 4549 4195
+ 8198 4542
= 8499 1
+ 1 5071
+ 5 8501
spec 32 5071 8097
+ 471 4195
+ 5 8504
+ 728 4542
+ 17 8506
= 8507 25
= 8506 1
+ 1 8473
+ 5 8479
= 8511 8
spec 4268 111 4269
refl 8510
law 8514
subst 8512 8473 5071 8513 8515
+ 1379 8
+ 5 4398
= 8517 8518
all 8519
spec 34 471 950
spec 8520 1 8521
spec 4152 111 8522
subst 8509 8510 8501 8516 8523
refl 8505
law 8525
subst 8508 8504 8501 8524 8526
+ 8198 1
+ 17 4150
= 8528 8529
spec 2260 471 2261
spec 8530 4195 8531
subst 8500 8505 8502 8527 8532
subst 8500 8502 8493 8503 8533
+ 4549 112
+ 8198 4785
= 8536 8528
refl 8535
law 8538
subst 8537 112 4195 7710 8539
+ 1 4785
= 8495 8541
refl 8494
law 8543
subst 8542 4797 4549 8325 8544
subst 8497 8535 8498 8540 8545
subst 8497 8498 8493 8534 8546
subst 8496 8494 8493 8547 8544
+ 5071 13
+ 5081 4629
= 8550 1
+ 1 4549
+ 111 8552
+ 5 8198
+ 126 8554
= 8555 1
+ 111 4549
+ 1 8557
+ 126 8198
+ 5 8559
= 8560 8
+ 126 25
= 8562 8104
spec 7720 5 7721
spec 8563 471 8564
refl 8558
law 8566
subst 8561 8557 8492 8565 8567
spec 7720 1 7721
spec 5124 4549 8569
subst 8556 8558 8493 8568 8570
+ 471 13
+ 111 8572
+ 728 4629
+ 126 8574
= 8575 127
= 8574 1
+ 1 4797
+ 5 4809
= 8579 8
refl 8578
law 8581
subst 8580 4797 4549 8325 8582
spec 4152 5 8522
subst 8577 8578 8552 8583 8584
refl 8573
law 8586
subst 8576 8572 8552 8585 8587
+ 5081 1
+ 126 4150
= 8589 8590
= 6640 7717
all 8592
spec 23 111 950
spec 8593 471 8594
spec 8591 13 8595
subst 8551 8573 8553 8588 8596
subst 8551 8553 8493 8571 8597
+ 5071 8
+ 5081 18
= 8600 8589
refl 8599
law 8602
subst 8601 8 13 6592 8603
+ 1 18
= 8488 8605
refl 8485
law 8607
subst 8606 8473 5071 8513 8608
subst 8491 8599 8549 8604 8609
subst 8491 8549 8493 8598 8610
subst 8491 8493 8494 8548 8611
subst 8490 112 17 8187 8612
subst 8489 4797 126 8177 8613
mp 8486 8487 8614
intro 8615
mp 8484 950 8616
intro 8617
gen 8618
mp 115 950 8619
intro 8620
dne 8621
mp 8478 950 8622
intro 8623
gen 8624
mp 130 950 8625
intro 8626
dne 8627
intro 8628
intro 8629
gen 8630
gen 8631
gen 8632
gen 8633
mp 144 8472 8634
intro 8635
= 5122 17
spec 5422 8 950
+ 471 18
= 8639 1
= 8639 13
= 1 1361
refl 4785
law 8643
subst 8642 4785 111 950 8644
refl 111
law 8646
subst 1605 111 4785 8645 8647
+ 1 4542
+ 1361 5
= 1 8650
= 8650 1
+ 4679 5
= 8653 1
+ 5 4488
spec 32 126 8097
+ 17 4797
= 8657 25
spec 4140 1 4141
refl 5123
law 8660
subst 8658 127 4488 8659 8661
+ 17 4138
= 4680 8663
spec 2260 126 2261
spec 8664 1 8665
subst 8654 5123 8655 8662 8666
subst 8654 8655 8649 8656 8667
= 8650 13
spec 4140 5 4141
refl 5140
law 8671
subst 8669 4785 4542 8670 8672
subst 8652 8125 8649 8668 8673
subst 8651 5140 8649 8674 8672
+ 126 13
+ 471 4629
= 8677 1
+ 5 1361
= 8679 8
refl 8541
law 8681
subst 8680 4785 4542 8670 8682
spec 4153 1 4154
spec 7719 5 8684
subst 8678 8541 8649 8683 8685
= 8639 4138
refl 5122
law 8688
subst 8687 8 13 6592 8689
subst 8640 8676 8649 8686 8690
subst 8640 8649 5140 8675 8691
subst 8641 4785 111 8648 8692
subst 8640 112 17 8187 8693
mp 8637 8638 8694
intro 8695
mp 5424 950 8696
intro 8697
gen 8698
mp 115 950 8699
intro 8700
dne 8701
mp 983 950 8702
intro 8703
gen 8704
mp 115 950 8705
intro 8706
dne 8707
intro 8708
intro 8709
gen 8710
gen 8711
gen 8712
mp 125 8636 8713
intro 8714
spec 105 0 950
= 2197 1
subst 8717 5 1 950 2201
mp 1783 8716 8718
intro 8719
intro 8720
gen 8721
gen 8722
mp 110 8715 8723
intro 8724
= 2294 192
spec 99 51 950
= 1 6
subst 8728 192 215 7110 7891
subst 7100 215 192 8729 7096
mp 8726 8727 8730
intro 8731
gen 8732
mp 102 8725 8733
intro 8734
spec 94 1 950
mp 3 8736 5663
intro 8737
gen 8738
mp 97 8735 8739
intro 8740
= 1773 1
spec 89 0 950
mp 8742 8743 1789
intro 8744
gen 8745
mp 92 8741 8746
intro 8747
* 1 0
= 8749 0
spec 84 0 950
mul0 1
law 8752
mp 8750 8751 8753
intro 8754
gen 8755
mp 87 8748 8756
intro 8757
* 596 5
= 8759 1
* 1 18
* 5 596
= 8762 1
+ 2316 64
+ 8164 8204
= 8765 1
+ 70 64
+ 147 8204
= 8768 5298
spec 66 1 950
spec 65 5 8770
refl 8767
law 8772
subst 8769 64 59 8771 8773
+ 1 8204
= 8765 8775
spec 65 17 8770
refl 8764
law 8778
subst 8776 2316 70 8777 8779
subst 8766 8767 77 8774 8780
* 5 112
+ 8164 59
= 8782 8783
spec 74 1 950
spec 73 17 8785
spec 8784 5 8786
subst 8763 8764 77 8781 8787
* 596 1
* 1 596
= 8789 8790
spec 66 18 950
spec 8791 1 8792
subst 8760 8761 77 8788 8793
gen 8794
gen 8795
gen 8796
mp 81 8758 8797
intro 8798
* 17 7914
* 17 192
+ 69 8801
= 8800 8802
imp 72 8803
all 8804
* 5 1773
+ 59 3257
= 8806 8807
ind 72
* 17 1782
= 8810 1
= 69 1
+ 59 0
+ 69 0
= 8814 250
= 1 3261
refl 3257
law 8817
subst 8816 3257 0 3269 8818
refl 8813
law 8820
subst 8815 0 3257 8819 8821
= 1 8814
add0 59
law 8824
subst 8823 8813 59 8825 8821
subst 8812 8813 8807 8822 8826
= 8810 70
refl 8806
law 8829
subst 8828 1773 1 1789 8830
subst 8811 59 8807 8827 8831
mp 8808 8809 8832
* 111 7928
= 8834 1
* 17 9
s 18
* 111 8837
= 8838 1
+ 68 17
* 111 18
+ 8841 111
= 8842 1
+ 71 17
+ 275 147
+ 8845 111
= 8846 1
+ 70 17
+ 69 8848
+ 147 111
+ 275 8850
= 8851 276
* 111 6
= 1 8853
mulS 17 1
law 8855
refl 8801
law 8857
subst 8854 8801 8848 8856 8858
refl 8849
law 8860
subst 8852 8848 8801 8859 8861
+ 8845 1
+ 275 5298
= 8863 8864
+ 5709 1
+ 497 8
= 8866 8867
all 8868
spec 23 69 950
spec 8869 70 8870
spec 8865 17 8871
subst 8847 8849 8802 8862 8872
= 8842 4195
refl 8840
law 8875
subst 8874 68 71 950 8876
subst 8843 8844 8802 8873 8877
mulS 17 8
law 8879
subst 8839 8840 8802 8878 8880
= 8834 309
addS 5 1
law 8883
refl 8800
law 8885
subst 8882 7914 9 8884 8886
subst 8835 8836 8802 8881 8887
intro 8888
gen 8889
mp 8805 8833 8890
gen 8891
gen 8892
mp 75 8799 8893
intro 8894
* 5 192
* 192 5
= 8896 8897
imp 65 8898
all 8899
= 8749 48
ind 65
= 3257 1
= 1 675
refl 48
law 8905
subst 8904 48 0 3981 8906
subst 8903 0 48 8907 8753
mp 8901 8902 8908
* 17 6
= 8910 1
+ 59 5
+ 69 17
= 8913 1
+ 64 5
* 6 17
= 1 8916
spec 62 1 950
spec 61 5 8918
refl 8897
law 8920
subst 8917 8897 8915 8919 8921
= 8913 42
refl 8912
law 8924
subst 8923 59 64 950 8925
subst 8914 8915 8897 8922 8926
mulS 5 1
law 8928
subst 8911 8912 8897 8927 8929
intro 8930
gen 8931
mp 8900 8909 8932
gen 8933
mp 67 8895 8934
intro 8935
* 6 192
+ 8896 192
= 8937 8938
imp 61 8939
all 8940
+ 8749 0
= 7476 8942
ind 61
= 7480 1
= 1 3258
add0 8749
law 8947
refl 8942
law 8949
subst 8946 8942 8749 8948 8950
= 1 3257
refl 8749
law 8953
subst 8952 8749 0 8753 8954
subst 2594 8749 8942 8951 8955
subst 8945 0 8942 8956 7484
mp 8943 8944 8957
* 167 6
= 8959 1
+ 5880 167
= 8961 1
+ 60 6
+ 69 5
+ 8964 167
= 8965 1
+ 60 5
s 8967
+ 8964 17
s 8969
= 8970 1
+ 8912 1
s 8972
+ 8913 5
s 8974
= 8975 1
+ 8912 192
+ 8913 6
= 8978 7916
= 1 8910
refl 8896
law 8981
subst 8980 8896 8912 8929 8982
refl 8977
law 8984
subst 8979 8912 8896 8983 8985
= 1 8978
addS 8912 1
law 8988
subst 8987 8977 8973 8989 8985
subst 8976 8977 8938 8986 8990
= 8970 192
+ 8964 1
+ 250 5
= 8993 8994
+ 5661 1
+ 276 5
= 8996 8997
all 8998
spec 29 59 950
spec 8999 1 9000
spec 8995 5 9001
refl 8968
law 9003
subst 8992 8967 8972 9002 9004
subst 8971 8973 8938 8991 9005
addS 60 5
law 9007
subst 8966 8968 8938 9006 9008
= 8961 7920
subst 9010 58 60 950 7611
subst 8962 8963 8938 9009 9011
mulS 6 1
law 9013
subst 8960 7609 8938 9012 9014
intro 9015
gen 9016
mp 8941 8958 9017
gen 9018
mp 63 8936 9019
intro 9020
* 51 192
= 9022 192
imp 56 9023
all 9024
* 51 0
= 9026 0
ind 56
mul0 51
law 9029
mp 9027 9028 9030
* 51 6
= 9032 1
+ 55 51
+ 2134 51
= 9035 1
+ 55 0
s 9037
+ 2134 0
s 9039
= 9040 1
s 55
s 2134
= 9043 192
refl 9042
law 9045
subst 9044 55 1 950 9046
= 9040 192
add0 55
law 9049
refl 9038
law 9051
subst 9048 9037 55 9050 9052
subst 9041 9042 192 9047 9053
addS 55 0
law 9055
subst 9036 9038 192 9054 9056
mulS 51 1
law 9058
subst 9033 9034 192 9057 9059
intro 9060
gen 9061
mp 9025 9031 9062
mp 57 9021 9063
intro 9064
= 5390 1
+ 8749 1
+ 3257 5
= 9068 1
= 9068 13
refl 9067
law 9071
subst 9070 8749 0 8753 9072
subst 9069 2 1 5663 9073
mulS 1 0
law 9075
subst 9066 9067 1 9074 9076
gen 9077
mp 54 9065 9078
intro 9079
* 0 192
= 9081 0
imp 49 9082
all 9083
* 0 0
= 9085 0
ind 49
mul0 0
law 9088
mp 9086 9087 9089
* 0 6
= 9091 1
+ 48 0
+ 675 0
= 9094 1
add0 48
law 9096
subst 9095 48 0 950 9097
mulS 0 1
law 9099
subst 9092 9093 0 9098 9100
intro 9101
gen 9102
mp 9084 9090 9103
mp 50 9080 9104
intro 9105
= 112 25
imp 9107 3297
= 127 8
imp 9109 3376
all 9110
spec 40 17 950
spec 9111 5 9112
spec 9108 1 9113
= 623 1
spec 14 5 7095
subst 9115 13 8 9116 950
subst 4833 42 8 9117 4198
mp 36 9114 9118
intro 9119
gen 9120
gen 9121
gen 9122
mp 47 9106 9123
intro 9124
+ 17 192
= 9126 7914
imp 9127 37
imp 38 9128
all 9129
= 1782 1773
imp 9131 103
ind 38
subst 8717 1773 1 1789 950
subst 513 1782 1 9134 4947
intro 9135
mp 9132 9133 9136
= 7980 9
inj 25 8
law 9139
+ 111 6
= 9141 1
subst 9142 7914 9 8884 950
= 1 9141
addS 17 1
law 9145
refl 9126
law 9147
subst 9144 9126 7980 9146 9148
subst 7983 9126 9 9143 9149
mp 9138 9140 9150
mp 36 950 9151
intro 9152
intro 9153
gen 9154
mp 9130 9137 9155
gen 9156
gen 9157
mp 41 9125 9158
intro 9159
+ 111 18
= 9161 1
+ 596 5
= 9163 1
+ 4629 1
+ 17 112
= 613 9166
spec 2260 17 2261
spec 9167 1 9168
= 9163 13
refl 19
law 9171
subst 9170 18 4629 4639 9172
subst 9164 9165 31 9169 9173
= 1 9163
+ 596 1
+ 111 25
= 9176 9177
spec 5142 5 5143
spec 9178 1 9179
subst 9175 19 20 9180 9172
subst 9162 19 31 9174 9181
gen 9182
gen 9183
gen 9184
mp 35 9160 9185
intro 9186
+ 17 13
+ 134 17
= 1 9189
spec 5142 1 5143
spec 2259 5 9191
refl 26
law 9193
subst 9190 26 9188 9192 9194
= 9161 112
refl 20
law 9197
subst 9196 8 13 6592 9198
subst 9162 9188 26 9195 9199
subst 9164 20 26 9200 9180
gen 9201
gen 9202
gen 9203
mp 30 9187 9204
intro 9205
+ 18 192
+ 17 7914
= 9207 9208
imp 21 9209
all 9210
+ 8 0
+ 5 1773
= 9212 9213
ind 21
+ 18 0
= 9216 1
= 18 25
= 1 1782
refl 1773
law 9220
subst 9219 1773 1 1789 9221
subst 9218 1 1773 9222 4949
add0 8
law 9224
subst 9217 8 9213 9223 9225
mp 9214 9215 9226
+ 596 6
= 9228 1
s 19
s 9163
= 9231 1
s 20
s 9161
= 9234 1
+ 17 9
+ 111 8837
= 9237 112
= 1 7928
subst 9239 7914 9 8884 7957
refl 9236
law 9241
subst 9238 9 7914 9240 9242
= 1 9237
addS 17 8
law 9245
subst 9244 9236 9233 9246 9242
subst 9235 9236 9208 9243 9247
= 9231 192
refl 9230
law 9250
subst 9249 19 20 950 9251
subst 9232 9233 9208 9248 9252
addS 18 1
law 9254
subst 9229 9230 9208 9253 9255
intro 9256
gen 9257
mp 9211 9227 9258
gen 9259
gen 9260
mp 24 9206 9261
intro 9262
+ 192 5
= 7914 9264
imp 14 9265
all 9266
= 1773 2
ind 14
= 1 6630
refl 2
law 9271
subst 9270 2 1 5663 9272
subst 1783 1 2 9273 1789
mp 9268 9269 9274
= 8837 1
s 13
+ 6 17
= 1 9278
spec 11 1 950
spec 10 5 9280
refl 9264
law 9282
subst 9279 9264 9277 9281 9283
= 8837 192
refl 9
law 9286
subst 9285 8 13 950 9287
subst 9276 9277 9264 9284 9288
subst 7929 9 9264 9289 8884
intro 9290
gen 9291
mp 9267 9275 9292
gen 9293
mp 16 9263 9294
intro 9295
+ 6 192
s 7914
= 9297 9298
imp 10 9299
all 9300
+ 192 0
= 9302 7101
ind 10
+ 6 0
= 9305 1
subst 7869 1 1773 9222 7891
add0 192
law 9308
subst 9306 192 7101 9307 9309
mp 9303 9304 9310
+ 167 6
= 9312 1
s 7
s 7930
= 9315 1
s 9
s 8837
= 9318 192
refl 9317
law 9320
subst 9319 9 7914 9240 9321
= 9315 192
refl 9314
law 9324
subst 9323 7 9 950 9325
subst 9316 9317 9298 9322 9326
addS 6 1
law 9328
subst 9313 9314 9298 9327 9329
intro 9330
gen 9331
mp 9301 9311 9332
gen 9333
mp 12 9296 9334
intro 9335
+ 0 192
= 9337 192
imp 3 9338
all 9339
= 3264 0
ind 3
mp 9341 9342 3266
+ 0 6
= 9344 1
s 2
s 6630
= 9347 192
refl 9346
law 9349
subst 9348 2 1 950 9350
addS 0 1
law 9352
subst 9345 9346 192 9351 9353
intro 9354
gen 9355
mp 9340 9343 9356
mp 4 9336 9357"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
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
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 3 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))) → (((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (n3 + n3))))) → (((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) :=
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
