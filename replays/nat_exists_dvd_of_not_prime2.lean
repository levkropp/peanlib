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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
imp 25 7
s 5
+ 27 3
= 28 12
imp 29 7
all 30
imp 31 7
imp 32 7
imp 10 33
imp 34 7
imp 35 7
imp 16 36
imp 37 7
imp 38 7
all 39
imp 40 7
imp 26 41
imp 10 42
all 43"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
s 51
+ 175 1
= 176 5
imp 177 89
all 178
imp 179 89
= 59 17
imp 181 89
all 182
imp 183 89
= 1 51
imp 185 89
= 1 5
imp 186 187
imp 184 188
all 189
imp 190 89
imp 180 191
imp 192 89
imp 193 89
imp 187 89
imp 195 89
imp 186 196
imp 197 89
imp 198 89
imp 184 199
imp 200 89
imp 201 89
all 202
imp 203 89
imp 194 204
imp 180 205
all 206
= 48 5
imp 208 89
all 209
imp 210 89
imp 211 162
all 212
= 70 5
imp 214 89
all 215
imp 216 89
= 5 0
imp 218 89
imp 163 219
imp 217 220
all 221
all 222
+ 51 1
= 224 5
imp 225 89
all 226
imp 227 89
= 25 69
imp 229 89
all 230
imp 231 89
imp 228 232
all 233
all 234
imp 163 108
imp 217 236
all 237
all 238
hyp
spec 206 1 240
mp 180 241 240
mp 194 242 240
= 59 112
imp 244 89
all 245
imp 246 89
= 7 112
imp 248 89
all 249
imp 250 89
imp 251 89
imp 180 252
imp 253 89
imp 254 89
imp 247 255
imp 256 89
imp 257 89
all 258
imp 259 89
= 7 17
imp 261 89
all 262
imp 263 89
imp 264 89
imp 180 265
imp 266 89
imp 267 89
imp 184 268
imp 269 89
spec 258 1 240
mp 184 240 240
= 51 1
imp 273 89
imp 274 180
imp 228 275
spec 173 51 240
spec 276 1 277
= 0 1
imp 279 89
imp 280 228
imp 97 281
spec 173 0 240
spec 282 1 283
spec 97 1 240
mp 97 284 285
spec 222 1 240
spec 221 5 287
mp 184 288 240
= 0 5
= 224 17
imp 291 89
all 292
imp 293 89
imp 228 280
spec 160 0 240
spec 295 5 296
= 176 17
imp 298 89
all 299
imp 300 89
= 224 175
imp 302 89
all 303
imp 304 89
imp 180 228
imp 305 306
imp 108 228
imp 294 308
all 309
spec 125 51 240
spec 310 175 311
spec 307 5 312
spec 102 51 240
mp 305 313 314
mp 301 315 240
mp 294 297 316
= 1 17
refl 5
law 319
subst 318 5 0 240 320
mp 290 317 321
intro 322
mp 219 289 323
refl 0
law 325
subst 162 0 1 240 326
mp 162 324 327
intro 328
mp 280 286 329
mp 228 278 330
refl 51
law 332
subst 185 51 1 240 333
mp 185 240 334
intro 335
mp 274 331 336
mp 180 240 337
= 8 17
imp 339 89
all 340
imp 341 89
spec 173 1 240
spec 172 5 343
spec 238 1 240
spec 237 5 345
mp 184 346 240
mp 219 347 323
mp 342 344 348
mp 195 349 240
mp 264 338 350
intro 351
mp 267 272 352
intro 353
mp 270 271 354
intro 355
intro 356
mp 195 240 240
intro 358
intro 359
mp 197 240 360
intro 361
dne 362
mp 195 357 363
intro 364
mp 186 240 240
intro 366
intro 367
mp 197 240 368
intro 369
dne 370
mp 186 365 371
intro 372
mp 198 240 240
intro 374
intro 375
mp 200 240 376
intro 377
dne 378
mp 198 373 379
intro 380
intro 272
intro 382
mp 200 240 383
intro 384
dne 385
mp 184 381 386
intro 387
mp 201 388 240
mp 260 240 389
intro 390
gen 391
mp 203 243 392
intro 393
dne 394
intro 395
intro 396
gen 397
intro 398
+ 135 1
= 400 17
imp 401 89
all 402
imp 403 89
= 113 135
imp 405 89
all 406
imp 407 89
= 128 133
imp 409 89
all 410
imp 411 89
= 134 5
imp 413 89
all 414
imp 415 89
= 128 5
imp 417 89
all 418
imp 419 89
imp 416 420
imp 412 421
v n5
+ 423 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 5
imp 429 89
all 430
imp 431 89
imp 108 432
imp 428 433
all 434
spec 125 17 240
spec 435 70 436
spec 422 5 437
* 127 5
= 128 439
imp 440 89
all 441
imp 442 89
imp 228 443
spec 234 17 240
spec 444 1 445
mp 162 240 327
intro 447
mp 280 286 448
mp 228 446 449
mp 408 438 450
= 135 1
imp 452 416
spec 110 70 240
spec 453 5 454
mp 214 455 240
mp 404 451 456
intro 457
= 17 1
* 17 0
mul0 17
law 461
* 112 1
= 135 463
refl 70
law 465
subst 464 1 0 240 466
subst 452 460 0 462 467
= 1 135
subst 469 70 5 240 466
subst 459 70 0 468 470
mp 218 240 471
intro 472
mp 163 458 473
mp 117 240 474
intro 475
gen 476
mp 216 240 477
intro 478
dne 479
intro 480
intro 481
gen 482
gen 483
mp 239 399 484
intro 485
* 17 51
+ 487 1
= 488 69
imp 489 89
all 490
imp 491 89
= 25 487
imp 493 89
all 494
imp 495 89
* 112 51
= 113 497
imp 498 89
all 499
imp 500 89
+ 497 1
= 502 5
imp 503 89
all 504
imp 505 89
imp 506 121
imp 501 507
= 128 17
imp 509 89
all 510
imp 511 89
imp 108 420
imp 512 513
all 514
* 5 51
spec 125 5 240
spec 515 516 517
spec 508 59 518
= 5 516
imp 459 121
spec 110 5 240
spec 521 516 522
= 1 487
spec 53 5 240
refl 516
law 526
subst 524 516 5 525 527
mp 520 523 528
mp 496 519 529
= 25 17
imp 531 89
all 532
imp 533 89
= 113 112
imp 535 89
all 536
imp 537 89
= 502 135
imp 539 89
all 540
imp 541 89
imp 228 542
imp 538 543
= 128 127
imp 545 89
all 546
imp 547 89
= 134 439
imp 549 89
all 550
imp 551 89
imp 108 552
imp 548 553
all 554
= 424 112
imp 556 89
all 557
imp 558 89
* 423 17
+ 560 1
= 561 135
imp 562 89
all 563
imp 564 89
imp 108 565
imp 559 566
all 567
all 568
spec 144 5 240
spec 569 5 570
spec 555 51 571
spec 544 1 572
spec 92 5 240
mp 534 573 574
mp 228 575 240
mp 492 530 576
intro 577
gen 578
gen 579
mp 235 486 580
intro 581
spec 212 1 240
subst 184 5 0 240 240
mp 211 583 584
mp 162 240 585
intro 586
intro 587
intro 588
gen 589
gen 590
mp 223 582 591
intro 592
spec 49 1 240
* 0 5
= 1 595
refl 48
law 597
subst 596 48 5 240 598
subst 459 48 0 594 599
mp 218 240 600
intro 601
gen 602
mp 210 240 603
intro 604
dne 605
intro 606
gen 607
mp 213 593 608
intro 609
mp 180 240 240
imp 318 89
imp 612 89
imp 186 613
imp 614 89
imp 615 89
imp 247 616
imp 617 89
imp 618 89
all 619
imp 620 89
spec 619 1 240
mp 195 366 240
intro 623
mp 198 272 624
intro 625
mp 201 622 626
intro 627
mp 621 240 628
intro 629
dne 630
intro 631
intro 632
gen 633
mp 190 611 634
intro 635
mp 193 240 636
intro 637
dne 638
intro 639
intro 640
gen 641
mp 207 610 642
intro 643
s 112
+ 645 1
= 646 17
imp 647 89
all 648
imp 649 89
spec 169 1 240
mp 163 651 240
s 127
+ 653 1
= 654 112
imp 655 89
all 656
imp 657 89
spec 656 1 240
+ 653 5
= 660 1
+ 112 5
= 1 112
+ 127 17
= 1 664
refl 662
law 666
subst 665 662 17 240 667
refl 17
law 669
subst 663 17 662 668 670
= 660 128
subst 318 5 164 240 320
+ 1 112
+ 51 674
+ 112 164
+ 127 6
= 1 677
= 677 1
+ 112 224
+ 51 5
+ 127 681
= 682 1
+ 51 113
+ 127 5
+ 51 685
= 686 224
+ 1 127
= 128 688
spec 15 112 240
spec 689 1 690
refl 684
law 692
subst 687 113 674 691 693
+ 127 224
+ 51 128
= 695 696
+ 423 8
+ 5 424
= 698 699
all 700
spec 34 112 240
spec 701 51 702
spec 697 1 703
subst 683 684 675 694 704
= 677 128
= 6 1
+ 1 51
spec 15 1 240
spec 14 51 709
+ 5 51
= 1 711
= 711 1
+ 1 0
s 714
+ 5 0
s 716
= 717 164
add0 1
law 719
refl 715
law 721
subst 718 714 1 720 722
addS 1 0
law 724
subst 713 715 164 723 725
refl 708
law 727
subst 712 708 164 726 728
subst 707 708 224 710 729
refl 676
law 731
subst 706 164 224 730 732
subst 679 680 675 705 733
subst 678 676 675 734 732
+ 51 112
+ 736 1
+ 51 127
+ 738 5
= 739 1
+ 738 1
= 741 696
+ 681 1
+ 51 8
= 743 744
all 745
spec 23 51 240
spec 746 112 747
spec 742 1 748
subst 740 684 675 694 749
= 660 13
= 653 1
+ 112 51
spec 689 51 690
+ 127 51
= 1 755
= 755 1
+ 112 0
s 758
+ 127 0
s 760
= 761 164
add0 112
law 763
refl 759
law 765
subst 762 758 112 764 766
addS 112 0
law 768
subst 757 759 645 767 769
refl 753
law 771
subst 756 753 645 770 772
subst 752 753 736 754 773
refl 646
law 775
subst 751 645 736 774 776
subst 661 737 675 750 777
subst 661 675 676 735 778
subst 672 164 5 673 779
subst 661 662 17 671 780
mp 647 659 781
intro 782
mp 658 240 783
intro 784
gen 785
mp 167 652 786
intro 787
dne 788
mp 650 240 789
intro 790
= 112 1
= 112 113
refl 1
law 794
subst 187 1 0 240 795
= 1 758
+ 17 0
add0 17
law 799
refl 798
law 801
subst 797 798 17 800 802
subst 793 0 1 796 803
subst 792 25 5 240 804
mp 37 240 805
intro 806
dne 807
mp 650 240 808
intro 809
mp 163 791 810
intro 811
dne 812
mp 650 240 813
intro 814
gen 815
mp 107 240 816
intro 817
dne 818
intro 819
intro 820
gen 821
gen 822
mp 174 644 823
intro 824
= 164 0
imp 826 89
= 6 164
imp 828 89
all 829
imp 830 89
imp 827 831
imp 169 832
all 833
= 0 0
imp 835 89
= 0 164
imp 837 89
all 838
imp 839 89
imp 836 840
ind 169
mp 835 240 326
intro 843
dne 844
intro 845
mp 841 842 846
= 164 164
spec 829 1 240
refl 164
law 850
mp 848 849 851
intro 852
intro 853
intro 854
gen 855
mp 834 847 856
mp 170 825 857
intro 858
= 153 17
imp 860 89
all 861
imp 862 89
spec 150 5 240
= 646 5
imp 865 89
all 866
imp 867 89
imp 108 868
imp 650 869
= 654 17
imp 871 89
all 872
imp 873 89
= 654 5
imp 875 89
all 876
imp 877 89
imp 108 878
imp 874 879
all 880
spec 125 6 240
spec 881 1 882
spec 870 5 883
mp 157 884 240
spec 110 1 240
spec 109 5 886
subst 318 5 1 240 320
mp 187 887 888
mp 342 885 889
mp 863 864 890
intro 891
intro 892
gen 893
gen 894
mp 161 859 895
intro 896
nz 1
law 898
+ 5 164
= 900 716
+ 1 6
= 902 714
= 6 0
imp 903 904
+ 1 152
= 906 13
= 152 5
imp 907 908
all 909
spec 46 164 240
spec 910 0 911
spec 905 5 912
+ 17 6
= 914 1
+ 152 5
= 916 1
= 1 798
add0 5
law 919
refl 716
law 921
subst 918 716 5 920 922
subst 917 5 716 923 240
+ 51 13
= 1 916
+ 51 17
+ 927 5
= 928 1
+ 51 18
= 930 224
= 25 42
spec 15 5 240
spec 932 1 933
refl 744
law 935
subst 931 8 13 934 936
+ 927 1
+ 51 25
= 938 939
spec 746 5 747
spec 940 1 941
subst 929 744 925 937 942
= 916 13
= 152 1
spec 932 51 933
+ 17 51
= 1 947
= 947 1
s 798
= 950 164
refl 717
law 952
subst 951 716 5 920 953
addS 5 0
law 955
subst 949 717 6 954 956
refl 711
law 958
subst 948 711 6 957 959
subst 945 711 681 946 960
refl 7
law 962
subst 944 6 681 961 963
subst 917 743 925 943 964
subst 926 7 925 965 963
+ 5 224
+ 17 681
= 968 1
+ 17 224
= 970 939
+ 112 8
+ 5 113
= 972 973
all 974
spec 34 5 240
spec 975 51 976
spec 971 1 977
subst 969 744 925 937 978
= 914 25
refl 900
law 981
subst 980 164 224 730 982
subst 915 967 925 979 983
subst 915 925 7 966 984
subst 915 7 716 924 985
mp 901 913 986
mp 826 899 987
mp 89 240 988
intro 989
gen 990
mp 148 240 991
intro 992
dne 993
intro 994
gen 995
mp 151 897 996
intro 997
* 423 112
+ 999 1
= 1000 133
imp 1001 89
all 1002
imp 1003 89
v n6
* 1005 127
+ 1006 1
= 1007 999
imp 1008 89
all 1009
imp 1010 89
* 5 112
* 127 1
+ 1012 1013
+ 999 1014
= 1015 133
spec 1009 1014 240
* 17 127
+ 1018 64
+ 1006 1019
* 1 112
= 1020 1021
+ 423 5
= 1 423
+ 1005 17
= 1 1025
refl 1023
law 1027
subst 1026 1023 127 240 1028
refl 127
law 1030
subst 1024 127 1023 1029 1031
* 1025 5
+ 1018 1033
+ 1006 1034
* 1025 1
= 1035 1036
= 1 685
refl 113
law 1039
subst 1038 113 17 240 1040
subst 663 17 113 1041 670
= 1035 1
* 1 423
* 112 423
+ 1012 1045
+ 1044 1046
+ 64 1047
* 1023 113
* 1025 685
= 1 1050
= 1050 1
+ 5 423
* 1053 674
+ 17 1005
+ 5 127
* 1055 1056
= 1057 1
+ 64 1012
+ 1044 1045
+ 1059 1060
* 5 17
+ 1062 1018
* 5 1005
* 127 1005
+ 1064 1065
+ 1063 1066
= 1067 1
+ 1012 1060
+ 64 1069
+ 1018 1066
+ 1062 1071
+ 1062 1
= 1072 1073
+ 1064 1
+ 1018 1075
+ 1018 1
+ 1064 1077
= 1076 1078
+ 1045 8
+ 1045 1
+ 5 1081
= 1080 1082
all 1083
spec 34 1012 240
spec 1084 1044 1085
spec 1079 1045 1086
refl 1070
law 1088
subst 1074 1069 1047 1087 1089
+ 1063 1
+ 1062 1077
= 1091 1092
* 17 112
+ 1094 5
+ 1095 1
+ 1094 8
= 1096 1097
all 1098
spec 23 64 240
spec 1099 1012 1100
spec 1093 1060 1101
subst 1068 1070 1048 1090 1102
* 5 674
* 423 674
+ 1104 1105
* 17 1056
* 1005 1056
+ 1107 1108
= 1109 1
+ 1059 1105
+ 1063 1108
= 1112 1091
= 1108 1
* 423 1
+ 1115 999
* 1005 5
+ 1117 1006
= 1118 1
+ 1044 999
+ 1064 1006
= 1121 1075
* 1005 1
* 1 1005
= 1123 1124
spec 66 423 240
spec 1125 112 1126
refl 1120
law 1128
subst 1122 999 1045 1127 1129
+ 1 1006
= 1118 1131
spec 1125 1 1126
refl 1116
law 1134
subst 1132 1115 1044 1133 1135
subst 1119 1120 1060 1130 1136
* 1005 8
+ 1117 1123
= 1138 1139
v n7
* 1141 8
* 1141 5
* 1141 1
+ 1143 1144
= 1142 1145
all 1146
spec 74 423 240
spec 1147 1 1148
spec 1140 112 1149
subst 1114 1116 1060 1137 1150
refl 1111
law 1152
subst 1113 1105 1060 1151 1153
+ 1 1108
= 1109 1155
= 1107 1
+ 59 1012
+ 69 1018
+ 1 1018
= 1159 1160
* 1 17
= 70 1162
spec 66 5 240
spec 1163 1 1164
refl 1158
law 1166
subst 1161 59 64 1165 1167
* 112 8
+ 135 463
= 1169 1170
all 1171
spec 74 5 240
spec 1172 1 1173
spec 72 112 1174
subst 1157 1158 1059 1168 1175
refl 1106
law 1177
subst 1156 1104 1059 1176 1178
subst 1110 1111 1061 1154 1179
* 1055 1
+ 70 1123
= 1181 1182
* 662 1
+ 463 59
= 1184 1185
all 1186
spec 80 5 240
spec 1187 423 1188
spec 1183 674 1189
subst 1058 1106 1061 1180 1190
subst 1058 1061 1048 1103 1191
* 1053 113
* 1055 685
= 1194 1181
refl 1193
law 1196
subst 1195 113 674 691 1197
* 1 685
= 1050 1199
+ 1005 1
+ 1 1005
= 1201 1202
spec 15 423 240
spec 1203 5 1204
refl 1049
law 1206
subst 1200 1023 1053 1205 1207
subst 1052 1193 1054 1198 1208
subst 1052 1054 1048 1192 1209
subst 1051 1049 1048 1210 1207
+ 1044 1012
+ 64 1212
+ 1045 1213
+ 1064 1018
+ 1062 1215
+ 1065 1216
= 1217 1
+ 1045 1212
+ 64 1219
+ 1065 1215
+ 1062 1221
= 1222 1073
= 1221 1
+ 1045 1012
+ 1044 1225
+ 1065 1018
+ 1064 1227
= 1228 1075
+ 1065 1
+ 1 1065
= 1230 1231
spec 15 1045 240
spec 1232 1012 1233
refl 1226
law 1235
subst 1229 1225 1046 1234 1236
+ 1065 1075
+ 1064 1230
= 1238 1239
* 423 1141
+ 1241 8
+ 1241 1
+ 5 1243
= 1242 1244
all 1245
spec 34 1045 240
spec 1246 1044 1247
spec 1240 1012 1248
subst 1224 1226 1047 1237 1249
refl 1220
law 1251
subst 1223 1219 1047 1250 1252
+ 1065 1073
+ 1062 1230
= 1254 1255
spec 1246 64 1247
spec 1256 1212 1257
subst 1218 1220 1048 1253 1258
* 1023 1
+ 1012 1260
+ 1045 1261
+ 1065 1034
= 1263 1230
= 1034 1
+ 64 1044
+ 1012 1266
+ 1062 1064
+ 1018 1268
= 1269 1
+ 1012 1044
+ 64 1271
+ 1018 1064
+ 1062 1273
= 1274 1073
= 1077 1160
spec 15 1012 240
spec 1276 1044 1277
refl 1272
law 1279
subst 1275 1271 1212 1278 1280
+ 1018 1073
= 1282 1092
spec 1084 64 1085
spec 1283 1044 1284
subst 1270 1272 1213 1281 1285
= 1034 1077
= 1033 1
* 1053 1
* 1055 5
= 1290 1
+ 59 1115
+ 69 1117
= 1293 1
+ 64 1115
+ 1062 1117
= 1296 1073
refl 1295
law 1298
subst 1297 1115 1044 1133 1299
+ 1 1117
= 1293 1301
refl 1292
law 1303
subst 1302 59 64 1165 1304
subst 1294 1295 1266 1300 1305
spec 1183 1 1189
subst 1291 1292 1266 1306 1307
= 1033 64
refl 1260
law 1310
subst 1309 1023 1053 1205 1311
subst 1288 1289 1266 1308 1312
refl 1261
law 1314
subst 1287 1260 1266 1313 1315
subst 1265 1267 1213 1286 1316
refl 1262
law 1318
subst 1264 1261 1213 1317 1319
+ 1 1034
= 1035 1321
+ 999 1261
refl 1323
law 1324
subst 1322 999 1045 1127 1325
subst 1043 1262 1214 1320 1326
subst 1043 1214 1048 1259 1327
subst 1043 1048 1049 1211 1328
subst 1037 113 17 1042 1329
subst 1022 1023 127 1032 1330
mp 1016 1017 1331
intro 1332
mp 1011 240 1333
intro 1334
gen 1335
mp 116 240 1336
intro 1337
dne 1338
mp 1004 240 1339
intro 1340
gen 1341
mp 131 240 1342
intro 1343
dne 1344
intro 1345
intro 1346
gen 1347
gen 1348
gen 1349
gen 1350
mp 145 998 1351
intro 1352
+ 127 8
= 1354 17
spec 557 8 240
+ 423 18
= 1357 1
= 1357 13
= 1 127
+ 423 17
= 1 1361
refl 685
law 1363
subst 1362 685 112 240 1364
refl 112
law 1366
subst 1360 112 685 1365 1367
+ 1 1056
+ 685 1
+ 1361 5
= 1 1371
= 1371 1
+ 1056 1
+ 17 423
+ 1375 5
= 1376 1
+ 5 688
spec 975 1 976
spec 32 127 1379
+ 5 128
+ 17 1023
= 1382 25
+ 1 423
= 424 1384
spec 15 127 240
spec 1385 1 1386
refl 1381
law 1388
subst 1383 128 688 1387 1389
+ 1375 1
+ 17 424
= 1391 1392
+ 662 1
= 1394 972
all 1395
spec 23 5 240
spec 1396 127 1397
spec 1393 1 1398
subst 1377 1381 1378 1390 1399
subst 1377 1378 1369 1380 1400
= 1371 13
spec 1385 5 1386
refl 1370
law 1404
subst 1402 685 1056 1403 1405
subst 1373 1374 1369 1401 1406
subst 1372 1370 1369 1407 1405
+ 127 13
+ 5 17
+ 423 1410
= 1411 1
+ 1 685
+ 5 1361
= 1414 8
refl 1413
law 1416
subst 1415 685 1056 1403 1417
+ 1005 8
+ 5 1201
= 1419 1420
all 1421
spec 34 127 240
spec 1422 1 1423
spec 700 5 1424
subst 1412 1413 1369 1418 1425
= 1357 424
refl 1354
law 1428
subst 1427 8 13 934 1429
subst 1358 1409 1369 1426 1430
subst 1358 1369 1370 1408 1431
subst 1359 685 112 1368 1432
subst 1358 113 17 1042 1433
mp 1355 1356 1434
intro 1435
mp 559 240 1436
intro 1437
gen 1438
mp 116 240 1439
intro 1440
dne 1441
mp 512 240 1442
intro 1443
gen 1444
mp 116 240 1445
intro 1446
dne 1447
intro 1448
intro 1449
gen 1450
gen 1451
gen 1452
mp 126 1353 1453
intro 1454
= 716 1
spec 106 0 240
= 798 1
subst 1458 5 1 240 920
mp 1456 1457 1459
intro 1460
intro 1461
gen 1462
gen 1463
mp 111 1455 1464
intro 1465
= 708 164
spec 100 51 240
= 1 6
subst 1469 164 224 730 851
subst 713 224 164 1470 710
mp 1467 1468 1471
intro 1472
gen 1473
mp 103 1466 1474
intro 1475
spec 95 1 240
spec 3 1 240
mp 3 1477 1478
intro 1479
gen 1480
mp 98 1476 1481
intro 1482
= 714 1
spec 90 0 240
mp 1484 1485 720
intro 1486
gen 1487
mp 93 1483 1488
intro 1489
* 69 164
* 5 164
* 17 1492
= 1491 1493
imp 84 1494
all 1495
* 59 0
* 1 0
* 5 1498
= 1497 1499
ind 84
* 69 0
= 1502 1
* 5 0
= 460 70
= 1 1504
mul0 1
law 1507
refl 1498
law 1509
subst 1506 1498 0 1508 1510
refl 1504
law 1512
subst 1505 0 1498 1511 1513
= 1 460
mul0 5
law 1516
subst 1515 1504 0 1517 1513
subst 279 1504 1499 1514 1518
mul0 59
law 1520
subst 1503 0 1499 1519 1521
mp 1500 1501 1522
* 112 17
* 1524 6
= 1525 1
+ 82 69
* 1524 5
+ 1528 1524
= 1529 1
+ 83 69
* 112 69
+ 1532 1524
= 1533 1
+ 59 5
* 17 1535
+ 69 17
* 112 1537
= 1538 463
* 17 6
= 1 1540
mulS 5 1
law 1542
refl 1492
law 1544
subst 1541 1492 1535 1543 1545
refl 1536
law 1547
subst 1539 1535 1492 1546 1548
= 1 1538
+ 69 1
* 112 1551
+ 1532 463
= 1552 1553
* 127 8
+ 439 1013
= 1555 1556
all 1557
spec 74 17 240
spec 1558 59 1559
spec 1554 5 1560
subst 1550 1536 1531 1561 1548
subst 1534 1536 1493 1549 1562
+ 1 1524
= 1529 1564
refl 1527
law 1566
subst 1565 82 83 240 1567
subst 1530 1531 1493 1563 1568
mulS 69 1
law 1570
subst 1526 1527 1493 1569 1571
intro 1572
gen 1573
mp 1496 1523 1574
gen 1575
gen 1576
mp 87 1490 1577
intro 1578
+ 112 17
* 1580 5
= 1581 1
* 1 18
* 5 1580
= 1584 1
+ 1162 64
+ 1012 1062
= 1587 1
+ 70 64
+ 135 1062
= 1590 400
spec 66 1 240
spec 65 5 1592
refl 1589
law 1594
subst 1591 64 59 1593 1595
+ 1 1062
= 1587 1597
spec 65 17 1592
refl 1586
law 1600
subst 1598 1162 70 1599 1601
subst 1588 1589 77 1596 1602
* 5 113
+ 1012 59
= 1604 1605
spec 74 1 240
spec 73 17 1607
spec 1606 5 1608
subst 1585 1586 77 1603 1609
* 1580 1
* 1 1580
= 1611 1612
spec 66 18 240
spec 1613 1 1614
subst 1582 1583 77 1610 1615
gen 1616
gen 1617
gen 1618
mp 81 1579 1619
intro 1620
* 17 900
* 17 164
+ 69 1623
= 1622 1624
imp 72 1625
all 1626
* 5 714
+ 59 1504
= 1628 1629
ind 72
* 17 716
= 1632 1
= 69 1
+ 59 0
+ 69 0
= 1636 1551
refl 1635
law 1638
subst 1637 0 1504 1518 1639
= 1 1636
add0 59
law 1642
subst 1641 1635 59 1643 1639
subst 1634 1635 1629 1640 1644
= 1632 70
refl 1628
law 1647
subst 1646 714 1 720 1648
subst 1633 59 1629 1645 1649
mp 1630 1631 1650
* 112 914
= 1652 1
* 17 9
s 18
* 112 1655
= 1656 1
+ 68 17
* 112 18
+ 1659 112
= 1660 1
+ 71 17
+ 1524 135
+ 1663 112
= 1664 1
+ 70 17
+ 69 1666
+ 135 112
+ 1524 1668
+ 1524 1
= 1669 1670
* 112 6
= 1 1672
mulS 17 1
law 1674
refl 1623
law 1676
subst 1673 1623 1666 1675 1677
refl 1667
law 1679
subst 1671 1666 1623 1678 1680
+ 1663 1
+ 1524 400
= 1682 1683
* 127 112
+ 1685 5
+ 1686 1
+ 1685 8
= 1687 1688
all 1689
spec 23 69 240
spec 1690 70 1691
spec 1684 17 1692
subst 1665 1667 1624 1681 1693
= 1660 674
refl 1658
law 1696
subst 1695 68 71 240 1697
subst 1661 1662 1624 1694 1698
mulS 17 8
law 1700
subst 1657 1658 1624 1699 1701
= 1652 463
addS 5 1
law 1704
refl 1622
law 1706
subst 1703 900 9 1705 1707
subst 1653 1654 1624 1702 1708
intro 1709
gen 1710
mp 1627 1651 1711
gen 1712
gen 1713
mp 75 1621 1714
intro 1715
* 164 5
= 1492 1717
imp 65 1718
all 1719
= 1498 48
ind 65
= 1504 1
subst 596 48 0 594 598
subst 1723 0 48 1724 1508
mp 1721 1722 1725
= 1540 1
= 1537 1
+ 64 5
* 6 17
= 1 1730
spec 62 1 240
spec 61 5 1732
refl 1717
law 1734
subst 1731 1717 1729 1733 1735
= 1537 42
refl 1535
law 1738
subst 1737 59 64 240 1739
subst 1728 1729 1717 1736 1740
subst 1727 1535 1717 1741 1543
intro 1742
gen 1743
mp 1720 1726 1744
gen 1745
mp 67 1716 1746
intro 1747
* 6 164
+ 1492 164
= 1749 1750
imp 61 1751
all 1752
* 164 0
+ 1498 0
= 1754 1755
ind 61
* 6 0
= 1758 1
+ 1504 0
= 1 1760
add0 1498
law 1762
refl 1755
law 1764
subst 1761 1755 1498 1763 1765
subst 279 1498 1755 1766 1511
mul0 164
law 1768
subst 1759 0 1755 1767 1769
mp 1756 1757 1770
* 152 6
= 1772 1
+ 58 6
* 152 5
+ 1775 152
= 1776 1
+ 60 6
+ 69 5
+ 1779 152
= 1780 1
+ 60 5
s 1782
+ 1779 17
s 1784
= 1785 1
+ 1535 1
s 1787
+ 1537 5
s 1789
= 1790 1
+ 1535 164
+ 1537 6
= 1793 902
refl 1792
law 1795
subst 1794 1535 1492 1546 1796
= 1 1793
addS 1535 1
law 1799
subst 1798 1792 1788 1800 1796
subst 1791 1792 1750 1797 1801
= 1785 164
+ 1779 1
+ 1551 5
= 1804 1805
+ 1524 5
+ 1807 1
+ 1670 5
= 1808 1809
all 1810
spec 29 59 240
spec 1811 1 1812
spec 1806 5 1813
refl 1783
law 1815
subst 1803 1782 1787 1814 1816
subst 1786 1788 1750 1802 1817
addS 60 5
law 1819
subst 1781 1783 1750 1818 1820
= 1776 906
refl 1774
law 1823
subst 1822 58 60 240 1824
subst 1777 1778 1750 1821 1825
mulS 6 1
law 1827
subst 1773 1774 1750 1826 1828
intro 1829
gen 1830
mp 1753 1771 1831
gen 1832
mp 63 1748 1833
intro 1834
* 51 164
= 1836 164
imp 56 1837
all 1838
* 51 0
= 1840 0
ind 56
mul0 51
law 1843
mp 1841 1842 1844
* 51 6
= 1846 1
+ 55 51
* 51 5
+ 1849 51
= 1850 1
+ 55 0
s 1852
+ 1849 0
s 1854
= 1855 1
s 55
s 1849
= 1858 164
refl 1857
law 1860
subst 1859 55 1 240 1861
= 1855 164
add0 55
law 1864
refl 1853
law 1866
subst 1863 1852 55 1865 1867
subst 1856 1857 164 1862 1868
addS 55 0
law 1870
subst 1851 1853 164 1869 1871
mulS 51 1
law 1873
subst 1847 1848 164 1872 1874
intro 1875
gen 1876
mp 1839 1845 1877
mp 57 1835 1878
intro 1879
= 516 1
+ 1498 1
+ 1504 5
= 1883 1
= 1883 13
refl 1882
law 1886
subst 1885 1498 0 1508 1887
subst 1884 2 1 1478 1888
mulS 1 0
law 1890
subst 1881 1882 1 1889 1891
gen 1892
mp 54 1880 1893
intro 1894
* 0 164
= 1896 0
imp 49 1897
all 1898
* 0 0
= 1900 0
ind 49
mul0 0
law 1903
mp 1901 1902 1904
* 0 6
= 1906 1
+ 48 0
+ 595 0
= 1909 1
add0 48
law 1911
subst 1910 48 0 240 1912
mulS 0 1
law 1914
subst 1907 1908 0 1913 1915
intro 1916
gen 1917
mp 1899 1905 1918
mp 50 1895 1919
intro 1920
= 113 25
= 112 17
imp 1922 1923
= 128 8
= 127 5
imp 1925 1926
all 1927
spec 40 17 240
spec 1928 5 1929
spec 1924 1 1930
= 662 1
+ 5 112
= 1933 1
spec 14 5 709
subst 1934 13 8 1935 240
= 113 674
spec 15 17 240
spec 1937 1 1938
subst 1932 42 8 1936 1939
mp 36 1931 1940
intro 1941
gen 1942
gen 1943
gen 1944
mp 47 1921 1945
intro 1946
+ 17 164
= 1948 900
imp 1949 37
imp 38 1950
all 1951
= 716 714
imp 1953 104
ind 38
subst 1458 714 1 720 240
subst 459 716 1 1956 923
intro 1957
mp 1954 1955 1958
s 25
= 1960 9
inj 25 8
law 1962
s 662
= 1964 1
+ 112 6
= 1966 1
subst 1967 900 9 1705 240
= 1 1966
addS 17 1
law 1970
refl 1948
law 1972
subst 1969 1948 1960 1971 1973
subst 1965 1948 9 1968 1974
mp 1961 1963 1975
mp 36 240 1976
intro 1977
intro 1978
gen 1979
mp 1952 1959 1980
gen 1981
gen 1982
mp 41 1947 1983
intro 1984
+ 112 18
= 1986 1
+ 1580 5
= 1988 1
+ 1410 1
+ 17 112
+ 1991 1
+ 17 113
= 1992 1993
spec 1396 17 1397
spec 1994 1 1995
= 1988 13
spec 1937 5 1938
refl 19
law 1999
subst 1997 18 1410 1998 2000
subst 1989 1990 31 1996 2001
= 1 1988
+ 1580 1
+ 112 25
= 2004 2005
= 1370 1354
all 2007
spec 23 17 240
spec 2008 5 2009
spec 2006 1 2010
subst 2003 19 20 2011 2000
subst 1987 19 31 2002 2012
gen 2013
gen 2014
gen 2015
mp 35 1985 2016
intro 2017
+ 17 13
+ 662 17
= 1 2020
spec 2008 1 2009
spec 1395 5 2022
refl 26
law 2024
subst 2021 26 2019 2023 2025
= 1986 113
refl 20
law 2028
subst 2027 8 13 934 2029
subst 1987 2019 26 2026 2030
subst 1989 20 26 2031 2011
gen 2032
gen 2033
gen 2034
mp 30 2018 2035
intro 2036
+ 18 164
+ 17 900
= 2038 2039
imp 21 2040
all 2041
+ 8 0
+ 5 714
= 2043 2044
ind 21
+ 18 0
= 2047 1
= 18 25
= 1 716
refl 714
law 2051
subst 2050 714 1 720 2052
refl 8
law 2054
subst 2049 1 714 2053 2055
add0 8
law 2057
subst 2048 8 2044 2056 2058
mp 2045 2046 2059
+ 1580 6
= 2061 1
s 19
s 1988
= 2064 1
s 20
s 1986
= 2067 1
+ 17 9
+ 112 1655
= 2070 113
= 1 914
subst 2072 900 9 1705 982
refl 2069
law 2074
subst 2071 9 900 2073 2075
= 1 2070
addS 17 8
law 2078
subst 2077 2069 2066 2079 2075
subst 2068 2069 2039 2076 2080
= 2064 164
refl 2063
law 2083
subst 2082 19 20 240 2084
subst 2065 2066 2039 2081 2085
addS 18 1
law 2087
subst 2062 2063 2039 2086 2088
intro 2089
gen 2090
mp 2042 2060 2091
gen 2092
gen 2093
mp 24 2037 2094
intro 2095
+ 164 5
= 900 2097
imp 14 2098
all 2099
= 714 2
ind 14
+ 0 5
= 1 2103
refl 2
law 2105
subst 2104 2 1 1478 2106
subst 1456 1 2 2107 720
mp 2101 2102 2108
= 1655 1
s 13
+ 6 17
= 1 2112
spec 11 1 240
spec 10 5 2114
refl 2097
law 2116
subst 2113 2097 2111 2115 2117
= 1655 164
refl 9
law 2120
subst 2119 8 13 240 2121
subst 2110 2111 2097 2118 2122
subst 915 9 2097 2123 1705
intro 2124
gen 2125
mp 2100 2109 2126
gen 2127
mp 16 2096 2128
intro 2129
+ 6 164
s 900
= 2131 2132
imp 10 2133
all 2134
+ 164 0
= 2136 715
ind 10
+ 6 0
= 2139 1
subst 828 1 714 2053 851
add0 164
law 2142
subst 2140 164 715 2141 2143
mp 2137 2138 2144
+ 152 6
= 2146 1
s 7
s 916
= 2149 1
s 9
s 1655
= 2152 164
refl 2151
law 2154
subst 2153 9 900 2073 2155
= 2149 164
refl 2148
law 2158
subst 2157 7 9 240 2159
subst 2150 2151 2132 2156 2160
addS 6 1
law 2162
subst 2147 2148 2132 2161 2163
intro 2164
gen 2165
mp 2135 2145 2166
gen 2167
mp 12 2130 2168
intro 2169
+ 0 164
= 2171 164
imp 3 2172
all 2173
+ 0 0
= 2175 0
ind 3
add0 0
law 2178
mp 2176 2177 2179
+ 0 6
= 2181 1
s 2
s 2103
= 2184 164
refl 2183
law 2186
subst 2185 2 1 240 2187
addS 0 1
law 2189
subst 2182 2183 164 2188 2190
intro 2191
gen 2192
mp 2174 2180 2193
mp 4 2170 2194"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → False) → (∃ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))))) :=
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
