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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
= 12 3
imp 13 5
all 14
imp 15 5
* 3 1
= 17 0
imp 18 5
all 19
imp 20 5
= 1 10
imp 22 5
= 1 3
imp 23 24
imp 21 25
all 26
imp 27 5
imp 16 28
imp 29 5
imp 30 5
imp 8 31
imp 32 5
imp 33 5
all 34
imp 35 5
all 36"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 184 0
imp 248 89
all 249
imp 250 89
* 183 127
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 142 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 183 5
s 267
+ 268 1
s 183
* 270 127
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 142 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 127 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 188 123
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 127
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 136 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 127
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 142
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 212
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 127 17
* 419 59
* 163 70
= 420 421
all 422
all 423
all 424
all 425
= 302 142
imp 427 89
all 428
imp 429 89
= 8 142
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 127
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 183 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 127
imp 484 89
all 485
imp 486 89
imp 219 487
imp 315 488
all 489
= 7 127
imp 491 89
all 492
imp 493 89
* 6 142
s 495
* 496 1
* 369 142
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 184 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 127
imp 561 89
all 562
imp 563 89
= 59 142
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 184 435
imp 579 89
all 580
imp 581 89
v n6
* 183 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 127 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 215 450
all 629
all 630
s 142
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 127
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 219
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 184 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 142
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 142
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 119
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 119
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 143 5
imp 703 89
all 704
imp 705 89
* 183 142
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 127 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 127
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 184 583
imp 751 89
all 752
imp 753 89
* 183 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 183 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 184 127
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 184 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 127
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 232 5
imp 890 89
all 891
imp 892 89
= 1 51
imp 894 89
= 1 5
imp 895 896
imp 354 897
all 898
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 896 89
imp 904 89
imp 895 905
imp 906 89
imp 907 89
imp 354 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 903 913
imp 893 914
all 915
= 48 5
imp 917 89
all 918
imp 919 89
imp 920 206
all 921
= 70 5
imp 923 89
all 924
imp 925 89
= 5 0
imp 927 89
imp 207 928
imp 926 929
all 930
all 931
imp 207 123
imp 926 933
all 934
all 935
imp 450 89
imp 893 937
imp 938 89
imp 939 89
imp 354 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 903 945
imp 893 946
all 947
= 324 5
imp 949 89
all 950
imp 951 89
imp 926 952
imp 328 953
all 954
all 955
all 956
* 0 0
+ 958 1
= 959 0
imp 960 89
all 961
imp 962 89
* 51 51
= 302 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
imp 201 89
imp 972 219
all 973
all 974
s 410
+ 976 1
* 6 6
= 977 978
imp 979 89
all 980
imp 981 89
all 982
+ 410 1
= 984 410
imp 985 89
all 986
imp 987 89
imp 982 89
imp 988 989
imp 990 89
all 991
= 984 17
imp 993 89
all 994
imp 995 89
= 184 978
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 996 1001
imp 1002 89
= 984 369
imp 1004 89
all 1005
imp 1006 89
s 369
+ 1008 1
= 1009 978
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1003 1019
all 1020
all 1021
imp 1003 89
all 1023
imp 1024 89
all 1025
= 5 51
imp 1027 89
imp 202 903
imp 1028 1029
imp 926 1030
all 1031
all 1032
= 232 17
imp 1034 89
all 1035
imp 1036 89
imp 201 903
imp 1037 1038
imp 926 1039
all 1040
all 1041
= 633 127
imp 1043 89
all 1044
imp 1045 89
s 161
+ 1047 1
= 1048 163
imp 1049 89
all 1050
imp 1051 89
imp 123 1052
imp 311 1053
imp 1046 1054
all 1055
all 1056
all 1057
all 1058
= 7 410
imp 1060 89
all 1061
imp 1062 89
imp 893 1063
all 1064
imp 1003 450
imp 1037 1066
all 1067
all 1068
all 1066
imp 893 1070
all 1071
* 17 17
+ 1073 1
= 1074 127
imp 1075 89
all 1076
imp 1077 89
= 984 127
imp 1079 89
all 1080
imp 1081 89
= 736 978
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1082 1087
imp 1088 89
imp 1089 123
imp 1078 1090
all 1091
all 1092
all 1093
all 1090
imp 354 89
imp 1095 1096
imp 893 1097
all 1098
imp 1099 89
imp 893 1100
imp 1101 89
imp 902 1102
imp 1102 902
imp 1104 89
imp 1103 1105
imp 1106 89
all 1107
imp 487 89
imp 219 1109
imp 893 1110
all 1111
= 1 17
imp 895 1113
imp 487 1114
all 1115
imp 1116 89
imp 1037 1117
imp 1118 89
imp 1112 1119
imp 1000 1120
imp 1037 1121
all 1122
all 1123
= 232 231
imp 1125 89
all 1126
imp 1127 89
= 59 231
imp 1129 89
all 1130
imp 1131 89
= 1 231
imp 895 1133
imp 1132 1134
all 1135
imp 1136 89
imp 1128 1137
imp 1138 89
imp 902 1096
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 895 1144
all 1145
= 736 234
imp 1147 89
all 1148
imp 1149 89
+ 239 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 1158 89
imp 289 1159
imp 1160 89
imp 1161 89
imp 247 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 894
all 1171
= 736 857
imp 1173 89
all 1174
imp 1175 89
+ 862 127
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1184 89
imp 851 1185
imp 1186 89
imp 1187 89
imp 247 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
= 184 590
imp 1197 89
all 1198
imp 1199 89
imp 1200 286
all 1201
all 1202
* 634 5
s 1204
= 736 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1203 1219
imp 1220 89
imp 1221 89
imp 247 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 183 1
= 5 1231
imp 1232 89
imp 1230 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1196 1238
all 1239
all 1240
imp 843 315
all 1242
all 1243
imp 354 119
imp 926 1245
all 1246
all 1247
= 59 51
imp 1249 89
all 1250
imp 1251 89
imp 1252 894
all 1253
imp 1252 89
imp 902 1255
all 1256
= 8 0
imp 1258 89
all 1259
imp 1260 89
imp 1261 206
all 1262
= 324 18
imp 1264 89
all 1265
imp 1266 89
imp 1267 952
imp 328 1268
all 1269
all 1270
all 1271
imp 843 926
imp 311 1273
all 1274
all 1275
imp 119 926
all 1277
all 1278
= 633 1205
imp 1280 89
all 1281
imp 1282 89
+ 1210 142
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 1291 89
imp 1203 1292
imp 1293 89
imp 1294 89
imp 247 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1230 119
imp 1303 1304
all 1305
all 1306
all 1307
+ 761 583
= 184 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 286
all 1314
all 1315
+ 583 142
s 1317
* 1318 5
s 1319
= 736 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 127
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1316 1334
imp 1335 89
imp 1336 89
imp 247 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 952
all 1346
all 1347
imp 843 1348
all 1349
all 1350
= 184 761
imp 1352 89
all 1353
imp 1354 89
imp 1355 286
all 1356
all 1357
* 844 5
s 1359
= 633 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 142
= 17 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
imp 1373 89
imp 1358 1374
imp 1375 89
imp 1376 89
imp 247 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1230 926
imp 1385 1386
all 1387
all 1388
imp 123 1389
all 1390
all 1391
imp 843 952
all 1393
imp 123 1394
imp 311 1395
all 1396
all 1397
hyp
spec 888 1 1399
imp 136 903
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
+ 17 51
= 59 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 902 1411
imp 1412 89
imp 1413 89
all 1414
+ 1 51
= 1416 51
imp 1417 89
spec 1145 1416 1399
= 0 1
imp 1420 89
imp 315 1421
spec 204 0 1399
spec 1422 1 1423
imp 1230 315
spec 1243 5 1399
spec 1425 1 1426
mp 843 1427 1399
mp 315 1424 1428
refl 1
law 1430
subst 896 1 0 1399 1431
mp 1420 1429 1432
intro 1433
+ 0 51
= 1416 1435
= 8 2
imp 1437 927
spec 40 1 1399
spec 39 0 1439
spec 1438 51 1440
+ 5 51
= 1442 1
= 1 1435
spec 3 51 1399
refl 1435
law 1446
subst 1444 1435 51 1445 1447
subst 1443 51 1435 1448 1399
mp 1436 1441 1449
mp 206 1434 1450
intro 1451
mp 1418 1419 1452
imp 706 903
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
spec 1456 1 1399
imp 350 89
spec 221 1 1399
spec 220 17 1461
spec 1256 1 1399
mp 902 1463 1399
= 70 127
imp 1465 89
all 1466
imp 1467 89
= 70 150
imp 1469 89
all 1470
imp 1471 89
imp 1472 926
imp 1468 1473
spec 1271 1 1399
spec 1270 5 1475
spec 1474 51 1476
= 736 1360
imp 1478 89
all 1479
imp 1480 89
+ 1365 127
= 17 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 89
imp 1358 1490
imp 1491 89
imp 1492 89
imp 247 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 926
spec 1397 1 1399
spec 1396 17 1503
= 302 231
imp 1505 89
all 1506
imp 1507 89
imp 893 315
imp 1508 1509
imp 123 315
imp 311 1511
all 1512
spec 140 51 1399
spec 1513 231 1514
spec 1510 1 1515
spec 117 51 1399
mp 1508 1516 1517
mp 893 1399 1399
intro 1519
intro 1520
mp 901 1399 1521
intro 1522
dne 1523
mp 893 1518 1524
mp 315 1504 1525
mp 350 1526 1399
spec 1502 5 1527
mp 1303 1528 1399
mp 354 1477 1529
mp 1410 1530 1399
mp 1252 1464 1531
intro 1532
mp 1460 1462 1533
mp 136 1399 1534
mp 902 1535 1399
intro 1536
mp 1402 1459 1537
intro 1538
intro 1539
mp 1410 1399 1399
intro 1541
intro 1542
mp 1412 1399 1543
intro 1544
dne 1545
mp 1410 1540 1546
intro 1547
mp 902 1399 1399
intro 1549
intro 1550
mp 1412 1399 1551
intro 1552
dne 1553
mp 902 1548 1554
intro 1555
mp 1413 1556 1399
mp 1458 1399 1557
intro 1558
gen 1559
mp 1415 1453 1560
intro 1561
dne 1562
mp 1405 1399 1563
intro 1564
gen 1565
mp 887 1400 1566
intro 1567
dne 1568
gen 1569
intro 1570
imp 1501 89
all 1572
spec 888 17 1399
* 142 1
= 1575 17
imp 1576 89
all 1577
imp 1578 89
= 1575 5
imp 1580 89
all 1581
imp 1582 89
* 435 1
= 1584 17
imp 1585 89
all 1586
imp 1587 89
= 1584 5
imp 1589 89
all 1590
imp 1591 89
imp 926 1592
imp 1588 1593
* 583 1
= 1595 17
imp 1596 89
all 1597
imp 1598 89
= 1595 5
imp 1600 89
all 1601
imp 1602 89
imp 926 1603
imp 1599 1604
all 1605
spec 956 127 1399
spec 1606 1 1607
spec 1594 5 1608
= 302 435
imp 1610 89
all 1611
imp 1612 89
= 184 794
imp 1614 89
all 1615
imp 1616 89
imp 1617 286
all 1618
all 1619
s 590
* 1621 5
s 1622
= 736 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 247 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 1592
imp 1613 1649
spec 1275 127 1399
spec 1650 1 1651
mp 430 1652 1399
mp 1501 1653 1399
mp 1583 1609 1654
= 633 1623
imp 1656 89
all 1657
imp 1658 89
+ 1628 142
= 17 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 1667 89
imp 1620 1668
imp 1669 89
imp 1670 89
imp 247 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 1502
v n10
= 184 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 286
all 1686
all 1687
s 761
* 1689 5
s 1690
= 633 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 142
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1688 1705
imp 1706 89
imp 1707 89
imp 247 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1648 926
imp 1716 1717
all 1718
+ 435 1
= 1720 5
imp 1721 89
all 1722
imp 1723 89
v n11
= 184 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 286
all 1730
all 1731
s 794
* 1733 5
s 1734
= 633 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 142
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
imp 1748 89
imp 1732 1749
imp 1750 89
imp 1751 89
imp 247 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 1386
all 1761
all 1762
imp 1724 1763
spec 1391 127 1399
spec 1764 17 1765
mp 147 1766 1399
spec 1719 1 1767
spec 1680 5 1768
mp 1501 1769 1399
mp 1303 1770 1399
mp 354 1655 1771
mp 1579 1399 1772
intro 1773
gen 1774
mp 1573 1574 1775
intro 1776
dne 1777
intro 1778
gen 1779
intro 1780
intro 1781
gen 1782
gen 1783
mp 1398 1571 1784
intro 1785
+ 794 435
= 184 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 286
all 1792
all 1793
+ 590 127
s 1795
* 1796 5
s 1797
= 633 1798
imp 1799 89
all 1800
imp 1801 89
* 1 1798
+ 1803 142
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1802 1809
imp 1810 89
imp 1811 89
imp 1794 1812
imp 1813 89
imp 1814 89
imp 247 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
+ 1681 583
= 184 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 286
all 1829
all 1830
+ 761 142
s 1832
* 1833 5
s 1834
= 736 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 127
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 89
imp 1831 1849
imp 1850 89
imp 1851 89
imp 247 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 1583
+ 1725 583
= 184 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 286
all 1867
all 1868
+ 794 142
s 1870
* 1871 5
s 1872
= 736 1873
imp 1874 89
all 1875
imp 1876 89
* 1 1873
+ 1878 127
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
imp 1886 89
imp 1869 1887
imp 1888 89
imp 1889 89
imp 247 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 1592
all 1899
+ 634 1
= 1901 1623
imp 1902 89
all 1903
imp 1904 89
+ 1628 435
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 89
imp 1620 1914
imp 1915 89
imp 1916 89
imp 247 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
= 736 1691
imp 1926 89
all 1927
imp 1928 89
+ 1696 127
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 89
imp 1688 1938
imp 1939 89
imp 1940 89
imp 247 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
v n12
+ 1950 583
= 184 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 286
all 1956
all 1957
+ 1681 142
s 1959
* 1960 5
s 1961
= 736 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1958 1976
imp 1977 89
imp 1978 89
imp 247 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 952
all 1988
all 1989
imp 1949 1990
spec 1350 142 1399
spec 1991 17 1992
mp 1925 1993 1399
spec 1900 1 1994
spec 1861 5 1995
imp 582 286
all 1997
all 1998
* 369 5
s 2000
= 1901 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 435
= 17 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
imp 2014 89
imp 1999 2015
imp 2016 89
imp 2017 89
imp 247 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 1 546
refl 143
law 2028
subst 2027 143 127 1399 2029
subst 2026 127 143 2030 1399
mp 1823 1996 2031
mp 328 1399 2032
intro 2033
gen 2034
mp 146 1399 2035
intro 2036
dne 2037
intro 2038
intro 2039
gen 2040
gen 2041
intro 2042
gen 2043
gen 2044
mp 1392 1786 2045
intro 2046
+ 761 844
= 184 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 286
all 2053
all 2054
+ 583 632
s 2056
* 2057 5
s 2058
= 736 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 127
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 89
imp 2055 2073
imp 2074 89
imp 2075 89
imp 247 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 952
all 2085
imp 1347 2086
all 2087
+ 590 0
= 184 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 286
all 2094
all 2095
+ 435 0
s 2097
* 2098 5
s 2099
= 736 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 127
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2096 2114
imp 2115 89
imp 2116 89
imp 247 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 926
all 2126
ind 1347
= 17 1
imp 2129 952
spec 1278 5 1399
spec 2130 1 2131
= 1901 1360
imp 2133 89
all 2134
imp 2135 89
+ 1365 435
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 1358 2145
imp 2146 89
imp 2147 89
imp 247 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1501 2129
imp 2156 2157
imp 1648 119
imp 1679 2159
all 2160
spec 1307 17 1399
spec 2161 5 2162
spec 2158 1 2163
mp 1303 2164 1399
= 633 2001
imp 2166 89
all 2167
imp 2168 89
+ 2006 142
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 89
imp 1999 2178
imp 2179 89
imp 2180 89
imp 247 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
+ 17 0
add0 17
law 2191
subst 2189 2190 17 2192 1399
mp 1230 2165 2193
mp 119 2132 2194
intro 2195
gen 2196
mp 2127 2128 2197
+ 794 590
= 184 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 286
all 2204
all 2205
+ 590 435
s 2207
* 2208 5
s 2209
= 736 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 127
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 89
imp 2206 2224
imp 2225 89
imp 2226 89
imp 247 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
s 148
* 2236 1
= 5 2237
imp 2238 89
imp 2235 2239
imp 2240 89
imp 2241 89
all 2242
s 1309
= 184 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 286
all 2249
all 2250
s 1318
* 2252 5
s 2253
= 736 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 127
= 17 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 89
imp 2251 2268
imp 2269 89
imp 2270 89
imp 247 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
s 2199
= 184 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 286
all 2285
all 2286
s 2208
* 2288 5
s 2289
= 736 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 127
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
imp 2303 89
imp 2287 2304
imp 2305 89
imp 2306 89
imp 247 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
+ 1681 761
= 184 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 286
all 2321
all 2322
* 2244 5
s 2324
= 736 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 127
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 2338 89
imp 2323 2339
imp 2340 89
imp 2341 89
imp 247 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
+ 435 127
s 2351
* 2352 1
= 5 2353
imp 2354 89
imp 2350 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2315 2360
spec 1240 150 1399
spec 2361 1 2362
+ 127 6
s 150
+ 142 183
= 2366 1
+ 5 127
+ 51 2368
= 1 2236
= 2236 1
+ 2368 51
+ 17 142
+ 2373 51
= 2374 1
+ 51 127
+ 5 2376
+ 17 302
+ 51 25
= 2378 2379
+ 127 8
+ 5 128
= 2381 2382
all 2383
spec 34 5 1399
spec 2384 51 2385
spec 2380 127 2386
+ 127 51
+ 5 2388
+ 142 51
+ 17 2390
= 2391 25
+ 1 142
= 143 2393
spec 15 127 1399
spec 2394 51 2395
refl 2389
law 2397
subst 2392 2388 2376 2396 2398
+ 2373 1
+ 17 143
= 2400 2401
= 174 2381
all 2403
spec 23 5 1399
spec 2404 127 2405
spec 2402 51 2406
subst 2375 2389 2377 2399 2407
subst 2375 2377 2369 2387 2408
s 2368
= 1 2374
+ 2368 0
s 2412
+ 2373 0
s 2414
= 2415 208
add0 2368
law 2417
refl 2413
law 2419
subst 2416 2412 2368 2418 2420
addS 2368 0
law 2422
subst 2375 2413 2410 2421 2423
refl 2372
law 2425
subst 2411 2372 2410 2424 2426
= 2236 208
spec 2394 5 2395
refl 2365
law 2430
subst 2428 150 2368 2429 2431
subst 2371 2410 2372 2427 2432
subst 2371 2372 2369 2409 2433
subst 2370 2365 2369 2434 2431
+ 51 5
+ 127 2436
+ 51 17
+ 142 2438
= 2439 1
+ 51 150
+ 51 148
= 2442 302
refl 2441
law 2444
subst 2443 150 2368 2429 2445
+ 142 302
+ 51 143
= 2447 2448
+ 435 8
+ 5 1720
= 2450 2451
all 2452
spec 34 127 1399
spec 2453 51 2454
spec 2449 5 2455
subst 2440 2441 2369 2446 2456
= 2366 143
= 183 1
= 25 42
spec 15 5 1399
spec 2460 51 2461
= 1 1406
= 1406 1
+ 5 0
s 2465
s 2190
= 2467 208
add0 5
law 2469
refl 2466
law 2471
subst 2468 2465 5 2470 2472
addS 5 0
law 2474
subst 2464 2466 6 2473 2475
refl 1442
law 2477
subst 2463 1442 6 2476 2478
subst 2459 1442 2436 2462 2479
refl 2364
law 2481
subst 2458 6 2436 2480 2482
subst 2367 2437 2369 2457 2483
subst 2367 2369 2365 2435 2484
subst 2189 2364 2365 2485 1399
mp 2279 2363 2486
refl 5
law 2488
subst 1113 5 2237 1399 2489
* 1 2236
* 5 2352
= 2492 1
* 1 17
* 1 142
+ 2494 2495
+ 1 2496
* 2352 5
= 1 2498
= 2498 1
+ 51 2373
* 2501 1
+ 127 435
+ 51 2503
* 2504 5
= 2505 1
* 2373 1
+ 55 2507
* 2503 5
+ 233 2509
= 2510 1
+ 1 2507
+ 5 2509
= 2513 8
= 2509 1
+ 70 1575
* 435 5
+ 163 2517
= 2518 1
+ 2494 1575
* 5 127
+ 2521 2517
+ 2521 1
= 2522 2523
* 1 435
= 1584 2525
spec 66 142 1399
spec 2526 1 2527
refl 2520
law 2529
subst 2524 1575 2495 2528 2530
+ 1 2517
= 2518 2532
* 1 127
= 324 2534
spec 66 17 1399
spec 2535 1 2536
refl 2516
law 2538
subst 2533 70 2494 2537 2539
subst 2519 2520 2496 2531 2540
* 2503 1
+ 324 1584
= 2542 2543
+ 142 5
* 2545 1
+ 1575 59
= 2546 2547
all 2548
spec 80 17 1399
spec 2549 142 2550
spec 2544 1 2551
subst 2515 2516 2496 2541 2552
refl 2512
law 2554
subst 2514 2507 2496 2553 2555
+ 1 2509
= 2510 2557
spec 56 1 1399
refl 2508
law 2560
subst 2558 55 1 2559 2561
subst 2511 2512 2497 2556 2562
* 2504 1
+ 55 2542
= 2564 2565
* 2436 1
+ 55 59
= 2567 2568
all 2569
spec 80 51 1399
spec 2570 2373 2571
spec 2566 1 2572
subst 2506 2508 2497 2563 2573
= 2498 64
= 2352 1
+ 2503 51
= 2577 1
+ 51 142
+ 17 2579
+ 127 302
+ 51 128
= 2581 2582
+ 142 8
+ 5 143
= 2584 2585
all 2586
spec 34 17 1399
spec 2587 51 2588
spec 2583 142 2589
+ 435 51
+ 127 2591
= 2592 128
+ 1 435
= 1720 2594
spec 15 142 1399
spec 2595 51 2596
refl 2391
law 2598
subst 2593 2390 2579 2597 2599
+ 2503 1
+ 127 1720
= 2601 2602
+ 2545 1
= 2604 2584
all 2605
spec 23 17 1399
spec 2606 142 2607
spec 2603 51 2608
subst 2578 2391 2580 2600 2609
subst 2578 2580 2501 2590 2610
s 2373
= 1 2577
+ 2503 0
s 2614
= 2615 208
add0 2373
law 2617
refl 2415
law 2619
subst 2616 2414 2373 2618 2620
addS 2373 0
law 2622
subst 2578 2415 2612 2621 2623
refl 2374
law 2625
subst 2613 2374 2612 2624 2626
= 2352 208
spec 2595 17 2596
refl 2236
law 2630
subst 2628 148 2373 2629 2631
subst 2576 2612 2374 2627 2632
subst 2576 2374 2501 2611 2633
refl 2237
law 2635
subst 2575 2236 2501 2634 2636
subst 2500 2502 2497 2574 2637
subst 2499 2237 2497 2638 2636
* 1 2501
* 5 2504
= 2641 1
* 1 2373
+ 52 2643
* 5 51
* 5 2503
+ 2645 2646
= 2647 1
+ 1 2643
+ 5 2646
= 2650 8
* 5 128
+ 2521 59
= 2652 2653
spec 74 1 1399
spec 73 17 2655
spec 2654 142 2656
refl 2649
law 2658
subst 2651 2643 2496 2657 2659
+ 1 2646
= 2647 2661
spec 53 1 1399
refl 2644
law 2664
subst 2662 52 1 2663 2665
subst 2648 2649 2497 2660 2666
* 5 302
+ 2645 59
= 2668 2669
spec 73 51 2655
spec 2670 2373 2671
subst 2642 2644 2497 2667 2672
= 2492 59
refl 2491
law 2675
subst 2674 2236 2501 2634 2676
subst 2493 2640 2497 2673 2677
subst 2493 2497 2237 2639 2678
= 1584 69
imp 2680 89
all 2681
imp 2682 89
imp 1588 2683
= 1595 69
imp 2685 89
all 2686
imp 2687 89
imp 1599 2688
all 2689
spec 335 127 1399
spec 2690 1 2691
spec 2684 2236 2692
imp 2350 1592
spec 2694 1 1399
mp 2235 2695 1399
mp 1583 2693 2696
subst 1592 2491 2237 2679 2697
subst 1592 2237 5 2490 2698
intro 2699
mp 2238 1399 1399
intro 2701
intro 2702
mp 2240 1399 2703
intro 2704
dne 2705
mp 2238 2700 2706
intro 2707
mp 2235 1399 1399
intro 2709
intro 2710
mp 2240 1399 2711
intro 2712
dne 2713
mp 2235 2708 2714
intro 2715
mp 2241 2716 1399
mp 1579 1399 2717
intro 2718
gen 2719
mp 2243 2487 2720
intro 2721
dne 2722
intro 2723
gen 2724
intro 2725
gen 2726
mp 2088 2198 2727
intro 2728
gen 2729
gen 2730
mp 1351 2047 2731
intro 2732
= 184 1621
imp 2734 89
all 2735
imp 2736 89
imp 2737 286
all 2738
all 2739
s 634
* 2741 5
s 2742
= 633 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 142
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 89
imp 2740 2757
imp 2758 89
imp 2759 89
imp 247 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 736 2743
imp 2769 89
all 2770
imp 2771 89
+ 2748 127
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 2740 2781
imp 2782 89
imp 2783 89
imp 247 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 119
imp 2768 2793
all 2794
all 2795
imp 1307 2796
all 2797
= 633 234
imp 2799 89
all 2800
imp 2801 89
+ 239 142
= 17 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 2810 89
imp 289 2811
imp 2812 89
imp 2813 89
imp 247 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 1170 119
imp 2822 2823
all 2824
all 2825
ind 1307
spec 1171 1 1399
mp 1170 2828 1399
subst 896 1 51 2829 1431
spec 1171 5 1399
mp 2822 2831 1399
subst 2129 51 1 2830 2832
intro 2833
intro 2834
gen 2835
gen 2836
mp 2826 2827 2837
= 17 374
imp 2839 89
imp 1501 2840
imp 2841 89
imp 2842 89
all 2843
= 184 1689
imp 2845 89
all 2846
imp 2847 89
imp 2848 286
all 2849
all 2850
s 844
* 2852 5
s 2853
= 736 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 127
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2867 89
imp 2851 2868
imp 2869 89
imp 2870 89
imp 247 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 5 642
imp 2880 89
imp 1648 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2879 2886
spec 1240 17 1399
spec 2887 5 2888
mp 2768 2889 1399
= 17 642
imp 2891 89
imp 1648 2892
imp 2893 89
imp 2894 89
all 2895
= 633 2854
imp 2897 89
all 2898
imp 2899 89
+ 2859 142
= 17 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
imp 2908 89
imp 2851 2909
imp 2910 89
imp 2911 89
imp 247 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
= 184 1733
imp 2921 89
all 2922
imp 2923 89
imp 2924 286
all 2925
all 2926
s 1621
* 2928 5
s 2929
= 736 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 127
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
imp 2927 2944
imp 2945 89
imp 2946 89
imp 247 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
* 634 1
= 5 2956
imp 2957 89
imp 1949 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2955 2963
spec 1240 127 1399
spec 2964 5 2965
mp 2920 2966 1399
= 127 17
= 142 1
* 634 17
= 2970 1
= 1 127
mp 2891 1399 1399
intro 2973
intro 2974
mp 2893 1399 2975
intro 2976
dne 2977
refl 17
law 2979
subst 2972 17 642 2978 2980
= 2970 2956
= 1901 1691
imp 2983 89
all 2984
imp 2985 89
+ 1696 435
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 1688 2995
imp 2996 89
imp 2997 89
imp 247 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 1949 2129
imp 3006 3007
= 736 1735
imp 3009 89
all 3010
imp 3011 89
+ 1740 127
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 1732 3021
imp 3022 89
imp 3023 89
imp 247 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 119
imp 1760 3033
all 3034
spec 3035 5 1399
spec 3008 1 3036
= 127 639
imp 3038 89
imp 1679 3039
mp 1679 1399 1399
intro 3041
intro 3042
mp 3040 1399 3043
intro 3044
dne 3045
mp 1679 3037 3046
mp 1648 1399 1399
intro 3048
intro 3049
mp 2893 1399 3050
intro 3051
dne 3052
mp 1648 3047 3053
refl 639
law 3055
subst 2982 5 1 3054 3056
subst 2971 642 17 2981 3057
mp 3038 1399 1399
intro 3059
intro 3060
mp 3040 1399 3061
intro 3062
dne 3063
subst 2969 639 17 3058 3064
mp 2968 1399 3065
intro 3066
gen 3067
mp 2896 2967 3068
intro 3069
dne 3070
mp 37 1399 3071
intro 3072
gen 3073
mp 2844 2890 3074
intro 3075
dne 3076
intro 3077
intro 3078
gen 3079
gen 3080
intro 3081
gen 3082
mp 2798 2838 3083
mp 1308 2733 3084
intro 3085
spec 92 5 1399
subst 952 5 1 1399 3087
intro 3088
gen 3089
gen 3090
mp 1279 3086 3091
intro 3092
= 17 208
imp 3094 89
all 3095
spec 408 5 1399
mp 311 3097 1399
= 17 58
imp 3099 89
imp 843 3100
imp 3101 89
imp 3102 89
all 3103
= 184 634
imp 3105 89
all 3106
imp 3107 89
imp 3108 286
all 3109
all 3110
* 1008 5
s 3112
= 633 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 142
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
imp 3111 3127
imp 3128 89
imp 3129 89
imp 247 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
spec 1240 1 1399
spec 1239 5 3139
subst 2026 17 208 1399 1399
mp 3138 3140 3141
= 1575 127
imp 3143 89
all 3144
imp 3145 89
spec 3144 1 1399
* 142 5
= 3148 1
subst 2972 17 58 1399 2980
= 3148 64
refl 324
law 3152
subst 3151 127 6 1399 3153
subst 3149 58 17 3150 3154
mp 325 3147 3155
intro 3156
intro 3157
mp 3099 1399 1399
intro 3159
intro 3160
mp 3101 1399 3161
intro 3162
dne 3163
mp 3099 3158 3164
intro 3165
mp 843 1399 1399
intro 3167
intro 3168
mp 3101 1399 3169
intro 3170
dne 3171
mp 843 3166 3172
intro 3173
mp 3102 3174 1399
mp 3146 1399 3175
intro 3176
gen 3177
mp 3104 3142 3178
intro 3179
dne 3180
mp 328 1399 3181
intro 3182
gen 3183
mp 3096 3098 3184
intro 3185
dne 3186
intro 3187
intro 3188
gen 3189
gen 3190
mp 1276 3093 3191
intro 3192
+ 127 17
= 1575 3194
imp 3195 89
all 3196
= 1584 127
imp 3198 89
all 3199
imp 3200 89
+ 142 127
+ 3202 1
= 3203 142
imp 3204 89
all 3205
imp 3206 89
= 17 0
subst 2972 17 0 1399 2980
spec 102 142 1399
subst 1603 0 17 3209 3210
intro 3211
= 128 0
imp 3213 89
all 3214
imp 3215 89
spec 1262 17 1399
+ 127 142
+ 3218 1
+ 0 142
= 3219 3220
imp 3221 89
all 3222
imp 3223 89
+ 0 5
= 2604 3225
imp 3226 89
all 3227
imp 3228 89
= 143 0
imp 3230 89
all 3231
imp 3232 89
imp 3229 3233
+ 546 1
= 3235 18
imp 3236 89
all 3237
imp 3238 89
= 1720 17
imp 3240 89
all 3241
imp 3242 89
imp 3239 3243
all 3244
spec 181 17 1399
spec 3245 0 3246
spec 3234 127 3247
= 3203 3220
imp 3249 89
all 3250
imp 3251 89
= 3219 3202
imp 3253 89
all 3254
imp 3255 89
+ 142 435
+ 3257 1
+ 435 142
= 3258 3259
imp 3260 89
all 3261
imp 3262 89
+ 3259 1
= 3264 5
imp 3265 89
all 3266
imp 3267 89
= 3258 5
imp 3269 89
all 3270
imp 3271 89
imp 3268 3272
imp 3263 3273
+ 0 127
+ 435 583
+ 3276 1
= 3277 17
imp 3278 89
all 3279
imp 3280 89
= 3277 5
imp 3282 89
all 3283
imp 3284 89
imp 123 3285
imp 3281 3286
all 3287
+ 17 127
spec 140 3289 1399
spec 3288 3194 3290
spec 3274 3275 3291
= 3289 3194
= 3218 1
imp 3294 3272
spec 125 3289 1399
spec 3295 3194 3296
= 1 3202
spec 2394 17 2395
refl 3194
law 3300
subst 3298 3194 3289 3299 3301
mp 3293 3297 3302
mp 3256 3292 3303
= 143 3220
imp 3305 89
all 3306
imp 3307 89
= 3264 435
imp 3309 89
all 3310
imp 3311 89
imp 1724 3268
imp 3312 3313
+ 583 435
+ 3315 1
= 3316 17
imp 3317 89
all 3318
imp 3319 89
= 3316 5
imp 3321 89
all 3322
imp 3323 89
imp 123 3324
imp 3320 3325
all 3326
spec 140 3194 1399
spec 3327 127 3328
spec 3314 3275 3329
mp 3207 3330 1399
= 127 3275
imp 2969 1724
spec 125 127 1399
spec 3333 3275 3334
= 1 3220
spec 3 127 1399
refl 3275
law 3338
subst 3336 3275 127 3337 3339
mp 3332 3335 3340
mp 3308 3331 3341
mp 3252 3304 3342
mp 3224 3248 3343
mp 3216 3217 3344
mp 3208 3212 3345
intro 3346
+ 2517 1
= 3348 142
imp 3349 89
all 3350
imp 3351 89
= 3203 2517
imp 3353 89
all 3354
imp 3355 89
* 583 17
= 3264 3357
imp 3358 89
all 3359
imp 3360 89
+ 3357 1
= 3362 5
imp 3363 89
all 3364
imp 3365 89
imp 3366 3268
imp 3361 3367
spec 3327 1575 3328
spec 3368 127 3369
= 3194 1575
= 3202 1
imp 3372 3268
spec 125 3194 1399
spec 3373 1575 3374
= 1 2517
refl 1575
law 3377
subst 3376 1575 3194 1399 3378
mp 3371 3375 3379
mp 3356 3370 3380
* 435 17
+ 3382 1
= 3383 142
imp 3384 89
all 3385
imp 3386 89
= 3348 3382
imp 3388 89
all 3389
imp 3390 89
* 583 127
= 3362 3392
imp 3393 89
all 3394
imp 3395 89
+ 3392 1
= 3397 5
imp 3398 89
all 3399
imp 3400 89
imp 3401 3366
imp 3396 3402
* 590 127
+ 3404 1
= 3405 17
imp 3406 89
all 3407
imp 3408 89
= 3405 5
imp 3410 89
all 3411
imp 3412 89
imp 123 3413
imp 3409 3414
all 3415
spec 140 1575 1399
spec 3416 3148 3417
spec 3403 127 3418
= 1720 435
imp 3420 89
all 3421
imp 3422 89
+ 583 1
= 3424 583
imp 3425 89
all 3426
imp 3427 89
* 583 5
= 3362 3429
imp 3430 89
all 3431
imp 3432 89
imp 123 3433
imp 3428 3434
+ 590 1
= 3436 590
imp 3437 89
all 3438
imp 3439 89
* 590 17
+ 3441 1
* 590 5
= 3442 3443
imp 3444 89
all 3445
imp 3446 89
imp 123 3447
imp 3440 3448
all 3449
+ 761 1
= 3451 127
imp 3452 89
all 3453
imp 3454 89
* 761 17
+ 3456 1
= 3457 163
imp 3458 89
all 3459
imp 3460 89
imp 123 3461
imp 3455 3462
all 3463
all 3464
spec 172 142 1399
spec 3465 142 3466
spec 3450 1 3467
spec 3435 5 3468
spec 107 142 1399
mp 3423 3469 3470
imp 358 350
spec 221 5 1399
spec 3472 1 3473
mp 215 3474 1399
mp 219 3471 3475
mp 3391 3419 3476
= 3148 127
= 3382 1
imp 3479 3401
spec 125 3148 1399
spec 3480 127 3481
mp 3478 3482 1399
mp 3387 3477 3483
mp 3352 3381 3484
mp 3207 3347 3485
mp 3201 1399 3486
intro 3487
= 1595 142
imp 3489 89
all 3490
imp 3491 89
spec 3490 1 1399
+ 142 1584
= 3494 3202
+ 1 3429
= 3496 2393
= 3429 142
imp 3497 3498
+ 1 3441
= 3500 13
= 3441 5
imp 3501 3502
all 3503
spec 46 1584 1399
spec 3504 127 3505
spec 3499 142 3506
+ 435 3429
= 3508 1
+ 3382 1584
+ 3392 3429
= 3511 1
* 435 25
* 583 150
= 3514 1
= 3514 1595
refl 3513
law 3517
subst 3516 25 5 1399 3518
subst 3515 2517 3202 1399 3519
= 1 3514
* 583 128
+ 3392 1595
= 3522 3523
* 590 8
* 590 1
+ 3443 3526
= 3525 3527
all 3528
spec 74 435 1399
spec 3529 17 3530
spec 3524 1 3531
subst 3521 3513 3510 3532 3518
subst 3512 3513 3202 3520 3533
= 3508 3496
= 1 3392
refl 3382
law 3537
subst 3536 3382 142 1399 3538
refl 3494
law 3540
subst 3535 142 3382 3539 3541
subst 3509 3510 3202 3534 3542
mp 3495 3507 3543
mp 3198 3493 3544
intro 3545
mp 3492 1399 3546
intro 3547
gen 3548
mp 122 1399 3549
intro 3550
dne 3551
mp 3201 1399 3552
intro 3553
mp 215 3488 3554
intro 3555
dne 3556
mp 3201 1399 3557
intro 3558
gen 3559
mp 3197 1399 3560
intro 3561
dne 3562
mp 1579 1399 3563
intro 3564
gen 3565
mp 327 1399 3566
intro 3567
dne 3568
intro 3569
intro 3570
gen 3571
gen 3572
gen 3573
mp 1272 3193 3574
intro 3575
spec 229 1 1399
spec 228 0 3577
mp 1261 3578 1399
spec 112 1 1399
mp 112 3579 3580
intro 3581
gen 3582
mp 1263 3576 3583
intro 3584
= 51 1
imp 3586 89
imp 893 3587
spec 204 51 1399
spec 3588 1 3589
mp 893 3590 1524
subst 896 1 51 1399 1431
mp 3586 3591 3592
intro 3593
spec 1253 1 1399
mp 1252 3595 1399
mp 894 3594 3596
intro 3597
intro 3598
gen 3599
mp 1257 3585 3600
intro 3601
spec 1247 1 1399
spec 1246 51 3603
mp 1252 3604 1399
spec 97 1 1399
mp 97 3605 3606
intro 3607
gen 3608
mp 1254 3602 3609
intro 3610
imp 350 2129
imp 136 3612
spec 229 5 1399
spec 3613 1 3614
imp 207 136
imp 952 3616
spec 935 5 1399
spec 3617 1 3618
mp 926 3619 1399
mp 207 3620 1399
mp 123 3615 3621
spec 935 1 1399
spec 934 5 3623
mp 354 3624 1399
mp 928 3625 1399
mp 219 3622 3626
mp 119 1399 3627
intro 3628
subst 1113 5 0 1399 2489
subst 119 0 5 3630 1399
intro 3631
= 48 17
imp 3633 89
all 3634
imp 3635 89
spec 921 5 1399
subst 487 1 0 1399 1399
mp 3636 3637 3638
mp 927 3632 3639
subst 896 1 5 3640 1431
mp 119 1399 3641
intro 3642
mp 207 3629 3643
intro 3644
dne 3645
mp 119 1399 3646
intro 3647
subst 2129 0 1 1432 1399
intro 3649
spec 921 1 1399
subst 354 5 0 1399 1399
mp 920 3651 3652
mp 206 3650 3653
mp 119 1399 3654
intro 3655
mp 928 3648 3656
intro 3657
dne 3658
intro 3659
intro 3660
gen 3661
gen 3662
mp 1248 3611 3663
intro 3664
imp 1196 315
all 3666
imp 1243 3667
all 3668
imp 1170 315
all 3670
ind 1243
spec 306 0 1399
subst 315 51 1 2830 3673
intro 3674
gen 3675
mp 3671 3672 3676
= 5 374
imp 3678 89
imp 1501 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 2792 3684
spec 1240 5 1399
spec 3685 1 3686
mp 1196 3687 1399
subst 1113 5 1231 1399 2489
= 302 369
imp 3690 89
all 3691
imp 3692 89
= 302 632
imp 3694 89
all 3695
imp 3696 89
= 302 639
imp 3698 89
all 3699
imp 3700 89
imp 315 3701
imp 3697 3702
spec 322 183 1399
spec 3703 1 3704
spec 306 17 1399
mp 3693 3705 3706
imp 1501 315
spec 3708 1 1399
mp 1230 3709 1399
mp 315 3707 3710
subst 315 1231 5 3689 3711
intro 3712
mp 1232 1399 1399
intro 3714
intro 3715
mp 1234 1399 3716
intro 3717
dne 3718
mp 1232 3713 3719
intro 3720
mp 1230 1399 1399
intro 3722
intro 3723
mp 1234 1399 3724
intro 3725
dne 3726
mp 1230 3721 3727
intro 3728
mp 1235 3729 1399
mp 311 1399 3730
intro 3731
gen 3732
mp 1237 3688 3733
intro 3734
dne 3735
intro 3736
gen 3737
intro 3738
gen 3739
mp 3669 3677 3740
mp 1244 3665 3741
intro 3742
imp 2844 89
= 127 642
imp 3745 89
imp 1648 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
s 2970
= 7 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 5
= 127 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
imp 3765 89
all 3766
= 435 259
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 257 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
all 3777
spec 406 5 1399
spec 3778 1 3779
spec 404 127 3780
= 142 2956
imp 3782 89
imp 1949 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
spec 3786 1 1399
= 142 240
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 238 3794
imp 3795 89
= 583 259
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 257 3801
imp 3802 89
= 583 278
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 276 3808
imp 3809 89
imp 3803 3810
imp 1355 3811
all 3812
all 3813
= 184 1360
imp 3815 89
all 3816
imp 3817 89
+ 1365 17
= 142 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 3814 3827
imp 3828 89
imp 3829 89
imp 3796 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
spec 1646 17 1399
* 51 17
s 3837
= 232 3838
imp 3839 89
all 3840
imp 3841 89
* 1 3838
+ 3843 51
= 127 3844
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
* 270 142
s 3852
= 269 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 267
= 435 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 818 3866
imp 1200 3867
all 3868
all 3869
imp 3870 3766
imp 3871 89
imp 3872 89
imp 3851 3873
imp 3874 89
spec 3833 5 1399
mp 3851 1399 1399
= 736 1689
imp 3878 89
all 3879
imp 3880 89
= 7 455
imp 3882 89
all 3883
imp 3884 89
* 1 455
+ 3886 5
= 583 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
+ 2001 1
* 1008 435
s 3896
= 3895 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 2000
= 583 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3894 3910
imp 3881 3911
* 270 583
s 3913
= 269 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 267
= 590 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
imp 599 3927
imp 2924 3928
all 3929
spec 3930 5 1399
spec 3912 1 3931
= 3436 1621
imp 3933 89
all 3934
imp 3935 89
= 736 761
imp 3937 89
all 3938
imp 3939 89
= 3451 5
imp 3941 89
all 3942
imp 3943 89
= 736 5
imp 3945 89
all 3946
imp 3947 89
imp 3944 3948
imp 3940 3949
= 633 17
imp 3951 89
all 3952
imp 3953 89
= 633 5
imp 3955 89
all 3956
imp 3957 89
imp 123 3958
imp 3954 3959
all 3960
spec 140 6 1399
spec 3961 583 3962
spec 3950 844 3963
mp 1200 3964 1399
spec 117 583 1399
mp 3936 3965 3966
mp 2737 3932 3967
mp 818 3968 1399
intro 3969
intro 3970
gen 3971
gen 3972
mp 3870 1399 3973
mp 3765 3974 1399
intro 3975
mp 3872 3877 3976
intro 3977
mp 3875 3876 3978
intro 3979
mp 3835 3836 3980
intro 3981
mp 1648 1399 3982
+ 1205 1
* 2741 17
s 3985
= 3984 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 1204
= 127 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
= 633 3986
imp 4000 89
all 4001
imp 4002 89
+ 3991 142
= 127 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
* 2852 127
s 4012
= 1901 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 435
= 142 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
= 7 4013
imp 4027 89
all 4028
imp 4029 89
+ 4018 5
= 142 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 2969
imp 4026 4039
* 2928 142
s 4041
= 184 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 17
= 435 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
= 7 4042
imp 4056 89
all 4057
imp 4058 89
+ 4047 5
= 435 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4059 4065
imp 4066 89
imp 4067 119
imp 4055 4068
all 4069
= 184 455
imp 4071 89
all 4072
imp 4073 89
+ 3886 17
= 583 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 3894 119
imp 4082 4083
all 4084
all 4085
= 590 533
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 531 4091
imp 4092 89
= 590 688
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 687 4098
imp 4099 89
imp 4100 119
imp 4093 4101
all 4102
all 4103
all 4104
spec 701 17 1399
spec 4105 5 4106
spec 4086 632 4107
spec 4070 127 4108
spec 4040 642 4109
mp 4011 4110 1399
= 1901 634
imp 4112 89
all 4113
imp 4114 89
+ 844 1
= 4116 844
imp 4117 89
all 4118
imp 4119 89
* 844 127
s 4121
= 7 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 5
= 142 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
+ 1360 1
= 4136 4013
imp 4137 89
all 4138
imp 4139 89
+ 4018 1359
= 142 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4135 4148
imp 4120 4149
imp 2737 3867
all 4151
spec 4152 142 1399
spec 4150 1 4153
spec 107 632 1399
mp 4115 4154 4155
mp 3765 4156 1399
mp 3999 4111 4157
mp 3745 3983 4158
intro 4159
mp 3748 3789 4160
intro 4161
mp 3788 1399 4162
intro 4163
gen 4164
mp 3767 3781 4165
intro 4166
dne 4167
intro 4168
mp 1184 1399 1399
intro 4170
intro 4171
mp 1186 1399 4172
intro 4173
dne 4174
mp 1184 4169 4175
intro 4176
mp 851 1399 1399
intro 4178
intro 4179
mp 1186 1399 4180
intro 4181
dne 4182
mp 851 4177 4183
intro 4184
mp 1187 1399 1399
intro 4186
intro 4187
mp 1189 1399 4188
intro 4189
dne 4190
mp 1187 4185 4191
intro 4192
mp 247 1399 1399
intro 4194
intro 4195
mp 1189 1399 4196
intro 4197
dne 4198
mp 247 4193 4199
intro 4200
mp 1190 4201 1399
mp 3751 1399 4202
intro 4203
gen 4204
mp 1192 1399 4205
intro 4206
dne 4207
mp 3744 1399 4208
intro 4209
gen 4210
mp 1195 1399 4211
intro 4212
dne 4213
intro 4214
gen 4215
gen 4216
mp 1241 3743 4217
intro 4218
= 17 51
= 633 3838
imp 4221 89
all 4222
imp 4223 89
+ 3843 142
= 127 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
= 7 3838
imp 4233 89
all 4234
imp 4235 89
+ 3843 5
= 127 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
= 127 1
imp 4244 4245
imp 4232 4246
* 51 127
s 4248
= 184 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 17
= 142 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
= 7 4249
imp 4263 89
all 4264
imp 4265 89
+ 4254 5
= 142 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4266 4272
imp 4273 89
imp 4274 119
imp 4262 4275
all 4276
= 583 533
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 531 4282
imp 4283 89
= 583 688
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 687 4289
imp 4290 89
imp 4291 119
imp 4284 4292
all 4293
all 4294
all 4295
spec 701 5 1399
spec 4296 1 4297
spec 699 0 4298
spec 4277 17 4299
spec 4247 51 4300
mp 1158 4301 1399
mp 247 4302 1399
intro 4303
mp 1158 1399 1399
intro 4305
intro 4306
mp 1160 1399 4307
intro 4308
dne 4309
mp 1158 4304 4310
intro 4311
mp 289 1399 1399
intro 4313
intro 4314
mp 1160 1399 4315
intro 4316
dne 4317
mp 289 4312 4318
intro 4319
mp 1161 1399 1399
intro 4321
intro 4322
mp 1163 1399 4323
intro 4324
dne 4325
mp 1161 4320 4326
intro 4327
mp 1163 1399 4196
intro 4329
dne 4330
mp 247 4328 4331
intro 4332
mp 1164 4333 1399
mp 4220 1399 4334
intro 4335
gen 4336
mp 1166 1399 4337
intro 4338
dne 4339
mp 1027 1399 4340
intro 4341
gen 4342
mp 1169 1399 4343
intro 4344
dne 4345
intro 4346
gen 4347
mp 1172 4219 4348
intro 4349
imp 450 1145
all 4351
all 4352
= 7 6
imp 4354 89
all 4355
imp 4356 89
= 7 183
imp 4358 89
all 4359
imp 4360 89
imp 4361 1145
spec 4352 208 1399
spec 4362 1 4363
spec 107 208 1399
mp 4357 4364 4365
gen 4366
intro 4367
all 4362
imp 4352 4369
all 4370
= 7 0
imp 4372 89
all 4373
imp 4374 89
imp 4375 1145
all 4376
ind 4352
spec 196 1 1399
imp 112 201
imp 251 4380
= 736 17
imp 4382 89
all 4383
imp 4384 89
imp 123 3948
imp 4385 4386
all 4387
spec 140 208 1399
spec 4388 0 4389
spec 4381 1 4390
mp 4375 4391 1399
mp 112 4392 3580
mp 195 4379 4393
intro 4394
dne 4395
intro 4396
gen 4397
mp 4377 4378 4398
spec 947 1 1399
imp 3587 893
imp 315 4401
spec 225 51 1399
spec 4402 1 4403
imp 1421 315
imp 112 4405
spec 225 0 1399
spec 4406 1 4407
mp 112 4408 3580
refl 0
law 4410
subst 206 0 1 1399 4411
mp 206 1399 4412
intro 4413
mp 1421 4409 4414
mp 315 4404 4415
refl 51
law 4417
subst 894 51 1 1399 4418
mp 894 1399 4419
intro 4420
mp 3587 4416 4421
mp 893 4400 4422
mp 903 4423 1399
imp 902 1109
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 494 1145
spec 4430 1 1399
mp 450 4431 1399
mp 893 3590 1399
mp 3586 4433 3592
intro 4434
mp 895 4432 4435
imp 568 89
imp 902 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
spec 4440 1 1399
imp 952 926
imp 1468 4444
spec 956 1 1399
spec 955 5 4446
spec 4445 17 4447
mp 354 4448 1399
mp 1468 4449 1399
mp 487 1549 4450
intro 4451
mp 4426 4443 4452
intro 4453
intro 4454
mp 354 1399 1399
intro 4456
intro 4457
mp 1140 1399 4458
intro 4459
dne 4460
mp 354 4455 4461
intro 4462
mp 1140 1399 1551
intro 4464
dne 4465
mp 902 4463 4466
intro 4467
mp 1141 4468 1399
mp 4442 1399 4469
intro 4470
gen 4471
mp 1143 4436 4472
intro 4473
dne 4474
intro 4475
mp 450 1399 1399
intro 4477
intro 4478
mp 938 1399 4479
intro 4480
dne 4481
mp 450 4476 4482
intro 4483
mp 938 1399 1521
intro 4485
dne 4486
mp 893 4484 4487
intro 4488
mp 939 1399 1399
intro 4490
intro 4491
mp 941 1399 4492
intro 4493
dne 4494
mp 939 4489 4495
intro 4496
mp 941 1399 4458
intro 4498
dne 4499
mp 354 4497 4500
intro 4501
mp 942 4502 1399
mp 4429 1399 4503
intro 4504
gen 4505
mp 944 4424 4506
intro 4507
dne 4508
mp 1144 1399 4509
intro 4510
imp 92 89
imp 902 4512
imp 4513 89
spec 1142 1 1399
spec 92 1 1399
mp 92 1549 4516
intro 4517
mp 4514 4515 4518
intro 4519
mp 1144 1399 4520
intro 4521
mp 903 4511 4522
intro 4523
dne 4524
mp 1144 1399 4525
intro 4526
* 231 1
= 4528 5
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 1139 4533
imp 4534 89
spec 1142 231 1399
mp 1139 1399 1399
spec 102 231 1399
subst 4532 0 1 1432 4538
mp 4532 4537 4539
intro 4540
mp 4535 4536 4541
intro 4542
mp 1144 1399 4543
intro 4544
mp 207 4527 4545
intro 4546
dne 4547
intro 4548
intro 4549
= 7 142
imp 4551 89
all 4552
imp 4553 89
imp 4554 1145
spec 4555 1 1399
imp 136 201
imp 811 4557
spec 4388 5 4389
spec 4558 17 4559
mp 450 4560 1399
= 736 6
imp 4562 89
all 4563
imp 4564 89
imp 4565 136
spec 338 5 1399
spec 4566 17 4567
mp 657 4568 1399
mp 446 4561 4569
mp 494 4556 4570
intro 4571
gen 4572
mp 4352 4550 4573
intro 4574
gen 4575
intro 4576
gen 4577
mp 4371 4399 4578
mp 4353 4368 4579
mp 1146 4350 4580
intro 4581
= 8 51
imp 4583 89
all 4584
imp 4585 89
imp 1132 89
imp 4586 4587
imp 893 4588
all 4589
s 231
+ 4591 1
* 231 231
= 4592 4593
imp 4594 89
all 4595
imp 4596 89
= 4592 978
imp 4598 89
all 4599
imp 4600 89
imp 219 4587
imp 893 4602
all 4603
imp 4604 1139
imp 4601 4605
imp 1128 4606
spec 1123 231 1399
spec 4607 51 4608
+ 231 0
= 4610 231
spec 1126 0 1399
= 4610 1
+ 51 51
= 1 4614
= 4614 1
+ 51 0
s 4617
= 4618 208
add0 51
law 4620
refl 4618
law 4622
subst 4619 4617 51 4621 4623
addS 51 0
law 4625
subst 4616 4618 231 4624 4626
refl 4614
law 4628
subst 4615 4614 231 4627 4629
refl 231
law 4631
subst 1133 231 4614 4630 4632
+ 4614 0
add0 4614
law 4635
+ 1 0
= 4610 4637
refl 4610
law 4639
subst 4638 231 4614 4630 4640
subst 4613 4634 4614 4636 4641
subst 4613 4614 231 4633 4642
mp 4611 4612 4643
intro 4644
mp 1128 4609 4645
+ 4591 51
= 4647 4593
spec 4595 51 1399
= 4647 1
+ 51 4614
+ 51 4651
= 1 4593
= 4593 1
* 4614 4614
= 4655 1
+ 4614 4614
+ 4614 1
+ 51 302
= 4658 4659
+ 2436 1
+ 51 8
= 4661 4662
all 4663
spec 23 51 1399
spec 4664 51 4665
spec 4660 4614 4666
* 51 4614
+ 4668 4668
= 4669 1
+ 4614 4668
= 4671 4658
= 4668 1
+ 964 964
= 4674 1
+ 51 964
= 4676 302
spec 56 51 1399
refl 4676
law 4679
subst 4677 964 51 4678 4680
+ 1 964
= 4674 4682
refl 4674
law 4684
subst 4683 964 51 4678 4685
subst 4675 4676 4614 4681 4686
* 51 302
+ 964 55
= 4688 4689
* 51 8
+ 233 55
= 4691 4692
all 4693
spec 74 51 1399
spec 4694 51 4695
spec 4690 51 4696
subst 4673 4674 4614 4687 4697
refl 4671
law 4699
subst 4672 4668 4614 4698 4700
+ 1 4668
= 4669 4702
refl 4669
law 4704
subst 4703 4668 4614 4698 4705
subst 4670 4671 4657 4701 4706
* 4614 1
+ 55 55
= 4708 4709
spec 2570 51 2571
spec 4710 4614 4711
subst 4656 4669 4657 4707 4712
subst 4656 4657 4652 4667 4713
* 4614 231
= 4715 4708
refl 4715
law 4717
subst 4716 231 4614 4630 4718
* 1 231
= 4593 4720
refl 4593
law 4722
subst 4721 231 4614 4630 4723
subst 4654 4715 4655 4719 4724
subst 4654 4655 4652 4714 4725
subst 4653 4593 4652 4726 4723
+ 4651 51
= 4728 1
+ 4614 51
+ 51 4730
= 4731 302
spec 4660 51 4666
refl 4731
law 4734
subst 4732 4730 4651 4733 4735
+ 4651 1
+ 51 4658
= 4737 4738
spec 4664 4614 4665
spec 4739 51 4740
subst 4729 4731 4652 4736 4741
= 4647 1416
= 4591 1
s 4614
= 1 4730
= 4730 1
s 4634
= 4748 208
refl 4748
law 4750
subst 4749 4634 4614 4636 4751
addS 4614 0
law 4753
subst 4747 4748 4745 4752 4754
refl 4730
law 4756
subst 4746 4730 4745 4755 4757
= 4591 208
refl 4591
law 4760
subst 4759 231 4614 4630 4761
subst 4744 4745 4730 4758 4762
subst 4744 4730 4651 4733 4763
refl 4647
law 4765
subst 4743 4591 4651 4764 4766
subst 4650 4728 4652 4742 4767
subst 4650 4652 4593 4727 4768
mp 4648 4649 4769
intro 4770
mp 4597 4646 4771
= 232 51
imp 4773 89
all 4774
imp 4775 89
spec 196 51 1399
imp 123 893
imp 1037 4778
all 4779
spec 140 231 1399
spec 4780 1 4781
spec 4779 51 4782
mp 893 4783 1399
mp 4586 4784 1399
mp 4776 4777 4785
intro 4786
intro 4787
intro 4788
gen 4789
mp 4590 4772 4790
mp 1139 4582 4791
intro 4792
= 984 142
imp 4794 89
all 4795
imp 4796 89
= 633 978
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4797 4802
imp 4803 89
imp 4804 123
all 4805
imp 4806 1109
imp 893 4807
all 4808
imp 4809 89
imp 1037 4810
imp 4811 89
imp 1119 4812
imp 4812 1119
imp 4814 89
imp 4813 4815
spec 1107 5 1399
mp 4814 1399 1399
intro 4818
intro 4819
mp 4816 4817 4820
intro 4821
dne 4822
mp 1037 1399 1399
imp 350 4437
imp 893 4825
spec 4826 1 1399
mp 893 4827 1399
imp 3948 89
imp 4829 350
spec 974 5 1399
spec 4830 1 4831
imp 4804 89
all 4833
spec 1025 17 1399
= 633 142
imp 4836 89
all 4837
imp 4838 89
spec 196 127 1399
* 369 369
+ 4841 1
= 4842 142
imp 4843 89
all 4844
imp 4845 89
= 633 4841
imp 4847 89
all 4848
imp 4849 89
* 632 632
= 1901 4851
imp 4852 89
all 4853
imp 4854 89
+ 4851 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
= 1901 5
imp 4861 89
all 4862
imp 4863 89
imp 4860 4864
imp 4855 4865
= 4116 17
imp 4867 89
all 4868
imp 4869 89
= 4116 5
imp 4871 89
all 4872
imp 4873 89
imp 123 4874
imp 4870 4875
all 4876
* 183 183
spec 140 369 1399
spec 4877 4878 4879
spec 4866 127 4880
mp 4850 4881 1399
= 4842 410
imp 4883 89
all 4884
imp 4885 89
= 4856 1073
imp 4887 89
all 4888
imp 4889 89
= 1074 5
imp 4891 89
all 4892
imp 4893 89
imp 4894 4860
imp 4890 4895
* 634 634
+ 4897 1
= 4898 17
imp 4899 89
all 4900
imp 4901 89
= 4898 5
imp 4903 89
all 4904
imp 4905 89
imp 123 4906
imp 4902 4907
all 4908
* 1 1
spec 140 4878 1399
spec 4909 4910 4911
spec 4896 127 4912
= 4856 69
imp 4914 89
all 4915
imp 4916 89
imp 3958 4917
imp 3954 4918
= 1901 127
imp 4920 89
all 4921
imp 4922 89
+ 2970 1
= 4924 163
imp 4925 89
all 4926
imp 4927 89
imp 123 4928
imp 4923 4929
all 4930
= 4116 127
imp 4932 89
all 4933
imp 4934 89
* 844 17
+ 4936 1
= 4937 163
imp 4938 89
all 4939
imp 4940 89
imp 123 4941
imp 4935 4942
all 4943
all 4944
spec 172 183 1399
spec 4945 1 4946
spec 4931 183 4947
spec 4919 1 4948
imp 136 3958
imp 1046 4950
= 1901 17
imp 4952 89
all 4953
imp 4954 89
imp 123 4864
imp 4955 4956
all 4957
spec 140 183 1399
spec 4958 5 4959
spec 4951 1 4960
mp 4385 4961 1399
= 984 435
imp 4963 89
all 4964
imp 4965 89
= 1901 978
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4966 4971
imp 4972 89
imp 4973 136
spec 4974 1 1399
mp 4804 4975 1399
mp 123 4962 4976
mp 3948 4949 4977
mp 3948 4978 4977
mp 4886 4913 4979
mp 4797 1399 1399
intro 4981
intro 4982
mp 4803 1399 4983
intro 4984
dne 4985
mp 4797 4980 4986
mp 4846 4882 4987
mp 4839 4840 4988
mp 89 1399 4989
intro 4990
gen 4991
mp 4834 4835 4992
intro 4993
dne 4994
intro 4995
mp 972 4832 4996
mp 219 4828 4997
mp 487 4998 1399
intro 4999
intro 5000
intro 5001
gen 5002
mp 4809 4824 5003
intro 5004
mp 4812 4823 5005
intro 5006
intro 5007
intro 5008
gen 5009
gen 5010
mp 1124 4793 5011
intro 5012
mp 893 1399 1524
imp 1089 89
all 5015
spec 1025 5 1399
= 232 127
imp 5018 89
all 5019
imp 5020 89
imp 895 2972
imp 568 5022
all 5023
imp 5024 89
imp 5021 5025
imp 5026 89
imp 3948 903
imp 5021 5028
imp 952 5029
spec 1041 5 1399
spec 5030 17 5031
mp 1468 5032 1399
mp 1037 5033 1399
= 736 183
imp 5035 89
all 5036
imp 5037 89
imp 201 3948
imp 5038 5039
spec 3961 208 3962
spec 5040 17 5041
imp 136 4565
spec 190 5 1399
spec 5043 1 5044
imp 4804 136
spec 5046 1 1399
mp 1089 5047 1399
mp 123 5045 5048
mp 188 5042 5049
imp 4804 4554
spec 1071 17 1399
mp 5021 1399 1399
intro 5053
intro 5054
mp 5026 1399 5055
intro 5056
dne 5057
mp 5021 5052 5058
spec 5051 1 5059
mp 1089 5060 1399
mp 494 5050 5061
mp 811 5034 5062
mp 5027 5063 1399
mp 89 1399 5064
intro 5065
gen 5066
mp 5016 5017 5067
intro 5068
dne 5069
intro 5070
intro 5071
intro 5072
gen 5073
mp 1099 5014 5074
intro 5075
intro 5076
mp 1103 1399 5077
mp 893 4400 1399
mp 903 5079 1399
imp 4973 123
all 5081
imp 5082 4437
imp 893 5083
spec 5084 1 1399
imp 3208 89
spec 931 1 1399
spec 930 17 5087
= 64 17
spec 485 5 1399
* 5 17
= 5091 1
= 1 69
= 70 2494
spec 66 5 1399
spec 5094 1 5095
refl 59
law 5097
subst 5093 59 64 5096 5098
subst 5092 59 17 1399 5099
mp 5089 5090 5100
intro 5101
mp 487 5088 5102
= 0 17
spec 1422 17 1423
spec 1510 17 1515
mp 1508 5106 1517
mp 5021 5107 1399
mp 564 5105 5108
mp 5104 5109 3209
intro 5110
mp 5086 5103 5111
mp 206 5112 4412
intro 5113
mp 1421 4409 5114
mp 315 4404 5115
= 5 17
imp 2129 89
imp 3948 5118
spec 204 5 1399
spec 5119 17 5120
mp 811 5121 1399
= 70 17
spec 53 5 1399
subst 5123 51 1 3592 5124
subst 5093 59 5 5125 5098
subst 2129 59 17 1399 5126
mp 5117 5122 5127
intro 5128
mp 894 5129 4419
intro 5130
mp 3587 5116 5131
mp 893 5085 5132
= 1074 142
imp 5134 89
all 5135
imp 5136 89
* 127 127
+ 5138 1
= 5139 435
imp 5140 89
all 5141
imp 5142 89
imp 5143 4974
= 1074 583
imp 5145 89
all 5146
imp 5147 89
= 984 583
imp 5149 89
all 5150
imp 5151 89
= 4116 978
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5152 5157
imp 5158 89
imp 5159 123
imp 5148 5160
all 5161
spec 1093 127 1399
spec 5162 5 5163
spec 5144 1 5164
+ 419 1
= 5166 142
imp 5167 89
all 5168
imp 5169 89
= 1074 419
imp 5171 89
all 5172
imp 5173 89
* 142 127
= 5139 5175
imp 5176 89
all 5177
imp 5178 89
+ 5175 1
= 5180 5
imp 5181 89
all 5182
imp 5183 89
= 5139 5
imp 5185 89
all 5186
imp 5187 89
imp 5184 5188
imp 5179 5189
* 142 142
+ 5191 1
= 5192 17
imp 5193 89
all 5194
imp 5195 89
= 5192 5
imp 5197 89
all 5198
imp 5199 89
imp 123 5200
imp 5196 5201
all 5202
spec 140 410 1399
spec 5203 69 5204
spec 5190 127 5205
= 25 17
imp 5207 89
all 5208
imp 5209 89
= 128 142
imp 5211 89
all 5212
imp 5213 89
= 5139 3148
imp 5215 89
all 5216
imp 5217 89
imp 136 5218
imp 5214 5219
= 143 435
imp 5221 89
all 5222
imp 5223 89
= 162 2517
imp 5225 89
all 5226
imp 5227 89
imp 123 5228
imp 5224 5229
all 5230
= 1720 127
imp 5232 89
all 5233
imp 5234 89
= 3383 163
imp 5236 89
all 5237
imp 5238 89
imp 123 5239
imp 5235 5240
all 5241
all 5242
spec 172 5 1399
spec 5243 17 5244
spec 5231 5 5245
spec 5220 5 5246
imp 132 89
imp 706 89
imp 5249 434
spec 221 17 1399
spec 5250 5 5251
mp 5248 5252 1399
mp 446 5247 5253
spec 107 5 1399
mp 5210 5254 5255
mp 5174 5206 5256
= 69 127
= 419 1
imp 5259 5184
spec 125 69 1399
spec 5260 127 5261
mp 5258 5262 1399
mp 5170 5257 5263
mp 5137 5165 5264
mp 4804 5265 1399
intro 5266
gen 5267
mp 4806 5133 5268
mp 487 5269 5102
mp 89 1399 5270
intro 5271
all 5046
spec 5084 5 1399
mp 1037 5274 1399
= 5139 142
imp 5276 89
all 5277
imp 5278 89
= 5192 435
imp 5280 89
all 5281
imp 5282 89
imp 4973 706
imp 5283 5284
spec 5162 17 5163
spec 5285 1 5286
= 5139 419
imp 5288 89
all 5289
imp 5290 89
= 5192 5175
imp 5292 89
all 5293
imp 5294 89
imp 5184 5200
imp 5295 5296
* 435 435
+ 5298 1
= 5299 17
imp 5300 89
all 5301
imp 5302 89
= 5299 5
imp 5304 89
all 5305
imp 5306 89
imp 123 5307
imp 5303 5308
all 5309
spec 140 1073 1399
spec 5310 69 5311
spec 5297 127 5312
= 128 127
imp 5314 89
all 5315
imp 5316 89
= 143 142
imp 5318 89
all 5319
imp 5320 89
= 5192 3148
imp 5322 89
all 5323
imp 5324 89
imp 706 5325
imp 5321 5326
= 3383 2517
imp 5328 89
all 5329
imp 5330 89
imp 123 5331
imp 3423 5332
all 5333
= 3424 127
imp 5335 89
all 5336
imp 5337 89
= 3362 163
imp 5339 89
all 5340
imp 5341 89
imp 123 5342
imp 5338 5343
all 5344
all 5345
spec 172 17 1399
spec 5346 17 5347
spec 5334 17 5348
spec 5327 5 5349
spec 107 17 1399
mp 5317 5350 5351
mp 132 5352 1399
mp 5291 5313 5353
mp 5170 5354 5263
mp 5279 5287 5355
mp 4804 5356 1399
intro 5357
gen 5358
mp 5273 5275 5359
mp 1468 5360 1399
mp 89 1399 5361
intro 5362
mp 215 5272 5363
intro 5364
dne 5365
mp 89 1399 5366
intro 5367
gen 5368
mp 353 1399 5369
intro 5370
dne 5371
intro 5372
mp 450 5373 4482
intro 5374
mp 893 5375 4487
intro 5376
mp 939 5377 4495
intro 5378
mp 354 5379 4500
intro 5380
mp 942 5381 1399
mp 89 1399 5382
intro 5383
gen 5384
mp 944 5080 5385
intro 5386
dne 5387
intro 5388
dne 5389
intro 5390
mp 1099 1399 1399
intro 5392
intro 5393
mp 1101 1399 5394
intro 5395
dne 5396
mp 1099 5391 5397
intro 5398
mp 1101 1399 1521
intro 5400
dne 5401
mp 893 5399 5402
intro 5403
mp 1102 5404 1399
intro 5405
mp 1104 5078 5406
intro 5407
gen 5408
mp 1108 5013 5409
intro 5410
spec 974 1 1399
spec 973 5 5412
= 736 127
imp 5414 89
all 5415
imp 5416 89
spec 196 17 1399
+ 978 1
= 5419 127
imp 5420 89
all 5421
imp 5422 89
= 633 4878
imp 5424 89
all 5425
imp 5426 89
+ 4878 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
imp 5432 3958
imp 5427 5433
* 208 208
spec 4958 5435 4959
spec 5434 17 5436
mp 1086 1399 1399
intro 5438
intro 5439
mp 1088 1399 5440
intro 5441
dne 5442
mp 1086 5437 5443
= 5419 1073
imp 5445 89
all 5446
imp 5447 89
= 5428 5138
imp 5449 89
all 5450
imp 5451 89
imp 5188 5432
imp 5452 5453
= 4842 17
imp 5455 89
all 5456
imp 5457 89
= 4842 5
imp 5459 89
all 5460
imp 5461 89
imp 123 5462
imp 5458 5463
all 5464
spec 140 5435 1399
spec 5465 410 5466
spec 5454 17 5467
= 5428 163
imp 5469 89
all 5470
imp 5471 89
imp 201 5472
imp 811 5473
= 736 142
imp 5475 89
all 5476
imp 5477 89
* 369 17
+ 5479 1
= 5480 3148
imp 5481 89
all 5482
imp 5483 89
imp 123 5484
imp 5478 5485
all 5486
* 632 17
+ 5488 1
= 5489 163
imp 5490 89
all 5491
imp 5492 89
imp 123 5493
imp 1046 5494
all 5495
all 5496
spec 172 208 1399
spec 5497 5 5498
spec 5487 208 5499
spec 5474 5 5500
mp 450 5501 1399
mp 450 5502 1399
mp 5448 5468 5503
mp 1078 5504 1399
mp 5423 5444 5505
mp 5417 5418 5506
intro 5507
mp 937 5413 5508
intro 5509
intro 5510
gen 5511
gen 5512
gen 5513
mp 1094 5411 5514
intro 5515
imp 1089 494
imp 5021 5517
spec 1068 5 1399
spec 5518 1 5519
mp 1037 5520 1399
mp 1003 5521 1399
intro 5522
gen 5523
intro 5524
gen 5525
mp 1072 5516 5526
intro 5527
imp 358 494
spec 630 5 1399
spec 5529 1 5530
= 184 17
imp 5532 89
all 5533
imp 5534 89
spec 196 5 1399
= 1074 17
imp 5537 89
all 5538
imp 5539 89
= 184 1073
imp 5541 89
all 5542
imp 5543 89
= 736 5138
imp 5545 89
all 5546
imp 5547 89
imp 5188 3948
imp 5548 5549
spec 3961 410 3962
spec 5550 5 5551
spec 1064 5 1399
mp 1037 5553 1399
mp 5544 5552 5554
= 1074 410
imp 5556 89
all 5557
imp 5558 89
= 5139 1073
imp 5560 89
all 5561
imp 5562 89
imp 4894 5188
imp 5563 5564
spec 5203 4910 5204
spec 5565 5 5566
= 5139 69
imp 5568 89
all 5569
imp 5570 89
imp 136 5571
imp 132 5572
spec 5243 1 5244
spec 170 5 5574
spec 5573 1 5575
mp 123 5576 1399
mp 123 5577 1399
mp 5559 5567 5578
mp 996 1399 1399
intro 5580
intro 5581
mp 1002 1399 5582
intro 5583
dne 5584
mp 996 5579 5585
mp 5540 5555 5586
mp 5535 5536 5587
intro 5588
mp 215 5531 5589
intro 5590
intro 5591
gen 5592
gen 5593
mp 1069 5528 5594
intro 5595
+ 234 1
= 5597 410
imp 5598 89
all 5599
imp 5600 89
= 7 234
imp 5602 89
all 5603
imp 5604 89
= 184 3838
imp 5606 89
all 5607
imp 5608 89
+ 3838 1
= 5610 5
imp 5611 89
all 5612
imp 5613 89
imp 5614 201
imp 5609 5615
s 55
spec 4388 5617 4389
spec 5616 4910 5618
= 208 5617
= 6 1
imp 5621 201
spec 125 208 1399
spec 5622 5617 5623
= 1 234
= 234 1
spec 15 1 1399
spec 14 51 5627
= 1 1442
s 4637
= 2466 208
add0 1
law 5632
refl 5630
law 5634
subst 5631 4637 1 5633 5635
addS 1 0
law 5637
subst 1443 5630 208 5636 5638
refl 1416
law 5640
subst 5629 1416 208 5639 5641
= 234 208
refl 5617
law 5644
subst 5643 55 1 2559 5645
subst 5626 208 1416 5642 5646
subst 5626 1416 302 5628 5647
subst 5625 5617 302 5648 5645
subst 5621 1416 302 5628 5642
subst 5621 302 5617 5649 5650
mp 5620 5624 5651
mp 5605 5619 5652
= 5610 1073
imp 5654 89
all 5655
imp 5656 89
imp 4894 5614
imp 5657 5658
+ 4249 1
= 5660 17
imp 5661 89
all 5662
imp 5663 89
= 5660 5
imp 5665 89
all 5666
imp 5667 89
imp 123 5668
imp 5664 5669
all 5670
spec 140 5617 1399
spec 5671 4910 5672
spec 5659 4910 5673
= 5610 69
imp 5675 89
all 5676
imp 5677 89
imp 123 5678
imp 311 5679
imp 1037 5680
= 5610 163
imp 5682 89
all 5683
imp 5684 89
imp 123 5685
imp 311 5686
imp 5021 5687
all 5688
all 5689
spec 1058 51 1399
spec 5690 1 5691
spec 5689 1 5692
spec 5681 1 5693
mp 893 5694 1399
mp 893 1518 1399
mp 315 5695 5696
spec 107 1 1399
mp 107 5697 5698
mp 5601 5674 5699
= 4910 4910
= 410 1
imp 5702 4894
spec 125 4910 1399
spec 5703 4910 5704
refl 4910
law 5706
mp 5701 5705 5707
mp 988 5700 5708
mp 5601 5653 5709
intro 5710
gen 5711
mp 1065 5596 5712
intro 5713
= 1048 5488
imp 5715 89
all 5716
imp 5717 89
* 435 127
s 5719
+ 5720 1
* 634 127
= 5721 5722
imp 5723 89
all 5724
imp 5725 89
+ 5722 1
= 5727 5
imp 5728 89
all 5729
imp 5730 89
= 5721 5
imp 5732 89
all 5733
imp 5734 89
imp 5731 5735
imp 5726 5736
* 583 142
s 5738
+ 5739 1
= 5740 17
imp 5741 89
all 5742
imp 5743 89
= 5740 5
imp 5745 89
all 5746
imp 5747 89
imp 123 5748
imp 5744 5749
all 5750
s 163
spec 140 5752 1399
spec 5751 2000 5753
spec 5737 70 5754
+ 161 51
+ 5756 1
= 5757 5488
imp 5758 89
all 5759
imp 5760 89
= 1048 5756
imp 5762 89
all 5763
imp 5764 89
+ 5719 51
= 5721 5766
imp 5767 89
all 5768
imp 5769 89
+ 5766 1
= 5771 5
imp 5772 89
all 5773
imp 5774 89
imp 5775 5735
imp 5770 5776
+ 163 51
spec 5751 5778 5753
spec 5777 2000 5779
= 5752 5778
= 1047 1
imp 5782 5735
spec 125 5752 1399
spec 5783 5778 5784
+ 51 2521
= 1 5756
= 5756 1
+ 2521 51
* 17 142
+ 5790 1
+ 1 5790
= 5791 5792
spec 15 2521 1399
spec 5793 51 5794
= 5756 1416
= 1575 2495
spec 66 127 1399
spec 5797 5 5798
refl 5778
law 5800
subst 5796 163 2521 5799 5801
subst 5788 5789 5786 5795 5802
subst 5787 5778 5786 5803 5801
s 2521
+ 5790 51
= 1 5806
= 5806 1
+ 2521 0
s 5809
+ 5790 0
s 5811
= 5812 208
add0 2521
law 5814
refl 5810
law 5816
subst 5813 5809 2521 5815 5817
addS 2521 0
law 5819
subst 5808 5810 5805 5818 5820
refl 5789
law 5822
subst 5807 5789 5805 5821 5823
= 1047 208
refl 5752
law 5826
subst 5825 163 2521 5799 5827
subst 5782 5805 5789 5824 5828
subst 5782 5789 5786 5795 5829
subst 5782 5786 5778 5804 5830
mp 5781 5785 5831
mp 5765 5780 5832
+ 161 17
+ 5834 1
= 5835 5488
imp 5836 89
all 5837
imp 5838 89
= 5757 5834
imp 5840 89
all 5841
imp 5842 89
+ 5719 127
= 5771 5844
imp 5845 89
all 5846
imp 5847 89
+ 5844 1
= 5849 5
imp 5850 89
all 5851
imp 5852 89
imp 5853 5775
imp 5848 5854
+ 5738 51
+ 5856 1
= 5857 17
imp 5858 89
all 5859
imp 5860 89
= 5857 5
imp 5862 89
all 5863
imp 5864 89
imp 123 5865
imp 5861 5866
all 5867
+ 163 5
spec 140 5778 1399
spec 5868 5869 5870
spec 5855 2000 5871
= 162 161
imp 5873 89
all 5874
imp 5875 89
+ 5719 1
= 5877 5719
imp 5878 89
all 5879
imp 5880 89
+ 5719 5
= 5771 5882
imp 5883 89
all 5884
imp 5885 89
imp 315 5886
imp 5881 5887
+ 5738 1
= 5889 5738
imp 5890 89
all 5891
imp 5892 89
+ 5738 17
+ 5894 1
+ 5738 5
= 5895 5896
imp 5897 89
all 5898
imp 5899 89
imp 123 5900
imp 5893 5901
all 5902
* 590 435
+ 5904 1
= 5905 127
imp 5906 89
all 5907
imp 5908 89
+ 5904 17
+ 5910 1
= 5911 150
imp 5912 89
all 5913
imp 5914 89
imp 123 5915
imp 5909 5916
all 5917
all 5918
spec 159 163 1399
spec 5919 163 5920
spec 5903 51 5921
spec 5888 5 5922
spec 107 163 1399
mp 5876 5923 5924
mp 311 5925 1399
mp 5843 5872 5926
= 5869 2000
= 5834 1
imp 5929 5853
spec 125 5869 1399
spec 5930 2000 5931
+ 5 2521
= 1 5488
= 5488 1
* 2376 5
* 2579 17
= 5937 1
+ 233 163
+ 3837 161
= 5940 1
+ 5 163
+ 17 161
= 5943 25
refl 5942
law 5945
subst 5944 163 2521 5799 5946
+ 1 161
= 5940 5948
spec 56 5 1399
refl 5939
law 5951
subst 5949 233 5 5950 5952
subst 5941 5942 5933 5947 5953
* 2579 1
+ 55 1575
= 5955 5956
spec 2570 127 2571
spec 5957 5 5958
subst 5938 5939 5933 5954 5959
= 5488 2494
= 632 1
= 1 2390
= 2390 1
+ 127 0
s 5965
+ 142 0
s 5967
= 5968 208
add0 127
law 5970
refl 5966
law 5972
subst 5969 5965 127 5971 5973
addS 127 0
law 5975
subst 5964 5966 369 5974 5976
refl 2388
law 5978
subst 5963 2388 369 5977 5979
subst 5962 2388 2376 2396 5980
refl 2000
law 5982
subst 5961 369 2376 5981 5983
subst 5935 5936 5933 5960 5984
subst 5934 2000 5933 5985 5983
+ 2521 5
spec 5793 5 5794
= 5834 42
refl 5869
law 5990
subst 5989 163 2521 5799 5991
subst 5929 5987 5933 5988 5992
subst 5929 5933 2000 5986 5993
mp 5928 5932 5994
mp 5839 5927 5995
mp 5761 5833 5996
mp 5718 5755 5997
= 1901 142
imp 5999 89
all 6000
imp 6001 89
= 5727 3148
imp 6003 89
all 6004
imp 6005 89
imp 136 6006
imp 6002 6007
= 4116 435
imp 6009 89
all 6010
imp 6011 89
= 4937 2517
imp 6013 89
all 6014
imp 6015 89
imp 123 6016
imp 6012 6017
all 6018
+ 1621 1
= 6020 127
imp 6021 89
all 6022
imp 6023 89
* 1621 17
+ 6025 1
= 6026 163
imp 6027 89
all 6028
imp 6029 89
imp 123 6030
imp 6024 6031
all 6032
all 6033
spec 172 369 1399
spec 6034 17 6035
spec 6019 5 6036
spec 6008 1 6037
mp 1046 6038 1399
mp 123 6039 1399
mp 5493 5998 6040
intro 6041
intro 6042
intro 6043
gen 6044
gen 6045
gen 6046
gen 6047
mp 1059 5714 6048
intro 6049
imp 4220 89
imp 5118 903
imp 6051 6052
imp 952 6053
spec 1032 5 1399
spec 6054 1 6055
mp 926 6056 1399
= 51 5
spec 3588 5 3589
mp 1037 6059 1399
subst 1113 5 51 1399 2489
mp 6058 6060 6061
intro 6062
mp 1028 6057 6063
spec 5119 1 5120
mp 201 6065 1399
mp 202 6064 6066
intro 6067
intro 6068
intro 6069
gen 6070
gen 6071
mp 1042 6050 6072
intro 6073
mp 899 1399 1399
intro 6075
intro 6076
mp 901 1399 6077
intro 6078
dne 6079
spec 898 5 6080
mp 926 6081 1399
mp 1028 6082 1399
mp 119 1399 6083
intro 6084
intro 6085
intro 6086
intro 6087
gen 6088
gen 6089
mp 1033 6074 6090
intro 6091
= 984 183
imp 6093 89
all 6094
imp 6095 89
+ 270 1
= 6097 978
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 1025 6107
all 6108
= 984 0
imp 6110 89
all 6111
imp 6112 89
= 302 978
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6113 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
ind 1025
spec 6121 0 1399
mp 971 6125 1399
intro 6126
mp 6123 6124 6127
= 984 632
imp 6129 89
all 6130
imp 6131 89
+ 855 1
= 6133 978
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 1089 6143
spec 1021 5 1399
spec 6144 1 6145
mp 1003 6146 1399
mp 1019 1399 6147
intro 6148
gen 6149
mp 1024 1399 6150
intro 6151
dne 6152
intro 6153
gen 6154
mp 6109 6128 6155
mp 1026 6092 6156
intro 6157
= 5419 183
imp 6159 89
all 6160
imp 6161 89
s 6
* 6163 6163
= 6097 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
spec 1017 208 1399
* 270 270
= 7 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 5432 6178
imp 6179 89
= 8 4878
imp 6181 89
all 6182
imp 6183 89
= 978 1
imp 6184 6185
imp 5432 6186
spec 229 5435 1399
spec 6187 6 6188
= 1009 5
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
= 8 369
imp 6195 89
all 6196
imp 6197 89
imp 6194 6198
spec 974 6 1399
spec 6199 5435 6200
mp 6102 6201 1399
mp 6162 6189 6202
mp 1000 1399 1399
intro 6204
intro 6205
mp 1002 1399 6206
intro 6207
dne 6208
mp 1000 6203 6209
spec 991 208 1399
subst 6180 5435 6 6210 6211
mp 6171 6172 6212
intro 6213
mp 1019 1399 6214
intro 6215
spec 1017 1 1399
= 25 183
imp 6218 89
all 6219
imp 6220 89
imp 136 4894
imp 1078 6222
= 5139 17
imp 6224 89
all 6225
imp 6226 89
imp 123 5188
imp 6227 6228
all 6229
spec 140 4910 1399
spec 6230 5 6231
spec 6223 6 6232
mp 996 6233 5585
spec 117 5 1399
mp 6221 6234 6235
mp 6096 1399 6236
mp 6101 6237 1399
intro 6238
mp 6104 6217 6239
intro 6240
mp 1019 1399 6241
intro 6242
mp 6102 6216 6243
intro 6244
dne 6245
intro 6246
gen 6247
gen 6248
mp 1022 6158 6249
intro 6250
spec 107 4910 1399
mp 988 1399 6252
spec 982 1 1399
mp 982 6253 6254
intro 6255
gen 6256
mp 992 6251 6257
intro 6258
s 4910
+ 1 1
+ 6260 6261
= 6262 5435
spec 980 6261 1399
+ 5 5
+ 976 6265
= 6266 1
+ 1 4910
+ 1 6268
+ 51 6269
= 1 978
* 302 302
* 2436 2436
= 6273 1
+ 302 6268
spec 4664 1 4665
spec 4663 6268 6276
* 1 302
+ 4688 6278
* 51 2436
* 5 2436
+ 6280 6281
= 6282 1
+ 302 6278
+ 2436 6281
= 6285 4661
= 6281 1
+ 52 4910
+ 2645 410
+ 1 410
= 6289 6290
refl 6288
law 6292
subst 6291 52 1 2663 6293
spec 2670 1 2671
subst 6287 6288 6268 6294 6295
refl 6284
law 6297
subst 6286 6278 6268 6296 6298
+ 1 6281
= 6282 6300
= 6280 1
+ 964 233
= 6303 1
+ 51 55
+ 51 233
= 6306 302
refl 6305
law 6308
subst 6307 55 1 2559 6309
+ 1 233
= 6303 6311
refl 4689
law 6313
subst 6312 964 51 4678 6314
subst 6304 6305 302 6310 6315
spec 4690 1 4696
subst 6302 4689 302 6316 6317
refl 6279
law 6319
subst 6301 4688 302 6318 6320
subst 6283 6284 6275 6299 6321
spec 2570 1 2571
spec 2569 302 6323
subst 6274 6279 6275 6322 6324
subst 6274 6275 6270 6277 6325
* 302 208
* 2436 6
= 6328 2567
refl 6327
law 6330
subst 6329 208 302 5650 6331
* 1 6
= 978 6333
refl 5435
law 6335
subst 6334 208 302 5650 6336
subst 6185 6327 6272 6332 6337
subst 6185 6272 6270 6326 6338
subst 6271 5435 6270 6339 6336
+ 51 4910
+ 6341 6261
+ 51 410
+ 6343 6265
= 6344 1
+ 4910 6261
+ 51 6346
+ 410 6265
+ 51 6348
= 6349 302
= 6348 1
+ 4910 1
+ 1 6352
+ 410 5
+ 5 6354
= 6355 8
= 984 6290
spec 15 4910 1399
spec 6357 1 6358
refl 6353
law 6360
subst 6356 6352 6268 6359 6361
+ 410 8
+ 5 984
= 6363 6364
+ 1073 8
+ 5 1074
= 6366 6367
all 6368
spec 34 4910 1399
spec 6369 1 6370
spec 6365 1 6371
subst 6351 6353 6269 6362 6372
refl 6347
law 6374
subst 6350 6346 6269 6373 6375
+ 6343 1
+ 51 984
= 6377 6378
spec 4664 4910 4665
spec 6379 6261 6380
subst 6345 6347 6270 6376 6381
+ 1 6265
= 6266 6383
= 976 1
+ 4910 51
spec 6357 51 6358
+ 410 51
= 1 6388
= 6388 1
+ 4910 0
s 6391
+ 410 0
s 6393
= 6394 208
add0 4910
law 6396
refl 6392
law 6398
subst 6395 6391 4910 6397 6399
addS 4910 0
law 6401
subst 6390 6392 6260 6400 6402
refl 6386
law 6404
subst 6389 6386 6260 6403 6405
subst 6385 6386 6341 6387 6406
refl 6262
law 6408
subst 6384 6260 6341 6407 6409
subst 6267 6342 6270 6382 6410
subst 6267 6270 5435 6340 6411
mp 6263 6264 6412
intro 6413
gen 6414
mp 983 6259 6415
intro 6416
imp 219 89
spec 630 1 1399
spec 629 5 6419
mp 6418 6420 1399
mp 201 1399 6421
intro 6422
dne 6423
intro 6424
gen 6425
gen 6426
mp 975 6417 6427
intro 6428
+ 958 0
= 6430 0
spec 961 0 1399
= 6430 1
+ 0 0
add0 0
law 6435
= 6430 4637
mul0 0
law 6438
refl 6430
law 6440
subst 6437 958 0 6439 6441
subst 6433 6434 0 6436 6442
mp 6431 6432 6443
intro 6444
mp 963 1399 6445
= 4617 964
spec 966 0 1399
= 4617 1
= 1 964
refl 964
law 6451
subst 6450 964 51 4678 6452
subst 6449 51 964 6453 4621
mp 6447 6448 6454
intro 6455
mp 968 6446 6456
intro 6457
mp 971 6429 6458
intro 6459
* 142 59
= 6461 17
spec 3199 59 1399
* 435 69
= 6464 1
* 3148 1
* 3382 5
= 6467 1
= 6467 64
refl 6466
law 6470
subst 6469 3148 127 1399 6471
subst 6468 324 17 1399 6472
= 1 6467
* 3382 1
* 435 70
= 6475 6476
* 3429 1
* 583 59
= 6478 6479
all 6480
spec 86 142 1399
spec 6481 5 6482
spec 6477 1 6483
subst 6474 6466 6461 6484 6471
subst 6465 6466 17 6473 6485
mp 6462 6463 6486
intro 6487
mp 3201 1399 6488
intro 6489
gen 6490
mp 327 1399 6491
intro 6492
dne 6493
mp 1579 1399 6494
intro 6495
gen 6496
mp 327 1399 6497
intro 6498
dne 6499
intro 6500
intro 6501
gen 6502
gen 6503
gen 6504
mp 957 6460 6505
intro 6506
spec 915 1 1399
mp 893 6508 1399
mp 903 6509 1399
imp 494 89
imp 893 6511
imp 6512 89
imp 6513 89
imp 487 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
spec 6517 1 1399
spec 930 5 5087
mp 354 6521 1399
= 0 5
spec 1422 5 1423
spec 1510 5 1515
mp 1508 6525 1517
mp 1037 6526 1399
mp 311 6524 6527
mp 6523 6528 3630
intro 6529
mp 928 6522 6530
mp 206 6531 4412
intro 6532
mp 1421 4409 6533
mp 315 4404 6534
mp 3587 6535 4421
mp 893 1399 6536
spec 225 1 1399
spec 224 5 6538
mp 928 3625 6530
mp 219 6539 6540
mp 904 6541 1399
mp 450 6537 6542
intro 6543
mp 939 4456 6544
intro 6545
mp 942 6520 6546
intro 6547
intro 6548
mp 904 1399 1399
intro 6550
intro 6551
mp 906 1399 6552
intro 6553
dne 6554
mp 904 6549 6555
intro 6556
mp 895 1399 1399
intro 6558
intro 6559
mp 906 1399 6560
intro 6561
dne 6562
mp 895 6557 6563
intro 6564
mp 907 1399 1399
intro 6566
intro 6567
mp 909 1399 6568
intro 6569
dne 6570
mp 907 6565 6571
intro 6572
mp 909 1399 4458
intro 6574
dne 6575
mp 354 6573 6576
intro 6577
mp 910 6578 1399
mp 6519 1399 6579
intro 6580
gen 6581
mp 912 6510 6582
intro 6583
dne 6584
intro 6585
intro 6586
gen 6587
mp 948 6507 6588
intro 6589
+ 163 1
= 6591 17
imp 6592 89
all 6593
imp 6594 89
= 128 163
imp 6596 89
all 6597
imp 6598 89
= 143 161
imp 6600 89
all 6601
imp 6602 89
= 162 5
imp 6604 89
all 6605
imp 6606 89
imp 6607 706
imp 6603 6608
imp 123 1724
imp 3243 6610
all 6611
spec 140 17 1399
spec 6612 70 6613
spec 6609 5 6614
= 143 3148
imp 6616 89
all 6617
imp 6618 89
imp 315 6619
spec 345 17 1399
spec 6620 1 6621
mp 315 6622 4415
mp 6599 6615 6623
= 163 1
imp 6625 6607
spec 125 70 1399
spec 6626 5 6627
mp 923 6628 1399
mp 6595 6624 6629
intro 6630
* 17 0
mul0 17
law 6633
= 163 324
refl 70
law 6636
subst 6635 1 0 1399 6637
subst 6625 6632 0 6634 6638
= 1 163
subst 6640 70 5 1399 6637
subst 2129 70 0 6639 6641
mp 927 1399 6642
intro 6643
mp 207 6631 6644
mp 132 1399 6645
intro 6646
gen 6647
mp 925 1399 6648
intro 6649
dne 6650
intro 6651
intro 6652
gen 6653
gen 6654
mp 936 6590 6655
intro 6656
mp 206 1399 3653
intro 6658
intro 6659
intro 6660
gen 6661
gen 6662
mp 932 6657 6663
intro 6664
spec 49 1 1399
* 0 5
= 1 6667
refl 48
law 6669
subst 6668 48 5 1399 6670
subst 2129 48 0 6666 6671
mp 927 1399 6672
intro 6673
gen 6674
mp 919 1399 6675
intro 6676
dne 6677
intro 6678
gen 6679
mp 922 6665 6680
intro 6681
imp 1113 89
imp 6683 89
imp 895 6684
imp 6685 89
imp 6686 89
imp 487 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
spec 6690 1 1399
mp 904 6558 1399
intro 6694
mp 907 4456 6695
intro 6696
mp 910 6693 6697
intro 6698
mp 6692 1399 6699
intro 6700
dne 6701
intro 6702
intro 6703
gen 6704
mp 899 1519 6705
intro 6706
mp 902 1399 6707
intro 6708
dne 6709
intro 6710
intro 6711
gen 6712
mp 916 6682 6713
intro 6714
imp 1196 89
all 6716
imp 6717 89
imp 888 6718
all 6719
imp 1170 89
all 6721
imp 6722 89
ind 888
spec 6721 51 1399
mp 301 6725 1399
intro 6726
mp 6723 6724 6727
imp 2792 89
all 6729
imp 6730 89
spec 6729 58 1399
s 5722
+ 6733 1
= 6734 2743
imp 6735 89
all 6736
imp 6737 89
+ 2748 5722
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 2740 6747
imp 6748 89
imp 6749 89
imp 247 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 1230 6758
spec 884 5 1399
spec 6759 1 6760
mp 843 6761 1399
mp 882 6732 6762
intro 6763
mp 6731 1399 6764
intro 6765
gen 6766
mp 887 1399 6767
intro 6768
dne 6769
intro 6770
gen 6771
mp 6720 6728 6772
mp 889 6715 6773
intro 6774
* 634 142
s 6776
+ 6777 1
= 6778 2743
imp 6779 89
all 6780
imp 6781 89
+ 2748 6776
= 17 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
imp 6790 89
imp 2740 6791
imp 6792 89
imp 6793 89
imp 247 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
* 844 435
s 6803
+ 6804 1
= 6805 2854
imp 6806 89
all 6807
imp 6808 89
+ 2859 6803
= 17 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
imp 6817 89
imp 2851 6818
imp 6819 89
imp 6820 89
imp 247 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
= 7 452
imp 6830 89
all 6831
imp 6832 89
* 1 452
+ 6834 5
= 583 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 266
imp 2848 6843
all 6844
all 6845
imp 6846 89
imp 6817 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 599 266
imp 2924 6855
all 6856
all 6857
imp 6858 89
imp 2943 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
= 794 763
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 760 6872
imp 6873 89
imp 6874 266
imp 754 6875
all 6876
all 6877
imp 6878 89
imp 750 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
all 6887
all 6888
spec 786 5 1399
spec 6889 1 6890
spec 784 369 6891
spec 6867 5479 6892
* 1621 583
s 6894
+ 6895 1
= 6896 2930
imp 6897 89
all 6898
imp 6899 89
+ 2935 6894
= 17 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6900 6906
imp 6907 89
imp 6908 89
imp 2927 6909
imp 6910 89
imp 6911 89
imp 247 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
s 1681
= 184 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 286
all 6926
all 6927
* 1689 590
s 6929
+ 6930 1
s 1689
* 6932 5
s 6933
= 6931 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 6929
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
imp 6947 89
imp 6928 6948
imp 6949 89
imp 6950 89
imp 247 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
= 127 240
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 238 6964
imp 6965 89
= 435 278
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 276 6971
imp 6972 89
imp 3774 6973
imp 2924 6974
all 6975
all 6976
= 127 6901
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6900 6982
imp 6983 89
imp 6984 89
imp 6977 6985
imp 6986 89
imp 6987 89
imp 6966 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
spec 6957 5 1399
spec 6991 1 1399
= 232 4249
imp 6996 89
all 6997
imp 6998 89
+ 4254 51
= 142 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
= 302 844
imp 7008 89
all 7009
imp 7010 89
= 302 1621
imp 7012 89
all 7013
imp 7014 89
* 51 142
s 7016
= 7 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 5
= 435 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 7030 4244
imp 7015 7031
spec 6845 0 1399
spec 7032 51 7033
spec 306 435 1399
mp 7011 7034 7035
mp 7007 7036 1399
mp 247 1399 7037
= 5 590
imp 7039 89
* 270 435
s 7041
= 269 7042
imp 7043 89
all 7044
imp 7045 89
* 1 7042
+ 7047 267
= 583 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
= 6097 1689
imp 7056 89
all 7057
imp 7058 89
= 1009 1733
imp 7060 89
all 7061
imp 7062 89
* 1008 583
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 590 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
* 1008 142
s 7079
= 7 7080
imp 7081 89
all 7082
imp 7083 89
* 1 7080
+ 7085 5
= 435 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7084 7091
imp 7092 89
imp 7078 7093
imp 7063 7094
imp 770 6842
imp 6925 7096
all 7097
spec 7098 6 1399
spec 7095 58 7099
= 1009 6
imp 7101 89
all 7102
imp 7103 89
imp 3948 7104
spec 190 6 1399
spec 7105 590 7106
mp 1355 7107 1399
mp 7059 7100 7108
= 736 794
imp 7110 89
all 7111
imp 7112 89
* 369 583
s 7114
= 7 7115
imp 7116 89
all 7117
imp 7118 89
* 1 7115
+ 7120 5
= 590 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7119 7126
imp 7127 89
= 3895 7065
imp 7129 89
all 7130
imp 7131 89
+ 7070 2000
= 590 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7128 7140
imp 7113 7141
* 270 590
s 7143
= 269 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 267
= 761 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 770 7157
imp 1685 7158
all 7159
spec 7160 5 1399
spec 7142 1 7161
mp 1355 7162 1399
all 7098
s 1725
= 184 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 804
all 7170
all 7171
= 736 1733
imp 7173 89
all 7174
imp 7175 89
imp 695 7128
imp 7176 7177
imp 7172 7178
s 1950
= 184 7180
imp 7181 89
all 7182
imp 7183 89
* 183 794
s 7185
= 7 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 5
= 1681 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 770
imp 7184 7200
all 7201
all 7202
imp 6842 770
imp 6925 7204
imp 7203 7205
all 7206
* 183 1681
s 7208
= 7 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 5
= 1725 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 803
imp 582 7223
all 7224
all 7225
imp 599 803
imp 811 7227
imp 7226 7228
all 7229
all 7230
* 183 1725
s 7232
= 7 7233
imp 7234 89
all 7235
imp 7236 89
* 1 7233
+ 7238 5
= 1950 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7237 7244
imp 7245 89
= 1681 592
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 589 7251
imp 7252 89
imp 7246 7253
imp 582 7254
all 7255
all 7256
= 761 714
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 712 7262
imp 7263 89
imp 7264 7199
imp 811 7265
imp 7257 7266
all 7267
all 7268
all 7269
* 183 1950
s 7271
= 7 7272
imp 7273 89
all 7274
imp 7275 89
v n13
* 1 7272
+ 7278 5
= 7277 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7276 7284
imp 7285 89
imp 7286 599
imp 582 7287
all 7288
all 7289
imp 818 7222
imp 811 7291
imp 7290 7292
all 7293
all 7294
all 7295
all 7296
v n14
= 7298 796
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 793 7303
imp 7304 89
imp 7305 599
imp 582 7306
all 7307
all 7308
= 1950 592
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 589 7314
imp 7315 89
imp 818 7316
imp 811 7317
imp 7309 7318
all 7319
all 7320
all 7321
all 7322
all 7323
spec 827 435 1399
spec 7324 142 7325
spec 7297 127 7326
spec 7270 17 7327
spec 7231 1621 7328
spec 7207 5 7329
spec 7179 1 7330
mp 7164 7331 1399
mp 2848 7332 1399
mp 266 7333 1399
mp 6842 7163 7334
mp 7055 7109 7335
intro 7336
= 25 761
imp 7338 89
all 7339
imp 7340 89
imp 5118 3948
imp 136 7342
spec 225 5 1399
spec 7343 590 7344
spec 4566 590 4567
mp 2848 7346 1399
mp 7341 7345 7347
mp 7040 7348 1399
mp 1355 7337 7349
mp 285 1399 7350
intro 7351
* 6 17
s 7353
+ 7354 1
* 6163 142
s 7356
= 7355 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 7353
= 435 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
subst 1113 5 590 1399 2489
+ 1735 1
s 1733
* 7373 142
s 7374
= 7372 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 1734
= 435 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
* 1689 127
s 7389
= 7 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 5
= 142 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
= 6020 7390
imp 7404 89
all 7405
imp 7406 89
+ 7395 590
= 142 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
+ 1689 1
* 1733 142
s 7417
= 7416 7418
imp 7419 89
all 7420
imp 7421 89
* 1 7418
+ 7423 761
= 435 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
= 7 7418
imp 7432 89
all 7433
imp 7434 89
+ 7423 5
= 435 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
= 590 1
imp 7443 7444
imp 7431 7445
* 6921 435
s 7447
= 184 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 17
= 583 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
= 7 7448
imp 7462 89
all 7463
imp 7464 89
+ 7453 5
= 583 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
imp 7473 119
imp 7461 7474
all 7475
= 184 7115
imp 7477 89
all 7478
imp 7479 89
+ 7120 17
= 590 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7128 119
imp 7488 7489
all 7490
all 7491
= 761 533
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 531 7497
imp 7498 89
= 761 688
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 687 7504
imp 7505 89
imp 7506 119
imp 7499 7507
all 7508
all 7509
all 7510
spec 701 127 1399
spec 7511 17 7512
spec 7492 590 7513
spec 7476 583 7514
spec 7446 1 7515
* 1689 435
s 7517
= 6020 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 590
= 583 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
= 7416 1689
imp 7532 89
all 7533
imp 7534 89
+ 1733 1
= 7536 1733
imp 7537 89
all 7538
imp 7539 89
* 1733 583
s 7541
= 7 7542
imp 7543 89
all 7544
imp 7545 89
* 1 7542
+ 7547 5
= 590 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7546 7553
imp 7554 89
imp 7555 7443
imp 7540 7556
spec 7098 590 1399
spec 7557 583 7558
spec 107 1621 1399
mp 7535 7559 7560
mp 7531 7561 1399
mp 7415 7516 7562
= 184 496
imp 7564 89
all 7565
imp 7566 89
* 1 496
+ 7568 17
= 435 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
subst 7576 5 590 1399 1399
mp 7403 7563 7577
subst 7388 583 1 7578 1399
subst 7370 590 5 7371 7579
mp 285 1399 7580
intro 7581
mp 7040 7352 7582
intro 7583
dne 7584
intro 7585
intro 7586
gen 7587
gen 7588
mp 2851 1399 7589
mp 6817 7590 1399
intro 7591
mp 6820 7038 7592
intro 7593
mp 6823 6995 7594
intro 7595
mp 6993 6994 7596
intro 7597
intro 7598
mp 6846 1399 1399
intro 7600
intro 7601
mp 6848 1399 7602
intro 7603
dne 7604
mp 6846 7599 7605
intro 7606
mp 6817 1399 1399
intro 7608
intro 7609
mp 6848 1399 7610
intro 7611
dne 7612
mp 6817 7607 7613
intro 7614
mp 6849 7615 1399
mp 6959 1399 7616
intro 7617
gen 7618
mp 6851 1399 7619
intro 7620
dne 7621
mp 6920 1399 7622
intro 7623
gen 7624
mp 6854 6893 7625
intro 7626
dne 7627
intro 7628
mp 750 1399 1399
intro 7630
intro 7631
mp 833 1399 7632
intro 7633
dne 7634
mp 750 7629 7635
intro 7636
mp 831 1399 1399
intro 7638
intro 7639
mp 833 1399 7640
intro 7641
dne 7642
mp 831 7637 7643
intro 7644
mp 834 1399 1399
intro 7646
intro 7647
mp 836 1399 7648
intro 7649
dne 7650
mp 834 7645 7651
intro 7652
mp 836 1399 4196
intro 7654
dne 7655
mp 247 7653 7656
intro 7657
mp 837 7658 1399
mp 6829 1399 7659
intro 7660
gen 7661
mp 839 1399 7662
intro 7663
dne 7664
mp 6802 1399 7665
intro 7666
gen 7667
mp 842 1399 7668
intro 7669
dne 7670
intro 7671
gen 7672
gen 7673
mp 885 6775 7674
intro 7675
* 369 590
s 7677
= 7 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 5
= 761 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 7691 89
all 7692
imp 803 89
all 7694
imp 7695 89
= 1681 259
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 257 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
all 7706
spec 406 583 1399
spec 7707 435 7708
spec 7696 5 7709
= 184 7678
imp 7711 89
all 7712
imp 7713 89
+ 7683 17
= 761 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
* 632 761
s 7723
= 7 7724
imp 7725 89
all 7726
imp 7727 89
* 1 7724
+ 7729 5
= 794 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
* 632 583
s 7738
= 184 7739
imp 7740 89
all 7741
imp 7742 89
* 1 7739
+ 7744 17
= 590 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7743 7750
imp 7751 89
= 7 7739
imp 7753 89
all 7754
imp 7755 89
+ 7744 5
= 590 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 119
imp 7752 7765
* 634 590
s 7767
= 184 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 17
= 761 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
= 7 7768
imp 7782 89
all 7783
imp 7784 89
+ 7773 5
= 761 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 119
imp 7781 7794
all 7795
* 369 761
s 7797
= 184 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 17
= 794 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
= 7 7798
imp 7812 89
all 7813
imp 7814 89
+ 7803 5
= 794 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7815 7821
imp 7822 89
imp 7823 119
imp 7811 7824
all 7825
all 7826
= 1681 533
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 531 7832
imp 7833 89
= 1681 688
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 687 7839
imp 7840 89
imp 7841 119
imp 7834 7842
all 7843
all 7844
all 7845
spec 701 435 1399
spec 7846 142 7847
spec 7827 17 7848
spec 7796 1 7849
spec 7766 5 7850
= 633 435
imp 7852 89
all 7853
imp 7854 89
imp 7737 7764
imp 7855 7856
imp 754 7200
all 7858
spec 7859 17 1399
spec 7857 1 7860
mp 5478 7861 1399
mp 7691 7862 1399
mp 3894 7851 7863
mp 4082 7864 1399
subst 7737 1 5 7865 1399
mp 7722 1399 7866
intro 7867
gen 7868
mp 7693 7710 7869
intro 7870
dne 7871
intro 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
gen 7879
gen 7880
gen 7881
mp 828 7676 7882
intro 7883
imp 434 354
imp 315 7885
all 7886
+ 435 17
+ 7888 1
= 7889 5
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
imp 7896 89
imp 315 7897
imp 7898 89
imp 7899 89
all 7900
+ 583 127
+ 7902 1
= 7903 5
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 357 7908
imp 7909 89
imp 7910 89
imp 315 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
spec 367 128 1399
spec 7916 5 7917
imp 803 266
imp 1200 7919
all 7920
all 7921
imp 7922 89
imp 1291 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 770 721
imp 754 7932
all 7933
all 7934
imp 7935 89
all 7936
= 8 435
imp 7938 89
all 7939
imp 7940 89
imp 7941 354
imp 315 7942
all 7943
= 3424 5
imp 7945 89
all 7946
imp 7947 89
imp 803 721
imp 1200 7949
all 7950
all 7951
imp 7952 89
all 7953
imp 7954 89
imp 7948 7955
imp 7944 7956
imp 315 7957
= 3436 5
imp 7959 89
all 7960
imp 7961 89
imp 7199 721
imp 582 7963
all 7964
all 7965
imp 7966 89
all 7967
imp 7968 89
imp 7962 7969
imp 357 7970
imp 315 7971
all 7972
= 1725 592
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 589 7978
imp 7979 89
imp 7980 721
imp 582 7981
all 7982
all 7983
imp 7984 89
all 7985
imp 7986 89
imp 3944 7987
imp 357 7988
imp 315 7989
all 7990
all 7991
spec 734 142 1399
spec 7992 127 7993
spec 7973 17 7994
spec 7958 1 7995
mp 315 7996 1399
mp 7887 7997 1399
= 1720 7888
imp 7999 89
all 8000
imp 8001 89
= 3424 7902
imp 8003 89
all 8004
imp 8005 89
imp 7907 7948
imp 8006 8007
= 3436 17
imp 8009 89
all 8010
imp 8011 89
imp 123 7962
imp 8012 8013
all 8014
spec 140 142 1399
spec 8015 2545 8016
spec 8008 1 8017
= 2545 2545
spec 8000 5 1399
refl 2545
law 8021
mp 8019 8020 8022
intro 8023
mp 8002 8018 8024
mp 7893 8025 1399
mp 1724 7998 8026
imp 7199 266
imp 1355 8028
all 8029
all 8030
imp 8031 89
imp 2144 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
= 633 6733
imp 8041 89
all 8042
imp 8043 89
* 1 6733
+ 8045 142
= 5 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
= 142 6835
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 6833 8058
imp 8059 89
= 127 6835
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 6833 8065
imp 8066 89
imp 8060 8067
imp 1200 8068
all 8069
all 8070
imp 8071 89
imp 8053 8072
imp 8073 89
imp 8074 89
all 8075
imp 7941 487
imp 315 8077
all 8078
= 8 583
imp 8080 89
all 8081
imp 8082 89
imp 8083 568
imp 315 8084
all 8085
* 844 142
s 8087
= 184 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 17
= 5 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
= 435 592
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 589 8106
imp 8107 89
imp 8108 606
imp 1355 8109
all 8110
all 8111
imp 8112 89
imp 8101 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 350 8118
imp 8086 8119
imp 564 8120
imp 350 439
imp 315 8122
all 8123
= 5 4075
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 4074 8129
imp 8130 89
= 583 763
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 760 8136
imp 8137 89
= 127 763
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 760 8143
imp 8144 89
imp 8138 8145
imp 582 8146
all 8147
all 8148
imp 8149 89
imp 8131 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 434 8155
imp 8124 8156
imp 430 8157
all 8158
spec 622 1 1399
spec 621 5 8160
spec 8159 127 8161
spec 8121 17 8162
mp 311 8163 1399
mp 8079 8164 1399
= 7903 17
imp 8166 89
all 8167
imp 8168 89
= 128 7902
imp 8170 89
all 8171
imp 8172 89
+ 590 142
= 143 8174
imp 8175 89
all 8176
imp 8177 89
+ 8174 1
= 8179 5
imp 8180 89
all 8181
imp 8182 89
imp 8183 706
imp 8178 8184
spec 6612 7888 6613
spec 8185 5 8186
+ 17 435
= 8188 7888
spec 8171 435 1399
+ 1 127
= 128 8191
spec 15 17 1399
spec 8192 435 8193
mp 8189 8190 8194
intro 8195
mp 8173 8187 8196
mp 8169 8197 1399
mp 132 8165 8198
= 4116 1623
imp 8200 89
all 8201
imp 8202 89
+ 1628 583
= 17 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
imp 7222 266
imp 1617 8212
all 8213
all 8214
imp 8215 89
imp 8211 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
spec 8222 1 1399
imp 803 8067
imp 1200 8226
all 8227
all 8228
imp 8229 89
imp 8053 8230
imp 8231 89
spec 8035 17 1399
mp 8053 1399 1399
= 435 7121
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 7119 8239
imp 8240 89
= 142 7121
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 7119 8246
imp 8247 89
imp 8241 8248
imp 3940 8249
= 435 763
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 760 8255
imp 8256 89
imp 8138 8257
imp 1617 8258
all 8259
spec 8260 5 1399
spec 8250 1 8261
mp 1200 8262 1399
* 369 794
s 8264
= 7 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 5
= 1681 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
imp 8278 8241
imp 3940 8279
imp 7222 8138
imp 1617 8281
all 8282
spec 8283 5 1399
spec 8280 1 8284
mp 1200 8285 1399
mp 803 8286 1399
mp 8060 8263 8287
intro 8288
intro 8289
gen 8290
gen 8291
mp 8229 8234 8292
intro 8293
mp 8232 8233 8294
intro 8295
mp 8037 8225 8296
intro 8297
intro 8298
mp 8071 1399 1399
intro 8300
intro 8301
mp 8073 1399 8302
intro 8303
dne 8304
mp 8071 8299 8305
intro 8306
intro 8234
intro 8308
mp 8073 1399 8309
intro 8310
dne 8311
mp 8053 8307 8312
intro 8313
mp 8074 8314 1399
mp 8224 1399 8315
intro 8316
gen 8317
mp 8076 8199 8318
intro 8319
dne 8320
mp 8040 1399 8321
intro 8322
gen 8323
mp 7937 8027 8324
intro 8325
dne 8326
intro 8327
mp 7893 1399 1399
intro 8329
intro 8330
mp 7895 1399 8331
intro 8332
dne 8333
mp 7893 8328 8334
intro 8335
mp 7887 1399 1399
intro 8337
intro 8338
mp 7895 1399 8339
intro 8340
dne 8341
mp 7887 8336 8342
intro 8343
mp 7896 1399 1399
intro 8345
intro 8346
mp 7898 1399 8347
intro 8348
dne 8349
mp 7896 8344 8350
intro 8351
mp 315 1399 1399
intro 8353
intro 8354
mp 7898 1399 8355
intro 8356
dne 8357
mp 315 8352 8358
intro 8359
mp 7899 8360 1399
mp 7931 1399 8361
intro 8362
gen 8363
mp 7901 7918 8364
intro 8365
dne 8366
gen 8367
gen 8368
gen 8369
gen 8370
mp 787 7884 8371
intro 8372
= 184 142
imp 8374 89
all 8375
imp 8376 89
imp 770 8067
imp 8377 8378
all 8379
all 8380
imp 8381 89
all 8382
imp 8383 89
imp 350 8384
all 8385
spec 8385 5 1399
mp 5210 8387 5255
intro 8388
= 184 632
imp 8390 89
all 8391
imp 8392 89
imp 8393 8378
all 8394
all 8395
imp 8396 89
all 8397
imp 8398 89
imp 494 8399
imp 8385 8400
all 8401
= 2 17
imp 8403 89
all 8404
imp 8405 89
imp 251 722
all 8407
all 8408
imp 8409 89
all 8410
imp 8411 89
imp 8406 8412
ind 8385
= 0 259
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 257 8419
imp 8420 89
imp 6842 8421
imp 251 8422
all 8423
all 8424
spec 8410 0 1399
= 736 0
imp 8427 89
all 8428
imp 8429 89
imp 112 3948
imp 8430 8431
spec 3961 0 3962
spec 8432 5 8433
mp 251 8434 1399
spec 112 5 1399
mp 8406 8435 8436
mp 5535 5536 8437
intro 8438
dne 8439
intro 8440
intro 8441
gen 8442
gen 8443
mp 8425 8426 8444
intro 8445
intro 8446
mp 8413 8414 8447
mp 350 1399 1399
imp 803 606
imp 3108 8450
all 8451
all 8452
imp 8453 89
all 8454
imp 8455 89
imp 7128 89
all 8457
imp 770 89
all 8459
imp 8460 89
= 794 259
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 257 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
all 8471
spec 406 435 1399
spec 8472 142 8473
spec 8461 5 8474
imp 7199 8145
imp 848 8476
all 8477
all 8478
imp 8479 89
all 8480
imp 8481 89
* 632 435
s 8483
= 184 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 17
= 5 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
imp 8257 8145
imp 754 8498
all 8499
all 8500
imp 8501 89
imp 8497 8502
imp 8503 89
imp 8504 89
all 8505
= 59 583
imp 8507 89
all 8508
imp 8509 89
imp 7941 8510
imp 315 8511
all 8512
* 634 583
s 8514
= 184 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 17
= 5 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
= 583 796
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 793 8533
imp 8534 89
= 127 796
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 793 8540
imp 8541 89
imp 8535 8542
imp 1200 8543
all 8544
all 8545
imp 8546 89
imp 8528 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 7941 8552
imp 8513 8553
imp 1613 8554
= 302 583
imp 8556 89
all 8557
imp 8558 89
= 59 590
imp 8560 89
all 8561
imp 8562 89
imp 350 8563
imp 315 8564
all 8565
= 5 7715
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 7714 8571
imp 8572 89
= 590 7192
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 7190 8578
imp 8579 89
= 127 7192
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 7190 8585
imp 8586 89
imp 8580 8587
imp 582 8588
all 8589
all 8590
imp 8591 89
imp 8573 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8083 8597
imp 8566 8598
imp 8559 8599
all 8600
= 761 592
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 589 8606
imp 8607 89
imp 8608 606
imp 582 8609
all 8610
all 8611
imp 8612 89
imp 578 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 350 8618
imp 571 8619
imp 564 8620
all 8621
all 8622
spec 622 5 1399
spec 8623 127 8624
spec 8601 17 8625
spec 8555 1 8626
mp 430 8627 1399
= 8 590
imp 8629 89
all 8630
imp 8631 89
imp 8632 8510
imp 315 8633
spec 8634 1 1399
mp 315 8635 1399
= 143 583
imp 8637 89
all 8638
imp 8639 89
= 25 435
imp 8641 89
all 8642
imp 8643 89
imp 1724 123
imp 8644 8645
spec 140 1 1399
spec 139 127 8647
spec 8646 435 8648
mp 434 8649 1399
mp 8640 8650 1399
mp 8083 8636 8651
intro 8652
intro 8653
gen 8654
mp 442 8628 8655
= 3436 142
imp 8657 89
all 8658
imp 8659 89
imp 3944 123
imp 7341 8661
spec 139 583 8647
spec 8662 127 8663
* 632 590
s 8665
= 7 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 5
= 761 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
= 8 761
imp 8680 89
all 8681
imp 8682 89
imp 8679 8683
= 8 794
imp 8685 89
all 8686
imp 8687 89
imp 803 8688
all 8689
= 8 1681
imp 8691 89
all 8692
imp 8693 89
imp 7703 8694
all 8695
all 8696
spec 627 583 1399
spec 8697 435 8698
spec 8690 17 8699
spec 8684 1 8700
mp 7128 8701 1399
mp 8632 8664 8702
mp 8660 8703 1399
mp 434 8656 8704
imp 7222 8542
imp 2737 8706
all 8707
all 8708
imp 8709 89
all 8710
imp 8711 89
spec 8710 1 1399
= 5 435
imp 8714 89
= 736 590
imp 8716 89
all 8717
imp 8718 89
= 583 7816
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 7815 8724
imp 8725 89
= 142 7816
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 7815 8731
imp 8732 89
imp 8726 8733
imp 8719 8734
= 435 7192
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 7190 8740
imp 8741 89
imp 8580 8742
imp 1355 8743
all 8744
spec 8745 5 1399
spec 8735 1 8746
mp 754 8747 1399
* 369 1681
s 8749
= 7 8750
imp 8751 89
all 8752
imp 8753 89
* 1 8750
+ 8755 5
= 1725 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8754 8761
imp 8762 89
imp 8763 8726
imp 8719 8764
imp 7246 8580
imp 1355 8766
all 8767
spec 8768 5 1399
spec 8765 1 8769
mp 754 8770 1399
mp 7199 8771 1399
mp 8257 8748 8772
intro 8773
= 25 583
imp 8775 89
all 8776
imp 8777 89
spec 7343 435 7344
spec 4566 435 4567
mp 848 8780 1399
mp 8778 8779 8781
mp 8715 8782 1399
mp 754 8774 8783
mp 8145 1399 8784
intro 8785
* 6 761
s 8787
= 184 8788
imp 8789 89
all 8790
imp 8791 89
* 1 8788
+ 8793 17
= 142 8794
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 8792 8799
imp 8800 89
subst 1113 5 435 1399 2489
* 844 794
s 8803
= 7 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 5
= 1681 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
* 1621 761
s 8818
= 7 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 5
= 142 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
= 633 8804
imp 8833 89
all 8834
imp 8835 89
+ 8809 142
= 1681 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
* 1621 1681
s 8845
= 1901 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 435
= 1725 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
= 7 8846
imp 8860 89
all 8861
imp 8862 89
+ 8851 5
= 1725 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
imp 8871 2969
imp 8859 8872
* 1689 1725
s 8874
= 184 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 17
= 1950 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
= 7 8875
imp 8889 89
all 8890
imp 8891 89
+ 8880 5
= 1950 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 119
imp 8888 8901
all 8902
* 369 1950
s 8904
= 184 8905
imp 8906 89
all 8907
imp 8908 89
* 1 8905
+ 8910 17
= 7277 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8909 8916
imp 8917 89
= 7 8905
imp 8919 89
all 8920
imp 8921 89
+ 8910 5
= 7277 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8922 8928
imp 8929 89
imp 8930 119
imp 8918 8931
all 8932
all 8933
= 7298 533
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 531 8939
imp 8940 89
= 7298 688
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 687 8946
imp 8947 89
imp 8948 119
imp 8941 8949
all 8950
all 8951
all 8952
spec 701 794 1399
spec 8953 761 8954
spec 8934 435 8955
spec 8903 127 8956
spec 8873 1 8957
mp 8844 8958 1399
mp 8817 8959 1399
subst 8832 127 1 8960 1399
intro 8961
* 6 1681
s 8963
= 184 8964
imp 8965 89
all 8966
imp 8967 89
* 1 8964
+ 8969 17
= 1725 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8968 8975
imp 8976 89
= 1 583
refl 435
law 8979
subst 8978 435 5 8802 8980
subst 8977 5 435 8981 1399
mp 8817 8962 8982
subst 8801 435 5 8802 8983
mp 8145 1399 8984
intro 8985
mp 8715 8786 8986
intro 8987
dne 8988
intro 8989
intro 8990
gen 8991
gen 8992
mp 8479 8713 8993
intro 8994
intro 8995
mp 8501 1399 1399
intro 8997
intro 8998
mp 8503 1399 8999
intro 9000
dne 9001
mp 8501 8996 9002
intro 9003
mp 8497 1399 1399
intro 9005
intro 9006
mp 8503 1399 9007
intro 9008
dne 9009
mp 8497 9004 9010
intro 9011
mp 8504 9012 1399
mp 8712 1399 9013
intro 9014
gen 9015
mp 8506 8705 9016
intro 9017
dne 9018
mp 8482 1399 9019
intro 9020
gen 9021
mp 8458 8475 9022
intro 9023
dne 9024
mp 8456 1399 9025
intro 9026
gen 9027
mp 8383 8449 9028
intro 9029
dne 9030
intro 9031
imp 201 123
imp 6221 9033
spec 139 208 8647
spec 9034 17 9035
spec 117 1 1399
mp 117 9036 9037
mp 494 9038 1399
mp 350 9032 9039
intro 9040
intro 9041
gen 9042
mp 8402 8448 9043
mp 8386 8389 9044
intro 9045
intro 9046
intro 9047
gen 9048
gen 9049
gen 9050
gen 9051
mp 735 8373 9052
intro 9053
+ 541 5
= 9055 435
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 687 9060
imp 9061 89
+ 541 17
= 9063 435
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 531 9068
imp 9069 89
= 736 8484
imp 9071 89
all 9072
imp 9073 89
* 8484 1
+ 9075 127
= 9076 583
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9074 9081
imp 9082 89
= 7 8484
imp 9084 89
all 9085
imp 9086 89
+ 9075 5
= 9088 583
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9087 9093
imp 9094 89
imp 9095 2129
imp 9083 9096
* 8515 1
+ 9098 17
= 9099 590
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 8519 9104
imp 9105 89
= 7 8515
imp 9107 89
all 9108
imp 9109 89
+ 9098 5
= 9111 590
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 119
imp 9106 9119
all 9120
= 658 761
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 657 9126
imp 9127 89
= 375 761
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 373 9133
imp 9134 89
imp 9135 119
imp 9128 9136
all 9137
all 9138
spec 677 142 1399
spec 9139 252 9140
spec 9121 5 9141
spec 9097 1 9142
+ 8489 5
= 583 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9087 9149
imp 9150 89
imp 9151 9095
* 585 1
+ 9153 5
= 9154 590
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 589 9159
imp 9160 89
imp 599 9161
all 9162
= 761 259
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 257 9168
imp 9169 89
= 389 761
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 257 9175
imp 9176 89
imp 9170 9177
all 9178
all 9179
spec 682 142 1399
spec 9180 127 9181
spec 9163 17 9182
spec 9152 5 9183
mp 540 9184 1399
mp 9070 9143 9185
spec 9152 1 9183
mp 695 9187 1399
mp 9062 9186 9188
intro 9189
intro 9190
gen 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 702 9054 9196
intro 9197
mp 257 1399 1399
intro 9199
intro 9200
mp 265 1399 9201
intro 9202
dne 9203
mp 257 1399 9204
mp 263 1399 1399
intro 9206
intro 9207
mp 265 1399 9208
intro 9209
dne 9210
spec 9065 1 1399
* 499 5
+ 9213 17
= 9214 1
= 1 435
refl 142
law 9217
subst 9216 142 259 1399 9218
= 9214 42
= 541 532
spec 66 253 1399
spec 9221 1 9222
refl 389
law 9224
subst 9220 388 258 9223 9225
subst 9215 259 142 9219 9226
mp 390 9212 9227
intro 9228
mp 9067 1399 9229
intro 9230
gen 9231
mp 262 9211 9232
intro 9233
dne 9234
mp 393 9205 9235
intro 9236
intro 9237
gen 9238
gen 9239
gen 9240
gen 9241
mp 683 9198 9242
intro 9243
imp 644 89
all 9245
+ 639 17
= 640 9247
= 2393 8191
= 142 127
imp 9249 9250
= 2594 13
= 435 5
imp 9252 9253
all 9254
spec 46 127 1399
spec 9255 17 9256
spec 9251 639 9257
+ 2970 142
= 9259 1
= 583 1
+ 2956 127
+ 2970 127
= 9262 9263
= 736 634
imp 9265 89
all 9266
imp 9267 89
= 633 844
imp 9269 89
all 9270
imp 9271 89
+ 1204 127
= 9273 583
+ 2956 142
= 9275 583
imp 9276 219
imp 9274 9277
imp 9272 9278
= 1901 1621
imp 9280 89
all 9281
imp 9282 89
+ 1359 142
= 9284 590
* 844 1
+ 9286 435
= 9287 590
imp 9288 219
imp 9285 9289
imp 9283 9290
all 9291
= 4116 1689
imp 9293 89
all 9294
imp 9295 89
+ 1622 435
= 9297 761
* 1621 1
+ 9299 17
= 9300 761
imp 9301 219
imp 9298 9302
imp 9296 9303
all 9304
all 9305
= 633 1733
imp 9307 89
all 9308
imp 9309 89
+ 1690 127
= 9311 794
* 1689 1
+ 9313 17
= 9314 794
imp 9315 219
imp 9312 9316
imp 9310 9317
all 9318
all 9319
all 9320
= 640 1681
= 643 1681
imp 9323 219
imp 9322 9324
imp 638 9325
all 9326
all 9327
all 9328
all 9329
spec 652 435 1399
spec 9330 142 9331
spec 9321 17 9332
spec 9306 127 9333
spec 9292 1 9334
spec 9279 5 9335
mp 9268 9336 1399
mp 644 9337 1399
mp 641 9338 1399
mp 123 3615 9339
= 1901 844
imp 9341 89
all 9342
imp 9343 89
= 9259 583
= 9262 583
imp 9346 350
imp 9345 9347
imp 9344 9348
= 4116 1621
imp 9350 89
all 9351
imp 9352 89
+ 1359 435
= 9354 590
+ 9286 142
= 9356 590
imp 9357 219
imp 9355 9358
imp 9353 9359
all 9360
= 6020 1689
imp 9362 89
all 9363
imp 9364 89
+ 1622 583
= 9366 761
imp 9367 9302
imp 9365 9368
all 9369
all 9370
spec 9321 127 9332
spec 9371 17 9372
spec 9361 5 9373
spec 9349 1 9374
mp 638 9375 1399
mp 641 9376 1399
mp 644 9377 1399
mp 219 9340 9378
subst 1113 5 1 9379 2489
subst 896 1 5 9380 1431
refl 9247
law 9382
subst 9264 5 1 9381 9383
= 1 9273
refl 643
law 9386
subst 9385 643 435 1399 9387
subst 9261 643 9247 9384 9388
subst 9260 435 9247 9389 1399
mp 9248 9258 9390
mp 2968 1399 9391
intro 9392
gen 9393
mp 9246 1399 9394
intro 9395
dne 9396
mp 37 1399 9397
intro 9398
gen 9399
mp 661 1399 9400
intro 9401
dne 9402
intro 9403
mp 669 1399 1399
intro 9405
intro 9406
mp 671 1399 9407
intro 9408
dne 9409
mp 669 9404 9410
intro 9411
mp 373 1399 1399
intro 9413
intro 9414
mp 671 1399 9415
intro 9416
dne 9417
mp 373 9412 9418
intro 9419
mp 672 9420 1399
intro 9421
mp 662 1399 1399
intro 9423
intro 9424
mp 664 1399 9425
intro 9426
dne 9427
mp 662 9422 9428
intro 9429
mp 657 1399 1399
intro 9431
intro 9432
mp 664 1399 9433
intro 9434
dne 9435
mp 657 9430 9436
intro 9437
mp 665 9438 1399
intro 9439
intro 9440
gen 9441
gen 9442
gen 9443
gen 9444
mp 678 9244 9445
intro 9446
s 9259
+ 9448 1
= 9449 9259
imp 9450 89
all 9451
imp 9452 89
spec 196 640 1399
+ 9273 1
= 9455 9259
imp 9456 89
all 9457
imp 9458 89
= 9449 9273
imp 9460 89
all 9461
imp 9462 89
+ 4121 435
s 9464
+ 9465 1
+ 4936 142
= 9466 9467
imp 9468 89
all 9469
imp 9470 89
+ 9467 1
= 9472 5
imp 9473 89
all 9474
imp 9475 89
= 9466 5
imp 9477 89
all 9478
imp 9479 89
imp 9476 9480
imp 9471 9481
* 1621 142
+ 9483 583
s 9484
+ 9485 1
= 9486 17
imp 9487 89
all 9488
imp 9489 89
= 9486 5
imp 9491 89
all 9492
imp 9493 89
imp 123 9494
imp 9490 9495
all 9496
s 640
spec 140 9498 1399
spec 9497 643 9499
spec 9482 640 9500
+ 2970 634
+ 9502 1
= 9503 9273
imp 9504 89
all 9505
imp 9506 89
= 9449 9502
imp 9508 89
all 9509
imp 9510 89
+ 4121 844
= 9466 9512
imp 9513 89
all 9514
imp 9515 89
+ 9512 1
= 9517 5
imp 9518 89
all 9519
imp 9520 89
imp 9521 9480
imp 9516 9522
+ 639 632
spec 9497 9524 9499
spec 9523 643 9525
+ 2970 632
+ 9527 1
= 9528 9502
imp 9529 89
all 9530
imp 9531 89
= 9449 9527
imp 9533 89
all 9534
imp 9535 89
+ 4121 634
= 9466 9537
imp 9538 89
all 9539
imp 9540 89
+ 9537 1
= 9542 5
imp 9543 89
all 9544
imp 9545 89
imp 9546 9480
imp 9541 9547
+ 639 369
spec 9497 9549 9499
spec 9548 9524 9550
= 9498 9549
= 9448 1
imp 9553 9480
spec 125 9498 1399
spec 9554 9549 9555
= 1 9527
addS 639 127
law 9558
refl 9549
law 9560
subst 9557 9549 9498 9559 9561
mp 9552 9556 9562
mp 9536 9551 9563
= 4924 2970
imp 9565 89
all 9566
imp 9567 89
+ 4121 1
= 9569 4121
imp 9570 89
all 9571
imp 9572 89
+ 4121 5
= 9542 9574
imp 9575 89
all 9576
imp 9577 89
imp 4864 9578
imp 9573 9579
+ 9483 1
= 9581 9483
imp 9582 89
all 9583
imp 9584 89
+ 9483 17
+ 9586 1
+ 9483 5
= 9587 9588
imp 9589 89
all 9590
imp 9591 89
imp 123 9592
imp 9585 9593
all 9594
+ 7517 1
= 9596 127
imp 9597 89
all 9598
imp 9599 89
+ 7517 17
+ 9601 1
= 9602 150
imp 9603 89
all 9604
imp 9605 89
imp 123 9606
imp 9600 9607
all 9608
all 9609
spec 159 639 1399
spec 9610 639 9611
spec 9595 369 9612
spec 9580 632 9613
spec 107 639 1399
mp 9568 9614 9615
mp 638 9616 1399
mp 9532 9564 9617
mp 9511 9526 9618
+ 1204 1
= 9620 9273
imp 9621 89
all 9622
imp 9623 89
= 9503 1204
imp 9625 89
all 9626
imp 9627 89
= 9517 4936
imp 9629 89
all 9630
imp 9631 89
= 4937 5
imp 9633 89
all 9634
imp 9635 89
imp 9636 9521
imp 9632 9637
+ 9483 1621
+ 9639 1
= 9640 17
imp 9641 89
all 9642
imp 9643 89
= 9640 5
imp 9645 89
all 9646
imp 9647 89
imp 123 9648
imp 9644 9649
all 9650
spec 140 9524 1399
spec 9651 642 9652
spec 9638 643 9653
* 634 183
+ 9655 1
= 9656 1204
imp 9657 89
all 9658
imp 9659 89
= 9503 9655
imp 9661 89
all 9662
imp 9663 89
* 844 369
= 9517 9665
imp 9666 89
all 9667
imp 9668 89
+ 9665 1
= 9670 5
imp 9671 89
all 9672
imp 9673 89
imp 9674 9521
imp 9669 9675
* 632 6
spec 9651 9677 9652
spec 9676 642 9678
= 9524 9677
= 9502 1
imp 9681 9521
spec 125 9524 1399
spec 9682 9677 9683
= 1 9655
mulS 632 5
law 9686
refl 9677
law 9688
subst 9685 9677 9524 9687 9689
mp 9680 9684 9690
mp 9664 9679 9691
= 9670 1359
imp 9693 89
all 9694
imp 9695 89
imp 3948 9696
imp 4120 9697
= 6020 1621
imp 9699 89
all 9700
imp 9701 89
= 6026 1622
imp 9703 89
all 9704
imp 9705 89
imp 123 9706
imp 9702 9707
all 9708
= 7416 127
imp 9710 89
all 9711
imp 9712 89
* 1689 17
+ 9714 1
= 9715 163
imp 9716 89
all 9717
imp 9718 89
imp 123 9719
imp 9713 9720
all 9721
all 9722
spec 172 632 1399
spec 9723 632 9724
spec 9709 6 9725
spec 9698 1 9726
mp 4115 9727 4155
mp 201 9728 1399
mp 9660 9692 9729
mp 9628 9654 9730
= 643 643
spec 9622 17 1399
mp 9732 9733 9387
intro 9734
mp 9624 9731 9735
mp 9507 9619 9736
mp 9463 9501 9737
= 643 640
= 9273 1
imp 9740 9476
spec 125 643 1399
spec 9741 640 9742
= 1 9259
refl 640
law 9745
subst 9744 640 435 1399 9746
subst 9740 435 640 9747 1399
mp 9739 9743 9748
mp 9459 9738 9749
mp 9453 9454 9750
intro 9751
mp 201 9752 6421
intro 9753
dne 9754
intro 9755
intro 9756
intro 9757
gen 9758
gen 9759
gen 9760
gen 9761
gen 9762
gen 9763
mp 653 9447 9764
intro 9765
mp 219 6539 3475
imp 2129 136
spec 125 5 1399
spec 9768 1 9769
subst 896 1 5 1399 1431
mp 119 9770 9771
mp 123 1399 9772
intro 9773
mp 904 9767 9774
intro 9775
gen 9776
gen 9777
mp 631 9766 9778
intro 9779
+ 5 258
= 9781 142
spec 8642 258 1399
* 5 499
+ 17 9784
= 9785 1
spec 2460 258 2461
subst 9786 259 142 9219 9787
mp 9782 9783 9788
intro 9789
mp 8644 1399 9790
intro 9791
gen 9792
mp 262 9211 9793
intro 9794
dne 9795
intro 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 628 9780 9801
intro 9802
* 6 435
s 9804
* 9805 1
* 8484 17
s 9807
= 9806 9808
imp 9809 89
all 9810
imp 9811 89
imp 4554 9812
all 9813
imp 9814 89
all 9815
imp 219 439
imp 315 9817
all 9818
* 6 583
s 9820
* 9821 1
* 7115 17
s 9823
= 9822 9824
imp 9825 89
all 9826
imp 9827 89
imp 494 9828
all 9829
imp 9830 89
all 9831
imp 9832 89
imp 9819 9833
imp 430 9834
spec 513 17 1399
spec 9835 5 9836
mp 564 9837 1399
mp 571 9838 1399
+ 8489 127
= 5 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9074 9845
imp 9846 89
imp 770 8145
imp 754 9848
all 9849
all 9850
imp 9851 89
imp 9847 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
s 9213
* 498 435
+ 9859 17
* 9858 9860
+ 435 9861
= 9862 533
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 531 9867
imp 9868 89
* 8515 127
s 9870
* 8514 590
+ 9872 142
* 9871 9873
+ 590 9874
= 9875 592
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 589 9880
imp 9881 89
imp 599 9882
imp 582 9883
all 9884
all 9885
imp 9886 89
imp 9869 9887
imp 9888 89
s 388
* 252 142
+ 9891 5
* 9890 9892
+ 142 9893
spec 9855 9894 1399
= 25 498
imp 9896 89
all 9897
imp 9898 89
spec 5043 252 5044
= 143 498
imp 9901 89
all 9902
imp 9903 89
= 25 142
imp 9905 89
all 9906
imp 9907 89
= 128 435
imp 9909 89
all 9910
imp 9911 89
imp 1724 136
imp 9912 9913
= 143 17
imp 9915 89
all 9916
imp 9917 89
imp 123 706
imp 9918 9919
all 9920
spec 140 5 1399
spec 9921 127 9922
spec 9914 252 9923
mp 9908 9924 1399
+ 7016 1
= 9926 498
imp 9927 89
all 9928
imp 9929 89
= 143 7016
imp 9931 89
all 9932
imp 9933 89
* 51 435
= 1720 9935
imp 9936 89
all 9937
imp 9938 89
+ 9935 1
= 9940 5
imp 9941 89
all 9942
imp 9943 89
imp 9944 1724
imp 9939 9945
= 3424 17
imp 9947 89
all 9948
imp 9949 89
imp 123 7948
imp 9950 9951
all 9952
spec 140 127 1399
spec 9953 4248 9954
spec 9946 252 9955
= 127 4248
spec 3333 4248 3334
= 1 7016
spec 56 127 1399
refl 4248
law 9961
subst 9959 4248 127 9960 9962
mp 9957 9958 9963
mp 9934 9956 9964
= 9940 639
imp 9966 89
all 9967
imp 9968 89
imp 1724 9969
imp 3697 9970
= 302 634
imp 9972 89
all 9973
imp 9974 89
+ 3837 1
= 9976 1204
imp 9977 89
all 9978
imp 9979 89
imp 123 9980
imp 9975 9981
all 9982
= 9976 163
imp 9984 89
all 9985
imp 9986 89
imp 123 9987
imp 564 9988
all 9989
all 9990
spec 172 51 1399
spec 9991 183 9992
spec 9983 127 9993
spec 9971 127 9994
mp 3693 9995 3706
spec 107 127 1399
mp 5321 9996 9997
mp 9930 9965 9998
mp 9904 9925 9999
mp 9899 9900 10000
mp 531 1399 10001
* 1 9892
+ 10003 142
* 10004 253
+ 10005 5
= 9894 10006
spec 9864 10004 1399
s 541
* 10009 9860
+ 435 10010
* 1 9860
+ 10012 435
* 10013 499
+ 10014 17
= 10011 10015
s 9075
* 8483 583
+ 10018 5
* 10017 10019
+ 583 10020
* 1 10019
+ 10022 583
* 10023 8484
+ 10024 5
= 10021 10025
all 10026
s 9098
* 8514 17
+ 10029 5
* 10028 10030
+ 17 10031
* 1 10030
+ 10033 17
* 10034 8515
+ 10035 5
= 10032 10036
all 10037
all 10038
spec 526 252 1399
spec 10039 142 10040
spec 10027 5 10041
spec 10016 1 10042
mp 10007 10008 10043
intro 10044
mp 9866 10002 10045
intro 10046
mp 9869 1399 10047
= 9153 9874
imp 10049 89
all 10050
imp 10051 89
* 7678 1
= 10053 5
imp 10054 89
all 10055
imp 10056 89
+ 761 5
= 10058 7715
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 7714 10063
imp 10064 89
imp 10057 10065
imp 7722 10066
+ 10018 127
* 9808 10068
= 184 7724
imp 10070 89
all 10071
imp 10072 89
+ 7729 17
= 794 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
* 7724 1
= 10082 5
imp 10083 89
all 10084
imp 10085 89
+ 794 5
= 10087 10074
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10073 10092
imp 10093 89
imp 10086 10094
imp 10081 10095
all 10096
= 184 8265
imp 10098 89
all 10099
imp 10100 89
+ 8270 17
= 1681 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10101 10107
imp 10108 89
* 8265 1
= 10110 5
imp 10111 89
all 10112
imp 10113 89
+ 1681 5
= 10115 10102
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10101 10120
imp 10121 89
imp 10114 10122
imp 10109 10123
all 10124
all 10125
= 1725 533
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 531 10131
imp 10132 89
+ 1725 5
= 10134 533
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 531 10139
imp 10140 89
imp 545 10141
imp 10133 10142
all 10143
all 10144
all 10145
spec 559 583 1399
spec 10146 435 10147
spec 10126 5 10148
spec 10097 1 10149
spec 10067 10069 10150
mp 599 10151 1399
= 9153 9871
imp 10153 89
all 10154
imp 10155 89
* 844 590
s 10157
* 10158 142
s 10159
= 10053 10160
imp 10161 89
all 10162
imp 10163 89
* 10160 5
= 10053 10165
imp 10166 89
all 10167
imp 10168 89
imp 10164 10169
= 10082 17
imp 10171 89
all 10172
imp 10173 89
= 10082 69
imp 10175 89
all 10176
imp 10177 89
imp 10174 10178
all 10179
spec 335 9805 1399
spec 10180 9808 10181
spec 10170 10068 10182
= 7 583
imp 10184 89
all 10185
imp 10186 89
* 6 590
s 10188
* 10189 1
= 10190 10160
imp 10191 89
all 10192
imp 10193 89
imp 10187 10194
spec 10195 5 1399
mp 582 10196 1399
mp 10156 10183 10197
mp 10052 10152 10198
intro 10199
intro 10200
gen 10201
gen 10202
mp 9886 10048 10203
intro 10204
mp 9889 9895 10205
intro 10206
mp 9857 1399 10207
intro 10208
gen 10209
mp 9816 9839 10210
intro 10211
dne 10212
intro 10213
intro 10214
intro 10215
gen 10216
gen 10217
gen 10218
gen 10219
mp 623 9803 10220
intro 10221
mp 531 1399 1399
intro 10223
intro 10224
mp 539 1399 10225
intro 10226
dne 10227
mp 531 1399 10228
mp 537 1399 1399
intro 10230
intro 10231
mp 539 1399 10232
intro 10233
dne 10234
+ 583 17
= 10236 9840
imp 10237 89
all 10238
imp 10239 89
= 9075 17
imp 10241 89
all 10242
+ 8520 142
= 1795 10244
imp 10245 89
all 10246
imp 10247 89
* 8 8484
+ 10249 127
= 10236 10250
spec 10246 8 1399
* 18 8515
+ 10253 142
= 8191 10254
* 5 8484
+ 10256 127
= 1 590
refl 583
law 10259
subst 10258 583 10257 1399 10260
* 17 8515
+ 10262 142
+ 10263 1
= 10264 10254
* 8515 5
= 1 10266
refl 9075
law 10268
subst 10267 9075 17 1399 10269
subst 2972 17 9075 10270 2980
+ 10263 10266
= 10272 1
* 142 435
* 1 10274
* 5 10274
* 5 435
+ 10277 127
+ 10276 10278
+ 5 10279
+ 2525 10280
+ 10275 10281
+ 1 10282
= 1 10254
= 10254 1
+ 10276 10277
+ 5 10286
+ 2525 10287
+ 10275 10288
+ 1 10289
+ 10290 127
* 435 583
* 5 10292
* 5 583
* 17 10292
* 17 583
+ 10295 10296
+ 17 10297
+ 10294 10298
+ 10293 10299
+ 5 10300
+ 10301 142
= 10302 1
+ 10289 127
+ 1 10304
+ 10300 142
+ 5 10306
= 10307 8
= 10306 1
+ 10288 127
+ 10275 10310
+ 10299 142
+ 10293 10312
+ 10293 1
= 10313 10314
= 10312 1
+ 10287 127
+ 2525 10317
+ 10298 142
+ 10294 10319
+ 10294 1
= 10320 10321
= 10319 1
+ 10286 127
+ 5 10324
+ 10297 142
+ 17 10326
= 10327 25
+ 10297 1
+ 10296 1
+ 10295 10330
= 10329 10331
* 583 590
* 127 10333
+ 10334 5
+ 10335 1
+ 10334 8
= 10336 10337
all 10338
spec 23 10276 1399
spec 10339 10277 10340
spec 10332 127 10341
refl 10325
law 10343
subst 10328 10324 10279 10342 10344
+ 10298 1
+ 17 10329
= 10346 10347
spec 2404 10286 2405
spec 10348 127 10349
subst 10323 10325 10280 10345 10350
refl 10318
law 10352
subst 10322 10317 10280 10351 10353
+ 10299 1
+ 10294 10346
= 10355 10356
* 17 590
+ 10358 5
+ 10359 1
+ 10358 8
= 10360 10361
all 10362
spec 23 2525 1399
spec 10363 10287 10364
spec 10357 127 10365
subst 10316 10318 10281 10354 10366
refl 10311
law 10368
subst 10315 10310 10281 10367 10369
+ 10300 1
+ 10293 10355
= 10371 10372
* 17 10333
+ 10374 5
+ 10375 1
+ 10374 8
= 10376 10377
all 10378
spec 23 10275 1399
spec 10379 10288 10380
spec 10373 127 10381
subst 10309 10311 10282 10370 10382
refl 10305
law 10384
subst 10308 10304 10282 10383 10385
+ 10301 1
+ 5 10371
= 10387 10388
spec 23 1 1399
spec 22 10289 10390
spec 10389 127 10391
subst 10303 10305 10283 10386 10392
= 10254 2393
= 10253 1
+ 10274 435
+ 51 10396
* 13 10397
+ 5 17
+ 10292 583
+ 51 10400
* 10399 10401
= 10402 1
+ 10275 2525
+ 1 10404
+ 10405 10287
+ 10293 10294
+ 5 10407
+ 10408 10298
= 10409 1
+ 10404 10287
+ 1 10411
+ 10407 10298
+ 5 10413
= 10414 8
+ 10407 1
+ 10293 10321
= 10416 10417
spec 10379 2525 10380
spec 10418 10287 10419
refl 10412
law 10421
subst 10415 10411 10289 10420 10422
+ 10408 1
+ 5 10416
= 10424 10425
spec 22 10404 10390
spec 10426 10287 10427
subst 10410 10412 10290 10423 10428
* 1 10397
* 5 10397
+ 10430 10431
* 5 10401
* 17 10401
+ 10433 10434
= 10435 1
+ 10405 10431
+ 10408 10434
= 10438 10424
= 10434 1
* 5 10396
+ 2645 10441
* 17 51
* 17 10400
+ 10443 10444
= 10445 1
+ 5 10441
+ 17 10444
= 10448 25
+ 10292 1
* 17 10450
+ 10295 70
= 10451 10452
* 127 8
+ 163 324
= 10454 10455
all 10456
spec 74 5 1399
spec 10457 10274 10458
spec 10453 435 10459
refl 10447
law 10461
subst 10449 10441 10286 10460 10462
+ 1 10444
= 10445 10464
refl 10442
law 10466
subst 10465 2645 5 5124 10467
subst 10446 10447 10287 10463 10468
* 17 302
+ 10443 70
= 10470 10471
spec 10457 51 10458
spec 10472 10396 10473
subst 10440 10442 10287 10469 10474
refl 10437
law 10476
subst 10439 10431 10287 10475 10477
+ 1 10434
= 10435 10479
= 10433 1
* 1 10396
+ 52 10482
* 5 10400
+ 2645 10484
= 10485 1
+ 1 10482
+ 5 10484
= 10488 8
* 5 10450
+ 10293 59
= 10490 10491
spec 73 10274 2655
spec 10492 435 10493
refl 10487
law 10495
subst 10489 10482 10404 10494 10496
+ 1 10484
= 10485 10498
refl 10483
law 10500
subst 10499 52 1 2663 10501
subst 10486 10487 10405 10497 10502
spec 2670 10396 2671
subst 10481 10483 10405 10503 10504
refl 10432
law 10506
subst 10480 10430 10405 10505 10507
subst 10436 10437 10406 10478 10508
* 10399 1
+ 59 70
= 10510 10511
spec 80 1 1399
spec 79 5 10513
spec 10512 10397 10514
subst 10403 10432 10406 10509 10515
subst 10403 10406 10290 10429 10516
* 13 8484
* 10399 8515
= 10519 10510
= 8515 1
+ 10396 51
+ 10400 51
= 10523 1
+ 51 435
+ 10274 10525
+ 10292 302
+ 51 10450
= 10527 10528
+ 10333 8
+ 10333 1
+ 5 10531
= 10530 10532
all 10533
spec 34 10274 1399
spec 10534 51 10535
spec 10529 435 10536
+ 10274 2591
+ 583 51
+ 10292 10539
= 10540 10450
+ 1 583
= 3424 10542
spec 15 435 1399
spec 10543 51 10544
refl 10538
law 10546
subst 10541 2591 10525 10545 10547
+ 10400 1
+ 10292 3424
= 10549 10550
+ 10333 5
+ 10552 1
= 10553 10530
all 10554
spec 23 10274 1399
spec 10555 435 10556
spec 10551 51 10557
subst 10524 10538 10526 10548 10558
subst 10524 10526 10397 10537 10559
s 10396
= 1 10523
+ 10396 0
s 10563
+ 10400 0
s 10565
= 10566 208
add0 10396
law 10568
refl 10564
law 10570
subst 10567 10563 10396 10569 10571
addS 10396 0
law 10573
subst 10524 10564 10561 10572 10574
refl 10522
law 10576
subst 10562 10522 10561 10575 10577
= 8515 208
= 8514 1
* 2579 435
* 10525 583
= 10582 1
+ 435 10274
spec 10543 10274 10544
+ 9935 10274
* 51 583
+ 10587 10292
+ 1 10292
= 10588 10589
spec 56 435 1399
refl 10586
law 10592
subst 10590 9935 435 10591 10593
* 10525 1
+ 55 1584
= 10595 10596
spec 2570 142 2571
spec 10597 435 10598
subst 10583 10586 10584 10594 10599
subst 10583 10584 10396 10585 10600
* 1 583
= 8514 10602
= 634 1
= 1 2591
= 2591 1
= 2098 208
add0 142
law 10608
refl 5968
law 10610
subst 10607 5967 142 10609 10611
addS 142 0
law 10613
subst 10606 5968 632 10612 10614
refl 2390
law 10616
subst 10605 2390 632 10615 10617
subst 10604 2390 2579 2597 10618
refl 8483
law 10620
subst 10603 632 2579 10619 10621
subst 10580 10581 10396 10601 10622
refl 8484
law 10624
subst 10579 8483 10396 10623 10625
subst 10521 10561 10522 10578 10626
subst 10521 10522 10397 10560 10627
refl 10518
law 10629
subst 10520 8484 10397 10628 10630
= 10253 8520
spec 2460 1 2461
refl 10249
law 10634
subst 10632 8 13 10633 10635
subst 10395 10518 10398 10631 10636
subst 10395 10398 10290 10517 10637
refl 10250
law 10639
subst 10394 10249 10290 10638 10640
subst 10285 10291 10283 10393 10641
subst 10284 10250 10283 10642 10640
+ 10280 10405
+ 10296 142
+ 10295 10645
+ 17 10646
+ 10647 10408
= 10648 1
+ 2525 10279
+ 10275 10650
+ 1 10651
+ 5 10652
+ 10294 10646
+ 10293 10654
+ 5 10655
+ 17 10656
= 10657 1
+ 5 10651
+ 1 10659
+ 17 10655
+ 5 10661
= 10662 8
= 10661 1
+ 5 10650
+ 10275 10665
+ 17 10654
+ 10293 10667
= 10668 10314
+ 17 10321
+ 10294 25
= 10670 10671
spec 2384 2525 2385
spec 10672 10279 10673
refl 10666
law 10675
subst 10669 10665 10281 10674 10676
+ 17 10314
+ 10293 25
= 10678 10679
spec 2384 10275 2385
spec 10680 10650 10681
subst 10664 10666 10282 10677 10682
refl 10660
law 10684
subst 10663 10659 10282 10683 10685
spec 2384 1 2385
spec 32 10651 10687
subst 10658 10660 10283 10686 10688
+ 10279 10405
+ 5 10690
+ 10646 10408
+ 17 10692
= 10693 25
= 10692 1
+ 2525 10278
+ 10275 10696
+ 1 10697
+ 10276 10698
+ 10294 10645
+ 10293 10700
+ 5 10701
+ 10295 10702
= 10703 1
+ 10276 10697
+ 1 10705
+ 10295 10701
+ 5 10707
= 10708 8
= 10707 1
+ 10276 10696
+ 10275 10711
+ 10295 10700
+ 10293 10713
= 10714 10314
+ 10295 10321
+ 10295 1
+ 10294 10717
= 10716 10718
+ 10334 1
+ 5 10720
= 10337 10721
all 10722
spec 34 10276 1399
spec 10723 2525 10724
spec 10719 10278 10725
refl 10712
law 10727
subst 10715 10711 10650 10726 10728
+ 10295 10314
+ 10293 10717
= 10730 10731
spec 10723 10275 10724
spec 10732 10696 10733
subst 10710 10712 10651 10729 10734
refl 10706
law 10736
subst 10709 10705 10651 10735 10737
+ 10295 8
+ 5 10717
= 10739 10740
spec 10723 1 10724
spec 10741 10697 10742
subst 10704 10706 10652 10738 10743
+ 10278 10405
+ 10276 10745
+ 10645 10408
+ 10295 10747
= 10748 10717
= 10747 1
+ 2525 127
+ 10275 10751
+ 1 10752
+ 10277 10753
+ 10294 142
+ 10293 10755
+ 5 10756
+ 10296 10757
= 10758 1
+ 10277 10752
+ 1 10760
+ 10296 10756
+ 5 10762
= 10763 8
= 10762 1
+ 10277 10751
+ 10275 10766
+ 10296 10755
+ 10293 10768
= 10769 10314
+ 10296 10321
+ 10294 10330
= 10771 10772
* 127 590
+ 10774 8
+ 10774 1
+ 5 10776
= 10775 10777
all 10778
spec 34 10277 1399
spec 10779 2525 10780
spec 10773 127 10781
refl 10767
law 10783
subst 10770 10766 10696 10782 10784
+ 10296 10314
+ 10293 10330
= 10786 10787
spec 10779 10275 10780
spec 10788 10751 10789
subst 10765 10767 10697 10785 10790
refl 10761
law 10792
subst 10764 10760 10697 10791 10793
+ 10296 8
+ 5 10330
= 10795 10796
spec 10779 1 10780
spec 10797 10752 10798
subst 10759 10761 10698 10794 10799
+ 127 10405
+ 10277 10801
+ 142 10408
+ 10296 10803
= 10804 10330
= 10803 1
+ 127 10404
+ 1 10807
+ 142 10407
+ 5 10809
= 10810 8
= 10809 1
+ 127 2525
+ 10275 10813
+ 142 10294
+ 10293 10815
= 10816 10314
spec 2394 2525 2395
refl 10814
law 10819
subst 10817 10813 10751 10818 10820
+ 142 10314
+ 10293 143
= 10822 10823
spec 2453 10275 2454
spec 10824 2525 10825
subst 10812 10814 10752 10821 10826
refl 10808
law 10828
subst 10811 10807 10752 10827 10829
spec 2453 1 2454
spec 2586 10404 10831
subst 10806 10808 10753 10830 10832
refl 10802
law 10834
subst 10805 10801 10753 10833 10835
+ 10645 1
+ 10296 143
= 10837 10838
+ 10774 5
+ 10840 1
= 10841 10775
all 10842
spec 23 10277 1399
spec 10843 127 10844
spec 10839 10405 10845
subst 10750 10802 10754 10836 10846
subst 10750 10754 10698 10800 10847
refl 10746
law 10849
subst 10749 10745 10698 10848 10850
+ 10646 1
+ 10295 10837
= 10852 10853
spec 10339 10278 10340
spec 10854 10405 10855
subst 10695 10746 10699 10851 10856
subst 10695 10699 10652 10744 10857
refl 10691
law 10859
subst 10694 10690 10652 10858 10860
+ 10647 1
+ 17 10852
= 10862 10863
spec 2404 10279 2405
spec 10864 10405 10865
subst 10649 10691 10653 10861 10866
subst 10649 10653 10283 10689 10867
+ 10280 9075
+ 10647 10266
= 10870 10862
= 10266 1
* 10397 1
* 10401 5
= 10874 1
* 10396 1
+ 55 10876
* 10400 5
+ 233 10878
= 10879 1
+ 1 10876
+ 5 10878
= 10882 8
= 10878 1
* 10274 1
+ 10885 1584
* 10292 5
+ 10887 3429
= 10888 1
+ 10275 1584
+ 10293 3429
= 10891 10314
= 1595 10602
spec 66 435 1399
spec 10893 1 10894
refl 10890
law 10896
subst 10892 1584 2525 10895 10897
= 10888 3496
= 10887 1
* 142 2525
* 435 10294
= 10902 1
* 2495 435
* 10277 1
* 5 1584
= 10905 10906
spec 86 1 1399
spec 85 142 10908
spec 10907 435 10909
* 1575 435
* 2517 583
= 10912 10602
refl 10911
law 10914
subst 10913 1575 2495 2528 10915
= 1 10912
* 2517 1
* 435 59
= 10918 10919
spec 6481 1 6482
spec 10920 435 10921
subst 10917 10911 10901 10922 10915
subst 10903 10911 10904 10916 10923
subst 10903 10904 10275 10910 10924
* 142 1584
* 435 3429
= 10927 1584
refl 10926
law 10929
subst 10928 1584 2525 10895 10930
* 10292 1
* 435 1595
= 10932 10933
spec 6481 435 6482
spec 10934 1 10935
subst 10900 10926 10901 10931 10936
subst 10900 10901 10275 10925 10937
refl 10886
law 10939
subst 10899 10885 10275 10938 10940
subst 10889 10890 10404 10898 10941
* 10400 1
+ 10932 1595
= 10943 10944
* 10552 1
* 10333 1
+ 10947 59
= 10946 10948
all 10949
spec 80 10274 1399
spec 10950 435 10951
spec 10945 1 10952
subst 10884 10886 10404 10942 10953
refl 10881
law 10955
subst 10883 10876 10404 10954 10956
+ 1 10878
= 10879 10958
refl 10877
law 10960
subst 10959 55 1 2559 10961
subst 10880 10881 10405 10957 10962
* 10401 1
+ 55 10943
= 10964 10965
spec 2570 10396 2571
spec 10966 1 10967
subst 10875 10877 10405 10963 10968
= 10266 64
subst 10970 8484 10397 10628 10269
subst 10872 10873 10405 10969 10971
refl 10869
law 10973
subst 10871 9075 10405 10972 10974
+ 1 10266
= 10272 10976
= 10263 1
= 10263 2393
= 10262 1
= 10262 70
refl 10256
law 10982
subst 10981 8484 10397 10628 10983
subst 10980 10431 10287 10475 10984
refl 10257
law 10986
subst 10979 10256 10287 10985 10987
subst 10978 10317 10280 10351 10988
+ 10257 9075
refl 10990
law 10991
subst 10977 10257 10280 10989 10992
subst 10273 10869 10644 10975 10993
subst 10273 10644 10283 10868 10994
subst 10273 10283 10250 10643 10995
subst 10265 9075 17 10271 10996
subst 10255 10257 583 10261 10997
mp 10251 10252 10998
intro 10999
mp 10248 1399 11000
intro 11001
gen 11002
mp 10243 1399 11003
intro 11004
dne 11005
mp 10240 1399 11006
intro 11007
gen 11008
mp 536 10235 11009
intro 11010
dne 11011
mp 550 10229 11012
intro 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
gen 11019
gen 11020
mp 560 10222 11021
intro 11022
+ 5175 17
* 737 11024
+ 127 11025
= 11026 1
* 1 2521
* 17 127
* 1 11029
* 17 5138
* 1 11031
+ 17 11029
+ 5 11033
+ 11032 11034
+ 11030 11035
+ 11028 11036
+ 64 11037
* 5 11024
+ 11039 127
* 11040 632
+ 11041 17
= 1 11042
= 11042 1
+ 11032 11033
+ 11030 11045
+ 11028 11046
+ 64 11047
+ 11048 5
* 5 5790
* 127 142
* 5 11051
* 127 5191
* 5 11053
+ 127 11051
+ 11054 11055
+ 11052 11056
+ 11050 11057
+ 5091 11058
+ 11059 17
= 11060 1
+ 11047 5
+ 64 11062
+ 11058 17
+ 5091 11064
+ 5091 1
= 11065 11066
= 11064 1
+ 11046 5
+ 11028 11069
+ 11057 17
+ 11050 11071
+ 11050 1
= 11072 11073
= 11071 1
+ 11045 5
+ 11030 11076
+ 11056 17
+ 11052 11078
+ 11052 1
= 11079 11080
= 11078 1
+ 11033 5
+ 11032 11083
+ 11055 17
+ 11054 11085
+ 11054 1
= 11086 11087
= 11085 1
+ 5 11029
+ 17 11090
+ 127 25
+ 17 128
= 11092 11093
spec 2587 5 2588
spec 11094 11029 11095
+ 11029 5
+ 17 11097
+ 11051 17
+ 127 11099
= 11100 128
+ 11051 1
+ 1 11051
= 11102 11103
spec 15 11029 1399
spec 11104 5 11105
refl 11098
law 11107
subst 11101 11097 11090 11106 11108
+ 11055 1
+ 127 11102
= 11110 11111
spec 2606 11029 2607
spec 11112 5 11113
subst 11089 11098 11091 11109 11114
subst 11089 11091 11034 11096 11115
refl 11084
law 11117
subst 11088 11083 11034 11116 11118
+ 11056 1
+ 11054 11110
= 11120 11121
* 142 5298
* 17 11123
+ 11124 5
+ 11125 1
+ 11124 8
= 11126 11127
all 11128
spec 23 11032 1399
spec 11129 11033 11130
spec 11122 5 11131
subst 11082 11084 11035 11119 11132
refl 11077
law 11134
subst 11081 11076 11035 11133 11135
+ 11057 1
+ 11052 11120
= 11137 11138
* 17 10274
+ 11140 5
+ 11141 1
+ 11140 8
= 11142 11143
all 11144
spec 23 11030 1399
spec 11145 11045 11146
spec 11139 5 11147
subst 11075 11077 11036 11136 11148
refl 11070
law 11150
subst 11074 11069 11036 11149 11151
+ 11058 1
+ 11050 11137
= 11153 11154
* 127 435
* 17 11156
+ 11157 5
+ 11158 1
+ 11157 8
= 11159 11160
all 11161
spec 23 11028 1399
spec 11162 11046 11163
spec 11155 5 11164
subst 11068 11070 11037 11152 11165
refl 11063
law 11167
subst 11067 11062 11037 11166 11168
+ 11059 1
+ 5091 11153
= 11170 11171
+ 11097 1
+ 11029 8
= 11173 11174
all 11175
spec 23 64 1399
spec 11176 11047 11177
spec 11172 5 11178
subst 11061 11063 11038 11169 11179
= 11042 42
= 11041 1
+ 11030 17
+ 64 11183
* 11184 2376
+ 11052 127
+ 5091 11186
* 11187 2579
= 11188 1
+ 64 11028
+ 11190 11046
+ 5091 11050
+ 11192 1
+ 5091 11073
= 11193 11194
spec 11176 11028 11177
spec 11195 11046 11196
* 64 2376
* 11183 2376
+ 11198 11199
* 5091 2579
* 11186 2579
+ 11201 11202
= 11203 1
+ 11190 11199
+ 11192 11202
= 11206 11193
= 11202 1
+ 11030 11032
+ 11209 11033
+ 11052 11054
+ 11211 1
+ 11052 11087
= 11212 11213
spec 11145 11032 11146
spec 11214 11033 11215
* 11030 2376
* 17 2376
+ 11217 11218
* 11052 2579
* 127 2579
+ 11220 11221
= 11222 1
+ 11209 11218
+ 11211 11221
= 11225 11212
= 11221 1
+ 10443 11029
* 127 51
+ 11229 11051
= 11230 11103
spec 53 17 1399
refl 11228
law 11233
subst 11231 10443 17 11232 11234
* 127 302
+ 11229 324
= 11236 11237
* 142 8
+ 3148 1575
= 11239 11240
all 11241
spec 74 17 1399
spec 11242 51 11243
spec 11238 127 11244
subst 11227 11228 11033 11235 11245
refl 11224
law 11247
subst 11226 11218 11033 11246 11248
+ 1 11221
= 11222 11250
= 11220 1
* 11030 51
* 11030 127
+ 11253 11254
* 11052 51
* 11052 142
+ 11256 11257
= 11258 1
+ 11030 11254
+ 11052 11257
= 11261 11080
= 11257 1
* 11029 127
* 1 11264
* 11051 142
* 5 11266
= 11267 59
* 11051 1
* 127 1575
= 11269 11270
= 6466 6461
all 11272
spec 86 17 1399
spec 11273 127 11274
spec 11271 127 11275
refl 11265
law 11277
subst 11268 11264 11031 11276 11278
* 11052 1
* 5 11269
= 11280 11281
spec 85 11029 10908
spec 11282 127 11283
subst 11263 11265 11032 11279 11284
refl 11260
law 11286
subst 11262 11254 11032 11285 11287
+ 1 11257
= 11258 11289
spec 53 11030 1399
refl 11255
law 11292
subst 11290 11253 11030 11291 11293
subst 11259 11260 11209 11288 11294
* 11052 302
+ 11256 11280
= 11296 11297
* 11140 8
* 11140 5
* 11140 1
+ 11300 11301
= 11299 11302
all 11303
spec 74 11030 1399
spec 11304 51 11305
spec 11298 127 11306
subst 11252 11255 11209 11295 11307
refl 11219
law 11309
subst 11251 11217 11209 11308 11310
subst 11223 11224 11210 11249 11311
* 11186 1
+ 11280 324
= 11313 11314
* 11141 1
+ 11301 59
= 11316 11317
all 11318
spec 80 11030 1399
spec 11319 17 11320
spec 11315 2376 11321
subst 11208 11219 11210 11312 11322
subst 11208 11210 11046 11216 11323
refl 11205
law 11325
subst 11207 11199 11046 11324 11326
+ 1 11202
= 11203 11328
= 11201 1
* 64 51
* 64 127
+ 11331 11332
* 5091 51
* 5091 142
+ 11334 11335
= 11336 1
+ 64 11332
+ 5091 11335
= 11339 11066
* 5091 1
* 5 70
= 11341 11342
spec 85 5 10908
spec 11343 127 11344
refl 11338
law 11346
subst 11340 11332 11028 11345 11347
+ 1 11335
= 11336 11349
spec 53 64 1399
refl 11333
law 11352
subst 11350 11331 64 11351 11353
subst 11337 11338 11190 11348 11354
* 5091 302
+ 11334 11341
= 11356 11357
* 11029 8
* 11029 5
* 11029 1
+ 11360 11361
= 11359 11362
all 11363
spec 74 64 1399
spec 11364 51 11365
spec 11358 127 11366
subst 11330 11333 11190 11355 11367
refl 11200
law 11369
subst 11329 11198 11190 11368 11370
subst 11204 11205 11191 11327 11371
* 11187 1
+ 11341 11313
= 11373 11374
* 11097 1
+ 11361 59
= 11376 11377
all 11378
spec 80 64 1399
spec 11379 11183 11380
spec 11375 2376 11381
subst 11189 11200 11191 11372 11382
subst 11189 11191 11048 11197 11383
* 11184 369
* 11187 632
= 11386 11373
refl 11385
law 11388
subst 11387 369 2376 5981 11389
* 1 632
= 11041 11391
= 11040 1
+ 64 11030
+ 11394 17
+ 5091 11052
+ 11396 1
+ 5091 11080
= 11397 11398
spec 11176 11030 11177
spec 11399 17 11400
= 11040 8191
= 11039 1
* 1 11090
* 5 25
+ 5091 59
= 11405 11406
spec 73 5 2655
spec 11407 11029 11408
= 11039 59
= 11024 1
= 11024 42
spec 5797 17 5798
refl 516
law 11414
subst 11412 419 11029 11413 11415
subst 11411 11097 11090 11106 11416
refl 519
law 11418
subst 11410 516 11090 11417 11419
subst 11403 11404 11394 11409 11420
refl 520
law 11422
subst 11402 519 11394 11421 11423
subst 11393 11395 11184 11401 11424
refl 521
law 11426
subst 11392 520 11184 11425 11427
subst 11182 11385 11185 11390 11428
subst 11182 11185 11048 11384 11429
refl 522
law 11431
subst 11181 521 11048 11430 11432
subst 11044 11049 11038 11180 11433
subst 11043 522 11038 11434 11432
+ 11032 11090
+ 11030 11436
+ 11028 11437
+ 64 11438
+ 17 11439
+ 17 11051
+ 11054 11441
+ 11052 11442
+ 11050 11443
+ 5091 11444
+ 127 11445
= 11446 1
+ 17 11438
+ 64 11448
+ 127 11444
+ 5091 11450
= 11451 11066
= 11450 1
+ 17 11437
+ 11028 11454
+ 127 11443
+ 11050 11456
= 11457 11073
= 11456 1
+ 17 11436
+ 11030 11460
+ 127 11442
+ 11052 11462
= 11463 11080
= 11462 1
+ 11032 11091
+ 127 11441
+ 11054 11467
= 11468 11087
refl 11466
law 11470
subst 11469 11091 11034 11096 11471
+ 127 11087
+ 11054 128
= 11473 11474
spec 2587 11032 2588
spec 11475 11090 11476
subst 11465 11466 11035 11472 11477
refl 11461
law 11479
subst 11464 11460 11035 11478 11480
+ 127 11080
+ 11052 128
= 11482 11483
spec 2587 11030 2588
spec 11484 11436 11485
subst 11459 11461 11036 11481 11486
refl 11455
law 11488
subst 11458 11454 11036 11487 11489
+ 127 11073
+ 11050 128
= 11491 11492
spec 2587 11028 2588
spec 11493 11437 11494
subst 11453 11455 11037 11490 11495
refl 11449
law 11497
subst 11452 11448 11037 11496 11498
+ 127 11066
+ 5091 128
= 11500 11501
spec 2587 64 2588
spec 11502 11438 11503
subst 11447 11449 11038 11499 11504
= 11026 128
= 11025 1
+ 1 2534
+ 51 11508
* 11509 11090
* 5 142
+ 5 11511
+ 51 11512
* 11513 11441
= 11514 1
+ 11028 11209
+ 64 11516
+ 11090 11517
+ 11050 11211
+ 5091 11519
+ 11441 11520
= 11521 1
+ 11032 11029
+ 11030 11523
+ 11028 11524
+ 64 11525
+ 5 11526
+ 11054 11051
+ 11052 11528
+ 11050 11529
+ 5091 11530
+ 17 11531
= 11532 1
+ 5 11525
+ 64 11534
+ 17 11530
+ 5091 11536
= 11537 11066
= 11536 1
+ 5 11524
+ 11028 11540
+ 17 11529
+ 11050 11542
= 11543 11073
= 11542 1
+ 5 11523
+ 11030 11546
+ 17 11528
+ 11052 11548
= 11549 11080
+ 17 11087
+ 11054 25
= 11551 11552
spec 2384 11032 2385
spec 11553 11029 11554
refl 11547
law 11556
subst 11550 11546 11436 11555 11557
+ 17 11080
+ 11052 25
= 11559 11560
spec 2384 11030 2385
spec 11561 11523 11562
subst 11545 11547 11437 11558 11563
refl 11541
law 11565
subst 11544 11540 11437 11564 11566
+ 17 11073
+ 11050 25
= 11568 11569
spec 2384 11028 2385
spec 11570 11524 11571
subst 11539 11541 11438 11567 11572
refl 11535
law 11574
subst 11538 11534 11438 11573 11575
+ 17 11066
+ 5091 25
= 11577 11578
spec 2384 64 2385
spec 11579 11525 11580
subst 11533 11535 11439 11576 11581
+ 11029 11517
+ 5 11583
+ 11051 11520
+ 17 11585
= 11586 25
= 11585 1
+ 11029 11516
+ 64 11589
+ 11051 11519
+ 5091 11591
= 11592 11066
= 11591 1
+ 11029 11209
+ 11028 11595
+ 11051 11211
+ 11050 11597
= 11598 11073
= 11597 1
+ 11029 11032
+ 11030 11601
+ 11051 11054
+ 11052 11603
= 11604 11080
spec 11104 11032 11105
refl 11602
law 11607
subst 11605 11601 11523 11606 11608
+ 11051 11080
+ 11052 11102
= 11610 11611
+ 10274 8
+ 10274 1
+ 5 11614
= 11613 11615
all 11616
spec 34 11029 1399
spec 11617 11030 11618
spec 11612 11032 11619
subst 11600 11602 11524 11609 11620
refl 11596
law 11622
subst 11599 11595 11524 11621 11623
+ 11051 11073
+ 11050 11102
= 11625 11626
spec 11617 11028 11618
spec 11627 11209 11628
subst 11594 11596 11525 11624 11629
refl 11590
law 11631
subst 11593 11589 11525 11630 11632
+ 11051 11066
+ 5091 11102
= 11634 11635
spec 11617 64 11618
spec 11636 11516 11637
subst 11588 11590 11526 11633 11638
refl 11584
law 11640
subst 11587 11583 11526 11639 11641
+ 11441 1
+ 17 11102
= 11643 11644
spec 2404 11029 2405
spec 11645 11517 11646
subst 11522 11584 11527 11642 11647
subst 11522 11527 11439 11582 11648
* 51 11090
* 11508 11090
+ 11650 11651
* 51 11441
* 11512 11441
+ 11653 11654
= 11655 1
+ 11090 11651
+ 11441 11654
= 11658 11643
= 11654 1
+ 11028 11032
+ 11394 11661
+ 11050 11054
+ 11396 11663
= 11664 1
+ 11030 11661
+ 64 11666
+ 11052 11663
+ 5091 11668
= 11669 11066
+ 11052 11073
+ 11050 11080
= 11671 11672
+ 11140 1
+ 5 11674
= 11143 11675
all 11676
spec 34 11030 1399
spec 11677 11028 11678
spec 11673 11032 11679
refl 11667
law 11681
subst 11670 11666 11516 11680 11682
spec 11399 11661 11400
subst 11665 11667 11517 11683 11684
* 2534 11090
+ 11404 11686
* 5 11441
* 11511 11441
+ 11688 11689
= 11690 1
+ 11394 11686
+ 11396 11689
= 11693 11397
= 11689 1
* 2534 5
* 2534 11029
+ 11696 11697
* 11511 17
* 11511 11051
+ 11699 11700
= 11701 1
+ 11028 11697
+ 11050 11700
= 11704 11073
= 11700 1
* 127 11029
* 1 11707
* 142 11051
* 5 11709
= 11710 59
= 11709 1
* 419 127
* 5175 142
= 11714 2495
refl 11713
law 11716
subst 11715 419 11029 11413 11717
= 1 11714
* 5175 1
* 142 324
= 11720 11721
all 10920
spec 86 127 1399
spec 11723 17 11724
spec 11722 127 11725
subst 11719 11713 11707 11726 11717
subst 11712 11713 11264 11718 11727
subst 11712 11264 11031 11276 11728
refl 11708
law 11730
subst 11711 11707 11031 11729 11731
* 11511 1
* 5 1575
= 11733 11734
spec 85 127 10908
spec 11735 11029 11736
subst 11706 11708 11032 11732 11737
refl 11703
law 11739
subst 11705 11697 11032 11738 11740
+ 1 11700
= 11701 11742
= 11699 1
* 1 163
* 5 161
= 11746 59
refl 11745
law 11748
subst 11747 163 2521 5799 11749
spec 11735 5 11736
subst 11744 11745 11028 11750 11751
refl 11698
law 11753
subst 11743 11696 11028 11752 11754
subst 11702 11703 11661 11741 11755
* 11511 25
+ 11699 11733
= 11757 11758
* 17 435
* 11760 8
* 11760 5
* 11760 1
+ 11762 11763
= 11761 11764
all 11765
spec 74 2534 1399
spec 11766 5 11767
spec 11759 11029 11768
subst 11695 11698 11661 11756 11769
refl 11692
law 11771
subst 11694 11686 11661 11770 11772
+ 1 11689
= 11690 11774
refl 11687
law 11776
subst 11775 11404 11394 11409 11777
subst 11691 11692 11662 11773 11778
* 11512 1
+ 59 11733
= 11780 11781
spec 79 2534 10513
spec 11782 11090 11783
subst 11660 11687 11662 11779 11784
subst 11660 11662 11517 11685 11785
refl 11657
law 11787
subst 11659 11651 11517 11786 11788
+ 1 11654
= 11655 11790
= 11653 1
* 51 11029
+ 233 11793
* 51 11051
+ 3837 11795
= 11796 1
+ 5 11793
+ 17 11795
= 11799 25
spec 56 11029 1399
refl 11798
law 11802
subst 11800 11793 11029 11801 11803
+ 1 11795
= 11796 11805
refl 11794
law 11807
subst 11806 233 5 5950 11808
subst 11797 11798 11090 11804 11809
* 51 25
+ 3837 55
= 11811 11812
spec 4694 5 4695
spec 11813 11029 11814
subst 11792 11794 11090 11810 11815
refl 11652
law 11817
subst 11791 11650 11090 11816 11818
subst 11656 11657 11518 11789 11819
* 11513 1
+ 55 11780
= 11821 11822
spec 2570 11508 2571
spec 11823 11090 11824
subst 11515 11652 11518 11820 11825
subst 11515 11518 11439 11649 11826
* 11509 516
* 11513 11024
= 11829 11821
refl 11828
law 11831
subst 11830 516 11090 11417 11832
* 1 11024
= 11025 11834
= 737 1
+ 11508 51
+ 11512 51
= 11838 1
+ 51 2534
+ 1 11840
+ 5 302
= 11842 4662
spec 34 1 1399
spec 33 51 11844
spec 11843 2534 11845
+ 2534 51
+ 1 11847
+ 11511 51
+ 5 11849
= 11850 8
+ 11511 1
+ 1 11511
= 11852 11853
spec 15 2534 1399
spec 11854 51 11855
refl 11848
law 11857
subst 11851 11847 11840 11856 11858
+ 11512 1
+ 5 11852
= 11860 11861
spec 22 2534 10390
spec 11862 51 11863
subst 11839 11848 11841 11859 11864
subst 11839 11841 11509 11846 11865
s 11508
= 1 11838
+ 11508 0
s 11869
+ 11512 0
s 11871
= 11872 208
add0 11508
law 11874
refl 11870
law 11876
subst 11873 11869 11508 11875 11877
addS 11508 0
law 11879
subst 11839 11870 11867 11878 11880
refl 11837
law 11882
subst 11868 11837 11867 11881 11883
= 737 208
= 639 1
* 2376 1
* 2579 5
= 11888 1
+ 55 324
+ 233 3148
= 11891 1
+ 1 324
+ 5 3148
= 11894 8
spec 5797 1 5798
refl 11893
law 11897
subst 11895 324 2534 11896 11898
+ 1 3148
= 11891 11900
refl 11890
law 11902
subst 11901 55 1 2559 11903
subst 11892 11893 11508 11899 11904
spec 5957 1 5958
subst 11889 11890 11508 11905 11906
= 639 64
refl 374
law 11909
subst 11908 369 2376 5981 11910
subst 11886 11887 11508 11907 11911
refl 515
law 11913
subst 11885 374 11508 11912 11914
subst 11836 11867 11837 11884 11915
subst 11836 11837 11509 11866 11916
refl 517
law 11918
subst 11835 515 11509 11917 11919
subst 11507 11828 11510 11833 11920
subst 11507 11510 11439 11827 11921
refl 518
law 11923
subst 11506 517 11439 11922 11924
subst 11027 11440 11038 11505 11925
subst 11027 11038 522 11435 11926
gen 11927
gen 11928
gen 11929
gen 11930
mp 527 11023 11931
intro 11932
imp 494 9812
all 11934
imp 11935 89
all 11936
imp 11937 89
imp 219 11938
all 11939
spec 11939 1 1399
mp 107 11941 5698
intro 11942
imp 373 9812
all 11944
imp 11945 89
all 11946
imp 11947 89
imp 450 11948
imp 11939 11949
all 11950
imp 4375 505
all 11952
imp 11953 89
all 11954
imp 11955 89
imp 112 11956
ind 11939
* 6 127
s 11959
* 11960 1
* 253 0
s 11962
= 11961 11963
imp 11964 89
all 11965
imp 11966 89
imp 4375 11967
all 11968
spec 11954 0 1399
mp 11969 11970 4398
intro 11971
intro 11972
mp 11957 11958 11973
spec 9034 5 9035
mp 117 11975 9037
mp 450 11976 1399
mp 219 1399 11977
= 7 632
imp 11979 89
all 11980
imp 11981 89
* 8515 17
s 11983
= 9822 11984
imp 11985 89
all 11986
imp 11987 89
imp 11982 11988
all 11989
imp 11990 89
all 11991
imp 11992 89
* 455 5
= 11994 10017
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
* 585 5
= 12001 10028
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 4554 12008
imp 5321 12009
imp 8513 12010
imp 1613 12011
imp 8083 8563
imp 315 12013
all 12014
* 756 5
s 10053
= 12016 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 450 12024
imp 8644 12025
imp 12015 12026
imp 8559 12027
all 12028
= 302 590
imp 12030 89
all 12031
imp 12032 89
= 59 761
imp 12034 89
all 12035
imp 12036 89
imp 434 12037
imp 315 12038
all 12039
* 789 5
* 7798 1
s 12042
= 12041 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 450 12050
imp 446 12051
imp 12040 12052
imp 12033 12053
all 12054
all 12055
spec 471 127 1399
spec 12056 17 12057
spec 12029 17 12058
spec 12012 5 12059
mp 430 12060 1399
mp 442 12061 1399
mp 5317 12062 5351
mp 811 12063 1399
= 7 634
imp 12065 89
all 12066
imp 12067 89
* 10158 17
s 12069
= 10190 12070
imp 12071 89
all 12072
imp 12073 89
imp 12068 12074
all 12075
imp 12076 89
all 12077
imp 12078 89
= 7 844
imp 12080 89
all 12081
imp 12082 89
* 8788 1
* 8819 17
s 12085
= 12084 12086
imp 12087 89
all 12088
imp 12089 89
imp 12083 12090
all 12091
imp 12092 89
all 12093
imp 12094 89
* 142 12070
+ 12096 17
* 10158 12097
s 12098
= 10190 12099
imp 12100 89
all 12101
imp 12102 89
imp 12068 12103
all 12104
* 17 10017
+ 12106 1
spec 12093 12107 1399
* 789 1
= 12109 5
imp 12110 89
all 12111
imp 12112 89
s 10266
* 9871 12114
* 127 12114
+ 12116 5
* 8515 12117
s 12118
= 1 12099
* 10158 1
s 12121
* 142 12122
+ 12123 1
* 10158 12124
s 12125
* 10160 12122
= 12126 12127
* 8819 1
s 12129
* 5 12130
+ 12131 1
* 8819 12132
s 12133
* 8819 5
s 12135
* 12136 12130
= 12134 12137
all 12138
spec 482 8515 1399
spec 12139 127 12140
spec 12128 5 12141
refl 12119
law 12143
subst 12120 12119 12115 12142 12144
= 1 142
imp 12146 89
* 10160 12070
= 10190 12148
imp 12149 89
all 12150
imp 12151 89
* 8819 435
s 12153
= 12109 12154
imp 12155 89
all 12156
imp 12157 89
* 12154 5
= 12109 12159
imp 12160 89
all 12161
imp 12162 89
imp 12158 12163
= 10110 17
imp 12165 89
all 12166
imp 12167 89
= 10110 69
imp 12169 89
all 12170
imp 12171 89
imp 12168 12172
all 12173
* 208 583
s 12175
spec 335 12176 1399
spec 12174 9871 12177
spec 12164 12114 12178
= 7 435
imp 12180 89
all 12181
imp 12182 89
= 12084 12154
imp 12184 89
all 12185
imp 12186 89
imp 10187 12187
spec 12188 1 1399
spec 224 142 6538
spec 338 1 1399
spec 337 142 12191
mp 12068 12192 1399
mp 7941 12190 12193
mp 12147 12194 1399
mp 12183 12189 12195
mp 10194 12179 12196
mp 12152 1399 12197
intro 12198
* 8819 127
s 12200
* 12154 12201
= 12084 12202
imp 12203 89
all 12204
imp 12205 89
subst 896 1 142 1399 1431
* 844 761
s 12208
* 12209 1
= 12210 5
imp 12211 89
all 12212
imp 12213 89
* 12114 9871
= 1 12148
* 10160 1
* 1 10160
= 12217 12218
spec 66 9871 1399
spec 12219 12114 12220
refl 12115
law 12222
subst 12216 12115 12215 12221 12223
* 7768 1
= 12225 12070
imp 12226 89
all 12227
imp 12228 89
= 12210 12201
imp 12230 89
all 12231
imp 12232 89
* 12201 5
= 12210 12234
imp 12235 89
all 12236
imp 12237 89
imp 12233 12238
* 1621 794
s 12240
* 12241 1
= 12242 17
imp 12243 89
all 12244
imp 12245 89
= 12242 69
imp 12247 89
all 12248
imp 12249 89
imp 12246 12250
all 12251
spec 335 7739 1399
spec 12252 12114 12253
spec 12239 9871 12254
* 7739 17
= 12256 12114
spec 12227 17 1399
mp 12257 12258 1399
intro 12259
mp 12229 12255 12260
subst 12214 12215 12115 12224 12261
subst 12206 142 1 12207 12262
mp 12152 1399 12263
intro 12264
mp 12147 12199 12265
intro 12266
dne 12267
subst 12113 12115 12119 12145 12268
intro 12269
gen 12270
mp 12105 12108 12271
intro 12272
mp 12095 1399 12273
intro 12274
gen 12275
mp 11997 1399 12276
intro 12277
dne 12278
mp 12079 1399 12279
intro 12280
gen 12281
mp 12000 12064 12282
intro 12283
dne 12284
mp 11993 1399 12285
intro 12286
gen 12287
mp 11937 11978 12288
intro 12289
dne 12290
intro 12291
intro 12292
gen 12293
mp 11951 11974 12294
mp 11940 11943 12295
intro 12296
intro 12297
gen 12298
gen 12299
mp 514 11933 12300
intro 12301
* 17 5752
+ 12303 5
* 127 12304
s 12305
= 12306 1
* 5 1073
* 1 12308
+ 2494 5091
+ 12309 12310
+ 51 12311
s 419
* 12313 5752
= 1 12314
= 12314 1
+ 51 5091
+ 51 2494
* 12317 12318
+ 51 11029
* 12320 5786
= 12321 1
+ 12309 5091
+ 12318 12323
* 5 11031
+ 12325 11029
+ 5786 12326
= 12327 1
+ 2494 12323
+ 51 12329
+ 2521 12326
+ 51 12331
= 12332 302
+ 12325 1
+ 2521 12334
+ 12325 2523
= 12335 12336
+ 5790 8
+ 5 5791
= 12338 12339
all 12340
spec 34 2494 1399
spec 12341 12309 12342
spec 12337 5091 12343
refl 12330
law 12345
subst 12333 12329 12311 12344 12346
+ 5786 1
+ 51 2523
= 12348 12349
spec 4664 2494 4665
spec 12350 12323 12351
subst 12328 12330 12312 12347 12352
* 51 12318
* 5091 12318
+ 12354 12355
* 51 5786
* 11029 5786
+ 12357 12358
= 12359 1
+ 12318 12355
+ 5786 12358
= 12362 12348
= 12358 1
+ 5091 12309
+ 11029 1
+ 1 11029
= 12366 12367
spec 15 5091 1399
spec 12368 12309 12369
* 5091 2494
+ 11334 12371
* 11029 51
* 11029 2521
+ 12373 12374
= 12375 1
+ 5091 12371
+ 11029 12374
= 12378 12366
= 12374 1
* 1 1073
* 5 12381
* 5 5138
* 17 12383
= 12384 1
* 64 1073
spec 11343 1073 11344
* 59 1073
* 69 5138
* 1 5138
= 12389 12390
refl 12388
law 12392
subst 12391 59 64 5096 12393
= 1 12389
* 163 1
* 127 59
= 12396 12397
all 12398
spec 86 5 1399
spec 12399 1 12400
spec 84 1073 12401
subst 12395 12388 12382 12402 12393
subst 12385 12388 12386 12394 12403
subst 12385 12386 12309 12387 12404
* 17 2494
* 5 12406
* 127 2521
* 17 12408
= 12409 70
= 12408 1
* 2494 17
* 2521 1
* 5 324
= 12413 12414
spec 85 17 10908
spec 12415 17 12416
* 70 17
* 163 127
= 12419 2534
refl 12418
law 12421
subst 12420 70 2494 2537 12422
= 1 12419
spec 11273 1 11274
spec 12398 17 12425
subst 12424 12418 12406 12426 12422
subst 12411 12418 12412 12423 12427
subst 12411 12412 12381 12417 12428
refl 12407
law 12430
subst 12410 12406 12381 12429 12431
* 17 324
= 11361 12433
spec 12399 17 12400
spec 12434 2494 12435
subst 12380 12407 12382 12432 12436
subst 12380 12382 12309 12405 12437
refl 12377
law 12439
subst 12379 12371 12309 12438 12440
+ 1 12374
= 12375 12442
spec 53 5091 1399
refl 12372
law 12445
subst 12443 11334 5091 12444 12446
subst 12376 12377 12365 12441 12447
* 11029 302
+ 12373 11361
= 12449 12450
* 11051 8
* 11051 5
+ 12453 11269
= 12452 12454
all 12455
spec 74 5091 1399
spec 12456 51 12457
spec 12451 2494 12458
subst 12364 12372 12365 12448 12459
subst 12364 12365 12323 12370 12460
refl 12361
law 12462
subst 12363 12355 12323 12461 12463
+ 1 12358
= 12359 12465
= 12357 1
* 51 2494
+ 964 12468
* 51 2521
+ 964 12470
= 12471 1
+ 51 12468
+ 51 12470
= 12474 302
spec 56 2494 1399
refl 12473
law 12477
subst 12475 12468 2494 12476 12478
+ 1 12470
= 12471 12480
refl 12469
law 12482
subst 12481 964 51 4678 12483
subst 12472 12473 12318 12479 12484
spec 4690 2494 4696
subst 12467 12469 12318 12485 12486
refl 12356
law 12488
subst 12466 12354 12318 12487 12489
subst 12360 12361 12324 12464 12490
* 12320 1
+ 55 11361
= 12492 12493
spec 2570 5091 2571
spec 12494 12318 12495
subst 12322 12356 12324 12491 12496
subst 12322 12324 12312 12353 12497
* 12317 473
* 12320 5752
= 12500 12492
= 5752 1
+ 2494 51
+ 1 2521
= 2523 12504
spec 15 2494 1399
spec 12505 51 12506
s 2494
= 1 5789
= 5789 1
+ 2494 0
s 12511
= 5810 208
add0 2494
law 12514
refl 12512
law 12516
subst 12513 12511 2494 12515 12517
addS 2494 0
law 12519
subst 12510 12512 12508 12518 12520
refl 12503
law 12522
subst 12509 12503 12508 12521 12523
= 5752 208
refl 473
law 12526
subst 12525 70 2494 2537 12527
subst 12502 12508 12503 12524 12528
subst 12502 12503 12318 12507 12529
refl 12499
law 12531
subst 12501 473 12318 12530 12532
* 1 5752
= 12314 12534
= 12313 1
+ 5091 51
spec 12368 51 12369
s 5091
+ 11029 51
= 1 12540
= 12540 1
+ 5091 0
s 12543
+ 11029 0
s 12545
= 12546 208
add0 5091
law 12548
refl 12544
law 12550
subst 12547 12543 5091 12549 12551
addS 5091 0
law 12553
subst 12542 12544 12539 12552 12554
refl 12537
law 12556
subst 12541 12537 12539 12555 12557
= 12313 208
spec 2535 5 2536
refl 478
law 12561
subst 12559 69 5091 12560 12562
subst 12536 12539 12537 12558 12563
subst 12536 12537 12317 12538 12564
refl 479
law 12566
subst 12535 478 12317 12565 12567
subst 12316 12499 12319 12533 12568
subst 12316 12319 12312 12498 12569
subst 12315 479 12312 12570 12567
+ 12311 51
+ 2521 11029
+ 12325 12573
+ 12574 51
= 12575 1
+ 51 12310
+ 12309 12577
+ 12325 302
+ 51 12334
= 12579 12580
* 17 11053
+ 12582 8
+ 12582 1
+ 5 12584
= 12583 12585
all 12586
spec 34 12309 1399
spec 12587 51 12588
spec 12581 12310 12589
+ 12310 51
+ 12309 12591
+ 12573 51
+ 12325 12593
= 12594 12334
= 12593 1
+ 2494 12317
+ 2521 302
= 12598 12349
spec 12341 51 12342
spec 12599 5091 12600
+ 2494 12537
+ 2521 12540
= 12603 2523
refl 12602
law 12605
subst 12604 12537 12317 12538 12606
+ 12573 1
+ 2521 12366
= 12608 12609
+ 5790 5
+ 12611 1
= 12612 12338
all 12613
spec 23 2494 1399
spec 12614 5091 12615
spec 12610 51 12616
subst 12596 12602 12597 12607 12617
subst 12596 12597 12577 12601 12618
refl 12592
law 12620
subst 12595 12591 12577 12619 12621
+ 12574 1
+ 12325 12608
= 12623 12624
+ 12582 5
+ 12626 1
= 12627 12583
all 12628
spec 23 12309 1399
spec 12629 12310 12630
spec 12625 51 12631
subst 12576 12592 12578 12622 12632
subst 12576 12578 12312 12590 12633
s 12311
= 1 12575
+ 12311 0
s 12637
+ 12574 0
s 12639
= 12640 208
add0 12311
law 12642
refl 12638
law 12644
subst 12641 12637 12311 12643 12645
addS 12311 0
law 12647
subst 12576 12638 12635 12646 12648
refl 12572
law 12650
subst 12636 12572 12635 12649 12651
= 12306 208
= 12305 1
* 1 5091
+ 12655 5
+ 1 12656
* 17 12657
* 5 11029
+ 12659 17
+ 5 12660
* 127 12661
= 12662 1
* 17 12656
+ 70 12664
* 127 12660
+ 163 12666
= 12667 1
+ 2494 12664
+ 2521 12666
= 12670 2523
= 12666 1
* 17 12655
+ 12673 69
* 127 12659
+ 12675 419
= 12676 1
+ 12309 69
+ 12325 419
= 12679 12334
refl 12678
law 12681
subst 12680 69 5091 12560 12682
+ 1 419
= 12676 12684
= 12675 1
* 17 5091
* 1 12687
* 5 11707
= 12689 59
= 11707 1
* 5091 17
spec 12434 17 12435
* 69 17
= 11713 2534
refl 12694
law 12696
subst 12695 69 5091 12560 12697
= 1 11713
* 419 1
* 127 70
= 12700 12701
spec 11273 5 11274
spec 12702 17 12703
subst 12699 12694 12687 12704 12697
subst 12691 12694 12692 12698 12705
subst 12691 12692 12308 12693 12706
refl 12688
law 12708
subst 12690 12687 12308 12707 12709
* 2494 5091
spec 12415 5091 12416
* 70 5091
* 163 11029
= 12714 11030
refl 12713
law 12716
subst 12715 70 2494 2537 12717
= 1 12714
spec 12398 5091 12425
subst 12719 12713 12673 12720 12717
subst 12686 12713 12711 12718 12721
subst 12686 12711 12688 12712 12722
subst 12686 12688 12309 12710 12723
refl 12674
law 12725
subst 12685 12673 12309 12724 12726
subst 12677 12678 12323 12683 12727
+ 12659 1
* 127 12729
+ 12675 324
= 12730 12731
spec 11242 12655 11243
spec 12732 5 12733
subst 12672 12674 12323 12728 12734
refl 12669
law 12736
subst 12671 12664 12323 12735 12737
+ 1 12666
= 12667 12739
refl 12665
law 12741
subst 12740 70 2494 2537 12742
subst 12668 12669 12329 12738 12743
spec 11242 1 11243
spec 10456 12656 12745
subst 12663 12665 12329 12744 12746
subst 12663 12329 12311 12344 12747
= 12305 324
= 12304 1
+ 12656 1
+ 12660 5
= 12752 1
+ 12655 13
+ 12659 8
+ 5 12729
= 12755 12756
* 17 11051
+ 12758 8
+ 12758 1
+ 5 12760
= 12759 12761
all 12762
spec 34 12655 1399
spec 12763 1 12764
spec 12757 5 12765
+ 12655 8
+ 12659 18
= 12768 12729
refl 12767
law 12770
subst 12769 8 13 10633 12771
+ 12660 1
+ 12659 25
= 12773 12774
+ 12758 5
+ 12776 1
= 12777 12759
all 12778
spec 23 12655 1399
spec 12779 5 12780
spec 12775 1 12781
subst 12753 12767 12754 12772 12782
subst 12753 12754 12657 12766 12783
= 12304 13
= 12303 1
* 5 12318
* 17 5786
= 12788 1
+ 5 12655
spec 2460 12655 2461
* 5 2494
+ 2645 12792
* 17 2521
+ 10443 12794
= 12795 1
+ 5 12792
+ 17 12794
= 12798 25
= 12794 1
* 64 17
spec 11343 17 11344
* 59 17
* 69 127
= 12804 2534
refl 12803
law 12806
subst 12805 59 64 5096 12807
= 1 12804
spec 84 17 12401
subst 12809 12803 12792 12810 12807
subst 12800 12803 12801 12808 12811
subst 12800 12801 12655 12802 12812
refl 12797
law 12814
subst 12799 12792 12655 12813 12815
+ 1 12794
= 12795 12817
refl 12793
law 12819
subst 12818 2645 5 5124 12820
subst 12796 12797 12790 12816 12821
spec 10472 2494 10473
subst 12789 12793 12790 12822 12823
subst 12789 12790 12656 12791 12824
= 12303 70
refl 474
law 12827
subst 12826 473 12318 12530 12828
subst 12786 12787 12656 12825 12829
refl 475
law 12831
subst 12785 474 12656 12830 12832
subst 12750 12751 12657 12784 12833
refl 476
law 12835
subst 12749 475 12657 12834 12836
subst 12654 12658 12311 12748 12837
refl 477
law 12839
subst 12653 476 12311 12838 12840
subst 12307 12635 12572 12652 12841
subst 12307 12572 12312 12634 12842
subst 12307 12312 479 12571 12843
gen 12844
gen 12845
gen 12846
mp 483 12302 12847
intro 12848
* 7115 5
* 7739 1
s 12851
= 12850 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
= 58 435
imp 12860 89
all 12861
spec 8512 208 1399
spec 306 1 1399
mp 306 12863 12864
imp 706 201
imp 8377 12866
spec 4388 17 4389
spec 12867 127 12868
+ 208 5
= 12870 17
spec 492 5 1399
+ 6 17
= 12873 1
+ 51 13
+ 183 5
= 1 12876
= 12876 1
+ 2438 5
= 12879 1
+ 51 18
= 12881 302
refl 4662
law 12883
subst 12882 8 13 10633 12884
+ 2438 1
= 12886 2379
spec 4664 5 4665
spec 12887 1 12888
subst 12880 4662 12875 12885 12889
= 12876 13
refl 7
law 12892
subst 12891 6 2436 2480 12893
subst 12878 4661 12875 12890 12894
subst 12877 7 12875 12895 12893
+ 302 5
spec 4663 5 6276
= 12873 42
refl 12870
law 12900
subst 12899 208 302 5650 12901
subst 12874 12897 12875 12898 12902
subst 12874 12875 7 12896 12903
subst 12874 7 17 1399 12904
mp 12871 12872 12905
intro 12906
mp 494 12869 12907
mp 5214 12908 1399
mp 4554 12865 12909
* 8666 5
s 12225
= 12911 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
* 7115 1
* 7114 7114
* 7114 12921
s 12922
= 12920 12923
imp 12924 89
all 12925
= 302 7114
imp 12927 89
all 12928
imp 12929 89
spec 417 451 1399
spec 3703 435 3704
mp 3693 12932 3706
mp 8559 12933 1399
mp 12930 12931 12934
* 634 761
s 12936
* 12937 5
s 12210
= 12938 12939
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
* 632 8665
* 5488 12947
+ 12948 5
* 8666 12949
= 12950 12912
imp 12951 89
all 12952
imp 12953 89
* 369 7114
* 2000 12955
+ 12956 1
spec 12944 12957 1399
* 7115 12957
* 7739 12956
s 12960
= 12959 12961
spec 12952 12956 1399
= 12950 1
* 7115 12956
+ 12965 12920
* 8666 12948
+ 12967 12911
= 12968 1
+ 12965 12923
* 8665 8665
* 8665 12971
s 12972
+ 12967 12973
= 12974 1
* 584 12956
s 12976
+ 12965 12977
* 7677 12948
s 12979
+ 12967 12980
= 12981 1
+ 7115 584
* 12983 12956
s 12984
+ 8666 7677
* 12986 12948
s 12987
* 1 12948
s 12989
= 12988 12990
= 1 7768
= 7768 1
+ 369 183
* 12994 583
s 12995
+ 632 369
* 12997 590
s 12998
= 12999 1
+ 7114 584
s 13001
= 1 12986
+ 8666 1
+ 8665 1
s 13005
= 13004 13006
spec 11 7114 1399
spec 13007 584 13008
refl 12983
law 13010
subst 13003 12983 13002 13009 13011
= 12999 208
* 12997 1
+ 642 374
= 13014 13015
+ 634 5
* 13017 1
+ 2956 59
= 13018 13019
all 13020
spec 80 369 1399
spec 13021 183 13022
spec 13016 583 13023
refl 12996
law 13025
subst 13013 12995 13001 13024 13026
subst 13000 13002 12983 13012 13027
* 1 590
s 13029
= 7768 13030
+ 369 17
s 13032
= 1 12997
addS 369 17
law 13035
refl 12994
law 13037
subst 13034 12994 13033 13036 13038
= 634 208
+ 632 127
= 1 13041
refl 13032
law 13043
subst 13042 13032 142 1399 13044
refl 632
law 13046
subst 13040 142 13032 13045 13047
subst 10604 13033 12994 13039 13048
refl 7739
law 13050
subst 13031 632 12994 13049 13051
subst 12993 12996 12983 13028 13052
subst 12992 7739 12983 13053 13051
refl 12985
law 13055
subst 12991 12983 7739 13054 13056
+ 12965 12976
s 13058
+ 12967 12979
s 13060
= 13061 208
= 1 12987
* 12986 1
* 8666 1
* 7677 1
+ 13065 13066
= 13064 13067
+ 12937 5
* 13069 1
* 12937 1
+ 13071 59
= 13070 13072
all 13073
spec 80 7115 1399
spec 13074 584 13075
spec 13068 12956 13076
refl 12984
law 13078
subst 13063 12984 13058 13077 13079
refl 13059
law 13081
subst 13062 13058 12984 13080 13082
addS 12965 12976
law 13084
subst 12982 13059 12985 13083 13085
subst 12982 12985 12961 13057 13086
+ 12967 208
= 12974 13088
= 1 12979
= 12979 1
* 183 2000
* 583 12955
* 13092 13093
* 590 12947
* 1 13095
= 13096 12972
* 369 5488
= 1 13098
= 13098 1
* 369 267
* 632 5479
= 13102 642
refl 13101
law 13104
subst 13103 267 583 1399 13105
+ 12659 2521
+ 5091 13107
+ 5 13108
= 1 13102
= 13102 1
+ 5 5091
* 2376 13112
* 2579 11033
= 13114 1
+ 13112 13107
+ 11033 1
+ 17 12366
= 13117 13118
spec 2404 5091 2405
spec 13119 13107 13120
* 51 13112
* 127 13112
+ 13122 13123
* 51 11033
* 142 11033
+ 13125 13126
= 13127 1
+ 13112 13123
+ 11033 13126
= 13130 13117
= 13126 1
+ 2521 12659
spec 5793 12659 5794
* 127 5091
+ 163 13135
* 142 11029
+ 161 13137
= 13138 1
+ 2521 13135
+ 5790 13137
= 13141 5791
= 13137 1
* 5 419
* 17 5175
= 13145 70
refl 13144
law 13147
subst 13146 419 11029 11413 13148
* 2521 17
* 5790 1
* 17 1575
= 13151 13152
spec 12399 127 12400
spec 13153 17 13154
* 163 17
* 161 127
= 13157 2534
refl 13156
law 13159
subst 13158 163 2521 5799 13160
= 1 13157
* 161 1
* 142 70
= 13163 13164
spec 11723 5 11724
spec 13165 17 13166
subst 13162 13156 13135 13167 13160
subst 13143 13156 13150 13161 13168
subst 13143 13150 13144 13155 13169
subst 13143 13144 12659 13149 13170
refl 13140
law 13172
subst 13142 13135 12659 13171 13173
+ 1 13137
= 13138 13175
refl 13136
law 13177
subst 13176 163 2521 5799 13178
subst 13139 13140 13133 13174 13179
* 142 25
+ 161 1575
= 13181 13182
* 435 8
+ 2517 1584
= 13184 13185
all 13186
spec 74 127 1399
spec 13187 5 13188
spec 13183 5091 13189
subst 13132 13136 13133 13180 13190
subst 13132 13133 13107 13134 13191
refl 13129
law 13193
subst 13131 13123 13107 13192 13194
+ 1 13126
= 13127 13196
= 13125 1
* 51 5091
+ 233 13199
+ 3837 11793
= 13201 1
+ 5 13199
+ 17 11793
= 13204 25
spec 56 5091 1399
refl 13203
law 13207
subst 13205 13199 5091 13206 13208
+ 1 11793
= 13201 13210
refl 13200
law 13212
subst 13211 233 5 5950 13213
subst 13202 13203 13112 13209 13214
spec 11813 5091 11814
subst 13198 13200 13112 13215 13216
refl 13124
law 13218
subst 13197 13122 13112 13217 13219
subst 13128 13129 13116 13195 13220
spec 5957 13112 5958
subst 13115 13124 13116 13221 13222
subst 13115 13116 13109 13121 13223
* 2376 267
* 2579 5479
= 13226 5955
= 5479 1
* 2438 5
* 2376 17
= 13230 1
+ 233 69
+ 3837 419
= 13233 1
+ 5 69
+ 17 419
= 13236 25
refl 13235
law 13238
subst 13237 69 5091 12560 13239
= 13233 12684
refl 13232
law 13242
subst 13241 233 5 5950 13243
subst 13234 13235 13112 13240 13244
= 11887 11890
spec 2570 17 2571
spec 13246 5 13247
subst 13231 13232 13112 13245 13248
= 5479 2494
= 369 1
spec 8192 51 8193
= 1 2388
= 2388 1
= 5966 208
refl 2467
law 13256
subst 13255 2190 17 2192 13257
addS 17 0
law 13259
subst 13254 2467 183 13258 13260
refl 1406
law 13262
subst 13253 1406 183 13261 13263
subst 13251 1406 2438 13252 13264
refl 267
law 13266
subst 13250 183 2438 13265 13267
subst 13228 13229 13112 13249 13268
refl 13225
law 13270
subst 13227 267 13112 13269 13271
* 1 5479
= 13102 13273
subst 13274 369 2376 5981 13105
subst 13111 13225 13113 13272 13275
subst 13111 13113 13109 13224 13276
subst 13110 13101 13109 13277 13105
* 2438 5933
+ 17 5790
* 2376 13280
= 13281 1
+ 5091 12659
+ 5933 13283
+ 11029 12758
+ 13280 13285
= 13286 1
+ 2521 13283
+ 5 13288
+ 5790 13285
+ 17 13290
= 13291 25
= 13290 1
+ 5091 13133
+ 5790 12758
+ 11029 13295
= 13296 12366
refl 13294
law 13298
subst 13297 13133 13107 13134 13299
+ 5790 12366
+ 11029 5791
= 13301 13302
+ 11156 8
+ 11156 1
+ 5 13305
= 13304 13306
all 13307
spec 34 2521 1399
spec 13308 5091 13309
spec 13303 12659 13310
subst 13293 13294 13108 13300 13311
refl 13289
law 13313
subst 13292 13288 13108 13312 13314
+ 13280 1
+ 17 5791
= 13316 13317
spec 2404 2521 2405
spec 13318 13283 13319
subst 13287 13289 13109 13315 13320
* 51 5933
* 17 5933
+ 13322 13323
* 51 13280
* 127 13280
+ 13325 13326
= 13327 1
+ 5933 13323
+ 13280 13326
= 13330 13316
= 13326 1
+ 69 12794
* 127 5790
+ 419 13334
= 13335 1
+ 5091 12794
+ 11029 13334
= 13338 12366
= 13334 1
* 5091 127
spec 12434 127 12435
* 419 142
= 13343 2495
refl 12804
law 13345
subst 13344 69 5091 12560 13346
= 1 13343
spec 12702 127 12703
subst 13348 12804 12794 13349 13346
subst 13340 12804 13341 13347 13350
subst 13340 13341 12659 13342 13351
refl 13337
law 13353
subst 13339 12794 12659 13352 13354
+ 1 13334
= 13335 13356
refl 13333
law 13358
subst 13357 69 5091 12560 13359
subst 13336 13337 13283 13355 13360
* 127 25
+ 419 324
= 13362 13363
spec 11242 5 11243
spec 13364 2521 13365
subst 13332 13333 13283 13361 13366
refl 13329
law 13368
subst 13331 13323 13283 13367 13369
+ 1 13326
= 13327 13371
= 13325 1
+ 233 12470
* 51 5790
+ 3837 13375
= 13376 1
+ 5 12470
+ 17 13375
= 13379 25
spec 56 2521 1399
refl 13378
law 13382
subst 13380 12470 2521 13381 13383
+ 1 13375
= 13376 13385
refl 13374
law 13387
subst 13386 233 5 5950 13388
subst 13377 13378 5933 13384 13389
spec 11813 2521 11814
subst 13373 13374 5933 13390 13391
refl 13324
law 13393
subst 13372 13322 5933 13392 13394
subst 13328 13329 13284 13370 13395
spec 13246 5933 13247
subst 13282 13324 13284 13396 13397
subst 13282 13284 13109 13321 13398
* 2438 2000
* 2376 5488
= 13401 11887
refl 13400
law 13403
subst 13402 2000 5933 5985 13404
* 1 5488
= 13098 13406
refl 13092
law 13408
subst 13407 183 2438 13265 13409
subst 13100 13400 13279 13405 13410
subst 13100 13279 13109 13399 13411
subst 13100 13109 13101 13278 13412
subst 13100 13101 7114 13106 13413
subst 13099 13092 7114 13414 13409
* 8665 1
= 13416 12972
= 1 13095
= 13095 1
* 583 369
* 13420 7114
* 590 632
* 13422 8665
* 1 8665
= 13423 13424
= 3526 13029
spec 66 583 1399
spec 13426 369 13427
refl 13421
law 13429
subst 13425 13420 7114 13428 13430
= 1 13423
* 13422 1
* 590 642
= 13433 13434
* 761 5
* 13436 1
* 761 59
= 13437 13438
all 13439
spec 86 583 1399
spec 13440 369 13441
spec 13435 7114 13442
subst 13432 13421 13093 13443 13430
subst 13419 13421 12921 13431 13444
refl 13093
law 13446
subst 13418 13093 12921 13445 13447
refl 12922
law 13449
subst 13417 12921 13093 13448 13450
subst 13097 7114 13092 13415 13451
* 5488 1
* 7677 13453
* 13098 3526
= 13454 13455
* 7723 59
* 761 1
* 639 13458
= 13457 13459
all 13460
* 2970 59
* 1204 70
= 13462 13463
all 13464
all 13465
spec 425 183 1399
spec 13466 583 13467
spec 13461 2000 13468
spec 13456 12955 13469
subst 13091 13094 12922 13452 13470
refl 12976
law 13472
subst 13090 12976 12922 13471 13473
refl 12970
law 13475
subst 13089 12922 12976 13474 13476
subst 12975 12978 12961 13087 13477
+ 12967 1
= 12968 13479
refl 12966
law 13481
subst 13480 12920 12923 1399 13482
subst 12969 12970 12961 13478 13483
+ 12948 1
* 8666 13485
+ 12967 13065
= 13486 13487
* 12937 8
+ 12938 13071
= 13489 13490
all 13491
spec 74 7115 1399
spec 13492 12956 13493
spec 13488 1 13494
subst 12964 12966 12961 13484 13495
mp 12962 12963 13496
intro 13497
mp 12954 12958 13498
intro 13499
mp 12946 1399 13500
intro 13501
gen 13502
mp 12926 12935 13503
intro 13504
dne 13505
mp 12919 1399 13506
intro 13507
gen 13508
mp 12862 12910 13509
intro 13510
dne 13511
mp 12859 1399 13512
intro 13513
gen 13514
mp 449 1399 13515
intro 13516
dne 13517
intro 13518
intro 13519
intro 13520
intro 13521
gen 13522
gen 13523
gen 13524
gen 13525
mp 472 12849 13526
intro 13527
* 5175 69
= 13529 1
* 127 83
* 127 69
* 142 13532
= 13533 1
* 127 11342
* 161 163
= 1 13536
spec 13165 70 13166
refl 421
law 13539
subst 13537 421 13535 13538 13540
= 13533 1575
= 13532 1
* 17 163
= 1 13544
= 13544 1
= 13544 70
refl 11342
law 13548
subst 13547 70 2494 2537 13549
subst 13546 12792 12655 12813 13550
subst 13545 11342 12655 13551 13549
* 17 64
= 13135 1
* 1 69
= 13144 59
refl 13555
law 13557
subst 13556 69 5091 12560 13558
* 2494 5
spec 12415 5 12416
* 70 5
= 13156 2494
refl 13562
law 13564
subst 13563 70 2494 2537 13565
= 1 13156
spec 12398 5 12425
subst 13567 13562 13553 13568 13565
subst 13554 13562 13560 13566 13569
subst 13554 13560 13555 13561 13570
subst 13554 13555 12655 13559 13571
= 13532 324
refl 83
law 13574
subst 13573 59 64 5096 13575
subst 13543 13553 12655 13572 13576
subst 13543 12655 11342 13552 13577
refl 13531
law 13579
subst 13542 83 11342 13578 13580
subst 13534 13535 421 13541 13581
spec 11722 59 11725
subst 13530 13531 421 13582 13583
gen 13584
gen 13585
gen 13586
gen 13587
mp 426 13528 13588
intro 13589
spec 408 1 1399
mp 315 13591 1399
* 17 1073
s 13593
= 1231 13594
imp 13595 89
all 13596
imp 13597 89
s 59
* 6 13599
= 13600 412
spec 13596 13599 1399
s 64
* 208 13603
* 1 4910
s 13605
= 13604 13606
subst 1113 5 208 1399 2489
* 6 5
s 13609
* 6163 13610
= 13611 1
+ 4910 13605
+ 4910 13613
+ 4910 13614
+ 1 13615
+ 1 13616
+ 1 13617
+ 51 13618
+ 51 13619
* 208 5435
s 13621
* 6 978
s 13623
= 1 13624
= 13624 1
+ 13619 51
+ 410 411
+ 410 13628
+ 410 13629
+ 5 13630
+ 5 13631
+ 5 13632
+ 51 13633
+ 13634 51
= 13635 1
+ 13618 51
+ 51 13637
+ 13633 51
+ 51 13639
= 13640 302
= 13639 1
+ 51 13617
+ 1 13643
spec 11843 13617 11845
+ 13617 51
+ 1 13646
+ 13632 51
+ 5 13648
= 13649 8
= 13648 1
+ 51 13616
+ 1 13652
spec 11843 13616 11845
+ 13616 51
+ 1 13655
+ 13631 51
+ 5 13657
= 13658 8
= 13657 1
+ 51 13615
+ 1 13661
spec 11843 13615 11845
+ 13615 51
+ 1 13664
+ 13630 51
+ 5 13666
= 13667 8
= 13666 1
+ 51 13614
+ 4910 13670
+ 410 302
= 13672 6378
spec 6369 51 6370
spec 13673 13614 13674
+ 13614 51
+ 4910 13676
+ 13629 51
+ 410 13678
= 13679 984
= 13678 1
+ 51 13613
+ 4910 13682
spec 13673 13613 13674
+ 13613 51
+ 4910 13685
+ 13628 51
+ 410 13687
= 13688 984
= 13687 1
+ 51 13605
+ 4910 13691
spec 13673 13605 13674
+ 13605 51
+ 4910 13694
+ 411 51
+ 410 13696
= 13697 984
+ 411 1
+ 1 411
= 13699 13700
spec 15 13605 1399
spec 13701 51 13702
refl 13695
law 13704
subst 13698 13694 13691 13703 13705
+ 13628 1
+ 410 13699
= 13707 13708
+ 1073 5
+ 13710 1
= 13711 6366
all 13712
spec 23 4910 1399
spec 13713 13605 13714
spec 13709 51 13715
subst 13690 13695 13692 13706 13716
subst 13690 13692 13682 13693 13717
refl 13686
law 13719
subst 13689 13685 13682 13718 13720
+ 13629 1
+ 410 13707
= 13722 13723
spec 13713 13613 13714
spec 13724 51 13725
subst 13681 13686 13683 13721 13726
subst 13681 13683 13670 13684 13727
refl 13677
law 13729
subst 13680 13676 13670 13728 13730
+ 13630 1
+ 410 13722
= 13732 13733
spec 13713 13614 13714
spec 13734 51 13735
subst 13669 13677 13671 13731 13736
subst 13669 13671 13661 13675 13737
refl 13665
law 13739
subst 13668 13664 13661 13738 13740
+ 13631 1
+ 5 13732
= 13742 13743
spec 22 13615 10390
spec 13744 51 13745
subst 13660 13665 13662 13741 13746
subst 13660 13662 13652 13663 13747
refl 13656
law 13749
subst 13659 13655 13652 13748 13750
+ 13632 1
+ 5 13742
= 13752 13753
spec 22 13616 10390
spec 13754 51 13755
subst 13651 13656 13653 13751 13756
subst 13651 13653 13643 13654 13757
refl 13647
law 13759
subst 13650 13646 13643 13758 13760
+ 13633 1
+ 5 13752
= 13762 13763
spec 22 13617 10390
spec 13764 51 13765
subst 13642 13647 13644 13761 13766
subst 13642 13644 13619 13645 13767
refl 13638
law 13769
subst 13641 13637 13619 13768 13770
+ 13634 1
+ 51 13762
= 13772 13773
spec 4664 13618 4665
spec 13774 51 13775
subst 13636 13638 13620 13771 13776
s 13619
= 1 13635
+ 13619 0
s 13780
+ 13634 0
s 13782
= 13783 208
add0 13619
law 13785
refl 13781
law 13787
subst 13784 13780 13619 13786 13788
addS 13619 0
law 13790
subst 13636 13781 13778 13789 13791
refl 13627
law 13793
subst 13779 13627 13778 13792 13794
= 13624 208
= 13623 1
* 302 6270
+ 5 410
+ 5 13799
+ 51 13800
* 2436 13801
= 13802 1
+ 1 13614
+ 6270 13804
+ 5 13629
+ 13801 13806
= 13807 1
+ 6269 13804
+ 51 13809
+ 13800 13806
+ 51 13811
= 13812 302
= 13811 1
+ 6268 13804
+ 1 13815
+ 13799 13806
+ 5 13817
= 13818 8
= 13817 1
+ 4910 13804
+ 1 13821
+ 410 13806
+ 5 13823
= 13824 8
spec 6365 13614 6371
refl 13822
law 13827
subst 13825 13821 13616 13826 13828
+ 13799 1
= 13830 6364
spec 22 4910 10390
spec 13831 13804 13832
subst 13820 13822 13617 13829 13833
refl 13816
law 13835
subst 13819 13815 13617 13834 13836
+ 13800 1
+ 5 13830
= 13838 13839
spec 22 6268 10390
spec 13840 13804 13841
subst 13814 13816 13618 13837 13842
refl 13810
law 13844
subst 13813 13809 13618 13843 13845
+ 13801 1
+ 51 13838
= 13847 13848
spec 4664 6269 4665
spec 13849 13804 13850
subst 13808 13810 13619 13846 13851
* 51 6270
* 1 6270
+ 13853 13854
* 51 13801
* 5 13801
+ 13856 13857
= 13858 1
+ 6270 13854
+ 13801 13857
= 13861 13847
= 13857 1
* 1 6269
+ 52 13864
* 5 13800
+ 2645 13866
= 13867 1
+ 1 13864
+ 5 13866
= 13870 8
= 13866 1
* 1 6268
+ 4910 13873
* 5 13799
+ 410 13875
= 13876 984
* 5 8
+ 410 59
= 13878 13879
spec 73 1 2655
spec 13880 4910 13881
refl 13874
law 13883
subst 13877 13873 13613 13882 13884
spec 13880 6268 13881
subst 13872 13874 13614 13885 13886
refl 13869
law 13888
subst 13871 13864 13614 13887 13889
+ 1 13866
= 13867 13891
refl 13865
law 13893
subst 13892 52 1 2663 13894
subst 13868 13869 13804 13890 13895
spec 2670 6269 2671
subst 13863 13865 13804 13896 13897
refl 13860
law 13899
subst 13862 13854 13804 13898 13900
+ 1 13857
= 13858 13902
= 13856 1
* 51 6269
+ 964 13905
* 51 13800
+ 964 13907
= 13908 1
+ 51 13905
+ 51 13907
= 13911 302
= 13907 1
* 51 6268
+ 55 13914
* 51 13799
+ 233 13916
= 13917 1
+ 1 13914
+ 5 13916
= 13920 8
= 13916 1
* 51 4910
+ 55 13923
* 51 410
+ 233 13925
= 13926 1
+ 1 13923
+ 5 13925
= 13929 8
spec 56 4910 1399
refl 13928
law 13932
subst 13930 13923 4910 13931 13933
+ 1 13925
= 13926 13935
refl 13924
law 13937
subst 13936 55 1 2559 13938
subst 13927 13928 6268 13934 13939
spec 4694 1 4695
spec 4693 4910 13941
subst 13922 13924 6268 13940 13942
refl 13919
law 13944
subst 13921 13914 6268 13943 13945
+ 1 13916
= 13917 13947
refl 13915
law 13949
subst 13948 55 1 2559 13950
subst 13918 13919 6269 13946 13951
spec 4693 6268 13941
subst 13913 13915 6269 13952 13953
refl 13910
law 13955
subst 13912 13905 6269 13954 13956
+ 1 13907
= 13908 13958
refl 13906
law 13960
subst 13959 964 51 4678 13961
subst 13909 13910 6270 13957 13962
spec 4690 6269 4696
subst 13904 13906 6270 13963 13964
refl 13855
law 13966
subst 13903 13853 6270 13965 13967
subst 13859 13860 13805 13901 13968
spec 2569 6270 6323
subst 13803 13855 13805 13969 13970
subst 13803 13805 13619 13852 13971
* 302 5435
* 2436 978
= 13974 2567
refl 13973
law 13976
subst 13975 5435 6270 6339 13977
* 1 978
= 13623 13979
refl 13621
law 13981
subst 13980 208 302 5650 13982
subst 13797 13973 13798 13978 13983
subst 13797 13798 13619 13972 13984
refl 13622
law 13986
subst 13796 13621 13619 13985 13987
subst 13626 13778 13627 13795 13988
subst 13626 13627 13620 13777 13989
subst 13625 13622 13620 13990 13987
+ 51 6268
* 4659 13992
+ 51 2436
+ 51 13799
* 13994 13995
= 13996 1
+ 1 13804
+ 51 13998
+ 13992 13999
+ 5 13806
+ 51 14001
+ 13995 14002
= 14003 1
+ 6268 13999
+ 51 14005
+ 13799 14002
+ 51 14007
= 14008 302
= 14007 1
+ 4910 13999
+ 1 14011
+ 410 14002
+ 5 14013
= 14014 8
= 14013 1
+ 4910 13998
+ 51 14017
+ 410 14001
+ 51 14019
= 14020 302
= 14019 1
spec 6365 13804 6371
subst 14022 13822 13617 13829 14023
refl 14018
law 14025
subst 14021 14017 13617 14024 14026
spec 13673 13998 13674
subst 14016 14018 13643 14027 14028
refl 14012
law 14030
subst 14015 14011 13643 14029 14031
spec 13831 13999 13832
subst 14010 14012 13644 14032 14033
subst 14010 13644 13619 13645 14034
refl 14006
law 14036
subst 14009 14005 13619 14035 14037
+ 13995 1
+ 51 13830
= 14039 14040
spec 4664 6268 4665
spec 14041 13999 14042
subst 14004 14006 13620 14038 14043
* 51 13992
* 302 13992
+ 14045 14046
* 51 13995
* 2436 13995
+ 14048 14049
= 14050 1
+ 13992 14046
+ 13995 14049
= 14053 14039
= 14049 1
+ 1 13613
+ 13992 14056
+ 5 13628
+ 13995 14058
= 14059 1
+ 6268 14056
+ 51 14061
+ 13799 14058
+ 51 14063
= 14064 302
= 14063 1
+ 4910 14056
+ 1 14067
+ 410 14058
+ 5 14069
= 14070 8
spec 6365 13613 6371
refl 14068
law 14073
subst 14071 14067 13804 14072 14074
spec 13831 14056 13832
subst 14066 14068 13998 14075 14076
refl 14062
law 14078
subst 14065 14061 13998 14077 14079
spec 14041 14056 14042
subst 14060 14062 13999 14080 14081
* 1 13992
+ 14045 14083
* 5 13995
+ 14048 14085
= 14086 1
+ 13992 14083
+ 13995 14085
= 14089 14039
= 14085 1
+ 52 13873
+ 2645 13875
= 14093 1
+ 1 13873
+ 5 13875
= 14096 8
refl 14095
law 14098
subst 14097 13873 13613 13882 14099
+ 1 13875
= 14093 14101
refl 14092
law 14103
subst 14102 52 1 2663 14104
subst 14094 14095 14056 14100 14105
spec 2670 6268 2671
subst 14091 14092 14056 14106 14107
refl 14088
law 14109
subst 14090 14083 14056 14108 14110
+ 1 14085
= 14086 14112
= 14048 1
+ 964 13914
+ 964 13916
= 14116 1
+ 51 13914
+ 51 13916
= 14119 302
refl 14118
law 14121
subst 14120 13914 6268 13943 14122
= 14116 13947
refl 14115
law 14125
subst 14124 964 51 4678 14126
subst 14117 14118 13992 14123 14127
spec 4690 6268 4696
subst 14114 14115 13992 14128 14129
refl 14084
law 14131
subst 14113 14045 13992 14130 14132
subst 14087 14088 14057 14111 14133
spec 2569 13992 6323
subst 14055 14084 14057 14134 14135
subst 14055 14057 13999 14082 14136
refl 14052
law 14138
subst 14054 14046 13999 14137 14139
+ 1 14049
= 14050 14141
refl 14047
law 14143
subst 14142 14045 13992 14130 14144
subst 14051 14052 14000 14140 14145
* 13994 1
+ 55 2567
= 14147 14148
spec 2570 302 2571
spec 14149 13992 14150
subst 13997 14047 14000 14146 14151
subst 13997 14000 13620 14044 14152
* 208 1
s 14154
* 4659 14155
* 13994 13610
= 14157 14147
= 13610 1
+ 6268 51
+ 13799 51
= 14161 1
+ 1 6341
spec 11843 4910 11845
+ 1 6386
+ 5 6388
= 14166 8
refl 14165
law 14168
subst 14167 6386 6341 6387 14169
spec 13831 51 13832
subst 14162 14165 14163 14170 14171
subst 14162 14163 13992 14164 14172
s 6268
= 1 14161
+ 6268 0
s 14176
+ 13799 0
s 14178
= 14179 208
add0 6268
law 14181
refl 14177
law 14183
subst 14180 14176 6268 14182 14184
addS 6268 0
law 14186
subst 14162 14177 14174 14185 14187
refl 14160
law 14189
subst 14175 14160 14174 14188 14190
= 13610 208
= 13609 1
* 302 1
* 2436 5
= 14195 1
+ 55 4910
+ 233 410
= 14198 6290
refl 14197
law 14200
subst 14199 55 1 2559 14201
spec 2569 1 6323
subst 14196 14197 6268 14202 14203
= 13609 64
refl 14154
law 14206
subst 14205 208 302 5650 14207
subst 14193 14194 6268 14204 14208
refl 14155
law 14210
subst 14192 14154 6268 14209 14211
subst 14159 14174 14160 14191 14212
subst 14159 14160 13992 14173 14213
refl 14156
law 14215
subst 14158 14155 13992 14214 14216
* 1 13610
= 13611 14218
s 208
= 6163 1
+ 302 51
+ 2436 51
= 14223 1
+ 51 1416
+ 51 1442
= 14226 302
refl 14225
law 14228
subst 14227 1416 302 5628 14229
spec 4663 51 6276
subst 14224 14225 4659 14230 14231
s 302
= 1 14223
+ 302 0
s 14235
+ 2436 0
s 14237
= 14238 208
add0 302
law 14240
refl 14236
law 14242
subst 14239 14235 302 14241 14243
addS 302 0
law 14245
subst 14224 14236 14233 14244 14246
refl 14222
law 14248
subst 14234 14222 14233 14247 14249
= 6163 208
refl 14220
law 14252
subst 14251 208 302 5650 14253
subst 14221 14233 14222 14250 14254
subst 14221 14222 4659 14232 14255
* 14220 14155
refl 14257
law 14258
subst 14219 14220 4659 14256 14259
subst 13612 14156 13993 14217 14260
subst 13612 13993 13620 14153 14261
subst 13612 13620 13622 13991 14262
subst 13607 208 5 13608 14263
mp 13601 13602 14264
intro 14265
mp 13598 1399 14266
intro 14267
gen 14268
mp 211 13592 14269
intro 14270
dne 14271
intro 14272
gen 14273
mp 418 13590 14274
intro 14275
spec 213 1 1399
mp 315 1424 1399
mp 1420 14278 1432
intro 14279
mp 207 14277 14280
intro 14281
gen 14282
mp 409 14276 14283
intro 14284
imp 396 89
all 14286
= 9055 17
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 687 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
* 208 5
spec 386 14298 1399
spec 14297 17 14299
imp 695 89
all 14301
imp 14302 89
spec 14301 1 1399
imp 9062 695
* 452 1
+ 14306 5
= 14307 583
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 6833 14312
imp 14313 89
imp 14314 6842
all 14315
= 389 590
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 257 14321
imp 14322 89
= 590 259
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 257 14328
imp 14329 89
imp 14323 14330
all 14331
all 14332
spec 400 127 1399
spec 14333 17 14334
spec 14316 5 14335
spec 14305 1 14336
mp 396 14337 1399
mp 266 14304 14338
intro 14339
mp 14303 1399 14340
intro 14341
gen 14342
mp 14287 14300 14343
intro 14344
dne 14345
gen 14346
gen 14347
gen 14348
mp 407 14285 14349
intro 14350
mp 395 1399 9201
intro 14352
dne 14353
mp 257 1399 14354
mp 393 1399 1399
intro 14356
intro 14357
mp 395 1399 14358
intro 14359
dne 14360
spec 535 1 1399
= 435 1
= 1 9214
subst 14364 389 142 1399 9225
subst 14363 389 259 9226 14365
mp 260 14362 14366
intro 14367
mp 537 1399 14368
intro 14369
gen 14370
mp 392 14361 14371
intro 14372
dne 14373
mp 263 14355 14374
intro 14375
intro 14376
gen 14377
gen 14378
gen 14379
gen 14380
mp 401 14351 14381
intro 14382
= 375 183
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 373 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 385 14393
all 14394
+ 1231 5
= 14396 0
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 4361 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
ind 385
+ 58 0
= 14408 0
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 306 14413
imp 14414 89
spec 14404 0 1399
mp 306 1399 12864
* 208 0
+ 14418 0
= 14419 0
spec 14410 0 1399
* 6 0
+ 14422 0
= 14423 1
mul0 208
law 14425
add0 14418
law 14427
subst 14424 14418 0 14426 14428
mp 14420 14421 14429
intro 14430
mp 14412 14417 14431
intro 14432
mp 14415 14416 14433
intro 14434
mp 14406 14407 14435
+ 642 5
= 14437 369
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 11982 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
mp 379 1399 1399
intro 14448
intro 14449
mp 381 1399 14450
intro 14451
dne 14452
+ 2956 5
= 14454 632
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 12068 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
= 6 369
imp 14465 89
= 6097 632
imp 14467 89
all 14468
imp 14469 89
+ 642 183
= 14471 369
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 14470 14476
imp 14477 89
spec 14462 6 1399
imp 2459 89
imp 14480 6193
imp 3948 14481
spec 225 6 1399
spec 14482 369 14483
mp 8393 14484 1399
mp 14466 14485 1399
mp 14470 1399 14486
+ 374 6
= 14488 183
spec 14473 1 1399
+ 639 183
= 14491 1
s 375
s 9247
= 14494 208
refl 14493
law 14496
subst 14495 375 17 1399 14497
addS 374 5
law 14499
subst 14492 14493 183 14498 14500
mp 14489 14490 14501
intro 14502
mp 14475 14487 14503
intro 14504
mp 14478 14479 14505
intro 14506
mp 14464 1399 14507
intro 14508
+ 642 0
= 14510 369
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 3697 14515
imp 14516 89
spec 14462 0 1399
spec 306 127 1399
mp 3697 1399 14519
* 369 208
+ 14521 0
= 14522 183
spec 14512 208 1399
+ 9677 0
= 14525 1
+ 374 369
= 9524 1
+ 64 1
+ 64 183
= 14529 14530
= 1 632
= 1 183
refl 6
law 14534
subst 14533 6 369 1399 14535
refl 369
law 14537
subst 14532 369 6 14536 14538
+ 58 6
refl 14540
law 14541
subst 14531 6 369 14539 14542
subst 14528 14488 183 14501 14543
mulS 369 1
law 14545
add0 14521
law 14547
subst 14526 14521 14527 14546 14548
subst 14526 14527 183 14544 14549
mp 14523 14524 14550
intro 14551
mp 14514 14520 14552
intro 14553
mp 14517 14518 14554
intro 14555
mp 14464 1399 14556
intro 14557
mp 14466 14509 14558
intro 14559
dne 14560
mp 14464 1399 14561
intro 14562
gen 14563
mp 378 14453 14564
intro 14565
dne 14566
intro 14567
mp 381 1399 9415
intro 14569
dne 14570
mp 373 14568 14571
mp 14447 1399 14572
intro 14573
gen 14574
mp 384 1399 14575
intro 14576
dne 14577
intro 14578
gen 14579
mp 14395 14436 14580
gen 14581
mp 387 14383 14582
intro 14583
imp 6198 354
imp 315 14585
all 14586
imp 14587 358
imp 14588 89
imp 14589 89
imp 315 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 366 14595
all 14596
imp 1261 354
imp 315 14598
all 14599
imp 14600 215
imp 14601 89
imp 14602 89
imp 315 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
ind 366
= 59 183
imp 14610 89
all 14611
imp 14612 89
imp 1261 14613
imp 315 14614
all 14615
imp 117 89
imp 14616 14617
imp 14618 89
imp 14619 89
imp 306 14620
imp 14621 89
spec 14606 208 1399
= 302 0
imp 14624 89
all 14625
imp 14626 89
spec 196 0 1399
spec 1513 1 1514
spec 1512 0 14629
mp 315 14630 1399
mp 1261 14631 1399
mp 14627 14628 14632
intro 14633
dne 14634
intro 14635
intro 14636
gen 14637
mp 14616 1399 14638
mp 117 14639 9037
intro 14640
mp 14619 14417 14641
intro 14642
mp 14622 14623 14643
intro 14644
mp 14608 14609 14645
= 8 632
imp 14647 89
all 14648
imp 14649 89
imp 14650 354
imp 315 14651
all 14652
imp 14653 5249
imp 14654 89
imp 14655 89
imp 315 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
* 5 183
= 302 14662
imp 14663 89
all 14664
imp 14665 89
* 17 369
= 59 14667
imp 14668 89
all 14669
imp 14670 89
imp 6198 14671
imp 315 14672
all 14673
= 128 14662
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
imp 14674 14679
imp 14680 89
imp 14681 89
imp 14666 14682
imp 14683 89
spec 14659 6333 1399
= 302 183
imp 14686 89
all 14687
imp 14688 89
spec 322 1 1399
spec 321 6 14690
mp 315 14691 1399
spec 306 5 1399
mp 14689 14692 14693
mp 14666 1399 14694
imp 14533 89
= 70 163
imp 14697 89
all 14698
imp 14699 89
imp 1468 14700
spec 335 1 1399
spec 334 5 14702
spec 14701 183 14703
imp 434 487
imp 315 14705
spec 14706 1 1399
mp 315 14707 1399
spec 337 17 12191
spec 224 183 6538
mp 6198 14710 1399
mp 14696 14711 1399
mp 373 14709 14712
mp 350 14708 14713
mp 354 14704 14714
mp 14671 1399 14715
intro 14716
= 64 14662
spec 14669 5 1399
= 2494 14667
subst 896 1 183 1399 1431
* 1 369
= 374 14722
spec 66 183 1399
spec 14723 5 14724
subst 14720 183 1 14721 14725
mp 14718 14719 14726
intro 14727
mp 14671 1399 14728
intro 14729
mp 14696 14717 14730
intro 14731
dne 14732
intro 14733
intro 14734
gen 14735
mp 14674 1399 14736
= 8 14662
imp 14738 89
all 14739
imp 14740 89
spec 6612 1 6613
spec 9920 6333 14742
mp 136 14743 1399
spec 345 1 1399
spec 344 6 14745
mp 14689 14746 14693
mp 14741 14744 14747
mp 14678 14737 14748
intro 14749
mp 14681 14695 14750
intro 14751
mp 14684 14685 14752
intro 14753
intro 14754
mp 136 1399 1399
intro 14756
intro 14757
mp 359 1399 14758
intro 14759
dne 14760
mp 136 14755 14761
intro 14762
mp 357 1399 1399
intro 14764
intro 14765
mp 359 1399 14766
intro 14767
dne 14768
mp 357 14763 14769
intro 14770
mp 360 1399 1399
intro 14772
intro 14773
mp 362 1399 14774
intro 14775
dne 14776
mp 360 14771 14777
intro 14778
mp 362 1399 8355
intro 14780
dne 14781
mp 315 14779 14782
intro 14783
mp 363 14784 1399
mp 14661 1399 14785
intro 14786
gen 14787
mp 365 1399 14788
intro 14789
dne 14790
intro 14791
gen 14792
mp 14597 14646 14793
gen 14794
mp 368 14584 14795
intro 14796
+ 10443 1
= 14798 69
imp 14799 89
all 14800
imp 14801 89
= 25 10443
imp 14803 89
all 14804
imp 14805 89
= 128 11229
imp 14807 89
all 14808
imp 14809 89
+ 11229 1
= 14811 5
imp 14812 89
all 14813
imp 14814 89
imp 14815 136
imp 14810 14816
spec 9921 2645 9922
spec 14817 59 14818
= 5 2645
spec 9768 2645 9769
= 1 10443
refl 2645
law 14823
subst 14822 2645 5 5124 14824
mp 14820 14821 14825
mp 14806 14819 14826
= 14811 163
imp 14828 89
all 14829
imp 14830 89
imp 315 14831
imp 5317 14832
= 162 3148
imp 14834 89
all 14835
imp 14836 89
imp 123 14837
imp 5321 14838
all 14839
spec 5243 5 5244
spec 14840 51 14841
spec 14833 1 14842
mp 5210 14843 5255
mp 315 14844 1399
mp 14802 14827 14845
intro 14846
gen 14847
gen 14848
mp 346 14797 14849
intro 14850
+ 1406 1
= 14852 1442
imp 14853 89
all 14854
imp 14855 89
= 2604 18
imp 14857 89
all 14858
imp 14859 89
imp 14860 9918
all 14861
spec 181 5 1399
spec 14862 1 14863
spec 179 51 14864
= 184 1442
imp 14866 89
all 14867
imp 14868 89
= 14852 183
imp 14870 89
all 14871
imp 14872 89
+ 2388 1
= 14874 369
imp 14875 89
all 14876
imp 14877 89
= 14874 5
imp 14879 89
all 14880
imp 14881 89
imp 3948 14882
imp 14878 14883
+ 2390 1
= 14885 17
imp 14886 89
all 14887
imp 14888 89
= 14885 5
imp 14890 89
all 14891
imp 14892 89
imp 123 14893
imp 14889 14894
all 14895
spec 140 1442 1399
spec 14896 6 14897
spec 14884 1416 14898
= 1442 6
imp 2464 14882
spec 125 1442 1399
spec 14901 6 14902
subst 14533 6 2436 2480 14535
subst 2464 2436 6 14904 2462
mp 14900 14903 14905
mp 14873 14899 14906
= 7 1442
imp 14908 89
all 14909
imp 14910 89
spec 5040 1416 5041
mp 188 14912 1399
= 208 1416
spec 5622 1416 5623
subst 5629 1416 302 5628 5641
subst 5621 302 1416 14916 5650
mp 14914 14915 14917
mp 14911 14913 14918
mp 14869 14907 14919
mp 14856 14865 14920
intro 14921
gen 14922
gen 14923
mp 339 14851 14924
intro 14925
= 1575 419
imp 14927 89
all 14928
imp 14929 89
* 127 64
= 14931 69
spec 14928 64 1399
* 142 5091
= 14934 1
* 324 5
* 3148 17
= 14937 2494
refl 14936
law 14939
subst 14938 324 17 1399 14940
= 1 14937
spec 11723 1 11724
spec 11272 5 14943
subst 14942 14936 14931 14944 14940
subst 14935 14936 69 14941 14945
mp 14932 14933 14946
intro 14947
mp 14930 1399 14948
intro 14949
gen 14950
mp 327 1399 14951
intro 14952
dne 14953
intro 14954
gen 14955
gen 14956
gen 14957
mp 336 14926 14958
intro 14959
+ 964 1
= 14961 69
imp 14962 89
all 14963
imp 14964 89
= 14961 5
imp 14966 89
all 14967
imp 14968 89
imp 14969 315
imp 968 14970
spec 1513 964 1514
spec 14971 59 14972
= 51 964
imp 3586 315
spec 125 51 1399
spec 14975 964 14976
mp 14974 14977 6453
mp 968 14973 14978
= 14961 163
imp 14980 89
all 14981
imp 14982 89
imp 315 14983
imp 564 14984
= 9976 3148
imp 14986 89
all 14987
imp 14988 89
imp 123 14989
imp 430 14990
all 14991
spec 9991 5 9992
spec 14992 51 14993
spec 14985 1 14994
mp 311 14995 1399
mp 315 14996 1399
mp 14965 14979 14997
intro 14998
intro 14999
gen 15000
gen 15001
mp 323 14960 15002
intro 15003
imp 112 306
spec 190 0 1399
spec 15005 1 15006
mp 112 15007 3580
gen 15008
mp 307 15004 15009
intro 15010
= 51 240
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 238 15016
imp 15017 89
= 51 259
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 257 15023
imp 15024 89
= 51 278
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 276 15030
imp 15031 89
imp 15025 15032
imp 251 15033
all 15034
all 15035
imp 15018 89
imp 15036 15037
imp 15038 89
imp 15039 89
imp 15018 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
spec 299 51 1399
s 964
= 232 15047
imp 15048 89
all 15049
imp 15050 89
* 1 15047
+ 15052 51
= 51 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15051 15058
imp 15059 89
* 183 51
s 15061
= 7 15062
imp 15063 89
all 15064
imp 15065 89
* 1 15062
+ 15067 5
= 51 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15066 15073
imp 15074 89
* 270 51
s 15076
= 269 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 267
= 51 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
imp 15075 15090
imp 251 15091
all 15092
all 15093
imp 15060 89
imp 15094 15095
imp 15096 89
imp 15097 89
imp 15060 15098
imp 15099 89
spec 15043 51 1399
= 4610 15047
spec 15049 0 1399
= 1 15047
= 15047 1
= 15047 208
refl 15047
law 15107
subst 15106 964 51 4678 15108
subst 15105 231 4614 4630 15109
subst 15104 15047 4614 15110 15108
subst 4613 4614 15047 15111 4642
mp 15102 15103 15112
intro 15113
mp 15051 1399 15114
* 0 15047
+ 15116 51
= 51 15117
spec 15055 0 1399
= 1 15117
= 15117 1
= 15117 1416
= 15116 1
* 0 4614
spec 49 4614 1399
= 15116 48
refl 15116
law 15127
subst 15126 15047 4614 15110 15128
subst 15123 15124 0 15125 15129
refl 15117
law 15131
subst 15122 15116 0 15130 15132
subst 15121 1435 51 1445 15133
subst 15120 15117 51 15134 15132
mp 15118 15119 15135
intro 15136
mp 15057 15115 15137
intro 15138
mp 15060 1399 15139
mp 15094 1399 8444
mp 15060 15141 15139
intro 15142
mp 15097 15140 15143
intro 15144
mp 15100 15101 15145
intro 15146
mp 15045 15046 15147
intro 15148
mp 301 15011 15149
intro 15150
spec 3961 1 3962
spec 4387 5 15152
spec 7343 1 7344
mp 123 15154 1399
mp 202 15155 1399
mp 201 15153 15156
mp 219 15157 1399
mp 5535 5536 15158
intro 15159
dne 15160
intro 15161
intro 15162
gen 15163
gen 15164
mp 230 15151 15165
intro 15166
mp 207 14277 1399
spec 1044 1 1399
+ 632 5
= 15170 1
= 1 148
refl 150
law 15173
subst 15172 150 17 1399 15174
subst 2972 17 150 15175 2980
= 15170 143
+ 51 8191
+ 127 208
+ 142 6
= 1 15180
= 15180 1
+ 142 2436
= 15183 1
+ 51 2545
= 15185 302
spec 2394 1 2395
refl 2582
law 15188
subst 15186 128 8191 15187 15189
spec 2449 1 2455
subst 15184 2582 15178 15190 15191
= 15180 143
refl 15179
law 15194
subst 15193 208 302 5650 15195
subst 15182 2581 15178 15192 15196
subst 15181 15179 15178 15197 15195
+ 2376 1
+ 2579 5
= 15200 1
+ 2579 1
= 15202 2448
spec 4664 127 4665
spec 15203 1 15204
subst 15201 2582 15178 15190 15205
= 15170 13
refl 736
law 15208
subst 15207 369 2376 5981 15209
subst 15171 15199 15178 15206 15210
subst 15171 15178 15179 15198 15211
subst 15177 208 5 13608 15212
subst 15171 150 17 15176 15213
mp 4382 15169 15214
intro 15215
mp 1046 1399 15216
intro 15217
gen 15218
mp 211 15168 15219
intro 15220
dne 15221
mp 4385 1399 15222
intro 15223
= 127 128
= 1 5965
refl 2190
law 15227
subst 15226 2190 17 2192 15228
subst 15225 0 1 1432 15229
subst 4245 25 5 1399 15230
mp 37 1399 15231
intro 15232
dne 15233
mp 4385 1399 15234
intro 15235
mp 207 15224 15236
intro 15237
dne 15238
mp 4385 1399 15239
intro 15240
gen 15241
mp 122 1399 15242
intro 15243
dne 15244
intro 15245
intro 15246
gen 15247
gen 15248
mp 226 15167 15249
intro 15250
= 8 183
imp 15252 89
all 15253
imp 15254 89
imp 972 15255
all 15256
imp 221 15257
all 15258
imp 112 89
imp 15260 1261
all 15261
ind 221
mp 112 1399 3580
intro 15264
dne 15265
intro 15266
gen 15267
mp 15262 15263 15268
= 25 369
imp 15270 89
all 15271
imp 15272 89
spec 190 1 1399
spec 189 17 15274
spec 5250 1 1399
= 633 6
imp 15277 89
all 15278
imp 15279 89
imp 706 15280
spec 190 17 1399
spec 15281 1 15282
mp 136 15283 1399
subst 3958 208 5 13608 15284
mp 4385 1399 15285
intro 15286
mp 358 15276 15287
mp 350 15275 15288
subst 14650 208 5 13608 15289
mp 15273 1399 15290
intro 15291
gen 15292
mp 211 15168 15293
intro 15294
dne 15295
mp 15255 1399 15296
intro 15297
spec 112 6 1399
subst 6198 0 1 1432 15299
mp 15255 1399 15300
intro 15301
mp 207 15298 15302
intro 15303
dne 15304
intro 15305
gen 15306
intro 15307
gen 15308
mp 15259 15269 15309
mp 222 15251 15310
intro 15311
= 208 0
imp 15313 89
= 6 208
imp 15315 89
all 15316
imp 15317 89
imp 15314 15318
imp 213 15319
all 15320
= 0 0
imp 15322 89
= 0 208
imp 15324 89
all 15325
imp 15326 89
imp 15323 15327
ind 213
mp 15322 1399 4411
intro 15330
dne 15331
intro 15332
mp 15328 15329 15333
= 208 208
spec 15316 1 1399
refl 208
law 15337
mp 15335 15336 15338
intro 15339
intro 15340
intro 15341
gen 15342
mp 15321 15334 15343
mp 214 15312 15344
intro 15345
mp 201 15153 1399
spec 125 1 1399
spec 124 5 15348
subst 1113 5 1 1399 2489
mp 896 15349 15350
mp 219 15347 15351
mp 5535 5536 15352
intro 15353
intro 15354
gen 15355
gen 15356
mp 205 15346 15357
intro 15358
nz 1
law 15360
+ 5 208
= 15362 2465
+ 1 6
= 15364 4637
= 6 0
imp 15365 15366
+ 1 183
= 15368 13
= 183 5
imp 15369 15370
all 15371
spec 46 208 1399
spec 15372 0 15373
spec 15367 5 15374
+ 17 6
= 15376 1
= 1 2190
refl 2465
law 15379
subst 15378 2465 5 2470 15380
subst 12878 5 2465 15381 1399
+ 17 2436
= 15383 1
spec 2380 1 2386
subst 15384 4662 12875 12885 15385
= 15376 25
refl 15362
law 15388
subst 15387 208 302 5650 15389
subst 15377 11842 12875 15386 15390
subst 15377 12875 7 12896 15391
subst 15377 7 2465 15382 15392
mp 15363 15375 15393
mp 15313 15361 15394
mp 89 1399 15395
intro 15396
gen 15397
mp 194 1399 15398
intro 15399
dne 15400
intro 15401
gen 15402
mp 197 15359 15403
intro 15404
spec 5036 1 1399
+ 369 5
= 15407 208
= 1 150
refl 25
law 15410
subst 15409 25 5 1399 15411
subst 1113 5 25 15412 2489
= 15407 1
+ 51 42
s 25
= 1 2365
= 2365 1
+ 42 51
= 2372 1
+ 1 2438
spec 11843 17 11845
+ 1 1406
= 2389 8
refl 15423
law 15425
subst 15424 1406 2438 13252 15426
+ 2368 1
= 15428 2382
spec 22 17 10390
spec 15429 51 15430
subst 15420 15423 15421 15427 15431
subst 15420 15421 15415 15422 15432
s 42
= 1 2372
+ 42 0
s 15436
= 2413 208
add0 42
law 15439
refl 15437
law 15441
subst 15438 15436 42 15440 15442
addS 42 0
law 15444
subst 15420 15437 15434 15443 15445
refl 15419
law 15447
subst 15435 15419 15434 15446 15448
= 2365 208
spec 8192 1 8193
refl 15416
law 15452
subst 15450 25 42 15451 15453
subst 15418 15434 15419 15449 15454
subst 15418 15419 15415 15433 15455
subst 15417 15416 15415 15456 15453
+ 2376 5
= 15458 1
= 2441 302
refl 2379
law 15461
subst 15460 25 42 15451 15462
= 15199 2582
spec 4664 17 4665
spec 15464 1 15465
subst 15459 2379 15415 15463 15466
= 15407 13
refl 184
law 15469
subst 15468 183 2438 13265 15470
subst 15414 12886 15415 15467 15471
subst 15414 15415 15416 15457 15472
subst 15408 25 5 15413 15473
mp 185 15406 15474
intro 15475
mp 5038 1399 15476
intro 15477
gen 15478
mp 122 1399 15479
intro 15480
dne 15481
intro 15482
gen 15483
gen 15484
mp 191 15405 15485
intro 15486
spec 145 1 1399
+ 128 5
= 15489 18
= 2604 128
= 2545 127
imp 15491 15492
= 7889 8
= 7888 5
imp 15494 15495
all 15496
spec 40 128 1399
spec 15497 17 15498
spec 15493 5 15499
+ 2545 17
= 15501 1
+ 1 2368
+ 148 5
= 1 15504
= 15504 1
+ 2373 5
= 15507 1
+ 5 8191
spec 32 127 10687
+ 17 2545
= 15511 25
refl 2382
law 15513
subst 15512 128 8191 15187 15514
spec 2402 1 2406
subst 15508 2382 15509 15515 15516
subst 15508 15509 15503 15510 15517
= 15504 13
refl 174
law 15520
subst 15519 150 2368 2429 15521
subst 15506 15428 15503 15518 15522
subst 15505 174 15503 15523 15521
+ 8191 5
+ 5 142
+ 15526 17
= 15527 1
+ 1 150
+ 5 148
= 15530 8
refl 15529
law 15532
subst 15531 150 2368 2429 15533
+ 15526 1
= 15535 2585
spec 22 127 10390
spec 15536 5 15537
subst 15528 15529 15503 15534 15538
= 15501 42
refl 15489
law 15541
subst 15540 128 8191 15187 15542
subst 15502 15525 15503 15539 15543
subst 15502 15503 174 15524 15544
subst 15502 174 18 1399 15545
mp 15490 15500 15546
mp 129 15488 15547
intro 15548
mp 147 1399 15549
intro 15550
gen 15551
mp 177 1399 15552
intro 15553
dne 15554
intro 15555
gen 15556
gen 15557
gen 15558
mp 182 15487 15559
intro 15560
= 5877 161
imp 15562 89
all 15563
imp 15564 89
= 5889 5719
imp 15566 89
all 15567
imp 15568 89
+ 2521 1575
+ 5719 15570
= 15571 161
spec 15567 15570 1399
+ 5790 64
+ 5738 15574
= 15575 2534
= 1 10236
refl 546
law 15578
subst 15577 546 142 1399 15579
subst 9216 142 546 15580 9218
* 10236 5
+ 5790 15582
+ 5738 15583
* 10236 1
= 15584 15585
= 1 2545
refl 128
law 15588
subst 15587 128 17 1399 15589
subst 2972 17 128 15590 2980
= 15584 1
+ 2521 11156
+ 2525 15593
+ 64 15594
* 546 128
* 10236 2545
= 1 15597
= 15597 1
+ 5 435
* 15600 8191
+ 17 583
* 15602 15526
= 15603 1
+ 64 2521
+ 2525 11156
+ 15605 15606
+ 5091 5790
* 142 583
+ 10294 15609
+ 15608 15610
= 15611 1
+ 2521 15606
+ 64 15613
+ 5790 15610
+ 5091 15615
= 15616 11066
+ 5790 10321
+ 10294 5791
= 15618 15619
spec 13308 2525 13309
spec 15620 11156 15621
refl 15614
law 15623
subst 15617 15613 15594 15622 15624
+ 15608 1
+ 5091 5791
= 15626 15627
spec 11176 2521 11177
spec 15628 15606 15629
subst 15612 15614 15595 15625 15630
* 5 8191
* 435 8191
+ 15632 15633
* 17 15526
* 583 15526
+ 15635 15636
= 15637 1
+ 15605 15633
+ 15608 15636
= 15640 15626
= 15636 1
+ 1584 5719
+ 3429 5738
= 15644 1
+ 2525 5719
+ 10294 5738
= 15647 10321
spec 10893 127 10894
refl 15646
law 15650
subst 15648 5719 11156 15649 15651
+ 1 5738
= 15644 15653
refl 15643
law 15655
subst 15654 1584 2525 10895 15656
subst 15645 15646 15606 15652 15657
* 583 8
+ 3429 1595
= 15659 15660
spec 3529 1 3530
spec 15661 127 15662
subst 15642 15643 15606 15658 15663
refl 15639
law 15665
subst 15641 15633 15606 15664 15666
+ 1 15636
= 15637 15668
= 15635 1
+ 59 2521
+ 69 5790
= 15672 5792
refl 15671
law 15674
subst 15673 59 64 5096 15675
spec 10457 1 10458
spec 72 127 15677
subst 15670 15671 15605 15676 15678
refl 15634
law 15680
subst 15669 15632 15605 15679 15681
subst 15638 15639 15607 15667 15682
* 15602 1
+ 70 1595
= 15684 15685
* 150 1
+ 324 59
= 15687 15688
all 15689
spec 80 5 1399
spec 15690 435 15691
spec 15686 8191 15692
subst 15604 15634 15607 15683 15693
subst 15604 15607 15595 15631 15694
* 15600 128
* 15602 2545
= 15697 15684
refl 15696
law 15699
subst 15698 128 8191 15187 15700
* 1 2545
= 15597 15702
spec 10543 5 10544
refl 15596
law 15705
subst 15703 546 15600 15704 15706
subst 15599 15696 15601 15701 15707
subst 15599 15601 15595 15695 15708
subst 15598 15596 15595 15709 15706
+ 2525 2521
+ 64 15711
+ 11156 15712
+ 10294 5790
+ 5091 15714
+ 15609 15715
= 15716 1
+ 11156 15711
+ 64 15718
+ 15609 15714
+ 5091 15720
= 15721 11066
= 15720 1
+ 11156 2521
+ 2525 15724
+ 15609 5790
+ 10294 15726
= 15727 10321
+ 15609 1
+ 1 15609
= 15729 15730
spec 15 11156 1399
spec 15731 2521 15732
refl 15725
law 15734
subst 15728 15724 15593 15733 15735
+ 15609 10321
+ 10294 15729
= 15737 15738
* 435 590
+ 15740 8
+ 15740 1
+ 5 15742
= 15741 15743
all 15744
spec 34 11156 1399
spec 15745 2525 15746
spec 15739 2521 15747
subst 15723 15725 15594 15736 15748
refl 15719
law 15750
subst 15722 15718 15594 15749 15751
+ 15609 11066
+ 5091 15729
= 15753 15754
spec 15745 64 15746
spec 15755 15711 15756
subst 15717 15719 15595 15752 15757
* 546 1
+ 2521 15759
+ 11156 15760
+ 15609 15583
= 15762 15729
= 15583 1
+ 64 2525
+ 2521 15765
+ 5091 10294
+ 5790 15767
= 15768 1
+ 2521 2525
+ 64 15770
+ 5790 10294
+ 5091 15772
= 15773 11066
spec 5793 2525 5794
refl 15771
law 15776
subst 15774 15770 15711 15775 15777
+ 5790 11066
= 15779 15627
spec 13308 64 13309
spec 15780 2525 15781
subst 15769 15771 15712 15778 15782
= 15583 5791
= 15582 1
* 15600 1
* 15602 5
= 15787 1
+ 59 1584
+ 69 3429
= 15790 1
+ 64 1584
+ 5091 3429
= 15793 11066
refl 15792
law 15795
subst 15794 1584 2525 10895 15796
= 15790 3496
refl 15789
law 15799
subst 15798 59 64 5096 15800
subst 15791 15792 15765 15797 15801
spec 15686 1 15692
subst 15788 15789 15765 15802 15803
= 15582 64
refl 15759
law 15806
subst 15805 546 15600 15704 15807
subst 15785 15786 15765 15804 15808
refl 15760
law 15810
subst 15784 15759 15765 15809 15811
subst 15764 15766 15712 15783 15812
refl 15761
law 15814
subst 15763 15760 15712 15813 15815
+ 1 15583
= 15584 15817
+ 5719 15760
refl 15819
law 15820
subst 15818 5719 11156 15649 15821
subst 15592 15761 15713 15816 15822
subst 15592 15713 15595 15758 15823
subst 15592 15595 15596 15710 15824
subst 15586 128 17 15591 15825
subst 15576 546 142 15581 15826
mp 15572 15573 15827
intro 15828
mp 15569 1399 15829
intro 15830
gen 15831
mp 131 1399 15832
intro 15833
dne 15834
mp 15565 1399 15835
intro 15836
gen 15837
mp 146 1399 15838
intro 15839
dne 15840
intro 15841
intro 15842
gen 15843
gen 15844
gen 15845
gen 15846
mp 173 15561 15847
intro 15848
+ 2351 1
= 15850 148
imp 15851 89
all 15852
imp 15853 89
+ 1317 1
= 15855 2351
imp 15856 89
all 15857
imp 15858 89
+ 2351 8
= 15860 148
spec 15857 8 1399
+ 1317 18
= 15863 8191
+ 10236 1
= 15863 15865
= 15863 1
+ 5 2503
+ 1 15868
+ 546 128
+ 10236 2545
= 1 15871
= 15871 1
+ 15600 8191
+ 15602 15526
= 15875 1
+ 1 2503
+ 5 15877
spec 32 2503 10687
+ 435 8191
+ 5 15880
+ 583 15526
+ 17 15882
= 15883 25
= 15882 1
+ 1 2351
+ 5 1317
= 15887 8
spec 10543 127 10544
refl 15886
law 15890
subst 15888 2351 2503 15889 15891
+ 583 8
+ 5 3424
= 15893 15894
+ 590 8
+ 5 3436
= 15896 15897
all 15898
spec 34 435 1399
spec 15899 1 15900
spec 15895 127 15901
subst 15885 15886 15877 15892 15902
refl 15881
law 15904
subst 15884 15880 15877 15903 15905
+ 15602 1
+ 17 3424
= 15907 15908
spec 2404 435 2405
spec 15909 8191 15910
subst 15876 15881 15878 15906 15911
subst 15876 15878 15869 15879 15912
+ 15600 128
+ 15602 2545
= 15915 15907
refl 15914
law 15917
subst 15916 128 8191 15187 15918
+ 1 2545
= 15871 15920
refl 15870
law 15922
subst 15921 546 15600 15704 15923
subst 15873 15914 15874 15919 15924
subst 15873 15874 15869 15913 15925
subst 15872 15870 15869 15926 15923
+ 2503 13
+ 142 583
+ 15929 10399
= 15930 1
+ 1 15600
+ 127 15932
+ 5 15602
+ 142 15934
= 15935 1
+ 127 15600
+ 1 15937
+ 142 15602
+ 5 15939
= 15940 8
+ 142 25
= 15942 2401
spec 2453 5 2454
spec 15943 435 15944
refl 15938
law 15946
subst 15941 15937 15868 15945 15947
spec 2586 15600 10831
subst 15936 15938 15869 15948 15949
+ 435 13
+ 127 15951
+ 583 10399
+ 142 15953
= 15954 143
= 15953 1
+ 1 546
+ 5 10236
= 15958 8
refl 15957
law 15960
subst 15959 546 15600 15704 15961
spec 15895 5 15901
subst 15956 15957 15932 15962 15963
refl 15952
law 15965
subst 15955 15951 15932 15964 15966
+ 15929 1
+ 142 3424
= 15968 15969
= 3235 2450
all 15971
spec 23 127 1399
spec 15972 435 15973
spec 15970 13 15974
subst 15931 15952 15933 15967 15975
subst 15931 15933 15869 15950 15976
+ 2503 8
+ 15929 18
= 15979 15968
refl 15978
law 15981
subst 15980 8 13 10633 15982
+ 1 18
= 15863 15984
refl 15860
law 15986
subst 15985 2351 2503 15889 15987
subst 15867 15978 15928 15983 15988
subst 15867 15928 15869 15977 15989
subst 15867 15869 15870 15927 15990
subst 15866 128 17 15591 15991
subst 15864 546 142 15581 15992
mp 15861 15862 15993
intro 15994
mp 15859 1399 15995
intro 15996
gen 15997
mp 131 1399 15998
intro 15999
dne 16000
mp 15854 1399 16001
intro 16002
gen 16003
mp 146 1399 16004
intro 16005
dne 16006
intro 16007
intro 16008
gen 16009
gen 16010
gen 16011
gen 16012
mp 160 15849 16013
intro 16014
= 2584 17
spec 5233 8 1399
+ 435 18
= 16018 1
= 16018 13
= 1 7888
subst 16021 2545 127 1399 8022
refl 127
law 16023
subst 12146 127 2545 16022 16024
+ 1 15526
+ 7888 5
= 1 16027
= 16027 1
+ 8188 5
= 16030 1
+ 5 2393
spec 32 142 10687
+ 17 546
= 16034 25
spec 2595 1 2596
refl 2585
law 16037
subst 16035 143 2393 16036 16038
+ 8188 1
+ 17 1720
= 16040 16041
spec 2404 142 2405
spec 16042 1 16043
subst 16031 2585 16032 16039 16044
subst 16031 16032 16026 16033 16045
= 16027 13
spec 2595 5 2596
refl 2604
law 16049
subst 16047 2545 15526 16048 16050
subst 16029 15535 16026 16046 16051
subst 16028 2604 16026 16052 16050
+ 142 13
+ 435 10399
= 16055 1
+ 5 7888
= 16057 8
refl 15920
law 16059
subst 16058 2545 15526 16048 16060
all 15895
spec 34 142 1399
spec 16062 1 16063
spec 2452 5 16064
subst 16056 15920 16026 16061 16065
= 16018 1720
refl 2584
law 16068
subst 16067 8 13 10633 16069
subst 16019 16054 16026 16066 16070
subst 16019 16026 2604 16053 16071
subst 16020 2545 127 16025 16072
subst 16019 128 17 15591 16073
mp 16016 16017 16074
intro 16075
mp 5235 1399 16076
intro 16077
gen 16078
mp 131 1399 16079
intro 16080
dne 16081
mp 9918 1399 16082
intro 16083
gen 16084
mp 131 1399 16085
intro 16086
dne 16087
intro 16088
intro 16089
gen 16090
gen 16091
gen 16092
mp 141 16015 16093
intro 16094
= 2465 1
spec 121 0 1399
= 2190 1
subst 16098 5 1 1399 2470
mp 16096 16097 16099
intro 16100
intro 16101
gen 16102
gen 16103
mp 126 16095 16104
intro 16105
= 1416 208
spec 115 51 1399
= 1 6
subst 16109 208 302 5650 15338
subst 1443 302 208 16110 5628
mp 16107 16108 16111
intro 16112
gen 16113
mp 118 16106 16114
intro 16115
spec 110 1 1399
spec 3 1 1399
mp 3 16117 16118
intro 16119
gen 16120
mp 113 16116 16121
intro 16122
= 4637 1
spec 105 0 1399
mp 16124 16125 5633
intro 16126
gen 16127
mp 108 16123 16128
intro 16129
* 1 0
= 16131 0
spec 100 0 1399
mul0 1
law 16134
mp 16132 16133 16135
intro 16136
gen 16137
mp 103 16130 16138
intro 16139
spec 95 1 1399
mp 56 16141 2559
intro 16142
gen 16143
mp 98 16140 16144
intro 16145
spec 90 51 1399
mp 53 16147 2663
intro 16148
gen 16149
mp 93 16146 16150
intro 16151
* 69 208
* 5 208
* 17 16154
= 16153 16155
imp 84 16156
all 16157
* 59 0
* 5 16131
= 16159 16160
ind 84
* 69 0
= 16163 1
* 5 0
= 6632 70
= 1 16165
refl 16131
law 16168
subst 16167 16131 0 16135 16169
refl 16165
law 16171
subst 16166 0 16131 16170 16172
= 1 6632
mul0 5
law 16175
subst 16174 16165 0 16176 16172
subst 1420 16165 16160 16173 16177
mul0 59
law 16179
subst 16164 0 16160 16178 16180
mp 16161 16162 16181
* 419 6
= 16183 1
+ 82 69
* 419 5
+ 16186 419
= 16187 1
+ 83 69
+ 13532 419
= 16190 1
+ 59 5
* 17 16192
+ 69 17
* 127 16194
= 16195 324
* 17 6
= 1 16197
mulS 5 1
law 16199
refl 16154
law 16201
subst 16198 16154 16192 16200 16202
refl 16193
law 16204
subst 16196 16192 16154 16203 16205
= 1 16195
+ 69 1
* 127 16208
+ 13532 324
= 16209 16210
spec 11242 59 11243
spec 16211 5 16212
subst 16207 16193 16189 16213 16205
subst 16191 16193 16155 16206 16214
= 16187 12684
refl 16185
law 16217
subst 16216 82 83 1399 16218
subst 16188 16189 16155 16215 16219
mulS 69 1
law 16221
subst 16184 16185 16155 16220 16222
intro 16223
gen 16224
mp 16158 16182 16225
gen 16226
gen 16227
mp 87 16152 16228
intro 16229
* 3194 5
= 16231 1
* 1 18
* 5 3194
= 16234 1
+ 2494 64
+ 2521 5091
= 16237 1
+ 70 64
+ 163 5091
= 16240 6591
spec 66 1 1399
spec 65 5 16242
refl 16239
law 16244
subst 16241 64 59 16243 16245
+ 1 5091
= 16237 16247
spec 65 17 16242
refl 16236
law 16250
subst 16248 2494 70 16249 16251
subst 16238 16239 77 16246 16252
spec 2654 5 2656
subst 16235 16236 77 16253 16254
* 3194 1
* 1 3194
= 16256 16257
spec 66 18 1399
spec 16258 1 16259
subst 16232 16233 77 16255 16260
gen 16261
gen 16262
gen 16263
mp 81 16230 16264
intro 16265
* 17 15362
* 17 208
+ 69 16268
= 16267 16269
imp 72 16270
all 16271
* 5 4637
+ 59 16165
= 16273 16274
ind 72
* 17 2465
= 16277 1
= 69 1
+ 59 0
+ 69 0
= 16281 16208
refl 16280
law 16283
subst 16282 0 16165 16177 16284
= 1 16281
add0 59
law 16287
subst 16286 16280 59 16288 16284
subst 16279 16280 16274 16285 16289
= 16277 70
refl 16273
law 16292
subst 16291 4637 1 5633 16293
subst 16278 59 16274 16290 16294
mp 16275 16276 16295
* 127 15376
= 16297 1
* 17 9
s 18
* 127 16300
= 16301 1
+ 68 17
* 127 18
+ 16304 127
= 16305 1
+ 71 17
+ 419 163
+ 16308 127
= 16309 1
+ 70 17
+ 69 16311
+ 163 127
+ 419 16313
= 16314 5166
* 127 6
= 1 16316
mulS 17 1
law 16318
refl 16268
law 16320
subst 16317 16268 16311 16319 16321
refl 16312
law 16323
subst 16315 16311 16268 16322 16324
+ 16308 1
+ 419 6591
= 16326 16327
+ 5175 5
+ 16329 1
+ 5175 8
= 16330 16331
all 16332
spec 23 69 1399
spec 16333 70 16334
spec 16328 17 16335
subst 16310 16312 16269 16325 16336
= 16305 8191
refl 16303
law 16339
subst 16338 68 71 1399 16340
subst 16306 16307 16269 16337 16341
mulS 17 8
law 16343
subst 16302 16303 16269 16342 16344
= 16297 324
addS 5 1
law 16347
refl 16267
law 16349
subst 16346 15362 9 16348 16350
subst 16298 16299 16269 16345 16351
intro 16352
gen 16353
mp 16272 16296 16354
gen 16355
gen 16356
mp 75 16266 16357
intro 16358
= 16154 14298
imp 65 16360
all 16361
= 16131 48
ind 65
= 16165 1
subst 6668 48 0 6666 6670
subst 16365 0 48 16366 16135
mp 16363 16364 16367
= 16197 1
= 16194 1
+ 64 5
= 1 7353
spec 62 1 1399
spec 61 5 16373
refl 14298
law 16375
subst 16372 14298 16371 16374 16376
= 16194 42
refl 16192
law 16379
subst 16378 59 64 1399 16380
subst 16370 16371 14298 16377 16381
subst 16369 16192 14298 16382 16200
intro 16383
gen 16384
mp 16362 16368 16385
gen 16386
mp 67 16359 16387
intro 16388
* 6 208
+ 16154 208
= 16390 16391
imp 61 16392
all 16393
+ 16131 0
= 14418 16395
ind 61
= 14422 1
+ 16165 0
= 1 16399
add0 16131
law 16401
refl 16395
law 16403
subst 16400 16395 16131 16402 16404
subst 1420 16131 16395 16405 16170
subst 16398 0 16395 16406 14426
mp 16396 16397 16407
* 183 6
= 16409 1
+ 267 183
= 16411 1
+ 60 6
+ 69 5
+ 16414 183
= 16415 1
+ 60 5
s 16417
+ 16414 17
s 16419
= 16420 1
+ 16192 1
s 16422
+ 16194 5
s 16424
= 16425 1
+ 16192 208
+ 16194 6
= 16428 15364
refl 16427
law 16430
subst 16429 16192 16154 16203 16431
= 1 16428
addS 16192 1
law 16434
subst 16433 16427 16423 16435 16431
subst 16426 16427 16391 16432 16436
= 16420 208
+ 16414 1
+ 16208 5
= 16439 16440
+ 516 1
+ 5166 5
= 16442 16443
all 16444
spec 29 59 1399
spec 16445 1 16446
spec 16441 5 16447
refl 16418
law 16449
subst 16438 16417 16422 16448 16450
subst 16421 16423 16391 16437 16451
addS 60 5
law 16453
subst 16416 16418 16391 16452 16454
= 16411 15368
subst 16456 58 60 1399 14542
subst 16412 16413 16391 16455 16457
mulS 6 1
law 16459
subst 16410 14540 16391 16458 16460
intro 16461
gen 16462
mp 16394 16408 16463
gen 16464
mp 63 16389 16465
intro 16466
* 51 208
= 16468 208
imp 56 16469
all 16470
* 51 0
= 16472 0
ind 56
mul0 51
law 16475
mp 16473 16474 16476
* 51 6
= 16478 1
+ 55 51
+ 233 51
= 16481 1
+ 55 0
s 16483
+ 233 0
s 16485
= 16486 1
subst 5643 55 1 1399 5645
= 16486 208
add0 55
law 16490
refl 16484
law 16492
subst 16489 16483 55 16491 16493
subst 16487 5617 208 16488 16494
addS 55 0
law 16496
subst 16482 16484 208 16495 16497
mulS 51 1
law 16499
subst 16479 16480 208 16498 16500
intro 16501
gen 16502
mp 16471 16477 16503
mp 57 16467 16504
intro 16505
= 2645 1
+ 16131 1
+ 16165 5
= 16509 1
= 16509 13
refl 16508
law 16512
subst 16511 16131 0 16135 16513
subst 16510 2 1 16118 16514
mulS 1 0
law 16516
subst 16507 16508 1 16515 16517
gen 16518
mp 54 16506 16519
intro 16520
* 0 208
= 16522 0
imp 49 16523
all 16524
= 958 0
ind 49
mp 16526 16527 6439
* 0 6
= 16529 1
+ 48 0
+ 6667 0
= 16532 1
add0 48
law 16534
subst 16533 48 0 1399 16535
mulS 0 1
law 16537
subst 16530 16531 0 16536 16538
intro 16539
gen 16540
mp 16525 16528 16541
mp 50 16521 16542
intro 16543
= 128 25
imp 16545 2968
= 143 8
= 142 5
imp 16547 16548
all 16549
spec 40 17 1399
spec 16550 5 16551
spec 16546 1 16552
= 150 1
= 2368 1
spec 14 5 5627
subst 16555 13 8 16556 1399
subst 16554 42 8 16557 15451
mp 36 16553 16558
intro 16559
gen 16560
gen 16561
gen 16562
mp 47 16544 16563
intro 16564
+ 17 208
= 16566 15362
imp 16567 37
imp 38 16568
all 16569
= 2465 4637
imp 16571 119
ind 38
subst 16098 4637 1 5633 1399
subst 2129 2465 1 16574 15381
intro 16575
mp 16572 16573 16576
= 15416 9
inj 25 8
law 16579
= 2364 1
subst 16581 15362 9 16348 1399
= 1 2364
addS 17 1
law 16584
refl 16566
law 16586
subst 16583 16566 15416 16585 16587
subst 15418 16566 9 16582 16588
mp 16578 16580 16589
mp 36 1399 16590
intro 16591
intro 16592
gen 16593
mp 16570 16577 16594
gen 16595
gen 16596
mp 41 16565 16597
intro 16598
+ 127 18
= 16600 1
+ 3194 5
= 16602 1
+ 10399 1
+ 3289 1
= 16605 11093
spec 2404 17 2405
spec 16606 1 16607
= 16602 13
spec 8192 5 8193
refl 19
law 16611
subst 16609 18 10399 16610 16612
subst 16603 16604 31 16608 16613
= 1 16602
+ 3194 1
= 16616 11092
spec 2606 5 2607
spec 16617 1 16618
subst 16615 19 20 16619 16612
subst 16601 19 31 16614 16620
gen 16621
gen 16622
gen 16623
mp 35 16599 16624
intro 16625
+ 17 13
+ 150 17
= 1 16628
spec 2606 1 2607
spec 2403 5 16630
refl 26
law 16632
subst 16629 26 16627 16631 16633
= 16600 128
refl 20
law 16636
subst 16635 8 13 10633 16637
subst 16601 16627 26 16634 16638
subst 16603 20 26 16639 16619
gen 16640
gen 16641
gen 16642
mp 30 16626 16643
intro 16644
+ 18 208
+ 17 15362
= 16646 16647
imp 21 16648
all 16649
+ 8 0
+ 5 4637
= 16651 16652
ind 21
+ 18 0
= 16655 1
= 18 25
= 1 2465
refl 4637
law 16659
subst 16658 4637 1 5633 16660
refl 8
law 16662
subst 16657 1 4637 16661 16663
add0 8
law 16665
subst 16656 8 16652 16664 16666
mp 16653 16654 16667
+ 3194 6
= 16669 1
s 19
s 16602
= 16672 1
s 20
s 16600
= 16675 1
+ 17 9
+ 127 16300
= 16678 128
= 1 15376
subst 16680 15362 9 16348 15389
refl 16677
law 16682
subst 16679 9 15362 16681 16683
= 1 16678
addS 17 8
law 16686
subst 16685 16677 16674 16687 16683
subst 16676 16677 16647 16684 16688
= 16672 208
refl 16671
law 16691
subst 16690 19 20 1399 16692
subst 16673 16674 16647 16689 16693
addS 18 1
law 16695
subst 16670 16671 16647 16694 16696
intro 16697
gen 16698
mp 16650 16668 16699
gen 16700
gen 16701
mp 24 16645 16702
intro 16703
= 15362 12870
imp 14 16705
all 16706
= 4637 2
ind 14
= 1 3225
refl 2
law 16711
subst 16710 2 1 16118 16712
subst 16096 1 2 16713 5633
mp 16708 16709 16714
= 16300 1
s 13
= 1 12873
spec 11 1 1399
spec 10 5 16719
subst 16718 12870 16717 16720 12901
= 16300 208
refl 9
law 16723
subst 16722 8 13 1399 16724
subst 16716 16717 12870 16721 16725
subst 15377 9 12870 16726 16348
intro 16727
gen 16728
mp 16707 16715 16729
gen 16730
mp 16 16704 16731
intro 16732
+ 6 208
s 15362
= 16734 16735
imp 10 16736
all 16737
+ 208 0
= 16739 5630
ind 10
+ 6 0
= 16742 1
subst 15315 1 4637 16661 15338
add0 208
law 16745
subst 16743 208 5630 16744 16746
mp 16740 16741 16747
+ 183 6
= 16749 1
s 7
s 12876
= 16752 1
s 9
s 16300
= 16755 208
refl 16754
law 16757
subst 16756 9 15362 16681 16758
= 16752 208
refl 16751
law 16761
subst 16760 7 9 1399 16762
subst 16753 16754 16735 16759 16763
addS 6 1
law 16765
subst 16750 16751 16735 16764 16766
intro 16767
gen 16768
mp 16738 16748 16769
gen 16770
mp 12 16733 16771
intro 16772
+ 0 208
= 16774 208
imp 3 16775
all 16776
= 6434 0
ind 3
mp 16778 16779 6436
+ 0 6
= 16781 1
s 2
s 3225
= 16784 208
refl 16783
law 16786
subst 16785 2 1 1399 16787
addS 0 1
law 16789
subst 16782 16783 208 16788 16790
intro 16791
gen 16792
mp 16777 16780 16793
mp 4 16773 16794"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 14
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 14 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) :=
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
