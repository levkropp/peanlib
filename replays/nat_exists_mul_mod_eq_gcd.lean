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
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n4
= 2 14
imp 15 5
all 16
imp 17 5
imp 18 8
imp 13 19
all 20
imp 21 5
imp 13 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
s 0
+ 28 1
= 29 9
imp 30 5
all 31
imp 32 5
imp 27 33
all 34
z
= 14 36
* 9 3
= 0 38
imp 37 39
s 36
+ 41 1
v n5
= 42 43
imp 44 5
all 45
imp 46 5
s 3
+ 48 1
= 49 43
imp 50 5
all 51
imp 52 5
* 43 1
+ 54 3
* 14 9
= 55 56
imp 57 5
all 58
imp 59 5
imp 60 5
imp 53 61
imp 62 5
imp 47 63
imp 64 5
imp 40 65
imp 66 5
= 2 43
imp 68 5
all 69
imp 70 5
v n6
= 2 72
imp 73 5
all 74
imp 75 5
imp 76 8
imp 71 77
all 78
imp 79 5
imp 71 80
imp 81 5
imp 82 5
imp 18 83
imp 84 5
= 0 1
imp 85 86
imp 67 87
all 88
all 89
imp 90 5
imp 33 91
imp 92 5
imp 93 5
all 94
imp 95 5
imp 35 96
all 97
all 98"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 89
all 227
imp 228 89
imp 229 201
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 235
imp 97 236
all 237
imp 238 89
imp 92 239
imp 240 89
imp 241 89
imp 97 242
imp 243 89
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 207
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 122
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 122
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 122
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 1 122
imp 295 296
= 246 122
imp 298 89
all 299
imp 300 89
* 122 1
+ 302 5
= 303 137
imp 304 89
all 305
imp 306 89
imp 307 89
imp 280 308
imp 309 89
imp 301 310
imp 311 89
imp 297 312
imp 313 89
imp 285 314
all 315
all 316
all 317
all 318
= 5 0
= 1 17
imp 320 321
= 246 17
imp 323 89
all 324
imp 325 89
= 7 17
imp 327 89
all 328
imp 329 89
+ 70 5
= 331 122
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 326 338
imp 339 89
imp 322 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
imp 183 118
all 348
all 349
= 59 122
imp 351 89
all 352
imp 353 89
= 59 137
imp 355 89
all 356
imp 357 89
imp 354 235
imp 358 359
all 360
imp 361 89
imp 235 362
imp 363 89
imp 364 89
imp 354 365
imp 366 89
imp 358 235
imp 354 368
all 369
imp 370 89
imp 354 371
imp 372 89
imp 373 89
imp 235 374
imp 375 89
imp 367 376
all 377
all 378
all 379
= 302 17
imp 381 89
all 382
imp 383 89
= 302 18
imp 385 89
all 386
imp 387 89
= 302 5
imp 389 89
all 390
imp 391 89
imp 388 392
imp 384 393
all 394
all 395
all 396
imp 388 384
imp 392 398
all 399
all 400
all 401
+ 17 158
+ 0 302
= 403 404
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
= 70 5
imp 412 89
all 413
imp 414 89
imp 411 415
all 416
all 417
v n5
* 419 5
+ 137 420
* 419 1
+ 122 422
= 421 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
+ 122 420
+ 17 422
= 431 432
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
= 421 432
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 439 446
imp 430 447
all 448
all 449
all 450
all 451
* 137 5
+ 122 453
* 137 1
+ 17 455
= 454 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
+ 17 453
+ 122 455
= 464 465
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 463 472
all 473
all 474
all 475
= 455 122
imp 477 89
all 478
imp 479 89
imp 463 439
imp 480 481
all 482
all 483
all 484
all 485
imp 415 411
all 487
all 488
= 59 419
imp 490 89
all 491
imp 492 89
imp 493 235
imp 358 494
all 495
imp 496 89
imp 358 497
imp 498 89
imp 499 89
imp 354 500
imp 501 89
imp 354 494
all 503
imp 504 89
imp 358 505
imp 506 89
imp 507 89
imp 235 508
imp 509 89
imp 502 510
imp 430 511
all 512
all 513
all 514
all 515
imp 295 320
= 7 137
imp 518 89
all 519
imp 520 89
* 122 17
+ 522 1
= 523 137
imp 524 89
imp 521 525
imp 526 89
imp 527 89
all 528
imp 529 89
imp 301 530
imp 531 89
imp 517 532
imp 533 89
imp 285 534
all 535
all 536
all 537
all 538
imp 320 201
imp 326 288
imp 541 89
imp 540 542
imp 543 89
imp 544 89
all 545
imp 546 89
all 547
all 548
imp 210 330
all 550
all 551
s 137
+ 553 1
s 419
= 554 555
imp 556 89
all 557
imp 558 89
* 553 5
+ 560 122
= 561 419
* 553 1
+ 563 17
= 564 419
imp 565 214
imp 562 566
imp 559 567
all 568
all 569
all 570
all 571
all 572
all 573
+ 258 1
= 575 419
imp 576 89
all 577
imp 578 89
* 137 122
+ 580 17
= 581 419
imp 582 89
imp 579 583
imp 584 89
= 7 419
imp 586 89
all 587
imp 588 89
+ 453 1
= 590 419
imp 591 89
imp 589 592
imp 593 89
= 122 5
= 17 1
imp 596 89
imp 595 597
imp 598 89
imp 594 599
imp 585 600
all 601
all 602
all 603
all 604
all 605
all 606
imp 314 285
imp 534 608
imp 301 609
all 610
all 611
all 612
all 613
imp 314 282
imp 534 615
all 616
all 617
all 618
all 619
+ 137 302
= 403 621
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 342 628
all 629
all 630
all 631
= 122 0
= 5 17
imp 633 634
= 246 137
imp 636 89
all 637
imp 638 89
= 179 137
imp 640 89
all 641
imp 642 89
+ 455 17
= 644 122
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
imp 639 651
imp 652 89
imp 635 653
imp 654 89
imp 493 368
all 656
imp 657 89
imp 354 658
imp 659 89
imp 660 89
imp 358 661
imp 662 89
imp 510 663
imp 655 664
all 665
all 666
all 667
all 668
= 25 122
imp 670 89
all 671
imp 672 89
imp 367 89
all 674
imp 675 89
imp 673 676
all 677
all 678
all 679
all 676
all 681
= 25 69
imp 683 89
all 684
imp 685 89
imp 250 686
all 687
all 688
imp 202 118
imp 415 690
all 691
all 692
= 48 5
imp 694 89
all 695
imp 696 89
imp 697 201
all 698
imp 235 114
imp 415 700
all 701
all 702
= 70 137
imp 704 89
all 705
imp 706 89
= 70 122
imp 708 89
all 709
imp 710 89
imp 358 354
imp 493 712
all 713
imp 714 89
imp 711 715
imp 716 89
imp 717 89
imp 707 718
imp 719 89
imp 663 114
imp 720 721
all 722
all 723
all 724
all 725
v n8
* 727 419
+ 728 137
v n7
= 729 730
* 727 17
+ 580 732
* 727 1
+ 453 734
v n6
+ 735 736
= 733 737
+ 17 420
* 727 739
* 730 122
+ 740 741
* 419 122
+ 1 743
* 727 744
* 730 5
+ 745 746
+ 747 736
= 742 748
imp 738 749
imp 731 750
all 751
all 752
all 753
all 754
all 755
all 756
all 757
all 758
all 759
= 123 137
imp 761 89
all 762
imp 763 89
* 736 122
* 419 17
+ 765 766
* 736 5
+ 768 422
+ 769 137
= 767 770
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 367 783
imp 764 784
all 785
all 786
all 787
all 788
all 784
all 790
all 791
+ 766 453
= 793 465
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 326 803
imp 367 804
all 805
all 806
all 807
* 17 137
+ 809 420
* 17 122
+ 811 422
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 430 819
all 820
all 821
all 822
all 823
+ 156 420
+ 522 422
= 825 826
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 430 833
all 834
all 835
all 836
all 837
* 736 17
+ 839 420
= 840 423
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
imp 521 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 301 853
imp 415 854
imp 720 855
all 856
all 857
all 858
all 859
+ 17 137
+ 861 420
+ 17 122
+ 863 422
= 862 864
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 430
all 872
all 873
all 874
all 875
imp 430 871
all 877
all 878
all 879
all 880
+ 122 17
+ 882 455
= 454 883
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 392
imp 392 890
imp 892 89
imp 891 893
imp 894 89
all 895
all 896
all 897
+ 863 1
= 899 5
imp 900 89
all 901
imp 902 89
imp 196 903
imp 463 904
all 905
all 906
all 907
+ 5 122
= 179 909
imp 910 89
all 911
imp 912 89
imp 913 118
imp 463 914
all 915
all 916
all 917
= 179 122
imp 919 89
all 920
imp 921 89
imp 280 114
imp 922 923
imp 463 924
all 925
all 926
all 927
+ 137 69
+ 122 70
= 929 930
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 320 296
= 331 137
imp 939 89
all 940
imp 941 89
imp 942 89
imp 330 943
imp 944 89
imp 326 945
imp 946 89
imp 938 947
imp 948 89
imp 949 321
all 950
imp 196 951
imp 937 952
all 953
all 954
all 955
imp 376 89
all 957
hyp
spec 681 1 959
spec 676 5 960
= 419 0
= 5 156
imp 962 963
= 246 736
imp 965 89
all 966
imp 967 89
= 179 736
imp 969 89
all 970
imp 971 89
* 736 1
+ 973 17
= 974 743
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 968 981
imp 982 89
imp 964 983
imp 984 89
= 59 736
imp 986 89
all 987
imp 988 89
= 59 730
imp 990 89
all 991
imp 992 89
imp 993 235
imp 989 994
all 995
imp 996 89
imp 989 997
imp 998 89
imp 999 89
imp 493 1000
imp 1001 89
imp 1002 114
imp 985 1003
all 1004
all 1005
imp 1006 89
imp 521 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
= 825 423
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 521 1020
imp 1021 89
imp 1022 89
all 1023
imp 493 354
imp 358 1025
all 1026
imp 1027 89
imp 707 1028
imp 1029 89
imp 1030 89
imp 711 1031
imp 1032 89
+ 766 768
+ 122 973
= 1034 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 589 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 639 1048
imp 415 1049
imp 1033 1050
= 70 419
imp 1052 89
all 1053
imp 1054 89
imp 989 354
imp 493 1056
all 1057
imp 1058 89
imp 1055 1059
imp 1060 89
imp 1061 89
imp 707 1062
imp 1063 89
= 246 419
imp 1065 89
all 1066
imp 1067 89
= 7 736
imp 1069 89
all 1070
imp 1071 89
+ 839 746
* 730 1
+ 122 1074
= 1073 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1072 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1068 1088
imp 415 1089
imp 1064 1090
all 1091
imp 989 712
all 1093
imp 1094 89
imp 711 1095
imp 1096 89
imp 1097 89
imp 1055 1098
imp 1099 89
* 730 17
+ 1101 420
= 1102 423
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 521 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 301 1115
imp 415 1116
imp 1100 1117
all 1118
all 1119
spec 859 5 959
spec 1120 17 1121
spec 1092 1 1122
spec 1051 1 1123
mp 376 1124 959
spec 92 1 959
mp 92 1125 1126
= 246 178
imp 1128 89
all 1129
imp 1130 89
imp 196 250
imp 1131 1132
imp 118 250
imp 326 1134
all 1135
spec 135 51 959
spec 1136 203 1137
spec 1133 17 1138
imp 107 256
spec 185 0 959
spec 1140 1 1141
spec 107 1 959
mp 107 1142 1143
mp 256 1139 1144
imp 502 521
spec 1146 1 959
mp 376 1147 959
mp 280 1145 1148
mp 301 1127 1149
= 736 0
= 5 766
imp 1151 1152
= 246 730
imp 1154 89
all 1155
imp 1156 89
= 179 730
imp 1158 89
all 1159
imp 1160 89
+ 1074 17
= 1162 765
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1157 1169
imp 1170 89
imp 1153 1171
imp 1172 89
= 59 727
imp 1174 89
all 1175
imp 1176 89
imp 1177 235
imp 993 1178
all 1179
imp 1180 89
imp 993 1181
imp 1182 89
imp 1183 89
imp 989 1184
imp 1185 89
imp 1186 114
imp 1173 1187
all 1188
all 1189
imp 1190 89
imp 589 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
spec 1194 1 959
mp 521 959 959
= 455 419
imp 1199 89
all 1200
imp 1201 89
= 455 736
imp 1203 89
all 1204
imp 1205 89
imp 993 493
imp 989 1207
all 1208
imp 1209 89
imp 1206 1210
imp 1211 89
imp 1212 89
imp 1202 1213
imp 1214 89
= 422 736
imp 1216 89
all 1217
imp 1218 89
= 422 730
imp 1220 89
all 1221
imp 1222 89
imp 1177 989
imp 993 1224
all 1225
imp 1226 89
imp 1223 1227
imp 1228 89
imp 1229 89
imp 1219 1230
imp 1231 89
= 137 1
imp 1186 1233
imp 1232 1234
= 70 730
imp 1236 89
all 1237
imp 1238 89
= 70 727
imp 1240 89
all 1241
imp 1242 89
v n9
= 59 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 354
imp 1177 1249
all 1250
imp 1251 89
imp 1243 1252
imp 1253 89
imp 1254 89
imp 1239 1255
imp 1256 89
imp 1248 235
imp 1177 1258
all 1259
imp 1260 89
imp 1177 1261
imp 1262 89
imp 1263 89
imp 993 1264
imp 1265 89
imp 1266 114
imp 1257 1267
all 1268
imp 1248 712
all 1270
imp 1271 89
imp 711 1272
imp 1273 89
imp 1274 89
imp 1243 1275
imp 1276 89
imp 1248 368
all 1278
imp 1279 89
imp 354 1280
imp 1281 89
imp 1282 89
imp 1177 1283
imp 1284 89
imp 1285 114
imp 1277 1286
all 1287
all 1288
spec 725 137 959
spec 1289 419 1290
spec 1269 122 1291
spec 1235 1 1292
mp 1215 1293 959
mp 1002 1294 959
= 1 743
imp 1151 1296
= 7 730
imp 1298 89
all 1299
imp 1300 89
+ 1074 5
* 736 137
= 1302 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1301 1308
imp 1309 89
imp 1157 1310
imp 1311 89
imp 1297 1312
imp 1313 89
= 1 137
imp 1314 1315
= 554 736
imp 1317 89
all 1318
imp 1319 89
+ 1303 746
+ 419 1074
= 1321 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
* 730 419
+ 1330 69
+ 736 70
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
+ 555 1
= 1340 5
imp 1341 89
all 1342
imp 1343 89
= 1 1303
imp 320 1345
= 331 1330
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 330 1351
imp 1352 89
imp 326 1353
imp 1354 89
imp 1346 1355
imp 1356 89
= 1 419
imp 1357 1358
all 1359
imp 1344 1360
imp 1339 1361
* 727 736
+ 1363 69
= 1364 930
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
= 1 1330
imp 320 1372
= 331 1363
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 330 1378
imp 1379 89
imp 326 1380
imp 1381 89
imp 1373 1382
imp 1383 89
imp 1384 321
all 1385
imp 196 1386
imp 1371 1387
all 1388
spec 955 156 959
spec 1389 122 1390
spec 1362 419 1391
mp 1329 1392 959
imp 1186 1301
spec 1394 122 959
mp 1215 1395 959
mp 1320 1393 1396
spec 1316 5 1397
mp 985 1398 959
subst 596 122 1 1295 1399
intro 1400
intro 1401
gen 1402
gen 1403
mp 1006 1198 1404
intro 1405
mp 1009 1197 1406
intro 1407
intro 1408
mp 1019 959 959
intro 1410
intro 1411
mp 1021 959 1412
intro 1413
dne 1414
mp 1019 1409 1415
intro 1416
intro 1198
intro 1418
mp 1021 959 1419
intro 1420
dne 1421
mp 521 1417 1422
intro 1423
mp 1022 1424 959
mp 1196 959 1425
intro 1426
gen 1427
mp 1024 1150 1428
intro 1429
dne 1430
mp 1012 959 1431
intro 1432
gen 1433
mp 958 961 1434
intro 1435
dne 1436
intro 1437
gen 1438
gen 1439
intro 1440
= 575 17
imp 1442 89
all 1443
imp 1444 89
imp 521 114
imp 643 1446
imp 439 1447
all 1448
spec 927 5 959
spec 1449 1 1450
spec 925 17 1451
+ 419 158
= 1453 621
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
+ 419 302
= 403 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
+ 736 455
= 454 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
+ 736 453
= 1477 456
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 463
imp 1476 1485
+ 137 768
= 1487 1035
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
+ 122 768
+ 17 973
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 1487 1496
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1503 1510
imp 1494 1511
all 1512
all 1513
spec 451 5 959
spec 1514 1 1515
spec 449 122 1516
spec 1486 17 1517
imp 295 1315
= 303 419
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 280 1524
imp 1525 89
imp 301 1526
imp 1527 89
imp 1519 1528
imp 1529 89
= 464 1469
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1530 1537
imp 320 1358
= 331 736
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 330 1544
imp 1545 89
imp 326 1546
imp 1547 89
imp 1539 1548
imp 1549 89
+ 730 302
= 403 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1550 1558
all 1559
spec 631 122 959
spec 1560 5 1561
spec 1538 1 1562
mp 949 1563 959
mp 1468 1518 1564
mp 1460 1565 959
mp 628 1452 1566
mp 946 959 959
intro 1568
intro 1569
mp 948 959 1570
intro 1571
dne 1572
= 246 258
imp 1574 89
all 1575
imp 1576 89
= 246 553
imp 1578 89
all 1579
imp 1580 89
= 554 5
imp 1582 89
all 1583
imp 1584 89
imp 1585 250
imp 1581 1586
spec 1136 178 1137
spec 1587 5 1588
= 2 122
imp 1590 89
all 1591
imp 1592 89
spec 1140 17 1141
spec 107 17 959
mp 1593 1594 1595
mp 1577 1589 1596
mp 1445 1597 959
mp 326 1573 1598
mp 330 959 959
intro 1600
intro 1601
mp 944 1599 1602
intro 1603
dne 1604
mp 330 1567 1605
mp 1445 1606 959
intro 1607
gen 1608
intro 1609
intro 1610
gen 1611
gen 1612
gen 1613
mp 956 1441 1614
intro 1615
= 8 122
imp 1617 89
all 1618
imp 1619 89
imp 1620 596
imp 131 1621
spec 224 5 959
spec 1622 1 1623
+ 5 137
= 575 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 131
imp 446 1630
+ 5 419
= 179 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 118
imp 1503 1637
all 1638
spec 917 17 959
spec 1639 5 1640
spec 1631 1 1641
mp 463 1642 959
= 123 909
imp 1644 89
all 1645
imp 1646 89
= 575 137
imp 1648 89
all 1649
imp 1650 89
= 138 5
imp 1652 89
all 1653
imp 1654 89
= 575 5
imp 1656 89
all 1657
imp 1658 89
imp 1655 1659
imp 1651 1660
= 554 17
imp 1662 89
all 1663
imp 1664 89
imp 118 1585
imp 1665 1666
all 1667
spec 135 6 959
spec 1668 17 1669
spec 1661 42 1670
mp 922 1671 959
= 25 42
spec 1645 1 959
+ 1 122
= 123 1675
spec 15 17 959
spec 1676 1 1677
mp 1673 1674 1678
intro 1679
mp 1647 1672 1680
mp 913 1643 1681
mp 118 1624 1682
= 7 863
imp 1684 89
all 1685
imp 1686 89
= 179 1625
imp 1688 89
all 1689
imp 1690 89
imp 1691 118
imp 439 1692
spec 1639 1 1640
spec 1693 5 1694
+ 137 422
= 739 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 446 1703
+ 17 768
= 1705 1035
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1503 1712
all 1713
spec 475 17 959
spec 1714 5 1715
spec 1704 1 1716
mp 463 1717 959
mp 472 1695 1718
= 123 863
imp 1720 89
all 1721
imp 1722 89
imp 1655 196
imp 643 1724
+ 5 17
imp 118 1659
imp 1445 1727
all 1728
spec 135 203 959
spec 1729 17 1730
spec 1725 1726 1731
mp 280 1732 959
= 18 1726
spec 1721 5 959
spec 1676 5 1677
mp 1734 1735 1736
intro 1737
mp 1723 1733 1738
mp 1687 1719 1739
mp 214 1683 1740
intro 1741
intro 1742
intro 1743
gen 1744
gen 1745
gen 1746
mp 928 1616 1747
intro 1748
= 179 17
imp 1750 89
all 1751
imp 1752 89
spec 191 5 959
+ 909 1
= 1755 17
imp 1756 89
all 1757
imp 1758 89
= 575 861
imp 1760 89
all 1761
imp 1762 89
+ 861 1
= 1764 5
imp 1765 89
all 1766
imp 1767 89
imp 1768 1659
imp 1763 1769
spec 1668 42 1669
spec 1770 5 1771
mp 913 1772 959
imp 196 1768
imp 439 1774
+ 17 419
+ 1776 1
= 1777 5
imp 1778 89
all 1779
imp 1780 89
imp 196 1781
imp 1503 1782
all 1783
spec 907 17 959
spec 1784 1 1785
spec 1775 5 1786
mp 472 1787 1718
imp 131 89
imp 1789 280
spec 551 5 959
spec 1790 1 1791
mp 210 1792 959
mp 330 1788 1793
mp 1759 1773 1794
mp 1753 1754 1795
intro 1796
dne 1797
intro 1798
intro 1799
gen 1800
gen 1801
gen 1802
mp 918 1749 1803
intro 1804
= 25 178
imp 1806 89
all 1807
imp 1808 89
= 123 258
imp 1810 89
all 1811
imp 1812 89
imp 1659 131
imp 1813 1814
= 138 17
imp 1816 89
all 1817
imp 1818 89
imp 118 1655
imp 1819 1820
all 1821
spec 135 5 959
spec 1822 6 1823
spec 1815 1 1824
spec 112 5 959
mp 1809 1825 1826
mp 196 1827 959
+ 122 137
+ 1829 1
= 1830 17
imp 1831 89
all 1832
imp 1833 89
= 169 17
imp 1835 89
all 1836
imp 1837 89
= 1830 145
imp 1839 89
all 1840
imp 1841 89
+ 137 419
+ 1843 1
= 1844 143
imp 1845 89
all 1846
imp 1847 89
= 144 5
imp 1849 89
all 1850
imp 1851 89
= 1844 5
imp 1853 89
all 1854
imp 1855 89
imp 1852 1856
imp 1848 1857
+ 419 736
+ 1859 1
= 1860 17
imp 1861 89
all 1862
imp 1863 89
= 1860 5
imp 1865 89
all 1866
imp 1867 89
imp 118 1868
imp 1864 1869
all 1870
spec 135 863 959
spec 1871 25 1872
spec 1858 5 1873
= 123 122
imp 1875 89
all 1876
imp 1877 89
= 138 137
imp 1879 89
all 1880
imp 1881 89
+ 419 1
= 1883 5
imp 1884 89
all 1885
imp 1886 89
+ 137 5
= 1844 1888
imp 1889 89
all 1890
imp 1891 89
imp 1887 1892
imp 1882 1893
= 1883 419
imp 1895 89
all 1896
imp 1897 89
+ 419 17
+ 1899 1
+ 419 5
= 1900 1901
imp 1902 89
all 1903
imp 1904 89
imp 118 1905
imp 1898 1906
all 1907
+ 736 1
= 1909 122
imp 1910 89
all 1911
imp 1912 89
+ 736 17
+ 1914 1
= 1915 145
imp 1916 89
all 1917
imp 1918 89
imp 118 1919
imp 1913 1920
all 1921
all 1922
spec 154 17 959
spec 1923 17 1924
spec 1908 122 1925
spec 1894 1 1926
spec 102 17 959
mp 1878 1927 1928
= 455 5
imp 1930 89
all 1931
imp 1932 89
= 422 5
imp 1934 89
all 1935
imp 1936 89
imp 202 1887
imp 1937 1938
spec 692 122 959
spec 1939 1 1940
+ 143 422
= 421 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 1933
imp 1933 1949
imp 1951 89
imp 1950 1952
+ 419 768
+ 1899 973
= 1954 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 1937
imp 1937 1962
imp 1964 89
imp 1963 1965
imp 1966 89
+ 122 746
+ 882 1074
= 1968 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
= 973 5
imp 1977 89
all 1978
imp 1979 89
imp 1976 1980
imp 1980 1976
imp 1982 89
imp 1981 1983
imp 1984 89
all 1985
spec 897 122 959
spec 1986 17 1987
spec 1967 1 1988
mp 1950 959 959
intro 1990
intro 1991
mp 1953 1989 1992
intro 1993
dne 1994
= 1954 1496
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 1 145
refl 25
law 2004
subst 2003 25 5 959 2005
subst 2002 5 25 2006 959
mp 1949 1995 2007
mp 1933 1941 2008
mp 202 2009 959
mp 1655 1929 2010
mp 1842 1874 2011
= 145 1
imp 2013 1852
spec 120 25 959
spec 2014 5 2015
mp 115 2016 959
mp 1838 2012 2017
intro 2018
= 122 1
imp 2020 89
imp 1585 2021
spec 199 17 959
spec 2022 5 2023
mp 1445 2024 959
+ 17 0
+ 122 0
= 2027 1
= 2027 123
= 1 5
refl 1
law 2031
subst 2030 1 0 959 2032
refl 2026
law 2034
subst 2029 0 1 2033 2035
subst 2028 25 5 959 2036
= 1 2027
add0 17
law 2039
subst 2038 2026 17 2040 2035
subst 2020 2026 5 2037 2041
mp 37 2025 2042
intro 2043
mp 202 2019 2044
mp 1834 959 2045
intro 2046
gen 2047
mp 117 1828 2048
intro 2049
dne 2050
intro 2051
intro 2052
gen 2053
gen 2054
gen 2055
mp 908 1805 2056
intro 2057
+ 0 455
= 464 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
+ 0 422
= 739 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 1933
spec 417 17 959
spec 2075 1 2076
+ 882 453
+ 2027 455
= 2078 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
+ 863 420
+ 2026 422
= 2087 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
= 431 2067
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2095 2102
+ 861 768
+ 863 973
= 2104 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 1494
all 2113
+ 861 746
+ 863 1074
= 2115 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
+ 137 746
= 2124 1075
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2123 2131
all 2132
all 2133
spec 875 17 959
spec 2134 1 2135
spec 2114 0 2136
spec 2103 5 2137
+ 137 122
+ 2139 420
= 2140 432
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
+ 5 0
= 1 2026
add0 5
law 2150
refl 2148
law 2152
subst 2149 2148 5 2151 2153
refl 8
law 2155
spec 1704 8 1716
mp 890 2157 959
subst 1703 8 8 2156 2158
subst 2147 5 2148 2154 2159
mp 2086 2138 2160
mp 2066 2077 2161
intro 2162
mp 891 959 2163
= 2078 465
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
+ 2139 422
= 739 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2147 2179
spec 1714 8 1715
spec 2180 5 2181
+ 137 0
+ 2183 422
= 739 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2102 2095
imp 1494 2112
all 2193
imp 2131 2123
all 2195
all 2196
spec 880 17 959
spec 2197 1 2198
spec 2194 0 2199
spec 2192 5 2200
imp 1933 2074
spec 488 17 959
spec 2202 1 2203
mp 392 2204 959
mp 2066 2201 2205
subst 2191 8 8 2156 2206
subst 2147 2148 5 2151 2207
mp 2171 2182 2208
intro 2209
mp 892 2164 2210
intro 2211
gen 2212
gen 2213
gen 2214
mp 898 2058 2215
intro 2216
+ 122 419
+ 2218 768
+ 1829 973
= 2219 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
+ 137 736
+ 2228 746
+ 1843 1074
= 2229 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
+ 2218 839
= 2238 2220
imp 2239 89
all 2240
imp 2241 89
spec 2235 5 959
spec 2240 1 959
= 2238 1
+ 17 421
+ 419 839
+ 122 2247
= 2248 1
+ 17 423
+ 122 1487
= 2251 1
* 1 419
+ 2253 863
+ 1829 768
= 1 2255
= 2255 1
+ 863 2253
* 5 736
+ 1829 2259
= 2260 1
+ 2253 122
+ 17 2262
+ 2259 1
+ 122 2264
+ 2259 123
= 2265 2266
+ 137 8
+ 5 138
= 2268 2269
all 2270
spec 34 17 959
spec 2271 2253 2272
spec 2267 122 2273
+ 122 2253
+ 17 2275
+ 137 2259
+ 122 2277
= 2278 123
+ 1 137
= 138 2280
spec 15 122 959
spec 2281 2253 2282
refl 2276
law 2284
subst 2279 2275 2262 2283 2285
+ 122 138
= 1830 2287
+ 1888 1
= 2289 2268
all 2290
spec 23 17 959
spec 2291 122 2292
spec 2288 2253 2293
subst 2261 2276 2263 2286 2294
subst 2261 2263 2254 2274 2295
= 2255 1830
* 1 736
= 973 2298
spec 66 419 959
spec 2299 1 2300
refl 864
law 2302
subst 2297 422 2253 2301 2303
subst 2257 2258 2254 2296 2304
subst 2256 864 2254 2305 2303
= 2251 123
= 1487 1
= 1487 138
refl 423
law 2310
subst 2309 422 2253 2301 2311
subst 2308 2275 2262 2283 2312
refl 2250
law 2314
subst 2307 423 2262 2313 2315
subst 2252 2263 2254 2274 2316
subst 2252 2254 864 2306 2317
= 2248 123
refl 2246
law 2320
subst 2319 421 423 959 2321
subst 2249 2250 864 2318 2322
* 5 419
+ 2324 861
= 1 2248
+ 2324 137
+ 17 2327
* 17 736
+ 2329 1
+ 122 2330
+ 2329 123
= 2331 2332
spec 2271 2324 2272
spec 2333 137 2334
= 2247 1
+ 137 2324
+ 1 419
= 1883 2338
spec 15 137 959
spec 2339 2324 2340
= 2247 1883
spec 2299 5 2300
refl 421
law 2344
subst 2342 420 2324 2343 2345
subst 2336 2337 2327 2341 2346
subst 2319 421 2327 2347 2321
subst 2249 2328 2325 2335 2348
subst 2326 2246 2325 2349 2321
+ 861 2324
+ 2218 2329
= 2352 1
+ 17 2337
+ 419 2329
+ 122 2355
= 2356 123
refl 2354
law 2358
subst 2357 2337 2327 2341 2359
+ 2218 1
+ 122 1883
= 2361 2362
spec 2291 137 2292
spec 2363 2324 2364
subst 2353 2354 2328 2360 2365
subst 2353 2328 2325 2335 2366
= 2238 2361
refl 862
law 2369
subst 2368 420 2324 2343 2370
subst 2245 2351 2325 2367 2371
subst 2245 2325 2246 2350 2372
subst 2245 2246 864 2323 2373
mp 865 2244 2374
intro 2375
mp 2242 2243 2376
intro 2377
mp 2237 959 2378
intro 2379
gen 2380
mp 426 959 2381
intro 2382
dne 2383
mp 2227 959 2384
intro 2385
gen 2386
mp 429 959 2387
intro 2388
dne 2389
intro 2390
gen 2391
gen 2392
gen 2393
gen 2394
mp 881 2217 2395
intro 2396
+ 137 973
= 1954 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
+ 736 746
= 2406 1322
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 2247 2398
imp 2414 89
all 2415
imp 2416 89
spec 2411 5 959
spec 2415 1 959
= 2246 2250
+ 1 2247
+ 1 1487
= 2421 2422
= 2247 1487
imp 2423 2424
+ 736 741
+ 1 2426
= 2427 13
= 2426 5
imp 2428 2429
all 2430
spec 46 421 959
spec 2431 423 2432
spec 2425 17 2433
= 1 2251
subst 2435 2250 2254 2317 2315
subst 2257 2254 2250 2436 2305
subst 2245 864 2250 2437 959
= 1 2238
subst 2439 862 2325 2372 2370
subst 2249 2325 862 2440 2349
subst 2249 862 2250 2438 2441
mp 2420 2434 2442
mp 424 2419 2443
intro 2444
mp 2417 2418 2445
intro 2446
mp 2413 959 2447
intro 2448
gen 2449
mp 867 959 2450
intro 2451
dne 2452
mp 2405 959 2453
intro 2454
gen 2455
mp 870 959 2456
intro 2457
dne 2458
intro 2459
gen 2460
gen 2461
gen 2462
gen 2463
mp 876 2397 2464
intro 2465
+ 1101 768
= 2467 2398
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 589 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
+ 419 973
= 2467 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
= 302 419
imp 2491 89
all 2492
imp 2493 89
= 302 137
imp 2495 89
all 2496
imp 2497 89
imp 493 358
imp 989 2499
all 2500
imp 2501 89
imp 2498 2502
imp 2503 89
imp 2504 89
imp 2494 2505
imp 2506 89
imp 989 235
imp 993 2508
all 2509
imp 2510 89
imp 493 2511
imp 2512 89
imp 2513 89
imp 989 2514
imp 2515 89
+ 732 746
= 2517 1075
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 1068 2527
imp 2516 2528
imp 1177 359
all 2530
imp 2531 89
imp 235 2532
imp 2533 89
imp 2534 89
imp 993 2535
imp 2536 89
* 1244 17
+ 2538 453
= 2539 465
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 326 2549
imp 2537 2550
all 2551
spec 807 137 959
spec 2552 122 2553
spec 2529 17 2554
mp 2507 2555 959
mp 639 2556 959
= 2517 1322
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 1072 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
* 5 17
= 1 2571
imp 962 2572
+ 973 5
= 2574 811
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 1072 2579
imp 2580 89
imp 968 2581
imp 2582 89
imp 2573 2583
imp 2584 89
imp 2585 89
all 2586
= 1 811
imp 320 2588
* 122 137
= 331 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 330 2595
imp 2596 89
imp 326 2597
imp 2598 89
imp 2589 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
spec 346 64 959
spec 2604 137 2605
* 727 5
+ 2538 2607
+ 736 734
= 2608 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 1301 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
spec 2620 1 959
mp 2582 959 959
intro 2624
intro 2625
mp 2584 959 2626
intro 2627
dne 2628
mp 968 2629 959
mp 1072 959 959
intro 2631
intro 2632
mp 2580 2630 2633
intro 2634
dne 2635
mp 1072 959 2636
* 727 2590
+ 2638 746
= 2639 1322
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
+ 2638 1074
= 2517 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
* 1244 122
+ 2655 2607
* 137 419
* 1244 2657
+ 2658 734
= 2656 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
+ 2658 2607
+ 17 734
= 2667 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
= 2656 2668
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2675 2682
imp 2666 2683
v n10
* 2685 137
* 1244 5
+ 2686 2687
* 1244 1
+ 122 2689
= 2688 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
+ 122 2687
+ 17 2689
= 2698 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2688 2699
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2706 2713
imp 2697 2714
all 2715
* 736 2571
* 2685 5
+ 137 2718
* 2685 1
+ 122 2720
= 2719 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
+ 122 2718
+ 17 2720
= 2729 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 2719 2730
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2737 2744
imp 2728 2745
all 2746
all 2747
spec 451 419 959
spec 2748 973 2749
spec 2716 2717 2750
spec 2684 122 2751
+ 17 746
+ 2590 1074
= 2753 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
+ 122 2607
+ 2657 734
= 2762 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
+ 811 2607
* 17 2657
+ 2772 734
= 2771 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2770 2780
+ 137 2687
= 2782 2690
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
+ 809 2687
+ 811 2689
= 2790 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2789 2798
all 2799
+ 809 2718
+ 811 2720
= 2801 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2728 2809
all 2810
all 2811
spec 823 419 959
spec 2812 1 2813
spec 2800 2571 2814
spec 2781 736 2815
imp 1151 2588
= 1302 2590
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 1301 2822
imp 2823 89
imp 1157 2824
imp 2825 89
imp 2817 2826
imp 2827 89
+ 17 2607
= 2829 2763
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2828 2836
= 1 2590
imp 320 2838
= 331 2657
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 330 2844
imp 2845 89
imp 326 2846
imp 2847 89
imp 2839 2848
imp 2849 89
* 419 736
+ 2851 302
= 403 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2850 2859
all 2860
spec 631 2571 959
spec 2861 419 2862
spec 2837 1 2863
mp 2585 2864 959
mp 2761 2816 2865
mp 2654 2752 2866
+ 1330 734
= 2829 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
* 768 17
* 1101 122
= 2877 1
* 5 2329
* 730 811
= 1 2880
= 2880 1
* 5 839
* 17 741
= 2884 70
* 1 730
= 1074 2886
spec 66 736 959
spec 2887 17 2888
refl 2883
law 2890
subst 2885 839 2329 2889 2891
* 2259 17
* 17 730
* 2894 1
* 17 1074
= 2895 2896
* 158 1
* 122 59
= 2898 2899
all 2900
spec 86 5 959
spec 2901 736 2902
spec 2897 17 2903
* 1 122
= 2877 2905
spec 2887 5 2888
refl 2876
law 2908
subst 2906 768 2259 2907 2909
= 1 2877
* 1101 1
* 730 70
= 2912 2913
* 2607 1
* 727 59
= 2915 2916
all 2917
spec 86 736 959
spec 2918 5 2919
spec 2914 17 2920
subst 2911 2876 2717 2921 2909
subst 2882 2876 2893 2910 2922
subst 2882 2893 2883 2904 2923
subst 2882 2883 2879 2892 2924
refl 2717
law 2926
subst 2881 2717 2879 2925 2927
* 2894 122
= 2929 1
subst 2930 2883 2879 2892 2904
subst 2878 2893 2879 2931 2910
subst 2878 2879 2717 2928 2932
* 727 122
+ 2934 746
+ 736 1074
= 2935 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
* 1244 137
+ 2944 2607
+ 730 734
= 2945 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
* 2944 17
+ 2954 2607
+ 1101 734
= 2955 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2953 2963
* 2685 419
+ 2965 2687
= 2966 2690
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 2965 17
+ 2974 2687
+ 522 2689
= 2975 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2973 2983
all 2984
+ 156 2718
+ 522 2720
= 2986 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2728 2994
all 2995
all 2996
spec 837 419 959
spec 2997 768 2998
spec 2985 137 2999
spec 2964 17 3000
mp 2943 3001 959
subst 2875 2876 2717 2933 3002
subst 2675 156 122 959 3003
mp 2646 2867 3004
mp 2564 2637 3005
intro 3006
mp 2567 2623 3007
intro 3008
mp 2622 959 3009
intro 3010
gen 3011
mp 2587 2606 3012
intro 3013
dne 3014
mp 2570 959 3015
intro 3016
gen 3017
mp 2490 2557 3018
intro 3019
dne 3020
mp 2480 959 3021
intro 3022
gen 3023
mp 414 959 3024
intro 3025
dne 3026
intro 3027
intro 3028
intro 3029
gen 3030
gen 3031
gen 3032
gen 3033
mp 860 2466 3034
intro 3035
+ 743 768
+ 580 973
= 3037 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
* 419 137
+ 3046 1074
= 1321 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
* 736 522
+ 743 3055
= 3056 3038
imp 3057 89
all 3058
imp 3059 89
spec 3052 69 959
* 419 69
+ 156 3062
* 419 70
+ 522 3064
= 3063 3065
spec 3058 70 959
= 3056 1
* 421 17
* 2247 122
= 3070 1
* 423 17
* 1487 122
= 3073 1
* 17 419
* 1 3075
+ 3076 811
* 736 158
+ 580 3078
= 1 3079
= 3079 1
+ 811 3076
+ 2590 1
+ 1 2590
= 3083 3084
spec 15 811 959
spec 3085 3076 3086
+ 811 3064
+ 2590 3078
= 3089 3083
= 3078 1
* 1 17
* 419 3092
* 5 122
* 736 3094
= 3095 1
* 1 766
* 5 765
= 3098 59
spec 2299 17 2300
refl 3097
law 3101
subst 3099 766 3075 3100 3102
* 2253 17
* 2259 1
* 5 973
= 3105 3106
spec 86 1 959
spec 85 419 3108
spec 3107 17 3109
* 422 17
* 768 122
= 3112 2905
refl 3111
law 3114
subst 3113 422 2253 2301 3115
= 1 3112
* 768 1
* 736 59
= 3118 3119
* 746 1
* 730 59
= 3121 3122
all 3123
spec 86 419 959
spec 3124 1 3125
spec 3120 17 3126
subst 3117 3111 3093 3127 3115
subst 3096 3111 3104 3116 3128
subst 3096 3104 3097 3110 3129
subst 3096 3097 3076 3103 3130
= 3078 973
= 302 2905
spec 66 17 959
spec 3133 1 3134
refl 3064
law 3136
subst 3132 70 3092 3135 3137
subst 3091 3093 3076 3131 3138
refl 3088
law 3140
subst 3090 3064 3076 3139 3141
+ 1 3078
= 3079 3143
* 1 137
= 455 3145
spec 66 122 959
spec 3146 17 3147
refl 3065
law 3149
subst 3144 522 811 3148 3150
subst 3081 3088 3082 3142 3151
subst 3081 3082 3077 3087 3152
subst 3080 3065 3077 3153 3150
* 2262 17
+ 2259 137
* 3156 122
= 3157 1
+ 3104 522
* 2259 122
+ 3160 580
= 3161 1
+ 3076 522
* 122 736
* 5 3164
+ 3165 580
+ 3165 1
= 3166 3167
refl 3163
law 3169
subst 3168 522 811 3148 3170
+ 1 580
= 3161 3172
= 3160 1
subst 3174 3097 3076 3103 3110
refl 3159
law 3176
subst 3173 3104 3076 3175 3177
subst 3162 3163 3077 3171 3178
* 3156 1
+ 3105 455
= 3180 3181
+ 2894 5
* 3183 1
+ 2895 59
= 3184 3185
all 3186
spec 80 2253 959
spec 3187 122 3188
spec 3182 17 3189
subst 3158 3159 3077 3179 3190
= 3073 2905
refl 3072
law 3193
subst 3192 423 2262 2313 3194
subst 3074 3155 3077 3191 3195
subst 3074 3077 3065 3154 3196
= 3070 2905
refl 3069
law 3199
subst 3198 421 423 959 3200
subst 3071 3072 3065 3197 3201
* 5 3075
+ 3203 809
= 1 3070
* 2327 17
+ 2329 419
* 3207 122
= 3208 1
* 2324 17
+ 3210 156
* 2329 122
+ 3212 743
= 3213 1
+ 3203 156
* 17 3164
+ 3216 743
+ 3216 1
= 3217 3218
= 422 2253
spec 66 137 959
spec 3220 17 3221
refl 3215
law 3223
subst 3219 156 809 3222 3224
= 3213 744
= 3212 1
* 5 766
* 17 765
= 3229 70
refl 3228
law 3231
subst 3230 766 3075 3100 3232
* 2329 1
* 17 973
= 3234 3235
spec 2901 419 2902
spec 3236 17 3237
subst 3227 3228 3203 3233 3238
refl 3211
law 3240
subst 3226 3210 3203 3239 3241
subst 3214 3215 3204 3225 3242
* 3207 1
+ 3234 422
= 3244 3245
* 122 730
+ 3247 5
* 3248 1
* 3247 1
+ 3250 59
= 3249 3251
all 3252
spec 80 2324 959
spec 3253 137 3254
spec 3246 17 3255
subst 3209 3211 3204 3243 3256
subst 3198 421 2327 2347 3200
subst 3071 3206 3204 3257 3258
subst 3205 3069 3204 3259 3200
+ 809 3203
* 122 419
+ 3262 1
+ 1 3262
= 3263 3264
spec 15 809 959
spec 3265 3203 3266
+ 809 3062
+ 3262 3055
= 3269 3263
= 3055 1
* 419 2571
* 736 811
= 3273 1
* 420 17
* 839 122
= 3276 2905
refl 3275
law 3278
subst 3277 420 2324 2343 3279
= 1 3276
* 839 1
* 736 70
= 3282 3283
spec 3124 5 3125
spec 3284 17 3285
subst 3281 3275 3272 3286 3279
subst 3274 3275 3210 3280 3287
subst 3274 3210 3228 3238 3288
subst 3274 3228 3203 3233 3289
= 3055 973
spec 3133 5 3134
refl 3062
law 3293
subst 3291 69 2571 3292 3294
subst 3271 3272 3203 3290 3295
refl 3268
law 3297
subst 3270 3062 3203 3296 3298
+ 1 3055
= 3056 3300
refl 3063
law 3302
subst 3301 156 809 3222 3303
subst 3068 3268 3261 3299 3304
subst 3068 3261 3204 3267 3305
subst 3068 3204 3069 3260 3306
subst 3068 3069 3065 3202 3307
mp 3066 3067 3308
intro 3309
mp 3060 3061 3310
intro 3311
mp 3054 959 3312
intro 3313
gen 3314
mp 426 959 3315
intro 3316
dne 3317
mp 3045 959 3318
intro 3319
gen 3320
mp 429 959 3321
intro 3322
dne 3323
intro 3324
gen 3325
gen 3326
gen 3327
gen 3328
mp 838 3036 3329
intro 3330
+ 3262 768
+ 2590 973
= 3332 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
* 137 736
+ 3341 746
+ 2657 1074
= 3342 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
= 3269 3333
imp 3351 89
all 3352
imp 3353 89
spec 3348 69 959
= 3268 3088
spec 3352 70 959
= 3269 1
* 17 421
* 122 2247
= 3360 1
* 17 423
* 122 1487
= 3363 1
= 1 3089
= 3089 1
subst 3366 3082 3077 3087 3142
subst 3365 3088 3077 3367 3141
* 17 2262
* 122 3156
= 3370 1
* 17 2253
+ 3372 811
* 122 2259
+ 3374 2590
= 3375 3084
= 3374 1
* 3092 419
* 3094 1
* 5 302
= 3379 3380
spec 85 17 3108
spec 3381 419 3382
* 70 419
* 158 736
= 3385 2298
refl 3384
law 3387
subst 3386 70 3092 3135 3388
= 1 3385
* 453 1
* 137 59
= 3391 3392
all 3393
spec 86 17 959
spec 3394 1 3395
spec 2900 419 3396
subst 3390 3384 3372 3397 3388
subst 3377 3384 3378 3389 3398
subst 3377 3378 3076 3383 3399
refl 3373
law 3401
subst 3376 3372 3076 3400 3402
* 122 2264
+ 3374 302
= 3404 3405
* 137 8
+ 453 455
= 3407 3408
all 3409
spec 74 17 959
spec 3410 2253 3411
spec 3406 122 3412
subst 3371 3373 3077 3403 3413
= 3363 302
refl 3362
law 3416
subst 3415 423 2262 2313 3417
subst 3364 3369 3077 3414 3418
subst 3364 3077 3088 3368 3419
= 3360 302
refl 3359
law 3422
subst 3421 421 423 959 3423
subst 3361 3362 3088 3420 3424
= 1 3360
* 17 2327
* 122 3207
= 3428 1
* 17 2324
+ 3430 809
* 122 2329
+ 3432 3262
= 3433 3264
= 3432 1
* 2571 419
* 811 1
* 17 302
= 3437 3438
spec 2901 17 2902
spec 3439 419 3440
* 69 419
* 522 736
= 3443 2298
refl 3442
law 3445
subst 3444 69 2571 3292 3446
= 1 3443
* 522 1
* 122 70
= 3449 3450
spec 3394 5 3395
spec 3451 419 3452
subst 3448 3442 3430 3453 3446
subst 3435 3442 3436 3447 3454
subst 3435 3436 3203 3441 3455
refl 3431
law 3457
subst 3434 3430 3203 3456 3458
* 122 2330
+ 3432 302
= 3460 3461
spec 3410 2324 3411
spec 3462 137 3463
subst 3429 3431 3204 3459 3464
subst 3421 421 2327 2347 3423
subst 3361 3427 3204 3465 3466
subst 3426 3359 3204 3467 3423
subst 3358 3261 3204 3267 3299
subst 3358 3204 3359 3468 3469
subst 3358 3359 3088 3425 3470
mp 3356 3357 3471
intro 3472
mp 3354 3355 3473
intro 3474
mp 3350 959 3475
intro 3476
gen 3477
mp 426 959 3478
intro 3479
dne 3480
mp 3340 959 3481
intro 3482
gen 3483
mp 429 959 3484
intro 3485
dne 3486
intro 3487
gen 3488
gen 3489
gen 3490
gen 3491
mp 824 3331 3492
intro 3493
+ 741 839
+ 746 973
+ 3496 137
= 3495 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 663 3510
imp 989 359
all 3512
imp 3513 89
imp 235 3514
imp 3515 89
imp 3516 89
imp 493 3517
imp 3518 89
+ 2934 766
+ 2607 422
+ 3521 137
= 3520 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3519 3535
all 3536
spec 791 17 959
spec 3537 5 3538
spec 3511 1 3539
mp 367 3540 959
= 840 1696
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2490 89
= 2517 2936
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 2608 2946
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 736 203
imp 3573 89
all 3574
spec 251 419 959
mp 968 3576 959
* 2685 17
+ 3578 2687
+ 727 2689
= 3579 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
+ 736 809
* 1244 3591
+ 3592 2607
= 3593 2946
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
+ 137 3092
spec 3588 3601 959
+ 419 3094
* 727 3603
* 730 137
+ 3604 3605
= 3606 2936
imp 3607 89
all 3608
imp 3609 89
spec 3598 122 959
* 730 3601
+ 3612 765
+ 1101 5
* 736 3614
+ 419 3615
= 3613 3616
spec 3608 3614 959
= 3606 1
+ 3605 765
* 1074 17
+ 3620 3621
+ 728 3605
* 2607 122
+ 3623 3624
= 3625 1
+ 2467 419
+ 3627 3621
+ 2934 3092
+ 3629 736
+ 3630 3624
+ 2934 17
* 1 3632
+ 736 3633
= 3631 3634
= 1 730
refl 736
law 3637
subst 3636 736 203 959 3638
* 6 17
+ 2934 3640
+ 3641 736
+ 3642 3624
= 3643 1
* 1 2894
+ 2894 419
+ 5 3646
+ 3645 3647
+ 64 3648
* 203 3614
+ 419 3650
* 6 3632
+ 736 3652
= 1 3653
= 3653 1
+ 5 2894
+ 3645 3656
+ 64 3657
+ 419 3658
* 122 727
* 5 3660
+ 17 3660
+ 3661 3662
+ 2571 3663
+ 736 3664
= 3665 1
+ 419 3657
+ 64 3667
+ 736 3663
+ 2571 3669
+ 2571 1
= 3670 3671
= 3669 1
+ 419 3656
+ 3645 3674
+ 736 3662
+ 3661 3676
+ 3661 1
= 3677 3678
= 3676 1
+ 419 2894
+ 5 3681
+ 736 3660
+ 17 3683
= 3684 25
+ 1 736
= 1909 3686
spec 15 419 959
spec 3687 2894 3688
refl 3682
law 3690
subst 3685 3681 3646 3689 3691
+ 736 25
+ 17 1909
= 3693 3694
+ 730 8
+ 730 1
+ 5 3697
= 3696 3698
all 3699
spec 34 419 959
spec 3700 5 3701
spec 3695 2894 3702
subst 3680 3682 3647 3692 3703
refl 3675
law 3705
subst 3679 3674 3647 3704 3706
+ 736 3678
+ 3661 1909
= 3708 3709
spec 3700 3645 3701
spec 3710 3656 3711
subst 3673 3675 3648 3707 3712
refl 3668
law 3714
subst 3672 3667 3648 3713 3715
+ 736 3671
+ 2571 1909
= 3717 3718
spec 3700 64 3701
spec 3719 3657 3720
subst 3666 3668 3649 3716 3721
= 3653 1909
= 3652 1
* 246 3656
+ 51 5
* 3726 3662
= 3727 1
+ 64 3645
+ 3656 3729
+ 2571 3661
+ 3662 3731
= 3732 1
+ 3645 2894
+ 64 3734
+ 5 3735
+ 3661 3660
+ 2571 3737
+ 17 3738
= 3739 1
+ 5 3734
+ 64 3741
+ 17 3737
+ 2571 3743
= 3744 3671
+ 17 3678
+ 3661 25
= 3746 3747
+ 122 8
+ 5 123
= 3749 3750
all 3751
spec 34 5 959
spec 3752 3645 3753
spec 3748 2894 3754
refl 3742
law 3756
subst 3745 3741 3657 3755 3757
+ 17 3671
+ 2571 25
= 3759 3760
spec 3752 64 3753
spec 3761 3734 3762
subst 3740 3742 3658 3758 3763
+ 2894 3729
+ 5 3765
+ 3660 3731
+ 17 3767
= 3768 25
= 3767 1
+ 2894 3645
+ 64 3771
+ 3660 3661
+ 2571 3773
= 3774 3671
+ 3660 1
+ 1 3660
= 3776 3777
spec 15 2894 959
spec 3778 3645 3779
refl 3772
law 3781
subst 3775 3771 3734 3780 3782
+ 3660 3671
+ 2571 3776
= 3784 3785
* 137 1244
+ 3787 8
+ 3787 1
+ 5 3789
= 3788 3790
all 3791
spec 34 2894 959
spec 3792 64 3793
spec 3786 3645 3794
subst 3770 3772 3735 3783 3795
refl 3766
law 3797
subst 3769 3765 3735 3796 3798
+ 3662 1
+ 17 3776
= 3800 3801
= 169 3749
all 3803
spec 23 5 959
spec 3804 2894 3805
spec 3802 3729 3806
subst 3733 3766 3736 3799 3807
subst 3733 3736 3658 3764 3808
* 51 3656
* 1 3656
+ 3810 3811
* 51 3662
* 5 3662
+ 3813 3814
= 3815 1
+ 3656 3811
+ 3662 3814
= 3818 3800
* 5 25
+ 2571 59
= 3820 3821
spec 74 1 959
spec 73 5 3823
spec 3822 2894 3824
refl 3817
law 3826
subst 3819 3811 3729 3825 3827
+ 1 3814
= 3815 3829
= 3813 1
* 51 5
* 51 2894
+ 3832 3833
* 51 17
* 51 3660
+ 3835 3836
= 3837 1
+ 5 3833
+ 17 3836
= 3840 25
spec 56 2894 959
refl 3839
law 3843
subst 3841 3833 2894 3842 3844
+ 1 3836
= 3837 3846
spec 56 5 959
refl 3834
law 3849
subst 3847 3832 5 3848 3850
subst 3838 3839 3656 3845 3851
* 51 25
+ 3835 55
= 3853 3854
* 51 8
+ 3832 55
= 3856 3857
all 3858
spec 74 51 959
spec 3859 5 3860
spec 3855 2894 3861
subst 3831 3834 3656 3852 3862
refl 3812
law 3864
subst 3830 3810 3656 3863 3865
subst 3816 3817 3730 3828 3866
* 3726 1
+ 55 59
= 3868 3869
all 3870
spec 80 51 959
spec 3871 1 3872
spec 3870 3656 3873
subst 3728 3812 3730 3867 3874
subst 3728 3730 3658 3809 3875
* 246 3614
* 3726 3632
= 3878 3868
= 3632 1
spec 3778 5 3779
= 3632 42
* 1 727
= 734 3883
spec 66 730 959
spec 3884 17 3885
refl 3614
law 3887
subst 3882 1101 2894 3886 3888
subst 3880 3183 3656 3881 3889
refl 3877
law 3891
subst 3879 3614 3656 3890 3892
= 3652 3633
= 6 1
+ 1 51
spec 15 1 959
spec 14 51 3897
+ 5 51
= 1 3899
= 3899 1
+ 1 0
s 3902
s 2148
= 3904 203
add0 1
law 3906
refl 3903
law 3908
subst 3905 3902 1 3907 3909
addS 1 0
law 3911
subst 3901 3903 203 3910 3912
refl 3896
law 3914
subst 3900 3896 203 3913 3915
subst 3895 3896 246 3898 3916
refl 3650
law 3918
subst 3894 203 246 3917 3919
subst 3724 3877 3725 3893 3920
subst 3724 3725 3658 3876 3921
refl 3651
law 3923
subst 3723 3650 3658 3922 3924
subst 3655 3659 3649 3722 3925
subst 3654 3651 3649 3926 3924
+ 64 3647
+ 3928 3645
+ 3660 736
+ 17 3930
+ 2571 3931
+ 3932 3661
= 3933 1
+ 3647 3645
+ 64 3935
+ 3931 3661
+ 2571 3937
= 3938 3671
= 3937 1
+ 3645 3646
+ 5 3941
spec 3748 3646 3754
+ 3646 3645
+ 5 3944
+ 3930 3661
+ 17 3946
= 3947 25
= 3946 1
+ 3645 419
+ 2894 3950
+ 3660 3678
+ 3661 3776
= 3952 3953
spec 3792 3645 3793
spec 3954 419 3955
+ 419 3645
+ 2894 3957
+ 736 3661
+ 3660 3959
= 3960 3776
spec 3687 3645 3688
refl 3958
law 3963
subst 3961 3957 3950 3962 3964
+ 3930 1
+ 3660 1909
= 3966 3967
+ 3787 5
+ 3969 1
= 3970 3788
all 3971
spec 23 2894 959
spec 3972 419 3973
spec 3968 3645 3974
subst 3949 3958 3951 3965 3975
subst 3949 3951 3941 3956 3976
refl 3945
law 3978
subst 3948 3944 3941 3977 3979
+ 3931 1
+ 17 3966
= 3981 3982
spec 3804 3646 3805
spec 3983 3645 3984
subst 3940 3945 3942 3980 3985
subst 3940 3942 3648 3943 3986
refl 3936
law 3988
subst 3939 3935 3648 3987 3989
+ 3932 1
+ 2571 3981
= 3991 3992
+ 811 5
+ 3994 1
+ 811 8
= 3995 3996
all 3997
spec 23 64 959
spec 3998 3647 3999
spec 3993 3645 4000
subst 3934 3936 3649 3990 4001
+ 3928 3621
+ 3932 3624
= 4004 3991
= 3624 1
* 2886 17
* 5 727
* 4008 122
= 4009 1
* 1 1101
* 5 2934
= 4012 59
refl 4011
law 4014
subst 4013 1101 2894 3886 4015
* 4008 1
* 5 734
= 4017 4018
spec 85 730 3108
spec 4019 17 4020
subst 4010 4011 3645 4016 4021
= 3624 2905
spec 3884 1 3885
refl 3621
law 4025
subst 4023 1074 2886 4024 4026
subst 4006 4007 3645 4022 4027
refl 4003
law 4029
subst 4005 3621 3645 4028 4030
+ 1 3624
= 3643 4032
* 203 5
+ 1101 4034
+ 4035 419
= 3642 1
+ 64 3656
+ 4038 419
+ 2571 3662
+ 4040 736
= 4041 1
+ 3656 419
+ 64 4043
+ 3662 736
+ 2571 4045
= 4046 3671
spec 3802 419 3806
refl 4044
law 4049
subst 4047 4043 3647 4048 4050
+ 4040 1
+ 2571 3800
= 4052 4053
spec 3998 3656 3999
spec 4054 419 4055
subst 4042 4044 3928 4051 4056
= 3642 3686
= 3641 1
+ 64 5
+ 2894 4060
+ 2571 17
+ 3660 4062
= 4063 1
+ 64 3183
+ 3660 17
+ 2571 4066
= 4067 3671
refl 4065
law 4069
subst 4068 3183 3656 3881 4070
spec 3786 5 3794
subst 4064 4065 4038 4071 4072
+ 2894 4034
+ 3660 3640
= 4075 3776
= 3640 1
* 246 5
* 3726 17
= 4079 1
+ 5 64
spec 15 5 959
spec 1673 64 4082
+ 3832 64
+ 3835 2571
+ 1 2571
= 4085 4086
refl 4084
law 4088
subst 4087 3832 5 3848 4089
spec 3870 5 3873
subst 4080 4084 4081 4090 4091
subst 4080 4081 4060 4083 4092
= 3640 3092
refl 4034
law 4095
subst 4094 203 246 3917 4096
subst 4077 4078 4060 4093 4097
refl 4074
law 4099
subst 4076 4034 4060 4098 4100
+ 1 3640
= 3641 4102
refl 4035
law 4104
subst 4103 1101 2894 3886 4105
subst 4059 4074 4061 4101 4106
subst 4059 4061 4038 4073 4107
refl 4036
law 4109
subst 4058 4035 4038 4108 4110
subst 4037 4039 3928 4057 4111
+ 4036 3621
refl 4113
law 4114
subst 4033 4036 3928 4112 4115
subst 3644 4003 3929 4031 4116
subst 3644 3929 3649 4002 4117
subst 3644 3649 3651 3927 4118
subst 3635 203 736 3639 4119
= 3625 4032
refl 3622
law 4122
subst 4121 3620 3627 959 4123
subst 3626 3628 3616 4120 4124
* 137 730
+ 3164 4126
+ 3645 4127
= 1 3625
+ 4127 3645
* 419 727
+ 4126 4131
+ 4132 3661
= 4133 1
+ 3645 4126
+ 3164 4135
+ 4126 3678
+ 4126 1
+ 3661 4138
= 4137 4139
+ 4131 8
+ 4131 1
+ 5 4142
= 4141 4143
all 4144
spec 34 3164 959
spec 4145 3645 4146
spec 4140 4126 4147
+ 4126 3645
+ 3164 4149
+ 4131 3661
+ 4126 4151
= 4152 4138
+ 1 4131
= 4142 4154
spec 15 4126 959
spec 4155 3645 4156
refl 4150
law 4158
subst 4153 4149 4135 4157 4159
+ 4132 1
+ 4126 4142
= 4161 4162
+ 4131 5
+ 4164 1
= 4165 4141
all 4166
spec 23 3164 959
spec 4167 4126 4168
spec 4163 3645 4169
subst 4134 4150 4136 4160 4170
subst 4134 4136 4128 4148 4171
+ 4127 3621
+ 4132 3624
= 4174 4161
refl 4173
law 4176
subst 4175 3621 3645 4028 4177
= 3623 1
+ 4126 3164
spec 4155 3164 4156
+ 4126 765
+ 4131 3605
= 4183 4142
spec 2887 122 2888
refl 4182
law 4186
subst 4184 765 3164 4185 4187
+ 1 3605
= 3623 4189
spec 3884 137 3885
refl 3620
law 4192
subst 4190 3605 4126 4191 4193
subst 4179 4182 4180 4188 4194
subst 4179 4180 4127 4181 4195
subst 4121 3620 4127 4196 4123
subst 3626 4173 4130 4178 4197
subst 3626 4130 4128 4172 4198
subst 4129 3622 4128 4199 4123
+ 4135 3164
+ 3661 4131
+ 4202 4126
= 4203 1
+ 3645 4180
+ 4131 4126
+ 3661 4206
= 4207 3678
refl 4205
law 4209
subst 4208 4180 4127 4181 4210
+ 4202 1
+ 3661 4142
= 4212 4213
* 17 3787
+ 4215 5
+ 4216 1
+ 4215 8
= 4217 4218
all 4219
spec 23 3645 959
spec 4220 4126 4221
spec 4214 3164 4222
subst 4204 4205 4128 4211 4223
+ 4135 765
+ 4202 3605
= 4226 4212
refl 4225
law 4228
subst 4227 765 3164 4185 4229
= 3606 4189
= 3604 1
+ 3092 137
* 730 4233
+ 3094 419
* 727 4235
= 4236 1
* 730 3092
+ 4238 3605
* 727 3094
+ 4240 728
= 4241 1
+ 3645 3605
+ 3661 728
= 4244 3678
refl 4243
law 4246
subst 4245 3605 4126 4191 4247
+ 1 728
= 4241 4249
= 4240 1
= 1 3624
* 2687 1
* 1244 59
= 4253 4254
all 4255
spec 86 730 959
spec 4256 1 4257
spec 2917 17 4258
subst 4252 3621 4238 4259 4026
subst 4251 3621 4007 4027 4260
subst 4251 4007 4011 4021 4261
subst 4251 4011 3645 4016 4262
refl 4239
law 4264
subst 4250 4238 3645 4263 4265
subst 4242 4243 4135 4248 4266
+ 3094 1
* 727 4268
+ 4240 734
= 4269 4270
* 1244 8
+ 2687 2689
= 4272 4273
all 4274
spec 74 730 959
spec 4275 3092 4276
spec 4271 137 4277
subst 4237 4239 4135 4267 4278
= 3604 734
spec 2339 3092 2340
refl 3612
law 4282
subst 4280 3601 4233 4281 4283
subst 4232 4234 4135 4279 4284
refl 3613
law 4286
subst 4231 3612 4135 4285 4287
subst 3619 4225 4201 4230 4288
subst 3619 4201 4128 4224 4289
subst 3619 4128 3622 4200 4290
subst 3619 3622 3616 4125 4291
mp 3617 3618 4292
intro 4293
mp 3610 3611 4294
intro 4295
mp 3600 3602 4296
intro 4297
mp 3590 959 4298
intro 4299
gen 4300
mp 3575 3577 4301
intro 4302
dne 4303
mp 3572 959 4304
intro 4305
gen 4306
mp 773 959 4307
intro 4308
dne 4309
mp 3562 959 4310
intro 4311
gen 4312
mp 776 959 4313
intro 4314
dne 4315
mp 3552 959 4316
intro 4317
gen 4318
mp 779 959 4319
intro 4320
dne 4321
mp 3551 959 4322
intro 4323
gen 4324
mp 782 3541 4325
intro 4326
dne 4327
intro 4328
intro 4329
gen 4330
gen 4331
gen 4332
mp 808 3494 4333
intro 4334
imp 1882 3511
imp 1898 3536
all 4337
= 123 736
imp 4339 89
all 4340
imp 4341 89
imp 4342 784
all 4343
all 4344
spec 788 17 959
spec 4345 17 4346
spec 4338 5 4347
spec 4336 1 4348
mp 1878 4349 1928
mp 367 4350 959
intro 4351
gen 4352
gen 4353
gen 4354
mp 792 4335 4355
intro 4356
= 123 553
imp 4358 89
all 4359
imp 4360 89
imp 4361 784
all 4362
all 4363
all 4364
imp 788 4365
all 4366
= 123 0
imp 4368 89
all 4369
imp 4370 89
imp 4371 784
all 4372
all 4373
all 4374
ind 788
* 419 0
+ 4377 156
+ 420 455
+ 4379 122
= 4378 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
spec 781 0 959
* 137 0
* 122 51
+ 4392 4393
+ 453 302
+ 4395 17
= 4394 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
spec 4388 51 959
* 122 0
* 17 51
+ 4405 4406
+ 4405 70
+ 4408 5
= 4407 4409
imp 4410 89
all 4411
imp 4412 89
spec 4401 0 959
* 17 0
* 5 51
+ 4415 4416
* 5 0
+ 4415 4418
+ 4419 1
= 4417 4420
spec 4411 0 959
+ 4405 4415
+ 4423 1
= 4407 4424
= 70 17
imp 4426 89
all 4427
imp 4428 89
imp 354 354
imp 358 4430
all 4431
imp 4432 89
imp 4429 4433
imp 4434 89
imp 4435 89
imp 711 4436
imp 4437 89
imp 989 1025
all 4439
imp 4440 89
imp 707 4441
imp 4442 89
imp 4443 89
imp 1055 4444
imp 4445 89
imp 989 494
all 4447
imp 4448 89
imp 358 4449
imp 4450 89
imp 4451 89
imp 493 4452
imp 4453 89
imp 4454 114
imp 4446 4455
all 4456
= 70 736
imp 4458 89
all 4459
imp 4460 89
imp 993 712
all 4462
imp 4463 89
imp 711 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 993 368
all 4470
imp 4471 89
imp 354 4472
imp 4473 89
imp 4474 89
imp 989 4475
imp 4476 89
imp 4477 114
imp 4469 4478
all 4479
all 4480
spec 725 17 959
spec 4481 5 4482
spec 4457 1 4483
spec 722 5 4484
mp 367 4485 959
= 302 122
imp 4487 89
all 4488
imp 4489 89
imp 358 358
imp 235 4491
all 4492
imp 4493 89
imp 4490 4494
imp 4495 89
imp 4496 89
imp 392 4497
imp 4498 89
spec 230 17 959
mp 4371 4500 959
refl 17
law 4502
subst 296 17 0 4501 4503
spec 244 5 959
subst 4499 0 17 4504 4505
mp 4438 4486 4506
subst 2030 1 5 4507 2032
= 4407 1
+ 4419 5
+ 4423 17
= 1 4511
= 4511 1
+ 0 5
spec 3 5 959
= 4511 42
= 4423 1
+ 0 0
add0 0
law 4519
+ 0 4418
+ 0 4415
= 4522 2
mul0 5
law 4524
refl 4521
law 4526
subst 4523 4418 0 4525 4527
+ 1 4415
= 4423 4529
mul0 17
law 4531
refl 4419
law 4533
subst 4530 4415 0 4532 4534
subst 4517 4521 4518 4528 4535
subst 4517 4518 0 4520 4536
refl 4510
law 4538
subst 4516 4419 0 4537 4539
subst 4513 4514 5 4515 4540
subst 4512 4510 5 4541 4539
+ 0 4416
+ 0 4406
= 4544 2
spec 53 5 959
refl 4543
law 4547
subst 4545 4416 5 4546 4548
+ 1 4406
= 4407 4550
refl 4417
law 4552
subst 4551 4415 0 4532 4553
subst 4509 4543 4514 4549 4554
subst 4509 4514 5 4515 4555
subst 4509 5 4510 4542 4556
subst 4425 5 1 4508 4557
mp 4421 4422 4558
intro 4559
mp 4413 4414 4560
intro 4561
mp 4403 4404 4562
intro 4563
mp 4390 4391 4564
intro 4565
intro 4566
intro 4567
gen 4568
gen 4569
gen 4570
mp 4375 4376 4571
imp 295 89
imp 633 321
+ 455 5
= 4575 122
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 521 4580
imp 4581 89
imp 639 4582
imp 4583 89
imp 4574 4584
imp 4585 89
imp 4586 89
all 4587
imp 949 89
all 4589
imp 4590 89
spec 346 5 959
spec 4591 17 4592
+ 3496 419
= 3495 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 2934 1101
+ 2607 1074
+ 4609 736
= 4608 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 179 419
imp 4624 89
all 4625
imp 4626 89
imp 4627 4577
imp 4628 89
+ 743 732
+ 420 734
+ 4631 736
= 4630 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 989 358
imp 354 4645
all 4646
imp 4647 89
imp 2494 4648
imp 4649 89
imp 4650 89
imp 384 4651
imp 4652 89
= 25 736
imp 4654 89
all 4655
imp 4656 89
= 123 730
imp 4658 89
all 4659
imp 4660 89
imp 358 994
all 4662
imp 4663 89
imp 989 4664
imp 4665 89
imp 4666 89
imp 354 4667
imp 4668 89
+ 765 2538
+ 768 2689
+ 4671 137
= 4670 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4669 4685
imp 4661 4686
= 138 727
imp 4688 89
all 4689
imp 4690 89
imp 493 359
all 4692
imp 4693 89
imp 235 4694
imp 4695 89
imp 4696 89
imp 358 4697
imp 4698 89
+ 741 766
+ 746 422
+ 4701 137
= 4700 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4699 4715
imp 4691 4716
all 4717
= 123 1244
imp 4719 89
all 4720
imp 4721 89
imp 4722 784
all 4723
all 4724
spec 4725 5 959
spec 4718 137 4726
spec 4687 17 4727
s 736
= 179 4729
imp 4730 89
all 4731
imp 4732 89
= 575 6
imp 4734 89
all 4735
imp 4736 89
imp 4737 131
spec 349 5 959
spec 4738 419 4739
= 1883 4729
imp 4741 89
all 4742
imp 4743 89
= 575 736
imp 4745 89
all 4746
imp 4747 89
= 1909 5
imp 4749 89
all 4750
imp 4751 89
imp 4752 1659
imp 4748 4753
spec 1668 137 1669
spec 4754 555 4755
mp 4627 4756 959
mp 4744 4757 959
mp 4733 4740 4758
mp 4657 4728 4759
imp 493 4645
all 4761
imp 4762 89
imp 2494 4763
imp 4764 89
imp 4765 89
imp 2498 4766
imp 4767 89
= 1954 1035
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
+ 137 1074
= 2406 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 1002 4669
imp 4783 4784
+ 730 2607
+ 122 734
= 4786 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 354 1178
all 4795
imp 4796 89
imp 993 4797
imp 4798 89
imp 4799 89
imp 235 4800
imp 4801 89
imp 1186 4802
imp 4794 4803
all 4804
imp 358 1258
all 4806
imp 4807 89
imp 1177 4808
imp 4809 89
imp 4810 89
imp 354 4811
imp 4812 89
imp 354 1258
all 4814
imp 4815 89
imp 1177 4816
imp 4817 89
imp 4818 89
imp 235 4819
imp 4820 89
imp 4813 4821
imp 2789 4822
all 4823
all 4824
spec 515 137 959
spec 4825 122 4826
spec 4805 5 4827
spec 4785 17 4828
= 1495 2481
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
+ 17 1074
= 2124 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
= 2753 4776
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4844 4851
= 2762 2668
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
= 2829 4787
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4859 4866
all 4867
spec 475 137 959
spec 4868 5 4869
spec 4852 122 4870
= 137 0
= 5 122
imp 4872 4873
+ 422 17
= 4875 137
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4627 4880
imp 4881 89
imp 1068 4882
imp 4883 89
imp 4874 4884
imp 4885 89
imp 962 1315
= 2574 419
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 1072 4892
imp 4893 89
imp 968 4894
imp 4895 89
imp 4887 4896
imp 4897 89
= 2753 2936
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4898 4905
spec 1560 137 1561
spec 4906 5 4907
mp 4886 4908 959
mp 4836 4871 4909
mp 4775 4829 4910
imp 2516 1002
imp 2537 4802
all 4913
spec 379 137 959
spec 4914 122 4915
spec 4912 17 4916
mp 2507 4917 959
mp 4768 4911 4918
mp 4653 4760 4919
+ 2655 732
+ 2687 734
+ 4922 730
= 4921 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
* 2685 122
+ 4937 2538
+ 2718 2689
+ 4939 727
= 4938 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
v n11
* 4954 122
+ 4955 3578
* 4954 5
+ 4957 2720
+ 4958 1244
= 4956 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
v n12
* 4973 122
* 4954 17
+ 4974 4975
* 4973 5
* 4954 1
+ 4977 4978
+ 4979 2685
= 4976 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
+ 419 3605
* 4954 4994
+ 4995 3578
= 4996 4959
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
spec 4991 464 959
+ 137 765
* 2685 5008
* 1244 419
+ 5009 5010
= 5011 4940
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
spec 5004 122 959
+ 122 766
* 1244 5020
* 727 137
+ 5021 5022
+ 5 3046
* 1244 5024
+ 5025 734
+ 5026 730
= 5023 5027
imp 5028 89
all 5029
imp 5030 89
spec 5016 3172 959
* 727 464
+ 5033 741
* 727 3172
+ 5035 746
+ 5036 736
= 5034 5037
spec 5029 5 959
+ 5022 419
= 5040 730
+ 5010 736
= 5042 727
+ 1303 2655
+ 839 2689
+ 5045 730
= 5044 5046
+ 1 3046
* 1244 5048
+ 5049 732
+ 5050 730
= 5023 5051
imp 5047 5052
imp 5043 5053
* 2685 736
+ 5055 730
= 5056 1244
+ 1330 2686
+ 746 2720
+ 5059 727
= 5058 5060
* 2685 1487
+ 5062 5010
* 736 419
+ 1 5064
* 2685 5065
+ 5066 2687
+ 5067 727
= 5063 5068
imp 5061 5069
imp 5057 5070
all 5071
* 4954 730
+ 5073 727
= 5074 2685
+ 1363 4975
+ 2607 4978
+ 5077 1244
= 5076 5078
* 4954 2753
+ 5080 5055
* 730 736
+ 1 5082
* 4954 5083
+ 5084 2718
+ 5085 1244
= 5081 5086
imp 5079 5087
imp 5075 5088
all 5089
all 5090
* 4973 727
+ 5092 1244
= 5093 4954
* 4973 17
+ 2655 5095
* 4973 1
+ 2687 5097
+ 5098 2685
= 5096 5099
* 4973 2829
+ 5101 4955
+ 1 2934
* 4973 5103
+ 5104 4957
+ 5105 2685
= 5102 5106
imp 5100 5107
imp 5094 5108
all 5109
all 5110
all 5111
v n13
* 5113 1244
+ 5114 137
= 5115 4973
* 5113 17
+ 580 5117
* 5113 1
+ 453 5119
+ 5120 4954
= 5118 5121
+ 17 2687
* 5113 5123
+ 5124 4974
+ 1 2655
* 5113 5126
+ 5127 4977
+ 5128 4954
= 5125 5129
imp 5122 5130
imp 5116 5131
all 5132
all 5133
all 5134
all 5135
v n14
* 5137 419
+ 5138 137
= 5139 5113
* 5137 17
+ 580 5141
* 5137 1
+ 453 5143
+ 5144 4973
= 5142 5145
* 5137 739
* 5113 122
+ 5147 5148
* 5137 744
* 5113 5
+ 5150 5151
+ 5152 4973
= 5149 5153
imp 5146 5154
imp 5140 5155
all 5156
all 5157
all 5158
all 5159
all 5160
v n15
* 5162 419
+ 5163 137
= 5164 5137
* 5162 17
+ 580 5166
* 5162 1
+ 453 5168
+ 5169 736
= 5167 5170
* 5162 739
* 5137 122
+ 5172 5173
* 5162 744
* 5137 5
+ 5175 5176
+ 5177 736
= 5174 5178
imp 5171 5179
imp 5165 5180
all 5181
all 5182
all 5183
all 5184
all 5185
all 5186
v n16
* 5188 419
+ 5189 137
= 5190 730
* 5188 17
+ 580 5192
* 5188 1
+ 453 5194
+ 5195 736
= 5193 5196
* 5188 739
+ 5198 741
* 5188 744
+ 5200 746
+ 5201 736
= 5199 5202
imp 5197 5203
imp 5191 5204
all 5205
all 5206
all 5207
all 5208
all 5209
all 5210
all 5211
spec 759 727 959
spec 5212 730 5213
spec 5187 736 5214
spec 5161 137 5215
spec 5136 419 5216
spec 5112 122 5217
spec 5091 17 5218
spec 5072 5 5219
spec 5054 1 5220
mp 5041 5221 959
mp 4633 5222 959
mp 5038 5039 5223
intro 5224
mp 5031 5032 5225
intro 5226
mp 5018 5019 5227
intro 5228
mp 5006 5007 5229
intro 5230
mp 4993 959 5231
intro 5232
gen 5233
mp 4635 959 5234
intro 5235
dne 5236
mp 4972 959 5237
intro 5238
gen 5239
mp 4638 959 5240
intro 5241
dne 5242
mp 4953 959 5243
intro 5244
gen 5245
mp 4641 959 5246
intro 5247
dne 5248
mp 4936 959 5249
intro 5250
gen 5251
mp 4644 4920 5252
intro 5253
dne 5254
intro 5255
mp 4627 959 959
mp 4576 5257 959
intro 5258
mp 4629 5256 5259
mp 4623 959 5260
intro 5261
gen 5262
mp 4578 959 5263
intro 5264
dne 5265
intro 5266
mp 4579 959 959
intro 5268
intro 5269
mp 4581 959 5270
intro 5271
dne 5272
mp 4579 5267 5273
intro 5274
mp 4581 959 1419
intro 5276
dne 5277
mp 521 5275 5278
intro 5279
mp 4583 959 959
intro 5281
intro 5282
mp 4585 959 5283
intro 5284
dne 5285
= 0 122
imp 5287 89
= 2 137
imp 5289 89
all 5290
imp 5291 89
= 0 1
imp 5293 89
imp 5294 250
imp 107 5295
spec 220 0 959
spec 5296 122 5297
spec 107 122 959
mp 5292 5298 5299
refl 0
law 5301
subst 201 0 122 959 5302
mp 633 959 5303
intro 5304
mp 5288 5300 5305
mp 639 5286 5306
mp 4582 5280 5307
mp 4607 959 5308
intro 5309
gen 5310
mp 4588 4593 5311
intro 5312
dne 5313
mp 783 959 5314
intro 5315
subst 296 17 0 959 4503
subst 4499 0 17 5317 4505
mp 4438 4486 5318
subst 2030 1 5 5319 2032
subst 4425 5 1 5320 4557
mp 4421 4422 5321
intro 5322
mp 4413 4414 5323
intro 5324
mp 4403 4404 5325
intro 5326
mp 4390 4391 5327
intro 5328
mp 783 959 5329
intro 5330
mp 4573 5316 5331
intro 5332
dne 5333
intro 5334
intro 5335
gen 5336
gen 5337
gen 5338
intro 5339
gen 5340
mp 4367 4572 5341
mp 789 4357 5342
intro 5343
+ 122 839
* 1244 5345
+ 5346 3145
+ 5 1303
* 1244 5348
+ 5349 3092
+ 5350 730
= 5347 5351
= 1 727
* 1244 736
+ 5354 419
= 1 5355
refl 729
law 5357
subst 5356 729 730 959 5358
refl 730
law 5360
subst 5353 730 729 5359 5361
* 5355 137
+ 5346 5363
= 5364 1
* 728 145
+ 733 5366
* 729 5
+ 745 5368
+ 5369 736
+ 3046 2655
* 5354 143
+ 5371 5372
= 5373 1
+ 737 5366
+ 766 2687
+ 5376 730
+ 5377 5372
= 5378 1
* 5 137
* 5 4131
* 122 4131
+ 5382 736
+ 5381 5383
+ 5380 5384
+ 3883 5385
* 5355 17
+ 5349 5387
+ 5388 730
= 1 5389
= 5389 1
+ 5381 5382
+ 5380 5392
+ 3883 5393
+ 5394 736
* 5 1244
* 736 1244
* 17 5397
* 137 5397
+ 5398 5399
+ 3075 5400
+ 5396 5401
+ 5402 730
= 5403 1
+ 5393 736
+ 3883 5405
+ 5401 730
+ 5396 5407
+ 5396 1
= 5408 5409
= 5407 1
+ 5392 736
+ 5380 5412
+ 5400 730
+ 3075 5414
+ 3075 1
= 5415 5416
+ 5400 1
+ 5399 1
+ 5398 5419
= 5418 5420
* 730 2685
* 122 5422
+ 5423 5
+ 5424 1
+ 5423 8
= 5425 5426
all 5427
spec 23 5381 959
spec 5428 5382 5429
spec 5421 736 5430
refl 5413
law 5432
subst 5417 5412 5384 5431 5433
+ 5401 1
+ 3075 5418
= 5435 5436
+ 3164 5
+ 5438 1
+ 3164 8
= 5439 5440
all 5441
spec 23 5380 959
spec 5442 5392 5443
spec 5437 736 5444
subst 5411 5413 5385 5434 5445
refl 5406
law 5447
subst 5410 5405 5385 5446 5448
+ 5402 1
+ 5396 5435
= 5450 5451
* 17 2685
+ 5453 5
+ 5454 1
+ 5453 8
= 5455 5456
all 5457
spec 23 3883 959
spec 5458 5393 5459
spec 5452 736 5460
subst 5404 5406 5386 5449 5461
+ 1 730
= 5389 5463
= 5388 1
+ 3883 5382
+ 5380 5381
+ 5466 5467
+ 5396 5399
+ 3075 5398
+ 5469 5470
= 5471 1
+ 5382 5467
+ 3883 5473
+ 5399 5470
+ 5396 5475
= 5476 5409
= 5475 1
+ 5382 5381
+ 5380 5479
+ 5399 5398
+ 3075 5481
= 5482 5416
+ 1 5399
= 5419 5484
spec 15 5382 959
spec 5485 5381 5486
refl 5480
law 5488
subst 5483 5479 5392 5487 5489
+ 5399 5416
+ 3075 5419
= 5491 5492
* 419 5422
+ 5494 8
+ 5494 1
+ 5 5496
= 5495 5497
all 5498
spec 34 5382 959
spec 5499 5380 5500
spec 5493 5381 5501
subst 5478 5480 5393 5490 5502
refl 5474
law 5504
subst 5477 5473 5393 5503 5505
+ 5469 1
+ 5396 5419
= 5507 5508
spec 5458 5382 5459
spec 5509 5467 5510
subst 5472 5474 5394 5506 5511
+ 5466 5368
+ 5469 5387
= 5514 5507
= 5387 1
+ 137 4131
* 5517 5
+ 419 5397
* 5519 17
= 5520 1
* 4131 5
+ 453 5522
* 5397 17
+ 766 5524
= 5525 1
+ 5380 5522
+ 3075 5524
= 5528 5416
= 5524 1
* 419 4008
* 17 1244
* 736 5532
= 5533 1
* 2324 727
spec 3236 727 3237
* 420 727
* 839 1244
* 1 1244
= 5538 5539
refl 5537
law 5541
subst 5540 420 2324 2343 5542
= 1 5538
spec 3284 727 3285
subst 5544 5537 5531 5545 5542
subst 5534 5537 5535 5543 5546
subst 5534 5535 5381 5536 5547
* 419 2607
* 736 2538
= 5550 973
= 2689 5539
spec 66 727 959
spec 5552 5 5553
refl 5549
law 5555
subst 5551 2607 4008 5554 5556
* 5397 1
* 736 2689
= 5558 5559
spec 3124 727 3125
spec 5560 5 5561
subst 5530 5549 5531 5557 5562
subst 5530 5531 5381 5548 5563
refl 5527
law 5565
subst 5529 5522 5381 5564 5566
+ 1 5524
= 5525 5568
spec 3220 5 3221
refl 5523
law 5571
subst 5569 453 5380 5570 5572
subst 5526 5527 5467 5567 5573
* 5519 1
+ 422 5558
= 5575 5576
+ 736 5
* 5578 1
+ 973 59
= 5579 5580
all 5581
spec 80 137 959
spec 5582 4131 5583
spec 5577 5 5584
subst 5521 5523 5467 5574 5585
= 5387 3092
= 5355 1
+ 4131 137
+ 5397 1
+ 1 5397
= 5590 5591
spec 15 4131 959
spec 5592 137 5593
= 5355 2338
spec 5552 419 5553
subst 5595 728 4131 5596 5358
subst 5588 5589 5517 5594 5597
refl 5368
law 5599
subst 5587 729 5517 5598 5600
subst 5516 5518 5467 5586 5601
refl 5513
law 5603
subst 5515 5368 5467 5602 5604
+ 1 5387
= 5388 5606
= 5349 1
* 727 3264
+ 5 3341
* 1244 5610
= 5611 1
* 727 3262
+ 734 5613
* 1244 3341
+ 2687 5615
= 5616 1
+ 3883 5613
+ 5396 5615
= 5619 5409
= 5615 1
* 122 728
* 137 5354
= 5623 455
refl 5622
law 5625
subst 5624 728 4131 5596 5626
* 3660 419
* 3787 1
* 137 2689
= 5629 5630
* 420 1
* 419 59
= 5632 5633
all 5634
spec 86 122 959
spec 5635 727 5636
spec 5631 419 5637
* 2934 419
* 2944 736
= 5640 2298
spec 5552 122 5553
refl 5639
law 5643
subst 5641 2934 3660 5642 5644
= 1 5640
* 2944 1
* 1244 455
= 5647 5648
* 2718 1
* 2685 59
= 5650 5651
all 5652
spec 86 727 959
spec 5653 122 5654
spec 5649 419 5655
subst 5646 5639 5613 5656 5644
subst 5621 5639 5628 5645 5657
subst 5621 5628 5622 5638 5658
subst 5621 5622 5382 5627 5659
refl 5618
law 5661
subst 5620 5613 5382 5660 5662
+ 1 5615
= 5616 5664
spec 5552 1 5553
refl 5614
law 5667
subst 5665 734 3883 5666 5668
subst 5617 5618 5466 5663 5669
* 2685 8
+ 2718 2720
= 5671 5672
all 5673
spec 74 727 959
spec 5674 1 5675
spec 4274 3262 5676
subst 5612 5614 5466 5670 5677
= 5349 2689
= 5348 8
spec 2299 122 2300
refl 744
law 5682
subst 5680 743 3262 5681 5683
refl 745
law 5685
subst 5679 744 3264 5684 5686
subst 5608 5609 5466 5678 5687
refl 5369
law 5689
subst 5607 745 5466 5688 5690
subst 5465 5513 5468 5605 5691
subst 5465 5468 5394 5512 5692
refl 5370
law 5694
subst 5464 5369 5394 5693 5695
subst 5391 5395 5386 5462 5696
subst 5390 5370 5386 5697 5695
+ 5380 736
+ 3883 5699
+ 5700 5392
+ 3075 730
+ 5396 5702
+ 5703 5400
= 5704 1
+ 5699 5392
+ 3883 5706
+ 5702 5400
+ 5396 5708
= 5709 5409
= 5708 1
+ 736 5392
+ 5380 5712
+ 730 5400
+ 3075 5714
= 5715 5416
= 5714 1
+ 736 5382
+ 5381 5718
+ 730 5399
+ 5398 5720
+ 5398 1
= 5721 5722
= 3697 5463
spec 15 736 959
spec 5724 5382 5725
refl 5719
law 5727
subst 5723 5718 5383 5726 5728
+ 730 5722
+ 5398 3697
= 5730 5731
+ 727 8
+ 727 1
+ 5 5734
= 5733 5735
all 5736
spec 34 736 959
spec 5737 5381 5738
spec 5732 5382 5739
subst 5717 5719 5384 5729 5740
refl 5713
law 5742
subst 5716 5712 5384 5741 5743
+ 5702 1
+ 3075 3697
= 5745 5746
spec 5442 736 5443
spec 5747 5392 5748
subst 5711 5713 5385 5744 5749
refl 5707
law 5751
subst 5710 5706 5385 5750 5752
+ 5703 1
+ 5396 5745
= 5754 5755
spec 5458 5699 5459
spec 5756 5392 5757
subst 5705 5707 5386 5753 5758
+ 5700 5366
+ 5703 5372
= 5761 5754
= 5372 1
* 4131 909
* 5397 861
= 5765 1
* 4131 122
+ 5522 5767
* 5397 137
+ 5524 5769
= 5770 1
+ 5381 5767
+ 5398 5769
= 5773 5722
= 5769 1
* 419 3660
* 736 3787
= 5777 1
* 3262 727
* 3341 1
* 137 973
= 5780 5781
spec 5635 419 5636
spec 5782 727 5783
* 743 727
* 1303 1244
= 5786 5539
refl 5785
law 5788
subst 5787 743 3262 5681 5789
= 1 5786
* 1303 1
* 736 455
= 5792 5793
spec 3124 122 3125
spec 5794 727 5795
subst 5791 5785 5776 5796 5789
subst 5778 5785 5779 5790 5797
subst 5778 5779 5382 5784 5798
* 419 2934
* 736 2944
= 5801 973
refl 5800
law 5803
subst 5802 2934 3660 5642 5804
spec 5560 122 5561
subst 5775 5800 5776 5805 5806
subst 5775 5776 5382 5799 5807
refl 5772
law 5809
subst 5774 5767 5382 5808 5810
+ 1 5769
= 5770 5812
refl 5768
law 5814
subst 5813 5522 5381 5564 5815
subst 5771 5772 5392 5811 5816
* 5397 25
+ 5524 5558
= 5818 5819
* 5422 8
* 5422 5
* 5422 1
+ 5822 5823
= 5821 5824
all 5825
spec 74 4131 959
spec 5826 5 5827
spec 5820 122 5828
subst 5766 5768 5392 5817 5829
* 4131 145
* 5397 143
= 5832 5558
spec 2281 5 2282
refl 5831
law 5835
subst 5833 145 909 5834 5836
* 1 143
= 5372 5838
refl 5366
law 5840
subst 5839 728 4131 5596 5841
subst 5763 5831 5764 5837 5842
subst 5763 5764 5392 5830 5843
refl 5760
law 5845
subst 5762 5366 5392 5844 5846
+ 1 5372
= 5378 5848
= 5377 1
+ 3883 5380
+ 5851 736
+ 5396 3075
+ 5853 1
+ 5396 5416
= 5854 5855
spec 5458 5380 5459
spec 5856 736 5857
= 5377 5463
= 5376 1
+ 5380 3883
+ 1 3075
= 5416 5862
spec 15 5380 959
spec 5863 3883 5864
+ 5380 734
+ 3075 2687
= 5867 5416
refl 5866
law 5869
subst 5868 734 3883 5666 5870
+ 1 2687
= 5376 5872
refl 735
law 5874
subst 5873 453 5380 5570 5875
subst 5860 5866 5861 5871 5876
subst 5860 5861 5851 5865 5877
refl 737
law 5879
subst 5859 735 5851 5878 5880
subst 5850 5852 5700 5858 5881
refl 5375
law 5883
subst 5849 737 5700 5882 5884
subst 5379 5760 5701 5847 5885
subst 5379 5701 5386 5759 5886
subst 5379 5386 5370 5698 5887
= 5373 5848
refl 5367
law 5890
subst 5889 733 737 959 5891
subst 5374 5375 5370 5888 5892
* 17 727
+ 2590 5382
+ 5894 5895
+ 5381 5896
= 1 5373
+ 5894 2590
+ 5899 5392
* 122 1244
+ 5901 2657
+ 5902 5400
= 5903 1
+ 5381 5895
+ 5894 5905
+ 5901 5722
+ 5901 1
+ 5398 5908
= 5907 5909
* 137 2685
+ 5911 8
+ 5911 1
+ 5 5913
= 5912 5914
all 5915
spec 34 5894 959
spec 5916 5381 5917
spec 5910 5895 5918
+ 2590 5392
+ 5894 5920
+ 2657 5400
+ 5901 5922
= 5923 5908
+ 2657 5722
+ 2657 1
+ 5398 5926
= 5925 5927
+ 2851 8
+ 2851 1
+ 5 5930
= 5929 5931
all 5932
spec 34 2590 959
spec 5933 5381 5934
spec 5928 5382 5935
refl 5921
law 5937
subst 5924 5920 5905 5936 5938
+ 5902 1
+ 5901 5926
= 5940 5941
+ 5911 5
+ 5943 1
= 5944 5912
all 5945
spec 23 5894 959
spec 5946 2590 5947
spec 5942 5392 5948
subst 5904 5921 5906 5939 5949
subst 5904 5906 5897 5919 5950
+ 5899 5366
+ 5902 5372
= 5953 5940
refl 5952
law 5955
subst 5954 5366 5392 5844 5956
= 5371 1
+ 2590 5894
+ 1 2657
= 5926 5960
spec 15 2590 959
spec 5961 5894 5962
+ 2590 732
+ 2657 2655
= 5965 5926
spec 5552 17 5553
refl 5964
law 5968
subst 5966 732 5894 5967 5969
= 5371 5126
spec 3220 122 3221
refl 733
law 5973
subst 5971 580 2590 5972 5974
subst 5958 5964 5959 5970 5975
subst 5958 5959 5899 5963 5976
subst 5889 733 5899 5977 5891
subst 5374 5952 5900 5957 5978
subst 5374 5900 5897 5951 5979
subst 5898 5367 5897 5980 5891
+ 5381 5894
+ 5982 5895
+ 5398 5901
+ 5984 1
= 5985 5909
spec 5428 5894 5429
spec 5986 5895 5987
* 729 122
+ 5982 5989
+ 5984 5363
= 5991 5985
= 5363 1
* 5517 122
* 5519 137
= 5995 1
+ 580 5767
+ 3046 5769
= 5998 1
+ 2590 5767
+ 2657 5769
= 6001 5926
refl 6000
law 6003
subst 6002 5767 5382 5808 6004
= 5998 5812
refl 5997
law 6007
subst 6006 580 2590 5972 6008
subst 5999 6000 5895 6005 6009
spec 5577 122 5584
subst 5996 5997 5895 6010 6011
= 5363 3145
refl 5989
law 6014
subst 6013 729 5517 5598 6015
subst 5993 5994 5895 6012 6016
refl 5990
law 6018
subst 5992 5989 5895 6017 6019
+ 1 5363
= 5364 6021
= 5346 1
+ 2324 17
* 727 6024
+ 2329 122
* 1244 6026
= 6027 1
* 727 2324
+ 6029 732
* 1244 2329
+ 6031 2655
= 6032 1
+ 5381 732
+ 5398 2655
= 6035 5722
refl 6034
law 6037
subst 6036 732 5894 5967 6038
= 6032 5126
= 6031 1
* 5 728
* 17 5354
= 6043 70
refl 6042
law 6045
subst 6044 728 4131 5596 6046
* 4008 419
* 5532 1
* 17 2689
= 6049 6050
spec 2901 727 2902
spec 6051 419 6052
* 2607 419
* 2538 736
= 6055 2298
refl 6054
law 6057
subst 6056 2607 4008 5554 6058
= 1 6055
* 2538 1
* 1244 70
= 6061 6062
spec 5653 5 5654
spec 6063 419 6064
subst 6060 6054 6029 6065 6058
subst 6041 6054 6048 6059 6066
subst 6041 6048 6042 6053 6067
subst 6041 6042 5381 6047 6068
refl 6030
law 6070
subst 6040 6029 5381 6069 6071
subst 6033 6034 5982 6039 6072
* 1244 2330
+ 6031 2689
= 6074 6075
spec 5674 2324 5675
spec 6076 17 6077
subst 6028 6030 5982 6073 6078
= 5346 2689
= 5345 1
+ 17 2324
spec 1676 2324 1677
= 5345 123
refl 739
law 6085
subst 6084 420 2324 2343 6086
subst 6081 6082 6024 6083 6087
refl 740
law 6089
subst 6080 739 6024 6088 6090
subst 6023 6025 5982 6079 6091
+ 740 5989
refl 6093
law 6094
subst 6022 740 5982 6092 6095
subst 5365 5990 5983 6020 6096
subst 5365 5983 5897 5988 6097
subst 5365 5897 5367 5981 6098
subst 5365 5367 5370 5893 6099
subst 5352 729 730 5362 6100
intro 6101
intro 6102
gen 6103
gen 6104
gen 6105
gen 6106
gen 6107
gen 6108
gen 6109
gen 6110
gen 6111
mp 760 5344 6112
intro 6113
imp 354 596
imp 392 6115
spec 702 5 959
spec 6116 1 6117
mp 660 959 959
intro 6119
intro 6120
mp 662 959 6121
intro 6122
dne 6123
mp 657 959 959
intro 6125
intro 6126
mp 659 6124 6127
intro 6128
dne 6129
spec 656 5 6130
mp 707 959 959
intro 6132
intro 6133
mp 719 959 6134
intro 6135
dne 6136
mp 707 6131 6137
mp 717 959 959
intro 6139
intro 6140
mp 719 959 6141
intro 6142
dne 6143
mp 711 959 959
intro 6145
intro 6146
mp 716 6144 6147
intro 6148
dne 6149
mp 711 6138 6150
mp 415 6118 6151
mp 714 959 959
intro 6153
intro 6154
mp 716 6144 6155
intro 6156
dne 6157
spec 713 1 6158
mp 358 959 959
intro 6160
intro 6161
mp 662 959 6162
intro 6163
dne 6164
mp 358 6159 6165
mp 354 959 959
intro 6167
intro 6168
mp 659 6124 6169
intro 6170
dne 6171
mp 354 6166 6172
mp 235 6152 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
gen 6179
mp 726 6114 6180
intro 6181
imp 320 89
imp 202 131
imp 392 6184
spec 692 5 959
spec 6185 1 6186
mp 415 6187 959
mp 202 6188 959
mp 118 1624 6189
spec 692 1 959
spec 691 5 6191
mp 235 6192 959
mp 6183 6193 959
mp 214 6190 6194
mp 114 959 6195
intro 6196
refl 5
law 6198
subst 321 5 0 959 6199
subst 114 0 5 6200 959
intro 6201
= 48 17
imp 6203 89
all 6204
imp 6205 89
spec 698 5 959
subst 354 1 0 959 959
mp 6206 6207 6208
mp 320 6202 6209
subst 2030 1 5 6210 2032
mp 114 959 6211
intro 6212
mp 202 6197 6213
intro 6214
dne 6215
mp 114 959 6216
intro 6217
subst 596 0 1 2033 959
intro 6219
spec 698 1 959
subst 235 5 0 959 959
mp 697 6221 6222
mp 201 6220 6223
mp 114 959 6224
intro 6225
mp 6183 6218 6226
intro 6227
dne 6228
intro 6229
intro 6230
gen 6231
gen 6232
mp 703 6182 6233
intro 6234
spec 49 1 959
* 0 5
= 1 6237
refl 48
law 6239
subst 6238 48 5 959 6240
subst 596 48 0 6236 6241
mp 320 959 6242
intro 6243
gen 6244
mp 696 959 6245
intro 6246
dne 6247
intro 6248
gen 6249
mp 699 6235 6250
intro 6251
+ 158 1
= 6253 17
imp 6254 89
all 6255
imp 6256 89
= 123 158
imp 6258 89
all 6259
imp 6260 89
= 138 156
imp 6262 89
all 6263
imp 6264 89
= 157 5
imp 6266 89
all 6267
imp 6268 89
imp 6269 1655
imp 6265 6270
= 1883 17
imp 6272 89
all 6273
imp 6274 89
imp 118 1887
imp 6275 6276
all 6277
spec 135 17 959
spec 6278 70 6279
spec 6271 5 6280
= 138 453
imp 6282 89
all 6283
imp 6284 89
imp 250 6285
spec 688 17 959
spec 6286 1 6287
spec 5296 1 5297
mp 107 6289 1143
subst 201 0 1 959 5302
mp 201 959 6291
intro 6292
mp 5294 6290 6293
mp 250 6288 6294
mp 6261 6281 6295
= 158 1
imp 6297 6269
spec 120 70 959
spec 6298 5 6299
mp 412 6300 959
mp 6257 6296 6301
intro 6302
= 158 302
refl 70
law 6305
subst 6304 1 0 959 6306
subst 6297 4415 0 4532 6307
= 1 158
subst 6309 70 5 959 6306
subst 596 70 0 6308 6310
mp 320 959 6311
intro 6312
mp 202 6303 6313
mp 127 959 6314
intro 6315
gen 6316
mp 414 959 6317
intro 6318
dne 6319
intro 6320
intro 6321
gen 6322
gen 6323
mp 693 6252 6324
intro 6325
+ 4406 1
= 6327 69
imp 6328 89
all 6329
imp 6330 89
= 25 4406
imp 6332 89
all 6333
imp 6334 89
= 123 4393
imp 6336 89
all 6337
imp 6338 89
+ 4393 1
= 6340 5
imp 6341 89
all 6342
imp 6343 89
imp 6344 131
imp 6339 6345
spec 1822 4416 1823
spec 6346 59 6347
= 5 4416
imp 596 131
spec 120 5 959
spec 6350 4416 6351
= 1 4406
refl 4416
law 6354
subst 6353 4416 5 4546 6355
mp 6349 6352 6356
mp 6335 6348 6357
= 25 17
imp 6359 89
all 6360
imp 6361 89
= 6340 158
imp 6363 89
all 6364
imp 6365 89
imp 250 6366
imp 1878 6367
= 157 453
imp 6369 89
all 6370
imp 6371 89
imp 118 6372
imp 1882 6373
all 6374
= 1883 122
imp 6376 89
all 6377
imp 6378 89
+ 766 1
= 6380 158
imp 6381 89
all 6382
imp 6383 89
imp 118 6384
imp 6379 6385
all 6386
all 6387
spec 167 5 959
spec 6388 5 6389
spec 6375 51 6390
spec 6368 1 6391
spec 102 5 959
mp 6362 6392 6393
mp 250 6394 959
mp 6331 6358 6395
intro 6396
gen 6397
gen 6398
mp 689 6326 6399
intro 6400
imp 4699 89
all 6402
imp 6403 89
imp 1878 6404
= 25 137
imp 6406 89
all 6407
imp 6408 89
imp 6409 676
all 6410
spec 679 5 959
spec 6411 5 6412
spec 6405 1 6413
mp 6362 6414 6393
gen 6415
gen 6416
mp 682 6401 6417
intro 6418
= 25 258
imp 6420 89
all 6421
imp 6422 89
imp 6423 676
all 6424
all 6425
imp 679 6426
all 6427
= 25 0
imp 6429 89
all 6430
imp 6431 89
imp 6432 676
all 6433
all 6434
ind 679
imp 354 236
all 6437
imp 6438 89
imp 92 6439
imp 6440 89
imp 6441 89
imp 235 6442
imp 6443 89
spec 674 1 959
imp 235 4430
all 6446
imp 6447 89
imp 4429 6448
imp 6449 89
imp 6450 89
imp 415 6451
imp 6452 89
spec 230 5 959
mp 6432 6454 959
subst 321 5 0 6455 6199
spec 244 1 959
subst 6453 0 5 6456 6457
mp 6444 6445 6458
intro 6459
intro 6460
gen 6461
gen 6462
mp 6435 6436 6463
imp 295 2030
= 303 17
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 280 6470
imp 6471 89
imp 301 6472
imp 6473 89
imp 6465 6474
imp 6475 89
imp 6476 89
all 6477
spec 346 1 959
spec 345 5 6479
imp 663 89
all 6481
imp 6482 89
imp 510 89
all 6484
= 8 137
imp 6486 89
all 6487
imp 6488 89
= 25 419
imp 6490 89
all 6491
imp 6492 89
imp 6493 676
imp 4657 676
all 6495
spec 6496 1 959
spec 6494 17 6497
= 7 553
imp 6499 89
all 6500
imp 6501 89
spec 349 1 959
spec 348 122 6503
spec 1725 258 1731
mp 6473 959 959
intro 6506
intro 6507
mp 6475 959 6508
intro 6509
dne 6510
= 0 17
imp 6512 89
spec 5296 17 5297
mp 1593 6514 1595
subst 201 0 17 959 5302
mp 295 959 6516
intro 6517
mp 6513 6515 6518
mp 301 6511 6519
mp 280 959 959
intro 6521
intro 6522
mp 6471 6520 6523
intro 6524
dne 6525
mp 280 6505 6526
mp 4361 6527 959
mp 6502 6504 6528
mp 6489 6498 6529
imp 4454 89
all 6531
imp 6532 89
spec 6531 1 959
= 17 122
imp 4872 6535
+ 422 122
= 6537 137
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 579 6542
imp 6543 89
imp 1068 6544
imp 6545 89
imp 6536 6546
imp 6547 89
imp 358 2508
all 6549
imp 6550 89
imp 493 6551
imp 6552 89
imp 6553 89
imp 354 6554
imp 6555 89
imp 6556 4454
imp 6548 6557
= 5 137
imp 962 6559
= 974 419
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 972 6565
imp 6566 89
imp 968 6567
imp 6568 89
imp 6560 6569
imp 6570 89
imp 354 994
all 6572
imp 6573 89
imp 989 6574
imp 6575 89
imp 6576 89
imp 235 6577
imp 6578 89
imp 6579 2516
imp 6571 6580
all 6581
imp 1151 634
= 1162 122
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 1161 6588
imp 6589 89
imp 1157 6590
imp 6591 89
imp 6583 6592
imp 6593 89
imp 1177 368
all 6595
imp 6596 89
imp 354 6597
imp 6598 89
imp 6599 89
imp 993 6600
imp 6601 89
imp 4802 6602
imp 6594 6603
all 6604
all 6605
spec 668 122 959
spec 6606 17 6607
spec 6582 5 6608
spec 6558 1 6609
mp 655 6610 959
mp 510 6611 959
mp 663 6534 6612
intro 6613
mp 6533 959 6614
intro 6615
gen 6616
mp 6485 6530 6617
intro 6618
dne 6619
mp 6483 959 6620
intro 6621
gen 6622
mp 6478 6480 6623
intro 6624
dne 6625
mp 676 959 6626
intro 6627
subst 6453 0 5 6200 6457
mp 6444 6445 6629
intro 6630
mp 676 959 6631
intro 6632
mp 6183 6628 6633
intro 6634
dne 6635
intro 6636
gen 6637
gen 6638
intro 6639
gen 6640
mp 6428 6464 6641
mp 680 6419 6642
intro 6643
imp 493 2508
all 6645
imp 6646 89
imp 493 6647
imp 6648 89
imp 6649 89
imp 358 6650
imp 6651 89
imp 6652 4454
imp 354 2508
all 6654
imp 6655 89
imp 493 6656
imp 6657 89
imp 6658 89
imp 235 6659
imp 6660 89
imp 3519 6661
all 6662
spec 379 17 959
spec 6663 122 6664
spec 6653 1 6665
= 431 1696
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
= 1487 2481
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6556 6652
imp 6680 6681
+ 419 746
= 6683 1075
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 493 994
all 6691
imp 6692 89
imp 989 6693
imp 6694 89
imp 6695 89
imp 358 6696
imp 6697 89
imp 6698 6579
imp 6690 6699
all 6700
+ 137 2607
= 6702 4787
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 358 1178
all 6710
imp 6711 89
imp 993 6712
imp 6713 89
imp 6714 89
imp 354 6715
imp 6716 89
imp 6717 4802
imp 6709 6718
all 6719
all 6720
spec 515 122 959
spec 6721 5 6722
spec 6701 17 6723
spec 6682 1 6724
imp 4872 296
+ 422 5
= 6727 137
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 589 6732
imp 6733 89
imp 1068 6734
imp 6735 89
imp 6726 6736
imp 6737 89
= 1705 2481
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6738 6745
imp 320 1315
= 331 419
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 330 6752
imp 6753 89
imp 326 6754
imp 6755 89
imp 6747 6756
imp 6757 89
+ 736 302
= 403 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6758 6766
all 6767
spec 631 17 959
spec 6768 122 6769
spec 6746 5 6770
mp 655 6771 959
mp 6673 6725 6772
mp 510 6773 959
mp 502 6666 6774
intro 6775
intro 6776
gen 6777
gen 6778
gen 6779
gen 6780
mp 669 6644 6781
intro 6782
imp 295 201
= 6253 137
imp 6785 89
imp 521 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 301 6791
imp 6792 89
imp 6784 6793
imp 6794 89
imp 6795 89
all 6796
= 281 419
imp 6798 89
imp 280 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 326 6804
imp 6805 89
imp 540 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
spec 548 17 959
spec 6811 5 6812
+ 419 455
= 454 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
spec 6819 1 959
+ 5 70
+ 122 4415
= 6823 6824
spec 623 0 959
= 403 1
+ 158 17
= 6828 1
+ 137 4405
= 1 6830
= 6830 1
add0 122
law 6833
= 6830 138
refl 6824
law 6836
subst 6835 4415 0 4532 6837
subst 6832 2027 122 6834 6838
subst 6831 6824 122 6839 6837
imp 295 4873
+ 302 17
= 6842 137
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 922 6847
imp 6848 89
imp 301 6849
imp 6850 89
imp 6841 6851
imp 6852 89
imp 633 320
= 157 419
imp 6855 89
imp 589 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 639 6861
imp 6862 89
imp 6854 6863
imp 6864 89
imp 633 1315
= 4575 419
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 521 6871
imp 6872 89
imp 639 6873
imp 6874 89
imp 6866 6875
imp 6876 89
imp 6877 6785
imp 6865 6878
imp 4872 320
= 6380 736
imp 6881 89
imp 1072 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 1068 6887
imp 6888 89
imp 6880 6889
imp 6890 89
imp 4872 1358
= 6727 736
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 589 6897
imp 6898 89
imp 1068 6899
imp 6900 89
imp 6892 6901
imp 6902 89
imp 6903 591
imp 6891 6904
all 6905
= 523 730
imp 6907 89
imp 521 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 301 6913
imp 6914 89
imp 517 6915
imp 6916 89
= 1 736
imp 295 6918
= 303 730
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 280 6924
imp 6925 89
imp 301 6926
imp 6927 89
imp 6919 6928
imp 6929 89
= 281 736
imp 6930 6931
imp 6917 6932
all 6933
all 6934
spec 619 122 959
spec 6935 17 6936
spec 6906 1 6937
spec 6879 5 6938
mp 6795 6939 959
mp 6853 6940 959
subst 6829 122 6824 6840 6941
+ 3092 5
= 1 6828
= 6828 42
refl 331
law 6946
subst 6945 70 3092 3135 6947
subst 6944 331 6943 6948 6947
+ 5 3092
spec 1673 3092 4082
= 403 25
refl 6823
law 6953
subst 6952 70 3092 3135 6954
subst 6827 6950 6943 6951 6955
subst 6827 6943 331 6949 6956
subst 6827 331 6824 6942 6957
mp 6825 6826 6958
intro 6959
mp 625 6822 6960
intro 6961
mp 6821 959 6962
intro 6963
gen 6964
mp 6797 6813 6965
intro 6966
dne 6967
intro 6968
gen 6969
gen 6970
gen 6971
mp 632 6783 6972
intro 6973
imp 633 295
+ 580 1
= 6976 419
imp 6977 89
imp 589 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 639 6983
imp 6984 89
imp 6975 6985
imp 6986 89
imp 6877 527
imp 6987 6988
imp 639 6989
imp 6903 594
imp 6891 6991
imp 1068 6992
all 6993
imp 6931 89
imp 280 6995
imp 6996 89
imp 6930 6997
imp 6917 6998
imp 301 6999
all 7000
all 7001
spec 613 122 959
spec 7002 17 7003
spec 6994 5 7004
spec 6990 1 7005
mp 301 7006 6519
mp 534 7007 959
mp 314 7008 959
mp 282 959 959
intro 7010
intro 7011
mp 284 7009 7012
intro 7013
dne 7014
mp 282 959 7015
intro 7016
+ 522 5
= 7018 1
mp 297 959 959
intro 7020
intro 7021
mp 313 959 7022
intro 7023
dne 7024
mp 295 7025 959
spec 3 1 959
= 7018 13
= 522 1
spec 49 5 959
= 522 3092
refl 69
law 7032
subst 7031 17 0 959 7033
subst 7029 6237 0 7030 7034
refl 281
law 7036
subst 7028 69 0 7035 7037
subst 7019 2 1 7027 7038
subst 7019 1 122 7026 7039
mp 282 959 7040
intro 7041
mp 4573 7017 7042
intro 7043
dne 7044
intro 7045
intro 7046
gen 7047
gen 7048
gen 7049
gen 7050
mp 620 6974 7051
intro 7052
mp 531 959 959
intro 7054
intro 7055
mp 533 959 7056
intro 7057
dne 7058
mp 301 7059 959
= 7018 137
imp 7061 89
imp 643 7062
imp 7063 89
= 644 419
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 643 7069
imp 7070 89
imp 579 7066
imp 7072 89
+ 3046 1
= 7074 736
imp 7075 89
imp 1072 7076
imp 7077 89
imp 634 89
imp 2020 7079
+ 580 5
= 7081 419
imp 7082 89
imp 4627 7083
imp 7084 89
+ 3046 17
= 7086 736
imp 7087 89
imp 4748 7088
imp 7089 89
+ 420 1
= 7091 736
imp 7092 89
imp 1072 7093
imp 7094 89
= 137 5
imp 7096 597
imp 7097 89
imp 7095 7098
imp 7090 7099
= 554 730
imp 7101 89
all 7102
imp 7103 89
+ 5064 122
= 7105 730
imp 7106 89
imp 7104 7107
imp 7108 89
+ 768 1
= 7110 730
imp 7111 89
imp 1301 7112
imp 7113 89
= 419 5
imp 7115 2021
imp 7116 89
imp 7114 7117
imp 7109 7118
all 7119
= 575 727
imp 7121 89
all 7122
imp 7123 89
+ 5082 17
= 7125 727
imp 7126 89
imp 7124 7127
imp 7128 89
= 7 727
imp 7130 89
all 7131
imp 7132 89
+ 746 1
= 7134 727
imp 7135 89
imp 7133 7136
imp 7137 89
= 736 5
imp 7139 597
imp 7140 89
imp 7138 7141
imp 7129 7142
all 7143
all 7144
= 575 1244
imp 7146 89
all 7147
imp 7148 89
= 3632 1244
imp 7150 89
imp 7149 7151
imp 7152 89
= 7 1244
imp 7154 89
all 7155
imp 7156 89
+ 2607 1
= 7158 1244
imp 7159 89
imp 7157 7160
imp 7161 89
imp 7162 599
imp 7153 7163
all 7164
all 7165
all 7166
= 581 2685
imp 7168 89
imp 579 7169
imp 7170 89
= 590 2685
imp 7172 89
imp 589 7173
imp 7174 89
imp 7175 599
imp 7171 7176
all 7177
all 7178
all 7179
all 7180
spec 606 419 959
spec 7181 137 7182
spec 7167 122 7183
spec 7145 5 7184
spec 7120 1 7185
spec 7100 17 7186
mp 7085 7187 959
mp 7073 7188 959
mp 634 959 959
intro 7190
intro 7191
mp 7080 7189 7192
intro 7193
dne 7194
subst 7078 5 17 7195 959
intro 7196
mp 579 959 959
mp 7065 7198 959
intro 7199
mp 7073 7197 7200
mp 585 959 7201
intro 7202
gen 7203
mp 7067 959 7204
intro 7205
dne 7206
intro 7207
mp 7068 959 959
intro 7209
intro 7210
mp 7070 959 7211
intro 7212
dne 7213
mp 7068 7208 7214
intro 7215
mp 643 959 959
intro 7217
intro 7218
mp 7070 959 7219
intro 7220
dne 7221
mp 643 7216 7222
intro 7223
imp 633 6559
imp 639 7071
imp 7226 89
imp 7225 7227
mp 7226 959 959
intro 7229
intro 7230
mp 7228 959 7231
intro 7232
dne 7233
mp 639 7234 959
mp 7071 7224 7235
intro 7236
mp 524 959 959
intro 7238
intro 7239
mp 526 959 7240
intro 7241
dne 7242
mp 524 7237 7243
intro 7244
mp 526 959 1419
intro 7246
dne 7247
mp 521 7245 7248
intro 7249
mp 527 7250 959
mp 7064 959 7251
intro 7252
gen 7253
mp 529 7060 7254
intro 7255
dne 7256
intro 7257
intro 7258
intro 7259
gen 7260
gen 7261
gen 7262
gen 7263
mp 614 7053 7264
intro 7265
= 419 203
imp 7267 89
all 7268
spec 251 137 959
spec 1587 137 1588
mp 1577 7271 1596
intro 7198
intro 7273
mp 584 959 7274
intro 7275
dne 7276
mp 579 7272 7277
mp 1068 7270 7278
= 137 17
imp 595 89
imp 7280 7281
imp 7282 89
= 554 6
imp 7284 89
all 7285
imp 7286 89
* 203 137
+ 7288 122
= 7289 736
imp 7290 89
imp 7287 7291
imp 7292 89
* 203 17
+ 7294 5
= 7295 736
imp 7296 89
imp 183 7297
imp 7298 89
= 123 419
imp 7300 89
all 7301
imp 7302 89
= 8 736
imp 7304 89
all 7305
imp 7306 89
= 419 1
imp 7307 7308
imp 4752 7309
spec 224 137 959
spec 7310 17 7311
= 575 178
imp 7313 89
all 7314
imp 7315 89
* 6 122
+ 7317 17
= 7318 730
+ 58 137
= 7320 730
imp 7321 6489
imp 7319 7322
imp 7316 7323
= 554 258
imp 7325 89
all 7326
imp 7327 89
* 178 5
+ 7329 122
= 7330 727
* 178 1
+ 7332 419
= 7333 727
imp 7334 214
imp 7331 7335
imp 7328 7336
all 7337
= 1340 553
imp 7339 89
all 7340
imp 7341 89
* 258 5
+ 7343 137
= 7344 1244
+ 263 17
= 7346 1244
imp 7347 214
imp 7345 7348
imp 7342 7349
all 7350
all 7351
= 561 2685
= 564 2685
imp 7354 214
imp 7353 7355
imp 559 7356
all 7357
all 7358
all 7359
= 561 4954
= 564 4954
imp 7362 214
imp 7361 7363
imp 559 7364
all 7365
all 7366
all 7367
all 7368
spec 573 736 959
spec 7369 1 7370
spec 7360 5 7371
spec 7352 122 7372
spec 7338 17 7373
spec 7324 137 7374
mp 183 7375 959
mp 7296 7376 959
mp 7290 7377 959
mp 6379 7312 7378
= 1340 178
imp 7380 89
all 7381
imp 7382 89
* 6 419
+ 7384 137
= 7385 730
+ 58 17
= 7387 730
imp 7388 7307
imp 7386 7389
imp 7383 7390
+ 4729 1
= 7392 258
imp 7393 89
all 7394
imp 7395 89
+ 7329 419
= 7397 727
+ 7332 122
= 7399 727
imp 7400 214
imp 7398 7401
imp 7396 7402
all 7403
s 730
+ 7405 1
= 7406 553
imp 7407 89
all 7408
imp 7409 89
+ 7343 736
= 7411 1244
imp 7412 7348
imp 7410 7413
all 7414
all 7415
spec 7360 122 7371
spec 7416 5 7417
spec 7404 137 7418
spec 7391 17 7419
mp 7287 7420 959
mp 7290 7421 959
mp 7296 7422 959
mp 7303 7379 7423
mp 7280 959 7424
+ 7288 5
= 7289 7426
= 2280 42
imp 7428 7280
= 2338 13
imp 7430 7115
all 7431
spec 46 122 959
spec 7432 5 7433
spec 7429 7288 7434
= 7385 1
= 730 1
= 7318 7387
refl 137
law 7439
subst 1358 137 17 7424 7440
refl 7295
law 7442
subst 7438 17 137 7441 7443
= 1 7318
subst 7445 7295 736 959 7443
subst 7437 7295 7426 7444 7446
subst 7436 736 7426 7447 959
mp 7427 7435 7448
mp 595 7425 7449
intro 7450
intro 7451
mp 7296 959 959
intro 7453
intro 7454
mp 7298 959 7455
intro 7456
dne 7457
mp 7296 7452 7458
intro 7459
mp 183 959 959
intro 7461
intro 7462
mp 7298 959 7463
intro 7464
dne 7465
mp 183 7460 7466
intro 7467
+ 2905 17
= 7469 730
imp 7470 89
imp 1659 7471
imp 7472 89
subst 7473 419 203 959 959
mp 7299 7468 7474
intro 7475
mp 7290 959 959
intro 7477
intro 7478
mp 7292 959 7479
intro 7480
dne 7481
mp 7290 7476 7482
intro 7483
mp 7287 959 959
intro 7485
intro 7486
mp 7292 959 7487
intro 7488
dne 7489
mp 7287 7484 7490
intro 7491
+ 2253 137
= 7493 730
imp 7494 89
imp 1344 7495
imp 7496 89
subst 7497 419 203 959 959
mp 7293 7492 7498
mp 7283 959 7499
intro 7500
gen 7501
mp 7269 7279 7502
intro 7503
dne 7504
intro 7505
intro 7506
gen 7507
gen 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 607 7266 7513
intro 7514
* 555 17
+ 7516 137
s 7517
+ 7518 1
= 7519 7517
imp 7520 89
all 7521
imp 7522 89
spec 191 561 959
* 555 5
+ 7525 122
+ 7526 1
= 7527 7517
imp 7528 89
all 7529
imp 7530 89
= 7519 7526
imp 7532 89
all 7533
imp 7534 89
* 4729 122
+ 7536 419
s 7537
+ 7538 1
* 4729 17
+ 7540 137
= 7539 7541
imp 7542 89
all 7543
imp 7544 89
+ 7541 1
= 7546 5
imp 7547 89
all 7548
imp 7549 89
= 7539 5
imp 7551 89
all 7552
imp 7553 89
imp 7550 7554
imp 7545 7555
* 7405 137
+ 7557 736
s 7558
+ 7559 1
= 7560 17
imp 7561 89
all 7562
imp 7563 89
= 7560 5
imp 7565 89
all 7566
imp 7567 89
imp 118 7568
imp 7564 7569
all 7570
s 561
spec 135 7572 959
spec 7571 564 7573
spec 7556 561 7574
+ 7516 555
+ 7576 1
= 7577 7526
imp 7578 89
all 7579
imp 7580 89
= 7519 7576
imp 7582 89
all 7583
imp 7584 89
+ 7536 4729
= 7539 7586
imp 7587 89
all 7588
imp 7589 89
+ 7586 1
= 7591 5
imp 7592 89
all 7593
imp 7594 89
imp 7595 7554
imp 7590 7596
+ 560 553
spec 7571 7598 7573
spec 7597 564 7599
+ 7516 553
+ 7601 1
= 7602 7576
imp 7603 89
all 7604
imp 7605 89
= 7519 7601
imp 7607 89
all 7608
imp 7609 89
+ 7536 555
= 7539 7611
imp 7612 89
all 7613
imp 7614 89
+ 7611 1
= 7616 5
imp 7617 89
all 7618
imp 7619 89
imp 7620 7554
imp 7615 7621
+ 560 258
spec 7571 7623 7573
spec 7622 7598 7624
= 7572 7623
= 7518 1
imp 7627 7554
spec 120 7572 959
spec 7628 7623 7629
= 1 7601
addS 560 122
law 7632
refl 7623
law 7634
subst 7631 7623 7572 7633 7635
mp 7626 7630 7636
mp 7610 7625 7637
+ 7516 1
= 7639 7516
imp 7640 89
all 7641
imp 7642 89
+ 7536 1
= 7644 7536
imp 7645 89
all 7646
imp 7647 89
+ 7536 5
= 7616 7649
imp 7650 89
all 7651
imp 7652 89
imp 1344 7653
imp 7648 7654
+ 7557 1
= 7656 7557
imp 7657 89
all 7658
imp 7659 89
+ 7557 17
+ 7661 1
+ 7557 5
= 7662 7663
imp 7664 89
all 7665
imp 7666 89
imp 118 7667
imp 7660 7668
all 7669
s 727
* 7671 419
+ 7672 1
= 7673 122
imp 7674 89
all 7675
imp 7676 89
+ 7672 17
+ 7678 1
= 7679 145
imp 7680 89
all 7681
imp 7682 89
imp 118 7683
imp 7677 7684
all 7685
all 7686
spec 154 560 959
spec 7687 560 7688
spec 7670 258 7689
spec 7655 553 7690
spec 102 560 959
mp 7643 7691 7692
mp 559 7693 959
mp 7606 7638 7694
mp 7585 7600 7695
+ 7525 1
= 7697 7526
imp 7698 89
all 7699
imp 7700 89
= 7577 7525
imp 7702 89
all 7703
imp 7704 89
= 7591 7540
imp 7706 89
all 7707
imp 7708 89
+ 7540 1
= 7710 5
imp 7711 89
all 7712
imp 7713 89
imp 7714 7595
imp 7709 7715
+ 7557 7405
+ 7717 1
= 7718 17
imp 7719 89
all 7720
imp 7721 89
= 7718 5
imp 7723 89
all 7724
imp 7725 89
imp 118 7726
imp 7722 7727
all 7728
spec 135 7598 959
spec 7729 563 7730
spec 7716 564 7731
* 555 178
+ 7733 1
= 7734 7525
imp 7735 89
all 7736
imp 7737 89
= 7577 7733
imp 7739 89
all 7740
imp 7741 89
* 4729 258
= 7591 7743
imp 7744 89
all 7745
imp 7746 89
+ 7743 1
= 7748 5
imp 7749 89
all 7750
imp 7751 89
imp 7752 7595
imp 7747 7753
* 553 6
spec 7729 7755 7730
spec 7754 563 7756
= 7598 7755
= 7576 1
imp 7759 7595
spec 120 7598 959
spec 7760 7755 7761
= 1 7733
mulS 553 5
law 7764
refl 7755
law 7766
subst 7763 7755 7598 7765 7767
mp 7758 7762 7768
mp 7742 7757 7769
= 1340 555
imp 7771 89
all 7772
imp 7773 89
= 7392 4729
imp 7775 89
all 7776
imp 7777 89
* 4729 5
= 7748 7779
imp 7780 89
all 7781
imp 7782 89
imp 1659 7783
imp 7778 7784
= 7406 7405
imp 7786 89
all 7787
imp 7788 89
* 7405 17
+ 7790 1
* 7405 5
= 7791 7792
imp 7793 89
all 7794
imp 7795 89
imp 118 7796
imp 7789 7797
all 7798
+ 7671 1
= 7800 122
imp 7801 89
all 7802
imp 7803 89
* 7671 17
+ 7805 1
= 7806 158
imp 7807 89
all 7808
imp 7809 89
imp 118 7810
imp 7804 7811
all 7812
all 7813
spec 167 553 959
spec 7814 553 7815
spec 7799 6 7816
spec 7785 1 7817
spec 102 553 959
mp 7774 7818 7819
mp 196 7820 959
mp 7738 7770 7821
mp 7705 7732 7822
= 564 564
spec 7699 17 959
refl 564
law 7826
mp 7824 7825 7827
intro 7828
mp 7701 7823 7829
mp 7581 7696 7830
mp 7535 7575 7831
= 564 561
= 7526 1
imp 7834 7550
spec 120 564 959
spec 7835 561 7836
= 1 7517
refl 561
law 7839
subst 7838 561 419 959 7840
subst 7834 419 561 7841 959
mp 7833 7837 7842
mp 7531 7832 7843
mp 7523 7524 7844
intro 7845
imp 214 89
spec 551 1 959
spec 550 5 7848
mp 7847 7849 959
mp 196 7846 7850
intro 7851
dne 7852
intro 7853
intro 7854
intro 7855
gen 7856
gen 7857
gen 7858
gen 7859
gen 7860
gen 7861
mp 574 7515 7862
intro 7863
imp 2030 89
spec 220 1 959
spec 219 5 7866
imp 1789 1620
spec 216 5 959
spec 7868 1 7869
mp 210 7870 959
mp 214 7867 7871
spec 6350 1 6351
subst 2030 1 5 959 2032
mp 114 7873 7874
mp 118 959 7875
intro 7876
mp 7865 7872 7877
intro 7878
gen 7879
gen 7880
mp 552 7864 7881
intro 7882
= 281 137
imp 7884 89
imp 280 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 250 7893
spec 293 5 959
spec 7894 1 7895
mp 250 7896 6294
imp 6797 89
imp 633 201
imp 594 89
all 7900
imp 7901 89
imp 639 7902
imp 7903 89
imp 7899 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
spec 7907 5 959
imp 527 6987
imp 594 6891
all 7912
imp 6997 6917
all 7914
all 7915
spec 538 122 959
spec 7916 17 7917
spec 7913 5 7918
spec 7911 1 7919
mp 285 7920 959
mp 534 7910 7921
intro 7922
mp 7909 959 7923
intro 7924
gen 7925
mp 287 959 7926
intro 7927
dne 7928
mp 7898 959 7929
intro 7930
gen 7931
mp 290 7897 7932
intro 7933
dne 7934
mp 547 959 7935
intro 7936
= 0 0
imp 201 7938
+ 4418 1
= 7940 17
imp 7941 89
imp 330 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 250 7947
imp 7948 89
imp 7939 7949
imp 7950 89
spec 545 0 959
intro 5302
mp 7939 959 7953
imp 250 5294
spec 199 0 959
spec 7955 1 7956
mp 250 7957 959
mp 5293 7958 2033
intro 7959
dne 7960
intro 7961
mp 7948 7954 7962
intro 7963
mp 7951 7952 7964
intro 7965
mp 547 959 7966
intro 7967
mp 202 7937 7968
intro 7969
dne 7970
gen 7971
gen 7972
mp 549 7883 7973
intro 7974
spec 7955 17 7956
mp 284 959 6523
intro 7977
dne 7978
mp 280 1145 7979
mp 301 7976 7980
mp 6512 7981 5317
intro 7982
dne 7983
intro 7984
mp 517 959 7985
spec 528 1 959
mp 285 7987 959
intro 7988
intro 7989
mp 531 7986 7990
intro 7991
intro 7992
gen 7993
gen 7994
gen 7995
gen 7996
mp 539 7975 7997
intro 7998
+ 122 69
+ 0 70
= 8000 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
spec 417 1 959
spec 416 5 8009
= 929 8001
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
+ 137 70
= 8000 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
+ 137 158
= 8026 1461
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
+ 17 302
= 1453 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
= 8026 8034
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8041 8048
imp 8033 8049
+ 419 453
= 8051 465
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
= 8051 456
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 463 8065
imp 8058 8066
all 8067
spec 451 1 959
spec 450 5 8069
spec 8068 17 8070
spec 8050 0 8071
imp 8041 1468
spec 475 1 959
spec 474 17 8074
spec 8073 5 8075
imp 2002 8041
imp 1055 8077
= 302 736
imp 8079 89
all 8080
imp 8081 89
= 1968 4837
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 463
imp 8082 8090
all 8091
spec 485 1 959
spec 484 122 8093
spec 8092 17 8094
spec 8078 5 8095
mp 499 959 959
intro 8097
intro 8098
mp 501 959 8099
intro 8100
dne 8101
mp 498 8102 6162
intro 8103
dne 8104
mp 358 8096 8105
mp 430 8106 959
mp 937 8076 8107
mp 8025 8072 8108
spec 488 1 959
spec 487 17 8110
mp 501 959 6169
intro 8112
dne 8113
mp 354 8111 8114
mp 8017 8109 8115
mp 8008 8010 8116
mp 235 959 8117
mp 358 959 8105
mp 1061 959 959
intro 8120
intro 8121
mp 1063 959 8122
intro 8123
dne 8124
mp 1058 959 959
intro 8126
intro 8127
mp 1060 8125 8128
intro 8129
dne 8130
spec 1057 1 8131
+ 419 69
= 8133 8001
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
spec 416 122 8009
= 8133 8018
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
+ 736 158
= 8149 1461
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
= 8149 8034
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8041 8163
imp 8156 8164
+ 730 453
= 8166 465
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
= 8166 456
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 463 8180
imp 8173 8181
all 8182
spec 450 122 8069
spec 8183 17 8184
spec 8165 0 8185
+ 419 70
= 929 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
spec 8073 122 8075
= 6683 4837
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 8041
imp 4461 8203
= 302 730
imp 8205 89
all 8206
imp 8207 89
imp 4859 463
imp 8208 8209
all 8210
spec 484 137 8093
spec 8211 17 8212
spec 8204 122 8213
mp 493 8214 959
= 2406 4837
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 4905
spec 4868 122 4869
spec 8223 17 8224
mp 2405 8225 959
mp 6680 8215 8226
mp 8194 8195 8227
mp 8148 8186 8228
mp 354 8111 959
mp 8017 8229 8230
mp 8140 8141 8231
mp 358 8132 8232
mp 493 8233 959
intro 8234
intro 8235
gen 8236
mp 504 8119 8237
intro 8238
mp 507 8118 8239
intro 8240
intro 8241
intro 8242
gen 8243
gen 8244
gen 8245
gen 8246
mp 516 7999 8247
intro 8248
= 454 2059
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
+ 17 4405
= 8257 404
imp 8258 89
all 8259
imp 8260 89
spec 8254 0 959
+ 5 4415
= 8263 8001
spec 8259 1 959
= 8257 1
+ 0 158
= 1 8267
= 8267 1
+ 0 3092
spec 3 3092 959
= 8267 2
refl 8001
law 8273
subst 8272 70 3092 3135 8274
subst 8269 8270 3092 8271 8275
subst 8268 8001 3092 8276 8274
subst 6297 3092 8001 8277 3135
subst 596 70 8001 8278 6310
= 8257 25
refl 8263
law 8281
subst 8280 4415 0 4532 8282
subst 8266 2148 5 2151 8283
subst 8266 5 8001 8279 8284
mp 8264 8265 8285
intro 8286
mp 8261 8262 8287
intro 8288
mp 8256 959 8289
intro 8290
gen 8291
mp 414 959 8292
intro 8293
dne 8294
intro 8295
gen 8296
gen 8297
mp 489 8249 8298
intro 8299
= 6683 4776
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
+ 736 2607
+ 419 734
= 8308 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
* 730 522
+ 419 8317
= 8318 4776
imp 8319 89
all 8320
imp 8321 89
spec 8314 69 959
* 736 69
+ 137 8324
+ 122 3283
= 8325 8326
spec 8320 70 959
= 8318 1
* 839 5
+ 137 8330
* 741 17
+ 419 8332
= 8333 1
+ 122 3282
* 741 5
+ 137 8336
= 8337 1
* 1 2329
+ 8339 122
* 730 158
+ 137 8341
= 1 8342
= 8342 1
+ 122 8339
spec 2281 8339 2282
= 8342 138
= 8341 1
* 736 3092
* 730 3094
= 8350 1
* 1 839
* 5 741
= 8353 59
refl 8352
law 8355
subst 8354 839 2329 2889 8356
* 2298 17
* 5 730
* 8359 1
* 5 1074
= 8360 8361
spec 85 736 3108
spec 8362 17 8363
* 973 17
* 746 122
= 8366 2905
spec 2887 1 2888
refl 8365
law 8369
subst 8367 973 2298 8368 8370
= 1 8366
spec 2918 1 2919
spec 3123 17 8373
subst 8372 8365 8349 8374 8370
subst 8351 8365 8358 8371 8375
subst 8351 8358 8352 8364 8376
subst 8351 8352 8339 8357 8377
= 8341 1074
refl 3283
law 8380
subst 8379 70 3092 3135 8381
subst 8348 8349 8339 8378 8382
refl 8326
law 8384
subst 8347 3283 8339 8383 8385
subst 8344 8345 8340 8346 8386
subst 8343 8326 8340 8387 8385
= 8337 138
= 8336 1
* 3247 5
= 8391 1
* 17 2298
* 122 8359
= 8394 1
* 3092 736
spec 3381 736 3382
* 70 736
* 158 730
= 8399 2886
refl 8398
law 8401
subst 8400 70 3092 3135 8402
= 1 8399
spec 2900 736 3396
subst 8404 8398 8393 8405 8402
subst 8395 8398 8396 8403 8406
subst 8395 8396 8339 8397 8407
* 122 746
= 8409 302
refl 3235
law 8411
subst 8410 973 2298 8368 8412
* 122 1074
= 3250 8414
spec 3394 736 3395
spec 8415 1 8416
subst 8392 3235 8393 8413 8417
subst 8392 8393 8339 8408 8418
= 8336 64
refl 3282
law 8421
subst 8420 839 2329 2889 8422
subst 8390 3234 8339 8419 8423
refl 8335
law 8425
subst 8389 3282 8339 8424 8426
subst 8338 8345 8340 8346 8427
subst 8338 8340 8326 8388 8428
+ 137 64
= 1487 8430
= 1 741
refl 839
law 8433
subst 8432 839 419 959 8434
subst 8431 419 839 8435 2311
subst 2308 8335 8326 8429 8436
subst 2336 423 8326 8437 959
+ 419 3092
= 8333 8439
refl 8331
law 8441
subst 8440 839 419 959 8442
subst 8334 421 8326 8438 8443
+ 2879 137
= 1 8333
+ 137 2879
spec 2339 2879 2340
= 8333 1883
= 8332 1
* 2329 5
* 3247 17
= 8452 1
* 17 2259
* 122 2894
= 8455 1
* 2571 736
spec 3439 736 3440
* 69 736
* 522 730
= 8460 2886
refl 8459
law 8462
subst 8461 69 2571 3292 8463
= 1 8460
spec 3451 736 3452
subst 8465 8459 8454 8466 8463
subst 8456 8459 8457 8464 8467
subst 8456 8457 2879 8458 8468
* 17 768
* 122 1101
= 8471 302
refl 8470
law 8473
subst 8472 768 2259 2907 8474
spec 8415 5 8416
subst 8453 8470 8454 8475 8476
subst 8453 8454 2879 8469 8477
= 8332 3092
refl 8330
law 8480
subst 8479 839 2329 2889 8481
subst 8450 8451 2879 8478 8482
subst 8449 8330 2879 8483 8442
subst 8334 8447 8445 8448 8484
subst 8446 8331 8445 8485 8442
= 8318 1883
= 8317 1
= 8317 1074
refl 8324
law 8490
subst 8489 69 2571 3292 8491
subst 8488 2717 2879 2925 8492
refl 8325
law 8494
subst 8487 8324 2879 8493 8495
subst 8329 8447 8445 8448 8496
subst 8329 8445 8331 8486 8497
subst 8329 8331 8326 8444 8498
mp 8327 8328 8499
intro 8500
mp 8322 8323 8501
intro 8502
mp 8316 959 8503
intro 8504
gen 8505
mp 426 959 8506
intro 8507
dne 8508
mp 8307 959 8509
intro 8510
gen 8511
mp 429 959 8512
intro 8513
dne 8514
mp 1494 959 8515
intro 8516
gen 8517
mp 479 959 8518
intro 8519
dne 8520
intro 8521
intro 8522
gen 8523
gen 8524
gen 8525
gen 8526
mp 486 8300 8527
intro 8528
spec 6678 1 959
= 456 454
spec 6668 5 959
+ 137 766
= 1 8533
refl 454
law 8535
subst 8534 454 456 959 8536
mp 8531 8532 8537
intro 8538
mp 6670 8530 8539
intro 8540
mp 6680 959 8541
intro 8542
gen 8543
mp 459 959 8544
intro 8545
dne 8546
mp 6673 959 8547
intro 8548
gen 8549
mp 462 959 8550
intro 8551
dne 8552
intro 8553
gen 8554
gen 8555
gen 8556
mp 476 8529 8557
intro 8558
= 4786 8309
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
+ 727 2687
+ 736 2689
= 8567 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
* 727 143
+ 730 8576
= 8577 8309
imp 8578 89
all 8579
imp 8580 89
spec 8573 145 959
* 730 145
+ 736 8583
* 730 25
+ 137 8585
= 8584 8586
spec 8579 25 959
= 8577 1
+ 2426 746
+ 730 5022
+ 8591 732
= 8592 1
+ 419 1101
+ 8594 746
+ 736 2934
+ 8596 732
= 8597 1
+ 6683 1101
+ 736 732
+ 8600 2934
= 8601 1
+ 4776 1101
+ 419 2607
+ 8604 2934
= 8605 1
+ 2894 137
+ 2886 8607
* 727 145
+ 419 8609
= 1 8610
= 8610 1
+ 2886 2894
+ 137 8613
+ 4008 3660
+ 419 8615
= 8616 1
+ 137 2894
+ 2886 8618
+ 419 3660
+ 4008 8620
+ 4008 1
= 8621 8622
spec 2339 2894 2340
refl 8619
law 8625
subst 8623 8618 8607 8624 8626
+ 419 8622
+ 4008 1883
= 8628 8629
+ 736 8
+ 5 1909
= 8631 8632
all 8633
spec 34 137 959
spec 8634 2886 8635
spec 8630 2894 8636
subst 8617 8619 8608 8627 8637
= 8610 1883
= 8609 1
* 730 42
* 727 909
= 8642 1
+ 1074 1101
+ 2607 2934
= 8645 1
+ 2886 1101
+ 4008 2934
= 8648 8622
refl 8647
law 8650
subst 8649 1101 2894 3886 8651
= 8645 5103
refl 8644
law 8654
subst 8653 1074 2886 4024 8655
subst 8646 8647 8613 8652 8656
* 727 8
+ 2607 734
= 8658 8659
spec 4275 1 4276
spec 8660 17 8661
subst 8643 8644 8613 8657 8662
= 8609 734
refl 8585
law 8665
subst 8664 25 42 1678 8666
subst 8640 8641 8613 8663 8667
refl 8586
law 8669
subst 8639 8585 8613 8668 8670
subst 8612 8614 8608 8638 8671
subst 8611 8586 8608 8672 8670
+ 2886 137
+ 8674 2894
+ 4008 419
+ 8676 3660
= 8677 1
+ 8676 1
= 8679 8629
+ 5532 5
+ 8681 1
+ 5532 8
= 8682 8683
all 8684
spec 23 2886 959
spec 8685 137 8686
spec 8680 2894 8687
subst 8678 8619 8608 8627 8688
+ 8674 1101
+ 8676 2934
= 8691 8679
refl 8690
law 8693
subst 8692 1101 2894 3886 8694
= 8605 5103
= 8604 1
+ 137 2886
spec 2339 2886 2340
= 8604 1883
refl 4776
law 8701
subst 8700 1074 2886 4024 8702
subst 8697 8698 8674 8699 8703
refl 8603
law 8705
subst 8696 4776 8674 8704 8706
subst 8606 8690 8675 8695 8707
subst 8606 8675 8608 8689 8708
subst 8606 8608 8586 8673 8709
= 8601 5103
refl 8599
law 8712
subst 8711 6683 4776 959 8713
subst 8602 8603 8586 8710 8714
+ 8359 3646
= 1 8601
+ 8359 419
+ 8718 2894
+ 5894 736
+ 8720 3660
= 8721 1
+ 8359 3681
+ 5894 3683
+ 5894 1
= 8724 8725
refl 8723
law 8727
subst 8726 3681 3646 3689 8728
+ 8720 1
+ 5894 1909
= 8730 8731
+ 5901 5
+ 8733 1
+ 5901 8
= 8734 8735
all 8736
spec 23 8359 959
spec 8737 419 8738
spec 8732 2894 8739
subst 8722 8723 8716 8729 8740
+ 8718 1101
+ 8720 2934
= 8743 8730
refl 8742
law 8745
subst 8744 1101 2894 3886 8746
= 8600 1
+ 419 8359
spec 3687 8359 3688
= 8600 1909
spec 3884 5 3885
refl 6683
law 8753
subst 8751 746 8359 8752 8754
subst 8748 8749 8718 8750 8755
subst 8711 6683 8718 8756 8713
subst 8602 8742 8719 8747 8757
subst 8602 8719 8716 8741 8758
subst 8717 8599 8716 8759 8713
+ 3646 8359
+ 3930 5894
= 8762 1
+ 2894 8718
+ 3660 8725
+ 5894 3776
= 8765 8766
spec 3792 8359 3793
spec 8767 419 8768
+ 2894 8749
+ 736 5894
+ 3660 8771
= 8772 3776
refl 8770
law 8774
subst 8773 8749 8718 8750 8775
spec 3968 8359 3974
subst 8763 8770 8764 8776 8777
subst 8763 8764 8716 8769 8778
+ 3646 746
+ 3930 732
= 8781 3966
refl 8780
law 8783
subst 8782 746 8359 8752 8784
+ 1 732
= 8597 8786
= 8596 1
= 8596 1909
refl 8594
law 8790
subst 8789 1101 2894 3886 8791
subst 8788 3681 3646 3689 8792
refl 8595
law 8794
subst 8787 8594 3646 8793 8795
subst 8598 8780 8761 8785 8796
subst 8598 8761 8716 8779 8797
subst 8598 8716 8599 8760 8798
subst 8598 8599 8586 8715 8799
= 8592 8786
refl 8590
law 8802
subst 8801 2426 8594 959 8803
subst 8593 8595 8586 8800 8804
+ 3247 736
+ 8359 8806
= 1 8592
+ 8806 8359
* 137 727
+ 8810 730
+ 8811 5894
= 8812 1
+ 8359 736
+ 3247 8814
+ 8810 8725
+ 8810 1
+ 5894 8817
= 8816 8818
* 419 1244
+ 8820 8
+ 8820 1
+ 5 8822
= 8821 8823
all 8824
spec 34 3247 959
spec 8825 8359 8826
spec 8819 736 8827
+ 736 8359
+ 3247 8829
+ 730 5894
+ 8810 8831
= 8832 8817
spec 5724 8359 5725
refl 8830
law 8835
subst 8833 8829 8814 8834 8836
+ 8811 1
+ 8810 3697
= 8838 8839
+ 8820 5
+ 8841 1
= 8842 8821
all 8843
spec 23 3247 959
spec 8844 736 8845
spec 8840 8359 8846
subst 8813 8830 8815 8837 8847
subst 8813 8815 8807 8828 8848
+ 8806 746
+ 8811 732
= 8851 8838
refl 8850
law 8853
subst 8852 746 8359 8752 8854
= 8591 1
+ 736 3247
spec 5724 3247 5725
= 8591 3697
spec 3884 122 3885
refl 2426
law 8861
subst 8859 741 3247 8860 8862
subst 8856 8857 8806 8858 8863
subst 8801 2426 8806 8864 8803
subst 8593 8850 8809 8855 8865
subst 8593 8809 8807 8849 8866
subst 8808 8590 8807 8867 8803
+ 8359 3247
+ 736 8869
+ 5894 8810
+ 730 8871
= 8872 1
+ 8359 8857
+ 730 8810
+ 5894 8875
= 8876 8725
refl 8874
law 8878
subst 8877 8857 8806 8858 8879
+ 730 8725
+ 5894 3697
= 8881 8882
spec 5737 8359 5738
spec 8883 3247 8884
subst 8873 8874 8807 8880 8885
= 8577 3697
= 8576 1
* 730 909
* 727 861
= 8890 1
+ 746 741
+ 732 5022
= 8893 1
+ 8359 741
+ 5894 5022
= 8896 8725
refl 8895
law 8898
subst 8897 741 3247 8860 8899
+ 1 5022
= 8893 8901
refl 8892
law 8903
subst 8902 746 8359 8752 8904
subst 8894 8895 8869 8900 8905
* 727 25
+ 732 734
= 8907 8908
spec 4275 5 4276
spec 8909 122 8910
subst 8891 8892 8869 8906 8911
= 8576 734
refl 8583
law 8914
subst 8913 145 909 5834 8915
subst 8888 8889 8869 8912 8916
refl 8584
law 8918
subst 8887 8583 8869 8917 8919
subst 8589 8870 8807 8886 8920
subst 8589 8807 8590 8868 8921
subst 8589 8590 8586 8805 8922
mp 8587 8588 8923
intro 8924
mp 8581 8582 8925
intro 8926
mp 8575 959 8927
intro 8928
gen 8929
mp 8303 959 8930
intro 8931
dne 8932
mp 8566 959 8933
intro 8934
gen 8935
mp 8306 959 8936
intro 8937
dne 8938
mp 4783 959 8939
intro 8940
gen 8941
mp 426 959 8942
intro 8943
dne 8944
mp 4775 959 8945
intro 8946
gen 8947
mp 429 959 8948
intro 8949
dne 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
mp 452 8559 8957
intro 8958
+ 122 156
= 455 8960
imp 8961 89
all 8962
imp 8963 89
= 455 156
imp 8965 89
all 8966
imp 8967 89
= 422 1888
imp 8969 89
all 8970
imp 8971 89
= 422 137
imp 8973 89
all 8974
imp 8975 89
imp 8972 8976
imp 1937 8977
= 973 18
imp 8979 89
all 8980
imp 8981 89
= 973 17
imp 8983 89
all 8984
imp 8985 89
imp 8982 8986
imp 1980 8987
all 8988
spec 401 122 959
spec 8989 17 8990
spec 8978 158 8991
= 158 158
spec 8966 5 959
refl 158
law 8995
mp 8993 8994 8996
intro 8997
mp 8968 8992 8998
= 302 403
spec 8962 1 959
= 453 1
= 1 8960
refl 403
law 9004
subst 9003 403 404 959 9005
+ 0 453
= 1 9007
= 9007 1
+ 0 2905
spec 3 2905 959
= 9007 2
spec 3146 1 3147
refl 404
law 9014
subst 9012 302 2905 9013 9015
subst 9009 9010 2905 9011 9016
subst 9008 404 2905 9017 9015
subst 9002 2905 404 9018 9013
subst 9002 404 403 9006 9019
mp 9000 9001 9020
intro 9021
mp 8964 8999 9022
mp 480 959 9023
intro 9024
gen 9025
mp 407 959 9026
intro 9027
dne 9028
mp 384 959 9029
intro 9030
gen 9031
mp 410 959 9032
intro 9033
dne 9034
intro 9035
gen 9036
gen 9037
mp 418 8959 9038
intro 9039
= 302 1726
imp 9041 89
all 9042
imp 9043 89
= 455 17
imp 9045 89
all 9046
imp 9047 89
= 455 18
imp 9049 89
all 9050
imp 9051 89
imp 9052 1933
imp 9048 9053
= 422 17
imp 9055 89
all 9056
imp 9057 89
= 422 18
imp 9059 89
all 9060
imp 9061 89
imp 9062 1937
imp 9058 9063
all 9064
spec 396 17 959
spec 9065 1 9066
spec 9054 5 9067
mp 392 9068 959
spec 1673 1 4082
subst 1933 8 13 9070 959
mp 9044 9069 9071
intro 9072
intro 9073
gen 9074
gen 9075
gen 9076
mp 402 9040 9077
intro 9078
= 455 882
imp 9080 89
all 9081
= 422 122
imp 9083 89
all 9084
imp 9085 89
+ 2139 1
= 9087 137
imp 9088 89
all 9089
imp 9090 89
spec 97 137 959
subst 1980 0 17 5317 9092
intro 9093
+ 0 137
= 1830 9095
imp 9096 89
all 9097
imp 9098 89
= 2289 4514
imp 9100 89
all 9101
imp 9102 89
= 138 0
imp 9104 89
all 9105
imp 9106 89
imp 9103 9107
+ 1901 1
= 9109 18
imp 9110 89
all 9111
imp 9112 89
imp 9113 6275
all 9114
spec 176 17 959
spec 9115 0 9116
spec 9108 122 9117
= 9087 9095
imp 9119 89
all 9120
imp 9121 89
= 1830 2139
imp 9123 89
all 9124
imp 9125 89
+ 419 137
= 1844 9127
imp 9128 89
all 9129
imp 9130 89
+ 9127 1
= 9132 5
imp 9133 89
all 9134
imp 9135 89
imp 9136 1856
imp 9131 9137
+ 0 122
spec 1871 882 1872
spec 9138 9139 9140
= 863 882
= 1829 1
imp 9143 1856
spec 120 863 959
spec 9144 882 9145
= 1 2139
spec 2281 17 2282
refl 882
law 9149
subst 9147 882 863 9148 9150
mp 9142 9146 9151
mp 9126 9141 9152
= 138 9095
imp 9154 89
all 9155
imp 9156 89
= 9132 419
imp 9158 89
all 9159
imp 9160 89
imp 1887 9136
imp 9161 9162
+ 736 419
+ 9164 1
= 9165 17
imp 9166 89
all 9167
imp 9168 89
= 9165 5
imp 9170 89
all 9171
imp 9172 89
imp 118 9173
imp 9169 9174
all 9175
spec 135 882 959
spec 9176 122 9177
spec 9163 9139 9178
mp 9091 9179 959
= 122 9139
imp 1233 1887
spec 120 122 959
spec 9182 9139 9183
= 1 9095
spec 3 122 959
refl 9139
law 9187
subst 9185 9139 122 9186 9188
mp 9181 9184 9189
mp 9157 9180 9190
mp 9122 9153 9191
mp 9099 9118 9192
mp 4371 4500 9193
mp 295 9094 9194
intro 9195
= 7091 137
imp 9197 89
all 9198
imp 9199 89
= 9087 420
imp 9201 89
all 9202
imp 9203 89
= 9132 839
imp 9205 89
all 9206
imp 9207 89
+ 839 1
= 9209 5
imp 9210 89
all 9211
imp 9212 89
imp 9213 9136
imp 9208 9214
spec 9176 455 9177
spec 9215 122 9216
= 882 455
= 2139 1
imp 9219 9136
spec 120 882 959
spec 9220 455 9221
= 1 420
refl 455
law 9224
subst 9223 455 882 959 9225
mp 9218 9222 9226
mp 9204 9217 9227
= 6380 137
imp 9229 89
all 9230
imp 9231 89
= 7091 766
imp 9233 89
all 9234
imp 9235 89
= 9209 765
imp 9237 89
all 9238
imp 9239 89
+ 765 1
= 9241 5
imp 9242 89
all 9243
imp 9244 89
imp 9245 9213
imp 9240 9246
+ 741 1
= 9248 17
imp 9249 89
all 9250
imp 9251 89
= 9248 5
imp 9253 89
all 9254
imp 9255 89
imp 118 9256
imp 9252 9257
all 9258
spec 135 455 959
spec 9259 453 9260
spec 9247 122 9261
= 1909 736
imp 9263 89
all 9264
imp 9265 89
= 9209 768
imp 9267 89
all 9268
imp 9269 89
imp 118 9270
imp 9266 9271
= 3697 730
imp 9273 89
all 9274
imp 9275 89
+ 1101 1
= 9277 746
imp 9278 89
all 9279
imp 9280 89
imp 118 9281
imp 9276 9282
all 9283
= 5734 122
imp 9285 89
all 9286
imp 9287 89
+ 732 1
= 9289 158
imp 9290 89
all 9291
imp 9292 89
imp 118 9293
imp 9288 9294
all 9295
all 9296
spec 167 137 959
spec 9297 137 9298
spec 9284 1 9299
spec 9272 5 9300
spec 102 137 959
mp 1898 9301 9302
mp 214 9303 7871
mp 9236 9262 9304
= 453 122
= 766 1
imp 9307 9245
spec 120 453 959
spec 9308 122 9309
mp 9306 9310 959
mp 9232 9305 9311
mp 9200 9228 9312
mp 9091 9196 9313
mp 9086 959 9314
intro 9315
= 973 137
imp 9317 89
all 9318
imp 9319 89
spec 9318 1 959
= 1696 2139
+ 1 768
= 9323 2280
= 768 137
imp 9324 9325
+ 1 1101
= 9327 13
= 1101 5
imp 9328 9329
all 9330
spec 46 422 959
spec 9331 122 9332
spec 9326 137 9333
= 1954 1
+ 766 422
+ 765 768
= 9337 1
* 419 25
* 736 145
= 9340 1
= 9340 973
refl 9339
law 9343
subst 9342 25 5 959 9344
subst 9341 420 2139 959 9345
= 1 9340
* 736 123
+ 765 973
= 9348 9349
* 730 8
+ 746 1074
= 9351 9352
all 9353
spec 74 419 959
spec 9354 17 9355
spec 9350 1 9356
subst 9347 9339 9336 9357 9344
subst 9338 9339 2139 9346 9358
= 1954 9323
= 1 765
refl 766
law 9362
subst 9361 766 137 959 9363
refl 1696
law 9365
subst 9360 137 766 9364 9366
subst 9335 9336 2139 9359 9367
mp 9322 9334 9368
mp 9083 9321 9369
intro 9370
mp 9320 959 9371
intro 9372
gen 9373
mp 117 959 9374
intro 9375
dne 9376
mp 9086 959 9377
intro 9378
mp 210 9316 9379
intro 9380
dne 9381
mp 9086 959 9382
intro 9383
gen 9384
mp 9082 959 9385
intro 9386
dne 9387
mp 9048 959 9388
intro 9389
gen 9390
mp 383 959 9391
intro 9392
dne 9393
intro 9394
intro 9395
gen 9396
gen 9397
gen 9398
mp 397 9079 9399
intro 9400
mp 364 959 959
intro 9402
intro 9403
mp 366 959 9404
intro 9405
dne 9406
mp 235 959 959
intro 9408
intro 9409
mp 363 9407 9410
intro 9411
dne 9412
mp 235 959 9413
mp 366 959 6169
intro 9415
dne 9416
mp 354 959 9417
mp 358 6159 959
mp 354 9419 959
intro 9420
intro 9421
gen 9422
mp 370 9418 9423
intro 9424
mp 373 9414 9425
intro 9426
intro 9427
gen 9428
gen 9429
gen 9430
mp 380 9401 9431
intro 9432
+ 17 51
+ 9434 1
= 9435 3899
imp 9436 89
all 9437
imp 9438 89
= 2289 18
imp 9440 89
all 9441
imp 9442 89
imp 9443 1819
all 9444
spec 176 5 959
spec 9445 1 9446
spec 174 51 9447
= 179 3899
imp 9449 89
all 9450
imp 9451 89
= 9435 178
imp 9453 89
all 9454
imp 9455 89
+ 122 51
+ 9457 1
= 9458 258
imp 9459 89
all 9460
imp 9461 89
= 9458 5
imp 9463 89
all 9464
imp 9465 89
imp 1659 9466
imp 9462 9467
+ 137 51
+ 9469 1
= 9470 17
imp 9471 89
all 9472
imp 9473 89
= 9470 5
imp 9475 89
all 9476
imp 9477 89
imp 118 9478
imp 9474 9479
all 9480
spec 135 3899 959
spec 9481 6 9482
spec 9468 3896 9483
= 3899 6
= 9434 1
imp 9486 9466
spec 120 3899 959
spec 9487 6 9488
= 1 178
= 178 1
spec 1673 51 4082
= 1 9434
s 2026
= 9494 203
refl 3904
law 9496
subst 9495 2148 5 2151 9497
addS 5 0
law 9499
subst 9486 3904 6 9498 9500
refl 3899
law 9502
subst 9493 3899 6 9501 9503
subst 9491 3899 3726 9492 9504
refl 6
law 9506
subst 9490 6 3726 9505 9507
subst 9486 3726 6 9508 9492
mp 9485 9489 9509
mp 9456 9484 9510
= 7 3899
imp 9512 89
all 9513
imp 9514 89
imp 196 1659
imp 7316 9516
spec 1668 203 1669
spec 9517 3896 9518
mp 183 9519 959
= 203 3896
imp 3895 196
spec 120 203 959
spec 9522 3896 9523
subst 3900 3896 246 3898 3915
subst 3895 246 3896 9525 3917
mp 9521 9524 9526
mp 9515 9520 9527
mp 9452 9511 9528
mp 9439 9448 9529
intro 9530
gen 9531
gen 9532
mp 350 9433 9533
intro 9534
imp 314 89
all 9536
imp 9537 89
imp 6877 89
all 9539
imp 9540 89
spec 9539 1 959
imp 527 6877
imp 594 6903
all 9544
imp 6997 6930
all 9546
all 9547
spec 318 122 959
spec 9548 17 9549
spec 9545 5 9550
spec 9543 1 9551
mp 285 9552 959
mp 314 9542 9553
intro 9554
mp 9541 959 9555
intro 9556
gen 9557
mp 287 959 9558
intro 9559
dne 9560
mp 9538 959 9561
intro 9562
gen 9563
mp 290 7897 9564
intro 9565
dne 9566
mp 345 959 9567
intro 9568
= 5 5
imp 201 9570
+ 59 17
= 9572 17
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 196 9577
imp 9578 89
imp 250 9579
imp 9580 89
imp 9571 9581
imp 9582 89
spec 343 5 959
intro 6199
mp 9571 959 9585
mp 9580 9586 7962
intro 9587
mp 9583 9584 9588
intro 9589
mp 345 959 9590
intro 9591
mp 202 9569 9592
intro 9593
dne 9594
gen 9595
gen 9596
mp 347 9535 9597
intro 9598
mp 297 959 7985
mp 280 959 7979
spec 305 5 959
mp 284 959 7012
intro 9603
dne 9604
mp 282 9602 9605
intro 9606
mp 307 9601 9607
intro 9608
intro 9609
mp 311 9600 9610
intro 9611
intro 9612
gen 9613
gen 9614
gen 9615
gen 9616
mp 319 9599 9617
intro 9618
spec 251 1 959
mp 250 9620 959
imp 6791 89
all 9622
imp 9623 89
imp 6804 89
all 9625
imp 9626 89
subst 321 5 203 959 6199
= 7 178
imp 9629 89
all 9630
imp 9631 89
+ 7332 5
= 9633 137
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9632 9638
imp 9639 89
imp 9640 89
all 9641
spec 275 1 959
spec 274 17 9643
+ 7343 1
= 9645 419
imp 9646 89
imp 6502 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
= 7 555
imp 9656 89
all 9657
imp 9658 89
+ 560 1
= 9660 736
imp 9661 89
imp 9659 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
spec 9668 1 959
= 179 258
imp 9672 89
all 9673
imp 9674 89
imp 9675 9635
imp 9676 89
spec 9650 5 959
mp 9675 959 959
mp 9634 9679 959
intro 9680
mp 9677 9678 9681
intro 9682
mp 9652 9671 9683
intro 9684
mp 9670 959 9685
intro 9686
gen 9687
mp 9636 959 9688
intro 9689
dne 9690
intro 9691
mp 9637 959 959
intro 9693
intro 9694
mp 9639 959 9695
intro 9696
dne 9697
mp 9637 9692 9698
intro 9699
mp 9632 959 959
intro 9701
intro 9702
mp 9639 959 9703
intro 9704
dne 9705
mp 9632 9700 9706
intro 9707
mp 9640 9708 959
mp 9655 959 9709
intro 9710
gen 9711
mp 9642 9644 9712
intro 9713
dne 9714
subst 9627 203 5 9628 9715
mp 9624 959 9716
intro 9717
gen 9718
mp 206 9621 9719
intro 9720
dne 9721
intro 9722
gen 9723
gen 9724
mp 294 9619 9725
intro 9726
= 264 178
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 262 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 274 9737
all 9738
= 9633 0
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9632 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
ind 274
+ 58 0
= 9751 0
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 256 9756
imp 9757 89
spec 9747 0 959
spec 256 1 959
mp 256 959 9760
* 203 0
+ 9762 0
= 9763 0
spec 9753 0 959
* 6 0
+ 9766 0
= 9767 1
mul0 203
law 9769
add0 9762
law 9771
subst 9768 9762 0 9770 9772
mp 9764 9765 9773
intro 9774
mp 9755 9761 9775
intro 9776
mp 9758 9759 9777
intro 9778
mp 9749 9750 9779
+ 563 5
= 9781 258
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 6502 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
mp 268 959 959
intro 9792
intro 9793
mp 270 959 9794
intro 9795
dne 9796
* 555 1
+ 9798 5
= 9799 553
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9659 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
= 6 258
imp 9810 89
s 178
+ 9812 1
= 9813 553
imp 9814 89
all 9815
imp 9816 89
+ 563 178
= 9818 258
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
spec 9807 6 959
= 179 553
imp 9827 89
all 9828
imp 9829 89
imp 9491 89
s 258
+ 9832 1
= 9833 5
imp 9834 89
all 9835
imp 9836 89
imp 9831 9837
imp 1659 9838
spec 220 6 959
spec 9839 258 9840
mp 9830 9841 959
mp 9811 9842 959
mp 9817 959 9843
+ 263 6
= 9845 178
spec 9820 1 959
+ 560 178
= 9848 1
s 264
+ 560 17
s 9851
= 9852 203
refl 9850
law 9854
subst 9853 264 17 959 9855
addS 263 5
law 9857
subst 9849 9850 178 9856 9858
mp 9846 9847 9859
intro 9860
mp 9822 9844 9861
intro 9862
mp 9825 9826 9863
intro 9864
mp 9809 959 9865
intro 9866
+ 563 0
= 9868 258
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 1581 9873
imp 9874 89
spec 9807 0 959
spec 256 122 959
mp 1581 959 9877
* 258 203
+ 9879 0
= 9880 178
spec 9870 203 959
+ 7755 0
= 9883 1
+ 263 258
= 7598 1
+ 64 1
+ 64 178
= 9887 9888
= 1 553
subst 9490 6 258 959 9507
refl 258
law 9892
subst 9890 258 6 9891 9893
+ 58 6
refl 9895
law 9896
subst 9889 6 258 9894 9897
subst 9886 9845 178 9859 9898
mulS 258 1
law 9900
add0 9879
law 9902
subst 9884 9879 9885 9901 9903
subst 9884 9885 178 9899 9904
mp 9881 9882 9905
intro 9906
mp 9872 9878 9907
intro 9908
mp 9875 9876 9909
intro 9910
mp 9809 959 9911
intro 9912
mp 9811 9867 9913
intro 9914
dne 9915
mp 9809 959 9916
intro 9917
gen 9918
mp 267 9797 9919
intro 9920
dne 9921
intro 9922
mp 262 959 959
intro 9924
intro 9925
mp 270 959 9926
intro 9927
dne 9928
mp 262 9923 9929
mp 9791 959 9930
intro 9931
gen 9932
mp 273 959 9933
intro 9934
dne 9935
intro 9936
gen 9937
mp 9739 9780 9938
gen 9939
mp 276 9727 9940
intro 9941
gen 1144
mp 257 9942 9943
intro 9944
spec 208 1 959
mp 202 9946 7960
intro 9947
gen 9948
mp 252 9945 9949
intro 9950
spec 97 1 959
mp 97 959 9952
mp 92 959 1126
intro 959
intro 9955
gen 9956
mp 238 9954 9957
intro 9958
mp 241 9953 9959
intro 9960
gen 9961
mp 245 9951 9962
intro 9963
spec 224 1 959
spec 223 0 9965
mp 229 9966 959
mp 107 9967 1143
intro 9968
gen 9969
mp 231 9964 9970
intro 9971
spec 1668 1 1669
spec 1728 5 9973
imp 597 1659
imp 131 9975
spec 220 5 959
spec 9976 1 9977
mp 118 9978 959
mp 197 9979 959
mp 196 9974 9980
mp 214 9981 959
mp 1753 1754 9982
intro 9983
dne 9984
intro 9985
intro 9986
gen 9987
gen 9988
mp 225 9972 9989
intro 9990
mp 202 9946 959
= 554 122
imp 9993 89
all 9994
imp 9995 89
spec 9994 1 959
+ 553 5
= 9998 1
= 1 143
refl 145
law 10001
subst 10000 145 17 959 10002
subst 296 17 145 10003 4503
= 9998 138
+ 51 1675
+ 122 203
+ 137 6
= 1 10008
= 10008 1
+ 122 246
+ 137 3726
= 10012 1
+ 51 123
+ 51 1888
= 10015 246
spec 2281 1 2282
refl 10014
law 10018
subst 10016 123 1675 10017 10019
+ 137 246
+ 51 138
= 10021 10022
+ 419 8
+ 5 1883
= 10024 10025
all 10026
spec 34 122 959
spec 10027 51 10028
spec 10023 1 10029
subst 10013 10014 10006 10020 10030
= 10008 138
refl 10007
law 10033
subst 10032 203 246 3917 10034
subst 10010 10011 10006 10031 10035
subst 10009 10007 10006 10036 10034
+ 51 122
+ 10038 1
+ 51 137
+ 10040 5
= 10041 1
+ 10040 1
= 10043 10022
+ 3726 1
+ 51 8
= 10045 10046
all 10047
spec 23 51 959
spec 10048 122 10049
spec 10044 1 10050
subst 10042 10014 10006 10020 10051
= 9998 13
= 553 1
spec 2281 51 2282
= 1 9469
= 9469 1
s 2027
s 2183
= 10059 203
refl 10058
law 10061
subst 10060 2027 122 6834 10062
addS 122 0
law 10064
subst 10057 10058 258 10063 10065
refl 9457
law 10067
subst 10056 9457 258 10066 10068
subst 10054 9457 10038 10055 10069
refl 575
law 10071
subst 10053 258 10038 10070 10072
subst 9999 10039 10006 10052 10073
subst 9999 10006 10007 10037 10074
subst 10005 203 5 9628 10075
subst 9999 145 17 10004 10076
mp 1442 9997 10077
intro 10078
mp 9996 959 10079
intro 10080
gen 10081
mp 206 9992 10082
intro 10083
dne 10084
mp 1445 959 10085
intro 10086
= 122 123
subst 10088 0 1 2033 2041
subst 2020 25 5 959 10089
mp 37 959 10090
intro 10091
dne 10092
mp 1445 959 10093
intro 10094
mp 202 10087 10095
intro 10096
dne 10097
mp 1445 959 10098
intro 10099
gen 10100
mp 117 959 10101
intro 10102
dne 10103
intro 10104
intro 10105
gen 10106
gen 10107
mp 221 9991 10108
intro 10109
imp 196 89
= 8 178
imp 10112 89
all 10113
imp 10114 89
imp 10111 10115
all 10116
imp 216 10117
all 10118
imp 107 89
imp 10120 229
all 10121
ind 216
mp 107 959 1143
intro 10124
dne 10125
intro 10126
gen 10127
mp 10122 10123 10128
= 8 553
imp 10130 89
all 10131
imp 10132 89
spec 185 1 959
spec 184 17 10134
imp 1655 89
imp 10136 6489
spec 10137 1 959
imp 1655 7287
spec 185 17 959
spec 10139 1 10140
mp 131 10141 959
subst 1585 203 5 9628 10142
mp 1445 959 10143
intro 10144
mp 1789 10138 10145
mp 1620 10135 10146
subst 10133 203 5 9628 10147
mp 6423 959 10148
intro 10149
gen 10150
mp 206 9992 10151
intro 10152
dne 10153
mp 10115 959 10154
intro 10155
= 8 258
imp 10157 89
all 10158
imp 10159 89
spec 107 6 959
subst 10160 0 1 2033 10161
mp 10115 959 10162
intro 10163
mp 202 10156 10164
intro 10165
dne 10166
intro 10167
gen 10168
intro 10169
gen 10170
mp 10119 10129 10171
mp 217 10110 10172
intro 10173
= 203 0
imp 10175 89
= 6 203
imp 10177 89
all 10178
imp 10179 89
imp 10176 10180
imp 208 10181
all 10182
imp 7938 89
= 0 203
imp 10185 89
all 10186
imp 10187 89
imp 10184 10188
ind 208
mp 7938 959 5302
intro 10191
dne 10192
intro 10193
mp 10189 10190 10194
= 203 203
spec 10178 1 959
refl 203
law 10198
mp 10196 10197 10199
intro 10200
intro 10201
intro 10202
gen 10203
mp 10183 10195 10204
mp 209 10174 10205
intro 10206
mp 196 9974 959
spec 120 1 959
spec 119 5 10209
subst 321 5 1 959 6199
mp 2030 10210 10211
mp 214 10208 10212
mp 1753 1754 10213
intro 10214
intro 10215
gen 10216
gen 10217
mp 200 10207 10218
intro 10219
nz 1
law 10221
+ 5 203
= 10223 2148
+ 1 6
= 10225 3902
= 6 0
imp 10226 10227
+ 1 178
= 10229 13
= 178 5
imp 10230 10231
all 10232
spec 46 203 959
spec 10233 0 10234
spec 10228 5 10235
+ 17 6
= 10237 1
+ 178 5
= 10239 1
subst 10240 5 2148 2154 959
+ 51 13
= 1 10239
+ 51 17
+ 10244 5
= 10245 1
+ 51 18
= 10247 246
refl 10046
law 10249
subst 10248 8 13 9070 10250
+ 10244 1
+ 51 25
= 10252 10253
spec 10048 5 10049
spec 10254 1 10255
subst 10246 10046 10242 10251 10256
= 10239 13
refl 7
law 10259
subst 10258 6 3726 9505 10260
subst 10240 10045 10242 10257 10261
subst 10243 7 10242 10262 10260
+ 5 246
+ 17 3726
= 10265 1
+ 17 246
= 10267 10253
spec 3752 51 3753
spec 10268 1 10269
subst 10266 10046 10242 10251 10270
= 10237 25
refl 10223
law 10273
subst 10272 203 246 3917 10274
subst 10238 10264 10242 10271 10275
subst 10238 10242 7 10263 10276
subst 10238 7 2148 10241 10277
mp 10224 10236 10278
mp 10175 10222 10279
mp 89 959 10280
intro 10281
gen 10282
mp 189 959 10283
intro 10284
dne 10285
intro 10286
gen 10287
mp 192 10220 10288
intro 10289
spec 7314 1 959
+ 258 5
= 10292 203
subst 321 5 25 2006 6199
= 10292 1
+ 51 42
s 25
s 145
= 1 10298
= 10298 1
+ 42 51
+ 909 51
= 10302 1
+ 1 10244
= 10264 10046
spec 34 1 959
spec 33 51 10306
spec 10305 17 10307
+ 1 9434
+ 5 9457
= 10310 8
spec 1676 51 1677
refl 10309
law 10313
subst 10311 9434 10244 10312 10314
= 1755 3750
spec 23 1 959
spec 22 17 10317
spec 10316 51 10318
subst 10303 10309 10304 10315 10319
subst 10303 10304 10296 10308 10320
s 42
= 1 10302
+ 42 0
s 10324
+ 909 0
s 10326
= 10327 203
add0 42
law 10329
refl 10325
law 10331
subst 10328 10324 42 10330 10332
addS 42 0
law 10334
subst 10303 10325 10322 10333 10335
refl 10301
law 10337
subst 10323 10301 10322 10336 10338
= 10298 203
refl 10297
law 10341
subst 10340 25 42 1678 10342
subst 10300 10322 10301 10339 10343
subst 10300 10301 10296 10321 10344
subst 10299 10297 10296 10345 10342
+ 10038 5
= 10347 1
+ 51 145
= 10349 246
refl 10253
law 10351
subst 10350 25 42 1678 10352
= 10039 10014
spec 10048 17 10049
spec 10354 1 10355
subst 10348 10253 10296 10353 10356
= 10292 13
= 258 1
= 1 9457
= 9457 1
= 10058 203
refl 9494
law 10363
subst 10362 2026 17 2040 10364
addS 17 0
law 10366
subst 10361 9494 178 10365 10367
refl 9434
law 10369
subst 10360 9434 178 10368 10370
subst 10359 9434 10244 10312 10371
refl 179
law 10373
subst 10358 178 10244 10372 10374
subst 10295 10252 10296 10357 10375
subst 10295 10296 10297 10346 10376
subst 10293 25 5 10294 10377
mp 180 10291 10378
intro 10379
mp 7316 959 10380
intro 10381
gen 10382
mp 117 959 10383
intro 10384
dne 10385
intro 10386
gen 10387
gen 10388
mp 186 10290 10389
intro 10390
spec 140 1 959
+ 123 5
= 10393 18
= 2289 123
= 1888 122
imp 10395 10396
= 1900 8
= 1899 5
imp 10398 10399
all 10400
spec 40 123 959
spec 10401 17 10402
spec 10397 5 10403
+ 1888 17
= 10405 1
+ 1 909
+ 143 5
= 1 10408
= 10408 1
+ 861 5
= 10411 1
+ 5 1675
spec 3752 1 3753
spec 32 122 10414
+ 17 1888
= 10416 25
refl 3750
law 10418
subst 10417 123 1675 10017 10419
+ 17 138
= 1764 10421
spec 3804 122 3805
spec 10422 1 10423
subst 10412 3750 10413 10420 10424
subst 10412 10413 10407 10415 10425
= 10408 13
refl 169
law 10428
subst 10427 145 909 5834 10429
subst 10410 1755 10407 10426 10430
subst 10409 169 10407 10431 10429
+ 1675 5
+ 1625 17
= 10434 1
+ 1 145
+ 5 143
= 10437 8
refl 10436
law 10439
subst 10438 145 909 5834 10440
+ 1625 1
= 10442 2269
spec 22 122 10317
spec 10443 5 10444
subst 10435 10436 10407 10441 10445
= 10405 42
refl 10393
law 10448
subst 10447 123 1675 10017 10449
subst 10406 10433 10407 10446 10450
subst 10406 10407 169 10432 10451
subst 10406 169 18 959 10452
mp 10394 10404 10453
mp 124 10392 10454
intro 10455
mp 142 959 10456
intro 10457
gen 10458
mp 172 959 10459
intro 10460
dne 10461
intro 10462
gen 10463
gen 10464
gen 10465
mp 177 10391 10466
intro 10467
+ 743 1
= 10469 156
imp 10470 89
all 10471
imp 10472 89
+ 1303 1
= 10474 743
imp 10475 89
all 10476
imp 10477 89
+ 3094 455
+ 743 10479
= 10480 156
spec 10476 10479 959
+ 809 64
+ 1303 10483
= 10484 2905
= 1 1914
refl 1901
law 10487
subst 10486 1901 137 959 10488
subst 1358 137 1901 10489 7440
* 1914 5
+ 809 10491
+ 1303 10492
* 1914 1
= 10493 10494
= 1 1888
refl 123
law 10497
subst 10496 123 17 959 10498
subst 296 17 123 10499 4503
= 10493 1
+ 3094 3262
+ 2253 10502
+ 64 10503
* 1901 123
* 1914 1888
= 1 10506
= 10506 1
* 1632 1675
+ 17 736
* 10510 1625
= 10511 1
+ 64 3094
+ 2253 3262
+ 10513 10514
+ 2571 809
+ 2259 3341
+ 10516 10517
= 10518 1
+ 3094 10514
+ 64 10520
+ 809 10517
+ 2571 10522
= 10523 3671
+ 809 2264
+ 809 1
+ 2259 10526
= 10525 10527
+ 3262 8
+ 5 3263
= 10529 10530
all 10531
spec 34 3094 959
spec 10532 2253 10533
spec 10528 3262 10534
refl 10521
law 10536
subst 10524 10520 10503 10535 10537
+ 10516 1
+ 2571 10526
= 10539 10540
spec 3998 3094 3999
spec 10541 10514 10542
subst 10519 10521 10504 10538 10543
* 5 1675
* 419 1675
+ 10545 10546
* 17 1625
* 736 1625
+ 10548 10549
= 10550 1
+ 10513 10546
+ 10516 10549
= 10553 10539
= 10549 1
+ 422 743
+ 768 1303
= 10557 1
+ 2253 743
+ 2259 1303
= 10560 2264
refl 10559
law 10562
subst 10561 743 3262 5681 10563
+ 1 1303
= 10557 10565
refl 10556
law 10567
subst 10566 422 2253 2301 10568
subst 10558 10559 10514 10564 10569
* 736 8
+ 768 973
= 10571 10572
spec 9354 1 9355
spec 10573 122 10574
subst 10555 10556 10514 10570 10575
refl 10552
law 10577
subst 10554 10546 10514 10576 10578
+ 1 10549
= 10550 10580
= 10548 1
+ 59 3094
+ 69 809
+ 1 809
= 10584 10585
= 70 3092
spec 66 5 959
spec 10587 1 10588
refl 10583
law 10590
subst 10586 59 64 10589 10591
* 122 8
+ 158 302
= 10593 10594
all 10595
spec 74 5 959
spec 10596 1 10597
spec 72 122 10598
subst 10582 10583 10513 10592 10599
refl 10547
law 10601
subst 10581 10545 10513 10600 10602
subst 10551 10552 10515 10579 10603
* 10510 1
+ 70 973
= 10605 10606
* 145 1
+ 302 59
= 10608 10609
all 10610
spec 80 5 959
spec 10611 419 10612
spec 10607 1675 10613
subst 10512 10547 10515 10604 10614
subst 10512 10515 10504 10544 10615
* 1632 123
* 10510 1888
= 10618 10605
refl 10617
law 10620
subst 10619 123 1675 10017 10621
* 1 1888
= 10506 10623
spec 3687 5 3688
refl 10505
law 10626
subst 10624 1901 1632 10625 10627
subst 10508 10617 10509 10622 10628
subst 10508 10509 10504 10616 10629
subst 10507 10505 10504 10630 10627
+ 2253 3094
+ 64 10632
+ 3262 10633
+ 2259 809
+ 2571 10635
+ 3341 10636
= 10637 1
+ 3262 10632
+ 64 10639
+ 3341 10635
+ 2571 10641
= 10642 3671
= 10641 1
+ 3262 3094
+ 2253 10645
+ 3341 809
+ 2259 10647
= 10648 2264
+ 3341 1
+ 1 3341
= 10650 10651
spec 15 3262 959
spec 10652 3094 10653
refl 10646
law 10655
subst 10649 10645 10502 10654 10656
+ 3341 2264
+ 2259 10650
= 10658 10659
* 419 730
+ 10661 8
+ 10661 1
+ 5 10663
= 10662 10664
all 10665
spec 34 3262 959
spec 10666 2253 10667
spec 10660 3094 10668
subst 10644 10646 10503 10657 10669
refl 10640
law 10671
subst 10643 10639 10503 10670 10672
+ 3341 3671
+ 2571 10650
= 10674 10675
spec 10666 64 10667
spec 10676 10632 10677
subst 10638 10640 10504 10673 10678
* 1901 1
+ 3094 10680
+ 3262 10681
+ 3341 10492
= 10683 10650
= 10492 1
+ 64 2253
+ 3094 10686
+ 2571 2259
+ 809 10688
= 10689 1
+ 3094 2253
+ 64 10691
+ 809 2259
+ 2571 10693
= 10694 3671
= 10526 10585
spec 15 3094 959
spec 10696 2253 10697
refl 10692
law 10699
subst 10695 10691 10632 10698 10700
+ 809 3671
= 10702 10540
spec 10532 64 10533
spec 10703 2253 10704
subst 10690 10692 10633 10701 10705
= 10492 10526
= 10491 1
* 1632 1
* 10510 5
= 10710 1
+ 59 422
+ 69 768
= 10713 1
+ 64 422
+ 2571 768
= 10716 3671
refl 10715
law 10718
subst 10717 422 2253 2301 10719
= 10713 9323
refl 10712
law 10722
subst 10721 59 64 10589 10723
subst 10714 10715 10686 10720 10724
spec 10607 1 10613
subst 10711 10712 10686 10725 10726
= 10491 64
refl 10680
law 10729
subst 10728 1901 1632 10625 10730
subst 10708 10709 10686 10727 10731
refl 10681
law 10733
subst 10707 10680 10686 10732 10734
subst 10685 10687 10633 10706 10735
refl 10682
law 10737
subst 10684 10681 10633 10736 10738
+ 1 10492
= 10493 10740
+ 743 10681
refl 10742
law 10743
subst 10741 743 3262 5681 10744
subst 10501 10682 10634 10739 10745
subst 10501 10634 10504 10679 10746
subst 10501 10504 10505 10631 10747
subst 10495 123 17 10500 10748
subst 10485 1901 137 10490 10749
mp 10481 10482 10750
intro 10751
mp 10478 959 10752
intro 10753
gen 10754
mp 126 959 10755
intro 10756
dne 10757
mp 10473 959 10758
intro 10759
gen 10760
mp 141 959 10761
intro 10762
dne 10763
intro 10764
intro 10765
gen 10766
gen 10767
gen 10768
gen 10769
mp 168 10468 10770
intro 10771
+ 419 122
+ 10773 1
= 10774 143
imp 10775 89
all 10776
imp 10777 89
+ 736 137
+ 10779 1
= 10780 10773
imp 10781 89
all 10782
imp 10783 89
+ 10773 8
= 10785 143
spec 10782 8 959
+ 10779 18
= 10788 1675
= 10788 1915
= 10788 1
+ 5 2218
+ 1 10792
+ 1901 123
+ 1914 1888
= 1 10795
= 10795 1
+ 1632 1675
+ 10510 1625
= 10799 1
+ 1 2218
+ 5 10801
spec 32 2218 10414
+ 419 1675
+ 5 10804
+ 736 1625
+ 17 10806
= 10807 25
= 10806 1
+ 1 10773
+ 5 10779
= 10811 8
spec 3687 122 3688
refl 10810
law 10814
subst 10812 10773 2218 10813 10815
spec 3700 1 3701
spec 8633 122 10817
subst 10809 10810 10801 10816 10818
refl 10805
law 10820
subst 10808 10804 10801 10819 10821
+ 10510 1
= 10823 3694
spec 3804 419 3805
spec 10824 1675 10825
subst 10800 10805 10802 10822 10826
subst 10800 10802 10793 10803 10827
+ 1632 123
+ 10510 1888
= 10830 10823
refl 10829
law 10832
subst 10831 123 1675 10017 10833
+ 1 1888
= 10795 10835
refl 10794
law 10837
subst 10836 1901 1632 10625 10838
subst 10797 10829 10798 10834 10839
subst 10797 10798 10793 10828 10840
subst 10796 10794 10793 10841 10838
+ 2218 13
+ 2228 1726
= 10844 1
+ 1 1632
+ 122 10846
+ 5 10510
+ 137 10848
= 10849 1
+ 122 1632
+ 1 10851
+ 137 10510
+ 5 10853
= 10854 8
+ 137 25
= 10856 10421
spec 10027 5 10028
spec 10857 419 10858
refl 10852
law 10860
subst 10855 10851 10792 10859 10861
spec 10027 1 10028
spec 2270 1632 10863
subst 10850 10852 10793 10862 10864
+ 419 13
+ 122 10866
+ 736 1726
+ 137 10868
= 10869 138
= 10868 1
+ 1 1901
+ 5 1914
= 10873 8
refl 10872
law 10875
subst 10874 1901 1632 10625 10876
spec 8633 5 10817
subst 10871 10872 10846 10877 10878
refl 10867
law 10880
subst 10870 10866 10846 10879 10881
+ 2228 1
+ 137 1909
= 10883 10884
= 9109 10024
all 10886
spec 23 122 959
spec 10887 419 10888
spec 10885 13 10889
subst 10845 10867 10847 10882 10890
subst 10845 10847 10793 10865 10891
+ 2218 8
+ 2228 18
= 10894 10883
refl 10893
law 10896
subst 10895 8 13 9070 10897
+ 1 18
= 10788 10899
refl 10785
law 10901
subst 10900 10773 2218 10813 10902
subst 10791 10893 10843 10898 10903
subst 10791 10843 10793 10892 10904
subst 10791 10793 10794 10842 10905
subst 10790 123 17 10500 10906
subst 10789 1901 137 10490 10907
mp 10786 10787 10908
intro 10909
mp 10784 959 10910
intro 10911
gen 10912
mp 126 959 10913
intro 10914
dne 10915
mp 10778 959 10916
intro 10917
gen 10918
mp 141 959 10919
intro 10920
dne 10921
intro 10922
intro 10923
gen 10924
gen 10925
gen 10926
gen 10927
mp 155 10772 10928
intro 10929
= 2268 17
spec 6377 8 959
+ 419 18
= 10933 1
= 10933 13
= 1 1899
refl 1888
law 10937
subst 10936 1888 122 959 10938
refl 122
law 10940
subst 1315 122 1888 10939 10941
+ 1 1625
+ 1899 5
= 1 10944
= 10944 1
+ 1776 5
= 10947 1
+ 5 2280
spec 32 137 10414
+ 17 1901
= 10951 25
spec 2339 1 2340
refl 2269
law 10954
subst 10952 138 2280 10953 10955
+ 17 1883
= 1777 10957
spec 3804 137 3805
spec 10958 1 10959
subst 10948 2269 10949 10956 10960
subst 10948 10949 10943 10950 10961
= 10944 13
spec 2339 5 2340
refl 2289
law 10965
subst 10963 1888 1625 10964 10966
subst 10946 10442 10943 10962 10967
subst 10945 2289 10943 10968 10966
+ 137 13
+ 419 1726
= 10971 1
+ 5 1899
= 10973 8
refl 10835
law 10975
subst 10974 1888 1625 10964 10976
spec 8634 1 8635
spec 10026 5 10978
subst 10972 10835 10943 10977 10979
= 10933 1883
refl 2268
law 10982
subst 10981 8 13 9070 10983
subst 10934 10970 10943 10980 10984
subst 10934 10943 2289 10969 10985
subst 10935 1888 122 10942 10986
subst 10934 123 17 10500 10987
mp 10931 10932 10988
intro 10989
mp 6379 959 10990
intro 10991
gen 10992
mp 126 959 10993
intro 10994
dne 10995
mp 1819 959 10996
intro 10997
gen 10998
mp 126 959 10999
intro 11000
dne 11001
intro 11002
intro 11003
gen 11004
gen 11005
gen 11006
mp 136 10930 11007
intro 11008
= 2148 1
spec 116 0 959
= 2026 1
subst 11012 5 1 959 2151
mp 11010 11011 11013
intro 11014
intro 11015
gen 11016
gen 11017
mp 121 11009 11018
intro 11019
= 3896 203
spec 110 51 959
= 1 6
subst 11023 203 246 3917 10199
subst 3901 246 203 11024 3898
mp 11021 11022 11025
intro 11026
gen 11027
mp 113 11020 11028
intro 11029
spec 105 1 959
mp 3 11031 7027
intro 11032
gen 11033
mp 108 11030 11034
intro 11035
= 3902 1
spec 100 0 959
mp 11037 11038 3907
intro 11039
gen 11040
mp 103 11036 11041
intro 11042
* 1 0
= 11044 0
spec 95 0 959
mul0 1
law 11047
mp 11045 11046 11048
intro 11049
gen 11050
mp 98 11043 11051
intro 11052
spec 90 51 959
spec 53 1 959
mp 53 11054 11055
intro 11056
gen 11057
mp 93 11053 11058
intro 11059
* 69 203
* 5 203
* 17 11062
= 11061 11063
imp 84 11064
all 11065
* 59 0
* 5 11044
= 11067 11068
ind 84
* 69 0
= 11071 1
= 4415 70
= 1 4418
refl 11044
law 11075
subst 11074 11044 0 11048 11076
refl 4418
law 11078
subst 11073 0 11044 11077 11079
= 1 4415
subst 11081 4418 0 4525 11079
subst 5293 4418 11068 11080 11082
mul0 59
law 11084
subst 11072 0 11068 11083 11085
mp 11069 11070 11086
* 522 6
= 11088 1
+ 82 69
* 522 5
+ 11091 522
= 11092 1
+ 83 69
* 122 69
+ 11095 522
= 11096 1
+ 59 5
* 17 11098
+ 69 17
* 122 11100
= 11101 302
* 17 6
= 1 11103
mulS 5 1
law 11105
refl 11062
law 11107
subst 11104 11062 11098 11106 11108
refl 11099
law 11110
subst 11102 11098 11062 11109 11111
= 1 11101
* 122 281
+ 11095 302
= 11114 11115
spec 3410 59 3411
spec 11116 5 11117
subst 11113 11099 11094 11118 11111
subst 11097 11099 11063 11112 11119
+ 1 522
= 11092 11121
refl 11090
law 11123
subst 11122 82 83 959 11124
subst 11093 11094 11063 11120 11125
mulS 69 1
law 11127
subst 11089 11090 11063 11126 11128
intro 11129
gen 11130
mp 11066 11087 11131
gen 11132
gen 11133
mp 87 11060 11134
intro 11135
* 882 5
= 11137 1
* 1 18
* 5 882
= 11140 1
+ 3092 64
+ 3094 2571
= 11143 1
+ 70 64
+ 158 2571
= 11146 6253
spec 66 1 959
spec 65 5 11148
refl 11145
law 11150
subst 11147 64 59 11149 11151
= 11143 4086
spec 65 17 11148
refl 11142
law 11155
subst 11153 3092 70 11154 11156
subst 11144 11145 77 11152 11157
* 5 123
+ 3094 59
= 11159 11160
spec 73 17 3823
spec 11161 5 11162
subst 11141 11142 77 11158 11163
* 882 1
* 1 882
= 11165 11166
spec 66 18 959
spec 11167 1 11168
subst 11138 11139 77 11164 11169
gen 11170
gen 11171
gen 11172
mp 81 11136 11173
intro 11174
* 17 10223
* 17 203
+ 69 11177
= 11176 11178
imp 72 11179
all 11180
* 5 3902
+ 59 4418
= 11182 11183
ind 72
* 17 2148
= 11186 1
= 69 1
+ 59 0
+ 69 0
= 11190 281
refl 11189
law 11192
subst 11191 0 4418 11082 11193
= 1 11190
add0 59
law 11196
subst 11195 11189 59 11197 11193
subst 11188 11189 11183 11194 11198
= 11186 70
refl 11182
law 11201
subst 11200 3902 1 3907 11202
subst 11187 59 11183 11199 11203
mp 11184 11185 11204
* 122 10237
= 11206 1
* 17 9
s 18
* 122 11209
= 11210 1
+ 68 17
* 122 18
+ 11213 122
= 11214 1
+ 71 17
+ 522 158
+ 11217 122
= 11218 1
+ 70 17
+ 69 11220
+ 158 122
+ 522 11222
= 11223 523
* 122 6
= 1 11225
mulS 17 1
law 11227
refl 11177
law 11229
subst 11226 11177 11220 11228 11230
refl 11221
law 11232
subst 11224 11220 11177 11231 11233
+ 11217 1
+ 522 6253
= 11235 11236
+ 7081 1
+ 580 8
= 11238 11239
all 11240
spec 23 69 959
spec 11241 70 11242
spec 11237 17 11243
subst 11219 11221 11178 11234 11244
= 11214 1675
refl 11212
law 11247
subst 11246 68 71 959 11248
subst 11215 11216 11178 11245 11249
mulS 17 8
law 11251
subst 11211 11212 11178 11250 11252
= 11206 302
addS 5 1
law 11255
refl 11176
law 11257
subst 11254 10223 9 11256 11258
subst 11207 11208 11178 11253 11259
intro 11260
gen 11261
mp 11181 11205 11262
gen 11263
gen 11264
mp 75 11175 11265
intro 11266
= 11062 4034
imp 65 11268
all 11269
= 11044 48
ind 65
= 4418 1
subst 6238 48 0 6236 6240
subst 11273 0 48 11274 11048
mp 11271 11272 11275
= 11103 1
= 11100 1
= 1 3640
spec 62 1 959
spec 61 5 11280
subst 11279 4034 4060 11281 4096
= 11100 42
refl 11098
law 11284
subst 11283 59 64 959 11285
subst 11278 4060 4034 11282 11286
subst 11277 11098 4034 11287 11106
intro 11288
gen 11289
mp 11270 11276 11290
gen 11291
mp 67 11267 11292
intro 11293
* 6 203
+ 11062 203
= 11295 11296
imp 61 11297
all 11298
+ 11044 0
= 9762 11300
ind 61
= 9766 1
+ 4418 0
= 1 11304
add0 11044
law 11306
refl 11300
law 11308
subst 11305 11300 11044 11307 11309
subst 5293 11044 11300 11310 11077
subst 11303 0 11300 11311 9770
mp 11301 11302 11312
* 178 6
= 11314 1
+ 7329 178
= 11316 1
+ 60 6
+ 69 5
+ 11319 178
= 11320 1
+ 60 5
s 11322
+ 11319 17
s 11324
= 11325 1
+ 11098 1
s 11327
+ 11100 5
s 11329
= 11330 1
+ 11098 203
+ 11100 6
= 11333 10225
refl 11332
law 11335
subst 11334 11098 11062 11109 11336
= 1 11333
addS 11098 1
law 11339
subst 11338 11332 11328 11340 11336
subst 11331 11332 11296 11337 11341
= 11325 203
+ 11319 1
+ 281 5
= 11344 11345
+ 7018 1
+ 523 5
= 11347 11348
all 11349
spec 29 59 959
spec 11350 1 11351
spec 11346 5 11352
refl 11323
law 11354
subst 11343 11322 11327 11353 11355
subst 11326 11328 11296 11342 11356
addS 60 5
law 11358
subst 11321 11323 11296 11357 11359
= 11316 10229
subst 11361 58 60 959 9897
subst 11317 11318 11296 11360 11362
mulS 6 1
law 11364
subst 11315 9895 11296 11363 11365
intro 11366
gen 11367
mp 11299 11313 11368
gen 11369
mp 63 11294 11370
intro 11371
* 51 203
= 11373 203
imp 56 11374
all 11375
* 51 0
= 11377 0
ind 56
mul0 51
law 11380
mp 11378 11379 11381
* 51 6
= 11383 1
+ 55 51
+ 3832 51
= 11386 1
+ 55 0
s 11388
+ 3832 0
s 11390
= 11391 1
s 55
s 3832
= 11394 203
refl 11393
law 11396
subst 11395 55 1 959 11397
= 11391 203
add0 55
law 11400
refl 11389
law 11402
subst 11399 11388 55 11401 11403
subst 11392 11393 203 11398 11404
addS 55 0
law 11406
subst 11387 11389 203 11405 11407
mulS 51 1
law 11409
subst 11384 11385 203 11408 11410
intro 11411
gen 11412
mp 11376 11382 11413
mp 57 11372 11414
intro 11415
= 4416 1
+ 11044 1
+ 4418 5
= 11419 1
= 11419 13
refl 11418
law 11422
subst 11421 11044 0 11048 11423
subst 11420 2 1 7027 11424
mulS 1 0
law 11426
subst 11417 11418 1 11425 11427
gen 11428
mp 54 11416 11429
intro 11430
* 0 203
= 11432 0
imp 49 11433
all 11434
* 0 0
= 11436 0
ind 49
mul0 0
law 11439
mp 11437 11438 11440
* 0 6
= 11442 1
+ 48 0
+ 6237 0
= 11445 1
add0 48
law 11447
subst 11446 48 0 959 11448
mulS 0 1
law 11450
subst 11443 11444 0 11449 11451
intro 11452
gen 11453
mp 11435 11441 11454
mp 50 11431 11455
intro 11456
= 123 25
= 122 17
imp 11458 11459
= 138 8
imp 11461 7096
all 11462
spec 40 17 959
spec 11463 5 11464
spec 11460 1 11465
= 909 1
spec 14 5 3897
subst 11467 13 8 11468 959
subst 2013 42 8 11469 1678
mp 36 11466 11470
intro 11471
gen 11472
gen 11473
gen 11474
mp 47 11457 11475
intro 11476
+ 17 203
= 11478 10223
imp 11479 37
imp 38 11480
all 11481
= 2148 3902
imp 11483 114
ind 38
subst 11012 3902 1 3907 959
subst 596 2148 1 11486 2154
intro 11487
mp 11484 11485 11488
= 10297 9
inj 25 8
law 11491
+ 122 6
= 11493 1
subst 11494 10223 9 11256 959
= 1 11493
addS 17 1
law 11497
refl 11478
law 11499
subst 11496 11478 10297 11498 11500
subst 10300 11478 9 11495 11501
mp 11490 11492 11502
mp 36 959 11503
intro 11504
intro 11505
gen 11506
mp 11482 11489 11507
gen 11508
gen 11509
mp 41 11477 11510
intro 11511
+ 122 18
= 11513 1
+ 882 5
= 11515 1
+ 1726 1
+ 17 123
= 899 11518
spec 3804 17 3805
spec 11519 1 11520
= 11515 13
refl 19
law 11523
subst 11522 18 1726 1736 11524
subst 11516 11517 31 11521 11525
= 1 11515
+ 882 1
+ 122 25
= 11528 11529
spec 2291 5 2292
spec 11530 1 11531
subst 11527 19 20 11532 11524
subst 11514 19 31 11526 11533
gen 11534
gen 11535
gen 11536
mp 35 11512 11537
intro 11538
+ 17 13
+ 145 17
= 1 11541
spec 2291 1 2292
spec 3803 5 11543
refl 26
law 11545
subst 11542 26 11540 11544 11546
= 11513 123
refl 20
law 11549
subst 11548 8 13 9070 11550
subst 11514 11540 26 11547 11551
subst 11516 20 26 11552 11532
gen 11553
gen 11554
gen 11555
mp 30 11539 11556
intro 11557
+ 18 203
+ 17 10223
= 11559 11560
imp 21 11561
all 11562
+ 8 0
+ 5 3902
= 11564 11565
ind 21
+ 18 0
= 11568 1
= 18 25
= 1 2148
refl 3902
law 11572
subst 11571 3902 1 3907 11573
subst 11570 1 3902 11574 2156
add0 8
law 11576
subst 11569 8 11565 11575 11577
mp 11566 11567 11578
+ 882 6
= 11580 1
s 19
s 11515
= 11583 1
s 20
s 11513
= 11586 1
+ 17 9
+ 122 11209
= 11589 123
= 1 10237
subst 11591 10223 9 11256 10274
refl 11588
law 11593
subst 11590 9 10223 11592 11594
= 1 11589
addS 17 8
law 11597
subst 11596 11588 11585 11598 11594
subst 11587 11588 11560 11595 11599
= 11583 203
refl 11582
law 11602
subst 11601 19 20 959 11603
subst 11584 11585 11560 11600 11604
addS 18 1
law 11606
subst 11581 11582 11560 11605 11607
intro 11608
gen 11609
mp 11563 11579 11610
gen 11611
gen 11612
mp 24 11558 11613
intro 11614
+ 203 5
= 10223 11616
imp 14 11617
all 11618
= 3902 2
ind 14
= 1 4514
refl 2
law 11623
subst 11622 2 1 7027 11624
subst 11010 1 2 11625 3907
mp 11620 11621 11626
= 11209 1
s 13
+ 6 17
= 1 11630
spec 11 1 959
spec 10 5 11632
refl 11616
law 11634
subst 11631 11616 11629 11633 11635
= 11209 203
refl 9
law 11638
subst 11637 8 13 959 11639
subst 11628 11629 11616 11636 11640
subst 10238 9 11616 11641 11256
intro 11642
gen 11643
mp 11619 11627 11644
gen 11645
mp 16 11615 11646
intro 11647
+ 6 203
s 10223
= 11649 11650
imp 10 11651
all 11652
+ 203 0
= 11654 3903
ind 10
+ 6 0
= 11657 1
subst 10177 1 3902 11574 10199
add0 203
law 11660
subst 11658 203 3903 11659 11661
mp 11655 11656 11662
+ 178 6
= 11664 1
s 7
s 10239
= 11667 1
s 9
s 11209
= 11670 203
refl 11669
law 11672
subst 11671 9 10223 11592 11673
= 11667 203
refl 11666
law 11676
subst 11675 7 9 959 11677
subst 11668 11669 11650 11674 11678
addS 6 1
law 11680
subst 11665 11666 11650 11679 11681
intro 11682
gen 11683
mp 11653 11663 11684
gen 11685
mp 12 11648 11686
intro 11687
+ 0 203
= 11689 203
imp 3 11690
all 11691
= 4518 0
ind 3
mp 11693 11694 4520
+ 0 6
= 11696 1
s 2
s 4514
= 11699 203
refl 11698
law 11701
subst 11700 2 1 959 11702
addS 0 1
law 11704
subst 11697 11698 203 11703 11705
intro 11706
gen 11707
mp 11692 11695 11708
mp 4 11688 11709"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = (n1 * n2))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = (n1 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n4))))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = (n1 * n2))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = (n1 * n2)))))) → (((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (n3 = n4)))))))))) :=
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
