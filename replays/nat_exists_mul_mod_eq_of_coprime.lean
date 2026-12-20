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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n2
= 20 14
imp 21 5
s 0
+ 23 1
= 24 9
imp 25 5
all 26
imp 27 5
v n5
= 29 14
* 9 20
= 0 31
imp 30 32
+ 15 1
v n6
= 34 35
imp 36 5
all 37
imp 38 5
s 20
+ 40 1
= 41 35
imp 42 5
all 43
imp 44 5
* 35 1
+ 46 20
* 29 3
= 47 48
imp 49 5
all 50
imp 51 5
imp 52 5
imp 45 53
imp 54 5
imp 39 55
imp 56 5
imp 33 57
imp 58 5
= 1 3
imp 30 60
= 24 35
imp 62 5
all 63
imp 64 5
+ 46 0
= 66 9
imp 67 5
all 68
imp 69 5
imp 70 5
imp 65 71
imp 72 5
imp 39 73
imp 74 5
imp 61 75
imp 76 5
= 0 1
imp 77 78
imp 59 79
all 80
all 81
imp 82 5
imp 28 83
imp 84 5
imp 85 5
all 86
imp 87 5
imp 22 88
imp 19 89
all 90
all 91
all 92"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
= 25 69
imp 236 89
all 237
imp 238 89
imp 235 239
all 240
all 241
= 70 5
imp 243 89
all 244
imp 245 89
imp 207 123
imp 246 247
all 248
all 249
= 48 5
imp 251 89
all 252
imp 253 89
imp 254 206
all 255
= 59 17
imp 257 89
all 258
imp 259 89
imp 260 119
imp 246 261
all 262
all 263
= 70 142
imp 265 89
all 266
imp 267 89
= 70 127
imp 269 89
all 270
imp 271 89
v n5
= 59 273
imp 274 89
all 275
imp 276 89
= 59 142
imp 278 89
all 279
imp 280 89
= 59 127
imp 282 89
all 283
imp 284 89
imp 281 285
imp 277 286
all 287
imp 288 89
imp 272 289
imp 290 89
imp 291 89
imp 268 292
imp 293 89
imp 281 260
imp 277 295
all 296
imp 297 89
imp 285 298
imp 299 89
imp 300 89
imp 281 301
imp 302 89
imp 303 119
imp 294 304
all 305
all 306
all 307
all 308
= 8 0
imp 310 89
all 311
imp 312 89
imp 313 206
all 314
imp 260 260
imp 102 316
all 317
imp 318 89
imp 92 319
imp 320 89
imp 321 89
imp 102 322
imp 323 89
all 324
imp 235 212
all 326
= 231 6
imp 328 89
all 329
imp 330 89
all 331
s 127
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 17
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 346 89
all 347
imp 348 89
all 349
all 350
= 7 127
imp 352 89
all 353
imp 354 89
+ 69 1
= 356 127
imp 357 89
imp 355 358
imp 359 89
imp 360 89
all 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 235 366
all 367
all 368
= 17 0
= 1 127
imp 370 371
= 231 127
imp 373 89
all 374
imp 375 89
* 127 1
+ 377 5
= 378 142
imp 379 89
all 380
imp 381 89
imp 382 89
imp 355 383
imp 384 89
imp 376 385
imp 386 89
imp 372 387
imp 388 89
imp 360 389
all 390
all 391
all 392
all 393
= 5 0
= 1 17
imp 395 396
= 231 17
imp 398 89
all 399
imp 400 89
= 7 17
imp 402 89
all 403
imp 404 89
+ 70 5
= 406 127
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 401 413
imp 414 89
imp 397 415
imp 416 89
imp 417 89
all 418
imp 419 89
all 420
all 421
imp 188 123
all 423
all 424
= 377 17
imp 426 89
all 427
imp 428 89
= 377 18
imp 430 89
all 431
imp 432 89
= 377 5
imp 434 89
all 435
imp 436 89
imp 433 437
imp 429 438
all 439
all 440
all 441
imp 433 429
imp 437 443
all 444
all 445
all 446
+ 17 163
+ 0 377
= 448 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 246
all 457
all 458
* 273 5
+ 142 460
* 273 1
+ 127 462
= 461 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
+ 127 460
+ 17 462
= 471 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
= 461 472
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 479 486
imp 470 487
all 488
all 489
all 490
all 491
* 142 5
+ 127 493
* 142 1
+ 17 495
= 494 496
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
+ 17 493
+ 127 495
= 504 505
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 503 512
all 513
all 514
all 515
= 495 127
imp 517 89
all 518
imp 519 89
imp 503 479
imp 520 521
all 522
all 523
all 524
all 525
imp 246 456
all 527
all 528
imp 277 260
imp 281 530
all 531
imp 532 89
imp 281 533
imp 534 89
imp 535 89
imp 285 536
imp 537 89
imp 285 530
all 539
imp 540 89
imp 281 541
imp 542 89
imp 543 89
imp 260 544
imp 545 89
imp 538 546
imp 470 547
all 548
all 549
all 550
all 551
imp 370 395
= 7 142
imp 554 89
all 555
imp 556 89
* 127 17
+ 558 1
= 559 142
imp 560 89
imp 557 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 376 566
imp 567 89
imp 553 568
imp 569 89
imp 360 570
all 571
all 572
all 573
all 574
imp 395 206
imp 401 363
imp 577 89
imp 576 578
imp 579 89
imp 580 89
all 581
imp 582 89
all 583
all 584
imp 215 405
all 586
all 587
s 142
+ 589 1
s 273
= 590 591
imp 592 89
all 593
imp 594 89
* 589 5
+ 596 127
= 597 273
* 589 1
+ 599 17
= 600 273
imp 601 219
imp 598 602
imp 595 603
all 604
all 605
all 606
all 607
all 608
all 609
+ 333 1
= 611 273
imp 612 89
all 613
imp 614 89
* 142 127
+ 616 17
= 617 273
imp 618 89
imp 615 619
imp 620 89
= 7 273
imp 622 89
all 623
imp 624 89
+ 493 1
= 626 273
imp 627 89
imp 625 628
imp 629 89
= 127 5
= 17 1
imp 632 89
imp 631 633
imp 634 89
imp 630 635
imp 621 636
all 637
all 638
all 639
all 640
all 641
all 642
imp 389 360
imp 570 644
imp 376 645
all 646
all 647
all 648
all 649
imp 389 357
imp 570 651
all 652
all 653
all 654
all 655
+ 142 377
= 448 657
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 417 664
all 665
all 666
all 667
imp 285 260
imp 281 669
all 670
imp 671 89
imp 260 672
imp 673 89
imp 674 89
imp 285 675
imp 676 89
imp 285 295
all 678
imp 679 89
imp 285 680
imp 681 89
imp 682 89
imp 260 683
imp 684 89
imp 677 685
all 686
all 687
all 688
v n8
* 690 273
+ 691 142
v n7
= 692 693
* 690 17
+ 616 695
* 690 1
+ 493 697
v n6
+ 698 699
= 696 700
+ 17 460
* 690 702
* 693 127
+ 703 704
* 273 127
+ 1 706
* 690 707
* 693 5
+ 708 709
+ 710 699
= 705 711
imp 701 712
imp 694 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
= 128 142
imp 724 89
all 725
imp 726 89
* 699 127
* 273 17
+ 728 729
* 699 5
+ 731 462
+ 732 142
= 730 733
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 677 746
imp 727 747
all 748
all 749
all 750
all 751
all 747
all 753
all 754
+ 729 493
= 756 505
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 401 766
imp 677 767
all 768
all 769
all 770
* 17 142
+ 772 460
* 17 127
+ 774 462
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 470 782
all 783
all 784
all 785
all 786
+ 161 460
+ 558 462
= 788 789
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 470 796
all 797
all 798
all 799
all 800
* 699 17
+ 802 460
= 803 463
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
imp 557 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 376 816
imp 246 817
imp 294 818
all 819
all 820
all 821
all 822
imp 119 246
all 824
all 825
+ 17 142
+ 827 460
+ 17 127
+ 829 462
= 828 830
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 470
all 838
all 839
all 840
all 841
imp 470 837
all 843
all 844
all 845
all 846
+ 127 17
+ 848 495
= 494 849
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 437
imp 437 856
imp 858 89
imp 857 859
imp 860 89
all 861
all 862
all 863
+ 829 1
= 865 5
imp 866 89
all 867
imp 868 89
imp 201 869
imp 503 870
all 871
all 872
all 873
+ 5 127
= 184 875
imp 876 89
all 877
imp 878 89
imp 879 123
imp 503 880
all 881
all 882
all 883
= 184 127
imp 885 89
all 886
imp 887 89
imp 355 119
imp 888 889
imp 503 890
all 891
all 892
all 893
+ 17 377
= 448 895
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
all 902
all 903
* 0 5
+ 127 905
+ 17 48
= 906 907
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 119
imp 119 914
imp 916 89
imp 915 917
imp 918 89
all 919
all 920
= 142 0
= 5 127
imp 922 923
= 231 273
imp 925 89
all 926
imp 927 89
= 184 273
imp 929 89
all 930
imp 931 89
+ 462 17
= 933 142
imp 934 89
all 935
imp 936 89
imp 937 89
imp 932 938
imp 939 89
imp 928 940
imp 941 89
imp 924 942
imp 943 89
imp 922 396
+ 462 5
= 946 127
imp 947 89
all 948
imp 949 89
imp 950 89
imp 625 951
imp 952 89
imp 928 953
imp 954 89
imp 945 955
imp 956 89
+ 273 731
* 699 1
+ 142 959
= 958 960
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 119
imp 119 967
imp 969 89
imp 968 970
imp 971 89
imp 957 972
imp 944 973
all 974
all 975
all 976
all 977
all 978
= 788 463
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
imp 557 987
imp 988 89
imp 989 89
all 990
= 55 17
imp 992 89
all 993
imp 994 89
= 55 127
imp 996 89
all 997
imp 998 89
= 59 51
imp 1000 89
all 1001
imp 1002 89
imp 281 1003
imp 285 1004
all 1005
imp 1006 89
imp 999 1007
imp 1008 89
imp 1009 89
imp 995 1010
imp 1011 89
= 55 142
imp 1013 89
all 1014
imp 1015 89
imp 277 1003
imp 281 1017
all 1018
imp 1019 89
imp 1016 1020
imp 1021 89
imp 1022 89
imp 999 1023
imp 1024 89
= 231 142
imp 1026 89
all 1027
imp 1028 89
+ 729 731
+ 127 959
= 1030 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 625 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1029 1044
imp 97 1045
imp 1025 1046
= 70 273
imp 1048 89
all 1049
imp 1050 89
= 59 699
imp 1052 89
all 1053
imp 1054 89
imp 1055 285
imp 277 1056
all 1057
imp 1058 89
imp 1051 1059
imp 1060 89
imp 1061 89
imp 268 1062
imp 1063 89
= 7 699
imp 1065 89
all 1066
imp 1067 89
+ 802 709
* 693 1
+ 127 1070
= 1069 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1068 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 928 1084
imp 246 1085
imp 1064 1086
all 1087
imp 1055 286
all 1089
imp 1090 89
imp 272 1091
imp 1092 89
imp 1093 89
imp 1051 1094
imp 1095 89
* 693 17
+ 1097 460
= 1098 463
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 557 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 376 1111
imp 246 1112
imp 1096 1113
all 1114
all 1115
hyp
spec 822 5 1117
spec 1116 17 1118
spec 1088 51 1119
spec 1047 1 1120
spec 97 5 1117
mp 995 1117 1122
spec 97 17 1117
mp 999 1117 1124
= 1 51
spec 825 1 1117
spec 824 51 1127
imp 277 1126
imp 281 1129
spec 1130 1 1117
mp 285 1131 1117
mp 281 1132 1117
mp 1126 1128 1133
intro 1134
intro 1135
gen 1136
mp 1006 1125 1137
intro 1138
mp 1009 1123 1139
intro 1140
mp 1012 1121 1141
spec 97 1 1117
mp 97 1142 1143
= 0 17
imp 1145 89
= 2 127
imp 1147 89
all 1148
imp 1149 89
= 0 1
imp 1151 89
imp 1152 235
imp 112 1153
spec 225 0 1117
spec 1154 17 1155
spec 112 17 1117
mp 1150 1156 1157
refl 0
law 1159
subst 206 0 17 1117 1160
mp 370 1117 1161
intro 1162
mp 1146 1158 1163
mp 376 1144 1164
= 699 0
= 5 729
imp 1166 1167
= 231 693
imp 1169 89
all 1170
imp 1171 89
= 184 693
imp 1173 89
all 1174
imp 1175 89
+ 1070 17
= 1177 728
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 1172 1184
imp 1185 89
imp 1168 1186
imp 1187 89
= 1 142
imp 1166 1189
= 7 693
imp 1191 89
all 1192
imp 1193 89
+ 1070 5
= 1195 273
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1172 1202
imp 1203 89
imp 1190 1204
imp 1205 89
imp 1206 119
imp 1188 1207
all 1208
all 1209
imp 1210 89
imp 625 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
= 273 0
= 5 161
imp 1217 1218
= 231 699
imp 1220 89
all 1221
imp 1222 89
= 184 699
imp 1224 89
all 1225
imp 1226 89
+ 959 17
= 1228 706
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1227 1233
imp 1234 89
imp 1223 1235
imp 1236 89
imp 1219 1237
imp 1238 89
imp 1217 371
+ 959 5
= 1241 142
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1068 1246
imp 1247 89
imp 1223 1248
imp 1249 89
imp 1240 1250
imp 1251 89
imp 1252 119
imp 1239 1253
all 1254
all 1255
imp 1256 89
imp 557 1257
imp 1258 89
spec 1214 1 1117
mp 557 1117 1117
* 699 142
+ 1262 709
+ 273 1070
= 1263 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 119
imp 119 1271
imp 1273 89
imp 1272 1274
= 17 706
imp 1166 1276
= 611 693
imp 1278 89
all 1279
imp 1280 89
+ 1070 127
= 1282 1262
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1172 1289
imp 1290 89
imp 1277 1291
imp 1292 89
* 693 273
* 690 5
+ 1294 1295
+ 699 697
= 1296 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 632
imp 632 1304
imp 1306 89
imp 1305 1307
imp 1308 89
imp 1206 1309
imp 1293 1310
= 693 0
= 5 1262
imp 1312 1313
= 231 690
imp 1315 89
all 1316
imp 1317 89
= 184 690
imp 1319 89
all 1320
imp 1321 89
+ 697 17
= 1323 1294
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1322 1328
imp 1329 89
imp 1318 1330
imp 1331 89
imp 1314 1332
imp 1333 89
= 1 273
imp 1312 1335
= 7 690
imp 1337 89
all 1338
imp 1339 89
+ 697 5
= 1341 699
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1318 1348
imp 1349 89
imp 1336 1350
imp 1351 89
* 690 699
v n9
* 1354 5
+ 1353 1355
* 1354 1
+ 693 1357
= 1356 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 119
imp 119 1365
imp 1367 89
imp 1366 1368
imp 1369 89
imp 1352 1370
imp 1334 1371
all 1372
= 690 0
= 5 1294
imp 1374 1375
= 231 1354
imp 1377 89
all 1378
imp 1379 89
= 184 1354
imp 1381 89
all 1382
imp 1383 89
+ 1357 17
= 1385 1353
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1384 1390
imp 1391 89
imp 1380 1392
imp 1393 89
imp 1376 1394
imp 1395 89
imp 1374 396
= 7 1354
imp 1398 89
all 1399
imp 1400 89
+ 1357 5
= 1402 127
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1380 1409
imp 1410 89
imp 1397 1411
imp 1412 89
* 1354 693
v n10
* 1415 5
+ 1414 1416
* 1415 1
+ 142 1418
= 1417 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 119
imp 119 1426
imp 1428 89
imp 1427 1429
imp 1430 89
imp 1413 1431
imp 1396 1432
all 1433
all 1434
= 1354 0
imp 1436 923
= 231 1415
imp 1438 89
all 1439
imp 1440 89
= 184 1415
imp 1442 89
all 1443
imp 1444 89
+ 1418 17
= 1446 142
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1441 1453
imp 1454 89
imp 1437 1455
imp 1456 89
imp 1436 396
= 7 1415
imp 1459 89
all 1460
imp 1461 89
+ 1418 5
= 1463 127
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 1441 1470
imp 1471 89
imp 1458 1472
imp 1473 89
v n11
* 1475 5
+ 273 1476
* 1475 1
+ 142 1478
= 1477 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 119
imp 119 1486
imp 1488 89
imp 1487 1489
imp 1490 89
imp 1474 1491
imp 1457 1492
all 1493
all 1494
all 1495
spec 978 273 1117
spec 1496 161 1497
spec 1435 127 1498
spec 1373 5 1499
spec 1311 1 1500
mp 1239 1501 1117
mp 1252 1502 1117
mp 1272 1117 1117
intro 1504
intro 1505
mp 1275 1503 1506
intro 1507
dne 1508
mp 1271 1509 1117
intro 1510
intro 1511
gen 1512
gen 1513
mp 1256 1261 1514
intro 1515
mp 1259 1260 1516
intro 1517
intro 1518
mp 986 1117 1117
intro 1520
intro 1521
mp 988 1117 1522
intro 1523
dne 1524
mp 986 1519 1525
intro 1526
intro 1261
intro 1528
mp 988 1117 1529
intro 1530
dne 1531
mp 557 1527 1532
intro 1533
mp 989 1534 1117
mp 1216 1117 1535
intro 1536
gen 1537
mp 991 1165 1538
intro 1539
dne 1540
intro 1541
intro 1542
gen 1543
gen 1544
gen 1545
intro 1546
imp 922 89
+ 127 731
+ 17 959
= 1549 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
+ 142 709
+ 17 1070
= 1558 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 611 699
imp 1567 89
all 1568
imp 1569 89
imp 1068 632
imp 1570 1571
imp 1566 1572
+ 127 1295
+ 17 697
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1194 119
imp 1176 1583
imp 1582 1584
all 1585
spec 893 142 1117
spec 1586 5 1587
spec 1573 1 1588
= 958 1550
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 273 959
= 1549 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
+ 699 1070
= 1558 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
+ 699 709
= 1613 1559
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 1566
imp 1612 1621
+ 273 1295
+ 127 697
= 1623 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 1623 1575
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1582 1638
imp 1631 1639
all 1640
+ 142 1355
+ 127 1357
= 1642 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
+ 127 1355
+ 17 1357
= 1651 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
= 1642 1652
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1659 1666
imp 1650 1667
all 1668
all 1669
spec 491 142 1117
spec 1670 5 1671
spec 1641 127 1672
spec 1622 1 1673
imp 1217 1189
= 1241 273
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1068 1680
imp 1681 89
imp 1223 1682
imp 1683 89
imp 1675 1684
imp 1685 89
+ 17 709
= 1687 1605
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1686 1694
imp 395 1335
= 406 699
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 405 1701
imp 1702 89
imp 401 1703
imp 1704 89
imp 1696 1705
imp 1706 89
+ 693 377
= 448 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1707 1715
all 1716
spec 667 127 1117
spec 1717 142 1718
spec 1695 5 1719
mp 944 1720 1117
mp 1604 1674 1721
+ 142 731
= 1723 1550
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
= 1613 1264
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
+ 273 709
= 1738 1559
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 1620
imp 1737 1746
+ 693 1295
= 1748 1624
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 1748 1575
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1582 1762
imp 1755 1763
all 1764
spec 1670 127 1671
spec 1765 17 1766
spec 1747 1 1767
mp 967 1768 1117
+ 17 731
= 1770 960
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
+ 127 709
= 1778 1559
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
= 1687 1071
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1785 1792
+ 17 1295
= 1794 1624
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1582 1801
all 1802
spec 515 142 1117
spec 1803 1 1804
spec 1793 17 1805
= 1687 1264
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1252 1813
imp 395 1189
= 406 273
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 405 1820
imp 1821 89
imp 401 1822
imp 1823 89
imp 1815 1824
imp 1825 89
+ 699 377
= 448 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1826 1834
all 1835
spec 667 17 1117
spec 1836 142 1837
spec 1814 1 1838
mp 957 1839 1117
mp 1777 1806 1840
mp 1730 1769 1841
mp 1596 1722 1842
mp 1557 1589 1843
mp 941 1117 1117
intro 1845
intro 1846
mp 943 1117 1847
intro 1848
dne 1849
= 0 142
imp 1851 89
= 2 273
imp 1853 89
all 1854
imp 1855 89
spec 1154 142 1155
spec 112 142 1117
mp 1856 1857 1858
subst 206 0 142 1117 1160
mp 922 1117 1860
intro 1861
mp 1852 1859 1862
mp 928 1850 1863
mp 932 1117 1117
intro 1865
intro 1866
mp 939 1864 1867
intro 1868
dne 1869
mp 932 1844 1870
mp 954 1117 1117
intro 1872
intro 1873
mp 956 1117 1874
intro 1875
dne 1876
mp 928 1877 1863
mp 625 1117 1117
intro 1879
intro 1880
mp 952 1878 1881
intro 1882
dne 1883
mp 625 1871 1884
mp 119 1117 1885
intro 1886
= 142 1
= 1 5
mp 945 1117 1117
intro 1890
intro 1891
mp 956 1117 1892
intro 1893
dne 1894
mp 922 1895 1117
refl 1
law 1897
subst 1889 1 17 1896 1898
+ 273 905
+ 142 48
= 1900 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
= 127 17
imp 1908 1909
imp 1909 1908
imp 1911 89
imp 1910 1912
+ 699 905
= 1914 907
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 1888
imp 1888 1921
imp 1923 89
imp 1922 1924
imp 1925 89
spec 920 127 1117
spec 1926 17 1927
mp 1910 1117 1117
intro 1929
intro 1930
mp 1913 1928 1931
intro 1932
dne 1933
+ 699 69
+ 273 70
= 1935 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
subst 1943 142 0 1117 1117
mp 1908 1934 1944
subst 1888 17 1 1899 1945
mp 924 1117 1117
intro 1947
intro 1948
mp 943 1117 1949
intro 1950
dne 1951
mp 922 1952 1117
subst 632 127 1 1946 1953
mp 119 1117 1954
intro 1955
mp 1548 1887 1956
intro 1957
dne 1958
intro 1959
mp 968 1117 1960
= 1549 960
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
= 958 1031
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 142 1070
= 1613 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1566 1620
imp 1983 1984
spec 1765 5 1766
spec 1985 17 1986
= 1687 1976
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1566 1994
spec 1803 5 1804
spec 1995 127 1996
mp 1604 1997 1721
mp 1975 1987 1998
refl 5
law 2000
subst 396 5 1 1117 2001
subst 1813 1 5 2002 1840
mp 1968 1999 2003
intro 2004
mp 969 1961 2005
intro 2006
intro 2007
intro 2008
gen 2009
gen 2010
gen 2011
gen 2012
gen 2013
mp 979 1547 2014
intro 2015
* 0 17
+ 142 2017
= 2018 1
= 906 1
+ 17 0
add0 17
law 2022
= 906 128
spec 49 1 1117
refl 907
law 2026
subst 2024 48 0 2025 2027
subst 2020 2021 17 2023 2028
subst 2019 907 17 2029 1117
= 1 2018
+ 127 0
add0 127
law 2033
= 2018 143
spec 49 5 1117
refl 906
law 2037
subst 2035 905 0 2036 2038
subst 2019 2032 127 2034 2039
subst 2031 906 127 2040 2038
subst 1888 906 17 2030 2041
mp 1909 1117 2042
intro 2043
gen 2044
mp 910 1117 2045
intro 2046
dne 2047
mp 37 1117 2048
intro 2049
gen 2050
mp 913 1117 2051
intro 2052
dne 2053
intro 2054
mp 915 1117 2055
+ 142 905
= 2057 907
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
+ 17 905
= 2065 907
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
spec 903 0 1117
spec 2072 5 2073
subst 2064 5 1 1117 2074
intro 2075
mp 916 2056 2076
intro 2077
gen 2078
gen 2079
mp 921 2016 2080
intro 2081
* 17 0
+ 5 2083
+ 5 70
= 2084 2085
imp 2086 89
all 2087
imp 2088 89
spec 900 0 1117
* 5 0
+ 1 2091
= 2092 2092
spec 2087 0 1117
refl 2092
law 2095
mp 2093 2094 2096
intro 2097
mp 2089 2090 2098
intro 2099
gen 2100
gen 2101
mp 904 2082 2102
intro 2103
= 8 127
imp 2105 89
all 2106
imp 2107 89
imp 2108 632
imp 136 2109
spec 229 5 1117
spec 2110 1 2111
+ 5 142
= 611 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 136
imp 486 2118
+ 5 273
= 184 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 123
imp 1557 2125
all 2126
spec 883 17 1117
spec 2127 5 2128
spec 2119 1 2129
mp 503 2130 1117
= 128 875
imp 2132 89
all 2133
imp 2134 89
= 611 142
imp 2136 89
all 2137
imp 2138 89
= 143 5
imp 2140 89
all 2141
imp 2142 89
= 611 5
imp 2144 89
all 2145
imp 2146 89
imp 2143 2147
imp 2139 2148
= 590 17
imp 2150 89
all 2151
imp 2152 89
= 590 5
imp 2154 89
all 2155
imp 2156 89
imp 123 2157
imp 2153 2158
all 2159
spec 140 6 1117
spec 2160 17 2161
spec 2149 42 2162
mp 888 2163 1117
= 25 42
spec 2133 1 1117
+ 1 127
= 128 2167
spec 15 17 1117
spec 2168 1 2169
mp 2165 2166 2170
intro 2171
mp 2135 2164 2172
mp 879 2131 2173
mp 123 2112 2174
= 7 829
imp 2176 89
all 2177
imp 2178 89
= 184 2113
imp 2180 89
all 2181
imp 2182 89
imp 2183 123
imp 479 2184
spec 2127 1 2128
spec 2185 5 2186
+ 142 462
= 702 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 486 2195
= 1770 1031
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 1557 2203
all 2204
spec 515 17 1117
spec 2205 5 2206
spec 2196 1 2207
mp 503 2208 1117
mp 512 2187 2209
= 128 829
imp 2211 89
all 2212
imp 2213 89
= 184 142
imp 2215 89
all 2216
imp 2217 89
imp 2143 201
imp 2218 2219
+ 5 17
= 611 17
imp 2222 89
all 2223
imp 2224 89
imp 123 2147
imp 2225 2226
all 2227
spec 140 208 1117
spec 2228 17 2229
spec 2220 2221 2230
mp 355 2231 1117
= 18 2221
spec 2212 5 1117
spec 2168 5 2169
mp 2233 2234 2235
intro 2236
mp 2214 2232 2237
mp 2179 2210 2238
mp 219 2175 2239
intro 2240
intro 2241
intro 2242
gen 2243
gen 2244
gen 2245
mp 894 2104 2246
intro 2247
= 184 17
imp 2249 89
all 2250
imp 2251 89
spec 196 5 1117
+ 875 1
= 2254 17
imp 2255 89
all 2256
imp 2257 89
= 611 827
imp 2259 89
all 2260
imp 2261 89
+ 827 1
= 2263 5
imp 2264 89
all 2265
imp 2266 89
imp 2267 2147
imp 2262 2268
spec 2160 42 2161
spec 2269 5 2270
mp 879 2271 1117
imp 201 2267
imp 479 2273
+ 17 273
+ 2275 1
= 2276 5
imp 2277 89
all 2278
imp 2279 89
imp 201 2280
imp 1557 2281
all 2282
spec 873 17 1117
spec 2283 1 2284
spec 2274 5 2285
mp 512 2286 2209
imp 136 89
imp 2288 355
spec 587 5 1117
spec 2289 1 2290
mp 215 2291 1117
mp 405 2287 2292
mp 2258 2272 2293
mp 2252 2253 2294
intro 2295
dne 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
mp 884 2248 2302
intro 2303
= 25 183
imp 2305 89
all 2306
imp 2307 89
= 128 333
imp 2309 89
all 2310
imp 2311 89
imp 2147 136
imp 2312 2313
= 143 17
imp 2315 89
all 2316
imp 2317 89
imp 123 2143
imp 2318 2319
all 2320
spec 140 5 1117
spec 2321 6 2322
spec 2314 1 2323
spec 117 5 1117
mp 2308 2324 2325
mp 201 2326 1117
+ 127 142
+ 2328 1
= 2329 17
imp 2330 89
all 2331
imp 2332 89
= 174 17
imp 2334 89
all 2335
imp 2336 89
= 2329 150
imp 2338 89
all 2339
imp 2340 89
+ 142 273
+ 2342 1
= 2343 148
imp 2344 89
all 2345
imp 2346 89
= 149 5
imp 2348 89
all 2349
imp 2350 89
= 2343 5
imp 2352 89
all 2353
imp 2354 89
imp 2351 2355
imp 2347 2356
+ 273 699
+ 2358 1
= 2359 17
imp 2360 89
all 2361
imp 2362 89
= 2359 5
imp 2364 89
all 2365
imp 2366 89
imp 123 2367
imp 2363 2368
all 2369
spec 140 829 1117
spec 2370 25 2371
spec 2357 5 2372
= 128 127
imp 2374 89
all 2375
imp 2376 89
= 143 142
imp 2378 89
all 2379
imp 2380 89
+ 273 1
= 2382 5
imp 2383 89
all 2384
imp 2385 89
+ 142 5
= 2343 2387
imp 2388 89
all 2389
imp 2390 89
imp 2386 2391
imp 2381 2392
= 2382 273
imp 2394 89
all 2395
imp 2396 89
+ 273 17
+ 2398 1
+ 273 5
= 2399 2400
imp 2401 89
all 2402
imp 2403 89
imp 123 2404
imp 2397 2405
all 2406
+ 699 1
= 2408 127
imp 2409 89
all 2410
imp 2411 89
+ 699 17
+ 2413 1
= 2414 150
imp 2415 89
all 2416
imp 2417 89
imp 123 2418
imp 2412 2419
all 2420
all 2421
spec 159 17 1117
spec 2422 17 2423
spec 2407 127 2424
spec 2393 1 2425
spec 107 17 1117
mp 2377 2426 2427
= 495 5
imp 2429 89
all 2430
imp 2431 89
= 462 5
imp 2433 89
all 2434
imp 2435 89
imp 207 2386
imp 2436 2437
spec 249 127 1117
spec 2438 1 2439
+ 148 462
= 461 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 2432
imp 2432 2448
imp 2450 89
imp 2449 2451
+ 2398 959
= 958 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 2436
imp 2436 2460
imp 2462 89
imp 2461 2463
imp 2464 89
+ 848 1070
= 1778 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
= 959 5
imp 2474 89
all 2475
imp 2476 89
imp 2473 2477
imp 2477 2473
imp 2479 89
imp 2478 2480
imp 2481 89
all 2482
spec 863 127 1117
spec 2483 17 2484
spec 2465 1 2485
mp 2449 1117 1117
intro 2487
intro 2488
mp 2452 2486 2489
intro 2490
dne 2491
= 1 150
refl 25
law 2494
subst 2493 25 5 1117 2495
subst 1596 5 25 2496 1117
mp 2448 2492 2497
mp 2432 2440 2498
mp 207 2499 1117
mp 2143 2428 2500
mp 2341 2373 2501
= 150 1
imp 2503 2351
spec 125 25 1117
spec 2504 5 2505
mp 120 2506 1117
mp 2337 2502 2507
intro 2508
= 127 1
imp 2510 89
imp 2157 2511
spec 204 17 1117
spec 2512 5 2513
mp 2225 2514 1117
= 2032 1
= 2032 128
subst 1889 1 0 1117 1898
refl 2021
law 2519
subst 2517 0 1 2518 2520
subst 2516 25 5 1117 2521
= 1 2032
subst 2523 2021 17 2023 2520
subst 2510 2021 5 2522 2524
mp 37 2515 2525
intro 2526
mp 207 2509 2527
mp 2333 1117 2528
intro 2529
gen 2530
mp 122 2327 2531
intro 2532
dne 2533
intro 2534
intro 2535
gen 2536
gen 2537
gen 2538
mp 874 2304 2539
intro 2540
+ 0 495
= 504 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
+ 0 462
= 702 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 2432
spec 458 17 1117
spec 2558 1 2559
+ 848 493
+ 2032 495
= 2561 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
+ 829 460
+ 2021 462
= 2570 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 471 2550
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2578 2585
+ 827 731
+ 829 959
= 2587 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
= 1723 1031
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2595 2602
all 2603
+ 827 709
+ 829 1070
= 2605 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 1558 1071
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2613 2620
all 2621
all 2622
spec 841 17 1117
spec 2623 1 2624
spec 2604 0 2625
spec 2586 5 2626
+ 142 127
+ 2628 460
= 2629 472
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
+ 5 0
= 1 2021
add0 5
law 2639
refl 2637
law 2641
subst 2638 2637 5 2640 2642
refl 8
law 2644
spec 2196 8 2207
mp 856 2646 1117
subst 2195 8 8 2645 2647
subst 2636 5 2637 2643 2648
mp 2569 2627 2649
mp 2549 2560 2650
intro 2651
mp 857 1117 2652
= 2561 505
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
+ 2628 462
= 702 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2636 2668
spec 2205 8 2206
spec 2669 5 2670
+ 142 0
+ 2672 462
= 702 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2585 2578
imp 2602 2595
all 2682
imp 2620 2613
all 2684
all 2685
spec 846 17 1117
spec 2686 1 2687
spec 2683 0 2688
spec 2681 5 2689
imp 2432 2557
spec 528 17 1117
spec 2691 1 2692
mp 437 2693 1117
mp 2549 2690 2694
subst 2680 8 8 2645 2695
subst 2636 2637 5 2640 2696
mp 2660 2671 2697
intro 2698
mp 858 2653 2699
intro 2700
gen 2701
gen 2702
gen 2703
mp 864 2541 2704
intro 2705
+ 127 273
+ 2707 731
+ 2328 959
= 2708 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
+ 142 699
+ 2717 709
+ 2342 1070
= 2718 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
+ 2707 802
= 2727 2709
imp 2728 89
all 2729
imp 2730 89
spec 2724 5 1117
spec 2729 1 1117
= 2727 1
+ 17 461
+ 273 802
+ 127 2736
= 2737 1
+ 17 463
+ 127 1723
= 2740 1
* 1 273
+ 2742 829
+ 2328 731
= 1 2744
= 2744 1
+ 829 2742
* 5 699
+ 2328 2748
= 2749 1
+ 2742 127
+ 17 2751
+ 2748 1
+ 127 2753
+ 2748 128
= 2754 2755
+ 142 8
+ 5 143
= 2757 2758
all 2759
spec 34 17 1117
spec 2760 2742 2761
spec 2756 127 2762
+ 127 2742
+ 17 2764
+ 142 2748
+ 127 2766
= 2767 128
+ 1 142
= 143 2769
spec 15 127 1117
spec 2770 2742 2771
refl 2765
law 2773
subst 2768 2764 2751 2772 2774
+ 127 143
= 2329 2776
+ 2387 1
= 2778 2757
all 2779
spec 23 17 1117
spec 2780 127 2781
spec 2777 2742 2782
subst 2750 2765 2752 2775 2783
subst 2750 2752 2743 2763 2784
= 2744 2329
* 1 699
= 959 2787
spec 66 273 1117
spec 2788 1 2789
refl 830
law 2791
subst 2786 462 2742 2790 2792
subst 2746 2747 2743 2785 2793
subst 2745 830 2743 2794 2792
= 2740 128
= 1723 1
= 1723 143
refl 463
law 2799
subst 2798 462 2742 2790 2800
subst 2797 2764 2751 2772 2801
refl 2739
law 2803
subst 2796 463 2751 2802 2804
subst 2741 2752 2743 2763 2805
subst 2741 2743 830 2795 2806
= 2737 128
refl 2735
law 2809
subst 2808 461 463 1117 2810
subst 2738 2739 830 2807 2811
* 5 273
+ 2813 827
= 1 2737
+ 2813 142
+ 17 2816
* 17 699
+ 2818 1
+ 127 2819
+ 2818 128
= 2820 2821
spec 2760 2813 2761
spec 2822 142 2823
= 2736 1
+ 142 2813
+ 1 273
= 2382 2827
spec 15 142 1117
spec 2828 2813 2829
= 2736 2382
spec 2788 5 2789
refl 461
law 2833
subst 2831 460 2813 2832 2834
subst 2825 2826 2816 2830 2835
subst 2808 461 2816 2836 2810
subst 2738 2817 2814 2824 2837
subst 2815 2735 2814 2838 2810
+ 827 2813
+ 2707 2818
= 2841 1
+ 17 2826
+ 273 2818
+ 127 2844
= 2845 128
refl 2843
law 2847
subst 2846 2826 2816 2830 2848
+ 2707 1
+ 127 2382
= 2850 2851
spec 2780 142 2781
spec 2852 2813 2853
subst 2842 2843 2817 2849 2854
subst 2842 2817 2814 2824 2855
= 2727 2850
refl 828
law 2858
subst 2857 460 2813 2832 2859
subst 2734 2840 2814 2856 2860
subst 2734 2814 2735 2839 2861
subst 2734 2735 830 2812 2862
mp 831 2733 2863
intro 2864
mp 2731 2732 2865
intro 2866
mp 2726 1117 2867
intro 2868
gen 2869
mp 466 1117 2870
intro 2871
dne 2872
mp 2716 1117 2873
intro 2874
gen 2875
mp 469 1117 2876
intro 2877
dne 2878
intro 2879
gen 2880
gen 2881
gen 2882
gen 2883
mp 847 2706 2884
intro 2885
= 2736 960
imp 2887 89
all 2888
imp 2889 89
spec 1735 5 1117
spec 2888 1 1117
= 2735 2739
+ 1 2736
+ 1 1723
= 2894 2895
= 2736 1723
imp 2896 2897
+ 699 704
+ 1 2899
= 2900 13
= 2899 5
imp 2901 2902
all 2903
spec 46 461 1117
spec 2904 463 2905
spec 2898 17 2906
= 1 2740
subst 2908 2739 2743 2806 2804
subst 2746 2743 2739 2909 2794
subst 2734 830 2739 2910 1117
= 1 2727
subst 2912 828 2814 2861 2859
subst 2738 2814 828 2913 2838
subst 2738 828 2739 2911 2914
mp 2893 2907 2915
mp 464 2892 2916
intro 2917
mp 2890 2891 2918
intro 2919
mp 1737 1117 2920
intro 2921
gen 2922
mp 833 1117 2923
intro 2924
dne 2925
mp 967 1117 2926
intro 2927
gen 2928
mp 836 1117 2929
intro 2930
dne 2931
intro 2932
gen 2933
gen 2934
gen 2935
gen 2936
mp 842 2886 2937
intro 2938
spec 92 5 1117
subst 437 5 1 1117 2940
intro 2941
gen 2942
gen 2943
mp 826 2939 2944
intro 2945
+ 1097 731
= 2947 960
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 625 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 2947 1597
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
= 377 273
imp 2970 89
all 2971
imp 2972 89
= 377 142
imp 2974 89
all 2975
imp 2976 89
imp 277 281
imp 1055 2978
all 2979
imp 2980 89
imp 2977 2981
imp 2982 89
imp 2983 89
imp 2973 2984
imp 2985 89
= 59 693
imp 2987 89
all 2988
imp 2989 89
imp 1055 260
imp 2990 2991
all 2992
imp 2993 89
imp 277 2994
imp 2995 89
imp 2996 89
imp 1055 2997
imp 2998 89
+ 695 709
= 3000 1071
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 928 3010
imp 2999 3011
= 59 690
imp 3013 89
all 3014
imp 3015 89
imp 3016 669
all 3017
imp 3018 89
imp 260 3019
imp 3020 89
imp 3021 89
imp 2990 3022
imp 3023 89
* 1354 17
+ 3025 493
= 3026 505
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 401 3036
imp 3024 3037
all 3038
spec 770 142 1117
spec 3039 127 3040
spec 3012 17 3041
mp 2986 3042 1117
mp 1029 3043 1117
= 3000 1264
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 1068 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
* 5 17
= 1 3058
imp 1217 3059
= 1241 774
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 1068 3065
imp 3066 89
imp 1223 3067
imp 3068 89
imp 3060 3069
imp 3070 89
imp 3071 89
all 3072
= 1 774
imp 395 3074
* 127 142
= 406 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 405 3081
imp 3082 89
imp 401 3083
imp 3084 89
imp 3075 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
spec 421 64 1117
spec 3090 142 3091
+ 3025 1295
= 3093 1297
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 1194 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
spec 3104 1 1117
mp 3068 1117 1117
intro 3108
intro 3109
mp 3070 1117 3110
intro 3111
dne 3112
mp 1223 3113 1117
mp 1068 1117 1117
intro 3115
intro 3116
mp 3066 3114 3117
intro 3118
dne 3119
mp 1068 1117 3120
* 690 3076
+ 3122 709
= 3123 1264
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
+ 3122 1070
= 3000 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
* 1354 127
+ 3139 1295
* 142 273
* 1354 3141
+ 3142 697
= 3140 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
+ 3142 1295
= 3151 1575
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
= 3140 1575
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3158 3165
imp 3150 3166
* 1415 142
+ 3168 1355
= 3169 1643
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 3169 1652
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1659 3183
imp 3176 3184
all 3185
* 699 3058
+ 142 1416
+ 127 1418
= 3188 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
+ 127 1416
+ 17 1418
= 3197 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
= 3188 3198
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3205 3212
imp 3196 3213
all 3214
all 3215
spec 491 273 1117
spec 3216 959 3217
spec 3186 3187 3218
spec 3167 127 3219
+ 3076 1070
= 1687 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
+ 3141 697
= 1574 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
+ 774 1295
* 17 3141
+ 3238 697
= 3237 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3236 3246
+ 772 1355
+ 774 1357
= 3248 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 1650 3256
all 3257
+ 772 1416
+ 774 1418
= 3259 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3196 3267
all 3268
all 3269
spec 786 273 1117
spec 3270 1 3271
spec 3258 3058 3272
spec 3247 699 3273
imp 1166 3074
= 1195 3076
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 1194 3280
imp 3281 89
imp 1172 3282
imp 3283 89
imp 3275 3284
imp 3285 89
= 1794 3229
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3286 3293
= 1 3076
imp 395 3295
= 406 3141
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 405 3301
imp 3302 89
imp 401 3303
imp 3304 89
imp 3296 3305
imp 3306 89
* 273 699
+ 3308 377
= 448 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3307 3316
all 3317
spec 667 3058 1117
spec 3318 273 3319
spec 3294 1 3320
mp 3071 3321 1117
mp 3228 3274 3322
mp 3138 3220 3323
+ 1294 697
= 1794 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
* 731 17
* 1097 127
= 3334 1
* 5 2818
* 693 774
= 1 3337
= 3337 1
* 5 802
* 17 704
= 3341 70
* 1 693
= 1070 3343
spec 66 699 1117
spec 3344 17 3345
refl 3340
law 3347
subst 3342 802 2818 3346 3348
* 2748 17
* 17 693
* 3351 1
* 17 1070
= 3352 3353
* 163 1
* 127 59
= 3355 3356
all 3357
spec 86 5 1117
spec 3358 699 3359
spec 3354 17 3360
* 1 127
= 3334 3362
spec 3344 5 3345
refl 3333
law 3365
subst 3363 731 2748 3364 3366
= 1 3334
* 1097 1
* 693 70
= 3369 3370
* 1295 1
* 690 59
= 3372 3373
all 3374
spec 86 699 1117
spec 3375 5 3376
spec 3371 17 3377
subst 3368 3333 3187 3378 3366
subst 3339 3333 3350 3367 3379
subst 3339 3350 3340 3361 3380
subst 3339 3340 3336 3349 3381
refl 3187
law 3383
subst 3338 3187 3336 3382 3384
* 3351 127
= 3386 1
subst 3387 3340 3336 3349 3361
subst 3335 3350 3336 3388 3367
subst 3335 3336 3187 3385 3389
* 690 127
+ 3391 709
= 3392 1605
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 1354 142
+ 3400 1295
+ 693 697
= 3401 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
* 3400 17
+ 3410 1295
+ 1097 697
= 3411 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3409 3419
* 1415 273
+ 3421 1355
= 3422 1643
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
* 3421 17
+ 3430 1355
+ 558 1357
= 3431 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3429 3439
all 3440
+ 161 1416
+ 558 1418
= 3442 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3196 3450
all 3451
all 3452
spec 800 273 1117
spec 3453 731 3454
spec 3441 142 3455
spec 3420 17 3456
mp 3399 3457 1117
subst 3332 3333 3187 3390 3458
subst 3158 161 127 1117 3459
mp 3130 3324 3460
mp 3051 3121 3461
intro 3462
mp 3054 3107 3463
intro 3464
mp 3106 1117 3465
intro 3466
gen 3467
mp 3073 3092 3468
intro 3469
dne 3470
mp 3057 1117 3471
intro 3472
gen 3473
mp 2969 3044 3474
intro 3475
dne 3476
mp 2960 1117 3477
intro 3478
gen 3479
mp 245 1117 3480
intro 3481
dne 3482
intro 3483
intro 3484
intro 3485
gen 3486
gen 3487
gen 3488
gen 3489
mp 823 2946 3490
intro 3491
+ 706 731
+ 616 959
= 3493 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
* 273 142
+ 3502 1070
= 1263 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 699 558
+ 706 3511
= 3512 3494
imp 3513 89
all 3514
imp 3515 89
spec 3508 69 1117
* 273 69
+ 161 3518
* 273 70
+ 558 3520
= 3519 3521
spec 3514 70 1117
= 3512 1
* 461 17
* 2736 127
= 3526 1
* 463 17
* 1723 127
= 3529 1
* 17 273
* 1 3531
+ 3532 774
* 699 163
+ 616 3534
= 1 3535
= 3535 1
+ 774 3532
+ 3076 1
+ 1 3076
= 3539 3540
spec 15 774 1117
spec 3541 3532 3542
+ 774 3520
+ 3076 3534
= 3545 3539
= 3534 1
* 1 17
* 273 3548
* 5 127
* 699 3550
= 3551 1
* 1 729
* 5 728
= 3554 59
spec 2788 17 2789
refl 3553
law 3557
subst 3555 729 3531 3556 3558
* 2742 17
* 2748 1
* 5 959
= 3561 3562
spec 86 1 1117
spec 85 273 3564
spec 3563 17 3565
* 462 17
* 731 127
= 3568 3362
refl 3567
law 3570
subst 3569 462 2742 2790 3571
= 1 3568
* 731 1
* 699 59
= 3574 3575
* 709 1
* 693 59
= 3577 3578
all 3579
spec 86 273 1117
spec 3580 1 3581
spec 3576 17 3582
subst 3573 3567 3549 3583 3571
subst 3552 3567 3560 3572 3584
subst 3552 3560 3553 3566 3585
subst 3552 3553 3532 3559 3586
= 3534 959
= 377 3362
spec 66 17 1117
spec 3589 1 3590
refl 3520
law 3592
subst 3588 70 3548 3591 3593
subst 3547 3549 3532 3587 3594
refl 3544
law 3596
subst 3546 3520 3532 3595 3597
+ 1 3534
= 3535 3599
* 1 142
= 495 3601
spec 66 127 1117
spec 3602 17 3603
refl 3521
law 3605
subst 3600 558 774 3604 3606
subst 3537 3544 3538 3598 3607
subst 3537 3538 3533 3543 3608
subst 3536 3521 3533 3609 3606
* 2751 17
+ 2748 142
* 3612 127
= 3613 1
+ 3560 558
* 2748 127
+ 3616 616
= 3617 1
+ 3532 558
* 127 699
* 5 3620
+ 3621 616
+ 3621 1
= 3622 3623
refl 3619
law 3625
subst 3624 558 774 3604 3626
+ 1 616
= 3617 3628
= 3616 1
subst 3630 3553 3532 3559 3566
refl 3615
law 3632
subst 3629 3560 3532 3631 3633
subst 3618 3619 3533 3627 3634
* 3612 1
+ 3561 495
= 3636 3637
+ 3351 5
* 3639 1
+ 3352 59
= 3640 3641
all 3642
spec 80 2742 1117
spec 3643 127 3644
spec 3638 17 3645
subst 3614 3615 3533 3635 3646
= 3529 3362
refl 3528
law 3649
subst 3648 463 2751 2802 3650
subst 3530 3611 3533 3647 3651
subst 3530 3533 3521 3610 3652
= 3526 3362
refl 3525
law 3655
subst 3654 461 463 1117 3656
subst 3527 3528 3521 3653 3657
* 5 3531
+ 3659 772
= 1 3526
* 2816 17
+ 2818 273
* 3663 127
= 3664 1
* 2813 17
+ 3666 161
* 2818 127
+ 3668 706
= 3669 1
+ 3659 161
* 17 3620
+ 3672 706
+ 3672 1
= 3673 3674
= 462 2742
spec 66 142 1117
spec 3676 17 3677
refl 3671
law 3679
subst 3675 161 772 3678 3680
= 3669 707
= 3668 1
* 5 729
* 17 728
= 3685 70
refl 3684
law 3687
subst 3686 729 3531 3556 3688
* 2818 1
* 17 959
= 3690 3691
spec 3358 273 3359
spec 3692 17 3693
subst 3683 3684 3659 3689 3694
refl 3667
law 3696
subst 3682 3666 3659 3695 3697
subst 3670 3671 3660 3681 3698
* 3663 1
+ 3690 462
= 3700 3701
* 127 693
+ 3703 5
* 3704 1
* 3703 1
+ 3706 59
= 3705 3707
all 3708
spec 80 2813 1117
spec 3709 142 3710
spec 3702 17 3711
subst 3665 3667 3660 3699 3712
subst 3654 461 2816 2836 3656
subst 3527 3662 3660 3713 3714
subst 3661 3525 3660 3715 3656
+ 772 3659
* 127 273
+ 3718 1
+ 1 3718
= 3719 3720
spec 15 772 1117
spec 3721 3659 3722
+ 772 3518
+ 3718 3511
= 3725 3719
= 3511 1
* 273 3058
* 699 774
= 3729 1
* 460 17
* 802 127
= 3732 3362
refl 3731
law 3734
subst 3733 460 2813 2832 3735
= 1 3732
* 802 1
* 699 70
= 3738 3739
spec 3580 5 3581
spec 3740 17 3741
subst 3737 3731 3728 3742 3735
subst 3730 3731 3666 3736 3743
subst 3730 3666 3684 3694 3744
subst 3730 3684 3659 3689 3745
= 3511 959
spec 3589 5 3590
refl 3518
law 3749
subst 3747 69 3058 3748 3750
subst 3727 3728 3659 3746 3751
refl 3724
law 3753
subst 3726 3518 3659 3752 3754
+ 1 3511
= 3512 3756
refl 3519
law 3758
subst 3757 161 772 3678 3759
subst 3524 3724 3717 3755 3760
subst 3524 3717 3660 3723 3761
subst 3524 3660 3525 3716 3762
subst 3524 3525 3521 3658 3763
mp 3522 3523 3764
intro 3765
mp 3516 3517 3766
intro 3767
mp 3510 1117 3768
intro 3769
gen 3770
mp 466 1117 3771
intro 3772
dne 3773
mp 3501 1117 3774
intro 3775
gen 3776
mp 469 1117 3777
intro 3778
dne 3779
intro 3780
gen 3781
gen 3782
gen 3783
gen 3784
mp 801 3492 3785
intro 3786
+ 3718 731
+ 3076 959
= 3788 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
* 142 699
+ 3797 709
+ 3141 1070
= 3798 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
= 3725 3789
imp 3807 89
all 3808
imp 3809 89
spec 3804 69 1117
= 3724 3544
spec 3808 70 1117
= 3725 1
* 17 461
* 127 2736
= 3816 1
* 17 463
* 127 1723
= 3819 1
= 1 3545
= 3545 1
subst 3822 3538 3533 3543 3598
subst 3821 3544 3533 3823 3597
* 17 2751
* 127 3612
= 3826 1
* 17 2742
+ 3828 774
* 127 2748
+ 3830 3076
= 3831 3540
= 3830 1
* 3548 273
* 3550 1
* 5 377
= 3835 3836
spec 85 17 3564
spec 3837 273 3838
* 70 273
* 163 699
= 3841 2787
refl 3840
law 3843
subst 3842 70 3548 3591 3844
= 1 3841
* 493 1
* 142 59
= 3847 3848
all 3849
spec 86 17 1117
spec 3850 1 3851
spec 3357 273 3852
subst 3846 3840 3828 3853 3844
subst 3833 3840 3834 3845 3854
subst 3833 3834 3532 3839 3855
refl 3829
law 3857
subst 3832 3828 3532 3856 3858
* 127 2753
+ 3830 377
= 3860 3861
* 142 8
+ 493 495
= 3863 3864
all 3865
spec 74 17 1117
spec 3866 2742 3867
spec 3862 127 3868
subst 3827 3829 3533 3859 3869
= 3819 377
refl 3818
law 3872
subst 3871 463 2751 2802 3873
subst 3820 3825 3533 3870 3874
subst 3820 3533 3544 3824 3875
= 3816 377
refl 3815
law 3878
subst 3877 461 463 1117 3879
subst 3817 3818 3544 3876 3880
= 1 3816
* 17 2816
* 127 3663
= 3884 1
* 17 2813
+ 3886 772
* 127 2818
+ 3888 3718
= 3889 3720
= 3888 1
* 3058 273
* 774 1
* 17 377
= 3893 3894
spec 3358 17 3359
spec 3895 273 3896
* 69 273
* 558 699
= 3899 2787
refl 3898
law 3901
subst 3900 69 3058 3748 3902
= 1 3899
* 558 1
* 127 70
= 3905 3906
spec 3850 5 3851
spec 3907 273 3908
subst 3904 3898 3886 3909 3902
subst 3891 3898 3892 3903 3910
subst 3891 3892 3659 3897 3911
refl 3887
law 3913
subst 3890 3886 3659 3912 3914
* 127 2819
+ 3888 377
= 3916 3917
spec 3866 2813 3867
spec 3918 142 3919
subst 3885 3887 3660 3915 3920
subst 3877 461 2816 2836 3879
subst 3817 3883 3660 3921 3922
subst 3882 3815 3660 3923 3879
subst 3814 3717 3660 3723 3755
subst 3814 3660 3815 3924 3925
subst 3814 3815 3544 3881 3926
mp 3812 3813 3927
intro 3928
mp 3810 3811 3929
intro 3930
mp 3806 1117 3931
intro 3932
gen 3933
mp 466 1117 3934
intro 3935
dne 3936
mp 3796 1117 3937
intro 3938
gen 3939
mp 469 1117 3940
intro 3941
dne 3942
intro 3943
gen 3944
gen 3945
gen 3946
gen 3947
mp 787 3787 3948
intro 3949
+ 704 802
+ 709 959
+ 3952 142
= 3951 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 303 3966
imp 1055 669
all 3968
imp 3969 89
imp 260 3970
imp 3971 89
imp 3972 89
imp 277 3973
imp 3974 89
+ 3391 729
+ 1295 462
+ 3977 142
= 3976 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3975 3991
all 3992
spec 754 17 1117
spec 3993 5 3994
spec 3967 1 3995
mp 677 3996 1117
= 803 2188
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 2969 89
= 3000 1605
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
= 3093 3402
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
= 699 208
imp 4029 89
all 4030
spec 326 273 1117
mp 1223 4032 1117
* 1415 17
+ 4034 1355
+ 690 1357
= 4035 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
+ 699 772
* 1354 4047
+ 4048 1295
= 4049 3402
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
+ 142 3548
spec 4044 4057 1117
+ 273 3550
* 690 4059
* 693 142
+ 4060 4061
= 4062 1605
imp 4063 89
all 4064
imp 4065 89
spec 4054 127 1117
* 693 4057
+ 4068 728
+ 1097 5
* 699 4070
+ 273 4071
= 4069 4072
spec 4064 4070 1117
= 4062 1
+ 4061 728
* 1070 17
+ 4076 4077
+ 691 4061
* 1295 127
+ 4079 4080
= 4081 1
+ 2947 273
+ 4083 4077
+ 3391 3548
+ 4085 699
+ 4086 4080
+ 3391 17
* 1 4088
+ 699 4089
= 4087 4090
= 1 693
refl 699
law 4093
subst 4092 699 208 1117 4094
* 6 17
+ 3391 4096
+ 4097 699
+ 4098 4080
= 4099 1
* 1 3351
+ 3351 273
+ 5 4102
+ 4101 4103
+ 64 4104
* 208 4070
+ 273 4106
* 6 4088
+ 699 4108
= 1 4109
= 4109 1
+ 5 3351
+ 4101 4112
+ 64 4113
+ 273 4114
* 127 690
* 5 4116
+ 17 4116
+ 4117 4118
+ 3058 4119
+ 699 4120
= 4121 1
+ 273 4113
+ 64 4123
+ 699 4119
+ 3058 4125
+ 3058 1
= 4126 4127
= 4125 1
+ 273 4112
+ 4101 4130
+ 699 4118
+ 4117 4132
+ 4117 1
= 4133 4134
= 4132 1
+ 273 3351
+ 5 4137
+ 699 4116
+ 17 4139
= 4140 25
+ 1 699
= 2408 4142
spec 15 273 1117
spec 4143 3351 4144
refl 4138
law 4146
subst 4141 4137 4102 4145 4147
+ 699 25
+ 17 2408
= 4149 4150
+ 693 8
+ 693 1
+ 5 4153
= 4152 4154
all 4155
spec 34 273 1117
spec 4156 5 4157
spec 4151 3351 4158
subst 4136 4138 4103 4148 4159
refl 4131
law 4161
subst 4135 4130 4103 4160 4162
+ 699 4134
+ 4117 2408
= 4164 4165
spec 4156 4101 4157
spec 4166 4112 4167
subst 4129 4131 4104 4163 4168
refl 4124
law 4170
subst 4128 4123 4104 4169 4171
+ 699 4127
+ 3058 2408
= 4173 4174
spec 4156 64 4157
spec 4175 4113 4176
subst 4122 4124 4105 4172 4177
= 4109 2408
= 4108 1
* 231 4112
+ 51 5
* 4182 4118
= 4183 1
+ 64 4101
+ 4112 4185
+ 3058 4117
+ 4118 4187
= 4188 1
+ 4101 3351
+ 64 4190
+ 5 4191
+ 4117 4116
+ 3058 4193
+ 17 4194
= 4195 1
+ 5 4190
+ 64 4197
+ 17 4193
+ 3058 4199
= 4200 4127
+ 17 4134
+ 4117 25
= 4202 4203
+ 127 8
+ 5 128
= 4205 4206
all 4207
spec 34 5 1117
spec 4208 4101 4209
spec 4204 3351 4210
refl 4198
law 4212
subst 4201 4197 4113 4211 4213
+ 17 4127
+ 3058 25
= 4215 4216
spec 4208 64 4209
spec 4217 4190 4218
subst 4196 4198 4114 4214 4219
+ 3351 4185
+ 5 4221
+ 4116 4187
+ 17 4223
= 4224 25
= 4223 1
+ 3351 4101
+ 64 4227
+ 4116 4117
+ 3058 4229
= 4230 4127
+ 4116 1
+ 1 4116
= 4232 4233
spec 15 3351 1117
spec 4234 4101 4235
refl 4228
law 4237
subst 4231 4227 4190 4236 4238
+ 4116 4127
+ 3058 4232
= 4240 4241
* 142 1354
+ 4243 8
+ 4243 1
+ 5 4245
= 4244 4246
all 4247
spec 34 3351 1117
spec 4248 64 4249
spec 4242 4101 4250
subst 4226 4228 4191 4239 4251
refl 4222
law 4253
subst 4225 4221 4191 4252 4254
+ 4118 1
+ 17 4232
= 4256 4257
= 174 4205
all 4259
spec 23 5 1117
spec 4260 3351 4261
spec 4258 4185 4262
subst 4189 4222 4192 4255 4263
subst 4189 4192 4114 4220 4264
* 51 4112
* 1 4112
+ 4266 4267
* 51 4118
* 5 4118
+ 4269 4270
= 4271 1
+ 4112 4267
+ 4118 4270
= 4274 4256
* 5 25
+ 3058 59
= 4276 4277
spec 74 1 1117
spec 73 5 4279
spec 4278 3351 4280
refl 4273
law 4282
subst 4275 4267 4185 4281 4283
+ 1 4270
= 4271 4285
= 4269 1
* 51 5
* 51 3351
+ 4288 4289
* 51 17
* 51 4116
+ 4291 4292
= 4293 1
+ 5 4289
+ 17 4292
= 4296 25
spec 56 3351 1117
refl 4295
law 4299
subst 4297 4289 3351 4298 4300
+ 1 4292
= 4293 4302
spec 56 5 1117
refl 4290
law 4305
subst 4303 4288 5 4304 4306
subst 4294 4295 4112 4301 4307
* 51 25
+ 4291 55
= 4309 4310
* 51 8
+ 4288 55
= 4312 4313
all 4314
spec 74 51 1117
spec 4315 5 4316
spec 4311 3351 4317
subst 4287 4290 4112 4308 4318
refl 4268
law 4320
subst 4286 4266 4112 4319 4321
subst 4272 4273 4186 4284 4322
* 4182 1
+ 55 59
= 4324 4325
all 4326
spec 80 51 1117
spec 4327 1 4328
spec 4326 4112 4329
subst 4184 4268 4186 4323 4330
subst 4184 4186 4114 4265 4331
* 231 4070
* 4182 4088
= 4334 4324
= 4088 1
spec 4234 5 4235
= 4088 42
* 1 690
= 697 4339
spec 66 693 1117
spec 4340 17 4341
refl 4070
law 4343
subst 4338 1097 3351 4342 4344
subst 4336 3639 4112 4337 4345
refl 4333
law 4347
subst 4335 4070 4112 4346 4348
= 4108 4089
= 6 1
+ 1 51
spec 15 1 1117
spec 14 51 4353
+ 5 51
= 1 4355
= 4355 1
+ 1 0
s 4358
s 2637
= 4360 208
add0 1
law 4362
refl 4359
law 4364
subst 4361 4358 1 4363 4365
addS 1 0
law 4367
subst 4357 4359 208 4366 4368
refl 4352
law 4370
subst 4356 4352 208 4369 4371
subst 4351 4352 231 4354 4372
refl 4106
law 4374
subst 4350 208 231 4373 4375
subst 4180 4333 4181 4349 4376
subst 4180 4181 4114 4332 4377
refl 4107
law 4379
subst 4179 4106 4114 4378 4380
subst 4111 4115 4105 4178 4381
subst 4110 4107 4105 4382 4380
+ 64 4103
+ 4384 4101
+ 4116 699
+ 17 4386
+ 3058 4387
+ 4388 4117
= 4389 1
+ 4103 4101
+ 64 4391
+ 4387 4117
+ 3058 4393
= 4394 4127
= 4393 1
+ 4101 4102
+ 5 4397
spec 4204 4102 4210
+ 4102 4101
+ 5 4400
+ 4386 4117
+ 17 4402
= 4403 25
= 4402 1
+ 4101 273
+ 3351 4406
+ 4116 4134
+ 4117 4232
= 4408 4409
spec 4248 4101 4249
spec 4410 273 4411
+ 273 4101
+ 3351 4413
+ 699 4117
+ 4116 4415
= 4416 4232
spec 4143 4101 4144
refl 4414
law 4419
subst 4417 4413 4406 4418 4420
+ 4386 1
+ 4116 2408
= 4422 4423
+ 4243 5
+ 4425 1
= 4426 4244
all 4427
spec 23 3351 1117
spec 4428 273 4429
spec 4424 4101 4430
subst 4405 4414 4407 4421 4431
subst 4405 4407 4397 4412 4432
refl 4401
law 4434
subst 4404 4400 4397 4433 4435
+ 4387 1
+ 17 4422
= 4437 4438
spec 4260 4102 4261
spec 4439 4101 4440
subst 4396 4401 4398 4436 4441
subst 4396 4398 4104 4399 4442
refl 4392
law 4444
subst 4395 4391 4104 4443 4445
+ 4388 1
+ 3058 4437
= 4447 4448
+ 774 5
+ 4450 1
+ 774 8
= 4451 4452
all 4453
spec 23 64 1117
spec 4454 4103 4455
spec 4449 4101 4456
subst 4390 4392 4105 4446 4457
+ 4384 4077
+ 4388 4080
= 4460 4447
= 4080 1
* 3343 17
* 5 690
* 4464 127
= 4465 1
* 1 1097
* 5 3391
= 4468 59
refl 4467
law 4470
subst 4469 1097 3351 4342 4471
* 4464 1
* 5 697
= 4473 4474
spec 85 693 3564
spec 4475 17 4476
subst 4466 4467 4101 4472 4477
= 4080 3362
spec 4340 1 4341
refl 4077
law 4481
subst 4479 1070 3343 4480 4482
subst 4462 4463 4101 4478 4483
refl 4459
law 4485
subst 4461 4077 4101 4484 4486
+ 1 4080
= 4099 4488
* 208 5
+ 1097 4490
+ 4491 273
= 4098 1
+ 64 4112
+ 4494 273
+ 3058 4118
+ 4496 699
= 4497 1
+ 4112 273
+ 64 4499
+ 4118 699
+ 3058 4501
= 4502 4127
spec 4258 273 4262
refl 4500
law 4505
subst 4503 4499 4103 4504 4506
+ 4496 1
+ 3058 4256
= 4508 4509
spec 4454 4112 4455
spec 4510 273 4511
subst 4498 4500 4384 4507 4512
= 4098 4142
= 4097 1
+ 64 5
+ 3351 4516
+ 3058 17
+ 4116 4518
= 4519 1
+ 64 3639
+ 4116 17
+ 3058 4522
= 4523 4127
refl 4521
law 4525
subst 4524 3639 4112 4337 4526
spec 4242 5 4250
subst 4520 4521 4494 4527 4528
+ 3351 4490
+ 4116 4096
= 4531 4232
= 4096 1
* 231 5
* 4182 17
= 4535 1
+ 5 64
spec 15 5 1117
spec 2165 64 4538
+ 4288 64
+ 4291 3058
+ 1 3058
= 4541 4542
refl 4540
law 4544
subst 4543 4288 5 4304 4545
spec 4326 5 4329
subst 4536 4540 4537 4546 4547
subst 4536 4537 4516 4539 4548
= 4096 3548
refl 4490
law 4551
subst 4550 208 231 4373 4552
subst 4533 4534 4516 4549 4553
refl 4530
law 4555
subst 4532 4490 4516 4554 4556
+ 1 4096
= 4097 4558
refl 4491
law 4560
subst 4559 1097 3351 4342 4561
subst 4515 4530 4517 4557 4562
subst 4515 4517 4494 4529 4563
refl 4492
law 4565
subst 4514 4491 4494 4564 4566
subst 4493 4495 4384 4513 4567
+ 4492 4077
refl 4569
law 4570
subst 4489 4492 4384 4568 4571
subst 4100 4459 4385 4487 4572
subst 4100 4385 4105 4458 4573
subst 4100 4105 4107 4383 4574
subst 4091 208 699 4095 4575
= 4081 4488
refl 4078
law 4578
subst 4577 4076 4083 1117 4579
subst 4082 4084 4072 4576 4580
* 142 693
+ 3620 4582
+ 4101 4583
= 1 4081
+ 4583 4101
* 273 690
+ 4582 4587
+ 4588 4117
= 4589 1
+ 4101 4582
+ 3620 4591
+ 4582 4134
+ 4582 1
+ 4117 4594
= 4593 4595
+ 4587 8
+ 4587 1
+ 5 4598
= 4597 4599
all 4600
spec 34 3620 1117
spec 4601 4101 4602
spec 4596 4582 4603
+ 4582 4101
+ 3620 4605
+ 4587 4117
+ 4582 4607
= 4608 4594
+ 1 4587
= 4598 4610
spec 15 4582 1117
spec 4611 4101 4612
refl 4606
law 4614
subst 4609 4605 4591 4613 4615
+ 4588 1
+ 4582 4598
= 4617 4618
+ 4587 5
+ 4620 1
= 4621 4597
all 4622
spec 23 3620 1117
spec 4623 4582 4624
spec 4619 4101 4625
subst 4590 4606 4592 4616 4626
subst 4590 4592 4584 4604 4627
+ 4583 4077
+ 4588 4080
= 4630 4617
refl 4629
law 4632
subst 4631 4077 4101 4484 4633
= 4079 1
+ 4582 3620
spec 4611 3620 4612
+ 4582 728
+ 4587 4061
= 4639 4598
spec 3344 127 3345
refl 4638
law 4642
subst 4640 728 3620 4641 4643
+ 1 4061
= 4079 4645
spec 4340 142 4341
refl 4076
law 4648
subst 4646 4061 4582 4647 4649
subst 4635 4638 4636 4644 4650
subst 4635 4636 4583 4637 4651
subst 4577 4076 4583 4652 4579
subst 4082 4629 4586 4634 4653
subst 4082 4586 4584 4628 4654
subst 4585 4078 4584 4655 4579
+ 4591 3620
+ 4117 4587
+ 4658 4582
= 4659 1
+ 4101 4636
+ 4587 4582
+ 4117 4662
= 4663 4134
refl 4661
law 4665
subst 4664 4636 4583 4637 4666
+ 4658 1
+ 4117 4598
= 4668 4669
* 17 4243
+ 4671 5
+ 4672 1
+ 4671 8
= 4673 4674
all 4675
spec 23 4101 1117
spec 4676 4582 4677
spec 4670 3620 4678
subst 4660 4661 4584 4667 4679
+ 4591 728
+ 4658 4061
= 4682 4668
refl 4681
law 4684
subst 4683 728 3620 4641 4685
= 4062 4645
= 4060 1
+ 3548 142
* 693 4689
+ 3550 273
* 690 4691
= 4692 1
* 693 3548
+ 4694 4061
* 690 3550
+ 4696 691
= 4697 1
+ 4101 4061
+ 4117 691
= 4700 4134
refl 4699
law 4702
subst 4701 4061 4582 4647 4703
+ 1 691
= 4697 4705
= 4696 1
= 1 4080
* 1355 1
* 1354 59
= 4709 4710
all 4711
spec 86 693 1117
spec 4712 1 4713
spec 3374 17 4714
subst 4708 4077 4694 4715 4482
subst 4707 4077 4463 4483 4716
subst 4707 4463 4467 4477 4717
subst 4707 4467 4101 4472 4718
refl 4695
law 4720
subst 4706 4694 4101 4719 4721
subst 4698 4699 4591 4704 4722
+ 3550 1
* 690 4724
+ 4696 697
= 4725 4726
* 1354 8
+ 1355 1357
= 4728 4729
all 4730
spec 74 693 1117
spec 4731 3548 4732
spec 4727 142 4733
subst 4693 4695 4591 4723 4734
= 4060 697
spec 2828 3548 2829
refl 4068
law 4738
subst 4736 4057 4689 4737 4739
subst 4688 4690 4591 4735 4740
refl 4069
law 4742
subst 4687 4068 4591 4741 4743
subst 4075 4681 4657 4686 4744
subst 4075 4657 4584 4680 4745
subst 4075 4584 4078 4656 4746
subst 4075 4078 4072 4581 4747
mp 4073 4074 4748
intro 4749
mp 4066 4067 4750
intro 4751
mp 4056 4058 4752
intro 4753
mp 4046 1117 4754
intro 4755
gen 4756
mp 4031 4033 4757
intro 4758
dne 4759
mp 4028 1117 4760
intro 4761
gen 4762
mp 736 1117 4763
intro 4764
dne 4765
mp 4018 1117 4766
intro 4767
gen 4768
mp 739 1117 4769
intro 4770
dne 4771
mp 4008 1117 4772
intro 4773
gen 4774
mp 742 1117 4775
intro 4776
dne 4777
mp 4007 1117 4778
intro 4779
gen 4780
mp 745 3997 4781
intro 4782
dne 4783
intro 4784
intro 4785
gen 4786
gen 4787
gen 4788
mp 771 3950 4789
intro 4790
imp 2381 3967
imp 2397 3992
all 4793
= 128 699
imp 4795 89
all 4796
imp 4797 89
imp 4798 747
all 4799
all 4800
spec 751 17 1117
spec 4801 17 4802
spec 4794 5 4803
spec 4792 1 4804
mp 2377 4805 2427
mp 677 4806 1117
intro 4807
gen 4808
gen 4809
gen 4810
mp 755 4791 4811
intro 4812
= 128 589
imp 4814 89
all 4815
imp 4816 89
imp 4817 747
all 4818
all 4819
all 4820
imp 751 4821
all 4822
= 128 0
imp 4824 89
all 4825
imp 4826 89
imp 4827 747
all 4828
all 4829
all 4830
ind 751
* 273 0
+ 4833 161
+ 460 495
+ 4835 127
= 4834 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
spec 744 0 1117
* 142 0
* 127 51
+ 4848 4849
+ 493 377
+ 4851 17
= 4850 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
spec 4844 51 1117
* 127 0
* 17 51
+ 4861 4862
+ 4861 70
+ 4864 5
= 4863 4865
imp 4866 89
all 4867
imp 4868 89
spec 4857 0 1117
* 5 51
+ 2083 4871
+ 2083 2091
+ 4873 1
= 4872 4874
spec 4867 0 1117
+ 4861 2083
+ 4877 1
= 4863 4878
= 70 17
imp 4880 89
all 4881
imp 4882 89
imp 285 285
imp 281 4884
all 4885
imp 4886 89
imp 4883 4887
imp 4888 89
imp 4889 89
imp 272 4890
imp 4891 89
imp 277 285
imp 1055 4893
all 4894
imp 4895 89
imp 268 4896
imp 4897 89
imp 4898 89
imp 1051 4899
imp 4900 89
imp 1055 530
all 4902
imp 4903 89
imp 281 4904
imp 4905 89
imp 4906 89
imp 277 4907
imp 4908 89
imp 4909 119
imp 4901 4910
all 4911
= 70 699
imp 4913 89
all 4914
imp 4915 89
imp 2990 286
all 4917
imp 4918 89
imp 272 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 2990 295
all 4925
imp 4926 89
imp 285 4927
imp 4928 89
imp 4929 89
imp 1055 4930
imp 4931 89
imp 4932 119
imp 4924 4933
all 4934
all 4935
spec 308 17 1117
spec 4936 5 4937
spec 4912 1 4938
spec 305 5 4939
mp 677 4940 1117
= 377 127
imp 4942 89
all 4943
imp 4944 89
imp 281 281
imp 260 4946
all 4947
imp 4948 89
imp 4945 4949
imp 4950 89
imp 4951 89
imp 437 4952
imp 4953 89
spec 314 17 1117
mp 4827 4955 1117
refl 17
law 4957
subst 371 17 0 4956 4958
spec 324 5 1117
subst 4954 0 17 4959 4960
mp 4892 4941 4961
subst 1889 1 5 4962 1898
= 4863 1
+ 4873 5
+ 4877 17
= 1 4966
= 4966 1
+ 0 5
spec 3 5 1117
= 4966 42
= 4877 1
+ 0 0
add0 0
law 4974
+ 0 2091
+ 0 2083
= 4977 2
mul0 5
law 4979
refl 4976
law 4981
subst 4978 2091 0 4980 4982
+ 1 2083
= 4877 4984
mul0 17
law 4986
refl 4873
law 4988
subst 4985 2083 0 4987 4989
subst 4972 4976 4973 4983 4990
subst 4972 4973 0 4975 4991
refl 4965
law 4993
subst 4971 4873 0 4992 4994
subst 4968 4969 5 4970 4995
subst 4967 4965 5 4996 4994
+ 0 4871
+ 0 4862
= 4999 2
spec 53 5 1117
refl 4998
law 5002
subst 5000 4871 5 5001 5003
+ 1 4862
= 4863 5005
refl 4872
law 5007
subst 5006 2083 0 4987 5008
subst 4964 4998 4969 5004 5009
subst 4964 4969 5 4970 5010
subst 4964 5 4965 4997 5011
subst 4879 5 1 4963 5012
mp 4875 4876 5013
intro 5014
mp 4869 4870 5015
intro 5016
mp 4859 4860 5017
intro 5018
mp 4846 4847 5019
intro 5020
intro 5021
intro 5022
gen 5023
gen 5024
gen 5025
mp 4831 4832 5026
imp 370 89
= 127 0
imp 5029 396
+ 495 5
= 5031 127
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 557 5036
imp 5037 89
imp 1029 5038
imp 5039 89
imp 5030 5040
imp 5041 89
imp 5042 89
all 5043
imp 395 371
= 406 142
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 405 5050
imp 5051 89
imp 401 5052
imp 5053 89
imp 5045 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
spec 421 5 1117
spec 5059 17 5060
+ 3952 273
= 3951 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
+ 3391 1097
+ 1295 1070
+ 5077 699
= 5076 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 932 5033
imp 5092 89
+ 706 695
+ 460 697
+ 5095 699
= 5094 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 1055 281
imp 285 5109
all 5110
imp 5111 89
imp 2973 5112
imp 5113 89
imp 5114 89
imp 429 5115
imp 5116 89
= 25 699
imp 5118 89
all 5119
imp 5120 89
= 128 693
imp 5122 89
all 5123
imp 5124 89
imp 2990 260
imp 281 5126
all 5127
imp 5128 89
imp 1055 5129
imp 5130 89
imp 5131 89
imp 285 5132
imp 5133 89
+ 728 3025
+ 731 1357
+ 5136 142
= 5135 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5134 5150
imp 5125 5151
= 143 690
imp 5153 89
all 5154
imp 5155 89
imp 277 669
all 5157
imp 5158 89
imp 260 5159
imp 5160 89
imp 5161 89
imp 281 5162
imp 5163 89
+ 704 729
+ 709 462
+ 5166 142
= 5165 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5164 5180
imp 5156 5181
all 5182
= 128 1354
imp 5184 89
all 5185
imp 5186 89
imp 5187 747
all 5188
all 5189
spec 5190 5 1117
spec 5183 142 5191
spec 5152 17 5192
s 699
= 184 5194
imp 5195 89
all 5196
imp 5197 89
= 611 6
imp 5199 89
all 5200
imp 5201 89
imp 5202 136
spec 424 5 1117
spec 5203 273 5204
= 2382 5194
imp 5206 89
all 5207
imp 5208 89
= 2408 5
imp 5210 89
all 5211
imp 5212 89
imp 5213 2147
imp 1570 5214
spec 2160 142 2161
spec 5215 591 5216
mp 932 5217 1117
mp 5209 5218 1117
mp 5198 5205 5219
mp 5121 5193 5220
imp 277 5109
all 5222
imp 5223 89
imp 2973 5224
imp 5225 89
imp 5226 89
imp 2977 5227
imp 5228 89
imp 1055 5126
all 5230
imp 5231 89
imp 1055 5232
imp 5233 89
imp 5234 89
imp 277 5235
imp 5236 89
imp 5237 5134
imp 1983 5238
imp 3016 260
imp 2990 5240
all 5241
imp 5242 89
imp 2990 5243
imp 5244 89
imp 5245 89
imp 1055 5246
imp 5247 89
imp 285 5240
all 5249
imp 5250 89
imp 2990 5251
imp 5252 89
imp 5253 89
imp 260 5254
imp 5255 89
imp 5248 5256
imp 1755 5257
all 5258
= 59 1354
imp 5260 89
all 5261
imp 5262 89
imp 5263 260
imp 281 5264
all 5265
imp 5266 89
imp 3016 5267
imp 5268 89
imp 5269 89
imp 285 5270
imp 5271 89
imp 285 5264
all 5273
imp 5274 89
imp 3016 5275
imp 5276 89
imp 5277 89
imp 260 5278
imp 5279 89
imp 5272 5280
imp 1650 5281
all 5282
all 5283
spec 551 142 1117
spec 5284 127 5285
spec 5259 5 5286
spec 5239 17 5287
mp 1975 5288 1998
imp 2999 5237
imp 3024 5256
all 5291
spec 688 142 1117
spec 5292 127 5293
spec 5290 17 5294
mp 2986 5295 1117
mp 5229 5289 5296
mp 5117 5221 5297
+ 3139 695
+ 1355 697
+ 5300 693
= 5299 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
* 1415 127
+ 5315 3025
+ 1416 1357
+ 5317 690
= 5316 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
* 1475 127
+ 5332 4034
+ 1476 1418
+ 5334 1354
= 5333 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
v n12
* 5349 127
* 1475 17
+ 5350 5351
* 5349 5
+ 5353 1478
+ 5354 1415
= 5352 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
+ 273 4061
* 1475 5369
+ 5370 4034
= 5371 5335
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
spec 5366 504 1117
+ 142 728
* 1415 5383
* 1354 273
+ 5384 5385
= 5386 5318
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
spec 5379 127 1117
+ 127 729
* 1354 5395
* 690 142
+ 5396 5397
+ 5 3502
* 1354 5399
+ 5400 697
+ 5401 693
= 5398 5402
imp 5403 89
all 5404
imp 5405 89
spec 5391 3628 1117
* 690 504
+ 5408 704
* 690 3628
+ 5410 709
+ 5411 699
= 5409 5412
spec 5404 5 1117
+ 5397 273
= 5415 693
+ 5385 699
= 5417 690
+ 1262 3139
+ 802 1357
+ 5420 693
= 5419 5421
+ 1 3502
* 1354 5423
+ 5424 695
+ 5425 693
= 5398 5426
imp 5422 5427
imp 5418 5428
* 1415 699
+ 5430 693
= 5431 1354
+ 1294 3168
+ 709 1418
+ 5434 690
= 5433 5435
* 1415 1723
+ 5437 5385
* 699 273
+ 1 5439
* 1415 5440
+ 5441 1355
+ 5442 690
= 5438 5443
imp 5436 5444
imp 5432 5445
all 5446
* 1475 693
+ 5448 690
= 5449 1415
+ 1353 5351
+ 1295 1478
+ 5452 1354
= 5451 5453
* 1475 1687
+ 5455 5430
* 693 699
+ 1 5457
* 1475 5458
+ 5459 1416
+ 5460 1354
= 5456 5461
imp 5454 5462
imp 5450 5463
all 5464
all 5465
* 5349 690
+ 5467 1354
= 5468 1475
* 5349 17
+ 3139 5470
* 5349 1
+ 1355 5472
+ 5473 1415
= 5471 5474
* 5349 1794
+ 5476 5332
+ 1 3391
* 5349 5478
+ 5479 1476
+ 5480 1415
= 5477 5481
imp 5475 5482
imp 5469 5483
all 5484
all 5485
all 5486
v n13
* 5488 1354
+ 5489 142
= 5490 5349
* 5488 17
+ 616 5492
* 5488 1
+ 493 5494
+ 5495 1475
= 5493 5496
+ 17 1355
* 5488 5498
+ 5499 5350
+ 1 3139
* 5488 5501
+ 5502 5353
+ 5503 1475
= 5500 5504
imp 5497 5505
imp 5491 5506
all 5507
all 5508
all 5509
all 5510
v n14
* 5512 273
+ 5513 142
= 5514 5488
* 5512 17
+ 616 5516
* 5512 1
+ 493 5518
+ 5519 5349
= 5517 5520
* 5512 702
* 5488 127
+ 5522 5523
* 5512 707
* 5488 5
+ 5525 5526
+ 5527 5349
= 5524 5528
imp 5521 5529
imp 5515 5530
all 5531
all 5532
all 5533
all 5534
all 5535
v n15
* 5537 273
+ 5538 142
= 5539 5512
* 5537 17
+ 616 5541
* 5537 1
+ 493 5543
+ 5544 699
= 5542 5545
* 5537 702
* 5512 127
+ 5547 5548
* 5537 707
* 5512 5
+ 5550 5551
+ 5552 699
= 5549 5553
imp 5546 5554
imp 5540 5555
all 5556
all 5557
all 5558
all 5559
all 5560
all 5561
v n16
* 5563 273
+ 5564 142
= 5565 693
* 5563 17
+ 616 5567
* 5563 1
+ 493 5569
+ 5570 699
= 5568 5571
* 5563 702
+ 5573 704
* 5563 707
+ 5575 709
+ 5576 699
= 5574 5577
imp 5572 5578
imp 5566 5579
all 5580
all 5581
all 5582
all 5583
all 5584
all 5585
all 5586
spec 722 690 1117
spec 5587 693 5588
spec 5562 699 5589
spec 5536 142 5590
spec 5511 273 5591
spec 5487 127 5592
spec 5466 17 5593
spec 5447 5 5594
spec 5429 1 5595
mp 5416 5596 1117
mp 5097 5597 1117
mp 5413 5414 5598
intro 5599
mp 5406 5407 5600
intro 5601
mp 5393 5394 5602
intro 5603
mp 5381 5382 5604
intro 5605
mp 5368 1117 5606
intro 5607
gen 5608
mp 5099 1117 5609
intro 5610
dne 5611
mp 5348 1117 5612
intro 5613
gen 5614
mp 5102 1117 5615
intro 5616
dne 5617
mp 5331 1117 5618
intro 5619
gen 5620
mp 5105 1117 5621
intro 5622
dne 5623
mp 5314 1117 5624
intro 5625
gen 5626
mp 5108 5298 5627
intro 5628
dne 5629
intro 5630
mp 5032 1865 1117
intro 5632
mp 5093 5631 5633
mp 5091 1117 5634
intro 5635
gen 5636
mp 5034 1117 5637
intro 5638
dne 5639
intro 5640
mp 5035 1117 1117
intro 5642
intro 5643
mp 5037 1117 5644
intro 5645
dne 5646
mp 5035 5641 5647
intro 5648
mp 5037 1117 1529
intro 5650
dne 5651
mp 557 5649 5652
intro 5653
mp 5039 1117 1117
intro 5655
intro 5656
mp 5041 1117 5657
intro 5658
dne 5659
= 0 127
imp 5661 89
= 2 142
imp 5663 89
all 5664
imp 5665 89
spec 1154 127 1155
spec 112 127 1117
mp 5666 5667 5668
subst 206 0 127 1117 1160
mp 5029 1117 5670
intro 5671
mp 5662 5669 5672
mp 1029 5660 5673
mp 5038 5654 5674
mp 5075 1117 5675
intro 5676
gen 5677
mp 5044 5061 5678
intro 5679
dne 5680
mp 746 1117 5681
intro 5682
subst 371 17 0 1117 4958
subst 4954 0 17 5684 4960
mp 4892 4941 5685
subst 1889 1 5 5686 1898
subst 4879 5 1 5687 5012
mp 4875 4876 5688
intro 5689
mp 4869 4870 5690
intro 5691
mp 4859 4860 5692
intro 5693
mp 4846 4847 5694
intro 5695
mp 746 1117 5696
intro 5697
mp 5028 5683 5698
intro 5699
dne 5700
intro 5701
intro 5702
gen 5703
gen 5704
gen 5705
intro 5706
gen 5707
mp 4823 5027 5708
mp 752 4813 5709
intro 5710
+ 127 802
* 1354 5712
+ 5713 3601
+ 5 1262
* 1354 5715
+ 5716 3548
+ 5717 693
= 5714 5718
= 1 690
* 1354 699
+ 5721 273
= 1 5722
refl 692
law 5724
subst 5723 692 693 1117 5725
refl 693
law 5727
subst 5720 693 692 5726 5728
* 5722 142
+ 5713 5730
= 5731 1
* 691 150
+ 696 5733
* 692 5
+ 708 5735
+ 5736 699
+ 3502 3139
* 5721 148
+ 5738 5739
= 5740 1
+ 700 5733
+ 729 1355
+ 5743 693
+ 5744 5739
= 5745 1
* 5 142
* 5 4587
* 127 4587
+ 5749 699
+ 5748 5750
+ 5747 5751
+ 4339 5752
* 5722 17
+ 5716 5754
+ 5755 693
= 1 5756
= 5756 1
+ 5748 5749
+ 5747 5759
+ 4339 5760
+ 5761 699
* 5 1354
* 699 1354
* 17 5764
* 142 5764
+ 5765 5766
+ 3531 5767
+ 5763 5768
+ 5769 693
= 5770 1
+ 5760 699
+ 4339 5772
+ 5768 693
+ 5763 5774
+ 5763 1
= 5775 5776
= 5774 1
+ 5759 699
+ 5747 5779
+ 5767 693
+ 3531 5781
+ 3531 1
= 5782 5783
+ 5767 1
+ 5766 1
+ 5765 5786
= 5785 5787
* 693 1415
* 127 5789
+ 5790 5
+ 5791 1
+ 5790 8
= 5792 5793
all 5794
spec 23 5748 1117
spec 5795 5749 5796
spec 5788 699 5797
refl 5780
law 5799
subst 5784 5779 5751 5798 5800
+ 5768 1
+ 3531 5785
= 5802 5803
+ 3620 5
+ 5805 1
+ 3620 8
= 5806 5807
all 5808
spec 23 5747 1117
spec 5809 5759 5810
spec 5804 699 5811
subst 5778 5780 5752 5801 5812
refl 5773
law 5814
subst 5777 5772 5752 5813 5815
+ 5769 1
+ 5763 5802
= 5817 5818
* 17 1415
+ 5820 5
+ 5821 1
+ 5820 8
= 5822 5823
all 5824
spec 23 4339 1117
spec 5825 5760 5826
spec 5819 699 5827
subst 5771 5773 5753 5816 5828
+ 1 693
= 5756 5830
= 5755 1
+ 4339 5749
+ 5747 5748
+ 5833 5834
+ 5763 5766
+ 3531 5765
+ 5836 5837
= 5838 1
+ 5749 5834
+ 4339 5840
+ 5766 5837
+ 5763 5842
= 5843 5776
= 5842 1
+ 5749 5748
+ 5747 5846
+ 5766 5765
+ 3531 5848
= 5849 5783
+ 1 5766
= 5786 5851
spec 15 5749 1117
spec 5852 5748 5853
refl 5847
law 5855
subst 5850 5846 5759 5854 5856
+ 5766 5783
+ 3531 5786
= 5858 5859
* 273 5789
+ 5861 8
+ 5861 1
+ 5 5863
= 5862 5864
all 5865
spec 34 5749 1117
spec 5866 5747 5867
spec 5860 5748 5868
subst 5845 5847 5760 5857 5869
refl 5841
law 5871
subst 5844 5840 5760 5870 5872
+ 5836 1
+ 5763 5786
= 5874 5875
spec 5825 5749 5826
spec 5876 5834 5877
subst 5839 5841 5761 5873 5878
+ 5833 5735
+ 5836 5754
= 5881 5874
= 5754 1
+ 142 4587
* 5884 5
+ 273 5764
* 5886 17
= 5887 1
* 4587 5
+ 493 5889
* 5764 17
+ 729 5891
= 5892 1
+ 5747 5889
+ 3531 5891
= 5895 5783
= 5891 1
* 273 4464
* 17 1354
* 699 5899
= 5900 1
* 2813 690
spec 3692 690 3693
* 460 690
* 802 1354
* 1 1354
= 5905 5906
refl 5904
law 5908
subst 5907 460 2813 2832 5909
= 1 5905
spec 3740 690 3741
subst 5911 5904 5898 5912 5909
subst 5901 5904 5902 5910 5913
subst 5901 5902 5748 5903 5914
* 273 1295
* 699 3025
= 5917 959
= 1357 5906
spec 66 690 1117
spec 5919 5 5920
refl 5916
law 5922
subst 5918 1295 4464 5921 5923
* 5764 1
* 699 1357
= 5925 5926
spec 3580 690 3581
spec 5927 5 5928
subst 5897 5916 5898 5924 5929
subst 5897 5898 5748 5915 5930
refl 5894
law 5932
subst 5896 5889 5748 5931 5933
+ 1 5891
= 5892 5935
spec 3676 5 3677
refl 5890
law 5938
subst 5936 493 5747 5937 5939
subst 5893 5894 5834 5934 5940
* 5886 1
+ 462 5925
= 5942 5943
+ 699 5
* 5945 1
+ 959 59
= 5946 5947
all 5948
spec 80 142 1117
spec 5949 4587 5950
spec 5944 5 5951
subst 5888 5890 5834 5941 5952
= 5754 3548
= 5722 1
+ 4587 142
+ 5764 1
+ 1 5764
= 5957 5958
spec 15 4587 1117
spec 5959 142 5960
= 5722 2827
spec 5919 273 5920
subst 5962 691 4587 5963 5725
subst 5955 5956 5884 5961 5964
refl 5735
law 5966
subst 5954 692 5884 5965 5967
subst 5883 5885 5834 5953 5968
refl 5880
law 5970
subst 5882 5735 5834 5969 5971
+ 1 5754
= 5755 5973
= 5716 1
* 690 3720
+ 5 3797
* 1354 5977
= 5978 1
* 690 3718
+ 697 5980
* 1354 3797
+ 1355 5982
= 5983 1
+ 4339 5980
+ 5763 5982
= 5986 5776
= 5982 1
* 127 691
* 142 5721
= 5990 495
refl 5989
law 5992
subst 5991 691 4587 5963 5993
* 4116 273
* 4243 1
* 142 1357
= 5996 5997
* 460 1
* 273 59
= 5999 6000
all 6001
spec 86 127 1117
spec 6002 690 6003
spec 5998 273 6004
* 3391 273
* 3400 699
= 6007 2787
spec 5919 127 5920
refl 6006
law 6010
subst 6008 3391 4116 6009 6011
= 1 6007
* 3400 1
* 1354 495
= 6014 6015
* 1416 1
* 1415 59
= 6017 6018
all 6019
spec 86 690 1117
spec 6020 127 6021
spec 6016 273 6022
subst 6013 6006 5980 6023 6011
subst 5988 6006 5995 6012 6024
subst 5988 5995 5989 6005 6025
subst 5988 5989 5749 5994 6026
refl 5985
law 6028
subst 5987 5980 5749 6027 6029
+ 1 5982
= 5983 6031
spec 5919 1 5920
refl 5981
law 6034
subst 6032 697 4339 6033 6035
subst 5984 5985 5833 6030 6036
* 1415 8
+ 1416 1418
= 6038 6039
all 6040
spec 74 690 1117
spec 6041 1 6042
spec 4730 3718 6043
subst 5979 5981 5833 6037 6044
= 5716 1357
= 5715 8
spec 2788 127 2789
refl 707
law 6049
subst 6047 706 3718 6048 6050
refl 708
law 6052
subst 6046 707 3720 6051 6053
subst 5975 5976 5833 6045 6054
refl 5736
law 6056
subst 5974 708 5833 6055 6057
subst 5832 5880 5835 5972 6058
subst 5832 5835 5761 5879 6059
refl 5737
law 6061
subst 5831 5736 5761 6060 6062
subst 5758 5762 5753 5829 6063
subst 5757 5737 5753 6064 6062
+ 5747 699
+ 4339 6066
+ 6067 5759
+ 3531 693
+ 5763 6069
+ 6070 5767
= 6071 1
+ 6066 5759
+ 4339 6073
+ 6069 5767
+ 5763 6075
= 6076 5776
= 6075 1
+ 699 5759
+ 5747 6079
+ 693 5767
+ 3531 6081
= 6082 5783
= 6081 1
+ 699 5749
+ 5748 6085
+ 693 5766
+ 5765 6087
+ 5765 1
= 6088 6089
= 4153 5830
spec 15 699 1117
spec 6091 5749 6092
refl 6086
law 6094
subst 6090 6085 5750 6093 6095
+ 693 6089
+ 5765 4153
= 6097 6098
+ 690 8
+ 690 1
+ 5 6101
= 6100 6102
all 6103
spec 34 699 1117
spec 6104 5748 6105
spec 6099 5749 6106
subst 6084 6086 5751 6096 6107
refl 6080
law 6109
subst 6083 6079 5751 6108 6110
+ 6069 1
+ 3531 4153
= 6112 6113
spec 5809 699 5810
spec 6114 5759 6115
subst 6078 6080 5752 6111 6116
refl 6074
law 6118
subst 6077 6073 5752 6117 6119
+ 6070 1
+ 5763 6112
= 6121 6122
spec 5825 6066 5826
spec 6123 5759 6124
subst 6072 6074 5753 6120 6125
+ 6067 5733
+ 6070 5739
= 6128 6121
= 5739 1
* 4587 875
* 5764 827
= 6132 1
* 4587 127
+ 5889 6134
* 5764 142
+ 5891 6136
= 6137 1
+ 5748 6134
+ 5765 6136
= 6140 6089
= 6136 1
* 273 4116
* 699 4243
= 6144 1
* 3718 690
* 3797 1
* 142 959
= 6147 6148
spec 6002 273 6003
spec 6149 690 6150
* 706 690
* 1262 1354
= 6153 5906
refl 6152
law 6155
subst 6154 706 3718 6048 6156
= 1 6153
* 1262 1
* 699 495
= 6159 6160
spec 3580 127 3581
spec 6161 690 6162
subst 6158 6152 6143 6163 6156
subst 6145 6152 6146 6157 6164
subst 6145 6146 5749 6151 6165
* 273 3391
* 699 3400
= 6168 959
refl 6167
law 6170
subst 6169 3391 4116 6009 6171
spec 5927 127 5928
subst 6142 6167 6143 6172 6173
subst 6142 6143 5749 6166 6174
refl 6139
law 6176
subst 6141 6134 5749 6175 6177
+ 1 6136
= 6137 6179
refl 6135
law 6181
subst 6180 5889 5748 5931 6182
subst 6138 6139 5759 6178 6183
* 5764 25
+ 5891 5925
= 6185 6186
* 5789 8
* 5789 5
* 5789 1
+ 6189 6190
= 6188 6191
all 6192
spec 74 4587 1117
spec 6193 5 6194
spec 6187 127 6195
subst 6133 6135 5759 6184 6196
* 4587 150
* 5764 148
= 6199 5925
spec 2770 5 2771
refl 6198
law 6202
subst 6200 150 875 6201 6203
* 1 148
= 5739 6205
refl 5733
law 6207
subst 6206 691 4587 5963 6208
subst 6130 6198 6131 6204 6209
subst 6130 6131 5759 6197 6210
refl 6127
law 6212
subst 6129 5733 5759 6211 6213
+ 1 5739
= 5745 6215
= 5744 1
+ 4339 5747
+ 6218 699
+ 5763 3531
+ 6220 1
+ 5763 5783
= 6221 6222
spec 5825 5747 5826
spec 6223 699 6224
= 5744 5830
= 5743 1
+ 5747 4339
+ 1 3531
= 5783 6229
spec 15 5747 1117
spec 6230 4339 6231
+ 5747 697
+ 3531 1355
= 6234 5783
refl 6233
law 6236
subst 6235 697 4339 6033 6237
+ 1 1355
= 5743 6239
refl 698
law 6241
subst 6240 493 5747 5937 6242
subst 6227 6233 6228 6238 6243
subst 6227 6228 6218 6232 6244
refl 700
law 6246
subst 6226 698 6218 6245 6247
subst 6217 6219 6067 6225 6248
refl 5742
law 6250
subst 6216 700 6067 6249 6251
subst 5746 6127 6068 6214 6252
subst 5746 6068 5753 6126 6253
subst 5746 5753 5737 6065 6254
= 5740 6215
refl 5734
law 6257
subst 6256 696 700 1117 6258
subst 5741 5742 5737 6255 6259
* 17 690
+ 3076 5749
+ 6261 6262
+ 5748 6263
= 1 5740
+ 6261 3076
+ 6266 5759
* 127 1354
+ 6268 3141
+ 6269 5767
= 6270 1
+ 5748 6262
+ 6261 6272
+ 6268 6089
+ 6268 1
+ 5765 6275
= 6274 6276
* 142 1415
+ 6278 8
+ 6278 1
+ 5 6280
= 6279 6281
all 6282
spec 34 6261 1117
spec 6283 5748 6284
spec 6277 6262 6285
+ 3076 5759
+ 6261 6287
+ 3141 5767
+ 6268 6289
= 6290 6275
+ 3141 6089
+ 3141 1
+ 5765 6293
= 6292 6294
+ 3308 8
+ 3308 1
+ 5 6297
= 6296 6298
all 6299
spec 34 3076 1117
spec 6300 5748 6301
spec 6295 5749 6302
refl 6288
law 6304
subst 6291 6287 6272 6303 6305
+ 6269 1
+ 6268 6293
= 6307 6308
+ 6278 5
+ 6310 1
= 6311 6279
all 6312
spec 23 6261 1117
spec 6313 3076 6314
spec 6309 5759 6315
subst 6271 6288 6273 6306 6316
subst 6271 6273 6264 6286 6317
+ 6266 5733
+ 6269 5739
= 6320 6307
refl 6319
law 6322
subst 6321 5733 5759 6211 6323
= 5738 1
+ 3076 6261
+ 1 3141
= 6293 6327
spec 15 3076 1117
spec 6328 6261 6329
+ 3076 695
+ 3141 3139
= 6332 6293
spec 5919 17 5920
refl 6331
law 6335
subst 6333 695 6261 6334 6336
= 5738 5501
spec 3676 127 3677
refl 696
law 6340
subst 6338 616 3076 6339 6341
subst 6325 6331 6326 6337 6342
subst 6325 6326 6266 6330 6343
subst 6256 696 6266 6344 6258
subst 5741 6319 6267 6324 6345
subst 5741 6267 6264 6318 6346
subst 6265 5734 6264 6347 6258
+ 5748 6261
+ 6349 6262
+ 5765 6268
+ 6351 1
= 6352 6276
spec 5795 6261 5796
spec 6353 6262 6354
* 692 127
+ 6349 6356
+ 6351 5730
= 6358 6352
= 5730 1
* 5884 127
* 5886 142
= 6362 1
+ 616 6134
+ 3502 6136
= 6365 1
+ 3076 6134
+ 3141 6136
= 6368 6293
refl 6367
law 6370
subst 6369 6134 5749 6175 6371
= 6365 6179
refl 6364
law 6374
subst 6373 616 3076 6339 6375
subst 6366 6367 6262 6372 6376
spec 5944 127 5951
subst 6363 6364 6262 6377 6378
= 5730 3601
refl 6356
law 6381
subst 6380 692 5884 5965 6382
subst 6360 6361 6262 6379 6383
refl 6357
law 6385
subst 6359 6356 6262 6384 6386
+ 1 5730
= 5731 6388
= 5713 1
+ 2813 17
* 690 6391
+ 2818 127
* 1354 6393
= 6394 1
* 690 2813
+ 6396 695
* 1354 2818
+ 6398 3139
= 6399 1
+ 5748 695
+ 5765 3139
= 6402 6089
refl 6401
law 6404
subst 6403 695 6261 6334 6405
= 6399 5501
= 6398 1
* 5 691
* 17 5721
= 6410 70
refl 6409
law 6412
subst 6411 691 4587 5963 6413
* 4464 273
* 5899 1
* 17 1357
= 6416 6417
spec 3358 690 3359
spec 6418 273 6419
* 1295 273
* 3025 699
= 6422 2787
refl 6421
law 6424
subst 6423 1295 4464 5921 6425
= 1 6422
* 3025 1
* 1354 70
= 6428 6429
spec 6020 5 6021
spec 6430 273 6431
subst 6427 6421 6396 6432 6425
subst 6408 6421 6415 6426 6433
subst 6408 6415 6409 6420 6434
subst 6408 6409 5748 6414 6435
refl 6397
law 6437
subst 6407 6396 5748 6436 6438
subst 6400 6401 6349 6406 6439
* 1354 2819
+ 6398 1357
= 6441 6442
spec 6041 2813 6042
spec 6443 17 6444
subst 6395 6397 6349 6440 6445
= 5713 1357
= 5712 1
+ 17 2813
spec 2168 2813 2169
= 5712 128
refl 702
law 6452
subst 6451 460 2813 2832 6453
subst 6448 6449 6391 6450 6454
refl 703
law 6456
subst 6447 702 6391 6455 6457
subst 6390 6392 6349 6446 6458
+ 703 6356
refl 6460
law 6461
subst 6389 703 6349 6459 6462
subst 5732 6357 6350 6387 6463
subst 5732 6350 6264 6355 6464
subst 5732 6264 5734 6348 6465
subst 5732 5734 5737 6260 6466
subst 5719 692 693 5729 6467
intro 6468
intro 6469
gen 6470
gen 6471
gen 6472
gen 6473
gen 6474
gen 6475
gen 6476
gen 6477
gen 6478
mp 723 5711 6479
intro 6480
mp 674 1117 1117
intro 6482
intro 6483
mp 676 1117 6484
intro 6485
dne 6486
mp 260 1117 1117
intro 6488
intro 6489
mp 673 6487 6490
intro 6491
dne 6492
mp 260 1117 6493
mp 285 1117 1117
intro 6495
intro 6496
mp 676 1117 6497
intro 6498
dne 6499
mp 285 1117 6500
mp 291 1117 1117
intro 6502
intro 6503
mp 293 1117 6504
intro 6505
dne 6506
mp 288 1117 1117
intro 6508
intro 6509
mp 290 6507 6510
intro 6511
dne 6512
spec 287 1 6513
mp 281 6514 1117
mp 285 6515 1117
intro 6516
intro 6517
gen 6518
mp 679 6501 6519
intro 6520
mp 682 6494 6521
intro 6522
intro 6523
gen 6524
gen 6525
gen 6526
mp 689 6481 6527
intro 6528
imp 370 206
+ 163 1
= 6531 142
imp 6532 89
imp 557 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 376 6538
imp 6539 89
imp 6530 6540
imp 6541 89
imp 6542 89
all 6543
= 356 273
imp 6545 89
imp 355 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 401 6551
imp 6552 89
imp 576 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
spec 584 17 1117
spec 6558 5 6559
+ 273 495
= 494 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
spec 6566 1 1117
+ 127 2083
= 2085 6570
spec 659 0 1117
= 448 1
+ 163 17
= 6574 1
+ 142 4861
= 1 6576
= 6576 1
= 6576 143
refl 6570
law 6580
subst 6579 2083 0 4987 6581
subst 6578 2032 127 2034 6582
subst 6577 6570 127 6583 6581
imp 370 923
+ 377 17
= 6586 142
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 888 6591
imp 6592 89
imp 376 6593
imp 6594 89
imp 6585 6595
imp 6596 89
imp 5029 395
= 162 273
imp 6599 89
imp 625 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 1029 6605
imp 6606 89
imp 6598 6607
imp 6608 89
imp 5029 1189
= 5031 273
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 557 6615
imp 6616 89
imp 1029 6617
imp 6618 89
imp 6610 6619
imp 6620 89
imp 6621 6532
imp 6609 6622
imp 922 395
+ 729 1
= 6625 699
imp 6626 89
imp 1068 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 928 6632
imp 6633 89
imp 6624 6634
imp 6635 89
imp 922 1335
= 946 699
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 625 6642
imp 6643 89
imp 928 6644
imp 6645 89
imp 6637 6646
imp 6647 89
imp 6648 627
imp 6636 6649
all 6650
= 559 693
imp 6652 89
imp 557 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 376 6658
imp 6659 89
imp 553 6660
imp 6661 89
= 1 699
imp 370 6663
= 378 693
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 355 6669
imp 6670 89
imp 376 6671
imp 6672 89
imp 6664 6673
imp 6674 89
= 356 699
imp 6675 6676
imp 6662 6677
all 6678
all 6679
spec 655 127 1117
spec 6680 17 6681
spec 6651 1 6682
spec 6623 5 6683
mp 6542 6684 1117
mp 6597 6685 1117
subst 6575 127 6570 6584 6686
+ 3548 5
= 1 6574
= 6574 42
refl 406
law 6691
subst 6690 70 3548 3591 6692
subst 6689 406 6688 6693 6692
+ 5 3548
spec 2165 3548 4538
= 448 25
refl 2085
law 6698
subst 6697 70 3548 3591 6699
subst 6573 6695 6688 6696 6700
subst 6573 6688 406 6694 6701
subst 6573 406 6570 6687 6702
mp 6571 6572 6703
intro 6704
mp 661 6569 6705
intro 6706
mp 6568 1117 6707
intro 6708
gen 6709
mp 6544 6560 6710
intro 6711
dne 6712
intro 6713
gen 6714
gen 6715
gen 6716
mp 668 6529 6717
intro 6718
imp 5029 370
+ 616 1
= 6721 273
imp 6722 89
imp 625 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 1029 6728
imp 6729 89
imp 6720 6730
imp 6731 89
imp 6621 563
imp 6732 6733
imp 1029 6734
imp 6648 630
imp 6636 6736
imp 928 6737
all 6738
imp 6676 89
imp 355 6740
imp 6741 89
imp 6675 6742
imp 6662 6743
imp 376 6744
all 6745
all 6746
spec 649 127 1117
spec 6747 17 6748
spec 6739 5 6749
spec 6735 1 6750
mp 376 6751 1164
mp 570 6752 1117
mp 389 6753 1117
mp 357 1117 1117
intro 6755
intro 6756
mp 359 6754 6757
intro 6758
dne 6759
mp 357 1117 6760
intro 6761
+ 558 5
= 6763 1
mp 372 1117 1117
intro 6765
intro 6766
mp 388 1117 6767
intro 6768
dne 6769
mp 370 6770 1117
spec 3 1 1117
= 6763 13
= 558 1
= 558 3548
refl 69
law 6776
subst 6775 17 0 1117 6777
subst 6774 905 0 2036 6778
refl 356
law 6780
subst 6773 69 0 6779 6781
subst 6764 2 1 6772 6782
subst 6764 1 127 6771 6783
mp 357 1117 6784
intro 6785
mp 5028 6762 6786
intro 6787
dne 6788
intro 6789
intro 6790
gen 6791
gen 6792
gen 6793
gen 6794
mp 656 6719 6795
intro 6796
mp 567 1117 1117
intro 6798
intro 6799
mp 569 1117 6800
intro 6801
dne 6802
mp 376 6803 1117
= 6763 142
imp 6805 89
imp 2218 6806
imp 6807 89
+ 495 17
= 6809 273
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 2218 6814
imp 6815 89
imp 615 6811
imp 6817 89
+ 3502 1
= 6819 699
imp 6820 89
imp 1068 6821
imp 6822 89
= 5 17
imp 6824 89
imp 2510 6825
+ 616 5
= 6827 273
imp 6828 89
imp 932 6829
imp 6830 89
+ 3502 17
= 6832 699
imp 6833 89
imp 1570 6834
imp 6835 89
+ 460 1
= 6837 699
imp 6838 89
imp 1068 6839
imp 6840 89
= 142 5
imp 6842 633
imp 6843 89
imp 6841 6844
imp 6836 6845
= 590 693
imp 6847 89
all 6848
imp 6849 89
+ 5439 127
= 6851 693
imp 6852 89
imp 6850 6853
imp 6854 89
+ 731 1
= 6856 693
imp 6857 89
imp 1194 6858
imp 6859 89
= 273 5
imp 6861 2511
imp 6862 89
imp 6860 6863
imp 6855 6864
all 6865
= 611 690
imp 6867 89
all 6868
imp 6869 89
+ 5457 17
= 6871 690
imp 6872 89
imp 6870 6873
imp 6874 89
+ 709 1
= 6876 690
imp 6877 89
imp 1340 6878
imp 6879 89
= 699 5
imp 6881 633
imp 6882 89
imp 6880 6883
imp 6875 6884
all 6885
all 6886
= 611 1354
imp 6888 89
all 6889
imp 6890 89
= 4088 1354
imp 6892 89
imp 6891 6893
imp 6894 89
+ 1295 1
= 6896 1354
imp 6897 89
imp 1401 6898
imp 6899 89
imp 6900 635
imp 6895 6901
all 6902
all 6903
all 6904
= 617 1415
imp 6906 89
imp 615 6907
imp 6908 89
= 626 1415
imp 6910 89
imp 625 6911
imp 6912 89
imp 6913 635
imp 6909 6914
all 6915
all 6916
all 6917
all 6918
spec 642 273 1117
spec 6919 142 6920
spec 6905 127 6921
spec 6887 5 6922
spec 6866 1 6923
spec 6846 17 6924
mp 6831 6925 1117
mp 6818 6926 1117
mp 6824 1117 1117
intro 6928
intro 6929
mp 6826 6927 6930
intro 6931
dne 6932
subst 6823 5 17 6933 1117
intro 6934
mp 615 1117 1117
mp 6810 6936 1117
intro 6937
mp 6818 6935 6938
mp 621 1117 6939
intro 6940
gen 6941
mp 6812 1117 6942
intro 6943
dne 6944
intro 6945
mp 6813 1117 1117
intro 6947
intro 6948
mp 6815 1117 6949
intro 6950
dne 6951
mp 6813 6946 6952
intro 6953
mp 2218 1117 1117
intro 6955
intro 6956
mp 6815 1117 6957
intro 6958
dne 6959
mp 2218 6954 6960
intro 6961
= 5 142
imp 5029 6963
imp 1029 6816
imp 6965 89
imp 6964 6966
mp 6965 1117 1117
intro 6968
intro 6969
mp 6967 1117 6970
intro 6971
dne 6972
mp 1029 6973 1117
mp 6816 6962 6974
intro 6975
mp 560 1117 1117
intro 6977
intro 6978
mp 562 1117 6979
intro 6980
dne 6981
mp 560 6976 6982
intro 6983
mp 562 1117 1529
intro 6985
dne 6986
mp 557 6984 6987
intro 6988
mp 563 6989 1117
mp 6808 1117 6990
intro 6991
gen 6992
mp 565 6804 6993
intro 6994
dne 6995
intro 6996
intro 6997
intro 6998
gen 6999
gen 7000
gen 7001
gen 7002
mp 650 6797 7003
intro 7004
= 273 208
imp 7006 89
all 7007
spec 326 142 1117
= 231 333
imp 7010 89
all 7011
imp 7012 89
= 231 589
imp 7014 89
all 7015
imp 7016 89
imp 2157 235
imp 7017 7018
imp 123 235
imp 401 7020
all 7021
spec 140 51 1117
spec 7022 183 7023
spec 7019 142 7024
imp 112 331
spec 190 0 1117
spec 7026 17 7027
mp 1150 7028 1157
mp 7013 7025 7029
intro 6936
intro 7031
mp 620 1117 7032
intro 7033
dne 7034
mp 615 7030 7035
mp 928 7009 7036
= 142 17
imp 631 89
imp 7038 7039
imp 7040 89
= 590 6
imp 7042 89
all 7043
imp 7044 89
* 208 142
+ 7046 127
= 7047 699
imp 7048 89
imp 7045 7049
imp 7050 89
* 208 17
+ 7052 5
= 7053 699
imp 7054 89
imp 188 7055
imp 7056 89
= 128 273
imp 7058 89
all 7059
imp 7060 89
= 2382 127
imp 7062 89
all 7063
imp 7064 89
= 8 699
imp 7066 89
all 7067
imp 7068 89
= 273 1
imp 7069 7070
imp 5213 7071
spec 229 142 1117
spec 7072 17 7073
= 611 183
imp 7075 89
all 7076
imp 7077 89
* 6 127
+ 7079 17
= 7080 693
+ 58 142
= 7082 693
= 8 142
imp 7084 89
all 7085
imp 7086 89
imp 7083 7087
imp 7081 7088
imp 7078 7089
= 590 333
imp 7091 89
all 7092
imp 7093 89
* 183 5
+ 7095 127
= 7096 690
* 183 1
+ 7098 273
= 7099 690
imp 7100 219
imp 7097 7101
imp 7094 7102
all 7103
+ 591 1
= 7105 589
imp 7106 89
all 7107
imp 7108 89
* 333 5
+ 7110 142
= 7111 1354
+ 338 17
= 7113 1354
imp 7114 219
imp 7112 7115
imp 7109 7116
all 7117
all 7118
= 597 1415
= 600 1415
imp 7121 219
imp 7120 7122
imp 595 7123
all 7124
all 7125
all 7126
= 597 1475
= 600 1475
imp 7129 219
imp 7128 7130
imp 595 7131
all 7132
all 7133
all 7134
all 7135
spec 609 699 1117
spec 7136 1 7137
spec 7127 5 7138
spec 7119 127 7139
spec 7104 17 7140
spec 7090 142 7141
mp 188 7142 1117
mp 7054 7143 1117
mp 7048 7144 1117
mp 7065 7074 7145
= 7105 183
imp 7147 89
all 7148
imp 7149 89
* 6 273
+ 7151 142
= 7152 693
+ 58 17
= 7154 693
imp 7155 7069
imp 7153 7156
imp 7150 7157
+ 5194 1
= 7159 333
imp 7160 89
all 7161
imp 7162 89
+ 7095 273
= 7164 690
+ 7098 127
= 7166 690
imp 7167 219
imp 7165 7168
imp 7163 7169
all 7170
s 693
+ 7172 1
= 7173 589
imp 7174 89
all 7175
imp 7176 89
+ 7110 699
= 7178 1354
imp 7179 7115
imp 7177 7180
all 7181
all 7182
spec 7127 127 7138
spec 7183 5 7184
spec 7171 142 7185
spec 7158 17 7186
mp 7045 7187 1117
mp 7048 7188 1117
mp 7054 7189 1117
mp 7061 7146 7190
mp 7038 1117 7191
+ 7046 5
= 7047 7193
= 2769 42
imp 7195 7038
= 2827 13
imp 7197 6861
all 7198
spec 46 127 1117
spec 7199 5 7200
spec 7196 7046 7201
= 7152 1
= 693 1
= 7080 7154
refl 142
law 7206
subst 1335 142 17 7191 7207
refl 7053
law 7209
subst 7205 17 142 7208 7210
= 1 7080
subst 7212 7053 699 1117 7210
subst 7204 7053 7193 7211 7213
subst 7203 699 7193 7214 1117
mp 7194 7202 7215
mp 631 7192 7216
intro 7217
intro 7218
mp 7054 1117 1117
intro 7220
intro 7221
mp 7056 1117 7222
intro 7223
dne 7224
mp 7054 7219 7225
intro 7226
mp 188 1117 1117
intro 7228
intro 7229
mp 7056 1117 7230
intro 7231
dne 7232
mp 188 7227 7233
intro 7234
+ 3362 17
= 7236 693
imp 7237 89
imp 2147 7238
imp 7239 89
subst 7240 273 208 1117 1117
mp 7057 7235 7241
intro 7242
mp 7048 1117 1117
intro 7244
intro 7245
mp 7050 1117 7246
intro 7247
dne 7248
mp 7048 7243 7249
intro 7250
mp 7045 1117 1117
intro 7252
intro 7253
mp 7050 1117 7254
intro 7255
dne 7256
mp 7045 7251 7257
intro 7258
= 7105 5
imp 7260 89
all 7261
imp 7262 89
+ 2742 142
= 7264 693
imp 7265 89
imp 7263 7266
imp 7267 89
subst 7268 273 208 1117 1117
mp 7051 7259 7269
mp 7041 1117 7270
intro 7271
gen 7272
mp 7008 7037 7273
intro 7274
dne 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
gen 7281
gen 7282
gen 7283
mp 643 7005 7284
intro 7285
* 591 17
+ 7287 142
s 7288
+ 7289 1
= 7290 7288
imp 7291 89
all 7292
imp 7293 89
spec 196 597 1117
* 591 5
+ 7296 127
+ 7297 1
= 7298 7288
imp 7299 89
all 7300
imp 7301 89
= 7290 7297
imp 7303 89
all 7304
imp 7305 89
* 5194 127
+ 7307 273
s 7308
+ 7309 1
* 5194 17
+ 7311 142
= 7310 7312
imp 7313 89
all 7314
imp 7315 89
+ 7312 1
= 7317 5
imp 7318 89
all 7319
imp 7320 89
= 7310 5
imp 7322 89
all 7323
imp 7324 89
imp 7321 7325
imp 7316 7326
* 7172 142
+ 7328 699
s 7329
+ 7330 1
= 7331 17
imp 7332 89
all 7333
imp 7334 89
= 7331 5
imp 7336 89
all 7337
imp 7338 89
imp 123 7339
imp 7335 7340
all 7341
s 597
spec 140 7343 1117
spec 7342 600 7344
spec 7327 597 7345
+ 7287 591
+ 7347 1
= 7348 7297
imp 7349 89
all 7350
imp 7351 89
= 7290 7347
imp 7353 89
all 7354
imp 7355 89
+ 7307 5194
= 7310 7357
imp 7358 89
all 7359
imp 7360 89
+ 7357 1
= 7362 5
imp 7363 89
all 7364
imp 7365 89
imp 7366 7325
imp 7361 7367
+ 596 589
spec 7342 7369 7344
spec 7368 600 7370
+ 7287 589
+ 7372 1
= 7373 7347
imp 7374 89
all 7375
imp 7376 89
= 7290 7372
imp 7378 89
all 7379
imp 7380 89
+ 7307 591
= 7310 7382
imp 7383 89
all 7384
imp 7385 89
+ 7382 1
= 7387 5
imp 7388 89
all 7389
imp 7390 89
imp 7391 7325
imp 7386 7392
+ 596 333
spec 7342 7394 7344
spec 7393 7369 7395
= 7343 7394
= 7289 1
imp 7398 7325
spec 125 7343 1117
spec 7399 7394 7400
= 1 7372
addS 596 127
law 7403
refl 7394
law 7405
subst 7402 7394 7343 7404 7406
mp 7397 7401 7407
mp 7381 7396 7408
+ 7287 1
= 7410 7287
imp 7411 89
all 7412
imp 7413 89
+ 7307 1
= 7415 7307
imp 7416 89
all 7417
imp 7418 89
+ 7307 5
= 7387 7420
imp 7421 89
all 7422
imp 7423 89
imp 7263 7424
imp 7419 7425
+ 7328 1
= 7427 7328
imp 7428 89
all 7429
imp 7430 89
+ 7328 17
+ 7432 1
+ 7328 5
= 7433 7434
imp 7435 89
all 7436
imp 7437 89
imp 123 7438
imp 7431 7439
all 7440
s 690
* 7442 273
+ 7443 1
= 7444 127
imp 7445 89
all 7446
imp 7447 89
+ 7443 17
+ 7449 1
= 7450 150
imp 7451 89
all 7452
imp 7453 89
imp 123 7454
imp 7448 7455
all 7456
all 7457
spec 159 596 1117
spec 7458 596 7459
spec 7441 333 7460
spec 7426 589 7461
spec 107 596 1117
mp 7414 7462 7463
mp 595 7464 1117
mp 7377 7409 7465
mp 7356 7371 7466
+ 7296 1
= 7468 7297
imp 7469 89
all 7470
imp 7471 89
= 7348 7296
imp 7473 89
all 7474
imp 7475 89
= 7362 7311
imp 7477 89
all 7478
imp 7479 89
+ 7311 1
= 7481 5
imp 7482 89
all 7483
imp 7484 89
imp 7485 7366
imp 7480 7486
+ 7328 7172
+ 7488 1
= 7489 17
imp 7490 89
all 7491
imp 7492 89
= 7489 5
imp 7494 89
all 7495
imp 7496 89
imp 123 7497
imp 7493 7498
all 7499
spec 140 7369 1117
spec 7500 599 7501
spec 7487 600 7502
* 591 183
+ 7504 1
= 7505 7296
imp 7506 89
all 7507
imp 7508 89
= 7348 7504
imp 7510 89
all 7511
imp 7512 89
* 5194 333
= 7362 7514
imp 7515 89
all 7516
imp 7517 89
+ 7514 1
= 7519 5
imp 7520 89
all 7521
imp 7522 89
imp 7523 7366
imp 7518 7524
* 589 6
spec 7500 7526 7501
spec 7525 599 7527
= 7369 7526
= 7347 1
imp 7530 7366
spec 125 7369 1117
spec 7531 7526 7532
= 1 7504
mulS 589 5
law 7535
refl 7526
law 7537
subst 7534 7526 7369 7536 7538
mp 7529 7533 7539
mp 7513 7528 7540
= 7105 591
imp 7542 89
all 7543
imp 7544 89
= 7159 5194
imp 7546 89
all 7547
imp 7548 89
* 5194 5
= 7519 7550
imp 7551 89
all 7552
imp 7553 89
imp 2147 7554
imp 7549 7555
= 7173 7172
imp 7557 89
all 7558
imp 7559 89
* 7172 17
+ 7561 1
* 7172 5
= 7562 7563
imp 7564 89
all 7565
imp 7566 89
imp 123 7567
imp 7560 7568
all 7569
+ 7442 1
= 7571 127
imp 7572 89
all 7573
imp 7574 89
* 7442 17
+ 7576 1
= 7577 163
imp 7578 89
all 7579
imp 7580 89
imp 123 7581
imp 7575 7582
all 7583
all 7584
spec 172 589 1117
spec 7585 589 7586
spec 7570 6 7587
spec 7556 1 7588
spec 107 589 1117
mp 7545 7589 7590
mp 201 7591 1117
mp 7509 7541 7592
mp 7476 7503 7593
= 600 600
spec 7470 17 1117
refl 600
law 7597
mp 7595 7596 7598
intro 7599
mp 7472 7594 7600
mp 7352 7467 7601
mp 7306 7346 7602
= 600 597
= 7297 1
imp 7605 7321
spec 125 600 1117
spec 7606 597 7607
= 1 7288
refl 597
law 7610
subst 7609 597 273 1117 7611
subst 7605 273 597 7612 1117
mp 7604 7608 7613
mp 7302 7603 7614
mp 7294 7295 7615
intro 7616
imp 219 89
spec 587 1 1117
spec 586 5 7619
mp 7618 7620 1117
mp 201 7617 7621
intro 7622
dne 7623
intro 7624
intro 7625
intro 7626
gen 7627
gen 7628
gen 7629
gen 7630
gen 7631
gen 7632
mp 610 7286 7633
intro 7634
imp 1889 89
spec 225 1 1117
spec 224 5 7637
imp 2288 2108
spec 221 5 1117
spec 7639 1 7640
mp 215 7641 1117
mp 219 7638 7642
imp 632 136
spec 125 5 1117
spec 7644 1 7645
subst 1889 1 5 1117 1898
mp 119 7646 7647
mp 123 1117 7648
intro 7649
mp 7636 7643 7650
intro 7651
gen 7652
gen 7653
mp 588 7635 7654
intro 7655
= 356 142
imp 7657 89
imp 355 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 235 7666
spec 368 5 1117
spec 7667 1 7668
spec 1154 1 1155
spec 112 1 1117
mp 112 7670 7671
subst 206 0 1 1117 1160
mp 206 1117 7673
intro 7674
mp 1152 7672 7675
mp 235 7669 7676
imp 6544 89
imp 5029 206
imp 630 89
all 7680
imp 7681 89
imp 1029 7682
imp 7683 89
imp 7679 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
spec 7687 5 1117
imp 563 6732
imp 630 6636
all 7692
imp 6742 6662
all 7694
all 7695
spec 574 127 1117
spec 7696 17 7697
spec 7693 5 7698
spec 7691 1 7699
mp 360 7700 1117
mp 570 7690 7701
intro 7702
mp 7689 1117 7703
intro 7704
gen 7705
mp 362 1117 7706
intro 7707
dne 7708
mp 7678 1117 7709
intro 7710
gen 7711
mp 365 7677 7712
intro 7713
dne 7714
mp 583 1117 7715
intro 7716
= 0 0
imp 206 7718
+ 2091 1
= 7720 17
imp 7721 89
imp 405 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 235 7727
imp 7728 89
imp 7719 7729
imp 7730 89
spec 581 0 1117
intro 1160
mp 7719 1117 7733
imp 235 1152
spec 204 0 1117
spec 7735 1 7736
mp 235 7737 1117
mp 1151 7738 2518
intro 7739
dne 7740
intro 7741
mp 7728 7734 7742
intro 7743
mp 7731 7732 7744
intro 7745
mp 583 1117 7746
intro 7747
mp 207 7717 7748
intro 7749
dne 7750
gen 7751
gen 7752
mp 585 7656 7753
intro 7754
spec 7735 17 7736
= 231 183
imp 7757 89
all 7758
imp 7759 89
imp 201 235
imp 7760 7761
spec 7022 208 7023
spec 7762 17 7763
spec 7026 1 7027
mp 112 7765 7671
mp 331 7764 7766
mp 355 1117 1117
intro 7768
intro 7769
mp 359 1117 7770
intro 7771
dne 7772
mp 355 7767 7773
mp 376 7756 7774
mp 1145 7775 5684
intro 7776
dne 7777
intro 7778
mp 553 1117 7779
spec 564 1 1117
mp 360 7781 1117
intro 7782
intro 7783
mp 567 7780 7784
intro 7785
intro 7786
gen 7787
gen 7788
gen 7789
gen 7790
mp 575 7755 7791
intro 7792
+ 127 69
+ 0 70
= 7794 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
spec 458 1 1117
spec 457 5 7803
+ 142 69
= 7805 7795
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
+ 142 70
= 7794 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
+ 142 163
+ 273 377
= 7821 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
+ 273 163
= 7830 895
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
= 7821 895
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7837 7844
imp 7829 7845
+ 273 493
= 7847 505
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 7847 496
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 503 7861
imp 7854 7862
all 7863
spec 491 1 1117
spec 490 5 7865
spec 7864 17 7866
spec 7846 0 7867
+ 127 70
= 7805 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
= 448 7822
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7837 7883
spec 515 1 1117
spec 514 17 7885
spec 7884 5 7886
imp 1596 7837
imp 1051 7888
= 377 699
imp 7890 89
all 7891
imp 7892 89
imp 1785 503
imp 7893 7894
all 7895
spec 525 1 1117
spec 524 127 7897
spec 7896 17 7898
spec 7889 5 7899
mp 535 1117 1117
intro 7901
intro 7902
mp 537 1117 7903
intro 7904
dne 7905
mp 281 1117 1117
intro 7907
intro 7908
mp 534 7906 7909
intro 7910
dne 7911
mp 281 7900 7912
mp 470 7913 1117
mp 7876 7887 7914
mp 7820 7868 7915
spec 528 1 1117
spec 527 17 7917
mp 537 1117 6497
intro 7919
dne 7920
mp 285 7918 7921
mp 7812 7916 7922
mp 7802 7804 7923
mp 260 1117 7924
mp 281 1117 7912
mp 1061 1117 1117
intro 7927
intro 7928
mp 1063 1117 7929
intro 7930
dne 7931
mp 1058 1117 1117
intro 7933
intro 7934
mp 1060 7932 7935
intro 7936
dne 7937
spec 1057 1 7938
+ 273 69
= 7940 7795
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
spec 457 127 7803
= 7940 7813
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
+ 699 163
= 7956 7822
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
= 7956 895
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7837 7970
imp 7963 7971
+ 693 493
= 7973 505
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
= 7973 496
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 503 7987
imp 7980 7988
all 7989
spec 490 127 7865
spec 7990 17 7991
spec 7972 0 7992
= 7805 1936
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
spec 7884 127 7886
= 1723 1597
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 1745 7837
imp 4916 8009
= 377 693
imp 8011 89
all 8012
imp 8013 89
imp 1582 503
imp 8014 8015
all 8016
spec 524 142 7897
spec 8017 17 8018
spec 8010 127 8019
mp 277 8020 1117
imp 1620 1694
spec 1803 127 1804
spec 8022 17 8023
mp 967 8024 1117
mp 8008 8021 8025
mp 8000 8001 8026
mp 7955 7993 8027
mp 285 7918 1117
mp 7812 8028 8029
mp 7947 7948 8030
mp 281 7939 8031
mp 277 8032 1117
intro 8033
intro 8034
gen 8035
mp 540 7926 8036
intro 8037
mp 543 7925 8038
intro 8039
intro 8040
intro 8041
gen 8042
gen 8043
gen 8044
gen 8045
mp 552 7793 8046
intro 8047
= 494 2542
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
+ 17 4861
= 8056 449
imp 8057 89
all 8058
imp 8059 89
spec 8053 0 1117
= 2084 7795
spec 8058 1 1117
= 8056 1
= 163 1
+ 0 163
= 1 8066
= 8066 1
+ 0 3548
spec 3 3548 1117
= 8066 2
refl 7795
law 8072
subst 8071 70 3548 3591 8073
subst 8068 8069 3548 8070 8074
subst 8067 7795 3548 8075 8073
subst 8065 3548 7795 8076 3591
= 1 163
refl 70
law 8079
subst 8078 70 5 1117 8080
subst 632 70 7795 8077 8081
= 8056 25
refl 2084
law 8084
subst 8083 2083 0 4987 8085
subst 8064 2637 5 2640 8086
subst 8064 5 7795 8082 8087
mp 8062 8063 8088
intro 8089
mp 8060 8061 8090
intro 8091
mp 8055 1117 8092
intro 8093
gen 8094
mp 245 1117 8095
intro 8096
dne 8097
intro 8098
gen 8099
gen 8100
mp 529 8048 8101
intro 8102
= 1738 1976
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
+ 699 1295
+ 273 697
= 8111 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
* 693 558
+ 273 8120
= 8121 1976
imp 8122 89
all 8123
imp 8124 89
spec 8117 69 1117
* 699 69
+ 142 8127
+ 127 3739
= 8128 8129
spec 8123 70 1117
= 8121 1
* 802 5
+ 142 8133
* 704 17
+ 273 8135
= 8136 1
+ 127 3738
* 704 5
+ 142 8139
= 8140 1
* 1 2818
+ 8142 127
* 693 163
+ 142 8144
= 1 8145
= 8145 1
+ 127 8142
spec 2770 8142 2771
= 8145 143
= 8144 1
* 699 3548
* 693 3550
= 8153 1
* 1 802
* 5 704
= 8156 59
refl 8155
law 8158
subst 8157 802 2818 3346 8159
* 2787 17
* 5 693
* 8162 1
* 5 1070
= 8163 8164
spec 85 699 3564
spec 8165 17 8166
* 959 17
* 709 127
= 8169 3362
spec 3344 1 3345
refl 8168
law 8172
subst 8170 959 2787 8171 8173
= 1 8169
spec 3375 1 3376
spec 3579 17 8176
subst 8175 8168 8152 8177 8173
subst 8154 8168 8161 8174 8178
subst 8154 8161 8155 8167 8179
subst 8154 8155 8142 8160 8180
= 8144 1070
refl 3739
law 8183
subst 8182 70 3548 3591 8184
subst 8151 8152 8142 8181 8185
refl 8129
law 8187
subst 8150 3739 8142 8186 8188
subst 8147 8148 8143 8149 8189
subst 8146 8129 8143 8190 8188
= 8140 143
= 8139 1
* 3703 5
= 8194 1
* 17 2787
* 127 8162
= 8197 1
* 3548 699
spec 3837 699 3838
* 70 699
* 163 693
= 8202 3343
refl 8201
law 8204
subst 8203 70 3548 3591 8205
= 1 8202
spec 3357 699 3852
subst 8207 8201 8196 8208 8205
subst 8198 8201 8199 8206 8209
subst 8198 8199 8142 8200 8210
* 127 709
= 8212 377
refl 3691
law 8214
subst 8213 959 2787 8171 8215
* 127 1070
= 3706 8217
spec 3850 699 3851
spec 8218 1 8219
subst 8195 3691 8196 8216 8220
subst 8195 8196 8142 8211 8221
= 8139 64
refl 3738
law 8224
subst 8223 802 2818 3346 8225
subst 8193 3690 8142 8222 8226
refl 8138
law 8228
subst 8192 3738 8142 8227 8229
subst 8141 8148 8143 8149 8230
subst 8141 8143 8129 8191 8231
+ 142 64
= 1723 8233
= 1 704
refl 802
law 8236
subst 8235 802 273 1117 8237
subst 8234 273 802 8238 2800
subst 2797 8138 8129 8232 8239
subst 2825 463 8129 8240 1117
+ 273 3548
= 8136 8242
refl 8134
law 8244
subst 8243 802 273 1117 8245
subst 8137 461 8129 8241 8246
+ 3336 142
= 1 8136
+ 142 3336
spec 2828 3336 2829
= 8136 2382
= 8135 1
* 2818 5
* 3703 17
= 8255 1
* 17 2748
* 127 3351
= 8258 1
* 3058 699
spec 3895 699 3896
* 69 699
* 558 693
= 8263 3343
refl 8262
law 8265
subst 8264 69 3058 3748 8266
= 1 8263
spec 3907 699 3908
subst 8268 8262 8257 8269 8266
subst 8259 8262 8260 8267 8270
subst 8259 8260 3336 8261 8271
* 17 731
* 127 1097
= 8274 377
refl 8273
law 8276
subst 8275 731 2748 3364 8277
spec 8218 5 8219
subst 8256 8273 8257 8278 8279
subst 8256 8257 3336 8272 8280
= 8135 3548
refl 8133
law 8283
subst 8282 802 2818 3346 8284
subst 8253 8254 3336 8281 8285
subst 8252 8133 3336 8286 8245
subst 8137 8250 8248 8251 8287
subst 8249 8134 8248 8288 8245
= 8121 2382
= 8120 1
= 8120 1070
refl 8127
law 8293
subst 8292 69 3058 3748 8294
subst 8291 3187 3336 3382 8295
refl 8128
law 8297
subst 8290 8127 3336 8296 8298
subst 8132 8250 8248 8251 8299
subst 8132 8248 8134 8289 8300
subst 8132 8134 8129 8247 8301
mp 8130 8131 8302
intro 8303
mp 8125 8126 8304
intro 8305
mp 8119 1117 8306
intro 8307
gen 8308
mp 466 1117 8309
intro 8310
dne 8311
mp 8110 1117 8312
intro 8313
gen 8314
mp 469 1117 8315
intro 8316
dne 8317
mp 2602 1117 8318
intro 8319
gen 8320
mp 519 1117 8321
intro 8322
dne 8323
intro 8324
intro 8325
gen 8326
gen 8327
gen 8328
gen 8329
mp 526 8103 8330
intro 8331
= 471 2188
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
spec 8006 1 1117
= 496 494
spec 8334 5 1117
+ 142 729
= 1 8343
refl 494
law 8345
subst 8344 494 496 1117 8346
mp 8341 8342 8347
intro 8348
mp 8336 8340 8349
intro 8350
mp 8008 1117 8351
intro 8352
gen 8353
mp 499 1117 8354
intro 8355
dne 8356
mp 8339 1117 8357
intro 8358
gen 8359
mp 502 1117 8360
intro 8361
dne 8362
intro 8363
gen 8364
gen 8365
gen 8366
mp 516 8332 8367
intro 8368
= 1748 8112
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
+ 690 1355
+ 699 1357
= 8377 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
* 690 148
+ 693 8386
= 8387 8112
imp 8388 89
all 8389
imp 8390 89
spec 8383 150 1117
* 693 150
+ 699 8393
* 693 25
+ 142 8395
= 8394 8396
spec 8389 25 1117
= 8387 1
+ 2899 709
+ 693 5397
+ 8401 695
= 8402 1
+ 273 1097
+ 8404 709
+ 699 3391
+ 8406 695
= 8407 1
+ 1738 1097
+ 699 695
+ 8410 3391
= 8411 1
+ 1976 1097
+ 1623 3391
= 8414 1
+ 3351 142
+ 3343 8416
* 690 150
+ 273 8418
= 1 8419
= 8419 1
+ 3343 3351
+ 142 8422
+ 4464 4116
+ 273 8424
= 8425 1
+ 142 3351
+ 3343 8427
+ 273 4116
+ 4464 8429
+ 4464 1
= 8430 8431
spec 2828 3351 2829
refl 8428
law 8434
subst 8432 8427 8416 8433 8435
+ 273 8431
+ 4464 2382
= 8437 8438
+ 699 8
+ 5 2408
= 8440 8441
all 8442
spec 34 142 1117
spec 8443 3343 8444
spec 8439 3351 8445
subst 8426 8428 8417 8436 8446
= 8419 2382
= 8418 1
* 693 42
* 690 875
= 8451 1
+ 1070 1097
+ 1295 3391
= 8454 1
+ 3343 1097
+ 4464 3391
= 8457 8431
refl 8456
law 8459
subst 8458 1097 3351 4342 8460
= 8454 5478
refl 8453
law 8463
subst 8462 1070 3343 4480 8464
subst 8455 8456 8422 8461 8465
* 690 8
+ 1295 697
= 8467 8468
spec 4731 1 4732
spec 8469 17 8470
subst 8452 8453 8422 8466 8471
= 8418 697
refl 8395
law 8474
subst 8473 25 42 2170 8475
subst 8449 8450 8422 8472 8476
refl 8396
law 8478
subst 8448 8395 8422 8477 8479
subst 8421 8423 8417 8447 8480
subst 8420 8396 8417 8481 8479
+ 3343 142
+ 8483 3351
+ 4464 273
+ 8485 4116
= 8486 1
+ 8485 1
= 8488 8438
+ 5899 5
+ 8490 1
+ 5899 8
= 8491 8492
all 8493
spec 23 3343 1117
spec 8494 142 8495
spec 8489 3351 8496
subst 8487 8428 8417 8436 8497
+ 8483 1097
+ 8485 3391
= 8500 8488
refl 8499
law 8502
subst 8501 1097 3351 4342 8503
= 8414 5478
= 1623 1
+ 142 3343
spec 2828 3343 2829
= 1623 2382
refl 1976
law 8510
subst 8509 1070 3343 4480 8511
subst 8506 8507 8483 8508 8512
refl 8413
law 8514
subst 8505 1976 8483 8513 8515
subst 8415 8499 8484 8504 8516
subst 8415 8484 8417 8498 8517
subst 8415 8417 8396 8482 8518
= 8411 5478
refl 8409
law 8521
subst 8520 1738 1976 1117 8522
subst 8412 8413 8396 8519 8523
+ 8162 4102
= 1 8411
+ 8162 273
+ 8527 3351
+ 6261 699
+ 8529 4116
= 8530 1
+ 8162 4137
+ 6261 4139
+ 6261 1
= 8533 8534
refl 8532
law 8536
subst 8535 4137 4102 4145 8537
+ 8529 1
+ 6261 2408
= 8539 8540
+ 6268 5
+ 8542 1
+ 6268 8
= 8543 8544
all 8545
spec 23 8162 1117
spec 8546 273 8547
spec 8541 3351 8548
subst 8531 8532 8525 8538 8549
+ 8527 1097
+ 8529 3391
= 8552 8539
refl 8551
law 8554
subst 8553 1097 3351 4342 8555
= 8410 1
+ 273 8162
spec 4143 8162 4144
= 8410 2408
spec 4340 5 4341
refl 1738
law 8562
subst 8560 709 8162 8561 8563
subst 8557 8558 8527 8559 8564
subst 8520 1738 8527 8565 8522
subst 8412 8551 8528 8556 8566
subst 8412 8528 8525 8550 8567
subst 8526 8409 8525 8568 8522
+ 4102 8162
+ 4386 6261
= 8571 1
+ 3351 8527
+ 4116 8534
+ 6261 4232
= 8574 8575
spec 4248 8162 4249
spec 8576 273 8577
+ 3351 8558
+ 699 6261
+ 4116 8580
= 8581 4232
refl 8579
law 8583
subst 8582 8558 8527 8559 8584
spec 4424 8162 4430
subst 8572 8579 8573 8585 8586
subst 8572 8573 8525 8578 8587
+ 4102 709
+ 4386 695
= 8590 4422
refl 8589
law 8592
subst 8591 709 8162 8561 8593
+ 1 695
= 8407 8595
= 8406 1
= 8406 2408
refl 8404
law 8599
subst 8598 1097 3351 4342 8600
subst 8597 4137 4102 4145 8601
refl 8405
law 8603
subst 8596 8404 4102 8602 8604
subst 8408 8589 8570 8594 8605
subst 8408 8570 8525 8588 8606
subst 8408 8525 8409 8569 8607
subst 8408 8409 8396 8524 8608
= 8402 8595
refl 8400
law 8611
subst 8610 2899 8404 1117 8612
subst 8403 8405 8396 8609 8613
+ 3703 699
+ 8162 8615
= 1 8402
+ 8615 8162
* 142 690
+ 8619 693
+ 8620 6261
= 8621 1
+ 8162 699
+ 3703 8623
+ 8619 8534
+ 8619 1
+ 6261 8626
= 8625 8627
* 273 1354
+ 8629 8
+ 8629 1
+ 5 8631
= 8630 8632
all 8633
spec 34 3703 1117
spec 8634 8162 8635
spec 8628 699 8636
+ 699 8162
+ 3703 8638
+ 693 6261
+ 8619 8640
= 8641 8626
spec 6091 8162 6092
refl 8639
law 8644
subst 8642 8638 8623 8643 8645
+ 8620 1
+ 8619 4153
= 8647 8648
+ 8629 5
+ 8650 1
= 8651 8630
all 8652
spec 23 3703 1117
spec 8653 699 8654
spec 8649 8162 8655
subst 8622 8639 8624 8646 8656
subst 8622 8624 8616 8637 8657
+ 8615 709
+ 8620 695
= 8660 8647
refl 8659
law 8662
subst 8661 709 8162 8561 8663
= 8401 1
+ 699 3703
spec 6091 3703 6092
= 8401 4153
spec 4340 127 4341
refl 2899
law 8670
subst 8668 704 3703 8669 8671
subst 8665 8666 8615 8667 8672
subst 8610 2899 8615 8673 8612
subst 8403 8659 8618 8664 8674
subst 8403 8618 8616 8658 8675
subst 8617 8400 8616 8676 8612
+ 8162 3703
+ 699 8678
+ 6261 8619
+ 693 8680
= 8681 1
+ 8162 8666
+ 693 8619
+ 6261 8684
= 8685 8534
refl 8683
law 8687
subst 8686 8666 8615 8667 8688
+ 693 8534
+ 6261 4153
= 8690 8691
spec 6104 8162 6105
spec 8692 3703 8693
subst 8682 8683 8616 8689 8694
= 8387 4153
= 8386 1
* 693 875
* 690 827
= 8699 1
+ 709 704
+ 695 5397
= 8702 1
+ 8162 704
+ 6261 5397
= 8705 8534
refl 8704
law 8707
subst 8706 704 3703 8669 8708
+ 1 5397
= 8702 8710
refl 8701
law 8712
subst 8711 709 8162 8561 8713
subst 8703 8704 8678 8709 8714
* 690 25
+ 695 697
= 8716 8717
spec 4731 5 4732
spec 8718 127 8719
subst 8700 8701 8678 8715 8720
= 8386 697
refl 8393
law 8723
subst 8722 150 875 6201 8724
subst 8697 8698 8678 8721 8725
refl 8394
law 8727
subst 8696 8393 8678 8726 8728
subst 8399 8679 8616 8695 8729
subst 8399 8616 8400 8677 8730
subst 8399 8400 8396 8614 8731
mp 8397 8398 8732
intro 8733
mp 8391 8392 8734
intro 8735
mp 8385 1117 8736
intro 8737
gen 8738
mp 8106 1117 8739
intro 8740
dne 8741
mp 8376 1117 8742
intro 8743
gen 8744
mp 8109 1117 8745
intro 8746
dne 8747
mp 1983 1117 8748
intro 8749
gen 8750
mp 466 1117 8751
intro 8752
dne 8753
mp 1975 1117 8754
intro 8755
gen 8756
mp 469 1117 8757
intro 8758
dne 8759
intro 8760
intro 8761
gen 8762
gen 8763
gen 8764
gen 8765
mp 492 8369 8766
intro 8767
+ 127 161
= 495 8769
imp 8770 89
all 8771
imp 8772 89
= 495 161
imp 8774 89
all 8775
imp 8776 89
= 462 2387
imp 8778 89
all 8779
imp 8780 89
= 462 142
imp 8782 89
all 8783
imp 8784 89
imp 8781 8785
imp 2436 8786
= 959 18
imp 8788 89
all 8789
imp 8790 89
= 959 17
imp 8792 89
all 8793
imp 8794 89
imp 8791 8795
imp 2477 8796
all 8797
spec 446 127 1117
spec 8798 17 8799
spec 8787 163 8800
= 163 163
spec 8775 5 1117
refl 163
law 8804
mp 8802 8803 8805
intro 8806
mp 8777 8801 8807
= 377 448
spec 8771 1 1117
= 493 1
= 1 8769
refl 448
law 8813
subst 8812 448 449 1117 8814
+ 0 493
= 1 8816
= 8816 1
+ 0 3362
spec 3 3362 1117
= 8816 2
spec 3602 1 3603
refl 449
law 8823
subst 8821 377 3362 8822 8824
subst 8818 8819 3362 8820 8825
subst 8817 449 3362 8826 8824
subst 8811 3362 449 8827 8822
subst 8811 449 448 8815 8828
mp 8809 8810 8829
intro 8830
mp 8773 8808 8831
mp 520 1117 8832
intro 8833
gen 8834
mp 452 1117 8835
intro 8836
dne 8837
mp 429 1117 8838
intro 8839
gen 8840
mp 455 1117 8841
intro 8842
dne 8843
intro 8844
gen 8845
gen 8846
mp 459 8768 8847
intro 8848
= 377 2221
imp 8850 89
all 8851
imp 8852 89
= 495 17
imp 8854 89
all 8855
imp 8856 89
= 495 18
imp 8858 89
all 8859
imp 8860 89
imp 8861 2432
imp 8857 8862
= 462 17
imp 8864 89
all 8865
imp 8866 89
= 462 18
imp 8868 89
all 8869
imp 8870 89
imp 8871 2436
imp 8867 8872
all 8873
spec 441 17 1117
spec 8874 1 8875
spec 8863 5 8876
mp 437 8877 1117
spec 2165 1 4538
subst 2432 8 13 8879 1117
mp 8853 8878 8880
intro 8881
intro 8882
gen 8883
gen 8884
gen 8885
mp 447 8849 8886
intro 8887
= 495 848
imp 8889 89
all 8890
= 462 127
imp 8892 89
all 8893
imp 8894 89
+ 2628 1
= 8896 142
imp 8897 89
all 8898
imp 8899 89
spec 102 142 1117
subst 2477 0 17 5684 8901
intro 8902
+ 0 142
= 2329 8904
imp 8905 89
all 8906
imp 8907 89
= 2778 4969
imp 8909 89
all 8910
imp 8911 89
= 143 0
imp 8913 89
all 8914
imp 8915 89
imp 8912 8916
+ 2400 1
= 8918 18
imp 8919 89
all 8920
imp 8921 89
= 2382 17
imp 8923 89
all 8924
imp 8925 89
imp 8922 8926
all 8927
spec 181 17 1117
spec 8928 0 8929
spec 8917 127 8930
= 8896 8904
imp 8932 89
all 8933
imp 8934 89
= 2329 2628
imp 8936 89
all 8937
imp 8938 89
+ 273 142
= 2343 8940
imp 8941 89
all 8942
imp 8943 89
+ 8940 1
= 8945 5
imp 8946 89
all 8947
imp 8948 89
imp 8949 2355
imp 8944 8950
+ 0 127
spec 2370 848 2371
spec 8951 8952 8953
= 829 848
= 2328 1
imp 8956 2355
spec 125 829 1117
spec 8957 848 8958
= 1 2628
spec 2770 17 2771
refl 848
law 8962
subst 8960 848 829 8961 8963
mp 8955 8959 8964
mp 8939 8954 8965
= 143 8904
imp 8967 89
all 8968
imp 8969 89
= 8945 273
imp 8971 89
all 8972
imp 8973 89
imp 2386 8949
imp 8974 8975
+ 699 273
+ 8977 1
= 8978 17
imp 8979 89
all 8980
imp 8981 89
= 8978 5
imp 8983 89
all 8984
imp 8985 89
imp 123 8986
imp 8982 8987
all 8988
spec 140 848 1117
spec 8989 127 8990
spec 8976 8952 8991
mp 8900 8992 1117
= 127 8952
imp 1888 2386
spec 125 127 1117
spec 8995 8952 8996
= 1 8904
spec 3 127 1117
refl 8952
law 9000
subst 8998 8952 127 8999 9001
mp 8994 8997 9002
mp 8970 8993 9003
mp 8935 8966 9004
mp 8908 8931 9005
mp 4827 4955 9006
mp 370 8903 9007
intro 9008
= 6837 142
imp 9010 89
all 9011
imp 9012 89
= 8896 460
imp 9014 89
all 9015
imp 9016 89
= 8945 802
imp 9018 89
all 9019
imp 9020 89
+ 802 1
= 9022 5
imp 9023 89
all 9024
imp 9025 89
imp 9026 8949
imp 9021 9027
spec 8989 495 8990
spec 9028 127 9029
= 848 495
= 2628 1
imp 9032 8949
spec 125 848 1117
spec 9033 495 9034
= 1 460
refl 495
law 9037
subst 9036 495 848 1117 9038
mp 9031 9035 9039
mp 9017 9030 9040
= 6625 142
imp 9042 89
all 9043
imp 9044 89
= 6837 729
imp 9046 89
all 9047
imp 9048 89
= 9022 728
imp 9050 89
all 9051
imp 9052 89
+ 728 1
= 9054 5
imp 9055 89
all 9056
imp 9057 89
imp 9058 9026
imp 9053 9059
+ 704 1
= 9061 17
imp 9062 89
all 9063
imp 9064 89
= 9061 5
imp 9066 89
all 9067
imp 9068 89
imp 123 9069
imp 9065 9070
all 9071
spec 140 495 1117
spec 9072 493 9073
spec 9060 127 9074
= 2408 699
imp 9076 89
all 9077
imp 9078 89
= 9022 731
imp 9080 89
all 9081
imp 9082 89
imp 123 9083
imp 9079 9084
= 4153 693
imp 9086 89
all 9087
imp 9088 89
+ 1097 1
= 9090 709
imp 9091 89
all 9092
imp 9093 89
imp 123 9094
imp 9089 9095
all 9096
= 6101 127
imp 9098 89
all 9099
imp 9100 89
+ 695 1
= 9102 163
imp 9103 89
all 9104
imp 9105 89
imp 123 9106
imp 9101 9107
all 9108
all 9109
spec 172 142 1117
spec 9110 142 9111
spec 9097 1 9112
spec 9085 5 9113
spec 107 142 1117
mp 2397 9114 9115
mp 219 9116 7642
mp 9049 9075 9117
= 493 127
= 729 1
imp 9120 9058
spec 125 493 1117
spec 9121 127 9122
mp 9119 9123 1117
mp 9045 9118 9124
mp 9013 9041 9125
mp 8900 9009 9126
mp 8895 1117 9127
intro 9128
= 959 142
imp 9130 89
all 9131
imp 9132 89
spec 9131 1 1117
= 2188 2628
+ 1 731
= 9136 2769
= 731 142
imp 9137 9138
+ 1 1097
= 9140 13
= 1097 5
imp 9141 9142
all 9143
spec 46 462 1117
spec 9144 127 9145
spec 9139 142 9146
= 958 1
+ 729 462
+ 728 731
= 9150 1
* 273 25
* 699 150
= 9153 1
= 9153 959
refl 9152
law 9156
subst 9155 25 5 1117 9157
subst 9154 460 2628 1117 9158
= 1 9153
* 699 128
+ 728 959
= 9161 9162
* 693 8
+ 709 1070
= 9164 9165
all 9166
spec 74 273 1117
spec 9167 17 9168
spec 9163 1 9169
subst 9160 9152 9149 9170 9157
subst 9151 9152 2628 9159 9171
= 958 9136
= 1 728
refl 729
law 9175
subst 9174 729 142 1117 9176
refl 2188
law 9178
subst 9173 142 729 9177 9179
subst 9148 9149 2628 9172 9180
mp 9135 9147 9181
mp 8892 9134 9182
intro 9183
mp 9133 1117 9184
intro 9185
gen 9186
mp 122 1117 9187
intro 9188
dne 9189
mp 8895 1117 9190
intro 9191
mp 215 9129 9192
intro 9193
dne 9194
mp 8895 1117 9195
intro 9196
gen 9197
mp 8891 1117 9198
intro 9199
dne 9200
mp 8857 1117 9201
intro 9202
gen 9203
mp 428 1117 9204
intro 9205
dne 9206
intro 9207
intro 9208
gen 9209
gen 9210
gen 9211
mp 442 8888 9212
intro 9213
+ 17 51
+ 9215 1
= 9216 4355
imp 9217 89
all 9218
imp 9219 89
= 2778 18
imp 9221 89
all 9222
imp 9223 89
imp 9224 2318
all 9225
spec 181 5 1117
spec 9226 1 9227
spec 179 51 9228
= 184 4355
imp 9230 89
all 9231
imp 9232 89
= 9216 183
imp 9234 89
all 9235
imp 9236 89
+ 127 51
+ 9238 1
= 9239 333
imp 9240 89
all 9241
imp 9242 89
= 9239 5
imp 9244 89
all 9245
imp 9246 89
imp 2147 9247
imp 9243 9248
+ 142 51
+ 9250 1
= 9251 17
imp 9252 89
all 9253
imp 9254 89
= 9251 5
imp 9256 89
all 9257
imp 9258 89
imp 123 9259
imp 9255 9260
all 9261
spec 140 4355 1117
spec 9262 6 9263
spec 9249 4352 9264
= 4355 6
= 9215 1
imp 9267 9247
spec 125 4355 1117
spec 9268 6 9269
= 1 183
= 183 1
spec 2165 51 4538
= 1 9215
s 2021
= 9275 208
refl 4360
law 9277
subst 9276 2637 5 2640 9278
addS 5 0
law 9280
subst 9267 4360 6 9279 9281
refl 4355
law 9283
subst 9274 4355 6 9282 9284
subst 9272 4355 4182 9273 9285
refl 6
law 9287
subst 9271 6 4182 9286 9288
subst 9267 4182 6 9289 9273
mp 9266 9270 9290
mp 9237 9265 9291
= 7 4355
imp 9293 89
all 9294
imp 9295 89
imp 201 2147
imp 7078 9297
spec 2160 208 2161
spec 9298 4352 9299
mp 188 9300 1117
= 208 4352
imp 4351 201
spec 125 208 1117
spec 9303 4352 9304
subst 4356 4352 231 4354 4371
subst 4351 231 4352 9306 4373
mp 9302 9305 9307
mp 9296 9301 9308
mp 9233 9292 9309
mp 9220 9229 9310
intro 9311
gen 9312
gen 9313
mp 425 9214 9314
intro 9315
imp 389 89
all 9317
imp 9318 89
imp 6621 89
all 9320
imp 9321 89
spec 9320 1 1117
imp 563 6621
imp 630 6648
all 9325
imp 6742 6675
all 9327
all 9328
spec 393 127 1117
spec 9329 17 9330
spec 9326 5 9331
spec 9324 1 9332
mp 360 9333 1117
mp 389 9323 9334
intro 9335
mp 9322 1117 9336
intro 9337
gen 9338
mp 362 1117 9339
intro 9340
dne 9341
mp 9319 1117 9342
intro 9343
gen 9344
mp 365 7677 9345
intro 9346
dne 9347
mp 420 1117 9348
intro 9349
= 5 5
imp 206 9351
+ 59 17
= 9353 17
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 201 9358
imp 9359 89
imp 235 9360
imp 9361 89
imp 9352 9362
imp 9363 89
spec 418 5 1117
intro 2001
mp 9352 1117 9366
mp 9361 9367 7742
intro 9368
mp 9364 9365 9369
intro 9370
mp 420 1117 9371
intro 9372
mp 207 9350 9373
intro 9374
dne 9375
gen 9376
gen 9377
mp 422 9316 9378
intro 9379
mp 372 1117 7779
mp 355 1117 7773
spec 380 5 1117
mp 359 1117 6757
intro 9384
dne 9385
mp 357 9383 9386
intro 9387
mp 382 9382 9388
intro 9389
intro 9390
mp 386 9381 9391
intro 9392
intro 9393
gen 9394
gen 9395
gen 9396
gen 9397
mp 394 9380 9398
intro 9399
spec 326 1 1117
mp 235 9401 1117
imp 6538 89
all 9403
imp 9404 89
imp 6551 89
all 9406
imp 9407 89
subst 396 5 208 1117 2001
= 7 183
imp 9410 89
all 9411
imp 9412 89
+ 7098 5
= 9414 142
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9413 9419
imp 9420 89
imp 9421 89
all 9422
spec 350 1 1117
spec 349 17 9424
= 7 589
imp 9426 89
all 9427
imp 9428 89
+ 7110 1
= 9430 273
imp 9431 89
imp 9429 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
= 7 591
imp 9441 89
all 9442
imp 9443 89
+ 596 1
= 9445 699
imp 9446 89
imp 9444 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
spec 9453 1 1117
= 184 333
imp 9457 89
all 9458
imp 9459 89
imp 9460 9416
imp 9461 89
spec 9435 5 1117
mp 9460 1117 1117
mp 9415 9464 1117
intro 9465
mp 9462 9463 9466
intro 9467
mp 9437 9456 9468
intro 9469
mp 9455 1117 9470
intro 9471
gen 9472
mp 9417 1117 9473
intro 9474
dne 9475
intro 9476
mp 9418 1117 1117
intro 9478
intro 9479
mp 9420 1117 9480
intro 9481
dne 9482
mp 9418 9477 9483
intro 9484
mp 9413 1117 1117
intro 9486
intro 9487
mp 9420 1117 9488
intro 9489
dne 9490
mp 9413 9485 9491
intro 9492
mp 9421 9493 1117
mp 9440 1117 9494
intro 9495
gen 9496
mp 9423 9425 9497
intro 9498
dne 9499
subst 9408 208 5 9409 9500
mp 9405 1117 9501
intro 9502
gen 9503
mp 211 9402 9504
intro 9505
dne 9506
intro 9507
gen 9508
gen 9509
mp 369 9400 9510
intro 9511
= 339 183
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 337 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 349 9522
all 9523
= 9414 0
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9413 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
ind 349
+ 58 0
= 9536 0
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 331 9541
imp 9542 89
spec 9532 0 1117
spec 331 1 1117
mp 331 1117 9545
* 208 0
+ 9547 0
= 9548 0
spec 9538 0 1117
* 6 0
+ 9551 0
= 9552 1
mul0 208
law 9554
add0 9547
law 9556
subst 9553 9547 0 9555 9557
mp 9549 9550 9558
intro 9559
mp 9540 9546 9560
intro 9561
mp 9543 9544 9562
intro 9563
mp 9534 9535 9564
+ 599 5
= 9566 333
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9429 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
mp 343 1117 1117
intro 9577
intro 9578
mp 345 1117 9579
intro 9580
dne 9581
* 591 1
+ 9583 5
= 9584 589
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9444 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
= 6 333
imp 9595 89
s 183
+ 9597 1
= 9598 589
imp 9599 89
all 9600
imp 9601 89
+ 599 183
= 9603 333
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
spec 9592 6 1117
= 184 589
imp 9612 89
all 9613
imp 9614 89
imp 9272 89
s 333
+ 9617 1
= 9618 5
imp 9619 89
all 9620
imp 9621 89
imp 9616 9622
imp 2147 9623
spec 225 6 1117
spec 9624 333 9625
mp 9615 9626 1117
mp 9596 9627 1117
mp 9602 1117 9628
+ 338 6
= 9630 183
spec 9605 1 1117
+ 596 183
= 9633 1
s 339
+ 596 17
s 9636
= 9637 208
refl 9635
law 9639
subst 9638 339 17 1117 9640
addS 338 5
law 9642
subst 9634 9635 183 9641 9643
mp 9631 9632 9644
intro 9645
mp 9607 9629 9646
intro 9647
mp 9610 9611 9648
intro 9649
mp 9594 1117 9650
intro 9651
+ 599 0
= 9653 333
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 7017 9658
imp 9659 89
spec 9592 0 1117
spec 331 127 1117
mp 7017 1117 9662
* 333 208
+ 9664 0
= 9665 183
spec 9655 208 1117
+ 7526 0
= 9668 1
+ 338 333
= 7369 1
+ 64 1
+ 64 183
= 9672 9673
= 1 589
subst 9271 6 333 1117 9288
refl 333
law 9677
subst 9675 333 6 9676 9678
+ 58 6
refl 9680
law 9681
subst 9674 6 333 9679 9682
subst 9671 9630 183 9644 9683
mulS 333 1
law 9685
add0 9664
law 9687
subst 9669 9664 9670 9686 9688
subst 9669 9670 183 9684 9689
mp 9666 9667 9690
intro 9691
mp 9657 9663 9692
intro 9693
mp 9660 9661 9694
intro 9695
mp 9594 1117 9696
intro 9697
mp 9596 9652 9698
intro 9699
dne 9700
mp 9594 1117 9701
intro 9702
gen 9703
mp 342 9582 9704
intro 9705
dne 9706
intro 9707
mp 337 1117 1117
intro 9709
intro 9710
mp 345 1117 9711
intro 9712
dne 9713
mp 337 9708 9714
mp 9576 1117 9715
intro 9716
gen 9717
mp 348 1117 9718
intro 9719
dne 9720
intro 9721
gen 9722
mp 9524 9565 9723
gen 9724
mp 351 9512 9725
intro 9726
gen 7766
mp 332 9727 9728
intro 9729
spec 213 1 1117
mp 207 9731 7740
intro 9732
gen 9733
mp 327 9730 9734
intro 9735
spec 102 1 1117
mp 102 1117 9737
spec 92 1 1117
mp 92 1117 9739
intro 1117
intro 9741
gen 9742
mp 318 9740 9743
intro 9744
mp 321 9738 9745
intro 9746
gen 9747
mp 325 9736 9748
intro 9749
spec 229 1 1117
spec 228 0 9751
mp 313 9752 1117
mp 112 9753 7671
intro 9754
gen 9755
mp 315 9750 9756
intro 9757
imp 285 632
imp 437 9759
spec 263 5 1117
spec 9760 1 9761
mp 300 1117 1117
intro 9763
intro 9764
mp 302 1117 9765
intro 9766
dne 9767
mp 297 1117 1117
intro 9769
intro 9770
mp 299 9768 9771
intro 9772
dne 9773
spec 296 5 9774
mp 268 1117 1117
intro 9776
intro 9777
mp 293 1117 9778
intro 9779
dne 9780
mp 268 9775 9781
mp 272 1117 1117
intro 9783
intro 9784
mp 290 6507 9785
intro 9786
dne 9787
mp 272 9782 9788
mp 246 9762 9789
mp 302 1117 7909
intro 9791
dne 9792
mp 281 6514 9793
mp 299 9768 6497
intro 9795
dne 9796
mp 285 9794 9797
mp 260 9790 9798
intro 9799
intro 9800
gen 9801
gen 9802
gen 9803
gen 9804
mp 309 9758 9805
intro 9806
imp 395 89
imp 207 136
imp 437 9809
spec 249 5 1117
spec 9810 1 9811
mp 246 9812 1117
mp 207 9813 1117
mp 123 2112 9814
spec 249 1 1117
spec 248 5 9816
mp 260 9817 1117
mp 9808 9818 1117
mp 219 9815 9819
mp 119 1117 9820
intro 9821
subst 396 5 0 1117 2001
subst 119 0 5 9823 1117
intro 9824
= 48 17
imp 9826 89
all 9827
imp 9828 89
spec 255 5 1117
subst 285 1 0 1117 1117
mp 9829 9830 9831
mp 395 9825 9832
subst 1889 1 5 9833 1898
mp 119 1117 9834
intro 9835
mp 207 9822 9836
intro 9837
dne 9838
mp 119 1117 9839
intro 9840
subst 632 0 1 2518 1117
intro 9842
spec 255 1 1117
subst 260 5 0 1117 1117
mp 254 9844 9845
mp 206 9843 9846
mp 119 1117 9847
intro 9848
mp 9808 9841 9849
intro 9850
dne 9851
intro 9852
intro 9853
gen 9854
gen 9855
mp 264 9807 9856
intro 9857
= 1 905
refl 48
law 9860
subst 9859 48 5 1117 9861
subst 632 48 0 2025 9862
mp 395 1117 9863
intro 9864
gen 9865
mp 253 1117 9866
intro 9867
dne 9868
intro 9869
gen 9870
mp 256 9858 9871
intro 9872
= 6531 17
imp 9874 89
all 9875
imp 9876 89
= 128 163
imp 9878 89
all 9879
imp 9880 89
= 143 161
imp 9882 89
all 9883
imp 9884 89
= 162 5
imp 9886 89
all 9887
imp 9888 89
imp 9889 2143
imp 9885 9890
imp 123 2386
imp 8926 9892
all 9893
spec 140 17 1117
spec 9894 70 9895
spec 9891 5 9896
= 143 493
imp 9898 89
all 9899
imp 9900 89
imp 235 9901
spec 241 17 1117
spec 9902 1 9903
mp 235 9904 7676
mp 9881 9897 9905
imp 8065 9889
spec 125 70 1117
spec 9907 5 9908
mp 243 9909 1117
mp 9877 9906 9910
intro 9911
= 163 377
subst 9913 1 0 1117 8080
subst 8065 2083 0 4987 9914
subst 632 70 0 9915 8081
mp 395 1117 9916
intro 9917
mp 207 9912 9918
mp 132 1117 9919
intro 9920
gen 9921
mp 245 1117 9922
intro 9923
dne 9924
intro 9925
intro 9926
gen 9927
gen 9928
mp 250 9873 9929
intro 9930
+ 4862 1
= 9932 69
imp 9933 89
all 9934
imp 9935 89
= 25 4862
imp 9937 89
all 9938
imp 9939 89
= 128 4849
imp 9941 89
all 9942
imp 9943 89
+ 4849 1
= 9945 5
imp 9946 89
all 9947
imp 9948 89
imp 9949 136
imp 9944 9950
spec 2321 4871 2322
spec 9951 59 9952
= 5 4871
spec 7644 4871 7645
= 1 4862
refl 4871
law 9957
subst 9956 4871 5 5001 9958
mp 9954 9955 9959
mp 9940 9953 9960
= 25 17
imp 9962 89
all 9963
imp 9964 89
= 9945 163
imp 9966 89
all 9967
imp 9968 89
imp 235 9969
imp 2377 9970
= 162 493
imp 9972 89
all 9973
imp 9974 89
imp 123 9975
imp 2381 9976
all 9977
= 6625 163
imp 9979 89
all 9980
imp 9981 89
imp 123 9982
imp 7065 9983
all 9984
all 9985
spec 172 5 1117
spec 9986 5 9987
spec 9978 51 9988
spec 9971 1 9989
spec 107 5 1117
mp 9965 9990 9991
mp 235 9992 1117
mp 9936 9961 9993
intro 9994
gen 9995
gen 9996
mp 242 9931 9997
intro 9998
spec 2160 1 2161
spec 2227 5 10000
imp 633 2147
imp 136 10002
spec 225 5 1117
spec 10003 1 10004
mp 123 10005 1117
mp 202 10006 1117
mp 201 10001 10007
mp 219 10008 1117
mp 2252 2253 10009
intro 10010
dne 10011
intro 10012
intro 10013
gen 10014
gen 10015
mp 230 9999 10016
intro 10017
mp 207 9731 1117
= 590 127
imp 10020 89
all 10021
imp 10022 89
spec 10021 1 1117
+ 589 5
= 10025 1
= 1 148
refl 150
law 10028
subst 10027 150 17 1117 10029
subst 371 17 150 10030 4958
= 10025 143
+ 51 2167
+ 127 208
+ 142 6
= 1 10035
= 10035 1
+ 127 231
+ 142 4182
= 10039 1
+ 51 128
+ 51 2387
= 10042 231
spec 2770 1 2771
refl 10041
law 10045
subst 10043 128 2167 10044 10046
+ 142 231
+ 51 143
= 10048 10049
+ 273 8
+ 5 2382
= 10051 10052
all 10053
spec 34 127 1117
spec 10054 51 10055
spec 10050 1 10056
subst 10040 10041 10033 10047 10057
= 10035 143
refl 10034
law 10060
subst 10059 208 231 4373 10061
subst 10037 10038 10033 10058 10062
subst 10036 10034 10033 10063 10061
+ 51 127
+ 10065 1
+ 51 142
+ 10067 5
= 10068 1
+ 10067 1
= 10070 10049
+ 4182 1
+ 51 8
= 10072 10073
all 10074
spec 23 51 1117
spec 10075 127 10076
spec 10071 1 10077
subst 10069 10041 10033 10047 10078
= 10025 13
= 589 1
spec 2770 51 2771
= 1 9250
= 9250 1
s 2032
s 2672
= 10086 208
refl 10085
law 10088
subst 10087 2032 127 2034 10089
addS 127 0
law 10091
subst 10084 10085 333 10090 10092
refl 9238
law 10094
subst 10083 9238 333 10093 10095
subst 10081 9238 10065 10082 10096
refl 611
law 10098
subst 10080 333 10065 10097 10099
subst 10026 10066 10033 10079 10100
subst 10026 10033 10034 10064 10101
subst 10032 208 5 9409 10102
subst 10026 150 17 10031 10103
mp 2222 10024 10104
intro 10105
mp 10023 1117 10106
intro 10107
gen 10108
mp 211 10019 10109
intro 10110
dne 10111
mp 2225 1117 10112
intro 10113
= 127 128
subst 10115 0 1 2518 2524
subst 2510 25 5 1117 10116
mp 37 1117 10117
intro 10118
dne 10119
mp 2225 1117 10120
intro 10121
mp 207 10114 10122
intro 10123
dne 10124
mp 2225 1117 10125
intro 10126
gen 10127
mp 122 1117 10128
intro 10129
dne 10130
intro 10131
intro 10132
gen 10133
gen 10134
mp 226 10018 10135
intro 10136
imp 201 89
= 8 183
imp 10139 89
all 10140
imp 10141 89
imp 10138 10142
all 10143
imp 221 10144
all 10145
imp 112 89
imp 10147 313
all 10148
ind 221
mp 112 1117 7671
intro 10151
dne 10152
intro 10153
gen 10154
mp 10149 10150 10155
= 25 333
imp 10157 89
all 10158
imp 10159 89
= 8 589
imp 10161 89
all 10162
imp 10163 89
spec 190 1 1117
spec 189 17 10165
imp 2143 89
imp 10167 7087
spec 10168 1 1117
imp 2143 7045
spec 190 17 1117
spec 10170 1 10171
mp 136 10172 1117
subst 2157 208 5 9409 10173
mp 2225 1117 10174
intro 10175
mp 2288 10169 10176
mp 2108 10166 10177
subst 10164 208 5 9409 10178
mp 10160 1117 10179
intro 10180
gen 10181
mp 211 10019 10182
intro 10183
dne 10184
mp 10142 1117 10185
intro 10186
= 8 333
imp 10188 89
all 10189
imp 10190 89
spec 112 6 1117
subst 10191 0 1 2518 10192
mp 10142 1117 10193
intro 10194
mp 207 10187 10195
intro 10196
dne 10197
intro 10198
gen 10199
intro 10200
gen 10201
mp 10146 10156 10202
mp 222 10137 10203
intro 10204
= 208 0
imp 10206 89
= 6 208
imp 10208 89
all 10209
imp 10210 89
imp 10207 10211
imp 213 10212
all 10213
imp 7718 89
= 0 208
imp 10216 89
all 10217
imp 10218 89
imp 10215 10219
ind 213
mp 7718 1117 1160
intro 10222
dne 10223
intro 10224
mp 10220 10221 10225
= 208 208
spec 10209 1 1117
refl 208
law 10229
mp 10227 10228 10230
intro 10231
intro 10232
intro 10233
gen 10234
mp 10214 10226 10235
mp 214 10205 10236
intro 10237
mp 201 10001 1117
spec 125 1 1117
spec 124 5 10240
mp 1889 10241 2002
mp 219 10239 10242
mp 2252 2253 10243
intro 10244
intro 10245
gen 10246
gen 10247
mp 205 10238 10248
intro 10249
nz 1
law 10251
+ 5 208
= 10253 2637
+ 1 6
= 10255 4358
= 6 0
imp 10256 10257
+ 1 183
= 10259 13
= 183 5
imp 10260 10261
all 10262
spec 46 208 1117
spec 10263 0 10264
spec 10258 5 10265
+ 17 6
= 10267 1
+ 183 5
= 10269 1
subst 10270 5 2637 2643 1117
+ 51 13
= 1 10269
+ 51 17
+ 10274 5
= 10275 1
+ 51 18
= 10277 231
refl 10073
law 10279
subst 10278 8 13 8879 10280
+ 10274 1
+ 51 25
= 10282 10283
spec 10075 5 10076
spec 10284 1 10285
subst 10276 10073 10272 10281 10286
= 10269 13
refl 7
law 10289
subst 10288 6 4182 9286 10290
subst 10270 10072 10272 10287 10291
subst 10273 7 10272 10292 10290
+ 5 231
+ 17 4182
= 10295 1
+ 17 231
= 10297 10283
spec 4208 51 4209
spec 10298 1 10299
subst 10296 10073 10272 10281 10300
= 10267 25
refl 10253
law 10303
subst 10302 208 231 4373 10304
subst 10268 10294 10272 10301 10305
subst 10268 10272 7 10293 10306
subst 10268 7 2637 10271 10307
mp 10254 10266 10308
mp 10206 10252 10309
mp 89 1117 10310
intro 10311
gen 10312
mp 194 1117 10313
intro 10314
dne 10315
intro 10316
gen 10317
mp 197 10250 10318
intro 10319
spec 7076 1 1117
+ 333 5
= 10322 208
subst 396 5 25 2496 2001
= 10322 1
+ 51 42
s 25
s 150
= 1 10328
= 10328 1
+ 42 51
+ 875 51
= 10332 1
+ 1 10274
= 10294 10073
spec 34 1 1117
spec 33 51 10336
spec 10335 17 10337
+ 1 9215
+ 5 9238
= 10340 8
spec 2168 51 2169
refl 10339
law 10343
subst 10341 9215 10274 10342 10344
= 2254 4206
spec 23 1 1117
spec 22 17 10347
spec 10346 51 10348
subst 10333 10339 10334 10345 10349
subst 10333 10334 10326 10338 10350
s 42
= 1 10332
+ 42 0
s 10354
+ 875 0
s 10356
= 10357 208
add0 42
law 10359
refl 10355
law 10361
subst 10358 10354 42 10360 10362
addS 42 0
law 10364
subst 10333 10355 10352 10363 10365
refl 10331
law 10367
subst 10353 10331 10352 10366 10368
= 10328 208
refl 10327
law 10371
subst 10370 25 42 2170 10372
subst 10330 10352 10331 10369 10373
subst 10330 10331 10326 10351 10374
subst 10329 10327 10326 10375 10372
+ 10065 5
= 10377 1
+ 51 150
= 10379 231
refl 10283
law 10381
subst 10380 25 42 2170 10382
= 10066 10041
spec 10075 17 10076
spec 10384 1 10385
subst 10378 10283 10326 10383 10386
= 10322 13
= 333 1
= 1 9238
= 9238 1
= 10085 208
refl 9275
law 10393
subst 10392 2021 17 2023 10394
addS 17 0
law 10396
subst 10391 9275 183 10395 10397
refl 9215
law 10399
subst 10390 9215 183 10398 10400
subst 10389 9215 10274 10342 10401
refl 184
law 10403
subst 10388 183 10274 10402 10404
subst 10325 10282 10326 10387 10405
subst 10325 10326 10327 10376 10406
subst 10323 25 5 10324 10407
mp 185 10321 10408
intro 10409
mp 7078 1117 10410
intro 10411
gen 10412
mp 122 1117 10413
intro 10414
dne 10415
intro 10416
gen 10417
gen 10418
mp 191 10320 10419
intro 10420
spec 145 1 1117
+ 128 5
= 10423 18
= 2778 128
= 2387 127
imp 10425 10426
= 2399 8
= 2398 5
imp 10428 10429
all 10430
spec 40 128 1117
spec 10431 17 10432
spec 10427 5 10433
+ 2387 17
= 10435 1
+ 1 875
+ 148 5
= 1 10438
= 10438 1
+ 827 5
= 10441 1
+ 5 2167
spec 4208 1 4209
spec 32 127 10444
+ 17 2387
= 10446 25
refl 4206
law 10448
subst 10447 128 2167 10044 10449
+ 17 143
= 2263 10451
spec 4260 127 4261
spec 10452 1 10453
subst 10442 4206 10443 10450 10454
subst 10442 10443 10437 10445 10455
= 10438 13
refl 174
law 10458
subst 10457 150 875 6201 10459
subst 10440 2254 10437 10456 10460
subst 10439 174 10437 10461 10459
+ 2167 5
+ 2113 17
= 10464 1
+ 1 150
+ 5 148
= 10467 8
refl 10466
law 10469
subst 10468 150 875 6201 10470
+ 2113 1
= 10472 2758
spec 22 127 10347
spec 10473 5 10474
subst 10465 10466 10437 10471 10475
= 10435 42
refl 10423
law 10478
subst 10477 128 2167 10044 10479
subst 10436 10463 10437 10476 10480
subst 10436 10437 174 10462 10481
subst 10436 174 18 1117 10482
mp 10424 10434 10483
mp 129 10422 10484
intro 10485
mp 147 1117 10486
intro 10487
gen 10488
mp 177 1117 10489
intro 10490
dne 10491
intro 10492
gen 10493
gen 10494
gen 10495
mp 182 10421 10496
intro 10497
+ 706 1
= 10499 161
imp 10500 89
all 10501
imp 10502 89
+ 1262 1
= 10504 706
imp 10505 89
all 10506
imp 10507 89
+ 3550 495
+ 706 10509
= 10510 161
spec 10506 10509 1117
+ 772 64
+ 1262 10513
= 10514 3362
= 1 2413
refl 2400
law 10517
subst 10516 2400 142 1117 10518
subst 1335 142 2400 10519 7207
* 2413 5
+ 772 10521
+ 1262 10522
* 2413 1
= 10523 10524
= 1 2387
refl 128
law 10527
subst 10526 128 17 1117 10528
subst 371 17 128 10529 4958
= 10523 1
+ 3550 3718
+ 2742 10532
+ 64 10533
* 2400 128
* 2413 2387
= 1 10536
= 10536 1
* 2120 2167
+ 17 699
* 10540 2113
= 10541 1
+ 64 3550
+ 2742 3718
+ 10543 10544
+ 3058 772
+ 2748 3797
+ 10546 10547
= 10548 1
+ 3550 10544
+ 64 10550
+ 772 10547
+ 3058 10552
= 10553 4127
+ 772 2753
+ 772 1
+ 2748 10556
= 10555 10557
+ 3718 8
+ 5 3719
= 10559 10560
all 10561
spec 34 3550 1117
spec 10562 2742 10563
spec 10558 3718 10564
refl 10551
law 10566
subst 10554 10550 10533 10565 10567
+ 10546 1
+ 3058 10556
= 10569 10570
spec 4454 3550 4455
spec 10571 10544 10572
subst 10549 10551 10534 10568 10573
* 5 2167
* 273 2167
+ 10575 10576
* 17 2113
* 699 2113
+ 10578 10579
= 10580 1
+ 10543 10576
+ 10546 10579
= 10583 10569
= 10579 1
+ 462 706
+ 731 1262
= 10587 1
+ 2742 706
+ 2748 1262
= 10590 2753
refl 10589
law 10592
subst 10591 706 3718 6048 10593
+ 1 1262
= 10587 10595
refl 10586
law 10597
subst 10596 462 2742 2790 10598
subst 10588 10589 10544 10594 10599
* 699 8
+ 731 959
= 10601 10602
spec 9167 1 9168
spec 10603 127 10604
subst 10585 10586 10544 10600 10605
refl 10582
law 10607
subst 10584 10576 10544 10606 10608
+ 1 10579
= 10580 10610
= 10578 1
+ 59 3550
+ 69 772
+ 1 772
= 10614 10615
= 70 3548
spec 66 5 1117
spec 10617 1 10618
refl 10613
law 10620
subst 10616 59 64 10619 10621
* 127 8
+ 163 377
= 10623 10624
all 10625
spec 74 5 1117
spec 10626 1 10627
spec 72 127 10628
subst 10612 10613 10543 10622 10629
refl 10577
law 10631
subst 10611 10575 10543 10630 10632
subst 10581 10582 10545 10609 10633
* 10540 1
+ 70 959
= 10635 10636
* 150 1
+ 377 59
= 10638 10639
all 10640
spec 80 5 1117
spec 10641 273 10642
spec 10637 2167 10643
subst 10542 10577 10545 10634 10644
subst 10542 10545 10534 10574 10645
* 2120 128
* 10540 2387
= 10648 10635
refl 10647
law 10650
subst 10649 128 2167 10044 10651
* 1 2387
= 10536 10653
spec 4143 5 4144
refl 10535
law 10656
subst 10654 2400 2120 10655 10657
subst 10538 10647 10539 10652 10658
subst 10538 10539 10534 10646 10659
subst 10537 10535 10534 10660 10657
+ 2742 3550
+ 64 10662
+ 3718 10663
+ 2748 772
+ 3058 10665
+ 3797 10666
= 10667 1
+ 3718 10662
+ 64 10669
+ 3797 10665
+ 3058 10671
= 10672 4127
= 10671 1
+ 3718 3550
+ 2742 10675
+ 3797 772
+ 2748 10677
= 10678 2753
+ 3797 1
+ 1 3797
= 10680 10681
spec 15 3718 1117
spec 10682 3550 10683
refl 10676
law 10685
subst 10679 10675 10532 10684 10686
+ 3797 2753
+ 2748 10680
= 10688 10689
* 273 693
+ 10691 8
+ 10691 1
+ 5 10693
= 10692 10694
all 10695
spec 34 3718 1117
spec 10696 2742 10697
spec 10690 3550 10698
subst 10674 10676 10533 10687 10699
refl 10670
law 10701
subst 10673 10669 10533 10700 10702
+ 3797 4127
+ 3058 10680
= 10704 10705
spec 10696 64 10697
spec 10706 10662 10707
subst 10668 10670 10534 10703 10708
* 2400 1
+ 3550 10710
+ 3718 10711
+ 3797 10522
= 10713 10680
= 10522 1
+ 64 2742
+ 3550 10716
+ 3058 2748
+ 772 10718
= 10719 1
+ 3550 2742
+ 64 10721
+ 772 2748
+ 3058 10723
= 10724 4127
= 10556 10615
spec 15 3550 1117
spec 10726 2742 10727
refl 10722
law 10729
subst 10725 10721 10662 10728 10730
+ 772 4127
= 10732 10570
spec 10562 64 10563
spec 10733 2742 10734
subst 10720 10722 10663 10731 10735
= 10522 10556
= 10521 1
* 2120 1
* 10540 5
= 10740 1
+ 59 462
+ 69 731
= 10743 1
+ 64 462
+ 3058 731
= 10746 4127
refl 10745
law 10748
subst 10747 462 2742 2790 10749
= 10743 9136
refl 10742
law 10752
subst 10751 59 64 10619 10753
subst 10744 10745 10716 10750 10754
spec 10637 1 10643
subst 10741 10742 10716 10755 10756
= 10521 64
refl 10710
law 10759
subst 10758 2400 2120 10655 10760
subst 10738 10739 10716 10757 10761
refl 10711
law 10763
subst 10737 10710 10716 10762 10764
subst 10715 10717 10663 10736 10765
refl 10712
law 10767
subst 10714 10711 10663 10766 10768
+ 1 10522
= 10523 10770
+ 706 10711
refl 10772
law 10773
subst 10771 706 3718 6048 10774
subst 10531 10712 10664 10769 10775
subst 10531 10664 10534 10709 10776
subst 10531 10534 10535 10661 10777
subst 10525 128 17 10530 10778
subst 10515 2400 142 10520 10779
mp 10511 10512 10780
intro 10781
mp 10508 1117 10782
intro 10783
gen 10784
mp 131 1117 10785
intro 10786
dne 10787
mp 10503 1117 10788
intro 10789
gen 10790
mp 146 1117 10791
intro 10792
dne 10793
intro 10794
intro 10795
gen 10796
gen 10797
gen 10798
gen 10799
mp 173 10498 10800
intro 10801
+ 273 127
+ 10803 1
= 10804 148
imp 10805 89
all 10806
imp 10807 89
+ 699 142
+ 10809 1
= 10810 10803
imp 10811 89
all 10812
imp 10813 89
+ 10803 8
= 10815 148
spec 10812 8 1117
+ 10809 18
= 10818 2167
= 10818 2414
= 10818 1
+ 5 2707
+ 1 10822
+ 2400 128
+ 2413 2387
= 1 10825
= 10825 1
+ 2120 2167
+ 10540 2113
= 10829 1
+ 1 2707
+ 5 10831
spec 32 2707 10444
+ 273 2167
+ 5 10834
+ 699 2113
+ 17 10836
= 10837 25
= 10836 1
+ 1 10803
+ 5 10809
= 10841 8
spec 4143 127 4144
refl 10840
law 10844
subst 10842 10803 2707 10843 10845
spec 4156 1 4157
spec 8442 127 10847
subst 10839 10840 10831 10846 10848
refl 10835
law 10850
subst 10838 10834 10831 10849 10851
+ 10540 1
= 10853 4150
spec 4260 273 4261
spec 10854 2167 10855
subst 10830 10835 10832 10852 10856
subst 10830 10832 10823 10833 10857
+ 2120 128
+ 10540 2387
= 10860 10853
refl 10859
law 10862
subst 10861 128 2167 10044 10863
+ 1 2387
= 10825 10865
refl 10824
law 10867
subst 10866 2400 2120 10655 10868
subst 10827 10859 10828 10864 10869
subst 10827 10828 10823 10858 10870
subst 10826 10824 10823 10871 10868
+ 2707 13
+ 2717 2221
= 10874 1
+ 1 2120
+ 127 10876
+ 5 10540
+ 142 10878
= 10879 1
+ 127 2120
+ 1 10881
+ 142 10540
+ 5 10883
= 10884 8
+ 142 25
= 10886 10451
spec 10054 5 10055
spec 10887 273 10888
refl 10882
law 10890
subst 10885 10881 10822 10889 10891
spec 10054 1 10055
spec 2759 2120 10893
subst 10880 10882 10823 10892 10894
+ 273 13
+ 127 10896
+ 699 2221
+ 142 10898
= 10899 143
= 10898 1
+ 1 2400
+ 5 2413
= 10903 8
refl 10902
law 10905
subst 10904 2400 2120 10655 10906
spec 8442 5 10847
subst 10901 10902 10876 10907 10908
refl 10897
law 10910
subst 10900 10896 10876 10909 10911
+ 2717 1
+ 142 2408
= 10913 10914
= 8918 10051
all 10916
spec 23 127 1117
spec 10917 273 10918
spec 10915 13 10919
subst 10875 10897 10877 10912 10920
subst 10875 10877 10823 10895 10921
+ 2707 8
+ 2717 18
= 10924 10913
refl 10923
law 10926
subst 10925 8 13 8879 10927
+ 1 18
= 10818 10929
refl 10815
law 10931
subst 10930 10803 2707 10843 10932
subst 10821 10923 10873 10928 10933
subst 10821 10873 10823 10922 10934
subst 10821 10823 10824 10872 10935
subst 10820 128 17 10530 10936
subst 10819 2400 142 10520 10937
mp 10816 10817 10938
intro 10939
mp 10814 1117 10940
intro 10941
gen 10942
mp 131 1117 10943
intro 10944
dne 10945
mp 10808 1117 10946
intro 10947
gen 10948
mp 146 1117 10949
intro 10950
dne 10951
intro 10952
intro 10953
gen 10954
gen 10955
gen 10956
gen 10957
mp 160 10802 10958
intro 10959
= 2757 17
spec 7063 8 1117
+ 273 18
= 10963 1
= 10963 13
= 1 2398
refl 2387
law 10967
subst 10966 2387 127 1117 10968
refl 127
law 10970
subst 1189 127 2387 10969 10971
+ 1 2113
+ 2398 5
= 1 10974
= 10974 1
+ 2275 5
= 10977 1
+ 5 2769
spec 32 142 10444
+ 17 2400
= 10981 25
spec 2828 1 2829
refl 2758
law 10984
subst 10982 143 2769 10983 10985
+ 17 2382
= 2276 10987
spec 4260 142 4261
spec 10988 1 10989
subst 10978 2758 10979 10986 10990
subst 10978 10979 10973 10980 10991
= 10974 13
spec 2828 5 2829
refl 2778
law 10995
subst 10993 2387 2113 10994 10996
subst 10976 10472 10973 10992 10997
subst 10975 2778 10973 10998 10996
+ 142 13
+ 273 2221
= 11001 1
+ 5 2398
= 11003 8
refl 10865
law 11005
subst 11004 2387 2113 10994 11006
spec 8443 1 8444
spec 10053 5 11008
subst 11002 10865 10973 11007 11009
= 10963 2382
refl 2757
law 11012
subst 11011 8 13 8879 11013
subst 10964 11000 10973 11010 11014
subst 10964 10973 2778 10999 11015
subst 10965 2387 127 10972 11016
subst 10964 128 17 10530 11017
mp 10961 10962 11018
intro 11019
mp 7065 1117 11020
intro 11021
gen 11022
mp 131 1117 11023
intro 11024
dne 11025
mp 2318 1117 11026
intro 11027
gen 11028
mp 131 1117 11029
intro 11030
dne 11031
intro 11032
intro 11033
gen 11034
gen 11035
gen 11036
mp 141 10960 11037
intro 11038
= 2637 1
spec 121 0 1117
= 2021 1
subst 11042 5 1 1117 2640
mp 11040 11041 11043
intro 11044
intro 11045
gen 11046
gen 11047
mp 126 11039 11048
intro 11049
= 4352 208
spec 115 51 1117
= 1 6
subst 11053 208 231 4373 10230
subst 4357 231 208 11054 4354
mp 11051 11052 11055
intro 11056
gen 11057
mp 118 11050 11058
intro 11059
spec 110 1 1117
mp 3 11061 6772
intro 11062
gen 11063
mp 113 11060 11064
intro 11065
= 4358 1
spec 105 0 1117
mp 11067 11068 4363
intro 11069
gen 11070
mp 108 11066 11071
intro 11072
* 1 0
= 11074 0
spec 100 0 1117
mul0 1
law 11077
mp 11075 11076 11078
intro 11079
gen 11080
mp 103 11073 11081
intro 11082
spec 95 1 1117
spec 56 1 1117
mp 56 11084 11085
intro 11086
gen 11087
mp 98 11083 11088
intro 11089
spec 90 51 1117
spec 53 1 1117
mp 53 11091 11092
intro 11093
gen 11094
mp 93 11090 11095
intro 11096
* 69 208
* 5 208
* 17 11099
= 11098 11100
imp 84 11101
all 11102
* 59 0
* 5 11074
= 11104 11105
ind 84
* 69 0
= 11108 1
= 2083 70
= 1 2091
refl 11074
law 11112
subst 11111 11074 0 11078 11113
refl 2091
law 11115
subst 11110 0 11074 11114 11116
= 1 2083
subst 11118 2091 0 4980 11116
subst 1151 2091 11105 11117 11119
mul0 59
law 11121
subst 11109 0 11105 11120 11122
mp 11106 11107 11123
* 558 6
= 11125 1
+ 82 69
* 558 5
+ 11128 558
= 11129 1
+ 83 69
* 127 69
+ 11132 558
= 11133 1
+ 59 5
* 17 11135
+ 69 17
* 127 11137
= 11138 377
* 17 6
= 1 11140
mulS 5 1
law 11142
refl 11099
law 11144
subst 11141 11099 11135 11143 11145
refl 11136
law 11147
subst 11139 11135 11099 11146 11148
= 1 11138
* 127 356
+ 11132 377
= 11151 11152
spec 3866 59 3867
spec 11153 5 11154
subst 11150 11136 11131 11155 11148
subst 11134 11136 11100 11149 11156
+ 1 558
= 11129 11158
refl 11127
law 11160
subst 11159 82 83 1117 11161
subst 11130 11131 11100 11157 11162
mulS 69 1
law 11164
subst 11126 11127 11100 11163 11165
intro 11166
gen 11167
mp 11103 11124 11168
gen 11169
gen 11170
mp 87 11097 11171
intro 11172
* 848 5
= 11174 1
* 1 18
* 5 848
= 11177 1
+ 3548 64
+ 3550 3058
= 11180 1
+ 70 64
+ 163 3058
= 11183 6531
spec 66 1 1117
spec 65 5 11185
refl 11182
law 11187
subst 11184 64 59 11186 11188
= 11180 4542
spec 65 17 11185
refl 11179
law 11192
subst 11190 3548 70 11191 11193
subst 11181 11182 77 11189 11194
* 5 128
+ 3550 59
= 11196 11197
spec 73 17 4279
spec 11198 5 11199
subst 11178 11179 77 11195 11200
* 848 1
* 1 848
= 11202 11203
spec 66 18 1117
spec 11204 1 11205
subst 11175 11176 77 11201 11206
gen 11207
gen 11208
gen 11209
mp 81 11173 11210
intro 11211
* 17 10253
* 17 208
+ 69 11214
= 11213 11215
imp 72 11216
all 11217
* 5 4358
+ 59 2091
= 11219 11220
ind 72
* 17 2637
= 11223 1
= 69 1
+ 59 0
+ 69 0
= 11227 356
refl 11226
law 11229
subst 11228 0 2091 11119 11230
= 1 11227
add0 59
law 11233
subst 11232 11226 59 11234 11230
subst 11225 11226 11220 11231 11235
= 11223 70
refl 11219
law 11238
subst 11237 4358 1 4363 11239
subst 11224 59 11220 11236 11240
mp 11221 11222 11241
* 127 10267
= 11243 1
* 17 9
s 18
* 127 11246
= 11247 1
+ 68 17
* 127 18
+ 11250 127
= 11251 1
+ 71 17
+ 558 163
+ 11254 127
= 11255 1
+ 70 17
+ 69 11257
+ 163 127
+ 558 11259
= 11260 559
* 127 6
= 1 11262
mulS 17 1
law 11264
refl 11214
law 11266
subst 11263 11214 11257 11265 11267
refl 11258
law 11269
subst 11261 11257 11214 11268 11270
+ 11254 1
+ 558 6531
= 11272 11273
+ 6827 1
+ 616 8
= 11275 11276
all 11277
spec 23 69 1117
spec 11278 70 11279
spec 11274 17 11280
subst 11256 11258 11215 11271 11281
= 11251 2167
refl 11249
law 11284
subst 11283 68 71 1117 11285
subst 11252 11253 11215 11282 11286
mulS 17 8
law 11288
subst 11248 11249 11215 11287 11289
= 11243 377
addS 5 1
law 11292
refl 11213
law 11294
subst 11291 10253 9 11293 11295
subst 11244 11245 11215 11290 11296
intro 11297
gen 11298
mp 11218 11242 11299
gen 11300
gen 11301
mp 75 11212 11302
intro 11303
= 11099 4490
imp 65 11305
all 11306
= 11074 48
ind 65
= 2091 1
subst 9859 48 0 2025 9861
subst 11310 0 48 11311 11078
mp 11308 11309 11312
= 11140 1
= 11137 1
= 1 4096
spec 62 1 1117
spec 61 5 11317
subst 11316 4490 4516 11318 4552
= 11137 42
refl 11135
law 11321
subst 11320 59 64 1117 11322
subst 11315 4516 4490 11319 11323
subst 11314 11135 4490 11324 11143
intro 11325
gen 11326
mp 11307 11313 11327
gen 11328
mp 67 11304 11329
intro 11330
* 6 208
+ 11099 208
= 11332 11333
imp 61 11334
all 11335
+ 11074 0
= 9547 11337
ind 61
= 9551 1
+ 2091 0
= 1 11341
add0 11074
law 11343
refl 11337
law 11345
subst 11342 11337 11074 11344 11346
subst 1151 11074 11337 11347 11114
subst 11340 0 11337 11348 9555
mp 11338 11339 11349
* 183 6
= 11351 1
+ 7095 183
= 11353 1
+ 60 6
+ 69 5
+ 11356 183
= 11357 1
+ 60 5
s 11359
+ 11356 17
s 11361
= 11362 1
+ 11135 1
s 11364
+ 11137 5
s 11366
= 11367 1
+ 11135 208
+ 11137 6
= 11370 10255
refl 11369
law 11372
subst 11371 11135 11099 11146 11373
= 1 11370
addS 11135 1
law 11376
subst 11375 11369 11365 11377 11373
subst 11368 11369 11333 11374 11378
= 11362 208
+ 11356 1
+ 356 5
= 11381 11382
+ 6763 1
+ 559 5
= 11384 11385
all 11386
spec 29 59 1117
spec 11387 1 11388
spec 11383 5 11389
refl 11360
law 11391
subst 11380 11359 11364 11390 11392
subst 11363 11365 11333 11379 11393
addS 60 5
law 11395
subst 11358 11360 11333 11394 11396
= 11353 10259
subst 11398 58 60 1117 9682
subst 11354 11355 11333 11397 11399
mulS 6 1
law 11401
subst 11352 9680 11333 11400 11402
intro 11403
gen 11404
mp 11336 11350 11405
gen 11406
mp 63 11331 11407
intro 11408
* 51 208
= 11410 208
imp 56 11411
all 11412
* 51 0
= 11414 0
ind 56
mul0 51
law 11417
mp 11415 11416 11418
* 51 6
= 11420 1
+ 55 51
+ 4288 51
= 11423 1
+ 55 0
s 11425
+ 4288 0
s 11427
= 11428 1
s 55
s 4288
= 11431 208
refl 11430
law 11433
subst 11432 55 1 1117 11434
= 11428 208
add0 55
law 11437
refl 11426
law 11439
subst 11436 11425 55 11438 11440
subst 11429 11430 208 11435 11441
addS 55 0
law 11443
subst 11424 11426 208 11442 11444
mulS 51 1
law 11446
subst 11421 11422 208 11445 11447
intro 11448
gen 11449
mp 11413 11419 11450
mp 57 11409 11451
intro 11452
= 4871 1
+ 11074 1
+ 2091 5
= 11456 1
= 11456 13
refl 11455
law 11459
subst 11458 11074 0 11078 11460
subst 11457 2 1 6772 11461
mulS 1 0
law 11463
subst 11454 11455 1 11462 11464
gen 11465
mp 54 11453 11466
intro 11467
* 0 208
= 11469 0
imp 49 11470
all 11471
* 0 0
= 11473 0
ind 49
mul0 0
law 11476
mp 11474 11475 11477
* 0 6
= 11479 1
+ 48 0
+ 905 0
= 11482 1
add0 48
law 11484
subst 11483 48 0 1117 11485
mulS 0 1
law 11487
subst 11480 11481 0 11486 11488
intro 11489
gen 11490
mp 11472 11478 11491
mp 50 11468 11492
intro 11493
= 128 25
imp 11495 1909
= 143 8
imp 11497 6842
all 11498
spec 40 17 1117
spec 11499 5 11500
spec 11496 1 11501
= 875 1
spec 14 5 4353
subst 11503 13 8 11504 1117
subst 2503 42 8 11505 2170
mp 36 11502 11506
intro 11507
gen 11508
gen 11509
gen 11510
mp 47 11494 11511
intro 11512
+ 17 208
= 11514 10253
imp 11515 37
imp 38 11516
all 11517
= 2637 4358
imp 11519 119
ind 38
subst 11042 4358 1 4363 1117
subst 632 2637 1 11522 2643
intro 11523
mp 11520 11521 11524
= 10327 9
inj 25 8
law 11527
+ 127 6
= 11529 1
subst 11530 10253 9 11293 1117
= 1 11529
addS 17 1
law 11533
refl 11514
law 11535
subst 11532 11514 10327 11534 11536
subst 10330 11514 9 11531 11537
mp 11526 11528 11538
mp 36 1117 11539
intro 11540
intro 11541
gen 11542
mp 11518 11525 11543
gen 11544
gen 11545
mp 41 11513 11546
intro 11547
+ 127 18
= 11549 1
+ 848 5
= 11551 1
+ 2221 1
+ 17 128
= 865 11554
spec 4260 17 4261
spec 11555 1 11556
= 11551 13
refl 19
law 11559
subst 11558 18 2221 2235 11560
subst 11552 11553 31 11557 11561
= 1 11551
+ 848 1
+ 127 25
= 11564 11565
spec 2780 5 2781
spec 11566 1 11567
subst 11563 19 20 11568 11560
subst 11550 19 31 11562 11569
gen 11570
gen 11571
gen 11572
mp 35 11548 11573
intro 11574
+ 17 13
+ 150 17
= 1 11577
spec 2780 1 2781
spec 4259 5 11579
refl 26
law 11581
subst 11578 26 11576 11580 11582
= 11549 128
refl 20
law 11585
subst 11584 8 13 8879 11586
subst 11550 11576 26 11583 11587
subst 11552 20 26 11588 11568
gen 11589
gen 11590
gen 11591
mp 30 11575 11592
intro 11593
+ 18 208
+ 17 10253
= 11595 11596
imp 21 11597
all 11598
+ 8 0
+ 5 4358
= 11600 11601
ind 21
+ 18 0
= 11604 1
= 18 25
= 1 2637
refl 4358
law 11608
subst 11607 4358 1 4363 11609
subst 11606 1 4358 11610 2645
add0 8
law 11612
subst 11605 8 11601 11611 11613
mp 11602 11603 11614
+ 848 6
= 11616 1
s 19
s 11551
= 11619 1
s 20
s 11549
= 11622 1
+ 17 9
+ 127 11246
= 11625 128
= 1 10267
subst 11627 10253 9 11293 10304
refl 11624
law 11629
subst 11626 9 10253 11628 11630
= 1 11625
addS 17 8
law 11633
subst 11632 11624 11621 11634 11630
subst 11623 11624 11596 11631 11635
= 11619 208
refl 11618
law 11638
subst 11637 19 20 1117 11639
subst 11620 11621 11596 11636 11640
addS 18 1
law 11642
subst 11617 11618 11596 11641 11643
intro 11644
gen 11645
mp 11599 11615 11646
gen 11647
gen 11648
mp 24 11594 11649
intro 11650
+ 208 5
= 10253 11652
imp 14 11653
all 11654
= 4358 2
ind 14
= 1 4969
refl 2
law 11659
subst 11658 2 1 6772 11660
subst 11040 1 2 11661 4363
mp 11656 11657 11662
= 11246 1
s 13
+ 6 17
= 1 11666
spec 11 1 1117
spec 10 5 11668
refl 11652
law 11670
subst 11667 11652 11665 11669 11671
= 11246 208
refl 9
law 11674
subst 11673 8 13 1117 11675
subst 11664 11665 11652 11672 11676
subst 10268 9 11652 11677 11293
intro 11678
gen 11679
mp 11655 11663 11680
gen 11681
mp 16 11651 11682
intro 11683
+ 6 208
s 10253
= 11685 11686
imp 10 11687
all 11688
+ 208 0
= 11690 4359
ind 10
+ 6 0
= 11693 1
subst 10208 1 4358 11610 10230
add0 208
law 11696
subst 11694 208 4359 11695 11697
mp 11691 11692 11698
+ 183 6
= 11700 1
s 7
s 10269
= 11703 1
s 9
s 11246
= 11706 208
refl 11705
law 11708
subst 11707 9 10253 11628 11709
= 11703 208
refl 11702
law 11712
subst 11711 7 9 1117 11713
subst 11704 11705 11686 11710 11714
addS 6 1
law 11716
subst 11701 11702 11686 11715 11717
intro 11718
gen 11719
mp 11689 11699 11720
gen 11721
mp 12 11684 11722
intro 11723
+ 0 208
= 11725 208
imp 3 11726
all 11727
= 4973 0
ind 3
mp 11729 11730 4975
+ 0 6
= 11732 1
s 2
s 4969
= 11735 208
refl 11734
law 11737
subst 11736 2 1 1117 11738
addS 0 1
law 11740
subst 11733 11734 208 11739 11741
intro 11742
gen 11743
mp 11728 11731 11744
mp 4 11724 11745"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n0 = 0) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → (n4 = (n1 * n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n4) = (n1 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5))))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))) → (((n0 = 0) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (n4 = (n1 * n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n4) = (n1 * n3)))))) → ((((n0 = 0) → (n5 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n2))))) → (n4 = n5)))))))))))) :=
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
