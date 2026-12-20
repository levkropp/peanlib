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
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
s 15
+ 20 1
= 21 3
imp 22 5
all 23
imp 24 5
s 0
+ 26 1
= 27 9
imp 28 5
all 29
imp 30 5
= 9 14
* 3 0
= 1 33
imp 32 34
+ 15 1
v n4
= 36 37
imp 38 5
all 39
imp 40 5
= 27 37
imp 42 5
all 43
imp 44 5
* 37 1
+ 46 0
* 9 3
= 47 48
imp 49 5
all 50
imp 51 5
imp 52 5
imp 45 53
imp 54 5
imp 41 55
imp 56 5
imp 35 57
imp 58 5
imp 59 16
all 60
imp 61 5
imp 31 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 25 67
imp 19 68
all 69
all 70"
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
+ 142 69
+ 127 70
= 895 896
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 395 371
= 406 142
imp 905 89
all 906
imp 907 89
imp 908 89
imp 405 909
imp 910 89
imp 401 911
imp 912 89
imp 904 913
imp 914 89
imp 915 396
all 916
imp 201 917
imp 903 918
all 919
all 920
all 921
+ 558 493
+ 51 495
= 923 924
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
imp 355 932
imp 933 89
imp 934 89
all 935
= 55 51
imp 937 89
all 938
imp 939 89
= 55 17
imp 941 89
all 942
imp 943 89
= 59 51
imp 945 89
all 946
imp 947 89
imp 285 948
imp 260 949
all 950
imp 951 89
imp 944 952
imp 953 89
imp 954 89
imp 97 955
imp 956 89
= 55 127
imp 958 89
all 959
imp 960 89
imp 281 948
imp 285 962
all 963
imp 964 89
imp 961 965
imp 966 89
imp 967 89
imp 944 968
imp 969 89
= 788 463
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
imp 557 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 376 983
imp 97 984
imp 970 985
imp 277 285
imp 281 987
all 988
imp 989 89
imp 268 990
imp 991 89
imp 992 89
imp 272 993
imp 994 89
= 231 142
imp 996 89
all 997
imp 998 89
+ 729 731
* 699 1
+ 127 1001
= 1000 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 625 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 999 1015
imp 246 1016
imp 995 1017
all 1018
hyp
spec 822 1 1020
spec 821 5 1021
spec 1019 51 1022
spec 986 51 1023
spec 97 1 1020
mp 97 1020 1025
spec 97 5 1020
mp 944 1020 1027
= 1 51
spec 825 1 1020
spec 824 51 1030
imp 281 1029
imp 285 1032
spec 1033 1 1020
mp 260 1034 1020
mp 285 1035 1020
mp 1029 1031 1036
intro 1037
intro 1038
gen 1039
mp 951 1028 1040
intro 1041
mp 954 1026 1042
intro 1043
mp 957 1024 1044
spec 97 51 1020
mp 940 1045 1046
s 51
+ 1048 1
= 1049 17
imp 1050 89
all 1051
imp 1052 89
= 231 1048
imp 1054 89
all 1055
imp 1056 89
= 1049 5
imp 1058 89
all 1059
imp 1060 89
imp 1061 235
imp 1057 1062
imp 123 235
imp 401 1064
all 1065
spec 140 51 1020
spec 1066 1048 1067
spec 1063 5 1068
= 2 51
imp 1070 89
all 1071
imp 1072 89
imp 112 331
spec 190 0 1020
spec 1074 51 1075
spec 112 51 1020
mp 1073 1076 1077
mp 1057 1069 1078
mp 1053 1079 1020
mp 401 1047 1080
= 142 0
= 1 163
imp 1082 1083
= 231 273
imp 1085 89
all 1086
imp 1087 89
+ 462 5
= 1089 161
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 625 1094
imp 1095 89
imp 1088 1096
imp 1097 89
imp 1084 1098
imp 1099 89
imp 1100 1029
all 1101
imp 1102 89
imp 557 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
= 127 0
= 1 69
imp 1109 1110
+ 495 5
= 1112 558
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 557 1117
imp 1118 89
imp 999 1119
imp 1120 89
imp 1111 1121
imp 1122 89
imp 1123 1029
all 1124
imp 1125 89
imp 355 1126
imp 1127 89
spec 1106 1 1020
mp 355 1020 1020
= 1049 127
imp 1131 89
all 1132
imp 1133 89
+ 616 69
+ 51 70
= 1135 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
= 1 558
imp 395 1144
= 406 616
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 405 1150
imp 1151 89
imp 401 1152
imp 1153 89
imp 1145 1154
imp 1155 89
imp 1156 1029
all 1157
imp 1061 1158
imp 1143 1159
* 273 142
+ 1161 69
= 1162 896
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
= 1 616
imp 395 1170
= 406 1161
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 405 1176
imp 1177 89
imp 401 1178
imp 1179 89
imp 1171 1180
imp 1181 89
imp 1182 396
all 1183
imp 201 1184
imp 1169 1185
all 1186
spec 921 59 1020
spec 1187 51 1188
spec 1160 17 1189
mp 931 1190 1020
mp 1134 1191 1020
mp 1125 1130 1192
intro 1193
mp 1128 1129 1194
intro 1195
intro 1196
mp 931 1020 1020
intro 1198
intro 1199
mp 933 1020 1200
intro 1201
dne 1202
mp 931 1197 1203
intro 1204
intro 1130
intro 1206
mp 933 1020 1207
intro 1208
dne 1209
mp 355 1205 1210
intro 1211
mp 934 1212 1020
mp 1108 1020 1213
intro 1214
gen 1215
mp 936 1081 1216
intro 1217
dne 1218
intro 1219
intro 1220
gen 1221
gen 1222
intro 1223
= 611 17
imp 1225 89
all 1226
imp 1227 89
= 184 142
imp 1229 89
all 1230
imp 1231 89
imp 557 119
imp 1232 1233
imp 479 1234
all 1235
spec 893 5 1020
spec 1236 1 1237
spec 891 17 1238
+ 273 163
= 1240 657
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 273 377
= 448 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
+ 699 495
= 494 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
+ 699 493
= 1264 496
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 503
imp 1263 1272
+ 142 731
= 1274 1002
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
+ 127 731
+ 17 1001
= 1282 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
= 1274 1283
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1290 1297
imp 1281 1298
all 1299
all 1300
spec 491 5 1020
spec 1301 1 1302
spec 489 127 1303
spec 1273 17 1304
= 1 142
imp 370 1306
= 378 273
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 355 1312
imp 1313 89
imp 376 1314
imp 1315 89
imp 1307 1316
imp 1317 89
= 504 1256
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1318 1325
= 1 273
imp 395 1327
= 406 699
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 405 1333
imp 1334 89
imp 401 1335
imp 1336 89
imp 1328 1337
imp 1338 89
+ 693 377
= 448 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1339 1347
all 1348
spec 667 127 1020
spec 1349 5 1350
spec 1326 1 1351
mp 915 1352 1020
mp 1255 1305 1353
mp 1247 1354 1020
mp 664 1239 1355
mp 912 1020 1020
intro 1357
intro 1358
mp 914 1020 1359
intro 1360
dne 1361
= 231 333
imp 1363 89
all 1364
imp 1365 89
= 231 589
imp 1367 89
all 1368
imp 1369 89
= 590 5
imp 1371 89
all 1372
imp 1373 89
imp 1374 235
imp 1370 1375
spec 1066 183 1067
spec 1376 5 1377
= 2 127
imp 1379 89
all 1380
imp 1381 89
spec 1074 17 1075
spec 112 17 1020
mp 1382 1383 1384
mp 1366 1378 1385
mp 1228 1386 1020
mp 401 1362 1387
mp 405 1020 1020
intro 1389
intro 1390
mp 910 1388 1391
intro 1392
dne 1393
mp 405 1356 1394
mp 1228 1395 1020
intro 1396
gen 1397
intro 1398
intro 1399
gen 1400
gen 1401
gen 1402
mp 922 1224 1403
intro 1404
= 8 127
imp 1406 89
all 1407
imp 1408 89
imp 1409 632
imp 136 1410
spec 229 5 1020
spec 1411 1 1412
+ 5 142
= 611 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 136
imp 486 1419
+ 5 273
= 184 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 123
imp 1290 1426
all 1427
spec 883 17 1020
spec 1428 5 1429
spec 1420 1 1430
mp 503 1431 1020
= 128 875
imp 1433 89
all 1434
imp 1435 89
= 611 142
imp 1437 89
all 1438
imp 1439 89
= 143 5
imp 1441 89
all 1442
imp 1443 89
= 611 5
imp 1445 89
all 1446
imp 1447 89
imp 1444 1448
imp 1440 1449
= 590 17
imp 1451 89
all 1452
imp 1453 89
imp 123 1374
imp 1454 1455
all 1456
spec 140 6 1020
spec 1457 17 1458
spec 1450 42 1459
mp 888 1460 1020
= 25 42
spec 1434 1 1020
+ 1 127
= 128 1464
spec 15 17 1020
spec 1465 1 1466
mp 1462 1463 1467
intro 1468
mp 1436 1461 1469
mp 879 1432 1470
mp 123 1413 1471
= 7 829
imp 1473 89
all 1474
imp 1475 89
= 184 1414
imp 1477 89
all 1478
imp 1479 89
imp 1480 123
imp 479 1481
spec 1428 1 1429
spec 1482 5 1483
+ 142 462
= 702 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 486 1492
+ 17 731
= 1494 1002
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1290 1501
all 1502
spec 515 17 1020
spec 1503 5 1504
spec 1493 1 1505
mp 503 1506 1020
mp 512 1484 1507
= 128 829
imp 1509 89
all 1510
imp 1511 89
imp 1444 201
imp 1232 1513
+ 5 17
imp 123 1448
imp 1228 1516
all 1517
spec 140 208 1020
spec 1518 17 1519
spec 1514 1515 1520
mp 355 1521 1020
= 18 1515
spec 1510 5 1020
spec 1465 5 1466
mp 1523 1524 1525
intro 1526
mp 1512 1522 1527
mp 1476 1508 1528
mp 219 1472 1529
intro 1530
intro 1531
intro 1532
gen 1533
gen 1534
gen 1535
mp 894 1405 1536
intro 1537
= 184 17
imp 1539 89
all 1540
imp 1541 89
spec 196 5 1020
+ 875 1
= 1544 17
imp 1545 89
all 1546
imp 1547 89
= 611 827
imp 1549 89
all 1550
imp 1551 89
+ 827 1
= 1553 5
imp 1554 89
all 1555
imp 1556 89
imp 1557 1448
imp 1552 1558
spec 1457 42 1458
spec 1559 5 1560
mp 879 1561 1020
imp 201 1557
imp 479 1563
+ 17 273
+ 1565 1
= 1566 5
imp 1567 89
all 1568
imp 1569 89
imp 201 1570
imp 1290 1571
all 1572
spec 873 17 1020
spec 1573 1 1574
spec 1564 5 1575
mp 512 1576 1507
imp 136 89
imp 1578 355
spec 587 5 1020
spec 1579 1 1580
mp 215 1581 1020
mp 405 1577 1582
mp 1548 1562 1583
mp 1542 1543 1584
intro 1585
dne 1586
intro 1587
intro 1588
gen 1589
gen 1590
gen 1591
mp 884 1538 1592
intro 1593
= 25 183
imp 1595 89
all 1596
imp 1597 89
= 128 333
imp 1599 89
all 1600
imp 1601 89
imp 1448 136
imp 1602 1603
= 143 17
imp 1605 89
all 1606
imp 1607 89
imp 123 1444
imp 1608 1609
all 1610
spec 140 5 1020
spec 1611 6 1612
spec 1604 1 1613
spec 117 5 1020
mp 1598 1614 1615
mp 201 1616 1020
+ 127 142
+ 1618 1
= 1619 17
imp 1620 89
all 1621
imp 1622 89
= 174 17
imp 1624 89
all 1625
imp 1626 89
= 1619 150
imp 1628 89
all 1629
imp 1630 89
+ 142 273
+ 1632 1
= 1633 148
imp 1634 89
all 1635
imp 1636 89
= 149 5
imp 1638 89
all 1639
imp 1640 89
= 1633 5
imp 1642 89
all 1643
imp 1644 89
imp 1641 1645
imp 1637 1646
+ 273 699
+ 1648 1
= 1649 17
imp 1650 89
all 1651
imp 1652 89
= 1649 5
imp 1654 89
all 1655
imp 1656 89
imp 123 1657
imp 1653 1658
all 1659
spec 140 829 1020
spec 1660 25 1661
spec 1647 5 1662
= 128 127
imp 1664 89
all 1665
imp 1666 89
= 143 142
imp 1668 89
all 1669
imp 1670 89
+ 273 1
= 1672 5
imp 1673 89
all 1674
imp 1675 89
+ 142 5
= 1633 1677
imp 1678 89
all 1679
imp 1680 89
imp 1676 1681
imp 1671 1682
= 1672 273
imp 1684 89
all 1685
imp 1686 89
+ 273 17
+ 1688 1
+ 273 5
= 1689 1690
imp 1691 89
all 1692
imp 1693 89
imp 123 1694
imp 1687 1695
all 1696
+ 699 1
= 1698 127
imp 1699 89
all 1700
imp 1701 89
+ 699 17
+ 1703 1
= 1704 150
imp 1705 89
all 1706
imp 1707 89
imp 123 1708
imp 1702 1709
all 1710
all 1711
spec 159 17 1020
spec 1712 17 1713
spec 1697 127 1714
spec 1683 1 1715
spec 107 17 1020
mp 1667 1716 1717
= 495 5
imp 1719 89
all 1720
imp 1721 89
= 462 5
imp 1723 89
all 1724
imp 1725 89
imp 207 1676
imp 1726 1727
spec 249 127 1020
spec 1728 1 1729
+ 148 462
= 461 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 1722
imp 1722 1738
imp 1740 89
imp 1739 1741
+ 273 731
+ 1688 1001
= 1743 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 1726
imp 1726 1751
imp 1753 89
imp 1752 1754
imp 1755 89
+ 127 709
* 693 1
+ 848 1758
= 1757 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
= 1001 5
imp 1767 89
all 1768
imp 1769 89
imp 1766 1770
imp 1770 1766
imp 1772 89
imp 1771 1773
imp 1774 89
all 1775
spec 863 127 1020
spec 1776 17 1777
spec 1756 1 1778
mp 1739 1020 1020
intro 1780
intro 1781
mp 1742 1779 1782
intro 1783
dne 1784
= 1743 1283
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 1 150
refl 25
law 1794
subst 1793 25 5 1020 1795
subst 1792 5 25 1796 1020
mp 1738 1785 1797
mp 1722 1730 1798
mp 207 1799 1020
mp 1444 1718 1800
mp 1631 1663 1801
= 150 1
imp 1803 1641
spec 125 25 1020
spec 1804 5 1805
mp 120 1806 1020
mp 1627 1802 1807
intro 1808
= 127 1
imp 1810 89
imp 1374 1811
spec 204 17 1020
spec 1812 5 1813
mp 1228 1814 1020
+ 17 0
+ 127 0
= 1817 1
= 1817 128
= 1 5
refl 1
law 1821
subst 1820 1 0 1020 1822
refl 1816
law 1824
subst 1819 0 1 1823 1825
subst 1818 25 5 1020 1826
= 1 1817
add0 17
law 1829
subst 1828 1816 17 1830 1825
subst 1810 1816 5 1827 1831
mp 37 1815 1832
intro 1833
mp 207 1809 1834
mp 1623 1020 1835
intro 1836
gen 1837
mp 122 1617 1838
intro 1839
dne 1840
intro 1841
intro 1842
gen 1843
gen 1844
gen 1845
mp 874 1594 1846
intro 1847
+ 0 495
= 504 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
+ 0 462
= 702 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 1722
spec 458 17 1020
spec 1865 1 1866
+ 848 493
+ 1817 495
= 1868 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
+ 829 460
+ 1816 462
= 1877 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 471 1857
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1885 1892
+ 827 731
+ 829 1001
= 1894 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 1281
all 1903
+ 827 709
+ 829 1758
= 1905 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
+ 142 709
+ 127 1758
= 1914 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1913 1922
all 1923
all 1924
spec 841 17 1020
spec 1925 1 1926
spec 1904 0 1927
spec 1893 5 1928
+ 142 127
+ 1930 460
= 1931 472
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
+ 5 0
= 1 1816
add0 5
law 1941
refl 1939
law 1943
subst 1940 1939 5 1942 1944
refl 8
law 1946
spec 1493 8 1505
mp 856 1948 1020
subst 1492 8 8 1947 1949
subst 1938 5 1939 1945 1950
mp 1876 1929 1951
mp 1856 1867 1952
intro 1953
mp 857 1020 1954
= 1868 505
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
+ 1930 462
= 702 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1938 1970
spec 1503 8 1504
spec 1971 5 1972
+ 142 0
+ 1974 462
= 702 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1892 1885
imp 1281 1902
all 1984
imp 1922 1913
all 1986
all 1987
spec 846 17 1020
spec 1988 1 1989
spec 1985 0 1990
spec 1983 5 1991
imp 1722 1864
spec 528 17 1020
spec 1993 1 1994
mp 437 1995 1020
mp 1856 1992 1996
subst 1982 8 8 1947 1997
subst 1938 1939 5 1942 1998
mp 1962 1973 1999
intro 2000
mp 858 1955 2001
intro 2002
gen 2003
gen 2004
gen 2005
mp 864 1848 2006
intro 2007
+ 127 273
+ 2009 731
+ 1618 1001
= 2010 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
+ 142 699
+ 2019 709
+ 1632 1758
= 2020 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
+ 2009 802
= 2029 2011
imp 2030 89
all 2031
imp 2032 89
spec 2026 5 1020
spec 2031 1 1020
= 2029 1
+ 17 461
+ 273 802
+ 127 2038
= 2039 1
+ 17 463
+ 127 1274
= 2042 1
* 1 273
+ 2044 829
+ 1618 731
= 1 2046
= 2046 1
+ 829 2044
* 5 699
+ 1618 2050
= 2051 1
+ 2044 127
+ 17 2053
+ 2050 1
+ 127 2055
+ 2050 128
= 2056 2057
+ 142 8
+ 5 143
= 2059 2060
all 2061
spec 34 17 1020
spec 2062 2044 2063
spec 2058 127 2064
+ 127 2044
+ 17 2066
+ 142 2050
+ 127 2068
= 2069 128
+ 1 142
= 143 2071
spec 15 127 1020
spec 2072 2044 2073
refl 2067
law 2075
subst 2070 2066 2053 2074 2076
+ 127 143
= 1619 2078
+ 1677 1
= 2080 2059
all 2081
spec 23 17 1020
spec 2082 127 2083
spec 2079 2044 2084
subst 2052 2067 2054 2077 2085
subst 2052 2054 2045 2065 2086
= 2046 1619
* 1 699
= 1001 2089
spec 66 273 1020
spec 2090 1 2091
refl 830
law 2093
subst 2088 462 2044 2092 2094
subst 2048 2049 2045 2087 2095
subst 2047 830 2045 2096 2094
= 2042 128
= 1274 1
= 1274 143
refl 463
law 2101
subst 2100 462 2044 2092 2102
subst 2099 2066 2053 2074 2103
refl 2041
law 2105
subst 2098 463 2053 2104 2106
subst 2043 2054 2045 2065 2107
subst 2043 2045 830 2097 2108
= 2039 128
refl 2037
law 2111
subst 2110 461 463 1020 2112
subst 2040 2041 830 2109 2113
* 5 273
+ 2115 827
= 1 2039
+ 2115 142
+ 17 2118
* 17 699
+ 2120 1
+ 127 2121
+ 2120 128
= 2122 2123
spec 2062 2115 2063
spec 2124 142 2125
= 2038 1
+ 142 2115
+ 1 273
= 1672 2129
spec 15 142 1020
spec 2130 2115 2131
= 2038 1672
spec 2090 5 2091
refl 461
law 2135
subst 2133 460 2115 2134 2136
subst 2127 2128 2118 2132 2137
subst 2110 461 2118 2138 2112
subst 2040 2119 2116 2126 2139
subst 2117 2037 2116 2140 2112
+ 827 2115
+ 2009 2120
= 2143 1
+ 17 2128
+ 273 2120
+ 127 2146
= 2147 128
refl 2145
law 2149
subst 2148 2128 2118 2132 2150
+ 2009 1
+ 127 1672
= 2152 2153
spec 2082 142 2083
spec 2154 2115 2155
subst 2144 2145 2119 2151 2156
subst 2144 2119 2116 2126 2157
= 2029 2152
refl 828
law 2160
subst 2159 460 2115 2134 2161
subst 2036 2142 2116 2158 2162
subst 2036 2116 2037 2141 2163
subst 2036 2037 830 2114 2164
mp 831 2035 2165
intro 2166
mp 2033 2034 2167
intro 2168
mp 2028 1020 2169
intro 2170
gen 2171
mp 466 1020 2172
intro 2173
dne 2174
mp 2018 1020 2175
intro 2176
gen 2177
mp 469 1020 2178
intro 2179
dne 2180
intro 2181
gen 2182
gen 2183
gen 2184
gen 2185
mp 847 2008 2186
intro 2187
+ 142 1001
= 1743 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
+ 699 709
+ 273 1758
= 2197 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
= 2038 2189
imp 2206 89
all 2207
imp 2208 89
spec 2203 5 1020
spec 2207 1 1020
= 2037 2041
+ 1 2038
+ 1 1274
= 2213 2214
= 2038 1274
imp 2215 2216
+ 699 704
+ 1 2218
= 2219 13
= 2218 5
imp 2220 2221
all 2222
spec 46 461 1020
spec 2223 463 2224
spec 2217 17 2225
= 1 2042
subst 2227 2041 2045 2108 2106
subst 2048 2045 2041 2228 2096
subst 2036 830 2041 2229 1020
= 1 2029
subst 2231 828 2116 2163 2161
subst 2040 2116 828 2232 2140
subst 2040 828 2041 2230 2233
mp 2212 2226 2234
mp 464 2211 2235
intro 2236
mp 2209 2210 2237
intro 2238
mp 2205 1020 2239
intro 2240
gen 2241
mp 833 1020 2242
intro 2243
dne 2244
mp 2196 1020 2245
intro 2246
gen 2247
mp 836 1020 2248
intro 2249
dne 2250
intro 2251
gen 2252
gen 2253
gen 2254
gen 2255
mp 842 2188 2256
intro 2257
spec 92 5 1020
subst 437 5 1 1020 2259
intro 2260
gen 2261
gen 2262
mp 826 2258 2263
intro 2264
* 693 17
+ 2266 731
= 2267 2189
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 625 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
+ 273 1001
= 2267 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
= 377 273
imp 2291 89
all 2292
imp 2293 89
= 377 142
imp 2295 89
all 2296
imp 2297 89
= 59 699
imp 2299 89
all 2300
imp 2301 89
imp 277 281
imp 2302 2303
all 2304
imp 2305 89
imp 2298 2306
imp 2307 89
imp 2308 89
imp 2294 2309
imp 2310 89
= 59 693
imp 2312 89
all 2313
imp 2314 89
imp 2302 260
imp 2315 2316
all 2317
imp 2318 89
imp 277 2319
imp 2320 89
imp 2321 89
imp 2302 2322
imp 2323 89
+ 695 709
= 2325 1915
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 1088 2335
imp 2324 2336
= 59 690
imp 2338 89
all 2339
imp 2340 89
imp 2341 669
all 2342
imp 2343 89
imp 260 2344
imp 2345 89
imp 2346 89
imp 2315 2347
imp 2348 89
v n9
* 2350 17
+ 2351 493
= 2352 505
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 401 2362
imp 2349 2363
all 2364
spec 770 142 1020
spec 2365 127 2366
spec 2337 17 2367
mp 2311 2368 1020
mp 999 2369 1020
= 7 699
imp 2371 89
all 2372
imp 2373 89
= 2325 2198
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2374 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
= 273 0
* 5 17
= 1 2389
imp 2388 2390
= 231 699
imp 2392 89
all 2393
imp 2394 89
+ 1001 5
= 2396 774
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2374 2401
imp 2402 89
imp 2395 2403
imp 2404 89
imp 2391 2405
imp 2406 89
imp 2407 89
all 2408
= 1 774
imp 395 2410
* 127 142
= 406 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 405 2417
imp 2418 89
imp 401 2419
imp 2420 89
imp 2411 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
spec 421 64 1020
spec 2426 142 2427
= 7 693
imp 2429 89
all 2430
imp 2431 89
* 690 5
+ 2351 2433
+ 699 697
= 2434 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2432 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
spec 2446 1 1020
mp 2404 1020 1020
intro 2450
intro 2451
mp 2406 1020 2452
intro 2453
dne 2454
mp 2395 2455 1020
mp 2374 1020 1020
intro 2457
intro 2458
mp 2402 2456 2459
intro 2460
dne 2461
mp 2374 1020 2462
* 690 2412
+ 2464 709
= 2465 2198
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
+ 2464 1758
= 2325 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
* 2350 127
+ 2481 2433
* 142 273
* 2350 2483
+ 2484 697
= 2482 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
+ 2484 2433
+ 17 697
= 2493 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 2482 2494
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2501 2508
imp 2492 2509
v n10
* 2511 142
* 2350 5
+ 2512 2513
* 2350 1
+ 127 2515
= 2514 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
+ 127 2513
+ 17 2515
= 2524 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 2514 2525
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2532 2539
imp 2523 2540
all 2541
* 699 2389
* 2511 5
+ 142 2544
* 2511 1
+ 127 2546
= 2545 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
+ 127 2544
+ 17 2546
= 2555 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
= 2545 2556
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2563 2570
imp 2554 2571
all 2572
all 2573
spec 491 273 1020
spec 2574 1001 2575
spec 2542 2543 2576
spec 2510 127 2577
+ 17 709
+ 2412 1758
= 2579 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
+ 127 2433
+ 2483 697
= 2588 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
+ 774 2433
* 17 2483
+ 2598 697
= 2597 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2596 2606
+ 142 2513
= 2608 2516
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
+ 772 2513
+ 774 2515
= 2616 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2615 2624
all 2625
+ 772 2544
+ 774 2546
= 2627 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2554 2635
all 2636
all 2637
spec 786 273 1020
spec 2638 1 2639
spec 2626 2389 2640
spec 2607 699 2641
= 699 0
imp 2643 2410
= 231 693
imp 2645 89
all 2646
imp 2647 89
+ 1758 5
= 2649 2412
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2432 2654
imp 2655 89
imp 2648 2656
imp 2657 89
imp 2644 2658
imp 2659 89
+ 17 2433
= 2661 2589
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2660 2668
= 1 2412
imp 395 2670
= 406 2483
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 405 2676
imp 2677 89
imp 401 2678
imp 2679 89
imp 2671 2680
imp 2681 89
* 273 699
+ 2683 377
= 448 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2682 2691
all 2692
spec 667 2389 1020
spec 2693 273 2694
spec 2669 1 2695
mp 2407 2696 1020
mp 2587 2642 2697
mp 2480 2578 2698
* 693 273
+ 2700 697
= 2661 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
* 731 17
* 2266 127
= 2710 1
* 5 2120
* 693 774
= 1 2713
= 2713 1
* 5 802
* 17 704
= 2717 70
* 1 693
= 1758 2719
spec 66 699 1020
spec 2720 17 2721
refl 2716
law 2723
subst 2718 802 2120 2722 2724
* 2050 17
* 17 693
* 2727 1
* 17 1758
= 2728 2729
* 163 1
* 127 59
= 2731 2732
all 2733
spec 86 5 1020
spec 2734 699 2735
spec 2730 17 2736
* 1 127
= 2710 2738
spec 2720 5 2721
refl 2709
law 2741
subst 2739 731 2050 2740 2742
= 1 2710
* 2266 1
* 693 70
= 2745 2746
* 2433 1
* 690 59
= 2748 2749
all 2750
spec 86 699 1020
spec 2751 5 2752
spec 2747 17 2753
subst 2744 2709 2543 2754 2742
subst 2715 2709 2726 2743 2755
subst 2715 2726 2716 2737 2756
subst 2715 2716 2712 2725 2757
refl 2543
law 2759
subst 2714 2543 2712 2758 2760
* 2727 127
= 2762 1
subst 2763 2716 2712 2725 2737
subst 2711 2726 2712 2764 2743
subst 2711 2712 2543 2761 2765
* 690 127
+ 2767 709
+ 699 1758
= 2768 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
* 2350 142
+ 2777 2433
+ 693 697
= 2778 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
* 2777 17
+ 2787 2433
+ 2266 697
= 2788 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2786 2796
* 2511 273
+ 2798 2513
= 2799 2516
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
* 2798 17
+ 2807 2513
+ 558 2515
= 2808 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2806 2816
all 2817
+ 161 2544
+ 558 2546
= 2819 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2554 2827
all 2828
all 2829
spec 800 273 1020
spec 2830 731 2831
spec 2818 142 2832
spec 2797 17 2833
mp 2776 2834 1020
subst 2708 2709 2543 2766 2835
subst 2501 161 127 1020 2836
mp 2472 2699 2837
mp 2381 2463 2838
intro 2839
mp 2384 2449 2840
intro 2841
mp 2448 1020 2842
intro 2843
gen 2844
mp 2409 2428 2845
intro 2846
dne 2847
mp 2387 1020 2848
intro 2849
gen 2850
mp 2290 2370 2851
intro 2852
dne 2853
mp 2280 1020 2854
intro 2855
gen 2856
mp 245 1020 2857
intro 2858
dne 2859
intro 2860
intro 2861
intro 2862
gen 2863
gen 2864
gen 2865
gen 2866
mp 823 2265 2867
intro 2868
+ 706 731
+ 616 1001
= 2870 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
* 699 142
+ 2879 709
+ 1161 1758
= 2880 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
* 699 558
+ 706 2889
= 2890 2871
imp 2891 89
all 2892
imp 2893 89
spec 2886 69 1020
* 273 69
+ 161 2896
* 273 70
+ 558 2898
= 2897 2899
spec 2892 70 1020
= 2890 1
* 461 17
* 2038 127
= 2904 1
* 463 17
* 1274 127
= 2907 1
* 17 273
* 1 2909
+ 2910 774
* 699 163
+ 616 2912
= 1 2913
= 2913 1
+ 774 2910
+ 2412 1
+ 1 2412
= 2917 2918
spec 15 774 1020
spec 2919 2910 2920
+ 774 2898
+ 2412 2912
= 2923 2917
= 2912 1
* 1 17
* 273 2926
* 5 127
* 699 2928
= 2929 1
* 1 729
* 5 728
= 2932 59
spec 2090 17 2091
refl 2931
law 2935
subst 2933 729 2909 2934 2936
* 2044 17
* 2050 1
* 5 1001
= 2939 2940
spec 86 1 1020
spec 85 273 2942
spec 2941 17 2943
* 462 17
* 731 127
= 2946 2738
refl 2945
law 2948
subst 2947 462 2044 2092 2949
= 1 2946
* 731 1
* 699 59
= 2952 2953
* 709 1
* 693 59
= 2955 2956
all 2957
spec 86 273 1020
spec 2958 1 2959
spec 2954 17 2960
subst 2951 2945 2927 2961 2949
subst 2930 2945 2938 2950 2962
subst 2930 2938 2931 2944 2963
subst 2930 2931 2910 2937 2964
= 2912 1001
= 377 2738
spec 66 17 1020
spec 2967 1 2968
refl 2898
law 2970
subst 2966 70 2926 2969 2971
subst 2925 2927 2910 2965 2972
refl 2922
law 2974
subst 2924 2898 2910 2973 2975
+ 1 2912
= 2913 2977
* 1 142
= 495 2979
spec 66 127 1020
spec 2980 17 2981
refl 2899
law 2983
subst 2978 558 774 2982 2984
subst 2915 2922 2916 2976 2985
subst 2915 2916 2911 2921 2986
subst 2914 2899 2911 2987 2984
* 2053 17
+ 2050 142
* 2990 127
= 2991 1
+ 2938 558
* 2050 127
+ 2994 616
= 2995 1
+ 2910 558
* 127 699
* 5 2998
+ 2999 616
+ 2999 1
= 3000 3001
refl 2997
law 3003
subst 3002 558 774 2982 3004
+ 1 616
= 2995 3006
= 2994 1
subst 3008 2931 2910 2937 2944
refl 2993
law 3010
subst 3007 2938 2910 3009 3011
subst 2996 2997 2911 3005 3012
* 2990 1
+ 2939 495
= 3014 3015
+ 2727 5
* 3017 1
+ 2728 59
= 3018 3019
all 3020
spec 80 2044 1020
spec 3021 127 3022
spec 3016 17 3023
subst 2992 2993 2911 3013 3024
= 2907 2738
refl 2906
law 3027
subst 3026 463 2053 2104 3028
subst 2908 2989 2911 3025 3029
subst 2908 2911 2899 2988 3030
= 2904 2738
refl 2903
law 3033
subst 3032 461 463 1020 3034
subst 2905 2906 2899 3031 3035
* 5 2909
+ 3037 772
= 1 2904
* 2118 17
+ 2120 273
* 3041 127
= 3042 1
* 2115 17
+ 3044 161
* 2120 127
+ 3046 706
= 3047 1
+ 3037 161
* 17 2998
+ 3050 706
+ 3050 1
= 3051 3052
= 462 2044
spec 66 142 1020
spec 3054 17 3055
refl 3049
law 3057
subst 3053 161 772 3056 3058
= 3047 707
= 3046 1
* 5 729
* 17 728
= 3063 70
refl 3062
law 3065
subst 3064 729 2909 2934 3066
* 2120 1
* 17 1001
= 3068 3069
spec 2734 273 2735
spec 3070 17 3071
subst 3061 3062 3037 3067 3072
refl 3045
law 3074
subst 3060 3044 3037 3073 3075
subst 3048 3049 3038 3059 3076
* 3041 1
+ 3068 462
= 3078 3079
* 127 693
+ 3081 5
* 3082 1
* 3081 1
+ 3084 59
= 3083 3085
all 3086
spec 80 2115 1020
spec 3087 142 3088
spec 3080 17 3089
subst 3043 3045 3038 3077 3090
subst 3032 461 2118 2138 3034
subst 2905 3040 3038 3091 3092
subst 3039 2903 3038 3093 3034
+ 772 3037
* 127 273
+ 3096 1
+ 1 3096
= 3097 3098
spec 15 772 1020
spec 3099 3037 3100
+ 772 2896
+ 3096 2889
= 3103 3097
= 2889 1
* 273 2389
* 699 774
= 3107 1
* 460 17
* 802 127
= 3110 2738
refl 3109
law 3112
subst 3111 460 2115 2134 3113
= 1 3110
* 802 1
* 699 70
= 3116 3117
spec 2958 5 2959
spec 3118 17 3119
subst 3115 3109 3106 3120 3113
subst 3108 3109 3044 3114 3121
subst 3108 3044 3062 3072 3122
subst 3108 3062 3037 3067 3123
= 2889 1001
spec 2967 5 2968
refl 2896
law 3127
subst 3125 69 2389 3126 3128
subst 3105 3106 3037 3124 3129
refl 3102
law 3131
subst 3104 2896 3037 3130 3132
+ 1 2889
= 2890 3134
refl 2897
law 3136
subst 3135 161 772 3056 3137
subst 2902 3102 3095 3133 3138
subst 2902 3095 3038 3101 3139
subst 2902 3038 2903 3094 3140
subst 2902 2903 2899 3036 3141
mp 2900 2901 3142
intro 3143
mp 2894 2895 3144
intro 3145
mp 2888 1020 3146
intro 3147
gen 3148
mp 466 1020 3149
intro 3150
dne 3151
mp 2878 1020 3152
intro 3153
gen 3154
mp 469 1020 3155
intro 3156
dne 3157
intro 3158
gen 3159
gen 3160
gen 3161
gen 3162
mp 801 2869 3163
intro 3164
+ 3096 731
+ 2412 1001
= 3166 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
* 142 699
+ 3175 709
+ 2483 1758
= 3176 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
= 3103 3167
imp 3185 89
all 3186
imp 3187 89
spec 3182 69 1020
= 3102 2922
spec 3186 70 1020
= 3103 1
* 17 461
* 127 2038
= 3194 1
* 17 463
* 127 1274
= 3197 1
= 1 2923
= 2923 1
subst 3200 2916 2911 2921 2976
subst 3199 2922 2911 3201 2975
* 17 2053
* 127 2990
= 3204 1
* 17 2044
+ 3206 774
* 127 2050
+ 3208 2412
= 3209 2918
= 3208 1
* 2926 273
* 2928 1
* 5 377
= 3213 3214
spec 85 17 2942
spec 3215 273 3216
* 70 273
* 163 699
= 3219 2089
refl 3218
law 3221
subst 3220 70 2926 2969 3222
= 1 3219
* 493 1
* 142 59
= 3225 3226
all 3227
spec 86 17 1020
spec 3228 1 3229
spec 2733 273 3230
subst 3224 3218 3206 3231 3222
subst 3211 3218 3212 3223 3232
subst 3211 3212 2910 3217 3233
refl 3207
law 3235
subst 3210 3206 2910 3234 3236
* 127 2055
+ 3208 377
= 3238 3239
* 142 8
+ 493 495
= 3241 3242
all 3243
spec 74 17 1020
spec 3244 2044 3245
spec 3240 127 3246
subst 3205 3207 2911 3237 3247
= 3197 377
refl 3196
law 3250
subst 3249 463 2053 2104 3251
subst 3198 3203 2911 3248 3252
subst 3198 2911 2922 3202 3253
= 3194 377
refl 3193
law 3256
subst 3255 461 463 1020 3257
subst 3195 3196 2922 3254 3258
= 1 3194
* 17 2118
* 127 3041
= 3262 1
* 17 2115
+ 3264 772
* 127 2120
+ 3266 3096
= 3267 3098
= 3266 1
* 2389 273
* 774 1
* 17 377
= 3271 3272
spec 2734 17 2735
spec 3273 273 3274
* 69 273
* 558 699
= 3277 2089
refl 3276
law 3279
subst 3278 69 2389 3126 3280
= 1 3277
* 558 1
* 127 70
= 3283 3284
spec 3228 5 3229
spec 3285 273 3286
subst 3282 3276 3264 3287 3280
subst 3269 3276 3270 3281 3288
subst 3269 3270 3037 3275 3289
refl 3265
law 3291
subst 3268 3264 3037 3290 3292
* 127 2121
+ 3266 377
= 3294 3295
spec 3244 2115 3245
spec 3296 142 3297
subst 3263 3265 3038 3293 3298
subst 3255 461 2118 2138 3257
subst 3195 3261 3038 3299 3300
subst 3260 3193 3038 3301 3257
subst 3192 3095 3038 3101 3133
subst 3192 3038 3193 3302 3303
subst 3192 3193 2922 3259 3304
mp 3190 3191 3305
intro 3306
mp 3188 3189 3307
intro 3308
mp 3184 1020 3309
intro 3310
gen 3311
mp 466 1020 3312
intro 3313
dne 3314
mp 3174 1020 3315
intro 3316
gen 3317
mp 469 1020 3318
intro 3319
dne 3320
intro 3321
gen 3322
gen 3323
gen 3324
gen 3325
mp 787 3165 3326
intro 3327
+ 704 802
+ 709 1001
+ 3330 142
= 3329 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 303 3344
imp 2302 669
all 3346
imp 3347 89
imp 260 3348
imp 3349 89
imp 3350 89
imp 277 3351
imp 3352 89
+ 2767 729
+ 2433 462
+ 3355 142
= 3354 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3353 3369
all 3370
spec 754 17 1020
spec 3371 5 3372
spec 3345 1 3373
mp 677 3374 1020
= 803 1485
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2290 89
= 2325 2769
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
= 2434 2779
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
= 699 208
imp 3407 89
all 3408
spec 326 273 1020
mp 2395 3410 1020
* 2511 17
+ 3412 2513
+ 690 2515
= 3413 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
+ 699 772
* 2350 3425
+ 3426 2433
= 3427 2779
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
+ 142 2926
spec 3422 3435 1020
+ 273 2928
* 690 3437
* 693 142
+ 3438 3439
= 3440 2769
imp 3441 89
all 3442
imp 3443 89
spec 3432 127 1020
* 693 3435
+ 3446 728
+ 2266 5
* 699 3448
+ 273 3449
= 3447 3450
spec 3442 3448 1020
= 3440 1
+ 3439 728
* 1758 17
+ 3454 3455
+ 691 3439
* 2433 127
+ 3457 3458
= 3459 1
+ 2267 273
+ 3461 3455
+ 2767 2926
+ 3463 699
+ 3464 3458
+ 2767 17
* 1 3466
+ 699 3467
= 3465 3468
= 1 693
refl 699
law 3471
subst 3470 699 208 1020 3472
* 6 17
+ 2767 3474
+ 3475 699
+ 3476 3458
= 3477 1
* 1 2727
+ 2727 273
+ 5 3480
+ 3479 3481
+ 64 3482
* 208 3448
+ 273 3484
* 6 3466
+ 699 3486
= 1 3487
= 3487 1
+ 5 2727
+ 3479 3490
+ 64 3491
+ 273 3492
* 127 690
* 5 3494
+ 17 3494
+ 3495 3496
+ 2389 3497
+ 699 3498
= 3499 1
+ 273 3491
+ 64 3501
+ 699 3497
+ 2389 3503
+ 2389 1
= 3504 3505
= 3503 1
+ 273 3490
+ 3479 3508
+ 699 3496
+ 3495 3510
+ 3495 1
= 3511 3512
= 3510 1
+ 273 2727
+ 5 3515
+ 699 3494
+ 17 3517
= 3518 25
+ 1 699
= 1698 3520
spec 15 273 1020
spec 3521 2727 3522
refl 3516
law 3524
subst 3519 3515 3480 3523 3525
+ 699 25
+ 17 1698
= 3527 3528
+ 693 8
+ 693 1
+ 5 3531
= 3530 3532
all 3533
spec 34 273 1020
spec 3534 5 3535
spec 3529 2727 3536
subst 3514 3516 3481 3526 3537
refl 3509
law 3539
subst 3513 3508 3481 3538 3540
+ 699 3512
+ 3495 1698
= 3542 3543
spec 3534 3479 3535
spec 3544 3490 3545
subst 3507 3509 3482 3541 3546
refl 3502
law 3548
subst 3506 3501 3482 3547 3549
+ 699 3505
+ 2389 1698
= 3551 3552
spec 3534 64 3535
spec 3553 3491 3554
subst 3500 3502 3483 3550 3555
= 3487 1698
= 3486 1
* 231 3490
+ 51 5
* 3560 3496
= 3561 1
+ 64 3479
+ 3490 3563
+ 2389 3495
+ 3496 3565
= 3566 1
+ 3479 2727
+ 64 3568
+ 5 3569
+ 3495 3494
+ 2389 3571
+ 17 3572
= 3573 1
+ 5 3568
+ 64 3575
+ 17 3571
+ 2389 3577
= 3578 3505
+ 17 3512
+ 3495 25
= 3580 3581
+ 127 8
+ 5 128
= 3583 3584
all 3585
spec 34 5 1020
spec 3586 3479 3587
spec 3582 2727 3588
refl 3576
law 3590
subst 3579 3575 3491 3589 3591
+ 17 3505
+ 2389 25
= 3593 3594
spec 3586 64 3587
spec 3595 3568 3596
subst 3574 3576 3492 3592 3597
+ 2727 3563
+ 5 3599
+ 3494 3565
+ 17 3601
= 3602 25
= 3601 1
+ 2727 3479
+ 64 3605
+ 3494 3495
+ 2389 3607
= 3608 3505
+ 3494 1
+ 1 3494
= 3610 3611
spec 15 2727 1020
spec 3612 3479 3613
refl 3606
law 3615
subst 3609 3605 3568 3614 3616
+ 3494 3505
+ 2389 3610
= 3618 3619
* 142 2350
+ 3621 8
+ 3621 1
+ 5 3623
= 3622 3624
all 3625
spec 34 2727 1020
spec 3626 64 3627
spec 3620 3479 3628
subst 3604 3606 3569 3617 3629
refl 3600
law 3631
subst 3603 3599 3569 3630 3632
+ 3496 1
+ 17 3610
= 3634 3635
= 174 3583
all 3637
spec 23 5 1020
spec 3638 2727 3639
spec 3636 3563 3640
subst 3567 3600 3570 3633 3641
subst 3567 3570 3492 3598 3642
* 51 3490
* 1 3490
+ 3644 3645
* 51 3496
* 5 3496
+ 3647 3648
= 3649 1
+ 3490 3645
+ 3496 3648
= 3652 3634
* 5 25
+ 2389 59
= 3654 3655
spec 74 1 1020
spec 73 5 3657
spec 3656 2727 3658
refl 3651
law 3660
subst 3653 3645 3563 3659 3661
+ 1 3648
= 3649 3663
= 3647 1
* 51 5
* 51 2727
+ 3666 3667
* 51 17
* 51 3494
+ 3669 3670
= 3671 1
+ 5 3667
+ 17 3670
= 3674 25
spec 56 2727 1020
refl 3673
law 3677
subst 3675 3667 2727 3676 3678
+ 1 3670
= 3671 3680
spec 56 5 1020
refl 3668
law 3683
subst 3681 3666 5 3682 3684
subst 3672 3673 3490 3679 3685
* 51 25
+ 3669 55
= 3687 3688
* 51 8
+ 3666 55
= 3690 3691
all 3692
spec 74 51 1020
spec 3693 5 3694
spec 3689 2727 3695
subst 3665 3668 3490 3686 3696
refl 3646
law 3698
subst 3664 3644 3490 3697 3699
subst 3650 3651 3564 3662 3700
* 3560 1
+ 55 59
= 3702 3703
all 3704
spec 80 51 1020
spec 3705 1 3706
spec 3704 3490 3707
subst 3562 3646 3564 3701 3708
subst 3562 3564 3492 3643 3709
* 231 3448
* 3560 3466
= 3712 3702
= 3466 1
spec 3612 5 3613
= 3466 42
* 1 690
= 697 3717
spec 66 693 1020
spec 3718 17 3719
refl 3448
law 3721
subst 3716 2266 2727 3720 3722
subst 3714 3017 3490 3715 3723
refl 3711
law 3725
subst 3713 3448 3490 3724 3726
= 3486 3467
= 6 1
+ 1 51
spec 15 1 1020
spec 14 51 3731
+ 5 51
= 1 3733
= 3733 1
+ 1 0
s 3736
s 1939
= 3738 208
add0 1
law 3740
refl 3737
law 3742
subst 3739 3736 1 3741 3743
addS 1 0
law 3745
subst 3735 3737 208 3744 3746
refl 3730
law 3748
subst 3734 3730 208 3747 3749
subst 3729 3730 231 3732 3750
refl 3484
law 3752
subst 3728 208 231 3751 3753
subst 3558 3711 3559 3727 3754
subst 3558 3559 3492 3710 3755
refl 3485
law 3757
subst 3557 3484 3492 3756 3758
subst 3489 3493 3483 3556 3759
subst 3488 3485 3483 3760 3758
+ 64 3481
+ 3762 3479
+ 3494 699
+ 17 3764
+ 2389 3765
+ 3766 3495
= 3767 1
+ 3481 3479
+ 64 3769
+ 3765 3495
+ 2389 3771
= 3772 3505
= 3771 1
+ 3479 3480
+ 5 3775
spec 3582 3480 3588
+ 3480 3479
+ 5 3778
+ 3764 3495
+ 17 3780
= 3781 25
= 3780 1
+ 3479 273
+ 2727 3784
+ 3494 3512
+ 3495 3610
= 3786 3787
spec 3626 3479 3627
spec 3788 273 3789
+ 273 3479
+ 2727 3791
+ 699 3495
+ 3494 3793
= 3794 3610
spec 3521 3479 3522
refl 3792
law 3797
subst 3795 3791 3784 3796 3798
+ 3764 1
+ 3494 1698
= 3800 3801
+ 3621 5
+ 3803 1
= 3804 3622
all 3805
spec 23 2727 1020
spec 3806 273 3807
spec 3802 3479 3808
subst 3783 3792 3785 3799 3809
subst 3783 3785 3775 3790 3810
refl 3779
law 3812
subst 3782 3778 3775 3811 3813
+ 3765 1
+ 17 3800
= 3815 3816
spec 3638 3480 3639
spec 3817 3479 3818
subst 3774 3779 3776 3814 3819
subst 3774 3776 3482 3777 3820
refl 3770
law 3822
subst 3773 3769 3482 3821 3823
+ 3766 1
+ 2389 3815
= 3825 3826
+ 774 5
+ 3828 1
+ 774 8
= 3829 3830
all 3831
spec 23 64 1020
spec 3832 3481 3833
spec 3827 3479 3834
subst 3768 3770 3483 3824 3835
+ 3762 3455
+ 3766 3458
= 3838 3825
= 3458 1
* 2719 17
* 5 690
* 3842 127
= 3843 1
* 1 2266
* 5 2767
= 3846 59
refl 3845
law 3848
subst 3847 2266 2727 3720 3849
* 3842 1
* 5 697
= 3851 3852
spec 85 693 2942
spec 3853 17 3854
subst 3844 3845 3479 3850 3855
= 3458 2738
spec 3718 1 3719
refl 3455
law 3859
subst 3857 1758 2719 3858 3860
subst 3840 3841 3479 3856 3861
refl 3837
law 3863
subst 3839 3455 3479 3862 3864
+ 1 3458
= 3477 3866
* 208 5
+ 2266 3868
+ 3869 273
= 3476 1
+ 64 3490
+ 3872 273
+ 2389 3496
+ 3874 699
= 3875 1
+ 3490 273
+ 64 3877
+ 3496 699
+ 2389 3879
= 3880 3505
spec 3636 273 3640
refl 3878
law 3883
subst 3881 3877 3481 3882 3884
+ 3874 1
+ 2389 3634
= 3886 3887
spec 3832 3490 3833
spec 3888 273 3889
subst 3876 3878 3762 3885 3890
= 3476 3520
= 3475 1
+ 64 5
+ 2727 3894
+ 2389 17
+ 3494 3896
= 3897 1
+ 64 3017
+ 3494 17
+ 2389 3900
= 3901 3505
refl 3899
law 3903
subst 3902 3017 3490 3715 3904
spec 3620 5 3628
subst 3898 3899 3872 3905 3906
+ 2727 3868
+ 3494 3474
= 3909 3610
= 3474 1
* 231 5
* 3560 17
= 3913 1
+ 5 64
spec 15 5 1020
spec 1462 64 3916
+ 3666 64
+ 3669 2389
+ 1 2389
= 3919 3920
refl 3918
law 3922
subst 3921 3666 5 3682 3923
spec 3704 5 3707
subst 3914 3918 3915 3924 3925
subst 3914 3915 3894 3917 3926
= 3474 2926
refl 3868
law 3929
subst 3928 208 231 3751 3930
subst 3911 3912 3894 3927 3931
refl 3908
law 3933
subst 3910 3868 3894 3932 3934
+ 1 3474
= 3475 3936
refl 3869
law 3938
subst 3937 2266 2727 3720 3939
subst 3893 3908 3895 3935 3940
subst 3893 3895 3872 3907 3941
refl 3870
law 3943
subst 3892 3869 3872 3942 3944
subst 3871 3873 3762 3891 3945
+ 3870 3455
refl 3947
law 3948
subst 3867 3870 3762 3946 3949
subst 3478 3837 3763 3865 3950
subst 3478 3763 3483 3836 3951
subst 3478 3483 3485 3761 3952
subst 3469 208 699 3473 3953
= 3459 3866
refl 3456
law 3956
subst 3955 3454 3461 1020 3957
subst 3460 3462 3450 3954 3958
* 142 693
+ 2998 3960
+ 3479 3961
= 1 3459
+ 3961 3479
* 273 690
+ 3960 3965
+ 3966 3495
= 3967 1
+ 3479 3960
+ 2998 3969
+ 3960 3512
+ 3960 1
+ 3495 3972
= 3971 3973
+ 3965 8
+ 3965 1
+ 5 3976
= 3975 3977
all 3978
spec 34 2998 1020
spec 3979 3479 3980
spec 3974 3960 3981
+ 3960 3479
+ 2998 3983
+ 3965 3495
+ 3960 3985
= 3986 3972
+ 1 3965
= 3976 3988
spec 15 3960 1020
spec 3989 3479 3990
refl 3984
law 3992
subst 3987 3983 3969 3991 3993
+ 3966 1
+ 3960 3976
= 3995 3996
+ 3965 5
+ 3998 1
= 3999 3975
all 4000
spec 23 2998 1020
spec 4001 3960 4002
spec 3997 3479 4003
subst 3968 3984 3970 3994 4004
subst 3968 3970 3962 3982 4005
+ 3961 3455
+ 3966 3458
= 4008 3995
refl 4007
law 4010
subst 4009 3455 3479 3862 4011
= 3457 1
+ 3960 2998
spec 3989 2998 3990
+ 3960 728
+ 3965 3439
= 4017 3976
spec 2720 127 2721
refl 4016
law 4020
subst 4018 728 2998 4019 4021
+ 1 3439
= 3457 4023
spec 3718 142 3719
refl 3454
law 4026
subst 4024 3439 3960 4025 4027
subst 4013 4016 4014 4022 4028
subst 4013 4014 3961 4015 4029
subst 3955 3454 3961 4030 3957
subst 3460 4007 3964 4012 4031
subst 3460 3964 3962 4006 4032
subst 3963 3456 3962 4033 3957
+ 3969 2998
+ 3495 3965
+ 4036 3960
= 4037 1
+ 3479 4014
+ 3965 3960
+ 3495 4040
= 4041 3512
refl 4039
law 4043
subst 4042 4014 3961 4015 4044
+ 4036 1
+ 3495 3976
= 4046 4047
* 17 3621
+ 4049 5
+ 4050 1
+ 4049 8
= 4051 4052
all 4053
spec 23 3479 1020
spec 4054 3960 4055
spec 4048 2998 4056
subst 4038 4039 3962 4045 4057
+ 3969 728
+ 4036 3439
= 4060 4046
refl 4059
law 4062
subst 4061 728 2998 4019 4063
= 3440 4023
= 3438 1
+ 2926 142
* 693 4067
+ 2928 273
* 690 4069
= 4070 1
* 693 2926
+ 4072 3439
* 690 2928
+ 4074 691
= 4075 1
+ 3479 3439
+ 3495 691
= 4078 3512
refl 4077
law 4080
subst 4079 3439 3960 4025 4081
+ 1 691
= 4075 4083
= 4074 1
= 1 3458
* 2513 1
* 2350 59
= 4087 4088
all 4089
spec 86 693 1020
spec 4090 1 4091
spec 2750 17 4092
subst 4086 3455 4072 4093 3860
subst 4085 3455 3841 3861 4094
subst 4085 3841 3845 3855 4095
subst 4085 3845 3479 3850 4096
refl 4073
law 4098
subst 4084 4072 3479 4097 4099
subst 4076 4077 3969 4082 4100
+ 2928 1
* 690 4102
+ 4074 697
= 4103 4104
* 2350 8
+ 2513 2515
= 4106 4107
all 4108
spec 74 693 1020
spec 4109 2926 4110
spec 4105 142 4111
subst 4071 4073 3969 4101 4112
= 3438 697
spec 2130 2926 2131
refl 3446
law 4116
subst 4114 3435 4067 4115 4117
subst 4066 4068 3969 4113 4118
refl 3447
law 4120
subst 4065 3446 3969 4119 4121
subst 3453 4059 4035 4064 4122
subst 3453 4035 3962 4058 4123
subst 3453 3962 3456 4034 4124
subst 3453 3456 3450 3959 4125
mp 3451 3452 4126
intro 4127
mp 3444 3445 4128
intro 4129
mp 3434 3436 4130
intro 4131
mp 3424 1020 4132
intro 4133
gen 4134
mp 3409 3411 4135
intro 4136
dne 4137
mp 3406 1020 4138
intro 4139
gen 4140
mp 736 1020 4141
intro 4142
dne 4143
mp 3396 1020 4144
intro 4145
gen 4146
mp 739 1020 4147
intro 4148
dne 4149
mp 3386 1020 4150
intro 4151
gen 4152
mp 742 1020 4153
intro 4154
dne 4155
mp 3385 1020 4156
intro 4157
gen 4158
mp 745 3375 4159
intro 4160
dne 4161
intro 4162
intro 4163
gen 4164
gen 4165
gen 4166
mp 771 3328 4167
intro 4168
imp 1671 3345
imp 1687 3370
all 4171
= 128 699
imp 4173 89
all 4174
imp 4175 89
imp 4176 747
all 4177
all 4178
spec 751 17 1020
spec 4179 17 4180
spec 4172 5 4181
spec 4170 1 4182
mp 1667 4183 1717
mp 677 4184 1020
intro 4185
gen 4186
gen 4187
gen 4188
mp 755 4169 4189
intro 4190
= 128 589
imp 4192 89
all 4193
imp 4194 89
imp 4195 747
all 4196
all 4197
all 4198
imp 751 4199
all 4200
= 128 0
imp 4202 89
all 4203
imp 4204 89
imp 4205 747
all 4206
all 4207
all 4208
ind 751
* 273 0
+ 4211 161
+ 460 495
+ 4213 127
= 4212 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
spec 744 0 1020
* 142 0
* 127 51
+ 4226 4227
+ 493 377
+ 4229 17
= 4228 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
spec 4222 51 1020
* 127 0
* 17 51
+ 4239 4240
+ 4239 70
+ 4242 5
= 4241 4243
imp 4244 89
all 4245
imp 4246 89
spec 4235 0 1020
* 17 0
* 5 51
+ 4249 4250
* 5 0
+ 4249 4252
+ 4253 1
= 4251 4254
spec 4245 0 1020
+ 4239 4249
+ 4257 1
= 4241 4258
= 70 17
imp 4260 89
all 4261
imp 4262 89
imp 285 285
imp 281 4264
all 4265
imp 4266 89
imp 4263 4267
imp 4268 89
imp 4269 89
imp 272 4270
imp 4271 89
= 70 273
imp 4273 89
all 4274
imp 4275 89
imp 2302 987
all 4277
imp 4278 89
imp 268 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 2302 530
all 4285
imp 4286 89
imp 281 4287
imp 4288 89
imp 4289 89
imp 277 4290
imp 4291 89
imp 4292 119
imp 4284 4293
all 4294
= 70 699
imp 4296 89
all 4297
imp 4298 89
imp 2315 286
all 4300
imp 4301 89
imp 272 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 2315 295
all 4308
imp 4309 89
imp 285 4310
imp 4311 89
imp 4312 89
imp 2302 4313
imp 4314 89
imp 4315 119
imp 4307 4316
all 4317
all 4318
spec 308 17 1020
spec 4319 5 4320
spec 4295 1 4321
spec 305 5 4322
mp 677 4323 1020
= 377 127
imp 4325 89
all 4326
imp 4327 89
imp 281 281
imp 260 4329
all 4330
imp 4331 89
imp 4328 4332
imp 4333 89
imp 4334 89
imp 437 4335
imp 4336 89
spec 314 17 1020
mp 4205 4338 1020
refl 17
law 4340
subst 371 17 0 4339 4341
spec 324 5 1020
subst 4337 0 17 4342 4343
mp 4272 4324 4344
subst 1820 1 5 4345 1822
= 4241 1
+ 4253 5
+ 4257 17
= 1 4349
= 4349 1
+ 0 5
spec 3 5 1020
= 4349 42
= 4257 1
+ 0 0
add0 0
law 4357
+ 0 4252
+ 0 4249
= 4360 2
mul0 5
law 4362
refl 4359
law 4364
subst 4361 4252 0 4363 4365
+ 1 4249
= 4257 4367
mul0 17
law 4369
refl 4253
law 4371
subst 4368 4249 0 4370 4372
subst 4355 4359 4356 4366 4373
subst 4355 4356 0 4358 4374
refl 4348
law 4376
subst 4354 4253 0 4375 4377
subst 4351 4352 5 4353 4378
subst 4350 4348 5 4379 4377
+ 0 4250
+ 0 4240
= 4382 2
spec 53 5 1020
refl 4381
law 4385
subst 4383 4250 5 4384 4386
+ 1 4240
= 4241 4388
refl 4251
law 4390
subst 4389 4249 0 4370 4391
subst 4347 4381 4352 4387 4392
subst 4347 4352 5 4353 4393
subst 4347 5 4348 4380 4394
subst 4259 5 1 4346 4395
mp 4255 4256 4396
intro 4397
mp 4247 4248 4398
intro 4399
mp 4237 4238 4400
intro 4401
mp 4224 4225 4402
intro 4403
intro 4404
intro 4405
gen 4406
gen 4407
gen 4408
mp 4209 4210 4409
imp 370 89
imp 1109 396
= 1112 127
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 557 4417
imp 4418 89
imp 999 4419
imp 4420 89
imp 4412 4421
imp 4422 89
imp 4423 89
all 4424
imp 915 89
all 4426
imp 4427 89
spec 421 5 1020
spec 4428 17 4429
+ 3330 273
= 3329 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
+ 2767 2266
+ 2433 1758
+ 4446 699
= 4445 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
= 184 273
imp 4461 89
all 4462
imp 4463 89
imp 4464 4414
imp 4465 89
+ 706 695
+ 460 697
+ 4468 699
= 4467 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 2302 281
imp 285 4482
all 4483
imp 4484 89
imp 2294 4485
imp 4486 89
imp 4487 89
imp 429 4488
imp 4489 89
= 25 699
imp 4491 89
all 4492
imp 4493 89
= 128 693
imp 4495 89
all 4496
imp 4497 89
imp 2315 260
imp 281 4499
all 4500
imp 4501 89
imp 2302 4502
imp 4503 89
imp 4504 89
imp 285 4505
imp 4506 89
+ 728 2351
+ 731 2515
+ 4509 142
= 4508 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4507 4523
imp 4498 4524
= 143 690
imp 4526 89
all 4527
imp 4528 89
imp 277 669
all 4530
imp 4531 89
imp 260 4532
imp 4533 89
imp 4534 89
imp 281 4535
imp 4536 89
+ 704 729
+ 709 462
+ 4539 142
= 4538 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4537 4553
imp 4529 4554
all 4555
= 128 2350
imp 4557 89
all 4558
imp 4559 89
imp 4560 747
all 4561
all 4562
spec 4563 5 1020
spec 4556 142 4564
spec 4525 17 4565
s 699
= 184 4567
imp 4568 89
all 4569
imp 4570 89
= 611 6
imp 4572 89
all 4573
imp 4574 89
imp 4575 136
spec 424 5 1020
spec 4576 273 4577
= 1672 4567
imp 4579 89
all 4580
imp 4581 89
= 611 699
imp 4583 89
all 4584
imp 4585 89
= 1698 5
imp 4587 89
all 4588
imp 4589 89
imp 4590 1448
imp 4586 4591
spec 1457 142 1458
spec 4592 591 4593
mp 4464 4594 1020
mp 4582 4595 1020
mp 4571 4578 4596
mp 4494 4566 4597
imp 277 4482
all 4599
imp 4600 89
imp 2294 4601
imp 4602 89
imp 4603 89
imp 2298 4604
imp 4605 89
= 1743 1002
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
+ 142 1758
= 2197 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 2302 4499
all 4622
imp 4623 89
imp 2302 4624
imp 4625 89
imp 4626 89
imp 277 4627
imp 4628 89
imp 4629 4507
imp 4621 4630
+ 693 2433
+ 127 697
= 4632 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 2341 260
imp 2315 4641
all 4642
imp 4643 89
imp 2315 4644
imp 4645 89
imp 4646 89
imp 2302 4647
imp 4648 89
imp 285 4641
all 4650
imp 4651 89
imp 2315 4652
imp 4653 89
imp 4654 89
imp 260 4655
imp 4656 89
imp 4649 4657
imp 4640 4658
all 4659
= 59 2350
imp 4661 89
all 4662
imp 4663 89
imp 4664 260
imp 281 4665
all 4666
imp 4667 89
imp 2341 4668
imp 4669 89
imp 4670 89
imp 285 4671
imp 4672 89
imp 285 4665
all 4674
imp 4675 89
imp 2341 4676
imp 4677 89
imp 4678 89
imp 260 4679
imp 4680 89
imp 4673 4681
imp 2615 4682
all 4683
all 4684
spec 551 142 1020
spec 4685 127 4686
spec 4660 5 4687
spec 4631 17 4688
= 1282 2281
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
+ 17 1758
= 1914 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
= 2579 4614
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4704 4711
= 2588 2494
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
= 2661 4633
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4719 4726
all 4727
spec 515 142 1020
spec 4728 5 4729
spec 4712 127 4730
= 5 127
imp 1082 4732
+ 462 17
= 4734 142
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4464 4739
imp 4740 89
imp 1088 4741
imp 4742 89
imp 4733 4743
imp 4744 89
imp 2388 1306
= 2396 273
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 2374 4751
imp 4752 89
imp 2395 4753
imp 4754 89
imp 4746 4755
imp 4756 89
= 2579 2769
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4757 4764
spec 1349 142 1350
spec 4765 5 4766
mp 4745 4767 1020
mp 4696 4731 4768
mp 4613 4689 4769
imp 2324 4629
imp 2349 4657
all 4772
spec 688 142 1020
spec 4773 127 4774
spec 4771 17 4775
mp 2311 4776 1020
mp 4606 4770 4777
mp 4490 4598 4778
+ 2481 695
+ 2513 697
+ 4781 693
= 4780 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
* 2511 127
+ 4796 2351
+ 2544 2515
+ 4798 690
= 4797 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
v n11
* 4813 127
+ 4814 3412
* 4813 5
+ 4816 2546
+ 4817 2350
= 4815 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
v n12
* 4832 127
* 4813 17
+ 4833 4834
* 4832 5
* 4813 1
+ 4836 4837
+ 4838 2511
= 4835 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
+ 273 3439
* 4813 4853
+ 4854 3412
= 4855 4818
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
spec 4850 504 1020
+ 142 728
* 2511 4867
* 2350 273
+ 4868 4869
= 4870 4799
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
spec 4863 127 1020
+ 127 729
* 2350 4879
* 690 142
+ 4880 4881
+ 5 1161
* 2350 4883
+ 4884 697
+ 4885 693
= 4882 4886
imp 4887 89
all 4888
imp 4889 89
spec 4875 3006 1020
* 690 504
+ 4892 704
* 690 3006
+ 4894 709
+ 4895 699
= 4893 4896
spec 4888 5 1020
+ 4881 273
= 4899 693
+ 4869 699
= 4901 690
+ 2879 2481
+ 802 2515
+ 4904 693
= 4903 4905
+ 1 1161
* 2350 4907
+ 4908 695
+ 4909 693
= 4882 4910
imp 4906 4911
imp 4902 4912
* 2511 699
+ 4914 693
= 4915 2350
+ 2700 2512
+ 709 2546
+ 4918 690
= 4917 4919
* 2511 1274
+ 4921 4869
* 699 273
+ 1 4923
* 2511 4924
+ 4925 2513
+ 4926 690
= 4922 4927
imp 4920 4928
imp 4916 4929
all 4930
* 4813 693
+ 4932 690
= 4933 2511
* 690 699
+ 4935 4834
+ 2433 4837
+ 4937 2350
= 4936 4938
* 4813 2579
+ 4940 4914
* 693 699
+ 1 4942
* 4813 4943
+ 4944 2544
+ 4945 2350
= 4941 4946
imp 4939 4947
imp 4934 4948
all 4949
all 4950
* 4832 690
+ 4952 2350
= 4953 4813
* 4832 17
+ 2481 4955
* 4832 1
+ 2513 4957
+ 4958 2511
= 4956 4959
* 4832 2661
+ 4961 4814
+ 1 2767
* 4832 4963
+ 4964 4816
+ 4965 2511
= 4962 4966
imp 4960 4967
imp 4954 4968
all 4969
all 4970
all 4971
v n13
* 4973 2350
+ 4974 142
= 4975 4832
* 4973 17
+ 616 4977
* 4973 1
+ 493 4979
+ 4980 4813
= 4978 4981
+ 17 2513
* 4973 4983
+ 4984 4833
+ 1 2481
* 4973 4986
+ 4987 4836
+ 4988 4813
= 4985 4989
imp 4982 4990
imp 4976 4991
all 4992
all 4993
all 4994
all 4995
v n14
* 4997 273
+ 4998 142
= 4999 4973
* 4997 17
+ 616 5001
* 4997 1
+ 493 5003
+ 5004 4832
= 5002 5005
* 4997 702
* 4973 127
+ 5007 5008
* 4997 707
* 4973 5
+ 5010 5011
+ 5012 4832
= 5009 5013
imp 5006 5014
imp 5000 5015
all 5016
all 5017
all 5018
all 5019
all 5020
v n15
* 5022 273
+ 5023 142
= 5024 4997
* 5022 17
+ 616 5026
* 5022 1
+ 493 5028
+ 5029 699
= 5027 5030
* 5022 702
* 4997 127
+ 5032 5033
* 5022 707
* 4997 5
+ 5035 5036
+ 5037 699
= 5034 5038
imp 5031 5039
imp 5025 5040
all 5041
all 5042
all 5043
all 5044
all 5045
all 5046
v n16
* 5048 273
+ 5049 142
= 5050 693
* 5048 17
+ 616 5052
* 5048 1
+ 493 5054
+ 5055 699
= 5053 5056
* 5048 702
+ 5058 704
* 5048 707
+ 5060 709
+ 5061 699
= 5059 5062
imp 5057 5063
imp 5051 5064
all 5065
all 5066
all 5067
all 5068
all 5069
all 5070
all 5071
spec 722 690 1020
spec 5072 693 5073
spec 5047 699 5074
spec 5021 142 5075
spec 4996 273 5076
spec 4972 127 5077
spec 4951 17 5078
spec 4931 5 5079
spec 4913 1 5080
mp 4900 5081 1020
mp 4470 5082 1020
mp 4897 4898 5083
intro 5084
mp 4890 4891 5085
intro 5086
mp 4877 4878 5087
intro 5088
mp 4865 4866 5089
intro 5090
mp 4852 1020 5091
intro 5092
gen 5093
mp 4472 1020 5094
intro 5095
dne 5096
mp 4831 1020 5097
intro 5098
gen 5099
mp 4475 1020 5100
intro 5101
dne 5102
mp 4812 1020 5103
intro 5104
gen 5105
mp 4478 1020 5106
intro 5107
dne 5108
mp 4795 1020 5109
intro 5110
gen 5111
mp 4481 4779 5112
intro 5113
dne 5114
intro 5115
mp 4464 1020 1020
mp 4413 5117 1020
intro 5118
mp 4466 5116 5119
mp 4460 1020 5120
intro 5121
gen 5122
mp 4415 1020 5123
intro 5124
dne 5125
intro 5126
mp 4416 1020 1020
intro 5128
intro 5129
mp 4418 1020 5130
intro 5131
dne 5132
mp 4416 5127 5133
intro 5134
mp 557 1020 1020
intro 5136
intro 5137
mp 4418 1020 5138
intro 5139
dne 5140
mp 557 5135 5141
intro 5142
mp 4420 1020 1020
intro 5144
intro 5145
mp 4422 1020 5146
intro 5147
dne 5148
= 0 127
imp 5150 89
= 2 142
imp 5152 89
all 5153
imp 5154 89
= 0 1
imp 5156 89
imp 5157 235
imp 112 5158
spec 225 0 1020
spec 5159 127 5160
spec 112 127 1020
mp 5155 5161 5162
refl 0
law 5164
subst 206 0 127 1020 5165
mp 1109 1020 5166
intro 5167
mp 5151 5163 5168
mp 999 5149 5169
mp 4419 5143 5170
mp 4444 1020 5171
intro 5172
gen 5173
mp 4425 4430 5174
intro 5175
dne 5176
mp 746 1020 5177
intro 5178
subst 371 17 0 1020 4341
subst 4337 0 17 5180 4343
mp 4272 4324 5181
subst 1820 1 5 5182 1822
subst 4259 5 1 5183 4395
mp 4255 4256 5184
intro 5185
mp 4247 4248 5186
intro 5187
mp 4237 4238 5188
intro 5189
mp 4224 4225 5190
intro 5191
mp 746 1020 5192
intro 5193
mp 4411 5179 5194
intro 5195
dne 5196
intro 5197
intro 5198
gen 5199
gen 5200
gen 5201
intro 5202
gen 5203
mp 4201 4410 5204
mp 752 4191 5205
intro 5206
+ 127 802
* 2350 5208
+ 5209 2979
+ 5 2879
* 2350 5211
+ 5212 2926
+ 5213 693
= 5210 5214
= 1 690
* 2350 699
+ 5217 273
= 1 5218
refl 692
law 5220
subst 5219 692 693 1020 5221
refl 693
law 5223
subst 5216 693 692 5222 5224
* 5218 142
+ 5209 5226
= 5227 1
* 691 150
+ 696 5229
* 692 5
+ 708 5231
+ 5232 699
+ 1161 2481
* 5217 148
+ 5234 5235
= 5236 1
+ 700 5229
+ 729 2513
+ 5239 693
+ 5240 5235
= 5241 1
* 5 142
* 5 3965
* 127 3965
+ 5245 699
+ 5244 5246
+ 5243 5247
+ 3717 5248
* 5218 17
+ 5212 5250
+ 5251 693
= 1 5252
= 5252 1
+ 5244 5245
+ 5243 5255
+ 3717 5256
+ 5257 699
* 5 2350
* 699 2350
* 17 5260
* 142 5260
+ 5261 5262
+ 2909 5263
+ 5259 5264
+ 5265 693
= 5266 1
+ 5256 699
+ 3717 5268
+ 5264 693
+ 5259 5270
+ 5259 1
= 5271 5272
= 5270 1
+ 5255 699
+ 5243 5275
+ 5263 693
+ 2909 5277
+ 2909 1
= 5278 5279
+ 5263 1
+ 5262 1
+ 5261 5282
= 5281 5283
* 693 2511
* 127 5285
+ 5286 5
+ 5287 1
+ 5286 8
= 5288 5289
all 5290
spec 23 5244 1020
spec 5291 5245 5292
spec 5284 699 5293
refl 5276
law 5295
subst 5280 5275 5247 5294 5296
+ 5264 1
+ 2909 5281
= 5298 5299
+ 2998 5
+ 5301 1
+ 2998 8
= 5302 5303
all 5304
spec 23 5243 1020
spec 5305 5255 5306
spec 5300 699 5307
subst 5274 5276 5248 5297 5308
refl 5269
law 5310
subst 5273 5268 5248 5309 5311
+ 5265 1
+ 5259 5298
= 5313 5314
* 17 2511
+ 5316 5
+ 5317 1
+ 5316 8
= 5318 5319
all 5320
spec 23 3717 1020
spec 5321 5256 5322
spec 5315 699 5323
subst 5267 5269 5249 5312 5324
+ 1 693
= 5252 5326
= 5251 1
+ 3717 5245
+ 5243 5244
+ 5329 5330
+ 5259 5262
+ 2909 5261
+ 5332 5333
= 5334 1
+ 5245 5330
+ 3717 5336
+ 5262 5333
+ 5259 5338
= 5339 5272
= 5338 1
+ 5245 5244
+ 5243 5342
+ 5262 5261
+ 2909 5344
= 5345 5279
+ 1 5262
= 5282 5347
spec 15 5245 1020
spec 5348 5244 5349
refl 5343
law 5351
subst 5346 5342 5255 5350 5352
+ 5262 5279
+ 2909 5282
= 5354 5355
* 273 5285
+ 5357 8
+ 5357 1
+ 5 5359
= 5358 5360
all 5361
spec 34 5245 1020
spec 5362 5243 5363
spec 5356 5244 5364
subst 5341 5343 5256 5353 5365
refl 5337
law 5367
subst 5340 5336 5256 5366 5368
+ 5332 1
+ 5259 5282
= 5370 5371
spec 5321 5245 5322
spec 5372 5330 5373
subst 5335 5337 5257 5369 5374
+ 5329 5231
+ 5332 5250
= 5377 5370
= 5250 1
+ 142 3965
* 5380 5
+ 273 5260
* 5382 17
= 5383 1
* 3965 5
+ 493 5385
* 5260 17
+ 729 5387
= 5388 1
+ 5243 5385
+ 2909 5387
= 5391 5279
= 5387 1
* 273 3842
* 17 2350
* 699 5395
= 5396 1
* 2115 690
spec 3070 690 3071
* 460 690
* 802 2350
* 1 2350
= 5401 5402
refl 5400
law 5404
subst 5403 460 2115 2134 5405
= 1 5401
spec 3118 690 3119
subst 5407 5400 5394 5408 5405
subst 5397 5400 5398 5406 5409
subst 5397 5398 5244 5399 5410
* 273 2433
* 699 2351
= 5413 1001
= 2515 5402
spec 66 690 1020
spec 5415 5 5416
refl 5412
law 5418
subst 5414 2433 3842 5417 5419
* 5260 1
* 699 2515
= 5421 5422
spec 2958 690 2959
spec 5423 5 5424
subst 5393 5412 5394 5420 5425
subst 5393 5394 5244 5411 5426
refl 5390
law 5428
subst 5392 5385 5244 5427 5429
+ 1 5387
= 5388 5431
spec 3054 5 3055
refl 5386
law 5434
subst 5432 493 5243 5433 5435
subst 5389 5390 5330 5430 5436
* 5382 1
+ 462 5421
= 5438 5439
+ 699 5
* 5441 1
+ 1001 59
= 5442 5443
all 5444
spec 80 142 1020
spec 5445 3965 5446
spec 5440 5 5447
subst 5384 5386 5330 5437 5448
= 5250 2926
= 5218 1
+ 3965 142
+ 5260 1
+ 1 5260
= 5453 5454
spec 15 3965 1020
spec 5455 142 5456
= 5218 2129
spec 5415 273 5416
subst 5458 691 3965 5459 5221
subst 5451 5452 5380 5457 5460
refl 5231
law 5462
subst 5450 692 5380 5461 5463
subst 5379 5381 5330 5449 5464
refl 5376
law 5466
subst 5378 5231 5330 5465 5467
+ 1 5250
= 5251 5469
= 5212 1
* 690 3098
+ 5 3175
* 2350 5473
= 5474 1
* 690 3096
+ 697 5476
* 2350 3175
+ 2513 5478
= 5479 1
+ 3717 5476
+ 5259 5478
= 5482 5272
= 5478 1
* 127 691
* 142 5217
= 5486 495
refl 5485
law 5488
subst 5487 691 3965 5459 5489
* 3494 273
* 3621 1
* 142 2515
= 5492 5493
* 460 1
* 273 59
= 5495 5496
all 5497
spec 86 127 1020
spec 5498 690 5499
spec 5494 273 5500
* 2767 273
* 2777 699
= 5503 2089
spec 5415 127 5416
refl 5502
law 5506
subst 5504 2767 3494 5505 5507
= 1 5503
* 2777 1
* 2350 495
= 5510 5511
* 2544 1
* 2511 59
= 5513 5514
all 5515
spec 86 690 1020
spec 5516 127 5517
spec 5512 273 5518
subst 5509 5502 5476 5519 5507
subst 5484 5502 5491 5508 5520
subst 5484 5491 5485 5501 5521
subst 5484 5485 5245 5490 5522
refl 5481
law 5524
subst 5483 5476 5245 5523 5525
+ 1 5478
= 5479 5527
spec 5415 1 5416
refl 5477
law 5530
subst 5528 697 3717 5529 5531
subst 5480 5481 5329 5526 5532
* 2511 8
+ 2544 2546
= 5534 5535
all 5536
spec 74 690 1020
spec 5537 1 5538
spec 4108 3096 5539
subst 5475 5477 5329 5533 5540
= 5212 2515
= 5211 8
spec 2090 127 2091
refl 707
law 5545
subst 5543 706 3096 5544 5546
refl 708
law 5548
subst 5542 707 3098 5547 5549
subst 5471 5472 5329 5541 5550
refl 5232
law 5552
subst 5470 708 5329 5551 5553
subst 5328 5376 5331 5468 5554
subst 5328 5331 5257 5375 5555
refl 5233
law 5557
subst 5327 5232 5257 5556 5558
subst 5254 5258 5249 5325 5559
subst 5253 5233 5249 5560 5558
+ 5243 699
+ 3717 5562
+ 5563 5255
+ 2909 693
+ 5259 5565
+ 5566 5263
= 5567 1
+ 5562 5255
+ 3717 5569
+ 5565 5263
+ 5259 5571
= 5572 5272
= 5571 1
+ 699 5255
+ 5243 5575
+ 693 5263
+ 2909 5577
= 5578 5279
= 5577 1
+ 699 5245
+ 5244 5581
+ 693 5262
+ 5261 5583
+ 5261 1
= 5584 5585
= 3531 5326
spec 15 699 1020
spec 5587 5245 5588
refl 5582
law 5590
subst 5586 5581 5246 5589 5591
+ 693 5585
+ 5261 3531
= 5593 5594
+ 690 8
+ 690 1
+ 5 5597
= 5596 5598
all 5599
spec 34 699 1020
spec 5600 5244 5601
spec 5595 5245 5602
subst 5580 5582 5247 5592 5603
refl 5576
law 5605
subst 5579 5575 5247 5604 5606
+ 5565 1
+ 2909 3531
= 5608 5609
spec 5305 699 5306
spec 5610 5255 5611
subst 5574 5576 5248 5607 5612
refl 5570
law 5614
subst 5573 5569 5248 5613 5615
+ 5566 1
+ 5259 5608
= 5617 5618
spec 5321 5562 5322
spec 5619 5255 5620
subst 5568 5570 5249 5616 5621
+ 5563 5229
+ 5566 5235
= 5624 5617
= 5235 1
* 3965 875
* 5260 827
= 5628 1
* 3965 127
+ 5385 5630
* 5260 142
+ 5387 5632
= 5633 1
+ 5244 5630
+ 5261 5632
= 5636 5585
= 5632 1
* 273 3494
* 699 3621
= 5640 1
* 3096 690
* 3175 1
* 142 1001
= 5643 5644
spec 5498 273 5499
spec 5645 690 5646
* 706 690
* 2879 2350
= 5649 5402
refl 5648
law 5651
subst 5650 706 3096 5544 5652
= 1 5649
* 2879 1
* 699 495
= 5655 5656
spec 2958 127 2959
spec 5657 690 5658
subst 5654 5648 5639 5659 5652
subst 5641 5648 5642 5653 5660
subst 5641 5642 5245 5647 5661
* 273 2767
* 699 2777
= 5664 1001
refl 5663
law 5666
subst 5665 2767 3494 5505 5667
spec 5423 127 5424
subst 5638 5663 5639 5668 5669
subst 5638 5639 5245 5662 5670
refl 5635
law 5672
subst 5637 5630 5245 5671 5673
+ 1 5632
= 5633 5675
refl 5631
law 5677
subst 5676 5385 5244 5427 5678
subst 5634 5635 5255 5674 5679
* 5260 25
+ 5387 5421
= 5681 5682
* 5285 8
* 5285 5
* 5285 1
+ 5685 5686
= 5684 5687
all 5688
spec 74 3965 1020
spec 5689 5 5690
spec 5683 127 5691
subst 5629 5631 5255 5680 5692
* 3965 150
* 5260 148
= 5695 5421
spec 2072 5 2073
refl 5694
law 5698
subst 5696 150 875 5697 5699
* 1 148
= 5235 5701
refl 5229
law 5703
subst 5702 691 3965 5459 5704
subst 5626 5694 5627 5700 5705
subst 5626 5627 5255 5693 5706
refl 5623
law 5708
subst 5625 5229 5255 5707 5709
+ 1 5235
= 5241 5711
= 5240 1
+ 3717 5243
+ 5714 699
+ 5259 2909
+ 5716 1
+ 5259 5279
= 5717 5718
spec 5321 5243 5322
spec 5719 699 5720
= 5240 5326
= 5239 1
+ 5243 3717
+ 1 2909
= 5279 5725
spec 15 5243 1020
spec 5726 3717 5727
+ 5243 697
+ 2909 2513
= 5730 5279
refl 5729
law 5732
subst 5731 697 3717 5529 5733
+ 1 2513
= 5239 5735
refl 698
law 5737
subst 5736 493 5243 5433 5738
subst 5723 5729 5724 5734 5739
subst 5723 5724 5714 5728 5740
refl 700
law 5742
subst 5722 698 5714 5741 5743
subst 5713 5715 5563 5721 5744
refl 5238
law 5746
subst 5712 700 5563 5745 5747
subst 5242 5623 5564 5710 5748
subst 5242 5564 5249 5622 5749
subst 5242 5249 5233 5561 5750
= 5236 5711
refl 5230
law 5753
subst 5752 696 700 1020 5754
subst 5237 5238 5233 5751 5755
* 17 690
+ 2412 5245
+ 5757 5758
+ 5244 5759
= 1 5236
+ 5757 2412
+ 5762 5255
* 127 2350
+ 5764 2483
+ 5765 5263
= 5766 1
+ 5244 5758
+ 5757 5768
+ 5764 5585
+ 5764 1
+ 5261 5771
= 5770 5772
* 142 2511
+ 5774 8
+ 5774 1
+ 5 5776
= 5775 5777
all 5778
spec 34 5757 1020
spec 5779 5244 5780
spec 5773 5758 5781
+ 2412 5255
+ 5757 5783
+ 2483 5263
+ 5764 5785
= 5786 5771
+ 2483 5585
+ 2483 1
+ 5261 5789
= 5788 5790
+ 2683 8
+ 2683 1
+ 5 5793
= 5792 5794
all 5795
spec 34 2412 1020
spec 5796 5244 5797
spec 5791 5245 5798
refl 5784
law 5800
subst 5787 5783 5768 5799 5801
+ 5765 1
+ 5764 5789
= 5803 5804
+ 5774 5
+ 5806 1
= 5807 5775
all 5808
spec 23 5757 1020
spec 5809 2412 5810
spec 5805 5255 5811
subst 5767 5784 5769 5802 5812
subst 5767 5769 5760 5782 5813
+ 5762 5229
+ 5765 5235
= 5816 5803
refl 5815
law 5818
subst 5817 5229 5255 5707 5819
= 5234 1
+ 2412 5757
+ 1 2483
= 5789 5823
spec 15 2412 1020
spec 5824 5757 5825
+ 2412 695
+ 2483 2481
= 5828 5789
spec 5415 17 5416
refl 5827
law 5831
subst 5829 695 5757 5830 5832
= 5234 4986
spec 3054 127 3055
refl 696
law 5836
subst 5834 616 2412 5835 5837
subst 5821 5827 5822 5833 5838
subst 5821 5822 5762 5826 5839
subst 5752 696 5762 5840 5754
subst 5237 5815 5763 5820 5841
subst 5237 5763 5760 5814 5842
subst 5761 5230 5760 5843 5754
+ 5244 5757
+ 5845 5758
+ 5261 5764
+ 5847 1
= 5848 5772
spec 5291 5757 5292
spec 5849 5758 5850
* 692 127
+ 5845 5852
+ 5847 5226
= 5854 5848
= 5226 1
* 5380 127
* 5382 142
= 5858 1
+ 616 5630
+ 1161 5632
= 5861 1
+ 2412 5630
+ 2483 5632
= 5864 5789
refl 5863
law 5866
subst 5865 5630 5245 5671 5867
= 5861 5675
refl 5860
law 5870
subst 5869 616 2412 5835 5871
subst 5862 5863 5758 5868 5872
spec 5440 127 5447
subst 5859 5860 5758 5873 5874
= 5226 2979
refl 5852
law 5877
subst 5876 692 5380 5461 5878
subst 5856 5857 5758 5875 5879
refl 5853
law 5881
subst 5855 5852 5758 5880 5882
+ 1 5226
= 5227 5884
= 5209 1
+ 2115 17
* 690 5887
+ 2120 127
* 2350 5889
= 5890 1
* 690 2115
+ 5892 695
* 2350 2120
+ 5894 2481
= 5895 1
+ 5244 695
+ 5261 2481
= 5898 5585
refl 5897
law 5900
subst 5899 695 5757 5830 5901
= 5895 4986
= 5894 1
* 5 691
* 17 5217
= 5906 70
refl 5905
law 5908
subst 5907 691 3965 5459 5909
* 3842 273
* 5395 1
* 17 2515
= 5912 5913
spec 2734 690 2735
spec 5914 273 5915
* 2433 273
* 2351 699
= 5918 2089
refl 5917
law 5920
subst 5919 2433 3842 5417 5921
= 1 5918
* 2351 1
* 2350 70
= 5924 5925
spec 5516 5 5517
spec 5926 273 5927
subst 5923 5917 5892 5928 5921
subst 5904 5917 5911 5922 5929
subst 5904 5911 5905 5916 5930
subst 5904 5905 5244 5910 5931
refl 5893
law 5933
subst 5903 5892 5244 5932 5934
subst 5896 5897 5845 5902 5935
* 2350 2121
+ 5894 2515
= 5937 5938
spec 5537 2115 5538
spec 5939 17 5940
subst 5891 5893 5845 5936 5941
= 5209 2515
= 5208 1
+ 17 2115
spec 1465 2115 1466
= 5208 128
refl 702
law 5948
subst 5947 460 2115 2134 5949
subst 5944 5945 5887 5946 5950
refl 703
law 5952
subst 5943 702 5887 5951 5953
subst 5886 5888 5845 5942 5954
+ 703 5852
refl 5956
law 5957
subst 5885 703 5845 5955 5958
subst 5228 5853 5846 5883 5959
subst 5228 5846 5760 5851 5960
subst 5228 5760 5230 5844 5961
subst 5228 5230 5233 5756 5962
subst 5215 692 693 5225 5963
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
gen 5970
gen 5971
gen 5972
gen 5973
gen 5974
mp 723 5207 5975
intro 5976
mp 674 1020 1020
intro 5978
intro 5979
mp 676 1020 5980
intro 5981
dne 5982
mp 260 1020 1020
intro 5984
intro 5985
mp 673 5983 5986
intro 5987
dne 5988
mp 260 1020 5989
mp 285 1020 1020
intro 5991
intro 5992
mp 676 1020 5993
intro 5994
dne 5995
mp 285 1020 5996
mp 291 1020 1020
intro 5998
intro 5999
mp 293 1020 6000
intro 6001
dne 6002
mp 288 1020 1020
intro 6004
intro 6005
mp 290 6003 6006
intro 6007
dne 6008
spec 287 1 6009
mp 281 6010 1020
mp 285 6011 1020
intro 6012
intro 6013
gen 6014
mp 679 5997 6015
intro 6016
mp 682 5990 6017
intro 6018
intro 6019
gen 6020
gen 6021
gen 6022
mp 689 5977 6023
intro 6024
imp 370 206
+ 163 1
= 6027 142
imp 6028 89
imp 557 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 376 6034
imp 6035 89
imp 6026 6036
imp 6037 89
imp 6038 89
all 6039
= 356 273
imp 6041 89
imp 355 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 401 6047
imp 6048 89
imp 576 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
spec 584 17 1020
spec 6054 5 6055
+ 273 495
= 494 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
spec 6062 1 1020
+ 5 70
+ 127 4249
= 6066 6067
spec 659 0 1020
= 448 1
+ 163 17
= 6071 1
+ 142 4239
= 1 6073
= 6073 1
add0 127
law 6076
= 6073 143
refl 6067
law 6079
subst 6078 4249 0 4370 6080
subst 6075 1817 127 6077 6081
subst 6074 6067 127 6082 6080
imp 370 4732
+ 377 17
= 6085 142
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 888 6090
imp 6091 89
imp 376 6092
imp 6093 89
imp 6084 6094
imp 6095 89
imp 1109 395
= 162 273
imp 6098 89
imp 625 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 999 6104
imp 6105 89
imp 6097 6106
imp 6107 89
imp 1109 1306
= 1112 273
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 557 6114
imp 6115 89
imp 999 6116
imp 6117 89
imp 6109 6118
imp 6119 89
imp 6120 6028
imp 6108 6121
imp 1082 395
+ 729 1
= 6124 699
imp 6125 89
imp 2374 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 1088 6131
imp 6132 89
imp 6123 6133
imp 6134 89
imp 1082 1327
= 1089 699
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 625 6141
imp 6142 89
imp 1088 6143
imp 6144 89
imp 6136 6145
imp 6146 89
imp 6147 627
imp 6135 6148
all 6149
= 559 693
imp 6151 89
imp 557 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 376 6157
imp 6158 89
imp 553 6159
imp 6160 89
= 1 699
imp 370 6162
= 378 693
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 355 6168
imp 6169 89
imp 376 6170
imp 6171 89
imp 6163 6172
imp 6173 89
= 356 699
imp 6174 6175
imp 6161 6176
all 6177
all 6178
spec 655 127 1020
spec 6179 17 6180
spec 6150 1 6181
spec 6122 5 6182
mp 6038 6183 1020
mp 6096 6184 1020
subst 6072 127 6067 6083 6185
+ 2926 5
= 1 6071
= 6071 42
refl 406
law 6190
subst 6189 70 2926 2969 6191
subst 6188 406 6187 6192 6191
+ 5 2926
spec 1462 2926 3916
= 448 25
refl 6066
law 6197
subst 6196 70 2926 2969 6198
subst 6070 6194 6187 6195 6199
subst 6070 6187 406 6193 6200
subst 6070 406 6067 6186 6201
mp 6068 6069 6202
intro 6203
mp 661 6065 6204
intro 6205
mp 6064 1020 6206
intro 6207
gen 6208
mp 6040 6056 6209
intro 6210
dne 6211
intro 6212
gen 6213
gen 6214
gen 6215
mp 668 6025 6216
intro 6217
imp 1109 370
+ 616 1
= 6220 273
imp 6221 89
imp 625 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 999 6227
imp 6228 89
imp 6219 6229
imp 6230 89
imp 6120 563
imp 6231 6232
imp 999 6233
imp 6147 630
imp 6135 6235
imp 1088 6236
all 6237
imp 6175 89
imp 355 6239
imp 6240 89
imp 6174 6241
imp 6161 6242
imp 376 6243
all 6244
all 6245
spec 649 127 1020
spec 6246 17 6247
spec 6238 5 6248
spec 6234 1 6249
= 0 17
imp 6251 89
spec 5159 17 5160
mp 1382 6253 1384
subst 206 0 17 1020 5165
mp 370 1020 6255
intro 6256
mp 6252 6254 6257
mp 376 6250 6258
mp 570 6259 1020
mp 389 6260 1020
mp 357 1020 1020
intro 6262
intro 6263
mp 359 6261 6264
intro 6265
dne 6266
mp 357 1020 6267
intro 6268
+ 558 5
= 6270 1
mp 372 1020 1020
intro 6272
intro 6273
mp 388 1020 6274
intro 6275
dne 6276
mp 370 6277 1020
spec 3 1 1020
= 6270 13
= 558 1
* 0 5
spec 49 5 1020
= 558 2926
refl 69
law 6285
subst 6284 17 0 1020 6286
subst 6281 6282 0 6283 6287
refl 356
law 6289
subst 6280 69 0 6288 6290
subst 6271 2 1 6279 6291
subst 6271 1 127 6278 6292
mp 357 1020 6293
intro 6294
mp 4411 6269 6295
intro 6296
dne 6297
intro 6298
intro 6299
gen 6300
gen 6301
gen 6302
gen 6303
mp 656 6218 6304
intro 6305
mp 567 1020 1020
intro 6307
intro 6308
mp 569 1020 6309
intro 6310
dne 6311
mp 376 6312 1020
= 6270 142
imp 6314 89
imp 1232 6315
imp 6316 89
+ 495 17
= 6318 273
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 1232 6323
imp 6324 89
imp 615 6320
imp 6326 89
+ 1161 1
= 6328 699
imp 6329 89
imp 2374 6330
imp 6331 89
= 5 17
imp 6333 89
imp 1810 6334
+ 616 5
= 6336 273
imp 6337 89
imp 4464 6338
imp 6339 89
+ 1161 17
= 6341 699
imp 6342 89
imp 4586 6343
imp 6344 89
+ 460 1
= 6346 699
imp 6347 89
imp 2374 6348
imp 6349 89
= 142 5
imp 6351 633
imp 6352 89
imp 6350 6353
imp 6345 6354
= 590 693
imp 6356 89
all 6357
imp 6358 89
+ 4923 127
= 6360 693
imp 6361 89
imp 6359 6362
imp 6363 89
+ 731 1
= 6365 693
imp 6366 89
imp 2432 6367
imp 6368 89
= 273 5
imp 6370 1811
imp 6371 89
imp 6369 6372
imp 6364 6373
all 6374
= 611 690
imp 6376 89
all 6377
imp 6378 89
+ 4942 17
= 6380 690
imp 6381 89
imp 6379 6382
imp 6383 89
= 7 690
imp 6385 89
all 6386
imp 6387 89
+ 709 1
= 6389 690
imp 6390 89
imp 6388 6391
imp 6392 89
= 699 5
imp 6394 633
imp 6395 89
imp 6393 6396
imp 6384 6397
all 6398
all 6399
= 611 2350
imp 6401 89
all 6402
imp 6403 89
= 3466 2350
imp 6405 89
imp 6404 6406
imp 6407 89
= 7 2350
imp 6409 89
all 6410
imp 6411 89
+ 2433 1
= 6413 2350
imp 6414 89
imp 6412 6415
imp 6416 89
imp 6417 635
imp 6408 6418
all 6419
all 6420
all 6421
= 617 2511
imp 6423 89
imp 615 6424
imp 6425 89
= 626 2511
imp 6427 89
imp 625 6428
imp 6429 89
imp 6430 635
imp 6426 6431
all 6432
all 6433
all 6434
all 6435
spec 642 273 1020
spec 6436 142 6437
spec 6422 127 6438
spec 6400 5 6439
spec 6375 1 6440
spec 6355 17 6441
mp 6340 6442 1020
mp 6327 6443 1020
mp 6333 1020 1020
intro 6445
intro 6446
mp 6335 6444 6447
intro 6448
dne 6449
subst 6332 5 17 6450 1020
intro 6451
mp 615 1020 1020
mp 6319 6453 1020
intro 6454
mp 6327 6452 6455
mp 621 1020 6456
intro 6457
gen 6458
mp 6321 1020 6459
intro 6460
dne 6461
intro 6462
mp 6322 1020 1020
intro 6464
intro 6465
mp 6324 1020 6466
intro 6467
dne 6468
mp 6322 6463 6469
intro 6470
mp 1232 1020 1020
intro 6472
intro 6473
mp 6324 1020 6474
intro 6475
dne 6476
mp 1232 6471 6477
intro 6478
= 5 142
imp 1109 6480
imp 999 6325
imp 6482 89
imp 6481 6483
mp 6482 1020 1020
intro 6485
intro 6486
mp 6484 1020 6487
intro 6488
dne 6489
mp 999 6490 1020
mp 6325 6479 6491
intro 6492
mp 560 1020 1020
intro 6494
intro 6495
mp 562 1020 6496
intro 6497
dne 6498
mp 560 6493 6499
intro 6500
mp 562 1020 5138
intro 6502
dne 6503
mp 557 6501 6504
intro 6505
mp 563 6506 1020
mp 6317 1020 6507
intro 6508
gen 6509
mp 565 6313 6510
intro 6511
dne 6512
intro 6513
intro 6514
intro 6515
gen 6516
gen 6517
gen 6518
gen 6519
mp 650 6306 6520
intro 6521
= 273 208
imp 6523 89
all 6524
spec 326 142 1020
spec 1376 142 1377
mp 1366 6527 1385
intro 6453
intro 6529
mp 620 1020 6530
intro 6531
dne 6532
mp 615 6528 6533
mp 1088 6526 6534
= 142 17
imp 631 89
imp 6536 6537
imp 6538 89
= 590 6
imp 6540 89
all 6541
imp 6542 89
* 208 142
+ 6544 127
= 6545 699
imp 6546 89
imp 6543 6547
imp 6548 89
* 208 17
+ 6550 5
= 6551 699
imp 6552 89
imp 188 6553
imp 6554 89
= 128 273
imp 6556 89
all 6557
imp 6558 89
= 1672 127
imp 6560 89
all 6561
imp 6562 89
= 8 699
imp 6564 89
all 6565
imp 6566 89
= 273 1
imp 6567 6568
imp 4590 6569
spec 229 142 1020
spec 6570 17 6571
= 611 183
imp 6573 89
all 6574
imp 6575 89
* 6 127
+ 6577 17
= 6578 693
+ 58 142
= 6580 693
= 8 142
imp 6582 89
all 6583
imp 6584 89
imp 6581 6585
imp 6579 6586
imp 6576 6587
= 590 333
imp 6589 89
all 6590
imp 6591 89
* 183 5
+ 6593 127
= 6594 690
* 183 1
+ 6596 273
= 6597 690
imp 6598 219
imp 6595 6599
imp 6592 6600
all 6601
+ 591 1
= 6603 589
imp 6604 89
all 6605
imp 6606 89
* 333 5
+ 6608 142
= 6609 2350
+ 338 17
= 6611 2350
imp 6612 219
imp 6610 6613
imp 6607 6614
all 6615
all 6616
= 597 2511
= 600 2511
imp 6619 219
imp 6618 6620
imp 595 6621
all 6622
all 6623
all 6624
= 597 4813
= 600 4813
imp 6627 219
imp 6626 6628
imp 595 6629
all 6630
all 6631
all 6632
all 6633
spec 609 699 1020
spec 6634 1 6635
spec 6625 5 6636
spec 6617 127 6637
spec 6602 17 6638
spec 6588 142 6639
mp 188 6640 1020
mp 6552 6641 1020
mp 6546 6642 1020
mp 6563 6572 6643
= 6603 183
imp 6645 89
all 6646
imp 6647 89
* 6 273
+ 6649 142
= 6650 693
+ 58 17
= 6652 693
imp 6653 6567
imp 6651 6654
imp 6648 6655
+ 4567 1
= 6657 333
imp 6658 89
all 6659
imp 6660 89
+ 6593 273
= 6662 690
+ 6596 127
= 6664 690
imp 6665 219
imp 6663 6666
imp 6661 6667
all 6668
s 693
+ 6670 1
= 6671 589
imp 6672 89
all 6673
imp 6674 89
+ 6608 699
= 6676 2350
imp 6677 6613
imp 6675 6678
all 6679
all 6680
spec 6625 127 6636
spec 6681 5 6682
spec 6669 142 6683
spec 6656 17 6684
mp 6543 6685 1020
mp 6546 6686 1020
mp 6552 6687 1020
mp 6559 6644 6688
mp 6536 1020 6689
+ 6544 5
= 6545 6691
= 2071 42
imp 6693 6536
= 2129 13
imp 6695 6370
all 6696
spec 46 127 1020
spec 6697 5 6698
spec 6694 6544 6699
= 6650 1
= 693 1
= 6578 6652
refl 142
law 6704
subst 1327 142 17 6689 6705
refl 6551
law 6707
subst 6703 17 142 6706 6708
= 1 6578
subst 6710 6551 699 1020 6708
subst 6702 6551 6691 6709 6711
subst 6701 699 6691 6712 1020
mp 6692 6700 6713
mp 631 6690 6714
intro 6715
intro 6716
mp 6552 1020 1020
intro 6718
intro 6719
mp 6554 1020 6720
intro 6721
dne 6722
mp 6552 6717 6723
intro 6724
mp 188 1020 1020
intro 6726
intro 6727
mp 6554 1020 6728
intro 6729
dne 6730
mp 188 6725 6731
intro 6732
+ 2738 17
= 6734 693
imp 6735 89
imp 1448 6736
imp 6737 89
subst 6738 273 208 1020 1020
mp 6555 6733 6739
intro 6740
mp 6546 1020 1020
intro 6742
intro 6743
mp 6548 1020 6744
intro 6745
dne 6746
mp 6546 6741 6747
intro 6748
mp 6543 1020 1020
intro 6750
intro 6751
mp 6548 1020 6752
intro 6753
dne 6754
mp 6543 6749 6755
intro 6756
= 6603 5
imp 6758 89
all 6759
imp 6760 89
+ 2044 142
= 6762 693
imp 6763 89
imp 6761 6764
imp 6765 89
subst 6766 273 208 1020 1020
mp 6549 6757 6767
mp 6539 1020 6768
intro 6769
gen 6770
mp 6525 6535 6771
intro 6772
dne 6773
intro 6774
intro 6775
gen 6776
gen 6777
gen 6778
gen 6779
gen 6780
gen 6781
mp 643 6522 6782
intro 6783
* 591 17
+ 6785 142
s 6786
+ 6787 1
= 6788 6786
imp 6789 89
all 6790
imp 6791 89
spec 196 597 1020
* 591 5
+ 6794 127
+ 6795 1
= 6796 6786
imp 6797 89
all 6798
imp 6799 89
= 6788 6795
imp 6801 89
all 6802
imp 6803 89
* 4567 127
+ 6805 273
s 6806
+ 6807 1
* 4567 17
+ 6809 142
= 6808 6810
imp 6811 89
all 6812
imp 6813 89
+ 6810 1
= 6815 5
imp 6816 89
all 6817
imp 6818 89
= 6808 5
imp 6820 89
all 6821
imp 6822 89
imp 6819 6823
imp 6814 6824
* 6670 142
+ 6826 699
s 6827
+ 6828 1
= 6829 17
imp 6830 89
all 6831
imp 6832 89
= 6829 5
imp 6834 89
all 6835
imp 6836 89
imp 123 6837
imp 6833 6838
all 6839
s 597
spec 140 6841 1020
spec 6840 600 6842
spec 6825 597 6843
+ 6785 591
+ 6845 1
= 6846 6795
imp 6847 89
all 6848
imp 6849 89
= 6788 6845
imp 6851 89
all 6852
imp 6853 89
+ 6805 4567
= 6808 6855
imp 6856 89
all 6857
imp 6858 89
+ 6855 1
= 6860 5
imp 6861 89
all 6862
imp 6863 89
imp 6864 6823
imp 6859 6865
+ 596 589
spec 6840 6867 6842
spec 6866 600 6868
+ 6785 589
+ 6870 1
= 6871 6845
imp 6872 89
all 6873
imp 6874 89
= 6788 6870
imp 6876 89
all 6877
imp 6878 89
+ 6805 591
= 6808 6880
imp 6881 89
all 6882
imp 6883 89
+ 6880 1
= 6885 5
imp 6886 89
all 6887
imp 6888 89
imp 6889 6823
imp 6884 6890
+ 596 333
spec 6840 6892 6842
spec 6891 6867 6893
= 6841 6892
= 6787 1
imp 6896 6823
spec 125 6841 1020
spec 6897 6892 6898
= 1 6870
addS 596 127
law 6901
refl 6892
law 6903
subst 6900 6892 6841 6902 6904
mp 6895 6899 6905
mp 6879 6894 6906
+ 6785 1
= 6908 6785
imp 6909 89
all 6910
imp 6911 89
+ 6805 1
= 6913 6805
imp 6914 89
all 6915
imp 6916 89
+ 6805 5
= 6885 6918
imp 6919 89
all 6920
imp 6921 89
imp 6761 6922
imp 6917 6923
+ 6826 1
= 6925 6826
imp 6926 89
all 6927
imp 6928 89
+ 6826 17
+ 6930 1
+ 6826 5
= 6931 6932
imp 6933 89
all 6934
imp 6935 89
imp 123 6936
imp 6929 6937
all 6938
s 690
* 6940 273
+ 6941 1
= 6942 127
imp 6943 89
all 6944
imp 6945 89
+ 6941 17
+ 6947 1
= 6948 150
imp 6949 89
all 6950
imp 6951 89
imp 123 6952
imp 6946 6953
all 6954
all 6955
spec 159 596 1020
spec 6956 596 6957
spec 6939 333 6958
spec 6924 589 6959
spec 107 596 1020
mp 6912 6960 6961
mp 595 6962 1020
mp 6875 6907 6963
mp 6854 6869 6964
+ 6794 1
= 6966 6795
imp 6967 89
all 6968
imp 6969 89
= 6846 6794
imp 6971 89
all 6972
imp 6973 89
= 6860 6809
imp 6975 89
all 6976
imp 6977 89
+ 6809 1
= 6979 5
imp 6980 89
all 6981
imp 6982 89
imp 6983 6864
imp 6978 6984
+ 6826 6670
+ 6986 1
= 6987 17
imp 6988 89
all 6989
imp 6990 89
= 6987 5
imp 6992 89
all 6993
imp 6994 89
imp 123 6995
imp 6991 6996
all 6997
spec 140 6867 1020
spec 6998 599 6999
spec 6985 600 7000
* 591 183
+ 7002 1
= 7003 6794
imp 7004 89
all 7005
imp 7006 89
= 6846 7002
imp 7008 89
all 7009
imp 7010 89
* 4567 333
= 6860 7012
imp 7013 89
all 7014
imp 7015 89
+ 7012 1
= 7017 5
imp 7018 89
all 7019
imp 7020 89
imp 7021 6864
imp 7016 7022
* 589 6
spec 6998 7024 6999
spec 7023 599 7025
= 6867 7024
= 6845 1
imp 7028 6864
spec 125 6867 1020
spec 7029 7024 7030
= 1 7002
mulS 589 5
law 7033
refl 7024
law 7035
subst 7032 7024 6867 7034 7036
mp 7027 7031 7037
mp 7011 7026 7038
= 6603 591
imp 7040 89
all 7041
imp 7042 89
= 6657 4567
imp 7044 89
all 7045
imp 7046 89
* 4567 5
= 7017 7048
imp 7049 89
all 7050
imp 7051 89
imp 1448 7052
imp 7047 7053
= 6671 6670
imp 7055 89
all 7056
imp 7057 89
* 6670 17
+ 7059 1
* 6670 5
= 7060 7061
imp 7062 89
all 7063
imp 7064 89
imp 123 7065
imp 7058 7066
all 7067
+ 6940 1
= 7069 127
imp 7070 89
all 7071
imp 7072 89
* 6940 17
+ 7074 1
= 7075 163
imp 7076 89
all 7077
imp 7078 89
imp 123 7079
imp 7073 7080
all 7081
all 7082
spec 172 589 1020
spec 7083 589 7084
spec 7068 6 7085
spec 7054 1 7086
spec 107 589 1020
mp 7043 7087 7088
mp 201 7089 1020
mp 7007 7039 7090
mp 6974 7001 7091
= 600 600
spec 6968 17 1020
refl 600
law 7095
mp 7093 7094 7096
intro 7097
mp 6970 7092 7098
mp 6850 6965 7099
mp 6804 6844 7100
= 600 597
= 6795 1
imp 7103 6819
spec 125 600 1020
spec 7104 597 7105
= 1 6786
refl 597
law 7108
subst 7107 597 273 1020 7109
subst 7103 273 597 7110 1020
mp 7102 7106 7111
mp 6800 7101 7112
mp 6792 6793 7113
intro 7114
imp 219 89
spec 587 1 1020
spec 586 5 7117
mp 7116 7118 1020
mp 201 7115 7119
intro 7120
dne 7121
intro 7122
intro 7123
intro 7124
gen 7125
gen 7126
gen 7127
gen 7128
gen 7129
gen 7130
mp 610 6784 7131
intro 7132
imp 1820 89
spec 225 1 1020
spec 224 5 7135
imp 1578 1409
spec 221 5 1020
spec 7137 1 7138
mp 215 7139 1020
mp 219 7136 7140
imp 632 136
spec 125 5 1020
spec 7142 1 7143
subst 1820 1 5 1020 1822
mp 119 7144 7145
mp 123 1020 7146
intro 7147
mp 7134 7141 7148
intro 7149
gen 7150
gen 7151
mp 588 7133 7152
intro 7153
= 356 142
imp 7155 89
imp 355 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 235 7164
spec 368 5 1020
spec 7165 1 7166
spec 5159 1 5160
spec 112 1 1020
mp 112 7168 7169
subst 206 0 1 1020 5165
mp 206 1020 7171
intro 7172
mp 5157 7170 7173
mp 235 7167 7174
imp 6040 89
imp 1109 206
imp 630 89
all 7178
imp 7179 89
imp 999 7180
imp 7181 89
imp 7177 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
spec 7185 5 1020
imp 563 6231
imp 630 6135
all 7190
imp 6241 6161
all 7192
all 7193
spec 574 127 1020
spec 7194 17 7195
spec 7191 5 7196
spec 7189 1 7197
mp 360 7198 1020
mp 570 7188 7199
intro 7200
mp 7187 1020 7201
intro 7202
gen 7203
mp 362 1020 7204
intro 7205
dne 7206
mp 7176 1020 7207
intro 7208
gen 7209
mp 365 7175 7210
intro 7211
dne 7212
mp 583 1020 7213
intro 7214
= 0 0
imp 206 7216
+ 4252 1
= 7218 17
imp 7219 89
imp 405 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 235 7225
imp 7226 89
imp 7217 7227
imp 7228 89
spec 581 0 1020
intro 5165
mp 7217 1020 7231
imp 235 5157
spec 204 0 1020
spec 7233 1 7234
mp 235 7235 1020
mp 5156 7236 1823
intro 7237
dne 7238
intro 7239
mp 7226 7232 7240
intro 7241
mp 7229 7230 7242
intro 7243
mp 583 1020 7244
intro 7245
mp 207 7215 7246
intro 7247
dne 7248
gen 7249
gen 7250
mp 585 7154 7251
intro 7252
spec 7233 17 7234
= 231 183
imp 7255 89
all 7256
imp 7257 89
imp 201 235
imp 7258 7259
spec 1066 208 1067
spec 7260 17 7261
spec 1074 1 1075
mp 112 7263 7169
mp 331 7262 7264
mp 359 1020 1207
intro 7266
dne 7267
mp 355 7265 7268
mp 376 7254 7269
mp 6251 7270 5180
intro 7271
dne 7272
intro 7273
mp 553 1020 7274
spec 564 1 1020
mp 360 7276 1020
intro 7277
intro 7278
mp 567 7275 7279
intro 7280
intro 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 575 7253 7286
intro 7287
+ 127 69
+ 0 70
= 7289 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
spec 458 1 1020
spec 457 5 7298
= 895 7290
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
+ 142 70
= 7289 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
+ 142 163
= 7315 1248
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
+ 17 377
= 1240 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
= 7315 7323
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7330 7337
imp 7322 7338
+ 273 493
= 7340 505
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
= 7340 496
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 503 7354
imp 7347 7355
all 7356
spec 491 1 1020
spec 490 5 7358
spec 7357 17 7359
spec 7339 0 7360
imp 7330 1255
spec 515 1 1020
spec 514 17 7363
spec 7362 5 7364
imp 1792 7330
imp 4276 7366
= 377 699
imp 7368 89
all 7369
imp 7370 89
= 1757 4697
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 503
imp 7371 7379
all 7380
spec 525 1 1020
spec 524 127 7382
spec 7381 17 7383
spec 7367 5 7384
mp 535 1020 1020
intro 7386
intro 7387
mp 537 1020 7388
intro 7389
dne 7390
mp 281 1020 1020
intro 7392
intro 7393
mp 534 7391 7394
intro 7395
dne 7396
mp 281 7385 7397
mp 470 7398 1020
mp 903 7365 7399
mp 7314 7361 7400
spec 528 1 1020
spec 527 17 7402
mp 537 1020 5993
intro 7404
dne 7405
mp 285 7403 7406
mp 7306 7401 7407
mp 7297 7299 7408
mp 260 1020 7409
mp 281 1020 7397
imp 2302 285
imp 277 7412
all 7413
imp 7414 89
imp 4276 7415
imp 7416 89
imp 7417 89
imp 268 7418
mp 7417 1020 1020
intro 7420
intro 7421
mp 7419 1020 7422
intro 7423
dne 7424
mp 7414 1020 1020
intro 7426
intro 7427
mp 7416 7425 7428
intro 7429
dne 7430
spec 7413 1 7431
+ 273 69
= 7433 7290
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
spec 457 127 7298
= 7433 7307
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
+ 699 163
= 7449 1248
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
= 7449 7323
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7330 7463
imp 7456 7464
+ 693 493
= 7466 505
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
= 7466 496
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 503 7480
imp 7473 7481
all 7482
spec 490 127 7358
spec 7483 17 7484
spec 7465 0 7485
+ 273 70
= 895 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
spec 7362 127 7364
= 1274 2281
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
+ 273 709
= 7503 4697
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 7330
imp 4299 7511
= 377 693
imp 7513 89
all 7514
imp 7515 89
imp 4719 503
imp 7516 7517
all 7518
spec 524 142 7382
spec 7519 17 7520
spec 7512 127 7521
mp 277 7522 1020
= 2197 4697
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 4764
spec 4728 127 4729
spec 7531 17 7532
mp 2196 7533 1020
mp 7502 7523 7534
mp 7494 7495 7535
mp 7448 7486 7536
mp 285 7403 1020
mp 7306 7537 7538
mp 7440 7441 7539
mp 281 7432 7540
mp 277 7541 1020
intro 7542
intro 7543
gen 7544
mp 540 7411 7545
intro 7546
mp 543 7410 7547
intro 7548
intro 7549
intro 7550
gen 7551
gen 7552
gen 7553
gen 7554
mp 552 7288 7555
intro 7556
= 494 1849
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
+ 17 4239
= 7565 449
imp 7566 89
all 7567
imp 7568 89
spec 7562 0 1020
+ 5 4249
= 7571 7290
spec 7567 1 1020
= 7565 1
= 163 1
+ 0 163
= 1 7576
= 7576 1
+ 0 2926
spec 3 2926 1020
= 7576 2
refl 7290
law 7582
subst 7581 70 2926 2969 7583
subst 7578 7579 2926 7580 7584
subst 7577 7290 2926 7585 7583
subst 7575 2926 7290 7586 2969
refl 70
law 7588
subst 1083 70 5 1020 7589
subst 632 70 7290 7587 7590
= 7565 25
refl 7571
law 7593
subst 7592 4249 0 4370 7594
subst 7574 1939 5 1942 7595
subst 7574 5 7290 7591 7596
mp 7572 7573 7597
intro 7598
mp 7569 7570 7599
intro 7600
mp 7564 1020 7601
intro 7602
gen 7603
mp 245 1020 7604
intro 7605
dne 7606
intro 7607
gen 7608
gen 7609
mp 529 7557 7610
intro 7611
= 7503 4614
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
+ 699 2433
+ 273 697
= 7620 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
* 693 558
+ 273 7629
= 7630 4614
imp 7631 89
all 7632
imp 7633 89
spec 7626 69 1020
* 699 69
+ 142 7636
+ 127 3117
= 7637 7638
spec 7632 70 1020
= 7630 1
* 802 5
+ 142 7642
* 704 17
+ 273 7644
= 7645 1
+ 127 3116
* 704 5
+ 142 7648
= 7649 1
* 1 2120
+ 7651 127
* 693 163
+ 142 7653
= 1 7654
= 7654 1
+ 127 7651
spec 2072 7651 2073
= 7654 143
= 7653 1
* 699 2926
* 693 2928
= 7662 1
* 1 802
* 5 704
= 7665 59
refl 7664
law 7667
subst 7666 802 2120 2722 7668
* 2089 17
* 5 693
* 7671 1
* 5 1758
= 7672 7673
spec 85 699 2942
spec 7674 17 7675
* 1001 17
* 709 127
= 7678 2738
spec 2720 1 2721
refl 7677
law 7681
subst 7679 1001 2089 7680 7682
= 1 7678
spec 2751 1 2752
spec 2957 17 7685
subst 7684 7677 7661 7686 7682
subst 7663 7677 7670 7683 7687
subst 7663 7670 7664 7676 7688
subst 7663 7664 7651 7669 7689
= 7653 1758
refl 3117
law 7692
subst 7691 70 2926 2969 7693
subst 7660 7661 7651 7690 7694
refl 7638
law 7696
subst 7659 3117 7651 7695 7697
subst 7656 7657 7652 7658 7698
subst 7655 7638 7652 7699 7697
= 7649 143
= 7648 1
* 3081 5
= 7703 1
* 17 2089
* 127 7671
= 7706 1
* 2926 699
spec 3215 699 3216
* 70 699
* 163 693
= 7711 2719
refl 7710
law 7713
subst 7712 70 2926 2969 7714
= 1 7711
spec 2733 699 3230
subst 7716 7710 7705 7717 7714
subst 7707 7710 7708 7715 7718
subst 7707 7708 7651 7709 7719
* 127 709
= 7721 377
refl 3069
law 7723
subst 7722 1001 2089 7680 7724
* 127 1758
= 3084 7726
spec 3228 699 3229
spec 7727 1 7728
subst 7704 3069 7705 7725 7729
subst 7704 7705 7651 7720 7730
= 7648 64
refl 3116
law 7733
subst 7732 802 2120 2722 7734
subst 7702 3068 7651 7731 7735
refl 7647
law 7737
subst 7701 3116 7651 7736 7738
subst 7650 7657 7652 7658 7739
subst 7650 7652 7638 7700 7740
+ 142 64
= 1274 7742
= 1 704
refl 802
law 7745
subst 7744 802 273 1020 7746
subst 7743 273 802 7747 2102
subst 2099 7647 7638 7741 7748
subst 2127 463 7638 7749 1020
+ 273 2926
= 7645 7751
refl 7643
law 7753
subst 7752 802 273 1020 7754
subst 7646 461 7638 7750 7755
+ 2712 142
= 1 7645
+ 142 2712
spec 2130 2712 2131
= 7645 1672
= 7644 1
* 2120 5
* 3081 17
= 7764 1
* 17 2050
* 127 2727
= 7767 1
* 2389 699
spec 3273 699 3274
* 69 699
* 558 693
= 7772 2719
refl 7771
law 7774
subst 7773 69 2389 3126 7775
= 1 7772
spec 3285 699 3286
subst 7777 7771 7766 7778 7775
subst 7768 7771 7769 7776 7779
subst 7768 7769 2712 7770 7780
* 17 731
* 127 2266
= 7783 377
refl 7782
law 7785
subst 7784 731 2050 2740 7786
spec 7727 5 7728
subst 7765 7782 7766 7787 7788
subst 7765 7766 2712 7781 7789
= 7644 2926
refl 7642
law 7792
subst 7791 802 2120 2722 7793
subst 7762 7763 2712 7790 7794
subst 7761 7642 2712 7795 7754
subst 7646 7759 7757 7760 7796
subst 7758 7643 7757 7797 7754
= 7630 1672
= 7629 1
= 7629 1758
refl 7636
law 7802
subst 7801 69 2389 3126 7803
subst 7800 2543 2712 2758 7804
refl 7637
law 7806
subst 7799 7636 2712 7805 7807
subst 7641 7759 7757 7760 7808
subst 7641 7757 7643 7798 7809
subst 7641 7643 7638 7756 7810
mp 7639 7640 7811
intro 7812
mp 7634 7635 7813
intro 7814
mp 7628 1020 7815
intro 7816
gen 7817
mp 466 1020 7818
intro 7819
dne 7820
mp 7619 1020 7821
intro 7822
gen 7823
mp 469 1020 7824
intro 7825
dne 7826
mp 1281 1020 7827
intro 7828
gen 7829
mp 519 1020 7830
intro 7831
dne 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
mp 526 7612 7839
intro 7840
= 471 1485
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
spec 7500 1 1020
= 496 494
spec 7843 5 1020
+ 142 729
= 1 7852
refl 494
law 7854
subst 7853 494 496 1020 7855
mp 7850 7851 7856
intro 7857
mp 7845 7849 7858
intro 7859
mp 7502 1020 7860
intro 7861
gen 7862
mp 499 1020 7863
intro 7864
dne 7865
mp 7848 1020 7866
intro 7867
gen 7868
mp 502 1020 7869
intro 7870
dne 7871
intro 7872
gen 7873
gen 7874
gen 7875
mp 516 7841 7876
intro 7877
= 4632 7621
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
+ 690 2513
+ 699 2515
= 7886 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
* 690 148
+ 693 7895
= 7896 7621
imp 7897 89
all 7898
imp 7899 89
spec 7892 150 1020
* 693 150
+ 699 7902
* 693 25
+ 142 7904
= 7903 7905
spec 7898 25 1020
= 7896 1
+ 2218 709
+ 693 4881
+ 7910 695
= 7911 1
+ 273 2266
+ 7913 709
+ 699 2767
+ 7915 695
= 7916 1
+ 7503 2266
+ 699 695
+ 7919 2767
= 7920 1
+ 4614 2266
+ 273 2433
+ 7923 2767
= 7924 1
+ 2727 142
+ 2719 7926
* 690 150
+ 273 7928
= 1 7929
= 7929 1
+ 2719 2727
+ 142 7932
+ 3842 3494
+ 273 7934
= 7935 1
+ 142 2727
+ 2719 7937
+ 273 3494
+ 3842 7939
+ 3842 1
= 7940 7941
spec 2130 2727 2131
refl 7938
law 7944
subst 7942 7937 7926 7943 7945
+ 273 7941
+ 3842 1672
= 7947 7948
+ 699 8
+ 5 1698
= 7950 7951
all 7952
spec 34 142 1020
spec 7953 2719 7954
spec 7949 2727 7955
subst 7936 7938 7927 7946 7956
= 7929 1672
= 7928 1
* 693 42
* 690 875
= 7961 1
+ 1758 2266
+ 2433 2767
= 7964 1
+ 2719 2266
+ 3842 2767
= 7967 7941
refl 7966
law 7969
subst 7968 2266 2727 3720 7970
= 7964 4963
refl 7963
law 7973
subst 7972 1758 2719 3858 7974
subst 7965 7966 7932 7971 7975
* 690 8
+ 2433 697
= 7977 7978
spec 4109 1 4110
spec 7979 17 7980
subst 7962 7963 7932 7976 7981
= 7928 697
refl 7904
law 7984
subst 7983 25 42 1467 7985
subst 7959 7960 7932 7982 7986
refl 7905
law 7988
subst 7958 7904 7932 7987 7989
subst 7931 7933 7927 7957 7990
subst 7930 7905 7927 7991 7989
+ 2719 142
+ 7993 2727
+ 3842 273
+ 7995 3494
= 7996 1
+ 7995 1
= 7998 7948
+ 5395 5
+ 8000 1
+ 5395 8
= 8001 8002
all 8003
spec 23 2719 1020
spec 8004 142 8005
spec 7999 2727 8006
subst 7997 7938 7927 7946 8007
+ 7993 2266
+ 7995 2767
= 8010 7998
refl 8009
law 8012
subst 8011 2266 2727 3720 8013
= 7924 4963
= 7923 1
+ 142 2719
spec 2130 2719 2131
= 7923 1672
refl 4614
law 8020
subst 8019 1758 2719 3858 8021
subst 8016 8017 7993 8018 8022
refl 7922
law 8024
subst 8015 4614 7993 8023 8025
subst 7925 8009 7994 8014 8026
subst 7925 7994 7927 8008 8027
subst 7925 7927 7905 7992 8028
= 7920 4963
refl 7918
law 8031
subst 8030 7503 4614 1020 8032
subst 7921 7922 7905 8029 8033
+ 7671 3480
= 1 7920
+ 7671 273
+ 8037 2727
+ 5757 699
+ 8039 3494
= 8040 1
+ 7671 3515
+ 5757 3517
+ 5757 1
= 8043 8044
refl 8042
law 8046
subst 8045 3515 3480 3523 8047
+ 8039 1
+ 5757 1698
= 8049 8050
+ 5764 5
+ 8052 1
+ 5764 8
= 8053 8054
all 8055
spec 23 7671 1020
spec 8056 273 8057
spec 8051 2727 8058
subst 8041 8042 8035 8048 8059
+ 8037 2266
+ 8039 2767
= 8062 8049
refl 8061
law 8064
subst 8063 2266 2727 3720 8065
= 7919 1
+ 273 7671
spec 3521 7671 3522
= 7919 1698
spec 3718 5 3719
refl 7503
law 8072
subst 8070 709 7671 8071 8073
subst 8067 8068 8037 8069 8074
subst 8030 7503 8037 8075 8032
subst 7921 8061 8038 8066 8076
subst 7921 8038 8035 8060 8077
subst 8036 7918 8035 8078 8032
+ 3480 7671
+ 3764 5757
= 8081 1
+ 2727 8037
+ 3494 8044
+ 5757 3610
= 8084 8085
spec 3626 7671 3627
spec 8086 273 8087
+ 2727 8068
+ 699 5757
+ 3494 8090
= 8091 3610
refl 8089
law 8093
subst 8092 8068 8037 8069 8094
spec 3802 7671 3808
subst 8082 8089 8083 8095 8096
subst 8082 8083 8035 8088 8097
+ 3480 709
+ 3764 695
= 8100 3800
refl 8099
law 8102
subst 8101 709 7671 8071 8103
+ 1 695
= 7916 8105
= 7915 1
= 7915 1698
refl 7913
law 8109
subst 8108 2266 2727 3720 8110
subst 8107 3515 3480 3523 8111
refl 7914
law 8113
subst 8106 7913 3480 8112 8114
subst 7917 8099 8080 8104 8115
subst 7917 8080 8035 8098 8116
subst 7917 8035 7918 8079 8117
subst 7917 7918 7905 8034 8118
= 7911 8105
refl 7909
law 8121
subst 8120 2218 7913 1020 8122
subst 7912 7914 7905 8119 8123
+ 3081 699
+ 7671 8125
= 1 7911
+ 8125 7671
* 142 690
+ 8129 693
+ 8130 5757
= 8131 1
+ 7671 699
+ 3081 8133
+ 8129 8044
+ 8129 1
+ 5757 8136
= 8135 8137
* 273 2350
+ 8139 8
+ 8139 1
+ 5 8141
= 8140 8142
all 8143
spec 34 3081 1020
spec 8144 7671 8145
spec 8138 699 8146
+ 699 7671
+ 3081 8148
+ 693 5757
+ 8129 8150
= 8151 8136
spec 5587 7671 5588
refl 8149
law 8154
subst 8152 8148 8133 8153 8155
+ 8130 1
+ 8129 3531
= 8157 8158
+ 8139 5
+ 8160 1
= 8161 8140
all 8162
spec 23 3081 1020
spec 8163 699 8164
spec 8159 7671 8165
subst 8132 8149 8134 8156 8166
subst 8132 8134 8126 8147 8167
+ 8125 709
+ 8130 695
= 8170 8157
refl 8169
law 8172
subst 8171 709 7671 8071 8173
= 7910 1
+ 699 3081
spec 5587 3081 5588
= 7910 3531
spec 3718 127 3719
refl 2218
law 8180
subst 8178 704 3081 8179 8181
subst 8175 8176 8125 8177 8182
subst 8120 2218 8125 8183 8122
subst 7912 8169 8128 8174 8184
subst 7912 8128 8126 8168 8185
subst 8127 7909 8126 8186 8122
+ 7671 3081
+ 699 8188
+ 5757 8129
+ 693 8190
= 8191 1
+ 7671 8176
+ 693 8129
+ 5757 8194
= 8195 8044
refl 8193
law 8197
subst 8196 8176 8125 8177 8198
+ 693 8044
+ 5757 3531
= 8200 8201
spec 5600 7671 5601
spec 8202 3081 8203
subst 8192 8193 8126 8199 8204
= 7896 3531
= 7895 1
* 693 875
* 690 827
= 8209 1
+ 709 704
+ 695 4881
= 8212 1
+ 7671 704
+ 5757 4881
= 8215 8044
refl 8214
law 8217
subst 8216 704 3081 8179 8218
+ 1 4881
= 8212 8220
refl 8211
law 8222
subst 8221 709 7671 8071 8223
subst 8213 8214 8188 8219 8224
* 690 25
+ 695 697
= 8226 8227
spec 4109 5 4110
spec 8228 127 8229
subst 8210 8211 8188 8225 8230
= 7895 697
refl 7902
law 8233
subst 8232 150 875 5697 8234
subst 8207 8208 8188 8231 8235
refl 7903
law 8237
subst 8206 7902 8188 8236 8238
subst 7908 8189 8126 8205 8239
subst 7908 8126 7909 8187 8240
subst 7908 7909 7905 8124 8241
mp 7906 7907 8242
intro 8243
mp 7900 7901 8244
intro 8245
mp 7894 1020 8246
intro 8247
gen 8248
mp 7615 1020 8249
intro 8250
dne 8251
mp 7885 1020 8252
intro 8253
gen 8254
mp 7618 1020 8255
intro 8256
dne 8257
mp 4621 1020 8258
intro 8259
gen 8260
mp 466 1020 8261
intro 8262
dne 8263
mp 4613 1020 8264
intro 8265
gen 8266
mp 469 1020 8267
intro 8268
dne 8269
intro 8270
intro 8271
gen 8272
gen 8273
gen 8274
gen 8275
mp 492 7878 8276
intro 8277
+ 127 161
= 495 8279
imp 8280 89
all 8281
imp 8282 89
= 495 161
imp 8284 89
all 8285
imp 8286 89
= 462 1677
imp 8288 89
all 8289
imp 8290 89
= 462 142
imp 8292 89
all 8293
imp 8294 89
imp 8291 8295
imp 1726 8296
= 1001 18
imp 8298 89
all 8299
imp 8300 89
= 1001 17
imp 8302 89
all 8303
imp 8304 89
imp 8301 8305
imp 1770 8306
all 8307
spec 446 127 1020
spec 8308 17 8309
spec 8297 163 8310
= 163 163
spec 8285 5 1020
refl 163
law 8314
mp 8312 8313 8315
intro 8316
mp 8287 8311 8317
= 377 448
spec 8281 1 1020
= 493 1
= 1 8279
refl 448
law 8323
subst 8322 448 449 1020 8324
+ 0 493
= 1 8326
= 8326 1
+ 0 2738
spec 3 2738 1020
= 8326 2
spec 2980 1 2981
refl 449
law 8333
subst 8331 377 2738 8332 8334
subst 8328 8329 2738 8330 8335
subst 8327 449 2738 8336 8334
subst 8321 2738 449 8337 8332
subst 8321 449 448 8325 8338
mp 8319 8320 8339
intro 8340
mp 8283 8318 8341
mp 520 1020 8342
intro 8343
gen 8344
mp 452 1020 8345
intro 8346
dne 8347
mp 429 1020 8348
intro 8349
gen 8350
mp 455 1020 8351
intro 8352
dne 8353
intro 8354
gen 8355
gen 8356
mp 459 8278 8357
intro 8358
= 377 1515
imp 8360 89
all 8361
imp 8362 89
= 495 17
imp 8364 89
all 8365
imp 8366 89
= 495 18
imp 8368 89
all 8369
imp 8370 89
imp 8371 1722
imp 8367 8372
= 462 17
imp 8374 89
all 8375
imp 8376 89
= 462 18
imp 8378 89
all 8379
imp 8380 89
imp 8381 1726
imp 8377 8382
all 8383
spec 441 17 1020
spec 8384 1 8385
spec 8373 5 8386
mp 437 8387 1020
spec 1462 1 3916
subst 1722 8 13 8389 1020
mp 8363 8388 8390
intro 8391
intro 8392
gen 8393
gen 8394
gen 8395
mp 447 8359 8396
intro 8397
= 495 848
imp 8399 89
all 8400
= 462 127
imp 8402 89
all 8403
imp 8404 89
+ 1930 1
= 8406 142
imp 8407 89
all 8408
imp 8409 89
spec 102 142 1020
subst 1770 0 17 5180 8411
intro 8412
+ 0 142
= 1619 8414
imp 8415 89
all 8416
imp 8417 89
= 2080 4352
imp 8419 89
all 8420
imp 8421 89
= 143 0
imp 8423 89
all 8424
imp 8425 89
imp 8422 8426
+ 1690 1
= 8428 18
imp 8429 89
all 8430
imp 8431 89
= 1672 17
imp 8433 89
all 8434
imp 8435 89
imp 8432 8436
all 8437
spec 181 17 1020
spec 8438 0 8439
spec 8427 127 8440
= 8406 8414
imp 8442 89
all 8443
imp 8444 89
= 1619 1930
imp 8446 89
all 8447
imp 8448 89
+ 273 142
= 1633 8450
imp 8451 89
all 8452
imp 8453 89
+ 8450 1
= 8455 5
imp 8456 89
all 8457
imp 8458 89
imp 8459 1645
imp 8454 8460
+ 0 127
spec 1660 848 1661
spec 8461 8462 8463
= 829 848
= 1618 1
imp 8466 1645
spec 125 829 1020
spec 8467 848 8468
= 1 1930
spec 2072 17 2073
refl 848
law 8472
subst 8470 848 829 8471 8473
mp 8465 8469 8474
mp 8449 8464 8475
= 143 8414
imp 8477 89
all 8478
imp 8479 89
= 8455 273
imp 8481 89
all 8482
imp 8483 89
imp 1676 8459
imp 8484 8485
+ 699 273
+ 8487 1
= 8488 17
imp 8489 89
all 8490
imp 8491 89
= 8488 5
imp 8493 89
all 8494
imp 8495 89
imp 123 8496
imp 8492 8497
all 8498
spec 140 848 1020
spec 8499 127 8500
spec 8486 8462 8501
mp 8410 8502 1020
= 127 8462
= 142 1
imp 8505 1676
spec 125 127 1020
spec 8506 8462 8507
= 1 8414
spec 3 127 1020
refl 8462
law 8511
subst 8509 8462 127 8510 8512
mp 8504 8508 8513
mp 8480 8503 8514
mp 8445 8476 8515
mp 8418 8441 8516
mp 4205 4338 8517
mp 370 8413 8518
intro 8519
= 6346 142
imp 8521 89
all 8522
imp 8523 89
= 8406 460
imp 8525 89
all 8526
imp 8527 89
= 8455 802
imp 8529 89
all 8530
imp 8531 89
+ 802 1
= 8533 5
imp 8534 89
all 8535
imp 8536 89
imp 8537 8459
imp 8532 8538
spec 8499 495 8500
spec 8539 127 8540
= 848 495
= 1930 1
imp 8543 8459
spec 125 848 1020
spec 8544 495 8545
= 1 460
refl 495
law 8548
subst 8547 495 848 1020 8549
mp 8542 8546 8550
mp 8528 8541 8551
= 6124 142
imp 8553 89
all 8554
imp 8555 89
= 6346 729
imp 8557 89
all 8558
imp 8559 89
= 8533 728
imp 8561 89
all 8562
imp 8563 89
+ 728 1
= 8565 5
imp 8566 89
all 8567
imp 8568 89
imp 8569 8537
imp 8564 8570
+ 704 1
= 8572 17
imp 8573 89
all 8574
imp 8575 89
= 8572 5
imp 8577 89
all 8578
imp 8579 89
imp 123 8580
imp 8576 8581
all 8582
spec 140 495 1020
spec 8583 493 8584
spec 8571 127 8585
= 1698 699
imp 8587 89
all 8588
imp 8589 89
= 8533 731
imp 8591 89
all 8592
imp 8593 89
imp 123 8594
imp 8590 8595
= 3531 693
imp 8597 89
all 8598
imp 8599 89
+ 2266 1
= 8601 709
imp 8602 89
all 8603
imp 8604 89
imp 123 8605
imp 8600 8606
all 8607
= 5597 127
imp 8609 89
all 8610
imp 8611 89
+ 695 1
= 8613 163
imp 8614 89
all 8615
imp 8616 89
imp 123 8617
imp 8612 8618
all 8619
all 8620
spec 172 142 1020
spec 8621 142 8622
spec 8608 1 8623
spec 8596 5 8624
spec 107 142 1020
mp 1687 8625 8626
mp 219 8627 7140
mp 8560 8586 8628
= 493 127
= 729 1
imp 8631 8569
spec 125 493 1020
spec 8632 127 8633
mp 8630 8634 1020
mp 8556 8629 8635
mp 8524 8552 8636
mp 8410 8520 8637
mp 8405 1020 8638
intro 8639
= 1001 142
imp 8641 89
all 8642
imp 8643 89
spec 8642 1 1020
= 1485 1930
+ 1 731
= 8647 2071
= 731 142
imp 8648 8649
+ 1 2266
= 8651 13
= 2266 5
imp 8652 8653
all 8654
spec 46 462 1020
spec 8655 127 8656
spec 8650 142 8657
= 1743 1
+ 729 462
+ 728 731
= 8661 1
* 273 25
* 699 150
= 8664 1
= 8664 1001
refl 8663
law 8667
subst 8666 25 5 1020 8668
subst 8665 460 1930 1020 8669
= 1 8664
* 699 128
+ 728 1001
= 8672 8673
* 693 8
+ 709 1758
= 8675 8676
all 8677
spec 74 273 1020
spec 8678 17 8679
spec 8674 1 8680
subst 8671 8663 8660 8681 8668
subst 8662 8663 1930 8670 8682
= 1743 8647
= 1 728
refl 729
law 8686
subst 8685 729 142 1020 8687
refl 1485
law 8689
subst 8684 142 729 8688 8690
subst 8659 8660 1930 8683 8691
mp 8646 8658 8692
mp 8402 8645 8693
intro 8694
mp 8644 1020 8695
intro 8696
gen 8697
mp 122 1020 8698
intro 8699
dne 8700
mp 8405 1020 8701
intro 8702
mp 215 8640 8703
intro 8704
dne 8705
mp 8405 1020 8706
intro 8707
gen 8708
mp 8401 1020 8709
intro 8710
dne 8711
mp 8367 1020 8712
intro 8713
gen 8714
mp 428 1020 8715
intro 8716
dne 8717
intro 8718
intro 8719
gen 8720
gen 8721
gen 8722
mp 442 8398 8723
intro 8724
+ 17 51
+ 8726 1
= 8727 3733
imp 8728 89
all 8729
imp 8730 89
= 2080 18
imp 8732 89
all 8733
imp 8734 89
imp 8735 1608
all 8736
spec 181 5 1020
spec 8737 1 8738
spec 179 51 8739
= 184 3733
imp 8741 89
all 8742
imp 8743 89
= 8727 183
imp 8745 89
all 8746
imp 8747 89
+ 127 51
+ 8749 1
= 8750 333
imp 8751 89
all 8752
imp 8753 89
= 8750 5
imp 8755 89
all 8756
imp 8757 89
imp 1448 8758
imp 8754 8759
+ 142 51
+ 8761 1
= 8762 17
imp 8763 89
all 8764
imp 8765 89
= 8762 5
imp 8767 89
all 8768
imp 8769 89
imp 123 8770
imp 8766 8771
all 8772
spec 140 3733 1020
spec 8773 6 8774
spec 8760 3730 8775
= 3733 6
= 8726 1
imp 8778 8758
spec 125 3733 1020
spec 8779 6 8780
= 1 183
= 183 1
spec 1462 51 3916
= 1 8726
s 1816
= 8786 208
refl 3738
law 8788
subst 8787 1939 5 1942 8789
addS 5 0
law 8791
subst 8778 3738 6 8790 8792
refl 3733
law 8794
subst 8785 3733 6 8793 8795
subst 8783 3733 3560 8784 8796
refl 6
law 8798
subst 8782 6 3560 8797 8799
subst 8778 3560 6 8800 8784
mp 8777 8781 8801
mp 8748 8776 8802
= 7 3733
imp 8804 89
all 8805
imp 8806 89
imp 201 1448
imp 6576 8808
spec 1457 208 1458
spec 8809 3730 8810
mp 188 8811 1020
= 208 3730
imp 3729 201
spec 125 208 1020
spec 8814 3730 8815
subst 3734 3730 231 3732 3749
subst 3729 231 3730 8817 3751
mp 8813 8816 8818
mp 8807 8812 8819
mp 8744 8803 8820
mp 8731 8740 8821
intro 8822
gen 8823
gen 8824
mp 425 8725 8825
intro 8826
imp 389 89
all 8828
imp 8829 89
imp 6120 89
all 8831
imp 8832 89
spec 8831 1 1020
imp 563 6120
imp 630 6147
all 8836
imp 6241 6174
all 8838
all 8839
spec 393 127 1020
spec 8840 17 8841
spec 8837 5 8842
spec 8835 1 8843
mp 360 8844 1020
mp 389 8834 8845
intro 8846
mp 8833 1020 8847
intro 8848
gen 8849
mp 362 1020 8850
intro 8851
dne 8852
mp 8830 1020 8853
intro 8854
gen 8855
mp 365 7175 8856
intro 8857
dne 8858
mp 420 1020 8859
intro 8860
= 5 5
imp 206 8862
+ 59 17
= 8864 17
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 201 8869
imp 8870 89
imp 235 8871
imp 8872 89
imp 8863 8873
imp 8874 89
spec 418 5 1020
refl 5
law 8877
intro 8878
mp 8863 1020 8879
mp 8872 8880 7240
intro 8881
mp 8875 8876 8882
intro 8883
mp 420 1020 8884
intro 8885
mp 207 8861 8886
intro 8887
dne 8888
gen 8889
gen 8890
mp 422 8827 8891
intro 8892
mp 372 1020 7274
mp 355 1020 7268
spec 380 5 1020
mp 359 1020 6264
intro 8897
dne 8898
mp 357 8896 8899
intro 8900
mp 382 8895 8901
intro 8902
intro 8903
mp 386 8894 8904
intro 8905
intro 8906
gen 8907
gen 8908
gen 8909
gen 8910
mp 394 8893 8911
intro 8912
spec 326 1 1020
mp 235 8914 1020
imp 6034 89
all 8916
imp 8917 89
imp 6047 89
all 8919
imp 8920 89
subst 396 5 208 1020 8878
= 7 183
imp 8923 89
all 8924
imp 8925 89
+ 6596 5
= 8927 142
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
imp 8934 89
all 8935
spec 350 1 1020
spec 349 17 8937
= 7 589
imp 8939 89
all 8940
imp 8941 89
+ 6608 1
= 8943 273
imp 8944 89
imp 8942 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 7 591
imp 8954 89
all 8955
imp 8956 89
+ 596 1
= 8958 699
imp 8959 89
imp 8957 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
spec 8966 1 1020
= 184 333
imp 8970 89
all 8971
imp 8972 89
imp 8973 8929
imp 8974 89
spec 8948 5 1020
mp 8973 1020 1020
mp 8928 8977 1020
intro 8978
mp 8975 8976 8979
intro 8980
mp 8950 8969 8981
intro 8982
mp 8968 1020 8983
intro 8984
gen 8985
mp 8930 1020 8986
intro 8987
dne 8988
intro 8989
mp 8931 1020 1020
intro 8991
intro 8992
mp 8933 1020 8993
intro 8994
dne 8995
mp 8931 8990 8996
intro 8997
mp 8926 1020 1020
intro 8999
intro 9000
mp 8933 1020 9001
intro 9002
dne 9003
mp 8926 8998 9004
intro 9005
mp 8934 9006 1020
mp 8953 1020 9007
intro 9008
gen 9009
mp 8936 8938 9010
intro 9011
dne 9012
subst 8921 208 5 8922 9013
mp 8918 1020 9014
intro 9015
gen 9016
mp 211 8915 9017
intro 9018
dne 9019
intro 9020
gen 9021
gen 9022
mp 369 8913 9023
intro 9024
= 339 183
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 337 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 349 9035
all 9036
= 8927 0
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 8926 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
ind 349
+ 58 0
= 9049 0
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 331 9054
imp 9055 89
spec 9045 0 1020
spec 331 1 1020
mp 331 1020 9058
* 208 0
+ 9060 0
= 9061 0
spec 9051 0 1020
* 6 0
+ 9064 0
= 9065 1
mul0 208
law 9067
add0 9060
law 9069
subst 9066 9060 0 9068 9070
mp 9062 9063 9071
intro 9072
mp 9053 9059 9073
intro 9074
mp 9056 9057 9075
intro 9076
mp 9047 9048 9077
+ 599 5
= 9079 333
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 8942 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
mp 343 1020 1020
intro 9090
intro 9091
mp 345 1020 9092
intro 9093
dne 9094
* 591 1
+ 9096 5
= 9097 589
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 8957 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
= 6 333
imp 9108 89
s 183
+ 9110 1
= 9111 589
imp 9112 89
all 9113
imp 9114 89
+ 599 183
= 9116 333
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9115 9121
imp 9122 89
spec 9105 6 1020
= 184 589
imp 9125 89
all 9126
imp 9127 89
imp 8783 89
s 333
+ 9130 1
= 9131 5
imp 9132 89
all 9133
imp 9134 89
imp 9129 9135
imp 1448 9136
spec 225 6 1020
spec 9137 333 9138
mp 9128 9139 1020
mp 9109 9140 1020
mp 9115 1020 9141
+ 338 6
= 9143 183
spec 9118 1 1020
+ 596 183
= 9146 1
s 339
+ 596 17
s 9149
= 9150 208
refl 9148
law 9152
subst 9151 339 17 1020 9153
addS 338 5
law 9155
subst 9147 9148 183 9154 9156
mp 9144 9145 9157
intro 9158
mp 9120 9142 9159
intro 9160
mp 9123 9124 9161
intro 9162
mp 9107 1020 9163
intro 9164
+ 599 0
= 9166 333
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 1370 9171
imp 9172 89
spec 9105 0 1020
spec 331 127 1020
mp 1370 1020 9175
* 333 208
+ 9177 0
= 9178 183
spec 9168 208 1020
+ 7024 0
= 9181 1
+ 338 333
= 6867 1
+ 64 1
+ 64 183
= 9185 9186
= 1 589
subst 8782 6 333 1020 8799
refl 333
law 9190
subst 9188 333 6 9189 9191
+ 58 6
refl 9193
law 9194
subst 9187 6 333 9192 9195
subst 9184 9143 183 9157 9196
mulS 333 1
law 9198
add0 9177
law 9200
subst 9182 9177 9183 9199 9201
subst 9182 9183 183 9197 9202
mp 9179 9180 9203
intro 9204
mp 9170 9176 9205
intro 9206
mp 9173 9174 9207
intro 9208
mp 9107 1020 9209
intro 9210
mp 9109 9165 9211
intro 9212
dne 9213
mp 9107 1020 9214
intro 9215
gen 9216
mp 342 9095 9217
intro 9218
dne 9219
intro 9220
mp 337 1020 1020
intro 9222
intro 9223
mp 345 1020 9224
intro 9225
dne 9226
mp 337 9221 9227
mp 9089 1020 9228
intro 9229
gen 9230
mp 348 1020 9231
intro 9232
dne 9233
intro 9234
gen 9235
mp 9037 9078 9236
gen 9237
mp 351 9025 9238
intro 9239
gen 7264
mp 332 9240 9241
intro 9242
spec 213 1 1020
mp 207 9244 7238
intro 9245
gen 9246
mp 327 9243 9247
intro 9248
spec 102 1 1020
mp 102 1020 9250
spec 92 1 1020
mp 92 1020 9252
intro 1020
intro 9254
gen 9255
mp 318 9253 9256
intro 9257
mp 321 9251 9258
intro 9259
gen 9260
mp 325 9249 9261
intro 9262
spec 229 1 1020
spec 228 0 9264
mp 313 9265 1020
mp 112 9266 7169
intro 9267
gen 9268
mp 315 9263 9269
intro 9270
imp 285 632
imp 437 9272
spec 263 5 1020
spec 9273 1 9274
mp 300 1020 1020
intro 9276
intro 9277
mp 302 1020 9278
intro 9279
dne 9280
mp 297 1020 1020
intro 9282
intro 9283
mp 299 9281 9284
intro 9285
dne 9286
spec 296 5 9287
mp 268 1020 1020
intro 9289
intro 9290
mp 293 1020 9291
intro 9292
dne 9293
mp 268 9288 9294
mp 272 1020 1020
intro 9296
intro 9297
mp 290 6003 9298
intro 9299
dne 9300
mp 272 9295 9301
mp 246 9275 9302
mp 302 1020 7394
intro 9304
dne 9305
mp 281 6010 9306
mp 299 9281 5993
intro 9308
dne 9309
mp 285 9307 9310
mp 260 9303 9311
intro 9312
intro 9313
gen 9314
gen 9315
gen 9316
gen 9317
mp 309 9271 9318
intro 9319
imp 395 89
imp 207 136
imp 437 9322
spec 249 5 1020
spec 9323 1 9324
mp 246 9325 1020
mp 207 9326 1020
mp 123 1413 9327
spec 249 1 1020
spec 248 5 9329
mp 260 9330 1020
mp 9321 9331 1020
mp 219 9328 9332
mp 119 1020 9333
intro 9334
subst 396 5 0 1020 8878
subst 119 0 5 9336 1020
intro 9337
= 48 17
imp 9339 89
all 9340
imp 9341 89
spec 255 5 1020
subst 285 1 0 1020 1020
mp 9342 9343 9344
mp 395 9338 9345
subst 1820 1 5 9346 1822
mp 119 1020 9347
intro 9348
mp 207 9335 9349
intro 9350
dne 9351
mp 119 1020 9352
intro 9353
subst 632 0 1 1823 1020
intro 9355
spec 255 1 1020
subst 260 5 0 1020 1020
mp 254 9357 9358
mp 206 9356 9359
mp 119 1020 9360
intro 9361
mp 9321 9354 9362
intro 9363
dne 9364
intro 9365
intro 9366
gen 9367
gen 9368
mp 264 9320 9369
intro 9370
spec 49 1 1020
= 1 6282
refl 48
law 9374
subst 9373 48 5 1020 9375
subst 632 48 0 9372 9376
mp 395 1020 9377
intro 9378
gen 9379
mp 253 1020 9380
intro 9381
dne 9382
intro 9383
gen 9384
mp 256 9371 9385
intro 9386
= 6027 17
imp 9388 89
all 9389
imp 9390 89
= 128 163
imp 9392 89
all 9393
imp 9394 89
= 143 161
imp 9396 89
all 9397
imp 9398 89
= 162 5
imp 9400 89
all 9401
imp 9402 89
imp 9403 1444
imp 9399 9404
imp 123 1676
imp 8436 9406
all 9407
spec 140 17 1020
spec 9408 70 9409
spec 9405 5 9410
= 143 493
imp 9412 89
all 9413
imp 9414 89
imp 235 9415
spec 241 17 1020
spec 9416 1 9417
mp 235 9418 7174
mp 9395 9411 9419
imp 7575 9403
spec 125 70 1020
spec 9421 5 9422
mp 243 9423 1020
mp 9391 9420 9424
intro 9425
= 163 377
subst 9427 1 0 1020 7589
subst 7575 4249 0 4370 9428
subst 632 70 0 9429 7590
mp 395 1020 9430
intro 9431
mp 207 9426 9432
mp 132 1020 9433
intro 9434
gen 9435
mp 245 1020 9436
intro 9437
dne 9438
intro 9439
intro 9440
gen 9441
gen 9442
mp 250 9387 9443
intro 9444
+ 4240 1
= 9446 69
imp 9447 89
all 9448
imp 9449 89
= 25 4240
imp 9451 89
all 9452
imp 9453 89
= 128 4227
imp 9455 89
all 9456
imp 9457 89
+ 4227 1
= 9459 5
imp 9460 89
all 9461
imp 9462 89
imp 9463 136
imp 9458 9464
spec 1611 4250 1612
spec 9465 59 9466
= 5 4250
spec 7142 4250 7143
= 1 4240
refl 4250
law 9471
subst 9470 4250 5 4384 9472
mp 9468 9469 9473
mp 9454 9467 9474
= 25 17
imp 9476 89
all 9477
imp 9478 89
= 9459 163
imp 9480 89
all 9481
imp 9482 89
imp 235 9483
imp 1667 9484
= 162 493
imp 9486 89
all 9487
imp 9488 89
imp 123 9489
imp 1671 9490
all 9491
= 6124 163
imp 9493 89
all 9494
imp 9495 89
imp 123 9496
imp 6563 9497
all 9498
all 9499
spec 172 5 1020
spec 9500 5 9501
spec 9492 51 9502
spec 9485 1 9503
spec 107 5 1020
mp 9479 9504 9505
mp 235 9506 1020
mp 9450 9475 9507
intro 9508
gen 9509
gen 9510
mp 242 9445 9511
intro 9512
spec 1457 1 1458
spec 1517 5 9514
imp 633 1448
imp 136 9516
spec 225 5 1020
spec 9517 1 9518
mp 123 9519 1020
mp 202 9520 1020
mp 201 9515 9521
mp 219 9522 1020
mp 1542 1543 9523
intro 9524
dne 9525
intro 9526
intro 9527
gen 9528
gen 9529
mp 230 9513 9530
intro 9531
mp 207 9244 1020
= 590 127
imp 9534 89
all 9535
imp 9536 89
spec 9535 1 1020
+ 589 5
= 9539 1
= 1 148
refl 150
law 9542
subst 9541 150 17 1020 9543
subst 371 17 150 9544 4341
= 9539 143
+ 51 1464
+ 127 208
+ 142 6
= 1 9549
= 9549 1
+ 127 231
+ 142 3560
= 9553 1
+ 51 128
+ 51 1677
= 9556 231
spec 2072 1 2073
refl 9555
law 9559
subst 9557 128 1464 9558 9560
+ 142 231
+ 51 143
= 9562 9563
+ 273 8
+ 5 1672
= 9565 9566
all 9567
spec 34 127 1020
spec 9568 51 9569
spec 9564 1 9570
subst 9554 9555 9547 9561 9571
= 9549 143
refl 9548
law 9574
subst 9573 208 231 3751 9575
subst 9551 9552 9547 9572 9576
subst 9550 9548 9547 9577 9575
+ 51 127
+ 9579 1
+ 51 142
+ 9581 5
= 9582 1
+ 9581 1
= 9584 9563
+ 3560 1
+ 51 8
= 9586 9587
all 9588
spec 23 51 1020
spec 9589 127 9590
spec 9585 1 9591
subst 9583 9555 9547 9561 9592
= 9539 13
= 589 1
spec 2072 51 2073
= 1 8761
= 8761 1
s 1817
s 1974
= 9600 208
refl 9599
law 9602
subst 9601 1817 127 6077 9603
addS 127 0
law 9605
subst 9598 9599 333 9604 9606
refl 8749
law 9608
subst 9597 8749 333 9607 9609
subst 9595 8749 9579 9596 9610
refl 611
law 9612
subst 9594 333 9579 9611 9613
subst 9540 9580 9547 9593 9614
subst 9540 9547 9548 9578 9615
subst 9546 208 5 8922 9616
subst 9540 150 17 9545 9617
mp 1225 9538 9618
intro 9619
mp 9537 1020 9620
intro 9621
gen 9622
mp 211 9533 9623
intro 9624
dne 9625
mp 1228 1020 9626
intro 9627
= 127 128
subst 9629 0 1 1823 1831
subst 1810 25 5 1020 9630
mp 37 1020 9631
intro 9632
dne 9633
mp 1228 1020 9634
intro 9635
mp 207 9628 9636
intro 9637
dne 9638
mp 1228 1020 9639
intro 9640
gen 9641
mp 122 1020 9642
intro 9643
dne 9644
intro 9645
intro 9646
gen 9647
gen 9648
mp 226 9532 9649
intro 9650
imp 201 89
= 8 183
imp 9653 89
all 9654
imp 9655 89
imp 9652 9656
all 9657
imp 221 9658
all 9659
imp 112 89
imp 9661 313
all 9662
ind 221
mp 112 1020 7169
intro 9665
dne 9666
intro 9667
gen 9668
mp 9663 9664 9669
= 25 333
imp 9671 89
all 9672
imp 9673 89
= 8 589
imp 9675 89
all 9676
imp 9677 89
spec 190 1 1020
spec 189 17 9679
imp 1444 89
imp 9681 6585
spec 9682 1 1020
imp 1444 6543
spec 190 17 1020
spec 9684 1 9685
mp 136 9686 1020
subst 1374 208 5 8922 9687
mp 1228 1020 9688
intro 9689
mp 1578 9683 9690
mp 1409 9680 9691
subst 9678 208 5 8922 9692
mp 9674 1020 9693
intro 9694
gen 9695
mp 211 9533 9696
intro 9697
dne 9698
mp 9656 1020 9699
intro 9700
= 8 333
imp 9702 89
all 9703
imp 9704 89
spec 112 6 1020
subst 9705 0 1 1823 9706
mp 9656 1020 9707
intro 9708
mp 207 9701 9709
intro 9710
dne 9711
intro 9712
gen 9713
intro 9714
gen 9715
mp 9660 9670 9716
mp 222 9651 9717
intro 9718
= 208 0
imp 9720 89
= 6 208
imp 9722 89
all 9723
imp 9724 89
imp 9721 9725
imp 213 9726
all 9727
imp 7216 89
= 0 208
imp 9730 89
all 9731
imp 9732 89
imp 9729 9733
ind 213
mp 7216 1020 5165
intro 9736
dne 9737
intro 9738
mp 9734 9735 9739
= 208 208
spec 9723 1 1020
refl 208
law 9743
mp 9741 9742 9744
intro 9745
intro 9746
intro 9747
gen 9748
mp 9728 9740 9749
mp 214 9719 9750
intro 9751
mp 201 9515 1020
spec 125 1 1020
spec 124 5 9754
subst 396 5 1 1020 8878
mp 1820 9755 9756
mp 219 9753 9757
mp 1542 1543 9758
intro 9759
intro 9760
gen 9761
gen 9762
mp 205 9752 9763
intro 9764
nz 1
law 9766
+ 5 208
= 9768 1939
+ 1 6
= 9770 3736
= 6 0
imp 9771 9772
+ 1 183
= 9774 13
= 183 5
imp 9775 9776
all 9777
spec 46 208 1020
spec 9778 0 9779
spec 9773 5 9780
+ 17 6
= 9782 1
+ 183 5
= 9784 1
subst 9785 5 1939 1945 1020
+ 51 13
= 1 9784
+ 51 17
+ 9789 5
= 9790 1
+ 51 18
= 9792 231
refl 9587
law 9794
subst 9793 8 13 8389 9795
+ 9789 1
+ 51 25
= 9797 9798
spec 9589 5 9590
spec 9799 1 9800
subst 9791 9587 9787 9796 9801
= 9784 13
refl 7
law 9804
subst 9803 6 3560 8797 9805
subst 9785 9586 9787 9802 9806
subst 9788 7 9787 9807 9805
+ 5 231
+ 17 3560
= 9810 1
+ 17 231
= 9812 9798
spec 3586 51 3587
spec 9813 1 9814
subst 9811 9587 9787 9796 9815
= 9782 25
refl 9768
law 9818
subst 9817 208 231 3751 9819
subst 9783 9809 9787 9816 9820
subst 9783 9787 7 9808 9821
subst 9783 7 1939 9786 9822
mp 9769 9781 9823
mp 9720 9767 9824
mp 89 1020 9825
intro 9826
gen 9827
mp 194 1020 9828
intro 9829
dne 9830
intro 9831
gen 9832
mp 197 9765 9833
intro 9834
spec 6574 1 1020
+ 333 5
= 9837 208
subst 396 5 25 1796 8878
= 9837 1
+ 51 42
s 25
s 150
= 1 9843
= 9843 1
+ 42 51
+ 875 51
= 9847 1
+ 1 9789
= 9809 9587
spec 34 1 1020
spec 33 51 9851
spec 9850 17 9852
+ 1 8726
+ 5 8749
= 9855 8
spec 1465 51 1466
refl 9854
law 9858
subst 9856 8726 9789 9857 9859
= 1544 3584
spec 23 1 1020
spec 22 17 9862
spec 9861 51 9863
subst 9848 9854 9849 9860 9864
subst 9848 9849 9841 9853 9865
s 42
= 1 9847
+ 42 0
s 9869
+ 875 0
s 9871
= 9872 208
add0 42
law 9874
refl 9870
law 9876
subst 9873 9869 42 9875 9877
addS 42 0
law 9879
subst 9848 9870 9867 9878 9880
refl 9846
law 9882
subst 9868 9846 9867 9881 9883
= 9843 208
refl 9842
law 9886
subst 9885 25 42 1467 9887
subst 9845 9867 9846 9884 9888
subst 9845 9846 9841 9866 9889
subst 9844 9842 9841 9890 9887
+ 9579 5
= 9892 1
+ 51 150
= 9894 231
refl 9798
law 9896
subst 9895 25 42 1467 9897
= 9580 9555
spec 9589 17 9590
spec 9899 1 9900
subst 9893 9798 9841 9898 9901
= 9837 13
= 333 1
= 1 8749
= 8749 1
= 9599 208
refl 8786
law 9908
subst 9907 1816 17 1830 9909
addS 17 0
law 9911
subst 9906 8786 183 9910 9912
refl 8726
law 9914
subst 9905 8726 183 9913 9915
subst 9904 8726 9789 9857 9916
refl 184
law 9918
subst 9903 183 9789 9917 9919
subst 9840 9797 9841 9902 9920
subst 9840 9841 9842 9891 9921
subst 9838 25 5 9839 9922
mp 185 9836 9923
intro 9924
mp 6576 1020 9925
intro 9926
gen 9927
mp 122 1020 9928
intro 9929
dne 9930
intro 9931
gen 9932
gen 9933
mp 191 9835 9934
intro 9935
spec 145 1 1020
+ 128 5
= 9938 18
= 2080 128
= 1677 127
imp 9940 9941
= 1689 8
= 1688 5
imp 9943 9944
all 9945
spec 40 128 1020
spec 9946 17 9947
spec 9942 5 9948
+ 1677 17
= 9950 1
+ 1 875
+ 148 5
= 1 9953
= 9953 1
+ 827 5
= 9956 1
+ 5 1464
spec 3586 1 3587
spec 32 127 9959
+ 17 1677
= 9961 25
refl 3584
law 9963
subst 9962 128 1464 9558 9964
+ 17 143
= 1553 9966
spec 3638 127 3639
spec 9967 1 9968
subst 9957 3584 9958 9965 9969
subst 9957 9958 9952 9960 9970
= 9953 13
refl 174
law 9973
subst 9972 150 875 5697 9974
subst 9955 1544 9952 9971 9975
subst 9954 174 9952 9976 9974
+ 1464 5
+ 1414 17
= 9979 1
+ 1 150
+ 5 148
= 9982 8
refl 9981
law 9984
subst 9983 150 875 5697 9985
+ 1414 1
= 9987 2060
spec 22 127 9862
spec 9988 5 9989
subst 9980 9981 9952 9986 9990
= 9950 42
refl 9938
law 9993
subst 9992 128 1464 9558 9994
subst 9951 9978 9952 9991 9995
subst 9951 9952 174 9977 9996
subst 9951 174 18 1020 9997
mp 9939 9949 9998
mp 129 9937 9999
intro 10000
mp 147 1020 10001
intro 10002
gen 10003
mp 177 1020 10004
intro 10005
dne 10006
intro 10007
gen 10008
gen 10009
gen 10010
mp 182 9936 10011
intro 10012
+ 706 1
= 10014 161
imp 10015 89
all 10016
imp 10017 89
+ 2879 1
= 10019 706
imp 10020 89
all 10021
imp 10022 89
+ 2928 495
+ 706 10024
= 10025 161
spec 10021 10024 1020
+ 772 64
+ 2879 10028
= 10029 2738
= 1 1703
refl 1690
law 10032
subst 10031 1690 142 1020 10033
subst 1327 142 1690 10034 6705
* 1703 5
+ 772 10036
+ 2879 10037
* 1703 1
= 10038 10039
= 1 1677
refl 128
law 10042
subst 10041 128 17 1020 10043
subst 371 17 128 10044 4341
= 10038 1
+ 2928 3096
+ 2044 10047
+ 64 10048
* 1690 128
* 1703 1677
= 1 10051
= 10051 1
* 1421 1464
+ 17 699
* 10055 1414
= 10056 1
+ 64 2928
+ 2044 3096
+ 10058 10059
+ 2389 772
+ 2050 3175
+ 10061 10062
= 10063 1
+ 2928 10059
+ 64 10065
+ 772 10062
+ 2389 10067
= 10068 3505
+ 772 2055
+ 772 1
+ 2050 10071
= 10070 10072
+ 3096 8
+ 5 3097
= 10074 10075
all 10076
spec 34 2928 1020
spec 10077 2044 10078
spec 10073 3096 10079
refl 10066
law 10081
subst 10069 10065 10048 10080 10082
+ 10061 1
+ 2389 10071
= 10084 10085
spec 3832 2928 3833
spec 10086 10059 10087
subst 10064 10066 10049 10083 10088
* 5 1464
* 273 1464
+ 10090 10091
* 17 1414
* 699 1414
+ 10093 10094
= 10095 1
+ 10058 10091
+ 10061 10094
= 10098 10084
= 10094 1
+ 462 706
+ 731 2879
= 10102 1
+ 2044 706
+ 2050 2879
= 10105 2055
refl 10104
law 10107
subst 10106 706 3096 5544 10108
+ 1 2879
= 10102 10110
refl 10101
law 10112
subst 10111 462 2044 2092 10113
subst 10103 10104 10059 10109 10114
* 699 8
+ 731 1001
= 10116 10117
spec 8678 1 8679
spec 10118 127 10119
subst 10100 10101 10059 10115 10120
refl 10097
law 10122
subst 10099 10091 10059 10121 10123
+ 1 10094
= 10095 10125
= 10093 1
+ 59 2928
+ 69 772
+ 1 772
= 10129 10130
= 70 2926
spec 66 5 1020
spec 10132 1 10133
refl 10128
law 10135
subst 10131 59 64 10134 10136
* 127 8
+ 163 377
= 10138 10139
all 10140
spec 74 5 1020
spec 10141 1 10142
spec 72 127 10143
subst 10127 10128 10058 10137 10144
refl 10092
law 10146
subst 10126 10090 10058 10145 10147
subst 10096 10097 10060 10124 10148
* 10055 1
+ 70 1001
= 10150 10151
* 150 1
+ 377 59
= 10153 10154
all 10155
spec 80 5 1020
spec 10156 273 10157
spec 10152 1464 10158
subst 10057 10092 10060 10149 10159
subst 10057 10060 10049 10089 10160
* 1421 128
* 10055 1677
= 10163 10150
refl 10162
law 10165
subst 10164 128 1464 9558 10166
* 1 1677
= 10051 10168
spec 3521 5 3522
refl 10050
law 10171
subst 10169 1690 1421 10170 10172
subst 10053 10162 10054 10167 10173
subst 10053 10054 10049 10161 10174
subst 10052 10050 10049 10175 10172
+ 2044 2928
+ 64 10177
+ 3096 10178
+ 2050 772
+ 2389 10180
+ 3175 10181
= 10182 1
+ 3096 10177
+ 64 10184
+ 3175 10180
+ 2389 10186
= 10187 3505
= 10186 1
+ 3096 2928
+ 2044 10190
+ 3175 772
+ 2050 10192
= 10193 2055
+ 3175 1
+ 1 3175
= 10195 10196
spec 15 3096 1020
spec 10197 2928 10198
refl 10191
law 10200
subst 10194 10190 10047 10199 10201
+ 3175 2055
+ 2050 10195
= 10203 10204
* 273 693
+ 10206 8
+ 10206 1
+ 5 10208
= 10207 10209
all 10210
spec 34 3096 1020
spec 10211 2044 10212
spec 10205 2928 10213
subst 10189 10191 10048 10202 10214
refl 10185
law 10216
subst 10188 10184 10048 10215 10217
+ 3175 3505
+ 2389 10195
= 10219 10220
spec 10211 64 10212
spec 10221 10177 10222
subst 10183 10185 10049 10218 10223
* 1690 1
+ 2928 10225
+ 3096 10226
+ 3175 10037
= 10228 10195
= 10037 1
+ 64 2044
+ 2928 10231
+ 2389 2050
+ 772 10233
= 10234 1
+ 2928 2044
+ 64 10236
+ 772 2050
+ 2389 10238
= 10239 3505
= 10071 10130
spec 15 2928 1020
spec 10241 2044 10242
refl 10237
law 10244
subst 10240 10236 10177 10243 10245
+ 772 3505
= 10247 10085
spec 10077 64 10078
spec 10248 2044 10249
subst 10235 10237 10178 10246 10250
= 10037 10071
= 10036 1
* 1421 1
* 10055 5
= 10255 1
+ 59 462
+ 69 731
= 10258 1
+ 64 462
+ 2389 731
= 10261 3505
refl 10260
law 10263
subst 10262 462 2044 2092 10264
= 10258 8647
refl 10257
law 10267
subst 10266 59 64 10134 10268
subst 10259 10260 10231 10265 10269
spec 10152 1 10158
subst 10256 10257 10231 10270 10271
= 10036 64
refl 10225
law 10274
subst 10273 1690 1421 10170 10275
subst 10253 10254 10231 10272 10276
refl 10226
law 10278
subst 10252 10225 10231 10277 10279
subst 10230 10232 10178 10251 10280
refl 10227
law 10282
subst 10229 10226 10178 10281 10283
+ 1 10037
= 10038 10285
+ 706 10226
refl 10287
law 10288
subst 10286 706 3096 5544 10289
subst 10046 10227 10179 10284 10290
subst 10046 10179 10049 10224 10291
subst 10046 10049 10050 10176 10292
subst 10040 128 17 10045 10293
subst 10030 1690 142 10035 10294
mp 10026 10027 10295
intro 10296
mp 10023 1020 10297
intro 10298
gen 10299
mp 131 1020 10300
intro 10301
dne 10302
mp 10018 1020 10303
intro 10304
gen 10305
mp 146 1020 10306
intro 10307
dne 10308
intro 10309
intro 10310
gen 10311
gen 10312
gen 10313
gen 10314
mp 173 10013 10315
intro 10316
+ 273 127
+ 10318 1
= 10319 148
imp 10320 89
all 10321
imp 10322 89
+ 699 142
+ 10324 1
= 10325 10318
imp 10326 89
all 10327
imp 10328 89
+ 10318 8
= 10330 148
spec 10327 8 1020
+ 10324 18
= 10333 1464
= 10333 1704
= 10333 1
+ 5 2009
+ 1 10337
+ 1690 128
+ 1703 1677
= 1 10340
= 10340 1
+ 1421 1464
+ 10055 1414
= 10344 1
+ 1 2009
+ 5 10346
spec 32 2009 9959
+ 273 1464
+ 5 10349
+ 699 1414
+ 17 10351
= 10352 25
= 10351 1
+ 1 10318
+ 5 10324
= 10356 8
spec 3521 127 3522
refl 10355
law 10359
subst 10357 10318 2009 10358 10360
spec 3534 1 3535
spec 7952 127 10362
subst 10354 10355 10346 10361 10363
refl 10350
law 10365
subst 10353 10349 10346 10364 10366
+ 10055 1
= 10368 3528
spec 3638 273 3639
spec 10369 1464 10370
subst 10345 10350 10347 10367 10371
subst 10345 10347 10338 10348 10372
+ 1421 128
+ 10055 1677
= 10375 10368
refl 10374
law 10377
subst 10376 128 1464 9558 10378
+ 1 1677
= 10340 10380
refl 10339
law 10382
subst 10381 1690 1421 10170 10383
subst 10342 10374 10343 10379 10384
subst 10342 10343 10338 10373 10385
subst 10341 10339 10338 10386 10383
+ 2009 13
+ 2019 1515
= 10389 1
+ 1 1421
+ 127 10391
+ 5 10055
+ 142 10393
= 10394 1
+ 127 1421
+ 1 10396
+ 142 10055
+ 5 10398
= 10399 8
+ 142 25
= 10401 9966
spec 9568 5 9569
spec 10402 273 10403
refl 10397
law 10405
subst 10400 10396 10337 10404 10406
spec 9568 1 9569
spec 2061 1421 10408
subst 10395 10397 10338 10407 10409
+ 273 13
+ 127 10411
+ 699 1515
+ 142 10413
= 10414 143
= 10413 1
+ 1 1690
+ 5 1703
= 10418 8
refl 10417
law 10420
subst 10419 1690 1421 10170 10421
spec 7952 5 10362
subst 10416 10417 10391 10422 10423
refl 10412
law 10425
subst 10415 10411 10391 10424 10426
+ 2019 1
+ 142 1698
= 10428 10429
= 8428 9565
all 10431
spec 23 127 1020
spec 10432 273 10433
spec 10430 13 10434
subst 10390 10412 10392 10427 10435
subst 10390 10392 10338 10410 10436
+ 2009 8
+ 2019 18
= 10439 10428
refl 10438
law 10441
subst 10440 8 13 8389 10442
+ 1 18
= 10333 10444
refl 10330
law 10446
subst 10445 10318 2009 10358 10447
subst 10336 10438 10388 10443 10448
subst 10336 10388 10338 10437 10449
subst 10336 10338 10339 10387 10450
subst 10335 128 17 10045 10451
subst 10334 1690 142 10035 10452
mp 10331 10332 10453
intro 10454
mp 10329 1020 10455
intro 10456
gen 10457
mp 131 1020 10458
intro 10459
dne 10460
mp 10323 1020 10461
intro 10462
gen 10463
mp 146 1020 10464
intro 10465
dne 10466
intro 10467
intro 10468
gen 10469
gen 10470
gen 10471
gen 10472
mp 160 10317 10473
intro 10474
= 2059 17
spec 6561 8 1020
+ 273 18
= 10478 1
= 10478 13
= 1 1688
refl 1677
law 10482
subst 10481 1677 127 1020 10483
refl 127
law 10485
subst 1306 127 1677 10484 10486
+ 1 1414
+ 1688 5
= 1 10489
= 10489 1
+ 1565 5
= 10492 1
+ 5 2071
spec 32 142 9959
+ 17 1690
= 10496 25
spec 2130 1 2131
refl 2060
law 10499
subst 10497 143 2071 10498 10500
+ 17 1672
= 1566 10502
spec 3638 142 3639
spec 10503 1 10504
subst 10493 2060 10494 10501 10505
subst 10493 10494 10488 10495 10506
= 10489 13
spec 2130 5 2131
refl 2080
law 10510
subst 10508 1677 1414 10509 10511
subst 10491 9987 10488 10507 10512
subst 10490 2080 10488 10513 10511
+ 142 13
+ 273 1515
= 10516 1
+ 5 1688
= 10518 8
refl 10380
law 10520
subst 10519 1677 1414 10509 10521
spec 7953 1 7954
spec 9567 5 10523
subst 10517 10380 10488 10522 10524
= 10478 1672
refl 2059
law 10527
subst 10526 8 13 8389 10528
subst 10479 10515 10488 10525 10529
subst 10479 10488 2080 10514 10530
subst 10480 1677 127 10487 10531
subst 10479 128 17 10045 10532
mp 10476 10477 10533
intro 10534
mp 6563 1020 10535
intro 10536
gen 10537
mp 131 1020 10538
intro 10539
dne 10540
mp 1608 1020 10541
intro 10542
gen 10543
mp 131 1020 10544
intro 10545
dne 10546
intro 10547
intro 10548
gen 10549
gen 10550
gen 10551
mp 141 10475 10552
intro 10553
= 1939 1
spec 121 0 1020
= 1816 1
subst 10557 5 1 1020 1942
mp 10555 10556 10558
intro 10559
intro 10560
gen 10561
gen 10562
mp 126 10554 10563
intro 10564
= 3730 208
spec 115 51 1020
= 1 6
subst 10568 208 231 3751 9744
subst 3735 231 208 10569 3732
mp 10566 10567 10570
intro 10571
gen 10572
mp 118 10565 10573
intro 10574
spec 110 1 1020
mp 3 10576 6279
intro 10577
gen 10578
mp 113 10575 10579
intro 10580
= 3736 1
spec 105 0 1020
mp 10582 10583 3741
intro 10584
gen 10585
mp 108 10581 10586
intro 10587
* 1 0
= 10589 0
spec 100 0 1020
mul0 1
law 10592
mp 10590 10591 10593
intro 10594
gen 10595
mp 103 10588 10596
intro 10597
spec 95 1 1020
spec 56 1 1020
mp 56 10599 10600
intro 10601
gen 10602
mp 98 10598 10603
intro 10604
spec 90 51 1020
spec 53 1 1020
mp 53 10606 10607
intro 10608
gen 10609
mp 93 10605 10610
intro 10611
* 69 208
* 5 208
* 17 10614
= 10613 10615
imp 84 10616
all 10617
* 59 0
* 5 10589
= 10619 10620
ind 84
* 69 0
= 10623 1
= 4249 70
= 1 4252
refl 10589
law 10627
subst 10626 10589 0 10593 10628
refl 4252
law 10630
subst 10625 0 10589 10629 10631
= 1 4249
subst 10633 4252 0 4363 10631
subst 5156 4252 10620 10632 10634
mul0 59
law 10636
subst 10624 0 10620 10635 10637
mp 10621 10622 10638
* 558 6
= 10640 1
+ 82 69
* 558 5
+ 10643 558
= 10644 1
+ 83 69
* 127 69
+ 10647 558
= 10648 1
+ 59 5
* 17 10650
+ 69 17
* 127 10652
= 10653 377
* 17 6
= 1 10655
mulS 5 1
law 10657
refl 10614
law 10659
subst 10656 10614 10650 10658 10660
refl 10651
law 10662
subst 10654 10650 10614 10661 10663
= 1 10653
* 127 356
+ 10647 377
= 10666 10667
spec 3244 59 3245
spec 10668 5 10669
subst 10665 10651 10646 10670 10663
subst 10649 10651 10615 10664 10671
+ 1 558
= 10644 10673
refl 10642
law 10675
subst 10674 82 83 1020 10676
subst 10645 10646 10615 10672 10677
mulS 69 1
law 10679
subst 10641 10642 10615 10678 10680
intro 10681
gen 10682
mp 10618 10639 10683
gen 10684
gen 10685
mp 87 10612 10686
intro 10687
* 848 5
= 10689 1
* 1 18
* 5 848
= 10692 1
+ 2926 64
+ 2928 2389
= 10695 1
+ 70 64
+ 163 2389
= 10698 6027
spec 66 1 1020
spec 65 5 10700
refl 10697
law 10702
subst 10699 64 59 10701 10703
= 10695 3920
spec 65 17 10700
refl 10694
law 10707
subst 10705 2926 70 10706 10708
subst 10696 10697 77 10704 10709
* 5 128
+ 2928 59
= 10711 10712
spec 73 17 3657
spec 10713 5 10714
subst 10693 10694 77 10710 10715
* 848 1
* 1 848
= 10717 10718
spec 66 18 1020
spec 10719 1 10720
subst 10690 10691 77 10716 10721
gen 10722
gen 10723
gen 10724
mp 81 10688 10725
intro 10726
* 17 9768
* 17 208
+ 69 10729
= 10728 10730
imp 72 10731
all 10732
* 5 3736
+ 59 4252
= 10734 10735
ind 72
* 17 1939
= 10738 1
= 69 1
+ 59 0
+ 69 0
= 10742 356
refl 10741
law 10744
subst 10743 0 4252 10634 10745
= 1 10742
add0 59
law 10748
subst 10747 10741 59 10749 10745
subst 10740 10741 10735 10746 10750
= 10738 70
refl 10734
law 10753
subst 10752 3736 1 3741 10754
subst 10739 59 10735 10751 10755
mp 10736 10737 10756
* 127 9782
= 10758 1
* 17 9
s 18
* 127 10761
= 10762 1
+ 68 17
* 127 18
+ 10765 127
= 10766 1
+ 71 17
+ 558 163
+ 10769 127
= 10770 1
+ 70 17
+ 69 10772
+ 163 127
+ 558 10774
= 10775 559
* 127 6
= 1 10777
mulS 17 1
law 10779
refl 10729
law 10781
subst 10778 10729 10772 10780 10782
refl 10773
law 10784
subst 10776 10772 10729 10783 10785
+ 10769 1
+ 558 6027
= 10787 10788
+ 6336 1
+ 616 8
= 10790 10791
all 10792
spec 23 69 1020
spec 10793 70 10794
spec 10789 17 10795
subst 10771 10773 10730 10786 10796
= 10766 1464
refl 10764
law 10799
subst 10798 68 71 1020 10800
subst 10767 10768 10730 10797 10801
mulS 17 8
law 10803
subst 10763 10764 10730 10802 10804
= 10758 377
addS 5 1
law 10807
refl 10728
law 10809
subst 10806 9768 9 10808 10810
subst 10759 10760 10730 10805 10811
intro 10812
gen 10813
mp 10733 10757 10814
gen 10815
gen 10816
mp 75 10727 10817
intro 10818
= 10614 3868
imp 65 10820
all 10821
= 10589 48
ind 65
= 4252 1
subst 9373 48 0 9372 9375
subst 10825 0 48 10826 10593
mp 10823 10824 10827
= 10655 1
= 10652 1
= 1 3474
spec 62 1 1020
spec 61 5 10832
subst 10831 3868 3894 10833 3930
= 10652 42
refl 10650
law 10836
subst 10835 59 64 1020 10837
subst 10830 3894 3868 10834 10838
subst 10829 10650 3868 10839 10658
intro 10840
gen 10841
mp 10822 10828 10842
gen 10843
mp 67 10819 10844
intro 10845
* 6 208
+ 10614 208
= 10847 10848
imp 61 10849
all 10850
+ 10589 0
= 9060 10852
ind 61
= 9064 1
+ 4252 0
= 1 10856
add0 10589
law 10858
refl 10852
law 10860
subst 10857 10852 10589 10859 10861
subst 5156 10589 10852 10862 10629
subst 10855 0 10852 10863 9068
mp 10853 10854 10864
* 183 6
= 10866 1
+ 6593 183
= 10868 1
+ 60 6
+ 69 5
+ 10871 183
= 10872 1
+ 60 5
s 10874
+ 10871 17
s 10876
= 10877 1
+ 10650 1
s 10879
+ 10652 5
s 10881
= 10882 1
+ 10650 208
+ 10652 6
= 10885 9770
refl 10884
law 10887
subst 10886 10650 10614 10661 10888
= 1 10885
addS 10650 1
law 10891
subst 10890 10884 10880 10892 10888
subst 10883 10884 10848 10889 10893
= 10877 208
+ 10871 1
+ 356 5
= 10896 10897
+ 6270 1
+ 559 5
= 10899 10900
all 10901
spec 29 59 1020
spec 10902 1 10903
spec 10898 5 10904
refl 10875
law 10906
subst 10895 10874 10879 10905 10907
subst 10878 10880 10848 10894 10908
addS 60 5
law 10910
subst 10873 10875 10848 10909 10911
= 10868 9774
subst 10913 58 60 1020 9195
subst 10869 10870 10848 10912 10914
mulS 6 1
law 10916
subst 10867 9193 10848 10915 10917
intro 10918
gen 10919
mp 10851 10865 10920
gen 10921
mp 63 10846 10922
intro 10923
* 51 208
= 10925 208
imp 56 10926
all 10927
* 51 0
= 10929 0
ind 56
mul0 51
law 10932
mp 10930 10931 10933
* 51 6
= 10935 1
+ 55 51
+ 3666 51
= 10938 1
+ 55 0
s 10940
+ 3666 0
s 10942
= 10943 1
s 55
s 3666
= 10946 208
refl 10945
law 10948
subst 10947 55 1 1020 10949
= 10943 208
add0 55
law 10952
refl 10941
law 10954
subst 10951 10940 55 10953 10955
subst 10944 10945 208 10950 10956
addS 55 0
law 10958
subst 10939 10941 208 10957 10959
mulS 51 1
law 10961
subst 10936 10937 208 10960 10962
intro 10963
gen 10964
mp 10928 10934 10965
mp 57 10924 10966
intro 10967
= 4250 1
+ 10589 1
+ 4252 5
= 10971 1
= 10971 13
refl 10970
law 10974
subst 10973 10589 0 10593 10975
subst 10972 2 1 6279 10976
mulS 1 0
law 10978
subst 10969 10970 1 10977 10979
gen 10980
mp 54 10968 10981
intro 10982
* 0 208
= 10984 0
imp 49 10985
all 10986
* 0 0
= 10988 0
ind 49
mul0 0
law 10991
mp 10989 10990 10992
* 0 6
= 10994 1
+ 48 0
+ 6282 0
= 10997 1
add0 48
law 10999
subst 10998 48 0 1020 11000
mulS 0 1
law 11002
subst 10995 10996 0 11001 11003
intro 11004
gen 11005
mp 10987 10993 11006
mp 50 10983 11007
intro 11008
= 128 25
= 127 17
imp 11010 11011
= 143 8
imp 11013 6351
all 11014
spec 40 17 1020
spec 11015 5 11016
spec 11012 1 11017
= 875 1
spec 14 5 3731
subst 11019 13 8 11020 1020
subst 1803 42 8 11021 1467
mp 36 11018 11022
intro 11023
gen 11024
gen 11025
gen 11026
mp 47 11009 11027
intro 11028
+ 17 208
= 11030 9768
imp 11031 37
imp 38 11032
all 11033
= 1939 3736
imp 11035 119
ind 38
subst 10557 3736 1 3741 1020
subst 632 1939 1 11038 1945
intro 11039
mp 11036 11037 11040
= 9842 9
inj 25 8
law 11043
+ 127 6
= 11045 1
subst 11046 9768 9 10808 1020
= 1 11045
addS 17 1
law 11049
refl 11030
law 11051
subst 11048 11030 9842 11050 11052
subst 9845 11030 9 11047 11053
mp 11042 11044 11054
mp 36 1020 11055
intro 11056
intro 11057
gen 11058
mp 11034 11041 11059
gen 11060
gen 11061
mp 41 11029 11062
intro 11063
+ 127 18
= 11065 1
+ 848 5
= 11067 1
+ 1515 1
+ 17 128
= 865 11070
spec 3638 17 3639
spec 11071 1 11072
= 11067 13
refl 19
law 11075
subst 11074 18 1515 1525 11076
subst 11068 11069 31 11073 11077
= 1 11067
+ 848 1
+ 127 25
= 11080 11081
spec 2082 5 2083
spec 11082 1 11083
subst 11079 19 20 11084 11076
subst 11066 19 31 11078 11085
gen 11086
gen 11087
gen 11088
mp 35 11064 11089
intro 11090
+ 17 13
+ 150 17
= 1 11093
spec 2082 1 2083
spec 3637 5 11095
refl 26
law 11097
subst 11094 26 11092 11096 11098
= 11065 128
refl 20
law 11101
subst 11100 8 13 8389 11102
subst 11066 11092 26 11099 11103
subst 11068 20 26 11104 11084
gen 11105
gen 11106
gen 11107
mp 30 11091 11108
intro 11109
+ 18 208
+ 17 9768
= 11111 11112
imp 21 11113
all 11114
+ 8 0
+ 5 3736
= 11116 11117
ind 21
+ 18 0
= 11120 1
= 18 25
= 1 1939
refl 3736
law 11124
subst 11123 3736 1 3741 11125
subst 11122 1 3736 11126 1947
add0 8
law 11128
subst 11121 8 11117 11127 11129
mp 11118 11119 11130
+ 848 6
= 11132 1
s 19
s 11067
= 11135 1
s 20
s 11065
= 11138 1
+ 17 9
+ 127 10761
= 11141 128
= 1 9782
subst 11143 9768 9 10808 9819
refl 11140
law 11145
subst 11142 9 9768 11144 11146
= 1 11141
addS 17 8
law 11149
subst 11148 11140 11137 11150 11146
subst 11139 11140 11112 11147 11151
= 11135 208
refl 11134
law 11154
subst 11153 19 20 1020 11155
subst 11136 11137 11112 11152 11156
addS 18 1
law 11158
subst 11133 11134 11112 11157 11159
intro 11160
gen 11161
mp 11115 11131 11162
gen 11163
gen 11164
mp 24 11110 11165
intro 11166
+ 208 5
= 9768 11168
imp 14 11169
all 11170
= 3736 2
ind 14
= 1 4352
refl 2
law 11175
subst 11174 2 1 6279 11176
subst 10555 1 2 11177 3741
mp 11172 11173 11178
= 10761 1
s 13
+ 6 17
= 1 11182
spec 11 1 1020
spec 10 5 11184
refl 11168
law 11186
subst 11183 11168 11181 11185 11187
= 10761 208
refl 9
law 11190
subst 11189 8 13 1020 11191
subst 11180 11181 11168 11188 11192
subst 9783 9 11168 11193 10808
intro 11194
gen 11195
mp 11171 11179 11196
gen 11197
mp 16 11167 11198
intro 11199
+ 6 208
s 9768
= 11201 11202
imp 10 11203
all 11204
+ 208 0
= 11206 3737
ind 10
+ 6 0
= 11209 1
subst 9722 1 3736 11126 9744
add0 208
law 11212
subst 11210 208 3737 11211 11213
mp 11207 11208 11214
+ 183 6
= 11216 1
s 7
s 9784
= 11219 1
s 9
s 10761
= 11222 208
refl 11221
law 11224
subst 11223 9 9768 11144 11225
= 11219 208
refl 11218
law 11228
subst 11227 7 9 1020 11229
subst 11220 11221 11202 11226 11230
addS 6 1
law 11232
subst 11217 11218 11202 11231 11233
intro 11234
gen 11235
mp 11205 11215 11236
gen 11237
mp 12 11200 11238
intro 11239
+ 0 208
= 11241 208
imp 3 11242
all 11243
= 4356 0
ind 3
mp 11245 11246 4358
+ 0 6
= 11248 1
s 2
s 4352
= 11251 208
refl 11250
law 11253
subst 11252 2 1 1020 11254
addS 0 1
law 11256
subst 11249 11250 208 11255 11257
intro 11258
gen 11259
mp 11244 11247 11260
mp 4 11240 11261"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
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
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((n0 = 0) → (n3 = (n1 * n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∀ n3 : Nat, ((((n0 = 0) → (n3 = (n1 * n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 * n2)))))) → (n3 = (Nat.succ 0)))))))))) :=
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
