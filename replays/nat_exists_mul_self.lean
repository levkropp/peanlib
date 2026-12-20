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
  peanis_table% "v n0
* 0 0
v n1
= 1 2
bot
imp 3 4
all 5
imp 6 4
v n2
* 8 8
+ 9 0
v n3
= 10 11
imp 12 4
all 13
imp 14 4
s 11
+ 16 0
s 8
* 18 18
= 17 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 15 24
imp 25 4
* 2 2
+ 27 0
= 28 11
imp 29 4
all 30
imp 31 4
s 2
* 33 33
= 17 34
imp 35 4
all 36
imp 37 4
imp 38 4
imp 32 39
imp 40 4
* 2 0
= 42 8
imp 41 43
imp 26 44
all 45
all 46
imp 7 47
imp 47 7
imp 49 4
imp 48 50
imp 51 4
all 52"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 102 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 102 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 98 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 102 177
all 178
all 179
imp 168 98
imp 102 181
all 182
all 183
= 7 17
imp 185 83
all 186
imp 187 83
imp 164 188
all 189
all 190
imp 176 83
imp 192 168
all 193
all 194
* 17 17
+ 196 1
= 197 106
imp 198 83
all 199
imp 200 83
* 5 5
+ 202 1
= 203 106
imp 204 83
all 205
imp 206 83
s 106
+ 208 1
* 6 6
= 209 210
imp 211 83
all 212
imp 213 83
imp 214 83
imp 207 215
imp 216 83
imp 217 102
imp 201 218
all 219
all 220
all 221
* 140 140
= 209 223
imp 224 83
all 225
imp 226 83
imp 227 83
imp 201 228
imp 229 83
imp 217 98
imp 230 231
all 232
all 233
all 234
s 202
+ 236 1
= 237 210
imp 238 83
all 239
imp 240 83
all 241
= 203 202
imp 243 83
all 244
imp 245 83
imp 241 83
imp 246 247
imp 248 83
all 249
= 203 196
imp 251 83
all 252
imp 253 83
s 196
+ 255 1
= 256 210
imp 257 83
all 258
imp 259 83
imp 260 83
imp 254 261
imp 262 83
= 1 5
imp 263 264
all 265
all 266
= 202 17
imp 217 264
imp 268 269
all 270
all 271
all 272
* 0 0
+ 274 1
= 275 0
imp 276 83
all 277
imp 278 83
+ 51 1
* 51 51
= 280 281
imp 282 83
all 283
imp 284 83
imp 285 83
imp 279 286
imp 287 83
= 203 17
imp 289 83
all 290
imp 291 83
= 141 210
imp 293 83
all 294
imp 295 83
imp 296 83
imp 292 297
imp 298 83
= 203 208
imp 300 83
all 301
imp 302 83
s 208
+ 304 1
= 305 210
imp 306 83
all 307
imp 308 83
imp 309 83
imp 303 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 299 315
all 316
all 317
imp 299 83
all 319
imp 320 83
all 321
= 59 17
imp 217 323
imp 230 324
all 325
all 326
* 1 1
= 328 5
imp 329 83
all 330
imp 331 83
imp 327 332
imp 332 327
hyp
= 197 121
imp 336 83
all 337
imp 338 83
s 121
+ 340 1
= 341 223
imp 342 83
all 343
imp 344 83
imp 345 83
imp 339 346
imp 347 83
= 203 121
imp 349 83
all 350
imp 351 83
= 341 210
imp 353 83
all 354
imp 355 83
imp 356 83
imp 352 357
imp 358 83
= 59 106
imp 359 360
imp 348 361
all 362
all 363
= 69 1
* 106 106
= 64 366
= 1 17
= 196 106
= 366 121
v n5
= 203 371
imp 372 83
all 373
imp 374 83
s 371
+ 376 1
= 377 210
imp 378 83
all 379
imp 380 83
imp 381 83
imp 375 382
imp 383 83
= 1 106
imp 384 385
imp 370 386
= 202 371
v n6
= 203 389
imp 390 83
all 391
imp 392 83
s 389
+ 394 1
= 395 210
imp 396 83
all 397
imp 398 83
imp 399 83
imp 393 400
imp 401 83
imp 402 264
imp 388 403
all 404
spec 272 106 335
spec 405 17 406
spec 387 5 407
mp 369 408 335
mp 348 409 335
refl 5
law 411
subst 368 5 17 410 412
* 106 1
= 414 366
spec 387 1 407
mp 369 416 335
mp 359 417 335
refl 1
law 419
subst 264 1 17 418 420
refl 196
law 422
subst 415 17 1 421 423
subst 367 17 5 413 424
subst 365 196 106 335 425
intro 426
intro 427
gen 428
gen 429
mp 364 335 430
intro 431
gen 432
mp 331 335 433
intro 434
dne 435
intro 436
mp 334 335 437
spec 321 1 335
= 328 17
imp 440 83
all 441
imp 442 83
spec 441 1 335
spec 363 1 335
spec 325 1 445
mp 299 446 335
mp 299 447 335
mp 329 444 448
intro 449
mp 443 335 450
intro 451
gen 452
mp 320 439 453
intro 454
dne 455
intro 456
mp 333 438 457
intro 458
gen 459
intro 460
= 203 140
imp 462 83
all 463
imp 464 83
s 140
+ 466 1
= 467 210
imp 468 83
all 469
imp 470 83
imp 471 83
imp 465 472
imp 473 83
imp 474 83
all 475
imp 476 83
imp 321 477
all 478
= 203 0
imp 480 83
all 481
imp 482 83
= 280 210
imp 484 83
all 485
imp 486 83
imp 487 83
imp 483 488
imp 489 83
imp 490 83
all 491
imp 492 83
ind 321
spec 491 0 335
mp 288 495 335
intro 496
mp 493 494 497
= 203 340
imp 499 83
all 500
imp 501 83
s 340
+ 503 1
= 504 210
imp 505 83
all 506
imp 507 83
imp 508 83
imp 502 509
imp 510 83
imp 511 83
all 512
imp 513 83
imp 217 514
spec 317 5 335
spec 515 1 516
mp 299 517 335
mp 315 335 518
intro 519
gen 520
mp 320 335 521
intro 522
dne 523
intro 524
gen 525
mp 479 498 526
mp 322 461 527
intro 528
+ 210 1
= 530 140
imp 531 83
all 532
imp 533 83
s 6
* 535 535
= 467 536
imp 537 83
all 538
imp 539 83
imp 540 83
imp 534 541
imp 542 83
spec 313 157 335
+ 223 1
= 545 5
imp 546 83
all 547
imp 548 83
* 466 466
= 7 550
imp 551 83
all 552
imp 553 83
imp 554 83
imp 549 555
imp 556 83
* 157 157
= 8 223
imp 559 83
all 560
imp 561 83
= 210 1
imp 562 563
imp 549 564
spec 183 558 335
spec 565 6 566
= 305 5
imp 568 83
all 569
imp 570 83
imp 571 83
= 8 208
imp 573 83
all 574
imp 575 83
imp 572 576
spec 194 6 335
spec 577 558 578
mp 472 579 335
mp 534 567 580
mp 296 335 335
intro 582
intro 583
mp 298 335 584
intro 585
dne 586
mp 296 581 587
spec 249 157 335
subst 557 558 6 588 589
mp 543 544 590
intro 591
mp 315 335 592
intro 593
spec 313 1 335
= 25 140
imp 596 83
all 597
imp 598 83
= 197 5
imp 600 83
all 601
imp 602 83
imp 115 603
imp 201 604
+ 366 1
= 606 17
imp 607 83
all 608
imp 609 83
= 606 5
imp 611 83
all 612
imp 613 83
imp 102 614
imp 610 615
all 616
spec 119 328 335
spec 617 5 618
spec 605 6 619
mp 292 335 335
intro 621
intro 622
mp 298 335 623
intro 624
dne 625
mp 292 620 626
spec 96 5 335
mp 599 627 628
mp 465 335 629
mp 471 630 335
intro 631
mp 474 595 632
intro 633
mp 315 335 634
intro 635
mp 472 594 636
intro 637
dne 638
intro 639
gen 640
gen 641
mp 318 529 642
intro 643
+ 274 0
= 645 0
spec 277 0 335
= 645 1
+ 0 0
add0 0
law 650
+ 1 0
= 645 652
mul0 0
law 654
refl 645
law 656
subst 653 274 0 655 657
subst 648 649 0 651 658
mp 646 647 659
intro 660
mp 279 335 661
+ 51 0
= 663 281
spec 283 0 335
= 663 1
= 1 281
spec 56 51 335
refl 281
law 669
subst 667 281 51 668 670
add0 51
law 672
subst 666 51 281 671 673
mp 664 665 674
intro 675
mp 285 662 676
intro 677
mp 288 644 678
intro 679
= 203 366
imp 681 83
all 682
imp 683 83
s 366
+ 685 1
= 686 210
imp 687 83
all 688
imp 689 83
imp 690 83
imp 684 691
imp 692 83
imp 693 368
spec 266 5 335
spec 694 1 695
= 7 223
imp 697 83
all 698
imp 699 83
imp 700 83
imp 603 701
imp 702 83
= 1 196
refl 202
law 705
subst 704 202 17 335 706
subst 703 17 202 707 335
mp 263 696 708
intro 709
intro 710
gen 711
gen 712
gen 713
mp 273 680 714
intro 715
= 197 196
imp 717 83
all 718
imp 719 83
= 256 223
imp 721 83
all 722
imp 723 83
imp 724 83
imp 720 725
imp 726 83
= 197 366
imp 728 83
all 729
imp 730 83
= 686 223
imp 732 83
all 733
imp 734 83
imp 735 83
imp 731 736
imp 737 83
imp 693 98
imp 738 739
* 121 121
= 197 741
imp 742 83
all 743
imp 744 83
s 741
+ 746 1
= 747 223
imp 748 83
all 749
imp 750 83
imp 751 83
imp 745 752
imp 753 83
= 203 741
imp 755 83
all 756
imp 757 83
= 747 210
imp 759 83
all 760
imp 761 83
imp 762 83
imp 758 763
imp 764 83
imp 765 98
imp 754 766
all 767
spec 234 202 335
spec 768 1 769
spec 740 5 770
mp 263 771 335
spec 249 5 335
mp 727 772 773
intro 774
gen 775
gen 776
mp 267 716 777
intro 778
spec 86 328 335
mp 246 335 780
spec 241 1 335
mp 241 781 782
intro 783
gen 784
mp 250 779 785
intro 786
s 328
+ 1 1
+ 788 789
= 790 558
spec 239 789 335
+ 5 5
+ 236 793
= 794 1
+ 1 328
+ 1 796
+ 51 797
= 1 210
* 280 280
+ 51 5
* 801 801
= 802 1
+ 280 796
+ 801 1
+ 51 8
= 805 806
all 807
spec 23 51 335
spec 808 1 809
spec 807 796 810
* 51 280
* 1 280
+ 812 813
* 51 801
* 5 801
+ 815 816
= 817 1
+ 280 813
+ 801 816
= 820 805
= 816 1
+ 52 328
* 5 51
+ 824 202
+ 1 202
= 825 826
spec 53 1 335
refl 823
law 829
subst 827 52 1 828 830
* 5 280
+ 824 59
= 832 833
spec 74 1 335
spec 73 51 835
spec 834 1 836
subst 822 823 796 831 837
refl 819
law 839
subst 821 813 796 838 840
+ 1 816
= 817 842
= 815 1
+ 281 55
* 51 5
+ 281 846
= 847 1
+ 51 55
+ 51 846
= 850 280
spec 56 1 335
refl 849
law 853
subst 851 55 1 852 854
+ 1 846
= 847 856
refl 845
law 858
subst 857 281 51 668 859
subst 848 849 280 855 860
= 812 845
* 51 8
+ 846 55
= 863 864
all 865
spec 74 51 335
spec 866 51 867
spec 862 1 868
subst 844 845 280 861 869
refl 814
law 871
subst 843 812 280 870 872
subst 818 819 804 841 873
* 801 1
+ 55 59
= 875 876
all 877
spec 80 51 335
spec 878 1 879
spec 877 280 880
subst 803 814 804 874 881
subst 803 804 798 811 882
* 280 157
* 801 6
= 885 875
= 6 1
+ 1 51
spec 15 1 335
spec 14 51 889
+ 5 51
= 1 891
= 891 1
s 652
+ 5 0
s 895
= 896 157
add0 1
law 898
refl 894
law 900
subst 897 652 1 899 901
addS 1 0
law 903
subst 893 894 157 902 904
refl 888
law 906
subst 892 888 157 905 907
subst 887 888 280 890 908
refl 884
law 910
subst 886 157 280 909 911
* 1 6
= 210 913
refl 558
law 915
subst 914 157 280 909 916
subst 563 884 800 912 917
subst 563 800 798 883 918
subst 799 558 798 919 916
+ 51 328
+ 921 789
+ 51 202
+ 923 793
= 924 1
+ 328 789
+ 51 926
+ 202 793
+ 51 928
= 929 280
= 928 1
+ 328 1
+ 1 932
+ 202 5
+ 5 934
= 935 8
= 203 826
spec 15 328 335
spec 937 1 938
refl 933
law 940
subst 936 932 796 939 941
+ 202 8
+ 5 203
= 943 944
+ 196 8
+ 5 197
= 946 947
all 948
spec 34 328 335
spec 949 1 950
spec 945 1 951
subst 931 933 797 942 952
refl 927
law 954
subst 930 926 797 953 955
+ 923 1
+ 51 203
= 957 958
spec 808 328 809
spec 959 789 960
subst 925 927 798 956 961
+ 1 793
= 794 963
= 236 1
+ 328 51
spec 937 51 938
+ 202 51
= 1 968
= 968 1
+ 328 0
s 971
+ 202 0
s 973
= 974 157
add0 328
law 976
refl 972
law 978
subst 975 971 328 977 979
addS 328 0
law 981
subst 970 972 788 980 982
refl 966
law 984
subst 969 966 788 983 985
subst 965 966 921 967 986
refl 790
law 988
subst 964 788 921 987 989
subst 795 922 798 962 990
subst 795 798 558 920 991
mp 791 792 992
intro 993
gen 994
mp 242 787 995
intro 996
= 8 106
imp 998 83
all 999
imp 1000 83
= 17 1
imp 1001 1002
imp 115 1003
spec 183 5 335
spec 1004 1 1005
= 606 121
imp 1007 83
all 1008
imp 1009 83
imp 359 115
imp 1010 1011
= 197 371
imp 1013 83
all 1014
imp 1015 83
imp 384 102
imp 1016 1017
all 1018
spec 221 17 335
spec 1019 5 1020
spec 1012 1 1021
mp 201 335 335
intro 1023
intro 1024
mp 229 335 1025
intro 1026
dne 1027
mp 201 1022 1028
mp 217 1029 335
mp 102 1006 1030
imp 359 102
imp 339 1032
spec 1019 1 1020
spec 1033 5 1034
mp 207 335 335
intro 1036
intro 1037
mp 216 335 1038
intro 1039
dne 1040
mp 207 1035 1041
mp 230 1042 335
mp 168 1031 1043
intro 1044
intro 1045
gen 1046
gen 1047
gen 1048
mp 235 997 1049
intro 1050
imp 188 83
spec 194 1 335
spec 193 5 1053
= 209 106
imp 1055 83
all 1056
imp 1057 83
spec 153 17 335
= 530 106
imp 1060 83
all 1061
imp 1062 83
= 341 5
imp 1064 83
all 1065
imp 1066 83
imp 549 1067
imp 345 1068
= 377 17
imp 1070 83
all 1071
imp 1072 83
= 377 5
imp 1074 83
all 1075
imp 1076 83
imp 102 1077
imp 1073 1078
all 1079
spec 119 140 335
spec 1080 558 1081
spec 1069 17 1082
mp 214 335 335
intro 1084
intro 1085
mp 216 335 1086
intro 1087
dne 1088
mp 214 1083 1089
= 530 196
imp 1091 83
all 1092
imp 1093 83
= 545 366
imp 1095 83
all 1096
imp 1097 83
imp 614 549
imp 1098 1099
* 208 208
+ 1101 1
= 1102 17
imp 1103 83
all 1104
imp 1105 83
= 1102 5
imp 1107 83
all 1108
imp 1109 83
imp 102 1110
imp 1106 1111
all 1112
spec 119 558 335
spec 1113 202 1114
spec 1100 17 1115
= 141 106
imp 1117 83
all 1118
imp 1119 83
= 545 129
imp 1121 83
all 1122
imp 1123 83
imp 176 1124
imp 1120 1125
= 209 121
imp 1127 83
all 1128
imp 1129 83
* 208 17
+ 1131 1
* 121 5
= 1132 1133
imp 1134 83
all 1135
imp 1136 83
imp 102 1137
imp 1130 1138
all 1139
= 341 106
imp 1141 83
all 1142
imp 1143 83
* 340 17
+ 1145 1
= 1146 129
imp 1147 83
all 1148
imp 1149 83
imp 102 1150
imp 1144 1151
all 1152
all 1153
spec 138 157 335
spec 1154 5 1155
spec 1140 157 1156
spec 1126 5 1157
mp 188 1158 335
mp 188 1159 335
mp 1094 1116 1160
mp 201 1161 335
mp 1063 1090 1162
mp 1058 1059 1163
intro 1164
mp 1052 1054 1165
intro 1166
intro 1167
gen 1168
gen 1169
gen 1170
mp 222 1051 1171
intro 1172
imp 168 83
spec 190 1 335
spec 189 5 1175
mp 1174 1176 335
mp 176 335 1177
intro 1178
dne 1179
intro 1180
gen 1181
gen 1182
mp 195 1173 1183
intro 1184
imp 264 83
spec 179 1 335
spec 178 5 1187
imp 115 83
imp 1189 1001
spec 170 5 335
spec 1190 1 1191
mp 164 1192 335
mp 168 1188 1193
imp 1002 115
spec 104 5 335
spec 1195 1 1196
subst 264 1 5 335 420
mp 98 1197 1198
mp 102 335 1199
intro 1200
mp 1186 1194 1201
intro 1202
gen 1203
gen 1204
mp 191 1185 1205
intro 1206
= 141 17
imp 1208 83
all 1209
imp 1210 83
spec 153 5 335
= 209 17
imp 1213 83
all 1214
imp 1215 83
= 209 5
imp 1217 83
all 1218
imp 1219 83
imp 102 1220
imp 1216 1221
= 341 17
imp 1223 83
all 1224
imp 1225 83
imp 102 1067
imp 1226 1227
all 1228
spec 119 6 335
spec 1229 1 1230
spec 1222 5 1231
imp 1002 83
imp 1233 1220
imp 115 1234
spec 179 5 335
spec 1235 1 1236
mp 102 1237 335
mp 172 1238 335
mp 176 1232 1239
mp 168 1240 335
mp 1211 1212 1241
intro 1242
dne 1243
intro 1244
intro 1245
gen 1246
gen 1247
mp 184 1207 1248
intro 1249
spec 162 1 335
mp 156 1251 335
spec 1142 1 335
+ 340 5
= 1254 1
+ 106 5
+ 121 17
= 1 1257
refl 1256
law 1259
subst 1258 1256 17 335 1260
refl 17
law 1262
subst 385 17 1256 1261 1263
= 1254 122
subst 368 5 157 335 412
+ 1 106
+ 51 1267
+ 106 157
+ 121 6
= 1 1270
= 1270 1
+ 106 280
+ 121 801
= 1274 1
+ 51 107
+ 121 5
+ 51 1277
= 1278 280
+ 1 121
= 122 1280
spec 15 106 335
spec 1281 1 1282
refl 1276
law 1284
subst 1279 107 1267 1283 1285
+ 121 280
+ 51 122
= 1287 1288
+ 371 8
+ 371 1
+ 5 1291
= 1290 1292
all 1293
spec 34 106 335
spec 1294 51 1295
spec 1289 1 1296
subst 1275 1276 1268 1286 1297
= 1270 122
refl 1269
law 1300
subst 1299 157 280 909 1301
subst 1272 1273 1268 1298 1302
subst 1271 1269 1268 1303 1301
+ 51 106
+ 1305 1
+ 51 121
+ 1307 5
= 1308 1
+ 1307 1
= 1310 1288
spec 808 106 809
spec 1311 1 1312
subst 1309 1276 1268 1286 1313
= 1254 13
= 340 1
+ 106 51
spec 1281 51 1282
+ 121 51
= 1 1319
= 1319 1
+ 106 0
s 1322
+ 121 0
s 1324
= 1325 157
add0 106
law 1327
refl 1323
law 1329
subst 1326 1322 106 1328 1330
addS 106 0
law 1332
subst 1321 1323 208 1331 1333
refl 1317
law 1335
subst 1320 1317 208 1334 1336
subst 1316 1317 1305 1318 1337
refl 209
law 1339
subst 1315 208 1305 1338 1340
subst 1255 1306 1268 1314 1341
subst 1255 1268 1269 1304 1342
subst 1265 157 5 1266 1343
subst 1255 1256 17 1264 1344
mp 1213 1253 1345
intro 1346
mp 1144 335 1347
intro 1348
gen 1349
mp 160 1252 1350
intro 1351
dne 1352
mp 1216 335 1353
intro 1354
= 106 1
= 106 107
subst 264 1 0 335 420
= 1 1322
+ 17 0
add0 17
law 1361
refl 1360
law 1363
subst 1359 1360 17 1362 1364
subst 1357 0 1 1358 1365
subst 1356 25 5 335 1366
mp 37 335 1367
intro 1368
dne 1369
mp 1216 335 1370
intro 1371
mp 156 1355 1372
intro 1373
dne 1374
mp 1216 335 1375
intro 1376
gen 1377
mp 101 335 1378
intro 1379
dne 1380
intro 1381
intro 1382
gen 1383
gen 1384
mp 180 1250 1385
intro 1386
= 8 140
imp 1388 83
all 1389
imp 1390 83
imp 192 1391
all 1392
imp 170 1393
all 1394
imp 91 83
= 8 0
imp 1397 83
all 1398
imp 1399 83
imp 1396 1400
all 1401
ind 170
spec 91 1 335
mp 91 335 1404
intro 1405
dne 1406
intro 1407
gen 1408
mp 1402 1403 1409
= 25 208
imp 1411 83
all 1412
imp 1413 83
= 8 340
imp 1415 83
all 1416
imp 1417 83
spec 147 1 335
spec 146 17 1419
= 122 5
imp 1421 83
all 1422
imp 1423 83
imp 1424 83
= 8 121
imp 1426 83
all 1427
imp 1428 83
imp 1425 1429
spec 1430 1 335
= 341 6
imp 1432 83
all 1433
imp 1434 83
imp 1424 1435
spec 147 17 335
spec 1436 1 1437
mp 115 1438 335
subst 1067 157 5 1266 1439
mp 1216 335 1440
intro 1441
mp 1189 1431 1442
mp 1001 1420 1443
subst 1418 157 5 1266 1444
mp 1414 335 1445
intro 1446
gen 1447
mp 160 1252 1448
intro 1449
dne 1450
mp 1391 335 1451
intro 1452
spec 91 6 335
subst 576 0 1 1358 1454
mp 1391 335 1455
intro 1456
mp 156 1453 1457
intro 1458
dne 1459
intro 1460
gen 1461
intro 1462
gen 1463
mp 1395 1410 1464
mp 171 1387 1465
intro 1466
= 157 0
imp 1468 83
= 6 157
imp 1470 83
all 1471
imp 1472 83
imp 1469 1473
imp 162 1474
all 1475
= 0 0
imp 1477 83
= 0 157
imp 1479 83
all 1480
imp 1481 83
imp 1478 1482
ind 162
refl 0
law 1485
mp 1477 335 1486
intro 1487
dne 1488
intro 1489
mp 1483 1484 1490
= 157 157
spec 1471 1 335
refl 157
law 1494
mp 1492 1493 1495
intro 1496
intro 1497
intro 1498
gen 1499
mp 1476 1491 1500
mp 163 1467 1501
intro 1502
nz 1
law 1504
+ 5 157
= 1506 895
+ 1 6
= 1508 652
= 6 0
imp 1509 1510
+ 1 140
= 1512 13
= 140 5
imp 1513 1514
all 1515
spec 46 157 335
spec 1516 0 1517
spec 1511 5 1518
+ 17 6
= 1520 1
+ 140 5
= 1522 1
= 1 1360
add0 5
law 1525
refl 895
law 1527
subst 1524 895 5 1526 1528
subst 1523 5 895 1529 335
+ 51 13
= 1 1522
+ 51 17
+ 1533 5
= 1534 1
+ 51 18
= 1536 280
= 25 42
spec 15 5 335
spec 1538 1 1539
refl 806
law 1541
subst 1537 8 13 1540 1542
+ 1533 1
+ 51 25
= 1544 1545
spec 808 5 809
spec 1546 1 1547
subst 1535 806 1531 1543 1548
= 1522 13
= 140 1
spec 1538 51 1539
+ 17 51
= 1 1553
= 1553 1
s 1360
= 1556 157
refl 896
law 1558
subst 1557 895 5 1526 1559
addS 5 0
law 1561
subst 1555 896 6 1560 1562
refl 891
law 1564
subst 1554 891 6 1563 1565
subst 1551 891 801 1552 1566
refl 7
law 1568
subst 1550 6 801 1567 1569
subst 1523 805 1531 1549 1570
subst 1532 7 1531 1571 1569
+ 5 280
+ 17 801
= 1574 1
+ 17 280
= 1576 1545
+ 106 8
+ 5 107
= 1578 1579
all 1580
spec 34 5 335
spec 1581 51 1582
spec 1577 1 1583
subst 1575 806 1531 1543 1584
= 1520 25
refl 1506
law 1587
subst 1586 157 280 909 1588
subst 1521 1573 1531 1585 1589
subst 1521 1531 7 1572 1590
subst 1521 7 895 1530 1591
mp 1507 1519 1592
mp 1468 1505 1593
mp 83 335 1594
intro 1595
gen 1596
mp 151 335 1597
intro 1598
dne 1599
intro 1600
gen 1601
mp 154 1503 1602
intro 1603
= 209 140
imp 1605 83
all 1606
imp 1607 83
spec 1606 1 335
+ 208 5
= 1610 157
= 1 1256
refl 25
law 1613
subst 1612 25 5 335 1614
subst 368 5 25 1615 412
= 1610 1
+ 51 42
s 25
s 1256
= 1 1620
= 1620 1
+ 42 51
+ 5 106
+ 1624 51
= 1625 1
+ 1 1533
= 1573 806
spec 34 1 335
spec 33 51 1629
spec 1628 17 1630
+ 1 1553
+ 5 1317
= 1633 8
= 107 1267
spec 15 17 335
spec 1635 51 1636
refl 1632
law 1638
subst 1634 1553 1533 1637 1639
+ 1624 1
= 1641 1579
spec 23 1 335
spec 22 17 1643
spec 1642 51 1644
subst 1626 1632 1627 1640 1645
subst 1626 1627 1618 1631 1646
s 42
= 1 1625
+ 42 0
s 1650
+ 1624 0
s 1652
= 1653 157
add0 42
law 1655
refl 1651
law 1657
subst 1654 1650 42 1656 1658
addS 42 0
law 1660
subst 1626 1651 1648 1659 1661
refl 1623
law 1663
subst 1649 1623 1648 1662 1664
= 1620 157
spec 1635 1 1636
refl 1619
law 1668
subst 1666 25 42 1667 1669
subst 1622 1648 1623 1665 1670
subst 1622 1623 1618 1647 1671
subst 1621 1619 1618 1672 1669
+ 1305 5
= 1674 1
+ 51 1256
= 1676 280
refl 1545
law 1678
subst 1677 25 42 1667 1679
= 1306 1276
spec 808 17 809
spec 1681 1 1682
subst 1675 1545 1618 1680 1683
= 1610 13
= 208 1
= 1 1317
= 1317 1
= 1323 157
refl 1556
law 1690
subst 1689 1360 17 1362 1691
addS 17 0
law 1693
subst 1688 1556 140 1692 1694
refl 1553
law 1696
subst 1687 1553 140 1695 1697
subst 1686 1553 1533 1637 1698
refl 141
law 1700
subst 1685 140 1533 1699 1701
subst 1617 1544 1618 1684 1702
subst 1617 1618 1619 1673 1703
subst 1611 25 5 1616 1704
mp 142 1609 1705
intro 1706
mp 1608 335 1707
intro 1708
gen 1709
mp 101 335 1710
intro 1711
dne 1712
intro 1713
gen 1714
gen 1715
mp 148 1604 1716
intro 1717
* 371 106
+ 1719 1
= 1720 127
imp 1721 83
all 1722
imp 1723 83
* 389 121
+ 1725 1
= 1726 1719
imp 1727 83
all 1728
imp 1729 83
* 5 106
* 121 1
+ 1731 1732
+ 1719 1733
= 1734 127
spec 1728 1733 335
* 17 121
+ 1737 64
+ 1725 1738
* 1 106
= 1739 1740
+ 371 5
= 1 371
+ 389 17
= 1 1744
refl 1742
law 1746
subst 1745 1742 121 335 1747
refl 121
law 1749
subst 1743 121 1742 1748 1750
* 1744 5
+ 1737 1752
+ 1725 1753
* 1744 1
= 1754 1755
= 1 1277
refl 107
law 1758
subst 1757 107 17 335 1759
subst 385 17 107 1760 1263
= 1754 1
* 1 371
* 106 371
+ 1731 1764
+ 1763 1765
+ 64 1766
* 1742 107
* 1744 1277
= 1 1769
= 1769 1
+ 5 371
* 1772 1267
+ 17 389
+ 5 121
* 1774 1775
= 1776 1
+ 64 1731
+ 1763 1764
+ 1778 1779
* 5 17
+ 1781 1737
* 5 389
* 121 389
+ 1783 1784
+ 1782 1785
= 1786 1
+ 1731 1779
+ 64 1788
+ 1737 1785
+ 1781 1790
+ 1781 1
= 1791 1792
+ 1783 1
+ 1737 1794
+ 1737 1
+ 1783 1796
= 1795 1797
+ 1764 8
+ 1764 1
+ 5 1800
= 1799 1801
all 1802
spec 34 1731 335
spec 1803 1763 1804
spec 1798 1764 1805
refl 1789
law 1807
subst 1793 1788 1766 1806 1808
+ 1782 1
+ 1781 1796
= 1810 1811
* 17 106
+ 1813 5
+ 1814 1
+ 1813 8
= 1815 1816
all 1817
spec 23 64 335
spec 1818 1731 1819
spec 1812 1779 1820
subst 1787 1789 1767 1809 1821
* 5 1267
* 371 1267
+ 1823 1824
* 17 1775
* 389 1775
+ 1826 1827
= 1828 1
+ 1778 1824
+ 1782 1827
= 1831 1810
= 1827 1
* 371 1
+ 1834 1719
* 389 5
+ 1836 1725
= 1837 1
+ 1763 1719
+ 1783 1725
= 1840 1794
* 389 1
* 1 389
= 1842 1843
spec 66 371 335
spec 1844 106 1845
refl 1839
law 1847
subst 1841 1719 1764 1846 1848
+ 1 1725
= 1837 1850
spec 1844 1 1845
refl 1835
law 1853
subst 1851 1834 1763 1852 1854
subst 1838 1839 1779 1849 1855
* 389 8
+ 1836 1842
= 1857 1858
v n7
* 1860 8
* 1860 5
* 1860 1
+ 1862 1863
= 1861 1864
all 1865
spec 74 371 335
spec 1866 1 1867
spec 1859 106 1868
subst 1833 1835 1779 1856 1869
refl 1830
law 1871
subst 1832 1824 1779 1870 1872
+ 1 1827
= 1828 1874
= 1826 1
+ 59 1731
+ 69 1737
+ 1 1737
= 1878 1879
* 1 17
= 70 1881
spec 66 5 335
spec 1882 1 1883
refl 1877
law 1885
subst 1880 59 64 1884 1886
* 106 8
+ 129 414
= 1888 1889
all 1890
spec 74 5 335
spec 1891 1 1892
spec 72 106 1893
subst 1876 1877 1778 1887 1894
refl 1825
law 1896
subst 1875 1823 1778 1895 1897
subst 1829 1830 1780 1873 1898
* 1774 1
+ 70 1842
= 1900 1901
* 1256 1
+ 414 59
= 1903 1904
all 1905
spec 80 5 335
spec 1906 371 1907
spec 1902 1267 1908
subst 1777 1825 1780 1899 1909
subst 1777 1780 1767 1822 1910
* 1772 107
* 1774 1277
= 1913 1900
refl 1912
law 1915
subst 1914 107 1267 1283 1916
* 1 1277
= 1769 1918
+ 389 1
+ 1 389
= 1920 1921
spec 15 371 335
spec 1922 5 1923
refl 1768
law 1925
subst 1919 1742 1772 1924 1926
subst 1771 1912 1773 1917 1927
subst 1771 1773 1767 1911 1928
subst 1770 1768 1767 1929 1926
+ 1763 1731
+ 64 1931
+ 1764 1932
+ 1783 1737
+ 1781 1934
+ 1784 1935
= 1936 1
+ 1764 1931
+ 64 1938
+ 1784 1934
+ 1781 1940
= 1941 1792
= 1940 1
+ 1764 1731
+ 1763 1944
+ 1784 1737
+ 1783 1946
= 1947 1794
+ 1784 1
+ 1 1784
= 1949 1950
spec 15 1764 335
spec 1951 1731 1952
refl 1945
law 1954
subst 1948 1944 1765 1953 1955
+ 1784 1794
+ 1783 1949
= 1957 1958
* 371 1860
+ 1960 8
+ 1960 1
+ 5 1962
= 1961 1963
all 1964
spec 34 1764 335
spec 1965 1763 1966
spec 1959 1731 1967
subst 1943 1945 1766 1956 1968
refl 1939
law 1970
subst 1942 1938 1766 1969 1971
+ 1784 1792
+ 1781 1949
= 1973 1974
spec 1965 64 1966
spec 1975 1931 1976
subst 1937 1939 1767 1972 1977
* 1742 1
+ 1731 1979
+ 1764 1980
+ 1784 1753
= 1982 1949
= 1753 1
+ 64 1763
+ 1731 1985
+ 1781 1783
+ 1737 1987
= 1988 1
+ 1731 1763
+ 64 1990
+ 1737 1783
+ 1781 1992
= 1993 1792
= 1796 1879
spec 15 1731 335
spec 1995 1763 1996
refl 1991
law 1998
subst 1994 1990 1931 1997 1999
+ 1737 1792
= 2001 1811
spec 1803 64 1804
spec 2002 1763 2003
subst 1989 1991 1932 2000 2004
= 1753 1796
= 1752 1
* 1772 1
* 1774 5
= 2009 1
+ 59 1834
+ 69 1836
= 2012 1
+ 64 1834
+ 1781 1836
= 2015 1792
refl 2014
law 2017
subst 2016 1834 1763 1852 2018
+ 1 1836
= 2012 2020
refl 2011
law 2022
subst 2021 59 64 1884 2023
subst 2013 2014 1985 2019 2024
spec 1902 1 1908
subst 2010 2011 1985 2025 2026
= 1752 64
refl 1979
law 2029
subst 2028 1742 1772 1924 2030
subst 2007 2008 1985 2027 2031
refl 1980
law 2033
subst 2006 1979 1985 2032 2034
subst 1984 1986 1932 2005 2035
refl 1981
law 2037
subst 1983 1980 1932 2036 2038
+ 1 1753
= 1754 2040
+ 1719 1980
refl 2042
law 2043
subst 2041 1719 1764 1846 2044
subst 1762 1981 1933 2039 2045
subst 1762 1933 1767 1978 2046
subst 1762 1767 1768 1930 2047
subst 1756 107 17 1761 2048
subst 1741 1742 121 1751 2049
mp 1735 1736 2050
intro 2051
mp 1730 335 2052
intro 2053
gen 2054
mp 110 335 2055
intro 2056
dne 2057
mp 1724 335 2058
intro 2059
gen 2060
mp 125 335 2061
intro 2062
dne 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
gen 2069
mp 139 1718 2070
intro 2071
= 122 17
imp 2073 83
all 2074
imp 2075 83
= 1291 106
imp 2077 83
all 2078
imp 2079 83
+ 121 8
= 2081 17
spec 2078 8 335
+ 371 18
= 2084 1
= 2084 13
= 1 121
+ 371 17
= 1 2088
refl 1277
law 2090
subst 2089 1277 106 335 2091
refl 106
law 2093
subst 2087 106 1277 2092 2094
+ 1 1775
+ 1277 1
+ 2088 5
= 1 2098
= 2098 1
+ 1775 1
+ 17 371
+ 2102 5
= 2103 1
+ 5 1280
spec 1581 1 1582
spec 32 121 2106
+ 5 122
+ 17 1742
= 2109 25
+ 1 371
= 1291 2111
spec 15 121 335
spec 2112 1 2113
refl 2108
law 2115
subst 2110 122 1280 2114 2116
+ 2102 1
+ 17 1291
= 2118 2119
+ 1256 1
= 2121 1578
all 2122
spec 23 5 335
spec 2123 121 2124
spec 2120 1 2125
subst 2104 2108 2105 2117 2126
subst 2104 2105 2096 2107 2127
= 2098 13
spec 2112 5 2113
refl 2097
law 2131
subst 2129 1277 1775 2130 2132
subst 2100 2101 2096 2128 2133
subst 2099 2097 2096 2134 2132
+ 121 13
+ 5 17
+ 371 2137
= 2138 1
+ 1 1277
+ 5 2088
= 2141 8
refl 2140
law 2143
subst 2142 1277 1775 2130 2144
+ 389 8
+ 5 1920
= 2146 2147
all 2148
spec 34 121 335
spec 2149 1 2150
spec 1293 5 2151
subst 2139 2140 2096 2145 2152
= 2084 1291
refl 2081
law 2155
subst 2154 8 13 1540 2156
subst 2085 2136 2096 2153 2157
subst 2085 2096 2097 2135 2158
subst 2086 1277 106 2095 2159
subst 2085 107 17 1761 2160
mp 2082 2083 2161
intro 2162
mp 2080 335 2163
intro 2164
gen 2165
mp 110 335 2166
intro 2167
dne 2168
mp 2076 335 2169
intro 2170
gen 2171
mp 110 335 2172
intro 2173
dne 2174
intro 2175
intro 2176
gen 2177
gen 2178
gen 2179
mp 120 2072 2180
intro 2181
= 895 1
spec 100 0 335
= 1360 1
subst 2185 5 1 335 1526
mp 2183 2184 2186
intro 2187
intro 2188
gen 2189
gen 2190
mp 105 2182 2191
intro 2192
= 888 157
spec 94 51 335
= 1 6
subst 2196 157 280 909 1495
subst 893 280 157 2197 890
mp 2194 2195 2198
intro 2199
gen 2200
mp 97 2193 2201
intro 2202
spec 89 1 335
spec 3 1 335
mp 3 2204 2205
intro 2206
gen 2207
mp 92 2203 2208
intro 2209
= 652 1
spec 84 0 335
mp 2211 2212 899
intro 2213
gen 2214
mp 87 2210 2215
intro 2216
+ 106 17
* 2218 5
= 2219 1
* 1 18
* 5 2218
= 2222 1
+ 1881 64
+ 1731 1781
= 2225 1
+ 70 64
+ 129 1781
+ 129 1
= 2228 2229
spec 66 1 335
spec 65 5 2231
refl 2227
law 2233
subst 2230 64 59 2232 2234
+ 1 1781
= 2225 2236
spec 65 17 2231
refl 2224
law 2239
subst 2237 1881 70 2238 2240
subst 2226 2227 77 2235 2241
* 5 107
+ 1731 59
= 2243 2244
spec 73 17 835
spec 2245 5 2246
subst 2223 2224 77 2242 2247
* 2218 1
* 1 2218
= 2249 2250
spec 66 18 335
spec 2251 1 2252
subst 2220 2221 77 2248 2253
gen 2254
gen 2255
gen 2256
mp 81 2217 2257
intro 2258
* 17 1506
* 17 157
+ 69 2261
= 2260 2262
imp 72 2263
all 2264
* 5 652
* 5 0
+ 59 2267
= 2266 2268
ind 72
* 17 895
= 2271 1
+ 59 0
+ 69 0
+ 69 1
= 2274 2275
* 17 0
= 1 2277
mul0 5
law 2279
refl 2267
law 2281
subst 2278 2267 0 2280 2282
refl 2273
law 2284
subst 2276 0 2267 2283 2285
= 1 2274
add0 59
law 2288
subst 2287 2273 59 2289 2285
subst 365 2273 2268 2286 2290
= 2271 70
refl 2266
law 2293
subst 2292 652 1 899 2294
subst 2272 59 2268 2291 2295
mp 2269 2270 2296
* 106 1520
= 2298 1
* 17 9
s 18
* 106 2301
= 2302 1
+ 68 17
* 106 18
+ 2305 106
= 2306 1
+ 71 17
* 106 17
+ 2309 129
+ 2310 106
= 2311 1
+ 70 17
+ 69 2313
+ 129 106
+ 2309 2315
+ 2309 1
= 2316 2317
* 106 6
= 1 2319
mulS 17 1
law 2321
refl 2261
law 2323
subst 2320 2261 2313 2322 2324
refl 2314
law 2326
subst 2318 2313 2261 2325 2327
+ 2310 1
+ 2309 2229
= 2329 2330
* 121 106
+ 2332 5
+ 2333 1
+ 2332 8
= 2334 2335
all 2336
spec 23 69 335
spec 2337 70 2338
spec 2331 17 2339
subst 2312 2314 2262 2328 2340
= 2306 1267
refl 2304
law 2343
subst 2342 68 71 335 2344
subst 2307 2308 2262 2341 2345
mulS 17 8
law 2347
subst 2303 2304 2262 2346 2348
= 2298 414
addS 5 1
law 2351
refl 2260
law 2353
subst 2350 1506 9 2352 2354
subst 2299 2300 2262 2349 2355
intro 2356
gen 2357
mp 2265 2297 2358
gen 2359
gen 2360
mp 75 2259 2361
intro 2362
* 5 157
* 157 5
= 2364 2365
imp 65 2366
all 2367
* 1 0
= 2369 48
ind 65
= 2267 1
* 0 5
= 1 2373
spec 49 1 335
refl 48
law 2376
subst 2374 48 0 2375 2377
mul0 1
law 2379
subst 2372 0 48 2378 2380
mp 2370 2371 2381
* 17 6
= 2383 1
+ 59 5
+ 69 17
= 2386 1
+ 64 5
* 6 17
= 1 2389
spec 62 1 335
spec 61 5 2391
refl 2365
law 2393
subst 2390 2365 2388 2392 2394
= 2386 42
refl 2385
law 2397
subst 2396 59 64 335 2398
subst 2387 2388 2365 2395 2399
mulS 5 1
law 2401
subst 2384 2385 2365 2400 2402
intro 2403
gen 2404
mp 2368 2382 2405
gen 2406
mp 67 2363 2407
intro 2408
* 6 157
+ 2364 157
= 2410 2411
imp 61 2412
all 2413
* 157 0
+ 2369 0
= 2415 2416
ind 61
* 6 0
= 2419 1
= 0 1
+ 2267 0
= 1 2422
add0 2369
law 2424
refl 2416
law 2426
subst 2423 2416 2369 2425 2427
= 1 2267
refl 2369
law 2430
subst 2429 2369 0 2380 2431
subst 2421 2369 2416 2428 2432
mul0 157
law 2434
subst 2420 0 2416 2433 2435
mp 2417 2418 2436
* 140 6
= 2438 1
+ 58 6
* 140 5
+ 2441 140
= 2442 1
+ 60 6
+ 69 5
+ 2445 140
= 2446 1
+ 60 5
s 2448
+ 2445 17
s 2450
= 2451 1
+ 2385 1
s 2453
+ 2386 5
s 2455
= 2456 1
+ 2385 157
+ 2386 6
= 2459 1508
= 1 2383
refl 2364
law 2462
subst 2461 2364 2385 2402 2463
refl 2458
law 2465
subst 2460 2385 2364 2464 2466
= 1 2459
addS 2385 1
law 2469
subst 2468 2458 2454 2470 2466
subst 2457 2458 2411 2467 2471
= 2451 157
+ 2445 1
+ 2275 5
= 2474 2475
+ 2309 5
+ 2477 1
+ 2317 5
= 2478 2479
all 2480
spec 29 59 335
spec 2481 1 2482
spec 2476 5 2483
refl 2449
law 2485
subst 2473 2448 2453 2484 2486
subst 2452 2454 2411 2472 2487
addS 60 5
law 2489
subst 2447 2449 2411 2488 2490
= 2442 1512
refl 2440
law 2493
subst 2492 58 60 335 2494
subst 2443 2444 2411 2491 2495
mulS 6 1
law 2497
subst 2439 2440 2411 2496 2498
intro 2499
gen 2500
mp 2414 2437 2501
gen 2502
mp 63 2409 2503
intro 2504
* 51 157
= 2506 157
imp 56 2507
all 2508
* 51 0
= 2510 0
ind 56
mul0 51
law 2513
mp 2511 2512 2514
* 51 6
= 2516 1
+ 55 51
+ 846 51
= 2519 1
+ 55 0
s 2521
+ 846 0
s 2523
= 2524 1
s 55
s 846
= 2527 157
refl 2526
law 2529
subst 2528 55 1 335 2530
= 2524 157
add0 55
law 2533
refl 2522
law 2535
subst 2532 2521 55 2534 2536
subst 2525 2526 157 2531 2537
addS 55 0
law 2539
subst 2520 2522 157 2538 2540
mulS 51 1
law 2542
subst 2517 2518 157 2541 2543
intro 2544
gen 2545
mp 2509 2515 2546
mp 57 2505 2547
intro 2548
= 824 1
+ 2369 1
+ 2267 5
= 2552 1
= 2552 13
refl 2551
law 2555
subst 2554 2369 0 2380 2556
subst 2553 2 1 2205 2557
mulS 1 0
law 2559
subst 2550 2551 1 2558 2560
gen 2561
mp 54 2549 2562
intro 2563
* 0 157
= 2565 0
imp 49 2566
all 2567
= 274 0
ind 49
mp 2569 2570 655
* 0 6
= 2572 1
+ 48 0
+ 2373 0
= 2575 1
add0 48
law 2577
subst 2576 48 0 335 2578
mulS 0 1
law 2580
subst 2573 2574 0 2579 2581
intro 2582
gen 2583
mp 2568 2571 2584
mp 50 2564 2585
intro 2586
= 107 25
= 106 17
imp 2588 2589
= 122 8
= 121 5
imp 2591 2592
all 2593
spec 40 17 335
spec 2594 5 2595
spec 2590 1 2596
= 1256 1
= 1624 1
spec 14 5 889
subst 2599 13 8 2600 335
subst 2598 42 8 2601 1667
mp 36 2597 2602
intro 2603
gen 2604
gen 2605
gen 2606
mp 47 2587 2607
intro 2608
+ 17 157
= 2610 1506
imp 2611 37
imp 38 2612
all 2613
= 895 652
imp 2615 98
ind 38
subst 2185 652 1 899 335
subst 1002 895 1 2618 1529
intro 2619
mp 2616 2617 2620
= 1619 9
inj 25 8
law 2623
+ 106 6
= 2625 1
subst 2626 1506 9 2352 335
= 1 2625
addS 17 1
law 2629
refl 2610
law 2631
subst 2628 2610 1619 2630 2632
subst 1622 2610 9 2627 2633
mp 2622 2624 2634
mp 36 335 2635
intro 2636
intro 2637
gen 2638
mp 2614 2621 2639
gen 2640
gen 2641
mp 41 2609 2642
intro 2643
+ 106 18
= 2645 1
+ 2218 5
= 2647 1
+ 2137 1
+ 17 106
+ 2650 1
+ 17 107
= 2651 2652
spec 2123 17 2124
spec 2653 1 2654
= 2647 13
spec 1635 5 1636
refl 19
law 2658
subst 2656 18 2137 2657 2659
subst 2648 2649 31 2655 2660
= 1 2647
+ 2218 1
+ 106 25
= 2663 2664
= 2097 2081
all 2666
spec 23 17 335
spec 2667 5 2668
spec 2665 1 2669
subst 2662 19 20 2670 2659
subst 2646 19 31 2661 2671
gen 2672
gen 2673
gen 2674
mp 35 2644 2675
intro 2676
+ 17 13
+ 1256 17
= 1 2679
spec 2667 1 2668
spec 2122 5 2681
refl 26
law 2683
subst 2680 26 2678 2682 2684
= 2645 107
refl 20
law 2687
subst 2686 8 13 1540 2688
subst 2646 2678 26 2685 2689
subst 2648 20 26 2690 2670
gen 2691
gen 2692
gen 2693
mp 30 2677 2694
intro 2695
+ 18 157
+ 17 1506
= 2697 2698
imp 21 2699
all 2700
+ 8 0
+ 5 652
= 2702 2703
ind 21
+ 18 0
= 2706 1
= 18 25
= 1 895
refl 652
law 2710
subst 2709 652 1 899 2711
refl 8
law 2713
subst 2708 1 652 2712 2714
add0 8
law 2716
subst 2707 8 2703 2715 2717
mp 2704 2705 2718
+ 2218 6
= 2720 1
s 19
s 2647
= 2723 1
s 20
s 2645
= 2726 1
+ 17 9
+ 106 2301
= 2729 107
= 1 1520
subst 2731 1506 9 2352 1588
refl 2728
law 2733
subst 2730 9 1506 2732 2734
= 1 2729
addS 17 8
law 2737
subst 2736 2728 2725 2738 2734
subst 2727 2728 2698 2735 2739
= 2723 157
refl 2722
law 2742
subst 2741 19 20 335 2743
subst 2724 2725 2698 2740 2744
addS 18 1
law 2746
subst 2721 2722 2698 2745 2747
intro 2748
gen 2749
mp 2701 2719 2750
gen 2751
gen 2752
mp 24 2696 2753
intro 2754
+ 157 5
= 1506 2756
imp 14 2757
all 2758
= 652 2
ind 14
+ 0 5
= 1 2762
refl 2
law 2764
subst 2763 2 1 2205 2765
subst 2183 1 2 2766 899
mp 2760 2761 2767
= 2301 1
s 13
+ 6 17
= 1 2771
spec 11 1 335
spec 10 5 2773
refl 2756
law 2775
subst 2772 2756 2770 2774 2776
= 2301 157
refl 9
law 2779
subst 2778 8 13 335 2780
subst 2769 2770 2756 2777 2781
subst 1521 9 2756 2782 2352
intro 2783
gen 2784
mp 2759 2768 2785
gen 2786
mp 16 2755 2787
intro 2788
+ 6 157
s 1506
= 2790 2791
imp 10 2792
all 2793
+ 157 0
= 2795 894
ind 10
+ 6 0
= 2798 1
subst 1470 1 652 2712 1495
add0 157
law 2801
subst 2799 157 894 2800 2802
mp 2796 2797 2803
+ 140 6
= 2805 1
s 7
s 1522
= 2808 1
s 9
s 2301
= 2811 157
refl 2810
law 2813
subst 2812 9 1506 2732 2814
= 2808 157
refl 2807
law 2817
subst 2816 7 9 335 2818
subst 2809 2810 2791 2815 2819
addS 6 1
law 2821
subst 2806 2807 2791 2820 2822
intro 2823
gen 2824
mp 2794 2804 2825
gen 2826
mp 12 2789 2827
intro 2828
+ 0 157
= 2830 157
imp 3 2831
all 2832
= 649 0
ind 3
mp 2834 2835 651
+ 0 6
= 2837 1
s 2
s 2762
= 2840 157
refl 2839
law 2842
subst 2841 2 1 335 2843
addS 0 1
law 2845
subst 2838 2839 157 2844 2846
intro 2847
gen 2848
mp 2833 2836 2849
mp 4 2829 2850"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n1 * n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((n1 * n2) = n0)))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((n1 * n2) = n0))))) → ((∀ n1 : Nat, (((n1 * n1) = n0) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n1 * n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → ((n1 * n2) = n0)))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → ((n1 * n2) = n0))))) → (∃ n1 : Nat, ((n1 * n1) = n0))))) :=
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
