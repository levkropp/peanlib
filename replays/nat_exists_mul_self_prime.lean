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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 2
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
v n6
* 5 48
s 49
+ 50 3
s 23
* 52 31
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 38 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 47 67
imp 28 68
all 69
all 70
s 31
+ 72 3
s 2
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 31
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 3 13
imp 101 102
all 103
imp 104 9
all 105
imp 106 9
* 13 13
+ 108 3
= 109 31
imp 110 9
all 111
imp 112 9
* 23 23
= 73 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 113 119
imp 120 9
imp 121 103
all 122
all 123
imp 107 124
imp 124 107
imp 126 9
imp 125 127
imp 128 9
all 129"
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 5 519
s 775
+ 776 1
s 168
* 778 112
s 779
= 777 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 775
= 127 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 325 793
imp 683 794
all 795
all 796
imp 679 89
imp 797 798
imp 799 89
imp 800 89
imp 774 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
s 512
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 794
all 815
all 816
* 112 364
s 818
+ 819 1
s 561
* 821 5
s 822
= 820 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 818
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 817 837
imp 838 89
imp 839 89
imp 774 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 809 848
all 849
all 850
all 851
= 169 0
imp 853 89
all 854
imp 855 89
* 5 364
s 857
+ 858 1
= 859 780
imp 860 89
all 861
imp 862 89
+ 785 857
= 127 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 863 869
imp 870 89
imp 325 871
imp 856 872
all 873
all 874
imp 774 89
imp 875 876
imp 877 89
imp 878 89
imp 774 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
all 887
= 169 51
imp 889 89
all 890
imp 891 89
imp 892 872
all 893
all 894
* 758 5
s 896
= 665 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 112
= 17 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
imp 910 89
imp 895 911
imp 912 89
imp 913 89
imp 774 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
= 169 758
imp 924 89
all 925
imp 926 89
imp 927 872
all 928
all 929
* 112 112
s 931
+ 932 1
s 758
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 774 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
all 961
* 5 512
s 963
+ 964 1
= 965 780
imp 966 89
all 967
imp 968 89
+ 785 963
= 127 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 325 977
imp 856 978
all 979
all 980
= 665 761
imp 982 89
all 983
imp 984 89
+ 766 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 993 89
imp 981 994
imp 995 89
imp 996 89
imp 774 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
= 1 51
imp 1005 1006
all 1007
all 1008
= 665 823
imp 1010 89
all 1011
imp 1012 89
+ 828 112
= 17 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 1021 89
imp 817 1022
imp 1023 89
imp 1024 89
imp 774 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
= 169 519
imp 1034 89
all 1035
imp 1036 89
* 5 690
s 1038
+ 1039 1
= 1040 780
imp 1041 89
all 1042
imp 1043 89
+ 785 1038
= 127 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 325 1052
imp 1037 1053
all 1054
all 1055
* 563 5
s 1057
= 665 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 112
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 89
imp 1056 1072
imp 1073 89
imp 1074 89
imp 774 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
* 1 112
= 5 1084
imp 1085 89
imp 1083 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1033 1091
all 1092
all 1093
all 1094
= 562 1058
imp 1096 89
all 1097
imp 1098 89
+ 1063 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 1056 1108
imp 1109 89
imp 1110 89
imp 774 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1083 104
imp 1119 1120
all 1121
all 1122
all 1123
all 1124
imp 186 89
imp 1126 204
all 1127
all 1128
* 17 17
+ 1130 1
= 1131 112
imp 1132 89
all 1133
imp 1134 89
+ 339 1
= 1136 112
imp 1137 89
all 1138
imp 1139 89
* 6 6
= 665 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 1148 108
imp 1135 1149
all 1150
all 1151
all 1152
* 168 168
= 665 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1135 1159
imp 1160 89
imp 1148 104
imp 1161 1162
all 1163
all 1164
all 1165
s 339
+ 1167 1
= 1168 1141
imp 1169 89
all 1170
imp 1171 89
all 1172
= 1136 339
imp 1174 89
all 1175
imp 1176 89
imp 1172 89
imp 1177 1178
imp 1179 89
all 1180
= 1136 1130
imp 1182 89
all 1183
imp 1184 89
s 1130
+ 1186 1
= 1187 1141
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
= 1 5
imp 1194 1195
all 1196
all 1197
= 339 17
imp 1148 1195
imp 1199 1200
all 1201
all 1202
all 1203
* 0 0
+ 1205 1
= 1206 0
imp 1207 89
all 1208
imp 1209 89
* 51 51
= 216 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
= 1136 17
imp 1219 89
all 1220
imp 1221 89
= 169 1141
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1222 1227
imp 1228 89
= 1136 283
imp 1230 89
all 1231
imp 1232 89
s 283
+ 1234 1
= 1235 1141
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1229 1245
all 1246
all 1247
imp 1229 89
all 1249
imp 1250 89
all 1251
imp 927 978
all 1253
all 1254
= 665 936
imp 1256 89
all 1257
imp 1258 89
+ 941 112
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1255 1268
imp 1269 89
imp 1270 89
imp 774 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 1 17
imp 1279 1280
imp 1161 1281
all 1282
all 1283
all 1281
imp 1285 89
all 1286
imp 1287 89
imp 1284 1288
imp 1288 1284
hyp
= 1131 127
imp 1292 89
all 1293
imp 1294 89
= 562 1154
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1295 1300
imp 1301 89
= 1 112
imp 1279 1303
imp 1302 1304
all 1305
all 1306
* 1 1
= 1308 5
= 1130 1
= 1130 1308
= 1130 112
= 931 127
= 1136 364
imp 1314 89
all 1315
imp 1316 89
+ 563 1
= 1318 1141
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
imp 1325 1303
imp 1313 1326
= 339 364
= 1136 512
imp 1329 89
all 1330
imp 1331 89
+ 810 1
= 1333 1141
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 1195
imp 1328 1341
all 1342
spec 1203 112 1291
spec 1343 17 1344
spec 1327 5 1345
mp 1312 1346 1291
mp 1302 1347 1291
refl 339
law 1349
subst 1311 5 17 1348 1350
subst 1310 1130 112 1291 1351
* 127 127
s 1353
+ 1354 1
= 1355 936
imp 1356 89
all 1357
imp 1358 89
+ 941 1353
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 89
imp 1255 1368
imp 1369 89
imp 1370 89
imp 774 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 927 794
all 1380
all 1381
= 562 936
imp 1383 89
all 1384
imp 1385 89
+ 941 127
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1386 1392
imp 1393 89
imp 1394 89
imp 1382 1395
imp 1396 89
imp 1397 89
imp 774 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1382 1268
imp 1407 89
imp 1408 89
imp 774 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 104
imp 1406 1418
imp 927 1053
all 1420
all 1421
imp 1422 1395
imp 1423 89
imp 1424 89
imp 774 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1422 1268
imp 1434 89
imp 1435 89
imp 774 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 104
imp 1433 1445
all 1446
* 5 723
s 1448
+ 1449 1
= 1450 780
imp 1451 89
all 1452
imp 1453 89
+ 785 1448
= 127 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
imp 325 1462
imp 1037 1463
all 1464
all 1465
imp 1466 1108
imp 1467 89
imp 1468 89
imp 774 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1466 1072
imp 1478 89
imp 1479 89
imp 774 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 104
imp 1477 1489
all 1490
all 1491
spec 1124 5 1291
spec 1492 758 1493
spec 1447 1 1494
spec 1419 339 1495
mp 1279 1496 1291
spec 961 5 1291
mp 1379 1497 1498
subst 104 339 112 1352 1499
intro 1500
intro 1501
gen 1502
gen 1503
intro 1504
spec 1281 1308 1291
spec 961 1 1291
mp 961 1506 1507
mp 1309 1505 1508
mp 1307 1291 1509
intro 1510
gen 1511
mp 1287 1291 1512
intro 1513
dne 1514
intro 1515
mp 1290 1291 1516
spec 1251 1 1291
all 1304
imp 1519 89
all 1520
imp 1521 89
spec 1520 1 1291
refl 1
law 1524
subst 1195 1 339 1499 1525
+ 931 1
= 1527 127
imp 1528 89
all 1529
imp 1530 89
* 283 283
= 562 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1417 1303
imp 1539 1540
= 1131 364
imp 1542 89
all 1543
imp 1544 89
= 1318 1154
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1545 1550
imp 1551 89
= 1 127
imp 1279 1553
imp 1552 1554
all 1555
spec 1556 5 1291
spec 1541 339 1557
mp 1161 1558 1291
mp 1379 1559 1498
subst 1303 339 1 1526 1560
intro 1561
gen 1562
mp 1285 1523 1563
intro 1564
mp 1522 1291 1565
intro 1566
gen 1567
mp 1250 1518 1568
intro 1569
dne 1570
intro 1571
mp 1289 1517 1572
intro 1573
gen 1574
intro 1575
= 1136 168
imp 1577 89
all 1578
imp 1579 89
+ 778 1
= 1581 1141
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1251 1591
all 1592
= 1136 0
imp 1594 89
all 1595
imp 1596 89
= 216 1141
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1597 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
ind 1251
spec 1605 0 1291
mp 1218 1609 1291
intro 1610
mp 1607 1608 1611
= 1136 561
imp 1613 89
all 1614
imp 1615 89
+ 821 1
= 1617 1141
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1148 1627
spec 1247 5 1291
spec 1628 1 1629
mp 1229 1630 1291
mp 1245 1291 1631
intro 1632
gen 1633
mp 1250 1291 1634
intro 1635
dne 1636
intro 1637
gen 1638
mp 1593 1612 1639
mp 1252 1576 1640
intro 1641
+ 1141 1
= 1643 168
imp 1644 89
all 1645
imp 1646 89
s 6
* 1648 1648
= 1581 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
spec 1243 193 1291
+ 1154 1
= 1658 5
imp 1659 89
all 1660
imp 1661 89
* 778 778
= 7 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
* 193 193
= 8 1154
imp 1672 89
all 1673
imp 1674 89
= 1141 1
imp 1675 1676
imp 1662 1677
spec 214 1671 1291
spec 1678 6 1679
= 1235 5
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
= 8 283
imp 1686 89
all 1687
imp 1688 89
imp 1685 1689
spec 1128 6 1291
spec 1690 1671 1691
mp 1586 1692 1291
mp 1647 1680 1693
mp 1226 1291 1291
intro 1695
intro 1696
mp 1228 1291 1697
intro 1698
dne 1699
mp 1226 1694 1700
spec 1180 193 1291
subst 1670 1671 6 1701 1702
mp 1656 1657 1703
intro 1704
mp 1245 1291 1705
intro 1706
spec 1243 1 1291
= 25 168
imp 1709 89
all 1710
imp 1711 89
= 1131 5
imp 1713 89
all 1714
imp 1715 89
imp 121 1716
imp 1135 1717
= 1527 17
imp 1719 89
all 1720
imp 1721 89
= 1527 5
imp 1723 89
all 1724
imp 1725 89
imp 108 1726
imp 1722 1727
all 1728
spec 125 1308 1291
spec 1729 5 1730
spec 1718 6 1731
mp 1222 1291 1291
intro 1733
intro 1734
mp 1228 1291 1735
intro 1736
dne 1737
mp 1222 1732 1738
spec 102 5 1291
mp 1712 1739 1740
mp 1580 1291 1741
mp 1585 1742 1291
intro 1743
mp 1588 1708 1744
intro 1745
mp 1245 1291 1746
intro 1747
mp 1586 1707 1748
intro 1749
dne 1750
intro 1751
gen 1752
gen 1753
mp 1248 1642 1754
intro 1755
+ 1205 0
= 1757 0
spec 1208 0 1291
= 1757 1
+ 0 0
add0 0
law 1762
+ 1 0
= 1757 1764
mul0 0
law 1766
refl 1757
law 1768
subst 1765 1205 0 1767 1769
subst 1760 1761 0 1763 1770
mp 1758 1759 1771
intro 1772
mp 1210 1291 1773
+ 51 0
= 1775 1211
spec 1213 0 1291
= 1775 1
= 1 1211
spec 56 51 1291
refl 1211
law 1781
subst 1779 1211 51 1780 1782
add0 51
law 1784
subst 1778 51 1211 1783 1785
mp 1776 1777 1786
intro 1787
mp 1215 1774 1788
intro 1789
mp 1218 1756 1790
intro 1791
= 1136 931
imp 1793 89
all 1794
imp 1795 89
= 933 1141
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1796 1801
imp 1802 89
imp 1803 1280
spec 1197 5 1291
spec 1804 1 1805
= 7 1154
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1716 1811
imp 1812 89
= 1 1130
subst 1814 339 17 1291 1350
subst 1813 17 339 1815 1291
mp 1194 1806 1816
intro 1817
intro 1818
gen 1819
gen 1820
gen 1821
mp 1204 1792 1822
intro 1823
= 1131 1130
imp 1825 89
all 1826
imp 1827 89
= 1187 1154
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1828 1833
imp 1834 89
= 1131 931
imp 1836 89
all 1837
imp 1838 89
= 933 1154
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1839 1844
imp 1845 89
imp 1803 104
imp 1846 1847
= 1131 1353
imp 1849 89
all 1850
imp 1851 89
= 1355 1154
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1852 1857
imp 1858 89
= 1136 1353
imp 1860 89
all 1861
imp 1862 89
= 1355 1141
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1863 1868
imp 1869 89
imp 1870 104
imp 1859 1871
all 1872
spec 1165 339 1291
spec 1873 1 1874
spec 1848 5 1875
mp 1194 1876 1291
spec 1180 5 1291
mp 1835 1877 1878
intro 1879
gen 1880
gen 1881
mp 1198 1824 1882
intro 1883
spec 92 1308 1291
mp 1177 1291 1885
spec 1172 1 1291
mp 1172 1886 1887
intro 1888
gen 1889
mp 1181 1884 1890
intro 1891
s 1308
+ 1 1
+ 1893 1894
= 1895 1671
spec 1170 1894 1291
+ 5 5
+ 1167 1898
= 1899 1
+ 1 1308
+ 1 1901
+ 51 1902
= 1 1141
* 216 216
+ 51 5
* 1906 1906
= 1907 1
+ 216 1901
+ 1906 1
+ 51 8
= 1910 1911
all 1912
spec 23 51 1291
spec 1913 1 1914
spec 1912 1901 1915
* 51 216
* 1 216
+ 1917 1918
* 51 1906
* 5 1906
+ 1920 1921
= 1922 1
+ 216 1918
+ 1906 1921
= 1925 1910
= 1921 1
+ 52 1308
* 5 51
+ 1929 339
+ 1 339
= 1930 1931
spec 53 1 1291
refl 1928
law 1934
subst 1932 52 1 1933 1935
* 5 216
+ 1929 59
= 1937 1938
spec 74 1 1291
spec 73 51 1940
spec 1939 1 1941
subst 1927 1928 1901 1936 1942
refl 1924
law 1944
subst 1926 1918 1901 1943 1945
+ 1 1921
= 1922 1947
= 1920 1
+ 1211 55
+ 1211 760
= 1951 1
+ 51 55
+ 51 760
= 1954 216
spec 56 1 1291
refl 1953
law 1957
subst 1955 55 1 1956 1958
+ 1 760
= 1951 1960
refl 1950
law 1962
subst 1961 1211 51 1780 1963
subst 1952 1953 216 1959 1964
= 1917 1950
* 51 8
+ 760 55
= 1967 1968
all 1969
spec 74 51 1291
spec 1970 51 1971
spec 1966 1 1972
subst 1949 1950 216 1965 1973
refl 1919
law 1975
subst 1948 1917 216 1974 1976
subst 1923 1924 1909 1946 1977
* 1906 1
+ 55 59
= 1979 1980
all 1981
spec 80 51 1291
spec 1982 1 1983
spec 1981 216 1984
subst 1908 1919 1909 1978 1985
subst 1908 1909 1903 1916 1986
* 216 193
* 1906 6
= 1989 1979
= 6 1
+ 1 51
spec 15 1 1291
spec 14 51 1993
+ 5 51
= 1 1995
= 1995 1
s 1764
+ 5 0
s 1999
= 2000 193
add0 1
law 2002
refl 1998
law 2004
subst 2001 1764 1 2003 2005
addS 1 0
law 2007
subst 1997 1998 193 2006 2008
refl 1992
law 2010
subst 1996 1992 193 2009 2011
subst 1991 1992 216 1994 2012
refl 1988
law 2014
subst 1990 193 216 2013 2015
* 1 6
= 1141 2017
refl 1671
law 2019
subst 2018 193 216 2013 2020
subst 1676 1988 1905 2016 2021
subst 1676 1905 1903 1987 2022
subst 1904 1671 1903 2023 2020
+ 51 1308
+ 2025 1894
+ 51 339
+ 2027 1898
= 2028 1
+ 1308 1894
+ 51 2030
+ 339 1898
+ 51 2032
= 2033 216
= 2032 1
+ 1308 1
+ 1 2036
+ 339 5
+ 5 2038
= 2039 8
= 1136 1931
spec 15 1308 1291
spec 2041 1 2042
refl 2037
law 2044
subst 2040 2036 1901 2043 2045
+ 339 8
+ 5 1136
= 2047 2048
+ 1130 8
+ 5 1131
= 2050 2051
all 2052
spec 34 1308 1291
spec 2053 1 2054
spec 2049 1 2055
subst 2035 2037 1902 2046 2056
refl 2031
law 2058
subst 2034 2030 1902 2057 2059
+ 2027 1
+ 51 1136
= 2061 2062
spec 1913 1308 1914
spec 2063 1894 2064
subst 2029 2031 1903 2060 2065
+ 1 1898
= 1899 2067
= 1167 1
+ 1308 51
spec 2041 51 2042
+ 339 51
= 1 2072
= 2072 1
+ 1308 0
s 2075
+ 339 0
s 2077
= 2078 193
add0 1308
law 2080
refl 2076
law 2082
subst 2079 2075 1308 2081 2083
addS 1308 0
law 2085
subst 2074 2076 1893 2084 2086
refl 2070
law 2088
subst 2073 2070 1893 2087 2089
subst 2069 2070 2025 2071 2090
refl 1895
law 2092
subst 2068 1893 2025 2091 2093
subst 1900 2026 1903 2066 2094
subst 1900 1903 1671 2024 2095
mp 1896 1897 2096
intro 2097
gen 2098
mp 1173 1892 2099
intro 2100
= 17 1
imp 264 2102
imp 121 2103
spec 214 5 1291
spec 2104 1 2105
= 1136 127
imp 2107 89
all 2108
imp 2109 89
= 562 1141
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2110 2115
imp 2116 89
imp 2117 121
imp 1531 2118
imp 1325 108
imp 1545 2120
all 2121
spec 1152 17 1291
spec 2122 5 2123
spec 2119 1 2124
mp 1135 1291 1291
intro 2126
intro 2127
mp 1160 1291 2128
intro 2129
dne 2130
mp 1135 2125 2131
mp 1148 2132 1291
mp 108 2106 2133
imp 2117 108
imp 1295 2135
spec 2122 1 2123
spec 2136 5 2137
mp 1140 1291 1291
intro 2139
intro 2140
mp 1147 1291 2141
intro 2142
dne 2143
mp 1140 2138 2144
mp 1161 2145 1291
mp 204 2134 2146
intro 2147
intro 2148
gen 2149
gen 2150
gen 2151
mp 1166 2101 2152
intro 2153
imp 379 89
spec 1128 1 1291
spec 1127 5 2156
= 665 112
imp 2158 89
all 2159
imp 2160 89
spec 181 17 1291
= 1643 112
imp 2163 89
all 2164
imp 2165 89
= 562 5
imp 2167 89
all 2168
imp 2169 89
imp 1662 2170
imp 1299 2171
= 1318 17
imp 2173 89
all 2174
imp 2175 89
= 1318 5
imp 2177 89
all 2178
imp 2179 89
imp 108 2180
imp 2176 2181
all 2182
spec 125 168 1291
spec 2183 1671 2184
spec 2172 17 2185
mp 1145 1291 1291
intro 2187
intro 2188
mp 1147 1291 2189
intro 2190
dne 2191
mp 1145 2186 2192
= 1643 1130
imp 2194 89
all 2195
imp 2196 89
= 1658 931
imp 2198 89
all 2199
imp 2200 89
imp 1726 1662
imp 2201 2202
+ 1532 1
= 2204 17
imp 2205 89
all 2206
imp 2207 89
= 2204 5
imp 2209 89
all 2210
imp 2211 89
imp 108 2212
imp 2208 2213
all 2214
spec 125 1671 1291
spec 2215 339 2216
spec 2203 17 2217
= 1658 148
imp 2219 89
all 2220
imp 2221 89
imp 186 2222
imp 740 2223
= 665 127
imp 2225 89
all 2226
imp 2227 89
* 283 17
+ 2229 1
* 127 5
= 2230 2231
imp 2232 89
all 2233
imp 2234 89
imp 108 2235
imp 2228 2236
all 2237
= 562 112
imp 2239 89
all 2240
imp 2241 89
* 561 17
+ 2243 1
= 2244 148
imp 2245 89
all 2246
imp 2247 89
imp 108 2248
imp 2242 2249
all 2250
all 2251
spec 157 193 1291
spec 2252 5 2253
spec 2238 193 2254
spec 2224 5 2255
mp 379 2256 1291
mp 379 2257 1291
mp 2197 2218 2258
mp 1135 2259 1291
mp 2166 2193 2260
mp 2161 2162 2261
intro 2262
mp 2155 2157 2263
intro 2264
intro 2265
gen 2266
gen 2267
gen 2268
mp 1153 2154 2269
intro 2270
imp 204 89
spec 559 1 1291
spec 558 5 2273
mp 2272 2274 1291
mp 186 1291 2275
intro 2276
dne 2277
intro 2278
gen 2279
gen 2280
mp 1129 2271 2281
intro 2282
s 519
= 169 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 1053
all 2289
all 2290
s 563
* 2292 5
s 2293
= 562 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 127
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 89
imp 2291 2308
imp 2309 89
imp 2310 89
imp 774 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
= 665 2294
imp 2320 89
all 2321
imp 2322 89
+ 2299 112
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 2291 2332
imp 2333 89
imp 2334 89
imp 774 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 104
imp 2319 2344
all 2345
all 2346
imp 1123 2347
all 2348
imp 856 794
all 2350
all 2351
= 562 761
imp 2353 89
all 2354
imp 2355 89
+ 766 127
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2352 2365
imp 2366 89
imp 2367 89
imp 774 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2352 994
imp 2377 89
imp 2378 89
imp 774 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 104
imp 2376 2388
all 2389
all 2390
ind 1123
imp 856 1053
all 2393
all 2394
imp 2395 994
imp 2396 89
imp 2397 89
imp 774 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 1006
spec 1008 17 1291
spec 2407 1 2408
mp 2387 2409 1291
subst 1195 1 51 2410 1525
spec 2407 5 2408
mp 2376 2412 1291
subst 2102 51 1 2411 2413
intro 2414
intro 2415
gen 2416
gen 2417
mp 2391 2392 2418
= 169 690
imp 2420 89
all 2421
imp 2422 89
imp 2423 1463
all 2424
all 2425
* 810 5
s 2427
= 665 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 112
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2426 2442
imp 2443 89
imp 2444 89
imp 774 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
* 1 127
= 17 2454
imp 2455 89
imp 2453 2456
imp 2457 89
imp 2458 89
all 2459
s 690
= 169 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 1463
all 2466
all 2467
s 810
* 2469 5
s 2470
= 665 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 112
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
imp 2468 2485
imp 2486 89
imp 2487 89
imp 774 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 169 723
imp 2497 89
all 2498
imp 2499 89
v n10
* 5 2501
s 2502
+ 2503 1
= 2504 780
imp 2505 89
all 2506
imp 2507 89
+ 785 2502
= 127 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 325 2516
imp 2500 2517
all 2518
all 2519
* 2284 5
s 2521
= 665 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 112
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2520 2536
imp 2537 89
imp 2538 89
imp 774 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
* 1 364
= 5 2548
imp 2549 89
imp 2547 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2496 2555
imp 814 2517
all 2557
all 2558
imp 2559 1022
imp 2560 89
imp 2561 89
imp 774 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
v n11
* 5 2571
s 2572
+ 2573 1
= 2574 780
imp 2575 89
all 2576
imp 2577 89
+ 785 2572
= 127 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 325 2586
imp 1037 2587
all 2588
all 2589
imp 2590 1072
imp 2591 89
imp 2592 89
imp 774 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
* 1 512
= 5 2602
imp 2603 89
imp 2601 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2570 2609
all 2610
spec 1094 112 1291
spec 2611 17 2612
spec 2556 5 2613
mp 2319 2614 1291
= 17 2548
imp 2616 89
imp 2547 2617
imp 2618 89
imp 2619 89
all 2620
= 562 2471
imp 2622 89
all 2623
imp 2624 89
+ 2476 127
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 2468 2634
imp 2635 89
imp 2636 89
imp 774 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
s 723
= 169 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 2517
all 2651
all 2652
s 2284
* 2654 5
s 2655
= 665 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 112
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2653 2670
imp 2671 89
imp 2672 89
imp 774 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 169 2501
imp 2682 89
all 2683
imp 2684 89
imp 2685 2587
all 2686
all 2687
* 2461 5
s 2689
= 665 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 112
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 89
imp 2688 2704
imp 2705 89
imp 2706 89
imp 774 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 2604
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2681 2720
imp 814 2587
all 2722
all 2723
imp 2724 1022
imp 2725 89
imp 2726 89
imp 774 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
v n12
* 5 2736
s 2737
+ 2738 1
= 2739 780
imp 2740 89
all 2741
imp 2742 89
+ 785 2737
= 127 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 325 2751
imp 1037 2752
all 2753
all 2754
imp 2755 1072
imp 2756 89
imp 2757 89
imp 774 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
* 1 519
= 5 2767
imp 2768 89
imp 2766 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2735 2774
all 2775
spec 1094 127 1291
spec 2776 112 2777
spec 2721 5 2778
mp 2645 2779 1291
= 112 17
= 127 1
* 17 512
= 2783 1
mp 2616 1291 1291
intro 2785
intro 2786
mp 2618 1291 2787
intro 2788
dne 2789
refl 17
law 2791
subst 1303 17 2548 2790 2792
= 2783 2602
= 562 2522
imp 2795 89
all 2796
imp 2797 89
+ 2527 127
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 2806 89
imp 2520 2807
imp 2808 89
imp 2809 89
imp 774 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
= 1318 2690
imp 2819 89
all 2820
imp 2821 89
+ 2695 364
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 2830 89
imp 2688 2831
imp 2832 89
imp 2833 89
imp 774 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2715 2102
imp 2842 2843
= 169 2571
imp 2845 89
all 2846
imp 2847 89
imp 2848 2752
all 2849
all 2850
* 2646 5
s 2852
= 562 2853
imp 2854 89
all 2855
imp 2856 89
* 1 2853
+ 2858 127
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2857 2864
imp 2865 89
imp 2866 89
imp 2851 2867
imp 2868 89
imp 2869 89
imp 774 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 665 2853
imp 2879 89
all 2880
imp 2881 89
+ 2858 112
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 2890 89
imp 2851 2891
imp 2892 89
imp 2893 89
imp 774 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 104
imp 2878 2903
all 2904
spec 2905 5 1291
spec 2844 1 2906
= 112 857
imp 2908 89
imp 2818 2909
mp 2818 1291 1291
intro 2911
intro 2912
mp 2910 1291 2913
intro 2914
dne 2915
mp 2818 2907 2916
mp 2547 1291 1291
intro 2918
intro 2919
mp 2618 1291 2920
intro 2921
dne 2922
mp 2547 2917 2923
refl 857
law 2925
subst 2794 5 1 2924 2926
subst 2784 2548 17 2793 2927
mp 2908 1291 1291
intro 2929
intro 2930
mp 2910 1291 2931
intro 2932
dne 2933
subst 2782 857 17 2928 2934
mp 2781 1291 2935
intro 2936
gen 2937
mp 2621 2780 2938
intro 2939
dne 2940
mp 37 1291 2941
intro 2942
gen 2943
mp 2460 2615 2944
intro 2945
dne 2946
intro 2947
intro 2948
gen 2949
gen 2950
intro 2951
gen 2952
mp 2349 2419 2953
gen 2954
mp 1125 2283 2955
intro 2956
imp 2460 89
= 112 2548
imp 2959 89
imp 2547 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
* 563 17
s 2966
= 7 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 5
= 112 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
imp 2980 89
all 2981
= 364 318
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 307 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
all 2992
spec 335 5 1291
spec 2993 1 2994
spec 333 112 2995
= 127 2602
imp 2997 89
imp 2715 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
spec 3001 1 1291
= 127 767
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 765 3009
imp 3010 89
= 512 318
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 307 3016
imp 3017 89
= 512 1455
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 1454 3023
imp 3024 89
imp 3018 3025
imp 2423 3026
all 3027
all 3028
= 169 2428
imp 3030 89
all 3031
imp 3032 89
+ 2433 17
= 127 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 3029 3042
imp 3043 89
imp 3044 89
imp 3011 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
spec 2545 17 1291
* 51 17
s 3052
= 759 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 51
= 112 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
* 778 127
s 3067
= 1040 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 1038
= 364 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
imp 747 3081
imp 1037 3082
all 3083
all 3084
imp 3085 2981
imp 3086 89
imp 3087 89
imp 3066 3088
imp 3089 89
spec 3048 5 1291
mp 3066 1291 1291
= 665 2461
imp 3093 89
all 3094
imp 3095 89
= 7 384
imp 3097 89
all 3098
imp 3099 89
* 1 384
+ 3101 5
= 512 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
* 1234 364
s 3110
= 1450 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 1448
= 512 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
imp 3109 3124
imp 3096 3125
* 778 512
s 3127
= 2504 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 2502
= 519 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 528 3141
imp 2650 3142
all 3143
spec 3144 5 1291
spec 3126 1 3145
+ 519 1
= 3147 2284
imp 3148 89
all 3149
imp 3150 89
= 665 690
imp 3152 89
all 3153
imp 3154 89
+ 690 1
= 3156 5
imp 3157 89
all 3158
imp 3159 89
= 665 5
imp 3161 89
all 3162
imp 3163 89
imp 3160 3164
imp 3155 3165
= 562 17
imp 3167 89
all 3168
imp 3169 89
imp 108 2170
imp 3170 3171
all 3172
spec 125 6 1291
spec 3173 512 3174
spec 3166 810 3175
mp 1037 3176 1291
spec 102 512 1291
mp 3151 3177 3178
mp 2288 3146 3179
mp 747 3180 1291
intro 3181
intro 3182
gen 3183
gen 3184
mp 3085 1291 3185
mp 2980 3186 1291
intro 3187
mp 3087 3092 3188
intro 3189
mp 3090 3091 3190
intro 3191
mp 3050 3051 3192
intro 3193
mp 2547 1291 3194
* 2292 17
s 3196
= 965 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 963
= 112 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
= 562 3197
imp 3211 89
all 3212
imp 3213 89
+ 3202 127
= 112 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
* 2469 112
s 3223
= 1318 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 364
= 127 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
= 7 3224
imp 3238 89
all 3239
imp 3240 89
+ 3229 5
= 127 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3249 2782
imp 3237 3250
* 2654 127
s 3252
= 169 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 17
= 364 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
= 7 3253
imp 3267 89
all 3268
imp 3269 89
+ 3258 5
= 364 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 3278 104
imp 3266 3279
all 3280
= 169 384
imp 3282 89
all 3283
imp 3284 89
+ 3101 17
= 512 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3285 3291
imp 3292 89
imp 3109 104
imp 3293 3294
all 3295
all 3296
= 519 462
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 460 3302
imp 3303 89
= 519 617
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 616 3309
imp 3310 89
imp 3311 104
imp 3304 3312
all 3313
all 3314
all 3315
spec 630 17 1291
spec 3316 5 3317
spec 3297 561 3318
spec 3281 112 3319
spec 3251 2548 3320
mp 3222 3321 1291
= 1318 563
imp 3323 89
all 3324
imp 3325 89
= 1333 810
imp 3327 89
all 3328
imp 3329 89
* 810 112
s 3331
= 7 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 5
= 127 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
= 777 3224
imp 3346 89
all 3347
imp 3348 89
+ 3229 775
= 127 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 3345 3357
imp 3330 3358
imp 2288 3082
all 3360
spec 3361 127 1291
spec 3359 1 3362
spec 92 561 1291
mp 3326 3363 3364
mp 2980 3365 1291
mp 3210 3322 3366
mp 2959 3195 3367
intro 3368
mp 2962 3004 3369
intro 3370
mp 3003 1291 3371
intro 3372
gen 3373
mp 2982 2996 3374
intro 3375
dne 3376
intro 3377
mp 1021 1291 1291
intro 3379
intro 3380
mp 1023 1291 3381
intro 3382
dne 3383
mp 1021 3378 3384
intro 3385
mp 817 1291 1291
intro 3387
intro 3388
mp 1023 1291 3389
intro 3390
dne 3391
mp 817 3386 3392
intro 3393
mp 1024 1291 1291
intro 3395
intro 3396
mp 1026 1291 3397
intro 3398
dne 3399
mp 1024 3394 3400
intro 3401
mp 774 1291 1291
intro 3403
intro 3404
mp 1026 1291 3405
intro 3406
dne 3407
mp 774 3402 3408
intro 3409
mp 1027 3410 1291
mp 2965 1291 3411
intro 3412
gen 3413
mp 1029 1291 3414
intro 3415
dne 3416
mp 2958 1291 3417
intro 3418
gen 3419
mp 1032 1291 3420
intro 3421
dne 3422
intro 3423
gen 3424
gen 3425
gen 3426
mp 1095 2957 3427
intro 3428
= 5 51
= 17 51
= 562 3053
imp 3432 89
all 3433
imp 3434 89
+ 3058 127
= 112 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
= 7 3053
imp 3444 89
all 3445
imp 3446 89
+ 3058 5
= 112 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
= 112 1
imp 3455 3456
imp 3443 3457
* 51 112
s 3459
= 169 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 17
= 127 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 7 3460
imp 3474 89
all 3475
imp 3476 89
+ 3465 5
= 127 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
imp 3485 104
imp 3473 3486
all 3487
= 512 462
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 460 3493
imp 3494 89
= 512 617
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 616 3500
imp 3501 89
imp 3502 104
imp 3495 3503
all 3504
all 3505
all 3506
spec 630 5 1291
spec 3507 1 3508
spec 628 0 3509
spec 3488 17 3510
spec 3458 51 3511
mp 993 3512 1291
mp 774 3513 1291
intro 3514
mp 993 1291 1291
intro 3516
intro 3517
mp 995 1291 3518
intro 3519
dne 3520
mp 993 3515 3521
intro 3522
mp 981 1291 1291
intro 3524
intro 3525
mp 995 1291 3526
intro 3527
dne 3528
mp 981 3523 3529
intro 3530
mp 996 1291 1291
intro 3532
intro 3533
mp 998 1291 3534
intro 3535
dne 3536
mp 996 3531 3537
intro 3538
mp 998 1291 3405
intro 3540
dne 3541
mp 774 3539 3542
intro 3543
mp 999 3544 1291
mp 3431 1291 3545
intro 3546
gen 3547
mp 1001 1291 3548
intro 3549
dne 3550
mp 3430 1291 3551
intro 3552
gen 3553
mp 1004 1291 3554
intro 3555
dne 3556
intro 3557
gen 3558
gen 3559
mp 1009 3429 3560
intro 3561
imp 892 978
all 3563
all 3564
imp 3565 911
imp 3566 89
imp 3567 89
imp 774 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
* 112 127
s 3577
+ 3578 1
= 3579 936
imp 3580 89
all 3581
imp 3582 89
+ 941 3577
= 17 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 3591 89
imp 1255 3592
imp 3593 89
imp 3594 89
imp 774 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3576 3603
spec 851 1 1291
spec 850 51 3605
spec 3604 1 3606
spec 922 1 1291
mp 922 3607 3608
gen 3609
mp 962 3562 3610
intro 3611
= 3579 897
imp 3613 89
all 3614
imp 3615 89
+ 902 3577
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3565 3625
imp 3626 89
imp 3627 89
imp 774 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1005 3636
spec 850 0 3605
spec 3637 51 3638
spec 887 1 1291
mp 887 3639 3640
subst 3576 55 1 1956 3641
gen 3642
mp 923 3612 3643
intro 3644
= 51 767
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 765 3650
imp 3651 89
= 51 318
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 307 3657
imp 3658 89
* 5 127
s 3660
+ 3661 1
= 3662 780
imp 3663 89
all 3664
imp 3665 89
+ 785 3660
= 51 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3666 3672
imp 3673 89
imp 3659 3674
imp 856 3675
all 3676
all 3677
imp 3652 89
imp 3678 3679
imp 3680 89
imp 3681 89
imp 3652 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
spec 885 51 1291
s 1211
= 759 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 51
= 51 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
* 168 51
s 3703
= 7 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 5
= 51 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
* 5 112
s 3718
+ 3719 1
* 778 51
s 3721
= 3720 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 3718
= 51 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3717 3735
imp 856 3736
all 3737
all 3738
imp 3702 89
imp 3739 3740
imp 3741 89
imp 3742 89
imp 3702 3743
imp 3744 89
spec 3685 51 1291
+ 758 0
= 3747 3689
spec 3691 0 1291
= 3747 1
+ 51 51
= 1 3689
= 3689 1
= 1 3751
= 3751 1
s 1775
= 3756 193
refl 3756
law 3758
subst 3757 1775 51 1785 3759
addS 51 0
law 3761
subst 3755 3756 758 3760 3762
refl 3751
law 3764
subst 3754 3751 758 3763 3765
= 3689 193
refl 3689
law 3768
subst 3767 1211 51 1780 3769
subst 3753 758 3751 3766 3770
subst 3752 3689 3751 3771 3769
+ 3751 0
add0 3751
law 3774
= 3747 1764
refl 3747
law 3777
subst 3776 758 3751 3766 3778
subst 3750 3773 3751 3775 3779
subst 3750 3751 3689 3772 3780
mp 3748 3749 3781
intro 3782
mp 3693 1291 3783
* 0 3689
+ 3785 51
= 51 3786
spec 3697 0 1291
= 1 3786
= 3786 1
+ 0 51
spec 3 51 1291
= 3786 1992
= 3785 1
* 0 3751
spec 49 3751 1291
= 3785 48
refl 3785
law 3798
subst 3797 3689 3751 3771 3799
subst 3794 3795 0 3796 3800
refl 3786
law 3802
subst 3793 3785 0 3801 3803
subst 3790 3791 51 3792 3804
subst 3789 3786 51 3805 3803
mp 3787 3788 3806
intro 3807
mp 3699 3784 3808
intro 3809
mp 3702 1291 3810
= 169 17
imp 3812 89
all 3813
imp 3814 89
spec 181 5 1291
= 2 17
imp 3817 89
all 3818
imp 3819 89
= 665 0
imp 3821 89
all 3822
imp 3823 89
imp 97 3164
imp 3824 3825
spec 3173 0 3174
spec 3826 5 3827
mp 856 3828 1291
spec 97 5 1291
mp 3820 3829 3830
mp 3815 3816 3831
intro 3832
dne 3833
intro 3834
intro 3835
gen 3836
gen 3837
mp 3739 1291 3838
mp 3702 3839 3810
intro 3840
mp 3742 3811 3841
intro 3842
mp 3745 3746 3843
intro 3844
mp 3687 3688 3845
intro 3846
gen 3847
mp 888 3645 3848
intro 3849
* 127 512
s 3851
+ 3852 1
= 3853 2294
imp 3854 89
all 3855
imp 3856 89
+ 2299 3851
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 89
imp 2291 3866
imp 3867 89
imp 3868 89
imp 774 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
* 364 519
s 3878
+ 3879 1
= 3880 2471
imp 3881 89
all 3882
imp 3883 89
+ 2476 3878
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 2468 3893
imp 3894 89
imp 3895 89
imp 774 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
= 7 381
imp 3905 89
all 3906
imp 3907 89
* 1 381
+ 3909 5
= 512 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 325
imp 2465 3918
all 3919
all 3920
imp 3921 89
imp 3892 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 528 325
imp 2650 3930
all 3931
all 3932
imp 3933 89
imp 2669 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
* 17 127
= 723 692
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 689 3948
imp 3949 89
imp 3950 325
imp 683 3951
all 3952
all 3953
imp 3954 89
imp 679 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
all 3963
all 3964
spec 715 5 1291
spec 3965 1 3966
spec 713 283 3967
spec 3942 3943 3968
* 512 690
s 3970
+ 3971 1
= 3972 2656
imp 3973 89
all 3974
imp 3975 89
+ 2661 3970
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 2653 3985
imp 3986 89
imp 3987 89
imp 774 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
s 2501
= 169 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 2587
all 4002
all 4003
* 519 723
s 4005
+ 4006 1
s 2461
* 4008 5
s 4009
= 4007 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 4005
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4004 4024
imp 4025 89
imp 4026 89
imp 774 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 112 767
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 765 4040
imp 4041 89
= 364 2509
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 2508 4047
imp 4048 89
imp 2989 4049
imp 2650 4050
all 4051
all 4052
= 112 3977
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 3976 4058
imp 4059 89
imp 4060 89
imp 4053 4061
imp 4062 89
imp 4063 89
imp 4042 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
spec 4033 5 1291
spec 4067 1 1291
= 759 3460
imp 4072 89
all 4073
imp 4074 89
+ 3465 51
= 127 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
= 216 810
imp 4084 89
all 4085
imp 4086 89
= 216 2284
imp 4088 89
all 4089
imp 4090 89
* 51 127
s 4092
= 7 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 5
= 364 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 3455
imp 4091 4107
spec 3920 0 1291
spec 4108 51 4109
spec 220 364 1291
mp 4087 4110 4111
mp 4083 4112 1291
mp 774 1291 4113
= 5 519
imp 4115 89
* 778 364
s 4117
= 1450 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 1448
= 512 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
= 1581 2461
imp 4132 89
all 4133
imp 4134 89
= 1235 2646
imp 4136 89
all 4137
imp 4138 89
* 1234 512
s 4140
= 7 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 5
= 519 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
* 1234 127
s 4155
= 7 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 5
= 364 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4154 4169
imp 4139 4170
* 1 690
imp 699 3917
imp 4001 4173
all 4174
spec 4175 6 1291
spec 4171 4172 4176
= 1235 6
imp 4178 89
all 4179
imp 4180 89
imp 3164 4181
spec 175 6 1291
spec 4182 519 4183
mp 2423 4184 1291
mp 4135 4177 4185
= 665 723
imp 4187 89
all 4188
imp 4189 89
* 283 512
s 4191
= 7 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 5
= 519 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
= 2504 4141
imp 4206 89
all 4207
imp 4208 89
+ 4146 2502
= 519 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4205 4217
imp 4190 4218
* 778 519
s 4220
= 2574 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 2572
= 690 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 699 4234
imp 2685 4235
all 4236
spec 4237 5 1291
spec 4219 1 4238
mp 2423 4239 1291
all 4175
s 2571
= 169 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 733
all 4247
all 4248
= 665 2646
imp 4250 89
all 4251
imp 4252 89
imp 624 4205
imp 4253 4254
imp 4249 4255
s 2736
= 169 4257
imp 4258 89
all 4259
imp 4260 89
* 168 723
s 4262
= 7 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 5
= 2501 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
imp 4276 699
imp 4261 4277
all 4278
all 4279
imp 3917 699
imp 4001 4281
imp 4280 4282
all 4283
* 168 2501
s 4285
= 7 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 5
= 2571 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 732
imp 511 4300
all 4301
all 4302
imp 528 732
imp 740 4304
imp 4303 4305
all 4306
all 4307
* 168 2571
s 4309
= 7 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 5
= 2736 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
= 2501 521
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 518 4328
imp 4329 89
imp 4323 4330
imp 511 4331
all 4332
all 4333
= 690 643
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 641 4339
imp 4340 89
imp 4341 4276
imp 740 4342
imp 4334 4343
all 4344
all 4345
all 4346
* 168 2736
s 4348
= 7 4349
imp 4350 89
all 4351
imp 4352 89
v n13
* 1 4349
+ 4355 5
= 4354 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4353 4361
imp 4362 89
imp 4363 528
imp 511 4364
all 4365
all 4366
imp 747 4299
imp 740 4368
imp 4367 4369
all 4370
all 4371
all 4372
all 4373
v n14
= 4375 725
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 722 4380
imp 4381 89
imp 4382 528
imp 511 4383
all 4384
all 4385
= 2736 521
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 518 4391
imp 4392 89
imp 747 4393
imp 740 4394
imp 4386 4395
all 4396
all 4397
all 4398
all 4399
all 4400
spec 756 364 1291
spec 4401 127 4402
spec 4374 112 4403
spec 4347 17 4404
spec 4308 2284 4405
spec 4284 5 4406
spec 4256 1 4407
mp 4241 4408 1291
mp 2465 4409 1291
mp 325 4410 1291
mp 3917 4240 4411
mp 4131 4186 4412
intro 4413
= 25 690
imp 4415 89
all 4416
imp 4417 89
imp 2102 89
imp 4419 3164
imp 121 4420
spec 210 5 1291
spec 4421 519 4422
= 665 6
imp 4424 89
all 4425
imp 4426 89
imp 4427 121
spec 252 5 1291
spec 4428 519 4429
mp 2465 4430 1291
mp 4418 4423 4431
mp 4116 4432 1291
mp 2423 4414 4433
mp 1462 1291 4434
intro 4435
* 17 2501
s 4437
+ 4438 1
* 1648 127
s 4440
= 4439 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 4437
= 364 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
refl 5
law 4455
subst 1280 5 519 1291 4456
s 2646
* 4458 127
s 4459
= 2504 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 2502
= 364 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
* 2461 112
s 4474
= 7 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 5
= 127 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
+ 2284 1
= 4489 4475
imp 4490 89
all 4491
imp 4492 89
+ 4480 519
= 127 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
+ 2461 1
* 2646 127
s 4503
= 4502 4504
imp 4505 89
all 4506
imp 4507 89
* 1 4504
+ 4509 690
= 364 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4508 4515
imp 4516 89
= 7 4504
imp 4518 89
all 4519
imp 4520 89
+ 4509 5
= 364 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
= 519 1
imp 4529 4530
imp 4517 4531
* 3997 364
s 4533
= 169 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 17
= 512 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
= 7 4534
imp 4548 89
all 4549
imp 4550 89
+ 4539 5
= 512 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4551 4557
imp 4558 89
imp 4559 104
imp 4547 4560
all 4561
= 169 4192
imp 4563 89
all 4564
imp 4565 89
+ 4197 17
= 519 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4566 4572
imp 4573 89
imp 4205 104
imp 4574 4575
all 4576
all 4577
= 690 462
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 460 4583
imp 4584 89
= 690 617
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 616 4590
imp 4591 89
imp 4592 104
imp 4585 4593
all 4594
all 4595
all 4596
spec 630 112 1291
spec 4597 17 4598
spec 4578 519 4599
spec 4562 512 4600
spec 4532 1 4601
* 2461 364
s 4603
= 4489 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 519
= 512 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
= 4502 2461
imp 4618 89
all 4619
imp 4620 89
+ 2646 1
= 4622 2646
imp 4623 89
all 4624
imp 4625 89
* 2646 512
s 4627
= 7 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 5
= 519 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 4529
imp 4626 4642
spec 4175 519 1291
spec 4643 512 4644
spec 92 2284 1291
mp 4621 4645 4646
mp 4617 4647 1291
mp 4501 4602 4648
= 169 425
imp 4650 89
all 4651
imp 4652 89
* 1 425
+ 4654 17
= 364 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
subst 4662 5 519 1291 1291
mp 4488 4649 4663
subst 4473 512 1 4664 1291
subst 4454 519 5 4457 4665
mp 1462 1291 4666
intro 4667
mp 4116 4436 4668
intro 4669
dne 4670
intro 4671
intro 4672
gen 4673
gen 4674
mp 2468 1291 4675
mp 3892 4676 1291
intro 4677
mp 3895 4114 4678
intro 4679
mp 3898 4071 4680
intro 4681
mp 4069 4070 4682
intro 4683
intro 4684
mp 3921 1291 1291
intro 4686
intro 4687
mp 3923 1291 4688
intro 4689
dne 4690
mp 3921 4685 4691
intro 4692
mp 3892 1291 1291
intro 4694
intro 4695
mp 3923 1291 4696
intro 4697
dne 4698
mp 3892 4693 4699
intro 4700
mp 3924 4701 1291
mp 4035 1291 4702
intro 4703
gen 4704
mp 3926 1291 4705
intro 4706
dne 4707
mp 3996 1291 4708
intro 4709
gen 4710
mp 3929 3969 4711
intro 4712
dne 4713
intro 4714
mp 679 1291 1291
intro 4716
intro 4717
mp 799 1291 4718
intro 4719
dne 4720
mp 679 4715 4721
intro 4722
mp 797 1291 1291
intro 4724
intro 4725
mp 799 1291 4726
intro 4727
dne 4728
mp 797 4723 4729
intro 4730
mp 800 1291 1291
intro 4732
intro 4733
mp 802 1291 4734
intro 4735
dne 4736
mp 800 4731 4737
intro 4738
mp 802 1291 3405
intro 4740
dne 4741
mp 774 4739 4742
intro 4743
mp 803 4744 1291
mp 3904 1291 4745
intro 4746
gen 4747
mp 805 1291 4748
intro 4749
dne 4750
mp 3877 1291 4751
intro 4752
gen 4753
mp 808 1291 4754
intro 4755
dne 4756
intro 4757
gen 4758
gen 4759
gen 4760
mp 852 3850 4761
intro 4762
* 283 519
s 4764
= 7 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 5
= 690 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
all 4779
imp 732 89
all 4781
imp 4782 89
= 2501 318
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 307 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
all 4793
spec 335 512 1291
spec 4794 364 4795
spec 4783 5 4796
= 169 4765
imp 4798 89
all 4799
imp 4800 89
+ 4770 17
= 690 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
* 561 690
s 4810
= 7 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 5
= 723 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
* 561 512
s 4825
= 169 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 17
= 519 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
= 7 4826
imp 4840 89
all 4841
imp 4842 89
+ 4831 5
= 519 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 104
imp 4839 4852
* 563 519
s 4854
= 169 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 17
= 690 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
= 7 4855
imp 4869 89
all 4870
imp 4871 89
+ 4860 5
= 690 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 104
imp 4868 4881
all 4882
* 283 690
s 4884
= 169 4885
imp 4886 89
all 4887
imp 4888 89
* 1 4885
+ 4890 17
= 723 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4889 4896
imp 4897 89
= 7 4885
imp 4899 89
all 4900
imp 4901 89
+ 4890 5
= 723 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4910 104
imp 4898 4911
all 4912
all 4913
= 2501 462
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 460 4919
imp 4920 89
= 2501 617
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 616 4926
imp 4927 89
imp 4928 104
imp 4921 4929
all 4930
all 4931
all 4932
spec 630 364 1291
spec 4933 127 4934
spec 4914 17 4935
spec 4883 1 4936
spec 4853 5 4937
= 562 364
imp 4939 89
all 4940
imp 4941 89
imp 4824 4851
imp 4942 4943
imp 683 4277
all 4945
spec 4946 17 1291
spec 4944 1 4947
mp 2228 4948 1291
mp 4778 4949 1291
mp 3109 4938 4950
mp 3293 4951 1291
subst 4824 1 5 4952 1291
mp 4809 1291 4953
intro 4954
gen 4955
mp 4780 4797 4956
intro 4957
dne 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
gen 4967
gen 4968
mp 757 4763 4969
intro 4970
imp 363 268
imp 229 4972
all 4973
+ 364 17
+ 4975 1
= 4976 5
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 4983 89
imp 229 4984
imp 4985 89
imp 4986 89
all 4987
+ 512 112
+ 4989 1
= 4990 5
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 271 4995
imp 4996 89
imp 4997 89
imp 229 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
spec 281 113 1291
spec 5003 5 5004
imp 732 325
imp 1037 5006
all 5007
all 5008
imp 5009 89
imp 1107 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 699 650
imp 683 5019
all 5020
all 5021
imp 5022 89
all 5023
+ 364 1
= 5025 5
imp 5026 89
all 5027
imp 5028 89
= 8 364
imp 5030 89
all 5031
imp 5032 89
imp 5033 268
imp 229 5034
all 5035
+ 512 1
= 5037 5
imp 5038 89
all 5039
imp 5040 89
imp 732 650
imp 1037 5042
all 5043
all 5044
imp 5045 89
all 5046
imp 5047 89
imp 5041 5048
imp 5036 5049
imp 229 5050
= 3147 5
imp 5052 89
all 5053
imp 5054 89
imp 4276 650
imp 511 5056
all 5057
all 5058
imp 5059 89
all 5060
imp 5061 89
imp 5055 5062
imp 271 5063
imp 229 5064
all 5065
= 2571 521
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 518 5071
imp 5072 89
imp 5073 650
imp 511 5074
all 5075
all 5076
imp 5077 89
all 5078
imp 5079 89
imp 3160 5080
imp 271 5081
imp 229 5082
all 5083
all 5084
spec 663 127 1291
spec 5085 112 5086
spec 5066 17 5087
spec 5051 1 5088
mp 229 5089 1291
mp 4974 5090 1291
= 5025 4975
imp 5092 89
all 5093
imp 5094 89
= 5037 4989
imp 5096 89
all 5097
imp 5098 89
imp 4994 5041
imp 5099 5100
= 3147 17
imp 5102 89
all 5103
imp 5104 89
imp 108 5055
imp 5105 5106
all 5107
+ 127 5
spec 125 127 1291
spec 5108 5109 5110
spec 5101 1 5111
= 5109 5109
spec 5093 5 1291
refl 5109
law 5115
mp 5113 5114 5116
intro 5117
mp 5095 5112 5118
mp 4980 5119 1291
mp 5029 5091 5120
= 1318 2428
imp 5122 89
all 5123
imp 5124 89
+ 2433 364
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 4276 325
imp 2423 5134
all 5135
all 5136
imp 5137 89
imp 5133 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
* 563 112
s 5147
= 562 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 127
= 5 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
= 127 3910
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 3908 5166
imp 5167 89
= 112 3910
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 3908 5173
imp 5174 89
imp 5168 5175
imp 1037 5176
all 5177
all 5178
imp 5179 89
imp 5161 5180
imp 5181 89
imp 5182 89
all 5183
imp 5033 416
imp 229 5185
all 5186
= 8 512
imp 5188 89
all 5189
imp 5190 89
imp 5191 497
imp 229 5192
all 5193
* 810 127
s 5195
= 169 5196
imp 5197 89
all 5198
imp 5199 89
* 1 5196
+ 5201 17
= 5 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5200 5207
imp 5208 89
= 364 521
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 518 5214
imp 5215 89
imp 5216 535
imp 2423 5217
all 5218
all 5219
imp 5220 89
imp 5209 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 264 5226
imp 5194 5227
imp 493 5228
imp 264 368
imp 229 5230
all 5231
= 5 3286
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 3285 5237
imp 5238 89
= 512 692
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 689 5244
imp 5245 89
= 112 692
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 689 5251
imp 5252 89
imp 5246 5253
imp 511 5254
all 5255
all 5256
imp 5257 89
imp 5239 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 363 5263
imp 5232 5264
imp 359 5265
all 5266
spec 551 1 1291
spec 550 5 5268
spec 5267 112 5269
spec 5229 17 5270
mp 225 5271 1291
mp 5187 5272 1291
= 4990 17
imp 5274 89
all 5275
imp 5276 89
= 113 4989
imp 5278 89
all 5279
imp 5280 89
+ 519 127
= 128 5282
imp 5283 89
all 5284
imp 5285 89
+ 5282 1
= 5287 5
imp 5288 89
all 5289
imp 5290 89
imp 5291 635
imp 5286 5292
= 5025 17
imp 5294 89
all 5295
imp 5296 89
imp 108 5029
imp 5297 5298
all 5299
spec 125 17 1291
spec 5300 4975 5301
spec 5293 5 5302
+ 17 364
= 5304 4975
spec 5279 364 1291
+ 1 112
= 113 5307
spec 15 17 1291
spec 5308 364 5309
mp 5305 5306 5310
intro 5311
mp 5281 5303 5312
mp 5277 5313 1291
mp 117 5273 5314
= 1333 2522
imp 5316 89
all 5317
imp 5318 89
+ 2527 512
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 4299 325
imp 2500 5328
all 5329
all 5330
imp 5331 89
imp 5327 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
spec 5338 1 1291
imp 732 5175
imp 1037 5342
all 5343
all 5344
imp 5345 89
imp 5161 5346
imp 5347 89
spec 5141 17 1291
mp 5161 1291 1291
= 364 4198
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 4196 5355
imp 5356 89
= 127 4198
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 4196 5362
imp 5363 89
imp 5357 5364
imp 3155 5365
= 364 692
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 689 5371
imp 5372 89
imp 5246 5373
imp 2500 5374
all 5375
spec 5376 5 1291
spec 5366 1 5377
mp 1037 5378 1291
* 283 723
s 5380
= 7 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 5
= 2501 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
imp 5394 5357
imp 3155 5395
imp 4299 5246
imp 2500 5397
all 5398
spec 5399 5 1291
spec 5396 1 5400
mp 1037 5401 1291
mp 732 5402 1291
mp 5168 5379 5403
intro 5404
intro 5405
gen 5406
gen 5407
mp 5345 5350 5408
intro 5409
mp 5348 5349 5410
intro 5411
mp 5143 5341 5412
intro 5413
intro 5414
mp 5179 1291 1291
intro 5416
intro 5417
mp 5181 1291 5418
intro 5419
dne 5420
mp 5179 5415 5421
intro 5422
intro 5350
intro 5424
mp 5181 1291 5425
intro 5426
dne 5427
mp 5161 5423 5428
intro 5429
mp 5182 5430 1291
mp 5340 1291 5431
intro 5432
gen 5433
mp 5184 5315 5434
intro 5435
dne 5436
mp 5146 1291 5437
intro 5438
gen 5439
mp 5024 5121 5440
intro 5441
dne 5442
intro 5443
mp 4980 1291 1291
intro 5445
intro 5446
mp 4982 1291 5447
intro 5448
dne 5449
mp 4980 5444 5450
intro 5451
mp 4974 1291 1291
intro 5453
intro 5454
mp 4982 1291 5455
intro 5456
dne 5457
mp 4974 5452 5458
intro 5459
mp 4983 1291 1291
intro 5461
intro 5462
mp 4985 1291 5463
intro 5464
dne 5465
mp 4983 5460 5466
intro 5467
mp 229 1291 1291
intro 5469
intro 5470
mp 4985 1291 5471
intro 5472
dne 5473
mp 229 5468 5474
intro 5475
mp 4986 5476 1291
mp 5018 1291 5477
intro 5478
gen 5479
mp 4988 5005 5480
intro 5481
dne 5482
gen 5483
gen 5484
gen 5485
gen 5486
mp 716 4971 5487
intro 5488
= 169 127
imp 5490 89
all 5491
imp 5492 89
imp 699 5175
imp 5493 5494
all 5495
all 5496
imp 5497 89
all 5498
imp 5499 89
imp 264 5500
all 5501
= 25 17
imp 5503 89
all 5504
imp 5505 89
spec 5501 5 1291
spec 92 5 1291
mp 5506 5507 5508
intro 5509
= 169 561
imp 5511 89
all 5512
imp 5513 89
imp 5514 5494
all 5515
all 5516
imp 5517 89
all 5518
imp 5519 89
imp 423 5520
imp 5501 5521
all 5522
imp 856 651
all 5524
all 5525
imp 5526 89
all 5527
imp 5528 89
imp 3820 5529
ind 5501
= 0 318
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 307 5536
imp 5537 89
imp 3917 5538
imp 856 5539
all 5540
all 5541
spec 5527 0 1291
mp 5542 5543 3838
intro 5544
intro 5545
mp 5530 5531 5546
mp 264 1291 1291
= 169 563
imp 5549 89
all 5550
imp 5551 89
imp 732 535
imp 5552 5553
all 5554
all 5555
imp 5556 89
all 5557
imp 5558 89
imp 4205 89
all 5560
imp 699 89
all 5562
imp 5563 89
= 723 318
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 307 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
all 5574
spec 335 364 1291
spec 5575 127 5576
spec 5564 5 5577
imp 4276 5253
imp 814 5579
all 5580
all 5581
imp 5582 89
all 5583
imp 5584 89
* 561 364
s 5586
= 169 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 17
= 5 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5373 5253
imp 683 5601
all 5602
all 5603
imp 5604 89
imp 5600 5605
imp 5606 89
imp 5607 89
all 5608
= 216 364
imp 5610 89
all 5611
imp 5612 89
= 59 512
imp 5614 89
all 5615
imp 5616 89
imp 5033 5617
imp 229 5618
all 5619
* 563 512
s 5621
= 169 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 17
= 5 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
= 512 725
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 722 5640
imp 5641 89
= 112 725
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 722 5647
imp 5648 89
imp 5642 5649
imp 1037 5650
all 5651
all 5652
imp 5653 89
imp 5635 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5033 5659
imp 5620 5660
imp 5613 5661
= 216 512
imp 5663 89
all 5664
imp 5665 89
= 59 519
imp 5667 89
all 5668
imp 5669 89
imp 264 5670
imp 229 5671
all 5672
= 5 4802
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 4801 5678
imp 5679 89
= 519 4269
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 4267 5685
imp 5686 89
= 112 4269
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 4267 5692
imp 5693 89
imp 5687 5694
imp 511 5695
all 5696
all 5697
imp 5698 89
imp 5680 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5191 5704
imp 5673 5705
imp 5666 5706
all 5707
= 690 521
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 518 5713
imp 5714 89
imp 5715 535
imp 511 5716
all 5717
all 5718
imp 5719 89
imp 507 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 264 5725
imp 500 5726
imp 493 5727
all 5728
all 5729
spec 551 5 1291
spec 5730 112 5731
spec 5708 17 5732
spec 5662 1 5733
mp 359 5734 1291
= 8 519
imp 5736 89
all 5737
imp 5738 89
imp 5739 5617
imp 229 5740
spec 5741 1 1291
mp 229 5742 1291
= 128 512
imp 5744 89
all 5745
imp 5746 89
= 25 364
imp 5748 89
all 5749
imp 5750 89
imp 5029 108
imp 5751 5752
spec 125 1 1291
spec 124 112 5754
spec 5753 364 5755
mp 363 5756 1291
mp 5747 5757 1291
mp 5191 5743 5758
intro 5759
intro 5760
gen 5761
mp 371 5735 5762
= 3147 127
imp 5764 89
all 5765
imp 5766 89
imp 3160 108
imp 4418 5768
spec 124 512 5754
spec 5769 112 5770
* 561 519
s 5772
= 7 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 5
= 690 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
= 8 690
imp 5787 89
all 5788
imp 5789 89
imp 5786 5790
= 8 723
imp 5792 89
all 5793
imp 5794 89
imp 732 5795
all 5796
= 8 2501
imp 5798 89
all 5799
imp 5800 89
imp 4790 5801
all 5802
all 5803
spec 556 512 1291
spec 5804 364 5805
spec 5797 17 5806
spec 5791 1 5807
mp 4205 5808 1291
mp 5739 5771 5809
mp 5767 5810 1291
mp 363 5763 5811
imp 4299 5649
imp 2288 5813
all 5814
all 5815
imp 5816 89
all 5817
imp 5818 89
spec 5817 1 1291
= 5 364
imp 5821 89
= 665 519
imp 5823 89
all 5824
imp 5825 89
= 512 4903
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 4902 5831
imp 5832 89
= 127 4903
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 4902 5838
imp 5839 89
imp 5833 5840
imp 5826 5841
= 364 4269
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 4267 5847
imp 5848 89
imp 5687 5849
imp 2423 5850
all 5851
spec 5852 5 1291
spec 5842 1 5853
mp 683 5854 1291
* 283 2501
s 5856
= 7 5857
imp 5858 89
all 5859
imp 5860 89
* 1 5857
+ 5862 5
= 2571 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5861 5868
imp 5869 89
imp 5870 5833
imp 5826 5871
imp 4323 5687
imp 2423 5873
all 5874
spec 5875 5 1291
spec 5872 1 5876
mp 683 5877 1291
mp 4276 5878 1291
mp 5373 5855 5879
intro 5880
= 25 512
imp 5882 89
all 5883
imp 5884 89
spec 4421 364 4422
spec 4428 364 4429
mp 814 5887 1291
mp 5885 5886 5888
mp 5822 5889 1291
mp 683 5881 5890
mp 5253 1291 5891
intro 5892
* 6 690
s 5894
= 169 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 17
= 127 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
subst 1280 5 364 1291 4456
* 810 723
s 5910
= 7 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 5
= 2501 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
* 2284 690
s 5925
= 7 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 5
= 127 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 562 5911
imp 5940 89
all 5941
imp 5942 89
+ 5916 127
= 2501 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
* 2284 2501
s 5952
= 1318 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 364
= 2571 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
= 7 5953
imp 5967 89
all 5968
imp 5969 89
+ 5958 5
= 2571 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 2782
imp 5966 5979
* 2461 2571
s 5981
= 169 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 17
= 2736 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
= 7 5982
imp 5996 89
all 5997
imp 5998 89
+ 5987 5
= 2736 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 104
imp 5995 6008
all 6009
* 283 2736
s 6011
= 169 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 17
= 4354 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
= 7 6012
imp 6026 89
all 6027
imp 6028 89
+ 6017 5
= 4354 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
imp 6037 104
imp 6025 6038
all 6039
all 6040
= 4375 462
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 460 6046
imp 6047 89
= 4375 617
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 616 6053
imp 6054 89
imp 6055 104
imp 6048 6056
all 6057
all 6058
all 6059
spec 630 723 1291
spec 6060 690 6061
spec 6041 364 6062
spec 6010 112 6063
spec 5980 1 6064
mp 5951 6065 1291
mp 5924 6066 1291
subst 5939 112 1 6067 1291
intro 6068
* 6 2501
s 6070
= 169 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 17
= 2571 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
= 1 512
refl 364
law 6086
subst 6085 364 5 5909 6087
subst 6084 5 364 6088 1291
mp 5924 6069 6089
subst 5908 364 5 5909 6090
mp 5253 1291 6091
intro 6092
mp 5822 5893 6093
intro 6094
dne 6095
intro 6096
intro 6097
gen 6098
gen 6099
mp 5582 5820 6100
intro 6101
intro 6102
mp 5604 1291 1291
intro 6104
intro 6105
mp 5606 1291 6106
intro 6107
dne 6108
mp 5604 6103 6109
intro 6110
mp 5600 1291 1291
intro 6112
intro 6113
mp 5606 1291 6114
intro 6115
dne 6116
mp 5600 6111 6117
intro 6118
mp 5607 6119 1291
mp 5819 1291 6120
intro 6121
gen 6122
mp 5609 5812 6123
intro 6124
dne 6125
mp 5585 1291 6126
intro 6127
gen 6128
mp 5561 5578 6129
intro 6130
dne 6131
mp 5559 1291 6132
intro 6133
gen 6134
mp 5499 5548 6135
intro 6136
dne 6137
intro 6138
imp 186 108
imp 1712 6140
spec 124 193 5754
spec 6141 17 6142
spec 102 1 1291
mp 102 6143 6144
mp 423 6145 1291
mp 264 6139 6146
intro 6147
intro 6148
gen 6149
mp 5523 5547 6150
mp 5502 5510 6151
intro 6152
intro 6153
intro 6154
gen 6155
gen 6156
gen 6157
gen 6158
mp 664 5489 6159
intro 6160
+ 470 5
= 6162 364
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 616 6167
imp 6168 89
+ 470 17
= 6170 364
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 460 6175
imp 6176 89
= 665 5587
imp 6178 89
all 6179
imp 6180 89
* 5587 1
+ 6182 112
= 6183 512
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
= 7 5587
imp 6191 89
all 6192
imp 6193 89
+ 6182 5
= 6195 512
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 2102
imp 6190 6203
* 5622 1
+ 6205 17
= 6206 519
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 5626 6211
imp 6212 89
= 7 5622
imp 6214 89
all 6215
imp 6216 89
+ 6205 5
= 6218 519
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
imp 6225 104
imp 6213 6226
all 6227
= 587 690
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 586 6233
imp 6234 89
= 289 690
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 287 6240
imp 6241 89
imp 6242 104
imp 6235 6243
all 6244
all 6245
spec 606 127 1291
spec 6246 302 6247
spec 6228 5 6248
spec 6204 1 6249
+ 5592 5
= 512 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6194 6256
imp 6257 89
imp 6258 6202
* 514 1
+ 6260 5
= 6261 519
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 518 6266
imp 6267 89
imp 528 6268
all 6269
= 690 318
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 307 6275
imp 6276 89
= 309 690
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 307 6282
imp 6283 89
imp 6277 6284
all 6285
all 6286
spec 611 127 1291
spec 6287 112 6288
spec 6270 17 6289
spec 6259 5 6290
mp 469 6291 1291
mp 6177 6250 6292
spec 6259 1 6290
mp 624 6294 1291
mp 6169 6293 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
gen 6302
mp 631 6161 6303
intro 6304
mp 307 1291 1291
intro 6306
intro 6307
mp 324 1291 6308
intro 6309
dne 6310
mp 307 1291 6311
mp 322 1291 1291
intro 6313
intro 6314
mp 324 1291 6315
intro 6316
dne 6317
spec 6172 1 1291
* 428 5
+ 6320 17
= 6321 1
= 1 364
refl 127
law 6324
subst 6323 127 318 1291 6325
= 6321 42
= 470 461
spec 66 303 1291
spec 6328 1 6329
refl 309
law 6331
subst 6327 308 317 6330 6332
subst 6322 318 127 6326 6333
mp 310 6319 6334
intro 6335
mp 6174 1291 6336
intro 6337
gen 6338
mp 321 6318 6339
intro 6340
dne 6341
mp 313 6312 6342
intro 6343
intro 6344
gen 6345
gen 6346
gen 6347
gen 6348
mp 612 6305 6349
intro 6350
imp 573 89
all 6352
+ 568 17
= 569 6354
+ 1 127
= 6356 5307
= 127 112
imp 6357 6358
+ 1 364
= 6360 13
= 364 5
imp 6361 6362
all 6363
spec 46 112 1291
spec 6364 17 6365
spec 6359 568 6366
+ 2966 127
= 6368 1
= 512 1
* 563 1
+ 6371 112
+ 2966 112
= 6372 6373
= 665 563
imp 6375 89
all 6376
imp 6377 89
= 562 810
imp 6379 89
all 6380
imp 6381 89
+ 1057 112
= 6383 512
+ 6371 127
= 6385 512
imp 6386 204
imp 6384 6387
imp 6382 6388
= 1318 2284
imp 6390 89
all 6391
imp 6392 89
+ 2427 127
= 6394 519
* 810 1
+ 6396 364
= 6397 519
imp 6398 204
imp 6395 6399
imp 6393 6400
all 6401
= 1333 2461
imp 6403 89
all 6404
imp 6405 89
+ 2521 364
= 6407 690
* 2284 1
+ 6409 17
= 6410 690
imp 6411 204
imp 6408 6412
imp 6406 6413
all 6414
all 6415
= 562 2646
imp 6417 89
all 6418
imp 6419 89
+ 2689 112
= 6421 723
* 2461 1
+ 6423 17
= 6424 723
imp 6425 204
imp 6422 6426
imp 6420 6427
all 6428
all 6429
all 6430
= 569 2501
= 572 2501
imp 6433 204
imp 6432 6434
imp 567 6435
all 6436
all 6437
all 6438
all 6439
spec 581 364 1291
spec 6440 127 6441
spec 6431 17 6442
spec 6416 112 6443
spec 6402 1 6444
spec 6389 5 6445
mp 6378 6446 1291
mp 573 6447 1291
mp 570 6448 1291
mp 108 2106 6449
= 1318 810
imp 6451 89
all 6452
imp 6453 89
= 6368 512
= 6372 512
imp 6456 264
imp 6455 6457
imp 6454 6458
= 1333 2284
imp 6460 89
all 6461
imp 6462 89
+ 2427 364
= 6464 519
+ 6396 127
= 6466 519
imp 6467 204
imp 6465 6468
imp 6463 6469
all 6470
= 4489 2461
imp 6472 89
all 6473
imp 6474 89
+ 2521 512
= 6476 690
imp 6477 6412
imp 6475 6478
all 6479
all 6480
spec 6431 112 6442
spec 6481 17 6482
spec 6471 5 6483
spec 6459 1 6484
mp 567 6485 1291
mp 570 6486 1291
mp 573 6487 1291
mp 204 6450 6488
subst 1280 5 1 6489 4456
subst 1195 1 5 6490 1525
refl 6354
law 6492
subst 6374 5 1 6491 6493
= 1 6383
refl 572
law 6496
subst 6495 572 364 1291 6497
subst 6370 572 6354 6494 6498
subst 6369 364 6354 6499 1291
mp 6355 6367 6500
mp 2781 1291 6501
intro 6502
gen 6503
mp 6353 1291 6504
intro 6505
dne 6506
mp 37 1291 6507
intro 6508
gen 6509
mp 590 1291 6510
intro 6511
dne 6512
intro 6513
mp 598 1291 1291
intro 6515
intro 6516
mp 600 1291 6517
intro 6518
dne 6519
mp 598 6514 6520
intro 6521
mp 287 1291 1291
intro 6523
intro 6524
mp 600 1291 6525
intro 6526
dne 6527
mp 287 6522 6528
intro 6529
mp 601 6530 1291
intro 6531
mp 591 1291 1291
intro 6533
intro 6534
mp 593 1291 6535
intro 6536
dne 6537
mp 591 6532 6538
intro 6539
mp 586 1291 1291
intro 6541
intro 6542
mp 593 1291 6543
intro 6544
dne 6545
mp 586 6540 6546
intro 6547
mp 594 6548 1291
intro 6549
intro 6550
gen 6551
gen 6552
gen 6553
gen 6554
mp 607 6351 6555
intro 6556
s 6368
+ 6558 1
= 6559 6368
imp 6560 89
all 6561
imp 6562 89
spec 181 569 1291
+ 6383 1
= 6565 6368
imp 6566 89
all 6567
imp 6568 89
= 6559 6383
imp 6570 89
all 6571
imp 6572 89
+ 3331 364
s 6574
+ 6575 1
* 810 17
+ 6577 127
= 6576 6578
imp 6579 89
all 6580
imp 6581 89
+ 6578 1
= 6583 5
imp 6584 89
all 6585
imp 6586 89
= 6576 5
imp 6588 89
all 6589
imp 6590 89
imp 6587 6591
imp 6582 6592
* 2284 127
+ 6594 512
s 6595
+ 6596 1
= 6597 17
imp 6598 89
all 6599
imp 6600 89
= 6597 5
imp 6602 89
all 6603
imp 6604 89
imp 108 6605
imp 6601 6606
all 6607
s 569
spec 125 6609 1291
spec 6608 572 6610
spec 6593 569 6611
+ 2966 563
+ 6613 1
= 6614 6383
imp 6615 89
all 6616
imp 6617 89
= 6559 6613
imp 6619 89
all 6620
imp 6621 89
+ 3331 810
= 6576 6623
imp 6624 89
all 6625
imp 6626 89
+ 6623 1
= 6628 5
imp 6629 89
all 6630
imp 6631 89
imp 6632 6591
imp 6627 6633
+ 568 561
spec 6608 6635 6610
spec 6634 572 6636
+ 2966 561
+ 6638 1
= 6639 6613
imp 6640 89
all 6641
imp 6642 89
= 6559 6638
imp 6644 89
all 6645
imp 6646 89
+ 3331 563
= 6576 6648
imp 6649 89
all 6650
imp 6651 89
+ 6648 1
= 6653 5
imp 6654 89
all 6655
imp 6656 89
imp 6657 6591
imp 6652 6658
+ 568 283
spec 6608 6660 6610
spec 6659 6635 6661
= 6609 6660
= 6558 1
imp 6664 6591
spec 110 6609 1291
spec 6665 6660 6666
= 1 6638
addS 568 112
law 6669
refl 6660
law 6671
subst 6668 6660 6609 6670 6672
mp 6663 6667 6673
mp 6647 6662 6674
+ 2966 1
= 6676 2966
imp 6677 89
all 6678
imp 6679 89
+ 3331 1
= 6681 3331
imp 6682 89
all 6683
imp 6684 89
+ 3331 5
= 6653 6686
imp 6687 89
all 6688
imp 6689 89
imp 2180 6690
imp 6685 6691
+ 6594 1
= 6693 6594
imp 6694 89
all 6695
imp 6696 89
+ 6594 17
+ 6698 1
+ 6594 5
= 6699 6700
imp 6701 89
all 6702
imp 6703 89
imp 108 6704
imp 6697 6705
all 6706
+ 4603 1
= 6708 112
imp 6709 89
all 6710
imp 6711 89
+ 4603 17
+ 6713 1
= 6714 135
imp 6715 89
all 6716
imp 6717 89
imp 108 6718
imp 6712 6719
all 6720
all 6721
spec 144 568 1291
spec 6722 568 6723
spec 6707 283 6724
spec 6692 561 6725
spec 92 568 1291
mp 6680 6726 6727
mp 567 6728 1291
mp 6643 6675 6729
mp 6622 6637 6730
+ 1057 1
= 6732 6383
imp 6733 89
all 6734
imp 6735 89
= 6614 1057
imp 6737 89
all 6738
imp 6739 89
= 6628 6577
imp 6741 89
all 6742
imp 6743 89
+ 6577 1
= 6745 5
imp 6746 89
all 6747
imp 6748 89
imp 6749 6632
imp 6744 6750
+ 6594 2284
+ 6752 1
= 6753 17
imp 6754 89
all 6755
imp 6756 89
= 6753 5
imp 6758 89
all 6759
imp 6760 89
imp 108 6761
imp 6757 6762
all 6763
spec 125 6635 1291
spec 6764 571 6765
spec 6751 572 6766
* 563 168
+ 6768 1
= 6769 1057
imp 6770 89
all 6771
imp 6772 89
= 6614 6768
imp 6774 89
all 6775
imp 6776 89
* 810 283
= 6628 6778
imp 6779 89
all 6780
imp 6781 89
+ 6778 1
= 6783 5
imp 6784 89
all 6785
imp 6786 89
imp 6787 6632
imp 6782 6788
* 561 6
spec 6764 6790 6765
spec 6789 571 6791
= 6635 6790
= 6613 1
imp 6794 6632
spec 110 6635 1291
spec 6795 6790 6796
= 1 6768
mulS 561 5
law 6799
refl 6790
law 6801
subst 6798 6790 6635 6800 6802
mp 6793 6797 6803
mp 6777 6792 6804
= 6783 2427
imp 6806 89
all 6807
imp 6808 89
imp 3164 6809
imp 3330 6810
= 4489 2284
imp 6812 89
all 6813
imp 6814 89
* 2284 17
+ 6816 1
= 6817 2521
imp 6818 89
all 6819
imp 6820 89
imp 108 6821
imp 6815 6822
all 6823
= 4502 112
imp 6825 89
all 6826
imp 6827 89
* 2461 17
+ 6829 1
= 6830 148
imp 6831 89
all 6832
imp 6833 89
imp 108 6834
imp 6828 6835
all 6836
all 6837
spec 157 561 1291
spec 6838 561 6839
spec 6824 6 6840
spec 6811 1 6841
mp 3326 6842 3364
mp 186 6843 1291
mp 6773 6805 6844
mp 6740 6767 6845
= 572 572
spec 6734 17 1291
mp 6847 6848 6497
intro 6849
mp 6736 6846 6850
mp 6618 6731 6851
mp 6573 6612 6852
= 572 569
= 6383 1
imp 6855 6587
spec 110 572 1291
spec 6856 569 6857
= 1 6368
refl 569
law 6860
subst 6859 569 364 1291 6861
subst 6855 364 569 6862 1291
mp 6854 6858 6863
mp 6569 6853 6864
mp 6563 6564 6865
intro 6866
mp 186 6867 2275
intro 6868
dne 6869
intro 6870
intro 6871
intro 6872
gen 6873
gen 6874
gen 6875
gen 6876
gen 6877
gen 6878
mp 582 6557 6879
intro 6880
imp 1195 89
spec 210 1 1291
spec 209 5 6883
imp 272 264
spec 206 5 1291
spec 6885 1 6886
mp 200 6887 1291
mp 204 6884 6888
imp 2102 121
spec 110 5 1291
spec 6890 1 6891
subst 1195 1 5 1291 1525
mp 104 6892 6893
mp 108 1291 6894
intro 6895
mp 6882 6889 6896
intro 6897
gen 6898
gen 6899
mp 560 6881 6900
intro 6901
+ 5 317
= 6903 127
spec 5749 317 1291
* 5 428
+ 17 6906
= 6907 1
= 25 42
spec 15 5 1291
spec 6909 317 6910
subst 6908 318 127 6326 6911
mp 6904 6905 6912
intro 6913
mp 5751 1291 6914
intro 6915
gen 6916
mp 321 6318 6917
intro 6918
dne 6919
intro 6920
gen 6921
gen 6922
gen 6923
gen 6924
mp 557 6902 6925
intro 6926
= 7 127
imp 6928 89
all 6929
imp 6930 89
* 6 364
s 6932
* 6933 1
* 5587 17
s 6935
= 6934 6936
imp 6937 89
all 6938
imp 6939 89
imp 6931 6940
all 6941
imp 6942 89
all 6943
imp 204 368
imp 229 6945
all 6946
* 6 512
s 6948
* 6949 1
* 4192 17
s 6951
= 6950 6952
imp 6953 89
all 6954
imp 6955 89
imp 423 6956
all 6957
imp 6958 89
all 6959
imp 6960 89
imp 6947 6961
imp 359 6962
spec 442 17 1291
spec 6963 5 6964
mp 493 6965 1291
mp 500 6966 1291
+ 5592 112
= 5 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6181 6973
imp 6974 89
imp 699 5253
imp 683 6976
all 6977
all 6978
imp 6979 89
imp 6975 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
s 6320
* 427 364
+ 6987 17
* 6986 6988
+ 364 6989
= 6990 462
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 460 6995
imp 6996 89
* 5622 112
s 6998
* 5621 519
+ 7000 127
* 6999 7001
+ 519 7002
= 7003 521
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 518 7008
imp 7009 89
imp 528 7010
imp 511 7011
all 7012
all 7013
imp 7014 89
imp 6997 7015
imp 7016 89
s 308
* 302 127
+ 7019 5
* 7018 7020
+ 127 7021
spec 6983 7022 1291
= 25 427
imp 7024 89
all 7025
imp 7026 89
imp 121 4427
spec 175 5 1291
spec 7028 302 7029
= 128 427
imp 7031 89
all 7032
imp 7033 89
= 25 127
imp 7035 89
all 7036
imp 7037 89
= 113 364
imp 7039 89
all 7040
imp 7041 89
imp 5029 121
imp 7042 7043
= 128 17
imp 7045 89
all 7046
imp 7047 89
imp 108 635
imp 7048 7049
all 7050
spec 125 5 1291
spec 7051 112 7052
spec 7044 302 7053
mp 7038 7054 1291
+ 4092 1
= 7056 427
imp 7057 89
all 7058
imp 7059 89
= 128 4092
imp 7061 89
all 7062
imp 7063 89
* 51 364
= 5025 7065
imp 7066 89
all 7067
imp 7068 89
+ 7065 1
= 7070 5
imp 7071 89
all 7072
imp 7073 89
imp 7074 5029
imp 7069 7075
= 5037 17
imp 7077 89
all 7078
imp 7079 89
imp 108 5041
imp 7080 7081
all 7082
spec 125 112 1291
spec 7083 3459 7084
spec 7076 302 7085
= 112 3459
imp 2782 5029
spec 110 112 1291
spec 7088 3459 7089
= 1 4092
spec 56 112 1291
refl 3459
law 7093
subst 7091 3459 112 7092 7094
mp 7087 7090 7095
mp 7064 7086 7096
= 128 127
imp 7098 89
all 7099
imp 7100 89
= 216 283
imp 7102 89
all 7103
imp 7104 89
= 216 561
imp 7106 89
all 7107
imp 7108 89
= 7070 568
imp 7110 89
all 7111
imp 7112 89
imp 5029 7113
imp 7109 7114
= 216 563
imp 7116 89
all 7117
imp 7118 89
+ 3052 1
= 7120 1057
imp 7121 89
all 7122
imp 7123 89
imp 108 7124
imp 7119 7125
all 7126
= 7120 148
imp 7128 89
all 7129
imp 7130 89
imp 108 7131
imp 493 7132
all 7133
all 7134
spec 157 51 1291
spec 7135 168 7136
spec 7127 112 7137
spec 7115 112 7138
spec 220 17 1291
mp 7105 7139 7140
spec 92 112 1291
mp 7101 7141 7142
mp 7060 7097 7143
mp 7034 7055 7144
mp 7027 7030 7145
mp 460 1291 7146
* 1 7020
+ 7148 127
* 7149 303
+ 7150 5
= 7022 7151
spec 6992 7149 1291
s 470
* 7154 6988
+ 364 7155
* 1 6988
+ 7157 364
* 7158 428
+ 7159 17
= 7156 7160
s 6182
* 5586 512
+ 7163 5
* 7162 7164
+ 512 7165
* 1 7164
+ 7167 512
* 7168 5587
+ 7169 5
= 7166 7170
all 7171
s 6205
* 5621 17
+ 7174 5
* 7173 7175
+ 17 7176
* 1 7175
+ 7178 17
* 7179 5622
+ 7180 5
= 7177 7181
all 7182
all 7183
spec 455 302 1291
spec 7184 127 7185
spec 7172 5 7186
spec 7161 1 7187
mp 7152 7153 7188
intro 7189
mp 6994 7147 7190
intro 7191
mp 6997 1291 7192
= 6260 7002
imp 7194 89
all 7195
imp 7196 89
* 4765 1
= 7198 5
imp 7199 89
all 7200
imp 7201 89
+ 690 5
= 7203 4802
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 4801 7208
imp 7209 89
imp 7202 7210
imp 4809 7211
+ 7163 112
* 6936 7213
= 169 4811
imp 7215 89
all 7216
imp 7217 89
+ 4816 17
= 723 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7218 7224
imp 7225 89
* 4811 1
= 7227 5
imp 7228 89
all 7229
imp 7230 89
+ 723 5
= 7232 7219
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7218 7237
imp 7238 89
imp 7231 7239
imp 7226 7240
all 7241
= 169 5381
imp 7243 89
all 7244
imp 7245 89
+ 5386 17
= 2501 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
* 5381 1
= 7255 5
imp 7256 89
all 7257
imp 7258 89
+ 2501 5
= 7260 7247
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7246 7265
imp 7266 89
imp 7259 7267
imp 7254 7268
all 7269
all 7270
= 2571 462
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 460 7276
imp 7277 89
+ 2571 5
= 7279 462
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 460 7284
imp 7285 89
imp 474 7286
imp 7278 7287
all 7288
all 7289
all 7290
spec 488 512 1291
spec 7291 364 7292
spec 7271 5 7293
spec 7242 1 7294
spec 7212 7214 7295
mp 528 7296 1291
= 6260 6999
imp 7298 89
all 7299
imp 7300 89
* 810 519
s 7302
* 7303 127
s 7304
= 7198 7305
imp 7306 89
all 7307
imp 7308 89
* 7305 5
= 7198 7310
imp 7311 89
all 7312
imp 7313 89
imp 7309 7314
= 7227 17
imp 7316 89
all 7317
imp 7318 89
= 7227 69
imp 7320 89
all 7321
imp 7322 89
imp 7319 7323
all 7324
spec 249 6933 1291
spec 7325 6936 7326
spec 7315 7213 7327
= 7 512
imp 7329 89
all 7330
imp 7331 89
* 6 519
s 7333
* 7334 1
= 7335 7305
imp 7336 89
all 7337
imp 7338 89
imp 7332 7339
spec 7340 5 1291
mp 511 7341 1291
mp 7301 7328 7342
mp 7197 7297 7343
intro 7344
intro 7345
gen 7346
gen 7347
mp 7014 7193 7348
intro 7349
mp 7017 7023 7350
intro 7351
mp 6985 1291 7352
intro 7353
gen 7354
mp 6944 6967 7355
intro 7356
dne 7357
intro 7358
intro 7359
intro 7360
gen 7361
gen 7362
gen 7363
gen 7364
mp 552 6927 7365
intro 7366
mp 460 1291 1291
intro 7368
intro 7369
mp 468 1291 7370
intro 7371
dne 7372
mp 460 1291 7373
mp 466 1291 1291
intro 7375
intro 7376
mp 468 1291 7377
intro 7378
dne 7379
+ 512 17
= 7381 6968
imp 7382 89
all 7383
imp 7384 89
= 6182 17
imp 7386 89
all 7387
+ 519 112
+ 5627 127
= 7389 7390
imp 7391 89
all 7392
imp 7393 89
* 8 5587
+ 7395 112
= 7381 7396
spec 7392 8 1291
* 18 5622
+ 7399 127
= 5307 7400
* 5 5587
+ 7402 112
= 1 519
refl 512
law 7405
subst 7404 512 7403 1291 7406
* 17 5622
+ 7408 127
+ 7409 1
= 7410 7400
* 5622 5
= 1 7412
refl 6182
law 7414
subst 7413 6182 17 1291 7415
subst 1303 17 6182 7416 2792
+ 7409 7412
= 7418 1
* 127 364
* 1 7420
* 5 7420
+ 857 112
+ 7422 7423
+ 5 7424
+ 2548 7425
+ 7421 7426
+ 1 7427
= 1 7400
= 7400 1
+ 7422 857
+ 5 7431
+ 2548 7432
+ 7421 7433
+ 1 7434
+ 7435 112
* 364 512
* 5 7437
* 17 7437
+ 7439 2783
+ 17 7440
+ 963 7441
+ 7438 7442
+ 5 7443
+ 7444 127
= 7445 1
+ 7434 112
+ 1 7447
+ 7443 127
+ 5 7449
= 7450 8
= 7449 1
+ 7433 112
+ 7421 7453
+ 7442 127
+ 7438 7455
+ 7438 1
= 7456 7457
= 7455 1
+ 7432 112
+ 2548 7460
+ 7441 127
+ 963 7462
+ 963 1
= 7463 7464
= 7462 1
+ 7431 112
+ 5 7467
+ 7440 127
+ 17 7469
= 7470 25
+ 7440 1
+ 2783 1
+ 7439 7473
= 7472 7474
* 512 519
* 112 7476
+ 7477 5
+ 7478 1
+ 7477 8
= 7479 7480
all 7481
spec 23 7422 1291
spec 7482 857 7483
spec 7475 112 7484
refl 7468
law 7486
subst 7471 7467 7424 7485 7487
+ 7441 1
+ 17 7472
= 7489 7490
+ 112 8
= 159 7492
all 7493
spec 23 5 1291
spec 7494 7431 7495
spec 7491 112 7496
subst 7466 7468 7425 7488 7497
refl 7461
law 7499
subst 7465 7460 7425 7498 7500
+ 7442 1
+ 963 7489
= 7502 7503
* 17 519
+ 7505 5
+ 7506 1
+ 7505 8
= 7507 7508
all 7509
spec 23 2548 1291
spec 7510 7432 7511
spec 7504 112 7512
subst 7459 7461 7426 7501 7513
refl 7454
law 7515
subst 7458 7453 7426 7514 7516
+ 7443 1
+ 7438 7502
= 7518 7519
* 17 7476
+ 7521 5
+ 7522 1
+ 7521 8
= 7523 7524
all 7525
spec 23 7421 1291
spec 7526 7433 7527
spec 7520 112 7528
subst 7452 7454 7427 7517 7529
refl 7448
law 7531
subst 7451 7447 7427 7530 7532
+ 7444 1
+ 5 7518
= 7534 7535
spec 23 1 1291
spec 22 7434 7537
spec 7536 112 7538
subst 7446 7448 7428 7533 7539
= 7400 6356
= 7399 1
+ 7420 364
+ 51 7543
* 13 7544
+ 5 17
+ 7437 512
+ 51 7547
* 7546 7548
= 7549 1
+ 7421 2548
+ 1 7551
+ 7552 7432
+ 7438 963
+ 5 7554
+ 7555 7441
= 7556 1
+ 7551 7432
+ 1 7558
+ 7554 7441
+ 5 7560
= 7561 8
+ 7554 1
+ 7438 7464
= 7563 7564
spec 7526 2548 7527
spec 7565 7432 7566
refl 7559
law 7568
subst 7562 7558 7434 7567 7569
+ 7555 1
+ 5 7563
= 7571 7572
spec 22 7551 7537
spec 7573 7432 7574
subst 7557 7559 7435 7570 7575
* 1 7544
* 5 7544
+ 7577 7578
* 5 7548
* 17 7548
+ 7580 7581
= 7582 1
+ 7552 7578
+ 7555 7581
= 7585 7571
= 7581 1
* 5 7543
+ 1929 7588
* 17 51
* 17 7547
+ 7590 7591
= 7592 1
+ 5 7588
+ 17 7591
= 7595 25
+ 7437 1
* 17 7597
+ 7439 70
= 7598 7599
* 112 8
+ 148 238
= 7601 7602
all 7603
spec 74 5 1291
spec 7604 7420 7605
spec 7600 364 7606
refl 7594
law 7608
subst 7596 7588 7431 7607 7609
+ 1 7591
= 7592 7611
spec 53 5 1291
refl 7589
law 7614
subst 7612 1929 5 7613 7615
subst 7593 7594 7432 7610 7616
* 17 216
+ 7590 70
= 7618 7619
spec 7604 51 7605
spec 7620 7543 7621
subst 7587 7589 7432 7617 7622
refl 7584
law 7624
subst 7586 7578 7432 7623 7625
+ 1 7581
= 7582 7627
= 7580 1
* 1 7543
+ 52 7630
* 5 7547
+ 1929 7632
= 7633 1
+ 1 7630
+ 5 7632
= 7636 8
* 5 7597
+ 7438 59
= 7638 7639
spec 73 7420 1940
spec 7640 364 7641
refl 7635
law 7643
subst 7637 7630 7551 7642 7644
+ 1 7632
= 7633 7646
refl 7631
law 7648
subst 7647 52 1 1933 7649
subst 7634 7635 7552 7645 7650
spec 1939 7543 1941
subst 7629 7631 7552 7651 7652
refl 7579
law 7654
subst 7628 7577 7552 7653 7655
subst 7583 7584 7553 7626 7656
* 7546 1
+ 59 70
= 7658 7659
spec 80 1 1291
spec 79 5 7661
spec 7660 7544 7662
subst 7550 7579 7553 7657 7663
subst 7550 7553 7435 7576 7664
* 13 5587
* 7546 5622
= 7667 7658
= 5622 1
+ 7543 51
+ 7547 51
= 7671 1
+ 51 364
+ 7420 7673
+ 7437 216
+ 51 7597
= 7675 7676
+ 7476 8
+ 7476 1
+ 5 7679
= 7678 7680
all 7681
spec 34 7420 1291
spec 7682 51 7683
spec 7677 364 7684
+ 364 51
+ 7420 7686
+ 512 51
+ 7437 7688
= 7689 7597
+ 1 512
= 5037 7691
spec 15 364 1291
spec 7692 51 7693
refl 7687
law 7695
subst 7690 7686 7673 7694 7696
+ 7547 1
+ 7437 5037
= 7698 7699
+ 7476 5
+ 7701 1
= 7702 7678
all 7703
spec 23 7420 1291
spec 7704 364 7705
spec 7700 51 7706
subst 7672 7687 7674 7697 7707
subst 7672 7674 7544 7685 7708
s 7543
= 1 7671
+ 7543 0
s 7712
+ 7547 0
s 7714
= 7715 193
add0 7543
law 7717
refl 7713
law 7719
subst 7716 7712 7543 7718 7720
addS 7543 0
law 7722
subst 7672 7713 7710 7721 7723
refl 7670
law 7725
subst 7711 7670 7710 7724 7726
= 5622 193
= 5621 1
+ 51 127
* 7730 364
* 7673 512
= 7732 1
+ 364 7420
spec 7692 7420 7693
+ 7065 7420
* 51 512
+ 7737 7437
+ 1 7437
= 7738 7739
spec 56 364 1291
refl 7736
law 7742
subst 7740 7065 364 7741 7743
* 7673 1
* 364 1
+ 55 7746
= 7745 7747
spec 1982 127 1983
spec 7748 364 7749
subst 7733 7736 7734 7744 7750
subst 7733 7734 7543 7735 7751
= 5621 2602
= 563 1
+ 127 51
= 5025 6360
spec 15 127 1291
spec 7756 51 7757
= 1 7686
= 7686 1
+ 127 0
s 7761
+ 364 0
s 7763
= 7764 193
add0 127
law 7766
refl 7762
law 7768
subst 7765 7761 127 7767 7769
addS 127 0
law 7771
subst 7760 7762 561 7770 7772
refl 7755
law 7774
subst 7759 7755 561 7773 7775
subst 7754 7755 7730 7758 7776
refl 5586
law 7778
subst 7753 561 7730 7777 7779
subst 7729 7731 7543 7752 7780
refl 5587
law 7782
subst 7728 5586 7543 7781 7783
subst 7669 7710 7670 7727 7784
subst 7669 7670 7544 7709 7785
refl 7666
law 7787
subst 7668 5587 7544 7786 7788
= 7399 5627
spec 6909 1 6910
refl 7395
law 7792
subst 7790 8 13 7791 7793
subst 7542 7666 7545 7789 7794
subst 7542 7545 7435 7665 7795
refl 7396
law 7797
subst 7541 7395 7435 7796 7798
subst 7430 7436 7428 7540 7799
subst 7429 7396 7428 7800 7798
+ 7425 7552
+ 2783 127
+ 7439 7803
+ 17 7804
+ 7805 7555
= 7806 1
+ 2548 7424
+ 7421 7808
+ 1 7809
+ 5 7810
+ 963 7804
+ 7438 7812
+ 5 7813
+ 17 7814
= 7815 1
+ 5 7809
+ 1 7817
+ 17 7813
+ 5 7819
= 7820 8
= 7819 1
+ 5 7808
+ 7421 7823
+ 17 7812
+ 7438 7825
= 7826 7457
+ 17 7464
+ 963 25
= 7828 7829
+ 5 113
= 7492 7831
all 7832
spec 34 5 1291
spec 7833 2548 7834
spec 7830 7424 7835
refl 7824
law 7837
subst 7827 7823 7426 7836 7838
+ 17 7457
+ 7438 25
= 7840 7841
spec 7833 7421 7834
spec 7842 7808 7843
subst 7822 7824 7427 7839 7844
refl 7818
law 7846
subst 7821 7817 7427 7845 7847
spec 7833 1 7834
spec 32 7809 7849
subst 7816 7818 7428 7848 7850
+ 7424 7552
+ 5 7852
+ 7804 7555
+ 17 7854
= 7855 25
= 7854 1
+ 2548 7423
+ 7421 7858
+ 1 7859
+ 7422 7860
+ 963 7803
+ 7438 7862
+ 5 7863
+ 7439 7864
= 7865 1
+ 7422 7859
+ 1 7867
+ 7439 7863
+ 5 7869
= 7870 8
= 7869 1
+ 7422 7858
+ 7421 7873
+ 7439 7862
+ 7438 7875
= 7876 7457
+ 7439 7464
+ 7439 1
+ 963 7879
= 7878 7880
+ 7477 1
+ 5 7882
= 7480 7883
all 7884
spec 34 7422 1291
spec 7885 2548 7886
spec 7881 7423 7887
refl 7874
law 7889
subst 7877 7873 7808 7888 7890
+ 7439 7457
+ 7438 7879
= 7892 7893
spec 7885 7421 7886
spec 7894 7858 7895
subst 7872 7874 7809 7891 7896
refl 7868
law 7898
subst 7871 7867 7809 7897 7899
+ 7439 8
+ 5 7879
= 7901 7902
spec 7885 1 7886
spec 7903 7859 7904
subst 7866 7868 7810 7900 7905
+ 7423 7552
+ 7422 7907
+ 7803 7555
+ 7439 7909
= 7910 7879
= 7909 1
+ 2548 112
+ 7421 7913
+ 1 7914
+ 857 7915
+ 963 127
+ 7438 7917
+ 5 7918
+ 2783 7919
= 7920 1
+ 857 7914
+ 1 7922
+ 2783 7918
+ 5 7924
= 7925 8
= 7924 1
+ 857 7913
+ 7421 7928
+ 2783 7917
+ 7438 7930
= 7931 7457
+ 2783 7464
+ 963 7473
= 7933 7934
* 112 519
+ 7936 8
+ 7936 1
+ 5 7938
= 7937 7939
all 7940
spec 34 857 1291
spec 7941 2548 7942
spec 7935 112 7943
refl 7929
law 7945
subst 7932 7928 7858 7944 7946
+ 2783 7457
+ 7438 7473
= 7948 7949
spec 7941 7421 7942
spec 7950 7913 7951
subst 7927 7929 7859 7947 7952
refl 7923
law 7954
subst 7926 7922 7859 7953 7955
+ 2783 8
+ 5 7473
= 7957 7958
spec 7941 1 7942
spec 7959 7914 7960
subst 7921 7923 7860 7956 7961
+ 112 7552
+ 857 7963
+ 127 7555
+ 2783 7965
= 7966 7473
= 7965 1
+ 112 7551
+ 1 7969
+ 127 7554
+ 5 7971
= 7972 8
= 7971 1
+ 112 2548
+ 7421 7975
+ 127 963
+ 7438 7977
= 7978 7457
= 128 6356
spec 15 112 1291
spec 7980 2548 7981
refl 7976
law 7983
subst 7979 7975 7913 7982 7984
+ 127 7457
+ 7438 128
= 7986 7987
+ 364 8
+ 5 5025
= 7989 7990
all 7991
spec 34 112 1291
spec 7992 7421 7993
spec 7988 2548 7994
subst 7974 7976 7914 7985 7995
refl 7970
law 7997
subst 7973 7969 7914 7996 7998
+ 127 8
+ 5 128
= 8000 8001
spec 7992 1 7993
spec 8002 7551 8003
subst 7968 7970 7915 7999 8004
refl 7964
law 8006
subst 7967 7963 7915 8005 8007
+ 7803 1
+ 2783 128
= 8009 8010
+ 7936 5
+ 8012 1
= 8013 7937
all 8014
spec 23 857 1291
spec 8015 112 8016
spec 8011 7552 8017
subst 7912 7964 7916 8008 8018
subst 7912 7916 7860 7962 8019
refl 7908
law 8021
subst 7911 7907 7860 8020 8022
+ 7804 1
+ 7439 8009
= 8024 8025
spec 7482 7423 7483
spec 8026 7552 8027
subst 7857 7908 7861 8023 8028
subst 7857 7861 7810 7906 8029
refl 7853
law 8031
subst 7856 7852 7810 8030 8032
+ 7805 1
+ 17 8024
= 8034 8035
spec 7494 7424 7495
spec 8036 7552 8037
subst 7807 7853 7811 8033 8038
subst 7807 7811 7428 7851 8039
+ 7425 6182
+ 7805 7412
= 8042 8034
= 7412 1
* 7544 1
* 7548 5
= 8046 1
* 7543 1
+ 55 8048
* 7547 5
+ 760 8050
= 8051 1
+ 1 8048
+ 5 8050
= 8054 8
= 8050 1
* 7420 1
+ 8057 7746
* 7437 5
* 512 5
+ 8059 8060
= 8061 1
+ 7421 7746
+ 7438 8060
= 8064 7457
* 512 1
= 8066 2602
spec 66 364 1291
spec 8067 1 8068
refl 8063
law 8070
subst 8065 7746 2548 8069 8071
+ 1 8060
= 8061 8073
= 8059 1
* 127 2548
* 364 963
= 8077 1
* 2454 364
* 857 1
* 5 7746
= 8080 8081
spec 86 1 1291
spec 85 127 8083
spec 8082 364 8084
* 127 1
* 8086 364
* 364 5
* 8088 512
= 8089 2602
= 7746 2548
spec 66 127 1291
spec 8091 1 8092
refl 8087
law 8094
subst 8090 8086 2454 8093 8095
= 1 8089
* 8088 1
* 364 59
= 8098 8099
* 8060 1
* 512 59
= 8101 8102
all 8103
spec 86 127 1291
spec 8104 1 8105
spec 8100 364 8106
subst 8097 8087 8076 8107 8095
subst 8078 8087 8079 8096 8108
subst 8078 8079 7421 8085 8109
* 127 7746
* 364 8060
= 8112 7746
refl 8111
law 8114
subst 8113 7746 2548 8069 8115
* 7437 1
* 364 8066
= 8117 8118
spec 8104 364 8105
spec 8119 1 8120
subst 8075 8111 8076 8116 8121
subst 8075 8076 7421 8110 8122
refl 8058
law 8124
subst 8074 8057 7421 8123 8125
subst 8062 8063 7551 8072 8126
* 7547 1
+ 8117 8066
= 8128 8129
* 7701 1
* 7476 1
+ 8132 59
= 8131 8133
all 8134
spec 80 7420 1291
spec 8135 364 8136
spec 8130 1 8137
subst 8056 8058 7551 8127 8138
refl 8053
law 8140
subst 8055 8048 7551 8139 8141
+ 1 8050
= 8051 8143
refl 8049
law 8145
subst 8144 55 1 1956 8146
subst 8052 8053 7552 8142 8147
* 7548 1
+ 55 8128
= 8149 8150
spec 1982 7543 1983
spec 8151 1 8152
subst 8047 8049 7552 8148 8153
= 7412 64
subst 8155 5587 7544 7786 7415
subst 8044 8045 7552 8154 8156
refl 8041
law 8158
subst 8043 6182 7552 8157 8159
+ 1 7412
= 7418 8161
= 7409 1
= 7409 6356
= 7408 1
= 7408 70
refl 7402
law 8167
subst 8166 5587 7544 7786 8168
subst 8165 7578 7432 7623 8169
refl 7403
law 8171
subst 8164 7402 7432 8170 8172
subst 8163 7460 7425 7498 8173
+ 7403 6182
refl 8175
law 8176
subst 8162 7403 7425 8174 8177
subst 7419 8041 7802 8160 8178
subst 7419 7802 7428 8040 8179
subst 7419 7428 7396 7801 8180
subst 7411 6182 17 7417 8181
subst 7401 7403 512 7407 8182
mp 7397 7398 8183
intro 8184
mp 7394 1291 8185
intro 8186
gen 8187
mp 7388 1291 8188
intro 8189
dne 8190
mp 7385 1291 8191
intro 8192
gen 8193
mp 465 7380 8194
intro 8195
dne 8196
mp 479 7374 8197
intro 8198
intro 8199
intro 8200
gen 8201
gen 8202
gen 8203
gen 8204
gen 8205
mp 489 7367 8206
intro 8207
* 127 112
+ 8209 17
* 666 8210
+ 112 8211
= 8212 1
* 1 3718
* 17 112
* 1 8215
* 17 931
* 1 8217
+ 17 8215
+ 5 8219
+ 8218 8220
+ 8216 8221
+ 8214 8222
+ 64 8223
* 5 8210
+ 8225 112
* 8226 561
+ 8227 17
= 1 8228
= 8228 1
+ 8218 8219
+ 8216 8231
+ 8214 8232
+ 64 8233
+ 8234 5
* 5 17
* 5 3943
* 5 3577
* 112 1353
* 5 8239
+ 112 3577
+ 8240 8241
+ 8238 8242
+ 8237 8243
+ 8236 8244
+ 8245 17
= 8246 1
+ 8233 5
+ 64 8248
+ 8244 17
+ 8236 8250
+ 8236 1
= 8251 8252
= 8250 1
+ 8232 5
+ 8214 8255
+ 8243 17
+ 8237 8257
+ 8237 1
= 8258 8259
= 8257 1
+ 8231 5
+ 8216 8262
+ 8242 17
+ 8238 8264
+ 8238 1
= 8265 8266
= 8264 1
+ 8219 5
+ 8218 8269
+ 8241 17
+ 8240 8271
+ 8240 1
= 8272 8273
= 8271 1
+ 5 8215
+ 17 8276
+ 112 25
+ 17 113
= 8278 8279
all 8002
spec 34 17 1291
spec 8281 5 8282
spec 8280 8215 8283
+ 8215 5
+ 17 8285
+ 3577 17
+ 112 8287
= 8288 113
+ 3577 1
+ 1 3577
= 8290 8291
spec 15 8215 1291
spec 8292 5 8293
refl 8286
law 8295
subst 8289 8285 8276 8294 8296
+ 8241 1
+ 112 8290
= 8298 8299
+ 5109 1
= 8301 8000
all 8302
spec 23 17 1291
spec 8303 8215 8304
spec 8300 5 8305
subst 8275 8286 8277 8297 8306
subst 8275 8277 8220 8284 8307
refl 8270
law 8309
subst 8274 8269 8220 8308 8310
+ 8242 1
+ 8240 8298
= 8312 8313
* 364 364
* 127 8315
* 17 8316
+ 8317 5
+ 8318 1
+ 8317 8
= 8319 8320
all 8321
spec 23 8218 1291
spec 8322 8219 8323
spec 8314 5 8324
subst 8268 8270 8221 8311 8325
refl 8263
law 8327
subst 8267 8262 8221 8326 8328
+ 8243 1
+ 8238 8312
= 8330 8331
* 17 7420
+ 8333 5
+ 8334 1
+ 8333 8
= 8335 8336
all 8337
spec 23 8216 1291
spec 8338 8231 8339
spec 8332 5 8340
subst 8261 8263 8222 8329 8341
refl 8256
law 8343
subst 8260 8255 8222 8342 8344
+ 8244 1
+ 8237 8330
= 8346 8347
* 17 818
+ 8349 5
+ 8350 1
+ 8349 8
= 8351 8352
all 8353
spec 23 8214 1291
spec 8354 8232 8355
spec 8348 5 8356
subst 8254 8256 8223 8345 8357
refl 8249
law 8359
subst 8253 8248 8223 8358 8360
+ 8245 1
+ 8236 8346
= 8362 8363
+ 8285 1
+ 8215 8
= 8365 8366
all 8367
spec 23 64 1291
spec 8368 8233 8369
spec 8364 5 8370
subst 8247 8249 8224 8361 8371
= 8228 42
= 8227 1
+ 8216 17
+ 64 8375
+ 51 112
* 8376 8377
+ 8238 112
+ 8236 8379
* 8380 7730
= 8381 1
+ 64 8214
+ 8383 8232
+ 8236 8237
+ 8385 1
+ 8236 8259
= 8386 8387
spec 8368 8214 8369
spec 8388 8232 8389
* 64 8377
* 8375 8377
+ 8391 8392
* 8236 7730
* 8379 7730
+ 8394 8395
= 8396 1
+ 8383 8392
+ 8385 8395
= 8399 8386
= 8395 1
+ 8216 8218
+ 8402 8219
+ 8238 8240
+ 8404 1
+ 8238 8273
= 8405 8406
spec 8338 8218 8339
spec 8407 8219 8408
* 8216 8377
* 17 8377
+ 8410 8411
* 8238 7730
* 112 7730
+ 8413 8414
= 8415 1
+ 8402 8411
+ 8404 8414
= 8418 8405
= 8414 1
+ 7590 8215
* 112 51
+ 8422 3577
= 8423 8291
spec 53 17 1291
refl 8421
law 8426
subst 8424 7590 17 8425 8427
* 112 216
+ 8422 238
= 8429 8430
* 127 8
+ 2231 8086
= 8432 8433
all 8434
spec 74 17 1291
spec 8435 51 8436
spec 8431 112 8437
subst 8420 8421 8219 8428 8438
refl 8417
law 8440
subst 8419 8411 8219 8439 8441
+ 1 8414
= 8415 8443
= 8413 1
* 8216 51
* 8216 112
+ 8446 8447
* 8238 51
* 8238 127
+ 8449 8450
= 8451 1
+ 8216 8447
+ 8238 8450
= 8454 8266
= 8450 1
* 8215 112
* 1 8457
* 3577 127
* 5 8459
= 8460 59
* 3577 1
* 112 8086
= 8462 8463
* 2231 1
* 127 59
= 8465 8466
all 8467
spec 86 17 1291
spec 8468 112 8469
spec 8464 112 8470
refl 8458
law 8472
subst 8461 8457 8217 8471 8473
* 8238 1
* 5 8462
= 8475 8476
spec 85 8215 8083
spec 8477 112 8478
subst 8456 8458 8218 8474 8479
refl 8453
law 8481
subst 8455 8447 8218 8480 8482
+ 1 8450
= 8451 8484
spec 53 8216 1291
refl 8448
law 8487
subst 8485 8446 8216 8486 8488
subst 8452 8453 8402 8483 8489
* 8238 216
+ 8449 8475
= 8491 8492
* 8333 8
* 8333 5
* 8333 1
+ 8495 8496
= 8494 8497
all 8498
spec 74 8216 1291
spec 8499 51 8500
spec 8493 112 8501
subst 8445 8448 8402 8490 8502
refl 8412
law 8504
subst 8444 8410 8402 8503 8505
subst 8416 8417 8403 8442 8506
* 8379 1
+ 8475 238
= 8508 8509
* 8334 1
+ 8496 59
= 8511 8512
all 8513
spec 80 8216 1291
spec 8514 17 8515
spec 8510 8377 8516
subst 8401 8412 8403 8507 8517
subst 8401 8403 8232 8409 8518
refl 8398
law 8520
subst 8400 8392 8232 8519 8521
+ 1 8395
= 8396 8523
= 8394 1
* 64 51
* 64 112
+ 8526 8527
* 8236 51
* 8236 127
+ 8529 8530
= 8531 1
+ 64 8527
+ 8236 8530
= 8534 8252
* 8236 1
* 5 70
= 8536 8537
spec 85 5 8083
spec 8538 112 8539
refl 8533
law 8541
subst 8535 8527 8214 8540 8542
+ 1 8530
= 8531 8544
spec 53 64 1291
refl 8528
law 8547
subst 8545 8526 64 8546 8548
subst 8532 8533 8383 8543 8549
* 8236 216
+ 8529 8536
= 8551 8552
* 8215 8
* 8215 5
* 8215 1
+ 8555 8556
= 8554 8557
all 8558
spec 74 64 1291
spec 8559 51 8560
spec 8553 112 8561
subst 8525 8528 8383 8550 8562
refl 8393
law 8564
subst 8524 8391 8383 8563 8565
subst 8397 8398 8384 8522 8566
* 8380 1
+ 8536 8508
= 8568 8569
* 8285 1
+ 8556 59
= 8571 8572
all 8573
spec 80 64 1291
spec 8574 8375 8575
spec 8570 8377 8576
subst 8382 8393 8384 8567 8577
subst 8382 8384 8234 8390 8578
* 8376 283
* 8380 561
= 8581 8568
= 561 1
+ 112 51
spec 7980 51 7981
= 1 7755
= 7755 1
+ 112 0
s 8588
= 7762 193
add0 112
law 8591
refl 8589
law 8593
subst 8590 8588 112 8592 8594
addS 112 0
law 8596
subst 8587 8589 283 8595 8597
refl 8584
law 8599
subst 8586 8584 283 8598 8600
subst 8583 8584 8377 8585 8601
refl 8580
law 8603
subst 8582 283 8377 8602 8604
* 1 561
= 8227 8606
= 8226 1
+ 64 8216
+ 8609 17
+ 8236 8238
+ 8611 1
+ 8236 8266
= 8612 8613
spec 8368 8216 8369
spec 8614 17 8615
= 8226 5307
= 8225 1
* 1 8276
* 5 25
+ 8236 59
= 8620 8621
spec 73 5 1940
spec 8622 8215 8623
= 8225 59
= 8210 1
= 8210 42
= 8086 2454
spec 66 112 1291
spec 8628 17 8629
refl 445
law 8631
subst 8627 348 8215 8630 8632
subst 8626 8285 8276 8294 8633
refl 448
law 8635
subst 8625 445 8276 8634 8636
subst 8618 8619 8609 8624 8637
refl 449
law 8639
subst 8617 448 8609 8638 8640
subst 8608 8610 8376 8616 8641
refl 450
law 8643
subst 8607 449 8376 8642 8644
subst 8374 8580 8378 8605 8645
subst 8374 8378 8234 8579 8646
refl 451
law 8648
subst 8373 450 8234 8647 8649
subst 8230 8235 8224 8372 8650
subst 8229 451 8224 8651 8649
+ 8218 8276
+ 8216 8653
+ 8214 8654
+ 64 8655
+ 17 8656
+ 17 3577
+ 8240 8658
+ 8238 8659
+ 8237 8660
+ 8236 8661
+ 112 8662
= 8663 1
+ 17 8655
+ 64 8665
+ 112 8661
+ 8236 8667
= 8668 8252
= 8667 1
+ 17 8654
+ 8214 8671
+ 112 8660
+ 8237 8673
= 8674 8259
= 8673 1
+ 17 8653
+ 8216 8677
+ 112 8659
+ 8238 8679
= 8680 8266
= 8679 1
+ 8218 8277
+ 112 8658
+ 8240 8684
= 8685 8273
refl 8683
law 8687
subst 8686 8277 8220 8284 8688
+ 112 8273
+ 8240 113
= 8690 8691
spec 8281 8218 8282
spec 8692 8276 8693
subst 8682 8683 8221 8689 8694
refl 8678
law 8696
subst 8681 8677 8221 8695 8697
+ 112 8266
+ 8238 113
= 8699 8700
spec 8281 8216 8282
spec 8701 8653 8702
subst 8676 8678 8222 8698 8703
refl 8672
law 8705
subst 8675 8671 8222 8704 8706
+ 112 8259
+ 8237 113
= 8708 8709
spec 8281 8214 8282
spec 8710 8654 8711
subst 8670 8672 8223 8707 8712
refl 8666
law 8714
subst 8669 8665 8223 8713 8715
+ 112 8252
+ 8236 113
= 8717 8718
spec 8281 64 8282
spec 8719 8655 8720
subst 8664 8666 8224 8716 8721
= 8212 113
= 8211 1
+ 1 1084
+ 51 8725
* 8726 8276
+ 5 3660
+ 51 8728
* 8729 8658
= 8730 1
+ 8214 8402
+ 64 8732
+ 8276 8733
+ 8237 8404
+ 8236 8735
+ 8658 8736
= 8737 1
+ 8218 8215
+ 8216 8739
+ 8214 8740
+ 64 8741
+ 5 8742
+ 8240 3577
+ 8238 8744
+ 8237 8745
+ 8236 8746
+ 17 8747
= 8748 1
+ 5 8741
+ 64 8750
+ 17 8746
+ 8236 8752
= 8753 8252
= 8752 1
+ 5 8740
+ 8214 8756
+ 17 8745
+ 8237 8758
= 8759 8259
= 8758 1
+ 5 8739
+ 8216 8762
+ 17 8744
+ 8238 8764
= 8765 8266
+ 17 8273
+ 8240 25
= 8767 8768
spec 7833 8218 7834
spec 8769 8215 8770
refl 8763
law 8772
subst 8766 8762 8653 8771 8773
+ 17 8266
+ 8238 25
= 8775 8776
spec 7833 8216 7834
spec 8777 8739 8778
subst 8761 8763 8654 8774 8779
refl 8757
law 8781
subst 8760 8756 8654 8780 8782
+ 17 8259
+ 8237 25
= 8784 8785
spec 7833 8214 7834
spec 8786 8740 8787
subst 8755 8757 8655 8783 8788
refl 8751
law 8790
subst 8754 8750 8655 8789 8791
+ 17 8252
+ 8236 25
= 8793 8794
spec 7833 64 7834
spec 8795 8741 8796
subst 8749 8751 8656 8792 8797
+ 8215 8733
+ 5 8799
+ 3577 8736
+ 17 8801
= 8802 25
= 8801 1
+ 8215 8732
+ 64 8805
+ 3577 8735
+ 8236 8807
= 8808 8252
= 8807 1
+ 8215 8402
+ 8214 8811
+ 3577 8404
+ 8237 8813
= 8814 8259
= 8813 1
+ 8215 8218
+ 8216 8817
+ 3577 8240
+ 8238 8819
= 8820 8266
spec 8292 8218 8293
refl 8818
law 8823
subst 8821 8817 8739 8822 8824
+ 3577 8266
+ 8238 8290
= 8826 8827
+ 7420 8
+ 7420 1
+ 5 8830
= 8829 8831
all 8832
spec 34 8215 1291
spec 8833 8216 8834
spec 8828 8218 8835
subst 8816 8818 8740 8825 8836
refl 8812
law 8838
subst 8815 8811 8740 8837 8839
+ 3577 8259
+ 8237 8290
= 8841 8842
spec 8833 8214 8834
spec 8843 8402 8844
subst 8810 8812 8741 8840 8845
refl 8806
law 8847
subst 8809 8805 8741 8846 8848
+ 3577 8252
+ 8236 8290
= 8850 8851
spec 8833 64 8834
spec 8852 8732 8853
subst 8804 8806 8742 8849 8854
refl 8800
law 8856
subst 8803 8799 8742 8855 8857
+ 8658 1
+ 17 8290
= 8859 8860
spec 7494 8215 7495
spec 8861 8733 8862
subst 8738 8800 8743 8858 8863
subst 8738 8743 8656 8798 8864
* 51 8276
* 8725 8276
+ 8866 8867
* 51 8658
* 8728 8658
+ 8869 8870
= 8871 1
+ 8276 8867
+ 8658 8870
= 8874 8859
= 8870 1
+ 8214 8218
+ 8609 8877
+ 8237 8240
+ 8611 8879
= 8880 1
+ 8216 8877
+ 64 8882
+ 8238 8879
+ 8236 8884
= 8885 8252
+ 8238 8259
+ 8237 8266
= 8887 8888
+ 8333 1
+ 5 8890
= 8336 8891
all 8892
spec 34 8216 1291
spec 8893 8214 8894
spec 8889 8218 8895
refl 8883
law 8897
subst 8886 8882 8732 8896 8898
spec 8614 8877 8615
subst 8881 8883 8733 8899 8900
* 1084 8276
+ 8619 8902
* 5 8658
* 3660 8658
+ 8904 8905
= 8906 1
+ 8609 8902
+ 8611 8905
= 8909 8612
= 8905 1
* 1084 5
* 1084 8215
+ 8912 8913
* 3660 17
* 3660 3577
+ 8915 8916
= 8917 1
+ 8214 8913
+ 8237 8916
= 8920 8259
= 8916 1
* 112 8215
* 1 8923
* 127 3577
* 5 8925
= 8926 59
= 8925 1
* 348 112
* 8209 127
= 8930 2454
refl 8929
law 8932
subst 8931 348 8215 8630 8933
= 1 8930
* 8209 1
* 127 238
= 8936 8937
all 8100
spec 86 112 1291
spec 8939 17 8940
spec 8938 112 8941
subst 8935 8929 8923 8942 8933
subst 8928 8929 8457 8934 8943
subst 8928 8457 8217 8471 8944
refl 8924
law 8946
subst 8927 8923 8217 8945 8947
* 3660 1
* 5 8086
= 8949 8950
spec 85 112 8083
spec 8951 8215 8952
subst 8922 8924 8218 8948 8953
refl 8919
law 8955
subst 8921 8913 8218 8954 8956
+ 1 8916
= 8917 8958
= 8915 1
* 1 148
* 5 146
= 8962 59
spec 8628 5 8629
refl 8961
law 8965
subst 8963 148 3718 8964 8966
spec 8951 5 8952
subst 8960 8961 8214 8967 8968
refl 8914
law 8970
subst 8959 8912 8214 8969 8971
subst 8918 8919 8877 8957 8972
* 3660 25
+ 8915 8949
= 8974 8975
* 17 364
* 8977 8
* 8977 5
* 8977 1
+ 8979 8980
= 8978 8981
all 8982
spec 74 1084 1291
spec 8983 5 8984
spec 8976 8215 8985
subst 8911 8914 8877 8973 8986
refl 8908
law 8988
subst 8910 8902 8877 8987 8989
+ 1 8905
= 8906 8991
refl 8903
law 8993
subst 8992 8619 8609 8624 8994
subst 8907 8908 8878 8990 8995
* 8728 1
+ 59 8949
= 8997 8998
spec 79 1084 7661
spec 8999 8276 9000
subst 8876 8903 8878 8996 9001
subst 8876 8878 8733 8901 9002
refl 8873
law 9004
subst 8875 8867 8733 9003 9005
+ 1 8870
= 8871 9007
= 8869 1
* 51 8215
+ 760 9010
* 51 3577
+ 3052 9012
= 9013 1
+ 5 9010
+ 17 9012
= 9016 25
spec 56 8215 1291
refl 9015
law 9019
subst 9017 9010 8215 9018 9020
+ 1 9012
= 9013 9022
spec 56 5 1291
refl 9011
law 9025
subst 9023 760 5 9024 9026
subst 9014 9015 8276 9021 9027
* 51 25
+ 3052 55
= 9029 9030
spec 1970 5 1971
spec 9031 8215 9032
subst 9009 9011 8276 9028 9033
refl 8868
law 9035
subst 9008 8866 8276 9034 9036
subst 8872 8873 8734 9006 9037
* 8729 1
+ 55 8997
= 9039 9040
spec 1982 8725 1983
spec 9041 8276 9042
subst 8731 8868 8734 9038 9043
subst 8731 8734 8656 8865 9044
* 8726 445
* 8729 8210
= 9047 9039
refl 9046
law 9049
subst 9048 445 8276 8634 9050
* 1 8210
= 8211 9052
= 666 1
+ 8725 51
+ 8728 51
= 9056 1
+ 51 1084
+ 1 9058
+ 5 216
= 9060 1911
spec 34 1 1291
spec 33 51 9062
spec 9061 1084 9063
+ 1084 51
+ 1 9065
+ 3660 51
+ 5 9067
= 9068 8
+ 3660 1
+ 1 3660
= 9070 9071
spec 15 1084 1291
spec 9072 51 9073
refl 9066
law 9075
subst 9069 9065 9058 9074 9076
+ 8728 1
+ 5 9070
= 9078 9079
spec 22 1084 7537
spec 9080 51 9081
subst 9057 9066 9059 9077 9082
subst 9057 9059 8726 9064 9083
s 8725
= 1 9056
+ 8725 0
s 9087
+ 8728 0
s 9089
= 9090 193
add0 8725
law 9092
refl 9088
law 9094
subst 9091 9087 8725 9093 9095
addS 8725 0
law 9097
subst 9057 9088 9085 9096 9098
refl 9055
law 9100
subst 9086 9055 9085 9099 9101
= 666 193
= 568 1
* 8377 1
* 7730 5
= 9106 1
+ 55 238
+ 760 2231
= 9109 1
+ 1 238
+ 5 2231
= 9112 8
spec 8628 1 8629
refl 9111
law 9115
subst 9113 238 1084 9114 9116
+ 1 2231
= 9109 9118
refl 9108
law 9120
subst 9119 55 1 1956 9121
subst 9110 9111 8725 9117 9122
* 7730 1
+ 55 8086
= 9124 9125
spec 1982 112 1983
spec 9126 1 9127
subst 9107 9108 8725 9123 9128
= 568 64
refl 288
law 9131
subst 9130 283 8377 8602 9132
subst 9104 9105 8725 9129 9133
refl 444
law 9135
subst 9103 288 8725 9134 9136
subst 9054 9085 9055 9102 9137
subst 9054 9055 8726 9084 9138
refl 446
law 9140
subst 9053 444 8726 9139 9141
subst 8724 9046 8727 9051 9142
subst 8724 8727 8656 9045 9143
refl 447
law 9145
subst 8723 446 8656 9144 9146
subst 8213 8657 8224 8722 9147
subst 8213 8224 451 8652 9148
gen 9149
gen 9150
gen 9151
gen 9152
mp 456 8208 9153
intro 9154
imp 423 6940
all 9156
imp 9157 89
all 9158
imp 9159 89
imp 204 9160
all 9161
spec 9161 1 1291
spec 92 1 1291
mp 92 9163 9164
intro 9165
imp 287 6940
all 9167
imp 9168 89
all 9169
imp 9170 89
imp 379 9171
imp 9161 9172
all 9173
= 7 0
imp 9175 89
all 9176
imp 9177 89
imp 9178 434
all 9179
imp 9180 89
all 9181
imp 9182 89
imp 97 9183
ind 9161
* 6 112
s 9186
* 9187 1
* 303 0
s 9189
= 9188 9190
imp 9191 89
all 9192
imp 9193 89
imp 9178 9194
all 9195
spec 9181 0 1291
spec 181 1 1291
imp 97 186
imp 856 9199
= 665 17
imp 9201 89
all 9202
imp 9203 89
imp 108 3164
imp 9204 9205
all 9206
spec 125 193 1291
spec 9207 0 9208
spec 9200 1 9209
mp 9178 9210 1291
spec 97 1 1291
mp 97 9211 9212
mp 180 9198 9213
intro 9214
dne 9215
intro 9216
gen 9217
mp 9196 9197 9218
intro 9219
intro 9220
mp 9184 9185 9221
spec 6141 5 6142
mp 102 9223 6144
mp 379 9224 1291
mp 204 1291 9225
= 7 561
imp 9227 89
all 9228
imp 9229 89
* 5622 17
s 9231
= 6950 9232
imp 9233 89
all 9234
imp 9235 89
imp 9230 9236
all 9237
imp 9238 89
all 9239
imp 9240 89
* 384 5
= 9242 7162
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
= 113 112
imp 9249 89
all 9250
imp 9251 89
* 514 5
= 9253 7173
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 6931 9260
imp 7101 9261
imp 5620 9262
imp 5613 9263
imp 5191 5670
imp 229 9265
all 9266
* 685 5
s 7198
= 9268 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 379 9276
imp 5751 9277
imp 9267 9278
imp 5666 9279
all 9280
= 216 519
imp 9282 89
all 9283
imp 9284 89
= 59 690
imp 9286 89
all 9287
imp 9288 89
imp 363 9289
imp 229 9290
all 9291
* 718 5
* 4885 1
s 9294
= 9293 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 379 9302
imp 375 9303
imp 9292 9304
imp 9285 9305
all 9306
all 9307
spec 400 112 1291
spec 9308 17 9309
spec 9281 17 9310
spec 9264 5 9311
mp 359 9312 1291
mp 371 9313 1291
spec 92 17 1291
mp 9252 9314 9315
mp 740 9316 1291
= 7 563
imp 9318 89
all 9319
imp 9320 89
* 7303 17
s 9322
= 7335 9323
imp 9324 89
all 9325
imp 9326 89
imp 9321 9327
all 9328
imp 9329 89
all 9330
imp 9331 89
= 7 810
imp 9333 89
all 9334
imp 9335 89
* 5895 1
* 5926 17
s 9338
= 9337 9339
imp 9340 89
all 9341
imp 9342 89
imp 9336 9343
all 9344
imp 9345 89
all 9346
imp 9347 89
* 127 9323
+ 9349 17
* 7303 9350
s 9351
= 7335 9352
imp 9353 89
all 9354
imp 9355 89
imp 9321 9356
all 9357
* 17 7162
+ 9359 1
spec 9346 9360 1291
* 718 1
= 9362 5
imp 9363 89
all 9364
imp 9365 89
s 7412
* 6999 9367
* 112 9367
+ 9369 5
* 5622 9370
s 9371
= 1 9352
* 7303 1
s 9374
* 127 9375
+ 9376 1
* 7303 9377
s 9378
* 7305 9375
= 9379 9380
* 5926 1
s 9382
* 5 9383
+ 9384 1
* 5926 9385
s 9386
* 5926 5
s 9388
* 9389 9383
= 9387 9390
all 9391
spec 411 5622 1291
spec 9392 112 9393
spec 9381 5 9394
refl 9372
law 9396
subst 9373 9372 9368 9395 9397
imp 1553 89
* 7305 9323
= 7335 9400
imp 9401 89
all 9402
imp 9403 89
* 5926 364
s 9405
= 9362 9406
imp 9407 89
all 9408
imp 9409 89
* 9406 5
= 9362 9411
imp 9412 89
all 9413
imp 9414 89
imp 9410 9415
= 7255 17
imp 9417 89
all 9418
imp 9419 89
= 7255 69
imp 9421 89
all 9422
imp 9423 89
imp 9420 9424
all 9425
* 193 512
s 9427
spec 249 9428 1291
spec 9426 6999 9429
spec 9416 9367 9430
= 7 364
imp 9432 89
all 9433
imp 9434 89
= 9337 9406
imp 9436 89
all 9437
imp 9438 89
imp 7332 9439
spec 9440 1 1291
spec 209 127 6883
spec 252 1 1291
spec 251 127 9443
mp 9321 9444 1291
mp 5033 9442 9445
mp 9399 9446 1291
mp 9435 9441 9447
mp 7339 9431 9448
mp 9404 1291 9449
intro 9450
* 5926 112
s 9452
* 9406 9453
= 9337 9454
imp 9455 89
all 9456
imp 9457 89
subst 1195 1 127 1291 1525
* 810 690
s 9460
* 9461 1
= 9462 5
imp 9463 89
all 9464
imp 9465 89
* 9367 6999
= 1 9400
* 7305 1
* 1 7305
= 9469 9470
spec 66 6999 1291
spec 9471 9367 9472
refl 9368
law 9474
subst 9468 9368 9467 9473 9475
* 4855 1
= 9477 9323
imp 9478 89
all 9479
imp 9480 89
= 9462 9453
imp 9482 89
all 9483
imp 9484 89
* 9453 5
= 9462 9486
imp 9487 89
all 9488
imp 9489 89
imp 9485 9490
* 2284 723
s 9492
* 9493 1
= 9494 17
imp 9495 89
all 9496
imp 9497 89
= 9494 69
imp 9499 89
all 9500
imp 9501 89
imp 9498 9502
all 9503
spec 249 4826 1291
spec 9504 9367 9505
spec 9491 6999 9506
* 4826 17
= 9508 9367
spec 9479 17 1291
mp 9509 9510 1291
intro 9511
mp 9481 9507 9512
subst 9466 9467 9368 9476 9513
subst 9458 127 1 9459 9514
mp 9404 1291 9515
intro 9516
mp 9399 9451 9517
intro 9518
dne 9519
subst 9366 9368 9372 9398 9520
intro 9521
gen 9522
mp 9358 9361 9523
intro 9524
mp 9348 1291 9525
intro 9526
gen 9527
mp 9245 1291 9528
intro 9529
dne 9530
mp 9332 1291 9531
intro 9532
gen 9533
mp 9248 9317 9534
intro 9535
dne 9536
mp 9241 1291 9537
intro 9538
gen 9539
mp 9159 9226 9540
intro 9541
dne 9542
intro 9543
intro 9544
gen 9545
mp 9174 9222 9546
mp 9162 9166 9547
intro 9548
intro 9549
gen 9550
gen 9551
mp 443 9155 9552
intro 9553
s 148
* 17 9555
+ 9556 5
* 112 9557
s 9558
= 9559 1
* 5 1130
* 1 9561
* 1 17
+ 9563 8236
+ 9562 9564
+ 51 9565
s 348
* 9567 9555
= 1 9568
= 9568 1
+ 51 8236
+ 51 9563
* 9571 9572
+ 51 8215
+ 51 3718
* 9574 9575
= 9576 1
+ 9562 8236
+ 9572 9578
* 5 8217
+ 9580 8215
+ 9575 9581
= 9582 1
+ 9563 9578
+ 51 9584
+ 3718 9581
+ 51 9586
= 9587 216
+ 9580 1
+ 3718 9589
+ 3718 1
+ 9580 9591
= 9590 9592
+ 3943 8
+ 3943 1
+ 5 9595
= 9594 9596
all 9597
spec 34 9563 1291
spec 9598 9562 9599
spec 9593 8236 9600
refl 9585
law 9602
subst 9588 9584 9565 9601 9603
+ 9575 1
+ 51 9591
= 9605 9606
spec 1913 9563 1914
spec 9607 9578 9608
subst 9583 9585 9566 9604 9609
* 51 9572
* 8236 9572
+ 9611 9612
* 51 9575
* 8215 9575
+ 9614 9615
= 9616 1
+ 9572 9612
+ 9575 9615
= 9619 9605
= 9615 1
+ 8236 9562
+ 8215 1
+ 1 8215
= 9623 9624
spec 15 8236 1291
spec 9625 9562 9626
* 8236 9563
+ 8529 9628
* 8215 51
* 8215 3718
+ 9630 9631
= 9632 1
+ 8236 9628
+ 8215 9631
= 9635 9623
= 9631 1
* 1 1130
* 5 9638
* 5 931
* 17 9640
= 9641 1
* 64 1130
spec 8538 1130 8539
* 59 1130
* 69 931
* 1 931
= 9646 9647
= 70 9563
spec 66 5 1291
spec 9649 1 9650
refl 9645
law 9652
subst 9648 59 64 9651 9653
= 1 9646
* 148 1
* 112 59
= 9656 9657
all 9658
spec 86 5 1291
spec 9659 1 9660
spec 84 1130 9661
subst 9655 9645 9639 9662 9653
subst 9642 9645 9643 9654 9663
subst 9642 9643 9562 9644 9664
* 17 9563
* 5 9666
* 112 3718
* 17 9668
= 9669 70
= 9668 1
* 9563 17
* 3718 1
* 5 238
= 9673 9674
spec 85 17 8083
spec 9675 17 9676
* 70 17
* 148 112
= 9679 1084
= 238 1084
spec 66 17 1291
spec 9681 1 9682
refl 9678
law 9684
subst 9680 70 9563 9683 9685
= 1 9679
spec 8468 1 8469
spec 9658 17 9688
subst 9687 9678 9666 9689 9685
subst 9671 9678 9672 9686 9690
subst 9671 9672 9638 9677 9691
refl 9667
law 9693
subst 9670 9666 9638 9692 9694
* 17 238
= 8556 9696
spec 9659 17 9660
spec 9697 9563 9698
subst 9637 9667 9639 9695 9699
subst 9637 9639 9562 9665 9700
refl 9634
law 9702
subst 9636 9628 9562 9701 9703
+ 1 9631
= 9632 9705
spec 53 8236 1291
refl 9629
law 9708
subst 9706 8529 8236 9707 9709
subst 9633 9634 9622 9704 9710
* 8215 216
+ 9630 8556
= 9712 9713
* 3577 8
* 3577 5
+ 9716 8462
= 9715 9717
all 9718
spec 74 8236 1291
spec 9719 51 9720
spec 9714 9563 9721
subst 9621 9629 9622 9711 9722
subst 9621 9622 9578 9627 9723
refl 9618
law 9725
subst 9620 9612 9578 9724 9726
+ 1 9615
= 9616 9728
= 9614 1
* 51 9563
+ 1211 9731
* 51 3718
+ 1211 9733
= 9734 1
+ 51 9731
+ 51 9733
= 9737 216
spec 56 9563 1291
refl 9736
law 9740
subst 9738 9731 9563 9739 9741
+ 1 9733
= 9734 9743
refl 9732
law 9745
subst 9744 1211 51 1780 9746
subst 9735 9736 9572 9742 9747
spec 1966 9563 1972
subst 9730 9732 9572 9748 9749
refl 9613
law 9751
subst 9729 9611 9572 9750 9752
subst 9617 9618 9579 9727 9753
* 9574 1
+ 55 8556
= 9755 9756
spec 1982 8236 1983
spec 9757 9572 9758
subst 9577 9613 9579 9754 9759
subst 9577 9579 9566 9610 9760
* 9571 402
* 9574 9555
= 9763 9755
= 9555 1
+ 9563 51
+ 1 3718
= 9591 9767
spec 15 9563 1291
spec 9768 51 9769
s 9563
+ 3718 51
= 1 9772
= 9772 1
+ 9563 0
s 9775
+ 3718 0
s 9777
= 9778 193
add0 9563
law 9780
refl 9776
law 9782
subst 9779 9775 9563 9781 9783
addS 9563 0
law 9785
subst 9774 9776 9771 9784 9786
refl 9766
law 9788
subst 9773 9766 9771 9787 9789
= 9555 193
refl 402
law 9792
subst 9791 70 9563 9683 9793
subst 9765 9771 9766 9790 9794
subst 9765 9766 9572 9770 9795
refl 9762
law 9797
subst 9764 402 9572 9796 9798
* 1 9555
= 9568 9800
= 9567 1
+ 8236 51
spec 9625 51 9626
s 8236
+ 8215 51
= 1 9806
= 9806 1
+ 8236 0
s 9809
+ 8215 0
s 9811
= 9812 193
add0 8236
law 9814
refl 9810
law 9816
subst 9813 9809 8236 9815 9817
addS 8236 0
law 9819
subst 9808 9810 9805 9818 9820
refl 9803
law 9822
subst 9807 9803 9805 9821 9823
= 9567 193
spec 9681 5 9682
refl 407
law 9827
subst 9825 69 8236 9826 9828
subst 9802 9805 9803 9824 9829
subst 9802 9803 9571 9804 9830
refl 408
law 9832
subst 9801 407 9571 9831 9833
subst 9570 9762 9573 9799 9834
subst 9570 9573 9566 9761 9835
subst 9569 408 9566 9836 9833
+ 9565 51
+ 3718 8215
+ 9580 9839
+ 9840 51
= 9841 1
+ 51 9564
+ 9562 9843
+ 9580 216
+ 51 9589
= 9845 9846
* 17 8239
+ 9848 8
+ 9848 1
+ 5 9850
= 9849 9851
all 9852
spec 34 9562 1291
spec 9853 51 9854
spec 9847 9564 9855
+ 9564 51
+ 9562 9857
+ 9839 51
+ 9580 9859
= 9860 9589
= 9859 1
+ 9563 9571
+ 3718 216
= 9864 9606
spec 9598 51 9599
spec 9865 8236 9866
+ 9563 9803
+ 3718 9806
= 9869 9591
refl 9868
law 9871
subst 9870 9803 9571 9804 9872
+ 9839 1
+ 3718 9623
= 9874 9875
+ 3943 5
+ 9877 1
= 9878 9594
all 9879
spec 23 9563 1291
spec 9880 8236 9881
spec 9876 51 9882
subst 9862 9868 9863 9873 9883
subst 9862 9863 9843 9867 9884
refl 9858
law 9886
subst 9861 9857 9843 9885 9887
+ 9840 1
+ 9580 9874
= 9889 9890
+ 9848 5
+ 9892 1
= 9893 9849
all 9894
spec 23 9562 1291
spec 9895 9564 9896
spec 9891 51 9897
subst 9842 9858 9844 9888 9898
subst 9842 9844 9566 9856 9899
s 9565
= 1 9841
+ 9565 0
s 9903
+ 9840 0
s 9905
= 9906 193
add0 9565
law 9908
refl 9904
law 9910
subst 9907 9903 9565 9909 9911
addS 9565 0
law 9913
subst 9842 9904 9901 9912 9914
refl 9838
law 9916
subst 9902 9838 9901 9915 9917
= 9559 193
= 9558 1
* 1 8236
+ 9921 5
+ 1 9922
* 17 9923
* 5 8215
+ 9925 17
+ 5 9926
* 112 9927
= 9928 1
* 17 9922
+ 70 9930
* 112 9926
+ 148 9932
= 9933 1
+ 9563 9930
+ 3718 9932
= 9936 9591
= 9932 1
* 17 9921
+ 9939 69
* 112 9925
+ 9941 348
= 9942 1
+ 9562 69
+ 9580 348
= 9945 9589
refl 9944
law 9947
subst 9946 69 8236 9826 9948
+ 1 348
= 9942 9950
= 9941 1
* 17 8236
* 1 9953
* 5 8923
= 9955 59
= 8923 1
* 8236 17
spec 9697 17 9698
* 69 17
= 8929 1084
refl 9960
law 9962
subst 9961 69 8236 9826 9963
= 1 8929
* 348 1
* 112 70
= 9966 9967
spec 8468 5 8469
spec 9968 17 9969
subst 9965 9960 9953 9970 9963
subst 9957 9960 9958 9964 9971
subst 9957 9958 9561 9959 9972
refl 9954
law 9974
subst 9956 9953 9561 9973 9975
* 9563 8236
spec 9675 8236 9676
* 70 8236
* 148 8215
= 9980 8216
refl 9979
law 9982
subst 9981 70 9563 9683 9983
= 1 9980
spec 9658 8236 9688
subst 9985 9979 9939 9986 9983
subst 9952 9979 9977 9984 9987
subst 9952 9977 9954 9978 9988
subst 9952 9954 9562 9976 9989
refl 9940
law 9991
subst 9951 9939 9562 9990 9992
subst 9943 9944 9578 9949 9993
+ 9925 1
* 112 9995
+ 9941 238
= 9996 9997
spec 8435 9921 8436
spec 9998 5 9999
subst 9938 9940 9578 9994 10000
refl 9935
law 10002
subst 9937 9930 9578 10001 10003
+ 1 9932
= 9933 10005
refl 9931
law 10007
subst 10006 70 9563 9683 10008
subst 9934 9935 9584 10004 10009
spec 8435 1 8436
spec 7603 9922 10011
subst 9929 9931 9584 10010 10012
subst 9929 9584 9565 9601 10013
= 9558 238
= 9557 1
+ 9922 1
+ 9926 5
= 10018 1
+ 9921 13
+ 9925 8
+ 5 9995
= 10021 10022
* 17 3577
+ 10024 8
+ 10024 1
+ 5 10026
= 10025 10027
all 10028
spec 34 9921 1291
spec 10029 1 10030
spec 10023 5 10031
+ 9921 8
+ 9925 18
= 10034 9995
refl 10033
law 10036
subst 10035 8 13 7791 10037
+ 9926 1
+ 9925 25
= 10039 10040
+ 10024 5
+ 10042 1
= 10043 10025
all 10044
spec 23 9921 1291
spec 10045 5 10046
spec 10041 1 10047
subst 10019 10033 10020 10038 10048
subst 10019 10020 9923 10032 10049
= 9557 13
= 9556 1
* 5 9572
* 17 9575
= 10054 1
+ 5 9921
spec 6909 9921 6910
* 5 9563
+ 1929 10058
* 17 3718
+ 7590 10060
= 10061 1
+ 5 10058
+ 17 10060
= 10064 25
= 10060 1
* 64 17
spec 8538 17 8539
* 59 17
* 69 112
= 10070 1084
refl 10069
law 10072
subst 10071 59 64 9651 10073
= 1 10070
spec 84 17 9661
subst 10075 10069 10058 10076 10073
subst 10066 10069 10067 10074 10077
subst 10066 10067 9921 10068 10078
refl 10063
law 10080
subst 10065 10058 9921 10079 10081
+ 1 10060
= 10061 10083
refl 10059
law 10085
subst 10084 1929 5 7613 10086
subst 10062 10063 10056 10082 10087
spec 7620 9563 7621
subst 10055 10059 10056 10088 10089
subst 10055 10056 9922 10057 10090
= 9556 70
refl 403
law 10093
subst 10092 402 9572 9796 10094
subst 10052 10053 9922 10091 10095
refl 404
law 10097
subst 10051 403 9922 10096 10098
subst 10016 10017 9923 10050 10099
refl 405
law 10101
subst 10015 404 9923 10100 10102
subst 9920 9924 9565 10014 10103
refl 406
law 10105
subst 9919 405 9565 10104 10106
subst 9560 9901 9838 9918 10107
subst 9560 9838 9566 9900 10108
subst 9560 9566 408 9837 10109
gen 10110
gen 10111
gen 10112
mp 412 9554 10113
intro 10114
* 4192 5
* 4826 1
s 10117
= 10116 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
= 58 364
imp 10126 89
all 10127
spec 5619 193 1291
spec 220 1 1291
mp 220 10129 10130
= 113 127
imp 10132 89
all 10133
imp 10134 89
imp 635 186
imp 5493 10136
spec 9207 17 9208
spec 10137 112 10138
+ 193 5
= 10140 17
spec 421 5 1291
+ 6 17
= 10143 1
+ 51 13
+ 168 5
= 1 10146
= 10146 1
+ 51 17
+ 10149 5
= 10150 1
+ 51 18
= 10152 216
refl 1911
law 10154
subst 10153 8 13 7791 10155
+ 10149 1
+ 51 25
= 10157 10158
spec 1913 5 1914
spec 10159 1 10160
subst 10151 1911 10145 10156 10161
= 10146 13
= 168 1
spec 6909 51 6910
+ 17 51
= 1 10166
= 10166 1
+ 17 0
s 10169
= 10170 193
add0 5
law 10172
refl 2000
law 10174
subst 10171 1999 5 10173 10175
addS 5 0
law 10177
subst 10168 2000 6 10176 10178
refl 1995
law 10180
subst 10167 1995 6 10179 10181
subst 10164 1995 1906 10165 10182
refl 7
law 10184
subst 10163 6 1906 10183 10185
subst 10148 1910 10145 10162 10186
subst 10147 7 10145 10187 10185
+ 216 5
spec 1912 5 1915
= 10143 42
refl 10140
law 10192
subst 10191 193 216 2013 10193
subst 10144 10189 10145 10190 10194
subst 10144 10145 7 10188 10195
subst 10144 7 17 1291 10196
mp 10141 10142 10197
intro 10198
mp 423 10139 10199
mp 10135 10200 1291
mp 6931 10131 10201
* 5773 5
s 9477
= 10203 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
* 4192 1
* 4191 4191
* 4191 10213
s 10214
= 10212 10215
imp 10216 89
all 10217
= 216 4191
imp 10219 89
all 10220
imp 10221 89
spec 346 380 1291
= 216 568
imp 10224 89
all 10225
imp 10226 89
imp 229 10227
imp 7109 10228
spec 236 168 1291
spec 10229 364 10230
mp 7105 10231 7140
mp 5666 10232 1291
mp 10222 10223 10233
* 563 690
s 10235
* 10236 5
s 9462
= 10237 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
* 561 5772
* 2243 10246
+ 10247 5
* 5773 10248
= 10249 10204
imp 10250 89
all 10251
imp 10252 89
* 283 5
* 283 4191
* 10254 10255
+ 10256 1
spec 10243 10257 1291
* 4192 10257
* 4826 10256
s 10260
= 10259 10261
spec 10251 10256 1291
= 10249 1
* 4192 10256
+ 10265 10212
* 5773 10247
+ 10267 10203
= 10268 1
+ 10265 10215
* 5772 5772
* 5772 10271
s 10272
+ 10267 10273
= 10274 1
* 513 10256
s 10276
+ 10265 10277
* 4764 10247
s 10279
+ 10267 10280
= 10281 1
+ 4192 513
* 10283 10256
s 10284
+ 5773 4764
* 10286 10247
s 10287
* 1 10247
s 10289
= 10288 10290
= 1 4855
= 4855 1
+ 283 168
* 10294 512
s 10295
+ 561 283
* 10297 519
s 10298
= 10299 1
+ 4191 513
s 10301
= 1 10286
+ 5773 1
+ 5772 1
s 10305
= 10304 10306
spec 11 4191 1291
spec 10307 513 10308
refl 10283
law 10310
subst 10303 10283 10302 10309 10311
= 10299 193
* 10297 1
+ 571 288
= 10314 10315
+ 563 5
* 10317 1
+ 6371 59
= 10318 10319
all 10320
spec 80 283 1291
spec 10321 168 10322
spec 10316 512 10323
refl 10296
law 10325
subst 10313 10295 10301 10324 10326
subst 10300 10302 10283 10312 10327
s 2767
= 4855 10329
+ 283 17
s 10331
= 1 10297
addS 283 17
law 10334
refl 10294
law 10336
subst 10333 10294 10332 10335 10337
= 563 193
+ 561 112
= 1 10340
refl 10331
law 10342
subst 10341 10331 127 1291 10343
refl 561
law 10345
subst 10339 127 10331 10344 10346
subst 7754 10332 10294 10338 10347
refl 4826
law 10349
subst 10330 561 10294 10348 10350
subst 10293 10296 10283 10328 10351
subst 10292 4826 10283 10352 10350
refl 10285
law 10354
subst 10291 10283 4826 10353 10355
+ 10265 10276
s 10357
+ 10267 10279
s 10359
= 10360 193
= 1 10287
* 10286 1
* 5773 1
* 4764 1
+ 10364 10365
= 10363 10366
+ 10236 5
* 10368 1
* 10236 1
+ 10370 59
= 10369 10371
all 10372
spec 80 4192 1291
spec 10373 513 10374
spec 10367 10256 10375
refl 10284
law 10377
subst 10362 10284 10357 10376 10378
refl 10358
law 10380
subst 10361 10357 10284 10379 10381
addS 10265 10276
law 10383
subst 10282 10358 10285 10382 10384
subst 10282 10285 10261 10356 10385
+ 10267 193
= 10274 10387
= 1 10279
= 10279 1
* 168 10254
* 512 10255
* 10391 10392
* 519 10246
* 1 10394
= 10395 10272
* 283 2243
= 1 10397
= 10397 1
* 168 5
* 283 10400
* 561 2229
= 10402 571
refl 10401
law 10404
subst 10403 10400 512 1291 10405
+ 9925 3718
+ 8236 10407
+ 5 10408
= 1 10402
= 10402 1
+ 5 8236
* 8377 10412
* 7730 8219
= 10414 1
+ 10412 10407
+ 8219 1
+ 17 9623
= 10417 10418
spec 7494 8236 7495
spec 10419 10407 10420
* 51 10412
* 112 10412
+ 10422 10423
* 51 8219
* 127 8219
+ 10425 10426
= 10427 1
+ 10412 10423
+ 8219 10426
= 10430 10417
= 10426 1
+ 3718 9925
+ 1 3943
= 9595 10434
spec 15 3718 1291
spec 10435 9925 10436
* 112 8236
+ 148 10438
* 127 8215
+ 146 10440
= 10441 1
+ 3718 10438
+ 3943 10440
= 10444 9595
= 10440 1
* 5 348
* 17 8209
= 10448 70
refl 10447
law 10450
subst 10449 348 8215 8630 10451
* 3718 17
* 3943 1
* 17 8086
= 10454 10455
spec 9659 112 9660
spec 10456 17 10457
* 148 17
* 146 112
= 10460 1084
refl 10459
law 10462
subst 10461 148 3718 8964 10463
= 1 10460
* 146 1
* 127 70
= 10466 10467
spec 8939 5 8940
spec 10468 17 10469
subst 10465 10459 10438 10470 10463
subst 10446 10459 10453 10464 10471
subst 10446 10453 10447 10458 10472
subst 10446 10447 9925 10452 10473
refl 10443
law 10475
subst 10445 10438 9925 10474 10476
+ 1 10440
= 10441 10478
refl 10439
law 10480
subst 10479 148 3718 8964 10481
subst 10442 10443 10433 10477 10482
* 127 25
+ 146 8086
= 10484 10485
* 364 8
+ 8088 7746
= 10487 10488
all 10489
spec 74 112 1291
spec 10490 5 10491
spec 10486 8236 10492
subst 10432 10439 10433 10483 10493
subst 10432 10433 10407 10437 10494
refl 10429
law 10496
subst 10431 10423 10407 10495 10497
+ 1 10426
= 10427 10499
= 10425 1
* 51 8236
+ 760 10502
+ 3052 9010
= 10504 1
+ 5 10502
+ 17 9010
= 10507 25
spec 56 8236 1291
refl 10506
law 10510
subst 10508 10502 8236 10509 10511
+ 1 9010
= 10504 10513
refl 10503
law 10515
subst 10514 760 5 9024 10516
subst 10505 10506 10412 10512 10517
spec 9031 8236 9032
subst 10501 10503 10412 10518 10519
refl 10424
law 10521
subst 10500 10422 10412 10520 10522
subst 10428 10429 10416 10498 10523
spec 9126 10412 9127
subst 10415 10424 10416 10524 10525
subst 10415 10416 10409 10421 10526
* 8377 10400
* 7730 2229
= 10529 9124
= 2229 1
* 10149 5
* 8377 17
= 10533 1
+ 760 69
+ 3052 348
= 10536 1
+ 5 69
+ 17 348
= 10539 25
refl 10538
law 10541
subst 10540 69 8236 9826 10542
= 10536 9950
refl 10535
law 10545
subst 10544 760 5 9024 10546
subst 10537 10538 10412 10543 10547
= 9105 9108
spec 1982 17 1983
spec 10549 5 10550
subst 10534 10535 10412 10548 10551
= 2229 9563
= 283 1
spec 5308 51 5309
= 1 8584
= 8584 1
= 8589 193
add0 17
law 10559
refl 10170
law 10561
subst 10558 10169 17 10560 10562
addS 17 0
law 10564
subst 10557 10170 168 10563 10565
refl 10166
law 10567
subst 10556 10166 168 10566 10568
subst 10554 10166 10149 10555 10569
refl 10400
law 10571
subst 10553 168 10149 10570 10572
subst 10531 10532 10412 10552 10573
refl 10528
law 10575
subst 10530 10400 10412 10574 10576
* 1 2229
= 10402 10578
subst 10579 283 8377 8602 10405
subst 10411 10528 10413 10577 10580
subst 10411 10413 10409 10527 10581
subst 10410 10401 10409 10582 10405
+ 5 3718
* 10149 10584
+ 17 3943
* 8377 10586
= 10587 1
+ 8236 9925
+ 10584 10589
+ 8215 10024
+ 10586 10591
= 10592 1
+ 3718 10589
+ 5 10594
+ 3943 10591
+ 17 10596
= 10597 25
= 10596 1
+ 8236 10433
+ 3943 10024
+ 8215 10601
= 10602 9623
refl 10600
law 10604
subst 10603 10433 10407 10437 10605
+ 3943 9623
+ 8215 9595
= 10607 10608
+ 818 8
+ 818 1
+ 5 10611
= 10610 10612
all 10613
spec 34 3718 1291
spec 10614 8236 10615
spec 10609 9925 10616
subst 10599 10600 10408 10606 10617
refl 10595
law 10619
subst 10598 10594 10408 10618 10620
+ 10586 1
+ 17 9595
= 10622 10623
spec 7494 3718 7495
spec 10624 10589 10625
subst 10593 10595 10409 10621 10626
* 51 10584
* 17 10584
+ 10628 10629
* 51 10586
* 112 10586
+ 10631 10632
= 10633 1
+ 10584 10629
+ 10586 10632
= 10636 10622
= 10632 1
+ 69 10060
* 112 3943
+ 348 10640
= 10641 1
+ 8236 10060
+ 8215 10640
= 10644 9623
= 10640 1
* 8236 112
spec 9697 112 9698
* 348 127
= 10649 2454
refl 10070
law 10651
subst 10650 69 8236 9826 10652
= 1 10649
spec 9968 112 9969
subst 10654 10070 10060 10655 10652
subst 10646 10070 10647 10653 10656
subst 10646 10647 9925 10648 10657
refl 10643
law 10659
subst 10645 10060 9925 10658 10660
+ 1 10640
= 10641 10662
refl 10639
law 10664
subst 10663 69 8236 9826 10665
subst 10642 10643 10589 10661 10666
* 112 25
+ 348 238
= 10668 10669
spec 8435 5 8436
spec 10670 3718 10671
subst 10638 10639 10589 10667 10672
refl 10635
law 10674
subst 10637 10629 10589 10673 10675
+ 1 10632
= 10633 10677
= 10631 1
+ 760 9733
* 51 3943
+ 3052 10681
= 10682 1
+ 5 9733
+ 17 10681
= 10685 25
spec 56 3718 1291
refl 10684
law 10688
subst 10686 9733 3718 10687 10689
+ 1 10681
= 10682 10691
refl 10680
law 10693
subst 10692 760 5 9024 10694
subst 10683 10684 10584 10690 10695
spec 9031 3718 9032
subst 10679 10680 10584 10696 10697
refl 10630
law 10699
subst 10678 10628 10584 10698 10700
subst 10634 10635 10590 10676 10701
spec 10549 10584 10550
subst 10588 10630 10590 10702 10703
subst 10588 10590 10409 10627 10704
* 10149 10254
* 8377 2243
= 10707 9105
= 2243 1
* 8377 5
* 7730 17
= 10711 1
+ 760 148
+ 3052 146
= 10714 1
+ 5 148
+ 17 146
= 10717 25
refl 10716
law 10719
subst 10718 148 3718 8964 10720
+ 1 146
= 10714 10722
refl 10713
law 10724
subst 10723 760 5 9024 10725
subst 10715 10716 10584 10721 10726
spec 9126 5 9127
subst 10712 10713 10584 10727 10728
= 2243 9563
refl 10254
law 10731
subst 10730 283 8377 8602 10732
subst 10709 10710 10584 10729 10733
refl 10706
law 10735
subst 10708 10254 10584 10734 10736
* 1 2243
= 10397 10738
refl 10391
law 10740
subst 10739 168 10149 10570 10741
subst 10399 10706 10585 10737 10742
subst 10399 10585 10409 10705 10743
subst 10399 10409 10401 10583 10744
subst 10399 10401 4191 10406 10745
subst 10398 10391 4191 10746 10741
* 5772 1
= 10748 10272
= 1 10394
= 10394 1
* 512 283
* 10752 4191
* 519 561
* 10754 5772
* 1 5772
= 10755 10756
* 519 1
= 10758 2767
spec 66 512 1291
spec 10759 283 10760
refl 10753
law 10762
subst 10757 10752 4191 10761 10763
= 1 10755
* 10754 1
* 519 571
= 10766 10767
* 690 5
* 10769 1
* 690 59
= 10770 10771
all 10772
spec 86 512 1291
spec 10773 283 10774
spec 10768 4191 10775
subst 10765 10753 10392 10776 10763
subst 10751 10753 10213 10764 10777
refl 10392
law 10779
subst 10750 10392 10213 10778 10780
refl 10214
law 10782
subst 10749 10213 10392 10781 10783
subst 10396 4191 10391 10747 10784
* 2243 1
* 4764 10786
* 10397 10758
= 10787 10788
* 4810 59
* 690 1
* 568 10791
= 10790 10792
all 10793
* 2966 59
* 1057 70
= 10795 10796
all 10797
all 10798
spec 354 168 1291
spec 10799 512 10800
spec 10794 10254 10801
spec 10789 10255 10802
subst 10390 10393 10214 10785 10803
refl 10276
law 10805
subst 10389 10276 10214 10804 10806
refl 10270
law 10808
subst 10388 10214 10276 10807 10809
subst 10275 10278 10261 10386 10810
+ 10267 1
= 10268 10812
refl 10266
law 10814
subst 10813 10212 10215 1291 10815
subst 10269 10270 10261 10811 10816
+ 10247 1
* 5773 10818
+ 10267 10364
= 10819 10820
* 10236 8
+ 10237 10370
= 10822 10823
all 10824
spec 74 4192 1291
spec 10825 10256 10826
spec 10821 1 10827
subst 10264 10266 10261 10817 10828
mp 10262 10263 10829
intro 10830
mp 10253 10258 10831
intro 10832
mp 10245 1291 10833
intro 10834
gen 10835
mp 10218 10234 10836
intro 10837
dne 10838
mp 10211 1291 10839
intro 10840
gen 10841
mp 10128 10202 10842
intro 10843
dne 10844
mp 10125 1291 10845
intro 10846
gen 10847
mp 378 1291 10848
intro 10849
dne 10850
intro 10851
intro 10852
intro 10853
intro 10854
gen 10855
gen 10856
gen 10857
gen 10858
mp 401 10115 10859
intro 10860
* 8209 69
= 10862 1
* 112 83
* 112 69
* 127 10865
= 10866 1
* 112 8537
* 146 148
= 1 10869
spec 10468 70 10469
refl 350
law 10872
subst 10870 350 10868 10871 10873
= 10866 8086
= 10865 1
* 17 148
= 1 10877
= 10877 1
= 10877 70
refl 8537
law 10881
subst 10880 70 9563 9683 10882
subst 10879 10058 9921 10079 10883
subst 10878 8537 9921 10884 10882
* 17 64
= 10438 1
* 1 69
= 10447 59
refl 10888
law 10890
subst 10889 69 8236 9826 10891
* 9563 5
spec 9675 5 9676
* 70 5
= 10459 9563
refl 10895
law 10897
subst 10896 70 9563 9683 10898
= 1 10459
spec 9658 5 9688
subst 10900 10895 10886 10901 10898
subst 10887 10895 10893 10899 10902
subst 10887 10893 10888 10894 10903
subst 10887 10888 9921 10892 10904
= 10865 238
refl 83
law 10907
subst 10906 59 64 9651 10908
subst 10876 10886 9921 10905 10909
subst 10876 9921 8537 10885 10910
refl 10864
law 10912
subst 10875 83 8537 10911 10913
subst 10867 10868 350 10874 10914
spec 8938 59 8941
subst 10863 10864 350 10915 10916
gen 10917
gen 10918
gen 10919
gen 10920
mp 355 10861 10921
intro 10922
spec 337 1 1291
mp 229 10924 1291
* 168 1
* 17 1130
s 10927
= 10926 10928
imp 10929 89
all 10930
imp 10931 89
s 59
* 6 10933
= 10934 341
spec 10930 10933 1291
s 64
* 193 10937
* 1 1308
s 10939
= 10938 10940
subst 1280 5 193 1291 4456
* 6 5
s 10943
* 1648 10944
= 10945 1
+ 1308 10939
+ 1308 10947
+ 1308 10948
+ 1 10949
+ 1 10950
+ 1 10951
+ 51 10952
+ 51 10953
* 193 1671
s 10955
* 6 1141
s 10957
= 1 10958
= 10958 1
+ 10953 51
+ 339 340
+ 339 10962
+ 339 10963
+ 5 10964
+ 5 10965
+ 5 10966
+ 51 10967
+ 10968 51
= 10969 1
+ 10952 51
+ 51 10971
+ 10967 51
+ 51 10973
= 10974 216
= 10973 1
+ 51 10951
+ 1 10977
spec 9061 10951 9063
+ 10951 51
+ 1 10980
+ 10966 51
+ 5 10982
= 10983 8
= 10982 1
+ 51 10950
+ 1 10986
spec 9061 10950 9063
+ 10950 51
+ 1 10989
+ 10965 51
+ 5 10991
= 10992 8
= 10991 1
+ 51 10949
+ 1 10995
spec 9061 10949 9063
+ 10949 51
+ 1 10998
+ 10964 51
+ 5 11000
= 11001 8
= 11000 1
+ 51 10948
+ 1308 11004
+ 339 216
= 11006 2062
spec 2053 51 2054
spec 11007 10948 11008
+ 10948 51
+ 1308 11010
+ 10963 51
+ 339 11012
= 11013 1136
= 11012 1
+ 51 10947
+ 1308 11016
spec 11007 10947 11008
+ 10947 51
+ 1308 11019
+ 10962 51
+ 339 11021
= 11022 1136
= 11021 1
+ 51 10939
+ 1308 11025
spec 11007 10939 11008
+ 10939 51
+ 1308 11028
+ 340 51
+ 339 11030
= 11031 1136
+ 340 1
+ 1 340
= 11033 11034
spec 15 10939 1291
spec 11035 51 11036
refl 11029
law 11038
subst 11032 11028 11025 11037 11039
+ 10962 1
+ 339 11033
= 11041 11042
+ 1130 5
+ 11044 1
= 11045 2050
all 11046
spec 23 1308 1291
spec 11047 10939 11048
spec 11043 51 11049
subst 11024 11029 11026 11040 11050
subst 11024 11026 11016 11027 11051
refl 11020
law 11053
subst 11023 11019 11016 11052 11054
+ 10963 1
+ 339 11041
= 11056 11057
spec 11047 10947 11048
spec 11058 51 11059
subst 11015 11020 11017 11055 11060
subst 11015 11017 11004 11018 11061
refl 11011
law 11063
subst 11014 11010 11004 11062 11064
+ 10964 1
+ 339 11056
= 11066 11067
spec 11047 10948 11048
spec 11068 51 11069
subst 11003 11011 11005 11065 11070
subst 11003 11005 10995 11009 11071
refl 10999
law 11073
subst 11002 10998 10995 11072 11074
+ 10965 1
+ 5 11066
= 11076 11077
spec 22 10949 7537
spec 11078 51 11079
subst 10994 10999 10996 11075 11080
subst 10994 10996 10986 10997 11081
refl 10990
law 11083
subst 10993 10989 10986 11082 11084
+ 10966 1
+ 5 11076
= 11086 11087
spec 22 10950 7537
spec 11088 51 11089
subst 10985 10990 10987 11085 11090
subst 10985 10987 10977 10988 11091
refl 10981
law 11093
subst 10984 10980 10977 11092 11094
+ 10967 1
+ 5 11086
= 11096 11097
spec 22 10951 7537
spec 11098 51 11099
subst 10976 10981 10978 11095 11100
subst 10976 10978 10953 10979 11101
refl 10972
law 11103
subst 10975 10971 10953 11102 11104
+ 10968 1
+ 51 11096
= 11106 11107
spec 1913 10952 1914
spec 11108 51 11109
subst 10970 10972 10954 11105 11110
s 10953
= 1 10969
+ 10953 0
s 11114
+ 10968 0
s 11116
= 11117 193
add0 10953
law 11119
refl 11115
law 11121
subst 11118 11114 10953 11120 11122
addS 10953 0
law 11124
subst 10970 11115 11112 11123 11125
refl 10961
law 11127
subst 11113 10961 11112 11126 11128
= 10958 193
= 10957 1
* 216 1903
+ 5 339
+ 5 11133
+ 51 11134
* 1906 11135
= 11136 1
+ 1 10948
+ 1903 11138
+ 5 10963
+ 11135 11140
= 11141 1
+ 1902 11138
+ 51 11143
+ 11134 11140
+ 51 11145
= 11146 216
= 11145 1
+ 1901 11138
+ 1 11149
+ 11133 11140
+ 5 11151
= 11152 8
= 11151 1
+ 1308 11138
+ 1 11155
+ 339 11140
+ 5 11157
= 11158 8
spec 2049 10948 2055
refl 11156
law 11161
subst 11159 11155 10950 11160 11162
+ 11133 1
= 11164 2048
spec 22 1308 7537
spec 11165 11138 11166
subst 11154 11156 10951 11163 11167
refl 11150
law 11169
subst 11153 11149 10951 11168 11170
+ 11134 1
+ 5 11164
= 11172 11173
spec 22 1901 7537
spec 11174 11138 11175
subst 11148 11150 10952 11171 11176
refl 11144
law 11178
subst 11147 11143 10952 11177 11179
+ 11135 1
+ 51 11172
= 11181 11182
spec 1913 1902 1914
spec 11183 11138 11184
subst 11142 11144 10953 11180 11185
* 51 1903
* 1 1903
+ 11187 11188
* 51 11135
* 5 11135
+ 11190 11191
= 11192 1
+ 1903 11188
+ 11135 11191
= 11195 11181
= 11191 1
* 1 1902
+ 52 11198
* 5 11134
+ 1929 11200
= 11201 1
+ 1 11198
+ 5 11200
= 11204 8
= 11200 1
* 1 1901
+ 1308 11207
* 5 11133
+ 339 11209
= 11210 1136
* 5 8
+ 339 59
= 11212 11213
spec 73 1 1940
spec 11214 1308 11215
refl 11208
law 11217
subst 11211 11207 10947 11216 11218
spec 11214 1901 11215
subst 11206 11208 10948 11219 11220
refl 11203
law 11222
subst 11205 11198 10948 11221 11223
+ 1 11200
= 11201 11225
refl 11199
law 11227
subst 11226 52 1 1933 11228
subst 11202 11203 11138 11224 11229
spec 1939 1902 1941
subst 11197 11199 11138 11230 11231
refl 11194
law 11233
subst 11196 11188 11138 11232 11234
+ 1 11191
= 11192 11236
= 11190 1
* 51 1902
+ 1211 11239
* 51 11134
+ 1211 11241
= 11242 1
+ 51 11239
+ 51 11241
= 11245 216
= 11241 1
* 51 1901
+ 55 11248
* 51 11133
+ 760 11250
= 11251 1
+ 1 11248
+ 5 11250
= 11254 8
= 11250 1
* 51 1308
+ 55 11257
* 51 339
+ 760 11259
= 11260 1
+ 1 11257
+ 5 11259
= 11263 8
spec 56 1308 1291
refl 11262
law 11266
subst 11264 11257 1308 11265 11267
+ 1 11259
= 11260 11269
refl 11258
law 11271
subst 11270 55 1 1956 11272
subst 11261 11262 1901 11268 11273
spec 1970 1 1971
spec 1969 1308 11275
subst 11256 11258 1901 11274 11276
refl 11253
law 11278
subst 11255 11248 1901 11277 11279
+ 1 11250
= 11251 11281
refl 11249
law 11283
subst 11282 55 1 1956 11284
subst 11252 11253 1902 11280 11285
spec 1969 1901 11275
subst 11247 11249 1902 11286 11287
refl 11244
law 11289
subst 11246 11239 1902 11288 11290
+ 1 11241
= 11242 11292
refl 11240
law 11294
subst 11293 1211 51 1780 11295
subst 11243 11244 1903 11291 11296
spec 1966 1902 1972
subst 11238 11240 1903 11297 11298
refl 11189
law 11300
subst 11237 11187 1903 11299 11301
subst 11193 11194 11139 11235 11302
spec 1981 1903 1984
subst 11137 11189 11139 11303 11304
subst 11137 11139 10953 11186 11305
* 216 1671
* 1906 1141
= 11308 1979
refl 11307
law 11310
subst 11309 1671 1903 2023 11311
* 1 1141
= 10957 11313
refl 10955
law 11315
subst 11314 193 216 2013 11316
subst 11131 11307 11132 11312 11317
subst 11131 11132 10953 11306 11318
refl 10956
law 11320
subst 11130 10955 10953 11319 11321
subst 10960 11112 10961 11129 11322
subst 10960 10961 10954 11111 11323
subst 10959 10956 10954 11324 11321
+ 51 216
+ 51 1901
* 11326 11327
+ 51 1906
+ 51 11133
* 11329 11330
= 11331 1
+ 1 11138
+ 51 11333
+ 11327 11334
+ 5 11140
+ 51 11336
+ 11330 11337
= 11338 1
+ 1901 11334
+ 51 11340
+ 11133 11337
+ 51 11342
= 11343 216
= 11342 1
+ 1308 11334
+ 1 11346
+ 339 11337
+ 5 11348
= 11349 8
= 11348 1
+ 1308 11333
+ 51 11352
+ 339 11336
+ 51 11354
= 11355 216
= 11354 1
spec 2049 11138 2055
subst 11357 11156 10951 11163 11358
refl 11353
law 11360
subst 11356 11352 10951 11359 11361
spec 11007 11333 11008
subst 11351 11353 10977 11362 11363
refl 11347
law 11365
subst 11350 11346 10977 11364 11366
spec 11165 11334 11166
subst 11345 11347 10978 11367 11368
subst 11345 10978 10953 10979 11369
refl 11341
law 11371
subst 11344 11340 10953 11370 11372
+ 11330 1
+ 51 11164
= 11374 11375
spec 1913 1901 1914
spec 11376 11334 11377
subst 11339 11341 10954 11373 11378
* 51 11327
* 216 11327
+ 11380 11381
* 51 11330
* 1906 11330
+ 11383 11384
= 11385 1
+ 11327 11381
+ 11330 11384
= 11388 11374
= 11384 1
+ 1 10947
+ 11327 11391
+ 5 10962
+ 11330 11393
= 11394 1
+ 1901 11391
+ 51 11396
+ 11133 11393
+ 51 11398
= 11399 216
= 11398 1
+ 1308 11391
+ 1 11402
+ 339 11393
+ 5 11404
= 11405 8
spec 2049 10947 2055
refl 11403
law 11408
subst 11406 11402 11138 11407 11409
spec 11165 11391 11166
subst 11401 11403 11333 11410 11411
refl 11397
law 11413
subst 11400 11396 11333 11412 11414
spec 11376 11391 11377
subst 11395 11397 11334 11415 11416
* 1 11327
+ 11380 11418
* 5 11330
+ 11383 11420
= 11421 1
+ 11327 11418
+ 11330 11420
= 11424 11374
= 11420 1
+ 52 11207
+ 1929 11209
= 11428 1
+ 1 11207
+ 5 11209
= 11431 8
refl 11430
law 11433
subst 11432 11207 10947 11216 11434
+ 1 11209
= 11428 11436
refl 11427
law 11438
subst 11437 52 1 1933 11439
subst 11429 11430 11391 11435 11440
spec 1939 1901 1941
subst 11426 11427 11391 11441 11442
refl 11423
law 11444
subst 11425 11418 11391 11443 11445
+ 1 11420
= 11421 11447
= 11383 1
+ 1211 11248
+ 1211 11250
= 11451 1
+ 51 11248
+ 51 11250
= 11454 216
refl 11453
law 11456
subst 11455 11248 1901 11277 11457
= 11451 11281
refl 11450
law 11460
subst 11459 1211 51 1780 11461
subst 11452 11453 11327 11458 11462
spec 1966 1901 1972
subst 11449 11450 11327 11463 11464
refl 11419
law 11466
subst 11448 11380 11327 11465 11467
subst 11422 11423 11392 11446 11468
spec 1981 11327 1984
subst 11390 11419 11392 11469 11470
subst 11390 11392 11334 11417 11471
refl 11387
law 11473
subst 11389 11381 11334 11472 11474
+ 1 11384
= 11385 11476
refl 11382
law 11478
subst 11477 11380 11327 11465 11479
subst 11386 11387 11335 11475 11480
* 11329 1
+ 55 1979
= 11482 11483
spec 1982 216 1983
spec 11484 11327 11485
subst 11332 11382 11335 11481 11486
subst 11332 11335 10954 11379 11487
* 193 1
s 11489
* 11326 11490
* 11329 10944
= 11492 11482
= 10944 1
+ 1901 51
+ 11133 51
= 11496 1
+ 1 2025
spec 9061 1308 9063
+ 1 2070
+ 5 2072
= 11501 8
refl 11500
law 11503
subst 11502 2070 2025 2071 11504
spec 11165 51 11166
subst 11497 11500 11498 11505 11506
subst 11497 11498 11327 11499 11507
s 1901
= 1 11496
+ 1901 0
s 11511
+ 11133 0
s 11513
= 11514 193
add0 1901
law 11516
refl 11512
law 11518
subst 11515 11511 1901 11517 11519
addS 1901 0
law 11521
subst 11497 11512 11509 11520 11522
refl 11495
law 11524
subst 11510 11495 11509 11523 11525
= 10944 193
= 10943 1
* 216 1
* 1906 5
= 11530 1
+ 55 1308
+ 760 339
= 11533 1931
refl 11532
law 11535
subst 11534 55 1 1956 11536
spec 1981 1 1984
subst 11531 11532 1901 11537 11538
= 10943 64
refl 11489
law 11541
subst 11540 193 216 2013 11542
subst 11528 11529 1901 11539 11543
refl 11490
law 11545
subst 11527 11489 1901 11544 11546
subst 11494 11509 11495 11526 11547
subst 11494 11495 11327 11508 11548
refl 11491
law 11550
subst 11493 11490 11327 11549 11551
* 1 10944
= 10945 11553
s 193
= 1648 1
+ 216 51
+ 1906 51
= 11558 1
+ 51 1992
+ 51 1995
= 11561 216
refl 11560
law 11563
subst 11562 1992 216 1994 11564
spec 1912 51 1915
subst 11559 11560 11326 11565 11566
s 216
= 1 11558
+ 216 0
s 11570
+ 1906 0
s 11572
= 11573 193
add0 216
law 11575
refl 11571
law 11577
subst 11574 11570 216 11576 11578
addS 216 0
law 11580
subst 11559 11571 11568 11579 11581
refl 11557
law 11583
subst 11569 11557 11568 11582 11584
= 1648 193
refl 11555
law 11587
subst 11586 193 216 2013 11588
subst 11556 11568 11557 11585 11589
subst 11556 11557 11326 11567 11590
* 11555 11490
refl 11592
law 11593
subst 11554 11555 11326 11591 11594
subst 10946 11491 11328 11552 11595
subst 10946 11328 10954 11488 11596
subst 10946 10954 10956 11325 11597
subst 10941 193 5 10942 11598
mp 10935 10936 11599
intro 11600
mp 10932 1291 11601
intro 11602
gen 11603
mp 196 10925 11604
intro 11605
dne 11606
intro 11607
gen 11608
mp 347 10923 11609
intro 11610
spec 198 1 1291
= 0 1
imp 11613 89
imp 229 11614
spec 189 0 1291
spec 11615 1 11616
mp 229 11617 1291
subst 1195 1 0 1291 1525
mp 11613 11618 11619
intro 11620
mp 192 11612 11621
intro 11622
gen 11623
mp 338 11611 11624
intro 11625
imp 316 89
all 11627
= 6162 17
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 616 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
* 193 5
spec 300 11639 1291
spec 11638 17 11640
imp 624 89
all 11642
imp 11643 89
spec 11642 1 1291
imp 6169 624
* 381 1
+ 11647 5
= 11648 512
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 3908 11653
imp 11654 89
imp 11655 3917
all 11656
= 309 519
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 307 11662
imp 11663 89
= 519 318
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 307 11669
imp 11670 89
imp 11664 11671
all 11672
all 11673
spec 329 112 1291
spec 11674 17 11675
spec 11657 5 11676
spec 11646 1 11677
mp 316 11678 1291
mp 325 11645 11679
intro 11680
mp 11644 1291 11681
intro 11682
gen 11683
mp 11628 11641 11684
intro 11685
dne 11686
gen 11687
gen 11688
gen 11689
mp 336 11626 11690
intro 11691
mp 315 1291 6308
intro 11693
dne 11694
mp 307 1291 11695
mp 313 1291 1291
intro 11697
intro 11698
mp 315 1291 11699
intro 11700
dne 11701
spec 464 1 1291
= 364 1
= 1 6321
subst 11705 309 127 1291 6332
subst 11704 309 318 6333 11706
mp 319 11703 11707
intro 11708
mp 466 1291 11709
intro 11710
gen 11711
mp 312 11702 11712
intro 11713
dne 11714
mp 322 11696 11715
intro 11716
intro 11717
gen 11718
gen 11719
gen 11720
gen 11721
mp 330 11692 11722
intro 11723
= 289 168
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 287 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 299 11734
all 11735
= 7 168
imp 11737 89
all 11738
imp 11739 89
+ 10926 5
= 11741 0
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11740 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
ind 299
+ 58 0
= 11753 0
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 220 11758
imp 11759 89
spec 11749 0 1291
mp 220 1291 10130
* 193 0
+ 11763 0
= 11764 0
spec 11755 0 1291
* 6 0
+ 11767 0
= 11768 1
mul0 193
law 11770
add0 11763
law 11772
subst 11769 11763 0 11771 11773
mp 11765 11766 11774
intro 11775
mp 11757 11762 11776
intro 11777
mp 11760 11761 11778
intro 11779
mp 11751 11752 11780
+ 571 5
= 11782 283
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 9230 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
mp 293 1291 1291
intro 11793
intro 11794
mp 295 1291 11795
intro 11796
dne 11797
+ 6371 5
= 11799 561
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 9321 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 6 283
imp 11810 89
= 1581 561
imp 11812 89
all 11813
imp 11814 89
+ 571 168
= 11816 283
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
spec 11807 6 1291
imp 10164 89
imp 11825 1684
imp 3164 11826
spec 210 6 1291
spec 11827 283 11828
mp 5514 11829 1291
mp 11811 11830 1291
mp 11815 1291 11831
+ 288 6
= 11833 168
spec 11818 1 1291
+ 568 168
= 11836 1
s 289
s 6354
= 11839 193
refl 11838
law 11841
subst 11840 289 17 1291 11842
addS 288 5
law 11844
subst 11837 11838 168 11843 11845
mp 11834 11835 11846
intro 11847
mp 11820 11832 11848
intro 11849
mp 11823 11824 11850
intro 11851
mp 11809 1291 11852
intro 11853
+ 571 0
= 11855 283
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 7109 11860
imp 11861 89
spec 11807 0 1291
spec 220 112 1291
mp 7109 1291 11864
* 283 193
+ 11866 0
= 11867 168
spec 11857 193 1291
+ 6790 0
= 11870 1
+ 288 283
= 6635 1
+ 64 1
+ 64 168
= 11874 11875
= 1 561
= 1 168
refl 6
law 11879
subst 11878 6 283 1291 11880
refl 283
law 11882
subst 11877 283 6 11881 11883
+ 58 6
refl 11885
law 11886
subst 11876 6 283 11884 11887
subst 11873 11833 168 11846 11888
mulS 283 1
law 11890
add0 11866
law 11892
subst 11871 11866 11872 11891 11893
subst 11871 11872 168 11889 11894
mp 11868 11869 11895
intro 11896
mp 11859 11865 11897
intro 11898
mp 11862 11863 11899
intro 11900
mp 11809 1291 11901
intro 11902
mp 11811 11854 11903
intro 11904
dne 11905
mp 11809 1291 11906
intro 11907
gen 11908
mp 292 11798 11909
intro 11910
dne 11911
intro 11912
mp 295 1291 6525
intro 11914
dne 11915
mp 287 11913 11916
mp 11792 1291 11917
intro 11918
gen 11919
mp 298 1291 11920
intro 11921
dne 11922
intro 11923
gen 11924
mp 11736 11781 11925
gen 11926
mp 301 11724 11927
intro 11928
imp 1689 268
imp 229 11930
all 11931
imp 11932 272
imp 11933 89
imp 11934 89
imp 229 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 280 11940
all 11941
= 8 0
imp 11943 89
all 11944
imp 11945 89
imp 11946 268
imp 229 11947
all 11948
imp 11949 200
imp 11950 89
imp 11951 89
imp 229 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
ind 280
= 59 168
imp 11959 89
all 11960
imp 11961 89
imp 11946 11962
imp 229 11963
all 11964
imp 102 89
imp 11965 11966
imp 11967 89
imp 11968 89
imp 220 11969
imp 11970 89
spec 11955 193 1291
= 216 0
imp 11973 89
all 11974
imp 11975 89
spec 181 0 1291
imp 108 229
imp 225 11978
all 11979
spec 125 51 1291
spec 11980 1 11981
spec 11979 0 11982
mp 229 11983 1291
mp 11946 11984 1291
mp 11976 11977 11985
intro 11986
dne 11987
intro 11988
intro 11989
gen 11990
mp 11965 1291 11991
mp 102 11992 6144
intro 11993
mp 11968 11762 11994
intro 11995
mp 11971 11972 11996
intro 11997
mp 11957 11958 11998
= 8 561
imp 12000 89
all 12001
imp 12002 89
imp 12003 268
imp 229 12004
all 12005
imp 635 89
imp 12006 12007
imp 12008 89
imp 12009 89
imp 229 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
* 5 168
= 216 12016
imp 12017 89
all 12018
imp 12019 89
* 17 283
= 59 12021
imp 12022 89
all 12023
imp 12024 89
imp 1689 12025
imp 229 12026
all 12027
= 113 12016
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12028 12033
imp 12034 89
imp 12035 89
imp 12020 12036
imp 12037 89
spec 12013 2017 1291
= 216 168
imp 12040 89
all 12041
imp 12042 89
spec 236 1 1291
spec 235 6 12044
mp 229 12045 1291
spec 220 5 1291
mp 12043 12046 12047
mp 12020 1291 12048
imp 11878 89
= 70 112
imp 12051 89
all 12052
imp 12053 89
= 70 148
imp 12055 89
all 12056
imp 12057 89
imp 12054 12058
spec 249 1 1291
spec 248 5 12060
spec 12059 168 12061
imp 363 416
imp 229 12063
spec 12064 1 1291
mp 229 12065 1291
spec 251 17 9443
spec 209 168 6883
mp 1689 12068 1291
mp 12050 12069 1291
mp 287 12067 12070
mp 264 12066 12071
mp 268 12062 12072
mp 12025 1291 12073
intro 12074
= 64 12016
spec 12023 5 1291
= 9563 12021
subst 1195 1 168 1291 1525
* 1 283
= 288 12080
spec 66 168 1291
spec 12081 5 12082
subst 12078 168 1 12079 12083
mp 12076 12077 12084
intro 12085
mp 12025 1291 12086
intro 12087
mp 12050 12075 12088
intro 12089
dne 12090
intro 12091
intro 12092
gen 12093
mp 12028 1291 12094
= 8 12016
imp 12096 89
all 12097
imp 12098 89
spec 5300 1 5301
spec 7050 2017 12100
mp 121 12101 1291
spec 259 1 1291
spec 258 6 12103
mp 12043 12104 12047
mp 12099 12102 12105
mp 12032 12095 12106
intro 12107
mp 12035 12049 12108
intro 12109
mp 12038 12039 12110
intro 12111
intro 12112
mp 121 1291 1291
intro 12114
intro 12115
mp 273 1291 12116
intro 12117
dne 12118
mp 121 12113 12119
intro 12120
mp 271 1291 1291
intro 12122
intro 12123
mp 273 1291 12124
intro 12125
dne 12126
mp 271 12121 12127
intro 12128
mp 274 1291 1291
intro 12130
intro 12131
mp 276 1291 12132
intro 12133
dne 12134
mp 274 12129 12135
intro 12136
mp 276 1291 5471
intro 12138
dne 12139
mp 229 12137 12140
intro 12141
mp 277 12142 1291
mp 12015 1291 12143
intro 12144
gen 12145
mp 279 1291 12146
intro 12147
dne 12148
intro 12149
gen 12150
mp 11942 11999 12151
gen 12152
mp 282 11929 12153
intro 12154
+ 7590 1
= 12156 69
imp 12157 89
all 12158
imp 12159 89
= 25 7590
imp 12161 89
all 12162
imp 12163 89
= 113 8422
imp 12165 89
all 12166
imp 12167 89
+ 8422 1
= 12169 5
imp 12170 89
all 12171
imp 12172 89
imp 12173 121
imp 12168 12174
spec 7051 1929 7052
spec 12175 59 12176
= 5 1929
spec 6890 1929 6891
= 1 7590
refl 1929
law 12181
subst 12180 1929 5 7613 12182
mp 12178 12179 12183
mp 12164 12177 12184
= 12169 148
imp 12186 89
all 12187
imp 12188 89
imp 229 12189
imp 9252 12190
= 147 2231
imp 12192 89
all 12193
imp 12194 89
imp 108 12195
imp 7101 12196
all 12197
= 5025 112
imp 12199 89
all 12200
imp 12201 89
* 364 17
+ 12203 1
= 12204 148
imp 12205 89
all 12206
imp 12207 89
imp 108 12208
imp 12202 12209
all 12210
all 12211
spec 157 5 1291
spec 12212 5 12213
spec 12198 51 12214
spec 12191 1 12215
mp 5506 12216 5508
mp 229 12217 1291
mp 12160 12185 12218
intro 12219
gen 12220
gen 12221
mp 260 12155 12222
intro 12223
+ 10166 1
= 12225 1995
imp 12226 89
all 12227
imp 12228 89
= 8301 18
imp 12230 89
all 12231
imp 12232 89
imp 12233 7048
all 12234
spec 166 5 1291
spec 12235 1 12236
spec 164 51 12237
= 169 1995
imp 12239 89
all 12240
imp 12241 89
= 12225 168
imp 12243 89
all 12244
imp 12245 89
+ 8584 1
= 12247 283
imp 12248 89
all 12249
imp 12250 89
= 12247 5
imp 12252 89
all 12253
imp 12254 89
imp 3164 12255
imp 12251 12256
+ 7755 1
= 12258 17
imp 12259 89
all 12260
imp 12261 89
= 12258 5
imp 12263 89
all 12264
imp 12265 89
imp 108 12266
imp 12262 12267
all 12268
spec 125 1995 1291
spec 12269 6 12270
spec 12257 1992 12271
= 1995 6
imp 10168 12255
spec 110 1995 1291
spec 12274 6 12275
subst 11878 6 1906 10183 11880
subst 10168 1906 6 12277 10165
mp 12273 12276 12278
mp 12246 12272 12279
= 7 1995
imp 12281 89
all 12282
imp 12283 89
= 665 168
imp 12285 89
all 12286
imp 12287 89
imp 186 3164
imp 12288 12289
spec 3173 193 3174
spec 12290 1992 12291
mp 173 12292 1291
= 193 1992
imp 1991 186
spec 110 193 1291
spec 12295 1992 12296
subst 1996 1992 216 1994 2011
subst 1991 216 1992 12298 2013
mp 12294 12297 12299
mp 12284 12293 12300
mp 12242 12280 12301
mp 12229 12238 12302
intro 12303
gen 12304
gen 12305
mp 253 12224 12306
intro 12307
= 8086 348
imp 12309 89
all 12310
imp 12311 89
* 112 64
= 12313 69
spec 12310 64 1291
* 127 8236
= 12316 1
* 238 5
* 2231 17
= 12319 9563
refl 12318
law 12321
subst 12320 238 17 1291 12322
= 1 12319
spec 8939 1 8940
spec 8467 5 12325
subst 12324 12318 12313 12326 12322
subst 12317 12318 69 12323 12327
mp 12314 12315 12328
intro 12329
mp 12312 1291 12330
intro 12331
gen 12332
mp 241 1291 12333
intro 12334
dne 12335
intro 12336
gen 12337
gen 12338
gen 12339
mp 250 12308 12340
intro 12341
+ 1211 1
= 12343 69
imp 12344 89
all 12345
imp 12346 89
= 12343 5
imp 12348 89
all 12349
imp 12350 89
imp 12351 229
imp 1215 12352
spec 11980 1211 11981
spec 12353 59 12354
= 51 1211
= 51 1
imp 12357 229
spec 110 51 1291
spec 12358 1211 12359
mp 12356 12360 1783
mp 1215 12355 12361
= 12343 148
imp 12363 89
all 12364
imp 12365 89
imp 229 12366
imp 493 12367
= 7120 2231
imp 12369 89
all 12370
imp 12371 89
imp 108 12372
imp 359 12373
all 12374
spec 7135 5 7136
spec 12375 51 12376
spec 12368 1 12377
mp 225 12378 1291
mp 229 12379 1291
mp 12347 12362 12380
intro 12381
intro 12382
gen 12383
gen 12384
mp 237 12342 12385
intro 12386
imp 97 220
spec 175 0 1291
spec 12388 1 12389
mp 97 12390 9212
gen 12391
mp 221 12387 12392
intro 12393
spec 3173 1 3174
spec 9206 5 12395
spec 4421 1 4422
mp 108 12397 1291
mp 187 12398 1291
mp 186 12396 12399
mp 204 12400 1291
mp 3815 3816 12401
intro 12402
dne 12403
intro 12404
intro 12405
gen 12406
gen 12407
mp 215 12394 12408
intro 12409
mp 192 11612 1291
spec 2240 1 1291
+ 561 5
= 12413 1
= 1 133
refl 135
law 12416
subst 12415 135 17 1291 12417
subst 1303 17 135 12418 2792
= 12413 128
+ 51 5307
+ 112 193
+ 127 6
= 1 12423
= 12423 1
+ 112 216
+ 127 1906
= 12427 1
+ 51 113
+ 51 5109
= 12430 216
spec 7980 1 7981
refl 12429
law 12433
subst 12431 113 5307 12432 12434
+ 127 216
+ 51 128
= 12436 12437
spec 7992 51 7993
spec 12438 1 12439
subst 12428 12429 12421 12435 12440
= 12423 128
refl 12422
law 12443
subst 12442 193 216 2013 12444
subst 12425 12426 12421 12441 12445
subst 12424 12422 12421 12446 12444
+ 8377 1
+ 7730 5
= 12449 1
+ 7730 1
= 12451 12437
spec 1913 112 1914
spec 12452 1 12453
subst 12450 12429 12421 12435 12454
= 12413 13
refl 665
law 12457
subst 12456 283 8377 8602 12458
subst 12414 12448 12421 12455 12459
subst 12414 12421 12422 12447 12460
subst 12420 193 5 10942 12461
subst 12414 135 17 12419 12462
mp 9201 12412 12463
intro 12464
mp 2242 1291 12465
intro 12466
gen 12467
mp 196 12411 12468
intro 12469
dne 12470
mp 9204 1291 12471
intro 12472
= 112 113
= 1 8588
refl 10169
law 12476
subst 12475 10169 17 10560 12477
subst 12474 0 1 11619 12478
subst 3456 25 5 1291 12479
mp 37 1291 12480
intro 12481
dne 12482
mp 9204 1291 12483
intro 12484
mp 192 12473 12485
intro 12486
dne 12487
mp 9204 1291 12488
intro 12489
gen 12490
mp 107 1291 12491
intro 12492
dne 12493
intro 12494
intro 12495
gen 12496
gen 12497
mp 211 12410 12498
intro 12499
= 8 168
imp 12501 89
all 12502
imp 12503 89
imp 1126 12504
all 12505
imp 206 12506
all 12507
imp 97 89
imp 12509 11946
all 12510
ind 206
mp 97 1291 9212
intro 12513
dne 12514
intro 12515
gen 12516
mp 12511 12512 12517
= 25 283
imp 12519 89
all 12520
imp 12521 89
spec 175 1 1291
spec 174 17 12523
imp 12007 363
spec 12525 1 1291
= 562 6
imp 12527 89
all 12528
imp 12529 89
imp 635 12530
spec 175 17 1291
spec 12531 1 12532
mp 121 12533 1291
subst 2170 193 5 10942 12534
mp 9204 1291 12535
intro 12536
mp 272 12526 12537
mp 264 12524 12538
subst 12003 193 5 10942 12539
mp 12522 1291 12540
intro 12541
gen 12542
mp 196 12411 12543
intro 12544
dne 12545
mp 12504 1291 12546
intro 12547
spec 97 6 1291
subst 1689 0 1 11619 12549
mp 12504 1291 12550
intro 12551
mp 192 12548 12552
intro 12553
dne 12554
intro 12555
gen 12556
intro 12557
gen 12558
mp 12508 12518 12559
mp 207 12500 12560
intro 12561
= 193 0
imp 12563 89
= 6 193
imp 12565 89
all 12566
imp 12567 89
imp 12564 12568
imp 198 12569
all 12570
= 0 0
imp 12572 89
= 0 193
imp 12574 89
all 12575
imp 12576 89
imp 12573 12577
ind 198
refl 0
law 12580
mp 12572 1291 12581
intro 12582
dne 12583
intro 12584
mp 12578 12579 12585
= 193 193
spec 12566 1 1291
refl 193
law 12589
mp 12587 12588 12590
intro 12591
intro 12592
intro 12593
gen 12594
mp 12571 12586 12595
mp 199 12562 12596
intro 12597
mp 186 12396 1291
spec 110 1 1291
spec 109 5 12600
subst 1280 5 1 1291 4456
mp 1195 12601 12602
mp 204 12599 12603
mp 3815 3816 12604
intro 12605
intro 12606
gen 12607
gen 12608
mp 190 12598 12609
intro 12610
nz 1
law 12612
+ 5 193
= 12614 1999
+ 1 6
= 12616 1764
= 6 0
imp 12617 12618
+ 1 168
= 12620 13
= 168 5
imp 12621 12622
all 12623
spec 46 193 1291
spec 12624 0 12625
spec 12619 5 12626
+ 17 6
= 12628 1
= 1 10169
refl 1999
law 12631
subst 12630 1999 5 10173 12632
subst 10148 5 1999 12633 1291
+ 17 1906
= 12635 1
+ 17 216
= 12637 10158
spec 7833 51 7834
spec 12638 1 12639
subst 12636 1911 10145 10156 12640
= 12628 25
refl 12614
law 12643
subst 12642 193 216 2013 12644
subst 12629 9060 10145 12641 12645
subst 12629 10145 7 10188 12646
subst 12629 7 1999 12634 12647
mp 12615 12627 12648
mp 12563 12613 12649
mp 89 1291 12650
intro 12651
gen 12652
mp 179 1291 12653
intro 12654
dne 12655
intro 12656
gen 12657
mp 182 12611 12658
intro 12659
spec 12286 1 1291
+ 283 5
= 12662 193
= 1 135
refl 25
law 12665
subst 12664 25 5 1291 12666
subst 1280 5 25 12667 4456
= 12662 1
+ 51 42
s 25
s 135
= 1 12672
= 12672 1
+ 42 51
+ 5 112
+ 12676 51
= 12677 1
+ 1 10149
spec 9061 17 9063
+ 1 10166
+ 5 8584
= 12682 8
refl 12681
law 12684
subst 12683 10166 10149 10555 12685
+ 12676 1
= 12687 7831
spec 22 17 7537
spec 12688 51 12689
subst 12678 12681 12679 12686 12690
subst 12678 12679 12670 12680 12691
s 42
= 1 12677
+ 42 0
s 12695
+ 12676 0
s 12697
= 12698 193
add0 42
law 12700
refl 12696
law 12702
subst 12699 12695 42 12701 12703
addS 42 0
law 12705
subst 12678 12696 12693 12704 12706
refl 12675
law 12708
subst 12694 12675 12693 12707 12709
= 12672 193
spec 5308 1 5309
refl 12671
law 12713
subst 12711 25 42 12712 12714
subst 12674 12693 12675 12710 12715
subst 12674 12675 12670 12692 12716
subst 12673 12671 12670 12717 12714
+ 8377 5
= 12719 1
+ 51 135
= 12721 216
refl 10158
law 12723
subst 12722 25 42 12712 12724
= 12448 12429
spec 1913 17 1914
spec 12726 1 12727
subst 12720 10158 12670 12725 12728
= 12662 13
refl 169
law 12731
subst 12730 168 10149 10570 12732
subst 12669 10157 12670 12729 12733
subst 12669 12670 12671 12718 12734
subst 12663 25 5 12668 12735
mp 170 12661 12736
intro 12737
mp 12288 1291 12738
intro 12739
gen 12740
mp 107 1291 12741
intro 12742
dne 12743
intro 12744
gen 12745
gen 12746
mp 176 12660 12747
intro 12748
spec 130 1 1291
+ 113 5
= 12751 18
= 8301 113
= 5109 112
imp 12753 12754
= 4976 8
= 4975 5
imp 12756 12757
all 12758
spec 40 113 1291
spec 12759 17 12760
spec 12755 5 12761
+ 5109 17
= 12763 1
+ 1 12676
+ 133 5
= 1 12766
= 12766 1
+ 17 127
+ 12769 5
= 12770 1
+ 5 5307
spec 32 112 7849
+ 17 5109
= 12774 25
refl 7831
law 12776
subst 12775 113 5307 12432 12777
+ 12769 1
+ 17 128
= 12779 12780
spec 7494 112 7495
spec 12781 1 12782
subst 12771 7831 12772 12778 12783
subst 12771 12772 12765 12773 12784
= 12766 13
spec 7980 5 7981
refl 159
law 12788
subst 12786 135 12676 12787 12789
subst 12768 12687 12765 12785 12790
subst 12767 159 12765 12791 12789
+ 5307 5
+ 5 127
+ 12794 17
= 12795 1
+ 1 135
+ 5 133
= 12798 8
refl 12797
law 12800
subst 12799 135 12676 12787 12801
+ 12794 1
= 12803 8001
spec 22 112 7537
spec 12804 5 12805
subst 12796 12797 12765 12802 12806
= 12763 42
refl 12751
law 12809
subst 12808 113 5307 12432 12810
subst 12764 12793 12765 12807 12811
subst 12764 12765 159 12792 12812
subst 12764 159 18 1291 12813
mp 12752 12762 12814
mp 114 12750 12815
intro 12816
mp 132 1291 12817
intro 12818
gen 12819
mp 162 1291 12820
intro 12821
dne 12822
intro 12823
gen 12824
gen 12825
gen 12826
mp 167 12749 12827
intro 12828
* 364 112
+ 12830 1
= 12831 146
imp 12832 89
all 12833
imp 12834 89
* 512 127
+ 12836 1
= 12837 12830
imp 12838 89
all 12839
imp 12840 89
+ 3718 8086
+ 12830 12842
= 12843 146
spec 12839 12842 1291
+ 3943 64
+ 12836 12846
= 12847 1084
= 1 7381
refl 475
law 12850
subst 12849 475 127 1291 12851
subst 6323 127 475 12852 6325
* 7381 5
+ 3943 12854
+ 12836 12855
* 7381 1
= 12856 12857
= 1 5109
refl 113
law 12860
subst 12859 113 17 1291 12861
subst 1303 17 113 12862 2792
= 12856 1
+ 3718 818
+ 2548 12865
+ 64 12866
* 475 113
* 7381 5109
= 1 12869
= 12869 1
+ 5 364
* 12872 5307
+ 17 512
* 12874 12794
= 12875 1
+ 64 3718
+ 2548 818
+ 12877 12878
+ 8236 3943
+ 963 3851
+ 12880 12881
= 12882 1
+ 3718 12878
+ 64 12884
+ 3943 12881
+ 8236 12886
= 12887 8252
+ 3943 7464
+ 963 9595
= 12889 12890
spec 10614 2548 10615
spec 12891 818 12892
refl 12885
law 12894
subst 12888 12884 12866 12893 12895
+ 12880 1
+ 8236 9595
= 12897 12898
spec 8368 3718 8369
spec 12899 12878 12900
subst 12883 12885 12867 12896 12901
* 5 5307
* 364 5307
+ 12903 12904
* 17 12794
* 512 12794
+ 12906 12907
= 12908 1
+ 12877 12904
+ 12880 12907
= 12911 12897
= 12907 1
+ 7746 12830
+ 8060 12836
= 12915 1
+ 2548 12830
+ 963 12836
= 12918 7464
spec 8067 112 8068
refl 12917
law 12921
subst 12919 12830 818 12920 12922
+ 1 12836
= 12915 12924
refl 12914
law 12926
subst 12925 7746 2548 8069 12927
subst 12916 12917 12878 12923 12928
* 512 8
+ 8060 8066
= 12930 12931
* 519 8
* 519 5
+ 12934 10758
= 12933 12935
all 12936
spec 74 364 1291
spec 12937 1 12938
spec 12932 112 12939
subst 12913 12914 12878 12929 12940
refl 12910
law 12942
subst 12912 12904 12878 12941 12943
+ 1 12907
= 12908 12945
= 12906 1
+ 59 3718
+ 69 3943
= 12949 10434
refl 12948
law 12951
subst 12950 59 64 9651 12952
spec 7604 1 7605
spec 72 112 12954
subst 12947 12948 12877 12953 12955
refl 12905
law 12957
subst 12946 12903 12877 12956 12958
subst 12909 12910 12879 12944 12959
* 12874 1
+ 70 8066
= 12961 12962
* 135 1
+ 238 59
= 12964 12965
all 12966
spec 80 5 1291
spec 12967 364 12968
spec 12963 5307 12969
subst 12876 12905 12879 12960 12970
subst 12876 12879 12867 12902 12971
* 12872 113
* 12874 5109
= 12974 12961
refl 12973
law 12976
subst 12975 113 5307 12432 12977
* 1 5109
= 12869 12979
spec 7692 5 7693
refl 12868
law 12982
subst 12980 475 12872 12981 12983
subst 12871 12973 12873 12978 12984
subst 12871 12873 12867 12972 12985
subst 12870 12868 12867 12986 12983
+ 2548 3718
+ 64 12988
+ 818 12989
+ 963 3943
+ 8236 12991
+ 3851 12992
= 12993 1
+ 818 12988
+ 64 12995
+ 3851 12991
+ 8236 12997
= 12998 8252
= 12997 1
+ 818 3718
+ 2548 13001
+ 3851 3943
+ 963 13003
= 13004 7464
+ 3851 1
+ 1 3851
= 13006 13007
spec 15 818 1291
spec 13008 3718 13009
refl 13002
law 13011
subst 13005 13001 12865 13010 13012
+ 3851 7464
+ 963 13006
= 13014 13015
+ 3878 8
+ 3878 1
+ 5 13018
= 13017 13019
all 13020
spec 34 818 1291
spec 13021 2548 13022
spec 13016 3718 13023
subst 13000 13002 12866 13013 13024
refl 12996
law 13026
subst 12999 12995 12866 13025 13027
+ 3851 8252
+ 8236 13006
= 13029 13030
spec 13021 64 13022
spec 13031 12988 13032
subst 12994 12996 12867 13028 13033
* 475 1
+ 3718 13035
+ 818 13036
+ 3851 12855
= 13038 13006
= 12855 1
+ 64 2548
+ 3718 13041
+ 8236 963
+ 3943 13043
= 13044 1
+ 3718 2548
+ 64 13046
+ 3943 963
+ 8236 13048
= 13049 8252
spec 10435 2548 10436
refl 13047
law 13052
subst 13050 13046 12988 13051 13053
+ 3943 8252
= 13055 12898
spec 10614 64 10615
spec 13056 2548 13057
subst 13045 13047 12989 13054 13058
= 12855 9595
= 12854 1
* 12872 1
* 12874 5
= 13063 1
+ 59 7746
+ 69 8060
= 13066 1
+ 64 7746
+ 8236 8060
= 13069 8252
refl 13068
law 13071
subst 13070 7746 2548 8069 13072
= 13066 8073
refl 13065
law 13075
subst 13074 59 64 9651 13076
subst 13067 13068 13041 13073 13077
spec 12963 1 12969
subst 13064 13065 13041 13078 13079
= 12854 64
refl 13035
law 13082
subst 13081 475 12872 12981 13083
subst 13061 13062 13041 13080 13084
refl 13036
law 13086
subst 13060 13035 13041 13085 13087
subst 13040 13042 12989 13059 13088
refl 13037
law 13090
subst 13039 13036 12989 13089 13091
+ 1 12855
= 12856 13093
+ 12830 13036
refl 13095
law 13096
subst 13094 12830 818 12920 13097
subst 12864 13037 12990 13092 13098
subst 12864 12990 12867 13034 13099
subst 12864 12867 12868 12987 13100
subst 12858 113 17 12863 13101
subst 12848 475 127 12853 13102
mp 12844 12845 13103
intro 13104
mp 12841 1291 13105
intro 13106
gen 13107
mp 116 1291 13108
intro 13109
dne 13110
mp 12835 1291 13111
intro 13112
gen 13113
mp 131 1291 13114
intro 13115
dne 13116
intro 13117
intro 13118
gen 13119
gen 13120
gen 13121
gen 13122
mp 158 12829 13123
intro 13124
+ 364 112
+ 13126 1
= 13127 133
imp 13128 89
all 13129
imp 13130 89
+ 512 127
+ 13132 1
= 13133 13126
imp 13134 89
all 13135
imp 13136 89
+ 13126 8
= 13138 133
spec 13135 8 1291
+ 13132 18
= 13141 5307
+ 7381 1
= 13141 13143
= 13141 1
+ 112 364
+ 5 13146
+ 1 13147
+ 475 113
+ 7381 5109
= 1 13150
= 13150 1
+ 12872 5307
+ 12874 12794
= 13154 1
+ 1 13146
+ 5 13156
spec 32 13146 7849
+ 364 5307
+ 5 13159
+ 512 12794
+ 17 13161
= 13162 25
= 13161 1
+ 1 13126
+ 5 13132
= 13166 8
spec 7692 112 7693
refl 13165
law 13169
subst 13167 13126 13146 13168 13170
+ 512 8
+ 5 5037
= 13172 13173
+ 519 8
+ 5 3147
= 13175 13176
all 13177
spec 34 364 1291
spec 13178 1 13179
spec 13174 112 13180
subst 13164 13165 13156 13171 13181
refl 13160
law 13183
subst 13163 13159 13156 13182 13184
+ 12874 1
+ 17 5037
= 13186 13187
spec 7494 364 7495
spec 13188 5307 13189
subst 13155 13160 13157 13185 13190
subst 13155 13157 13148 13158 13191
+ 12872 113
+ 12874 5109
= 13194 13186
refl 13193
law 13196
subst 13195 113 5307 12432 13197
+ 1 5109
= 13150 13199
refl 13149
law 13201
subst 13200 475 12872 12981 13202
subst 13152 13193 13153 13198 13203
subst 13152 13153 13148 13192 13204
subst 13151 13149 13148 13205 13202
+ 13146 13
+ 127 512
+ 13208 7546
= 13209 1
+ 1 12872
+ 112 13211
+ 5 12874
+ 127 13213
= 13214 1
+ 112 12872
+ 1 13216
+ 127 12874
+ 5 13218
= 13219 8
+ 127 25
= 13221 12780
spec 7992 5 7993
spec 13222 364 13223
refl 13217
law 13225
subst 13220 13216 13147 13224 13226
spec 8002 12872 8003
subst 13215 13217 13148 13227 13228
+ 364 13
+ 112 13230
+ 512 7546
+ 127 13232
= 13233 128
= 13232 1
+ 1 475
+ 5 7381
= 13237 8
refl 13236
law 13239
subst 13238 475 12872 12981 13240
spec 13174 5 13180
subst 13235 13236 13211 13241 13242
refl 13231
law 13244
subst 13234 13230 13211 13243 13245
+ 13208 1
+ 127 5037
= 13247 13248
+ 475 1
= 13250 7989
all 13251
spec 23 112 1291
spec 13252 364 13253
spec 13249 13 13254
subst 13210 13231 13212 13246 13255
subst 13210 13212 13148 13229 13256
+ 13146 8
+ 13208 18
= 13259 13247
refl 13258
law 13261
subst 13260 8 13 7791 13262
+ 1 18
= 13141 13264
refl 13138
law 13266
subst 13265 13126 13146 13168 13267
subst 13145 13258 13207 13263 13268
subst 13145 13207 13148 13257 13269
subst 13145 13148 13149 13206 13270
subst 13144 113 17 12863 13271
subst 13142 475 127 12853 13272
mp 13139 13140 13273
intro 13274
mp 13137 1291 13275
intro 13276
gen 13277
mp 116 1291 13278
intro 13279
dne 13280
mp 13131 1291 13281
intro 13282
gen 13283
mp 131 1291 13284
intro 13285
dne 13286
intro 13287
intro 13288
gen 13289
gen 13290
gen 13291
gen 13292
mp 145 13125 13293
intro 13294
= 8000 17
spec 12200 8 1291
+ 364 18
= 13298 1
= 13298 13
= 1 4975
subst 13301 5109 112 1291 5116
refl 112
law 13303
subst 1553 112 5109 13302 13304
+ 1 12794
+ 4975 5
= 1 13307
= 13307 1
+ 5304 5
= 13310 1
+ 5 6356
spec 32 127 7849
+ 17 475
= 13314 25
spec 7756 1 7757
refl 8001
law 13317
subst 13315 128 6356 13316 13318
+ 5304 1
+ 17 5025
= 13320 13321
spec 7494 127 7495
spec 13322 1 13323
subst 13311 8001 13312 13319 13324
subst 13311 13312 13306 13313 13325
= 13307 13
spec 7756 5 7757
refl 8301
law 13329
subst 13327 5109 12794 13328 13330
subst 13309 12803 13306 13326 13331
subst 13308 8301 13306 13332 13330
+ 127 13
+ 364 7546
= 13335 1
+ 5 4975
= 13337 8
refl 13199
law 13339
subst 13338 5109 12794 13328 13340
all 13174
spec 34 127 1291
spec 13342 1 13343
spec 7991 5 13344
subst 13336 13199 13306 13341 13345
= 13298 5025
refl 8000
law 13348
subst 13347 8 13 7791 13349
subst 13299 13334 13306 13346 13350
subst 13299 13306 8301 13333 13351
subst 13300 5109 112 13305 13352
subst 13299 113 17 12863 13353
mp 13296 13297 13354
intro 13355
mp 12202 1291 13356
intro 13357
gen 13358
mp 116 1291 13359
intro 13360
dne 13361
mp 7048 1291 13362
intro 13363
gen 13364
mp 116 1291 13365
intro 13366
dne 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
mp 126 13295 13373
intro 13374
= 1999 1
spec 106 0 1291
= 10169 1
subst 13378 5 1 1291 10173
mp 13376 13377 13379
intro 13380
intro 13381
gen 13382
gen 13383
mp 111 13375 13384
intro 13385
= 1992 193
spec 100 51 1291
= 1 6
subst 13389 193 216 2013 12590
subst 1997 216 193 13390 1994
mp 13387 13388 13391
intro 13392
gen 13393
mp 103 13386 13394
intro 13395
spec 95 1 1291
spec 3 1 1291
mp 3 13397 13398
intro 13399
gen 13400
mp 98 13396 13401
intro 13402
= 1764 1
spec 90 0 1291
mp 13404 13405 2003
intro 13406
gen 13407
mp 93 13403 13408
intro 13409
* 69 193
* 5 193
* 17 13412
= 13411 13413
imp 84 13414
all 13415
* 59 0
* 1 0
* 5 13418
= 13417 13419
ind 84
* 69 0
= 13422 1
* 5 0
* 17 0
= 13425 70
= 1 13424
mul0 1
law 13428
refl 13418
law 13430
subst 13427 13418 0 13429 13431
refl 13424
law 13433
subst 13426 0 13418 13432 13434
= 1 13425
mul0 5
law 13437
subst 13436 13424 0 13438 13434
subst 11613 13424 13419 13435 13439
mul0 59
law 13441
subst 13423 0 13419 13440 13442
mp 13420 13421 13443
* 348 6
= 13445 1
+ 82 69
* 348 5
+ 13448 348
= 13449 1
+ 83 69
+ 10865 348
= 13452 1
+ 59 5
* 17 13454
+ 69 17
* 112 13456
= 13457 238
* 17 6
= 1 13459
mulS 5 1
law 13461
refl 13412
law 13463
subst 13460 13412 13454 13462 13464
refl 13455
law 13466
subst 13458 13454 13412 13465 13467
= 1 13457
+ 69 1
* 112 13470
+ 10865 238
= 13471 13472
spec 8435 59 8436
spec 13473 5 13474
subst 13469 13455 13451 13475 13467
subst 13453 13455 13413 13468 13476
= 13449 9950
refl 13447
law 13479
subst 13478 82 83 1291 13480
subst 13450 13451 13413 13477 13481
mulS 69 1
law 13483
subst 13446 13447 13413 13482 13484
intro 13485
gen 13486
mp 13416 13444 13487
gen 13488
gen 13489
mp 87 13410 13490
intro 13491
+ 112 17
* 13493 5
= 13494 1
* 1 18
* 5 13493
= 13497 1
+ 9563 64
+ 3718 8236
= 13500 1
+ 70 64
+ 148 8236
+ 148 1
= 13503 13504
spec 66 1 1291
spec 65 5 13506
refl 13502
law 13508
subst 13505 64 59 13507 13509
+ 1 8236
= 13500 13511
spec 65 17 13506
refl 13499
law 13514
subst 13512 9563 70 13513 13515
subst 13501 13502 77 13510 13516
* 5 113
+ 3718 59
= 13518 13519
spec 73 17 1940
spec 13520 5 13521
subst 13498 13499 77 13517 13522
* 13493 1
* 1 13493
= 13524 13525
spec 66 18 1291
spec 13526 1 13527
subst 13495 13496 77 13523 13528
gen 13529
gen 13530
gen 13531
mp 81 13492 13532
intro 13533
* 17 12614
* 17 193
+ 69 13536
= 13535 13537
imp 72 13538
all 13539
* 5 1764
+ 59 13424
= 13541 13542
ind 72
* 17 1999
= 13545 1
= 69 1
+ 59 0
+ 69 0
= 13549 13470
refl 13548
law 13551
subst 13550 0 13424 13439 13552
= 1 13549
add0 59
law 13555
subst 13554 13548 59 13556 13552
subst 13547 13548 13542 13553 13557
= 13545 70
refl 13541
law 13560
subst 13559 1764 1 2003 13561
subst 13546 59 13542 13558 13562
mp 13543 13544 13563
* 112 12628
= 13565 1
* 17 9
s 18
* 112 13568
= 13569 1
+ 68 17
* 112 18
+ 13572 112
= 13573 1
+ 71 17
+ 348 148
+ 13576 112
= 13577 1
+ 70 17
+ 69 13579
+ 148 112
+ 348 13581
+ 348 1
= 13582 13583
* 112 6
= 1 13585
mulS 17 1
law 13587
refl 13536
law 13589
subst 13586 13536 13579 13588 13590
refl 13580
law 13592
subst 13584 13579 13536 13591 13593
+ 13576 1
+ 348 13504
= 13595 13596
+ 8209 5
+ 13598 1
+ 8209 8
= 13599 13600
all 13601
spec 23 69 1291
spec 13602 70 13603
spec 13597 17 13604
subst 13578 13580 13537 13594 13605
= 13573 5307
refl 13571
law 13608
subst 13607 68 71 1291 13609
subst 13574 13575 13537 13606 13610
mulS 17 8
law 13612
subst 13570 13571 13537 13611 13613
= 13565 238
addS 5 1
law 13616
refl 13535
law 13618
subst 13615 12614 9 13617 13619
subst 13566 13567 13537 13614 13620
intro 13621
gen 13622
mp 13540 13564 13623
gen 13624
gen 13625
mp 75 13534 13626
intro 13627
= 13412 11639
imp 65 13629
all 13630
= 13418 48
ind 65
= 13424 1
* 0 5
= 1 13635
spec 49 1 1291
refl 48
law 13638
subst 13636 48 0 13637 13639
subst 13634 0 48 13640 13429
mp 13632 13633 13641
= 13459 1
= 13456 1
+ 64 5
* 6 17
= 1 13646
spec 62 1 1291
spec 61 5 13648
refl 11639
law 13650
subst 13647 11639 13645 13649 13651
= 13456 42
refl 13454
law 13654
subst 13653 59 64 1291 13655
subst 13644 13645 11639 13652 13656
subst 13643 13454 11639 13657 13462
intro 13658
gen 13659
mp 13631 13642 13660
gen 13661
mp 67 13628 13662
intro 13663
* 6 193
+ 13412 193
= 13665 13666
imp 61 13667
all 13668
+ 13418 0
= 11763 13670
ind 61
= 11767 1
+ 13424 0
= 1 13674
add0 13418
law 13676
refl 13670
law 13678
subst 13675 13670 13418 13677 13679
subst 11613 13418 13670 13680 13432
subst 13673 0 13670 13681 11771
mp 13671 13672 13682
* 168 6
= 13684 1
+ 10400 168
= 13686 1
+ 60 6
+ 69 5
+ 13689 168
= 13690 1
+ 60 5
s 13692
+ 13689 17
s 13694
= 13695 1
+ 13454 1
s 13697
+ 13456 5
s 13699
= 13700 1
+ 13454 193
+ 13456 6
= 13703 12616
refl 13702
law 13705
subst 13704 13454 13412 13465 13706
= 1 13703
addS 13454 1
law 13709
subst 13708 13702 13698 13710 13706
subst 13701 13702 13666 13707 13711
= 13695 193
+ 13689 1
+ 13470 5
= 13714 13715
+ 445 1
+ 13583 5
= 13717 13718
all 13719
spec 29 59 1291
spec 13720 1 13721
spec 13716 5 13722
refl 13693
law 13724
subst 13713 13692 13697 13723 13725
subst 13696 13698 13666 13712 13726
addS 60 5
law 13728
subst 13691 13693 13666 13727 13729
= 13686 12620
subst 13731 58 60 1291 11887
subst 13687 13688 13666 13730 13732
mulS 6 1
law 13734
subst 13685 11885 13666 13733 13735
intro 13736
gen 13737
mp 13669 13683 13738
gen 13739
mp 63 13664 13740
intro 13741
* 51 193
= 13743 193
imp 56 13744
all 13745
* 51 0
= 13747 0
ind 56
mul0 51
law 13750
mp 13748 13749 13751
* 51 6
= 13753 1
+ 55 51
+ 760 51
= 13756 1
+ 55 0
s 13758
+ 760 0
s 13760
= 13761 1
s 55
= 761 193
refl 13763
law 13765
subst 13764 55 1 1291 13766
= 13761 193
add0 55
law 13769
refl 13759
law 13771
subst 13768 13758 55 13770 13772
subst 13762 13763 193 13767 13773
addS 55 0
law 13775
subst 13757 13759 193 13774 13776
mulS 51 1
law 13778
subst 13754 13755 193 13777 13779
intro 13780
gen 13781
mp 13746 13752 13782
mp 57 13742 13783
intro 13784
= 1929 1
+ 13418 1
+ 13424 5
= 13788 1
= 13788 13
refl 13787
law 13791
subst 13790 13418 0 13429 13792
subst 13789 2 1 13398 13793
mulS 1 0
law 13795
subst 13786 13787 1 13794 13796
gen 13797
mp 54 13785 13798
intro 13799
* 0 193
= 13801 0
imp 49 13802
all 13803
= 1205 0
ind 49
mp 13805 13806 1767
* 0 6
= 13808 1
+ 48 0
+ 13635 0
= 13811 1
add0 48
law 13813
subst 13812 48 0 1291 13814
mulS 0 1
law 13816
subst 13809 13810 0 13815 13817
intro 13818
gen 13819
mp 13804 13807 13820
mp 50 13800 13821
intro 13822
= 113 25
imp 13824 2781
= 128 8
= 127 5
imp 13826 13827
all 13828
spec 40 17 1291
spec 13829 5 13830
spec 13825 1 13831
= 135 1
= 12676 1
spec 14 5 1993
subst 13834 13 8 13835 1291
subst 13833 42 8 13836 12712
mp 36 13832 13837
intro 13838
gen 13839
gen 13840
gen 13841
mp 47 13823 13842
intro 13843
+ 17 193
= 13845 12614
imp 13846 37
imp 38 13847
all 13848
= 1999 1764
imp 13850 104
ind 38
subst 13378 1764 1 2003 1291
subst 2102 1999 1 13853 12633
intro 13854
mp 13851 13852 13855
= 12671 9
inj 25 8
law 13858
+ 112 6
= 13860 1
subst 13861 12614 9 13617 1291
= 1 13860
addS 17 1
law 13864
refl 13845
law 13866
subst 13863 13845 12671 13865 13867
subst 12674 13845 9 13862 13868
mp 13857 13859 13869
mp 36 1291 13870
intro 13871
intro 13872
gen 13873
mp 13849 13856 13874
gen 13875
gen 13876
mp 41 13844 13877
intro 13878
+ 112 18
= 13880 1
+ 13493 5
= 13882 1
+ 7546 1
+ 17 112
+ 13885 1
= 13886 8279
spec 7494 17 7495
spec 13887 1 13888
= 13882 13
spec 5308 5 5309
refl 19
law 13892
subst 13890 18 7546 13891 13893
subst 13883 13884 31 13889 13894
= 1 13882
+ 13493 1
= 13897 8278
spec 8303 5 8304
spec 13898 1 13899
subst 13896 19 20 13900 13893
subst 13881 19 31 13895 13901
gen 13902
gen 13903
gen 13904
mp 35 13879 13905
intro 13906
+ 17 13
+ 135 17
= 1 13909
spec 8303 1 8304
spec 7493 5 13911
refl 26
law 13913
subst 13910 26 13908 13912 13914
= 13880 113
refl 20
law 13917
subst 13916 8 13 7791 13918
subst 13881 13908 26 13915 13919
subst 13883 20 26 13920 13900
gen 13921
gen 13922
gen 13923
mp 30 13907 13924
intro 13925
+ 18 193
+ 17 12614
= 13927 13928
imp 21 13929
all 13930
+ 8 0
+ 5 1764
= 13932 13933
ind 21
+ 18 0
= 13936 1
= 18 25
= 1 1999
refl 1764
law 13940
subst 13939 1764 1 2003 13941
refl 8
law 13943
subst 13938 1 1764 13942 13944
add0 8
law 13946
subst 13937 8 13933 13945 13947
mp 13934 13935 13948
+ 13493 6
= 13950 1
s 19
s 13882
= 13953 1
s 20
s 13880
= 13956 1
+ 17 9
+ 112 13568
= 13959 113
= 1 12628
subst 13961 12614 9 13617 12644
refl 13958
law 13963
subst 13960 9 12614 13962 13964
= 1 13959
addS 17 8
law 13967
subst 13966 13958 13955 13968 13964
subst 13957 13958 13928 13965 13969
= 13953 193
refl 13952
law 13972
subst 13971 19 20 1291 13973
subst 13954 13955 13928 13970 13974
addS 18 1
law 13976
subst 13951 13952 13928 13975 13977
intro 13978
gen 13979
mp 13931 13949 13980
gen 13981
gen 13982
mp 24 13926 13983
intro 13984
= 12614 10140
imp 14 13986
all 13987
= 1764 2
ind 14
+ 0 5
= 1 13991
refl 2
law 13993
subst 13992 2 1 13398 13994
subst 13376 1 2 13995 2003
mp 13989 13990 13996
= 13568 1
s 13
= 1 10143
spec 11 1 1291
spec 10 5 14001
subst 14000 10140 13999 14002 10193
= 13568 193
refl 9
law 14005
subst 14004 8 13 1291 14006
subst 13998 13999 10140 14003 14007
subst 12629 9 10140 14008 13617
intro 14009
gen 14010
mp 13988 13997 14011
gen 14012
mp 16 13985 14013
intro 14014
+ 6 193
s 12614
= 14016 14017
imp 10 14018
all 14019
+ 193 0
= 14021 1998
ind 10
+ 6 0
= 14024 1
subst 12565 1 1764 13942 12590
add0 193
law 14027
subst 14025 193 1998 14026 14028
mp 14022 14023 14029
+ 168 6
= 14031 1
s 7
s 10146
= 14034 1
s 9
s 13568
= 14037 193
refl 14036
law 14039
subst 14038 9 12614 13962 14040
= 14034 193
refl 14033
law 14043
subst 14042 7 9 1291 14044
subst 14035 14036 14017 14041 14045
addS 6 1
law 14047
subst 14032 14033 14017 14046 14048
intro 14049
gen 14050
mp 14020 14030 14051
gen 14052
mp 12 14015 14053
intro 14054
+ 0 193
= 14056 193
imp 3 14057
all 14058
= 1761 0
ind 3
mp 14060 14061 1763
+ 0 6
= 14063 1
s 2
s 13991
= 14066 193
refl 14065
law 14068
subst 14067 2 1 1291 14069
addS 0 1
law 14071
subst 14064 14065 193 14070 14072
intro 14073
gen 14074
mp 14059 14062 14075
mp 4 14055 14076"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 8 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0)))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))))) → ((∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (n2 = n0)))) → (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (n2 = n0)))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (n2 = n0))))) → (∃ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (n2 = n0))))))) :=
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
