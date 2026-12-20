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
z
s 1
= 0 2
bot
imp 3 4
s 2
+ 6 0
v n1
= 7 8
imp 9 4
all 10
imp 11 4
* 8 0
v n2
= 13 14
imp 15 4
all 16
imp 17 4
= 0 8
imp 5 19
imp 18 20
all 21
imp 22 4
imp 12 23
imp 24 4
imp 18 4
imp 25 26
imp 27 4
imp 28 4
all 29
imp 30 4
imp 5 31
all 32"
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
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
imp 297 527
all 528
all 529
= 7 6
imp 531 89
all 532
imp 533 89
= 7 178
imp 535 89
all 536
imp 537 89
imp 538 527
hyp
spec 529 203 540
spec 539 1 541
spec 102 203 540
mp 534 542 543
gen 544
intro 545
all 539
imp 529 547
all 548
= 7 0
imp 550 89
all 551
imp 552 89
imp 553 527
all 554
ind 529
spec 191 1 540
= 179 0
imp 558 89
all 559
imp 560 89
imp 107 196
imp 561 562
= 460 17
imp 564 89
all 565
imp 566 89
= 460 5
imp 568 89
all 569
imp 570 89
imp 118 571
imp 567 572
all 573
spec 135 203 540
spec 574 0 575
spec 563 1 576
mp 553 577 540
spec 107 1 540
mp 107 578 579
mp 190 557 580
intro 581
dne 582
intro 583
gen 584
mp 555 556 585
spec 308 1 540
= 51 1
imp 588 89
imp 589 234
imp 282 590
spec 220 51 540
spec 591 1 592
= 0 1
imp 594 89
imp 595 282
imp 107 596
spec 220 0 540
spec 597 1 598
mp 107 599 579
refl 0
law 601
subst 201 0 1 540 602
mp 201 540 603
intro 604
mp 595 600 605
mp 282 593 606
refl 51
law 608
subst 239 51 1 540 609
mp 239 540 610
intro 611
mp 589 607 612
mp 234 587 613
mp 248 614 540
imp 247 491
imp 616 89
imp 617 89
all 618
imp 619 89
= 7 122
imp 621 89
all 622
imp 623 89
imp 624 527
spec 625 1 540
mp 297 626 540
imp 234 589
spec 199 51 540
spec 628 1 629
mp 234 630 540
refl 1
law 632
subst 241 1 51 540 633
mp 588 631 634
intro 635
mp 240 627 636
= 59 137
imp 638 89
all 639
imp 640 89
imp 641 89
imp 247 642
imp 643 89
imp 644 89
all 645
imp 646 89
spec 645 1 540
mp 247 540 540
= 70 122
imp 650 89
all 651
imp 652 89
imp 318 271
imp 653 654
spec 322 1 540
spec 321 5 656
spec 655 17 657
mp 238 658 540
mp 653 659 540
mp 490 649 660
intro 661
mp 617 648 662
intro 663
intro 664
mp 238 540 540
intro 666
intro 667
mp 522 540 668
intro 669
dne 670
mp 238 665 671
intro 672
intro 649
intro 674
mp 522 540 675
intro 676
dne 677
mp 247 673 678
intro 679
mp 523 680 540
mp 647 540 681
intro 682
gen 683
mp 525 637 684
intro 685
dne 686
intro 687
mp 297 540 540
intro 689
intro 690
mp 299 540 691
intro 692
dne 693
mp 297 688 694
intro 695
mp 234 540 540
intro 697
intro 698
mp 299 540 699
intro 700
dne 701
mp 234 696 702
intro 703
mp 300 540 540
intro 705
intro 706
mp 302 540 707
intro 708
dne 709
mp 300 704 710
intro 711
mp 302 540 668
intro 713
dne 714
mp 238 712 715
intro 716
mp 303 717 540
mp 620 540 718
intro 719
gen 720
mp 305 615 721
intro 722
dne 723
mp 526 540 724
intro 725
imp 92 89
imp 247 727
imp 728 89
spec 524 1 540
spec 92 1 540
mp 92 649 731
intro 732
mp 729 730 733
intro 734
mp 526 540 735
intro 736
mp 248 726 737
intro 738
dne 739
mp 526 540 740
intro 741
* 229 1
= 743 5
imp 744 89
all 745
imp 746 89
imp 747 89
imp 521 748
imp 749 89
spec 524 229 540
mp 521 540 540
subst 241 1 0 540 633
spec 97 229 540
subst 747 0 1 753 754
mp 747 752 755
intro 756
mp 750 751 757
intro 758
mp 526 540 759
intro 760
mp 202 742 761
intro 762
dne 763
intro 764
intro 765
= 7 137
imp 767 89
all 768
imp 769 89
imp 770 527
spec 771 1 540
= 25 122
imp 773 89
all 774
imp 775 89
= 179 122
imp 777 89
all 778
imp 779 89
imp 131 196
imp 780 781
spec 574 5 575
spec 782 17 783
mp 297 784 540
= 179 374
imp 786 89
all 787
imp 788 89
= 460 6
imp 790 89
all 791
imp 792 89
imp 793 131
spec 227 5 540
spec 794 17 795
mp 789 796 540
mp 776 785 797
mp 624 772 798
intro 799
gen 800
mp 529 766 801
intro 802
gen 803
intro 804
gen 805
mp 549 586 806
mp 530 546 807
intro 808
= 8 51
imp 810 89
all 811
imp 812 89
imp 514 89
imp 813 814
imp 234 815
all 816
s 229
+ 818 1
* 229 229
= 819 820
imp 821 89
all 822
imp 823 89
= 819 348
imp 825 89
all 826
imp 827 89
imp 214 814
imp 234 829
all 830
imp 831 521
imp 828 832
imp 510 833
spec 505 229 540
spec 834 51 835
+ 229 0
= 837 229
spec 508 0 540
= 837 1
+ 51 51
= 1 841
= 841 1
+ 51 0
s 844
= 845 203
add0 51
law 847
refl 845
law 849
subst 846 844 51 848 850
addS 51 0
law 852
subst 843 845 229 851 853
refl 841
law 855
subst 842 841 229 854 856
refl 229
law 858
subst 515 229 841 857 859
+ 841 0
add0 841
law 862
+ 1 0
= 837 864
refl 837
law 866
subst 865 229 841 857 867
subst 840 861 841 863 868
subst 840 841 229 860 869
mp 838 839 870
intro 871
mp 510 836 872
+ 818 51
= 874 820
spec 822 51 540
= 874 1
+ 51 841
+ 51 878
= 1 820
= 820 1
* 841 841
= 882 1
+ 841 841
+ 841 1
+ 51 278
= 885 886
+ 51 5
+ 888 1
+ 51 8
= 889 890
all 891
spec 23 51 540
spec 892 51 893
spec 887 841 894
* 51 841
+ 896 896
= 897 1
+ 841 896
= 899 885
= 896 1
+ 330 330
= 902 1
+ 51 330
= 904 278
spec 56 51 540
refl 904
law 907
subst 905 330 51 906 908
+ 1 330
= 902 910
refl 902
law 912
subst 911 330 51 906 913
subst 903 904 841 909 914
* 51 278
+ 330 55
= 916 917
* 51 8
* 51 5
+ 920 55
= 919 921
all 922
spec 74 51 540
spec 923 51 924
spec 918 51 925
subst 901 902 841 915 926
refl 899
law 928
subst 900 896 841 927 929
+ 1 896
= 897 931
refl 897
law 933
subst 932 896 841 927 934
subst 898 899 884 930 935
* 841 1
+ 55 55
= 937 938
* 888 1
+ 55 59
= 940 941
all 942
spec 80 51 540
spec 943 51 944
spec 939 841 945
subst 883 897 884 936 946
subst 883 884 879 895 947
* 841 229
= 949 937
refl 949
law 951
subst 950 229 841 857 952
* 1 229
= 820 954
refl 820
law 956
subst 955 229 841 857 957
subst 881 949 882 953 958
subst 881 882 879 948 959
subst 880 820 879 960 957
+ 878 51
= 962 1
+ 841 51
+ 51 964
= 965 278
spec 887 51 894
refl 965
law 968
subst 966 964 878 967 969
+ 878 1
+ 51 885
= 971 972
spec 892 841 893
spec 973 51 974
subst 963 965 879 970 975
+ 1 51
= 874 977
= 818 1
s 841
= 1 964
= 964 1
s 861
= 983 203
refl 983
law 985
subst 984 861 841 863 986
addS 841 0
law 988
subst 982 983 980 987 989
refl 964
law 991
subst 981 964 980 990 992
= 818 203
refl 818
law 995
subst 994 229 841 857 996
subst 979 980 964 993 997
subst 979 964 878 967 998
refl 874
law 1000
subst 978 818 878 999 1001
subst 877 962 879 976 1002
subst 877 879 820 961 1003
mp 875 876 1004
intro 1005
mp 824 873 1006
= 230 51
imp 1008 89
all 1009
imp 1010 89
spec 191 51 540
imp 118 234
imp 408 1013
all 1014
spec 135 229 540
spec 1015 1 1016
spec 1014 51 1017
mp 234 1018 540
mp 813 1019 540
mp 1011 1012 1020
intro 1021
intro 1022
intro 1023
gen 1024
mp 817 1007 1025
mp 521 809 1026
intro 1027
= 354 137
imp 1029 89
all 1030
imp 1031 89
= 415 348
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1032 1037
imp 1038 89
imp 1039 118
all 1040
imp 1041 491
imp 234 1042
all 1043
imp 1044 89
imp 408 1045
imp 1046 89
imp 501 1047
imp 1047 501
imp 1049 89
imp 1048 1050
spec 485 5 540
mp 1049 540 540
intro 1053
intro 1054
mp 1051 1052 1055
intro 1056
dne 1057
mp 408 540 540
= 8 122
imp 1060 89
all 1061
imp 1062 89
imp 1063 642
imp 234 1064
spec 1065 1 540
mp 234 1066 540
imp 571 89
imp 1068 1063
spec 343 5 540
spec 1069 1 1070
imp 1039 89
all 1072
spec 396 17 540
= 415 137
imp 1075 89
all 1076
imp 1077 89
spec 191 122 540
* 374 374
+ 1080 1
= 1081 137
imp 1082 89
all 1083
imp 1084 89
= 415 1080
imp 1086 89
all 1087
imp 1088 89
v n5
s 1090
+ 1091 1
* 414 414
= 1092 1093
imp 1094 89
all 1095
imp 1096 89
+ 1093 1
= 1098 5
imp 1099 89
all 1100
imp 1101 89
= 1092 5
imp 1103 89
all 1104
imp 1105 89
imp 1102 1106
imp 1097 1107
v n6
s 1109
+ 1110 1
= 1111 17
imp 1112 89
all 1113
imp 1114 89
= 1111 5
imp 1116 89
all 1117
imp 1118 89
imp 118 1119
imp 1115 1120
all 1121
* 178 178
spec 135 374 540
spec 1122 1123 1124
spec 1108 122 1125
mp 1089 1126 540
= 1081 345
imp 1128 89
all 1129
imp 1130 89
= 1098 450
imp 1132 89
all 1133
imp 1134 89
= 451 5
imp 1136 89
all 1137
imp 1138 89
imp 1139 1102
imp 1135 1140
* 1091 1091
+ 1142 1
= 1143 17
imp 1144 89
all 1145
imp 1146 89
= 1143 5
imp 1148 89
all 1149
imp 1150 89
imp 118 1151
imp 1147 1152
all 1153
* 1 1
spec 135 1123 540
spec 1154 1155 1156
spec 1141 122 1157
= 415 17
imp 1159 89
all 1160
imp 1161 89
= 415 5
imp 1163 89
all 1164
imp 1165 89
= 1098 69
imp 1167 89
all 1168
imp 1169 89
imp 1166 1170
imp 1162 1171
= 1092 122
imp 1173 89
all 1174
imp 1175 89
* 1091 17
+ 1177 1
= 1178 158
imp 1179 89
all 1180
imp 1181 89
imp 118 1182
imp 1176 1183
all 1184
= 1111 122
imp 1186 89
all 1187
imp 1188 89
* 1110 17
+ 1190 1
= 1191 158
imp 1192 89
all 1193
imp 1194 89
imp 118 1195
imp 1189 1196
all 1197
all 1198
spec 167 178 540
spec 1199 1 1200
spec 1185 178 1201
spec 1172 1 1202
imp 131 1166
imp 419 1204
= 1092 17
imp 1206 89
all 1207
imp 1208 89
imp 118 1106
imp 1209 1210
all 1211
spec 135 178 540
spec 1212 5 1213
spec 1205 1 1214
mp 567 1215 540
= 354 1090
imp 1217 89
all 1218
imp 1219 89
= 1092 348
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1220 1225
imp 1226 89
imp 1227 131
spec 1228 1 540
mp 1039 1229 540
mp 118 1216 1230
mp 571 1203 1231
mp 571 1232 1231
mp 1131 1158 1233
mp 1032 540 540
intro 1235
intro 1236
mp 1038 540 1237
intro 1238
dne 1239
mp 1032 1234 1240
mp 1085 1127 1241
mp 1078 1079 1242
mp 89 540 1243
intro 1244
gen 1245
mp 1073 1074 1246
intro 1247
dne 1248
intro 1249
mp 341 1071 1250
mp 214 1067 1251
mp 490 1252 540
intro 1253
intro 1254
intro 1255
gen 1256
mp 1044 1059 1257
intro 1258
mp 1047 1058 1259
intro 1260
intro 1261
intro 1262
gen 1263
gen 1264
mp 506 1028 1265
intro 1266
mp 246 540 699
intro 1268
dne 1269
mp 234 540 1270
imp 467 89
all 1272
spec 396 5 540
= 230 122
imp 1275 89
all 1276
imp 1277 89
= 1 122
imp 240 1279
imp 641 1280
all 1281
imp 1282 89
imp 1278 1283
imp 1284 89
imp 571 248
imp 1278 1286
imp 318 1287
spec 412 5 540
spec 1288 17 1289
mp 653 1290 540
mp 408 1291 540
= 460 178
imp 1293 89
all 1294
imp 1295 89
imp 196 571
imp 1296 1297
imp 118 1166
imp 1162 1299
all 1300
spec 135 6 540
spec 1301 203 1302
spec 1298 17 1303
imp 131 793
spec 185 5 540
spec 1305 1 1306
imp 1039 131
spec 1308 1 540
mp 467 1309 540
mp 118 1307 1310
mp 183 1304 1311
imp 1039 770
spec 448 17 540
mp 1278 540 540
intro 1315
intro 1316
mp 1284 540 1317
intro 1318
dne 1319
mp 1278 1314 1320
spec 1313 1 1321
mp 467 1322 540
mp 624 1312 1323
mp 780 1292 1324
mp 1285 1325 540
mp 89 540 1326
intro 1327
gen 1328
mp 1273 1274 1329
intro 1330
dne 1331
intro 1332
intro 1333
intro 1334
gen 1335
mp 477 1271 1336
intro 1337
intro 1338
mp 481 540 1339
mp 234 587 540
mp 248 1341 540
imp 1227 118
all 1343
imp 1344 642
imp 234 1345
spec 1346 1 540
= 17 0
imp 1348 89
spec 276 1 540
spec 275 17 1350
= 64 17
spec 488 5 540
* 5 17
= 1354 1
= 1 69
* 1 17
= 70 1357
spec 66 5 540
spec 1358 1 1359
refl 59
law 1361
subst 1356 59 64 1360 1362
subst 1355 59 17 540 1363
mp 1352 1353 1364
intro 1365
mp 490 1351 1366
= 0 17
= 278 122
imp 1369 89
all 1370
imp 1371 89
imp 282 595
spec 199 0 540
spec 1373 17 1374
= 278 229
imp 1376 89
all 1377
imp 1378 89
imp 234 282
imp 1379 1380
imp 118 282
imp 423 1382
all 1383
spec 135 51 540
spec 1384 229 1385
spec 1381 17 1386
spec 112 51 540
mp 1379 1387 1388
mp 1278 1389 540
mp 1372 1375 1390
refl 17
law 1392
subst 1279 17 0 540 1393
mp 1368 1391 1394
intro 1395
mp 1349 1367 1396
mp 201 1397 603
intro 1398
mp 595 600 1399
mp 282 593 1400
= 5 17
= 17 1
imp 1403 89
imp 571 1404
spec 199 5 540
spec 1405 17 1406
mp 780 1407 540
= 70 17
spec 53 5 540
subst 1409 51 1 634 1410
subst 1356 59 5 1411 1362
subst 1403 59 17 540 1412
mp 1402 1408 1413
intro 1414
mp 239 1415 610
intro 1416
mp 589 1401 1417
mp 234 1347 1418
= 451 137
imp 1420 89
all 1421
imp 1422 89
* 122 122
+ 1424 1
= 1425 1090
imp 1426 89
all 1427
imp 1428 89
imp 1429 1228
= 451 1109
imp 1431 89
all 1432
imp 1433 89
= 354 1109
imp 1435 89
all 1436
imp 1437 89
= 1111 348
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1438 1443
imp 1444 89
imp 1445 118
imp 1434 1446
all 1447
spec 471 122 540
spec 1448 5 1449
spec 1430 1 1450
* 122 17
+ 1452 1
= 1453 137
imp 1454 89
all 1455
imp 1456 89
= 451 1452
imp 1458 89
all 1459
imp 1460 89
* 137 122
= 1425 1462
imp 1463 89
all 1464
imp 1465 89
+ 1462 1
= 1467 5
imp 1468 89
all 1469
imp 1470 89
= 1425 5
imp 1472 89
all 1473
imp 1474 89
imp 1471 1475
imp 1466 1476
* 137 137
+ 1478 1
= 1479 17
imp 1480 89
all 1481
imp 1482 89
= 1479 5
imp 1484 89
all 1485
imp 1486 89
imp 118 1487
imp 1483 1488
all 1489
spec 135 345 540
spec 1490 69 1491
spec 1477 122 1492
= 25 17
imp 1494 89
all 1495
imp 1496 89
= 123 137
imp 1498 89
all 1499
imp 1500 89
* 137 5
= 1425 1502
imp 1503 89
all 1504
imp 1505 89
imp 131 1506
imp 1501 1507
= 138 1090
imp 1509 89
all 1510
imp 1511 89
* 1090 5
= 157 1513
imp 1514 89
all 1515
imp 1516 89
imp 118 1517
imp 1512 1518
all 1519
+ 1090 1
= 1521 122
imp 1522 89
all 1523
imp 1524 89
* 1090 17
+ 1526 1
= 1527 158
imp 1528 89
all 1529
imp 1530 89
imp 118 1531
imp 1525 1532
all 1533
all 1534
spec 167 5 540
spec 1535 17 1536
spec 1520 5 1537
spec 1508 5 1538
imp 127 89
= 138 5
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
= 8 137
imp 1546 89
all 1547
imp 1548 89
imp 1545 1549
spec 216 17 540
spec 1550 5 1551
mp 1540 1552 540
mp 776 1539 1553
spec 102 5 540
mp 1497 1554 1555
mp 1461 1493 1556
= 69 122
= 1452 1
imp 1559 1471
spec 120 69 540
spec 1560 122 1561
mp 1558 1562 540
mp 1457 1557 1563
mp 1423 1451 1564
mp 1039 1565 540
intro 1566
gen 1567
mp 1041 1419 1568
mp 490 1569 1366
mp 89 540 1570
intro 1571
all 1308
spec 1346 5 540
mp 408 1574 540
= 1425 137
imp 1576 89
all 1577
imp 1578 89
= 1479 1090
imp 1580 89
all 1581
imp 1582 89
imp 1227 1544
imp 1583 1584
spec 1448 17 1449
spec 1585 1 1586
= 1425 1452
imp 1588 89
all 1589
imp 1590 89
= 1479 1462
imp 1592 89
all 1593
imp 1594 89
imp 1471 1487
imp 1595 1596
* 1090 1090
+ 1598 1
= 1599 17
imp 1600 89
all 1601
imp 1602 89
= 1599 5
imp 1604 89
all 1605
imp 1606 89
imp 118 1607
imp 1603 1608
all 1609
spec 135 450 540
spec 1610 69 1611
spec 1597 122 1612
= 123 122
imp 1614 89
all 1615
imp 1616 89
= 138 137
imp 1618 89
all 1619
imp 1620 89
= 1479 1502
imp 1622 89
all 1623
imp 1624 89
imp 1544 1625
imp 1621 1626
= 1521 1090
imp 1628 89
all 1629
imp 1630 89
= 1527 1513
imp 1632 89
all 1633
imp 1634 89
imp 118 1635
imp 1631 1636
all 1637
+ 1109 1
= 1639 122
imp 1640 89
all 1641
imp 1642 89
* 1109 17
+ 1644 1
= 1645 158
imp 1646 89
all 1647
imp 1648 89
imp 118 1649
imp 1643 1650
all 1651
all 1652
spec 167 17 540
spec 1653 17 1654
spec 1638 17 1655
spec 1627 5 1656
spec 102 17 540
mp 1617 1657 1658
mp 127 1659 540
mp 1591 1613 1660
mp 1457 1661 1563
mp 1579 1587 1662
mp 1039 1663 540
intro 1664
gen 1665
mp 1573 1575 1666
mp 653 1667 540
mp 89 540 1668
intro 1669
mp 210 1572 1670
intro 1671
dne 1672
mp 89 540 1673
intro 1674
gen 1675
mp 237 540 1676
intro 1677
dne 1678
intro 1679
mp 297 1680 694
intro 1681
mp 234 1682 702
intro 1683
mp 300 1684 710
intro 1685
mp 238 1686 715
intro 1687
mp 303 1688 540
mp 89 540 1689
intro 1690
gen 1691
mp 305 1342 1692
intro 1693
dne 1694
intro 1695
dne 1696
intro 1697
mp 477 540 540
intro 1699
intro 1700
mp 479 540 1701
intro 1702
dne 1703
mp 477 1698 1704
intro 1705
mp 479 540 699
intro 1707
dne 1708
mp 234 1706 1709
intro 1710
mp 480 1711 540
intro 1712
mp 482 1340 1713
intro 1714
gen 1715
mp 486 1267 1716
intro 1717
spec 343 1 540
spec 342 5 1719
= 460 122
imp 1721 89
all 1722
imp 1723 89
spec 191 17 540
+ 348 1
= 1726 122
imp 1727 89
all 1728
imp 1729 89
= 415 1123
imp 1731 89
all 1732
imp 1733 89
+ 1123 1
= 1735 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 1166
imp 1734 1740
* 203 203
spec 1212 1742 1213
spec 1741 17 1743
mp 464 540 540
intro 1745
intro 1746
mp 466 540 1747
intro 1748
dne 1749
mp 464 1744 1750
= 1726 450
imp 1752 89
all 1753
imp 1754 89
= 1735 1424
imp 1756 89
all 1757
imp 1758 89
imp 1475 1739
imp 1759 1760
= 1081 17
imp 1762 89
all 1763
imp 1764 89
= 1081 5
imp 1766 89
all 1767
imp 1768 89
imp 118 1769
imp 1765 1770
all 1771
spec 135 1742 540
spec 1772 345 1773
spec 1761 17 1774
= 1735 158
imp 1776 89
all 1777
imp 1778 89
imp 196 1779
imp 780 1780
= 460 137
imp 1782 89
all 1783
imp 1784 89
* 374 17
+ 1786 1
= 1787 1502
imp 1788 89
all 1789
imp 1790 89
imp 118 1791
imp 1785 1792
all 1793
* 414 17
+ 1795 1
= 1796 158
imp 1797 89
all 1798
imp 1799 89
imp 118 1800
imp 419 1801
all 1802
all 1803
spec 167 203 540
spec 1804 5 1805
spec 1794 203 1806
spec 1781 5 1807
mp 297 1808 540
mp 297 1809 540
mp 1755 1775 1810
mp 455 1811 540
mp 1730 1751 1812
mp 1724 1725 1813
intro 1814
mp 298 1720 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
mp 472 1718 1821
intro 1822
imp 467 624
imp 1278 1824
spec 445 5 540
spec 1825 1 1826
mp 408 1827 540
mp 373 1828 540
intro 1829
gen 1830
intro 1831
gen 1832
mp 449 1823 1833
intro 1834
imp 131 89
imp 1836 624
spec 339 5 540
spec 1837 1 1838
= 179 17
imp 1840 89
all 1841
imp 1842 89
spec 191 5 540
= 451 17
imp 1845 89
all 1846
imp 1847 89
= 179 450
imp 1849 89
all 1850
imp 1851 89
= 460 1424
imp 1853 89
all 1854
imp 1855 89
imp 1475 571
imp 1856 1857
spec 1301 345 1302
spec 1858 5 1859
spec 441 5 540
mp 408 1861 540
mp 1852 1860 1862
= 451 345
imp 1864 89
all 1865
imp 1866 89
= 1425 450
imp 1868 89
all 1869
imp 1870 89
imp 1139 1475
imp 1871 1872
spec 1490 1155 1491
spec 1873 5 1874
= 1425 69
imp 1876 89
all 1877
imp 1878 89
imp 131 1879
imp 127 1880
spec 1535 1 1536
spec 165 5 1882
spec 1881 1 1883
mp 118 1884 540
mp 118 1885 540
mp 1867 1875 1886
mp 366 540 540
intro 1888
intro 1889
mp 372 540 1890
intro 1891
dne 1892
mp 366 1887 1893
mp 1848 1863 1894
mp 1843 1844 1895
intro 1896
mp 210 1839 1897
intro 1898
intro 1899
gen 1900
gen 1901
mp 446 1835 1902
intro 1903
s 920
+ 1905 1
= 1906 345
imp 1907 89
all 1908
imp 1909 89
= 7 1905
imp 1911 89
all 1912
imp 1913 89
* 51 17
s 1915
= 179 1916
imp 1917 89
all 1918
imp 1919 89
+ 1916 1
= 1921 5
imp 1922 89
all 1923
imp 1924 89
imp 1925 196
imp 1920 1926
s 55
spec 574 1928 575
spec 1927 1155 1929
= 203 1928
= 6 1
imp 1932 196
spec 120 203 540
spec 1933 1928 1934
= 1 1905
= 1905 1
spec 15 1 540
spec 14 51 1938
+ 5 51
= 1 1940
= 1940 1
s 864
+ 5 0
s 1944
= 1945 203
add0 1
law 1947
refl 1943
law 1949
subst 1946 864 1 1948 1950
addS 1 0
law 1952
subst 1942 1943 203 1951 1953
refl 977
law 1955
subst 1941 977 203 1954 1956
= 1905 203
spec 56 1 540
refl 1928
law 1960
subst 1958 55 1 1959 1961
subst 1937 203 977 1957 1962
subst 1937 977 278 1939 1963
subst 1936 1928 278 1964 1961
subst 1932 977 278 1939 1957
subst 1932 278 1928 1965 1966
mp 1931 1935 1967
mp 1914 1930 1968
= 1921 450
imp 1970 89
all 1971
imp 1972 89
imp 1139 1925
imp 1973 1974
* 51 122
s 1976
+ 1977 1
= 1978 17
imp 1979 89
all 1980
imp 1981 89
= 1978 5
imp 1983 89
all 1984
imp 1985 89
imp 118 1986
imp 1982 1987
all 1988
spec 135 1928 540
spec 1989 1155 1990
spec 1975 1155 1991
= 1921 69
imp 1993 89
all 1994
imp 1995 89
imp 118 1996
imp 423 1997
imp 408 1998
= 1921 158
imp 2000 89
all 2001
imp 2002 89
imp 118 2003
imp 423 2004
imp 1278 2005
all 2006
all 2007
spec 435 51 540
spec 2008 1 2009
spec 2007 1 2010
spec 1999 1 2011
mp 234 2012 540
spec 1381 1 1386
mp 1379 2014 1388
mp 234 2015 540
mp 282 2013 2016
spec 102 1 540
mp 102 2017 2018
mp 1910 1992 2019
= 1155 1155
= 345 1
imp 2022 1139
spec 120 1155 540
spec 2023 1155 2024
refl 1155
law 2026
mp 2021 2025 2027
mp 358 2020 2028
mp 1910 1969 2029
intro 2030
gen 2031
mp 442 1904 2032
intro 2033
= 425 1795
imp 2035 89
all 2036
imp 2037 89
* 1090 122
s 2039
+ 2040 1
* 1091 122
= 2041 2042
imp 2043 89
all 2044
imp 2045 89
+ 2042 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
= 2041 5
imp 2052 89
all 2053
imp 2054 89
imp 2051 2055
imp 2046 2056
* 1109 137
s 2058
+ 2059 1
= 2060 17
imp 2061 89
all 2062
imp 2063 89
= 2060 5
imp 2065 89
all 2066
imp 2067 89
imp 118 2068
imp 2064 2069
all 2070
* 374 5
s 158
spec 135 2073 540
spec 2071 2072 2074
spec 2057 70 2075
+ 156 51
+ 2077 1
= 2078 1795
imp 2079 89
all 2080
imp 2081 89
= 425 2077
imp 2083 89
all 2084
imp 2085 89
+ 2039 51
= 2041 2087
imp 2088 89
all 2089
imp 2090 89
+ 2087 1
= 2092 5
imp 2093 89
all 2094
imp 2095 89
imp 2096 2055
imp 2091 2097
+ 158 51
spec 2071 2099 2074
spec 2098 2072 2100
= 2073 2099
= 424 1
imp 2103 2055
spec 120 2073 540
spec 2104 2099 2105
* 5 122
+ 51 2107
= 1 2077
= 2077 1
+ 2107 51
* 17 137
+ 2112 1
+ 1 2112
= 2113 2114
spec 15 2107 540
spec 2115 51 2116
= 2077 977
* 137 1
* 1 137
= 2119 2120
spec 66 122 540
spec 2121 5 2122
refl 2099
law 2124
subst 2118 158 2107 2123 2125
subst 2110 2111 2108 2117 2126
subst 2109 2099 2108 2127 2125
s 2107
+ 2112 51
= 1 2130
= 2130 1
+ 2107 0
s 2133
+ 2112 0
s 2135
= 2136 203
add0 2107
law 2138
refl 2134
law 2140
subst 2137 2133 2107 2139 2141
addS 2107 0
law 2143
subst 2132 2134 2129 2142 2144
refl 2111
law 2146
subst 2131 2111 2129 2145 2147
= 424 203
refl 2073
law 2150
subst 2149 158 2107 2123 2151
subst 2103 2129 2111 2148 2152
subst 2103 2111 2108 2117 2153
subst 2103 2108 2099 2128 2154
mp 2102 2106 2155
mp 2086 2101 2156
+ 156 17
+ 2158 1
= 2159 1795
imp 2160 89
all 2161
imp 2162 89
= 2078 2158
imp 2164 89
all 2165
imp 2166 89
+ 2039 122
= 2092 2168
imp 2169 89
all 2170
imp 2171 89
+ 2168 1
= 2173 5
imp 2174 89
all 2175
imp 2176 89
imp 2177 2096
imp 2172 2178
+ 2058 51
+ 2180 1
= 2181 17
imp 2182 89
all 2183
imp 2184 89
= 2181 5
imp 2186 89
all 2187
imp 2188 89
imp 118 2189
imp 2185 2190
all 2191
+ 158 5
spec 135 2099 540
spec 2192 2193 2194
spec 2179 2072 2195
= 157 156
imp 2197 89
all 2198
imp 2199 89
+ 2039 1
= 2201 2039
imp 2202 89
all 2203
imp 2204 89
+ 2039 5
= 2092 2206
imp 2207 89
all 2208
imp 2209 89
imp 282 2210
imp 2205 2211
+ 2058 1
= 2213 2058
imp 2214 89
all 2215
imp 2216 89
+ 2058 17
+ 2218 1
+ 2058 5
= 2219 2220
imp 2221 89
all 2222
imp 2223 89
imp 118 2224
imp 2217 2225
all 2226
v n7
* 2228 1090
+ 2229 1
= 2230 122
imp 2231 89
all 2232
imp 2233 89
+ 2229 17
+ 2235 1
= 2236 145
imp 2237 89
all 2238
imp 2239 89
imp 118 2240
imp 2234 2241
all 2242
all 2243
spec 154 158 540
spec 2244 158 2245
spec 2227 51 2246
spec 2212 5 2247
spec 102 158 540
mp 2200 2248 2249
mp 423 2250 540
mp 2167 2196 2251
= 2193 2072
= 2158 1
imp 2254 2177
spec 120 2193 540
spec 2255 2072 2256
+ 5 2107
= 1 1795
= 1795 1
+ 51 122
* 2261 5
+ 51 137
* 2263 17
= 2264 1
+ 920 158
+ 1915 156
= 2267 1
+ 5 158
+ 17 156
= 2270 25
refl 2269
law 2272
subst 2271 158 2107 2123 2273
+ 1 156
= 2267 2275
spec 56 5 540
refl 2266
law 2278
subst 2276 920 5 2277 2279
subst 2268 2269 2258 2274 2280
* 2263 1
+ 55 2119
= 2282 2283
spec 943 122 944
spec 2284 5 2285
subst 2265 2266 2258 2281 2286
= 1795 1357
= 414 1
+ 122 51
+ 1 137
= 138 2291
spec 15 122 540
spec 2292 51 2293
+ 137 51
= 1 2295
= 2295 1
+ 122 0
s 2298
+ 137 0
s 2300
= 2301 203
add0 122
law 2303
refl 2299
law 2305
subst 2302 2298 122 2304 2306
addS 122 0
law 2308
subst 2297 2299 374 2307 2309
refl 2290
law 2311
subst 2296 2290 374 2310 2312
subst 2289 2290 2261 2294 2313
refl 2072
law 2315
subst 2288 374 2261 2314 2316
subst 2260 2262 2258 2287 2317
subst 2259 2072 2258 2318 2316
+ 2107 5
spec 2115 5 2116
= 2158 42
refl 2193
law 2323
subst 2322 158 2107 2123 2324
subst 2254 2320 2258 2321 2325
subst 2254 2258 2072 2319 2326
mp 2253 2257 2327
mp 2163 2252 2328
mp 2082 2157 2329
mp 2038 2076 2330
= 1092 137
imp 2332 89
all 2333
imp 2334 89
= 2047 1502
imp 2336 89
all 2337
imp 2338 89
imp 131 2339
imp 2335 2340
= 1111 1090
imp 2342 89
all 2343
imp 2344 89
= 1191 1513
imp 2346 89
all 2347
imp 2348 89
imp 118 2349
imp 2345 2350
all 2351
s 2228
+ 2353 1
= 2354 122
imp 2355 89
all 2356
imp 2357 89
* 2353 17
+ 2359 1
= 2360 158
imp 2361 89
all 2362
imp 2363 89
imp 118 2364
imp 2358 2365
all 2366
all 2367
spec 167 374 540
spec 2368 17 2369
spec 2352 5 2370
spec 2341 1 2371
mp 419 2372 540
mp 118 2373 540
mp 1800 2331 2374
intro 2375
intro 2376
intro 2377
gen 2378
gen 2379
gen 2380
gen 2381
mp 436 2034 2382
intro 2383
= 17 51
imp 2385 89
imp 1404 248
imp 2386 2387
imp 318 2388
spec 403 5 540
spec 2389 1 2390
mp 271 2391 540
= 51 5
spec 628 5 629
mp 408 2394 540
refl 5
law 2396
subst 495 5 51 540 2397
mp 2393 2395 2398
intro 2399
mp 399 2392 2400
spec 1405 1 1406
mp 196 2402 540
mp 197 2401 2403
intro 2404
intro 2405
intro 2406
gen 2407
gen 2408
mp 413 2384 2409
intro 2410
mp 244 540 540
intro 2412
intro 2413
mp 246 540 2414
intro 2415
dne 2416
spec 243 5 2417
mp 271 2418 540
mp 399 2419 540
mp 114 540 2420
intro 2421
intro 2422
intro 2423
intro 2424
gen 2425
gen 2426
mp 404 2411 2427
intro 2428
= 354 178
imp 2430 89
all 2431
imp 2432 89
s 178
+ 2434 1
= 2435 348
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 396 2445
all 2446
= 354 0
imp 2448 89
all 2449
imp 2450 89
= 278 348
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2451 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
ind 396
spec 2459 0 540
mp 337 2463 540
intro 2464
mp 2461 2462 2465
= 354 414
imp 2467 89
all 2468
imp 2469 89
s 414
+ 2471 1
= 2472 348
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 467 2482
spec 392 5 540
spec 2483 1 2484
mp 373 2485 540
mp 390 540 2486
intro 2487
gen 2488
mp 395 540 2489
intro 2490
dne 2491
intro 2492
gen 2493
mp 2447 2466 2494
mp 397 2429 2495
intro 2496
= 1726 178
imp 2498 89
all 2499
imp 2500 89
s 6
* 2502 2502
= 2435 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
spec 388 203 540
* 2434 2434
= 7 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 1739 2517
imp 2518 89
= 8 1123
imp 2520 89
all 2521
imp 2522 89
= 348 1
imp 2523 2524
imp 1739 2525
spec 224 1742 540
spec 2526 6 2527
= 380 5
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
= 8 374
imp 2534 89
all 2535
imp 2536 89
imp 2533 2537
spec 343 6 540
spec 2538 1742 2539
mp 2440 2540 540
mp 2501 2528 2541
mp 370 540 540
intro 2543
intro 2544
mp 372 540 2545
intro 2546
dne 2547
mp 370 2542 2548
spec 361 203 540
subst 2519 1742 6 2549 2550
mp 2510 2511 2551
intro 2552
mp 390 540 2553
intro 2554
spec 388 1 540
= 25 178
imp 2557 89
all 2558
imp 2559 89
imp 131 1139
imp 455 2561
= 1425 17
imp 2563 89
all 2564
imp 2565 89
imp 118 1475
imp 2566 2567
all 2568
spec 135 1155 540
spec 2569 5 2570
spec 2562 6 2571
mp 366 2572 1893
spec 112 5 540
mp 2560 2573 2574
mp 2433 540 2575
mp 2439 2576 540
intro 2577
mp 2442 2556 2578
intro 2579
mp 390 540 2580
intro 2581
mp 2440 2555 2582
intro 2583
dne 2584
intro 2585
gen 2586
gen 2587
mp 393 2497 2588
intro 2589
spec 102 1155 540
mp 358 540 2591
spec 352 1 540
mp 352 2592 2593
intro 2594
gen 2595
mp 362 2590 2596
intro 2597
s 1155
+ 1 1
+ 2599 2600
= 2601 1742
spec 350 2600 540
+ 5 5
+ 346 2604
= 2605 1
+ 1 1155
+ 1 2607
+ 51 2608
= 1 348
* 278 278
* 888 888
= 2612 1
+ 278 2607
spec 892 1 893
spec 891 2607 2615
* 1 278
+ 916 2617
* 51 888
* 5 888
+ 2619 2620
= 2621 1
+ 278 2617
+ 888 2620
= 2624 889
= 2620 1
+ 52 1155
* 5 51
+ 2628 345
+ 1 345
= 2629 2630
spec 53 1 540
refl 2627
law 2633
subst 2631 52 1 2632 2634
* 5 278
+ 2628 59
= 2636 2637
spec 74 1 540
spec 73 51 2639
spec 2638 1 2640
subst 2626 2627 2607 2635 2641
refl 2623
law 2643
subst 2625 2617 2607 2642 2644
+ 1 2620
= 2621 2646
= 2619 1
+ 330 920
= 2649 1
+ 51 55
+ 51 920
= 2652 278
refl 2651
law 2654
subst 2653 55 1 1959 2655
+ 1 920
= 2649 2657
refl 917
law 2659
subst 2658 330 51 906 2660
subst 2650 2651 278 2656 2661
spec 918 1 925
subst 2648 917 278 2662 2663
refl 2618
law 2665
subst 2647 916 278 2664 2666
subst 2622 2623 2614 2645 2667
spec 943 1 944
spec 942 278 2669
subst 2613 2618 2614 2668 2670
subst 2613 2614 2609 2616 2671
* 278 203
* 888 6
= 2674 940
refl 2673
law 2676
subst 2675 203 278 1966 2677
* 1 6
= 348 2679
refl 1742
law 2681
subst 2680 203 278 1966 2682
subst 2524 2673 2611 2678 2683
subst 2524 2611 2609 2672 2684
subst 2610 1742 2609 2685 2682
+ 51 1155
+ 2687 2600
+ 51 345
+ 2689 2604
= 2690 1
+ 1155 2600
+ 51 2692
+ 345 2604
+ 51 2694
= 2695 278
= 2694 1
+ 1155 1
+ 1 2698
+ 345 5
+ 5 2700
= 2701 8
= 354 2630
spec 15 1155 540
spec 2703 1 2704
refl 2699
law 2706
subst 2702 2698 2607 2705 2707
+ 345 8
+ 5 354
= 2709 2710
+ 450 8
+ 5 451
= 2712 2713
all 2714
spec 34 1155 540
spec 2715 1 2716
spec 2711 1 2717
subst 2697 2699 2608 2708 2718
refl 2693
law 2720
subst 2696 2692 2608 2719 2721
+ 2689 1
+ 51 354
= 2723 2724
spec 892 1155 893
spec 2725 2600 2726
subst 2691 2693 2609 2722 2727
+ 1 2604
= 2605 2729
= 346 1
+ 1155 51
spec 2703 51 2704
+ 345 51
= 1 2734
= 2734 1
+ 1155 0
s 2737
+ 345 0
s 2739
= 2740 203
add0 1155
law 2742
refl 2738
law 2744
subst 2741 2737 1155 2743 2745
addS 1155 0
law 2747
subst 2736 2738 2599 2746 2748
refl 2732
law 2750
subst 2735 2732 2599 2749 2751
subst 2731 2732 2687 2733 2752
refl 2601
law 2754
subst 2730 2599 2687 2753 2755
subst 2606 2688 2609 2728 2756
subst 2606 2609 1742 2686 2757
mp 2602 2603 2758
intro 2759
gen 2760
mp 353 2598 2761
intro 2762
imp 214 89
spec 339 1 540
spec 338 5 2765
mp 2764 2766 540
mp 196 540 2767
intro 2768
dne 2769
intro 2770
gen 2771
gen 2772
mp 344 2763 2773
intro 2774
spec 220 1 540
spec 219 5 2776
imp 1836 1063
spec 216 5 540
spec 2778 1 2779
mp 210 2780 540
mp 214 2777 2781
imp 1403 131
spec 120 5 540
spec 2783 1 2784
subst 241 1 5 540 633
mp 114 2785 2786
mp 118 540 2787
intro 2788
mp 249 2782 2789
intro 2790
gen 2791
gen 2792
mp 340 2775 2793
intro 2794
+ 324 0
= 2796 0
spec 327 0 540
= 2796 1
+ 0 0
add0 0
law 2801
= 2796 864
mul0 0
law 2804
refl 2796
law 2806
subst 2803 324 0 2805 2807
subst 2799 2800 0 2802 2808
mp 2797 2798 2809
intro 2810
mp 329 540 2811
= 844 330
spec 332 0 540
= 844 1
= 1 330
refl 330
law 2817
subst 2816 330 51 906 2818
subst 2815 51 330 2819 848
mp 2813 2814 2820
intro 2821
mp 334 2812 2822
intro 2823
mp 337 2795 2824
intro 2825
= 2119 17
imp 2827 89
all 2828
imp 2829 89
* 1090 1
= 2831 122
imp 2832 89
all 2833
imp 2834 89
* 137 59
= 2836 17
spec 2833 59 540
* 1090 69
= 2839 1
* 1502 1
* 1526 5
= 2842 1
= 2842 64
refl 2841
law 2845
subst 2844 1502 122 540 2846
subst 2843 310 17 540 2847
= 1 2842
* 1526 1
* 1090 70
= 2850 2851
* 1109 5
* 2853 1
* 1109 59
= 2854 2855
all 2856
spec 86 137 540
spec 2857 5 2858
spec 2852 1 2859
subst 2849 2841 2836 2860 2846
subst 2840 2841 17 2848 2861
mp 2837 2838 2862
intro 2863
mp 2835 540 2864
intro 2865
gen 2866
mp 313 540 2867
intro 2868
dne 2869
mp 2830 540 2870
intro 2871
gen 2872
mp 313 540 2873
intro 2874
dne 2875
intro 2876
intro 2877
gen 2878
gen 2879
gen 2880
mp 323 2826 2881
intro 2882
spec 260 1 540
mp 234 2884 540
mp 248 2885 540
imp 624 89
imp 234 2887
imp 2888 89
imp 2889 89
imp 490 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
spec 2893 1 540
spec 275 5 1350
mp 238 2897 540
= 0 5
spec 1373 5 1374
spec 1381 5 1386
mp 1379 2901 1388
mp 408 2902 540
mp 423 2900 2903
subst 495 5 0 540 2397
mp 2899 2904 2905
intro 2906
mp 273 2898 2907
mp 201 2908 603
intro 2909
mp 595 600 2910
mp 282 593 2911
mp 589 2912 612
mp 234 540 2913
spec 292 1 540
spec 291 5 2915
mp 238 2916 540
mp 273 2917 2907
mp 214 2777 2918
mp 249 2919 540
mp 297 2914 2920
intro 2921
mp 300 666 2922
intro 2923
mp 303 2896 2924
intro 2925
intro 2926
mp 249 540 540
intro 2928
intro 2929
mp 251 540 2930
intro 2931
dne 2932
mp 249 2927 2933
intro 2934
mp 240 540 540
intro 2936
intro 2937
mp 251 540 2938
intro 2939
dne 2940
mp 240 2935 2941
intro 2942
mp 252 540 540
intro 2944
intro 2945
mp 254 540 2946
intro 2947
dne 2948
mp 252 2943 2949
intro 2950
mp 254 540 668
intro 2952
dne 2953
mp 238 2951 2954
intro 2955
mp 255 2956 540
mp 2895 540 2957
intro 2958
gen 2959
mp 257 2886 2960
intro 2961
dne 2962
intro 2963
intro 2964
gen 2965
mp 309 2883 2966
intro 2967
+ 158 1
= 2969 17
imp 2970 89
all 2971
imp 2972 89
= 123 158
imp 2974 89
all 2975
imp 2976 89
= 138 156
imp 2978 89
all 2979
imp 2980 89
= 157 5
imp 2982 89
all 2983
imp 2984 89
imp 2985 1544
imp 2981 2986
= 1521 17
imp 2988 89
all 2989
imp 2990 89
= 1521 5
imp 2992 89
all 2993
imp 2994 89
imp 118 2995
imp 2991 2996
all 2997
spec 135 17 540
spec 2998 70 2999
spec 2987 5 3000
= 138 1502
imp 3002 89
all 3003
imp 3004 89
imp 282 3005
spec 288 17 540
spec 3006 1 3007
mp 282 3008 606
mp 2977 3001 3009
= 158 1
imp 3011 2985
spec 120 70 540
spec 3012 5 3013
mp 268 3014 540
mp 2973 3010 3015
intro 3016
* 17 0
mul0 17
law 3019
= 158 310
refl 70
law 3022
subst 3021 1 0 540 3023
subst 3011 3018 0 3020 3024
= 1 158
subst 3026 70 5 540 3023
subst 1403 70 0 3025 3027
mp 272 540 3028
intro 3029
mp 202 3017 3030
mp 127 540 3031
intro 3032
gen 3033
mp 270 540 3034
intro 3035
dne 3036
intro 3037
intro 3038
gen 3039
gen 3040
mp 293 2968 3041
intro 3042
* 17 51
+ 3044 1
= 3045 69
imp 3046 89
all 3047
imp 3048 89
= 25 3044
imp 3050 89
all 3051
imp 3052 89
* 122 51
= 123 3054
imp 3055 89
all 3056
imp 3057 89
+ 3054 1
= 3059 5
imp 3060 89
all 3061
imp 3062 89
imp 3063 131
imp 3058 3064
= 138 17
imp 3066 89
all 3067
imp 3068 89
imp 118 1544
imp 3069 3070
all 3071
spec 135 5 540
spec 3072 2628 3073
spec 3065 59 3074
= 5 2628
spec 2783 2628 2784
= 1 3044
refl 2628
law 3079
subst 3078 2628 5 1410 3080
mp 3076 3077 3081
mp 3053 3075 3082
= 3059 158
imp 3084 89
all 3085
imp 3086 89
imp 282 3087
imp 1617 3088
= 157 1502
imp 3090 89
all 3091
imp 3092 89
imp 118 3093
imp 1621 3094
all 3095
spec 1535 5 1536
spec 3096 51 3097
spec 3089 1 3098
mp 1497 3099 1555
mp 282 3100 540
mp 3049 3083 3101
intro 3102
gen 3103
gen 3104
mp 289 3043 3105
intro 3106
spec 266 1 540
subst 238 5 0 540 540
mp 265 3108 3109
mp 201 540 3110
intro 3111
intro 3112
intro 3113
gen 3114
gen 3115
mp 277 3107 3116
intro 3117
spec 49 1 540
* 0 5
= 1 3120
refl 48
law 3122
subst 3121 48 5 540 3123
subst 1403 48 0 3119 3124
mp 272 540 3125
intro 3126
gen 3127
mp 264 540 3128
intro 3129
dne 3130
intro 3131
gen 3132
mp 267 3118 3133
intro 3134
imp 495 89
imp 3136 89
imp 240 3137
imp 3138 89
imp 3139 89
imp 490 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
spec 3143 1 540
mp 249 2936 540
intro 3147
mp 252 666 3148
intro 3149
mp 255 3146 3150
intro 3151
mp 3145 540 3152
intro 3153
dne 3154
intro 3155
intro 3156
gen 3157
mp 244 697 3158
intro 3159
mp 247 540 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
mp 261 3135 3166
intro 3167
+ 17 51
+ 3169 1
= 3170 1940
imp 3171 89
all 3172
imp 3173 89
+ 137 5
+ 3175 1
= 3176 18
imp 3177 89
all 3178
imp 3179 89
imp 3180 3069
all 3181
spec 176 5 540
spec 3182 1 3183
spec 174 51 3184
= 179 1940
imp 3186 89
all 3187
imp 3188 89
= 3170 178
imp 3190 89
all 3191
imp 3192 89
+ 2290 1
= 3194 374
imp 3195 89
all 3196
imp 3197 89
= 3194 5
imp 3199 89
all 3200
imp 3201 89
imp 571 3202
imp 3198 3203
+ 2295 1
= 3205 17
imp 3206 89
all 3207
imp 3208 89
= 3205 5
imp 3210 89
all 3211
imp 3212 89
imp 118 3213
imp 3209 3214
all 3215
spec 135 1940 540
spec 3216 6 3217
spec 3204 977 3218
= 1940 6
= 3169 1
imp 3221 3202
spec 120 1940 540
spec 3222 6 3223
= 1 178
= 178 1
= 25 42
spec 15 5 540
spec 3227 51 3228
= 1 3169
+ 17 0
s 3231
= 3232 203
add0 5
law 3234
refl 1945
law 3236
subst 3233 1944 5 3235 3237
addS 5 0
law 3239
subst 3221 1945 6 3238 3240
refl 1940
law 3242
subst 3230 1940 6 3241 3243
subst 3226 1940 888 3229 3244
refl 6
law 3246
subst 3225 6 888 3245 3247
subst 3221 888 6 3248 3229
mp 3220 3224 3249
mp 3193 3219 3250
= 7 1940
imp 3252 89
all 3253
imp 3254 89
spec 1298 977 1303
mp 183 3256 540
= 203 977
spec 1933 977 1934
subst 1941 977 278 1939 1956
subst 1932 278 977 3260 1966
mp 3258 3259 3261
mp 3255 3257 3262
mp 3189 3251 3263
mp 3174 3185 3264
intro 3265
gen 3266
gen 3267
mp 228 3168 3268
intro 3269
spec 1301 1 1302
spec 573 5 3271
imp 1404 571
imp 131 3273
spec 220 5 540
spec 3274 1 3275
mp 118 3276 540
mp 197 3277 540
mp 196 3272 3278
mp 214 3279 540
mp 1843 1844 3280
intro 3281
dne 3282
intro 3283
intro 3284
gen 3285
gen 3286
mp 225 3270 3287
intro 3288
spec 208 1 540
mp 202 3290 540
spec 417 1 540
+ 414 5
= 3293 1
= 1 143
refl 145
law 3296
subst 3295 145 17 540 3297
subst 1279 17 145 3298 1393
= 3293 138
subst 495 5 203 540 2397
+ 1 122
+ 51 3302
+ 122 203
+ 137 6
= 1 3305
= 3305 1
+ 122 278
+ 137 888
= 3309 1
+ 51 123
+ 51 3175
= 3312 278
spec 2292 1 2293
refl 3311
law 3315
subst 3313 123 3302 3314 3316
+ 137 278
+ 51 138
= 3318 3319
+ 1090 8
+ 5 1521
= 3321 3322
all 3323
spec 34 122 540
spec 3324 51 3325
spec 3320 1 3326
subst 3310 3311 3303 3317 3327
= 3305 138
refl 3304
law 3330
subst 3329 203 278 1966 3331
subst 3307 3308 3303 3328 3332
subst 3306 3304 3303 3333 3331
+ 2261 1
+ 2263 5
= 3336 1
+ 2263 1
= 3338 3319
spec 892 122 893
spec 3339 1 3340
subst 3337 3311 3303 3317 3341
= 3293 13
refl 460
law 3344
subst 3343 374 2261 2314 3345
subst 3294 3335 3303 3342 3346
subst 3294 3303 3304 3334 3347
subst 3300 203 5 3301 3348
subst 3294 145 17 3299 3349
mp 564 3292 3350
intro 3351
mp 419 540 3352
intro 3353
gen 3354
mp 206 3291 3355
intro 3356
dne 3357
mp 567 540 3358
intro 3359
= 122 1
= 122 123
= 1 2298
add0 17
law 3364
refl 3231
law 3366
subst 3363 3231 17 3365 3367
subst 3362 0 1 753 3368
subst 3361 25 5 540 3369
mp 37 540 3370
intro 3371
dne 3372
mp 567 540 3373
intro 3374
mp 202 3360 3375
intro 3376
dne 3377
mp 567 540 3378
intro 3379
gen 3380
mp 117 540 3381
intro 3382
dne 3383
intro 3384
intro 3385
gen 3386
gen 3387
mp 221 3289 3388
intro 3389
= 8 178
imp 3391 89
all 3392
imp 3393 89
imp 341 3394
all 3395
imp 216 3396
all 3397
imp 107 89
= 8 0
imp 3400 89
all 3401
imp 3402 89
imp 3399 3403
all 3404
ind 216
mp 107 540 579
intro 3407
dne 3408
intro 3409
gen 3410
mp 3405 3406 3411
= 25 374
imp 3413 89
all 3414
imp 3415 89
= 8 414
imp 3417 89
all 3418
imp 3419 89
spec 185 1 540
spec 184 17 3421
spec 1550 1 540
= 415 6
imp 3424 89
all 3425
imp 3426 89
imp 1544 3427
spec 185 17 540
spec 3428 1 3429
mp 131 3430 540
subst 1166 203 5 3301 3431
mp 567 540 3432
intro 3433
mp 1836 3423 3434
mp 1063 3422 3435
subst 3420 203 5 3301 3436
mp 3416 540 3437
intro 3438
gen 3439
mp 206 3291 3440
intro 3441
dne 3442
mp 3394 540 3443
intro 3444
spec 107 6 540
subst 2537 0 1 753 3446
mp 3394 540 3447
intro 3448
mp 202 3445 3449
intro 3450
dne 3451
intro 3452
gen 3453
intro 3454
gen 3455
mp 3398 3412 3456
mp 217 3390 3457
intro 3458
= 203 0
imp 3460 89
= 6 203
imp 3462 89
all 3463
imp 3464 89
imp 3461 3465
imp 208 3466
all 3467
= 0 0
imp 3469 89
= 0 203
imp 3471 89
all 3472
imp 3473 89
imp 3470 3474
ind 208
mp 3469 540 602
intro 3477
dne 3478
intro 3479
mp 3475 3476 3480
= 203 203
spec 3463 1 540
refl 203
law 3484
mp 3482 3483 3485
intro 3486
intro 3487
intro 3488
gen 3489
mp 3468 3481 3490
mp 209 3459 3491
intro 3492
mp 196 3272 540
spec 120 1 540
spec 119 5 3495
subst 495 5 1 540 2397
mp 241 3496 3497
mp 214 3494 3498
mp 1843 1844 3499
intro 3500
intro 3501
gen 3502
gen 3503
mp 200 3493 3504
intro 3505
nz 1
law 3507
+ 5 203
= 3509 1944
+ 1 6
= 3511 864
= 6 0
imp 3512 3513
+ 1 178
= 3515 13
= 178 5
imp 3516 3517
all 3518
spec 46 203 540
spec 3519 0 3520
spec 3514 5 3521
+ 17 6
= 3523 1
+ 178 5
= 3525 1
= 1 3231
refl 1944
law 3528
subst 3527 1944 5 3235 3529
subst 3526 5 1944 3530 540
+ 51 13
= 1 3525
+ 51 17
+ 3534 5
= 3535 1
+ 51 18
= 3537 278
spec 3227 1 3228
refl 890
law 3540
subst 3538 8 13 3539 3541
+ 3534 1
+ 51 25
= 3543 3544
spec 892 5 893
spec 3545 1 3546
subst 3536 890 3532 3542 3547
= 3525 13
refl 7
law 3550
subst 3549 6 888 3245 3551
subst 3526 889 3532 3548 3552
subst 3533 7 3532 3553 3551
+ 5 278
+ 17 888
= 3556 1
+ 17 278
= 3558 3544
+ 122 8
+ 5 123
= 3560 3561
all 3562
spec 34 5 540
spec 3563 51 3564
spec 3559 1 3565
subst 3557 890 3532 3542 3566
= 3523 25
refl 3509
law 3569
subst 3568 203 278 1966 3570
subst 3524 3555 3532 3567 3571
subst 3524 3532 7 3554 3572
subst 3524 7 1944 3531 3573
mp 3510 3522 3574
mp 3460 3508 3575
mp 89 540 3576
intro 3577
gen 3578
mp 189 540 3579
intro 3580
dne 3581
intro 3582
gen 3583
mp 192 3506 3584
intro 3585
spec 1294 1 540
+ 374 5
= 3588 203
= 1 145
refl 25
law 3591
subst 3590 25 5 540 3592
subst 495 5 25 3593 2397
= 3588 1
+ 51 42
s 25
s 145
= 1 3598
= 3598 1
+ 42 51
+ 5 122
+ 3602 51
= 3603 1
+ 1 3534
= 3555 890
spec 34 1 540
spec 33 51 3607
spec 3606 17 3608
+ 1 3169
+ 5 2290
= 3611 8
= 123 3302
spec 15 17 540
spec 3613 51 3614
refl 3610
law 3616
subst 3612 3169 3534 3615 3617
+ 3602 1
= 3619 3561
spec 23 1 540
spec 22 17 3621
spec 3620 51 3622
subst 3604 3610 3605 3618 3623
subst 3604 3605 3596 3609 3624
s 42
= 1 3603
+ 42 0
s 3628
+ 3602 0
s 3630
= 3631 203
add0 42
law 3633
refl 3629
law 3635
subst 3632 3628 42 3634 3636
addS 42 0
law 3638
subst 3604 3629 3626 3637 3639
refl 3601
law 3641
subst 3627 3601 3626 3640 3642
= 3598 203
spec 3613 1 3614
refl 3597
law 3646
subst 3644 25 42 3645 3647
subst 3600 3626 3601 3643 3648
subst 3600 3601 3596 3625 3649
subst 3599 3597 3596 3650 3647
+ 2261 5
= 3652 1
+ 51 145
= 3654 278
refl 3544
law 3656
subst 3655 25 42 3645 3657
= 3335 3311
spec 892 17 893
spec 3659 1 3660
subst 3653 3544 3596 3658 3661
= 3588 13
= 374 1
= 1 2290
= 2290 1
= 2299 203
refl 3232
law 3668
subst 3667 3231 17 3365 3669
addS 17 0
law 3671
subst 3666 3232 178 3670 3672
refl 3169
law 3674
subst 3665 3169 178 3673 3675
subst 3664 3169 3534 3615 3676
refl 179
law 3678
subst 3663 178 3534 3677 3679
subst 3595 3543 3596 3662 3680
subst 3595 3596 3597 3651 3681
subst 3589 25 5 3594 3682
mp 180 3587 3683
intro 3684
mp 1296 540 3685
intro 3686
gen 3687
mp 117 540 3688
intro 3689
dne 3690
intro 3691
gen 3692
gen 3693
mp 186 3586 3694
intro 3695
spec 140 1 540
+ 123 5
= 3698 18
= 3176 123
= 3175 122
imp 3700 3701
+ 1090 17
+ 3703 1
= 3704 8
= 3703 5
imp 3705 3706
all 3707
spec 40 123 540
spec 3708 17 3709
spec 3702 5 3710
+ 3175 17
= 3712 1
+ 1 3602
+ 143 5
= 1 3715
= 3715 1
+ 17 137
+ 3718 5
= 3719 1
+ 5 3302
spec 3563 1 3564
spec 32 122 3722
+ 17 3175
= 3724 25
refl 3561
law 3726
subst 3725 123 3302 3314 3727
+ 3718 1
+ 17 138
= 3729 3730
= 169 3560
all 3732
spec 23 5 540
spec 3733 122 3734
spec 3731 1 3735
subst 3720 3561 3721 3728 3736
subst 3720 3721 3714 3723 3737
= 3715 13
spec 2292 5 2293
refl 169
law 3741
subst 3739 145 3602 3740 3742
subst 3717 3619 3714 3738 3743
subst 3716 169 3714 3744 3742
+ 3302 5
+ 5 137
+ 3747 17
= 3748 1
+ 1 145
+ 5 143
= 3751 8
refl 3750
law 3753
subst 3752 145 3602 3740 3754
+ 3747 1
+ 5 138
= 3756 3757
spec 22 122 3621
spec 3758 5 3759
subst 3749 3750 3714 3755 3760
= 3712 42
refl 3698
law 3763
subst 3762 123 3302 3314 3764
subst 3713 3746 3714 3761 3765
subst 3713 3714 169 3745 3766
subst 3713 169 18 540 3767
mp 3699 3711 3768
mp 124 3697 3769
intro 3770
mp 142 540 3771
intro 3772
gen 3773
mp 172 540 3774
intro 3775
dne 3776
intro 3777
gen 3778
gen 3779
gen 3780
mp 177 3696 3781
intro 3782
= 2201 156
imp 3784 89
all 3785
imp 3786 89
= 2213 2039
imp 3788 89
all 3789
imp 3790 89
+ 2107 2119
+ 2039 3792
= 3793 156
spec 3789 3792 540
+ 2112 64
+ 2058 3796
* 1 122
= 3797 3798
+ 1090 5
= 1 1090
+ 1109 17
= 1 3802
refl 3800
law 3804
subst 3803 3800 137 540 3805
refl 137
law 3807
subst 3801 137 3800 3806 3808
* 3802 5
+ 2112 3810
+ 2058 3811
* 3802 1
= 3812 3813
= 1 3175
refl 123
law 3816
subst 3815 123 17 540 3817
subst 1279 17 123 3818 1393
= 3812 1
* 1 1090
* 122 1090
+ 2107 3822
+ 3821 3823
+ 64 3824
* 3800 123
* 3802 3175
= 1 3827
= 3827 1
+ 5 1090
* 3830 3302
+ 17 1109
* 3832 3747
= 3833 1
+ 64 2107
+ 3821 3822
+ 3835 3836
+ 1354 2112
* 5 1109
* 137 1109
+ 3839 3840
+ 3838 3841
= 3842 1
+ 2107 3836
+ 64 3844
+ 2112 3841
+ 1354 3846
+ 1354 1
= 3847 3848
+ 3839 1
+ 2112 3850
+ 3839 2113
= 3851 3852
+ 3822 8
+ 3822 1
+ 5 3855
= 3854 3856
all 3857
spec 34 2107 540
spec 3858 3821 3859
spec 3853 3822 3860
refl 3845
law 3862
subst 3849 3844 3824 3861 3863
+ 3838 1
+ 1354 2113
= 3865 3866
* 17 122
+ 3868 5
+ 3869 1
+ 3868 8
= 3870 3871
all 3872
spec 23 64 540
spec 3873 2107 3874
spec 3867 3836 3875
subst 3843 3845 3825 3864 3876
* 5 3302
* 1090 3302
+ 3878 3879
* 17 3747
* 1109 3747
+ 3881 3882
= 3883 1
+ 3835 3879
+ 3838 3882
= 3886 3865
= 3882 1
+ 2831 2039
+ 2853 2058
= 3890 1
+ 3821 2039
+ 3839 2058
= 3893 3850
* 1109 1
* 1 1109
= 3895 3896
spec 66 1090 540
spec 3897 122 3898
refl 3892
law 3900
subst 3894 2039 3822 3899 3901
+ 1 2058
= 3890 3903
spec 3897 1 3898
refl 3889
law 3906
subst 3904 2831 3821 3905 3907
subst 3891 3892 3836 3902 3908
* 1109 8
+ 2853 3895
= 3910 3911
* 2228 8
* 2228 5
* 2228 1
+ 3914 3915
= 3913 3916
all 3917
spec 74 1090 540
spec 3918 1 3919
spec 3912 122 3920
subst 3888 3889 3836 3909 3921
refl 3885
law 3923
subst 3887 3879 3836 3922 3924
+ 1 3882
= 3883 3926
= 3881 1
+ 59 2107
+ 69 2112
= 3930 2114
refl 3929
law 3932
subst 3931 59 64 1360 3933
* 122 8
+ 158 310
= 3935 3936
all 3937
spec 74 5 540
spec 3938 1 3939
spec 72 122 3940
subst 3928 3929 3835 3934 3941
refl 3880
law 3943
subst 3927 3878 3835 3942 3944
subst 3884 3885 3837 3925 3945
* 3832 1
+ 70 3895
= 3947 3948
* 145 1
+ 310 59
= 3950 3951
all 3952
spec 80 5 540
spec 3953 1090 3954
spec 3949 3302 3955
subst 3834 3880 3837 3946 3956
subst 3834 3837 3825 3877 3957
* 3830 123
* 3832 3175
= 3960 3947
refl 3959
law 3962
subst 3961 123 3302 3314 3963
* 1 3175
= 3827 3965
+ 1 1109
= 1639 3967
spec 15 1090 540
spec 3968 5 3969
refl 3826
law 3971
subst 3966 3800 3830 3970 3972
subst 3829 3959 3831 3964 3973
subst 3829 3831 3825 3958 3974
subst 3828 3826 3825 3975 3972
+ 3821 2107
+ 64 3977
+ 3822 3978
+ 3839 2112
+ 1354 3980
+ 3840 3981
= 3982 1
+ 3822 3977
+ 64 3984
+ 3840 3980
+ 1354 3986
= 3987 3848
= 3986 1
+ 3822 2107
+ 3821 3990
+ 3840 2112
+ 3839 3992
= 3993 3850
+ 3840 1
+ 1 3840
= 3995 3996
spec 15 3822 540
spec 3997 2107 3998
refl 3991
law 4000
subst 3994 3990 3823 3999 4001
+ 3840 3850
+ 3839 3995
= 4003 4004
* 1090 2228
+ 4006 8
+ 4006 1
+ 5 4008
= 4007 4009
all 4010
spec 34 3822 540
spec 4011 3821 4012
spec 4005 2107 4013
subst 3989 3991 3824 4002 4014
refl 3985
law 4016
subst 3988 3984 3824 4015 4017
+ 3840 3848
+ 1354 3995
= 4019 4020
spec 4011 64 4012
spec 4021 3977 4022
subst 3983 3985 3825 4018 4023
* 3800 1
+ 2107 4025
+ 3822 4026
+ 3840 3811
= 4028 3995
= 3811 1
+ 64 3821
+ 2107 4031
+ 1354 3839
+ 2112 4033
= 4034 1
+ 2107 3821
+ 64 4036
+ 2112 3839
+ 1354 4038
= 4039 3848
spec 2115 3821 2116
refl 4037
law 4042
subst 4040 4036 3977 4041 4043
+ 2112 3848
= 4045 3866
spec 3858 64 3859
spec 4046 3821 4047
subst 4035 4037 3978 4044 4048
= 3811 2113
= 3810 1
* 3830 1
* 3832 5
= 4053 1
+ 59 2831
+ 69 2853
= 4056 1
+ 64 2831
+ 1354 2853
= 4059 3848
refl 4058
law 4061
subst 4060 2831 3821 3905 4062
+ 1 2853
= 4056 4064
refl 4055
law 4066
subst 4065 59 64 1360 4067
subst 4057 4058 4031 4063 4068
spec 3949 1 3955
subst 4054 4055 4031 4069 4070
= 3810 64
refl 4025
law 4073
subst 4072 3800 3830 3970 4074
subst 4051 4052 4031 4071 4075
refl 4026
law 4077
subst 4050 4025 4031 4076 4078
subst 4030 4032 3978 4049 4079
refl 4027
law 4081
subst 4029 4026 3978 4080 4082
+ 1 3811
= 3812 4084
+ 2039 4026
refl 4086
law 4087
subst 4085 2039 3822 3899 4088
subst 3820 4027 3979 4083 4089
subst 3820 3979 3825 4024 4090
subst 3820 3825 3826 3976 4091
subst 3814 123 17 3819 4092
subst 3799 3800 137 3809 4093
mp 3794 3795 4094
intro 4095
mp 3791 540 4096
intro 4097
gen 4098
mp 126 540 4099
intro 4100
dne 4101
mp 3787 540 4102
intro 4103
gen 4104
mp 141 540 4105
intro 4106
dne 4107
intro 4108
intro 4109
gen 4110
gen 4111
gen 4112
gen 4113
mp 168 3783 4114
intro 4115
+ 1090 122
+ 4117 1
= 4118 143
imp 4119 89
all 4120
imp 4121 89
+ 1109 137
+ 4123 1
= 4124 4117
imp 4125 89
all 4126
imp 4127 89
+ 4117 8
= 4129 143
spec 4126 8 540
+ 4123 18
= 4132 3302
+ 3802 1
= 4132 4134
= 4132 1
+ 122 1090
+ 5 4137
+ 1 4138
+ 3800 123
+ 3802 3175
= 1 4141
= 4141 1
+ 3830 3302
+ 3832 3747
= 4145 1
+ 1 4137
+ 5 4147
spec 32 4137 3722
+ 1090 3302
+ 5 4150
+ 1109 3747
+ 17 4152
= 4153 25
= 4152 1
+ 1 4117
+ 5 4123
= 4157 8
spec 3968 122 3969
refl 4156
law 4160
subst 4158 4117 4137 4159 4161
+ 1109 8
+ 5 1639
= 4163 4164
+ 2228 8
+ 2228 1
+ 5 4167
= 4166 4168
all 4169
spec 34 1090 540
spec 4170 1 4171
spec 4165 122 4172
subst 4155 4156 4147 4162 4173
refl 4151
law 4175
subst 4154 4150 4147 4174 4176
+ 3832 1
+ 17 1639
= 4178 4179
spec 3733 1090 3734
spec 4180 3302 4181
subst 4146 4151 4148 4177 4182
subst 4146 4148 4139 4149 4183
+ 3830 123
+ 3832 3175
= 4186 4178
refl 4185
law 4188
subst 4187 123 3302 3314 4189
+ 1 3175
= 4141 4191
refl 4140
law 4193
subst 4192 3800 3830 3970 4194
subst 4143 4185 4144 4190 4195
subst 4143 4144 4139 4184 4196
subst 4142 4140 4139 4197 4194
+ 4137 13
+ 137 1109
+ 5 17
+ 4200 4201
= 4202 1
+ 1 3830
+ 122 4204
+ 5 3832
+ 137 4206
= 4207 1
+ 122 3830
+ 1 4209
+ 137 3832
+ 5 4211
= 4212 8
+ 137 25
= 4214 3730
spec 3324 5 3325
spec 4215 1090 4216
refl 4210
law 4218
subst 4213 4209 4138 4217 4219
+ 137 8
= 4221 3757
spec 3324 1 3325
spec 4222 3830 4223
subst 4208 4210 4139 4220 4224
+ 1090 13
+ 122 4226
+ 1109 4201
+ 137 4228
= 4229 138
= 4228 1
+ 1 3800
+ 5 3802
= 4233 8
refl 4232
law 4235
subst 4234 3800 3830 3970 4236
spec 4165 5 4172
subst 4231 4232 4204 4237 4238
refl 4227
law 4240
subst 4230 4226 4204 4239 4241
+ 4200 1
+ 137 1639
= 4243 4244
+ 3800 1
= 4246 3321
all 4247
spec 23 122 540
spec 4248 1090 4249
spec 4245 13 4250
subst 4203 4227 4205 4242 4251
subst 4203 4205 4139 4225 4252
+ 4137 8
+ 4200 18
= 4255 4243
refl 4254
law 4257
subst 4256 8 13 3539 4258
+ 1 18
= 4132 4260
refl 4129
law 4262
subst 4261 4117 4137 4159 4263
subst 4136 4254 4199 4259 4264
subst 4136 4199 4139 4253 4265
subst 4136 4139 4140 4198 4266
subst 4135 123 17 3819 4267
subst 4133 3800 137 3809 4268
mp 4130 4131 4269
intro 4270
mp 4128 540 4271
intro 4272
gen 4273
mp 126 540 4274
intro 4275
dne 4276
mp 4122 540 4277
intro 4278
gen 4279
mp 141 540 4280
intro 4281
dne 4282
intro 4283
intro 4284
gen 4285
gen 4286
gen 4287
gen 4288
mp 155 4116 4289
intro 4290
= 4221 17
spec 1523 8 540
+ 1090 18
= 4294 1
= 4294 13
= 1 137
= 1 3703
refl 3175
law 4299
subst 4298 3175 122 540 4300
refl 122
law 4302
subst 4297 122 3175 4301 4303
+ 1 3747
+ 3703 5
= 1 4306
= 4306 1
+ 17 1090
+ 4309 5
= 4310 1
+ 5 2291
spec 32 137 3722
+ 17 3800
= 4314 25
+ 1 1090
= 1521 4316
spec 15 137 540
spec 4317 1 4318
refl 3757
law 4320
subst 4315 138 2291 4319 4321
+ 4309 1
+ 17 1521
= 4323 4324
spec 3733 137 3734
spec 4325 1 4326
subst 4311 3757 4312 4322 4327
subst 4311 4312 4305 4313 4328
= 4306 13
spec 4317 5 4318
refl 3176
law 4332
subst 4330 3175 3747 4331 4333
subst 4308 3756 4305 4329 4334
subst 4307 3176 4305 4335 4333
+ 137 13
+ 1090 4201
= 4338 1
+ 5 3703
= 4340 8
refl 4191
law 4342
subst 4341 3175 3747 4331 4343
all 4165
spec 34 137 540
spec 4345 1 4346
spec 3323 5 4347
subst 4339 4191 4305 4344 4348
= 4294 1521
refl 4221
law 4351
subst 4350 8 13 3539 4352
subst 4295 4337 4305 4349 4353
subst 4295 4305 3176 4336 4354
subst 4296 3175 122 4304 4355
subst 4295 123 17 3819 4356
mp 4292 4293 4357
intro 4358
mp 1525 540 4359
intro 4360
gen 4361
mp 126 540 4362
intro 4363
dne 4364
mp 3069 540 4365
intro 4366
gen 4367
mp 126 540 4368
intro 4369
dne 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
mp 136 4291 4376
intro 4377
= 1944 1
spec 116 0 540
= 3231 1
subst 4381 5 1 540 3235
mp 4379 4380 4382
intro 4383
intro 4384
gen 4385
gen 4386
mp 121 4378 4387
intro 4388
= 977 203
spec 110 51 540
= 1 6
subst 4392 203 278 1966 3485
subst 1942 278 203 4393 1939
mp 4390 4391 4394
intro 4395
gen 4396
mp 113 4389 4397
intro 4398
spec 105 1 540
spec 3 1 540
mp 3 4400 4401
intro 4402
gen 4403
mp 108 4399 4404
intro 4405
= 864 1
spec 100 0 540
mp 4407 4408 1948
intro 4409
gen 4410
mp 103 4406 4411
intro 4412
* 1 0
= 4414 0
spec 95 0 540
mul0 1
law 4417
mp 4415 4416 4418
intro 4419
gen 4420
mp 98 4413 4421
intro 4422
spec 90 51 540
mp 53 4424 2632
intro 4425
gen 4426
mp 93 4423 4427
intro 4428
* 69 203
* 5 203
* 17 4431
= 4430 4432
imp 84 4433
all 4434
* 59 0
* 5 4414
= 4436 4437
ind 84
* 69 0
= 4440 1
* 5 0
= 3018 70
= 1 4442
refl 4414
law 4445
subst 4444 4414 0 4418 4446
refl 4442
law 4448
subst 4443 0 4414 4447 4449
= 1 3018
mul0 5
law 4452
subst 4451 4442 0 4453 4449
subst 594 4442 4437 4450 4454
mul0 59
law 4456
subst 4441 0 4437 4455 4457
mp 4438 4439 4458
* 1452 6
= 4460 1
+ 82 69
* 1452 5
+ 4463 1452
= 4464 1
+ 83 69
* 122 69
+ 4467 1452
= 4468 1
+ 59 5
* 17 4470
+ 69 17
* 122 4472
= 4473 310
* 17 6
= 1 4475
mulS 5 1
law 4477
refl 4431
law 4479
subst 4476 4431 4470 4478 4480
refl 4471
law 4482
subst 4474 4470 4431 4481 4483
= 1 4473
+ 69 1
* 122 4486
+ 4467 310
= 4487 4488
* 137 8
+ 1502 2119
= 4490 4491
all 4492
spec 74 17 540
spec 4493 59 4494
spec 4489 5 4495
subst 4485 4471 4466 4496 4483
subst 4469 4471 4432 4484 4497
+ 1 1452
= 4464 4499
refl 4462
law 4501
subst 4500 82 83 540 4502
subst 4465 4466 4432 4498 4503
mulS 69 1
law 4505
subst 4461 4462 4432 4504 4506
intro 4507
gen 4508
mp 4435 4459 4509
gen 4510
gen 4511
mp 87 4429 4512
intro 4513
+ 122 17
* 4515 5
= 4516 1
* 1 18
* 5 4515
= 4519 1
+ 1357 64
+ 2107 1354
= 4522 1
+ 70 64
+ 158 1354
= 4525 2969
spec 66 1 540
spec 65 5 4527
refl 4524
law 4529
subst 4526 64 59 4528 4530
+ 1 1354
= 4522 4532
spec 65 17 4527
refl 4521
law 4535
subst 4533 1357 70 4534 4536
subst 4523 4524 77 4531 4537
* 5 123
+ 2107 59
= 4539 4540
spec 73 17 2639
spec 4541 5 4542
subst 4520 4521 77 4538 4543
* 4515 1
* 1 4515
= 4545 4546
spec 66 18 540
spec 4547 1 4548
subst 4517 4518 77 4544 4549
gen 4550
gen 4551
gen 4552
mp 81 4514 4553
intro 4554
* 17 3509
* 17 203
+ 69 4557
= 4556 4558
imp 72 4559
all 4560
* 5 864
+ 59 4442
= 4562 4563
ind 72
* 17 1944
= 4566 1
= 69 1
+ 59 0
+ 69 0
= 4570 4486
refl 4569
law 4572
subst 4571 0 4442 4454 4573
= 1 4570
add0 59
law 4576
subst 4575 4569 59 4577 4573
subst 4568 4569 4563 4574 4578
= 4566 70
refl 4562
law 4581
subst 4580 864 1 1948 4582
subst 4567 59 4563 4579 4583
mp 4564 4565 4584
* 122 3523
= 4586 1
* 17 9
s 18
* 122 4589
= 4590 1
+ 68 17
* 122 18
+ 4593 122
= 4594 1
+ 71 17
+ 1452 158
+ 4597 122
= 4598 1
+ 70 17
+ 69 4600
+ 158 122
+ 1452 4602
= 4603 1453
* 122 6
= 1 4605
mulS 17 1
law 4607
refl 4557
law 4609
subst 4606 4557 4600 4608 4610
refl 4601
law 4612
subst 4604 4600 4557 4611 4613
+ 4597 1
+ 1452 2969
= 4615 4616
+ 1462 5
+ 4618 1
+ 1462 8
= 4619 4620
all 4621
spec 23 69 540
spec 4622 70 4623
spec 4617 17 4624
subst 4599 4601 4558 4614 4625
= 4594 3302
refl 4592
law 4628
subst 4627 68 71 540 4629
subst 4595 4596 4558 4626 4630
mulS 17 8
law 4632
subst 4591 4592 4558 4631 4633
= 4586 310
addS 5 1
law 4636
refl 4556
law 4638
subst 4635 3509 9 4637 4639
subst 4587 4588 4558 4634 4640
intro 4641
gen 4642
mp 4561 4585 4643
gen 4644
gen 4645
mp 75 4555 4646
intro 4647
* 203 5
= 4431 4649
imp 65 4650
all 4651
= 4414 48
ind 65
= 4442 1
subst 3121 48 0 3119 3123
subst 4655 0 48 4656 4418
mp 4653 4654 4657
= 4475 1
= 4472 1
+ 64 5
* 6 17
= 1 4662
spec 62 1 540
spec 61 5 4664
refl 4649
law 4666
subst 4663 4649 4661 4665 4667
= 4472 42
refl 4470
law 4670
subst 4669 59 64 540 4671
subst 4660 4661 4649 4668 4672
subst 4659 4470 4649 4673 4478
intro 4674
gen 4675
mp 4652 4658 4676
gen 4677
mp 67 4648 4678
intro 4679
* 6 203
+ 4431 203
= 4681 4682
imp 61 4683
all 4684
* 203 0
+ 4414 0
= 4686 4687
ind 61
* 6 0
= 4690 1
+ 4442 0
= 1 4692
add0 4414
law 4694
refl 4687
law 4696
subst 4693 4687 4414 4695 4697
subst 594 4414 4687 4698 4447
mul0 203
law 4700
subst 4691 0 4687 4699 4701
mp 4688 4689 4702
* 178 6
= 4704 1
+ 58 6
* 178 5
+ 4707 178
= 4708 1
+ 60 6
+ 69 5
+ 4711 178
= 4712 1
+ 60 5
s 4714
+ 4711 17
s 4716
= 4717 1
+ 4470 1
s 4719
+ 4472 5
s 4721
= 4722 1
+ 4470 203
+ 4472 6
= 4725 3511
refl 4724
law 4727
subst 4726 4470 4431 4481 4728
= 1 4725
addS 4470 1
law 4731
subst 4730 4724 4720 4732 4728
subst 4723 4724 4682 4729 4733
= 4717 203
+ 4711 1
+ 4486 5
= 4736 4737
+ 1452 5
+ 4739 1
+ 1453 5
= 4740 4741
all 4742
spec 29 59 540
spec 4743 1 4744
spec 4738 5 4745
refl 4715
law 4747
subst 4735 4714 4719 4746 4748
subst 4718 4720 4682 4734 4749
addS 60 5
law 4751
subst 4713 4715 4682 4750 4752
= 4708 3515
refl 4706
law 4755
subst 4754 58 60 540 4756
subst 4709 4710 4682 4753 4757
mulS 6 1
law 4759
subst 4705 4706 4682 4758 4760
intro 4761
gen 4762
mp 4685 4703 4763
gen 4764
mp 63 4680 4765
intro 4766
* 51 203
= 4768 203
imp 56 4769
all 4770
* 51 0
= 4772 0
ind 56
mul0 51
law 4775
mp 4773 4774 4776
* 51 6
= 4778 1
+ 55 51
+ 920 51
= 4781 1
+ 55 0
s 4783
+ 920 0
s 4785
= 4786 1
subst 1958 55 1 540 1961
= 4786 203
add0 55
law 4790
refl 4784
law 4792
subst 4789 4783 55 4791 4793
subst 4787 1928 203 4788 4794
addS 55 0
law 4796
subst 4782 4784 203 4795 4797
mulS 51 1
law 4799
subst 4779 4780 203 4798 4800
intro 4801
gen 4802
mp 4771 4777 4803
mp 57 4767 4804
intro 4805
= 2628 1
+ 4414 1
+ 4442 5
= 4809 1
= 4809 13
refl 4808
law 4812
subst 4811 4414 0 4418 4813
subst 4810 2 1 4401 4814
mulS 1 0
law 4816
subst 4807 4808 1 4815 4817
gen 4818
mp 54 4806 4819
intro 4820
* 0 203
= 4822 0
imp 49 4823
all 4824
= 324 0
ind 49
mp 4826 4827 2805
* 0 6
= 4829 1
+ 48 0
+ 3120 0
= 4832 1
add0 48
law 4834
subst 4833 48 0 540 4835
mulS 0 1
law 4837
subst 4830 4831 0 4836 4838
intro 4839
gen 4840
mp 4825 4828 4841
mp 50 4821 4842
intro 4843
= 123 25
= 122 17
imp 4845 4846
= 138 8
= 137 5
imp 4848 4849
all 4850
spec 40 17 540
spec 4851 5 4852
spec 4847 1 4853
= 145 1
= 3602 1
spec 14 5 1938
subst 4856 13 8 4857 540
subst 4855 42 8 4858 3645
mp 36 4854 4859
intro 4860
gen 4861
gen 4862
gen 4863
mp 47 4844 4864
intro 4865
+ 17 203
= 4867 3509
imp 4868 37
imp 38 4869
all 4870
= 1944 864
imp 4872 114
ind 38
subst 4381 864 1 1948 540
subst 1403 1944 1 4875 3530
intro 4876
mp 4873 4874 4877
= 3597 9
inj 25 8
law 4880
+ 122 6
= 4882 1
subst 4883 3509 9 4637 540
= 1 4882
addS 17 1
law 4886
refl 4867
law 4888
subst 4885 4867 3597 4887 4889
subst 3600 4867 9 4884 4890
mp 4879 4881 4891
mp 36 540 4892
intro 4893
intro 4894
gen 4895
mp 4871 4878 4896
gen 4897
gen 4898
mp 41 4866 4899
intro 4900
+ 122 18
= 4902 1
+ 4515 5
= 4904 1
+ 4201 1
+ 17 122
+ 4907 1
+ 17 123
= 4908 4909
spec 3733 17 3734
spec 4910 1 4911
= 4904 13
spec 3613 5 3614
refl 19
law 4915
subst 4913 18 4201 4914 4916
subst 4905 4906 31 4912 4917
= 1 4904
+ 4515 1
+ 122 25
= 4920 4921
= 3176 4221
all 4923
spec 23 17 540
spec 4924 5 4925
spec 4922 1 4926
subst 4919 19 20 4927 4916
subst 4903 19 31 4918 4928
gen 4929
gen 4930
gen 4931
mp 35 4901 4932
intro 4933
+ 17 13
+ 145 17
= 1 4936
spec 4924 1 4925
spec 3732 5 4938
refl 26
law 4940
subst 4937 26 4935 4939 4941
= 4902 123
refl 20
law 4944
subst 4943 8 13 3539 4945
subst 4903 4935 26 4942 4946
subst 4905 20 26 4947 4927
gen 4948
gen 4949
gen 4950
mp 30 4934 4951
intro 4952
+ 18 203
+ 17 3509
= 4954 4955
imp 21 4956
all 4957
+ 8 0
+ 5 864
= 4959 4960
ind 21
+ 18 0
= 4963 1
= 18 25
= 1 1944
refl 864
law 4967
subst 4966 864 1 1948 4968
refl 8
law 4970
subst 4965 1 864 4969 4971
add0 8
law 4973
subst 4964 8 4960 4972 4974
mp 4961 4962 4975
+ 4515 6
= 4977 1
s 19
s 4904
= 4980 1
s 20
s 4902
= 4983 1
+ 17 9
+ 122 4589
= 4986 123
= 1 3523
subst 4988 3509 9 4637 3570
refl 4985
law 4990
subst 4987 9 3509 4989 4991
= 1 4986
addS 17 8
law 4994
subst 4993 4985 4982 4995 4991
subst 4984 4985 4955 4992 4996
= 4980 203
refl 4979
law 4999
subst 4998 19 20 540 5000
subst 4981 4982 4955 4997 5001
addS 18 1
law 5003
subst 4978 4979 4955 5002 5004
intro 5005
gen 5006
mp 4958 4976 5007
gen 5008
gen 5009
mp 24 4953 5010
intro 5011
+ 203 5
= 3509 5013
imp 14 5014
all 5015
= 864 2
ind 14
+ 0 5
= 1 5019
refl 2
law 5021
subst 5020 2 1 4401 5022
subst 4379 1 2 5023 1948
mp 5017 5018 5024
= 4589 1
s 13
+ 6 17
= 1 5028
spec 11 1 540
spec 10 5 5030
refl 5013
law 5032
subst 5029 5013 5027 5031 5033
= 4589 203
refl 9
law 5036
subst 5035 8 13 540 5037
subst 5026 5027 5013 5034 5038
subst 3524 9 5013 5039 4637
intro 5040
gen 5041
mp 5016 5025 5042
gen 5043
mp 16 5012 5044
intro 5045
+ 6 203
s 3509
= 5047 5048
imp 10 5049
all 5050
+ 203 0
= 5052 1943
ind 10
+ 6 0
= 5055 1
subst 3462 1 864 4969 3485
add0 203
law 5058
subst 5056 203 1943 5057 5059
mp 5053 5054 5060
+ 178 6
= 5062 1
s 7
s 3525
= 5065 1
s 9
s 4589
= 5068 203
refl 5067
law 5070
subst 5069 9 3509 4989 5071
= 5065 203
refl 5064
law 5074
subst 5073 7 9 540 5075
subst 5066 5067 5048 5072 5076
addS 6 1
law 5078
subst 5063 5064 5048 5077 5079
intro 5080
gen 5081
mp 5051 5061 5082
gen 5083
mp 12 5046 5084
intro 5085
+ 0 203
= 5087 203
imp 3 5088
all 5089
= 2800 0
ind 3
mp 5091 5092 2802
+ 0 6
= 5094 1
s 2
s 5019
= 5097 203
refl 5096
law 5099
subst 5098 2 1 540 5100
addS 0 1
law 5102
subst 5095 5096 203 5101 5103
intro 5104
gen 5105
mp 5090 5093 5106
mp 4 5086 5107"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → False) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))) :=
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
