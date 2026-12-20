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
+ 5 3
* 2 12
= 26 27
imp 28 7
all 29
imp 30 7
v n3
s 32
+ 33 3
= 34 12
imp 35 7
all 36
imp 37 7
v n4
s 39
+ 40 3
= 41 5
imp 42 7
all 43
imp 44 7
* 2 39
= 26 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 45 51
imp 52 7
imp 53 7
imp 25 54
imp 55 7
imp 56 7
all 57
imp 58 7
imp 38 59
= 34 5
imp 61 7
all 62
imp 63 7
imp 64 59
imp 60 65
imp 31 66
imp 25 67
all 68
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 2 5
imp 82 77
all 83
imp 84 77
all 85
= 5 1
= 25 5
imp 88 77
all 89
imp 90 77
imp 87 91
all 92
all 93
v n3
+ 95 1
= 96 17
imp 97 77
all 98
imp 99 77
= 96 5
imp 101 77
all 102
imp 103 77
imp 91 104
imp 100 105
all 106
all 107
all 108
v n4
+ 110 1
= 111 95
imp 112 77
all 113
imp 114 77
* 110 17
+ 116 1
* 95 5
= 117 118
imp 119 77
all 120
imp 121 77
imp 91 122
imp 115 123
all 124
all 125
all 126
all 127
s 17
+ 129 1
= 130 6
imp 131 77
all 132
imp 133 77
imp 91 134
all 135
all 136
= 1 0
imp 138 77
s 1
= 5 140
imp 141 77
all 142
imp 143 77
imp 139 144
all 145
imp 91 77
= 8 17
imp 148 77
all 149
imp 150 77
imp 147 151
all 152
all 153
imp 87 77
= 130 5
imp 156 77
all 157
imp 158 77
imp 155 159
imp 91 160
all 161
all 162
= 7 17
imp 164 77
all 165
imp 166 77
imp 147 167
all 168
all 169
imp 159 77
imp 171 151
all 172
all 173
s 95
+ 175 1
= 176 17
imp 177 77
all 178
imp 179 77
imp 180 77
s 39
+ 182 1
= 183 5
imp 184 77
all 185
imp 186 77
= 47 17
imp 188 77
all 189
imp 190 77
= 1 39
imp 192 77
= 1 5
imp 193 194
imp 191 195
all 196
imp 197 77
imp 187 198
imp 199 77
s 110
+ 201 1
= 202 5
imp 203 77
all 204
imp 205 77
* 182 110
= 8 207
imp 208 77
all 209
imp 210 77
imp 211 77
imp 206 212
imp 213 77
imp 214 77
imp 200 215
imp 216 77
imp 217 77
all 218
imp 219 77
hyp
= 176 5
imp 222 77
all 223
imp 224 77
* 182 95
= 8 226
imp 227 77
all 228
imp 229 77
imp 230 77
imp 225 231
imp 232 77
imp 233 77
imp 200 234
imp 235 77
spec 218 1 221
mp 200 221 221
mp 225 221 221
* 182 17
+ 240 1
= 241 226
imp 242 77
all 243
imp 244 77
= 8 240
imp 246 77
all 247
imp 248 77
= 25 226
imp 250 77
all 251
imp 252 77
+ 226 1
= 254 5
imp 255 77
all 256
imp 257 77
imp 258 91
imp 253 259
* 182 5
spec 108 1 221
spec 107 261 262
spec 260 240 263
mp 249 264 221
= 25 95
imp 266 77
all 267
imp 268 77
= 183 182
imp 270 77
all 271
imp 272 77
= 254 261
imp 274 77
all 275
imp 276 77
imp 104 277
imp 273 278
= 241 261
imp 280 77
all 281
imp 282 77
imp 91 283
imp 273 284
all 285
= 183 95
imp 287 77
all 288
imp 289 77
= 241 118
imp 291 77
all 292
imp 293 77
imp 91 294
imp 290 295
all 296
all 297
spec 127 182 221
spec 298 182 299
spec 286 5 300
spec 279 17 301
spec 80 182 221
mp 273 302 303
imp 206 77
= 8 110
imp 306 77
all 307
imp 308 77
imp 305 309
spec 173 17 221
spec 310 5 311
mp 181 312 221
mp 269 304 313
mp 245 265 314
mp 230 239 315
intro 316
mp 233 238 317
intro 318
mp 236 237 319
intro 320
mp 220 221 321
intro 322
mp 180 221 221
mp 220 221 324
intro 325
mp 181 323 326
intro 327
dne 328
intro 329
intro 330
intro 331
intro 332
gen 333
gen 334
gen 335
intro 336
imp 151 77
spec 169 1 221
spec 168 5 339
mp 338 340 221
mp 159 221 341
intro 342
dne 343
intro 344
gen 345
gen 346
mp 174 337 347
intro 348
imp 194 77
spec 162 1 221
spec 161 5 351
imp 104 77
= 8 95
imp 354 77
all 355
imp 356 77
imp 353 357
spec 153 5 221
spec 358 1 359
mp 147 360 221
mp 151 352 361
= 17 1
imp 363 104
spec 93 5 221
spec 364 1 365
refl 1
law 367
subst 194 1 5 221 368
mp 87 366 369
mp 91 221 370
intro 371
mp 350 362 372
intro 373
gen 374
gen 375
mp 170 349 376
intro 377
spec 145 1 221
mp 139 379 221
= 202 95
imp 381 77
all 382
imp 383 77
spec 382 1 221
+ 201 5
= 386 1
+ 95 5
= 1 95
+ 110 17
= 1 390
refl 388
law 392
subst 391 388 17 221 393
refl 17
law 395
subst 389 17 388 394 396
= 386 111
= 1 17
refl 5
law 400
subst 399 5 140 221 401
+ 1 95
+ 39 403
+ 95 140
+ 110 6
= 1 406
= 406 1
+ 39 1
+ 95 409
+ 39 5
+ 110 411
= 412 1
+ 39 96
+ 110 5
+ 39 415
= 416 409
+ 1 110
= 111 418
spec 15 95 221
spec 419 1 420
refl 414
law 422
subst 417 96 403 421 423
+ 110 409
+ 39 111
= 425 426
v n5
+ 428 8
+ 428 1
+ 5 430
= 429 431
all 432
spec 34 95 221
spec 433 39 434
spec 427 1 435
subst 413 414 404 424 436
= 406 111
= 6 1
+ 1 39
spec 15 1 221
spec 14 39 441
+ 5 39
= 1 443
= 443 1
+ 1 0
s 446
+ 5 0
s 448
= 449 140
add0 1
law 451
refl 447
law 453
subst 450 446 1 452 454
addS 1 0
law 456
subst 445 447 140 455 457
refl 440
law 459
subst 444 440 140 458 460
subst 439 440 409 442 461
refl 405
law 463
subst 438 140 409 462 464
subst 408 410 404 437 465
subst 407 405 404 466 464
+ 39 95
+ 468 1
+ 39 110
+ 470 5
= 471 1
+ 470 1
= 473 426
+ 411 1
+ 39 8
= 475 476
all 477
spec 23 39 221
spec 478 95 479
spec 474 1 480
subst 472 414 404 424 481
= 386 13
= 201 1
+ 95 39
spec 419 39 420
+ 110 39
= 1 487
= 487 1
+ 95 0
s 490
+ 110 0
s 492
= 493 140
add0 95
law 495
refl 491
law 497
subst 494 490 95 496 498
addS 95 0
law 500
subst 489 491 175 499 501
refl 485
law 503
subst 488 485 175 502 504
subst 484 485 468 486 505
refl 176
law 507
subst 483 175 468 506 508
subst 387 469 404 482 509
subst 387 404 405 467 510
subst 398 140 5 402 511
subst 387 388 17 397 512
mp 177 385 513
intro 514
mp 384 221 515
intro 516
gen 517
mp 143 380 518
intro 519
dne 520
mp 180 221 521
intro 522
= 17 5
= 95 1
= 95 96
subst 194 1 0 221 368
= 1 490
+ 17 0
add0 17
law 530
refl 529
law 532
subst 528 529 17 531 533
subst 526 0 1 527 534
subst 525 25 5 221 535
mp 524 221 536
intro 537
dne 538
mp 180 221 539
intro 540
mp 139 523 541
intro 542
dne 543
mp 180 221 544
intro 545
gen 546
mp 90 221 547
intro 548
dne 549
intro 550
intro 551
gen 552
gen 553
mp 163 378 554
intro 555
= 8 129
imp 557 77
all 558
imp 559 77
imp 171 560
all 561
imp 153 562
all 563
imp 85 77
= 8 0
imp 566 77
all 567
imp 568 77
imp 565 569
all 570
ind 153
spec 85 1 221
mp 85 221 573
intro 574
dne 575
intro 576
gen 577
mp 571 572 578
= 25 175
imp 580 77
all 581
imp 582 77
= 8 201
imp 584 77
all 585
imp 586 77
spec 136 1 221
spec 135 17 588
= 111 5
imp 590 77
all 591
imp 592 77
imp 593 77
imp 594 309
spec 595 1 221
= 202 6
imp 597 77
all 598
imp 599 77
imp 593 600
spec 136 17 221
spec 601 1 602
mp 104 603 221
subst 206 140 5 402 604
mp 180 221 605
intro 606
mp 353 596 607
mp 357 589 608
subst 587 140 5 402 609
mp 583 221 610
intro 611
gen 612
mp 143 380 613
intro 614
dne 615
mp 560 221 616
intro 617
= 8 175
imp 619 77
all 620
imp 621 77
spec 85 6 221
subst 622 0 1 527 623
mp 560 221 624
intro 625
mp 139 618 626
intro 627
dne 628
intro 629
gen 630
intro 631
gen 632
mp 564 579 633
mp 154 556 634
intro 635
= 140 0
imp 637 77
= 6 140
imp 639 77
all 640
imp 641 77
imp 638 642
imp 145 643
all 644
= 0 0
imp 646 77
= 0 140
imp 648 77
all 649
imp 650 77
imp 647 651
ind 145
refl 0
law 654
mp 646 221 655
intro 656
dne 657
intro 658
mp 652 653 659
= 140 140
spec 640 1 221
refl 140
law 663
mp 661 662 664
intro 665
intro 666
intro 667
gen 668
mp 645 660 669
mp 146 636 670
intro 671
= 176 129
imp 673 77
all 674
imp 675 77
spec 674 1 221
+ 175 5
= 678 140
= 1 388
refl 25
law 681
subst 680 25 5 221 682
subst 399 5 25 683 401
= 678 1
+ 1 17
+ 39 686
s 25
s 388
= 1 689
= 689 1
+ 686 39
+ 5 95
+ 693 39
= 694 1
+ 39 17
+ 1 696
+ 5 409
= 698 476
spec 34 1 221
spec 33 39 700
spec 699 17 701
+ 17 39
+ 1 703
+ 5 485
= 705 8
= 96 403
spec 15 17 221
spec 707 39 708
refl 704
law 710
subst 706 703 696 709 711
+ 693 1
+ 5 96
= 713 714
spec 23 1 221
spec 22 17 716
spec 715 39 717
subst 695 704 697 712 718
subst 695 697 687 702 719
s 686
= 1 694
+ 686 0
s 723
+ 693 0
s 725
= 726 140
add0 686
law 728
refl 724
law 730
subst 727 723 686 729 731
addS 686 0
law 733
subst 695 724 721 732 734
refl 692
law 736
subst 722 692 721 735 737
= 689 140
spec 707 1 708
refl 688
law 741
subst 739 25 686 740 742
subst 691 721 692 738 743
subst 691 692 687 720 744
subst 690 688 687 745 742
+ 696 1
+ 468 5
= 748 1
+ 39 25
+ 39 388
= 751 409
refl 750
law 753
subst 752 25 686 740 754
= 469 414
spec 478 17 479
spec 756 1 757
subst 749 750 687 755 758
= 678 13
= 175 1
= 1 485
= 485 1
s 529
= 491 140
refl 764
law 766
subst 765 529 17 531 767
addS 17 0
law 769
subst 763 764 129 768 770
refl 703
law 772
subst 762 703 129 771 773
subst 761 703 696 709 774
refl 130
law 776
subst 760 129 696 775 777
subst 685 747 687 759 778
subst 685 687 688 746 779
subst 679 25 5 684 780
mp 131 677 781
intro 782
mp 676 221 783
intro 784
gen 785
mp 90 221 786
intro 787
dne 788
intro 789
gen 790
gen 791
mp 137 672 792
intro 793
* 428 95
+ 795 1
= 796 116
imp 797 77
all 798
imp 799 77
v n6
* 801 110
+ 802 1
= 803 795
imp 804 77
all 805
imp 806 77
* 5 95
* 110 1
+ 808 809
+ 795 810
= 811 116
spec 805 810 221
* 17 110
+ 814 52
+ 802 815
* 1 95
= 816 817
+ 428 5
= 1 428
+ 801 17
= 1 821
refl 819
law 823
subst 822 819 110 221 824
refl 110
law 826
subst 820 110 819 825 827
* 821 5
+ 814 829
+ 802 830
* 821 1
= 831 832
= 1 415
refl 96
law 835
subst 834 96 17 221 836
subst 389 17 96 837 396
= 831 1
* 1 428
* 95 428
+ 808 841
+ 840 842
+ 52 843
* 819 96
* 821 415
= 1 846
= 846 1
+ 5 428
* 849 403
+ 17 801
+ 5 110
* 851 852
= 853 1
+ 52 808
+ 840 841
+ 855 856
* 5 17
+ 858 814
* 5 801
* 110 801
+ 860 861
+ 859 862
= 863 1
+ 808 856
+ 52 865
+ 814 862
+ 858 867
+ 858 1
= 868 869
+ 860 1
+ 814 871
+ 814 1
+ 860 873
= 872 874
+ 841 8
+ 841 1
+ 5 877
= 876 878
all 879
spec 34 808 221
spec 880 840 881
spec 875 841 882
refl 866
law 884
subst 870 865 843 883 885
+ 859 1
+ 858 873
= 887 888
* 17 95
+ 890 5
+ 891 1
+ 890 8
= 892 893
all 894
spec 23 52 221
spec 895 808 896
spec 889 856 897
subst 864 866 844 886 898
* 5 403
* 428 403
+ 900 901
* 17 852
* 801 852
+ 903 904
= 905 1
+ 855 901
+ 859 904
= 908 887
= 904 1
* 428 1
+ 911 795
* 801 5
+ 913 802
= 914 1
+ 840 795
+ 860 802
= 917 871
* 801 1
* 1 801
= 919 920
spec 54 428 221
spec 921 95 922
refl 916
law 924
subst 918 795 841 923 925
+ 1 802
= 914 927
spec 921 1 922
refl 912
law 930
subst 928 911 840 929 931
subst 915 916 856 926 932
* 801 8
+ 913 919
= 934 935
v n7
* 937 8
* 937 5
* 937 1
+ 939 940
= 938 941
all 942
spec 62 428 221
spec 943 1 944
spec 936 95 945
subst 910 912 856 933 946
refl 907
law 948
subst 909 901 856 947 949
+ 1 904
= 905 951
= 903 1
+ 47 808
+ 57 814
+ 1 814
= 955 956
* 1 17
= 58 958
spec 54 5 221
spec 959 1 960
refl 954
law 962
subst 957 47 52 961 963
* 95 8
* 95 1
+ 118 966
= 965 967
all 968
spec 62 5 221
spec 969 1 970
spec 60 95 971
subst 953 954 855 964 972
refl 902
law 974
subst 952 900 855 973 975
subst 906 907 857 950 976
* 851 1
+ 58 919
= 978 979
* 388 1
+ 966 47
= 981 982
all 983
spec 68 5 221
spec 984 428 985
spec 980 403 986
subst 854 902 857 977 987
subst 854 857 844 899 988
* 849 96
* 851 415
= 991 978
refl 990
law 993
subst 992 96 403 421 994
* 1 415
= 846 996
+ 801 1
+ 1 801
= 998 999
spec 15 428 221
spec 1000 5 1001
refl 845
law 1003
subst 997 819 849 1002 1004
subst 848 990 850 995 1005
subst 848 850 844 989 1006
subst 847 845 844 1007 1004
+ 840 808
+ 52 1009
+ 841 1010
+ 860 814
+ 858 1012
+ 861 1013
= 1014 1
+ 841 1009
+ 52 1016
+ 861 1012
+ 858 1018
= 1019 869
= 1018 1
+ 841 808
+ 840 1022
+ 861 814
+ 860 1024
= 1025 871
+ 861 1
+ 1 861
= 1027 1028
spec 15 841 221
spec 1029 808 1030
refl 1023
law 1032
subst 1026 1022 842 1031 1033
+ 861 871
+ 860 1027
= 1035 1036
* 428 937
+ 1038 8
+ 1038 1
+ 5 1040
= 1039 1041
all 1042
spec 34 841 221
spec 1043 840 1044
spec 1037 808 1045
subst 1021 1023 843 1034 1046
refl 1017
law 1048
subst 1020 1016 843 1047 1049
+ 861 869
+ 858 1027
= 1051 1052
spec 1043 52 1044
spec 1053 1009 1054
subst 1015 1017 844 1050 1055
* 819 1
+ 808 1057
+ 841 1058
+ 861 830
= 1060 1027
= 830 1
+ 52 840
+ 808 1063
+ 858 860
+ 814 1065
= 1066 1
+ 808 840
+ 52 1068
+ 814 860
+ 858 1070
= 1071 869
= 873 956
spec 15 808 221
spec 1073 840 1074
refl 1069
law 1076
subst 1072 1068 1009 1075 1077
+ 814 869
= 1079 888
spec 880 52 881
spec 1080 840 1081
subst 1067 1069 1010 1078 1082
= 830 873
= 829 1
* 849 1
* 851 5
= 1087 1
+ 47 911
+ 57 913
= 1090 1
+ 52 911
+ 858 913
= 1093 869
refl 1092
law 1095
subst 1094 911 840 929 1096
+ 1 913
= 1090 1098
refl 1089
law 1100
subst 1099 47 52 961 1101
subst 1091 1092 1063 1097 1102
spec 980 1 986
subst 1088 1089 1063 1103 1104
= 829 52
refl 1057
law 1107
subst 1106 819 849 1002 1108
subst 1085 1086 1063 1105 1109
refl 1058
law 1111
subst 1084 1057 1063 1110 1112
subst 1062 1064 1010 1083 1113
refl 1059
law 1115
subst 1061 1058 1010 1114 1116
+ 1 830
= 831 1118
+ 795 1058
refl 1120
law 1121
subst 1119 795 841 923 1122
subst 839 1059 1011 1117 1123
subst 839 1011 844 1056 1124
subst 839 844 845 1008 1125
subst 833 96 17 838 1126
subst 818 819 110 828 1127
mp 812 813 1128
intro 1129
mp 807 221 1130
intro 1131
gen 1132
mp 99 221 1133
intro 1134
dne 1135
mp 800 221 1136
intro 1137
gen 1138
mp 114 221 1139
intro 1140
dne 1141
intro 1142
intro 1143
gen 1144
gen 1145
gen 1146
gen 1147
mp 128 794 1148
intro 1149
= 111 17
imp 1151 77
all 1152
imp 1153 77
= 430 95
imp 1155 77
all 1156
imp 1157 77
+ 110 8
= 1159 17
spec 1156 8 221
+ 428 18
= 1162 1
= 1162 13
= 1 110
+ 428 17
= 1 1166
refl 415
law 1168
subst 1167 415 95 221 1169
refl 95
law 1171
subst 1165 95 415 1170 1172
+ 1 852
+ 415 1
+ 1166 5
= 1 1176
= 1176 1
+ 852 1
+ 17 428
+ 1180 5
= 1181 1
+ 5 418
+ 95 8
= 1184 714
all 1185
spec 34 5 221
spec 1186 1 1187
spec 32 110 1188
+ 5 111
+ 17 819
= 1191 25
+ 1 428
= 430 1193
spec 15 110 221
spec 1194 1 1195
refl 1190
law 1197
subst 1192 111 418 1196 1198
+ 1180 1
+ 17 430
= 1200 1201
+ 388 1
= 1203 1184
all 1204
spec 23 5 221
spec 1205 110 1206
spec 1202 1 1207
subst 1182 1190 1183 1199 1208
subst 1182 1183 1174 1189 1209
= 1176 13
spec 1194 5 1195
refl 1175
law 1213
subst 1211 415 852 1212 1214
subst 1178 1179 1174 1210 1215
subst 1177 1175 1174 1216 1214
+ 110 13
+ 5 17
+ 428 1219
= 1220 1
+ 1 415
+ 5 1166
= 1223 8
refl 1222
law 1225
subst 1224 415 852 1212 1226
+ 801 8
+ 5 998
= 1228 1229
all 1230
spec 34 110 221
spec 1231 1 1232
spec 432 5 1233
subst 1221 1222 1174 1227 1234
= 1162 430
= 25 686
spec 15 5 221
spec 1237 1 1238
refl 1159
law 1240
subst 1236 8 13 1239 1241
subst 1163 1218 1174 1235 1242
subst 1163 1174 1175 1217 1243
subst 1164 415 95 1173 1244
subst 1163 96 17 838 1245
mp 1160 1161 1246
intro 1247
mp 1158 221 1248
intro 1249
gen 1250
mp 99 221 1251
intro 1252
dne 1253
mp 1154 221 1254
intro 1255
gen 1256
mp 99 221 1257
intro 1258
dne 1259
intro 1260
intro 1261
gen 1262
gen 1263
gen 1264
mp 109 1150 1265
intro 1266
= 448 1
spec 89 0 221
= 529 1
add0 5
law 1271
subst 1270 5 1 221 1272
mp 1268 1269 1273
intro 1274
intro 1275
gen 1276
gen 1277
mp 94 1267 1278
intro 1279
spec 83 1 221
spec 3 1 221
mp 3 1281 1282
intro 1283
gen 1284
mp 86 1280 1285
intro 1286
= 446 1
spec 78 0 221
mp 1288 1289 452
intro 1290
gen 1291
mp 81 1287 1292
intro 1293
* 57 140
* 5 140
* 17 1296
= 1295 1297
imp 72 1298
all 1299
* 47 0
* 1 0
* 5 1302
= 1301 1303
ind 72
* 57 0
= 1306 1
= 0 1
* 5 0
* 17 0
= 1310 58
= 1 1309
mul0 1
law 1313
refl 1302
law 1315
subst 1312 1302 0 1314 1316
refl 1309
law 1318
subst 1311 0 1302 1317 1319
= 1 1310
mul0 5
law 1322
subst 1321 1309 0 1323 1319
subst 1308 1309 1303 1320 1324
mul0 47
law 1326
subst 1307 0 1303 1325 1327
mp 1304 1305 1328
* 95 17
* 1330 6
= 1331 1
+ 70 57
* 1330 5
+ 1334 1330
= 1335 1
+ 71 57
* 95 57
+ 1338 1330
= 1339 1
+ 47 5
* 17 1341
+ 57 17
* 95 1343
= 1344 966
* 17 6
= 1 1346
mulS 5 1
law 1348
refl 1296
law 1350
subst 1347 1296 1341 1349 1351
refl 1342
law 1353
subst 1345 1341 1296 1352 1354
= 1 1344
+ 57 1
* 95 1357
+ 1338 966
= 1358 1359
* 110 8
* 110 5
+ 1362 809
= 1361 1363
all 1364
spec 62 17 221
spec 1365 47 1366
spec 1360 5 1367
subst 1356 1342 1337 1368 1354
subst 1340 1342 1297 1355 1369
+ 1 1330
= 1335 1371
refl 1333
law 1373
subst 1372 70 71 221 1374
subst 1336 1337 1297 1370 1375
mulS 57 1
law 1377
subst 1332 1333 1297 1376 1378
intro 1379
gen 1380
mp 1300 1329 1381
gen 1382
gen 1383
mp 75 1294 1384
intro 1385
+ 95 17
* 1387 5
= 1388 1
* 1 18
* 5 1387
= 1391 1
+ 958 52
+ 808 858
= 1394 1
+ 58 52
+ 118 858
+ 118 1
= 1397 1398
spec 54 1 221
spec 53 5 1400
refl 1396
law 1402
subst 1399 52 47 1401 1403
+ 1 858
= 1394 1405
spec 53 17 1400
refl 1393
law 1408
subst 1406 958 58 1407 1409
subst 1395 1396 65 1404 1410
* 5 96
+ 808 47
= 1412 1413
spec 62 1 221
spec 61 17 1415
spec 1414 5 1416
subst 1392 1393 65 1411 1417
* 1387 1
* 1 1387
= 1419 1420
spec 54 18 221
spec 1421 1 1422
subst 1389 1390 65 1418 1423
gen 1424
gen 1425
gen 1426
mp 69 1386 1427
intro 1428
+ 5 140
* 17 1430
* 17 140
+ 57 1432
= 1431 1433
imp 60 1434
all 1435
* 5 446
+ 47 1309
= 1437 1438
ind 60
* 17 448
= 1441 1
= 57 1
+ 47 0
+ 57 0
= 1445 1357
refl 1444
law 1447
subst 1446 0 1309 1324 1448
= 1 1445
add0 47
law 1451
subst 1450 1444 47 1452 1448
subst 1443 1444 1438 1449 1453
= 1441 58
refl 1437
law 1456
subst 1455 446 1 452 1457
subst 1442 47 1438 1454 1458
mp 1439 1440 1459
+ 17 6
* 95 1461
= 1462 1
* 17 9
s 18
* 95 1465
= 1466 1
+ 56 17
* 95 18
+ 1469 95
= 1470 1
+ 59 17
+ 1330 118
+ 1473 95
= 1474 1
+ 58 17
+ 57 1476
+ 118 95
+ 1330 1478
+ 1330 1
= 1479 1480
* 95 6
= 1 1482
mulS 17 1
law 1484
refl 1432
law 1486
subst 1483 1432 1476 1485 1487
refl 1477
law 1489
subst 1481 1476 1432 1488 1490
+ 1473 1
+ 1330 1398
= 1492 1493
* 110 95
+ 1495 5
+ 1496 1
+ 1495 8
= 1497 1498
all 1499
spec 23 57 221
spec 1500 58 1501
spec 1494 17 1502
subst 1475 1477 1433 1491 1503
= 1470 403
refl 1468
law 1506
subst 1505 56 59 221 1507
subst 1471 1472 1433 1504 1508
mulS 17 8
law 1510
subst 1467 1468 1433 1509 1511
= 1462 966
addS 5 1
law 1514
refl 1431
law 1516
subst 1513 1430 9 1515 1517
subst 1463 1464 1433 1512 1518
intro 1519
gen 1520
mp 1436 1460 1521
gen 1522
gen 1523
mp 63 1429 1524
intro 1525
* 140 5
= 1296 1527
imp 53 1528
all 1529
= 1302 36
ind 53
= 1309 1
* 0 5
= 1 1534
spec 37 1 221
refl 36
law 1537
subst 1535 36 0 1536 1538
subst 1533 0 36 1539 1314
mp 1531 1532 1540
= 1346 1
= 1343 1
+ 52 5
* 6 17
= 1 1545
spec 50 1 221
spec 49 5 1547
refl 1527
law 1549
subst 1546 1527 1544 1548 1550
= 1343 686
refl 1341
law 1553
subst 1552 47 52 221 1554
subst 1543 1544 1527 1551 1555
subst 1542 1341 1527 1556 1349
intro 1557
gen 1558
mp 1530 1541 1559
gen 1560
mp 55 1526 1561
intro 1562
* 6 140
+ 1296 140
= 1564 1565
imp 49 1566
all 1567
* 140 0
+ 1302 0
= 1569 1570
ind 49
* 6 0
= 1573 1
+ 1309 0
= 1 1575
add0 1302
law 1577
refl 1570
law 1579
subst 1576 1570 1302 1578 1580
subst 1308 1302 1570 1581 1317
mul0 140
law 1583
subst 1574 0 1570 1582 1584
mp 1571 1572 1585
* 129 6
= 1587 1
+ 46 6
* 129 5
+ 1590 129
= 1591 1
+ 48 6
+ 57 5
+ 1594 129
= 1595 1
+ 48 5
s 1597
+ 1594 17
s 1599
= 1600 1
+ 1341 1
s 1602
+ 1343 5
s 1604
= 1605 1
+ 1341 140
+ 1343 6
+ 1 6
= 1608 1609
refl 1607
law 1611
subst 1610 1341 1296 1352 1612
= 1 1608
addS 1341 1
law 1615
subst 1614 1607 1603 1616 1612
subst 1606 1607 1565 1613 1617
= 1600 140
+ 1594 1
+ 1357 5
= 1620 1621
+ 1330 5
+ 1623 1
+ 1480 5
= 1624 1625
all 1626
spec 29 47 221
spec 1627 1 1628
spec 1622 5 1629
refl 1598
law 1631
subst 1619 1597 1602 1630 1632
subst 1601 1603 1565 1618 1633
addS 48 5
law 1635
subst 1596 1598 1565 1634 1636
+ 1 129
= 1591 1638
refl 1589
law 1640
subst 1639 46 48 221 1641
subst 1592 1593 1565 1637 1642
mulS 6 1
law 1644
subst 1588 1589 1565 1643 1645
intro 1646
gen 1647
mp 1568 1586 1648
gen 1649
mp 51 1563 1650
intro 1651
* 39 140
= 1653 140
imp 44 1654
all 1655
* 39 0
= 1657 0
ind 44
mul0 39
law 1660
mp 1658 1659 1661
* 39 6
= 1663 1
+ 43 39
* 39 5
+ 1666 39
= 1667 1
+ 43 0
s 1669
+ 1666 0
s 1671
= 1672 1
s 43
s 1666
= 1675 140
refl 1674
law 1677
subst 1676 43 1 221 1678
= 1672 140
add0 43
law 1681
refl 1670
law 1683
subst 1680 1669 43 1682 1684
subst 1673 1674 140 1679 1685
addS 43 0
law 1687
subst 1668 1670 140 1686 1688
mulS 39 1
law 1690
subst 1664 1665 140 1689 1691
intro 1692
gen 1693
mp 1656 1662 1694
mp 45 1652 1695
intro 1696
* 5 39
= 1698 1
+ 1302 1
+ 1309 5
= 1701 1
= 1701 13
refl 1700
law 1704
subst 1703 1302 0 1314 1705
subst 1702 2 1 1282 1706
mulS 1 0
law 1708
subst 1699 1700 1 1707 1709
gen 1710
mp 42 1697 1711
intro 1712
* 0 140
= 1714 0
imp 37 1715
all 1716
* 0 0
= 1718 0
ind 37
mul0 0
law 1721
mp 1719 1720 1722
* 0 6
= 1724 1
+ 36 0
+ 1534 0
= 1727 1
add0 36
law 1729
subst 1728 36 0 221 1730
mulS 0 1
law 1732
subst 1725 1726 0 1731 1733
intro 1734
gen 1735
mp 1717 1723 1736
mp 38 1713 1737
intro 1738
+ 95 18
= 1740 1
+ 1387 5
= 1742 1
+ 1219 1
+ 17 95
+ 1745 1
+ 17 96
= 1746 1747
spec 1205 17 1206
spec 1748 1 1749
= 1742 13
spec 707 5 708
refl 19
law 1753
subst 1751 18 1219 1752 1754
subst 1743 1744 31 1750 1755
= 1 1742
+ 1387 1
+ 95 25
= 1758 1759
= 1175 1159
all 1761
spec 23 17 221
spec 1762 5 1763
spec 1760 1 1764
subst 1757 19 20 1765 1754
subst 1741 19 31 1756 1766
gen 1767
gen 1768
gen 1769
mp 35 1739 1770
intro 1771
+ 17 13
+ 388 17
= 1 1774
spec 1762 1 1763
spec 1204 5 1776
refl 26
law 1778
subst 1775 26 1773 1777 1779
= 1740 96
refl 20
law 1782
subst 1781 8 13 1239 1783
subst 1741 1773 26 1780 1784
subst 1743 20 26 1785 1765
gen 1786
gen 1787
gen 1788
mp 30 1772 1789
intro 1790
+ 18 140
+ 17 1430
= 1792 1793
imp 21 1794
all 1795
+ 8 0
+ 5 446
= 1797 1798
ind 21
+ 18 0
= 1801 1
= 18 25
= 1 448
refl 446
law 1805
subst 1804 446 1 452 1806
refl 8
law 1808
subst 1803 1 446 1807 1809
add0 8
law 1811
subst 1802 8 1798 1810 1812
mp 1799 1800 1813
+ 1387 6
= 1815 1
s 19
s 1742
= 1818 1
s 20
s 1740
= 1821 1
+ 17 9
+ 95 1465
= 1824 96
= 1 1461
refl 1430
law 1827
subst 1826 1430 9 1515 1828
refl 1823
law 1830
subst 1825 9 1430 1829 1831
= 1 1824
addS 17 8
law 1834
subst 1833 1823 1820 1835 1831
subst 1822 1823 1793 1832 1836
= 1818 140
refl 1817
law 1839
subst 1838 19 20 221 1840
subst 1819 1820 1793 1837 1841
addS 18 1
law 1843
subst 1816 1817 1793 1842 1844
intro 1845
gen 1846
mp 1796 1814 1847
gen 1848
gen 1849
mp 24 1791 1850
intro 1851
+ 140 5
= 1430 1853
imp 14 1854
all 1855
= 446 2
ind 14
+ 0 5
= 1 1859
refl 2
law 1861
subst 1860 2 1 1282 1862
subst 1268 1 2 1863 452
mp 1857 1858 1864
= 1461 1
= 1465 1
s 13
+ 6 17
= 1 1869
spec 11 1 221
spec 10 5 1871
refl 1853
law 1873
subst 1870 1853 1868 1872 1874
= 1465 140
refl 9
law 1877
subst 1876 8 13 221 1878
subst 1867 1868 1853 1875 1879
subst 1866 9 1853 1880 1515
intro 1881
gen 1882
mp 1856 1865 1883
gen 1884
mp 16 1852 1885
intro 1886
+ 6 140
s 1430
= 1888 1889
imp 10 1890
all 1891
+ 140 0
= 1893 447
ind 10
+ 6 0
= 1896 1
subst 639 1 446 1807 664
add0 140
law 1899
subst 1897 140 447 1898 1900
mp 1894 1895 1901
+ 129 6
= 1903 1
s 7
+ 129 5
s 1906
= 1907 1
s 9
s 1465
= 1910 140
refl 1909
law 1912
subst 1911 9 1430 1829 1913
= 1907 140
refl 1905
law 1916
subst 1915 7 9 221 1917
subst 1908 1909 1889 1914 1918
addS 6 1
law 1920
subst 1904 1905 1889 1919 1921
intro 1922
gen 1923
mp 1892 1902 1924
gen 1925
mp 12 1887 1926
intro 1927
+ 0 140
= 1929 140
imp 3 1930
all 1931
+ 0 0
= 1933 0
ind 3
add0 0
law 1936
mp 1934 1935 1937
+ 0 6
= 1939 1
s 2
s 1859
= 1942 140
refl 1941
law 1944
subst 1943 2 1 221 1945
addS 0 1
law 1947
subst 1940 1941 140 1946 1948
intro 1949
gen 1950
mp 1932 1938 1951
mp 4 1928 1952"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 + n3) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)) ∧ (∃ n4 : Nat, ((n3 + n4) = ((Nat.succ (Nat.succ 0)) * n0))))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)) ∧ (∃ n4 : Nat, ((n3 + n4) = ((Nat.succ (Nat.succ 0)) * n0))))))))))))) :=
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
