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
  peanis_table% "v n4
z
= 0 1
v n1
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n5
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 3
+ 15 7
v n6
= 16 17
imp 18 11
all 19
imp 20 11
v n2
* 9 22
+ 23 7
= 24 0
imp 25 11
imp 21 26
imp 27 11
imp 28 11
all 29
imp 30 11
imp 14 31
imp 32 11
imp 5 33
imp 34 11
= 7 1
imp 2 36
* 9 3
+ 38 7
v n3
= 39 40
imp 41 11
imp 21 42
imp 43 11
imp 44 11
all 45
imp 46 11
imp 14 47
imp 48 11
imp 37 49
imp 50 11
= 3 7
imp 51 52
imp 35 53
all 54
all 55
* 0 3
+ 40 57
* 0 7
+ 22 59
= 58 60
imp 61 11
all 62
imp 63 11
imp 64 11
all 65
imp 66 11
imp 67 52
imp 56 68
all 69
all 70
all 71"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 212 6
imp 219 80
all 220
imp 221 80
all 222
s 108
= 7 224
imp 225 80
all 226
imp 227 80
* 224 1
+ 229 5
= 230 17
imp 231 80
all 232
imp 233 80
imp 234 80
imp 228 235
imp 236 80
imp 237 80
all 238
imp 239 80
all 240
all 241
= 7 108
imp 243 80
all 244
imp 245 80
+ 66 1
= 247 108
imp 248 80
imp 246 249
imp 250 80
imp 251 80
all 252
imp 253 80
imp 254 80
all 255
imp 256 80
imp 216 257
all 258
all 259
= 17 0
= 5 0
imp 261 262
= 212 108
imp 264 80
all 265
imp 266 80
= 7 123
imp 268 80
all 269
imp 270 80
* 108 17
+ 272 1
= 273 123
imp 274 80
imp 271 275
imp 276 80
imp 277 80
all 278
imp 279 80
imp 267 280
imp 281 80
imp 263 282
imp 283 80
imp 251 284
all 285
all 286
all 287
all 288
imp 262 187
= 212 17
imp 291 80
all 292
imp 293 80
imp 294 254
imp 295 80
imp 290 296
imp 297 80
imp 298 80
all 299
imp 300 80
all 301
all 302
= 1 108
imp 261 304
* 108 1
+ 306 5
= 307 123
imp 308 80
all 309
imp 310 80
imp 311 80
imp 246 312
imp 313 80
imp 267 314
imp 315 80
imp 305 316
imp 317 80
imp 251 318
all 319
all 320
all 321
all 322
= 1 17
imp 262 324
= 7 17
imp 326 80
all 327
imp 328 80
+ 67 5
= 330 108
imp 331 80
all 332
imp 333 80
imp 334 80
imp 329 335
imp 336 80
imp 294 337
imp 338 80
imp 325 339
imp 340 80
imp 341 80
all 342
imp 343 80
all 344
all 345
imp 196 329
all 347
all 348
s 123
+ 350 1
v n5
s 352
= 351 353
imp 354 80
all 355
imp 356 80
* 350 5
+ 358 108
= 359 352
* 350 1
+ 361 17
= 362 352
imp 363 200
imp 360 364
imp 357 365
all 366
all 367
all 368
all 369
all 370
all 371
+ 224 1
= 373 352
imp 374 80
all 375
imp 376 80
* 123 108
+ 378 17
= 379 352
imp 380 80
imp 377 381
imp 382 80
= 7 352
imp 384 80
all 385
imp 386 80
* 123 5
+ 388 1
= 389 352
imp 390 80
imp 387 391
imp 392 80
= 108 5
= 17 1
imp 395 80
imp 394 396
imp 397 80
imp 393 398
imp 383 399
all 400
all 401
all 402
all 403
all 404
all 405
imp 318 251
imp 284 407
imp 267 408
all 409
all 410
all 411
all 412
imp 318 248
imp 284 414
all 415
all 416
all 417
all 418
= 25 66
imp 420 80
all 421
imp 422 80
imp 216 423
all 424
all 425
= 67 5
imp 427 80
all 428
imp 429 80
imp 188 104
imp 430 431
all 432
all 433
= 8 0
imp 435 80
all 436
imp 437 80
imp 438 187
all 439
= 306 17
imp 441 80
all 442
imp 443 80
= 306 18
imp 445 80
all 446
imp 447 80
= 306 5
imp 449 80
all 450
imp 451 80
imp 448 452
imp 444 453
all 454
all 455
all 456
imp 448 444
imp 452 458
all 459
all 460
all 461
+ 17 144
+ 0 306
= 463 464
imp 465 80
all 466
imp 467 80
imp 468 80
all 469
imp 470 80
imp 471 430
all 472
all 473
+ 17 123
* 352 5
+ 475 476
+ 17 108
* 352 1
+ 478 479
= 477 480
imp 481 80
all 482
imp 483 80
imp 484 80
all 485
imp 486 80
+ 123 476
+ 108 479
= 488 489
imp 490 80
all 491
imp 492 80
imp 493 80
all 494
imp 495 80
imp 487 496
all 497
all 498
all 499
all 500
+ 108 388
* 123 1
+ 17 503
= 502 504
imp 505 80
all 506
imp 507 80
imp 508 80
all 509
imp 510 80
+ 17 388
+ 108 503
= 512 513
imp 514 80
all 515
imp 516 80
imp 517 80
all 518
imp 519 80
imp 511 520
all 521
all 522
all 523
imp 496 487
all 525
all 526
all 527
all 528
imp 430 471
all 530
all 531
+ 108 17
+ 533 503
= 502 534
imp 535 80
all 536
imp 537 80
imp 538 80
all 539
imp 540 80
imp 541 452
imp 452 541
imp 543 80
imp 542 544
imp 545 80
all 546
all 547
all 548
+ 478 1
= 550 5
imp 551 80
all 552
imp 553 80
imp 182 554
imp 511 555
all 556
all 557
all 558
+ 5 108
= 165 560
imp 561 80
all 562
imp 563 80
imp 564 104
imp 511 565
all 566
all 567
all 568
= 165 108
imp 570 80
all 571
imp 572 80
imp 246 100
imp 573 574
imp 511 575
all 576
all 577
all 578
+ 108 476
+ 17 479
= 580 581
imp 582 80
all 583
imp 584 80
imp 585 80
all 586
imp 587 80
= 488 581
imp 589 80
all 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 588 595
imp 496 596
all 597
all 598
all 599
all 600
+ 123 306
= 463 602
imp 603 80
all 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 341 609
all 610
all 611
all 612
+ 17 306
= 463 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
all 621
all 622
* 0 5
+ 108 624
+ 17 48
= 625 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 100
imp 100 633
imp 635 80
imp 634 636
imp 637 80
all 638
all 639
= 123 0
= 5 108
imp 641 642
= 212 352
imp 644 80
all 645
imp 646 80
= 165 352
imp 648 80
all 649
imp 650 80
+ 479 17
= 652 123
imp 653 80
all 654
imp 655 80
imp 656 80
imp 651 657
imp 658 80
imp 647 659
imp 660 80
imp 643 661
imp 662 80
imp 641 324
+ 479 5
= 665 108
imp 666 80
all 667
imp 668 80
imp 669 80
imp 387 670
imp 671 80
imp 647 672
imp 673 80
imp 664 674
imp 675 80
v n6
* 677 5
+ 352 678
* 677 1
+ 123 680
= 679 681
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
imp 688 100
imp 100 688
imp 690 80
imp 689 691
imp 692 80
imp 676 693
imp 663 694
all 695
all 696
all 697
all 698
all 699
= 108 0
imp 701 187
= 212 123
imp 703 80
all 704
imp 705 80
= 389 108
imp 707 80
imp 387 708
imp 709 80
imp 710 80
all 711
imp 712 80
imp 706 713
imp 714 80
imp 702 715
imp 716 80
imp 717 80
all 718
= 247 123
imp 720 80
imp 246 721
imp 722 80
imp 723 80
all 724
imp 725 80
imp 294 726
imp 727 80
imp 290 728
imp 729 80
imp 730 80
all 731
imp 732 80
hyp
spec 302 5 734
spec 733 17 735
imp 641 187
= 7 677
imp 738 80
all 739
imp 740 80
+ 476 1
= 742 108
imp 743 80
imp 741 744
imp 745 80
imp 746 80
all 747
imp 748 80
imp 647 749
imp 750 80
imp 737 751
imp 752 80
imp 753 80
all 754
spec 733 108 735
= 108 17
= 352 0
= 1 123
imp 758 759
= 212 677
imp 761 80
all 762
imp 763 80
+ 680 5
= 765 352
imp 766 80
all 767
imp 768 80
imp 769 80
imp 741 770
imp 771 80
imp 764 772
imp 773 80
imp 760 774
imp 775 80
imp 776 80
all 777
= 1 352
imp 262 779
= 330 677
imp 781 80
all 782
imp 783 80
imp 784 80
imp 329 785
imp 786 80
imp 294 787
imp 788 80
imp 780 789
imp 790 80
imp 791 80
all 792
imp 793 80
spec 345 108 734
spec 794 123 795
= 123 108
= 677 0
imp 798 759
v n7
= 212 800
imp 801 80
all 802
imp 803 80
= 7 800
imp 805 80
all 806
imp 807 80
* 800 1
+ 809 5
= 810 352
imp 811 80
all 812
imp 813 80
imp 814 80
imp 808 815
imp 816 80
imp 804 817
imp 818 80
imp 799 819
imp 820 80
imp 821 80
all 822
spec 794 352 795
= 352 123
= 677 1
* 677 108
+ 827 5
* 800 123
+ 829 17
= 830 1
* 677 17
+ 832 5
* 800 108
+ 834 17
= 835 1
+ 832 1
imp 798 261
v n8
= 7 839
imp 840 80
all 841
imp 842 80
+ 834 1
= 844 352
imp 845 80
imp 843 846
imp 847 80
imp 848 80
all 849
imp 850 80
imp 804 851
imp 852 80
imp 838 853
imp 854 80
= 800 0
imp 856 701
= 212 839
imp 858 80
all 859
imp 860 80
v n9
= 7 862
imp 863 80
all 864
imp 865 80
* 839 123
+ 867 1
= 868 677
imp 869 80
imp 866 870
imp 871 80
imp 872 80
all 873
imp 874 80
imp 861 875
imp 876 80
imp 857 877
imp 878 80
imp 856 779
* 839 1
+ 881 5
= 882 677
imp 883 80
all 884
imp 885 80
imp 886 80
imp 843 887
imp 888 80
imp 861 889
imp 890 80
imp 880 891
imp 892 80
imp 893 845
imp 879 894
= 839 0
imp 896 262
= 212 862
imp 898 80
all 899
imp 900 80
v n10
= 7 902
imp 903 80
all 904
imp 905 80
* 862 17
+ 907 1
= 908 800
imp 909 80
imp 906 910
imp 911 80
imp 912 80
all 913
imp 914 80
imp 901 915
imp 916 80
imp 897 917
imp 918 80
= 1 677
imp 896 920
* 862 1
+ 922 5
= 923 800
imp 924 80
all 925
imp 926 80
imp 927 80
imp 866 928
imp 929 80
imp 901 930
imp 931 80
imp 921 932
imp 933 80
* 839 5
+ 935 1
= 936 677
imp 934 937
imp 919 938
all 939
= 273 839
imp 941 80
imp 271 942
imp 943 80
imp 944 80
all 945
imp 946 80
imp 267 947
imp 948 80
imp 263 949
imp 950 80
= 1 800
imp 261 952
= 307 839
imp 954 80
all 955
imp 956 80
imp 957 80
imp 246 958
imp 959 80
imp 267 960
imp 961 80
imp 953 962
imp 963 80
= 247 800
imp 964 965
imp 951 966
all 967
all 968
spec 418 123 734
spec 969 677 970
spec 940 17 971
spec 895 1 972
mp 855 973 734
mp 821 974 734
= 835 844
+ 800 935
+ 677 881
= 977 978
imp 979 80
all 980
imp 981 80
imp 982 80
all 983
imp 984 80
imp 985 100
imp 100 985
imp 987 80
imp 986 988
= 5 352
imp 798 990
= 165 800
imp 992 80
all 993
imp 994 80
+ 809 17
= 996 677
imp 997 80
all 998
imp 999 80
imp 1000 80
imp 995 1001
imp 1002 80
imp 804 1003
imp 1004 80
imp 991 1005
imp 1006 80
= 17 677
imp 856 1008
= 373 839
imp 1010 80
all 1011
imp 1012 80
+ 881 108
= 1014 800
imp 1015 80
all 1016
imp 1017 80
imp 1018 80
imp 1013 1019
imp 1020 80
imp 861 1021
imp 1022 80
imp 1009 1023
imp 1024 80
* 862 5
+ 839 1026
+ 800 922
= 1027 1028
imp 1029 80
all 1030
imp 1031 80
imp 1032 80
all 1033
imp 1034 80
imp 1035 395
imp 395 1035
imp 1037 80
imp 1036 1038
imp 1039 80
imp 893 1040
imp 1025 1041
= 5 800
imp 896 1043
= 165 862
imp 1045 80
all 1046
imp 1047 80
+ 922 17
= 1049 839
imp 1050 80
all 1051
imp 1052 80
imp 1053 80
imp 1048 1054
imp 1055 80
imp 901 1056
imp 1057 80
imp 1044 1058
imp 1059 80
* 902 5
+ 862 1061
* 902 1
+ 839 1063
= 1062 1064
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
all 1069
imp 1070 80
imp 1071 100
imp 100 1071
imp 1073 80
imp 1072 1074
imp 1075 80
imp 934 1076
imp 1060 1077
all 1078
= 862 0
= 5 839
imp 1080 1081
= 212 902
imp 1083 80
all 1084
imp 1085 80
= 165 902
imp 1087 80
all 1088
imp 1089 80
+ 1063 17
= 1091 862
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
imp 1090 1096
imp 1097 80
imp 1086 1098
imp 1099 80
imp 1082 1100
imp 1101 80
imp 1080 324
+ 1063 5
= 1104 108
imp 1105 80
all 1106
imp 1107 80
imp 1108 80
imp 906 1109
imp 1110 80
imp 1086 1111
imp 1112 80
imp 1103 1113
imp 1114 80
v n11
* 1116 5
+ 902 1117
* 1116 1
+ 123 1119
= 1118 1120
imp 1121 80
all 1122
imp 1123 80
imp 1124 80
all 1125
imp 1126 80
imp 1127 100
imp 100 1127
imp 1129 80
imp 1128 1130
imp 1131 80
imp 1115 1132
imp 1102 1133
all 1134
all 1135
= 902 0
imp 1137 642
= 212 1116
imp 1139 80
all 1140
imp 1141 80
= 165 1116
imp 1143 80
all 1144
imp 1145 80
+ 1119 17
= 1147 123
imp 1148 80
all 1149
imp 1150 80
imp 1151 80
imp 1146 1152
imp 1153 80
imp 1142 1154
imp 1155 80
imp 1138 1156
imp 1157 80
imp 1137 324
= 7 1116
imp 1160 80
all 1161
imp 1162 80
+ 1119 5
= 1164 108
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
imp 1163 1169
imp 1170 80
imp 1142 1171
imp 1172 80
imp 1159 1173
imp 1174 80
v n12
* 1176 5
+ 352 1177
* 1176 1
+ 123 1179
= 1178 1180
imp 1181 80
all 1182
imp 1183 80
imp 1184 80
all 1185
imp 1186 80
imp 1187 100
imp 100 1187
imp 1189 80
imp 1188 1190
imp 1191 80
imp 1175 1192
imp 1158 1193
all 1194
all 1195
all 1196
spec 699 677 734
spec 1197 352 1198
spec 1136 123 1199
spec 1079 5 1200
spec 1042 1 1201
mp 1007 1202 734
mp 821 1203 734
mp 986 734 734
intro 1205
intro 1206
mp 989 1204 1207
intro 1208
dne 1209
mp 985 1210 734
refl 833
law 1212
subst 976 5 1 1211 1213
subst 836 837 123 975 1214
= 830 996
imp 798 701
+ 829 1
= 1218 677
imp 1219 80
imp 843 1220
imp 1221 80
imp 1222 80
all 1223
imp 1224 80
imp 804 1225
imp 1226 80
imp 1217 1227
imp 1228 80
imp 856 641
* 839 352
+ 1231 1
= 1232 800
imp 1233 80
imp 866 1234
imp 1235 80
imp 1236 80
all 1237
imp 1238 80
imp 861 1239
imp 1240 80
imp 1230 1241
imp 1242 80
imp 856 187
imp 937 80
imp 866 1245
imp 1246 80
imp 1247 80
all 1248
imp 1249 80
imp 861 1250
imp 1251 80
imp 1244 1252
imp 1253 80
= 123 1
imp 1254 1255
imp 1243 1256
= 908 839
imp 1258 80
imp 906 1259
imp 1260 80
imp 1261 80
all 1262
imp 1263 80
imp 901 1264
imp 1265 80
imp 897 1266
imp 1267 80
imp 896 187
+ 1026 1
= 1270 800
imp 1271 80
imp 906 1272
imp 1273 80
imp 1274 80
all 1275
imp 1276 80
imp 901 1277
imp 1278 80
imp 1269 1279
imp 1280 80
imp 1281 100
imp 1268 1282
all 1283
spec 1284 108 734
spec 1257 17 1285
mp 1229 1286 734
mp 855 1287 734
refl 828
law 1289
subst 1216 108 17 1288 1290
subst 831 833 123 1215 1291
= 1 830
imp 856 920
= 882 800
imp 1295 80
all 1296
imp 1297 80
imp 1298 80
imp 843 1299
imp 1300 80
imp 861 1301
imp 1302 80
imp 1294 1303
imp 1304 80
imp 1305 1219
imp 1243 1306
imp 896 952
= 923 839
imp 1309 80
all 1310
imp 1311 80
imp 1312 80
imp 866 1313
imp 1314 80
imp 901 1315
imp 1316 80
imp 1308 1317
imp 1318 80
= 936 800
imp 1319 1320
imp 1268 1321
all 1322
= 273 862
imp 1324 80
imp 271 1325
imp 1326 80
imp 1327 80
all 1328
imp 1329 80
imp 267 1330
imp 1331 80
imp 263 1332
imp 1333 80
= 1 839
imp 261 1335
= 307 862
imp 1337 80
all 1338
imp 1339 80
imp 1340 80
imp 246 1341
imp 1342 80
imp 267 1343
imp 1344 80
imp 1336 1345
imp 1346 80
= 247 839
imp 1347 1348
imp 1334 1349
all 1350
all 1351
spec 418 352 734
spec 1352 677 1353
spec 1323 108 1354
spec 1307 5 1355
mp 1229 1356 734
mp 1007 1357 734
subst 1293 828 352 1358 1290
subst 826 828 123 1292 1359
mp 825 734 1360
intro 1361
gen 1362
mp 823 824 1363
intro 1364
dne 1365
mp 797 734 1366
intro 1367
gen 1368
mp 778 796 1369
intro 1370
dne 1371
mp 757 734 1372
intro 1373
gen 1374
mp 755 756 1375
intro 1376
dne 1377
mp 37 734 1378
intro 1379
gen 1380
mp 719 736 1381
intro 1382
dne 1383
intro 1384
intro 1385
gen 1386
gen 1387
gen 1388
intro 1389
imp 641 80
+ 108 678
+ 17 680
= 1392 1393
imp 1394 80
all 1395
imp 1396 80
imp 1397 80
all 1398
imp 1399 80
* 800 5
+ 123 1401
+ 17 809
= 1402 1403
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
all 1408
imp 1409 80
= 373 677
imp 1411 80
all 1412
imp 1413 80
imp 741 395
imp 1414 1415
imp 1410 1416
+ 108 935
+ 17 881
= 1418 1419
imp 1420 80
all 1421
imp 1422 80
imp 1423 80
all 1424
imp 1425 80
imp 808 100
imp 995 1427
imp 1426 1428
all 1429
spec 578 123 734
spec 1430 5 1431
spec 1417 1 1432
= 679 1393
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
all 1438
imp 1439 80
+ 352 680
= 1392 1441
imp 1442 80
all 1443
imp 1444 80
imp 1445 80
all 1446
imp 1447 80
+ 677 809
= 1402 1449
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
all 1454
imp 1455 80
+ 677 1401
= 1457 1403
imp 1458 80
all 1459
imp 1460 80
imp 1461 80
all 1462
imp 1463 80
imp 1464 1410
imp 1456 1465
+ 352 935
+ 108 881
= 1467 1468
imp 1469 80
all 1470
imp 1471 80
imp 1472 80
all 1473
imp 1474 80
= 1467 1419
imp 1476 80
all 1477
imp 1478 80
imp 1479 80
all 1480
imp 1481 80
imp 1426 1482
imp 1475 1483
all 1484
+ 123 1026
+ 108 922
= 1486 1487
imp 1488 80
all 1489
imp 1490 80
imp 1491 80
all 1492
imp 1493 80
+ 108 1026
+ 17 922
= 1495 1496
imp 1497 80
all 1498
imp 1499 80
imp 1500 80
all 1501
imp 1502 80
= 1486 1496
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
imp 1503 1510
imp 1494 1511
all 1512
all 1513
spec 600 123 734
spec 1514 5 1515
spec 1485 108 1516
spec 1466 1 1517
+ 17 1401
= 1519 1449
imp 1520 80
all 1521
imp 1522 80
imp 1523 80
all 1524
imp 1525 80
imp 776 1526
+ 800 306
= 463 1528
imp 1529 80
all 1530
imp 1531 80
imp 1532 80
all 1533
imp 1534 80
imp 791 1535
all 1536
spec 612 108 734
spec 1537 123 1538
spec 1527 5 1539
mp 663 1540 734
mp 1448 1518 1541
+ 123 678
= 1543 1393
imp 1544 80
all 1545
imp 1546 80
imp 1547 80
all 1548
imp 1549 80
+ 352 809
= 1457 1551
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
all 1556
imp 1557 80
+ 352 1401
= 1559 1403
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
imp 1566 1464
imp 1558 1567
= 977 1468
imp 1569 80
all 1570
imp 1571 80
imp 1572 80
all 1573
imp 1574 80
= 977 1419
imp 1576 80
all 1577
imp 1578 80
imp 1579 80
all 1580
imp 1581 80
imp 1426 1582
imp 1575 1583
all 1584
spec 1514 108 1515
spec 1585 17 1586
spec 1568 1 1587
mp 688 1588 734
+ 17 678
= 1590 681
imp 1591 80
all 1592
imp 1593 80
imp 1594 80
all 1595
imp 1596 80
+ 108 1401
= 1598 1403
imp 1599 80
all 1600
imp 1601 80
imp 1602 80
all 1603
imp 1604 80
+ 108 809
= 1519 1606
imp 1607 80
all 1608
imp 1609 80
imp 1610 80
all 1611
imp 1612 80
imp 1605 1613
+ 17 935
= 1615 1468
imp 1616 80
all 1617
imp 1618 80
imp 1619 80
all 1620
imp 1621 80
imp 1426 1622
all 1623
spec 523 123 734
spec 1624 1 1625
spec 1614 17 1626
imp 758 304
= 765 123
imp 1629 80
all 1630
imp 1631 80
imp 1632 80
imp 741 1633
imp 1634 80
imp 764 1635
imp 1636 80
imp 1628 1637
imp 1638 80
= 1519 1551
imp 1640 80
all 1641
imp 1642 80
imp 1643 80
all 1644
imp 1645 80
imp 1639 1646
imp 262 759
= 330 352
imp 1649 80
all 1650
imp 1651 80
imp 1652 80
imp 329 1653
imp 1654 80
imp 294 1655
imp 1656 80
imp 1648 1657
imp 1658 80
+ 677 306
= 463 1660
imp 1661 80
all 1662
imp 1663 80
imp 1664 80
all 1665
imp 1666 80
imp 1659 1667
all 1668
spec 612 17 734
spec 1669 123 1670
spec 1647 1 1671
mp 676 1672 734
mp 1597 1627 1673
mp 1550 1589 1674
mp 1440 1542 1675
mp 1400 1433 1676
mp 660 734 734
intro 1678
intro 1679
mp 662 734 1680
intro 1681
dne 1682
= 0 123
imp 1684 80
= 2 352
imp 1686 80
all 1687
imp 1688 80
= 0 1
imp 1690 80
imp 1691 216
imp 93 1692
spec 206 0 734
spec 1693 123 1694
spec 93 123 734
mp 1689 1695 1696
refl 0
law 1698
subst 187 0 123 734 1699
mp 641 734 1700
intro 1701
mp 1685 1697 1702
mp 647 1683 1703
mp 651 734 734
intro 1705
intro 1706
mp 658 1704 1707
intro 1708
dne 1709
mp 651 1677 1710
mp 673 734 734
intro 1712
intro 1713
mp 675 734 1714
intro 1715
dne 1716
mp 647 1717 1703
mp 387 734 734
intro 1719
intro 1720
mp 671 1718 1721
intro 1722
dne 1723
mp 387 1711 1724
mp 100 734 1725
intro 1726
= 1 5
mp 664 734 734
intro 1729
intro 1730
mp 675 734 1731
intro 1732
dne 1733
mp 641 1734 734
refl 1
law 1736
subst 1728 1 17 1735 1737
+ 352 624
+ 123 48
= 1739 1740
imp 1741 80
all 1742
imp 1743 80
imp 1744 80
all 1745
imp 1746 80
imp 1747 757
imp 757 1747
imp 1749 80
imp 1748 1750
+ 677 624
= 1752 626
imp 1753 80
all 1754
imp 1755 80
imp 1756 80
all 1757
imp 1758 80
imp 1759 1255
imp 1255 1759
imp 1761 80
imp 1760 1762
imp 1763 80
spec 639 108 734
spec 1764 17 1765
mp 1748 734 734
intro 1767
intro 1768
mp 1751 1766 1769
intro 1770
dne 1771
+ 677 66
+ 352 67
= 1773 1774
imp 1775 80
all 1776
imp 1777 80
imp 1778 80
all 1779
imp 1780 80
subst 1781 123 0 734 734
mp 1747 1772 1782
subst 1255 17 1 1738 1783
mp 643 734 734
intro 1785
intro 1786
mp 662 734 1787
intro 1788
dne 1789
mp 641 1790 734
subst 395 108 1 1784 1791
mp 100 734 1792
intro 1793
mp 1391 1727 1794
intro 1795
dne 1796
intro 1797
mp 689 734 1798
= 1392 681
imp 1800 80
all 1801
imp 1802 80
imp 1803 80
all 1804
imp 1805 80
+ 108 680
= 679 1807
imp 1808 80
all 1809
imp 1810 80
imp 1811 80
all 1812
imp 1813 80
+ 123 809
= 1457 1815
imp 1816 80
all 1817
imp 1818 80
imp 1819 80
all 1820
imp 1821 80
imp 1410 1464
imp 1822 1823
spec 1585 5 1586
spec 1824 17 1825
= 1519 1815
imp 1827 80
all 1828
imp 1829 80
imp 1830 80
all 1831
imp 1832 80
imp 1410 1833
spec 1624 5 1625
spec 1834 108 1835
mp 1448 1836 1541
mp 1814 1826 1837
refl 5
law 1839
subst 324 5 1 734 1840
subst 1646 1 5 1841 1673
mp 1806 1838 1842
intro 1843
mp 690 1799 1844
intro 1845
intro 1846
intro 1847
gen 1848
gen 1849
gen 1850
gen 1851
gen 1852
mp 700 1390 1853
intro 1854
* 0 17
+ 123 1856
= 1857 1
= 625 1
+ 17 0
add0 17
law 1861
= 625 109
spec 49 1 734
refl 626
law 1865
subst 1863 48 0 1864 1866
subst 1859 1860 17 1862 1867
subst 1858 626 17 1868 734
= 1 1857
+ 108 0
add0 108
law 1872
= 1857 124
spec 49 5 734
refl 625
law 1876
subst 1874 624 0 1875 1877
subst 1858 1871 108 1873 1878
subst 1870 625 108 1879 1877
subst 1255 625 17 1869 1880
mp 757 734 1881
intro 1882
gen 1883
mp 629 734 1884
intro 1885
dne 1886
mp 37 734 1887
intro 1888
gen 1889
mp 632 734 1890
intro 1891
dne 1892
intro 1893
mp 634 734 1894
+ 123 624
= 1896 626
imp 1897 80
all 1898
imp 1899 80
imp 1900 80
all 1901
imp 1902 80
+ 17 624
= 1904 626
imp 1905 80
all 1906
imp 1907 80
imp 1908 80
all 1909
imp 1910 80
spec 622 0 734
spec 1911 5 1912
subst 1903 5 1 734 1913
intro 1914
mp 635 1895 1915
intro 1916
gen 1917
gen 1918
mp 640 1855 1919
intro 1920
* 17 0
+ 5 1922
+ 5 67
= 1923 1924
imp 1925 80
all 1926
imp 1927 80
spec 619 0 734
* 5 0
+ 1 1930
= 1931 1931
spec 1926 0 734
refl 1931
law 1934
mp 1932 1933 1935
intro 1936
mp 1928 1929 1937
intro 1938
gen 1939
gen 1940
mp 623 1921 1941
intro 1942
imp 261 187
+ 144 1
= 1945 123
imp 1946 80
imp 271 1947
imp 1948 80
imp 1949 80
all 1950
imp 1951 80
imp 267 1952
imp 1953 80
imp 1944 1954
imp 1955 80
imp 1956 80
all 1957
= 247 352
imp 1959 80
imp 246 1960
imp 1961 80
imp 1962 80
all 1963
imp 1964 80
imp 294 1965
imp 1966 80
imp 290 1967
imp 1968 80
imp 1969 80
all 1970
imp 1971 80
spec 302 17 734
spec 1972 5 1973
+ 352 503
= 502 1975
imp 1976 80
all 1977
imp 1978 80
imp 1979 80
all 1980
imp 1981 80
spec 1980 1 734
+ 108 1922
= 1924 1984
spec 604 0 734
= 463 1
+ 144 17
= 1988 1
* 108 0
+ 123 1990
= 1 1991
= 1991 1
= 1991 124
mul0 17
law 1995
refl 1984
law 1997
subst 1994 1922 0 1996 1998
subst 1993 1871 108 1873 1999
subst 1992 1984 108 2000 1998
imp 261 642
+ 306 17
= 2003 123
imp 2004 80
all 2005
imp 2006 80
imp 2007 80
imp 573 2008
imp 2009 80
imp 267 2010
imp 2011 80
imp 2002 2012
imp 2013 80
imp 701 262
= 143 352
imp 2016 80
imp 387 2017
imp 2018 80
imp 2019 80
all 2020
imp 2021 80
imp 706 2022
imp 2023 80
imp 2015 2024
imp 2025 80
imp 701 759
+ 503 5
= 2028 352
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
imp 271 2033
imp 2034 80
imp 706 2035
imp 2036 80
imp 2027 2037
imp 2038 80
imp 2039 1946
imp 2026 2040
imp 641 262
* 352 17
+ 2043 1
= 2044 677
imp 2045 80
imp 741 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
imp 647 2051
imp 2052 80
imp 2042 2053
imp 2054 80
imp 641 779
= 665 677
imp 2057 80
all 2058
imp 2059 80
imp 2060 80
imp 387 2061
imp 2062 80
imp 647 2063
imp 2064 80
imp 2056 2065
imp 2066 80
imp 2067 390
imp 2055 2068
all 2069
= 273 800
imp 2071 80
imp 271 2072
imp 2073 80
imp 2074 80
all 2075
imp 2076 80
imp 267 2077
imp 2078 80
imp 263 2079
imp 2080 80
imp 261 920
= 307 800
imp 2083 80
all 2084
imp 2085 80
imp 2086 80
imp 246 2087
imp 2088 80
imp 267 2089
imp 2090 80
imp 2082 2091
imp 2092 80
= 247 677
imp 2093 2094
imp 2081 2095
all 2096
all 2097
spec 418 108 734
spec 2098 17 2099
spec 2070 1 2100
spec 2041 5 2101
mp 1956 2102 734
mp 2014 2103 734
subst 1989 108 1984 2001 2104
* 1 17
+ 2106 5
= 1 1988
= 1988 42
* 1 108
= 306 2110
spec 63 17 734
spec 2111 1 2112
refl 330
law 2114
subst 2109 67 2106 2113 2115
subst 2108 330 2107 2116 2115
+ 5 2106
= 25 42
spec 15 5 734
spec 2119 2106 2120
= 463 25
refl 1924
law 2123
subst 2122 67 2106 2113 2124
subst 1987 2118 2107 2121 2125
subst 1987 2107 330 2117 2126
subst 1987 330 1984 2105 2127
mp 1985 1986 2128
intro 2129
mp 606 1983 2130
intro 2131
mp 1982 734 2132
intro 2133
gen 2134
mp 1958 1974 2135
intro 2136
dne 2137
intro 2138
gen 2139
gen 2140
gen 2141
mp 613 1943 2142
intro 2143
= 1559 1815
imp 2145 80
all 2146
imp 2147 80
imp 2148 80
all 2149
+ 352 881
= 977 2151
imp 2152 80
all 2153
imp 2154 80
imp 2155 80
all 2156
imp 2157 80
+ 677 922
= 1027 2159
imp 2160 80
all 2161
imp 2162 80
imp 2163 80
all 2164
imp 2165 80
* 839 129
+ 800 2167
= 2168 2151
imp 2169 80
all 2170
imp 2171 80
spec 2164 131 734
* 800 131
+ 677 2174
* 800 25
+ 123 2176
= 2175 2177
spec 2170 25 734
= 2168 1
+ 677 834
+ 2181 1401
+ 800 867
* 839 17
+ 2183 2184
= 2185 1
* 800 17
+ 352 2187
+ 2188 1401
* 839 108
+ 677 2190
+ 2191 2184
= 2192 1
+ 1559 2187
+ 677 2184
+ 2195 2190
= 2196 1
+ 1815 2187
+ 1467 2190
= 2199 1
* 1 800
* 17 800
+ 2202 123
+ 2201 2203
* 839 131
+ 352 2205
= 1 2206
= 2206 1
+ 2201 2202
+ 123 2209
* 5 839
* 108 839
+ 2211 2212
+ 352 2213
= 2214 1
+ 123 2202
+ 2201 2216
+ 352 2212
+ 2211 2218
+ 2211 1
= 2219 2220
+ 352 1
+ 1 352
= 2222 2223
spec 15 123 734
spec 2224 2202 2225
refl 2217
law 2227
subst 2221 2216 2203 2226 2228
+ 352 2220
+ 2211 2222
= 2230 2231
+ 677 8
+ 677 1
+ 5 2234
= 2233 2235
all 2236
spec 34 123 734
spec 2237 2201 2238
spec 2232 2202 2239
subst 2215 2217 2204 2229 2240
= 2206 2222
= 2205 1
* 800 42
* 839 560
= 2245 1
+ 809 2187
+ 935 2190
= 2248 1
+ 2201 2187
+ 2211 2190
= 2251 2220
* 1 839
= 881 2253
spec 63 800 734
spec 2254 17 2255
refl 2250
law 2257
subst 2252 2187 2202 2256 2258
+ 1 2190
= 2248 2260
spec 2254 1 2255
refl 2247
law 2263
subst 2261 809 2201 2262 2264
subst 2249 2250 2209 2259 2265
* 839 8
+ 935 881
= 2267 2268
* 862 8
+ 1026 922
= 2270 2271
all 2272
spec 71 800 734
spec 2273 1 2274
spec 2269 17 2275
subst 2246 2247 2209 2266 2276
= 2205 881
+ 1 108
= 109 2279
spec 15 17 734
spec 2280 1 2281
refl 2176
law 2283
subst 2278 25 42 2282 2284
subst 2243 2244 2209 2277 2285
refl 2177
law 2287
subst 2242 2176 2209 2286 2288
subst 2208 2210 2204 2241 2289
subst 2207 2177 2204 2290 2288
+ 2201 123
+ 2292 2202
+ 2211 352
+ 2294 2212
= 2295 1
+ 2294 1
= 2297 2231
* 17 862
+ 2299 5
+ 2300 1
+ 2299 8
= 2301 2302
all 2303
spec 23 2201 734
spec 2304 123 2305
spec 2298 2202 2306
subst 2296 2217 2204 2229 2307
+ 2292 2187
+ 2294 2190
= 2310 2297
refl 2309
law 2312
subst 2311 2187 2202 2256 2313
= 2199 2260
= 1467 1
+ 123 2201
spec 2224 2201 2225
= 1467 2222
refl 1815
law 2320
subst 2319 809 2201 2262 2321
subst 2316 2317 2292 2318 2322
refl 2198
law 2324
subst 2315 1815 2292 2323 2325
subst 2200 2309 2293 2314 2326
subst 2200 2293 2204 2308 2327
subst 2200 2204 2177 2291 2328
= 2196 2260
refl 2194
law 2331
subst 2330 1559 1815 734 2332
subst 2197 2198 2177 2329 2333
* 5 800
+ 2202 352
+ 2335 2336
= 1 2196
+ 2335 352
+ 2339 2202
* 17 839
+ 2341 677
+ 2342 2212
= 2343 1
+ 352 2202
+ 2335 2345
+ 677 2212
+ 2341 2347
+ 2341 1
= 2348 2349
+ 1 677
= 2234 2351
spec 15 352 734
spec 2352 2202 2353
refl 2346
law 2355
subst 2350 2345 2336 2354 2356
+ 2342 1
+ 2341 2234
= 2358 2359
* 108 862
+ 2361 5
+ 2362 1
+ 2361 8
= 2363 2364
all 2365
spec 23 2335 734
spec 2366 352 2367
spec 2360 2202 2368
subst 2344 2346 2337 2357 2369
+ 2339 2187
+ 2342 2190
= 2372 2358
refl 2371
law 2374
subst 2373 2187 2202 2256 2375
= 2195 1
+ 352 2335
spec 2352 2335 2353
= 2195 2234
spec 2254 5 2255
refl 1559
law 2382
subst 2380 1401 2335 2381 2383
subst 2377 2378 2339 2379 2384
subst 2330 1559 2339 2385 2332
subst 2197 2371 2340 2376 2386
subst 2197 2340 2337 2370 2387
subst 2338 2194 2337 2388 2332
+ 2336 2335
+ 2212 677
+ 2391 2341
= 2392 1
+ 2202 2339
+ 2212 2349
+ 2212 1
+ 2341 2396
= 2395 2397
* 123 862
+ 2399 8
+ 2399 1
+ 5 2401
= 2400 2402
all 2403
spec 34 2202 734
spec 2404 2335 2405
spec 2398 352 2406
+ 2202 2378
+ 677 2341
+ 2212 2409
= 2410 2396
refl 2408
law 2412
subst 2411 2378 2339 2379 2413
+ 2391 1
+ 2212 2234
= 2415 2416
+ 2399 5
+ 2418 1
= 2419 2400
all 2420
spec 23 2202 734
spec 2421 352 2422
spec 2417 2335 2423
subst 2393 2408 2394 2414 2424
subst 2393 2394 2337 2407 2425
+ 2336 1401
+ 2391 2184
= 2428 2415
refl 2427
law 2430
subst 2429 1401 2335 2381 2431
+ 1 2184
= 2192 2433
= 2191 1
= 2191 2234
refl 2188
law 2437
subst 2436 2187 2202 2256 2438
subst 2435 2345 2336 2354 2439
refl 2189
law 2441
subst 2434 2188 2336 2440 2442
subst 2193 2427 2390 2432 2443
subst 2193 2390 2337 2426 2444
subst 2193 2337 2194 2389 2445
subst 2193 2194 2177 2334 2446
= 2185 2433
refl 2182
law 2449
subst 2448 2181 2188 734 2450
subst 2186 2189 2177 2447 2451
* 108 800
+ 2453 677
+ 2335 2454
= 1 2185
+ 2454 2335
* 123 839
+ 2458 800
+ 2459 2341
= 2460 1
+ 2335 677
+ 2453 2462
+ 2458 2349
+ 2458 1
+ 2341 2465
= 2464 2466
* 352 862
+ 2468 8
+ 2468 1
+ 5 2470
= 2469 2471
all 2472
spec 34 2453 734
spec 2473 2335 2474
spec 2467 677 2475
+ 677 2335
+ 2453 2477
+ 800 2341
+ 2458 2479
= 2480 2465
+ 800 1
+ 1 800
= 2482 2483
spec 15 677 734
spec 2484 2335 2485
refl 2478
law 2487
subst 2481 2477 2462 2486 2488
+ 2459 1
+ 2458 2482
= 2490 2491
+ 2468 5
+ 2493 1
= 2494 2469
all 2495
spec 23 2453 734
spec 2496 677 2497
spec 2492 2335 2498
subst 2461 2478 2463 2489 2499
subst 2461 2463 2455 2476 2500
+ 2454 1401
+ 2459 2184
= 2503 2490
refl 2502
law 2505
subst 2504 1401 2335 2381 2506
= 2183 1
+ 677 2453
spec 2484 2453 2485
= 2183 2482
spec 2254 108 2255
refl 2181
law 2513
subst 2511 834 2453 2512 2514
subst 2508 2509 2454 2510 2515
subst 2448 2181 2454 2516 2450
subst 2186 2502 2457 2507 2517
subst 2186 2457 2455 2501 2518
subst 2456 2182 2455 2519 2450
+ 2335 2453
+ 677 2521
+ 2341 2458
+ 800 2523
= 2524 1
+ 2335 2509
+ 800 2458
+ 2341 2527
= 2528 2349
refl 2526
law 2530
subst 2529 2509 2454 2510 2531
+ 800 2349
+ 2341 2482
= 2533 2534
+ 839 8
+ 839 1
+ 5 2537
= 2536 2538
all 2539
spec 34 677 734
spec 2540 2335 2541
spec 2535 2453 2542
subst 2525 2526 2455 2532 2543
= 2168 2482
= 2167 1
* 800 560
* 839 475
= 2548 1
+ 1401 834
+ 2184 867
= 2551 1
+ 2335 834
+ 2341 867
= 2554 2349
refl 2553
law 2556
subst 2555 834 2453 2512 2557
+ 1 867
= 2551 2559
refl 2550
law 2561
subst 2560 1401 2335 2381 2562
subst 2552 2553 2521 2558 2563
* 839 25
+ 2184 881
= 2565 2566
spec 2273 5 2274
spec 2567 108 2568
subst 2549 2550 2521 2564 2569
= 2167 881
+ 1 123
= 124 2572
spec 15 108 734
spec 2573 5 2574
refl 2174
law 2576
subst 2571 131 560 2575 2577
subst 2546 2547 2521 2570 2578
refl 2175
law 2580
subst 2545 2174 2521 2579 2581
subst 2180 2522 2455 2544 2582
subst 2180 2455 2182 2520 2583
subst 2180 2182 2177 2452 2584
mp 2178 2179 2585
intro 2586
mp 2172 2173 2587
intro 2588
mp 2166 734 2589
intro 2590
gen 2591
mp 2147 734 2592
intro 2593
dne 2594
mp 2158 734 2595
intro 2596
gen 2597
mp 2150 734 2598
intro 2599
dne 2600
mp 1822 734 2601
intro 2602
gen 2603
mp 492 734 2604
intro 2605
dne 2606
mp 1814 734 2607
intro 2608
gen 2609
mp 495 734 2610
intro 2611
dne 2612
intro 2613
intro 2614
gen 2615
gen 2616
gen 2617
gen 2618
mp 601 2144 2619
intro 2620
= 8 108
imp 2622 80
all 2623
imp 2624 80
imp 2625 395
imp 117 2626
spec 210 5 734
spec 2627 1 2628
+ 5 123
= 373 2630
imp 2631 80
all 2632
imp 2633 80
imp 2634 117
imp 595 2635
+ 5 352
= 165 2637
imp 2638 80
all 2639
imp 2640 80
imp 2641 104
imp 1400 2642
all 2643
spec 568 17 734
spec 2644 5 2645
spec 2636 1 2646
mp 511 2647 734
= 109 560
imp 2649 80
all 2650
imp 2651 80
= 373 123
imp 2653 80
all 2654
imp 2655 80
= 124 5
imp 2657 80
all 2658
imp 2659 80
= 373 5
imp 2661 80
all 2662
imp 2663 80
imp 2660 2664
imp 2656 2665
= 351 17
imp 2667 80
all 2668
imp 2669 80
= 351 5
imp 2671 80
all 2672
imp 2673 80
imp 104 2674
imp 2670 2675
all 2676
spec 121 6 734
spec 2677 17 2678
spec 2666 42 2679
mp 573 2680 734
spec 2650 1 734
mp 2119 2682 2282
intro 2683
mp 2652 2681 2684
mp 564 2648 2685
mp 104 2629 2686
= 7 478
imp 2688 80
all 2689
imp 2690 80
= 165 2630
imp 2692 80
all 2693
imp 2694 80
imp 2695 104
imp 588 2696
spec 2644 1 2645
spec 2697 5 2698
+ 17 476
+ 123 479
= 2700 2701
imp 2702 80
all 2703
imp 2704 80
imp 2705 80
all 2706
imp 2707 80
imp 595 2708
= 1590 1807
imp 2710 80
all 2711
imp 2712 80
imp 2713 80
all 2714
imp 2715 80
imp 1400 2716
all 2717
spec 523 17 734
spec 2718 5 2719
spec 2709 1 2720
mp 511 2721 734
mp 520 2699 2722
= 109 478
imp 2724 80
all 2725
imp 2726 80
= 165 123
imp 2728 80
all 2729
imp 2730 80
imp 2660 182
imp 2731 2732
+ 5 17
= 373 17
imp 2735 80
all 2736
imp 2737 80
imp 104 2664
imp 2738 2739
all 2740
spec 121 189 734
spec 2741 17 2742
spec 2733 2734 2743
mp 246 2744 734
= 18 2734
spec 2725 5 734
spec 2280 5 2281
mp 2746 2747 2748
intro 2749
mp 2727 2745 2750
mp 2691 2723 2751
mp 200 2687 2752
intro 2753
intro 2754
intro 2755
gen 2756
gen 2757
gen 2758
mp 579 2621 2759
intro 2760
= 165 17
imp 2762 80
all 2763
imp 2764 80
spec 177 5 734
+ 560 1
= 2767 17
imp 2768 80
all 2769
imp 2770 80
= 373 475
imp 2772 80
all 2773
imp 2774 80
+ 475 1
= 2776 5
imp 2777 80
all 2778
imp 2779 80
imp 2780 2664
imp 2775 2781
spec 2677 42 2678
spec 2782 5 2783
mp 564 2784 734
imp 182 2780
imp 588 2786
+ 17 352
+ 2788 1
= 2789 5
imp 2790 80
all 2791
imp 2792 80
imp 182 2793
imp 1400 2794
all 2795
spec 558 17 734
spec 2796 1 2797
spec 2787 5 2798
mp 520 2799 2722
imp 117 80
imp 2801 246
spec 348 5 734
spec 2802 1 2803
mp 196 2804 734
mp 329 2800 2805
mp 2771 2785 2806
mp 2765 2766 2807
intro 2808
dne 2809
intro 2810
intro 2811
gen 2812
gen 2813
gen 2814
mp 569 2761 2815
intro 2816
= 25 164
imp 2818 80
all 2819
imp 2820 80
= 109 224
imp 2822 80
all 2823
imp 2824 80
imp 2664 117
imp 2825 2826
= 124 17
imp 2828 80
all 2829
imp 2830 80
imp 104 2660
imp 2831 2832
all 2833
spec 121 5 734
spec 2834 6 2835
spec 2827 1 2836
spec 98 5 734
mp 2821 2837 2838
mp 182 2839 734
+ 108 123
+ 2841 1
= 2842 17
imp 2843 80
all 2844
imp 2845 80
= 155 17
imp 2847 80
all 2848
imp 2849 80
= 2842 131
imp 2851 80
all 2852
imp 2853 80
+ 123 352
+ 2855 1
= 2856 129
imp 2857 80
all 2858
imp 2859 80
= 130 5
imp 2861 80
all 2862
imp 2863 80
= 2856 5
imp 2865 80
all 2866
imp 2867 80
imp 2864 2868
imp 2860 2869
+ 352 677
+ 2871 1
= 2872 17
imp 2873 80
all 2874
imp 2875 80
= 2872 5
imp 2877 80
all 2878
imp 2879 80
imp 104 2880
imp 2876 2881
all 2882
spec 121 478 734
spec 2883 25 2884
spec 2870 5 2885
= 109 108
imp 2887 80
all 2888
imp 2889 80
= 124 123
imp 2891 80
all 2892
imp 2893 80
= 2222 5
imp 2895 80
all 2896
imp 2897 80
+ 123 5
= 2856 2899
imp 2900 80
all 2901
imp 2902 80
imp 2898 2903
imp 2894 2904
= 2222 352
imp 2906 80
all 2907
imp 2908 80
+ 352 17
+ 2910 1
+ 352 5
= 2911 2912
imp 2913 80
all 2914
imp 2915 80
imp 104 2916
imp 2909 2917
all 2918
= 2234 108
imp 2920 80
all 2921
imp 2922 80
+ 677 17
+ 2924 1
= 2925 131
imp 2926 80
all 2927
imp 2928 80
imp 104 2929
imp 2923 2930
all 2931
all 2932
spec 140 17 734
spec 2933 17 2934
spec 2919 108 2935
spec 2905 1 2936
spec 88 17 734
mp 2890 2937 2938
= 503 5
imp 2940 80
all 2941
imp 2942 80
= 479 5
imp 2944 80
all 2945
imp 2946 80
imp 188 2898
imp 2947 2948
spec 433 108 734
spec 2949 1 2950
+ 129 479
= 488 2952
imp 2953 80
all 2954
imp 2955 80
imp 2956 80
all 2957
imp 2958 80
imp 2959 2943
imp 2943 2959
imp 2961 80
imp 2960 2962
+ 2910 680
= 679 2964
imp 2965 80
all 2966
imp 2967 80
imp 2968 80
all 2969
imp 2970 80
imp 2971 2947
imp 2947 2971
imp 2973 80
imp 2972 2974
imp 2975 80
+ 533 809
= 1598 2977
imp 2978 80
all 2979
imp 2980 80
imp 2981 80
all 2982
imp 2983 80
= 680 5
imp 2985 80
all 2986
imp 2987 80
imp 2984 2988
imp 2988 2984
imp 2990 80
imp 2989 2991
imp 2992 80
all 2993
spec 548 108 734
spec 2994 17 2995
spec 2976 1 2996
mp 2960 734 734
intro 2998
intro 2999
mp 2963 2997 3000
intro 3001
dne 3002
= 1 131
refl 25
law 3005
subst 3004 25 5 734 3006
subst 1440 5 25 3007 734
mp 2959 3003 3008
mp 2943 2951 3009
mp 188 3010 734
mp 2660 2939 3011
mp 2854 2886 3012
= 131 1
imp 3014 2864
spec 106 25 734
spec 3015 5 3016
mp 101 3017 734
mp 2850 3013 3018
intro 3019
= 108 1
imp 3021 80
imp 2674 3022
spec 185 17 734
spec 3023 5 3024
mp 2738 3025 734
= 1871 1
= 1871 109
subst 1728 1 0 734 1737
refl 1860
law 3030
subst 3028 0 1 3029 3031
subst 3027 25 5 734 3032
= 1 1871
subst 3034 1860 17 1862 3031
subst 3021 1860 5 3033 3035
mp 37 3026 3036
intro 3037
mp 188 3020 3038
mp 2846 734 3039
intro 3040
gen 3041
mp 103 2840 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
mp 559 2817 3050
intro 3051
+ 0 503
= 512 3053
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
all 3058
imp 3059 80
+ 0 479
= 2700 3061
imp 3062 80
all 3063
imp 3064 80
imp 3065 80
all 3066
imp 3067 80
imp 3068 2943
spec 473 17 734
spec 3069 1 3070
+ 533 388
+ 1871 503
= 3072 3073
imp 3074 80
all 3075
imp 3076 80
imp 3077 80
all 3078
imp 3079 80
+ 478 476
+ 1860 479
= 3081 3082
imp 3083 80
all 3084
imp 3085 80
imp 3086 80
all 3087
imp 3088 80
= 580 3061
imp 3090 80
all 3091
imp 3092 80
imp 3093 80
all 3094
imp 3095 80
imp 3089 3096
+ 475 678
+ 478 680
= 3098 3099
imp 3100 80
all 3101
imp 3102 80
imp 3103 80
all 3104
imp 3105 80
= 1543 1807
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
all 3111
imp 3112 80
imp 3106 3113
all 3114
+ 475 1401
+ 478 809
= 3116 3117
imp 3118 80
all 3119
imp 3120 80
imp 3121 80
all 3122
imp 3123 80
= 1402 1606
imp 3125 80
all 3126
imp 3127 80
imp 3128 80
all 3129
imp 3130 80
imp 3124 3131
all 3132
all 3133
spec 500 17 734
spec 3134 1 3135
spec 3115 0 3136
spec 3097 5 3137
+ 123 108
+ 3139 476
= 3140 581
imp 3141 80
all 3142
imp 3143 80
imp 3144 80
all 3145
imp 3146 80
+ 5 0
= 1 1860
add0 5
law 3150
refl 3148
law 3152
subst 3149 3148 5 3151 3153
refl 8
law 3155
spec 2709 8 2720
mp 541 3157 734
subst 2708 8 8 3156 3158
subst 3147 5 3148 3154 3159
mp 3080 3138 3160
mp 3060 3071 3161
intro 3162
mp 542 734 3163
= 3072 513
imp 3165 80
all 3166
imp 3167 80
imp 3168 80
all 3169
imp 3170 80
+ 3139 479
= 2700 3172
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
all 3177
imp 3178 80
imp 3147 3179
spec 2718 8 2719
spec 3180 5 3181
+ 123 0
+ 3183 479
= 2700 3184
imp 3185 80
all 3186
imp 3187 80
imp 3188 80
all 3189
imp 3190 80
imp 3096 3089
imp 3113 3106
all 3193
imp 3131 3124
all 3195
all 3196
spec 528 17 734
spec 3197 1 3198
spec 3194 0 3199
spec 3192 5 3200
imp 2943 3068
spec 531 17 734
spec 3202 1 3203
mp 452 3204 734
mp 3060 3201 3205
subst 3191 8 8 3156 3206
subst 3147 3148 5 3151 3207
mp 3171 3182 3208
intro 3209
mp 543 3164 3210
intro 3211
gen 3212
gen 3213
gen 3214
mp 549 3052 3215
intro 3216
= 502 3053
imp 3218 80
all 3219
imp 3220 80
imp 3221 80
all 3222
imp 3223 80
+ 17 1990
= 3225 464
imp 3226 80
all 3227
imp 3228 80
spec 3222 0 734
+ 0 67
= 1923 3231
spec 3227 1 734
= 3225 1
= 144 1
+ 0 144
= 1 3236
= 3236 1
+ 0 2106
spec 3 2106 734
= 3236 2
refl 3231
law 3242
subst 3241 67 2106 2113 3243
subst 3238 3239 2106 3240 3244
subst 3237 3231 2106 3245 3243
subst 3235 2106 3231 3246 2113
= 1 144
refl 67
law 3249
subst 3248 67 5 734 3250
subst 395 67 3231 3247 3251
= 3225 25
refl 1923
law 3254
subst 3253 1922 0 1996 3255
subst 3234 3148 5 3151 3256
subst 3234 5 3231 3252 3257
mp 3232 3233 3258
intro 3259
mp 3229 3230 3260
intro 3261
mp 3224 734 3262
intro 3263
gen 3264
mp 429 734 3265
intro 3266
dne 3267
intro 3268
gen 3269
gen 3270
mp 532 3217 3271
intro 3272
+ 108 352
+ 3274 678
+ 2841 680
= 3275 3276
imp 3277 80
all 3278
imp 3279 80
imp 3280 80
all 3281
imp 3282 80
+ 123 677
+ 3284 1401
+ 2855 809
= 3285 3286
imp 3287 80
all 3288
imp 3289 80
imp 3290 80
all 3291
imp 3292 80
+ 3274 832
= 3294 3276
imp 3295 80
all 3296
imp 3297 80
spec 3291 5 734
spec 3296 1 734
= 3294 1
+ 17 488
+ 352 832
+ 108 3303
= 3304 1
+ 17 489
+ 108 1543
= 3307 1
* 1 352
+ 3309 478
+ 2841 678
= 1 3311
= 3311 1
+ 478 3309
* 5 677
+ 2841 3315
= 3316 1
+ 3309 108
+ 17 3318
+ 3315 1
+ 108 3320
+ 3315 109
= 3321 3322
+ 123 8
+ 5 124
= 3324 3325
all 3326
spec 34 17 734
spec 3327 3309 3328
spec 3323 108 3329
+ 108 3309
+ 17 3331
+ 123 3315
+ 108 3333
= 3334 109
spec 2573 3309 2574
refl 3332
law 3337
subst 3335 3331 3318 3336 3338
+ 108 124
= 2842 3340
+ 2899 1
= 3342 3324
all 3343
spec 23 17 734
spec 3344 108 3345
spec 3341 3309 3346
subst 3317 3332 3319 3339 3347
subst 3317 3319 3310 3330 3348
= 3311 2842
* 1 677
= 680 3351
spec 63 352 734
spec 3352 1 3353
refl 480
law 3355
subst 3350 479 3309 3354 3356
subst 3313 3314 3310 3349 3357
subst 3312 480 3310 3358 3356
= 3307 109
= 1543 1
= 1543 124
refl 489
law 3363
subst 3362 479 3309 3354 3364
subst 3361 3331 3318 3336 3365
refl 3306
law 3367
subst 3360 489 3318 3366 3368
subst 3308 3319 3310 3330 3369
subst 3308 3310 480 3359 3370
= 3304 109
refl 3302
law 3373
subst 3372 488 489 734 3374
subst 3305 3306 480 3371 3375
* 5 352
+ 3377 475
= 1 3304
+ 3377 123
+ 17 3380
* 17 677
+ 3382 1
+ 108 3383
+ 3382 109
= 3384 3385
spec 3327 3377 3328
spec 3386 123 3387
= 3303 1
+ 123 3377
spec 2224 3377 2225
= 3303 2222
spec 3352 5 3353
refl 488
law 3394
subst 3392 476 3377 3393 3395
subst 3389 3390 3380 3391 3396
subst 3372 488 3380 3397 3374
subst 3305 3381 3378 3388 3398
subst 3379 3302 3378 3399 3374
+ 475 3377
+ 3274 3382
= 3402 1
+ 17 3390
+ 352 3382
+ 108 3405
= 3406 109
refl 3404
law 3408
subst 3407 3390 3380 3391 3409
+ 3274 1
+ 108 2222
= 3411 3412
spec 3344 123 3345
spec 3413 3377 3414
subst 3403 3404 3381 3410 3415
subst 3403 3381 3378 3388 3416
= 3294 3411
refl 477
law 3419
subst 3418 476 3377 3393 3420
subst 3301 3401 3378 3417 3421
subst 3301 3378 3302 3400 3422
subst 3301 3302 480 3376 3423
mp 481 3300 3424
intro 3425
mp 3298 3299 3426
intro 3427
mp 3293 734 3428
intro 3429
gen 3430
mp 492 734 3431
intro 3432
dne 3433
mp 3283 734 3434
intro 3435
gen 3436
mp 495 734 3437
intro 3438
dne 3439
intro 3440
gen 3441
gen 3442
gen 3443
gen 3444
mp 529 3273 3445
intro 3446
= 580 2701
imp 3448 80
all 3449
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
= 1543 1441
imp 3455 80
all 3456
imp 3457 80
imp 3458 80
all 3459
imp 3460 80
spec 3459 1 734
= 504 502
spec 3449 5 734
+ 123 2043
= 1 3465
refl 502
law 3467
subst 3466 502 504 734 3468
mp 3463 3464 3469
intro 3470
mp 3451 3462 3471
intro 3472
mp 3461 734 3473
intro 3474
gen 3475
mp 507 734 3476
intro 3477
dne 3478
mp 3454 734 3479
intro 3480
gen 3481
mp 510 734 3482
intro 3483
dne 3484
intro 3485
gen 3486
gen 3487
gen 3488
mp 524 3447 3489
intro 3490
= 3303 681
imp 3492 80
all 3493
imp 3494 80
spec 1556 5 734
spec 3493 1 734
= 3302 3306
+ 1 3303
+ 1 1543
= 3499 3500
= 3303 1543
imp 3501 3502
+ 1 2181
= 3504 13
= 2181 5
imp 3505 3506
all 3507
spec 46 488 734
spec 3508 489 3509
spec 3503 17 3510
= 1 3307
subst 3512 3306 3310 3370 3368
subst 3313 3310 3306 3513 3358
subst 3301 480 3306 3514 734
= 1 3294
subst 3516 477 3378 3422 3420
subst 3305 3378 477 3517 3399
subst 3305 477 3306 3515 3518
mp 3498 3511 3519
mp 490 3497 3520
intro 3521
mp 3495 3496 3522
intro 3523
mp 1558 734 3524
intro 3525
gen 3526
mp 483 734 3527
intro 3528
dne 3529
mp 688 734 3530
intro 3531
gen 3532
mp 486 734 3533
intro 3534
dne 3535
intro 3536
gen 3537
gen 3538
gen 3539
gen 3540
mp 501 3491 3541
intro 3542
= 503 108
imp 3544 80
all 3545
imp 3546 80
+ 108 142
= 503 3548
imp 3549 80
all 3550
imp 3551 80
= 503 142
imp 3553 80
all 3554
imp 3555 80
= 479 2899
imp 3557 80
all 3558
imp 3559 80
= 479 123
imp 3561 80
all 3562
imp 3563 80
imp 3560 3564
imp 2947 3565
= 680 18
imp 3567 80
all 3568
imp 3569 80
= 680 17
imp 3571 80
all 3572
imp 3573 80
imp 3570 3574
imp 2988 3575
all 3576
spec 461 108 734
spec 3577 17 3578
spec 3566 144 3579
= 144 144
spec 3554 5 734
refl 144
law 3583
mp 3581 3582 3584
intro 3585
mp 3556 3580 3586
= 306 463
spec 3550 1 734
= 388 1
= 1 3548
refl 463
law 3592
subst 3591 463 464 734 3593
+ 0 388
= 1 3595
= 3595 1
+ 0 2110
spec 3 2110 734
= 3595 2
* 1 123
= 503 3601
spec 63 108 734
spec 3602 1 3603
refl 464
law 3605
subst 3600 306 2110 3604 3606
subst 3597 3598 2110 3599 3607
subst 3596 464 2110 3608 3606
subst 3590 2110 464 3609 3604
subst 3590 464 463 3594 3610
mp 3588 3589 3611
intro 3612
mp 3552 3587 3613
mp 3547 734 3614
intro 3615
gen 3616
mp 467 734 3617
intro 3618
dne 3619
mp 444 734 3620
intro 3621
gen 3622
mp 470 734 3623
intro 3624
dne 3625
intro 3626
gen 3627
gen 3628
mp 474 3543 3629
intro 3630
= 306 2734
imp 3632 80
all 3633
imp 3634 80
= 503 17
imp 3636 80
all 3637
imp 3638 80
= 503 18
imp 3640 80
all 3641
imp 3642 80
imp 3643 2943
imp 3639 3644
= 479 17
imp 3646 80
all 3647
imp 3648 80
= 479 18
imp 3650 80
all 3651
imp 3652 80
imp 3653 2947
imp 3649 3654
all 3655
spec 456 17 734
spec 3656 1 3657
spec 3645 5 3658
mp 452 3659 734
spec 2119 1 2120
subst 2943 8 13 3661 734
mp 3635 3660 3662
intro 3663
intro 3664
gen 3665
gen 3666
gen 3667
mp 462 3631 3668
intro 3669
= 503 533
imp 3671 80
all 3672
= 479 108
imp 3674 80
all 3675
imp 3676 80
+ 3139 1
= 3678 123
imp 3679 80
all 3680
imp 3681 80
refl 17
law 3683
subst 304 17 0 734 3684
spec 83 123 734
subst 2988 0 17 3685 3686
intro 3687
= 109 0
imp 3689 80
all 3690
imp 3691 80
spec 439 17 734
+ 0 123
= 2842 3694
imp 3695 80
all 3696
imp 3697 80
+ 0 5
= 3342 3699
imp 3700 80
all 3701
imp 3702 80
= 124 0
imp 3704 80
all 3705
imp 3706 80
imp 3703 3707
+ 2912 1
= 3709 18
imp 3710 80
all 3711
imp 3712 80
= 2222 17
imp 3714 80
all 3715
imp 3716 80
imp 3713 3717
all 3718
spec 162 17 734
spec 3719 0 3720
spec 3708 108 3721
= 3678 3694
imp 3723 80
all 3724
imp 3725 80
= 2842 3139
imp 3727 80
all 3728
imp 3729 80
+ 352 123
= 2856 3731
imp 3732 80
all 3733
imp 3734 80
+ 3731 1
= 3736 5
imp 3737 80
all 3738
imp 3739 80
imp 3740 2868
imp 3735 3741
+ 0 108
spec 2883 533 2884
spec 3742 3743 3744
= 478 533
= 2841 1
imp 3747 2868
spec 106 478 734
spec 3748 533 3749
= 1 3139
spec 2573 17 2574
refl 533
law 3753
subst 3751 533 478 3752 3754
mp 3746 3750 3755
mp 3730 3745 3756
= 124 3694
imp 3758 80
all 3759
imp 3760 80
= 3736 352
imp 3762 80
all 3763
imp 3764 80
imp 2898 3740
imp 3765 3766
+ 677 352
+ 3768 1
= 3769 17
imp 3770 80
all 3771
imp 3772 80
= 3769 5
imp 3774 80
all 3775
imp 3776 80
imp 104 3777
imp 3773 3778
all 3779
spec 121 533 734
spec 3780 108 3781
spec 3767 3743 3782
mp 3682 3783 734
= 108 3743
imp 1255 2898
spec 106 108 734
spec 3786 3743 3787
= 1 3694
spec 3 108 734
refl 3743
law 3791
subst 3789 3743 108 3790 3792
mp 3785 3788 3793
mp 3761 3784 3794
mp 3726 3757 3795
mp 3698 3722 3796
mp 3692 3693 3797
mp 261 3688 3798
intro 3799
= 742 123
imp 3801 80
all 3802
imp 3803 80
= 3678 476
imp 3805 80
all 3806
imp 3807 80
= 3736 832
imp 3809 80
all 3810
imp 3811 80
= 837 5
imp 3813 80
all 3814
imp 3815 80
imp 3816 3740
imp 3812 3817
spec 3780 503 3781
spec 3818 108 3819
= 533 503
= 3139 1
imp 3822 3740
spec 106 533 734
spec 3823 503 3824
= 1 476
refl 503
law 3827
subst 3826 503 533 734 3828
mp 3821 3825 3829
mp 3808 3820 3830
= 2044 123
imp 3832 80
all 3833
imp 3834 80
= 742 2043
imp 3836 80
all 3837
imp 3838 80
= 837 827
imp 3840 80
all 3841
imp 3842 80
+ 827 1
= 3844 5
imp 3845 80
all 3846
imp 3847 80
imp 3848 3816
imp 3843 3849
= 844 17
imp 3851 80
all 3852
imp 3853 80
= 844 5
imp 3855 80
all 3856
imp 3857 80
imp 104 3858
imp 3854 3859
all 3860
spec 121 503 734
spec 3861 388 3862
spec 3850 108 3863
= 2234 677
imp 3865 80
all 3866
imp 3867 80
= 837 678
imp 3869 80
all 3870
imp 3871 80
imp 104 3872
imp 3868 3873
= 2482 800
imp 3875 80
all 3876
imp 3877 80
+ 2187 1
= 3879 1401
imp 3880 80
all 3881
imp 3882 80
imp 104 3883
imp 3878 3884
all 3885
= 2537 108
imp 3887 80
all 3888
imp 3889 80
+ 2184 1
= 3891 144
imp 3892 80
all 3893
imp 3894 80
imp 104 3895
imp 3890 3896
all 3897
all 3898
spec 153 123 734
spec 3899 123 3900
spec 3886 1 3901
spec 3874 5 3902
spec 88 123 734
mp 2909 3903 3904
imp 2801 2625
spec 202 5 734
spec 3906 1 3907
mp 196 3908 734
mp 200 3905 3909
mp 3839 3864 3910
= 388 108
= 2043 1
imp 3913 3848
spec 106 388 734
spec 3914 108 3915
mp 3912 3916 734
mp 3835 3911 3917
mp 3804 3831 3918
mp 3682 3800 3919
mp 3677 734 3920
intro 3921
= 680 123
imp 3923 80
all 3924
imp 3925 80
spec 3924 1 734
= 2701 3139
+ 1 678
= 3929 2572
= 678 123
imp 3930 3931
+ 1 2187
= 3933 13
= 2187 5
imp 3934 3935
all 3936
spec 46 479 734
spec 3937 108 3938
spec 3932 123 3939
= 679 1
+ 2043 479
+ 827 678
= 3943 1
* 352 25
* 677 131
= 3946 1
= 3946 680
refl 3945
law 3949
subst 3948 25 5 734 3950
subst 3947 476 3139 734 3951
= 1 3946
* 677 109
+ 827 680
= 3954 3955
* 800 8
+ 1401 809
= 3957 3958
all 3959
spec 71 352 734
spec 3960 17 3961
spec 3956 1 3962
subst 3953 3945 3942 3963 3950
subst 3944 3945 3139 3952 3964
= 679 3929
= 1 827
refl 2043
law 3968
subst 3967 2043 123 734 3969
refl 2701
law 3971
subst 3966 123 2043 3970 3972
subst 3941 3942 3139 3965 3973
mp 3928 3940 3974
mp 3674 3927 3975
intro 3976
mp 3926 734 3977
intro 3978
gen 3979
mp 103 734 3980
intro 3981
dne 3982
mp 3677 734 3983
intro 3984
mp 196 3922 3985
intro 3986
dne 3987
mp 3677 734 3988
intro 3989
gen 3990
mp 3673 734 3991
intro 3992
dne 3993
mp 3639 734 3994
intro 3995
gen 3996
mp 443 734 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
gen 4003
gen 4004
mp 457 3670 4005
intro 4006
spec 210 1 734
spec 209 0 4008
mp 438 4009 734
spec 93 1 734
mp 93 4010 4011
intro 4012
gen 4013
mp 440 4007 4014
intro 4015
= 1945 17
imp 4017 80
all 4018
imp 4019 80
= 109 144
imp 4021 80
all 4022
imp 4023 80
= 124 142
imp 4025 80
all 4026
imp 4027 80
= 143 5
imp 4029 80
all 4030
imp 4031 80
imp 4032 2660
imp 4028 4033
imp 104 2898
imp 3717 4035
all 4036
spec 121 17 734
spec 4037 67 4038
spec 4034 5 4039
= 124 388
imp 4041 80
all 4042
imp 4043 80
imp 216 4044
spec 425 17 734
spec 4045 1 4046
spec 1693 1 1694
mp 93 4048 4011
subst 187 0 1 734 1699
mp 187 734 4050
intro 4051
mp 1691 4049 4052
mp 216 4047 4053
mp 4024 4040 4054
imp 3235 4032
spec 106 67 734
spec 4056 5 4057
mp 427 4058 734
mp 4020 4055 4059
intro 4060
= 144 306
subst 4062 1 0 734 3250
subst 3235 1922 0 1996 4063
subst 395 67 0 4064 3251
mp 262 734 4065
intro 4066
mp 188 4061 4067
mp 113 734 4068
intro 4069
gen 4070
mp 429 734 4071
intro 4072
dne 4073
intro 4074
intro 4075
gen 4076
gen 4077
mp 434 4016 4078
intro 4079
* 17 51
+ 4081 1
= 4082 66
imp 4083 80
all 4084
imp 4085 80
= 25 4081
imp 4087 80
all 4088
imp 4089 80
* 108 51
= 109 4091
imp 4092 80
all 4093
imp 4094 80
+ 4091 1
= 4096 5
imp 4097 80
all 4098
imp 4099 80
imp 4100 117
imp 4095 4101
* 5 51
spec 2834 4103 2835
spec 4102 56 4104
= 5 4103
imp 395 117
spec 106 5 734
spec 4107 4103 4108
= 1 4081
spec 53 5 734
refl 4103
law 4112
subst 4110 4103 5 4111 4113
mp 4106 4109 4114
mp 4090 4105 4115
= 25 17
imp 4117 80
all 4118
imp 4119 80
= 4096 144
imp 4121 80
all 4122
imp 4123 80
imp 216 4124
imp 2890 4125
= 143 388
imp 4127 80
all 4128
imp 4129 80
imp 104 4130
imp 2894 4131
all 4132
= 2222 108
imp 4134 80
all 4135
imp 4136 80
= 2044 144
imp 4138 80
all 4139
imp 4140 80
imp 104 4141
imp 4137 4142
all 4143
all 4144
spec 153 5 734
spec 4145 5 4146
spec 4133 51 4147
spec 4126 1 4148
spec 88 5 734
mp 4120 4149 4150
mp 216 4151 734
mp 4086 4116 4152
intro 4153
gen 4154
gen 4155
mp 426 4080 4156
intro 4157
imp 261 80
imp 701 261
+ 378 1
= 4161 352
imp 4162 80
imp 387 4163
imp 4164 80
imp 4165 80
all 4166
imp 4167 80
imp 706 4168
imp 4169 80
imp 4160 4170
imp 4171 80
imp 2039 277
imp 4172 4173
imp 706 4174
imp 2067 393
imp 2055 4176
imp 647 4177
all 4178
imp 2094 80
imp 246 4180
imp 4181 80
imp 2093 4182
imp 2081 4183
imp 267 4184
all 4185
all 4186
spec 412 108 734
spec 4187 17 4188
spec 4179 5 4189
spec 4175 1 4190
= 0 17
imp 4192 80
= 2 108
imp 4194 80
all 4195
imp 4196 80
spec 1693 17 1694
spec 93 17 734
mp 4197 4198 4199
subst 187 0 17 734 1699
mp 261 734 4201
intro 4202
mp 4193 4200 4203
mp 267 4191 4204
mp 284 4205 734
mp 318 4206 734
mp 248 734 734
intro 4208
intro 4209
mp 250 4207 4210
intro 4211
dne 4212
mp 248 734 4213
intro 4214
+ 272 5
= 4216 1
mp 305 734 734
intro 4218
intro 4219
mp 317 734 4220
intro 4221
dne 4222
mp 261 4223 734
spec 3 1 734
= 4216 13
= 272 1
= 272 2106
refl 66
law 4229
subst 4228 17 0 734 4230
subst 4227 624 0 1875 4231
refl 247
law 4233
subst 4226 66 0 4232 4234
subst 4217 2 1 4225 4235
subst 4217 1 108 4224 4236
mp 248 734 4237
intro 4238
mp 4159 4215 4239
intro 4240
dne 4241
intro 4242
intro 4243
gen 4244
gen 4245
gen 4246
gen 4247
mp 419 4158 4248
intro 4249
mp 281 734 734
intro 4251
intro 4252
mp 283 734 4253
intro 4254
dne 4255
mp 267 4256 734
= 4216 123
imp 4258 80
imp 2731 4259
imp 4260 80
+ 503 17
= 4262 352
imp 4263 80
all 4264
imp 4265 80
imp 4266 80
imp 2731 4267
imp 4268 80
imp 377 4264
imp 4270 80
* 352 123
+ 4272 1
= 4273 677
imp 4274 80
imp 741 4275
imp 4276 80
= 5 17
imp 4278 80
imp 3021 4279
+ 378 5
= 4281 352
imp 4282 80
imp 651 4283
imp 4284 80
+ 4272 17
= 4286 677
imp 4287 80
imp 1414 4288
imp 4289 80
= 742 677
imp 4291 80
imp 741 4292
imp 4293 80
= 123 5
imp 4295 396
imp 4296 80
imp 4294 4297
imp 4290 4298
= 351 800
imp 4300 80
all 4301
imp 4302 80
* 677 352
+ 4304 108
= 4305 800
imp 4306 80
imp 4303 4307
imp 4308 80
+ 678 1
= 4310 800
imp 4311 80
imp 808 4312
imp 4313 80
= 352 5
imp 4315 3022
imp 4316 80
imp 4314 4317
imp 4309 4318
all 4319
* 800 677
+ 4321 17
= 4322 839
imp 4323 80
imp 1013 4324
imp 4325 80
+ 1401 1
= 4327 839
imp 4328 80
imp 843 4329
imp 4330 80
= 677 5
imp 4332 396
imp 4333 80
imp 4331 4334
imp 4326 4335
all 4336
all 4337
= 373 862
imp 4339 80
all 4340
imp 4341 80
+ 2190 17
= 4343 862
imp 4344 80
imp 4342 4345
imp 4346 80
= 936 862
imp 4348 80
imp 866 4349
imp 4350 80
imp 4351 398
imp 4347 4352
all 4353
all 4354
all 4355
= 379 902
imp 4357 80
imp 377 4358
imp 4359 80
= 389 902
imp 4361 80
imp 387 4362
imp 4363 80
imp 4364 398
imp 4360 4365
all 4366
all 4367
all 4368
all 4369
spec 405 352 734
spec 4370 123 4371
spec 4356 108 4372
spec 4338 5 4373
spec 4320 1 4374
spec 4299 17 4375
mp 4285 4376 734
mp 4271 4377 734
mp 4278 734 734
intro 4379
intro 4380
mp 4280 4378 4381
intro 4382
dne 4383
subst 4277 5 17 4384 734
intro 4385
mp 377 734 734
mp 4263 4387 734
intro 4388
mp 4271 4386 4389
mp 383 734 4390
intro 4391
gen 4392
mp 4265 734 4393
intro 4394
dne 4395
intro 4396
mp 4266 734 734
intro 4398
intro 4399
mp 4268 734 4400
intro 4401
dne 4402
mp 4266 4397 4403
intro 4404
mp 2731 734 734
intro 4406
intro 4407
mp 4268 734 4408
intro 4409
dne 4410
mp 2731 4405 4411
intro 4412
= 5 123
imp 701 4414
imp 706 4269
imp 4416 80
imp 4415 4417
mp 4416 734 734
intro 4419
intro 4420
mp 4418 734 4421
intro 4422
dne 4423
mp 706 4424 734
mp 4269 4413 4425
intro 4426
mp 274 734 734
intro 4428
intro 4429
mp 276 734 4430
intro 4431
dne 4432
mp 274 4427 4433
intro 4434
mp 271 734 734
intro 4436
intro 4437
mp 276 734 4438
intro 4439
dne 4440
mp 271 4435 4441
intro 4442
mp 277 4443 734
mp 4261 734 4444
intro 4445
gen 4446
mp 279 4257 4447
intro 4448
dne 4449
intro 4450
intro 4451
intro 4452
gen 4453
gen 4454
gen 4455
gen 4456
mp 413 4250 4457
intro 4458
= 352 189
imp 4460 80
all 4461
spec 217 123 734
= 212 224
imp 4464 80
all 4465
imp 4466 80
= 212 350
imp 4468 80
all 4469
imp 4470 80
imp 2674 216
imp 4471 4472
imp 104 216
imp 294 4474
all 4475
spec 121 51 734
spec 4476 164 4477
spec 4473 123 4478
imp 93 222
spec 171 0 734
spec 4480 17 4481
mp 4197 4482 4199
mp 4467 4479 4483
intro 4387
intro 4485
mp 382 734 4486
intro 4487
dne 4488
mp 377 4484 4489
mp 647 4463 4490
= 123 17
imp 394 80
imp 4492 4493
imp 4494 80
= 351 6
imp 4496 80
all 4497
imp 4498 80
* 189 123
+ 4500 108
= 4501 677
imp 4502 80
imp 4499 4503
imp 4504 80
* 189 17
+ 4506 5
= 4507 677
imp 4508 80
imp 169 4509
imp 4510 80
= 109 352
imp 4512 80
all 4513
imp 4514 80
= 2234 5
imp 4516 80
all 4517
imp 4518 80
= 8 677
imp 4520 80
all 4521
imp 4522 80
= 352 1
imp 4523 4524
imp 4519 4525
spec 210 123 734
spec 4526 17 4527
= 373 164
imp 4529 80
all 4530
imp 4531 80
* 6 108
+ 4533 17
= 4534 800
+ 55 123
= 4536 800
= 8 123
imp 4538 80
all 4539
imp 4540 80
imp 4537 4541
imp 4535 4542
imp 4532 4543
= 351 224
imp 4545 80
all 4546
imp 4547 80
* 164 5
+ 4549 108
= 4550 839
* 164 1
+ 4552 352
= 4553 839
imp 4554 200
imp 4551 4555
imp 4548 4556
all 4557
+ 353 1
= 4559 350
imp 4560 80
all 4561
imp 4562 80
* 224 5
+ 4564 123
= 4565 862
+ 229 17
= 4567 862
imp 4568 200
imp 4566 4569
imp 4563 4570
all 4571
all 4572
= 359 902
= 362 902
imp 4575 200
imp 4574 4576
imp 357 4577
all 4578
all 4579
all 4580
= 359 1116
= 362 1116
imp 4583 200
imp 4582 4584
imp 357 4585
all 4586
all 4587
all 4588
all 4589
spec 371 677 734
spec 4590 1 4591
spec 4581 5 4592
spec 4573 108 4593
spec 4558 17 4594
spec 4544 123 4595
mp 169 4596 734
mp 4508 4597 734
mp 4502 4598 734
mp 4137 4528 4599
= 4559 164
imp 4601 80
all 4602
imp 4603 80
* 6 352
+ 4605 123
= 4606 800
+ 55 17
= 4608 800
imp 4609 4523
imp 4607 4610
imp 4604 4611
s 677
+ 4613 1
= 4614 224
imp 4615 80
all 4616
imp 4617 80
+ 4549 352
= 4619 839
+ 4552 108
= 4621 839
imp 4622 200
imp 4620 4623
imp 4618 4624
all 4625
s 800
+ 4627 1
= 4628 350
imp 4629 80
all 4630
imp 4631 80
+ 4564 677
= 4633 862
imp 4634 4569
imp 4632 4635
all 4636
all 4637
spec 4581 108 4592
spec 4638 5 4639
spec 4626 123 4640
spec 4612 17 4641
mp 4499 4642 734
mp 4502 4643 734
mp 4508 4644 734
mp 4515 4600 4645
mp 4492 734 4646
+ 4500 5
= 4501 4648
= 2572 42
imp 4650 4492
= 2223 13
imp 4652 4315
all 4653
spec 46 108 734
spec 4654 5 4655
spec 4651 4500 4656
= 4606 1
= 800 1
= 4534 4608
refl 123
law 4661
subst 779 123 17 4646 4662
refl 4507
law 4664
subst 4660 17 123 4663 4665
= 1 4534
subst 4667 4507 677 734 4665
subst 4659 4507 4648 4666 4668
subst 4658 677 4648 4669 734
mp 4649 4657 4670
mp 394 4647 4671
intro 4672
intro 4673
mp 4508 734 734
intro 4675
intro 4676
mp 4510 734 4677
intro 4678
dne 4679
mp 4508 4674 4680
intro 4681
mp 169 734 734
intro 4683
intro 4684
mp 4510 734 4685
intro 4686
dne 4687
mp 169 4682 4688
intro 4689
+ 2110 17
= 4691 800
imp 4692 80
imp 2664 4693
imp 4694 80
subst 4695 352 189 734 734
mp 4511 4690 4696
intro 4697
mp 4502 734 734
intro 4699
intro 4700
mp 4504 734 4701
intro 4702
dne 4703
mp 4502 4698 4704
intro 4705
mp 4499 734 734
intro 4707
intro 4708
mp 4504 734 4709
intro 4710
dne 4711
mp 4499 4706 4712
intro 4713
= 4559 5
imp 4715 80
all 4716
imp 4717 80
+ 3309 123
= 4719 800
imp 4720 80
imp 4718 4721
imp 4722 80
subst 4723 352 189 734 734
mp 4505 4714 4724
mp 4495 734 4725
intro 4726
gen 4727
mp 4462 4491 4728
intro 4729
dne 4730
intro 4731
intro 4732
gen 4733
gen 4734
gen 4735
gen 4736
gen 4737
gen 4738
mp 406 4459 4739
intro 4740
* 353 17
+ 4742 123
s 4743
+ 4744 1
= 4745 4743
imp 4746 80
all 4747
imp 4748 80
spec 177 359 734
* 353 5
+ 4751 108
+ 4752 1
= 4753 4743
imp 4754 80
all 4755
imp 4756 80
= 4745 4752
imp 4758 80
all 4759
imp 4760 80
* 4613 108
+ 4762 352
s 4763
+ 4764 1
* 4613 17
+ 4766 123
= 4765 4767
imp 4768 80
all 4769
imp 4770 80
+ 4767 1
= 4772 5
imp 4773 80
all 4774
imp 4775 80
= 4765 5
imp 4777 80
all 4778
imp 4779 80
imp 4776 4780
imp 4771 4781
* 4627 123
+ 4783 677
s 4784
+ 4785 1
= 4786 17
imp 4787 80
all 4788
imp 4789 80
= 4786 5
imp 4791 80
all 4792
imp 4793 80
imp 104 4794
imp 4790 4795
all 4796
s 359
spec 121 4798 734
spec 4797 362 4799
spec 4782 359 4800
+ 4742 353
+ 4802 1
= 4803 4752
imp 4804 80
all 4805
imp 4806 80
= 4745 4802
imp 4808 80
all 4809
imp 4810 80
+ 4762 4613
= 4765 4812
imp 4813 80
all 4814
imp 4815 80
+ 4812 1
= 4817 5
imp 4818 80
all 4819
imp 4820 80
imp 4821 4780
imp 4816 4822
+ 358 350
spec 4797 4824 4799
spec 4823 362 4825
+ 4742 350
+ 4827 1
= 4828 4802
imp 4829 80
all 4830
imp 4831 80
= 4745 4827
imp 4833 80
all 4834
imp 4835 80
+ 4762 353
= 4765 4837
imp 4838 80
all 4839
imp 4840 80
+ 4837 1
= 4842 5
imp 4843 80
all 4844
imp 4845 80
imp 4846 4780
imp 4841 4847
+ 358 224
spec 4797 4849 4799
spec 4848 4824 4850
= 4798 4849
= 4744 1
imp 4853 4780
spec 106 4798 734
spec 4854 4849 4855
= 1 4827
addS 358 108
law 4858
refl 4849
law 4860
subst 4857 4849 4798 4859 4861
mp 4852 4856 4862
mp 4836 4851 4863
+ 4742 1
= 4865 4742
imp 4866 80
all 4867
imp 4868 80
+ 4762 1
= 4870 4762
imp 4871 80
all 4872
imp 4873 80
+ 4762 5
= 4842 4875
imp 4876 80
all 4877
imp 4878 80
imp 4718 4879
imp 4874 4880
+ 4783 1
= 4882 4783
imp 4883 80
all 4884
imp 4885 80
+ 4783 17
+ 4887 1
+ 4783 5
= 4888 4889
imp 4890 80
all 4891
imp 4892 80
imp 104 4893
imp 4886 4894
all 4895
s 839
* 4897 352
+ 4898 1
= 4899 108
imp 4900 80
all 4901
imp 4902 80
+ 4898 17
+ 4904 1
= 4905 131
imp 4906 80
all 4907
imp 4908 80
imp 104 4909
imp 4903 4910
all 4911
all 4912
spec 140 358 734
spec 4913 358 4914
spec 4896 224 4915
spec 4881 350 4916
spec 88 358 734
mp 4869 4917 4918
mp 357 4919 734
mp 4832 4864 4920
mp 4811 4826 4921
+ 4751 1
= 4923 4752
imp 4924 80
all 4925
imp 4926 80
= 4803 4751
imp 4928 80
all 4929
imp 4930 80
= 4817 4766
imp 4932 80
all 4933
imp 4934 80
+ 4766 1
= 4936 5
imp 4937 80
all 4938
imp 4939 80
imp 4940 4821
imp 4935 4941
+ 4783 4627
+ 4943 1
= 4944 17
imp 4945 80
all 4946
imp 4947 80
= 4944 5
imp 4949 80
all 4950
imp 4951 80
imp 104 4952
imp 4948 4953
all 4954
spec 121 4824 734
spec 4955 361 4956
spec 4942 362 4957
* 353 164
+ 4959 1
= 4960 4751
imp 4961 80
all 4962
imp 4963 80
= 4803 4959
imp 4965 80
all 4966
imp 4967 80
* 4613 224
= 4817 4969
imp 4970 80
all 4971
imp 4972 80
+ 4969 1
= 4974 5
imp 4975 80
all 4976
imp 4977 80
imp 4978 4821
imp 4973 4979
* 350 6
spec 4955 4981 4956
spec 4980 361 4982
= 4824 4981
= 4802 1
imp 4985 4821
spec 106 4824 734
spec 4986 4981 4987
= 1 4959
mulS 350 5
law 4990
refl 4981
law 4992
subst 4989 4981 4824 4991 4993
mp 4984 4988 4994
mp 4968 4983 4995
= 4559 353
imp 4997 80
all 4998
imp 4999 80
= 4614 4613
imp 5001 80
all 5002
imp 5003 80
* 4613 5
= 4974 5005
imp 5006 80
all 5007
imp 5008 80
imp 2664 5009
imp 5004 5010
= 4628 4627
imp 5012 80
all 5013
imp 5014 80
* 4627 17
+ 5016 1
* 4627 5
= 5017 5018
imp 5019 80
all 5020
imp 5021 80
imp 104 5022
imp 5015 5023
all 5024
+ 4897 1
= 5026 108
imp 5027 80
all 5028
imp 5029 80
* 4897 17
+ 5031 1
= 5032 144
imp 5033 80
all 5034
imp 5035 80
imp 104 5036
imp 5030 5037
all 5038
all 5039
spec 153 350 734
spec 5040 350 5041
spec 5025 6 5042
spec 5011 1 5043
spec 88 350 734
mp 5000 5044 5045
mp 182 5046 734
mp 4964 4996 5047
mp 4931 4958 5048
= 362 362
spec 4925 17 734
refl 362
law 5052
mp 5050 5051 5053
intro 5054
mp 4927 5049 5055
mp 4807 4922 5056
mp 4761 4801 5057
= 362 359
= 4752 1
imp 5060 4776
spec 106 362 734
spec 5061 359 5062
= 1 4743
refl 359
law 5065
subst 5064 359 352 734 5066
subst 5060 352 359 5067 734
mp 5059 5063 5068
mp 4757 5058 5069
mp 4749 4750 5070
intro 5071
imp 200 80
spec 348 1 734
spec 347 5 5074
mp 5073 5075 734
mp 182 5072 5076
intro 5077
dne 5078
intro 5079
intro 5080
intro 5081
gen 5082
gen 5083
gen 5084
gen 5085
gen 5086
gen 5087
mp 372 4741 5088
intro 5089
imp 1728 80
spec 206 1 734
spec 205 5 5092
mp 200 5093 3909
spec 4107 1 4108
subst 1728 1 5 734 1737
mp 100 5095 5096
mp 104 734 5097
intro 5098
mp 5091 5094 5099
intro 5100
gen 5101
gen 5102
mp 349 5090 5103
intro 5104
imp 726 80
all 5106
imp 5107 80
imp 216 5108
spec 259 5 734
spec 5109 1 5110
mp 216 5111 4053
imp 318 80
all 5113
imp 5114 80
imp 2039 80
all 5116
imp 5117 80
spec 5116 1 734
imp 277 2039
imp 393 2067
all 5121
imp 4182 2093
all 5123
all 5124
spec 322 108 734
spec 5125 17 5126
spec 5122 5 5127
spec 5120 1 5128
mp 251 5129 734
mp 318 5119 5130
intro 5131
mp 5118 734 5132
intro 5133
gen 5134
mp 253 734 5135
intro 5136
dne 5137
mp 5115 734 5138
intro 5139
gen 5140
mp 256 5112 5141
intro 5142
dne 5143
mp 344 734 5144
intro 5145
= 5 5
imp 187 5147
+ 56 17
= 5149 17
imp 5150 80
all 5151
imp 5152 80
imp 5153 80
imp 182 5154
imp 5155 80
imp 216 5156
imp 5157 80
imp 5148 5158
imp 5159 80
spec 342 5 734
intro 1840
mp 5148 734 5162
imp 216 1691
spec 185 0 734
spec 5164 1 5165
mp 216 5166 734
mp 1690 5167 3029
intro 5168
dne 5169
intro 5170
mp 5157 5163 5171
intro 5172
mp 5160 5161 5173
intro 5174
mp 344 734 5175
intro 5176
mp 188 5146 5177
intro 5178
dne 5179
gen 5180
gen 5181
mp 346 5105 5182
intro 5183
spec 5164 17 5165
= 212 164
imp 5186 80
all 5187
imp 5188 80
imp 182 216
imp 5189 5190
spec 4476 189 4477
spec 5191 17 5192
spec 4480 1 4481
mp 93 5194 4011
mp 222 5193 5195
mp 246 734 734
intro 5197
intro 5198
mp 250 734 5199
intro 5200
dne 5201
mp 246 5196 5202
mp 267 5185 5203
mp 4192 5204 3685
intro 5205
dne 5206
intro 5207
mp 305 734 5208
mp 246 734 5202
spec 309 5 734
mp 250 734 4210
intro 5212
dne 5213
mp 248 5211 5214
intro 5215
mp 311 5210 5216
intro 5217
intro 5218
mp 315 5209 5219
intro 5220
intro 5221
gen 5222
gen 5223
gen 5224
gen 5225
mp 323 5184 5226
intro 5227
imp 1958 80
imp 393 80
all 5230
imp 5231 80
imp 706 5232
imp 5233 80
imp 702 5234
imp 5235 80
imp 5236 80
all 5237
imp 5238 80
spec 5237 5 734
imp 277 4172
imp 393 2055
all 5242
imp 4182 2081
all 5244
all 5245
spec 288 108 734
spec 5246 17 5247
spec 5243 5 5248
spec 5241 1 5249
mp 251 5250 734
mp 284 5240 5251
intro 5252
mp 5239 734 5253
intro 5254
gen 5255
mp 253 734 5256
intro 5257
dne 5258
mp 5229 734 5259
intro 5260
gen 5261
mp 256 5112 5262
intro 5263
dne 5264
mp 301 734 5265
intro 5266
= 0 0
imp 187 5268
+ 1930 1
= 5270 17
imp 5271 80
imp 329 5272
imp 5273 80
imp 5274 80
all 5275
imp 5276 80
imp 216 5277
imp 5278 80
imp 5269 5279
imp 5280 80
spec 299 0 734
intro 1699
mp 5269 734 5283
mp 5278 5284 5171
intro 5285
mp 5281 5282 5286
intro 5287
mp 301 734 5288
intro 5289
mp 188 5267 5290
intro 5291
dne 5292
gen 5293
gen 5294
mp 303 5228 5295
intro 5296
mp 263 734 5208
spec 278 1 734
mp 251 5299 734
intro 5300
intro 5301
mp 281 5298 5302
intro 5303
intro 5304
gen 5305
gen 5306
gen 5307
gen 5308
mp 289 5297 5309
intro 5310
spec 217 1 734
mp 216 5312 734
imp 1952 80
all 5314
imp 5315 80
imp 1965 80
all 5317
imp 5318 80
subst 324 5 189 734 1840
= 7 164
imp 5321 80
all 5322
imp 5323 80
+ 4552 5
= 5325 123
imp 5326 80
all 5327
imp 5328 80
imp 5329 80
imp 5324 5330
imp 5331 80
imp 5332 80
all 5333
spec 241 1 734
spec 240 17 5335
= 7 350
imp 5337 80
all 5338
imp 5339 80
+ 4564 1
= 5341 352
imp 5342 80
imp 5340 5343
imp 5344 80
imp 5345 80
all 5346
imp 5347 80
imp 5348 80
all 5349
imp 5350 80
= 7 353
imp 5352 80
all 5353
imp 5354 80
+ 358 1
= 5356 677
imp 5357 80
imp 5355 5358
imp 5359 80
imp 5360 80
all 5361
imp 5362 80
imp 5363 80
all 5364
imp 5365 80
spec 5364 1 734
= 165 224
imp 5368 80
all 5369
imp 5370 80
imp 5371 5327
imp 5372 80
spec 5346 5 734
mp 5371 734 734
mp 5326 5375 734
intro 5376
mp 5373 5374 5377
intro 5378
mp 5348 5367 5379
intro 5380
mp 5366 734 5381
intro 5382
gen 5383
mp 5328 734 5384
intro 5385
dne 5386
intro 5387
mp 5329 734 734
intro 5389
intro 5390
mp 5331 734 5391
intro 5392
dne 5393
mp 5329 5388 5394
intro 5395
mp 5324 734 734
intro 5397
intro 5398
mp 5331 734 5399
intro 5400
dne 5401
mp 5324 5396 5402
intro 5403
mp 5332 5404 734
mp 5351 734 5405
intro 5406
gen 5407
mp 5334 5336 5408
intro 5409
dne 5410
subst 5319 189 5 5320 5411
mp 5316 734 5412
intro 5413
gen 5414
mp 192 5313 5415
intro 5416
dne 5417
intro 5418
gen 5419
gen 5420
mp 260 5311 5421
intro 5422
= 230 164
imp 5424 80
all 5425
imp 5426 80
imp 5427 80
imp 228 5428
imp 5429 80
imp 5430 80
all 5431
imp 5432 80
imp 240 5433
all 5434
= 5325 0
imp 5436 80
all 5437
imp 5438 80
imp 5439 80
imp 5324 5440
imp 5441 80
imp 5442 80
all 5443
imp 5444 80
ind 240
+ 55 0
= 5447 0
imp 5448 80
all 5449
imp 5450 80
imp 5451 80
imp 222 5452
imp 5453 80
spec 5443 0 734
spec 222 1 734
mp 222 734 5456
* 189 0
+ 5458 0
= 5459 0
spec 5449 0 734
* 6 0
+ 5462 0
= 5463 1
mul0 189
law 5465
add0 5458
law 5467
subst 5464 5458 0 5466 5468
mp 5460 5461 5469
intro 5470
mp 5451 5457 5471
intro 5472
mp 5454 5455 5473
intro 5474
mp 5445 5446 5475
+ 361 5
= 5477 224
imp 5478 80
all 5479
imp 5480 80
imp 5481 80
imp 5340 5482
imp 5483 80
imp 5484 80
all 5485
imp 5486 80
mp 234 734 734
intro 5488
intro 5489
mp 236 734 5490
intro 5491
dne 5492
* 353 1
+ 5494 5
= 5495 350
imp 5496 80
all 5497
imp 5498 80
imp 5499 80
imp 5355 5500
imp 5501 80
imp 5502 80
all 5503
imp 5504 80
= 6 224
imp 5506 80
s 164
+ 5508 1
= 5509 350
imp 5510 80
all 5511
imp 5512 80
+ 361 164
= 5514 224
imp 5515 80
all 5516
imp 5517 80
imp 5518 80
imp 5513 5519
imp 5520 80
spec 5503 6 734
= 165 350
imp 5523 80
all 5524
imp 5525 80
= 164 1
imp 5527 80
s 224
+ 5529 1
= 5530 5
imp 5531 80
all 5532
imp 5533 80
imp 5528 5534
imp 2664 5535
spec 206 6 734
spec 5536 224 5537
mp 5526 5538 734
mp 5507 5539 734
mp 5513 734 5540
+ 229 6
= 5542 164
spec 5516 1 734
+ 358 164
= 5545 1
s 230
+ 358 17
s 5548
= 5549 189
refl 5547
law 5551
subst 5550 230 17 734 5552
addS 229 5
law 5554
subst 5546 5547 164 5553 5555
mp 5543 5544 5556
intro 5557
mp 5518 5541 5558
intro 5559
mp 5521 5522 5560
intro 5561
mp 5505 734 5562
intro 5563
+ 361 0
= 5565 224
imp 5566 80
all 5567
imp 5568 80
imp 5569 80
imp 4471 5570
imp 5571 80
spec 5503 0 734
spec 222 108 734
mp 4471 734 5574
* 224 189
+ 5576 0
= 5577 164
spec 5567 189 734
+ 4981 0
= 5580 1
+ 229 224
= 4824 1
+ 61 1
+ 61 164
= 5584 5585
= 1 350
= 1 164
refl 6
law 5589
subst 5588 6 224 734 5590
refl 224
law 5592
subst 5587 224 6 5591 5593
+ 55 6
refl 5595
law 5596
subst 5586 6 224 5594 5597
subst 5583 5542 164 5556 5598
mulS 224 1
law 5600
add0 5576
law 5602
subst 5581 5576 5582 5601 5603
subst 5581 5582 164 5599 5604
mp 5578 5579 5605
intro 5606
mp 5569 5575 5607
intro 5608
mp 5572 5573 5609
intro 5610
mp 5505 734 5611
intro 5612
mp 5507 5564 5613
intro 5614
dne 5615
mp 5505 734 5616
intro 5617
gen 5618
mp 233 5493 5619
intro 5620
dne 5621
intro 5622
mp 228 734 734
intro 5624
intro 5625
mp 236 734 5626
intro 5627
dne 5628
mp 228 5623 5629
mp 5487 734 5630
intro 5631
gen 5632
mp 239 734 5633
intro 5634
dne 5635
intro 5636
gen 5637
mp 5435 5476 5638
gen 5639
mp 242 5423 5640
intro 5641
gen 5195
mp 223 5642 5643
intro 5644
spec 194 1 734
mp 188 5646 5169
intro 5647
gen 5648
mp 218 5645 5649
intro 5650
spec 2677 1 2678
spec 2740 5 5652
imp 396 2664
imp 117 5654
spec 206 5 734
spec 5655 1 5656
mp 104 5657 734
mp 183 5658 734
mp 182 5653 5659
mp 200 5660 734
mp 2765 2766 5661
intro 5662
dne 5663
intro 5664
intro 5665
gen 5666
gen 5667
mp 211 5651 5668
intro 5669
mp 188 5646 734
= 351 108
imp 5672 80
all 5673
imp 5674 80
spec 5673 1 734
+ 350 5
= 5677 1
= 1 129
refl 131
law 5680
subst 5679 131 17 734 5681
subst 304 17 131 5682 3684
= 5677 124
+ 51 2279
+ 108 189
+ 123 6
= 1 5687
= 5687 1
+ 108 212
+ 51 5
+ 123 5691
= 5692 1
+ 51 109
+ 51 2899
= 5695 212
spec 2573 1 2574
refl 5694
law 5698
subst 5696 109 2279 5697 5699
+ 123 212
+ 51 124
= 5701 5702
+ 352 8
+ 5 2222
= 5704 5705
all 5706
spec 34 108 734
spec 5707 51 5708
spec 5703 1 5709
subst 5693 5694 5685 5700 5710
= 5687 124
= 6 1
+ 1 51
spec 15 1 734
spec 14 51 5715
+ 5 51
= 1 5717
= 5717 1
+ 1 0
s 5720
s 3148
= 5722 189
add0 1
law 5724
refl 5721
law 5726
subst 5723 5720 1 5725 5727
addS 1 0
law 5729
subst 5719 5721 189 5728 5730
refl 5714
law 5732
subst 5718 5714 189 5731 5733
subst 5713 5714 212 5716 5734
refl 5686
law 5736
subst 5712 189 212 5735 5737
subst 5689 5690 5685 5711 5738
subst 5688 5686 5685 5739 5737
+ 51 108
+ 5741 1
+ 51 123
+ 5743 5
= 5744 1
+ 5743 1
= 5746 5702
+ 5691 1
+ 51 8
= 5748 5749
all 5750
spec 23 51 734
spec 5751 108 5752
spec 5747 1 5753
subst 5745 5694 5685 5700 5754
= 5677 13
= 350 1
+ 108 51
spec 2573 51 2574
+ 123 51
= 1 5760
= 5760 1
s 1871
s 3183
= 5764 189
refl 5763
law 5766
subst 5765 1871 108 1873 5767
addS 108 0
law 5769
subst 5762 5763 224 5768 5770
refl 5758
law 5772
subst 5761 5758 224 5771 5773
subst 5757 5758 5741 5759 5774
refl 373
law 5776
subst 5756 224 5741 5775 5777
subst 5678 5742 5685 5755 5778
subst 5678 5685 5686 5740 5779
subst 5684 189 5 5320 5780
subst 5678 131 17 5683 5781
mp 2735 5676 5782
intro 5783
mp 5675 734 5784
intro 5785
gen 5786
mp 192 5671 5787
intro 5788
dne 5789
mp 2738 734 5790
intro 5791
= 108 109
subst 5793 0 1 3029 3035
subst 3021 25 5 734 5794
mp 37 734 5795
intro 5796
dne 5797
mp 2738 734 5798
intro 5799
mp 188 5792 5800
intro 5801
dne 5802
mp 2738 734 5803
intro 5804
gen 5805
mp 103 734 5806
intro 5807
dne 5808
intro 5809
intro 5810
gen 5811
gen 5812
mp 207 5670 5813
intro 5814
imp 182 80
= 8 164
imp 5817 80
all 5818
imp 5819 80
imp 5816 5820
all 5821
imp 202 5822
all 5823
imp 93 80
imp 5825 438
all 5826
ind 202
mp 93 734 4011
intro 5829
dne 5830
intro 5831
gen 5832
mp 5827 5828 5833
= 25 224
imp 5835 80
all 5836
imp 5837 80
= 8 350
imp 5839 80
all 5840
imp 5841 80
spec 171 1 734
spec 170 17 5843
imp 2660 80
imp 5845 4541
spec 5846 1 734
imp 2660 4499
spec 171 17 734
spec 5848 1 5849
mp 117 5850 734
subst 2674 189 5 5320 5851
mp 2738 734 5852
intro 5853
mp 2801 5847 5854
mp 2625 5844 5855
subst 5842 189 5 5320 5856
mp 5838 734 5857
intro 5858
gen 5859
mp 192 5671 5860
intro 5861
dne 5862
mp 5820 734 5863
intro 5864
= 8 224
imp 5866 80
all 5867
imp 5868 80
spec 93 6 734
subst 5869 0 1 3029 5870
mp 5820 734 5871
intro 5872
mp 188 5865 5873
intro 5874
dne 5875
intro 5876
gen 5877
intro 5878
gen 5879
mp 5824 5834 5880
mp 203 5815 5881
intro 5882
= 189 0
imp 5884 80
= 6 189
imp 5886 80
all 5887
imp 5888 80
imp 5885 5889
imp 194 5890
all 5891
imp 5268 80
= 0 189
imp 5894 80
all 5895
imp 5896 80
imp 5893 5897
ind 194
mp 5268 734 1699
intro 5900
dne 5901
intro 5902
mp 5898 5899 5903
= 189 189
spec 5887 1 734
refl 189
law 5907
mp 5905 5906 5908
intro 5909
intro 5910
intro 5911
gen 5912
mp 5892 5904 5913
mp 195 5883 5914
intro 5915
mp 182 5653 734
spec 106 1 734
spec 105 5 5918
mp 1728 5919 1841
mp 200 5917 5920
mp 2765 2766 5921
intro 5922
intro 5923
gen 5924
gen 5925
mp 186 5916 5926
intro 5927
nz 1
law 5929
+ 5 189
= 5931 3148
+ 1 6
= 5933 5720
= 6 0
imp 5934 5935
+ 1 164
= 5937 13
= 164 5
imp 5938 5939
all 5940
spec 46 189 734
spec 5941 0 5942
spec 5936 5 5943
+ 17 6
= 5945 1
+ 164 5
= 5947 1
subst 5948 5 3148 3154 734
+ 51 13
= 1 5947
+ 51 17
+ 5952 5
= 5953 1
+ 51 18
= 5955 212
refl 5749
law 5957
subst 5956 8 13 3661 5958
+ 5952 1
+ 51 25
= 5960 5961
spec 5751 5 5752
spec 5962 1 5963
subst 5954 5749 5950 5959 5964
= 5947 13
spec 2119 51 2120
+ 17 51
= 1 5968
= 5968 1
s 1860
= 5971 189
refl 5722
law 5973
subst 5972 3148 5 3151 5974
addS 5 0
law 5976
subst 5970 5722 6 5975 5977
refl 5717
law 5979
subst 5969 5717 6 5978 5980
subst 5527 5717 5691 5967 5981
refl 7
law 5983
subst 5966 6 5691 5982 5984
subst 5948 5748 5950 5965 5985
subst 5951 7 5950 5986 5984
+ 5 212
+ 17 5691
= 5989 1
+ 17 212
= 5991 5961
+ 108 8
+ 5 109
= 5993 5994
all 5995
spec 34 5 734
spec 5996 51 5997
spec 5992 1 5998
subst 5990 5749 5950 5959 5999
= 5945 25
refl 5931
law 6002
subst 6001 189 212 5735 6003
subst 5946 5988 5950 6000 6004
subst 5946 5950 7 5987 6005
subst 5946 7 3148 5949 6006
mp 5932 5944 6007
mp 5884 5930 6008
mp 80 734 6009
intro 6010
gen 6011
mp 175 734 6012
intro 6013
dne 6014
intro 6015
gen 6016
mp 178 5928 6017
intro 6018
spec 4530 1 734
+ 224 5
= 6021 189
subst 324 5 25 3007 1840
= 6021 1
+ 51 42
s 25
s 131
= 1 6027
= 6027 1
+ 42 51
+ 560 51
= 6031 1
+ 1 5952
= 5988 5749
spec 34 1 734
spec 33 51 6035
spec 6034 17 6036
+ 1 5968
+ 5 5758
= 6039 8
spec 2280 51 2281
refl 6038
law 6042
subst 6040 5968 5952 6041 6043
= 2767 5994
spec 23 1 734
spec 22 17 6046
spec 6045 51 6047
subst 6032 6038 6033 6044 6048
subst 6032 6033 6025 6037 6049
s 42
= 1 6031
+ 42 0
s 6053
+ 560 0
s 6055
= 6056 189
add0 42
law 6058
refl 6054
law 6060
subst 6057 6053 42 6059 6061
addS 42 0
law 6063
subst 6032 6054 6051 6062 6064
refl 6030
law 6066
subst 6052 6030 6051 6065 6067
= 6027 189
refl 6026
law 6070
subst 6069 25 42 2282 6071
subst 6029 6051 6030 6068 6072
subst 6029 6030 6025 6050 6073
subst 6028 6026 6025 6074 6071
+ 5741 5
= 6076 1
+ 51 131
= 6078 212
refl 5961
law 6080
subst 6079 25 42 2282 6081
= 5742 5694
spec 5751 17 5752
spec 6083 1 6084
subst 6077 5961 6025 6082 6085
= 6021 13
= 224 1
= 1 5758
= 5758 1
= 5763 189
refl 5971
law 6092
subst 6091 1860 17 1862 6093
addS 17 0
law 6095
subst 6090 5971 164 6094 6096
refl 5968
law 6098
subst 6089 5968 164 6097 6099
subst 6088 5968 5952 6041 6100
refl 165
law 6102
subst 6087 164 5952 6101 6103
subst 6024 5960 6025 6086 6104
subst 6024 6025 6026 6075 6105
subst 6022 25 5 6023 6106
mp 166 6020 6107
intro 6108
mp 4532 734 6109
intro 6110
gen 6111
mp 103 734 6112
intro 6113
dne 6114
intro 6115
gen 6116
gen 6117
mp 172 6019 6118
intro 6119
spec 126 1 734
+ 109 5
= 6122 18
= 3342 109
= 2899 108
imp 6124 6125
= 2911 8
= 2910 5
imp 6127 6128
all 6129
spec 40 109 734
spec 6130 17 6131
spec 6126 5 6132
+ 2899 17
= 6134 1
+ 1 560
+ 129 5
= 1 6137
= 6137 1
+ 475 5
= 6140 1
+ 5 2279
spec 5996 1 5997
spec 32 108 6143
+ 17 2899
= 6145 25
refl 5994
law 6147
subst 6146 109 2279 5697 6148
+ 17 124
= 2776 6150
= 155 5993
all 6152
spec 23 5 734
spec 6153 108 6154
spec 6151 1 6155
subst 6141 5994 6142 6149 6156
subst 6141 6142 6136 6144 6157
= 6137 13
refl 155
law 6160
subst 6159 131 560 2575 6161
subst 6139 2767 6136 6158 6162
subst 6138 155 6136 6163 6161
+ 2279 5
+ 2630 17
= 6166 1
+ 1 131
+ 5 129
= 6169 8
refl 6168
law 6171
subst 6170 131 560 2575 6172
+ 2630 1
= 6174 3325
spec 22 108 6046
spec 6175 5 6176
subst 6167 6168 6136 6173 6177
= 6134 42
refl 6122
law 6180
subst 6179 109 2279 5697 6181
subst 6135 6165 6136 6178 6182
subst 6135 6136 155 6164 6183
subst 6135 155 18 734 6184
mp 6123 6133 6185
mp 110 6121 6186
intro 6187
mp 128 734 6188
intro 6189
gen 6190
mp 158 734 6191
intro 6192
dne 6193
intro 6194
gen 6195
gen 6196
gen 6197
mp 163 6120 6198
intro 6199
* 352 108
+ 6201 1
= 6202 142
imp 6203 80
all 6204
imp 6205 80
* 677 123
+ 6207 1
= 6208 6201
imp 6209 80
all 6210
imp 6211 80
* 5 108
+ 6213 503
+ 6201 6214
= 6215 142
spec 6210 6214 734
* 17 123
+ 6218 61
+ 6207 6219
= 6220 2110
= 1 2924
refl 2912
law 6223
subst 6222 2912 123 734 6224
subst 779 123 2912 6225 4662
* 2924 5
+ 6218 6227
+ 6207 6228
* 2924 1
= 6229 6230
= 1 2899
refl 109
law 6233
subst 6232 109 17 734 6234
subst 304 17 109 6235 3684
= 6229 1
* 108 352
+ 6213 6238
+ 3309 6239
+ 61 6240
* 2912 109
* 2924 2899
= 1 6243
= 6243 1
* 2637 2279
+ 17 677
* 6247 2630
= 6248 1
+ 61 6213
+ 3309 6238
+ 6250 6251
* 5 17
+ 6253 6218
* 123 677
+ 3315 6255
+ 6254 6256
= 6257 1
+ 6213 6251
+ 61 6259
+ 6218 6256
+ 6253 6261
+ 6253 1
= 6262 6263
+ 6218 3320
+ 6218 1
+ 3315 6266
= 6265 6267
+ 6238 8
+ 6238 1
+ 5 6270
= 6269 6271
all 6272
spec 34 6213 734
spec 6273 3309 6274
spec 6268 6238 6275
refl 6260
law 6277
subst 6264 6259 6240 6276 6278
+ 6254 1
+ 6253 6266
= 6280 6281
* 17 108
+ 6283 5
+ 6284 1
+ 6283 8
= 6285 6286
all 6287
spec 23 61 734
spec 6288 6213 6289
spec 6282 6251 6290
subst 6258 6260 6241 6279 6291
* 5 2279
* 352 2279
+ 6293 6294
* 17 2630
* 677 2630
+ 6296 6297
= 6298 1
+ 6250 6294
+ 6254 6297
= 6301 6280
= 6297 1
+ 479 6201
+ 678 6207
= 6305 1
+ 3309 6201
+ 3315 6207
= 6308 3320
spec 3352 108 3353
refl 6307
law 6311
subst 6309 6201 6238 6310 6312
+ 1 6207
= 6305 6314
refl 6304
law 6316
subst 6315 479 3309 3354 6317
subst 6306 6307 6251 6313 6318
* 677 8
+ 678 680
= 6320 6321
spec 3960 1 3961
spec 6322 108 6323
subst 6303 6304 6251 6319 6324
refl 6300
law 6326
subst 6302 6294 6251 6325 6327
+ 1 6297
= 6298 6329
= 6296 1
+ 56 6213
+ 66 6218
+ 1 6218
= 6333 6334
= 67 2106
spec 63 5 734
spec 6336 1 6337
refl 6332
law 6339
subst 6335 56 61 6338 6340
* 108 8
+ 144 306
= 6342 6343
all 6344
spec 71 5 734
spec 6345 1 6346
spec 69 108 6347
subst 6331 6332 6250 6341 6348
refl 6295
law 6350
subst 6330 6293 6250 6349 6351
subst 6299 6300 6252 6328 6352
* 6247 1
+ 67 680
= 6354 6355
* 131 1
+ 306 56
= 6357 6358
all 6359
spec 77 5 734
spec 6360 352 6361
spec 6356 2279 6362
subst 6249 6295 6252 6353 6363
subst 6249 6252 6241 6292 6364
* 2637 109
* 6247 2899
= 6367 6354
refl 6366
law 6369
subst 6368 109 2279 5697 6370
* 1 2899
= 6243 6372
spec 2352 5 2353
refl 6242
law 6375
subst 6373 2912 2637 6374 6376
subst 6245 6366 6246 6371 6377
subst 6245 6246 6241 6365 6378
subst 6244 6242 6241 6379 6376
+ 3309 6213
+ 61 6381
+ 6238 6382
+ 3315 6218
+ 6253 6384
+ 6255 6385
= 6386 1
+ 6238 6381
+ 61 6388
+ 6255 6384
+ 6253 6390
= 6391 6263
= 6390 1
+ 6238 6213
+ 3309 6394
+ 6255 6218
+ 3315 6396
= 6397 3320
+ 6255 1
+ 1 6255
= 6399 6400
spec 15 6238 734
spec 6401 6213 6402
refl 6395
law 6404
subst 6398 6394 6239 6403 6405
+ 6255 3320
+ 3315 6399
= 6407 6408
* 352 800
+ 6410 8
+ 6410 1
+ 5 6412
= 6411 6413
all 6414
spec 34 6238 734
spec 6415 3309 6416
spec 6409 6213 6417
subst 6393 6395 6240 6406 6418
refl 6389
law 6420
subst 6392 6388 6240 6419 6421
+ 6255 6263
+ 6253 6399
= 6423 6424
spec 6415 61 6416
spec 6425 6381 6426
subst 6387 6389 6241 6422 6427
* 2912 1
+ 6213 6429
+ 6238 6430
+ 6255 6228
= 6432 6399
= 6228 1
+ 61 3309
+ 6213 6435
+ 6253 3315
+ 6218 6437
= 6438 1
+ 6213 3309
+ 61 6440
+ 6218 3315
+ 6253 6442
= 6443 6263
= 6266 6334
spec 15 6213 734
spec 6445 3309 6446
refl 6441
law 6448
subst 6444 6440 6381 6447 6449
+ 6218 6263
= 6451 6281
spec 6273 61 6274
spec 6452 3309 6453
subst 6439 6441 6382 6450 6454
= 6228 6266
= 6227 1
* 2637 1
* 6247 5
= 6459 1
+ 56 479
+ 66 678
= 6462 1
+ 61 479
+ 6253 678
= 6465 6263
refl 6464
law 6467
subst 6466 479 3309 3354 6468
= 6462 3929
refl 6461
law 6471
subst 6470 56 61 6338 6472
subst 6463 6464 6435 6469 6473
spec 6356 1 6362
subst 6460 6461 6435 6474 6475
= 6227 61
refl 6429
law 6478
subst 6477 2912 2637 6374 6479
subst 6457 6458 6435 6476 6480
refl 6430
law 6482
subst 6456 6429 6435 6481 6483
subst 6434 6436 6382 6455 6484
refl 6431
law 6486
subst 6433 6430 6382 6485 6487
+ 1 6228
= 6229 6489
+ 6201 6430
refl 6491
law 6492
subst 6490 6201 6238 6310 6493
subst 6237 6431 6383 6488 6494
subst 6237 6383 6241 6428 6495
subst 6237 6241 6242 6380 6496
subst 6231 109 17 6236 6497
subst 6221 2912 123 6226 6498
mp 6216 6217 6499
intro 6500
mp 6212 734 6501
intro 6502
gen 6503
mp 112 734 6504
intro 6505
dne 6506
mp 6206 734 6507
intro 6508
gen 6509
mp 127 734 6510
intro 6511
dne 6512
intro 6513
intro 6514
gen 6515
gen 6516
gen 6517
gen 6518
mp 154 6200 6519
intro 6520
+ 352 108
+ 6522 1
= 6523 129
imp 6524 80
all 6525
imp 6526 80
+ 677 123
+ 6528 1
= 6529 6522
imp 6530 80
all 6531
imp 6532 80
+ 6522 8
= 6534 129
spec 6531 8 734
+ 6528 18
= 6537 2279
= 6537 2925
= 6537 1
+ 5 3274
+ 1 6541
+ 2912 109
+ 2924 2899
= 1 6544
= 6544 1
+ 2637 2279
+ 6247 2630
= 6548 1
+ 1 3274
+ 5 6550
spec 32 3274 6143
+ 352 2279
+ 5 6553
+ 677 2630
+ 17 6555
= 6556 25
= 6555 1
+ 1 6522
+ 5 6528
= 6560 8
spec 2352 108 2353
refl 6559
law 6563
subst 6561 6522 3274 6562 6564
+ 800 8
+ 5 2482
= 6566 6567
all 6568
spec 34 352 734
spec 6569 1 6570
spec 2236 108 6571
subst 6558 6559 6550 6565 6572
refl 6554
law 6574
subst 6557 6553 6550 6573 6575
+ 6247 1
+ 17 2234
= 6577 6578
spec 6153 352 6154
spec 6579 2279 6580
subst 6549 6554 6551 6576 6581
subst 6549 6551 6542 6552 6582
+ 2637 109
+ 6247 2899
= 6585 6577
refl 6584
law 6587
subst 6586 109 2279 5697 6588
+ 1 2899
= 6544 6590
refl 6543
law 6592
subst 6591 2912 2637 6374 6593
subst 6546 6584 6547 6589 6594
subst 6546 6547 6542 6583 6595
subst 6545 6543 6542 6596 6593
+ 3274 13
+ 3284 2734
= 6599 1
+ 1 2637
+ 108 6601
+ 5 6247
+ 123 6603
= 6604 1
+ 108 2637
+ 1 6606
+ 123 6247
+ 5 6608
= 6609 8
+ 123 25
= 6611 6150
spec 5707 5 5708
spec 6612 352 6613
refl 6607
law 6615
subst 6610 6606 6541 6614 6616
spec 5707 1 5708
spec 3326 2637 6618
subst 6605 6607 6542 6617 6619
+ 352 13
+ 108 6621
+ 677 2734
+ 123 6623
= 6624 124
= 6623 1
+ 1 2912
+ 5 2924
= 6628 8
refl 6627
law 6630
subst 6629 2912 2637 6374 6631
spec 2236 5 6571
subst 6626 6627 6601 6632 6633
refl 6622
law 6635
subst 6625 6621 6601 6634 6636
+ 3284 1
+ 123 2234
= 6638 6639
= 3709 5704
all 6641
spec 23 108 734
spec 6642 352 6643
spec 6640 13 6644
subst 6600 6622 6602 6637 6645
subst 6600 6602 6542 6620 6646
+ 3274 8
+ 3284 18
= 6649 6638
refl 6648
law 6651
subst 6650 8 13 3661 6652
+ 1 18
= 6537 6654
refl 6534
law 6656
subst 6655 6522 3274 6562 6657
subst 6540 6648 6598 6653 6658
subst 6540 6598 6542 6647 6659
subst 6540 6542 6543 6597 6660
subst 6539 109 17 6236 6661
subst 6538 2912 123 6226 6662
mp 6535 6536 6663
intro 6664
mp 6533 734 6665
intro 6666
gen 6667
mp 112 734 6668
intro 6669
dne 6670
mp 6527 734 6671
intro 6672
gen 6673
mp 127 734 6674
intro 6675
dne 6676
intro 6677
intro 6678
gen 6679
gen 6680
gen 6681
gen 6682
mp 141 6521 6683
intro 6684
= 3324 17
spec 4135 8 734
+ 352 18
= 6688 1
= 6688 13
= 1 2910
refl 2899
law 6692
subst 6691 2899 108 734 6693
refl 108
law 6695
subst 759 108 2899 6694 6696
+ 1 2630
+ 2910 5
= 1 6699
= 6699 1
+ 2788 5
= 6702 1
+ 5 2572
spec 32 123 6143
+ 17 2912
= 6706 25
spec 2224 1 2225
refl 3325
law 6709
subst 6707 124 2572 6708 6710
+ 17 2222
= 2789 6712
spec 6153 123 6154
spec 6713 1 6714
subst 6703 3325 6704 6711 6715
subst 6703 6704 6698 6705 6716
= 6699 13
spec 2224 5 2225
refl 3342
law 6720
subst 6718 2899 2630 6719 6721
subst 6701 6174 6698 6717 6722
subst 6700 3342 6698 6723 6721
+ 123 13
+ 352 2734
= 6726 1
+ 5 2910
= 6728 8
refl 6590
law 6730
subst 6729 2899 2630 6719 6731
spec 2237 1 2238
spec 5706 5 6733
subst 6727 6590 6698 6732 6734
= 6688 2222
refl 3324
law 6737
subst 6736 8 13 3661 6738
subst 6689 6725 6698 6735 6739
subst 6689 6698 3342 6724 6740
subst 6690 2899 108 6697 6741
subst 6689 109 17 6236 6742
mp 6686 6687 6743
intro 6744
mp 4137 734 6745
intro 6746
gen 6747
mp 112 734 6748
intro 6749
dne 6750
mp 2831 734 6751
intro 6752
gen 6753
mp 112 734 6754
intro 6755
dne 6756
intro 6757
intro 6758
gen 6759
gen 6760
gen 6761
mp 122 6685 6762
intro 6763
= 3148 1
spec 102 0 734
= 1860 1
subst 6767 5 1 734 3151
mp 6765 6766 6768
intro 6769
intro 6770
gen 6771
gen 6772
mp 107 6764 6773
intro 6774
= 5714 189
spec 96 51 734
= 1 6
subst 6778 189 212 5735 5908
subst 5719 212 189 6779 5716
mp 6776 6777 6780
intro 6781
gen 6782
mp 99 6775 6783
intro 6784
spec 91 1 734
mp 3 6786 4225
intro 6787
gen 6788
mp 94 6785 6789
intro 6790
= 5720 1
spec 86 0 734
mp 6792 6793 5725
intro 6794
gen 6795
mp 89 6791 6796
intro 6797
* 1 0
= 6799 0
spec 81 0 734
mul0 1
law 6802
mp 6800 6801 6803
intro 6804
gen 6805
mp 84 6798 6806
intro 6807
* 533 5
= 6809 1
* 1 18
* 5 533
= 6812 1
+ 2106 61
+ 6213 6253
= 6815 1
+ 67 61
+ 144 6253
= 6818 1945
spec 63 1 734
spec 62 5 6820
refl 6817
law 6822
subst 6819 61 56 6821 6823
+ 1 6253
= 6815 6825
spec 62 17 6820
refl 6814
law 6828
subst 6826 2106 67 6827 6829
subst 6816 6817 74 6824 6830
* 5 109
+ 6213 56
= 6832 6833
spec 71 1 734
spec 70 17 6835
spec 6834 5 6836
subst 6813 6814 74 6831 6837
* 533 1
* 1 533
= 6839 6840
spec 63 18 734
spec 6841 1 6842
subst 6810 6811 74 6838 6843
gen 6844
gen 6845
gen 6846
mp 78 6808 6847
intro 6848
* 17 5931
* 17 189
+ 66 6851
= 6850 6852
imp 69 6853
all 6854
* 5 5720
+ 56 1930
= 6856 6857
ind 69
* 17 3148
= 6860 1
= 66 1
+ 56 0
+ 66 0
= 6864 247
= 1 1922
mul0 5
law 6867
refl 1930
law 6869
subst 6866 1930 0 6868 6870
refl 6863
law 6872
subst 6865 0 1930 6871 6873
= 1 6864
add0 56
law 6876
subst 6875 6863 56 6877 6873
subst 6862 6863 6857 6874 6878
= 6860 67
refl 6856
law 6881
subst 6880 5720 1 5725 6882
subst 6861 56 6857 6879 6883
mp 6858 6859 6884
* 108 5945
= 6886 1
* 17 9
s 18
* 108 6889
= 6890 1
+ 65 17
* 108 18
+ 6893 108
= 6894 1
+ 68 17
+ 272 144
+ 6897 108
= 6898 1
+ 67 17
+ 66 6900
+ 144 108
+ 272 6902
= 6903 273
* 108 6
= 1 6905
mulS 17 1
law 6907
refl 6851
law 6909
subst 6906 6851 6900 6908 6910
refl 6901
law 6912
subst 6904 6900 6851 6911 6913
+ 6897 1
+ 272 1945
= 6915 6916
+ 4281 1
+ 378 8
= 6918 6919
all 6920
spec 23 66 734
spec 6921 67 6922
spec 6917 17 6923
subst 6899 6901 6852 6914 6924
= 6894 2279
refl 6892
law 6927
subst 6926 65 68 734 6928
subst 6895 6896 6852 6925 6929
mulS 17 8
law 6931
subst 6891 6892 6852 6930 6932
= 6886 306
addS 5 1
law 6935
refl 6850
law 6937
subst 6934 5931 9 6936 6938
subst 6887 6888 6852 6933 6939
intro 6940
gen 6941
mp 6855 6885 6942
gen 6943
gen 6944
mp 72 6849 6945
intro 6946
* 5 189
* 189 5
= 6948 6949
imp 62 6950
all 6951
= 6799 48
ind 62
= 1930 1
= 1 624
refl 48
law 6957
subst 6956 48 0 1864 6958
subst 6955 0 48 6959 6803
mp 6953 6954 6960
* 17 6
= 6962 1
+ 56 5
+ 66 17
= 6965 1
+ 61 5
* 6 17
= 1 6968
spec 59 1 734
spec 58 5 6970
refl 6949
law 6972
subst 6969 6949 6967 6971 6973
= 6965 42
refl 6964
law 6976
subst 6975 56 61 734 6977
subst 6966 6967 6949 6974 6978
mulS 5 1
law 6980
subst 6963 6964 6949 6979 6981
intro 6982
gen 6983
mp 6952 6961 6984
gen 6985
mp 64 6947 6986
intro 6987
* 6 189
+ 6948 189
= 6989 6990
imp 58 6991
all 6992
+ 6799 0
= 5458 6994
ind 58
= 5462 1
+ 1930 0
= 1 6998
add0 6799
law 7000
refl 6994
law 7002
subst 6999 6994 6799 7001 7003
= 1 1930
refl 6799
law 7006
subst 7005 6799 0 6803 7007
subst 1690 6799 6994 7004 7008
subst 6997 0 6994 7009 5466
mp 6995 6996 7010
* 164 6
= 7012 1
+ 4549 164
= 7014 1
+ 57 6
+ 66 5
+ 7017 164
= 7018 1
+ 57 5
s 7020
+ 7017 17
s 7022
= 7023 1
+ 6964 1
s 7025
+ 6965 5
s 7027
= 7028 1
+ 6964 189
+ 6965 6
= 7031 5933
= 1 6962
refl 6948
law 7034
subst 7033 6948 6964 6981 7035
refl 7030
law 7037
subst 7032 6964 6948 7036 7038
= 1 7031
addS 6964 1
law 7041
subst 7040 7030 7026 7042 7038
subst 7029 7030 6990 7039 7043
= 7023 189
+ 7017 1
+ 247 5
= 7046 7047
+ 4216 1
+ 273 5
= 7049 7050
all 7051
spec 29 56 734
spec 7052 1 7053
spec 7048 5 7054
refl 7021
law 7056
subst 7045 7020 7025 7055 7057
subst 7024 7026 6990 7044 7058
addS 57 5
law 7060
subst 7019 7021 6990 7059 7061
= 7014 5937
subst 7063 55 57 734 5597
subst 7015 7016 6990 7062 7064
mulS 6 1
law 7066
subst 7013 5595 6990 7065 7067
intro 7068
gen 7069
mp 6993 7011 7070
gen 7071
mp 60 6988 7072
intro 7073
= 4103 1
+ 6799 1
+ 1930 5
= 7077 1
= 7077 13
refl 7076
law 7080
subst 7079 6799 0 6803 7081
subst 7078 2 1 4225 7082
mulS 1 0
law 7084
subst 7075 7076 1 7083 7085
gen 7086
mp 54 7074 7087
intro 7088
* 0 189
= 7090 0
imp 49 7091
all 7092
* 0 0
= 7094 0
ind 49
mul0 0
law 7097
mp 7095 7096 7098
* 0 6
= 7100 1
+ 48 0
+ 624 0
= 7103 1
add0 48
law 7105
subst 7104 48 0 734 7106
mulS 0 1
law 7108
subst 7101 7102 0 7107 7109
intro 7110
gen 7111
mp 7093 7099 7112
mp 50 7089 7113
intro 7114
= 109 25
imp 7116 757
= 124 8
imp 7118 4295
all 7119
spec 40 17 734
spec 7120 5 7121
spec 7117 1 7122
= 560 1
spec 14 5 5715
subst 7124 13 8 7125 734
subst 3014 42 8 7126 2282
mp 36 7123 7127
intro 7128
gen 7129
gen 7130
gen 7131
mp 47 7115 7132
intro 7133
+ 17 189
= 7135 5931
imp 7136 37
imp 38 7137
all 7138
= 3148 5720
imp 7140 100
ind 38
subst 6767 5720 1 5725 734
subst 395 3148 1 7143 3154
intro 7144
mp 7141 7142 7145
= 6026 9
inj 25 8
law 7148
+ 108 6
= 7150 1
subst 7151 5931 9 6936 734
= 1 7150
addS 17 1
law 7154
refl 7135
law 7156
subst 7153 7135 6026 7155 7157
subst 6029 7135 9 7152 7158
mp 7147 7149 7159
mp 36 734 7160
intro 7161
intro 7162
gen 7163
mp 7139 7146 7164
gen 7165
gen 7166
mp 41 7134 7167
intro 7168
+ 108 18
= 7170 1
+ 533 5
= 7172 1
+ 2734 1
+ 17 109
= 550 7175
spec 6153 17 6154
spec 7176 1 7177
= 7172 13
refl 19
law 7180
subst 7179 18 2734 2748 7181
subst 7173 7174 31 7178 7182
= 1 7172
+ 533 1
+ 108 25
= 7185 7186
spec 3344 5 3345
spec 7187 1 7188
subst 7184 19 20 7189 7181
subst 7171 19 31 7183 7190
gen 7191
gen 7192
gen 7193
mp 35 7169 7194
intro 7195
+ 17 13
+ 131 17
= 1 7198
spec 3344 1 3345
spec 6152 5 7200
refl 26
law 7202
subst 7199 26 7197 7201 7203
= 7170 109
refl 20
law 7206
subst 7205 8 13 3661 7207
subst 7171 7197 26 7204 7208
subst 7173 20 26 7209 7189
gen 7210
gen 7211
gen 7212
mp 30 7196 7213
intro 7214
+ 18 189
+ 17 5931
= 7216 7217
imp 21 7218
all 7219
+ 8 0
+ 5 5720
= 7221 7222
ind 21
+ 18 0
= 7225 1
= 18 25
= 1 3148
refl 5720
law 7229
subst 7228 5720 1 5725 7230
subst 7227 1 5720 7231 3156
add0 8
law 7233
subst 7226 8 7222 7232 7234
mp 7223 7224 7235
+ 533 6
= 7237 1
s 19
s 7172
= 7240 1
s 20
s 7170
= 7243 1
+ 17 9
+ 108 6889
= 7246 109
= 1 5945
subst 7248 5931 9 6936 6003
refl 7245
law 7250
subst 7247 9 5931 7249 7251
= 1 7246
addS 17 8
law 7254
subst 7253 7245 7242 7255 7251
subst 7244 7245 7217 7252 7256
= 7240 189
refl 7239
law 7259
subst 7258 19 20 734 7260
subst 7241 7242 7217 7257 7261
addS 18 1
law 7263
subst 7238 7239 7217 7262 7264
intro 7265
gen 7266
mp 7220 7236 7267
gen 7268
gen 7269
mp 24 7215 7270
intro 7271
+ 189 5
= 5931 7273
imp 14 7274
all 7275
= 5720 2
ind 14
= 1 3699
refl 2
law 7280
subst 7279 2 1 4225 7281
subst 6765 1 2 7282 5725
mp 7277 7278 7283
= 6889 1
s 13
+ 6 17
= 1 7287
spec 11 1 734
spec 10 5 7289
refl 7273
law 7291
subst 7288 7273 7286 7290 7292
= 6889 189
refl 9
law 7295
subst 7294 8 13 734 7296
subst 7285 7286 7273 7293 7297
subst 5946 9 7273 7298 6936
intro 7299
gen 7300
mp 7276 7284 7301
gen 7302
mp 16 7272 7303
intro 7304
+ 6 189
s 5931
= 7306 7307
imp 10 7308
all 7309
+ 189 0
= 7311 5721
ind 10
+ 6 0
= 7314 1
subst 5886 1 5720 7231 5908
add0 189
law 7317
subst 7315 189 5721 7316 7318
mp 7312 7313 7319
+ 164 6
= 7321 1
s 7
s 5947
= 7324 1
s 9
s 6889
= 7327 189
refl 7326
law 7329
subst 7328 9 5931 7249 7330
= 7324 189
refl 7323
law 7333
subst 7332 7 9 734 7334
subst 7325 7326 7307 7331 7335
addS 6 1
law 7337
subst 7322 7323 7307 7336 7338
intro 7339
gen 7340
mp 7310 7320 7341
gen 7342
mp 12 7305 7343
intro 7344
+ 0 189
= 7346 189
imp 3 7347
all 7348
+ 0 0
= 7350 0
ind 3
add0 0
law 7353
mp 7351 7352 7354
+ 0 6
= 7356 1
s 2
s 3699
= 7359 189
refl 7358
law 7361
subst 7360 2 1 734 7362
addS 0 1
law 7364
subst 7357 7358 189 7363 7365
intro 7366
gen 7367
mp 7349 7355 7368
mp 4 7345 7369"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = n1))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n2))))) → (n3 = n4))))) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (n1 = n2)))))) :=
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
