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
= 0 1
v n4
z
= 3 4
= 0 4
imp 5 6
s 4
+ 8 1
v n5
= 9 10
bot
imp 11 12
all 13
imp 14 12
s 0
+ 16 1
v n6
= 17 18
imp 19 12
all 20
imp 21 12
v n2
* 10 23
+ 24 1
= 25 3
imp 26 12
imp 22 27
imp 28 12
imp 29 12
all 30
imp 31 12
imp 15 32
imp 33 12
imp 7 34
imp 35 12
= 1 4
imp 5 37
* 10 0
+ 39 1
v n3
= 40 41
imp 42 12
imp 22 43
imp 44 12
imp 45 12
all 46
imp 47 12
imp 15 48
imp 49 12
imp 38 50
imp 51 12
imp 52 2
imp 36 53
all 54
all 55
* 3 0
+ 41 57
* 3 1
+ 23 59
= 58 60
imp 61 12
all 62
imp 63 12
imp 64 12
all 65
imp 66 12
imp 67 12
imp 56 68
imp 69 12
imp 2 70
imp 70 2
imp 72 12
imp 71 73
imp 74 12
all 75
all 76
all 77"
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
= 7 17
imp 219 80
all 220
imp 221 80
imp 196 222
all 223
all 224
s 123
+ 226 1
v n5
s 228
= 227 229
imp 230 80
all 231
imp 232 80
* 226 5
+ 234 108
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 200
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 108
+ 249 1
= 250 228
imp 251 80
all 252
imp 253 80
* 123 108
+ 255 17
= 256 228
imp 257 80
imp 254 258
imp 259 80
= 7 228
imp 261 80
all 262
imp 263 80
* 123 5
+ 265 1
= 266 228
imp 267 80
imp 264 268
imp 269 80
= 108 5
= 17 1
imp 272 80
imp 271 273
imp 274 80
imp 270 275
imp 260 276
all 277
all 278
all 279
all 280
all 281
all 282
= 17 0
= 5 0
imp 284 285
= 212 108
imp 287 80
all 288
imp 289 80
= 7 123
imp 291 80
all 292
imp 293 80
* 108 17
+ 295 1
= 296 123
imp 297 80
imp 294 298
imp 299 80
imp 300 80
all 301
imp 302 80
imp 290 303
imp 304 80
imp 286 305
imp 306 80
imp 284 187
+ 144 1
= 309 123
imp 310 80
imp 294 311
imp 312 80
imp 313 80
all 314
imp 315 80
imp 290 316
imp 317 80
imp 308 318
imp 319 80
imp 320 100
imp 307 321
all 322
all 323
all 324
all 325
+ 17 144
* 108 1
+ 17 328
= 327 329
imp 330 80
all 331
imp 332 80
imp 333 80
all 334
imp 335 80
all 336
all 337
= 212 6
imp 339 80
all 340
imp 341 80
all 342
= 7 249
imp 344 80
all 345
imp 346 80
* 249 1
+ 348 5
= 349 17
imp 350 80
all 351
imp 352 80
imp 353 80
imp 347 354
imp 355 80
imp 356 80
all 357
imp 358 80
all 359
all 360
= 7 108
imp 362 80
all 363
imp 364 80
+ 66 1
= 366 108
imp 367 80
imp 365 368
imp 369 80
imp 370 80
all 371
imp 372 80
imp 373 80
all 374
imp 375 80
imp 216 376
all 377
all 378
imp 370 307
all 380
all 381
all 382
all 383
imp 285 187
= 212 17
imp 386 80
all 387
imp 388 80
imp 389 373
imp 390 80
imp 385 391
imp 392 80
imp 393 80
all 394
imp 395 80
all 396
all 397
= 1 108
imp 284 399
+ 328 5
= 401 123
imp 402 80
all 403
imp 404 80
imp 405 80
imp 365 406
imp 407 80
imp 290 408
imp 409 80
imp 400 410
imp 411 80
imp 370 412
all 413
all 414
all 415
all 416
= 1 17
imp 285 418
+ 67 5
= 420 108
imp 421 80
all 422
imp 423 80
imp 424 80
imp 222 425
imp 426 80
imp 389 427
imp 428 80
imp 419 429
imp 430 80
imp 431 80
all 432
imp 433 80
all 434
all 435
imp 412 370
imp 307 437
imp 290 438
all 439
all 440
all 441
all 442
imp 412 367
imp 307 444
all 445
all 446
all 447
all 448
= 25 66
imp 450 80
all 451
imp 452 80
imp 216 453
all 454
all 455
= 67 5
imp 457 80
all 458
imp 459 80
imp 188 104
imp 460 461
all 462
all 463
= 8 0
imp 465 80
all 466
imp 467 80
imp 468 187
all 469
= 328 17
imp 471 80
all 472
imp 473 80
= 328 18
imp 475 80
all 476
imp 477 80
= 328 5
imp 479 80
all 480
imp 481 80
imp 478 482
imp 474 483
all 484
all 485
all 486
imp 478 474
imp 482 488
all 489
all 490
all 491
+ 0 328
= 327 493
imp 494 80
all 495
imp 496 80
imp 497 80
all 498
imp 499 80
imp 500 460
all 501
all 502
+ 17 123
* 228 5
+ 504 505
+ 17 108
* 228 1
+ 507 508
= 506 509
imp 510 80
all 511
imp 512 80
imp 513 80
all 514
imp 515 80
+ 123 505
+ 108 508
= 517 518
imp 519 80
all 520
imp 521 80
imp 522 80
all 523
imp 524 80
imp 516 525
all 526
all 527
all 528
all 529
+ 108 265
* 123 1
+ 17 532
= 531 533
imp 534 80
all 535
imp 536 80
imp 537 80
all 538
imp 539 80
+ 17 265
+ 108 532
= 541 542
imp 543 80
all 544
imp 545 80
imp 546 80
all 547
imp 548 80
imp 540 549
all 550
all 551
all 552
imp 525 516
all 554
all 555
all 556
all 557
imp 460 500
all 559
all 560
+ 108 17
+ 562 532
= 531 563
imp 564 80
all 565
imp 566 80
imp 567 80
all 568
imp 569 80
imp 570 482
imp 482 570
imp 572 80
imp 571 573
imp 574 80
all 575
all 576
all 577
+ 507 1
= 579 5
imp 580 80
all 581
imp 582 80
imp 182 583
imp 540 584
all 585
all 586
all 587
+ 5 108
= 165 589
imp 590 80
all 591
imp 592 80
imp 593 104
imp 540 594
all 595
all 596
all 597
= 165 108
imp 599 80
all 600
imp 601 80
imp 365 100
imp 602 603
imp 540 604
all 605
all 606
all 607
+ 108 505
+ 17 508
= 609 610
imp 611 80
all 612
imp 613 80
imp 614 80
all 615
imp 616 80
= 517 610
imp 618 80
all 619
imp 620 80
imp 621 80
all 622
imp 623 80
imp 617 624
imp 525 625
all 626
all 627
all 628
all 629
+ 123 328
= 327 631
imp 632 80
all 633
imp 634 80
imp 635 80
all 636
imp 637 80
imp 431 638
all 639
all 640
all 641
* 0 5
+ 108 643
+ 17 48
= 644 645
imp 646 80
all 647
imp 648 80
imp 649 80
all 650
imp 651 80
imp 652 100
imp 100 652
imp 654 80
imp 653 655
imp 656 80
all 657
all 658
= 123 0
= 5 108
imp 660 661
= 212 228
imp 663 80
all 664
imp 665 80
= 165 228
imp 667 80
all 668
imp 669 80
+ 508 17
= 671 123
imp 672 80
all 673
imp 674 80
imp 675 80
imp 670 676
imp 677 80
imp 666 678
imp 679 80
imp 662 680
imp 681 80
imp 660 418
+ 508 5
= 684 108
imp 685 80
all 686
imp 687 80
imp 688 80
imp 264 689
imp 690 80
imp 666 691
imp 692 80
imp 683 693
imp 694 80
v n6
* 696 5
+ 228 697
* 696 1
+ 123 699
= 698 700
imp 701 80
all 702
imp 703 80
imp 704 80
all 705
imp 706 80
imp 707 100
imp 100 707
imp 709 80
imp 708 710
imp 711 80
imp 695 712
imp 682 713
all 714
all 715
all 716
all 717
all 718
imp 660 285
= 7 696
imp 721 80
all 722
imp 723 80
* 228 17
+ 725 1
= 726 123
imp 727 80
imp 724 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 666 733
imp 734 80
imp 720 735
imp 736 80
imp 660 187
+ 505 1
= 739 108
imp 740 80
imp 724 741
imp 742 80
imp 743 80
all 744
imp 745 80
imp 666 746
imp 747 80
imp 738 748
imp 749 80
imp 750 100
imp 737 751
all 752
all 753
imp 540 100
imp 754 755
all 756
all 757
all 758
imp 540 80
imp 754 760
imp 761 80
imp 762 100
imp 100 762
hyp
= 726 108
imp 766 80
imp 724 767
imp 768 80
imp 769 80
all 770
imp 771 80
imp 666 772
imp 773 80
imp 720 774
imp 775 80
= 228 0
imp 777 284
= 212 696
imp 779 80
all 780
imp 781 80
v n7
= 7 783
imp 784 80
all 785
imp 786 80
* 696 108
+ 788 1
= 789 123
imp 790 80
imp 787 791
imp 792 80
imp 793 80
all 794
imp 795 80
imp 782 796
imp 797 80
imp 778 798
imp 799 80
imp 777 187
+ 697 1
= 802 123
imp 803 80
imp 787 804
imp 805 80
imp 806 80
all 807
imp 808 80
imp 782 809
imp 810 80
imp 801 811
imp 812 80
imp 813 272
imp 800 814
= 696 0
imp 816 285
= 212 783
imp 818 80
all 819
imp 820 80
v n8
= 7 822
imp 823 80
all 824
imp 825 80
* 783 17
+ 827 1
= 828 228
imp 829 80
imp 826 830
imp 831 80
imp 832 80
all 833
imp 834 80
imp 821 835
imp 836 80
imp 817 837
imp 838 80
imp 816 187
* 783 5
+ 841 1
= 842 228
imp 843 80
imp 826 844
imp 845 80
imp 846 80
all 847
imp 848 80
imp 821 849
imp 850 80
imp 840 851
imp 852 80
imp 853 100
imp 839 854
all 855
= 296 696
imp 857 80
imp 294 858
imp 859 80
imp 860 80
all 861
imp 862 80
imp 290 863
imp 864 80
imp 286 865
imp 866 80
= 309 696
imp 868 80
imp 294 869
imp 870 80
imp 871 80
all 872
imp 873 80
imp 290 874
imp 875 80
imp 308 876
imp 877 80
imp 878 100
imp 867 879
all 880
all 881
spec 325 17 765
spec 882 123 883
spec 856 5 884
spec 815 1 885
= 789 5
imp 887 80
imp 787 888
imp 889 80
imp 890 80
all 891
imp 892 80
imp 782 893
imp 894 80
imp 778 895
imp 896 80
subst 897 108 17 765 765
mp 776 886 898
mp 750 899 765
intro 900
intro 901
gen 902
gen 903
mp 754 765 904
+ 17 505
= 906 610
imp 907 80
all 908
imp 909 80
imp 910 80
all 911
imp 912 80
spec 337 17 765
spec 913 5 914
subst 624 5 1 765 915
mp 540 905 916
intro 917
intro 918
mp 764 765 919
imp 777 285
* 696 17
+ 922 1
= 923 228
imp 924 80
imp 787 925
imp 926 80
imp 927 80
all 928
imp 929 80
imp 782 930
imp 931 80
imp 921 932
imp 933 80
= 802 108
imp 935 80
imp 787 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 782 941
imp 942 80
imp 801 943
imp 944 80
imp 945 100
imp 934 946
all 947
all 948
imp 624 272
imp 949 950
= 828 123
imp 952 80
imp 826 953
imp 954 80
imp 955 80
all 956
imp 957 80
imp 821 958
imp 959 80
imp 817 960
imp 961 80
= 842 108
imp 963 80
imp 826 964
imp 965 80
imp 966 80
all 967
imp 968 80
imp 821 969
imp 970 80
imp 840 971
imp 972 80
imp 973 100
imp 962 974
all 975
all 976
+ 108 697
+ 17 699
= 978 979
imp 980 80
all 981
imp 982 80
imp 983 80
all 984
imp 985 80
imp 986 100
imp 977 987
all 988
spec 758 17 765
spec 989 5 990
spec 951 1 991
mp 754 765 765
intro 993
intro 994
mp 761 765 995
intro 996
dne 997
mp 754 992 998
mp 540 765 765
intro 1000
intro 1001
mp 761 765 1002
intro 1003
dne 1004
mp 540 999 1005
intro 1006
mp 763 920 1007
intro 1008
gen 1009
gen 1010
gen 1011
intro 1012
= 108 0
imp 1014 187
= 212 123
imp 1016 80
all 1017
imp 1018 80
= 266 108
imp 1020 80
imp 264 1021
imp 1022 80
imp 1023 80
all 1024
imp 1025 80
imp 1019 1026
imp 1027 80
imp 1015 1028
imp 1029 80
imp 1030 80
all 1031
= 366 123
imp 1033 80
imp 365 1034
imp 1035 80
imp 1036 80
all 1037
imp 1038 80
imp 389 1039
imp 1040 80
imp 385 1041
imp 1042 80
imp 1043 80
all 1044
imp 1045 80
spec 397 5 765
spec 1046 17 1047
imp 750 80
all 1049
spec 1046 108 1047
= 108 17
= 1 123
imp 777 1053
+ 699 5
= 1055 228
imp 1056 80
all 1057
imp 1058 80
imp 1059 80
imp 724 1060
imp 1061 80
imp 782 1062
imp 1063 80
imp 1054 1064
imp 1065 80
imp 1066 80
all 1067
= 1 228
imp 285 1069
= 420 696
imp 1071 80
all 1072
imp 1073 80
imp 1074 80
imp 222 1075
imp 1076 80
imp 389 1077
imp 1078 80
imp 1070 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
spec 435 108 765
spec 1084 123 1085
= 123 108
imp 816 1053
* 783 1
+ 1089 5
= 1090 228
imp 1091 80
all 1092
imp 1093 80
imp 1094 80
imp 787 1095
imp 1096 80
imp 821 1097
imp 1098 80
imp 1088 1099
imp 1100 80
imp 1101 80
all 1102
spec 1084 228 1085
= 228 123
= 696 1
+ 788 5
* 783 123
+ 1108 17
= 1109 1
+ 922 5
* 783 108
+ 1112 17
= 1113 1
imp 816 284
+ 1112 1
= 1116 228
imp 1117 80
imp 826 1118
imp 1119 80
imp 1120 80
all 1121
imp 1122 80
imp 821 1123
imp 1124 80
imp 1115 1125
imp 1126 80
= 783 0
imp 1128 1014
= 212 822
imp 1130 80
all 1131
imp 1132 80
v n9
= 7 1134
imp 1135 80
all 1136
imp 1137 80
* 822 123
+ 1139 1
= 1140 696
imp 1141 80
imp 1138 1142
imp 1143 80
imp 1144 80
all 1145
imp 1146 80
imp 1133 1147
imp 1148 80
imp 1129 1149
imp 1150 80
imp 1128 1069
* 822 1
+ 1153 5
= 1154 696
imp 1155 80
all 1156
imp 1157 80
imp 1158 80
imp 826 1159
imp 1160 80
imp 1133 1161
imp 1162 80
imp 1152 1163
imp 1164 80
imp 1165 1117
imp 1151 1166
= 822 0
imp 1168 285
= 212 1134
imp 1170 80
all 1171
imp 1172 80
v n10
= 7 1174
imp 1175 80
all 1176
imp 1177 80
* 1134 17
+ 1179 1
= 1180 783
imp 1181 80
imp 1178 1182
imp 1183 80
imp 1184 80
all 1185
imp 1186 80
imp 1173 1187
imp 1188 80
imp 1169 1189
imp 1190 80
= 1 696
imp 1168 1192
* 1134 1
+ 1194 5
= 1195 783
imp 1196 80
all 1197
imp 1198 80
imp 1199 80
imp 1138 1200
imp 1201 80
imp 1173 1202
imp 1203 80
imp 1193 1204
imp 1205 80
* 822 5
+ 1207 1
= 1208 696
imp 1206 1209
imp 1191 1210
all 1211
= 296 822
imp 1213 80
imp 294 1214
imp 1215 80
imp 1216 80
all 1217
imp 1218 80
imp 290 1219
imp 1220 80
imp 286 1221
imp 1222 80
= 1 783
imp 284 1224
= 401 822
imp 1226 80
all 1227
imp 1228 80
imp 1229 80
imp 365 1230
imp 1231 80
imp 290 1232
imp 1233 80
imp 1225 1234
imp 1235 80
= 366 783
imp 1236 1237
imp 1223 1238
all 1239
all 1240
spec 448 123 765
spec 1241 696 1242
spec 1212 17 1243
spec 1167 1 1244
mp 1127 1245 765
mp 1101 1246 765
= 1113 1116
+ 783 1207
+ 696 1153
= 1249 1250
imp 1251 80
all 1252
imp 1253 80
imp 1254 80
all 1255
imp 1256 80
imp 1257 100
imp 100 1257
imp 1259 80
imp 1258 1260
= 5 228
imp 816 1262
= 165 783
imp 1264 80
all 1265
imp 1266 80
+ 1089 17
= 1268 696
imp 1269 80
all 1270
imp 1271 80
imp 1272 80
imp 1267 1273
imp 1274 80
imp 821 1275
imp 1276 80
imp 1263 1277
imp 1278 80
= 17 696
imp 1128 1280
= 250 822
imp 1282 80
all 1283
imp 1284 80
+ 1153 108
= 1286 783
imp 1287 80
all 1288
imp 1289 80
imp 1290 80
imp 1285 1291
imp 1292 80
imp 1133 1293
imp 1294 80
imp 1281 1295
imp 1296 80
* 1134 5
+ 822 1298
+ 783 1194
= 1299 1300
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
all 1305
imp 1306 80
imp 1307 272
imp 272 1307
imp 1309 80
imp 1308 1310
imp 1311 80
imp 1165 1312
imp 1297 1313
= 5 783
imp 1168 1315
= 165 1134
imp 1317 80
all 1318
imp 1319 80
+ 1194 17
= 1321 822
imp 1322 80
all 1323
imp 1324 80
imp 1325 80
imp 1320 1326
imp 1327 80
imp 1173 1328
imp 1329 80
imp 1316 1330
imp 1331 80
* 1174 5
+ 1134 1333
* 1174 1
+ 822 1335
= 1334 1336
imp 1337 80
all 1338
imp 1339 80
imp 1340 80
all 1341
imp 1342 80
imp 1343 100
imp 100 1343
imp 1345 80
imp 1344 1346
imp 1347 80
imp 1206 1348
imp 1332 1349
all 1350
= 1134 0
= 5 822
imp 1352 1353
= 212 1174
imp 1355 80
all 1356
imp 1357 80
= 165 1174
imp 1359 80
all 1360
imp 1361 80
+ 1335 17
= 1363 1134
imp 1364 80
all 1365
imp 1366 80
imp 1367 80
imp 1362 1368
imp 1369 80
imp 1358 1370
imp 1371 80
imp 1354 1372
imp 1373 80
imp 1352 418
+ 1335 5
= 1376 108
imp 1377 80
all 1378
imp 1379 80
imp 1380 80
imp 1178 1381
imp 1382 80
imp 1358 1383
imp 1384 80
imp 1375 1385
imp 1386 80
v n11
* 1388 5
+ 1174 1389
* 1388 1
+ 123 1391
= 1390 1392
imp 1393 80
all 1394
imp 1395 80
imp 1396 80
all 1397
imp 1398 80
imp 1399 100
imp 100 1399
imp 1401 80
imp 1400 1402
imp 1403 80
imp 1387 1404
imp 1374 1405
all 1406
all 1407
= 1174 0
imp 1409 661
= 212 1388
imp 1411 80
all 1412
imp 1413 80
= 165 1388
imp 1415 80
all 1416
imp 1417 80
+ 1391 17
= 1419 123
imp 1420 80
all 1421
imp 1422 80
imp 1423 80
imp 1418 1424
imp 1425 80
imp 1414 1426
imp 1427 80
imp 1410 1428
imp 1429 80
imp 1409 418
= 7 1388
imp 1432 80
all 1433
imp 1434 80
+ 1391 5
= 1436 108
imp 1437 80
all 1438
imp 1439 80
imp 1440 80
imp 1435 1441
imp 1442 80
imp 1414 1443
imp 1444 80
imp 1431 1445
imp 1446 80
v n12
* 1448 5
+ 228 1449
* 1448 1
+ 123 1451
= 1450 1452
imp 1453 80
all 1454
imp 1455 80
imp 1456 80
all 1457
imp 1458 80
imp 1459 100
imp 100 1459
imp 1461 80
imp 1460 1462
imp 1463 80
imp 1447 1464
imp 1430 1465
all 1466
all 1467
all 1468
spec 718 696 765
spec 1469 228 1470
spec 1408 123 1471
spec 1351 5 1472
spec 1314 1 1473
mp 1279 1474 765
mp 1101 1475 765
mp 1258 765 765
intro 1477
intro 1478
mp 1261 1476 1479
intro 1480
dne 1481
mp 1257 1482 765
refl 1111
law 1484
subst 1248 5 1 1483 1485
subst 1114 923 123 1247 1486
= 1109 1268
imp 816 1014
+ 1108 1
= 1490 696
imp 1491 80
imp 826 1492
imp 1493 80
imp 1494 80
all 1495
imp 1496 80
imp 821 1497
imp 1498 80
imp 1489 1499
imp 1500 80
imp 1128 660
* 822 228
+ 1503 1
= 1504 783
imp 1505 80
imp 1138 1506
imp 1507 80
imp 1508 80
all 1509
imp 1510 80
imp 1133 1511
imp 1512 80
imp 1502 1513
imp 1514 80
imp 1128 187
imp 1209 80
imp 1138 1517
imp 1518 80
imp 1519 80
all 1520
imp 1521 80
imp 1133 1522
imp 1523 80
imp 1516 1524
imp 1525 80
= 123 1
imp 1526 1527
imp 1515 1528
= 1180 822
imp 1530 80
imp 1178 1531
imp 1532 80
imp 1533 80
all 1534
imp 1535 80
imp 1173 1536
imp 1537 80
imp 1169 1538
imp 1539 80
imp 1168 187
+ 1298 1
= 1542 783
imp 1543 80
imp 1178 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1173 1549
imp 1550 80
imp 1541 1551
imp 1552 80
imp 1553 100
imp 1540 1554
all 1555
spec 1556 108 765
spec 1529 17 1557
mp 1501 1558 765
mp 1127 1559 765
refl 1107
law 1561
subst 1488 108 17 1560 1562
subst 1110 1111 123 1487 1563
= 1 1109
imp 1128 1192
= 1154 783
imp 1567 80
all 1568
imp 1569 80
imp 1570 80
imp 826 1571
imp 1572 80
imp 1133 1573
imp 1574 80
imp 1566 1575
imp 1576 80
imp 1577 1491
imp 1515 1578
imp 1168 1224
= 1195 822
imp 1581 80
all 1582
imp 1583 80
imp 1584 80
imp 1138 1585
imp 1586 80
imp 1173 1587
imp 1588 80
imp 1580 1589
imp 1590 80
= 1208 783
imp 1591 1592
imp 1540 1593
all 1594
= 296 1134
imp 1596 80
imp 294 1597
imp 1598 80
imp 1599 80
all 1600
imp 1601 80
imp 290 1602
imp 1603 80
imp 286 1604
imp 1605 80
= 1 822
imp 284 1607
= 401 1134
imp 1609 80
all 1610
imp 1611 80
imp 1612 80
imp 365 1613
imp 1614 80
imp 290 1615
imp 1616 80
imp 1608 1617
imp 1618 80
= 366 822
imp 1619 1620
imp 1606 1621
all 1622
all 1623
spec 448 228 765
spec 1624 696 1625
spec 1595 108 1626
spec 1579 5 1627
mp 1501 1628 765
mp 1279 1629 765
subst 1565 1107 228 1630 1562
subst 1106 1107 123 1564 1631
mp 1105 765 1632
intro 1633
gen 1634
mp 1103 1104 1635
intro 1636
dne 1637
mp 1087 765 1638
intro 1639
gen 1640
mp 1068 1086 1641
intro 1642
dne 1643
mp 1052 765 1644
intro 1645
gen 1646
mp 1050 1051 1647
intro 1648
dne 1649
mp 37 765 1650
intro 1651
gen 1652
mp 1032 1048 1653
intro 1654
dne 1655
intro 1656
intro 1657
gen 1658
gen 1659
gen 1660
mp 759 1013 1661
intro 1662
imp 660 80
+ 123 841
+ 17 1089
= 1665 1666
imp 1667 80
all 1668
imp 1669 80
imp 1670 80
all 1671
imp 1672 80
= 250 696
imp 1674 80
all 1675
imp 1676 80
imp 724 272
imp 1677 1678
imp 1673 1679
+ 108 1207
+ 17 1153
= 1681 1682
imp 1683 80
all 1684
imp 1685 80
imp 1686 80
all 1687
imp 1688 80
imp 787 100
imp 1267 1690
imp 1689 1691
all 1692
spec 607 123 765
spec 1693 5 1694
spec 1680 1 1695
= 698 979
imp 1697 80
all 1698
imp 1699 80
imp 1700 80
all 1701
imp 1702 80
+ 228 699
= 978 1704
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
+ 696 1089
= 1665 1712
imp 1713 80
all 1714
imp 1715 80
imp 1716 80
all 1717
imp 1718 80
+ 696 841
= 1720 1666
imp 1721 80
all 1722
imp 1723 80
imp 1724 80
all 1725
imp 1726 80
imp 1727 1673
imp 1719 1728
+ 228 1207
+ 108 1153
= 1730 1731
imp 1732 80
all 1733
imp 1734 80
imp 1735 80
all 1736
imp 1737 80
= 1730 1682
imp 1739 80
all 1740
imp 1741 80
imp 1742 80
all 1743
imp 1744 80
imp 1689 1745
imp 1738 1746
all 1747
+ 123 1298
+ 108 1194
= 1749 1750
imp 1751 80
all 1752
imp 1753 80
imp 1754 80
all 1755
imp 1756 80
+ 108 1298
+ 17 1194
= 1758 1759
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
all 1764
imp 1765 80
= 1749 1759
imp 1767 80
all 1768
imp 1769 80
imp 1770 80
all 1771
imp 1772 80
imp 1766 1773
imp 1757 1774
all 1775
all 1776
spec 629 123 765
spec 1777 5 1778
spec 1748 108 1779
spec 1729 1 1780
+ 17 841
= 1782 1712
imp 1783 80
all 1784
imp 1785 80
imp 1786 80
all 1787
imp 1788 80
imp 1066 1789
+ 783 328
= 327 1791
imp 1792 80
all 1793
imp 1794 80
imp 1795 80
all 1796
imp 1797 80
imp 1081 1798
all 1799
spec 641 108 765
spec 1800 123 1801
spec 1790 5 1802
mp 682 1803 765
mp 1711 1781 1804
+ 123 697
= 1806 979
imp 1807 80
all 1808
imp 1809 80
imp 1810 80
all 1811
imp 1812 80
+ 228 1089
= 1720 1814
imp 1815 80
all 1816
imp 1817 80
imp 1818 80
all 1819
imp 1820 80
+ 228 841
= 1822 1666
imp 1823 80
all 1824
imp 1825 80
imp 1826 80
all 1827
imp 1828 80
imp 1829 1727
imp 1821 1830
= 1249 1731
imp 1832 80
all 1833
imp 1834 80
imp 1835 80
all 1836
imp 1837 80
= 1249 1682
imp 1839 80
all 1840
imp 1841 80
imp 1842 80
all 1843
imp 1844 80
imp 1689 1845
imp 1838 1846
all 1847
spec 1777 108 1778
spec 1848 17 1849
spec 1831 1 1850
mp 707 1851 765
+ 17 697
= 1853 700
imp 1854 80
all 1855
imp 1856 80
imp 1857 80
all 1858
imp 1859 80
+ 108 841
= 1861 1666
imp 1862 80
all 1863
imp 1864 80
imp 1865 80
all 1866
imp 1867 80
+ 108 1089
= 1782 1869
imp 1870 80
all 1871
imp 1872 80
imp 1873 80
all 1874
imp 1875 80
imp 1868 1876
+ 17 1207
= 1878 1731
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
imp 1689 1885
all 1886
spec 552 123 765
spec 1887 1 1888
spec 1877 17 1889
imp 777 399
= 1055 123
imp 1892 80
all 1893
imp 1894 80
imp 1895 80
imp 724 1896
imp 1897 80
imp 782 1898
imp 1899 80
imp 1891 1900
imp 1901 80
= 1782 1814
imp 1903 80
all 1904
imp 1905 80
imp 1906 80
all 1907
imp 1908 80
imp 1902 1909
imp 285 1053
= 420 228
imp 1912 80
all 1913
imp 1914 80
imp 1915 80
imp 222 1916
imp 1917 80
imp 389 1918
imp 1919 80
imp 1911 1920
imp 1921 80
+ 696 328
= 327 1923
imp 1924 80
all 1925
imp 1926 80
imp 1927 80
all 1928
imp 1929 80
imp 1922 1930
all 1931
spec 641 17 765
spec 1932 123 1933
spec 1910 1 1934
mp 695 1935 765
mp 1860 1890 1936
mp 1813 1852 1937
mp 1703 1805 1938
mp 986 1696 1939
mp 679 765 765
intro 1941
intro 1942
mp 681 765 1943
intro 1944
dne 1945
= 0 123
imp 1947 80
= 2 228
imp 1949 80
all 1950
imp 1951 80
= 0 1
imp 1953 80
imp 1954 216
imp 93 1955
spec 206 0 765
spec 1956 123 1957
spec 93 123 765
mp 1952 1958 1959
refl 0
law 1961
subst 187 0 123 765 1962
mp 660 765 1963
intro 1964
mp 1948 1960 1965
mp 666 1946 1966
mp 670 765 765
intro 1968
intro 1969
mp 677 1967 1970
intro 1971
dne 1972
mp 670 1940 1973
mp 692 765 765
intro 1975
intro 1976
mp 694 765 1977
intro 1978
dne 1979
mp 666 1980 1966
mp 264 765 765
intro 1982
intro 1983
mp 690 1981 1984
intro 1985
dne 1986
mp 264 1974 1987
mp 100 765 1988
intro 1989
= 1 5
mp 683 765 765
intro 1992
intro 1993
mp 694 765 1994
intro 1995
dne 1996
mp 660 1997 765
refl 1
law 1999
subst 1991 1 17 1998 2000
+ 228 643
+ 123 48
= 2002 2003
imp 2004 80
all 2005
imp 2006 80
imp 2007 80
all 2008
imp 2009 80
imp 2010 1052
imp 1052 2010
imp 2012 80
imp 2011 2013
+ 696 643
= 2015 645
imp 2016 80
all 2017
imp 2018 80
imp 2019 80
all 2020
imp 2021 80
imp 2022 1527
imp 1527 2022
imp 2024 80
imp 2023 2025
imp 2026 80
spec 658 108 765
spec 2027 17 2028
mp 2011 765 765
intro 2030
intro 2031
mp 2014 2029 2032
intro 2033
dne 2034
+ 696 66
+ 228 67
= 2036 2037
imp 2038 80
all 2039
imp 2040 80
imp 2041 80
all 2042
imp 2043 80
subst 2044 123 0 765 765
mp 2010 2035 2045
subst 1527 17 1 2001 2046
mp 662 765 765
intro 2048
intro 2049
mp 681 765 2050
intro 2051
dne 2052
mp 660 2053 765
subst 272 108 1 2047 2054
mp 100 765 2055
intro 2056
mp 1664 1990 2057
intro 2058
dne 2059
intro 2060
mp 708 765 2061
= 978 700
imp 2063 80
all 2064
imp 2065 80
imp 2066 80
all 2067
imp 2068 80
+ 108 699
= 698 2070
imp 2071 80
all 2072
imp 2073 80
imp 2074 80
all 2075
imp 2076 80
+ 123 1089
= 1720 2078
imp 2079 80
all 2080
imp 2081 80
imp 2082 80
all 2083
imp 2084 80
imp 1673 1727
imp 2085 2086
spec 1848 5 1849
spec 2087 17 2088
= 1782 2078
imp 2090 80
all 2091
imp 2092 80
imp 2093 80
all 2094
imp 2095 80
imp 1673 2096
spec 1887 5 1888
spec 2097 108 2098
mp 1711 2099 1804
mp 2077 2089 2100
refl 5
law 2102
subst 418 5 1 765 2103
subst 1909 1 5 2104 1936
mp 2069 2101 2105
intro 2106
mp 709 2062 2107
intro 2108
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
gen 2114
gen 2115
mp 719 1663 2116
intro 2117
* 0 17
+ 123 2119
= 2120 1
= 644 1
+ 17 0
add0 17
law 2124
= 644 109
spec 49 1 765
refl 645
law 2128
subst 2126 48 0 2127 2129
subst 2122 2123 17 2125 2130
subst 2121 645 17 2131 765
= 1 2120
+ 108 0
add0 108
law 2135
= 2120 124
spec 49 5 765
refl 644
law 2139
subst 2137 643 0 2138 2140
subst 2121 2134 108 2136 2141
subst 2133 644 108 2142 2140
subst 1527 644 17 2132 2143
mp 1052 765 2144
intro 2145
gen 2146
mp 648 765 2147
intro 2148
dne 2149
mp 37 765 2150
intro 2151
gen 2152
mp 651 765 2153
intro 2154
dne 2155
intro 2156
mp 653 765 2157
+ 123 643
= 2159 645
imp 2160 80
all 2161
imp 2162 80
imp 2163 80
all 2164
imp 2165 80
+ 17 643
= 2167 645
imp 2168 80
all 2169
imp 2170 80
imp 2171 80
all 2172
imp 2173 80
spec 337 0 765
spec 2174 5 2175
subst 2166 5 1 765 2176
intro 2177
mp 654 2158 2178
intro 2179
gen 2180
gen 2181
mp 659 2118 2182
intro 2183
imp 320 80
all 2185
= 366 228
imp 2187 80
imp 365 2188
imp 2189 80
imp 2190 80
all 2191
imp 2192 80
imp 389 2193
imp 2194 80
imp 385 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
spec 397 17 765
spec 2200 5 2201
+ 228 532
= 531 2203
imp 2204 80
all 2205
imp 2206 80
imp 2207 80
all 2208
imp 2209 80
spec 2208 1 765
+ 5 67
* 17 0
+ 108 2213
= 2212 2214
spec 633 0 765
= 327 1
+ 144 17
= 2218 1
* 108 0
+ 123 2220
= 1 2221
= 2221 1
= 2221 124
mul0 17
law 2225
refl 2214
law 2227
subst 2224 2213 0 2226 2228
subst 2223 2134 108 2136 2229
subst 2222 2214 108 2230 2228
imp 284 661
+ 328 17
= 2233 123
imp 2234 80
all 2235
imp 2236 80
imp 2237 80
imp 602 2238
imp 2239 80
imp 290 2240
imp 2241 80
imp 2232 2242
imp 2243 80
imp 1014 285
= 143 228
imp 2246 80
imp 264 2247
imp 2248 80
imp 2249 80
all 2250
imp 2251 80
imp 1019 2252
imp 2253 80
imp 2245 2254
imp 2255 80
imp 1014 1053
+ 532 5
= 2258 228
imp 2259 80
all 2260
imp 2261 80
imp 2262 80
imp 294 2263
imp 2264 80
imp 1019 2265
imp 2266 80
imp 2257 2267
imp 2268 80
imp 2269 310
imp 2256 2270
= 726 696
imp 2272 80
imp 724 2273
imp 2274 80
imp 2275 80
all 2276
imp 2277 80
imp 666 2278
imp 2279 80
imp 720 2280
imp 2281 80
imp 660 1069
= 684 696
imp 2284 80
all 2285
imp 2286 80
imp 2287 80
imp 264 2288
imp 2289 80
imp 666 2290
imp 2291 80
imp 2283 2292
imp 2293 80
imp 2294 267
imp 2282 2295
all 2296
= 296 783
imp 2298 80
imp 294 2299
imp 2300 80
imp 2301 80
all 2302
imp 2303 80
imp 290 2304
imp 2305 80
imp 286 2306
imp 2307 80
imp 284 1192
= 401 783
imp 2310 80
all 2311
imp 2312 80
imp 2313 80
imp 365 2314
imp 2315 80
imp 290 2316
imp 2317 80
imp 2309 2318
imp 2319 80
= 366 696
imp 2320 2321
imp 2308 2322
all 2323
all 2324
spec 448 108 765
spec 2325 17 2326
spec 2297 1 2327
spec 2271 5 2328
mp 320 2329 765
mp 2244 2330 765
subst 2219 108 2214 2231 2331
* 1 17
+ 2333 5
= 1 2218
= 2218 42
* 1 108
= 328 2337
spec 63 17 765
spec 2338 1 2339
refl 420
law 2341
subst 2336 67 2333 2340 2342
subst 2335 420 2334 2343 2342
+ 5 2333
= 25 42
spec 15 5 765
spec 2346 2333 2347
= 327 25
refl 2212
law 2350
subst 2349 67 2333 2340 2351
subst 2217 2345 2334 2348 2352
subst 2217 2334 420 2344 2353
subst 2217 420 2214 2332 2354
mp 2215 2216 2355
intro 2356
mp 635 2211 2357
intro 2358
mp 2210 765 2359
intro 2360
gen 2361
mp 2186 2202 2362
intro 2363
dne 2364
intro 2365
gen 2366
gen 2367
gen 2368
mp 642 2184 2369
intro 2370
= 1822 2078
imp 2372 80
all 2373
imp 2374 80
imp 2375 80
all 2376
+ 228 1153
= 1249 2378
imp 2379 80
all 2380
imp 2381 80
imp 2382 80
all 2383
imp 2384 80
+ 696 1194
= 1299 2386
imp 2387 80
all 2388
imp 2389 80
imp 2390 80
all 2391
imp 2392 80
* 822 129
+ 783 2394
= 2395 2378
imp 2396 80
all 2397
imp 2398 80
spec 2391 131 765
* 783 131
+ 696 2401
* 783 25
+ 123 2403
= 2402 2404
spec 2397 25 765
= 2395 1
+ 696 1112
+ 2408 841
+ 783 1139
* 822 17
+ 2410 2411
= 2412 1
+ 228 827
+ 2414 841
* 822 108
+ 696 2416
+ 2417 2411
= 2418 1
+ 1822 827
+ 696 2411
+ 2421 2416
= 2422 1
+ 2078 827
+ 1730 2416
= 2425 1
* 1 783
* 17 783
+ 2428 123
+ 2427 2429
* 822 131
+ 228 2431
= 1 2432
= 2432 1
+ 2427 2428
+ 123 2435
* 5 822
* 108 822
+ 2437 2438
+ 228 2439
= 2440 1
+ 123 2428
+ 2427 2442
+ 228 2438
+ 2437 2444
+ 2437 1
= 2445 2446
+ 228 1
+ 1 228
= 2448 2449
spec 15 123 765
spec 2450 2428 2451
refl 2443
law 2453
subst 2447 2442 2429 2452 2454
+ 228 2446
+ 2437 2448
= 2456 2457
+ 696 8
+ 696 1
+ 5 2460
= 2459 2461
all 2462
spec 34 123 765
spec 2463 2427 2464
spec 2458 2428 2465
subst 2441 2443 2430 2455 2466
= 2432 2448
= 2431 1
* 783 42
* 822 589
= 2471 1
+ 1089 827
+ 1207 2416
= 2474 1
+ 2427 827
+ 2437 2416
= 2477 2446
* 1 822
= 1153 2479
spec 63 783 765
spec 2480 17 2481
refl 2476
law 2483
subst 2478 827 2428 2482 2484
+ 1 2416
= 2474 2486
spec 2480 1 2481
refl 2473
law 2489
subst 2487 1089 2427 2488 2490
subst 2475 2476 2435 2485 2491
* 822 8
+ 1207 1153
= 2493 2494
* 1134 8
+ 1298 1194
= 2496 2497
all 2498
spec 71 783 765
spec 2499 1 2500
spec 2495 17 2501
subst 2472 2473 2435 2492 2502
= 2431 1153
+ 1 108
= 109 2505
spec 15 17 765
spec 2506 1 2507
refl 2403
law 2509
subst 2504 25 42 2508 2510
subst 2469 2470 2435 2503 2511
refl 2404
law 2513
subst 2468 2403 2435 2512 2514
subst 2434 2436 2430 2467 2515
subst 2433 2404 2430 2516 2514
+ 2427 123
+ 2518 2428
+ 2437 228
+ 2520 2438
= 2521 1
+ 2520 1
= 2523 2457
* 17 1134
+ 2525 5
+ 2526 1
+ 2525 8
= 2527 2528
all 2529
spec 23 2427 765
spec 2530 123 2531
spec 2524 2428 2532
subst 2522 2443 2430 2455 2533
+ 2518 827
+ 2520 2416
= 2536 2523
refl 2535
law 2538
subst 2537 827 2428 2482 2539
= 2425 2486
= 1730 1
+ 123 2427
spec 2450 2427 2451
= 1730 2448
refl 2078
law 2546
subst 2545 1089 2427 2488 2547
subst 2542 2543 2518 2544 2548
refl 2424
law 2550
subst 2541 2078 2518 2549 2551
subst 2426 2535 2519 2540 2552
subst 2426 2519 2430 2534 2553
subst 2426 2430 2404 2517 2554
= 2422 2486
refl 2420
law 2557
subst 2556 1822 2078 765 2558
subst 2423 2424 2404 2555 2559
* 5 783
+ 2428 228
+ 2561 2562
= 1 2422
+ 2561 228
+ 2565 2428
* 17 822
+ 2567 696
+ 2568 2438
= 2569 1
+ 228 2428
+ 2561 2571
+ 696 2438
+ 2567 2573
+ 2567 1
= 2574 2575
+ 1 696
= 2460 2577
spec 15 228 765
spec 2578 2428 2579
refl 2572
law 2581
subst 2576 2571 2562 2580 2582
+ 2568 1
+ 2567 2460
= 2584 2585
* 108 1134
+ 2587 5
+ 2588 1
+ 2587 8
= 2589 2590
all 2591
spec 23 2561 765
spec 2592 228 2593
spec 2586 2428 2594
subst 2570 2572 2563 2583 2595
+ 2565 827
+ 2568 2416
= 2598 2584
refl 2597
law 2600
subst 2599 827 2428 2482 2601
= 2421 1
+ 228 2561
spec 2578 2561 2579
= 2421 2460
spec 2480 5 2481
refl 1822
law 2608
subst 2606 841 2561 2607 2609
subst 2603 2604 2565 2605 2610
subst 2556 1822 2565 2611 2558
subst 2423 2597 2566 2602 2612
subst 2423 2566 2563 2596 2613
subst 2564 2420 2563 2614 2558
+ 2562 2561
+ 2438 696
+ 2617 2567
= 2618 1
+ 2428 2565
+ 2438 2575
+ 2438 1
+ 2567 2622
= 2621 2623
* 123 1134
+ 2625 8
+ 2625 1
+ 5 2627
= 2626 2628
all 2629
spec 34 2428 765
spec 2630 2561 2631
spec 2624 228 2632
+ 2428 2604
+ 696 2567
+ 2438 2635
= 2636 2622
refl 2634
law 2638
subst 2637 2604 2565 2605 2639
+ 2617 1
+ 2438 2460
= 2641 2642
+ 2625 5
+ 2644 1
= 2645 2626
all 2646
spec 23 2428 765
spec 2647 228 2648
spec 2643 2561 2649
subst 2619 2634 2620 2640 2650
subst 2619 2620 2563 2633 2651
+ 2562 841
+ 2617 2411
= 2654 2641
refl 2653
law 2656
subst 2655 841 2561 2607 2657
+ 1 2411
= 2418 2659
= 2417 1
= 2417 2460
refl 2414
law 2663
subst 2662 827 2428 2482 2664
subst 2661 2571 2562 2580 2665
refl 2415
law 2667
subst 2660 2414 2562 2666 2668
subst 2419 2653 2616 2658 2669
subst 2419 2616 2563 2652 2670
subst 2419 2563 2420 2615 2671
subst 2419 2420 2404 2560 2672
= 2412 2659
refl 2409
law 2675
subst 2674 2408 2414 765 2676
subst 2413 2415 2404 2673 2677
* 108 783
+ 2679 696
+ 2561 2680
= 1 2412
+ 2680 2561
* 123 822
+ 2684 783
+ 2685 2567
= 2686 1
+ 2561 696
+ 2679 2688
+ 2684 2575
+ 2684 1
+ 2567 2691
= 2690 2692
* 228 1134
+ 2694 8
+ 2694 1
+ 5 2696
= 2695 2697
all 2698
spec 34 2679 765
spec 2699 2561 2700
spec 2693 696 2701
+ 696 2561
+ 2679 2703
+ 783 2567
+ 2684 2705
= 2706 2691
+ 783 1
+ 1 783
= 2708 2709
spec 15 696 765
spec 2710 2561 2711
refl 2704
law 2713
subst 2707 2703 2688 2712 2714
+ 2685 1
+ 2684 2708
= 2716 2717
+ 2694 5
+ 2719 1
= 2720 2695
all 2721
spec 23 2679 765
spec 2722 696 2723
spec 2718 2561 2724
subst 2687 2704 2689 2715 2725
subst 2687 2689 2681 2702 2726
+ 2680 841
+ 2685 2411
= 2729 2716
refl 2728
law 2731
subst 2730 841 2561 2607 2732
= 2410 1
+ 696 2679
spec 2710 2679 2711
= 2410 2708
spec 2480 108 2481
refl 2408
law 2739
subst 2737 1112 2679 2738 2740
subst 2734 2735 2680 2736 2741
subst 2674 2408 2680 2742 2676
subst 2413 2728 2683 2733 2743
subst 2413 2683 2681 2727 2744
subst 2682 2409 2681 2745 2676
+ 2561 2679
+ 696 2747
+ 2567 2684
+ 783 2749
= 2750 1
+ 2561 2735
+ 783 2684
+ 2567 2753
= 2754 2575
refl 2752
law 2756
subst 2755 2735 2680 2736 2757
+ 783 2575
+ 2567 2708
= 2759 2760
+ 822 8
+ 822 1
+ 5 2763
= 2762 2764
all 2765
spec 34 696 765
spec 2766 2561 2767
spec 2761 2679 2768
subst 2751 2752 2681 2758 2769
= 2395 2708
= 2394 1
* 783 589
* 822 504
= 2774 1
+ 841 1112
+ 2411 1139
= 2777 1
+ 2561 1112
+ 2567 1139
= 2780 2575
refl 2779
law 2782
subst 2781 1112 2679 2738 2783
+ 1 1139
= 2777 2785
refl 2776
law 2787
subst 2786 841 2561 2607 2788
subst 2778 2779 2747 2784 2789
* 822 25
+ 2411 1153
= 2791 2792
spec 2499 5 2500
spec 2793 108 2794
subst 2775 2776 2747 2790 2795
= 2394 1153
+ 1 123
= 124 2798
spec 15 108 765
spec 2799 5 2800
refl 2401
law 2802
subst 2797 131 589 2801 2803
subst 2772 2773 2747 2796 2804
refl 2402
law 2806
subst 2771 2401 2747 2805 2807
subst 2407 2748 2681 2770 2808
subst 2407 2681 2409 2746 2809
subst 2407 2409 2404 2678 2810
mp 2405 2406 2811
intro 2812
mp 2399 2400 2813
intro 2814
mp 2393 765 2815
intro 2816
gen 2817
mp 2374 765 2818
intro 2819
dne 2820
mp 2385 765 2821
intro 2822
gen 2823
mp 2377 765 2824
intro 2825
dne 2826
mp 2085 765 2827
intro 2828
gen 2829
mp 521 765 2830
intro 2831
dne 2832
mp 2077 765 2833
intro 2834
gen 2835
mp 524 765 2836
intro 2837
dne 2838
intro 2839
intro 2840
gen 2841
gen 2842
gen 2843
gen 2844
mp 630 2371 2845
intro 2846
= 8 108
imp 2848 80
all 2849
imp 2850 80
imp 2851 272
imp 117 2852
spec 210 5 765
spec 2853 1 2854
+ 5 123
= 250 2856
imp 2857 80
all 2858
imp 2859 80
imp 2860 117
imp 624 2861
+ 5 228
= 165 2863
imp 2864 80
all 2865
imp 2866 80
imp 2867 104
imp 986 2868
all 2869
spec 597 17 765
spec 2870 5 2871
spec 2862 1 2872
mp 540 2873 765
= 109 589
imp 2875 80
all 2876
imp 2877 80
= 250 123
imp 2879 80
all 2880
imp 2881 80
= 124 5
imp 2883 80
all 2884
imp 2885 80
= 250 5
imp 2887 80
all 2888
imp 2889 80
imp 2886 2890
imp 2882 2891
= 227 17
imp 2893 80
all 2894
imp 2895 80
= 227 5
imp 2897 80
all 2898
imp 2899 80
imp 104 2900
imp 2896 2901
all 2902
spec 121 6 765
spec 2903 17 2904
spec 2892 42 2905
mp 602 2906 765
spec 2876 1 765
mp 2346 2908 2508
intro 2909
mp 2878 2907 2910
mp 593 2874 2911
mp 104 2855 2912
= 7 507
imp 2914 80
all 2915
imp 2916 80
= 165 2856
imp 2918 80
all 2919
imp 2920 80
imp 2921 104
imp 617 2922
spec 2870 1 2871
spec 2923 5 2924
+ 123 508
= 906 2926
imp 2927 80
all 2928
imp 2929 80
imp 2930 80
all 2931
imp 2932 80
imp 624 2933
= 1853 2070
imp 2935 80
all 2936
imp 2937 80
imp 2938 80
all 2939
imp 2940 80
imp 986 2941
all 2942
spec 552 17 765
spec 2943 5 2944
spec 2934 1 2945
mp 540 2946 765
mp 549 2925 2947
= 109 507
imp 2949 80
all 2950
imp 2951 80
= 165 123
imp 2953 80
all 2954
imp 2955 80
imp 2886 182
imp 2956 2957
+ 5 17
= 250 17
imp 2960 80
all 2961
imp 2962 80
imp 104 2890
imp 2963 2964
all 2965
spec 121 189 765
spec 2966 17 2967
spec 2958 2959 2968
mp 365 2969 765
= 18 2959
spec 2950 5 765
spec 2506 5 2507
mp 2971 2972 2973
intro 2974
mp 2952 2970 2975
mp 2917 2948 2976
mp 200 2913 2977
intro 2978
intro 2979
intro 2980
gen 2981
gen 2982
gen 2983
mp 608 2847 2984
intro 2985
= 165 17
imp 2987 80
all 2988
imp 2989 80
spec 177 5 765
+ 589 1
= 2992 17
imp 2993 80
all 2994
imp 2995 80
= 250 504
imp 2997 80
all 2998
imp 2999 80
+ 504 1
= 3001 5
imp 3002 80
all 3003
imp 3004 80
imp 3005 2890
imp 3000 3006
spec 2903 42 2904
spec 3007 5 3008
mp 593 3009 765
imp 182 3005
imp 617 3011
+ 17 228
+ 3013 1
= 3014 5
imp 3015 80
all 3016
imp 3017 80
imp 182 3018
imp 986 3019
all 3020
spec 587 17 765
spec 3021 1 3022
spec 3012 5 3023
mp 549 3024 2947
imp 117 80
imp 3026 365
spec 224 5 765
spec 3027 1 3028
mp 196 3029 765
mp 222 3025 3030
mp 2996 3010 3031
mp 2990 2991 3032
intro 3033
dne 3034
intro 3035
intro 3036
gen 3037
gen 3038
gen 3039
mp 598 2986 3040
intro 3041
= 25 164
imp 3043 80
all 3044
imp 3045 80
= 109 249
imp 3047 80
all 3048
imp 3049 80
imp 2890 117
imp 3050 3051
= 124 17
imp 3053 80
all 3054
imp 3055 80
imp 104 2886
imp 3056 3057
all 3058
spec 121 5 765
spec 3059 6 3060
spec 3052 1 3061
spec 98 5 765
mp 3046 3062 3063
mp 182 3064 765
+ 108 123
+ 3066 1
= 3067 17
imp 3068 80
all 3069
imp 3070 80
= 155 17
imp 3072 80
all 3073
imp 3074 80
= 3067 131
imp 3076 80
all 3077
imp 3078 80
+ 123 228
+ 3080 1
= 3081 129
imp 3082 80
all 3083
imp 3084 80
= 130 5
imp 3086 80
all 3087
imp 3088 80
= 3081 5
imp 3090 80
all 3091
imp 3092 80
imp 3089 3093
imp 3085 3094
+ 228 696
+ 3096 1
= 3097 17
imp 3098 80
all 3099
imp 3100 80
= 3097 5
imp 3102 80
all 3103
imp 3104 80
imp 104 3105
imp 3101 3106
all 3107
spec 121 507 765
spec 3108 25 3109
spec 3095 5 3110
= 109 108
imp 3112 80
all 3113
imp 3114 80
= 124 123
imp 3116 80
all 3117
imp 3118 80
= 2448 5
imp 3120 80
all 3121
imp 3122 80
+ 123 5
= 3081 3124
imp 3125 80
all 3126
imp 3127 80
imp 3123 3128
imp 3119 3129
= 2448 228
imp 3131 80
all 3132
imp 3133 80
+ 228 17
+ 3135 1
+ 228 5
= 3136 3137
imp 3138 80
all 3139
imp 3140 80
imp 104 3141
imp 3134 3142
all 3143
= 2460 108
imp 3145 80
all 3146
imp 3147 80
+ 696 17
+ 3149 1
= 3150 131
imp 3151 80
all 3152
imp 3153 80
imp 104 3154
imp 3148 3155
all 3156
all 3157
spec 140 17 765
spec 3158 17 3159
spec 3144 108 3160
spec 3130 1 3161
spec 88 17 765
mp 3115 3162 3163
= 532 5
imp 3165 80
all 3166
imp 3167 80
= 508 5
imp 3169 80
all 3170
imp 3171 80
imp 188 3123
imp 3172 3173
spec 463 108 765
spec 3174 1 3175
+ 129 508
= 517 3177
imp 3178 80
all 3179
imp 3180 80
imp 3181 80
all 3182
imp 3183 80
imp 3184 3168
imp 3168 3184
imp 3186 80
imp 3185 3187
+ 3135 699
= 698 3189
imp 3190 80
all 3191
imp 3192 80
imp 3193 80
all 3194
imp 3195 80
imp 3196 3172
imp 3172 3196
imp 3198 80
imp 3197 3199
imp 3200 80
+ 562 1089
= 1861 3202
imp 3203 80
all 3204
imp 3205 80
imp 3206 80
all 3207
imp 3208 80
= 699 5
imp 3210 80
all 3211
imp 3212 80
imp 3209 3213
imp 3213 3209
imp 3215 80
imp 3214 3216
imp 3217 80
all 3218
spec 577 108 765
spec 3219 17 3220
spec 3201 1 3221
mp 3185 765 765
intro 3223
intro 3224
mp 3188 3222 3225
intro 3226
dne 3227
= 1 131
refl 25
law 3230
subst 3229 25 5 765 3231
subst 1703 5 25 3232 765
mp 3184 3228 3233
mp 3168 3176 3234
mp 188 3235 765
mp 2886 3164 3236
mp 3079 3111 3237
= 131 1
imp 3239 3089
spec 106 25 765
spec 3240 5 3241
mp 101 3242 765
mp 3075 3238 3243
intro 3244
= 108 1
imp 3246 80
imp 2900 3247
spec 185 17 765
spec 3248 5 3249
mp 2963 3250 765
= 2134 1
= 2134 109
subst 1991 1 0 765 2000
refl 2123
law 3255
subst 3253 0 1 3254 3256
subst 3252 25 5 765 3257
= 1 2134
subst 3259 2123 17 2125 3256
subst 3246 2123 5 3258 3260
mp 37 3251 3261
intro 3262
mp 188 3245 3263
mp 3071 765 3264
intro 3265
gen 3266
mp 103 3065 3267
intro 3268
dne 3269
intro 3270
intro 3271
gen 3272
gen 3273
gen 3274
mp 588 3042 3275
intro 3276
+ 0 532
= 541 3278
imp 3279 80
all 3280
imp 3281 80
imp 3282 80
all 3283
imp 3284 80
+ 0 508
= 906 3286
imp 3287 80
all 3288
imp 3289 80
imp 3290 80
all 3291
imp 3292 80
imp 3293 3168
spec 502 17 765
spec 3294 1 3295
+ 562 265
+ 2134 532
= 3297 3298
imp 3299 80
all 3300
imp 3301 80
imp 3302 80
all 3303
imp 3304 80
+ 507 505
+ 2123 508
= 3306 3307
imp 3308 80
all 3309
imp 3310 80
imp 3311 80
all 3312
imp 3313 80
= 609 3286
imp 3315 80
all 3316
imp 3317 80
imp 3318 80
all 3319
imp 3320 80
imp 3314 3321
+ 504 697
+ 507 699
= 3323 3324
imp 3325 80
all 3326
imp 3327 80
imp 3328 80
all 3329
imp 3330 80
= 1806 2070
imp 3332 80
all 3333
imp 3334 80
imp 3335 80
all 3336
imp 3337 80
imp 3331 3338
all 3339
+ 504 841
+ 507 1089
= 3341 3342
imp 3343 80
all 3344
imp 3345 80
imp 3346 80
all 3347
imp 3348 80
= 1665 1869
imp 3350 80
all 3351
imp 3352 80
imp 3353 80
all 3354
imp 3355 80
imp 3349 3356
all 3357
all 3358
spec 529 17 765
spec 3359 1 3360
spec 3340 0 3361
spec 3322 5 3362
+ 123 108
+ 3364 505
= 3365 610
imp 3366 80
all 3367
imp 3368 80
imp 3369 80
all 3370
imp 3371 80
+ 5 0
= 1 2123
add0 5
law 3375
refl 3373
law 3377
subst 3374 3373 5 3376 3378
refl 8
law 3380
spec 2934 8 2945
mp 570 3382 765
subst 2933 8 8 3381 3383
subst 3372 5 3373 3379 3384
mp 3305 3363 3385
mp 3285 3296 3386
intro 3387
mp 571 765 3388
= 3297 542
imp 3390 80
all 3391
imp 3392 80
imp 3393 80
all 3394
imp 3395 80
+ 3364 508
= 906 3397
imp 3398 80
all 3399
imp 3400 80
imp 3401 80
all 3402
imp 3403 80
imp 3372 3404
spec 2943 8 2944
spec 3405 5 3406
+ 123 0
+ 3408 508
= 906 3409
imp 3410 80
all 3411
imp 3412 80
imp 3413 80
all 3414
imp 3415 80
imp 3321 3314
imp 3338 3331
all 3418
imp 3356 3349
all 3420
all 3421
spec 557 17 765
spec 3422 1 3423
spec 3419 0 3424
spec 3417 5 3425
imp 3168 3293
spec 560 17 765
spec 3427 1 3428
mp 482 3429 765
mp 3285 3426 3430
subst 3416 8 8 3381 3431
subst 3372 3373 5 3376 3432
mp 3396 3407 3433
intro 3434
mp 572 3389 3435
intro 3436
gen 3437
gen 3438
gen 3439
mp 578 3277 3440
intro 3441
= 531 3278
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
+ 17 2220
= 3450 493
imp 3451 80
all 3452
imp 3453 80
spec 3447 0 765
+ 5 2213
+ 0 67
= 3456 3457
spec 3452 1 765
= 3450 1
= 144 1
+ 0 144
= 1 3462
= 3462 1
+ 0 2333
spec 3 2333 765
= 3462 2
refl 3457
law 3468
subst 3467 67 2333 2340 3469
subst 3464 3465 2333 3466 3470
subst 3463 3457 2333 3471 3469
subst 3461 2333 3457 3472 2340
= 1 144
refl 67
law 3475
subst 3474 67 5 765 3476
subst 272 67 3457 3473 3477
= 3450 25
refl 3456
law 3480
subst 3479 2213 0 2226 3481
subst 3460 3373 5 3376 3482
subst 3460 5 3457 3478 3483
mp 3458 3459 3484
intro 3485
mp 3454 3455 3486
intro 3487
mp 3449 765 3488
intro 3489
gen 3490
mp 459 765 3491
intro 3492
dne 3493
intro 3494
gen 3495
gen 3496
mp 561 3442 3497
intro 3498
+ 108 228
+ 3500 697
+ 3066 699
= 3501 3502
imp 3503 80
all 3504
imp 3505 80
imp 3506 80
all 3507
imp 3508 80
+ 123 696
+ 3510 841
+ 3080 1089
= 3511 3512
imp 3513 80
all 3514
imp 3515 80
imp 3516 80
all 3517
imp 3518 80
+ 3500 922
= 3520 3502
imp 3521 80
all 3522
imp 3523 80
spec 3517 5 765
spec 3522 1 765
= 3520 1
+ 17 517
+ 228 922
+ 108 3529
= 3530 1
+ 17 518
+ 108 1806
= 3533 1
* 1 228
+ 3535 507
+ 3066 697
= 1 3537
= 3537 1
+ 507 3535
* 5 696
+ 3066 3541
= 3542 1
+ 3535 108
+ 17 3544
+ 3541 1
+ 108 3546
+ 3541 109
= 3547 3548
+ 123 8
+ 5 124
= 3550 3551
all 3552
spec 34 17 765
spec 3553 3535 3554
spec 3549 108 3555
+ 108 3535
+ 17 3557
+ 123 3541
+ 108 3559
= 3560 109
spec 2799 3535 2800
refl 3558
law 3563
subst 3561 3557 3544 3562 3564
+ 108 124
= 3067 3566
+ 3124 1
= 3568 3550
all 3569
spec 23 17 765
spec 3570 108 3571
spec 3567 3535 3572
subst 3543 3558 3545 3565 3573
subst 3543 3545 3536 3556 3574
= 3537 3067
* 1 696
= 699 3577
spec 63 228 765
spec 3578 1 3579
refl 509
law 3581
subst 3576 508 3535 3580 3582
subst 3539 3540 3536 3575 3583
subst 3538 509 3536 3584 3582
= 3533 109
= 1806 1
= 1806 124
refl 518
law 3589
subst 3588 508 3535 3580 3590
subst 3587 3557 3544 3562 3591
refl 3532
law 3593
subst 3586 518 3544 3592 3594
subst 3534 3545 3536 3556 3595
subst 3534 3536 509 3585 3596
= 3530 109
refl 3528
law 3599
subst 3598 517 518 765 3600
subst 3531 3532 509 3597 3601
* 5 228
+ 3603 504
= 1 3530
+ 3603 123
+ 17 3606
* 17 696
+ 3608 1
+ 108 3609
+ 3608 109
= 3610 3611
spec 3553 3603 3554
spec 3612 123 3613
= 3529 1
+ 123 3603
spec 2450 3603 2451
= 3529 2448
spec 3578 5 3579
refl 517
law 3620
subst 3618 505 3603 3619 3621
subst 3615 3616 3606 3617 3622
subst 3598 517 3606 3623 3600
subst 3531 3607 3604 3614 3624
subst 3605 3528 3604 3625 3600
+ 504 3603
+ 3500 3608
= 3628 1
+ 17 3616
+ 228 3608
+ 108 3631
= 3632 109
refl 3630
law 3634
subst 3633 3616 3606 3617 3635
+ 3500 1
+ 108 2448
= 3637 3638
spec 3570 123 3571
spec 3639 3603 3640
subst 3629 3630 3607 3636 3641
subst 3629 3607 3604 3614 3642
= 3520 3637
refl 506
law 3645
subst 3644 505 3603 3619 3646
subst 3527 3627 3604 3643 3647
subst 3527 3604 3528 3626 3648
subst 3527 3528 509 3602 3649
mp 510 3526 3650
intro 3651
mp 3524 3525 3652
intro 3653
mp 3519 765 3654
intro 3655
gen 3656
mp 521 765 3657
intro 3658
dne 3659
mp 3509 765 3660
intro 3661
gen 3662
mp 524 765 3663
intro 3664
dne 3665
intro 3666
gen 3667
gen 3668
gen 3669
gen 3670
mp 558 3499 3671
intro 3672
= 609 2926
imp 3674 80
all 3675
imp 3676 80
imp 3677 80
all 3678
imp 3679 80
= 1806 1704
imp 3681 80
all 3682
imp 3683 80
imp 3684 80
all 3685
imp 3686 80
spec 3685 1 765
= 533 531
spec 3675 5 765
+ 123 725
= 1 3691
refl 531
law 3693
subst 3692 531 533 765 3694
mp 3689 3690 3695
intro 3696
mp 3677 3688 3697
intro 3698
mp 3687 765 3699
intro 3700
gen 3701
mp 536 765 3702
intro 3703
dne 3704
mp 3680 765 3705
intro 3706
gen 3707
mp 539 765 3708
intro 3709
dne 3710
intro 3711
gen 3712
gen 3713
gen 3714
mp 553 3673 3715
intro 3716
= 3529 700
imp 3718 80
all 3719
imp 3720 80
spec 1819 5 765
spec 3719 1 765
= 3528 3532
+ 1 3529
+ 1 1806
= 3725 3726
= 3529 1806
imp 3727 3728
+ 1 2408
= 3730 13
= 2408 5
imp 3731 3732
all 3733
spec 46 517 765
spec 3734 518 3735
spec 3729 17 3736
= 1 3533
subst 3738 3532 3536 3596 3594
subst 3539 3536 3532 3739 3584
subst 3527 509 3532 3740 765
= 1 3520
subst 3742 506 3604 3648 3646
subst 3531 3604 506 3743 3625
subst 3531 506 3532 3741 3744
mp 3724 3737 3745
mp 519 3723 3746
intro 3747
mp 3721 3722 3748
intro 3749
mp 1821 765 3750
intro 3751
gen 3752
mp 512 765 3753
intro 3754
dne 3755
mp 707 765 3756
intro 3757
gen 3758
mp 515 765 3759
intro 3760
dne 3761
intro 3762
gen 3763
gen 3764
gen 3765
gen 3766
mp 530 3717 3767
intro 3768
= 532 108
imp 3770 80
all 3771
imp 3772 80
+ 108 142
= 532 3774
imp 3775 80
all 3776
imp 3777 80
= 532 142
imp 3779 80
all 3780
imp 3781 80
= 508 3124
imp 3783 80
all 3784
imp 3785 80
= 508 123
imp 3787 80
all 3788
imp 3789 80
imp 3786 3790
imp 3172 3791
= 699 18
imp 3793 80
all 3794
imp 3795 80
= 699 17
imp 3797 80
all 3798
imp 3799 80
imp 3796 3800
imp 3213 3801
all 3802
spec 491 108 765
spec 3803 17 3804
spec 3792 144 3805
= 144 144
spec 3780 5 765
refl 144
law 3809
mp 3807 3808 3810
intro 3811
mp 3782 3806 3812
= 328 327
spec 3776 1 765
= 265 1
= 1 3774
refl 327
law 3818
subst 3817 327 493 765 3819
+ 0 265
= 1 3821
= 3821 1
+ 0 2337
spec 3 2337 765
= 3821 2
* 1 123
= 532 3827
spec 63 108 765
spec 3828 1 3829
refl 493
law 3831
subst 3826 328 2337 3830 3832
subst 3823 3824 2337 3825 3833
subst 3822 493 2337 3834 3832
subst 3816 2337 493 3835 3830
subst 3816 493 327 3820 3836
mp 3814 3815 3837
intro 3838
mp 3778 3813 3839
mp 3773 765 3840
intro 3841
gen 3842
mp 496 765 3843
intro 3844
dne 3845
mp 474 765 3846
intro 3847
gen 3848
mp 499 765 3849
intro 3850
dne 3851
intro 3852
gen 3853
gen 3854
mp 503 3769 3855
intro 3856
= 328 2959
imp 3858 80
all 3859
imp 3860 80
= 532 17
imp 3862 80
all 3863
imp 3864 80
= 532 18
imp 3866 80
all 3867
imp 3868 80
imp 3869 3168
imp 3865 3870
= 508 17
imp 3872 80
all 3873
imp 3874 80
= 508 18
imp 3876 80
all 3877
imp 3878 80
imp 3879 3172
imp 3875 3880
all 3881
spec 486 17 765
spec 3882 1 3883
spec 3871 5 3884
mp 482 3885 765
spec 2346 1 2347
subst 3168 8 13 3887 765
mp 3861 3886 3888
intro 3889
intro 3890
gen 3891
gen 3892
gen 3893
mp 492 3857 3894
intro 3895
= 532 562
imp 3897 80
all 3898
= 508 108
imp 3900 80
all 3901
imp 3902 80
+ 3364 1
= 3904 123
imp 3905 80
all 3906
imp 3907 80
refl 17
law 3909
subst 399 17 0 765 3910
spec 83 123 765
subst 3213 0 17 3911 3912
intro 3913
= 109 0
imp 3915 80
all 3916
imp 3917 80
spec 469 17 765
+ 0 123
= 3067 3920
imp 3921 80
all 3922
imp 3923 80
+ 0 5
= 3568 3925
imp 3926 80
all 3927
imp 3928 80
= 124 0
imp 3930 80
all 3931
imp 3932 80
imp 3929 3933
+ 3137 1
= 3935 18
imp 3936 80
all 3937
imp 3938 80
= 2448 17
imp 3940 80
all 3941
imp 3942 80
imp 3939 3943
all 3944
spec 162 17 765
spec 3945 0 3946
spec 3934 108 3947
= 3904 3920
imp 3949 80
all 3950
imp 3951 80
= 3067 3364
imp 3953 80
all 3954
imp 3955 80
+ 228 123
= 3081 3957
imp 3958 80
all 3959
imp 3960 80
+ 3957 1
= 3962 5
imp 3963 80
all 3964
imp 3965 80
imp 3966 3093
imp 3961 3967
+ 0 108
spec 3108 562 3109
spec 3968 3969 3970
= 507 562
= 3066 1
imp 3973 3093
spec 106 507 765
spec 3974 562 3975
= 1 3364
spec 2799 17 2800
refl 562
law 3979
subst 3977 562 507 3978 3980
mp 3972 3976 3981
mp 3956 3971 3982
= 124 3920
imp 3984 80
all 3985
imp 3986 80
= 3962 228
imp 3988 80
all 3989
imp 3990 80
imp 3123 3966
imp 3991 3992
+ 696 228
+ 3994 1
= 3995 17
imp 3996 80
all 3997
imp 3998 80
= 3995 5
imp 4000 80
all 4001
imp 4002 80
imp 104 4003
imp 3999 4004
all 4005
spec 121 562 765
spec 4006 108 4007
spec 3993 3969 4008
mp 3908 4009 765
= 108 3969
imp 1527 3123
spec 106 108 765
spec 4012 3969 4013
= 1 3920
spec 3 108 765
refl 3969
law 4017
subst 4015 3969 108 4016 4018
mp 4011 4014 4019
mp 3987 4010 4020
mp 3952 3983 4021
mp 3924 3948 4022
mp 3918 3919 4023
mp 284 3914 4024
intro 4025
= 739 123
imp 4027 80
all 4028
imp 4029 80
= 3904 505
imp 4031 80
all 4032
imp 4033 80
= 3962 922
imp 4035 80
all 4036
imp 4037 80
= 923 5
imp 4039 80
all 4040
imp 4041 80
imp 4042 3966
imp 4038 4043
spec 4006 532 4007
spec 4044 108 4045
= 562 532
= 3364 1
imp 4048 3966
spec 106 562 765
spec 4049 532 4050
= 1 505
refl 532
law 4053
subst 4052 532 562 765 4054
mp 4047 4051 4055
mp 4034 4046 4056
all 728
imp 4058 80
= 739 725
imp 4060 80
all 4061
imp 4062 80
= 923 788
imp 4064 80
all 4065
imp 4066 80
all 888
imp 4068 80
imp 4069 4042
imp 4067 4070
= 1116 17
imp 4072 80
all 4073
imp 4074 80
= 1116 5
imp 4076 80
all 4077
imp 4078 80
imp 104 4079
imp 4075 4080
all 4081
spec 121 532 765
spec 4082 265 4083
spec 4071 108 4084
= 2460 696
imp 4086 80
all 4087
imp 4088 80
= 923 697
imp 4090 80
all 4091
imp 4092 80
imp 104 4093
imp 4089 4094
= 2708 783
imp 4096 80
all 4097
imp 4098 80
= 828 841
imp 4100 80
all 4101
imp 4102 80
imp 104 4103
imp 4099 4104
all 4105
= 2763 108
imp 4107 80
all 4108
imp 4109 80
+ 2411 1
= 4111 144
imp 4112 80
all 4113
imp 4114 80
imp 104 4115
imp 4110 4116
all 4117
all 4118
spec 153 123 765
spec 4119 123 4120
spec 4106 1 4121
spec 4095 5 4122
spec 88 123 765
mp 3134 4123 4124
imp 3026 2851
spec 202 5 765
spec 4126 1 4127
mp 196 4128 765
mp 200 4125 4129
mp 4063 4085 4130
= 265 108
= 725 1
imp 4133 4069
spec 106 265 765
spec 4134 108 4135
mp 4132 4136 765
mp 4059 4131 4137
mp 4030 4057 4138
mp 3908 4026 4139
mp 3903 765 4140
intro 4141
= 699 123
imp 4143 80
all 4144
imp 4145 80
spec 4144 1 765
= 2926 3364
+ 1 697
= 4149 2798
= 697 123
imp 4150 4151
+ 1 827
= 4153 13
= 827 5
imp 4154 4155
all 4156
spec 46 508 765
spec 4157 108 4158
spec 4152 123 4159
= 698 1
+ 725 508
+ 788 697
= 4163 1
* 228 25
* 696 131
= 4166 1
= 4166 699
refl 4165
law 4169
subst 4168 25 5 765 4170
subst 4167 505 3364 765 4171
= 1 4166
* 696 109
+ 788 699
= 4174 4175
* 783 8
+ 841 1089
= 4177 4178
all 4179
spec 71 228 765
spec 4180 17 4181
spec 4176 1 4182
subst 4173 4165 4162 4183 4170
subst 4164 4165 3364 4172 4184
= 698 4149
= 1 788
refl 725
law 4188
subst 4187 725 123 765 4189
refl 2926
law 4191
subst 4186 123 725 4190 4192
subst 4161 4162 3364 4185 4193
mp 4148 4160 4194
mp 3900 4147 4195
intro 4196
mp 4146 765 4197
intro 4198
gen 4199
mp 103 765 4200
intro 4201
dne 4202
mp 3903 765 4203
intro 4204
mp 196 4142 4205
intro 4206
dne 4207
mp 3903 765 4208
intro 4209
gen 4210
mp 3899 765 4211
intro 4212
dne 4213
mp 3865 765 4214
intro 4215
gen 4216
mp 473 765 4217
intro 4218
dne 4219
intro 4220
intro 4221
gen 4222
gen 4223
gen 4224
mp 487 3896 4225
intro 4226
spec 210 1 765
spec 209 0 4228
mp 468 4229 765
spec 93 1 765
mp 93 4230 4231
intro 4232
gen 4233
mp 470 4227 4234
intro 4235
= 309 17
imp 4237 80
all 4238
imp 4239 80
= 109 144
imp 4241 80
all 4242
imp 4243 80
= 124 142
imp 4245 80
all 4246
imp 4247 80
= 143 5
imp 4249 80
all 4250
imp 4251 80
imp 4252 2886
imp 4248 4253
imp 104 3123
imp 3943 4255
all 4256
spec 121 17 765
spec 4257 67 4258
spec 4254 5 4259
= 124 265
imp 4261 80
all 4262
imp 4263 80
imp 216 4264
spec 455 17 765
spec 4265 1 4266
spec 1956 1 1957
mp 93 4268 4231
subst 187 0 1 765 1962
mp 187 765 4270
intro 4271
mp 1954 4269 4272
mp 216 4267 4273
mp 4244 4260 4274
imp 3461 4252
spec 106 67 765
spec 4276 5 4277
mp 457 4278 765
mp 4240 4275 4279
intro 4280
= 144 328
subst 4282 1 0 765 3476
subst 3461 2213 0 2226 4283
subst 272 67 0 4284 3477
mp 285 765 4285
intro 4286
mp 188 4281 4287
mp 113 765 4288
intro 4289
gen 4290
mp 459 765 4291
intro 4292
dne 4293
intro 4294
intro 4295
gen 4296
gen 4297
mp 464 4236 4298
intro 4299
* 17 51
+ 4301 1
= 4302 66
imp 4303 80
all 4304
imp 4305 80
= 25 4301
imp 4307 80
all 4308
imp 4309 80
* 108 51
= 109 4311
imp 4312 80
all 4313
imp 4314 80
+ 4311 1
= 4316 5
imp 4317 80
all 4318
imp 4319 80
imp 4320 117
imp 4315 4321
* 5 51
spec 3059 4323 3060
spec 4322 56 4324
= 5 4323
imp 272 117
spec 106 5 765
spec 4327 4323 4328
= 1 4301
spec 53 5 765
refl 4323
law 4332
subst 4330 4323 5 4331 4333
mp 4326 4329 4334
mp 4310 4325 4335
= 25 17
imp 4337 80
all 4338
imp 4339 80
= 4316 144
imp 4341 80
all 4342
imp 4343 80
imp 216 4344
imp 3115 4345
= 143 265
imp 4347 80
all 4348
imp 4349 80
imp 104 4350
imp 3119 4351
all 4352
= 2448 108
imp 4354 80
all 4355
imp 4356 80
= 726 144
imp 4358 80
all 4359
imp 4360 80
imp 104 4361
imp 4357 4362
all 4363
all 4364
spec 153 5 765
spec 4365 5 4366
spec 4353 51 4367
spec 4346 1 4368
spec 88 5 765
mp 4340 4369 4370
mp 216 4371 765
mp 4306 4336 4372
intro 4373
gen 4374
gen 4375
mp 456 4300 4376
intro 4377
imp 284 80
imp 1014 284
+ 255 1
= 4381 228
imp 4382 80
imp 264 4383
imp 4384 80
imp 4385 80
all 4386
imp 4387 80
imp 1019 4388
imp 4389 80
imp 4380 4390
imp 4391 80
imp 2269 300
imp 4392 4393
imp 1019 4394
imp 2294 270
imp 2282 4396
imp 666 4397
all 4398
imp 2321 80
imp 365 4400
imp 4401 80
imp 2320 4402
imp 2308 4403
imp 290 4404
all 4405
all 4406
spec 442 108 765
spec 4407 17 4408
spec 4399 5 4409
spec 4395 1 4410
= 0 17
imp 4412 80
= 2 108
imp 4414 80
all 4415
imp 4416 80
spec 1956 17 1957
spec 93 17 765
mp 4417 4418 4419
subst 187 0 17 765 1962
mp 284 765 4421
intro 4422
mp 4413 4420 4423
mp 290 4411 4424
mp 307 4425 765
mp 412 4426 765
mp 367 765 765
intro 4428
intro 4429
mp 369 4427 4430
intro 4431
dne 4432
mp 367 765 4433
intro 4434
+ 295 5
= 4436 1
mp 400 765 765
intro 4438
intro 4439
mp 411 765 4440
intro 4441
dne 4442
mp 284 4443 765
spec 3 1 765
= 4436 13
= 295 1
= 295 2333
refl 66
law 4449
subst 4448 17 0 765 4450
subst 4447 643 0 2138 4451
refl 366
law 4453
subst 4446 66 0 4452 4454
subst 4437 2 1 4445 4455
subst 4437 1 108 4444 4456
mp 367 765 4457
intro 4458
mp 4379 4435 4459
intro 4460
dne 4461
intro 4462
intro 4463
gen 4464
gen 4465
gen 4466
gen 4467
mp 449 4378 4468
intro 4469
mp 304 765 765
intro 4471
intro 4472
mp 306 765 4473
intro 4474
dne 4475
mp 290 4476 765
= 4436 123
imp 4478 80
imp 2956 4479
imp 4480 80
+ 532 17
= 4482 228
imp 4483 80
all 4484
imp 4485 80
imp 4486 80
imp 2956 4487
imp 4488 80
imp 254 4484
imp 4490 80
* 228 123
+ 4492 1
= 4493 696
imp 4494 80
imp 724 4495
imp 4496 80
= 5 17
imp 4498 80
imp 3246 4499
+ 255 5
= 4501 228
imp 4502 80
imp 670 4503
imp 4504 80
+ 4492 17
= 4506 696
imp 4507 80
imp 1677 4508
imp 4509 80
= 739 696
imp 4511 80
imp 724 4512
imp 4513 80
= 123 5
imp 4515 273
imp 4516 80
imp 4514 4517
imp 4510 4518
= 227 783
imp 4520 80
all 4521
imp 4522 80
* 696 228
+ 4524 108
= 4525 783
imp 4526 80
imp 4523 4527
imp 4528 80
= 802 783
imp 4530 80
imp 787 4531
imp 4532 80
= 228 5
imp 4534 3247
imp 4535 80
imp 4533 4536
imp 4529 4537
all 4538
* 783 696
+ 4540 17
= 4541 822
imp 4542 80
imp 1285 4543
imp 4544 80
= 842 822
imp 4546 80
imp 826 4547
imp 4548 80
= 696 5
imp 4550 273
imp 4551 80
imp 4549 4552
imp 4545 4553
all 4554
all 4555
= 250 1134
imp 4557 80
all 4558
imp 4559 80
+ 2416 17
= 4561 1134
imp 4562 80
imp 4560 4563
imp 4564 80
= 1208 1134
imp 4566 80
imp 1138 4567
imp 4568 80
imp 4569 275
imp 4565 4570
all 4571
all 4572
all 4573
= 256 1174
imp 4575 80
imp 254 4576
imp 4577 80
= 266 1174
imp 4579 80
imp 264 4580
imp 4581 80
imp 4582 275
imp 4578 4583
all 4584
all 4585
all 4586
all 4587
spec 282 228 765
spec 4588 123 4589
spec 4574 108 4590
spec 4556 5 4591
spec 4539 1 4592
spec 4519 17 4593
mp 4505 4594 765
mp 4491 4595 765
mp 4498 765 765
intro 4597
intro 4598
mp 4500 4596 4599
intro 4600
dne 4601
subst 4497 5 17 4602 765
intro 4603
mp 254 765 765
mp 4483 4605 765
intro 4606
mp 4491 4604 4607
mp 260 765 4608
intro 4609
gen 4610
mp 4485 765 4611
intro 4612
dne 4613
intro 4614
mp 4486 765 765
intro 4616
intro 4617
mp 4488 765 4618
intro 4619
dne 4620
mp 4486 4615 4621
intro 4622
mp 2956 765 765
intro 4624
intro 4625
mp 4488 765 4626
intro 4627
dne 4628
mp 2956 4623 4629
intro 4630
= 5 123
imp 1014 4632
imp 1019 4489
imp 4634 80
imp 4633 4635
mp 4634 765 765
intro 4637
intro 4638
mp 4636 765 4639
intro 4640
dne 4641
mp 1019 4642 765
mp 4489 4631 4643
intro 4644
mp 297 765 765
intro 4646
intro 4647
mp 299 765 4648
intro 4649
dne 4650
mp 297 4645 4651
intro 4652
mp 294 765 765
intro 4654
intro 4655
mp 299 765 4656
intro 4657
dne 4658
mp 294 4653 4659
intro 4660
mp 300 4661 765
mp 4481 765 4662
intro 4663
gen 4664
mp 302 4477 4665
intro 4666
dne 4667
intro 4668
intro 4669
intro 4670
gen 4671
gen 4672
gen 4673
gen 4674
mp 443 4470 4675
intro 4676
imp 1039 80
all 4678
imp 4679 80
imp 216 4680
spec 378 5 765
spec 4681 1 4682
mp 216 4683 4273
imp 412 80
all 4685
imp 4686 80
imp 2269 80
all 4688
imp 4689 80
spec 4688 1 765
imp 300 2269
imp 270 2294
all 4693
imp 4402 2320
all 4695
all 4696
spec 416 108 765
spec 4697 17 4698
spec 4694 5 4699
spec 4692 1 4700
mp 370 4701 765
mp 412 4691 4702
intro 4703
mp 4690 765 4704
intro 4705
gen 4706
mp 372 765 4707
intro 4708
dne 4709
mp 4687 765 4710
intro 4711
gen 4712
mp 375 4684 4713
intro 4714
dne 4715
mp 434 765 4716
intro 4717
= 5 5
imp 187 4719
+ 56 17
= 4721 17
imp 4722 80
all 4723
imp 4724 80
imp 4725 80
imp 182 4726
imp 4727 80
imp 216 4728
imp 4729 80
imp 4720 4730
imp 4731 80
spec 432 5 765
intro 2103
mp 4720 765 4734
imp 216 1954
spec 185 0 765
spec 4736 1 4737
mp 216 4738 765
mp 1953 4739 3254
intro 4740
dne 4741
intro 4742
mp 4729 4735 4743
intro 4744
mp 4732 4733 4745
intro 4746
mp 434 765 4747
intro 4748
mp 188 4718 4749
intro 4750
dne 4751
gen 4752
gen 4753
mp 436 4677 4754
intro 4755
spec 4736 17 4737
= 212 164
imp 4758 80
all 4759
imp 4760 80
imp 182 216
imp 4761 4762
imp 104 216
imp 389 4764
all 4765
spec 121 51 765
spec 4766 189 4767
spec 4763 17 4768
imp 93 342
spec 171 0 765
spec 4770 1 4771
mp 93 4772 4231
mp 342 4769 4773
mp 365 765 765
intro 4775
intro 4776
mp 369 765 4777
intro 4778
dne 4779
mp 365 4774 4780
mp 290 4757 4781
mp 4412 4782 3911
intro 4783
dne 4784
intro 4785
mp 400 765 4786
mp 365 765 4780
spec 403 5 765
mp 369 765 4430
intro 4790
dne 4791
mp 367 4789 4792
intro 4793
mp 405 4788 4794
intro 4795
intro 4796
mp 409 4787 4797
intro 4798
intro 4799
gen 4800
gen 4801
gen 4802
gen 4803
mp 417 4756 4804
intro 4805
imp 2186 80
imp 270 80
all 4808
imp 4809 80
imp 1019 4810
imp 4811 80
imp 1015 4812
imp 4813 80
imp 4814 80
all 4815
imp 4816 80
spec 4815 5 765
imp 300 4392
imp 270 2282
all 4820
imp 4402 2308
all 4822
all 4823
spec 383 108 765
spec 4824 17 4825
spec 4821 5 4826
spec 4819 1 4827
mp 370 4828 765
mp 307 4818 4829
intro 4830
mp 4817 765 4831
intro 4832
gen 4833
mp 372 765 4834
intro 4835
dne 4836
mp 4807 765 4837
intro 4838
gen 4839
mp 375 4684 4840
intro 4841
dne 4842
mp 396 765 4843
intro 4844
= 0 0
imp 187 4846
* 5 0
+ 4848 1
= 4849 17
imp 4850 80
imp 222 4851
imp 4852 80
imp 4853 80
all 4854
imp 4855 80
imp 216 4856
imp 4857 80
imp 4847 4858
imp 4859 80
spec 394 0 765
intro 1962
mp 4847 765 4862
mp 4857 4863 4743
intro 4864
mp 4860 4861 4865
intro 4866
mp 396 765 4867
intro 4868
mp 188 4845 4869
intro 4870
dne 4871
gen 4872
gen 4873
mp 398 4806 4874
intro 4875
mp 286 765 4786
spec 301 1 765
mp 370 4878 765
intro 4879
intro 4880
mp 304 4877 4881
intro 4882
intro 4883
gen 4884
gen 4885
gen 4886
gen 4887
mp 384 4876 4888
intro 4889
spec 217 1 765
mp 216 4891 765
imp 316 80
all 4893
imp 4894 80
imp 2193 80
all 4896
imp 4897 80
subst 418 5 189 765 2103
= 7 164
imp 4900 80
all 4901
imp 4902 80
* 164 1
+ 4904 5
= 4905 123
imp 4906 80
all 4907
imp 4908 80
imp 4909 80
imp 4903 4910
imp 4911 80
imp 4912 80
all 4913
spec 360 1 765
spec 359 17 4915
= 7 226
imp 4917 80
all 4918
imp 4919 80
* 249 5
+ 4921 1
= 4922 228
imp 4923 80
imp 4920 4924
imp 4925 80
imp 4926 80
all 4927
imp 4928 80
imp 4929 80
all 4930
imp 4931 80
= 7 229
imp 4933 80
all 4934
imp 4935 80
+ 234 1
= 4937 696
imp 4938 80
imp 4936 4939
imp 4940 80
imp 4941 80
all 4942
imp 4943 80
imp 4944 80
all 4945
imp 4946 80
spec 4945 1 765
= 165 249
imp 4949 80
all 4950
imp 4951 80
imp 4952 4907
imp 4953 80
spec 4927 5 765
mp 4952 765 765
mp 4906 4956 765
intro 4957
mp 4954 4955 4958
intro 4959
mp 4929 4948 4960
intro 4961
mp 4947 765 4962
intro 4963
gen 4964
mp 4908 765 4965
intro 4966
dne 4967
intro 4968
mp 4909 765 765
intro 4970
intro 4971
mp 4911 765 4972
intro 4973
dne 4974
mp 4909 4969 4975
intro 4976
mp 4903 765 765
intro 4978
intro 4979
mp 4911 765 4980
intro 4981
dne 4982
mp 4903 4977 4983
intro 4984
mp 4912 4985 765
mp 4932 765 4986
intro 4987
gen 4988
mp 4914 4916 4989
intro 4990
dne 4991
subst 4898 189 5 4899 4992
mp 4895 765 4993
intro 4994
gen 4995
mp 192 4892 4996
intro 4997
dne 4998
intro 4999
gen 5000
gen 5001
mp 379 4890 5002
intro 5003
= 349 164
imp 5005 80
all 5006
imp 5007 80
imp 5008 80
imp 347 5009
imp 5010 80
imp 5011 80
all 5012
imp 5013 80
imp 359 5014
all 5015
= 4905 0
imp 5017 80
all 5018
imp 5019 80
imp 5020 80
imp 4903 5021
imp 5022 80
imp 5023 80
all 5024
imp 5025 80
ind 359
+ 55 0
= 5028 0
imp 5029 80
all 5030
imp 5031 80
imp 5032 80
imp 342 5033
imp 5034 80
spec 5024 0 765
spec 342 1 765
mp 342 765 5037
* 189 0
+ 5039 0
= 5040 0
spec 5030 0 765
* 6 0
+ 5043 0
= 5044 1
mul0 189
law 5046
add0 5039
law 5048
subst 5045 5039 0 5047 5049
mp 5041 5042 5050
intro 5051
mp 5032 5038 5052
intro 5053
mp 5035 5036 5054
intro 5055
mp 5026 5027 5056
+ 237 5
= 5058 249
imp 5059 80
all 5060
imp 5061 80
imp 5062 80
imp 4920 5063
imp 5064 80
imp 5065 80
all 5066
imp 5067 80
mp 353 765 765
intro 5069
intro 5070
mp 355 765 5071
intro 5072
dne 5073
* 229 1
+ 5075 5
= 5076 226
imp 5077 80
all 5078
imp 5079 80
imp 5080 80
imp 4936 5081
imp 5082 80
imp 5083 80
all 5084
imp 5085 80
= 6 249
imp 5087 80
s 164
+ 5089 1
= 5090 226
imp 5091 80
all 5092
imp 5093 80
+ 237 164
= 5095 249
imp 5096 80
all 5097
imp 5098 80
imp 5099 80
imp 5094 5100
imp 5101 80
spec 5084 6 765
= 165 226
imp 5104 80
all 5105
imp 5106 80
= 164 1
imp 5108 80
s 249
+ 5110 1
= 5111 5
imp 5112 80
all 5113
imp 5114 80
imp 5109 5115
imp 2890 5116
spec 206 6 765
spec 5117 249 5118
mp 5107 5119 765
mp 5088 5120 765
mp 5094 765 5121
+ 348 6
= 5123 164
spec 5097 1 765
+ 234 164
= 5126 1
s 349
+ 234 17
s 5129
= 5130 189
refl 5128
law 5132
subst 5131 349 17 765 5133
addS 348 5
law 5135
subst 5127 5128 164 5134 5136
mp 5124 5125 5137
intro 5138
mp 5099 5122 5139
intro 5140
mp 5102 5103 5141
intro 5142
mp 5086 765 5143
intro 5144
= 212 226
imp 5146 80
all 5147
imp 5148 80
+ 237 0
= 5150 249
imp 5151 80
all 5152
imp 5153 80
imp 5154 80
imp 5149 5155
imp 5156 80
spec 5084 0 765
spec 342 108 765
mp 5149 765 5159
* 249 189
+ 5161 0
= 5162 164
spec 5152 189 765
* 226 6
+ 5165 0
= 5166 1
+ 348 249
+ 234 226
= 5169 1
+ 61 1
+ 61 164
= 5171 5172
= 1 226
= 1 164
refl 6
law 5176
subst 5175 6 249 765 5177
refl 249
law 5179
subst 5174 249 6 5178 5180
+ 55 6
refl 5182
law 5183
subst 5173 6 249 5181 5184
subst 5170 5123 164 5137 5185
mulS 249 1
law 5187
add0 5161
law 5189
subst 5167 5161 5168 5188 5190
subst 5167 5168 164 5186 5191
mp 5163 5164 5192
intro 5193
mp 5154 5160 5194
intro 5195
mp 5157 5158 5196
intro 5197
mp 5086 765 5198
intro 5199
mp 5088 5145 5200
intro 5201
dne 5202
mp 5086 765 5203
intro 5204
gen 5205
mp 352 5074 5206
intro 5207
dne 5208
intro 5209
mp 347 765 765
intro 5211
intro 5212
mp 355 765 5213
intro 5214
dne 5215
mp 347 5210 5216
mp 5068 765 5217
intro 5218
gen 5219
mp 358 765 5220
intro 5221
dne 5222
intro 5223
gen 5224
mp 5016 5057 5225
gen 5226
mp 361 5004 5227
intro 5228
gen 4773
mp 343 5229 5230
intro 5231
= 3456 2212
imp 5233 80
all 5234
imp 5235 80
spec 334 0 765
+ 1 4848
= 5238 5238
spec 5234 0 765
refl 5238
law 5241
mp 5239 5240 5242
intro 5243
mp 5236 5237 5244
intro 5245
gen 5246
gen 5247
mp 338 5232 5248
intro 5249
mp 290 4476 4424
mp 2253 765 765
intro 5252
intro 5253
mp 2255 765 5254
intro 5255
dne 5256
= 0 108
imp 5258 80
= 2 123
imp 5260 80
all 5261
imp 5262 80
spec 1956 108 1957
spec 93 108 765
mp 5263 5264 5265
subst 187 0 108 765 1962
mp 1014 765 5267
intro 5268
mp 5259 5266 5269
mp 1019 5257 5270
imp 1052 183
* 228 108
+ 5273 1
= 5274 696
imp 5275 80
imp 724 5276
imp 5277 80
imp 1087 273
imp 5279 80
imp 5278 5280
imp 4510 5281
spec 4539 17 4592
spec 5282 1 5283
mp 4505 5284 765
mp 2249 5285 765
mp 1052 765 765
intro 5287
intro 5288
mp 5272 5286 5289
intro 5290
dne 5291
intro 5292
mp 2246 765 765
intro 5294
intro 5295
mp 2248 765 5296
intro 5297
dne 5298
mp 2246 5293 5299
intro 5300
mp 2248 765 1984
intro 5302
dne 5303
mp 264 5301 5304
intro 5305
mp 2249 5306 765
mp 1052 765 5307
intro 5308
gen 5309
mp 2251 5271 5310
intro 5311
dne 5312
intro 5313
mp 297 5314 4651
intro 5315
mp 294 5316 4659
intro 5317
mp 300 5318 765
mp 37 765 5319
intro 5320
gen 5321
mp 302 5251 5322
intro 5323
dne 5324
mp 100 765 5325
intro 5326
mp 308 765 765
intro 5328
intro 5329
mp 319 765 5330
intro 5331
dne 5332
mp 284 5333 765
subst 1991 1 0 5334 2000
mp 286 765 765
intro 5336
intro 5337
mp 306 765 5338
intro 5339
dne 5340
mp 284 5341 765
subst 272 0 1 5335 5342
mp 100 765 5343
intro 5344
mp 4379 5327 5345
intro 5346
dne 5347
intro 5348
intro 5349
gen 5350
gen 5351
gen 5352
gen 5353
mp 326 5250 5354
intro 5355
= 228 189
imp 5357 80
all 5358
spec 217 123 765
= 212 249
imp 5361 80
all 5362
imp 5363 80
imp 2900 216
imp 5149 5365
spec 4766 164 4767
spec 5366 123 5367
spec 4770 17 4771
mp 4417 5369 4419
mp 5364 5368 5370
intro 4605
intro 5372
mp 259 765 5373
intro 5374
dne 5375
mp 254 5371 5376
mp 666 5360 5377
= 123 17
imp 271 80
imp 5379 5380
imp 5381 80
= 227 6
imp 5383 80
all 5384
imp 5385 80
* 189 123
+ 5387 108
= 5388 696
imp 5389 80
imp 5386 5390
imp 5391 80
* 189 17
+ 5393 5
= 5394 696
imp 5395 80
imp 169 5396
imp 5397 80
= 109 228
imp 5399 80
all 5400
imp 5401 80
= 2460 5
imp 5403 80
all 5404
imp 5405 80
= 8 696
imp 5407 80
all 5408
imp 5409 80
= 228 1
imp 5410 5411
imp 5406 5412
spec 210 123 765
spec 5413 17 5414
= 250 164
imp 5416 80
all 5417
imp 5418 80
* 6 108
+ 5420 17
= 5421 783
+ 55 123
= 5423 783
= 8 123
imp 5425 80
all 5426
imp 5427 80
imp 5424 5428
imp 5422 5429
imp 5419 5430
= 227 249
imp 5432 80
all 5433
imp 5434 80
* 164 5
+ 5436 108
= 5437 822
+ 4904 228
= 5439 822
imp 5440 200
imp 5438 5441
imp 5435 5442
all 5443
+ 229 1
= 5445 226
imp 5446 80
all 5447
imp 5448 80
+ 4921 123
= 5450 1134
+ 348 17
= 5452 1134
imp 5453 200
imp 5451 5454
imp 5449 5455
all 5456
all 5457
= 235 1174
= 238 1174
imp 5460 200
imp 5459 5461
imp 233 5462
all 5463
all 5464
all 5465
= 235 1388
= 238 1388
imp 5468 200
imp 5467 5469
imp 233 5470
all 5471
all 5472
all 5473
all 5474
spec 247 696 765
spec 5475 1 5476
spec 5466 5 5477
spec 5458 108 5478
spec 5444 17 5479
spec 5431 123 5480
mp 169 5481 765
mp 5395 5482 765
mp 5389 5483 765
mp 4357 5415 5484
= 5445 164
imp 5486 80
all 5487
imp 5488 80
* 6 228
+ 5490 123
= 5491 783
+ 55 17
= 5493 783
imp 5494 5410
imp 5492 5495
imp 5489 5496
s 696
+ 5498 1
= 5499 249
imp 5500 80
all 5501
imp 5502 80
+ 5436 228
= 5504 822
+ 4904 108
= 5506 822
imp 5507 200
imp 5505 5508
imp 5503 5509
all 5510
s 783
+ 5512 1
= 5513 226
imp 5514 80
all 5515
imp 5516 80
+ 4921 696
= 5518 1134
imp 5519 5454
imp 5517 5520
all 5521
all 5522
spec 5466 108 5477
spec 5523 5 5524
spec 5511 123 5525
spec 5497 17 5526
mp 5386 5527 765
mp 5389 5528 765
mp 5395 5529 765
mp 5402 5485 5530
mp 5379 765 5531
+ 5387 5
= 5388 5533
= 2798 42
imp 5535 5379
= 2449 13
imp 5537 4534
all 5538
spec 46 108 765
spec 5539 5 5540
spec 5536 5387 5541
= 5491 1
= 783 1
= 5421 5493
refl 123
law 5546
subst 1069 123 17 5531 5547
refl 5394
law 5549
subst 5545 17 123 5548 5550
= 1 5421
subst 5552 5394 696 765 5550
subst 5544 5394 5533 5551 5553
subst 5543 696 5533 5554 765
mp 5534 5542 5555
mp 271 5532 5556
intro 5557
intro 5558
mp 5395 765 765
intro 5560
intro 5561
mp 5397 765 5562
intro 5563
dne 5564
mp 5395 5559 5565
intro 5566
mp 169 765 765
intro 5568
intro 5569
mp 5397 765 5570
intro 5571
dne 5572
mp 169 5567 5573
intro 5574
+ 2337 17
= 5576 783
imp 5577 80
imp 2890 5578
imp 5579 80
subst 5580 228 189 765 765
mp 5398 5575 5581
intro 5582
mp 5389 765 765
intro 5584
intro 5585
mp 5391 765 5586
intro 5587
dne 5588
mp 5389 5583 5589
intro 5590
mp 5386 765 765
intro 5592
intro 5593
mp 5391 765 5594
intro 5595
dne 5596
mp 5386 5591 5597
intro 5598
= 5445 5
imp 5600 80
all 5601
imp 5602 80
+ 3535 123
= 5604 783
imp 5605 80
imp 5603 5606
imp 5607 80
subst 5608 228 189 765 765
mp 5392 5599 5609
mp 5382 765 5610
intro 5611
gen 5612
mp 5359 5378 5613
intro 5614
dne 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
gen 5621
gen 5622
gen 5623
mp 283 5356 5624
intro 5625
* 229 17
+ 5627 123
s 5628
+ 5629 1
= 5630 5628
imp 5631 80
all 5632
imp 5633 80
spec 177 235 765
* 229 5
+ 5636 108
+ 5637 1
= 5638 5628
imp 5639 80
all 5640
imp 5641 80
= 5630 5637
imp 5643 80
all 5644
imp 5645 80
* 5498 108
+ 5647 228
s 5648
+ 5649 1
* 5498 17
+ 5651 123
= 5650 5652
imp 5653 80
all 5654
imp 5655 80
+ 5652 1
= 5657 5
imp 5658 80
all 5659
imp 5660 80
= 5650 5
imp 5662 80
all 5663
imp 5664 80
imp 5661 5665
imp 5656 5666
* 5512 123
+ 5668 696
s 5669
+ 5670 1
= 5671 17
imp 5672 80
all 5673
imp 5674 80
= 5671 5
imp 5676 80
all 5677
imp 5678 80
imp 104 5679
imp 5675 5680
all 5681
s 235
spec 121 5683 765
spec 5682 238 5684
spec 5667 235 5685
+ 5627 229
+ 5687 1
= 5688 5637
imp 5689 80
all 5690
imp 5691 80
= 5630 5687
imp 5693 80
all 5694
imp 5695 80
+ 5647 5498
= 5650 5697
imp 5698 80
all 5699
imp 5700 80
+ 5697 1
= 5702 5
imp 5703 80
all 5704
imp 5705 80
imp 5706 5665
imp 5701 5707
spec 5682 5169 5684
spec 5708 238 5709
+ 5627 226
+ 5711 1
= 5712 5687
imp 5713 80
all 5714
imp 5715 80
= 5630 5711
imp 5717 80
all 5718
imp 5719 80
+ 5647 229
= 5650 5721
imp 5722 80
all 5723
imp 5724 80
+ 5721 1
= 5726 5
imp 5727 80
all 5728
imp 5729 80
imp 5730 5665
imp 5725 5731
+ 234 249
spec 5682 5733 5684
spec 5732 5169 5734
= 5683 5733
= 5629 1
imp 5737 5665
spec 106 5683 765
spec 5738 5733 5739
= 1 5711
addS 234 108
law 5742
refl 5733
law 5744
subst 5741 5733 5683 5743 5745
mp 5736 5740 5746
mp 5720 5735 5747
+ 5627 1
= 5749 5627
imp 5750 80
all 5751
imp 5752 80
+ 5647 1
= 5754 5647
imp 5755 80
all 5756
imp 5757 80
+ 5647 5
= 5726 5759
imp 5760 80
all 5761
imp 5762 80
imp 5603 5763
imp 5758 5764
+ 5668 1
= 5766 5668
imp 5767 80
all 5768
imp 5769 80
+ 5668 17
+ 5771 1
+ 5668 5
= 5772 5773
imp 5774 80
all 5775
imp 5776 80
imp 104 5777
imp 5770 5778
all 5779
s 822
* 5781 228
+ 5782 1
= 5783 108
imp 5784 80
all 5785
imp 5786 80
+ 5782 17
+ 5788 1
= 5789 131
imp 5790 80
all 5791
imp 5792 80
imp 104 5793
imp 5787 5794
all 5795
all 5796
spec 140 234 765
spec 5797 234 5798
spec 5780 249 5799
spec 5765 226 5800
spec 88 234 765
mp 5753 5801 5802
mp 233 5803 765
mp 5716 5748 5804
mp 5696 5710 5805
+ 5636 1
= 5807 5637
imp 5808 80
all 5809
imp 5810 80
= 5688 5636
imp 5812 80
all 5813
imp 5814 80
= 5702 5651
imp 5816 80
all 5817
imp 5818 80
+ 5651 1
= 5820 5
imp 5821 80
all 5822
imp 5823 80
imp 5824 5706
imp 5819 5825
+ 5668 5512
+ 5827 1
= 5828 17
imp 5829 80
all 5830
imp 5831 80
= 5828 5
imp 5833 80
all 5834
imp 5835 80
imp 104 5836
imp 5832 5837
all 5838
spec 121 5169 765
spec 5839 237 5840
spec 5826 238 5841
* 229 164
+ 5843 1
= 5844 5636
imp 5845 80
all 5846
imp 5847 80
= 5688 5843
imp 5849 80
all 5850
imp 5851 80
* 5498 249
= 5702 5853
imp 5854 80
all 5855
imp 5856 80
+ 5853 1
= 5858 5
imp 5859 80
all 5860
imp 5861 80
imp 5862 5706
imp 5857 5863
spec 5839 5165 5840
spec 5864 237 5865
= 5169 5165
= 5687 1
imp 5868 5706
spec 106 5169 765
spec 5869 5165 5870
= 1 5843
mulS 226 5
law 5873
refl 5165
law 5875
subst 5872 5165 5169 5874 5876
mp 5867 5871 5877
mp 5852 5866 5878
= 5445 229
imp 5880 80
all 5881
imp 5882 80
= 5499 5498
imp 5884 80
all 5885
imp 5886 80
* 5498 5
= 5858 5888
imp 5889 80
all 5890
imp 5891 80
imp 2890 5892
imp 5887 5893
= 5513 5512
imp 5895 80
all 5896
imp 5897 80
* 5512 17
+ 5899 1
* 5512 5
= 5900 5901
imp 5902 80
all 5903
imp 5904 80
imp 104 5905
imp 5898 5906
all 5907
+ 5781 1
= 5909 108
imp 5910 80
all 5911
imp 5912 80
* 5781 17
+ 5914 1
= 5915 144
imp 5916 80
all 5917
imp 5918 80
imp 104 5919
imp 5913 5920
all 5921
all 5922
spec 153 226 765
spec 5923 226 5924
spec 5908 6 5925
spec 5894 1 5926
spec 88 226 765
mp 5883 5927 5928
mp 182 5929 765
mp 5848 5879 5930
mp 5815 5842 5931
= 238 238
spec 5809 17 765
refl 238
law 5935
mp 5933 5934 5936
intro 5937
mp 5811 5932 5938
mp 5692 5806 5939
mp 5646 5686 5940
= 238 235
= 5637 1
imp 5943 5661
spec 106 238 765
spec 5944 235 5945
= 1 5628
refl 235
law 5948
subst 5947 235 228 765 5949
subst 5943 228 235 5950 765
mp 5942 5946 5951
mp 5642 5941 5952
mp 5634 5635 5953
intro 5954
imp 200 80
spec 224 1 765
spec 223 5 5957
mp 5956 5958 765
mp 182 5955 5959
intro 5960
dne 5961
intro 5962
intro 5963
intro 5964
gen 5965
gen 5966
gen 5967
gen 5968
gen 5969
gen 5970
mp 248 5626 5971
intro 5972
imp 1991 80
spec 206 1 765
spec 205 5 5975
mp 200 5976 4129
spec 4327 1 4328
subst 1991 1 5 765 2000
mp 100 5978 5979
mp 104 765 5980
intro 5981
mp 5974 5977 5982
intro 5983
gen 5984
gen 5985
mp 225 5973 5986
intro 5987
spec 194 1 765
mp 188 5989 4741
intro 5990
gen 5991
mp 218 5988 5992
intro 5993
spec 2903 1 2904
spec 2965 5 5995
imp 273 2890
imp 117 5997
spec 206 5 765
spec 5998 1 5999
mp 104 6000 765
mp 183 6001 765
mp 182 5996 6002
mp 200 6003 765
mp 2990 2991 6004
intro 6005
dne 6006
intro 6007
intro 6008
gen 6009
gen 6010
mp 211 5994 6011
intro 6012
mp 188 5989 765
= 227 108
imp 6015 80
all 6016
imp 6017 80
spec 6016 1 765
+ 226 5
= 6020 1
= 1 129
refl 131
law 6023
subst 6022 131 17 765 6024
subst 399 17 131 6025 3910
= 6020 124
+ 51 2505
+ 108 189
+ 123 6
= 1 6030
= 6030 1
+ 108 212
+ 51 5
+ 123 6034
= 6035 1
+ 51 109
+ 51 3124
= 6038 212
spec 2799 1 2800
refl 6037
law 6041
subst 6039 109 2505 6040 6042
+ 123 212
+ 51 124
= 6044 6045
+ 228 8
+ 5 2448
= 6047 6048
all 6049
spec 34 108 765
spec 6050 51 6051
spec 6046 1 6052
subst 6036 6037 6028 6043 6053
= 6030 124
= 6 1
+ 1 51
spec 15 1 765
spec 14 51 6058
+ 5 51
= 1 6060
= 6060 1
+ 1 0
s 6063
s 3373
= 6065 189
add0 1
law 6067
refl 6064
law 6069
subst 6066 6063 1 6068 6070
addS 1 0
law 6072
subst 6062 6064 189 6071 6073
refl 6057
law 6075
subst 6061 6057 189 6074 6076
subst 6056 6057 212 6059 6077
refl 6029
law 6079
subst 6055 189 212 6078 6080
subst 6032 6033 6028 6054 6081
subst 6031 6029 6028 6082 6080
+ 51 108
+ 6084 1
+ 51 123
+ 6086 5
= 6087 1
+ 6086 1
= 6089 6045
+ 6034 1
+ 51 8
= 6091 6092
all 6093
spec 23 51 765
spec 6094 108 6095
spec 6090 1 6096
subst 6088 6037 6028 6043 6097
= 6020 13
= 226 1
+ 108 51
spec 2799 51 2800
+ 123 51
= 1 6103
= 6103 1
s 2134
s 3408
= 6107 189
refl 6106
law 6109
subst 6108 2134 108 2136 6110
addS 108 0
law 6112
subst 6105 6106 249 6111 6113
refl 6101
law 6115
subst 6104 6101 249 6114 6116
subst 6100 6101 6084 6102 6117
refl 250
law 6119
subst 6099 249 6084 6118 6120
subst 6021 6085 6028 6098 6121
subst 6021 6028 6029 6083 6122
subst 6027 189 5 4899 6123
subst 6021 131 17 6026 6124
mp 2960 6019 6125
intro 6126
mp 6018 765 6127
intro 6128
gen 6129
mp 192 6014 6130
intro 6131
dne 6132
mp 2963 765 6133
intro 6134
= 108 109
subst 6136 0 1 3254 3260
subst 3246 25 5 765 6137
mp 37 765 6138
intro 6139
dne 6140
mp 2963 765 6141
intro 6142
mp 188 6135 6143
intro 6144
dne 6145
mp 2963 765 6146
intro 6147
gen 6148
mp 103 765 6149
intro 6150
dne 6151
intro 6152
intro 6153
gen 6154
gen 6155
mp 207 6013 6156
intro 6157
imp 182 80
= 8 164
imp 6160 80
all 6161
imp 6162 80
imp 6159 6163
all 6164
imp 202 6165
all 6166
imp 93 80
imp 6168 468
all 6169
ind 202
mp 93 765 4231
intro 6172
dne 6173
intro 6174
gen 6175
mp 6170 6171 6176
= 25 249
imp 6178 80
all 6179
imp 6180 80
= 8 226
imp 6182 80
all 6183
imp 6184 80
spec 171 1 765
spec 170 17 6186
imp 2886 80
imp 6188 5428
spec 6189 1 765
imp 2886 5386
spec 171 17 765
spec 6191 1 6192
mp 117 6193 765
subst 2900 189 5 4899 6194
mp 2963 765 6195
intro 6196
mp 3026 6190 6197
mp 2851 6187 6198
subst 6185 189 5 4899 6199
mp 6181 765 6200
intro 6201
gen 6202
mp 192 6014 6203
intro 6204
dne 6205
mp 6163 765 6206
intro 6207
= 8 249
imp 6209 80
all 6210
imp 6211 80
spec 93 6 765
subst 6212 0 1 3254 6213
mp 6163 765 6214
intro 6215
mp 188 6208 6216
intro 6217
dne 6218
intro 6219
gen 6220
intro 6221
gen 6222
mp 6167 6177 6223
mp 203 6158 6224
intro 6225
= 189 0
imp 6227 80
= 6 189
imp 6229 80
all 6230
imp 6231 80
imp 6228 6232
imp 194 6233
all 6234
imp 4846 80
= 0 189
imp 6237 80
all 6238
imp 6239 80
imp 6236 6240
ind 194
mp 4846 765 1962
intro 6243
dne 6244
intro 6245
mp 6241 6242 6246
= 189 189
spec 6230 1 765
refl 189
law 6250
mp 6248 6249 6251
intro 6252
intro 6253
intro 6254
gen 6255
mp 6235 6247 6256
mp 195 6226 6257
intro 6258
mp 182 5996 765
spec 106 1 765
spec 105 5 6261
mp 1991 6262 2104
mp 200 6260 6263
mp 2990 2991 6264
intro 6265
intro 6266
gen 6267
gen 6268
mp 186 6259 6269
intro 6270
nz 1
law 6272
+ 5 189
= 6274 3373
+ 1 6
= 6276 6063
= 6 0
imp 6277 6278
+ 1 164
= 6280 13
= 164 5
imp 6281 6282
all 6283
spec 46 189 765
spec 6284 0 6285
spec 6279 5 6286
+ 17 6
= 6288 1
+ 164 5
= 6290 1
subst 6291 5 3373 3379 765
+ 51 13
= 1 6290
+ 51 17
+ 6295 5
= 6296 1
+ 51 18
= 6298 212
refl 6092
law 6300
subst 6299 8 13 3887 6301
+ 6295 1
+ 51 25
= 6303 6304
spec 6094 5 6095
spec 6305 1 6306
subst 6297 6092 6293 6302 6307
= 6290 13
spec 2346 51 2347
+ 17 51
= 1 6311
= 6311 1
s 2123
= 6314 189
refl 6065
law 6316
subst 6315 3373 5 3376 6317
addS 5 0
law 6319
subst 6313 6065 6 6318 6320
refl 6060
law 6322
subst 6312 6060 6 6321 6323
subst 5108 6060 6034 6310 6324
refl 7
law 6326
subst 6309 6 6034 6325 6327
subst 6291 6091 6293 6308 6328
subst 6294 7 6293 6329 6327
+ 5 212
+ 17 6034
= 6332 1
+ 17 212
= 6334 6304
+ 108 8
+ 5 109
= 6336 6337
all 6338
spec 34 5 765
spec 6339 51 6340
spec 6335 1 6341
subst 6333 6092 6293 6302 6342
= 6288 25
refl 6274
law 6345
subst 6344 189 212 6078 6346
subst 6289 6331 6293 6343 6347
subst 6289 6293 7 6330 6348
subst 6289 7 3373 6292 6349
mp 6275 6287 6350
mp 6227 6273 6351
mp 80 765 6352
intro 6353
gen 6354
mp 175 765 6355
intro 6356
dne 6357
intro 6358
gen 6359
mp 178 6271 6360
intro 6361
spec 5417 1 765
+ 249 5
= 6364 189
subst 418 5 25 3232 2103
= 6364 1
+ 51 42
s 25
s 131
= 1 6370
= 6370 1
+ 42 51
+ 589 51
= 6374 1
+ 1 6295
= 6331 6092
spec 34 1 765
spec 33 51 6378
spec 6377 17 6379
+ 1 6311
+ 5 6101
= 6382 8
spec 2506 51 2507
refl 6381
law 6385
subst 6383 6311 6295 6384 6386
= 2992 6337
spec 23 1 765
spec 22 17 6389
spec 6388 51 6390
subst 6375 6381 6376 6387 6391
subst 6375 6376 6368 6380 6392
s 42
= 1 6374
+ 42 0
s 6396
+ 589 0
s 6398
= 6399 189
add0 42
law 6401
refl 6397
law 6403
subst 6400 6396 42 6402 6404
addS 42 0
law 6406
subst 6375 6397 6394 6405 6407
refl 6373
law 6409
subst 6395 6373 6394 6408 6410
= 6370 189
refl 6369
law 6413
subst 6412 25 42 2508 6414
subst 6372 6394 6373 6411 6415
subst 6372 6373 6368 6393 6416
subst 6371 6369 6368 6417 6414
+ 6084 5
= 6419 1
+ 51 131
= 6421 212
refl 6304
law 6423
subst 6422 25 42 2508 6424
= 6085 6037
spec 6094 17 6095
spec 6426 1 6427
subst 6420 6304 6368 6425 6428
= 6364 13
= 249 1
= 1 6101
= 6101 1
= 6106 189
refl 6314
law 6435
subst 6434 2123 17 2125 6436
addS 17 0
law 6438
subst 6433 6314 164 6437 6439
refl 6311
law 6441
subst 6432 6311 164 6440 6442
subst 6431 6311 6295 6384 6443
refl 165
law 6445
subst 6430 164 6295 6444 6446
subst 6367 6303 6368 6429 6447
subst 6367 6368 6369 6418 6448
subst 6365 25 5 6366 6449
mp 166 6363 6450
intro 6451
mp 5419 765 6452
intro 6453
gen 6454
mp 103 765 6455
intro 6456
dne 6457
intro 6458
gen 6459
gen 6460
mp 172 6362 6461
intro 6462
spec 126 1 765
+ 109 5
= 6465 18
= 3568 109
= 3124 108
imp 6467 6468
= 3136 8
= 3135 5
imp 6470 6471
all 6472
spec 40 109 765
spec 6473 17 6474
spec 6469 5 6475
+ 3124 17
= 6477 1
+ 1 589
+ 129 5
= 1 6480
= 6480 1
+ 504 5
= 6483 1
+ 5 2505
spec 6339 1 6340
spec 32 108 6486
+ 17 3124
= 6488 25
refl 6337
law 6490
subst 6489 109 2505 6040 6491
+ 17 124
= 3001 6493
= 155 6336
all 6495
spec 23 5 765
spec 6496 108 6497
spec 6494 1 6498
subst 6484 6337 6485 6492 6499
subst 6484 6485 6479 6487 6500
= 6480 13
refl 155
law 6503
subst 6502 131 589 2801 6504
subst 6482 2992 6479 6501 6505
subst 6481 155 6479 6506 6504
+ 2505 5
+ 2856 17
= 6509 1
+ 1 131
+ 5 129
= 6512 8
refl 6511
law 6514
subst 6513 131 589 2801 6515
+ 2856 1
= 6517 3551
spec 22 108 6389
spec 6518 5 6519
subst 6510 6511 6479 6516 6520
= 6477 42
refl 6465
law 6523
subst 6522 109 2505 6040 6524
subst 6478 6508 6479 6521 6525
subst 6478 6479 155 6507 6526
subst 6478 155 18 765 6527
mp 6466 6476 6528
mp 110 6464 6529
intro 6530
mp 128 765 6531
intro 6532
gen 6533
mp 158 765 6534
intro 6535
dne 6536
intro 6537
gen 6538
gen 6539
gen 6540
mp 163 6463 6541
intro 6542
= 5274 142
imp 6544 80
all 6545
imp 6546 80
* 696 123
+ 6548 1
= 6549 5273
imp 6550 80
all 6551
imp 6552 80
* 5 108
+ 6554 532
+ 5273 6555
= 6556 142
spec 6551 6555 765
* 17 123
+ 6559 61
+ 6548 6560
= 6561 2337
= 1 3149
refl 3137
law 6564
subst 6563 3137 123 765 6565
subst 1069 123 3137 6566 5547
* 3149 5
+ 6559 6568
+ 6548 6569
* 3149 1
= 6570 6571
= 1 3124
refl 109
law 6574
subst 6573 109 17 765 6575
subst 399 17 109 6576 3910
= 6570 1
* 108 228
+ 6554 6579
+ 3535 6580
+ 61 6581
* 3137 109
* 3149 3124
= 1 6584
= 6584 1
* 2863 2505
+ 17 696
* 6588 2856
= 6589 1
+ 61 6554
+ 3535 6579
+ 6591 6592
* 5 17
+ 6594 6559
* 123 696
+ 3541 6596
+ 6595 6597
= 6598 1
+ 6554 6592
+ 61 6600
+ 6559 6597
+ 6594 6602
+ 6594 1
= 6603 6604
+ 6559 3546
+ 6559 1
+ 3541 6607
= 6606 6608
+ 6579 8
+ 6579 1
+ 5 6611
= 6610 6612
all 6613
spec 34 6554 765
spec 6614 3535 6615
spec 6609 6579 6616
refl 6601
law 6618
subst 6605 6600 6581 6617 6619
+ 6595 1
+ 6594 6607
= 6621 6622
* 17 108
+ 6624 5
+ 6625 1
+ 6624 8
= 6626 6627
all 6628
spec 23 61 765
spec 6629 6554 6630
spec 6623 6592 6631
subst 6599 6601 6582 6620 6632
* 5 2505
* 228 2505
+ 6634 6635
* 17 2856
* 696 2856
+ 6637 6638
= 6639 1
+ 6591 6635
+ 6595 6638
= 6642 6621
= 6638 1
+ 508 5273
+ 697 6548
= 6646 1
+ 3535 5273
+ 3541 6548
= 6649 3546
spec 3578 108 3579
refl 6648
law 6652
subst 6650 5273 6579 6651 6653
+ 1 6548
= 6646 6655
refl 6645
law 6657
subst 6656 508 3535 3580 6658
subst 6647 6648 6592 6654 6659
* 696 8
+ 697 699
= 6661 6662
spec 4180 1 4181
spec 6663 108 6664
subst 6644 6645 6592 6660 6665
refl 6641
law 6667
subst 6643 6635 6592 6666 6668
+ 1 6638
= 6639 6670
= 6637 1
+ 56 6554
+ 66 6559
+ 1 6559
= 6674 6675
= 67 2333
spec 63 5 765
spec 6677 1 6678
refl 6673
law 6680
subst 6676 56 61 6679 6681
* 108 8
+ 144 328
= 6683 6684
all 6685
spec 71 5 765
spec 6686 1 6687
spec 69 108 6688
subst 6672 6673 6591 6682 6689
refl 6636
law 6691
subst 6671 6634 6591 6690 6692
subst 6640 6641 6593 6669 6693
* 6588 1
+ 67 699
= 6695 6696
* 131 1
+ 328 56
= 6698 6699
all 6700
spec 77 5 765
spec 6701 228 6702
spec 6697 2505 6703
subst 6590 6636 6593 6694 6704
subst 6590 6593 6582 6633 6705
* 2863 109
* 6588 3124
= 6708 6695
refl 6707
law 6710
subst 6709 109 2505 6040 6711
* 1 3124
= 6584 6713
spec 2578 5 2579
refl 6583
law 6716
subst 6714 3137 2863 6715 6717
subst 6586 6707 6587 6712 6718
subst 6586 6587 6582 6706 6719
subst 6585 6583 6582 6720 6717
+ 3535 6554
+ 61 6722
+ 6579 6723
+ 3541 6559
+ 6594 6725
+ 6596 6726
= 6727 1
+ 6579 6722
+ 61 6729
+ 6596 6725
+ 6594 6731
= 6732 6604
= 6731 1
+ 6579 6554
+ 3535 6735
+ 6596 6559
+ 3541 6737
= 6738 3546
+ 6596 1
+ 1 6596
= 6740 6741
spec 15 6579 765
spec 6742 6554 6743
refl 6736
law 6745
subst 6739 6735 6580 6744 6746
+ 6596 3546
+ 3541 6740
= 6748 6749
* 228 783
+ 6751 8
+ 6751 1
+ 5 6753
= 6752 6754
all 6755
spec 34 6579 765
spec 6756 3535 6757
spec 6750 6554 6758
subst 6734 6736 6581 6747 6759
refl 6730
law 6761
subst 6733 6729 6581 6760 6762
+ 6596 6604
+ 6594 6740
= 6764 6765
spec 6756 61 6757
spec 6766 6722 6767
subst 6728 6730 6582 6763 6768
* 3137 1
+ 6554 6770
+ 6579 6771
+ 6596 6569
= 6773 6740
= 6569 1
+ 61 3535
+ 6554 6776
+ 6594 3541
+ 6559 6778
= 6779 1
+ 6554 3535
+ 61 6781
+ 6559 3541
+ 6594 6783
= 6784 6604
= 6607 6675
spec 15 6554 765
spec 6786 3535 6787
refl 6782
law 6789
subst 6785 6781 6722 6788 6790
+ 6559 6604
= 6792 6622
spec 6614 61 6615
spec 6793 3535 6794
subst 6780 6782 6723 6791 6795
= 6569 6607
= 6568 1
* 2863 1
* 6588 5
= 6800 1
+ 56 508
+ 66 697
= 6803 1
+ 61 508
+ 6594 697
= 6806 6604
refl 6805
law 6808
subst 6807 508 3535 3580 6809
= 6803 4149
refl 6802
law 6812
subst 6811 56 61 6679 6813
subst 6804 6805 6776 6810 6814
spec 6697 1 6703
subst 6801 6802 6776 6815 6816
= 6568 61
refl 6770
law 6819
subst 6818 3137 2863 6715 6820
subst 6798 6799 6776 6817 6821
refl 6771
law 6823
subst 6797 6770 6776 6822 6824
subst 6775 6777 6723 6796 6825
refl 6772
law 6827
subst 6774 6771 6723 6826 6828
+ 1 6569
= 6570 6830
+ 5273 6771
refl 6832
law 6833
subst 6831 5273 6579 6651 6834
subst 6578 6772 6724 6829 6835
subst 6578 6724 6582 6769 6836
subst 6578 6582 6583 6721 6837
subst 6572 109 17 6577 6838
subst 6562 3137 123 6567 6839
mp 6557 6558 6840
intro 6841
mp 6553 765 6842
intro 6843
gen 6844
mp 112 765 6845
intro 6846
dne 6847
mp 6547 765 6848
intro 6849
gen 6850
mp 127 765 6851
intro 6852
dne 6853
intro 6854
intro 6855
gen 6856
gen 6857
gen 6858
gen 6859
mp 154 6543 6860
intro 6861
+ 228 108
+ 6863 1
= 6864 129
imp 6865 80
all 6866
imp 6867 80
+ 696 123
+ 6869 1
= 6870 6863
imp 6871 80
all 6872
imp 6873 80
+ 6863 8
= 6875 129
spec 6872 8 765
+ 6869 18
= 6878 2505
= 6878 3150
= 6878 1
+ 5 3500
+ 1 6882
+ 3137 109
+ 3149 3124
= 1 6885
= 6885 1
+ 2863 2505
+ 6588 2856
= 6889 1
+ 1 3500
+ 5 6891
spec 32 3500 6486
+ 228 2505
+ 5 6894
+ 696 2856
+ 17 6896
= 6897 25
= 6896 1
+ 1 6863
+ 5 6869
= 6901 8
spec 2578 108 2579
refl 6900
law 6904
subst 6902 6863 3500 6903 6905
+ 783 8
+ 5 2708
= 6907 6908
all 6909
spec 34 228 765
spec 6910 1 6911
spec 2462 108 6912
subst 6899 6900 6891 6906 6913
refl 6895
law 6915
subst 6898 6894 6891 6914 6916
+ 6588 1
+ 17 2460
= 6918 6919
spec 6496 228 6497
spec 6920 2505 6921
subst 6890 6895 6892 6917 6922
subst 6890 6892 6883 6893 6923
+ 2863 109
+ 6588 3124
= 6926 6918
refl 6925
law 6928
subst 6927 109 2505 6040 6929
+ 1 3124
= 6885 6931
refl 6884
law 6933
subst 6932 3137 2863 6715 6934
subst 6887 6925 6888 6930 6935
subst 6887 6888 6883 6924 6936
subst 6886 6884 6883 6937 6934
+ 3500 13
+ 3510 2959
= 6940 1
+ 1 2863
+ 108 6942
+ 5 6588
+ 123 6944
= 6945 1
+ 108 2863
+ 1 6947
+ 123 6588
+ 5 6949
= 6950 8
+ 123 25
= 6952 6493
spec 6050 5 6051
spec 6953 228 6954
refl 6948
law 6956
subst 6951 6947 6882 6955 6957
spec 6050 1 6051
spec 3552 2863 6959
subst 6946 6948 6883 6958 6960
+ 228 13
+ 108 6962
+ 696 2959
+ 123 6964
= 6965 124
= 6964 1
+ 1 3137
+ 5 3149
= 6969 8
refl 6968
law 6971
subst 6970 3137 2863 6715 6972
spec 2462 5 6912
subst 6967 6968 6942 6973 6974
refl 6963
law 6976
subst 6966 6962 6942 6975 6977
+ 3510 1
+ 123 2460
= 6979 6980
= 3935 6047
all 6982
spec 23 108 765
spec 6983 228 6984
spec 6981 13 6985
subst 6941 6963 6943 6978 6986
subst 6941 6943 6883 6961 6987
+ 3500 8
+ 3510 18
= 6990 6979
refl 6989
law 6992
subst 6991 8 13 3887 6993
+ 1 18
= 6878 6995
refl 6875
law 6997
subst 6996 6863 3500 6903 6998
subst 6881 6989 6939 6994 6999
subst 6881 6939 6883 6988 7000
subst 6881 6883 6884 6938 7001
subst 6880 109 17 6577 7002
subst 6879 3137 123 6567 7003
mp 6876 6877 7004
intro 7005
mp 6874 765 7006
intro 7007
gen 7008
mp 112 765 7009
intro 7010
dne 7011
mp 6868 765 7012
intro 7013
gen 7014
mp 127 765 7015
intro 7016
dne 7017
intro 7018
intro 7019
gen 7020
gen 7021
gen 7022
gen 7023
mp 141 6862 7024
intro 7025
= 3550 17
spec 4355 8 765
+ 228 18
= 7029 1
= 7029 13
= 1 3135
refl 3124
law 7033
subst 7032 3124 108 765 7034
refl 108
law 7036
subst 1053 108 3124 7035 7037
+ 1 2856
+ 3135 5
= 1 7040
= 7040 1
+ 3013 5
= 7043 1
+ 5 2798
spec 32 123 6486
+ 17 3137
= 7047 25
spec 2450 1 2451
refl 3551
law 7050
subst 7048 124 2798 7049 7051
+ 17 2448
= 3014 7053
spec 6496 123 6497
spec 7054 1 7055
subst 7044 3551 7045 7052 7056
subst 7044 7045 7039 7046 7057
= 7040 13
spec 2450 5 2451
refl 3568
law 7061
subst 7059 3124 2856 7060 7062
subst 7042 6517 7039 7058 7063
subst 7041 3568 7039 7064 7062
+ 123 13
+ 228 2959
= 7067 1
+ 5 3135
= 7069 8
refl 6931
law 7071
subst 7070 3124 2856 7060 7072
spec 2463 1 2464
spec 6049 5 7074
subst 7068 6931 7039 7073 7075
= 7029 2448
refl 3550
law 7078
subst 7077 8 13 3887 7079
subst 7030 7066 7039 7076 7080
subst 7030 7039 3568 7065 7081
subst 7031 3124 108 7038 7082
subst 7030 109 17 6577 7083
mp 7027 7028 7084
intro 7085
mp 4357 765 7086
intro 7087
gen 7088
mp 112 765 7089
intro 7090
dne 7091
mp 3056 765 7092
intro 7093
gen 7094
mp 112 765 7095
intro 7096
dne 7097
intro 7098
intro 7099
gen 7100
gen 7101
gen 7102
mp 122 7026 7103
intro 7104
= 3373 1
spec 102 0 765
= 2123 1
subst 7108 5 1 765 3376
mp 7106 7107 7109
intro 7110
intro 7111
gen 7112
gen 7113
mp 107 7105 7114
intro 7115
= 6057 189
spec 96 51 765
= 1 6
subst 7119 189 212 6078 6251
subst 6062 212 189 7120 6059
mp 7117 7118 7121
intro 7122
gen 7123
mp 99 7116 7124
intro 7125
spec 91 1 765
mp 3 7127 4445
intro 7128
gen 7129
mp 94 7126 7130
intro 7131
= 6063 1
spec 86 0 765
mp 7133 7134 6068
intro 7135
gen 7136
mp 89 7132 7137
intro 7138
* 1 0
= 7140 0
spec 81 0 765
mul0 1
law 7143
mp 7141 7142 7144
intro 7145
gen 7146
mp 84 7139 7147
intro 7148
* 562 5
= 7150 1
* 1 18
* 5 562
= 7153 1
+ 2333 61
+ 6554 6594
= 7156 1
+ 67 61
+ 144 6594
= 7159 309
spec 63 1 765
spec 62 5 7161
refl 7158
law 7163
subst 7160 61 56 7162 7164
+ 1 6594
= 7156 7166
spec 62 17 7161
refl 7155
law 7169
subst 7167 2333 67 7168 7170
subst 7157 7158 74 7165 7171
* 5 109
+ 6554 56
= 7173 7174
spec 71 1 765
spec 70 17 7176
spec 7175 5 7177
subst 7154 7155 74 7172 7178
* 562 1
* 1 562
= 7180 7181
spec 63 18 765
spec 7182 1 7183
subst 7151 7152 74 7179 7184
gen 7185
gen 7186
gen 7187
mp 78 7149 7188
intro 7189
* 17 6274
* 17 189
+ 66 7192
= 7191 7193
imp 69 7194
all 7195
* 5 6063
+ 56 4848
= 7197 7198
ind 69
* 17 3373
= 7201 1
= 66 1
+ 56 0
+ 66 0
= 7205 366
= 1 2213
mul0 5
law 7208
refl 4848
law 7210
subst 7207 4848 0 7209 7211
refl 7204
law 7213
subst 7206 0 4848 7212 7214
= 1 7205
add0 56
law 7217
subst 7216 7204 56 7218 7214
subst 7203 7204 7198 7215 7219
= 7201 67
refl 7197
law 7222
subst 7221 6063 1 6068 7223
subst 7202 56 7198 7220 7224
mp 7199 7200 7225
* 108 6288
= 7227 1
* 17 9
s 18
* 108 7230
= 7231 1
+ 65 17
* 108 18
+ 7234 108
= 7235 1
+ 68 17
+ 295 144
+ 7238 108
= 7239 1
+ 67 17
+ 66 7241
+ 144 108
+ 295 7243
= 7244 296
* 108 6
= 1 7246
mulS 17 1
law 7248
refl 7192
law 7250
subst 7247 7192 7241 7249 7251
refl 7242
law 7253
subst 7245 7241 7192 7252 7254
+ 7238 1
+ 295 309
= 7256 7257
+ 4501 1
+ 255 8
= 7259 7260
all 7261
spec 23 66 765
spec 7262 67 7263
spec 7258 17 7264
subst 7240 7242 7193 7255 7265
= 7235 2505
refl 7233
law 7268
subst 7267 65 68 765 7269
subst 7236 7237 7193 7266 7270
mulS 17 8
law 7272
subst 7232 7233 7193 7271 7273
= 7227 328
addS 5 1
law 7276
refl 7191
law 7278
subst 7275 6274 9 7277 7279
subst 7228 7229 7193 7274 7280
intro 7281
gen 7282
mp 7196 7226 7283
gen 7284
gen 7285
mp 72 7190 7286
intro 7287
* 5 189
* 189 5
= 7289 7290
imp 62 7291
all 7292
= 7140 48
ind 62
= 4848 1
= 1 643
refl 48
law 7298
subst 7297 48 0 2127 7299
subst 7296 0 48 7300 7144
mp 7294 7295 7301
* 17 6
= 7303 1
+ 56 5
+ 66 17
= 7306 1
+ 61 5
* 6 17
= 1 7309
spec 59 1 765
spec 58 5 7311
refl 7290
law 7313
subst 7310 7290 7308 7312 7314
= 7306 42
refl 7305
law 7317
subst 7316 56 61 765 7318
subst 7307 7308 7290 7315 7319
mulS 5 1
law 7321
subst 7304 7305 7290 7320 7322
intro 7323
gen 7324
mp 7293 7302 7325
gen 7326
mp 64 7288 7327
intro 7328
* 6 189
+ 7289 189
= 7330 7331
imp 58 7332
all 7333
+ 7140 0
= 5039 7335
ind 58
= 5043 1
+ 4848 0
= 1 7339
add0 7140
law 7341
refl 7335
law 7343
subst 7340 7335 7140 7342 7344
= 1 4848
refl 7140
law 7347
subst 7346 7140 0 7144 7348
subst 1953 7140 7335 7345 7349
subst 7338 0 7335 7350 5047
mp 7336 7337 7351
* 164 6
= 7353 1
+ 5436 164
= 7355 1
+ 57 6
+ 66 5
+ 7358 164
= 7359 1
+ 57 5
s 7361
+ 7358 17
s 7363
= 7364 1
+ 7305 1
s 7366
+ 7306 5
s 7368
= 7369 1
+ 7305 189
+ 7306 6
= 7372 6276
= 1 7303
refl 7289
law 7375
subst 7374 7289 7305 7322 7376
refl 7371
law 7378
subst 7373 7305 7289 7377 7379
= 1 7372
addS 7305 1
law 7382
subst 7381 7371 7367 7383 7379
subst 7370 7371 7331 7380 7384
= 7364 189
+ 7358 1
+ 366 5
= 7387 7388
+ 4436 1
+ 296 5
= 7390 7391
all 7392
spec 29 56 765
spec 7393 1 7394
spec 7389 5 7395
refl 7362
law 7397
subst 7386 7361 7366 7396 7398
subst 7365 7367 7331 7385 7399
addS 57 5
law 7401
subst 7360 7362 7331 7400 7402
= 7355 6280
subst 7404 55 57 765 5184
subst 7356 7357 7331 7403 7405
mulS 6 1
law 7407
subst 7354 5182 7331 7406 7408
intro 7409
gen 7410
mp 7334 7352 7411
gen 7412
mp 60 7329 7413
intro 7414
= 4323 1
+ 7140 1
+ 4848 5
= 7418 1
= 7418 13
refl 7417
law 7421
subst 7420 7140 0 7144 7422
subst 7419 2 1 4445 7423
mulS 1 0
law 7425
subst 7416 7417 1 7424 7426
gen 7427
mp 54 7415 7428
intro 7429
* 0 189
= 7431 0
imp 49 7432
all 7433
* 0 0
= 7435 0
ind 49
mul0 0
law 7438
mp 7436 7437 7439
* 0 6
= 7441 1
+ 48 0
+ 643 0
= 7444 1
add0 48
law 7446
subst 7445 48 0 765 7447
mulS 0 1
law 7449
subst 7442 7443 0 7448 7450
intro 7451
gen 7452
mp 7434 7440 7453
mp 50 7430 7454
intro 7455
= 109 25
imp 7457 1052
= 124 8
imp 7459 4515
all 7460
spec 40 17 765
spec 7461 5 7462
spec 7458 1 7463
= 589 1
spec 14 5 6058
subst 7465 13 8 7466 765
subst 3239 42 8 7467 2508
mp 36 7464 7468
intro 7469
gen 7470
gen 7471
gen 7472
mp 47 7456 7473
intro 7474
+ 17 189
= 7476 6274
imp 7477 37
imp 38 7478
all 7479
= 3373 6063
imp 7481 100
ind 38
subst 7108 6063 1 6068 765
subst 272 3373 1 7484 3379
intro 7485
mp 7482 7483 7486
= 6369 9
inj 25 8
law 7489
+ 108 6
= 7491 1
subst 7492 6274 9 7277 765
= 1 7491
addS 17 1
law 7495
refl 7476
law 7497
subst 7494 7476 6369 7496 7498
subst 6372 7476 9 7493 7499
mp 7488 7490 7500
mp 36 765 7501
intro 7502
intro 7503
gen 7504
mp 7480 7487 7505
gen 7506
gen 7507
mp 41 7475 7508
intro 7509
+ 108 18
= 7511 1
+ 562 5
= 7513 1
+ 2959 1
+ 17 109
= 579 7516
spec 6496 17 6497
spec 7517 1 7518
= 7513 13
refl 19
law 7521
subst 7520 18 2959 2973 7522
subst 7514 7515 31 7519 7523
= 1 7513
+ 562 1
+ 108 25
= 7526 7527
spec 3570 5 3571
spec 7528 1 7529
subst 7525 19 20 7530 7522
subst 7512 19 31 7524 7531
gen 7532
gen 7533
gen 7534
mp 35 7510 7535
intro 7536
+ 17 13
+ 131 17
= 1 7539
spec 3570 1 3571
spec 6495 5 7541
refl 26
law 7543
subst 7540 26 7538 7542 7544
= 7511 109
refl 20
law 7547
subst 7546 8 13 3887 7548
subst 7512 7538 26 7545 7549
subst 7514 20 26 7550 7530
gen 7551
gen 7552
gen 7553
mp 30 7537 7554
intro 7555
+ 18 189
+ 17 6274
= 7557 7558
imp 21 7559
all 7560
+ 8 0
+ 5 6063
= 7562 7563
ind 21
+ 18 0
= 7566 1
= 18 25
= 1 3373
refl 6063
law 7570
subst 7569 6063 1 6068 7571
subst 7568 1 6063 7572 3381
add0 8
law 7574
subst 7567 8 7563 7573 7575
mp 7564 7565 7576
+ 562 6
= 7578 1
s 19
s 7513
= 7581 1
s 20
s 7511
= 7584 1
+ 17 9
+ 108 7230
= 7587 109
= 1 6288
subst 7589 6274 9 7277 6346
refl 7586
law 7591
subst 7588 9 6274 7590 7592
= 1 7587
addS 17 8
law 7595
subst 7594 7586 7583 7596 7592
subst 7585 7586 7558 7593 7597
= 7581 189
refl 7580
law 7600
subst 7599 19 20 765 7601
subst 7582 7583 7558 7598 7602
addS 18 1
law 7604
subst 7579 7580 7558 7603 7605
intro 7606
gen 7607
mp 7561 7577 7608
gen 7609
gen 7610
mp 24 7556 7611
intro 7612
+ 189 5
= 6274 7614
imp 14 7615
all 7616
= 6063 2
ind 14
= 1 3925
refl 2
law 7621
subst 7620 2 1 4445 7622
subst 7106 1 2 7623 6068
mp 7618 7619 7624
= 7230 1
s 13
+ 6 17
= 1 7628
spec 11 1 765
spec 10 5 7630
refl 7614
law 7632
subst 7629 7614 7627 7631 7633
= 7230 189
refl 9
law 7636
subst 7635 8 13 765 7637
subst 7626 7627 7614 7634 7638
subst 6289 9 7614 7639 7277
intro 7640
gen 7641
mp 7617 7625 7642
gen 7643
mp 16 7613 7644
intro 7645
+ 6 189
s 6274
= 7647 7648
imp 10 7649
all 7650
+ 189 0
= 7652 6064
ind 10
+ 6 0
= 7655 1
subst 6229 1 6063 7572 6251
add0 189
law 7658
subst 7656 189 6064 7657 7659
mp 7653 7654 7660
+ 164 6
= 7662 1
s 7
s 6290
= 7665 1
s 9
s 7230
= 7668 189
refl 7667
law 7670
subst 7669 9 6274 7590 7671
= 7665 189
refl 7664
law 7674
subst 7673 7 9 765 7675
subst 7666 7667 7648 7672 7676
addS 6 1
law 7678
subst 7663 7664 7648 7677 7679
intro 7680
gen 7681
mp 7651 7661 7682
gen 7683
mp 12 7646 7684
intro 7685
+ 0 189
= 7687 189
imp 3 7688
all 7689
+ 0 0
= 7691 0
ind 3
add0 0
law 7694
mp 7692 7693 7695
+ 0 6
= 7697 1
s 2
s 3925
= 7700 189
refl 7699
law 7702
subst 7701 2 1 765 7703
addS 0 1
law 7705
subst 7698 7699 189 7704 7706
intro 7707
gen 7708
mp 7690 7696 7709
mp 4 7686 7710"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = n2) → (((∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = n2) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = n1))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n2))))) → (n3 = n4))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))))) ∧ (((∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = n1))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n2))))) → (n3 = n4))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) → (n1 = n2)))))) :=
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
