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
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n9
= 24 103
imp 104 9
all 105
imp 106 9
imp 107 68
all 108
all 109
s 25
* 111 5
s 112
= 73 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 39
= 13 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 110 127
imp 128 9
imp 129 9
imp 22 130
imp 131 9
imp 132 9
all 133
imp 134 9
imp 135 9
all 136
imp 137 9
+ 1 3
v n6
+ 25 140
= 139 141
imp 142 9
all 143
imp 144 9
+ 140 74
= 139 146
imp 145 147
+ 141 3
= 149 1
imp 150 9
all 151
imp 152 9
= 3 0
imp 153 154
imp 155 9
imp 148 156
imp 157 9
= 31 140
imp 159 9
all 160
imp 161 9
= 5 0
imp 162 163
+ 140 3
= 165 5
imp 166 9
all 167
imp 168 9
+ 103 32
= 170 39
+ 75 3
= 172 113
imp 173 9
all 174
imp 175 9
+ 118 74
= 13 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 176 182
imp 183 9
imp 184 9
imp 110 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
v n14
= 24 197
imp 198 9
all 199
imp 200 9
imp 201 68
all 202
all 203
v n12
s 205
* 206 5
s 207
= 73 208
imp 209 9
all 210
imp 211 9
* 3 208
+ 213 39
= 13 214
imp 215 9
all 216
imp 217 9
imp 218 9
imp 212 219
imp 220 9
imp 221 9
imp 204 222
imp 223 9
imp 224 9
imp 22 225
imp 226 9
imp 227 9
all 228
imp 229 9
imp 230 9
all 231
imp 232 9
v n8
= 24 234
imp 235 9
all 236
imp 237 9
imp 238 68
all 239
all 240
s 32
+ 242 3
s 140
* 244 5
s 245
= 243 246
imp 247 9
all 248
imp 249 9
* 3 246
+ 251 32
= 13 252
imp 253 9
all 254
imp 255 9
imp 256 9
imp 250 257
imp 258 9
imp 259 9
imp 241 260
imp 261 9
imp 262 9
imp 22 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 9
all 269
imp 270 9
* 5 3
* 272 74
= 273 13
imp 274 9
imp 271 275
imp 276 9
imp 277 9
imp 233 278
imp 279 9
imp 280 9
imp 196 281
imp 282 9
imp 283 9
imp 171 284
imp 285 9
imp 286 9
all 287
imp 288 9
imp 289 9
all 290
imp 291 9
imp 292 9
all 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 169 298
imp 299 9
imp 164 300
imp 301 9
imp 302 9
imp 158 303
imp 304 9
imp 305 9
all 306
imp 307 9
= 13 272
imp 309 9
imp 308 310
imp 311 9
imp 312 9
imp 138 313
imp 314 9
imp 315 9
all 316
imp 317 9
imp 318 9
all 319
imp 320 9
* 13 3
= 322 5
imp 323 9
all 324
imp 325 9
imp 321 326
imp 102 327
all 328
all 329
all 330
all 331"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 25 112
imp 231 89
all 232
imp 233 89
imp 234 201
imp 117 191
imp 236 89
imp 235 237
imp 238 89
imp 239 89
all 240
imp 241 89
all 242
all 243
= 0 0
imp 186 245
+ 127 112
v n5
= 247 248
s 51
+ 250 1
* 51 5
s 252
= 251 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 51
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n10
= 169 267
imp 268 89
all 269
imp 270 89
* 168 112
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 168 5
s 287
+ 288 1
s 168
* 290 112
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 127 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
all 307
all 308
s 248
+ 310 1
v n8
s 312
* 313 5
s 314
= 311 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 248
= 17 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
imp 328 89
imp 309 329
imp 330 89
imp 331 89
imp 266 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
v n9
= 169 341
imp 342 89
all 343
imp 344 89
imp 345 306
all 346
all 347
s 127
+ 349 1
v n7
s 351
* 352 5
s 353
= 350 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 127
= 17 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
imp 348 368
imp 369 89
imp 370 89
imp 266 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 169 312
imp 380 89
all 381
imp 382 89
imp 383 306
all 384
all 385
s 112
+ 387 1
v n6
s 389
* 390 5
s 391
= 388 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 386 406
imp 407 89
imp 408 89
imp 266 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
* 59 0
= 418 17
imp 419 89
imp 417 420
imp 421 89
imp 422 89
imp 379 423
imp 424 89
imp 425 89
imp 340 426
imp 427 89
imp 428 89
imp 249 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 204 443
imp 444 89
imp 246 445
imp 446 89
imp 186 447
all 448
all 449
= 169 0
imp 451 89
all 452
imp 453 89
imp 454 306
all 455
all 456
imp 266 89
imp 457 458
imp 459 89
imp 460 89
imp 266 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
+ 51 1
= 470 6
imp 471 89
all 472
imp 473 89
all 474
= 470 17
imp 476 89
all 477
imp 478 89
= 470 5
imp 480 89
all 481
imp 482 89
= 470 69
imp 484 89
all 485
imp 486 89
imp 483 487
imp 479 488
all 489
all 490
* 112 1
= 492 17
imp 493 89
all 494
imp 495 89
= 492 69
imp 497 89
all 498
imp 499 89
imp 496 500
all 501
all 502
all 503
imp 173 108
all 505
all 506
= 25 69
imp 508 89
all 509
imp 510 89
imp 483 511
all 512
all 513
= 8 112
imp 515 89
all 516
imp 517 89
= 59 17
imp 519 89
all 520
imp 521 89
imp 518 522
imp 483 523
all 524
imp 121 89
imp 525 526
imp 527 89
imp 528 89
imp 483 529
imp 530 89
imp 531 89
all 532
imp 533 89
all 534
all 535
= 7 387
imp 537 89
all 538
imp 539 89
* 387 1
+ 541 5
= 542 17
imp 543 89
all 544
imp 545 89
imp 546 89
imp 540 547
imp 548 89
imp 549 89
all 550
imp 551 89
all 552
all 553
* 273 1
+ 555 5
= 556 127
imp 557 89
all 558
imp 559 89
imp 560 89
imp 277 561
imp 562 89
imp 563 286
all 564
all 565
all 566
all 567
imp 286 89
all 569
imp 570 89
all 571
all 572
all 573
imp 483 197
all 575
* 5 5
* 5 577
s 578
= 58 579
imp 580 89
all 581
imp 582 89
imp 483 583
all 584
* 112 17
* 586 59
* 148 70
= 587 588
all 589
all 590
all 591
all 592
= 470 127
imp 594 89
all 595
imp 596 89
= 8 127
imp 598 89
all 599
imp 600 89
= 59 248
imp 602 89
all 603
imp 604 89
imp 601 605
imp 483 606
all 607
= 7 17
imp 609 89
all 610
imp 611 89
* 168 248
s 613
* 614 5
* 387 248
s 616
* 617 1
s 618
= 615 619
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 612 626
imp 234 627
imp 608 628
imp 597 629
all 630
all 631
all 632
all 633
s 70
* 5 635
+ 636 1
* 17 637
s 638
s 69
* 640 635
= 639 641
all 642
all 643
all 644
= 59 112
imp 646 89
all 647
imp 648 89
imp 204 649
imp 483 650
all 651
= 7 112
imp 653 89
all 654
imp 655 89
* 6 127
s 657
* 658 1
* 387 127
s 660
* 661 17
s 662
= 659 663
imp 664 89
all 665
imp 666 89
imp 656 667
all 668
imp 669 89
all 670
imp 671 89
imp 652 672
imp 479 673
all 674
all 675
s 541
+ 586 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 387
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
= 169 661
imp 690 89
all 691
imp 692 89
* 1 661
+ 694 17
= 248 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
* 661 1
= 703 5
imp 704 89
all 705
imp 706 89
+ 248 5
= 708 695
imp 709 89
all 710
imp 711 89
imp 712 89
imp 693 713
imp 714 89
imp 707 715
imp 702 716
all 717
all 718
all 719
all 720
all 721
= 470 112
imp 723 89
all 724
imp 725 89
= 59 127
imp 727 89
all 728
imp 729 89
imp 518 730
imp 483 731
all 732
= 5 695
imp 734 89
all 735
imp 736 89
imp 737 89
imp 693 738
imp 739 89
= 169 248
imp 741 89
all 742
imp 743 89
* 168 389
s 745
= 7 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 5
= 351 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 112 752
imp 760 89
all 761
imp 762 89
imp 763 89
imp 750 764
imp 765 89
imp 759 766
imp 744 767
all 768
all 769
imp 770 89
imp 740 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 518 776
imp 733 777
imp 726 778
all 779
all 780
all 781
all 782
imp 286 601
all 784
all 785
all 786
all 787
imp 200 612
all 789
all 790
= 350 310
imp 792 89
all 793
imp 794 89
* 349 5
+ 796 112
= 797 248
* 349 1
+ 799 17
= 800 248
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 387
imp 811 89
all 812
imp 813 89
+ 541 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 542 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 540 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 286 563
all 836
all 837
all 838
all 839
= 7 661
imp 841 89
all 842
imp 843 89
+ 694 5
= 248 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 852 104
imp 702 853
all 854
all 855
all 856
all 857
all 858
= 128 5
imp 860 89
all 861
imp 862 89
* 168 127
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 112 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 759 878
imp 744 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 863 885
imp 525 886
imp 483 887
all 888
all 889
all 890
all 891
s 796
= 388 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 169 389
imp 907 89
all 908
imp 909 89
* 168 351
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 312 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 286
imp 910 926
all 927
all 928
imp 929 89
imp 906 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
all 939
all 940
all 941
* 168 312
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 341 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 759
imp 744 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 248 871
imp 966 89
all 967
imp 968 89
imp 969 89
imp 869 970
imp 971 89
imp 972 759
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 910 306
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 266 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 390
imp 998 89
all 999
imp 1000 89
imp 1001 306
all 1002
all 1003
* 349 112
s 1005
+ 1006 1
s 349
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 1005
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1004 1024
imp 1025 89
imp 1026 89
imp 266 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 997 1035
all 1036
all 1037
imp 997 89
all 1039
imp 1040 89
all 1041
+ 248 112
= 1043 389
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 306
all 1050
all 1051
s 341
* 1053 5
s 1054
= 311 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 248
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 266 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 350 315
imp 1081 89
all 1082
imp 1083 89
+ 320 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 309 1093
imp 1094 89
imp 1095 89
imp 266 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 352 1
= 1107 389
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 389 1
= 1114 351
imp 1115 89
all 1116
imp 1117 89
+ 341 112
= 1119 267
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 306
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 311 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 248
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 266 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 306
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 350 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 266 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 312
= 1195 17
imp 1196 89
imp 417 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 417 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 311 354
imp 1245 89
all 1246
imp 1247 89
+ 359 248
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 348 1257
imp 1258 89
imp 1259 89
imp 266 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 350 253
imp 1269 89
all 1270
imp 1271 89
+ 258 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 457 1281
imp 1282 89
imp 1283 89
imp 266 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 417 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 388 253
imp 1328 89
all 1329
imp 1330 89
+ 258 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 457 1340
imp 1341 89
imp 1342 89
imp 266 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 388 1010
imp 1355 89
all 1356
imp 1357 89
+ 1015 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1004 1367
imp 1368 89
imp 1369 89
imp 266 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 351
imp 1379 89
all 1380
imp 1381 89
imp 1382 306
all 1383
all 1384
* 310 5
s 1386
= 388 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 266 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 350 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 266 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 417 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 387 17
= 1465 127
= 311 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 248
imp 1473 89
all 1474
imp 1475 89
+ 351 112
= 1477 312
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 306
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 311 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 248
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 266 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 306
all 1518
all 1519
s 267
* 1521 5
s 1522
= 350 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 266 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 248
= 1549 17
imp 1550 89
imp 417 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 311 349
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 350 248
imp 1584 89
all 1585
imp 1586 89
+ 352 112
= 1588 312
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 306
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 350 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 266 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 417 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 310
+ 1653 1
= 1654 349
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 313
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 306
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 311 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 248
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 266 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 248 127
* 59 1696
= 1697 17
imp 1698 89
imp 417 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 795 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 997 483
all 1735
all 1736
= 388 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 234 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 350 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 389 112
= 1781 351
= 311 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 248
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 266 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 350 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 266 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 247 127
imp 379 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 350 387
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 388 127
imp 1918 89
all 1919
imp 1920 89
+ 390 112
= 1922 351
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 306
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 350 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 266 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 1008 1
= 1983 387
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 388 349
imp 1989 89
all 1990
imp 1991 89
= 1922 352
= 311 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 248
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 266 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 470 247
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 470 2057
imp 2056 2058
+ 247 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 656 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 18 112
imp 1780 2103
imp 132 1471
imp 2105 89
imp 2104 2106
imp 2107 89
imp 1780 231
imp 132 191
imp 2110 89
imp 2109 2111
imp 2112 89
imp 2113 104
imp 2108 2114
all 2115
all 2116
all 2117
all 2118
= 470 1696
imp 2120 89
all 2121
imp 2122 89
imp 2123 2053
+ 1696 1
= 2125 51
imp 2126 89
all 2127
imp 2128 89
imp 2129 191
imp 2130 89
imp 2124 2131
imp 2132 89
= 7 127
imp 2134 89
all 2135
imp 2136 89
= 17 0
imp 2137 2138
= 1477 127
* 59 389
= 2141 17
imp 2142 89
imp 417 2143
imp 2144 89
imp 2145 89
imp 1548 2146
imp 2147 89
imp 2148 89
imp 1268 2149
imp 2150 89
imp 2151 89
imp 2140 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 863 2166
imp 2167 89
imp 2139 2168
imp 2169 89
imp 2170 89
imp 2133 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2068 2091
imp 2176 2177
all 2178
all 2179
all 2180
all 2181
imp 2137 1471
imp 1268 1557
imp 2184 89
imp 2185 89
imp 2140 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 863 2200
imp 2201 89
imp 2183 2202
imp 2203 89
imp 2204 89
imp 2133 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 104
imp 2176 2211
all 2212
all 2213
all 2214
all 2215
+ 312 351
= 470 2217
imp 2218 89
all 2219
imp 2220 89
+ 351 389
= 470 2222
imp 2221 2223
+ 2217 1
= 2225 51
imp 2226 89
all 2227
imp 2228 89
imp 2229 191
imp 2230 89
imp 2224 2231
imp 2232 89
= 7 351
imp 2234 89
all 2235
imp 2236 89
imp 2237 1471
+ 351 1
= 2239 5
imp 2240 89
all 2241
imp 2242 89
+ 267 112
= 2244 127
= 350 1132
imp 2246 89
all 2247
imp 2248 89
+ 1137 127
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 89
imp 1128 2258
imp 2259 89
imp 2260 89
imp 266 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 1554
imp 2270 89
imp 2271 89
imp 1268 2272
imp 2273 89
imp 2274 89
imp 2245 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2243 2289
imp 2290 89
imp 2238 2291
imp 2292 89
imp 2293 89
imp 2233 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
= 127 59
imp 2300 89
imp 2299 2301
imp 2302 89
imp 2303 89
imp 1104 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 350 392
imp 2313 89
all 2314
imp 2315 89
+ 397 127
= 17 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 2324 89
imp 386 2325
imp 2326 89
imp 2327 89
imp 266 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
+ 389 248
= 470 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 2120
+ 2337 1
= 2343 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 191
imp 2348 89
imp 2342 2349
imp 2350 89
= 7 248
imp 2352 89
all 2353
imp 2354 89
imp 2355 1471
+ 248 1
= 2357 5
imp 2358 89
all 2359
imp 2360 89
+ 312 112
= 2362 127
= 350 1488
imp 2364 89
all 2365
imp 2366 89
+ 1493 127
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
imp 1485 2376
imp 2377 89
imp 2378 89
imp 266 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 1554
imp 2388 89
imp 2389 89
imp 1268 2390
imp 2391 89
imp 2392 89
imp 2363 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2361 2407
imp 2408 89
imp 2356 2409
imp 2410 89
imp 2411 89
imp 2351 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 17 59
imp 2417 2418
imp 2336 2419
imp 2312 2420
all 2421
all 2422
all 2423
all 2424
all 2425
imp 2417 89
all 2427
= 470 1477
imp 2429 89
all 2430
imp 2431 89
+ 389 17
= 470 2433
imp 2432 2434
+ 1477 1
= 2436 51
imp 2437 89
all 2438
imp 2439 89
imp 2440 191
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 2092
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
hyp
spec 2101 112 2453
spec 2452 17 2454
= 70 5
spec 494 1 2453
= 1 17
= 311 392
imp 2459 89
all 2460
imp 2461 89
+ 397 248
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 386 2471
imp 2472 89
imp 2473 89
imp 266 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 112 59
imp 2483 89
imp 2299 2484
imp 2485 89
imp 2486 89
imp 1104 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
+ 341 312
= 470 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 2218
+ 2496 1
= 2502 51
imp 2503 89
all 2504
imp 2505 89
imp 2506 191
imp 2507 89
imp 2501 2508
imp 2509 89
= 7 312
imp 2511 89
all 2512
imp 2513 89
imp 2514 1471
+ 312 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
+ 1045 112
= 2521 127
v n16
= 169 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 306
all 2528
all 2529
s 1158
* 2531 5
s 2532
= 350 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 127
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2530 2547
imp 2548 89
imp 2549 89
imp 266 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 1554
imp 2559 89
imp 2560 89
imp 1268 2561
imp 2562 89
imp 2563 89
imp 2522 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2520 2578
imp 2579 89
imp 2515 2580
imp 2581 89
imp 2582 89
imp 2510 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 2301
imp 2589 89
imp 2590 89
imp 1830 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
+ 390 1
= 2600 354
imp 2601 89
all 2602
imp 2603 89
+ 359 389
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
imp 348 2613
imp 2614 89
imp 2615 89
imp 266 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2223 89
all 2625
imp 2626 89
imp 2627 2338
+ 2222 1
= 2629 51
imp 2630 89
all 2631
imp 2632 89
imp 2633 191
imp 2634 89
imp 2628 2635
imp 2636 89
= 7 389
imp 2638 89
all 2639
imp 2640 89
imp 2641 1471
= 1114 5
imp 2643 89
all 2644
imp 2645 89
= 1119 127
imp 1194 1554
imp 2648 89
imp 2649 89
imp 1268 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2646 2667
imp 2668 89
imp 2642 2669
imp 2670 89
imp 2671 89
imp 2637 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 17 492
imp 2677 2678
imp 2624 2679
imp 2599 2680
+ 267 341
= 470 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 2497
+ 2682 1
= 2688 51
imp 2689 89
all 2690
imp 2691 89
imp 2692 191
imp 2693 89
imp 2687 2694
imp 2695 89
= 7 341
imp 2697 89
all 2698
imp 2699 89
imp 2700 1471
+ 341 1
= 2702 5
imp 2703 89
all 2704
imp 2705 89
+ 1166 112
= 2707 127
v n17
= 169 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 306
all 2714
all 2715
s 1121
* 2717 5
s 2718
= 350 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 127
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
imp 2732 89
imp 2716 2733
imp 2734 89
imp 2735 89
imp 266 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 1554
imp 2745 89
imp 2746 89
imp 1268 2747
imp 2748 89
imp 2749 89
imp 2708 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2706 2764
imp 2765 89
imp 2701 2766
imp 2767 89
imp 2768 89
imp 2696 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 248 59
imp 2775 89
imp 2774 2776
imp 2777 89
imp 2778 89
imp 1548 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2299 2483
imp 1104 2788
imp 2787 2789
all 2790
+ 1045 267
= 470 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 2683
+ 2792 1
= 2798 51
imp 2799 89
all 2800
imp 2801 89
imp 2802 191
imp 2803 89
imp 2797 2804
imp 2805 89
= 7 267
imp 2807 89
all 2808
imp 2809 89
imp 2810 1471
+ 267 1
= 2812 5
imp 2813 89
all 2814
imp 2815 89
+ 1129 112
= 2817 127
v n18
= 169 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 306
all 2824
all 2825
s 2523
* 2827 5
s 2828
= 350 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 127
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2826 2843
imp 2844 89
imp 2845 89
imp 266 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 1554
imp 2855 89
imp 2856 89
imp 1268 2857
imp 2858 89
imp 2859 89
imp 2818 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2816 2874
imp 2875 89
imp 2811 2876
imp 2877 89
imp 2878 89
imp 2806 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 2301
imp 2885 89
imp 2886 89
imp 2387 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2588 2418
imp 1830 2896
imp 2895 2897
all 2898
all 2899
+ 1166 351
= 470 2901
imp 2902 89
all 2903
imp 2904 89
+ 1045 389
= 470 2906
imp 2905 2907
+ 2901 1
= 2909 51
imp 2910 89
all 2911
imp 2912 89
imp 2913 191
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 2294
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 2301
imp 2923 89
imp 2924 89
imp 1104 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
+ 267 248
= 470 2934
imp 2935 89
all 2936
imp 2937 89
+ 341 127
= 470 2939
imp 2938 2940
+ 2934 1
= 2942 51
imp 2943 89
all 2944
imp 2945 89
imp 2946 191
imp 2947 89
imp 2941 2948
imp 2949 89
imp 2950 2412
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 2418
imp 2336 2956
imp 2933 2957
all 2958
all 2959
all 2960
spec 2425 127 2453
spec 2961 112 2962
spec 2900 5 2963
spec 2791 17 2964
spec 2681 1 2965
mp 2495 2966 2453
mp 2482 2967 2453
mp 2417 2968 2453
refl 5
law 2970
subst 2458 5 70 2969 2971
mp 2456 2457 2972
intro 2973
mp 496 2453 2974
intro 2975
gen 2976
mp 2428 2455 2977
intro 2978
dne 2979
intro 2980
intro 2981
gen 2982
gen 2983
gen 2984
gen 2985
intro 2986
= 112 69
= 127 586
= 248 1
* 127 112
= 64 2991
= 2600 315
imp 2993 89
all 2994
imp 2995 89
+ 320 389
= 17 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
imp 3004 89
imp 309 3005
imp 3006 89
imp 3007 89
imp 266 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 388 1055
imp 3017 89
all 3018
imp 3019 89
+ 1060 112
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 1052 3029
imp 3030 89
imp 3031 89
imp 266 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
= 17 1
imp 3040 3041
imp 1080 3042
= 388 1523
imp 3044 89
all 3045
imp 3046 89
+ 1528 112
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 3055 89
imp 1520 3056
imp 3057 89
imp 3058 89
imp 266 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 104
imp 1548 3068
all 3069
spec 1451 248 2453
spec 3070 5 3071
spec 3043 112 3072
mp 1104 3073 2453
mp 3016 3074 2453
subst 2458 5 112 3075 2971
* 127 1
= 3077 2991
= 1 5
= 112 0
imp 2237 3080
* 59 351
= 3082 17
imp 3083 89
imp 417 3084
imp 3085 89
imp 3086 89
imp 2269 3087
imp 3088 89
imp 3089 89
imp 1268 3090
imp 3091 89
imp 3092 89
imp 2245 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 2243 3107
imp 3108 89
imp 3081 3109
imp 3110 89
imp 3111 89
imp 2233 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 2514 2138
imp 2558 2146
imp 3119 89
imp 3120 89
imp 1268 3121
imp 3122 89
imp 3123 89
imp 2522 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 2520 3138
imp 3139 89
imp 3118 3140
imp 3141 89
imp 3142 89
imp 2510 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 2588 104
imp 3148 3149
imp 2700 2138
imp 2744 2146
imp 3152 89
imp 3153 89
imp 1268 3154
imp 3155 89
imp 3156 89
imp 2708 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2706 3171
imp 3172 89
imp 3151 3173
imp 3174 89
imp 3175 89
imp 2696 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 2774 104
imp 3181 3182
all 3183
+ 1045 127
= 470 3185
imp 3186 89
all 3187
imp 3188 89
= 470 2244
imp 3189 3190
+ 3185 1
= 3192 51
imp 3193 89
all 3194
imp 3195 89
imp 3196 191
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 2171
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3200 2205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 104
imp 3205 3211
all 3212
all 3213
spec 2215 389 2453
spec 3214 248 3215
spec 3184 1 3216
spec 3150 17 3217
mp 2299 3218 2453
mp 3117 3219 2453
refl 1
law 3221
subst 3079 1 17 3220 3222
refl 586
law 3224
subst 3078 17 1 3223 3225
subst 2992 112 5 3076 3226
subst 2990 59 586 3227 2453
intro 3228
mp 2300 2453 2453
intro 3230
intro 3231
mp 2302 2453 3232
intro 3233
dne 3234
mp 2300 3229 3235
intro 3236
mp 2299 2453 2453
intro 3238
intro 3239
mp 2302 2453 3240
intro 3241
dne 3242
mp 2299 3237 3243
intro 3244
mp 2303 2453 2453
intro 3246
intro 3247
mp 2305 2453 3248
intro 3249
dne 3250
mp 2303 3245 3251
intro 3252
mp 1104 2453 2453
intro 3254
intro 3255
mp 2305 2453 3256
intro 3257
dne 3258
mp 1104 3253 3259
intro 3260
mp 2306 3261 2453
mp 2989 2453 3262
intro 3263
gen 3264
mp 2308 2453 3265
intro 3266
dne 3267
mp 2988 2453 3268
intro 3269
gen 3270
mp 2311 2453 3271
intro 3272
dne 3273
intro 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
mp 2426 2987 3282
intro 3283
imp 744 3080
= 2357 17
imp 3286 89
all 3287
imp 3288 89
= 2362 248
imp 2387 3087
imp 3291 89
imp 3292 89
imp 340 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3289 3310
imp 3311 89
imp 3285 3312
imp 3313 89
imp 744 191
imp 2387 1628
imp 3316 89
imp 3317 89
imp 340 3318
imp 3319 89
imp 3320 89
imp 3290 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3289 3335
imp 3336 89
imp 3315 3337
imp 3338 89
= 112 1
imp 3339 3340
imp 3314 3341
= 388 389
imp 3343 89
all 3344
imp 3345 89
imp 3346 1471
= 1114 112
imp 3348 89
all 3349
imp 3350 89
= 1119 389
imp 1080 2650
imp 3353 89
imp 3354 89
imp 3352 3355
imp 3356 89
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
imp 3351 3369
imp 3370 89
imp 3347 3371
imp 3372 89
imp 3346 191
imp 1194 1628
imp 3375 89
imp 3376 89
imp 1080 3377
imp 3378 89
imp 3379 89
imp 3352 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3351 3394
imp 3395 89
imp 3374 3396
imp 3397 89
imp 3398 104
imp 3373 3399
all 3400
spec 1884 1 2453
spec 1883 112 3402
spec 3401 17 3403
spec 3342 5 3404
mp 2170 3405 2453
imp 2355 2138
imp 2387 2146
imp 3408 89
imp 3409 89
imp 1268 3410
imp 3411 89
imp 3412 89
imp 2363 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 2361 3427
imp 3428 89
imp 3407 3429
imp 3430 89
imp 3431 89
imp 2351 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 2641 3080
imp 1194 3087
imp 3439 89
imp 3440 89
imp 1268 3441
imp 3442 89
imp 3443 89
imp 2647 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 2646 3458
imp 3459 89
imp 3438 3460
imp 3461 89
imp 3462 89
imp 2637 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 2351 3431
imp 3468 3469
imp 2237 2138
imp 2269 2146
imp 3472 89
imp 3473 89
imp 1268 3474
imp 3475 89
imp 3476 89
imp 2245 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 2243 3491
imp 3492 89
imp 3471 3493
imp 3494 89
imp 3495 89
imp 2233 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 2637 2671
imp 3501 3502
all 3503
imp 2940 89
all 3505
imp 3506 89
= 470 2362
imp 3507 3508
+ 2939 1
= 3510 51
imp 3511 89
all 3512
imp 3513 89
imp 3514 191
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 2171
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3508 89
all 3524
imp 3525 89
+ 351 17
= 470 3527
imp 3526 3528
+ 2362 1
= 3530 51
imp 3531 89
all 3532
imp 3533 89
imp 3534 191
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 2091
imp 3523 3539
all 3540
all 3541
spec 2181 127 2453
spec 3542 112 3543
spec 3504 5 3544
spec 3470 1 3545
mp 3437 3546 2453
mp 2133 3547 2453
mp 2204 3406 3548
intro 3549
mp 2170 2453 2453
intro 3551
intro 3552
mp 2172 2453 3553
intro 3554
dne 3555
mp 2170 3550 3556
intro 3557
mp 2133 2453 2453
intro 3559
intro 3560
mp 2172 2453 3561
intro 3562
dne 3563
mp 2133 3558 3564
intro 3565
mp 2173 3566 2453
mp 37 2453 3567
intro 3568
gen 3569
mp 2175 2453 3570
intro 3571
dne 3572
intro 3573
intro 3574
gen 3575
gen 3576
gen 3577
gen 3578
mp 2216 3284 3579
intro 3580
= 169 127
imp 3582 89
all 3583
imp 3584 89
imp 3585 2138
= 128 17
imp 3587 89
all 3588
imp 3589 89
= 1477 248
imp 340 2149
imp 3592 89
imp 3593 89
imp 3591 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3590 3608
imp 3609 89
imp 3586 3610
imp 3611 89
imp 2355 3080
imp 1268 3293
imp 3614 89
imp 3615 89
imp 2363 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 2361 3630
imp 3631 89
imp 3613 3632
imp 3633 89
+ 51 5
= 3635 247
imp 2123 3636
imp 2129 1471
imp 3638 89
imp 3637 3639
imp 3640 89
= 3635 1696
imp 2341 3642
imp 2347 1471
imp 3644 89
imp 3643 3645
imp 3646 89
imp 2351 104
imp 3647 3648
= 3635 2337
imp 2627 3650
imp 2633 1471
imp 3652 89
imp 3651 3653
imp 3654 89
imp 2637 104
imp 3655 3656
all 3657
= 113 2217
imp 3659 89
all 3660
imp 3661 89
= 18 2222
imp 3662 3663
= 2225 112
imp 3665 89
all 3666
imp 3667 89
imp 3668 1471
imp 3669 89
imp 3664 3670
imp 3671 89
= 25 2222
imp 3662 3673
imp 3668 191
imp 3675 89
imp 3674 3676
imp 3677 89
imp 3678 104
imp 3672 3679
all 3680
all 3681
spec 2118 247 2453
spec 3682 51 3683
spec 3658 1 3684
spec 3649 5 3685
mp 2133 3686 2453
mp 3641 3687 2453
subst 3634 1 5 3688 2453
intro 3689
mp 2170 3690 3556
intro 3691
mp 2133 3692 3564
intro 3693
mp 2173 3694 2453
mp 3612 2453 3695
intro 3696
gen 3697
mp 2175 2453 3698
intro 3699
dne 3700
intro 3701
intro 3702
gen 3703
gen 3704
gen 3705
gen 3706
mp 2182 3581 3707
intro 3708
imp 132 89
= 18 25
+ 1 112
= 3712 13
= 112 5
imp 3713 3714
all 3715
spec 46 5 2453
spec 3716 1 3717
spec 44 17 3718
= 2057 1
= 1 135
mp 2109 2453 2453
intro 3722
intro 3723
mp 2112 2453 3724
intro 3725
dne 3726
imp 2361 89
= 8 248
imp 3729 89
all 3730
imp 3731 89
imp 3728 3732
spec 206 112 2453
spec 3733 17 3734
mp 3710 3735 2453
mp 1780 3727 3736
refl 25
law 3738
subst 3721 25 112 3737 3739
mp 2104 2453 2453
intro 3741
intro 3742
mp 2107 2453 3743
intro 3744
dne 3745
mp 1780 3746 3736
subst 3720 112 25 3740 3747
mp 3711 3719 3748
mp 104 2453 3749
intro 3750
mp 2110 2453 2453
intro 3752
intro 3753
mp 2112 2453 3754
intro 3755
dne 3756
mp 132 3757 2453
subst 3079 1 0 3758 3222
mp 2105 2453 2453
intro 3760
intro 3761
mp 2107 2453 3762
intro 3763
dne 3764
mp 132 3765 2453
subst 3041 0 1 3759 3766
mp 104 2453 3767
intro 3768
mp 3710 3751 3769
intro 3770
dne 3771
intro 3772
intro 3773
gen 3774
gen 3775
gen 3776
gen 3777
mp 2119 3709 3778
intro 3779
imp 2058 89
all 3781
imp 3782 89
= 470 18
imp 3783 3784
+ 2057 1
= 3786 51
imp 3787 89
all 3788
imp 3789 89
imp 3790 191
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 89
all 3795
= 25 247
imp 3797 89
all 3798
imp 3799 89
= 8 2057
imp 3800 3801
= 2060 17
imp 3803 89
all 3804
imp 3805 89
imp 3806 191
imp 3807 89
imp 3802 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
spec 243 8 2453
spec 3813 51 3814
imp 2210 89
all 3816
imp 3817 89
imp 965 191
= 1781 248
imp 340 1858
imp 3821 89
imp 3822 89
imp 3820 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 117 3837
imp 3838 89
imp 3819 3839
imp 3840 89
imp 3841 89
all 3842
spec 2051 1 2453
spec 2050 5 3844
imp 2428 89
spec 2427 1 2453
= 3635 2057
imp 2056 3848
imp 2064 1471
imp 3850 89
imp 3849 3851
imp 3852 89
imp 3853 3842
imp 3854 89
spec 2208 5 2453
mp 3853 2453 2453
mp 3841 3857 2453
intro 3858
mp 3855 3856 3859
intro 3860
mp 2210 3847 3861
intro 3862
mp 3846 2453 3863
intro 3864
gen 3865
mp 3843 3845 3866
intro 3867
dne 3868
mp 3818 2453 3869
intro 3870
gen 3871
mp 3796 3815 3872
intro 3873
dne 3874
gen 3875
gen 3876
mp 2102 3780 3877
intro 3878
s 387
+ 3880 1
= 3881 17
imp 3882 89
all 3883
imp 3884 89
imp 3885 191
= 25 387
imp 3887 89
all 3888
imp 3889 89
= 1043 390
= 311 1933
imp 3892 89
all 3893
imp 3894 89
+ 1938 248
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 89
imp 1930 3904
imp 3905 89
imp 3906 89
imp 266 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 1745
imp 3916 89
imp 3917 89
imp 3891 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3890 3932
imp 3933 89
imp 3886 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
all 3939
imp 2051 3940
all 3941
imp 479 191
= 25 0
imp 3944 89
all 3945
imp 3946 89
= 1043 0
= 311 253
imp 3949 89
all 3950
imp 3951 89
+ 258 248
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
imp 3960 89
imp 457 3961
imp 3962 89
imp 3963 89
imp 266 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 1745
imp 3973 89
imp 3974 89
imp 3948 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3947 3989
imp 3990 89
imp 3943 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
all 3996
ind 2051
imp 483 245
imp 216 89
all 4000
imp 4001 89
= 247 0
imp 3972 426
imp 4004 89
imp 4005 89
imp 4003 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4002 4020
imp 4021 89
imp 3999 4022
imp 4023 89
spec 3994 0 2453
imp 483 4024
spec 449 0 2453
spec 4026 1 4027
= 0 1
imp 4029 89
imp 4030 483
imp 97 4031
spec 210 0 2453
spec 4032 1 4033
spec 97 1 2453
mp 97 4034 4035
refl 0
law 4037
subst 191 0 1 2453 4038
mp 191 2453 4039
intro 4040
mp 4030 4036 4041
mp 483 4028 4042
mp 4024 4025 4043
intro 4044
mp 3996 2453 4045
intro 4046
imp 483 1241
imp 3972 1890
imp 4049 89
imp 4050 89
imp 4003 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4002 4065
imp 4066 89
imp 4048 4067
imp 4068 89
spec 3994 51 2453
subst 3079 1 0 2453 3222
spec 1322 0 2453
subst 4069 0 1 4071 4072
mp 4069 4070 4073
intro 4074
mp 3996 2453 4075
intro 4076
mp 192 4047 4077
intro 4078
dne 4079
gen 4080
mp 3997 3998 4081
spec 198 1 2453
mp 192 4083 2453
= 1983 112
imp 4085 89
all 4086
imp 4087 89
imp 4088 191
= 113 349
imp 4090 89
all 4091
imp 4092 89
= 1781 352
imp 2017 1858
imp 4095 89
imp 4096 89
imp 4094 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4093 4111
imp 4112 89
imp 4089 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
= 350 17
imp 4119 89
all 4120
imp 4121 89
imp 4122 191
= 25 127
imp 4124 89
all 4125
imp 4126 89
= 1043 351
imp 1806 1745
imp 4129 89
imp 4130 89
imp 4128 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4127 4145
imp 4146 89
imp 4123 4147
imp 4148 89
imp 4149 89
all 4150
= 311 17
imp 4152 89
all 4153
imp 4154 89
imp 4155 191
= 25 248
imp 4157 89
all 4158
imp 4159 89
= 1043 312
imp 1513 1745
imp 4162 89
imp 4163 89
imp 4161 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4160 4178
imp 4179 89
imp 4156 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
spec 4185 1 2453
= 1654 127
imp 4187 89
all 4188
imp 4189 89
imp 4190 191
= 128 310
imp 4192 89
all 4193
imp 4194 89
= 1477 313
imp 1548 1628
imp 4197 89
imp 4198 89
imp 1695 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4195 4216
imp 4217 89
imp 4191 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
= 311 387
imp 4224 89
all 4225
imp 4226 89
imp 4227 191
= 388 248
imp 4229 89
all 4230
imp 4231 89
= 1922 312
imp 1513 1961
imp 4234 89
imp 4235 89
imp 4233 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4232 4250
imp 4251 89
imp 4228 4252
imp 4253 89
imp 4254 89
all 4255
= 2600 17
imp 4257 89
all 4258
imp 4259 89
imp 4260 191
= 25 389
imp 4262 89
all 4263
imp 4264 89
= 1043 341
= 311 1169
imp 4267 89
all 4268
imp 4269 89
+ 1174 248
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
imp 4278 89
imp 1165 4279
imp 4280 89
imp 4281 89
imp 266 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 1745
imp 4291 89
imp 4292 89
imp 4266 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4265 4307
imp 4308 89
imp 4261 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
spec 4314 6 2453
s 390
+ 4316 1
= 4317 248
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 2357 390
imp 4323 89
all 4324
imp 4325 89
= 2362 1053
= 169 2531
imp 4328 89
all 4329
imp 4330 89
imp 4331 306
all 4332
all 4333
s 1167
* 4335 5
s 4336
= 311 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 248
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4334 4351
imp 4352 89
imp 4353 89
imp 266 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 3318
imp 4363 89
imp 4364 89
imp 4327 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4326 4379
imp 4380 89
imp 4322 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4190 216
imp 1548 1702
imp 4388 89
imp 4389 89
imp 1695 4390
imp 4391 89
imp 4392 89
imp 4196 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4195 4407
imp 4408 89
imp 4387 4409
imp 4410 89
spec 4384 8 2453
= 4317 5
imp 4413 89
all 4414
imp 4415 89
= 18 0
imp 4416 4417
= 8 390
imp 4419 89
all 4420
imp 4421 89
= 247 1053
* 59 2337
= 4424 17
imp 4425 89
imp 417 4426
imp 4427 89
imp 4428 89
imp 379 4429
imp 4430 89
imp 4431 89
imp 4362 4432
imp 4433 89
imp 4434 89
imp 4423 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4422 4449
imp 4450 89
imp 4418 4451
imp 4452 89
= 1 127
refl 112
law 4455
subst 4454 112 168 2453 4456
= 311 112
imp 4458 89
all 4459
imp 4460 89
imp 4461 1471
= 113 248
imp 4463 89
all 4464
imp 4465 89
= 1781 312
imp 1513 1833
imp 4468 89
imp 4469 89
imp 4467 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4466 4484
imp 4485 89
imp 4462 4486
imp 4487 89
= 2600 127
imp 4489 89
all 4490
imp 4491 89
imp 4492 2138
= 128 389
imp 4494 89
all 4495
imp 4496 89
= 1477 341
imp 4290 2149
imp 4499 89
imp 4500 89
imp 4498 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4497 4515
imp 4516 89
imp 4493 4517
imp 4518 89
= 2600 349
imp 4520 89
all 4521
imp 4522 89
imp 4523 191
= 350 389
imp 4525 89
all 4526
imp 4527 89
= 1588 341
imp 4290 1631
imp 4530 89
imp 4531 89
imp 4529 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4528 4546
imp 4547 89
imp 4524 4548
imp 4549 89
= 4317 349
imp 4551 89
all 4552
imp 4553 89
imp 4554 3944
= 350 390
imp 4556 89
all 4557
imp 4558 89
= 1588 1053
+ 389 127
* 59 4561
= 4562 17
imp 4563 89
imp 417 4564
imp 4565 89
imp 4566 89
imp 1624 4567
imp 4568 89
imp 4569 89
imp 4362 4570
imp 4571 89
imp 4572 89
imp 4560 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4559 4587
imp 4588 89
imp 4555 4589
imp 4590 89
imp 4550 4591
imp 4519 4592
= 1107 248
imp 4594 89
all 4595
imp 4596 89
imp 4597 1471
= 2357 351
imp 4599 89
all 4600
imp 4601 89
= 2362 267
imp 1157 2390
imp 4604 89
imp 4605 89
imp 4603 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4602 4620
imp 4621 89
imp 4598 4622
imp 4623 89
= 1107 310
imp 4625 89
all 4626
imp 4627 89
imp 4628 191
= 311 351
imp 4630 89
all 4631
imp 4632 89
+ 313 112
= 4634 267
= 350 1670
imp 4636 89
all 4637
imp 4638 89
+ 1675 127
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4647 89
imp 1667 4648
imp 4649 89
imp 4650 89
imp 266 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 1628
imp 4660 89
imp 4661 89
imp 1157 4662
imp 4663 89
imp 4664 89
imp 4635 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4633 4679
imp 4680 89
imp 4629 4681
imp 4682 89
s 352
+ 4684 1
= 4685 310
imp 4686 89
all 4687
imp 4688 89
imp 4689 216
= 311 352
imp 4691 89
all 4692
imp 4693 89
= 4634 1521
= 169 2717
imp 4696 89
all 4697
imp 4698 89
imp 4699 306
all 4700
all 4701
s 1130
* 4703 5
s 4704
= 311 4705
imp 4706 89
all 4707
imp 4708 89
* 1 4705
+ 4710 248
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4709 4716
imp 4717 89
imp 4718 89
imp 4702 4719
imp 4720 89
imp 4721 89
imp 266 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4659 1702
imp 4731 89
imp 4732 89
imp 4730 4733
imp 4734 89
imp 4735 89
imp 4695 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4694 4750
imp 4751 89
imp 4690 4752
imp 4753 89
imp 4683 4754
imp 4624 4755
all 4756
+ 313 1
= 4758 112
imp 4759 89
all 4760
imp 4761 89
imp 4762 1471
= 113 312
imp 4764 89
all 4765
imp 4766 89
= 1781 1045
= 311 2533
imp 4769 89
all 4770
imp 4771 89
+ 2538 248
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 89
imp 2530 4781
imp 4782 89
imp 4783 89
imp 266 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 1833
imp 4793 89
imp 4794 89
imp 4768 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4767 4809
imp 4810 89
imp 4763 4811
imp 4812 89
= 4758 387
imp 4814 89
all 4815
imp 4816 89
imp 4817 191
= 388 312
imp 4819 89
all 4820
imp 4821 89
= 1922 1045
imp 4792 1961
imp 4824 89
imp 4825 89
imp 4823 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4822 4840
imp 4841 89
imp 4818 4842
imp 4843 89
s 313
+ 4845 1
= 4846 387
imp 4847 89
all 4848
imp 4849 89
imp 4850 216
= 388 313
imp 4852 89
all 4853
imp 4854 89
= 1922 1486
= 169 2827
imp 4857 89
all 4858
imp 4859 89
imp 4860 306
all 4861
all 4862
s 2531
* 4864 5
s 4865
= 311 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 248
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4879 89
imp 4863 4880
imp 4881 89
imp 4882 89
imp 266 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 2020
imp 4892 89
imp 4893 89
imp 4856 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4855 4908
imp 4909 89
imp 4851 4910
imp 4911 89
imp 4844 4912
imp 4813 4913
all 4914
all 4915
spec 2046 127 2453
spec 4916 17 4917
spec 4757 5 4918
spec 4593 1 4919
mp 4488 4920 2453
mp 4254 4921 2453
subst 4453 168 112 4457 4922
mp 4411 4412 4923
intro 4924
mp 4386 2453 4925
intro 4926
gen 4927
mp 4256 4315 4928
intro 4929
dne 4930
mp 4223 2453 4931
intro 4932
gen 4933
mp 4151 4186 4934
intro 4935
dne 4936
mp 4118 2453 4937
intro 4938
gen 4939
mp 196 4084 4940
intro 4941
dne 4942
mp 3939 2453 4943
intro 4944
+ 290 1
= 4946 5
imp 4947 89
all 4948
imp 4949 89
imp 4950 1241
= 8 168
imp 4952 89
all 4953
imp 4954 89
= 247 310
= 169 1521
imp 4957 89
all 4958
imp 4959 89
imp 4960 306
all 4961
all 4962
* 4845 5
s 4964
= 311 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 248
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4963 4979
imp 4980 89
imp 4981 89
imp 266 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 1890
imp 4991 89
imp 4992 89
imp 4956 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4955 5007
imp 5008 89
imp 4951 5009
imp 5010 89
spec 3937 51 2453
= 3881 5
imp 5013 89
all 5014
imp 5015 89
imp 5016 1241
= 8 387
imp 5018 89
all 5019
imp 5020 89
= 247 390
imp 3915 1890
imp 5023 89
imp 5024 89
imp 5022 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5021 5039
imp 5040 89
imp 5017 5041
imp 5042 89
spec 1322 6 2453
subst 5043 0 1 4071 5044
mp 5011 5012 5045
intro 5046
mp 3939 2453 5047
intro 5048
mp 192 4945 5049
intro 5050
dne 5051
gen 5052
intro 5053
gen 5054
mp 3942 4082 5055
mp 2052 3879 5056
intro 5057
imp 1775 89
= 112 17
imp 5060 89
= 17 112
imp 5062 89
imp 3340 89
= 350 5
imp 5065 89
all 5066
imp 5067 89
imp 5064 5068
imp 863 5069
spec 210 17 2453
spec 5070 112 5071
= 311 5
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5077 3732
spec 1326 112 2453
spec 5078 17 5079
mp 5059 5080 2453
mp 1780 5072 5081
= 1 112
refl 17
law 5084
subst 5083 17 112 2453 5085
mp 5060 2453 5086
intro 5087
mp 5063 5082 5088
imp 1658 4417
imp 1624 4429
imp 5091 89
imp 5092 89
imp 1695 5093
imp 5094 89
imp 5095 89
imp 1660 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 795 5110
imp 5111 89
imp 5090 5112
imp 5113 89
imp 1582 1471
imp 1624 1554
imp 5116 89
imp 5117 89
imp 1513 5118
imp 5119 89
imp 5120 89
imp 1589 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 1587 5135
imp 5136 89
imp 5115 5137
imp 5138 89
imp 1470 2138
imp 1513 2149
imp 5141 89
imp 5142 89
imp 1478 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 1476 5157
imp 5158 89
imp 5140 5159
imp 5160 89
+ 349 5
= 5162 248
= 2600 248
imp 5164 89
all 5165
imp 5166 89
imp 5167 3080
= 2357 389
imp 5169 89
all 5170
imp 5171 89
= 2362 341
imp 4290 3293
imp 5174 89
imp 5175 89
imp 5173 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5172 5190
imp 5191 89
imp 5168 5192
imp 5193 89
= 2600 310
imp 5195 89
all 5196
imp 5197 89
imp 5198 191
= 311 389
imp 5200 89
all 5201
imp 5202 89
= 4634 341
imp 4290 4662
imp 5205 89
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5203 5221
imp 5222 89
imp 5199 5223
imp 5224 89
= 4317 310
imp 5226 89
all 5227
imp 5228 89
= 113 0
imp 5229 5230
= 311 390
imp 5232 89
all 5233
imp 5234 89
= 4634 1053
+ 351 127
* 59 5237
= 5238 17
imp 5239 89
imp 417 5240
imp 5241 89
imp 5242 89
imp 4659 5243
imp 5244 89
imp 5245 89
imp 4362 5246
imp 5247 89
imp 5248 89
imp 5236 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5235 5263
imp 5264 89
imp 5231 5265
imp 5266 89
imp 5225 5267
imp 5194 5268
imp 5163 5269
+ 310 17
= 5271 389
imp 1111 1471
imp 1157 2650
imp 5274 89
imp 5275 89
imp 1120 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 1118 5290
imp 5291 89
imp 5273 5292
imp 5293 89
= 1107 390
imp 5295 89
all 5296
imp 5297 89
imp 5298 191
= 2600 351
imp 5300 89
all 5301
imp 5302 89
+ 1053 112
= 5304 267
= 350 4337
imp 5306 89
all 5307
imp 5308 89
+ 4342 127
= 17 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5309 5315
imp 5316 89
imp 5317 89
imp 4334 5318
imp 5319 89
imp 5320 89
imp 266 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 1628
imp 5330 89
imp 5331 89
imp 1157 5332
imp 5333 89
imp 5334 89
imp 5305 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5303 5349
imp 5350 89
imp 5299 5351
imp 5352 89
= 4685 390
imp 5354 89
all 5355
imp 5356 89
imp 5357 216
= 2600 352
imp 5359 89
all 5360
imp 5361 89
= 5304 1521
imp 5329 1702
imp 5364 89
imp 5365 89
imp 4730 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5362 5383
imp 5384 89
imp 5358 5385
imp 5386 89
imp 5353 5387
imp 5294 5388
imp 5272 5389
all 5390
+ 390 17
= 5392 351
= 4758 351
imp 5394 89
all 5395
imp 5396 89
imp 5397 1471
= 2239 312
imp 5399 89
all 5400
imp 5401 89
= 2244 1045
imp 4792 2272
imp 5404 89
imp 5405 89
imp 5403 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5402 5420
imp 5421 89
imp 5398 5422
imp 5423 89
= 4758 352
imp 5425 89
all 5426
imp 5427 89
imp 5428 191
= 1107 312
imp 5430 89
all 5431
imp 5432 89
+ 1521 112
= 5434 1045
= 350 4705
imp 5436 89
all 5437
imp 5438 89
+ 4710 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 4702 5448
imp 5449 89
imp 5450 89
imp 266 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1628
imp 5460 89
imp 5461 89
imp 4792 5462
imp 5463 89
imp 5464 89
imp 5435 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5433 5479
imp 5480 89
imp 5429 5481
imp 5482 89
= 4846 352
imp 5484 89
all 5485
imp 5486 89
imp 5487 216
= 1107 313
imp 5489 89
all 5490
imp 5491 89
= 5434 1486
imp 5459 1702
imp 5494 89
imp 5495 89
imp 4891 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5492 5513
imp 5514 89
imp 5488 5515
imp 5516 89
imp 5483 5517
imp 5424 5518
imp 5393 5519
all 5520
all 5521
= 1465 312
+ 1053 1
= 5524 127
imp 5525 89
all 5526
imp 5527 89
imp 5528 1471
= 128 341
imp 5530 89
all 5531
imp 5532 89
= 1477 1166
= 311 2719
imp 5535 89
all 5536
imp 5537 89
+ 2724 248
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 2716 5547
imp 5548 89
imp 5549 89
imp 266 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 1557
imp 5559 89
imp 5560 89
imp 5534 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5533 5575
imp 5576 89
imp 5529 5577
imp 5578 89
= 5524 349
imp 5580 89
all 5581
imp 5582 89
imp 5583 191
= 350 341
imp 5585 89
all 5586
imp 5587 89
= 1588 1166
imp 5558 1631
imp 5590 89
imp 5591 89
imp 5589 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5588 5606
imp 5607 89
imp 5584 5608
imp 5609 89
+ 1931 1
= 5611 349
imp 5612 89
all 5613
imp 5614 89
imp 5615 216
= 350 1053
imp 5617 89
all 5618
imp 5619 89
= 1588 1167
s 2709
= 169 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 306
all 5627
all 5628
s 2717
* 5630 5
s 5631
= 311 5632
imp 5633 89
all 5634
imp 5635 89
* 1 5632
+ 5637 248
= 17 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5636 5643
imp 5644 89
imp 5645 89
imp 5629 5646
imp 5647 89
imp 5648 89
imp 266 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 1705
imp 5658 89
imp 5659 89
imp 5621 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5620 5674
imp 5675 89
imp 5616 5676
imp 5677 89
imp 5610 5678
imp 5579 5679
imp 5523 5680
all 5681
all 5682
all 5683
spec 1733 127 2453
spec 5684 112 5685
spec 5522 1 5686
spec 5391 17 5687
spec 5270 5 5688
mp 1918 5689 2453
mp 5161 5690 2453
mp 5139 5691 2453
mp 5114 2453 5692
intro 5693
gen 5694
mp 1920 5089 5695
intro 5696
dne 5697
mp 2041 2453 5698
intro 5699
imp 1658 191
imp 1695 1631
imp 5702 89
imp 5703 89
imp 1660 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 795 5718
imp 5719 89
imp 5701 5720
imp 5721 89
= 1 18
= 13 51
= 388 112
imp 5725 89
all 5726
imp 5727 89
imp 5728 1241
= 113 112
imp 5730 89
all 5731
imp 5732 89
= 1781 389
imp 1830 1298
imp 5735 89
imp 5736 89
imp 1080 5737
imp 5738 89
imp 5739 89
imp 5734 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5733 5754
imp 5755 89
imp 5729 5756
imp 5757 89
imp 5728 1471
imp 1080 1833
imp 5760 89
imp 5761 89
imp 5734 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5733 5776
imp 5777 89
imp 5759 5778
imp 5779 89
= 350 127
imp 5781 89
all 5782
imp 5783 89
imp 5784 2138
= 128 127
imp 5786 89
all 5787
imp 5788 89
= 1477 351
imp 1806 2149
imp 5791 89
imp 5792 89
imp 5790 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5789 5807
imp 5808 89
imp 5785 5809
imp 5810 89
imp 5784 191
imp 1806 4199
imp 5813 89
imp 5814 89
imp 5790 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5789 5829
imp 5830 89
imp 5812 5831
imp 5832 89
imp 5833 3041
imp 5811 5834
= 311 248
imp 5836 89
all 5837
imp 5838 89
imp 5839 1471
= 2357 248
imp 5841 89
all 5842
imp 5843 89
= 2362 312
imp 1513 2390
imp 5846 89
imp 5847 89
imp 5845 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5844 5862
imp 5863 89
imp 5840 5864
imp 5865 89
imp 5839 191
imp 1513 3318
imp 5868 89
imp 5869 89
imp 5845 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5844 5884
imp 5885 89
imp 5867 5886
imp 5887 89
imp 5888 104
imp 5866 5889
all 5890
= 2600 112
imp 5892 89
all 5893
imp 5894 89
imp 5895 1471
= 113 389
imp 5897 89
all 5898
imp 5899 89
= 1781 341
imp 4290 1833
imp 5902 89
imp 5903 89
imp 5901 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5900 5918
imp 5919 89
imp 5896 5920
imp 5921 89
imp 5895 191
imp 4290 1858
imp 5924 89
imp 5925 89
imp 5901 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5900 5940
imp 5941 89
imp 5923 5942
imp 5943 89
imp 5944 104
imp 5922 5945
all 5946
all 5947
spec 1884 17 2453
spec 5948 17 5949
spec 5891 5 5950
spec 5835 51 5951
subst 2170 112 17 2453 2453
mp 5780 5952 5953
spec 1911 17 2453
mp 5758 5954 5955
subst 2458 5 51 5956 2971
= 470 51
imp 1652 191
imp 1582 5959
imp 4311 191
imp 4260 5961
all 5962
spec 1770 112 2453
spec 5963 168 5964
spec 5960 1 5965
= 7 349
imp 5967 89
all 5968
imp 5969 89
subst 4454 112 17 2453 4456
spec 92 168 2453
subst 5970 17 112 5971 5972
mp 1916 5966 5973
mp 1982 5974 2453
subst 3079 1 0 5975 3222
add0 51
law 5977
subst 5958 0 1 5976 5978
subst 5724 51 5 5957 5979
refl 8
law 5981
subst 5723 8 51 5980 5982
imp 5970 1241
= 1588 127
imp 1624 1298
imp 5986 89
imp 5987 89
imp 1268 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5068 6005
imp 6006 89
imp 5984 6007
imp 6008 89
= 387 193
refl 168
law 6011
subst 6010 17 112 5971 6012
spec 1911 168 2453
subst 6009 168 387 6013 6014
subst 5722 51 8 5983 6015
mp 2041 2453 6016
intro 6017
mp 5061 5700 6018
intro 6019
dne 6020
mp 2041 2453 6021
intro 6022
= 13 0
imp 1470 191
imp 1513 4199
imp 6026 89
imp 6027 89
imp 1478 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 1476 6042
imp 6043 89
imp 6025 6044
imp 6045 89
imp 6046 191
imp 1470 6047
spec 5963 17 5964
spec 6048 5 6049
mp 1775 6050 2453
mp 1854 6051 2453
subst 2458 5 0 6052 2971
= 2 0
= 113 387
imp 6055 89
all 6056
imp 6057 89
imp 863 5076
imp 1470 6059
= 2600 5
imp 6061 89
all 6062
imp 6063 89
imp 108 6064
imp 4260 6065
all 6066
spec 125 387 2453
spec 6067 17 6068
spec 6060 168 6069
mp 1775 6070 2453
spec 102 17 2453
mp 6058 6071 6072
mp 1916 5966 6073
mp 1982 6074 2453
subst 3079 1 0 6075 3222
add0 0
law 6077
subst 6054 0 1 6076 6078
subst 6024 0 5 6053 6079
subst 5723 8 0 6080 5982
= 1654 5
imp 6082 89
all 6083
imp 6084 89
imp 6085 245
= 8 310
imp 6087 89
all 6088
imp 6089 89
= 247 313
imp 1695 426
imp 6092 89
imp 6093 89
imp 6091 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6090 6108
imp 6109 89
imp 6086 6110
imp 6111 89
imp 6085 6112
spec 449 387 2453
spec 6113 168 6114
= 1654 6
imp 6116 89
all 6117
imp 6118 89
imp 5076 6119
spec 175 387 2453
spec 6120 17 6121
mp 1775 6122 2453
mp 1987 6115 6123
subst 5722 0 8 6081 6124
mp 2041 2453 6125
intro 6126
mp 5059 6023 6127
intro 6128
dne 6129
intro 6130
intro 6131
gen 6132
gen 6133
gen 6134
gen 6135
mp 2047 5058 6136
intro 6137
spec 1041 1 2453
= 169 17
imp 6140 89
all 6141
imp 6142 89
imp 6143 1241
= 25 17
imp 6145 89
all 6146
imp 6147 89
= 1043 248
imp 1104 1298
imp 6150 89
imp 6151 89
imp 340 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6148 6169
imp 6170 89
imp 6144 6171
imp 6172 89
* 52 51
= 6174 1
+ 5 0
= 6176 5
+ 17 0
= 6178 17
= 1293 5
imp 6180 5758
imp 1351 6181
imp 1447 6182
imp 1447 6183
imp 6179 6184
+ 112 0
= 6186 112
imp 5784 1241
imp 1548 1298
imp 6189 89
imp 6190 89
imp 1806 6191
imp 6192 89
imp 6193 89
imp 5790 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 5789 6208
imp 6209 89
imp 6188 6210
imp 6211 89
imp 1294 6212
imp 1351 6213
imp 2336 6214
imp 2482 6215
imp 6187 6216
all 6217
+ 127 0
= 6219 127
imp 5839 1241
imp 2387 1298
imp 6222 89
imp 6223 89
imp 1513 6224
imp 6225 89
imp 6226 89
imp 5845 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 5844 6241
imp 6242 89
imp 6221 6243
imp 6244 89
imp 1294 6245
imp 1351 6246
imp 379 6247
imp 1268 6248
imp 6220 6249
all 6250
all 6251
= 2600 389
imp 6253 89
all 6254
imp 6255 89
imp 6256 1241
= 1114 389
imp 6258 89
all 6259
imp 6260 89
= 1119 341
imp 1194 1298
imp 6263 89
imp 6264 89
imp 4290 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6261 6282
imp 6283 89
imp 6257 6284
imp 6285 89
imp 1294 6286
imp 417 6287
imp 1104 6288
imp 340 6289
imp 6149 6290
all 6291
all 6292
all 6293
= 1107 351
imp 6295 89
all 6296
imp 6297 89
imp 6298 1112
= 2239 351
imp 6300 89
all 6301
imp 6302 89
= 2244 267
imp 2269 1200
imp 6305 89
imp 6306 89
imp 1157 6307
imp 6308 89
imp 6309 89
imp 6304 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6303 6324
imp 6325 89
imp 6299 6326
imp 6327 89
imp 1106 6328
imp 417 6329
imp 1830 6330
imp 1080 6331
imp 5734 6332
all 6333
all 6334
all 6335
all 6336
= 4758 389
imp 6338 89
all 6339
imp 6340 89
imp 6341 1112
= 1114 312
imp 6343 89
all 6344
imp 6345 89
= 1119 1045
imp 4792 1203
imp 6348 89
imp 6349 89
imp 6347 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6346 6364
imp 6365 89
imp 6342 6366
imp 6367 89
imp 1106 6368
imp 417 6369
imp 1104 6370
imp 1806 6371
imp 4128 6372
all 6373
all 6374
all 6375
all 6376
all 6377
spec 1235 5 2453
spec 6378 5 6379
spec 6337 51 6380
spec 6294 0 6381
spec 6252 1 6382
spec 6218 1 6383
spec 6185 51 6384
add0 5
law 6386
mp 6177 6385 6387
mp 997 6388 2453
mp 997 6389 2453
mp 469 6390 2453
* 5 51
* 6392 51
= 6393 1
spec 53 1 2453
= 6393 52
refl 6174
law 6397
subst 6396 52 1 6395 6398
subst 6394 52 1 6395 6399
mp 6175 6391 6400
mp 6173 2453 6401
intro 6402
gen 6403
mp 1040 6139 6404
intro 6405
dne 6406
gen 6407
mp 1912 6138 6408
intro 6409
= 388 315
imp 6411 89
all 6412
imp 6413 89
+ 320 112
= 17 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 6422 89
imp 309 6423
imp 6424 89
imp 6425 89
imp 266 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
spec 1041 127 2453
= 127 112
imp 417 89
all 6439
spec 1041 17 2453
= 248 127
= 69 193
imp 6443 89
all 6444
= 59 0
imp 6446 89
spec 198 59 2453
= 0 59
imp 483 4030
spec 189 0 2453
spec 6450 59 6451
= 470 148
imp 6453 89
all 6454
imp 6455 89
imp 483 6456
imp 726 6457
spec 490 5 2453
spec 6458 1 6459
imp 3067 483
spec 1736 389 2453
spec 6461 5 6462
mp 1830 6463 2453
mp 479 6460 6464
= 388 354
imp 6466 89
all 6467
imp 6468 89
+ 359 112
= 17 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6469 6475
imp 6476 89
imp 6477 89
imp 348 6478
imp 6479 89
imp 6480 89
imp 266 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 483
spec 1736 112 2453
spec 6490 1 6491
mp 417 6492 2453
mp 483 6465 6493
mp 487 6452 6494
= 1 69
refl 59
law 6497
subst 6496 59 0 2453 6498
mp 6449 6495 6499
intro 6500
mp 6447 6448 6501
= 389 248
* 389 193
* 248 193
= 6504 6505
* 351 193
= 6507 6504
= 351 389
imp 6508 6509
* 312 193
= 6511 221
= 312 5
imp 6512 6513
all 6514
spec 229 389 2453
spec 6515 248 6516
spec 6510 1 6517
* 351 1
* 389 1
= 6519 6520
* 351 586
= 6522 1
* 69 389
* 248 69
* 586 351
= 6526 1
= 127 1
* 69 248
* 586 389
= 6530 1
* 17 248
* 5 6532
* 389 586
= 1 6534
= 6534 1
* 5 17
* 248 6537
* 17 112
* 389 6539
= 6540 1
* 248 17
* 5 6542
* 389 112
* 17 6544
= 6545 70
* 1 389
= 6520 6547
spec 66 248 2453
spec 6548 17 6549
refl 6543
law 6551
subst 6546 6542 6532 6550 6552
* 5 248
* 6554 17
* 17 389
* 6556 1
* 17 6520
= 6557 6558
* 148 1
* 112 59
= 6560 6561
all 6562
spec 86 5 2453
spec 6563 248 6564
spec 6559 17 6565
* 248 5
* 6567 17
* 389 17
* 6569 112
* 1 112
= 6570 6571
spec 6548 5 6549
refl 6568
law 6574
subst 6572 6567 6554 6573 6575
= 1 6570
* 6569 1
* 389 70
= 6578 6579
* 351 5
* 6581 1
* 351 59
= 6582 6583
all 6584
spec 86 248 2453
spec 6585 5 6586
spec 6580 17 6587
subst 6577 6568 6538 6588 6575
subst 6541 6568 6555 6576 6589
subst 6541 6555 6543 6566 6590
subst 6541 6543 6533 6553 6591
= 6534 6520
= 492 6571
spec 66 17 2453
spec 6594 5 6595
refl 6525
law 6597
subst 6593 69 6537 6596 6598
subst 6536 6538 6533 6592 6599
subst 6535 6525 6533 6600 6598
* 6537 248
* 6539 1
* 17 492
= 6603 6604
spec 6563 17 6564
spec 6605 248 6606
= 6530 6547
refl 6529
law 6609
subst 6608 69 6537 6596 6610
subst 6531 6602 6533 6607 6611
subst 6531 6533 6525 6601 6612
= 1 6530
= 2600 1488
imp 6615 89
all 6616
imp 6617 89
+ 1493 389
= 17 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
imp 6626 89
imp 1485 6627
imp 6628 89
imp 6629 89
imp 266 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 5237 312
= 5524 312
imp 6640 89
all 6641
imp 6642 89
= 248 0
imp 6643 6644
= 2516 341
imp 6646 89
all 6647
imp 6648 89
= 2521 1166
* 59 341
= 6651 17
imp 6652 89
imp 417 6653
imp 6654 89
imp 6655 89
imp 2558 6656
imp 6657 89
imp 6658 89
imp 5558 6659
imp 6660 89
imp 6661 89
imp 6650 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6649 6676
imp 6677 89
imp 6645 6678
imp 6679 89
+ 1521 1
= 6681 341
imp 6682 89
all 6683
imp 6684 89
= 389 0
imp 6685 6686
= 2702 267
imp 6688 89
all 6689
imp 6690 89
= 2707 1129
= 311 2829
imp 6693 89
all 6694
imp 6695 89
+ 2834 248
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 2826 6705
imp 6706 89
imp 6707 89
imp 266 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
* 59 267
= 6717 17
imp 6718 89
imp 417 6719
imp 6720 89
imp 6721 89
imp 2744 6722
imp 6723 89
imp 6724 89
imp 6716 6725
imp 6726 89
imp 6727 89
imp 6692 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6691 6742
imp 6743 89
imp 6687 6744
imp 6745 89
+ 312 248
= 6747 341
= 1107 1169
imp 6749 89
all 6750
imp 6751 89
+ 1174 351
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
imp 6760 89
imp 1165 6761
imp 6762 89
imp 6763 89
imp 266 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
* 492 389
= 6773 127
imp 6434 6774
imp 6638 6775
imp 6772 6776
imp 6748 6777
imp 6746 6778
+ 1486 1
= 6780 267
imp 6781 89
all 6782
imp 6783 89
= 351 0
imp 6784 6785
= 2812 1045
imp 6787 89
all 6788
imp 6789 89
= 2817 1158
v n19
= 169 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 306
all 6797
all 6798
* 5622 5
s 6800
= 311 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 248
= 17 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
imp 6814 89
imp 6799 6815
imp 6816 89
imp 6817 89
imp 266 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
* 59 1045
= 6827 17
imp 6828 89
imp 417 6829
imp 6830 89
imp 6831 89
imp 2854 6832
imp 6833 89
imp 6834 89
imp 6826 6835
imp 6836 89
imp 6837 89
imp 6791 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6790 6852
imp 6853 89
imp 6786 6854
imp 6855 89
+ 341 389
= 6857 267
= 4758 1132
imp 6859 89
all 6860
imp 6861 89
+ 1137 312
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
imp 6870 89
imp 1128 6871
imp 6872 89
imp 6873 89
imp 266 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
= 3082 248
imp 3040 6883
imp 1194 6884
imp 6882 6885
imp 6858 6886
imp 6856 6887
all 6888
+ 1167 1
= 6890 1045
imp 6891 89
all 6892
imp 6893 89
= 312 0
imp 6894 6895
+ 1045 1
= 6897 1166
imp 6898 89
all 6899
imp 6900 89
+ 1158 112
= 6902 1121
v n20
= 169 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 306
all 6909
all 6910
s 2819
* 6912 5
s 6913
= 311 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 248
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
imp 6927 89
imp 6911 6928
imp 6929 89
imp 6930 89
imp 266 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
= 350 6801
imp 6940 89
all 6941
imp 6942 89
+ 6806 127
= 17 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 6799 6952
imp 6953 89
imp 6954 89
imp 266 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
* 59 1166
= 6964 17
imp 6965 89
imp 417 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 89
imp 6939 6972
imp 6973 89
imp 6974 89
imp 6903 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6901 6989
imp 6990 89
imp 6896 6991
imp 6992 89
+ 267 351
= 6994 1045
imp 3067 1196
imp 2269 6996
imp 4792 6997
imp 6995 6998
imp 6993 6999
all 7000
all 7001
+ 1130 1
= 7003 1166
imp 7004 89
all 7005
imp 7006 89
= 341 0
imp 7007 7008
+ 1166 1
= 7010 1129
imp 7011 89
all 7012
imp 7013 89
+ 1121 112
= 7015 2523
v n21
= 169 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 306
all 7022
all 7023
s 6792
* 7025 5
s 7026
= 311 7027
imp 7028 89
all 7029
imp 7030 89
* 1 7027
+ 7032 248
= 17 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7031 7038
imp 7039 89
imp 7040 89
imp 7024 7041
imp 7042 89
imp 7043 89
imp 266 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
= 350 6914
imp 7053 89
all 7054
imp 7055 89
+ 6919 127
= 17 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7056 7062
imp 7063 89
imp 7064 89
imp 6911 7065
imp 7066 89
imp 7067 89
imp 266 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
* 59 1129
= 7077 17
imp 7078 89
imp 417 7079
imp 7080 89
imp 7081 89
imp 7076 7082
imp 7083 89
imp 7084 89
imp 7052 7085
imp 7086 89
imp 7087 89
imp 7016 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7014 7102
imp 7103 89
imp 7009 7104
imp 7105 89
imp 417 6652
imp 2558 7107
imp 5558 7108
imp 6650 7109
imp 7106 7110
all 7111
all 7112
all 7113
+ 2531 1
= 7115 1129
imp 7116 89
all 7117
imp 7118 89
imp 7119 1112
+ 1129 1
= 7121 1158
imp 7122 89
all 7123
imp 7124 89
+ 2523 112
= 7126 2709
v n22
= 169 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 306
all 7133
all 7134
s 6904
* 7136 5
s 7137
= 311 7138
imp 7139 89
all 7140
imp 7141 89
* 1 7138
+ 7143 248
= 17 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7142 7149
imp 7150 89
imp 7151 89
imp 7135 7152
imp 7153 89
imp 7154 89
imp 266 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
= 350 7027
imp 7164 89
all 7165
imp 7166 89
+ 7032 127
= 17 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 7175 89
imp 7024 7176
imp 7177 89
imp 7178 89
imp 266 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 1200
imp 7188 89
imp 7189 89
imp 7163 7190
imp 7191 89
imp 7192 89
imp 7127 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7125 7207
imp 7208 89
imp 7120 7209
imp 7210 89
imp 2744 1453
imp 6716 7212
imp 6692 7213
imp 7211 7214
all 7215
all 7216
all 7217
all 7218
+ 2717 1
= 7220 389
imp 7221 89
all 7222
imp 7223 89
imp 7224 1112
= 1114 1121
imp 7226 89
all 7227
imp 7228 89
= 1119 2819
v n23
= 169 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 306
all 7236
all 7237
s 7017
* 7239 5
s 7240
= 311 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 248
= 17 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
imp 7254 89
imp 7238 7255
imp 7256 89
imp 7257 89
imp 266 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 1203
imp 7267 89
imp 7268 89
imp 7230 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7229 7283
imp 7284 89
imp 7225 7285
imp 7286 89
= 1043 1158
imp 6826 1454
imp 7288 7289
imp 7287 7290
all 7291
all 7292
all 7293
all 7294
all 7295
spec 1463 312 2453
spec 7296 351 7297
spec 7219 248 7298
spec 7114 127 7299
spec 7002 112 7300
spec 6889 17 7301
spec 6779 5 7302
mp 6680 7303 2453
mp 6639 7304 2453
mp 6638 7305 2453
mp 1806 7306 2453
mp 379 7307 2453
subst 6614 6529 112 7308 6610
subst 6528 6529 6525 6613 7309
imp 6643 6686
imp 2558 6722
imp 7312 89
imp 7313 89
imp 5558 7314
imp 7315 89
imp 7316 89
imp 6650 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 6649 7331
imp 7332 89
imp 7311 7333
imp 7334 89
imp 6685 6785
imp 2744 6832
imp 7337 89
imp 7338 89
imp 6716 7339
imp 7340 89
imp 7341 89
imp 6692 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 6691 7356
imp 7357 89
imp 7336 7358
imp 7359 89
* 492 351
= 7361 127
imp 6434 7362
imp 6638 7363
imp 6772 7364
imp 6748 7365
imp 7360 7366
imp 6784 6895
imp 2854 6969
imp 7369 89
imp 7370 89
imp 6826 7371
imp 7372 89
imp 7373 89
imp 6791 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 6790 7388
imp 7389 89
imp 7368 7390
imp 7391 89
= 1195 248
imp 3040 7393
imp 1194 7394
imp 6882 7395
imp 6858 7396
imp 7392 7397
all 7398
imp 6894 7008
imp 6963 7082
imp 7401 89
imp 7402 89
imp 6939 7403
imp 7404 89
imp 7405 89
imp 6903 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 6901 7420
imp 7421 89
imp 7400 7422
imp 7423 89
imp 3067 6652
imp 2269 7425
imp 4792 7426
imp 6995 7427
imp 7424 7428
all 7429
all 7430
= 267 0
imp 7007 7432
* 59 1158
= 7434 17
imp 7435 89
imp 417 7436
imp 7437 89
imp 7438 89
imp 7076 7439
imp 7440 89
imp 7441 89
imp 7052 7442
imp 7443 89
imp 7444 89
imp 7016 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7014 7459
imp 7460 89
imp 7433 7461
imp 7462 89
imp 417 6718
imp 2558 7464
imp 5558 7465
imp 6650 7466
imp 7463 7467
all 7468
all 7469
all 7470
spec 7219 389 7298
spec 7471 127 7472
spec 7431 112 7473
spec 7399 17 7474
spec 7367 5 7475
mp 7335 7476 2453
mp 6639 7477 2453
mp 6638 7478 2453
mp 1806 7479 2453
mp 379 7480 2453
subst 6527 112 6525 7310 7481
* 5 6556
= 1 6526
* 6537 389
spec 6605 389 6606
* 1 351
= 6526 7487
refl 6524
law 7489
subst 7488 69 6537 6596 7490
subst 6527 7485 7483 7486 7491
subst 7484 6524 7483 7492 7490
* 389 6537
* 351 6539
= 7495 1
* 5 6569
* 351 112
* 17 7498
= 7499 70
= 6519 7487
spec 66 389 2453
spec 7501 17 7502
refl 7497
law 7504
subst 7500 6569 6556 7503 7505
* 5 389
* 7507 17
* 17 351
* 7509 1
* 17 6519
= 7510 7511
spec 6563 389 6564
spec 7512 17 7513
* 389 5
* 7515 17
* 351 17
* 7517 112
= 7518 6571
spec 7501 5 7502
refl 7516
law 7521
subst 7519 7515 7507 7520 7522
= 1 7518
* 7517 1
* 351 70
= 7525 7526
* 312 5
* 7528 1
* 312 59
= 7529 7530
all 7531
spec 86 389 2453
spec 7532 5 7533
spec 7527 17 7534
subst 7524 7516 7494 7535 7522
subst 7496 7516 7508 7523 7536
subst 7496 7508 7497 7514 7537
subst 7496 7497 7483 7506 7538
= 6522 6519
* 389 69
refl 7541
law 7542
subst 7540 69 6537 6596 7543
subst 6523 7494 7483 7539 7544
subst 6523 7483 6524 7493 7545
subst 6523 6524 6525 7482 7546
subst 6521 69 193 2453 7547
mp 6506 6518 7548
mp 6503 2453 7549
intro 7550
gen 7551
mp 6445 6502 7552
intro 7553
dne 7554
mp 6442 2453 7555
intro 7556
gen 7557
mp 6440 6441 7558
intro 7559
dne 7560
mp 6438 2453 7561
intro 7562
gen 7563
mp 6436 6437 7564
intro 7565
dne 7566
mp 5060 2453 7567
intro 7568
gen 7569
mp 6436 6437 7570
intro 7571
dne 7572
mp 37 2453 7573
intro 7574
gen 7575
mp 1779 5081 7576
intro 7577
dne 7578
mp 104 2453 7579
intro 7580
spec 6048 1 6049
mp 1775 7582 2453
mp 1879 7583 2453
subst 3079 1 0 7584 3222
subst 3041 0 1 7585 6052
mp 104 2453 7586
intro 7587
mp 5059 7581 7588
intro 7589
dne 7590
intro 7591
intro 7592
gen 7593
gen 7594
gen 7595
gen 7596
mp 1885 6410 7597
intro 7598
mp 1742 2453 2453
intro 7600
intro 7601
mp 1765 2453 7602
intro 7603
dne 7604
mp 1741 7605 2453
intro 7606
intro 7607
gen 7608
gen 7609
gen 7610
mp 1771 7599 7611
intro 7612
imp 1378 483
all 7614
imp 1736 7615
all 7616
imp 1351 483
all 7618
ind 1736
spec 1353 1 2453
mp 1351 7621 2453
subst 3079 1 51 7622 3222
spec 474 0 2453
subst 483 51 1 7623 7624
intro 7625
gen 7626
mp 7619 7620 7627
= 169 352
imp 7629 89
all 7630
imp 7631 89
imp 7632 306
all 7633
all 7634
* 1653 5
s 7636
= 388 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 112
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
imp 7650 89
imp 7635 7651
imp 7652 89
imp 7653 89
imp 266 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 5 541
imp 7663 89
imp 417 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7662 7669
spec 1422 5 2453
spec 7670 1 7671
mp 1378 7672 2453
subst 2458 5 1413 2453 2971
= 470 387
imp 7675 89
all 7676
imp 7677 89
= 470 349
imp 7679 89
all 7680
imp 7681 89
= 470 796
imp 7683 89
all 7684
imp 7685 89
imp 483 7686
imp 7682 7687
spec 490 168 2453
spec 7688 1 7689
spec 474 17 2453
mp 7678 7690 7691
imp 417 483
spec 7693 1 2453
mp 1412 7694 2453
mp 483 7692 7695
subst 483 1413 5 7674 7696
intro 7697
mp 1414 2453 2453
intro 7699
intro 7700
mp 1416 2453 7701
intro 7702
dne 7703
mp 1414 7698 7704
intro 7705
mp 1412 2453 2453
intro 7707
intro 7708
mp 1416 2453 7709
intro 7710
dne 7711
mp 1412 7706 7712
intro 7713
mp 1417 7714 2453
mp 479 2453 7715
intro 7716
gen 7717
mp 1419 7673 7718
intro 7719
dne 7720
intro 7721
gen 7722
intro 7723
gen 7724
mp 7617 7628 7725
mp 1737 7613 7726
intro 7727
imp 5229 4417
imp 4659 4429
imp 7730 89
imp 7731 89
imp 4362 7732
imp 7733 89
imp 7734 89
imp 5236 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 5235 7749
imp 7750 89
imp 7729 7751
imp 7752 89
= 2057 0
imp 5357 7754
* 59 2222
= 7756 17
imp 7757 89
imp 417 7758
imp 7759 89
imp 7760 89
imp 5329 7761
imp 7762 89
imp 7763 89
imp 4730 7764
imp 7765 89
imp 7766 89
imp 5363 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 5362 7781
imp 7782 89
imp 7755 7783
imp 7784 89
imp 5487 4003
* 59 2217
= 7787 17
imp 7788 89
imp 417 7789
imp 7790 89
imp 7791 89
imp 5459 7792
imp 7793 89
imp 7794 89
imp 4891 7795
imp 7796 89
imp 7797 89
imp 5493 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 5492 7812
imp 7813 89
imp 7786 7814
imp 7815 89
* 310 1
* 391 7817
* 7818 247
* 352 17
= 7819 7820
* 313 112
s 7822
+ 7823 1
= 7824 4965
imp 7825 89
all 7826
imp 7827 89
+ 4970 7822
= 17 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7828 7834
imp 7835 89
imp 7836 89
imp 4963 7837
imp 7838 89
imp 7839 89
imp 266 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
* 1053 127
s 7849
+ 7850 1
= 7851 1933
imp 7852 89
all 7853
imp 7854 89
+ 1938 7849
= 17 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7855 7861
imp 7862 89
imp 7863 89
imp 1930 7864
imp 7865 89
imp 7866 89
imp 266 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
* 1521 248
s 7876
+ 7877 1
= 7878 1599
imp 7879 89
all 7880
imp 7881 89
+ 1604 7876
= 17 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7890 89
imp 1596 7891
imp 7892 89
imp 7893 89
imp 266 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
+ 390 310
= 7903 352
+ 352 390
= 7905 313
* 1486 389
s 7907
+ 7908 1
= 7909 1670
imp 7910 89
all 7911
imp 7912 89
+ 1675 7907
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
imp 7921 89
imp 1667 7922
imp 7923 89
imp 7924 89
imp 266 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
= 388 1933
imp 7934 89
all 7935
imp 7936 89
+ 1938 112
= 17 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
imp 7945 89
imp 1930 7946
imp 7947 89
imp 7948 89
imp 266 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
* 7820 1
* 7958 1696
= 7959 7822
= 5611 313
imp 7961 89
all 7962
imp 7963 89
= 1696 0
imp 7964 7965
= 4758 1053
imp 7967 89
all 7968
imp 7969 89
+ 1486 112
= 7971 1167
= 350 4866
imp 7973 89
all 7974
imp 7975 89
+ 4871 127
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
imp 7984 89
imp 4863 7985
imp 7986 89
imp 7987 89
imp 266 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
* 59 2496
= 7997 17
imp 7998 89
imp 417 7999
imp 8000 89
imp 8001 89
imp 7996 8002
imp 8003 89
imp 8004 89
imp 5657 8005
imp 8006 89
imp 8007 89
imp 7972 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 7970 8022
imp 8023 89
imp 7966 8024
imp 8025 89
imp 7960 8026
imp 7957 8027
imp 7902 8028
imp 7933 8029
imp 7906 8030
+ 313 352
= 8032 1053
* 1167 351
s 8034
+ 8035 1
= 8036 4337
imp 8037 89
all 8038
imp 8039 89
+ 4342 8034
= 17 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8040 8046
imp 8047 89
imp 8048 89
imp 4334 8049
imp 8050 89
imp 8051 89
imp 266 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
= 388 1599
imp 8061 89
all 8062
imp 8063 89
+ 1604 112
= 17 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
imp 8072 89
imp 1596 8073
imp 8074 89
imp 8075 89
imp 266 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
= 4424 7849
+ 1597 1
= 8086 1053
imp 8087 89
all 8088
imp 8089 89
= 2337 0
imp 8090 8091
= 5524 1521
imp 8093 89
all 8094
imp 8095 89
+ 1167 112
= 8097 1130
= 169 6912
imp 8099 89
all 8100
imp 8101 89
imp 8102 306
all 8103
all 8104
s 2827
* 8106 5
s 8107
= 311 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 248
= 17 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
imp 8121 89
imp 8105 8122
imp 8123 89
imp 8124 89
imp 266 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
= 350 5632
imp 8134 89
all 8135
imp 8136 89
+ 5637 127
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 5629 8146
imp 8147 89
imp 8148 89
imp 266 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
* 59 2682
= 8158 17
imp 8159 89
imp 417 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 89
imp 8133 8166
imp 8167 89
imp 8168 89
imp 8098 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8096 8183
imp 8184 89
imp 8092 8185
imp 8186 89
imp 8085 8187
imp 8084 8188
imp 4659 8189
imp 8060 8190
imp 8033 8191
all 8192
+ 1053 313
= 8194 1521
= 388 1670
imp 8196 89
all 8197
imp 8198 89
+ 1675 112
= 17 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
imp 8207 89
imp 1667 8208
imp 8209 89
imp 8210 89
imp 266 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
+ 1668 1
= 8220 1521
imp 8221 89
all 8222
imp 8223 89
= 2222 0
imp 8224 8225
= 6681 1486
imp 8227 89
all 8228
imp 8229 89
+ 1130 112
= 8231 2531
= 169 7025
imp 8233 89
all 8234
imp 8235 89
imp 8236 306
all 8237
all 8238
s 5622
* 8240 5
s 8241
= 311 8242
imp 8243 89
all 8244
imp 8245 89
* 1 8242
+ 8247 248
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8246 8253
imp 8254 89
imp 8255 89
imp 8239 8256
imp 8257 89
imp 8258 89
imp 266 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
= 350 8108
imp 8268 89
all 8269
imp 8270 89
+ 8113 127
= 17 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 8279 89
imp 8105 8280
imp 8281 89
imp 8282 89
imp 266 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
* 59 2792
= 8292 17
imp 8293 89
imp 417 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 8267 8300
imp 8301 89
imp 8302 89
imp 8232 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8230 8317
imp 8318 89
imp 8226 8319
imp 8320 89
imp 7757 8321
imp 8219 8322
imp 5329 8323
imp 4730 8324
imp 8195 8325
all 8326
all 8327
+ 4335 1
= 8329 1486
imp 8330 89
all 8331
imp 8332 89
= 2217 0
imp 8333 8334
= 6780 1167
imp 8336 89
all 8337
imp 8338 89
+ 2531 112
= 8340 2717
= 169 7136
imp 8342 89
all 8343
imp 8344 89
imp 8345 306
all 8346
all 8347
s 6912
* 8349 5
s 8350
= 311 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 248
= 17 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
imp 8364 89
imp 8348 8365
imp 8366 89
imp 8367 89
imp 266 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
= 350 8242
imp 8377 89
all 8378
imp 8379 89
+ 8247 127
= 17 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
imp 8388 89
imp 8239 8389
imp 8390 89
imp 8391 89
imp 266 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
+ 1166 1045
* 59 8401
= 8402 17
imp 8403 89
imp 417 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 89
imp 8376 8410
imp 8411 89
imp 8412 89
imp 8341 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8339 8427
imp 8428 89
imp 8335 8429
imp 8430 89
imp 7788 8431
imp 417 8432
imp 5459 8433
imp 4891 8434
imp 5493 8435
all 8436
all 8437
all 8438
+ 4703 1
= 8440 1167
imp 8441 89
all 8442
imp 8443 89
imp 8444 1112
= 6890 1130
imp 8446 89
all 8447
imp 8448 89
+ 2717 112
= 8450 2827
= 169 7239
imp 8452 89
all 8453
imp 8454 89
imp 8455 306
all 8456
all 8457
s 7025
* 8459 5
s 8460
= 311 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 248
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8474 89
imp 8458 8475
imp 8476 89
imp 8477 89
imp 266 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
= 350 8351
imp 8487 89
all 8488
imp 8489 89
+ 8356 127
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8490 8496
imp 8497 89
imp 8498 89
imp 8348 8499
imp 8500 89
imp 8501 89
imp 266 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 1200
imp 8511 89
imp 8512 89
imp 8486 8513
imp 8514 89
imp 8515 89
imp 8451 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8449 8530
imp 8531 89
imp 8445 8532
imp 8533 89
imp 1106 8534
imp 417 8535
imp 7996 8536
imp 5657 8537
imp 7972 8538
all 8539
all 8540
all 8541
all 8542
= 1043 1130
+ 4864 1
= 8545 389
imp 8546 89
all 8547
imp 8548 89
imp 8549 1112
= 1114 2531
imp 8551 89
all 8552
imp 8553 89
= 1119 5622
s 7128
= 169 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 306
all 8561
all 8562
s 7136
* 8564 5
s 8565
= 311 8566
imp 8567 89
all 8568
imp 8569 89
* 1 8566
+ 8571 248
= 17 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8570 8577
imp 8578 89
imp 8579 89
imp 8563 8580
imp 8581 89
imp 8582 89
imp 266 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 1203
imp 8592 89
imp 8593 89
imp 8555 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8554 8608
imp 8609 89
imp 8550 8610
imp 8611 89
imp 1106 8612
imp 417 8613
imp 1104 8614
imp 8133 8615
imp 8544 8616
all 8617
all 8618
all 8619
all 8620
all 8621
spec 1235 352 2453
spec 8622 390 8623
spec 8543 247 8624
spec 8439 310 8625
spec 8328 7820 8626
spec 8193 391 8627
spec 8031 7817 8628
= 7905 1
+ 390 248
s 8631
+ 352 389
s 8633
= 8634 193
refl 8632
law 8636
subst 8635 8631 351 2453 8637
+ 248 389
+ 51 8639
+ 51 8640
= 1 8634
= 8634 1
+ 8640 51
+ 389 351
+ 51 8645
+ 8646 51
= 8647 1
+ 8639 51
+ 51 8649
+ 8645 51
+ 51 8651
= 8652 470
= 8651 1
+ 51 389
+ 248 8655
+ 389 470
+ 51 1114
= 8657 8658
+ 351 8
+ 5 2239
= 8660 8661
all 8662
spec 34 248 2453
spec 8663 51 8664
spec 8659 389 8665
+ 389 51
+ 248 8667
+ 351 51
+ 389 8669
= 8670 1114
+ 1 351
= 2239 8672
spec 15 389 2453
spec 8673 51 8674
refl 8668
law 8676
subst 8671 8667 8655 8675 8677
+ 8645 1
+ 389 2239
= 8679 8680
+ 351 5
+ 8682 1
= 8683 8660
all 8684
spec 23 248 2453
spec 8685 389 8686
spec 8681 51 8687
subst 8654 8668 8656 8678 8688
subst 8654 8656 8640 8666 8689
refl 8650
law 8691
subst 8653 8649 8640 8690 8692
+ 8646 1
+ 51 8679
= 8694 8695
+ 3635 1
+ 51 8
= 8697 8698
all 8699
spec 23 51 2453
spec 8700 8639 8701
spec 8696 51 8702
subst 8648 8650 8641 8693 8703
s 8640
= 1 8647
+ 8640 0
s 8707
+ 8646 0
s 8709
= 8710 193
add0 8640
law 8712
refl 8708
law 8714
subst 8711 8707 8640 8713 8715
addS 8640 0
law 8717
subst 8648 8708 8705 8716 8718
refl 8644
law 8720
subst 8706 8644 8705 8719 8721
= 8633 1
+ 8655 248
+ 51 351
+ 8725 389
= 8726 1
+ 51 2337
+ 51 2222
= 8729 470
spec 8673 248 8674
refl 8728
law 8732
subst 8730 2337 8639 8731 8733
+ 8725 1
+ 51 2239
= 8735 8736
spec 8700 389 8701
spec 8737 248 8738
subst 8727 8728 8640 8734 8739
+ 1 389
= 8633 8741
= 352 1
= 1 8669
= 8669 1
+ 389 0
s 8746
+ 351 0
s 8748
= 8749 193
add0 389
law 8751
refl 8747
law 8753
subst 8750 8746 389 8752 8754
addS 389 0
law 8756
subst 8745 8747 390 8755 8757
refl 8667
law 8759
subst 8744 8667 390 8758 8760
subst 8743 8667 8655 8675 8761
refl 8631
law 8763
subst 8742 390 8655 8762 8764
subst 8723 8724 8640 8740 8765
subst 8635 8631 8640 8766 8637
subst 8643 8705 8644 8722 8767
subst 8643 8644 8641 8704 8768
subst 8642 8632 8641 8769 8637
+ 51 248
+ 8655 8771
+ 8725 8655
= 8773 1
+ 389 8771
+ 51 8775
+ 351 8655
+ 51 8777
= 8778 470
= 8777 1
+ 351 470
= 8781 8736
+ 312 8
+ 5 2516
= 8783 8784
all 8785
spec 34 389 2453
spec 8786 51 8787
spec 8782 248 8788
subst 8780 8728 8640 8734 8789
refl 8776
law 8791
subst 8779 8775 8640 8790 8792
spec 8737 8771 8738
subst 8774 8776 8641 8793 8794
+ 8655 310
+ 8725 390
= 8797 8735
= 390 1
+ 248 51
= 1114 8741
spec 15 248 2453
spec 8801 51 8802
= 1 8667
= 8667 1
+ 248 0
s 8806
= 8747 193
add0 248
law 8809
refl 8807
law 8811
subst 8808 8806 248 8810 8812
addS 248 0
law 8814
subst 8805 8807 310 8813 8815
refl 8800
law 8817
subst 8804 8800 310 8816 8818
subst 8799 8800 8771 8803 8819
refl 8796
law 8821
subst 8798 310 8771 8820 8822
+ 1 390
= 7905 8824
refl 7903
law 8826
subst 8825 390 8655 8762 8827
subst 8630 8796 8772 8823 8828
subst 8630 8772 8641 8795 8829
subst 8630 8641 8632 8770 8830
subst 8630 8632 352 8638 8831
mp 7904 8629 8832
= 388 1488
imp 8834 89
all 8835
imp 8836 89
+ 1493 112
= 17 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8837 8843
imp 8844 89
imp 8845 89
imp 1485 8846
imp 8847 89
imp 8848 89
imp 266 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
* 1486 112
s 8858
+ 8859 1
= 8860 1670
imp 8861 89
all 8862
imp 8863 89
+ 1675 8858
= 17 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8864 8870
imp 8871 89
imp 8872 89
imp 1667 8873
imp 8874 89
imp 8875 89
imp 266 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8857 8884
spec 1037 351 2453
spec 8885 17 8886
mp 1806 8887 2453
mp 7902 8833 8888
* 1521 112
s 8890
+ 8891 1
= 8892 1599
imp 8893 89
all 8894
imp 8895 89
+ 1604 8890
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
imp 8904 89
imp 1596 8905
imp 8906 89
imp 8907 89
imp 266 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 3067 8916
spec 1037 389 2453
spec 8917 5 8918
mp 1830 8919 2453
mp 7875 8889 8920
* 1053 112
s 8922
+ 8923 1
= 8924 1933
imp 8925 89
all 8926
imp 8927 89
+ 1938 8922
= 17 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8928 8934
imp 8935 89
imp 8936 89
imp 1930 8937
imp 8938 89
imp 8939 89
imp 266 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 3040 8948
spec 1037 248 2453
spec 8949 1 8950
mp 6434 8951 2453
mp 7848 8921 8952
* 7820 391
* 8954 1696
= 8955 1
* 5 7817
* 8957 127
* 390 8958
* 391 1
* 8960 112
* 310 8961
+ 8959 8962
* 17 391
* 8964 248
* 352 8965
* 7820 5
* 8967 127
* 390 8968
+ 8966 8969
= 8970 1
* 390 17
* 310 17
+ 8972 8973
* 352 112
* 390 112
+ 8975 8976
* 193 112
= 8977 8978
= 1 312
= 1 8633
subst 8981 8631 351 2453 8764
refl 351
law 8983
subst 8980 351 8631 8982 8984
= 8977 1
+ 6532 6556
+ 17 8987
+ 17 8988
* 8632 17
* 8634 112
= 1 8991
= 8991 1
* 8641 17
+ 51 8646
* 8995 112
= 8996 1
* 51 17
* 8640 17
+ 8998 8999
* 51 112
* 8646 112
+ 9001 9002
= 9003 1
+ 17 8999
+ 112 9002
= 9006 113
= 9002 1
* 8639 17
+ 8998 9009
* 8645 112
+ 9001 9011
= 9012 1
+ 17 9009
+ 112 9011
= 9015 113
= 9011 1
+ 6542 6569
+ 6544 7498
= 9019 1
+ 6532 6569
* 112 389
+ 9022 7498
+ 9022 1
= 9023 9024
refl 9021
law 9026
subst 9025 6569 6556 7503 9027
+ 1 7498
= 9019 9029
refl 9018
law 9031
subst 9030 6542 6532 6550 9032
subst 9020 9021 8987 9028 9033
* 8645 1
+ 6520 6519
= 9035 9036
* 8682 1
+ 6519 59
= 9038 9039
all 9040
spec 80 248 2453
spec 9041 389 9042
spec 9037 17 9043
subst 9017 9018 8987 9034 9044
refl 9014
law 9046
subst 9016 9009 8987 9045 9047
+ 1 9011
= 9012 9049
spec 56 17 2453
refl 9010
law 9052
subst 9050 8998 17 9051 9053
subst 9013 9014 8988 9048 9054
* 8646 1
+ 55 9035
= 9056 9057
* 3635 1
+ 55 59
= 9059 9060
all 9061
spec 80 51 2453
spec 9062 8639 9063
spec 9058 17 9064
subst 9008 9010 8988 9055 9065
refl 9005
law 9067
subst 9007 8999 8988 9066 9068
+ 1 9002
= 9003 9070
refl 9000
law 9072
subst 9071 8998 17 9051 9073
subst 9004 9005 8989 9069 9074
* 8995 1
+ 55 9056
= 9076 9077
spec 9062 8640 9063
spec 9078 17 9079
subst 8997 9000 8989 9075 9080
= 8991 6571
refl 8990
law 9083
subst 9082 8632 8641 8769 9084
subst 8993 8994 8989 9081 9085
subst 8992 8990 8989 9086 9084
+ 17 6556
+ 17 6532
+ 9088 9089
* 112 351
+ 112 9091
+ 112 9022
+ 9092 9093
= 9094 1
+ 6556 9089
+ 17 9096
+ 9091 9093
+ 112 9098
= 9099 113
= 9098 1
+ 6556 6532
+ 17 9102
+ 9091 9022
+ 112 9104
= 9105 113
+ 9091 1
+ 1 9091
= 9107 9108
spec 15 6556 2453
spec 9109 6532 9110
refl 9103
law 9112
subst 9106 9102 8987 9111 9113
+ 9091 113
+ 112 9107
= 9115 9116
* 127 312
+ 9118 8
+ 9118 1
+ 5 9120
= 9119 9121
all 9122
spec 34 6556 2453
spec 9123 17 9124
spec 9117 6532 9125
subst 9101 9103 8988 9114 9126
refl 9097
law 9128
subst 9100 9096 8988 9127 9129
+ 9092 1
= 9131 9116
+ 127 5
+ 9133 1
+ 127 8
= 9134 9135
all 9136
spec 23 17 2453
spec 9137 6556 9138
spec 9132 9089 9139
subst 9095 9097 8989 9130 9140
+ 9088 8973
+ 9092 8976
= 9143 9131
= 8976 1
* 8771 17
* 8655 112
= 9147 1
+ 8998 6542
+ 9001 6544
= 9150 1
+ 17 6542
+ 112 6544
= 9153 113
refl 9152
law 9155
subst 9154 6542 6532 6550 9156
+ 1 6544
= 9150 9158
refl 9149
law 9160
subst 9159 8998 17 9051 9161
subst 9151 9152 9089 9157 9162
* 8655 1
+ 55 6520
= 9164 9165
spec 9062 248 9063
spec 9166 17 9167
subst 9148 9149 9089 9163 9168
= 8976 6571
refl 8973
law 9171
subst 9170 310 8771 8820 9172
subst 9145 9146 9089 9169 9173
refl 9142
law 9175
subst 9144 8973 9089 9174 9176
+ 1 8976
= 8977 9178
= 8975 1
* 8655 17
* 8725 112
= 9182 1
+ 8998 6569
+ 9001 7498
= 9185 1
+ 17 6569
+ 112 7498
= 9188 113
refl 9187
law 9190
subst 9189 6569 6556 7503 9191
= 9185 9029
refl 9184
law 9194
subst 9193 8998 17 9051 9195
subst 9186 9187 9088 9192 9196
* 8725 1
+ 55 6519
= 9198 9199
spec 9062 389 9063
spec 9200 17 9201
subst 9183 9184 9088 9197 9202
= 8975 6571
refl 8972
law 9205
subst 9204 390 8655 8762 9206
subst 9180 9181 9088 9203 9207
refl 8974
law 9209
subst 9179 8972 9088 9208 9210
subst 8986 9142 9090 9177 9211
subst 8986 9090 8989 9141 9212
subst 8986 8989 8990 9087 9213
subst 8979 8631 351 8985 9214
* 352 1
+ 9216 8969
= 9217 8977
= 1 8965
+ 389 310
= 9220 351
imp 5397 1112
imp 4792 6307
imp 9223 89
imp 9224 89
imp 5403 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 5402 9239
imp 9240 89
imp 9222 9241
imp 9242 89
+ 351 390
= 9244 312
* 70 248
= 9246 112
imp 7957 9247
imp 1806 9248
imp 6638 9249
imp 9245 9250
imp 6680 9251
+ 312 352
= 9253 341
= 2141 127
imp 8084 9255
imp 2387 9256
imp 6772 9257
imp 9254 9258
imp 6746 9259
all 9260
+ 341 313
= 9262 267
imp 8219 3083
imp 1194 9264
imp 1157 9265
imp 9263 9266
imp 6856 9267
all 9268
all 9269
imp 417 1196
imp 2269 9271
imp 4792 9272
imp 5403 9273
imp 6993 9274
all 9275
all 9276
all 9277
imp 7007 1112
imp 7076 1200
imp 9280 89
imp 9281 89
imp 7052 9282
imp 9283 89
imp 9284 89
imp 7016 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 7014 9299
imp 9300 89
imp 9279 9301
imp 9302 89
imp 2558 1453
imp 5558 9304
imp 6650 9305
imp 9303 9306
all 9307
all 9308
all 9309
all 9310
= 7115 389
imp 9312 89
all 9313
imp 9314 89
imp 9315 1112
= 1114 1158
imp 9317 89
all 9318
imp 9319 89
= 1119 2709
imp 7163 1203
imp 9322 89
imp 9323 89
imp 9321 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9320 9338
imp 9339 89
imp 9316 9340
imp 9341 89
= 1043 1129
imp 6716 1454
imp 9343 9344
imp 9342 9345
all 9346
all 9347
all 9348
all 9349
all 9350
spec 1463 351 2453
spec 9351 389 9352
spec 9311 127 9353
spec 9278 310 9354
spec 9270 17 9355
spec 9261 5 9356
spec 9252 7817 9357
mp 9243 9358 2453
= 9244 1
subst 8981 8631 8640 8766 8764
= 9244 2239
refl 9220
law 9363
subst 9362 310 8771 8820 9364
subst 9360 8775 8640 8790 9365
subst 9360 8640 8631 9361 9366
subst 9360 8631 351 2453 9367
mp 9221 9359 9368
mp 1806 9369 2453
mp 1830 9370 2453
mp 7848 9371 8952
refl 8958
law 9373
subst 9219 8958 17 9372 9374
* 390 1
+ 8975 9376
= 9377 8977
= 1 8968
= 8631 351
imp 5428 3080
imp 5459 3087
imp 9382 89
imp 9383 89
imp 4792 9384
imp 9385 89
imp 9386 89
imp 5435 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 5433 9401
imp 9402 89
imp 9381 9403
imp 9404 89
= 5524 313
imp 9406 89
all 9407
imp 9408 89
imp 9409 1112
= 4758 341
imp 9411 89
all 9412
imp 9413 89
= 7971 1166
imp 7996 1200
imp 9416 89
imp 9417 89
imp 5558 9418
imp 9419 89
imp 9420 89
imp 9415 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9414 9435
imp 9436 89
imp 9410 9437
imp 9438 89
= 8633 312
* 7958 127
= 9441 112
imp 3040 9442
imp 7902 9443
imp 6638 9444
imp 9440 9445
imp 9439 9446
= 6681 1053
imp 9448 89
all 9449
imp 9450 89
imp 9451 6644
= 5524 267
imp 9453 89
all 9454
imp 9455 89
= 8097 1129
imp 8157 6656
imp 9458 89
imp 9459 89
imp 6716 9460
imp 9461 89
imp 9462 89
imp 9457 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9456 9477
imp 9478 89
imp 9452 9479
imp 9480 89
+ 313 351
= 9482 341
= 1549 127
imp 3067 9484
imp 4659 9485
imp 6772 9486
imp 9483 9487
imp 9481 9488
all 9489
= 6780 1521
imp 9491 89
all 9492
imp 9493 89
imp 9494 6686
= 6681 1045
imp 9496 89
all 9497
imp 9498 89
= 8231 1158
imp 8291 6722
imp 9501 89
imp 9502 89
imp 6826 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9499 9520
imp 9521 89
imp 9495 9522
imp 9523 89
+ 1053 312
= 9525 267
imp 8857 2142
imp 5329 9527
imp 1157 9528
imp 9526 9529
imp 9524 9530
all 9531
all 9532
= 6890 1486
imp 9534 89
all 9535
imp 9536 89
imp 9537 6785
= 6780 1166
imp 9539 89
all 9540
imp 9541 89
= 8340 1121
imp 8400 6832
imp 9544 89
imp 9545 89
imp 6939 9546
imp 9547 89
imp 9548 89
imp 9543 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9542 9563
imp 9564 89
imp 9538 9565
imp 9566 89
imp 417 3083
imp 5459 9568
imp 4792 9569
imp 5435 9570
imp 9567 9571
all 9572
all 9573
all 9574
= 7003 1167
imp 9576 89
all 9577
imp 9578 89
imp 9579 1112
= 6890 1129
imp 9581 89
all 9582
imp 9583 89
= 8450 2523
imp 7052 8513
imp 9586 89
imp 9587 89
imp 9585 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9584 9602
imp 9603 89
imp 9580 9604
imp 9605 89
imp 7996 1453
imp 5558 9607
imp 9415 9608
imp 9606 9609
all 9610
all 9611
all 9612
all 9613
spec 9351 390 9352
spec 9614 112 9615
spec 9575 248 9616
spec 9533 17 9617
spec 9490 391 9618
spec 9447 1 9619
mp 9405 9620 2453
mp 9380 9621 2453
mp 1806 9622 2453
mp 7875 9623 8920
mp 6434 9624 2453
refl 8961
law 9626
subst 9379 8961 17 9625 9627
subst 9378 17 8961 9628 9210
subst 9218 17 8958 9375 9629
subst 8971 8974 7820 9215 9630
* 5 112
* 1 9632
* 112 248
* 5 9634
* 1 9635
* 248 389
* 112 9637
* 5 9638
* 1 9639
* 5 9022
* 1 9641
* 5 127
* 1 9643
* 127 248
* 5 9645
* 1 9646
* 127 9637
* 5 9648
* 1 9649
* 127 389
* 5 9651
* 1 9652
+ 9650 9653
+ 9647 9654
+ 9644 9655
+ 9642 9656
+ 9640 9657
+ 9636 9658
+ 9633 9659
= 1 8970
+ 9640 9642
+ 9636 9662
+ 9633 9663
+ 9656 9664
* 17 9637
* 5 9666
* 389 351
* 248 9668
* 17 9669
* 5 9670
* 248 351
* 17 9672
* 5 9673
+ 9671 9674
+ 9667 9675
+ 6533 9676
* 17 127
* 5 9678
* 17 9651
* 5 9680
* 127 9668
* 17 9682
* 5 9683
* 127 351
* 17 9685
* 5 9686
+ 9684 9687
+ 9681 9688
+ 9679 9689
+ 9677 9690
= 9691 1
+ 9642 9655
+ 9640 9693
+ 9636 9694
+ 9633 9695
+ 9644 9696
+ 9687 9676
+ 9684 9698
+ 9681 9699
+ 9679 9700
+ 6533 9701
= 9702 1
+ 9644 9695
+ 9633 9704
+ 6533 9700
+ 9679 9706
+ 9679 1
= 9707 9708
= 9706 1
+ 9644 9694
+ 9636 9711
+ 6533 9699
+ 9681 9713
+ 9681 1
= 9714 9715
= 9713 1
+ 9644 9693
+ 9640 9718
+ 6533 9698
+ 9684 9720
+ 9684 1
= 9721 9722
+ 9687 1
+ 6533 9724
+ 6533 1
+ 9687 9726
= 9725 9727
* 17 9022
+ 9729 8
+ 9729 1
+ 5 9731
= 9730 9732
all 9733
spec 34 9644 2453
spec 9734 9642 9735
spec 9728 9655 9736
refl 9719
law 9738
subst 9723 9718 9657 9737 9739
+ 6533 9722
+ 9684 9726
= 9741 9742
spec 9734 9640 9735
spec 9743 9693 9744
subst 9717 9719 9658 9740 9745
refl 9712
law 9747
subst 9716 9711 9658 9746 9748
+ 6533 9715
+ 9681 9726
= 9750 9751
spec 9734 9636 9735
spec 9752 9694 9753
subst 9710 9712 9659 9749 9754
refl 9705
law 9756
subst 9709 9704 9659 9755 9757
+ 6533 9708
+ 9679 9726
= 9759 9760
spec 9734 9633 9735
spec 9761 9695 9762
subst 9703 9705 9660 9758 9763
+ 9655 9664
+ 9644 9765
+ 9676 9690
+ 6533 9767
= 9768 9726
= 9767 1
+ 9642 9654
+ 9640 9771
+ 9636 9772
+ 9633 9773
+ 9647 9774
+ 9687 9675
+ 9684 9776
+ 9681 9777
+ 9679 9778
+ 9667 9779
= 9780 1
+ 9647 9773
+ 9633 9782
+ 9667 9778
+ 9679 9784
= 9785 9708
= 9784 1
+ 9647 9772
+ 9636 9788
+ 9667 9777
+ 9681 9790
= 9791 9715
= 9790 1
+ 9647 9771
+ 9640 9794
+ 9667 9776
+ 9684 9796
= 9797 9722
+ 9667 9724
+ 9667 1
+ 9687 9800
= 9799 9801
* 112 9668
* 17 9803
+ 9804 8
+ 9804 1
+ 5 9806
= 9805 9807
all 9808
spec 34 9647 2453
spec 9809 9642 9810
spec 9802 9654 9811
refl 9795
law 9813
subst 9798 9794 9693 9812 9814
+ 9667 9722
+ 9684 9800
= 9816 9817
spec 9809 9640 9810
spec 9818 9771 9819
subst 9793 9795 9694 9815 9820
refl 9789
law 9822
subst 9792 9788 9694 9821 9823
+ 9667 9715
+ 9681 9800
= 9825 9826
spec 9809 9636 9810
spec 9827 9772 9828
subst 9787 9789 9695 9824 9829
refl 9783
law 9831
subst 9786 9782 9695 9830 9832
+ 9667 9708
+ 9679 9800
= 9834 9835
spec 9809 9633 9810
spec 9836 9773 9837
subst 9781 9783 9696 9833 9838
+ 9654 9664
+ 9647 9840
+ 9675 9690
+ 9667 9842
= 9843 9800
= 9842 1
+ 9642 9653
+ 9640 9846
+ 9636 9847
+ 9633 9848
+ 9650 9849
+ 9687 9674
+ 9684 9851
+ 9681 9852
+ 9679 9853
+ 9671 9854
= 9855 1
+ 9650 9848
+ 9633 9857
+ 9671 9853
+ 9679 9859
= 9860 9708
= 9859 1
+ 9650 9847
+ 9636 9863
+ 9671 9852
+ 9681 9865
= 9866 9715
= 9865 1
+ 9650 9846
+ 9640 9869
+ 9671 9851
+ 9684 9871
= 9872 9722
+ 9671 9724
+ 9671 1
+ 9687 9875
= 9874 9876
* 351 312
* 389 9878
* 112 9879
* 17 9880
+ 9881 8
+ 9881 1
+ 5 9883
= 9882 9884
all 9885
spec 34 9650 2453
spec 9886 9642 9887
spec 9877 9653 9888
refl 9870
law 9890
subst 9873 9869 9771 9889 9891
+ 9671 9722
+ 9684 9875
= 9893 9894
spec 9886 9640 9887
spec 9895 9846 9896
subst 9868 9870 9772 9892 9897
refl 9864
law 9899
subst 9867 9863 9772 9898 9900
+ 9671 9715
+ 9681 9875
= 9902 9903
spec 9886 9636 9887
spec 9904 9847 9905
subst 9862 9864 9773 9901 9906
refl 9858
law 9908
subst 9861 9857 9773 9907 9909
+ 9671 9708
+ 9679 9875
= 9911 9912
spec 9886 9633 9887
spec 9913 9848 9914
subst 9856 9858 9774 9910 9915
+ 9653 9664
+ 9650 9917
+ 9674 9690
+ 9671 9919
= 9920 9875
= 9919 1
+ 9653 9663
+ 9633 9923
+ 9674 9689
+ 9679 9925
= 9926 9708
= 9925 1
+ 9653 9662
+ 9636 9929
+ 9674 9688
+ 9681 9931
= 9932 9715
= 9931 1
+ 9653 9642
+ 9640 9935
+ 9674 9687
+ 9684 9937
= 9938 9722
+ 9674 1
+ 1 9674
= 9940 9941
spec 15 9653 2453
spec 9942 9642 9943
refl 9936
law 9945
subst 9939 9935 9846 9944 9946
+ 9674 9722
+ 9684 9940
= 9948 9949
* 389 312
* 112 9951
* 17 9952
+ 9953 8
+ 9953 1
+ 5 9955
= 9954 9956
all 9957
spec 34 9653 2453
spec 9958 9640 9959
spec 9950 9642 9960
subst 9934 9936 9847 9947 9961
refl 9930
law 9963
subst 9933 9929 9847 9962 9964
+ 9674 9715
+ 9681 9940
= 9966 9967
spec 9958 9636 9959
spec 9968 9662 9969
subst 9928 9930 9848 9965 9970
refl 9924
law 9972
subst 9927 9923 9848 9971 9973
+ 9674 9708
+ 9679 9940
= 9975 9976
spec 9958 9633 9959
spec 9977 9663 9978
subst 9922 9924 9849 9974 9979
refl 9918
law 9981
subst 9921 9917 9849 9980 9982
+ 9675 1
+ 9671 9940
= 9984 9985
+ 9881 5
+ 9987 1
= 9988 9882
all 9989
spec 23 9650 2453
spec 9990 9653 9991
spec 9986 9664 9992
subst 9845 9918 9850 9983 9993
subst 9845 9850 9774 9916 9994
refl 9841
law 9996
subst 9844 9840 9774 9995 9997
+ 9676 1
+ 9667 9984
= 9999 10000
+ 9804 5
+ 10002 1
= 10003 9805
all 10004
spec 23 9647 2453
spec 10005 9654 10006
spec 10001 9664 10007
subst 9770 9841 9775 9998 10008
subst 9770 9775 9696 9839 10009
refl 9766
law 10011
subst 9769 9765 9696 10010 10012
+ 9677 1
+ 6533 9999
= 10014 10015
+ 9729 5
+ 10017 1
= 10018 9730
all 10019
spec 23 9644 2453
spec 10020 9655 10021
spec 10016 9664 10022
subst 9692 9766 9697 10013 10023
subst 9692 9697 9660 9764 10024
+ 9656 8962
+ 9677 8969
= 10027 10014
= 8969 1
+ 9633 9642
* 8771 10030
+ 9679 9687
* 8655 10032
= 10033 1
+ 9636 9640
+ 10030 10035
+ 9681 9684
+ 10032 10037
= 10038 1
+ 9642 10035
+ 9633 10040
+ 9687 10037
+ 9679 10042
= 10043 9708
= 10042 1
+ 9642 9640
+ 9636 10046
+ 9687 9684
+ 9681 10048
= 10049 9715
+ 1 9687
= 9724 10051
spec 15 9642 2453
spec 10052 9640 10053
refl 10047
law 10055
subst 10050 10046 9662 10054 10056
+ 9687 9715
+ 9681 9724
= 10058 10059
* 248 312
* 112 10061
* 17 10062
+ 10063 8
+ 10063 1
+ 5 10065
= 10064 10066
all 10067
spec 34 9642 2453
spec 10068 9636 10069
spec 10060 9640 10070
subst 10045 10047 9663 10057 10071
refl 10041
law 10073
subst 10044 10040 9663 10072 10074
+ 10032 1
+ 9679 9724
= 10076 10077
* 17 9634
+ 10079 5
+ 10080 1
+ 10079 8
= 10081 10082
all 10083
spec 23 9633 2453
spec 10084 9642 10085
spec 10078 10035 10086
subst 10039 10041 9664 10075 10087
* 51 10030
* 248 10030
+ 10089 10090
* 51 10032
* 389 10032
+ 10092 10093
= 10094 1
+ 10030 10090
+ 10032 10093
= 10097 10076
= 10093 1
* 248 9633
* 248 9642
+ 10100 10101
* 389 9679
* 389 9687
+ 10103 10104
= 10105 1
+ 9636 10101
+ 9681 10104
= 10108 9715
= 10104 1
* 248 9641
* 1 10111
* 389 9686
* 5 10113
= 10114 59
= 10113 1
* 248 9022
* 5 10117
* 389 9685
* 17 10119
= 10120 70
= 10119 1
* 9634 389
* 9651 1
* 127 6520
= 10124 10125
* 6567 1
* 248 59
= 10127 10128
all 10129
spec 86 112 2453
spec 10130 248 10131
spec 10126 389 10132
* 248 112
* 10134 389
* 389 127
* 10136 351
= 10137 7487
spec 6548 112 6549
refl 10135
law 10140
subst 10138 10134 9634 10139 10141
= 1 10137
* 10136 1
* 389 3077
= 10144 10145
spec 6585 112 6586
spec 10146 389 10147
subst 10143 10135 10117 10148 10141
subst 10122 10135 10123 10142 10149
subst 10122 10123 9638 10133 10150
refl 10118
law 10152
subst 10121 10117 9638 10151 10153
* 6554 9022
spec 6559 9022 6565
* 6567 9022
* 6569 9685
* 1 9685
= 10158 10159
refl 10157
law 10161
subst 10160 6567 6554 6573 10162
= 1 10158
spec 6580 9022 6587
subst 10164 10157 10111 10165 10162
subst 10116 10157 10155 10163 10166
subst 10116 10155 10118 10156 10167
subst 10116 10118 9639 10154 10168
refl 10112
law 10170
subst 10115 10111 9639 10169 10171
* 1 248
* 10173 9641
* 7507 1
* 5 6520
= 10175 10176
spec 86 1 2453
spec 85 248 10178
spec 10177 9641 10179
* 248 1
* 10181 9641
* 7515 9686
* 1 9686
= 10183 10184
spec 6548 1 6549
refl 10182
law 10187
subst 10185 10181 10173 10186 10188
= 1 10183
* 7515 1
* 389 59
= 10191 10192
spec 6585 1 6586
spec 10193 9641 10194
subst 10190 10182 10101 10195 10188
subst 10110 10182 10174 10189 10196
subst 10110 10174 10112 10180 10197
subst 10110 10112 9640 10172 10198
refl 10107
law 10200
subst 10109 10101 9640 10199 10201
+ 1 10104
= 10105 10203
= 10103 1
* 248 9632
* 1 10206
* 389 9678
* 5 10208
= 10209 59
= 10208 1
* 5 10134
* 17 10136
= 10213 70
refl 10212
law 10215
subst 10214 10134 9634 10139 10216
* 6554 112
spec 6559 112 6565
* 6567 112
* 6569 127
* 1 127
= 10221 10222
refl 10220
law 10224
subst 10223 6567 6554 6573 10225
= 1 10221
spec 6580 112 6587
subst 10227 10220 10206 10228 10225
subst 10211 10220 10218 10226 10229
subst 10211 10218 10212 10219 10230
subst 10211 10212 9635 10217 10231
refl 10207
law 10233
subst 10210 10206 9635 10232 10234
* 10173 9632
spec 10177 9632 10179
* 10181 9632
* 7515 9678
* 1 9678
= 10239 10240
refl 10238
law 10242
subst 10241 10181 10173 10186 10243
= 1 10239
spec 10193 9632 10194
subst 10245 10238 10100 10246 10243
subst 10205 10238 10236 10244 10247
subst 10205 10236 10207 10237 10248
subst 10205 10207 9636 10235 10249
refl 10102
law 10251
subst 10204 10100 9636 10250 10252
subst 10106 10107 10035 10202 10253
* 389 9708
+ 10103 6520
= 10255 10256
* 351 8
+ 6581 6519
= 10258 10259
all 10260
spec 74 248 2453
spec 10261 9633 10262
spec 10257 9642 10263
subst 10099 10102 10035 10254 10264
refl 10096
law 10266
subst 10098 10090 10035 10265 10267
+ 1 10093
= 10094 10269
= 10092 1
* 51 9633
* 51 9642
+ 10272 10273
* 51 9679
* 51 9687
+ 10275 10276
= 10277 1
+ 9633 10273
+ 9679 10276
= 10280 9708
spec 56 9642 2453
refl 10279
law 10283
subst 10281 10273 9642 10282 10284
+ 1 10276
= 10277 10286
spec 56 9633 2453
refl 10274
law 10289
subst 10287 10272 9633 10288 10290
subst 10278 10279 10030 10285 10291
* 51 9708
+ 10275 55
= 10293 10294
* 51 8
+ 252 55
= 10296 10297
all 10298
spec 74 51 2453
spec 10299 9633 10300
spec 10295 9642 10301
subst 10271 10274 10030 10292 10302
refl 10091
law 10304
subst 10270 10089 10030 10303 10305
subst 10095 10096 10036 10268 10306
spec 9166 10030 9167
subst 10034 10091 10036 10307 10308
subst 10034 10036 9664 10088 10309
* 8771 8961
* 8655 8968
= 10312 9164
= 8968 1
* 1 7507
+ 64 10315
* 10316 112
* 5 7509
+ 6537 10318
* 10319 127
= 10320 1
* 64 112
* 10315 112
+ 10322 10323
* 6537 127
* 10318 127
+ 10325 10326
= 10327 1
+ 9633 10323
+ 9679 10326
= 10330 9708
= 10326 1
* 7507 112
* 1 10333
* 7509 127
* 5 10335
= 10336 59
= 10335 1
* 5 6544
* 351 127
* 17 10340
= 10341 70
spec 7501 112 7502
refl 10339
law 10344
subst 10342 6544 9022 10343 10345
spec 7512 112 7513
subst 10338 10339 9641 10346 10347
refl 10334
law 10349
subst 10337 10333 9641 10348 10350
* 10318 1
* 5 7510
= 10352 10353
spec 85 7507 10178
spec 10354 112 10355
subst 10332 10334 9642 10351 10356
refl 10329
law 10358
subst 10331 10323 9642 10357 10359
+ 1 10326
= 10327 10361
* 6537 1
* 5 70
= 10363 10364
spec 85 5 10178
spec 10365 112 10366
refl 10324
law 10368
subst 10362 10322 9633 10367 10369
subst 10328 10329 10030 10360 10370
* 10319 1
+ 10363 10352
= 10372 10373
+ 6539 5
* 10375 1
+ 6603 59
= 10376 10377
all 10378
spec 80 64 2453
spec 10379 10315 10380
spec 10374 112 10381
subst 10321 10324 10030 10371 10382
= 8968 10222
= 8967 1
+ 5 7507
* 10386 1
+ 17 7509
* 10388 5
= 10389 1
+ 59 10175
* 7509 5
+ 69 10392
= 10393 1
+ 64 10175
+ 6537 10392
+ 6537 1
= 10396 10397
= 10392 1
* 5 6547
* 5 351
* 17 10401
= 10402 1
* 64 389
spec 10365 389 10366
* 69 351
= 10406 7487
* 1 17
= 70 10408
spec 66 5 2453
spec 10409 1 10410
refl 2141
law 10412
subst 10407 59 64 10411 10413
= 1 10406
spec 6563 1 6564
spec 84 389 10416
subst 10415 2141 10400 10417 10413
subst 10403 2141 10404 10414 10418
subst 10403 10404 10315 10405 10419
* 17 6581
= 10421 70
spec 7501 1 7502
refl 10176
law 10424
subst 10422 6520 6547 10423 10425
spec 7512 1 7513
subst 10399 10176 10400 10426 10427
subst 10399 10400 10315 10420 10428
refl 10395
law 10430
subst 10398 10175 10315 10429 10431
+ 1 10392
= 10393 10433
refl 10391
law 10435
subst 10434 59 64 10411 10436
subst 10394 10395 10316 10432 10437
* 10388 1
+ 70 7510
= 10439 10440
* 135 1
+ 492 59
= 10442 10443
all 10444
spec 80 5 2453
spec 10445 7507 10446
spec 10441 1 10447
subst 10390 10391 10316 10438 10448
= 8967 64
= 7820 1
* 8655 5
* 8725 17
= 10453 1
+ 252 7515
+ 8998 7517
= 10456 1
+ 5 7515
+ 17 7517
= 10459 25
refl 10458
law 10461
subst 10460 7515 7507 7520 10462
+ 1 7517
= 10456 10464
spec 56 5 2453
refl 10455
law 10467
subst 10465 252 5 10466 10468
subst 10457 10458 10386 10463 10469
spec 9200 5 9201
subst 10454 10455 10386 10470 10471
= 7820 10408
refl 391
law 10474
subst 10473 390 8655 8762 10475
subst 10451 10452 10386 10472 10476
refl 8960
law 10478
subst 10450 391 10386 10477 10479
subst 10385 10387 10316 10449 10480
subst 10384 8960 10316 10481 9627
subst 10314 10317 10030 10383 10482
refl 10311
law 10484
subst 10313 8961 10030 10483 10485
* 1 8968
= 8969 10487
refl 8962
law 10489
subst 10488 310 8771 8820 10490
subst 10029 10311 10031 10486 10491
subst 10029 10031 9664 10310 10492
refl 10026
law 10494
subst 10028 8962 9664 10493 10495
+ 1 8969
= 8970 10497
= 8966 1
+ 9644 9647
* 8655 10500
+ 6533 9667
* 8725 10502
= 10503 1
+ 10500 9654
+ 10502 1
+ 6533 9800
= 10506 10507
spec 10020 9647 10021
spec 10508 9654 10509
* 51 10500
* 389 10500
+ 10511 10512
* 51 10502
* 351 10502
+ 10514 10515
= 10516 1
+ 10500 10512
+ 10502 10515
= 10519 10506
= 10515 1
+ 9653 9650
spec 9942 9650 9943
* 389 9644
* 389 9647
+ 10524 10525
* 351 6533
* 351 9667
+ 10527 10528
= 10529 1
+ 9653 10525
+ 9674 10528
= 10532 9940
= 10528 1
* 389 9646
* 1 10535
* 351 9666
* 5 10537
= 10538 59
= 10537 1
* 389 9645
* 5 10541
* 351 9637
* 17 10543
= 10544 70
= 10543 1
* 389 248
* 127 10547
* 351 389
* 248 10549
= 10550 10181
spec 7501 248 7502
refl 10548
law 10553
subst 10551 10547 9637 10552 10554
* 9651 248
* 9672 1
* 248 6519
= 10557 10558
all 10193
spec 86 127 2453
spec 10560 389 10561
spec 10559 248 10562
* 10136 248
* 351 248
* 10565 389
= 10566 6547
spec 7501 127 7502
refl 10564
law 10569
subst 10567 10136 9651 10568 10570
= 1 10566
* 10565 1
* 351 10181
= 10573 10574
spec 7532 127 7533
spec 10575 248 10576
subst 10572 10564 10541 10577 10570
subst 10546 10564 10556 10571 10578
subst 10546 10556 10548 10563 10579
subst 10546 10548 9648 10555 10580
refl 10542
law 10582
subst 10545 10541 9648 10581 10583
* 7507 9645
spec 7512 9645 7513
* 7515 9645
* 7517 9637
* 1 9637
= 10588 10589
refl 10587
law 10591
subst 10590 7515 7507 7520 10592
= 1 10588
spec 7527 9645 7534
subst 10594 10587 10535 10595 10592
subst 10540 10587 10585 10593 10596
subst 10540 10585 10542 10586 10597
subst 10540 10542 9649 10584 10598
refl 10536
law 10600
subst 10539 10535 9649 10599 10601
* 6547 9646
* 10401 1
* 5 6519
= 10604 10605
spec 85 389 10178
spec 10606 9646 10607
* 6520 9646
* 6581 9666
* 1 9666
= 10610 10611
refl 10609
law 10613
subst 10612 6520 6547 10423 10614
= 1 10610
spec 7532 1 7533
spec 6584 9646 10617
subst 10616 10609 10525 10618 10614
subst 10534 10609 10603 10615 10619
subst 10534 10603 10536 10608 10620
subst 10534 10536 9650 10602 10621
refl 10531
law 10623
subst 10533 10525 9650 10622 10624
+ 1 10528
= 10529 10626
= 10527 1
* 389 9643
* 1 10629
* 351 6532
* 5 10631
= 10632 59
= 10631 1
* 5 10136
* 17 10565
= 10636 70
refl 10635
law 10638
subst 10637 10136 9651 10568 10639
* 7507 127
spec 7512 127 7513
* 7515 127
* 7517 248
= 10644 10173
refl 10643
law 10646
subst 10645 7515 7507 7520 10647
= 1 10644
spec 7527 127 7534
subst 10649 10643 10629 10650 10647
subst 10634 10643 10641 10648 10651
subst 10634 10641 10635 10642 10652
subst 10634 10635 9652 10640 10653
refl 10630
law 10655
subst 10633 10629 9652 10654 10656
* 6547 9643
spec 10606 9643 10607
* 6520 9643
* 6581 6532
* 1 6532
= 10661 10662
refl 10660
law 10664
subst 10663 6520 6547 10423 10665
= 1 10661
spec 6584 9643 10617
subst 10667 10660 10524 10668 10665
subst 10628 10660 10658 10666 10669
subst 10628 10658 10630 10659 10670
subst 10628 10630 9653 10657 10671
refl 10526
law 10673
subst 10627 10524 9653 10672 10674
subst 10530 10531 10522 10625 10675
* 351 9726
+ 10527 6519
= 10677 10678
* 312 8
* 312 1
+ 7528 10681
= 10680 10682
all 10683
spec 74 389 2453
spec 10684 9644 10685
spec 10679 9647 10686
subst 10521 10526 10522 10676 10687
subst 10521 10522 9654 10523 10688
refl 10518
law 10690
subst 10520 10512 9654 10689 10691
+ 1 10515
= 10516 10693
= 10514 1
* 51 9644
* 51 9647
+ 10696 10697
* 51 6533
* 51 9667
+ 10699 10700
= 10701 1
+ 9644 10697
+ 6533 10700
= 10704 9726
spec 56 9647 2453
refl 10703
law 10707
subst 10705 10697 9647 10706 10708
+ 1 10700
= 10701 10710
spec 56 9644 2453
refl 10698
law 10713
subst 10711 10696 9644 10712 10714
subst 10702 10703 10500 10709 10715
* 51 9726
+ 10699 55
= 10717 10718
spec 10299 9644 10300
spec 10719 9647 10720
subst 10695 10698 10500 10716 10721
refl 10513
law 10723
subst 10694 10511 10500 10722 10724
subst 10517 10518 10505 10692 10725
spec 9200 10500 9201
subst 10504 10513 10505 10726 10727
subst 10504 10505 9656 10510 10728
* 8655 8958
* 8725 8965
= 10731 9198
= 8965 1
* 1 6554
+ 64 10734
* 10735 127
+ 6537 7483
* 10737 248
= 10738 1
* 64 127
* 10734 127
+ 10740 10741
* 7483 248
+ 6602 10743
= 10744 1
+ 9644 10741
+ 6533 10743
= 10747 9726
= 10743 1
* 6554 127
* 1 10750
* 6556 248
* 5 10752
= 10753 59
= 10752 1
* 248 127
* 5 10756
* 17 10547
= 10758 70
spec 6548 127 6549
refl 10757
law 10761
subst 10759 10756 9645 10760 10762
spec 6559 127 6565
subst 10755 10757 9646 10763 10764
refl 10751
law 10766
subst 10754 10750 9646 10765 10767
* 7483 1
* 5 6557
= 10769 10770
spec 85 6554 10178
spec 10771 127 10772
subst 10749 10751 9647 10768 10773
refl 10746
law 10775
subst 10748 10741 9647 10774 10776
+ 1 10743
= 10744 10778
spec 10365 127 10366
refl 10742
law 10781
subst 10779 10740 9644 10780 10782
subst 10745 10746 10500 10777 10783
* 10737 1
+ 10363 10769
= 10785 10786
spec 10379 10734 10380
spec 10787 127 10788
subst 10739 10742 10500 10784 10789
= 8965 10173
= 8964 1
+ 1 10173
* 5 10793
* 17 10386
= 10795 1
* 5 10173
+ 59 10797
* 17 7507
+ 69 10799
= 10800 1
+ 64 10797
+ 6537 10799
= 10803 10397
= 10799 1
* 64 248
spec 10365 248 10366
= 6524 6547
refl 1549
law 10809
subst 10808 59 64 10411 10810
= 1 6524
spec 84 248 10416
subst 10812 1549 10797 10813 10810
subst 10805 1549 10806 10811 10814
subst 10805 10806 10734 10807 10815
refl 10802
law 10817
subst 10804 10797 10734 10816 10818
+ 1 10799
= 10800 10820
refl 10798
law 10822
subst 10821 59 64 10411 10823
subst 10801 10802 10735 10819 10824
* 112 8
+ 148 492
= 10826 10827
all 10828
spec 74 5 2453
spec 10829 1 10830
spec 72 10173 10831
subst 10796 10798 10735 10825 10832
= 8964 70
= 391 1
* 8771 1
= 10452 1
+ 55 10181
= 10455 1
+ 1 10181
= 10458 8
refl 10840
law 10842
subst 10841 10181 10173 10186 10843
+ 1 7515
= 10455 10845
spec 56 1 2453
refl 10838
law 10848
subst 10846 55 1 10847 10849
subst 10839 10840 10793 10844 10850
spec 9166 1 9167
subst 10837 10838 10793 10851 10852
= 391 64
refl 7817
law 10855
subst 10854 310 8771 8820 10856
subst 10835 10836 10793 10853 10857
refl 8957
law 10859
subst 10834 7817 10793 10858 10860
subst 10792 10794 10735 10833 10861
subst 10791 8957 10735 10862 9374
subst 10733 10736 10500 10790 10863
refl 10730
law 10865
subst 10732 8958 10500 10864 10866
* 1 8965
= 8966 10868
refl 8959
law 10870
subst 10869 390 8655 8762 10871
subst 10499 10730 10501 10867 10872
subst 10499 10501 9656 10729 10873
refl 8963
law 10875
subst 10498 8959 9656 10874 10876
subst 8971 10026 9665 10496 10877
subst 8971 9665 9660 10025 10878
subst 9661 8963 9660 10879 10876
* 5 9637
* 1 10881
+ 10882 10315
+ 10734 10883
+ 64 10884
+ 112 127
* 10885 10886
* 17 9668
* 5 10888
+ 10889 10318
+ 7483 10890
+ 6537 10891
+ 127 248
* 10892 10893
= 10894 1
+ 9633 9644
+ 10896 9695
+ 9679 6533
+ 10898 9700
= 10899 1
+ 10898 1
= 10901 9760
spec 10084 9644 10085
spec 10902 9695 10903
subst 10900 9705 9660 9758 10904
* 64 10886
* 10884 10886
+ 10906 10907
* 6537 10893
* 10891 10893
+ 10909 10910
= 10911 1
+ 10896 10907
+ 10898 10910
= 10914 10901
= 10910 1
+ 9636 9647
+ 10917 9772
+ 9681 9667
+ 10919 9777
= 10920 1
+ 10919 1
= 10922 9826
* 112 9672
* 17 10924
+ 10925 5
+ 10926 1
+ 10925 8
= 10927 10928
all 10929
spec 23 9636 2453
spec 10930 9647 10931
spec 10923 9772 10932
subst 10921 9789 9695 9824 10933
* 10734 10886
* 10883 10886
+ 10935 10936
* 7483 10893
* 10890 10893
+ 10938 10939
= 10940 1
+ 10917 10936
+ 10919 10939
= 10943 10922
= 10939 1
+ 9640 9650
+ 10946 9846
+ 9684 9671
+ 10948 9851
= 10949 1
+ 10948 1
= 10951 9894
* 248 9878
* 112 10953
* 17 10954
+ 10955 5
+ 10956 1
+ 10955 8
= 10957 10958
all 10959
spec 23 9640 2453
spec 10960 9650 10961
spec 10952 9846 10962
subst 10950 9870 9772 9892 10963
* 10882 10886
* 10315 10886
+ 10965 10966
* 10889 10893
* 10318 10893
+ 10968 10969
= 10970 1
+ 10946 10966
+ 10948 10969
= 10973 10951
= 10969 1
* 10315 127
+ 10323 10976
* 10318 248
+ 10326 10978
= 10979 1
+ 9642 10976
+ 9687 10978
= 10982 9724
= 10978 1
* 1 10641
* 7509 248
* 5 10986
= 10987 59
= 10986 1
subst 10989 10635 9652 10640 10642
refl 10985
law 10991
subst 10988 10641 9652 10990 10992
spec 10354 127 10355
subst 10984 10985 9653 10993 10994
refl 10981
law 10996
subst 10983 10976 9653 10995 10997
+ 1 10978
= 10979 10999
refl 10977
law 11001
subst 11000 10323 9642 10357 11002
subst 10980 10981 9846 10998 11003
* 10318 128
+ 10326 10352
= 11005 11006
* 112 312
* 17 11008
* 11009 8
* 11009 5
* 11009 1
+ 11011 11012
= 11010 11013
all 11014
spec 74 10315 2453
spec 11015 112 11016
spec 11007 127 11017
subst 10975 10977 9846 11004 11018
refl 10972
law 11020
subst 10974 10966 9846 11019 11021
+ 1 10969
= 10970 11023
= 10968 1
* 10882 112
* 10882 127
+ 11026 11027
* 10889 127
* 10889 248
+ 11029 11030
= 11031 1
+ 9640 11027
+ 9684 11030
= 11034 9722
= 11030 1
* 10881 127
* 1 11037
* 10888 248
* 5 11039
= 11040 59
= 11039 1
* 9637 127
* 5 11043
* 9668 248
* 17 11045
= 11046 70
= 11045 1
* 248 9651
* 389 9672
= 11050 1
* 9645 389
* 9637 1
* 248 6520
= 11053 11054
spec 10560 248 10561
spec 11055 389 11056
* 10756 389
* 10547 351
= 11059 7487
refl 11058
law 11061
subst 11060 10756 9645 10760 11062
= 1 11059
* 10547 1
* 389 10181
= 11065 11066
spec 6585 127 6586
spec 11067 389 11068
subst 11064 11058 11049 11069 11062
subst 11051 11058 11052 11063 11070
subst 11051 11052 9648 11057 11071
* 248 10136
* 389 10565
= 11074 6520
refl 11073
law 11076
subst 11075 10136 9651 10568 11077
* 9668 1
* 389 6519
= 11079 11080
spec 6585 389 6586
spec 11081 127 11082
subst 11048 11073 11049 11078 11083
subst 11048 11049 9648 11072 11084
refl 11044
law 11086
subst 11047 11043 9648 11085 11087
* 10888 1
* 17 11079
= 11089 11090
spec 6563 9637 6564
spec 11091 127 11092
subst 11042 11044 9649 11088 11093
refl 11038
law 11095
subst 11041 11037 9649 11094 11096
* 10889 1
* 5 11089
= 11098 11099
spec 85 10881 10178
spec 11100 127 11101
subst 11036 11038 9650 11097 11102
refl 11033
law 11104
subst 11035 11027 9650 11103 11105
+ 1 11030
= 11031 11107
= 11029 1
* 10881 112
* 1 11110
* 10888 127
* 5 11112
= 11113 59
= 11112 1
* 9637 112
* 5 11116
* 9668 127
* 17 11118
= 11119 70
= 11118 1
* 248 6544
* 389 10340
= 11123 6520
refl 11122
law 11125
subst 11124 6544 9022 10343 11126
spec 11081 112 11082
subst 11121 11122 10117 11127 11128
subst 11121 10117 9638 10151 11129
refl 11117
law 11131
subst 11120 11116 9638 11130 11132
spec 11091 112 11092
subst 11115 11117 9639 11133 11134
refl 11111
law 11136
subst 11114 11110 9639 11135 11137
spec 11100 112 11101
subst 11109 11111 9640 11138 11139
refl 11028
law 11141
subst 11108 11026 9640 11140 11142
subst 11032 11033 10946 11106 11143
* 10889 128
+ 11029 11098
= 11145 11146
* 112 9878
* 17 11148
* 11149 8
* 11149 5
* 11149 1
+ 11151 11152
= 11150 11153
all 11154
spec 74 10882 2453
spec 11155 112 11156
spec 11147 127 11157
subst 11025 11028 10946 11144 11158
refl 10967
law 11160
subst 11024 10965 10946 11159 11161
subst 10971 10972 10947 11022 11162
* 10890 1
+ 11098 10352
= 11164 11165
+ 11149 5
* 11167 1
+ 11152 59
= 11168 11169
all 11170
spec 80 10882 2453
spec 11171 10315 11172
spec 11166 10886 11173
subst 10945 10967 10947 11163 11174
subst 10945 10947 9772 10964 11175
refl 10942
law 11177
subst 10944 10936 9772 11176 11178
+ 1 10939
= 10940 11180
= 10938 1
* 10734 112
+ 11183 10741
* 7483 127
+ 11185 10743
= 11186 1
+ 9636 10741
+ 9681 10743
= 11189 9715
refl 11188
law 11191
subst 11190 10741 9647 10774 11192
= 11186 10778
= 11185 1
* 1 10218
* 6556 127
* 5 11197
= 11198 59
= 11197 1
subst 11200 10212 9635 10217 10219
refl 11196
law 11202
subst 11199 10218 9635 11201 11203
spec 10771 112 10772
subst 11195 11196 9636 11204 11205
refl 11184
law 11207
subst 11194 11183 9636 11206 11208
subst 11187 11188 10917 11193 11209
* 7483 128
+ 11185 10769
= 11211 11212
* 17 9091
* 11214 8
* 11214 5
* 11214 1
+ 11216 11217
= 11215 11218
all 11219
spec 74 10734 2453
spec 11220 112 11221
spec 11213 127 11222
subst 11182 11184 10917 11210 11223
refl 10937
law 11225
subst 11181 10935 10917 11224 11226
subst 10941 10942 10918 11179 11227
* 10891 1
+ 10769 11164
= 11229 11230
+ 11214 5
* 11232 1
+ 11217 59
= 11233 11234
all 11235
spec 80 10734 2453
spec 11236 10883 11237
spec 11231 10886 11238
subst 10916 10937 10918 11228 11239
subst 10916 10918 9695 10934 11240
refl 10913
law 11242
subst 10915 10907 9695 11241 11243
+ 1 10910
= 10911 11245
= 10909 1
+ 10322 10740
+ 10325 6602
= 11249 1
+ 9633 10740
+ 9679 6602
= 11252 9708
refl 11251
law 11254
subst 11253 10740 9644 10780 11255
+ 1 6602
= 11249 11257
refl 11248
law 11259
subst 11258 10322 9633 10367 11260
subst 11250 11251 10896 11256 11261
* 6537 128
+ 10325 10363
= 11263 11264
* 6539 8
* 6539 5
+ 11267 6603
= 11266 11268
all 11269
spec 74 64 2453
spec 11270 112 11271
spec 11265 127 11272
subst 11247 11248 10896 11262 11273
refl 10908
law 11275
subst 11246 10906 10896 11274 11276
subst 10912 10913 10897 11244 11277
* 10892 1
+ 10363 11229
= 11279 11280
spec 10379 10884 10380
spec 11281 10886 11282
subst 10895 10908 10897 11278 11283
subst 10895 10897 9660 10905 11284
* 10885 247
* 10892 1696
= 11287 11279
+ 1 248
= 2357 11289
spec 15 127 2453
spec 11290 112 11291
refl 11286
law 11293
subst 11288 247 10886 11292 11294
* 1 1696
= 8955 11296
= 8954 1
* 10386 10793
* 10388 10386
= 11300 1
+ 10735 10883
+ 10737 1
+ 7483 1
+ 6537 11304
= 11303 11305
+ 10375 1
+ 6539 8
= 11307 11308
all 11309
spec 23 64 2453
spec 11310 10734 11311
spec 11306 10883 11312
* 7507 10793
+ 10794 11314
* 7509 10386
+ 10795 11316
= 11317 1
+ 10735 11314
+ 10737 11316
= 11320 11303
= 11316 1
+ 10315 10882
+ 10318 1
+ 1 10318
= 11324 11325
spec 15 10315 2453
spec 11326 10882 11327
* 7507 10173
+ 10175 11329
* 7509 7507
+ 10392 11331
= 11332 1
+ 10315 11329
+ 10318 11331
= 11335 11324
= 11331 1
* 5 10589
* 5 9668
* 17 11339
= 11340 1
* 64 9637
spec 10365 9637 10366
* 59 9637
* 69 9668
* 1 9668
= 11345 11346
refl 11344
law 11348
subst 11347 59 64 10411 11349
= 1 11345
spec 84 9637 10416
subst 11351 11344 11338 11352 11349
subst 11341 11344 11342 11350 11353
subst 11341 11342 10882 11343 11354
* 389 10173
* 5 11356
* 351 7507
* 17 11358
= 11359 70
= 11358 1
* 1 10547
* 5 10549
= 11363 59
refl 11362
law 11365
subst 11364 10547 9637 10552 11366
* 6547 248
spec 10606 248 10607
* 6520 248
* 6581 389
= 11371 6547
refl 11370
law 11373
subst 11372 6520 6547 10423 11374
= 1 11371
spec 6584 248 10617
subst 11376 11370 11356 11377 11374
subst 11361 11370 11368 11375 11378
subst 11361 11368 11362 11369 11379
subst 11361 11362 10589 11367 11380
refl 11357
law 11382
subst 11360 11356 10589 11381 11383
spec 7512 10173 7513
subst 11337 11357 11338 11384 11385
subst 11337 11338 10882 11355 11386
refl 11334
law 11388
subst 11336 11329 10882 11387 11389
+ 1 11331
= 11332 11391
refl 11330
law 11393
subst 11392 10175 10315 10429 11394
subst 11333 11334 11323 11390 11395
* 7509 8
+ 10392 7510
= 11397 11398
* 11008 8
* 11008 5
* 11008 1
+ 11401 11402
= 11400 11403
all 11404
spec 74 7507 2453
spec 11405 1 11406
spec 11399 10173 11407
subst 11322 11330 11323 11396 11408
subst 11322 11323 10883 11328 11409
refl 11319
law 11411
subst 11321 11314 10883 11410 11412
+ 1 11316
= 11317 11414
refl 11315
law 11416
subst 11415 10794 10735 10833 11417
subst 11318 11319 11302 11413 11418
spec 10441 10793 10447
subst 11301 11315 11302 11419 11420
subst 11301 11302 10885 11313 11421
* 10386 7817
* 10388 391
= 11424 10439
refl 11423
law 11426
subst 11425 7817 10793 10858 11427
* 1 391
= 8954 11429
refl 7818
law 11431
subst 11430 391 10386 10477 11432
subst 11298 11423 11299 11428 11433
subst 11298 11299 10885 11422 11434
refl 7819
law 11436
subst 11297 7818 10885 11435 11437
subst 8956 11286 10887 11295 11438
subst 8956 10887 9660 11285 11439
subst 8956 9660 8963 10880 11440
subst 8956 8963 7820 9631 11441
mp 7821 8953 11442
mp 7816 2453 11443
intro 11444
gen 11445
mp 6436 6437 11446
intro 11447
dne 11448
mp 7785 2453 11449
intro 11450
gen 11451
mp 6436 6437 11452
intro 11453
dne 11454
mp 7753 2453 11455
intro 11456
gen 11457
mp 6436 6437 11458
intro 11459
dne 11460
intro 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
gen 11468
mp 1734 7728 11469
intro 11470
mp 1221 2453 2453
intro 11472
intro 11473
mp 1223 2453 11474
intro 11475
dne 11476
spec 1116 112 2453
mp 1044 11478 2453
intro 11479
mp 1118 11477 11480
= 6529 112
= 6530 127
* 2991 351
= 11484 248
* 10756 312
= 11486 389
* 10547 341
= 11488 1
= 1 351
= 5524 1132
imp 11491 89
all 11492
imp 11493 89
+ 1137 341
= 17 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11494 11500
imp 11501 89
imp 11502 89
imp 1128 11503
imp 11504 89
imp 11505 89
imp 266 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
= 6681 2533
imp 11515 89
all 11516
imp 11517 89
+ 2538 267
= 17 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 89
imp 2530 11527
imp 11528 89
imp 11529 89
imp 266 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
= 388 2533
imp 11539 89
all 11540
imp 11541 89
+ 2538 112
= 17 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11542 11548
imp 11549 89
imp 11550 89
imp 2530 11551
imp 11552 89
imp 11553 89
imp 266 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
= 351 1
imp 11562 11563
imp 11538 11564
= 388 2719
imp 11566 89
all 11567
imp 11568 89
+ 2724 112
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11569 11575
imp 11576 89
imp 11577 89
imp 2716 11578
imp 11579 89
imp 11580 89
imp 266 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 104
imp 2744 11590
all 11591
spec 1451 267 2453
spec 11592 389 11593
spec 11565 17 11594
mp 11514 11595 2453
mp 1157 11596 2453
refl 389
law 11598
subst 11490 389 17 11597 11599
* 10173 341
= 11601 112
= 1 389
= 4758 1169
imp 11604 89
all 11605
imp 11606 89
+ 1174 312
= 17 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 89
imp 1165 11616
imp 11617 89
imp 11618 89
imp 266 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
= 388 1132
imp 11628 89
all 11629
imp 11630 89
+ 1137 112
= 17 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 89
imp 1128 11640
imp 11641 89
imp 11642 89
imp 266 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
= 389 1
imp 11651 11652
imp 11514 11653
imp 11562 104
imp 2558 11655
all 11656
spec 1451 341 2453
spec 11657 248 11658
spec 11654 5 11659
mp 11627 11660 2453
mp 1194 11661 2453
refl 248
law 11663
subst 11603 248 5 11662 11664
* 70 341
= 11666 112
= 1 248
= 1107 1523
imp 11669 89
all 11670
imp 11671 89
+ 1528 351
= 17 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
imp 11680 89
imp 1520 11681
imp 11682 89
imp 11683 89
imp 266 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
= 4758 1488
imp 11693 89
all 11694
imp 11695 89
+ 1493 312
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
imp 1485 11705
imp 11706 89
imp 11707 89
imp 266 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 8857 2990
imp 11716 11717
= 388 1169
imp 11719 89
all 11720
imp 11721 89
+ 1174 112
= 17 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 89
imp 1165 11731
imp 11732 89
imp 11733 89
imp 266 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 104
imp 1194 11743
all 11744
spec 1451 351 2453
spec 11745 127 11746
spec 11718 1 11747
mp 11692 11748 2453
imp 744 306
all 11750
all 11751
* 387 5
s 11753
= 350 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 127
= 17 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
imp 11767 89
imp 11752 11768
imp 11769 89
imp 11770 89
imp 266 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
+ 341 351
= 1119 11780
+ 1 127
+ 1 312
= 11782 11783
= 127 312
imp 11784 11785
= 11289 13
= 248 5
imp 11787 11788
all 11789
spec 46 112 2453
spec 11790 351 11791
spec 11786 341 11792
+ 267 127
= 11794 1
+ 267 312
= 1 11796
refl 11780
law 11798
subst 11797 11780 267 2453 11799
subst 11795 267 11780 11800 2453
mp 11781 11793 11801
subst 11779 112 351 11802 2453
mp 3067 11749 11803
refl 127
law 11805
subst 11668 127 1 11804 11806
subst 11667 1 127 11807 2453
subst 11602 5 248 11665 11808
subst 11489 17 389 11600 11809
intro 11810
mp 1196 2453 2453
intro 11812
intro 11813
mp 1198 2453 11814
intro 11815
dne 11816
mp 1196 11811 11817
intro 11818
mp 417 2453 2453
intro 11820
intro 11821
mp 1198 2453 11822
intro 11823
dne 11824
mp 417 11819 11825
intro 11826
mp 1199 2453 2453
intro 11828
intro 11829
mp 1201 2453 11830
intro 11831
dne 11832
mp 1199 11827 11833
intro 11834
mp 1194 2453 2453
intro 11836
intro 11837
mp 1201 2453 11838
intro 11839
dne 11840
mp 1194 11835 11841
intro 11842
mp 1202 2453 2453
intro 11844
intro 11845
mp 1204 2453 11846
intro 11847
dne 11848
mp 1202 11843 11849
intro 11850
mp 1157 2453 2453
intro 11852
intro 11853
mp 1204 2453 11854
intro 11855
dne 11856
mp 1157 11851 11857
intro 11858
mp 1205 2453 2453
intro 11860
intro 11861
mp 1207 2453 11862
intro 11863
dne 11864
mp 1205 11859 11865
intro 11866
mp 1120 2453 2453
intro 11868
intro 11869
mp 1207 2453 11870
intro 11871
dne 11872
mp 1120 11867 11873
intro 11874
mp 1208 11875 2453
mp 11487 2453 11876
intro 11877
gen 11878
mp 1210 2453 11879
intro 11880
dne 11881
mp 11485 2453 11882
intro 11883
gen 11884
mp 1213 2453 11885
intro 11886
dne 11887
mp 11483 2453 11888
intro 11889
gen 11890
mp 1216 2453 11891
intro 11892
dne 11893
mp 11482 2453 11894
intro 11895
gen 11896
mp 1219 11481 11897
intro 11898
dne 11899
intro 11900
intro 11901
intro 11902
intro 11903
intro 11904
gen 11905
gen 11906
gen 11907
gen 11908
gen 11909
gen 11910
gen 11911
mp 1464 11471 11912
intro 11913
= 350 7637
imp 11915 89
all 11916
imp 11917 89
+ 7642 127
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11918 11924
imp 11925 89
imp 11926 89
imp 7635 11927
imp 11928 89
imp 11929 89
imp 266 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 7662 104
imp 11938 11939
all 11940
all 11941
imp 1451 11942
all 11943
imp 1351 104
imp 1292 11945
all 11946
all 11947
ind 1451
spec 1353 5 2453
mp 1292 11950 2453
subst 3041 51 1 7623 11951
intro 11952
intro 11953
gen 11954
gen 11955
mp 11948 11949 11956
= 17 541
imp 11958 89
imp 417 11959
imp 11960 89
imp 11961 89
all 11962
= 169 313
imp 11964 89
all 11965
imp 11966 89
imp 11967 306
all 11968
all 11969
* 4316 5
s 11971
= 388 11972
imp 11973 89
all 11974
imp 11975 89
* 1 11972
+ 11977 112
= 17 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11976 11983
imp 11984 89
imp 11985 89
imp 11970 11986
imp 11987 89
imp 11988 89
imp 266 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
= 5 799
imp 11998 89
imp 6489 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 11997 12004
spec 1422 17 2453
spec 12005 5 12006
mp 11938 12007 2453
= 17 799
imp 12009 89
imp 6489 12010
imp 12011 89
imp 12012 89
all 12013
= 350 11972
imp 12015 89
all 12016
imp 12017 89
+ 11977 127
= 17 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12018 12024
imp 12025 89
imp 12026 89
imp 11970 12027
imp 12028 89
imp 12029 89
imp 266 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
= 169 1053
imp 12039 89
all 12040
imp 12041 89
imp 12042 306
all 12043
all 12044
* 4684 5
s 12046
= 388 12047
imp 12048 89
all 12049
imp 12050 89
* 1 12047
+ 12052 112
= 17 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12051 12058
imp 12059 89
imp 12060 89
imp 12045 12061
imp 12062 89
imp 12063 89
imp 266 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
= 5 7817
imp 12073 89
imp 6434 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12072 12079
spec 1422 112 2453
spec 12080 5 12081
mp 12038 12082 2453
= 8973 1
mp 12009 2453 2453
intro 12085
intro 12086
mp 12011 2453 12087
intro 12088
dne 12089
subst 5083 17 799 12090 5085
= 8973 7817
imp 6434 3041
imp 340 12093
imp 3040 104
imp 1830 12095
all 12096
spec 12097 5 2453
spec 12094 1 12098
= 112 796
imp 12100 89
imp 379 12101
mp 379 2453 2453
intro 12103
intro 12104
mp 12102 2453 12105
intro 12106
dne 12107
mp 379 12099 12108
mp 6489 2453 2453
intro 12110
intro 12111
mp 12011 2453 12112
intro 12113
dne 12114
mp 6489 12109 12115
refl 796
law 12117
subst 12092 5 1 12116 12118
subst 12084 799 17 12091 12119
mp 12100 2453 2453
intro 12121
intro 12122
mp 12102 2453 12123
intro 12124
dne 12125
subst 6528 796 17 12120 12126
mp 5060 2453 12127
intro 12128
gen 12129
mp 12014 12083 12130
intro 12131
dne 12132
mp 37 2453 12133
intro 12134
gen 12135
mp 11963 12008 12136
intro 12137
dne 12138
intro 12139
intro 12140
gen 12141
gen 12142
intro 12143
gen 12144
mp 11944 11957 12145
mp 1452 11914 12146
intro 12147
imp 11963 89
= 112 799
imp 12150 89
imp 6489 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
s 8973
= 7 12157
imp 12158 89
all 12159
imp 12160 89
* 1 12157
+ 12162 5
= 112 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12161 12168
imp 12169 89
imp 12170 89
all 12171
= 248 279
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 277 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
all 12182
spec 573 5 2453
spec 12183 1 12184
spec 571 112 12185
= 127 7817
imp 12187 89
imp 6434 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
spec 12191 1 2453
= 127 259
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 257 12199
imp 12200 89
= 389 279
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 277 12206
imp 12207 89
= 389 298
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 296 12213
imp 12214 89
imp 12208 12215
imp 383 12216
all 12217
all 12218
= 169 392
imp 12220 89
all 12221
imp 12222 89
+ 397 17
= 127 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
imp 12231 89
imp 12219 12232
imp 12233 89
imp 12234 89
imp 12201 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
spec 6487 17 2453
s 8998
= 251 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 51
= 112 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
* 290 127
s 12256
= 289 12257
imp 12258 89
all 12259
imp 12260 89
* 1 12257
+ 12262 287
= 248 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12261 12268
imp 12269 89
imp 972 12270
imp 1382 12271
all 12272
all 12273
imp 12274 12171
imp 12275 89
imp 12276 89
imp 12255 12277
imp 12278 89
spec 12238 5 2453
mp 12255 2453 2453
= 7 617
imp 12282 89
all 12283
imp 12284 89
* 1 617
+ 12286 5
= 389 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
+ 11754 1
* 3880 248
s 12296
= 12295 12297
imp 12298 89
all 12299
imp 12300 89
* 1 12297
+ 12302 11753
= 389 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12301 12308
imp 12309 89
imp 12294 12310
imp 4855 12311
* 290 389
s 12313
= 289 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 287
= 351 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
imp 759 12327
imp 12042 12328
all 12329
spec 12330 5 2453
spec 12312 1 12331
= 2239 352
imp 12333 89
all 12334
imp 12335 89
= 388 5
imp 12337 89
all 12338
imp 12339 89
imp 2520 12340
imp 4822 12341
imp 108 5068
imp 4122 12343
all 12344
spec 125 6 2453
spec 12345 389 12346
spec 12342 390 12347
mp 1382 12348 2453
spec 102 389 2453
mp 12336 12349 12350
mp 7632 12332 12351
mp 972 12352 2453
intro 12353
intro 12354
gen 12355
gen 12356
mp 12274 2453 12357
mp 12170 12358 2453
intro 12359
mp 12276 12281 12360
intro 12361
mp 12279 12280 12362
intro 12363
mp 12240 12241 12364
intro 12365
mp 6489 2453 12366
+ 1387 1
* 1653 17
s 12369
= 12368 12370
imp 12371 89
all 12372
imp 12373 89
* 1 12370
+ 12375 1386
= 112 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12374 12381
imp 12382 89
= 350 12370
imp 12384 89
all 12385
imp 12386 89
+ 12375 127
= 112 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
* 4316 112
s 12396
= 311 12397
imp 12398 89
all 12399
imp 12400 89
* 1 12397
+ 12402 248
= 127 12403
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 12401 12408
imp 12409 89
= 7 12397
imp 12411 89
all 12412
imp 12413 89
+ 12402 5
= 127 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12414 12420
imp 12421 89
imp 12422 6528
imp 12410 12423
* 4684 127
s 12425
= 169 12426
imp 12427 89
all 12428
imp 12429 89
* 1 12426
+ 12431 17
= 248 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12430 12437
imp 12438 89
= 7 12426
imp 12440 89
all 12441
imp 12442 89
+ 12431 5
= 248 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
imp 12451 104
imp 12439 12452
all 12453
= 169 617
imp 12455 89
all 12456
imp 12457 89
+ 12286 17
= 389 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12458 12464
imp 12465 89
imp 12294 104
imp 12466 12467
all 12468
all 12469
= 351 695
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 693 12475
imp 12476 89
= 351 845
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 844 12482
imp 12483 89
imp 12484 104
imp 12477 12485
all 12486
all 12487
all 12488
spec 858 17 2453
spec 12489 5 12490
spec 12470 349 12491
spec 12454 112 12492
spec 12424 799 12493
mp 12395 12494 2453
= 311 310
imp 12496 89
all 12497
imp 12498 89
= 2600 390
imp 12500 89
all 12501
imp 12502 89
s 8976
= 7 12504
imp 12505 89
all 12506
imp 12507 89
* 1 12504
+ 12509 5
= 127 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
+ 392 1
= 12518 12397
imp 12519 89
all 12520
imp 12521 89
+ 12402 391
= 127 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
imp 12517 12530
imp 12503 12531
imp 7632 12271
all 12533
spec 12534 127 2453
spec 12532 1 12535
spec 92 349 2453
mp 12499 12536 12537
mp 12170 12538 2453
mp 12383 12495 12539
mp 12150 12367 12540
intro 12541
mp 12153 12194 12542
intro 12543
mp 12193 2453 12544
intro 12545
gen 12546
mp 12172 12186 12547
intro 12548
dne 12549
intro 12550
mp 1366 2453 2453
intro 12552
intro 12553
mp 1368 2453 12554
intro 12555
dne 12556
mp 1366 12551 12557
intro 12558
mp 1004 2453 2453
intro 12560
intro 12561
mp 1368 2453 12562
intro 12563
dne 12564
mp 1004 12559 12565
intro 12566
mp 1369 2453 2453
intro 12568
intro 12569
mp 1371 2453 12570
intro 12571
dne 12572
mp 1369 12567 12573
intro 12574
mp 266 2453 2453
intro 12576
intro 12577
mp 1371 2453 12578
intro 12579
dne 12580
mp 266 12575 12581
intro 12582
mp 1372 12583 2453
mp 12156 2453 12584
intro 12585
gen 12586
mp 1374 2453 12587
intro 12588
dne 12589
mp 12149 2453 12590
intro 12591
gen 12592
mp 1377 2453 12593
intro 12594
dne 12595
intro 12596
gen 12597
gen 12598
mp 1423 12148 12599
intro 12600
= 5 51
= 17 51
= 350 12242
imp 12604 89
all 12605
imp 12606 89
+ 12247 127
= 112 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 12607 12613
imp 12614 89
= 7 12242
imp 12616 89
all 12617
imp 12618 89
+ 12247 5
= 112 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 12627 3340
imp 12615 12628
s 9001
= 169 12630
imp 12631 89
all 12632
imp 12633 89
* 1 12630
+ 12635 17
= 127 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12634 12641
imp 12642 89
= 7 12630
imp 12644 89
all 12645
imp 12646 89
+ 12635 5
= 127 12648
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
imp 12647 12653
imp 12654 89
imp 12655 104
imp 12643 12656
all 12657
= 389 695
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 693 12663
imp 12664 89
= 389 845
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 844 12670
imp 12671 89
imp 12672 104
imp 12665 12673
all 12674
all 12675
all 12676
spec 858 5 2453
spec 12677 1 12678
spec 856 0 12679
spec 12658 17 12680
spec 12629 51 12681
mp 1339 12682 2453
mp 266 12683 2453
intro 12684
mp 1339 2453 2453
intro 12686
intro 12687
mp 1341 2453 12688
intro 12689
dne 12690
mp 1339 12685 12691
intro 12692
mp 457 2453 2453
intro 12694
intro 12695
mp 1341 2453 12696
intro 12697
dne 12698
mp 457 12693 12699
intro 12700
mp 1342 2453 2453
intro 12702
intro 12703
mp 1344 2453 12704
intro 12705
dne 12706
mp 1342 12701 12707
intro 12708
mp 1344 2453 12578
intro 12710
dne 12711
mp 266 12709 12712
intro 12713
mp 1345 12714 2453
mp 12603 2453 12715
intro 12716
gen 12717
mp 1347 2453 12718
intro 12719
dne 12720
mp 12602 2453 12721
intro 12722
gen 12723
mp 1350 2453 12724
intro 12725
dne 12726
intro 12727
gen 12728
mp 1354 12601 12729
intro 12730
imp 204 89
spec 790 1 2453
spec 789 5 12733
mp 12732 12734 2453
mp 186 2453 12735
intro 12736
dne 12737
intro 12738
gen 12739
gen 12740
mp 1327 12731 12741
intro 12742
imp 454 1241
= 2 17
imp 12745 89
all 12746
imp 12747 89
= 1243 248
imp 340 1301
imp 12750 89
imp 12751 89
imp 12749 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12748 12766
imp 12767 89
imp 12744 12768
imp 12769 89
* 55 51
= 12771 1
+ 0 5
= 12773 5
+ 0 17
= 12775 17
= 12771 5
= 388 0
imp 12778 89
all 12779
imp 12780 89
imp 12781 1241
= 2 112
imp 12783 89
all 12784
imp 12785 89
= 1243 389
imp 1080 1301
imp 12788 89
imp 12789 89
imp 12787 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12786 12804
imp 12805 89
imp 12782 12806
imp 12807 89
imp 12777 12808
imp 1412 12809
imp 469 12810
imp 1447 12811
imp 12776 12812
= 1243 112
= 350 0
imp 12815 89
all 12816
imp 12817 89
imp 12818 1241
= 2 127
imp 12820 89
all 12821
imp 12822 89
= 1243 351
imp 1806 1301
imp 12825 89
imp 12826 89
imp 12824 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12823 12841
imp 12842 89
imp 12819 12843
imp 12844 89
imp 1294 12845
imp 417 12846
imp 1292 12847
imp 2482 12848
imp 12814 12849
all 12850
+ 0 127
= 12852 127
= 311 0
imp 12854 89
all 12855
imp 12856 89
imp 12857 1241
= 2 248
imp 12859 89
all 12860
imp 12861 89
= 1243 312
imp 1513 1301
imp 12864 89
imp 12865 89
imp 12863 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12862 12880
imp 12881 89
imp 12858 12882
imp 12883 89
imp 1294 12884
imp 6489 12885
imp 1292 12886
imp 1268 12887
imp 12853 12888
all 12889
all 12890
= 2600 0
imp 12892 89
all 12893
imp 12894 89
imp 12895 1241
= 2 389
imp 12897 89
all 12898
imp 12899 89
= 1243 341
imp 4290 1301
imp 12902 89
imp 12903 89
imp 12901 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12900 12918
imp 12919 89
imp 12896 12920
imp 12921 89
imp 1294 12922
imp 417 12923
imp 1292 12924
imp 340 12925
imp 12749 12926
all 12927
all 12928
all 12929
= 1107 0
imp 12931 89
all 12932
imp 12933 89
imp 12934 1112
= 2 351
imp 12936 89
all 12937
imp 12938 89
= 1243 267
imp 1292 1200
imp 12941 89
imp 12942 89
imp 1157 12943
imp 12944 89
imp 12945 89
imp 12940 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12939 12960
imp 12961 89
imp 12935 12962
imp 12963 89
imp 1106 12964
imp 417 12965
imp 1292 12966
imp 1080 12967
imp 12787 12968
all 12969
all 12970
all 12971
all 12972
spec 6378 0 6379
spec 12973 51 12974
spec 12930 5 12975
spec 12891 1 12976
spec 12851 51 12977
spec 12813 1 12978
spec 3 5 2453
mp 12774 12979 12980
mp 997 12981 2453
mp 469 12982 2453
mp 997 12983 2453
* 252 51
= 12985 1
= 12985 52
refl 12771
law 12988
subst 12987 55 1 10847 12989
subst 12986 52 1 6395 12990
mp 12772 12984 12991
mp 12770 2453 12992
intro 12993
gen 12994
mp 1040 6139 12995
intro 12996
dne 12997
gen 12998
mp 1323 12743 12999
intro 13000
spec 181 389 2453
= 4758 5
imp 13003 89
all 13004
imp 13005 89
imp 2243 13006
imp 5397 13007
= 5524 17
imp 13009 89
all 13010
imp 13011 89
= 5524 5
imp 13013 89
all 13014
imp 13015 89
imp 108 13016
imp 13012 13017
all 13018
spec 125 390 2453
spec 13019 248 13020
spec 13008 389 13021
mp 1111 13022 2453
mp 1118 13023 11480
mp 6298 13002 13024
intro 13025
dne 13026
intro 13027
mp 1113 2453 13028
+ 312 389
= 13030 341
imp 3040 3084
imp 13032 89
imp 13033 89
imp 2387 13034
imp 13035 89
imp 13036 89
imp 4290 13037
imp 13038 89
imp 13039 89
imp 13031 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
spec 1218 112 2453
+ 351 248
= 13053 312
= 1107 1488
imp 13055 89
all 13056
imp 13057 89
+ 1493 351
= 17 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 13058 13064
imp 13065 89
imp 13066 89
imp 1485 13067
imp 13068 89
imp 13069 89
imp 266 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 9255 89
imp 6434 13079
imp 13080 89
imp 13081 89
imp 1548 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
imp 13087 89
imp 13054 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
spec 13049 17 2453
= 4561 351
= 2600 1523
imp 13099 89
all 13100
imp 13101 89
+ 1528 389
= 17 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
imp 13110 89
imp 1520 13111
imp 13112 89
imp 13113 89
imp 266 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 9247 89
imp 6489 13123
imp 13124 89
imp 13125 89
imp 1080 13126
imp 13127 89
imp 13128 89
imp 13122 13129
imp 13130 89
imp 13131 89
imp 13098 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
spec 13094 5 2453
spec 13135 1 2453
mp 1044 2453 2453
mp 1080 2453 2453
mp 1106 11820 2453
intro 13142
mp 1627 3254 13143
intro 13144
mp 1744 13141 13145
intro 13146
mp 1747 13140 13147
intro 13148
mp 1750 13139 13149
intro 13150
mp 13137 13138 13151
intro 13152
mp 13096 13097 13153
intro 13154
mp 13051 13052 13155
intro 13156
intro 13157
mp 1221 13029 13158
intro 13159
intro 13160
intro 13161
intro 13162
intro 13163
intro 13164
gen 13165
gen 13166
gen 13167
gen 13168
gen 13169
gen 13170
gen 13171
mp 1236 13001 13172
intro 13173
imp 1378 89
all 13175
imp 13176 89
imp 1041 13177
all 13178
imp 1351 89
all 13180
imp 13181 89
ind 1041
spec 13180 51 2453
mp 469 13184 2453
intro 13185
mp 13182 13183 13186
imp 7662 89
all 13188
imp 13189 89
spec 13188 58 2453
* 310 112
s 13192
+ 13193 1
= 13194 7637
imp 13195 89
all 13196
imp 13197 89
+ 7642 13192
= 17 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13198 13204
imp 13205 89
imp 13206 89
imp 7635 13207
imp 13208 89
imp 13209 89
imp 266 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 1412 13218
spec 1037 5 2453
spec 13219 1 13220
mp 997 13221 2453
mp 1035 13191 13222
intro 13223
mp 13190 2453 13224
intro 13225
gen 13226
mp 1040 2453 13227
intro 13228
dne 13229
intro 13230
gen 13231
mp 13179 13187 13232
mp 1042 13174 13233
intro 13234
* 310 127
s 13236
+ 13237 1
= 13238 7637
imp 13239 89
all 13240
imp 13241 89
+ 7642 13236
= 17 13243
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 13242 13248
imp 13249 89
imp 13250 89
imp 7635 13251
imp 13252 89
imp 13253 89
imp 266 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
* 390 248
s 13263
+ 13264 1
= 13265 11972
imp 13266 89
all 13267
imp 13268 89
+ 11977 13263
= 17 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 13269 13275
imp 13276 89
imp 13277 89
imp 11970 13278
imp 13279 89
imp 13280 89
imp 266 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
= 7 614
imp 13290 89
all 13291
imp 13292 89
* 1 614
+ 13294 5
= 389 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13293 13300
imp 13301 89
imp 13302 286
imp 11967 13303
all 13304
all 13305
imp 13306 89
imp 13277 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 759 286
imp 12042 13315
all 13316
all 13317
imp 13318 89
imp 12060 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
* 387 17
= 341 918
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 916 13333
imp 13334 89
imp 13335 286
imp 910 13336
all 13337
all 13338
imp 13339 89
imp 906 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
all 13348
all 13349
spec 941 5 2453
spec 13350 1 13351
spec 939 387 13352
spec 13327 13328 13353
* 352 389
s 13355
+ 13356 1
= 13357 12047
imp 13358 89
all 13359
imp 13360 89
+ 12052 13355
= 17 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13369 89
imp 12045 13370
imp 13371 89
imp 13372 89
imp 266 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
* 313 351
s 13382
+ 13383 1
= 13384 4965
imp 13385 89
all 13386
imp 13387 89
+ 4970 13382
= 17 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 13396 89
imp 4963 13397
imp 13398 89
imp 13399 89
imp 266 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
= 112 259
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 257 13413
imp 13414 89
= 248 298
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 296 13420
imp 13421 89
imp 12179 13422
imp 12042 13423
all 13424
all 13425
= 112 13362
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13361 13431
imp 13432 89
imp 13433 89
imp 13426 13434
imp 13435 89
imp 13436 89
imp 13415 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
spec 13406 5 2453
spec 13440 1 2453
= 251 12630
imp 13445 89
all 13446
imp 13447 89
+ 12635 51
= 127 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13448 13454
imp 13455 89
= 470 390
imp 13457 89
all 13458
imp 13459 89
= 470 352
imp 13461 89
all 13462
imp 13463 89
* 51 127
s 13465
= 7 13466
imp 13467 89
all 13468
imp 13469 89
* 1 13466
+ 13471 5
= 248 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13470 13477
imp 13478 89
imp 13479 12627
imp 13464 13480
spec 13305 0 2453
spec 13481 51 13482
spec 474 248 2453
mp 13460 13483 13484
mp 13456 13485 2453
mp 266 2453 13486
= 5 351
imp 13488 89
* 290 248
s 13490
= 289 13491
imp 13492 89
all 13493
imp 13494 89
* 1 13491
+ 13496 287
= 389 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
imp 13495 13502
imp 13503 89
= 4946 313
imp 13505 89
all 13506
imp 13507 89
= 3881 1053
imp 13509 89
all 13510
imp 13511 89
* 3880 389
s 13513
= 7 13514
imp 13515 89
all 13516
imp 13517 89
* 1 13514
+ 13519 5
= 351 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13518 13525
imp 13526 89
* 3880 127
s 13528
= 7 13529
imp 13530 89
all 13531
imp 13532 89
* 1 13529
+ 13534 5
= 248 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13533 13540
imp 13541 89
imp 13527 13542
imp 13512 13543
imp 925 13302
imp 4960 13545
all 13546
spec 13547 6 2453
spec 13544 58 13548
= 3881 6
imp 13550 89
all 13551
imp 13552 89
imp 12340 13553
spec 175 6 2453
spec 13554 351 13555
mp 383 13556 2453
mp 13508 13549 13557
= 388 341
imp 13559 89
all 13560
imp 13561 89
* 387 389
s 13563
= 7 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 5
= 351 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
= 12295 13514
imp 13578 89
all 13579
imp 13580 89
+ 13519 11753
= 351 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13581 13587
imp 13588 89
imp 13577 13589
imp 13562 13590
* 290 351
s 13592
= 289 13593
imp 13594 89
all 13595
imp 13596 89
* 1 13593
+ 13598 287
= 312 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13597 13604
imp 13605 89
imp 925 13606
imp 271 13607
all 13608
spec 13609 5 2453
spec 13591 1 13610
mp 383 13611 2453
all 13547
imp 1927 958
all 13614
all 13615
= 388 1053
imp 13617 89
all 13618
imp 13619 89
imp 852 13577
imp 13620 13621
imp 13616 13622
* 168 341
s 13624
= 7 13625
imp 13626 89
all 13627
imp 13628 89
* 1 13625
+ 13630 5
= 267 13631
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13629 13636
imp 13637 89
imp 13638 925
imp 1593 13639
all 13640
all 13641
imp 13302 925
imp 4960 13643
imp 13642 13644
all 13645
* 168 267
s 13647
= 7 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 5
= 1045 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
imp 13661 957
imp 744 13662
all 13663
all 13664
imp 759 957
imp 965 13666
imp 13665 13667
all 13668
all 13669
* 168 1045
s 13671
= 7 13672
imp 13673 89
all 13674
imp 13675 89
* 1 13672
+ 13677 5
= 1166 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13676 13683
imp 13684 89
= 267 752
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 750 13690
imp 13691 89
imp 13685 13692
imp 744 13693
all 13694
all 13695
= 312 871
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 869 13701
imp 13702 89
imp 13703 13638
imp 965 13704
imp 13696 13705
all 13706
all 13707
all 13708
* 168 1166
s 13710
= 7 13711
imp 13712 89
all 13713
imp 13714 89
* 1 13711
+ 13716 5
= 1129 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13715 13722
imp 13723 89
imp 13724 759
imp 744 13725
all 13726
all 13727
imp 972 13661
imp 965 13729
imp 13728 13730
all 13731
all 13732
all 13733
all 13734
= 1158 950
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 948 13740
imp 13741 89
imp 13742 759
imp 744 13743
all 13744
all 13745
= 1166 752
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 750 13751
imp 13752 89
imp 972 13753
imp 965 13754
imp 13746 13755
all 13756
all 13757
all 13758
all 13759
all 13760
spec 981 248 2453
spec 13761 127 13762
spec 13735 112 13763
spec 13709 17 13764
spec 13670 352 13765
spec 13646 5 13766
spec 13623 1 13767
mp 13613 13768 2453
mp 11967 13769 2453
mp 286 13770 2453
mp 13302 13612 13771
mp 13504 13558 13772
intro 13773
= 25 312
imp 13775 89
all 13776
imp 13777 89
imp 3041 89
imp 13779 12340
imp 121 13780
spec 210 5 2453
spec 13781 351 13782
= 388 6
imp 13784 89
all 13785
imp 13786 89
imp 13787 121
spec 506 5 2453
spec 13788 351 13789
mp 11967 13790 2453
mp 13778 13783 13791
mp 13489 13792 2453
mp 383 13774 13793
mp 305 2453 13794
intro 13795
* 6 17
s 13797
+ 13798 1
s 6
* 13800 127
s 13801
= 13799 13802
imp 13803 89
all 13804
imp 13805 89
* 1 13802
+ 13807 13797
= 248 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13806 13813
imp 13814 89
subst 2458 5 351 2453 2971
+ 1055 1
* 1931 127
s 13818
= 13817 13819
imp 13820 89
all 13821
imp 13822 89
* 1 13819
+ 13824 1054
= 248 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13823 13830
imp 13831 89
= 7 7823
imp 13833 89
all 13834
imp 13835 89
* 1 7823
+ 13837 5
= 127 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13836 13843
imp 13844 89
= 1107 7823
imp 13846 89
all 13847
imp 13848 89
+ 13837 351
= 127 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13849 13855
imp 13856 89
= 4758 7850
imp 13858 89
all 13859
imp 13860 89
* 1 7850
+ 13862 312
= 248 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
= 7 7850
imp 13871 89
all 13872
imp 13873 89
+ 13862 5
= 248 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13874 13880
imp 13881 89
imp 13882 11563
imp 13870 13883
= 169 7877
imp 13885 89
all 13886
imp 13887 89
* 1 7877
+ 13889 17
= 389 13890
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13888 13895
imp 13896 89
= 7 7877
imp 13898 89
all 13899
imp 13900 89
+ 13889 5
= 389 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 104
imp 13897 13910
all 13911
= 169 13564
imp 13913 89
all 13914
imp 13915 89
+ 13569 17
= 351 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13916 13922
imp 13923 89
imp 13577 104
imp 13924 13925
all 13926
all 13927
= 312 695
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 693 13933
imp 13934 89
= 312 845
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 844 13940
imp 13941 89
imp 13942 104
imp 13935 13943
all 13944
all 13945
all 13946
spec 858 112 2453
spec 13947 17 13948
spec 13928 351 13949
spec 13912 389 13950
spec 13884 1 13951
* 313 248
s 13953
= 1107 13954
imp 13955 89
all 13956
imp 13957 89
* 1 13954
+ 13959 351
= 389 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13958 13965
imp 13966 89
= 4758 313
imp 13968 89
all 13969
imp 13970 89
= 5524 1053
imp 13972 89
all 13973
imp 13974 89
* 1053 389
s 13976
= 7 13977
imp 13978 89
all 13979
imp 13980 89
* 1 13977
+ 13982 5
= 351 13983
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 13981 13988
imp 13989 89
imp 13990 13882
imp 13975 13991
spec 13547 351 2453
spec 13992 389 13993
spec 92 352 2453
mp 13971 13994 13995
mp 13967 13996 2453
mp 13857 13952 13997
= 169 658
imp 13999 89
all 14000
imp 14001 89
* 1 658
+ 14003 17
= 248 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14002 14009
imp 14010 89
subst 14011 5 351 2453 2453
mp 13845 13998 14012
subst 13832 389 1 14013 2453
subst 13815 351 5 13816 14014
mp 305 2453 14015
intro 14016
mp 13489 13796 14017
intro 14018
dne 14019
intro 14020
intro 14021
gen 14022
gen 14023
mp 11970 2453 14024
mp 13277 14025 2453
intro 14026
mp 13280 13487 14027
intro 14028
mp 13283 13444 14029
intro 14030
mp 13442 13443 14031
intro 14032
intro 14033
mp 13306 2453 2453
intro 14035
intro 14036
mp 13308 2453 14037
intro 14038
dne 14039
mp 13306 14034 14040
intro 14041
mp 13277 2453 2453
intro 14043
intro 14044
mp 13308 2453 14045
intro 14046
dne 14047
mp 13277 14042 14048
intro 14049
mp 13309 14050 2453
mp 13408 2453 14051
intro 14052
gen 14053
mp 13311 2453 14054
intro 14055
dne 14056
mp 13381 2453 14057
intro 14058
gen 14059
mp 13314 13354 14060
intro 14061
dne 14062
intro 14063
mp 906 2453 2453
intro 14065
intro 14066
mp 987 2453 14067
intro 14068
dne 14069
mp 906 14064 14070
intro 14071
mp 985 2453 2453
intro 14073
intro 14074
mp 987 2453 14075
intro 14076
dne 14077
mp 985 14072 14078
intro 14079
mp 988 2453 2453
intro 14081
intro 14082
mp 990 2453 14083
intro 14084
dne 14085
mp 988 14080 14086
intro 14087
mp 990 2453 12578
intro 14089
dne 14090
mp 266 14088 14091
intro 14092
mp 991 14093 2453
mp 13289 2453 14094
intro 14095
gen 14096
mp 993 2453 14097
intro 14098
dne 14099
mp 13262 2453 14100
intro 14101
gen 14102
mp 996 2453 14103
intro 14104
dne 14105
intro 14106
gen 14107
gen 14108
mp 1038 13235 14109
intro 14110
* 387 351
s 14112
= 7 14113
imp 14114 89
all 14115
imp 14116 89
* 1 14113
+ 14118 5
= 312 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14117 14124
imp 14125 89
imp 14126 89
all 14127
imp 957 89
all 14129
imp 14130 89
= 267 279
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 277 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
all 14141
spec 573 389 2453
spec 14142 248 14143
spec 14131 5 14144
= 169 14113
imp 14146 89
all 14147
imp 14148 89
+ 14118 17
= 312 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14149 14155
imp 14156 89
* 349 312
s 14158
= 7 14159
imp 14160 89
all 14161
imp 14162 89
* 1 14159
+ 14164 5
= 341 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14163 14170
imp 14171 89
* 349 389
s 14173
= 169 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 17
= 351 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
= 7 14174
imp 14188 89
all 14189
imp 14190 89
+ 14179 5
= 351 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
imp 14199 104
imp 14187 14200
* 310 351
s 14202
= 169 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 17
= 312 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
= 7 14203
imp 14217 89
all 14218
imp 14219 89
+ 14208 5
= 312 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 14220 14226
imp 14227 89
imp 14228 104
imp 14216 14229
all 14230
* 387 312
s 14232
= 169 14233
imp 14234 89
all 14235
imp 14236 89
* 1 14233
+ 14238 17
= 341 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14237 14244
imp 14245 89
= 7 14233
imp 14247 89
all 14248
imp 14249 89
+ 14238 5
= 341 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14250 14256
imp 14257 89
imp 14258 104
imp 14246 14259
all 14260
all 14261
= 267 695
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 693 14267
imp 14268 89
= 267 845
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 844 14274
imp 14275 89
imp 14276 104
imp 14269 14277
all 14278
all 14279
all 14280
spec 858 248 2453
spec 14281 127 14282
spec 14262 17 14283
spec 14231 1 14284
spec 14201 5 14285
imp 14172 14199
imp 1587 14287
imp 910 13639
all 14289
spec 14290 17 2453
spec 14288 1 14291
mp 1921 14292 2453
mp 14126 14293 2453
mp 12294 14286 14294
mp 12466 14295 2453
subst 14172 1 5 14296 2453
mp 14157 2453 14297
intro 14298
gen 14299
mp 14128 14145 14300
intro 14301
dne 14302
intro 14303
intro 14304
intro 14305
gen 14306
gen 14307
gen 14308
gen 14309
gen 14310
gen 14311
gen 14312
mp 982 14111 14313
intro 14314
imp 601 522
imp 483 14316
all 14317
+ 248 17
+ 14319 1
= 14320 5
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14318 14325
imp 14326 89
imp 14327 89
imp 483 14328
imp 14329 89
imp 14330 89
all 14331
+ 1781 1
= 14333 5
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 525 14338
imp 14339 89
imp 14340 89
imp 483 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
spec 535 113 2453
spec 14346 5 14347
imp 957 286
imp 1382 14349
all 14350
all 14351
imp 14352 89
imp 1435 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 925 878
imp 910 14362
all 14363
all 14364
imp 14365 89
all 14366
imp 3732 522
imp 483 14368
all 14369
imp 957 878
imp 1382 14371
all 14372
all 14373
imp 14374 89
all 14375
imp 14376 89
imp 2646 14377
imp 14370 14378
imp 483 14379
imp 13638 878
imp 744 14381
all 14382
all 14383
imp 14384 89
all 14385
imp 14386 89
imp 2243 14387
imp 525 14388
imp 483 14389
all 14390
= 1045 752
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 750 14396
imp 14397 89
imp 14398 878
imp 744 14399
all 14400
all 14401
imp 14402 89
all 14403
imp 14404 89
imp 2520 14405
imp 525 14406
imp 483 14407
all 14408
all 14409
spec 891 127 2453
spec 14410 112 14411
spec 14391 17 14412
spec 14380 1 14413
mp 483 14414 2453
mp 14318 14415 2453
= 2357 14319
imp 14417 89
all 14418
imp 14419 89
= 1114 1781
imp 14421 89
all 14422
imp 14423 89
imp 14337 2646
imp 14424 14425
= 2239 17
imp 14427 89
all 14428
imp 14429 89
imp 108 2243
imp 14430 14431
all 14432
spec 125 127 2453
spec 14433 9133 14434
spec 14426 1 14435
= 9133 9133
spec 14418 5 2453
refl 9133
law 14439
mp 14437 14438 14440
intro 14441
mp 14420 14436 14442
mp 14324 14443 2453
mp 2361 14416 14444
imp 13638 286
imp 383 14446
all 14447
all 14448
imp 14449 89
imp 2470 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
= 350 13193
imp 14459 89
all 14460
imp 14461 89
* 1 13193
+ 14463 127
= 5 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14462 14469
imp 14470 89
= 127 13295
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 13293 14476
imp 14477 89
= 112 13295
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 13293 14483
imp 14484 89
imp 14478 14485
imp 1382 14486
all 14487
all 14488
imp 14489 89
imp 14471 14490
imp 14491 89
imp 14492 89
all 14493
imp 3732 649
imp 483 14495
all 14496
= 8 389
imp 14498 89
all 14499
imp 14500 89
imp 14501 730
imp 483 14502
all 14503
* 390 127
s 14505
= 169 14506
imp 14507 89
all 14508
imp 14509 89
* 1 14506
+ 14511 17
= 5 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14510 14517
imp 14518 89
= 248 752
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 750 14524
imp 14525 89
imp 14526 766
imp 383 14527
all 14528
all 14529
imp 14530 89
imp 14519 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 518 14536
imp 14504 14537
imp 726 14538
imp 518 605
imp 483 14540
all 14541
= 5 12459
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 12458 14547
imp 14548 89
= 389 918
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 916 14554
imp 14555 89
= 112 918
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 916 14561
imp 14562 89
imp 14556 14563
imp 744 14564
all 14565
all 14566
imp 14567 89
imp 14549 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 601 14573
imp 14542 14574
imp 597 14575
all 14576
spec 782 1 2453
spec 781 5 14578
spec 14577 112 14579
spec 14539 17 14580
mp 479 14581 2453
mp 14497 14582 2453
= 14333 17
imp 14584 89
all 14585
imp 14586 89
= 113 1781
imp 14588 89
all 14589
imp 14590 89
= 128 5237
imp 14592 89
all 14593
imp 14594 89
+ 5237 1
= 14596 5
imp 14597 89
all 14598
imp 14599 89
imp 14600 863
imp 14595 14601
imp 108 2361
imp 3289 14603
all 14604
spec 125 17 2453
spec 14605 14319 14606
spec 14602 5 14607
+ 17 248
= 14609 14319
spec 14589 248 2453
= 113 3712
spec 15 17 2453
spec 14612 248 14613
mp 14610 14611 14614
intro 14615
mp 14591 14608 14616
mp 14587 14617 2453
mp 117 14583 14618
imp 13661 286
imp 345 14620
all 14621
all 14622
imp 14623 89
imp 2612 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
spec 14630 1 2453
imp 957 14485
imp 1382 14634
all 14635
all 14636
imp 14637 89
imp 14471 14638
imp 14639 89
spec 14453 17 2453
mp 14471 2453 2453
= 248 13570
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 13568 14647
imp 14648 89
= 127 13570
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 13568 14654
imp 14655 89
imp 14649 14656
imp 4822 14657
= 248 918
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 916 14663
imp 14664 89
imp 14556 14665
imp 345 14666
all 14667
spec 14668 5 2453
spec 14658 1 14669
mp 1382 14670 2453
* 387 341
s 14672
= 7 14673
imp 14674 89
all 14675
imp 14676 89
* 1 14673
+ 14678 5
= 267 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14677 14684
imp 14685 89
imp 14686 14649
imp 4822 14687
imp 13661 14556
imp 345 14689
all 14690
spec 14691 5 2453
spec 14688 1 14692
mp 1382 14693 2453
mp 957 14694 2453
mp 14478 14671 14695
intro 14696
intro 14697
gen 14698
gen 14699
mp 14637 14642 14700
intro 14701
mp 14640 14641 14702
intro 14703
mp 14455 14633 14704
intro 14705
intro 14706
mp 14489 2453 2453
intro 14708
intro 14709
mp 14491 2453 14710
intro 14711
dne 14712
mp 14489 14707 14713
intro 14714
intro 14642
intro 14716
mp 14491 2453 14717
intro 14718
dne 14719
mp 14471 14715 14720
intro 14721
mp 14492 14722 2453
mp 14632 2453 14723
intro 14724
gen 14725
mp 14494 14619 14726
intro 14727
dne 14728
mp 14458 2453 14729
intro 14730
gen 14731
mp 14367 14445 14732
intro 14733
dne 14734
intro 14735
mp 14324 2453 2453
intro 14737
intro 14738
mp 14326 2453 14739
intro 14740
dne 14741
mp 14324 14736 14742
intro 14743
mp 14318 2453 2453
intro 14745
intro 14746
mp 14326 2453 14747
intro 14748
dne 14749
mp 14318 14744 14750
intro 14751
mp 14327 2453 2453
intro 14753
intro 14754
mp 14329 2453 14755
intro 14756
dne 14757
mp 14327 14752 14758
intro 14759
mp 483 2453 2453
intro 14761
intro 14762
mp 14329 2453 14763
intro 14764
dne 14765
mp 483 14760 14766
intro 14767
mp 14330 14768 2453
mp 14361 2453 14769
intro 14770
gen 14771
mp 14332 14348 14772
intro 14773
dne 14774
gen 14775
gen 14776
gen 14777
gen 14778
mp 942 14315 14779
intro 14780
imp 925 14485
imp 3585 14782
all 14783
all 14784
imp 14785 89
all 14786
imp 14787 89
imp 518 14788
all 14789
spec 14789 5 2453
spec 92 5 2453
mp 6148 14791 14792
intro 14793
= 169 349
imp 14795 89
all 14796
imp 14797 89
imp 14798 14782
all 14799
all 14800
imp 14801 89
all 14802
imp 14803 89
imp 656 14804
imp 14789 14805
all 14806
imp 454 879
all 14808
all 14809
imp 14810 89
all 14811
imp 14812 89
imp 12748 14813
ind 14789
= 0 279
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 277 14820
imp 14821 89
imp 13302 14822
imp 454 14823
all 14824
all 14825
spec 14811 0 2453
spec 181 5 2453
imp 97 12340
imp 12781 14829
spec 12345 0 12346
spec 14830 5 14831
mp 454 14832 2453
spec 97 5 2453
mp 12748 14833 14834
mp 6143 14828 14835
intro 14836
dne 14837
intro 14838
intro 14839
gen 14840
gen 14841
mp 14826 14827 14842
intro 14843
intro 14844
mp 14814 14815 14845
mp 518 2453 2453
= 169 310
imp 14848 89
all 14849
imp 14850 89
imp 957 766
imp 14851 14852
all 14853
all 14854
imp 14855 89
all 14856
imp 14857 89
imp 13577 89
all 14859
imp 925 89
all 14861
imp 14862 89
= 341 279
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 277 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
all 14873
spec 573 248 2453
spec 14874 127 14875
spec 14863 5 14876
imp 13638 14563
imp 1001 14878
all 14879
all 14880
imp 14881 89
all 14882
imp 14883 89
* 349 248
s 14885
= 169 14886
imp 14887 89
all 14888
imp 14889 89
* 1 14886
+ 14891 17
= 5 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
imp 14665 14563
imp 910 14900
all 14901
all 14902
imp 14903 89
imp 14899 14904
imp 14905 89
imp 14906 89
all 14907
= 470 248
imp 14909 89
all 14910
imp 14911 89
= 59 389
imp 14913 89
all 14914
imp 14915 89
imp 3732 14916
imp 483 14917
all 14918
* 310 389
s 14920
= 169 14921
imp 14922 89
all 14923
imp 14924 89
* 1 14921
+ 14926 17
= 5 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
= 389 950
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 948 14939
imp 14940 89
= 112 950
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 948 14946
imp 14947 89
imp 14941 14948
imp 1382 14949
all 14950
all 14951
imp 14952 89
imp 14934 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 3732 14958
imp 14919 14959
imp 14912 14960
= 470 389
imp 14962 89
all 14963
imp 14964 89
= 59 351
imp 14966 89
all 14967
imp 14968 89
imp 518 14969
imp 483 14970
all 14971
= 5 14150
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14149 14977
imp 14978 89
= 351 13631
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 13629 14984
imp 14985 89
= 112 13631
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 13629 14991
imp 14992 89
imp 14986 14993
imp 744 14994
all 14995
all 14996
imp 14997 89
imp 14979 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 14501 15003
imp 14972 15004
imp 14965 15005
all 15006
= 312 752
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 750 15012
imp 15013 89
imp 15014 766
imp 744 15015
all 15016
all 15017
imp 15018 89
imp 740 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 518 15024
imp 733 15025
imp 726 15026
all 15027
all 15028
spec 782 5 2453
spec 15029 112 15030
spec 15007 17 15031
spec 14961 1 15032
mp 597 15033 2453
= 8 351
imp 15035 89
all 15036
imp 15037 89
imp 15038 14916
imp 483 15039
spec 15040 1 2453
mp 483 15041 2453
imp 2361 108
imp 4160 15043
spec 125 1 2453
spec 124 112 15045
spec 15044 248 15046
mp 601 15047 2453
mp 4497 15048 2453
mp 14501 15042 15049
intro 15050
intro 15051
gen 15052
mp 608 15034 15053
= 2239 127
imp 15055 89
all 15056
imp 15057 89
imp 2520 108
imp 13778 15059
spec 124 389 15045
spec 15060 112 15061
* 349 351
s 15063
= 7 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 5
= 312 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
= 8 312
imp 15078 89
all 15079
imp 15080 89
imp 15077 15081
= 8 341
imp 15083 89
all 15084
imp 15085 89
imp 957 15086
all 15087
= 8 267
imp 15089 89
all 15090
imp 15091 89
imp 14138 15092
all 15093
all 15094
spec 787 389 2453
spec 15095 248 15096
spec 15088 17 15097
spec 15082 1 15098
mp 13577 15099 2453
mp 15038 15062 15100
mp 15058 15101 2453
mp 601 15054 15102
imp 13661 14948
imp 7632 15104
all 15105
all 15106
imp 15107 89
all 15108
imp 15109 89
spec 15108 1 2453
= 5 248
imp 15112 89
= 388 351
imp 15114 89
all 15115
imp 15116 89
= 389 14251
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 14250 15122
imp 15123 89
= 127 14251
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 14250 15129
imp 15130 89
imp 15124 15131
imp 15117 15132
= 248 13631
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 13629 15138
imp 15139 89
imp 14986 15140
imp 383 15141
all 15142
spec 15143 5 2453
spec 15133 1 15144
mp 910 15145 2453
* 387 267
s 15147
= 7 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 5
= 1045 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
imp 15161 15124
imp 15117 15162
imp 13685 14986
imp 383 15164
all 15165
spec 15166 5 2453
spec 15163 1 15167
mp 910 15168 2453
mp 13638 15169 2453
mp 14665 15146 15170
intro 15171
spec 13781 248 13782
spec 13788 248 13789
mp 1001 15174 2453
mp 4265 15173 15175
mp 15113 15176 2453
mp 910 15172 15177
mp 14563 2453 15178
intro 15179
* 6 312
s 15181
= 169 15182
imp 15183 89
all 15184
imp 15185 89
* 1 15182
+ 15187 17
= 127 15188
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 15186 15193
imp 15194 89
subst 2458 5 248 2453 2971
* 390 341
s 15197
= 7 15198
imp 15199 89
all 15200
imp 15201 89
* 1 15198
+ 15203 5
= 267 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15202 15209
imp 15210 89
* 352 312
s 15212
= 7 15213
imp 15214 89
all 15215
imp 15216 89
* 1 15213
+ 15218 5
= 127 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15217 15224
imp 15225 89
= 350 15198
imp 15227 89
all 15228
imp 15229 89
+ 15203 127
= 267 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
* 352 267
s 15239
= 311 15240
imp 15241 89
all 15242
imp 15243 89
* 1 15240
+ 15245 248
= 1045 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15244 15251
imp 15252 89
= 7 15240
imp 15254 89
all 15255
imp 15256 89
+ 15245 5
= 1045 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15257 15263
imp 15264 89
imp 15265 6528
imp 15253 15266
* 313 1045
s 15268
= 169 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 17
= 1166 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
= 7 15269
imp 15283 89
all 15284
imp 15285 89
+ 15274 5
= 1166 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15286 15292
imp 15293 89
imp 15294 104
imp 15282 15295
all 15296
* 387 1166
s 15298
= 169 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 17
= 1129 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
= 7 15299
imp 15313 89
all 15314
imp 15315 89
+ 15304 5
= 1129 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 15316 15322
imp 15323 89
imp 15324 104
imp 15312 15325
all 15326
all 15327
= 1158 695
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 693 15333
imp 15334 89
= 1158 845
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 844 15340
imp 15341 89
imp 15342 104
imp 15335 15343
all 15344
all 15345
all 15346
spec 858 341 2453
spec 15347 312 15348
spec 15328 248 15349
spec 15297 112 15350
spec 15267 1 15351
mp 15238 15352 2453
mp 15211 15353 2453
subst 15226 112 1 15354 2453
intro 15355
* 6 267
s 15357
= 169 15358
imp 15359 89
all 15360
imp 15361 89
* 1 15358
+ 15363 17
= 1045 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15362 15369
imp 15370 89
subst 11603 248 5 15196 11664
subst 15371 5 248 15372 2453
mp 15211 15356 15373
subst 15195 248 5 15196 15374
mp 14563 2453 15375
intro 15376
mp 15113 15180 15377
intro 15378
dne 15379
intro 15380
intro 15381
gen 15382
gen 15383
mp 14881 15111 15384
intro 15385
intro 15386
mp 14903 2453 2453
intro 15388
intro 15389
mp 14905 2453 15390
intro 15391
dne 15392
mp 14903 15387 15393
intro 15394
mp 14899 2453 2453
intro 15396
intro 15397
mp 14905 2453 15398
intro 15399
dne 15400
mp 14899 15395 15401
intro 15402
mp 14906 15403 2453
mp 15110 2453 15404
intro 15405
gen 15406
mp 14908 15103 15407
intro 15408
dne 15409
mp 14884 2453 15410
intro 15411
gen 15412
mp 14860 14877 15413
intro 15414
dne 15415
mp 14858 2453 15416
intro 15417
gen 15418
mp 14787 14847 15419
intro 15420
dne 15421
intro 15422
= 25 168
imp 15424 89
all 15425
imp 15426 89
imp 186 108
imp 15427 15428
spec 124 193 15045
spec 15429 17 15430
spec 102 1 2453
mp 102 15431 15432
mp 656 15433 2453
mp 518 15423 15434
intro 15435
intro 15436
gen 15437
mp 14807 14846 15438
mp 14790 14794 15439
intro 15440
intro 15441
intro 15442
gen 15443
gen 15444
gen 15445
gen 15446
mp 892 14781 15447
intro 15448
+ 703 5
= 15450 248
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 844 15455
imp 15456 89
+ 703 17
= 15458 248
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 693 15463
imp 15464 89
= 388 14886
imp 15466 89
all 15467
imp 15468 89
* 14886 1
+ 15470 112
= 15471 389
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15469 15476
imp 15477 89
= 7 14886
imp 15479 89
all 15480
imp 15481 89
+ 15470 5
= 15483 389
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 15482 15488
imp 15489 89
imp 15490 3041
imp 15478 15491
* 14921 1
+ 15493 17
= 15494 351
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 14925 15499
imp 15500 89
= 7 14921
imp 15502 89
all 15503
imp 15504 89
+ 15493 5
= 15506 351
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
imp 15513 104
imp 15501 15514
all 15515
= 815 312
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 814 15521
imp 15522 89
= 542 312
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 540 15528
imp 15529 89
imp 15530 104
imp 15523 15531
all 15532
all 15533
spec 834 127 2453
spec 15534 272 15535
spec 15516 5 15536
spec 15492 1 15537
+ 14891 5
= 389 15539
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 15482 15544
imp 15545 89
imp 15546 15490
* 746 1
+ 15548 5
= 15549 351
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
imp 750 15554
imp 15555 89
imp 759 15556
all 15557
= 312 279
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 277 15563
imp 15564 89
= 556 312
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 277 15570
imp 15571 89
imp 15565 15572
all 15573
all 15574
spec 839 127 2453
spec 15575 112 15576
spec 15558 17 15577
spec 15547 5 15578
mp 702 15579 2453
mp 15465 15538 15580
spec 15547 1 15578
mp 852 15582 2453
mp 15457 15581 15583
intro 15584
intro 15585
gen 15586
gen 15587
gen 15588
gen 15589
gen 15590
mp 859 15449 15591
intro 15592
mp 277 2453 2453
intro 15594
intro 15595
mp 285 2453 15596
intro 15597
dne 15598
mp 277 2453 15599
mp 283 2453 2453
intro 15601
intro 15602
mp 285 2453 15603
intro 15604
dne 15605
spec 15460 1 2453
* 661 5
+ 15608 17
= 15609 1
subst 11668 127 279 2453 11806
= 15609 42
= 703 694
spec 66 273 2453
spec 15613 1 15614
refl 556
law 15616
subst 15612 555 278 15615 15617
subst 15610 279 127 15611 15618
mp 557 15607 15619
intro 15620
mp 15462 2453 15621
intro 15622
gen 15623
mp 282 15606 15624
intro 15625
dne 15626
mp 560 15600 15627
intro 15628
intro 15629
gen 15630
gen 15631
gen 15632
gen 15633
mp 840 15593 15634
intro 15635
imp 801 89
all 15637
+ 796 17
= 797 15639
= 11782 3712
imp 15641 6438
spec 11790 17 11791
spec 15642 796 15643
+ 8973 127
= 15645 1
+ 7817 112
+ 8973 112
= 15647 15648
imp 518 3041
imp 121 15650
spec 214 5 2453
spec 15651 1 15652
= 388 310
imp 15654 89
all 15655
imp 15656 89
+ 1386 112
= 15658 389
+ 7817 127
= 15660 389
imp 15661 204
imp 15659 15662
imp 4559 15663
+ 391 127
= 15665 351
+ 9376 248
= 15667 351
imp 15668 204
imp 15666 15669
imp 4694 15670
all 15671
= 2600 313
imp 15673 89
all 15674
imp 15675 89
+ 353 248
= 15677 312
+ 9216 17
= 15679 312
imp 15680 204
imp 15678 15681
imp 15676 15682
all 15683
all 15684
+ 314 112
= 15686 341
* 313 1
+ 15688 17
= 15689 341
imp 15690 204
imp 15687 15691
imp 5620 15692
all 15693
all 15694
all 15695
= 797 267
= 800 267
imp 15698 204
imp 15697 15699
imp 795 15700
all 15701
all 15702
all 15703
all 15704
spec 809 248 2453
spec 15705 127 15706
spec 15696 17 15707
spec 15685 112 15708
spec 15672 1 15709
spec 15664 5 15710
mp 15657 15711 2453
mp 801 15712 2453
mp 798 15713 2453
mp 108 15653 15714
= 15645 389
= 15647 389
imp 15717 518
imp 15716 15718
imp 5235 15719
+ 391 248
= 15721 351
+ 9376 127
= 15723 351
imp 15724 204
imp 15722 15725
imp 5362 15726
all 15727
+ 353 389
= 15729 312
imp 15730 15681
imp 5492 15731
all 15732
all 15733
spec 15696 112 15707
spec 15734 17 15735
spec 15728 5 15736
spec 15720 1 15737
mp 795 15738 2453
mp 798 15739 2453
mp 801 15740 2453
mp 204 15715 15741
subst 2458 5 1 15742 2971
subst 3079 1 5 15743 3222
refl 15639
law 15745
subst 15649 5 1 15744 15746
= 1 15658
refl 800
law 15749
subst 15748 800 248 2453 15750
subst 11652 800 15639 15747 15751
subst 15646 248 15639 15752 2453
mp 15640 15644 15753
mp 5060 2453 15754
intro 15755
gen 15756
mp 15638 2453 15757
intro 15758
dne 15759
mp 37 2453 15760
intro 15761
gen 15762
mp 818 2453 15763
intro 15764
dne 15765
intro 15766
mp 826 2453 2453
intro 15768
intro 15769
mp 828 2453 15770
intro 15771
dne 15772
mp 826 15767 15773
intro 15774
mp 540 2453 2453
intro 15776
intro 15777
mp 828 2453 15778
intro 15779
dne 15780
mp 540 15775 15781
intro 15782
mp 829 15783 2453
intro 15784
mp 819 2453 2453
intro 15786
intro 15787
mp 821 2453 15788
intro 15789
dne 15790
mp 819 15785 15791
intro 15792
mp 814 2453 2453
intro 15794
intro 15795
mp 821 2453 15796
intro 15797
dne 15798
mp 814 15793 15799
intro 15800
mp 822 15801 2453
intro 15802
intro 15803
gen 15804
gen 15805
gen 15806
gen 15807
mp 835 15636 15808
intro 15809
s 15645
+ 15811 1
= 15812 15645
imp 15813 89
all 15814
imp 15815 89
spec 181 797 2453
+ 15658 1
= 15818 15645
imp 15819 89
all 15820
imp 15821 89
= 15812 15658
imp 15823 89
all 15824
imp 15825 89
+ 8976 248
s 15827
+ 15828 1
+ 8972 127
= 15829 15830
imp 15831 89
all 15832
imp 15833 89
+ 15830 1
= 15835 5
imp 15836 89
all 15837
imp 15838 89
= 15829 5
imp 15840 89
all 15841
imp 15842 89
imp 15839 15843
imp 15834 15844
* 352 127
+ 15846 389
s 15847
+ 15848 1
= 15849 17
imp 15850 89
all 15851
imp 15852 89
= 15849 5
imp 15854 89
all 15855
imp 15856 89
imp 108 15857
imp 15853 15858
all 15859
s 797
spec 125 15861 2453
spec 15860 800 15862
spec 15845 797 15863
+ 8973 310
+ 15865 1
= 15866 15658
imp 15867 89
all 15868
imp 15869 89
= 15812 15865
imp 15871 89
all 15872
imp 15873 89
+ 8976 390
= 15829 15875
imp 15876 89
all 15877
imp 15878 89
+ 15875 1
= 15880 5
imp 15881 89
all 15882
imp 15883 89
imp 15884 15843
imp 15879 15885
+ 796 349
spec 15860 15887 15862
spec 15886 800 15888
+ 8973 349
+ 15890 1
= 15891 15865
imp 15892 89
all 15893
imp 15894 89
= 15812 15890
imp 15896 89
all 15897
imp 15898 89
+ 8976 310
= 15829 15900
imp 15901 89
all 15902
imp 15903 89
+ 15900 1
= 15905 5
imp 15906 89
all 15907
imp 15908 89
imp 15909 15843
imp 15904 15910
+ 796 387
spec 15860 15912 15862
spec 15911 15887 15913
= 15861 15912
= 15811 1
imp 15916 15843
spec 110 15861 2453
spec 15917 15912 15918
= 1 15890
addS 796 112
law 15921
refl 15912
law 15923
subst 15920 15912 15861 15922 15924
mp 15915 15919 15925
mp 15899 15914 15926
+ 8973 1
= 15928 8973
imp 15929 89
all 15930
imp 15931 89
+ 8976 1
= 15933 8976
imp 15934 89
all 15935
imp 15936 89
+ 8976 5
= 15905 15938
imp 15939 89
all 15940
imp 15941 89
imp 5076 15942
imp 15937 15943
+ 15846 1
= 15945 15846
imp 15946 89
all 15947
imp 15948 89
+ 15846 17
+ 15950 1
+ 15846 5
= 15951 15952
imp 15953 89
all 15954
imp 15955 89
imp 108 15956
imp 15949 15957
all 15958
+ 13953 1
= 15960 112
imp 15961 89
all 15962
imp 15963 89
+ 13953 17
+ 15965 1
= 15966 135
imp 15967 89
all 15968
imp 15969 89
imp 108 15970
imp 15964 15971
all 15972
all 15973
spec 144 796 2453
spec 15974 796 15975
spec 15959 387 15976
spec 15944 349 15977
spec 92 796 2453
mp 15932 15978 15979
mp 795 15980 2453
mp 15895 15927 15981
mp 15874 15889 15982
+ 1386 1
= 15984 15658
imp 15985 89
all 15986
imp 15987 89
= 15866 1386
imp 15989 89
all 15990
imp 15991 89
= 15880 8972
imp 15993 89
all 15994
imp 15995 89
+ 8972 1
= 15997 5
imp 15998 89
all 15999
imp 16000 89
imp 16001 15884
imp 15996 16002
+ 15846 352
+ 16004 1
= 16005 17
imp 16006 89
all 16007
imp 16008 89
= 16005 5
imp 16010 89
all 16011
imp 16012 89
imp 108 16013
imp 16009 16014
all 16015
spec 125 15887 2453
spec 16016 799 16017
spec 16003 800 16018
* 310 168
+ 16020 1
= 16021 1386
imp 16022 89
all 16023
imp 16024 89
= 15866 16020
imp 16026 89
all 16027
imp 16028 89
* 390 387
= 15880 16030
imp 16031 89
all 16032
imp 16033 89
+ 16030 1
= 16035 5
imp 16036 89
all 16037
imp 16038 89
imp 16039 15884
imp 16034 16040
* 349 6
spec 16016 16042 16017
spec 16041 799 16043
= 15887 16042
= 15865 1
imp 16046 15884
spec 110 15887 2453
spec 16047 16042 16048
= 1 16020
mulS 349 5
law 16051
refl 16042
law 16053
subst 16050 16042 15887 16052 16054
mp 16045 16049 16055
mp 16029 16044 16056
= 16035 391
imp 16058 89
all 16059
imp 16060 89
imp 12340 16061
imp 12503 16062
= 1107 352
imp 16064 89
all 16065
imp 16066 89
+ 7820 1
= 16068 353
imp 16069 89
all 16070
imp 16071 89
imp 108 16072
imp 16067 16073
all 16074
* 313 17
+ 16076 1
= 16077 148
imp 16078 89
all 16079
imp 16080 89
imp 108 16081
imp 4762 16082
all 16083
all 16084
spec 157 349 2453
spec 16085 349 16086
spec 16075 6 16087
spec 16063 1 16088
mp 12499 16089 12537
mp 186 16090 2453
mp 16025 16057 16091
mp 15992 16019 16092
= 800 800
spec 15986 17 2453
mp 16094 16095 15750
intro 16096
mp 15988 16093 16097
mp 15870 15983 16098
mp 15826 15864 16099
= 800 797
= 15658 1
imp 16102 15839
spec 110 800 2453
spec 16103 797 16104
= 1 15645
refl 797
law 16107
subst 16106 797 248 2453 16108
subst 16102 248 797 16109 2453
mp 16101 16105 16110
mp 15822 16100 16111
mp 15816 15817 16112
intro 16113
mp 186 16114 12735
intro 16115
dne 16116
intro 16117
intro 16118
intro 16119
gen 16120
gen 16121
gen 16122
gen 16123
gen 16124
gen 16125
mp 810 15810 16126
intro 16127
imp 3079 89
spec 210 1 2453
spec 209 5 16130
imp 526 518
spec 206 5 2453
spec 16132 1 16133
mp 200 16134 2453
mp 204 16131 16135
imp 3041 121
spec 110 5 2453
spec 16137 1 16138
subst 3079 1 5 2453 3222
mp 104 16139 16140
mp 108 2453 16141
intro 16142
mp 16129 16136 16143
intro 16144
gen 16145
gen 16146
mp 791 16128 16147
intro 16148
+ 5 278
= 16150 127
spec 4158 278 2453
* 5 661
+ 17 16153
= 16154 1
= 25 42
spec 15 5 2453
spec 16156 278 16157
subst 16155 279 127 15611 16158
mp 16151 16152 16159
intro 16160
mp 4160 2453 16161
intro 16162
gen 16163
mp 282 15606 16164
intro 16165
dne 16166
intro 16167
gen 16168
gen 16169
gen 16170
gen 16171
mp 788 16149 16172
intro 16173
* 6 248
s 16175
* 16176 1
* 14886 17
s 16178
= 16177 16179
imp 16180 89
all 16181
imp 16182 89
imp 2137 16183
all 16184
imp 16185 89
all 16186
imp 204 605
imp 483 16188
all 16189
* 6 389
s 16191
* 16192 1
* 13564 17
s 16194
= 16193 16195
imp 16196 89
all 16197
imp 16198 89
imp 656 16199
all 16200
imp 16201 89
all 16202
imp 16203 89
imp 16190 16204
imp 597 16205
spec 675 17 2453
spec 16206 5 16207
mp 726 16208 2453
mp 733 16209 2453
+ 14891 112
= 5 16211
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 15469 16216
imp 16217 89
imp 925 14563
imp 910 16219
all 16220
all 16221
imp 16222 89
imp 16218 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
s 15608
* 660 248
+ 16230 17
* 16229 16231
+ 248 16232
= 16233 695
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 693 16238
imp 16239 89
* 14921 112
s 16241
* 14920 351
+ 16243 127
* 16242 16244
+ 351 16245
= 16246 752
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 750 16251
imp 16252 89
imp 759 16253
imp 744 16254
all 16255
all 16256
imp 16257 89
imp 16240 16258
imp 16259 89
s 555
* 272 127
+ 16262 5
* 16261 16263
+ 127 16264
spec 16226 16265 2453
= 25 660
imp 16267 89
all 16268
imp 16269 89
imp 121 13787
spec 175 5 2453
spec 16271 272 16272
= 128 660
imp 16274 89
all 16275
imp 16276 89
imp 2361 121
imp 4466 16278
imp 108 863
imp 3590 16280
all 16281
spec 125 5 2453
spec 16282 112 16283
spec 16279 272 16284
mp 4127 16285 2453
+ 13465 1
= 16287 660
imp 16288 89
all 16289
imp 16290 89
= 128 13465
imp 16292 89
all 16293
imp 16294 89
* 51 248
= 2357 16296
imp 16297 89
all 16298
imp 16299 89
+ 16296 1
= 16301 5
imp 16302 89
all 16303
imp 16304 89
imp 16305 2361
imp 16300 16306
= 1114 17
imp 16308 89
all 16309
imp 16310 89
imp 108 2646
imp 16311 16312
all 16313
spec 125 112 2453
spec 16314 9001 16315
spec 16307 272 16316
= 112 9001
imp 6528 2361
spec 110 112 2453
spec 16319 9001 16320
= 1 13465
spec 56 112 2453
refl 9001
law 16324
subst 16322 9001 112 16323 16325
mp 16318 16321 16326
mp 16295 16317 16327
= 16301 796
imp 16329 89
all 16330
imp 16331 89
imp 2361 16332
imp 7682 16333
= 470 310
imp 16335 89
all 16336
imp 16337 89
+ 8998 1
= 16339 1386
imp 16340 89
all 16341
imp 16342 89
imp 108 16343
imp 16338 16344
all 16345
= 16339 148
imp 16347 89
all 16348
imp 16349 89
imp 108 16350
imp 726 16351
all 16352
all 16353
spec 157 51 2453
spec 16354 168 16355
spec 16346 112 16356
spec 16334 112 16357
mp 7678 16358 7691
spec 92 112 2453
mp 5789 16359 16360
mp 16291 16328 16361
mp 16277 16286 16362
mp 16270 16273 16363
mp 693 2453 16364
* 1 16263
+ 16366 127
* 16367 273
+ 16368 5
= 16265 16369
spec 16235 16367 2453
s 703
* 16372 16231
+ 248 16373
* 1 16231
+ 16375 248
* 16376 661
+ 16377 17
= 16374 16378
s 15470
* 14885 389
+ 16381 5
* 16380 16382
+ 389 16383
* 1 16382
+ 16385 389
* 16386 14886
+ 16387 5
= 16384 16388
all 16389
s 15493
* 14920 17
+ 16392 5
* 16391 16393
+ 17 16394
* 1 16393
+ 16396 17
* 16397 14921
+ 16398 5
= 16395 16399
all 16400
all 16401
spec 688 272 2453
spec 16402 127 16403
spec 16390 5 16404
spec 16379 1 16405
mp 16370 16371 16406
intro 16407
mp 16237 16365 16408
intro 16409
mp 16240 2453 16410
= 15548 16245
imp 16412 89
all 16413
imp 16414 89
* 14113 1
= 16416 5
imp 16417 89
all 16418
imp 16419 89
+ 312 5
= 16421 14150
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 14149 16426
imp 16427 89
imp 16420 16428
imp 14157 16429
+ 16381 112
* 16179 16431
= 169 14159
imp 16433 89
all 16434
imp 16435 89
+ 14164 17
= 341 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16436 16442
imp 16443 89
* 14159 1
= 16445 5
imp 16446 89
all 16447
imp 16448 89
+ 341 5
= 16450 16437
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16436 16455
imp 16456 89
imp 16449 16457
imp 16444 16458
all 16459
= 169 14673
imp 16461 89
all 16462
imp 16463 89
+ 14678 17
= 267 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16464 16470
imp 16471 89
* 14673 1
= 16473 5
imp 16474 89
all 16475
imp 16476 89
+ 267 5
= 16478 16465
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16464 16483
imp 16484 89
imp 16477 16485
imp 16472 16486
all 16487
all 16488
= 1045 695
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 693 16494
imp 16495 89
+ 1045 5
= 16497 695
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 693 16502
imp 16503 89
imp 707 16504
imp 16496 16505
all 16506
all 16507
all 16508
spec 721 389 2453
spec 16509 248 16510
spec 16489 5 16511
spec 16460 1 16512
spec 16430 16432 16513
mp 759 16514 2453
= 15548 16242
imp 16516 89
all 16517
imp 16518 89
* 390 351
s 16520
* 16521 127
s 16522
= 16416 16523
imp 16524 89
all 16525
imp 16526 89
* 16523 5
= 16416 16528
imp 16529 89
all 16530
imp 16531 89
imp 16527 16532
= 16445 17
imp 16534 89
all 16535
imp 16536 89
= 16445 69
imp 16538 89
all 16539
imp 16540 89
imp 16537 16541
all 16542
spec 503 16176 2453
spec 16543 16179 16544
spec 16533 16431 16545
* 6 351
s 16547
* 16548 1
= 16549 16523
imp 16550 89
all 16551
imp 16552 89
imp 2641 16553
spec 16554 5 2453
mp 744 16555 2453
mp 16519 16546 16556
mp 16415 16515 16557
intro 16558
intro 16559
gen 16560
gen 16561
mp 16257 16411 16562
intro 16563
mp 16260 16266 16564
intro 16565
mp 16228 2453 16566
intro 16567
gen 16568
mp 16187 16210 16569
intro 16570
dne 16571
intro 16572
intro 16573
intro 16574
gen 16575
gen 16576
gen 16577
gen 16578
mp 783 16174 16579
intro 16580
mp 693 2453 2453
intro 16582
intro 16583
mp 701 2453 16584
intro 16585
dne 16586
mp 693 2453 16587
mp 699 2453 2453
intro 16589
intro 16590
mp 701 2453 16591
intro 16592
dne 16593
= 2433 16211
imp 16595 89
all 16596
imp 16597 89
= 15470 17
imp 16599 89
all 16600
+ 14926 127
= 1477 16602
imp 16603 89
all 16604
imp 16605 89
* 8 14886
+ 16607 112
= 2433 16608
spec 16604 8 2453
* 18 14921
+ 16611 127
= 3712 16612
* 5 14886
+ 16614 112
subst 11490 389 16615 2453 11599
* 17 14921
+ 16617 127
+ 16618 1
= 16619 16612
* 14921 5
= 1 16621
refl 15470
law 16623
subst 16622 15470 17 2453 16624
subst 5083 17 15470 16625 5085
+ 16618 16621
= 16627 1
* 1 9645
+ 6554 112
+ 9646 16630
+ 5 16631
+ 10173 16632
+ 16629 16633
+ 1 16634
= 1 16612
= 16612 1
+ 9646 6554
+ 5 16638
+ 10173 16639
+ 16629 16640
+ 1 16641
+ 16642 112
+ 9666 6556
+ 17 16644
+ 7507 16645
+ 10881 16646
+ 5 16647
+ 16648 127
= 16649 1
+ 16641 112
+ 1 16651
+ 16647 127
+ 5 16653
= 16654 8
= 16653 1
+ 16640 112
+ 16629 16657
+ 16646 127
+ 10881 16659
+ 10881 1
= 16660 16661
= 16659 1
+ 16639 112
+ 10173 16664
+ 16645 127
+ 7507 16666
+ 7507 1
= 16667 16668
= 16666 1
+ 16638 112
+ 5 16671
+ 16644 127
+ 17 16673
= 16674 25
+ 16644 1
+ 6556 1
+ 9666 16677
= 16676 16678
+ 9803 5
+ 16680 1
+ 9803 8
= 16681 16682
all 16683
spec 23 9646 2453
spec 16684 6554 16685
spec 16679 112 16686
refl 16672
law 16688
subst 16675 16671 16631 16687 16689
+ 16645 1
+ 17 16676
= 16691 16692
+ 112 8
= 159 16694
all 16695
spec 23 5 2453
spec 16696 16638 16697
spec 16693 112 16698
subst 16670 16672 16632 16690 16699
refl 16665
law 16701
subst 16669 16664 16632 16700 16702
+ 16646 1
+ 7507 16691
= 16704 16705
+ 7509 5
+ 16707 1
+ 7509 8
= 16708 16709
all 16710
spec 23 10173 2453
spec 16711 16639 16712
spec 16706 112 16713
subst 16663 16665 16633 16703 16714
refl 16658
law 16716
subst 16662 16657 16633 16715 16717
+ 16647 1
+ 10881 16704
= 16719 16720
+ 10888 5
+ 16722 1
+ 10888 8
= 16723 16724
all 16725
spec 23 16629 2453
spec 16726 16640 16727
spec 16721 112 16728
subst 16656 16658 16634 16718 16729
refl 16652
law 16731
subst 16655 16651 16634 16730 16732
+ 16648 1
+ 5 16719
= 16734 16735
spec 23 1 2453
spec 22 16641 16737
spec 16736 112 16738
subst 16650 16652 16635 16733 16739
= 16612 11782
= 16611 1
+ 9645 248
+ 51 16743
* 13 16744
+ 5 17
+ 9637 389
+ 51 16747
* 16746 16748
= 16749 1
+ 16629 10173
+ 1 16751
+ 16752 16639
+ 10881 7507
+ 5 16754
+ 16755 16645
= 16756 1
+ 16751 16639
+ 1 16758
+ 16754 16645
+ 5 16760
= 16761 8
+ 16754 1
+ 10881 16668
= 16763 16764
spec 16726 10173 16727
spec 16765 16639 16766
refl 16759
law 16768
subst 16762 16758 16641 16767 16769
+ 16755 1
+ 5 16763
= 16771 16772
spec 22 16751 16737
spec 16773 16639 16774
subst 16757 16759 16642 16770 16775
* 1 16744
* 5 16744
+ 16777 16778
* 5 16748
* 17 16748
+ 16780 16781
= 16782 1
+ 16752 16778
+ 16755 16781
= 16785 16771
= 16781 1
* 5 16743
+ 6392 16788
* 17 51
* 17 16747
+ 16790 16791
= 16792 1
+ 5 16788
+ 17 16791
= 16795 25
+ 9637 1
* 17 16797
+ 9666 70
= 16798 16799
spec 10829 9645 10830
spec 16800 248 16801
refl 16794
law 16803
subst 16796 16788 16638 16802 16804
+ 1 16791
= 16792 16806
spec 53 5 2453
refl 16789
law 16809
subst 16807 6392 5 16808 16810
subst 16793 16794 16639 16805 16811
* 17 470
+ 16790 70
= 16813 16814
spec 10829 51 10830
spec 16815 16743 16816
subst 16787 16789 16639 16812 16817
refl 16784
law 16819
subst 16786 16778 16639 16818 16820
+ 1 16781
= 16782 16822
= 16780 1
* 1 16743
+ 52 16825
* 5 16747
+ 6392 16827
= 16828 1
+ 1 16825
+ 5 16827
= 16831 8
* 5 16797
+ 10881 59
= 16833 16834
spec 74 1 2453
spec 73 9645 16836
spec 16835 248 16837
refl 16830
law 16839
subst 16832 16825 16751 16838 16840
+ 1 16827
= 16828 16842
refl 16826
law 16844
subst 16843 52 1 6395 16845
subst 16829 16830 16752 16841 16846
* 5 470
+ 6392 59
= 16848 16849
spec 73 51 16836
spec 16850 16743 16851
subst 16824 16826 16752 16847 16852
refl 16779
law 16854
subst 16823 16777 16752 16853 16855
subst 16783 16784 16753 16821 16856
* 16746 1
+ 59 70
= 16858 16859
spec 80 1 2453
spec 79 5 16861
spec 16860 16744 16862
subst 16750 16779 16753 16857 16863
subst 16750 16753 16642 16776 16864
* 13 14886
* 16746 14921
= 16867 16858
= 14921 1
+ 16743 51
+ 16747 51
= 16871 1
+ 9645 8771
+ 9637 470
+ 51 16797
= 16874 16875
+ 9668 8
+ 9668 1
+ 5 16878
= 16877 16879
all 16880
spec 34 9645 2453
spec 16881 51 16882
spec 16876 248 16883
+ 9645 8800
+ 9637 8667
= 16886 16797
refl 16885
law 16888
subst 16887 8800 8771 8803 16889
+ 16747 1
+ 9637 1114
= 16891 16892
+ 9668 5
+ 16894 1
= 16895 16877
all 16896
spec 23 9645 2453
spec 16897 248 16898
spec 16893 51 16899
subst 16872 16885 16873 16890 16900
subst 16872 16873 16744 16884 16901
s 16743
= 1 16871
+ 16743 0
s 16905
+ 16747 0
s 16907
= 16908 193
add0 16743
law 16910
refl 16906
law 16912
subst 16909 16905 16743 16911 16913
addS 16743 0
law 16915
subst 16872 16906 16903 16914 16916
refl 16870
law 16918
subst 16904 16870 16903 16917 16919
= 14921 193
= 14920 1
+ 51 127
* 16923 248
* 8771 389
= 16925 1
+ 248 9645
spec 8801 9645 8802
+ 16296 9645
* 51 389
+ 16930 9637
+ 1 9637
= 16931 16932
spec 56 248 2453
refl 16929
law 16935
subst 16933 16296 248 16934 16936
= 10836 10838
spec 9062 127 9063
spec 16938 248 16939
subst 16926 16929 16927 16937 16940
subst 16926 16927 16743 16928 16941
= 14920 6547
= 310 1
+ 127 51
spec 11290 51 11291
= 1 8800
= 8800 1
s 6219
= 8807 193
add0 127
law 16951
refl 16949
law 16953
subst 16950 6219 127 16952 16954
addS 127 0
law 16956
subst 16948 16949 349 16955 16957
refl 16945
law 16959
subst 16947 16945 349 16958 16960
subst 16944 16945 16923 16946 16961
refl 14885
law 16963
subst 16943 349 16923 16962 16964
subst 16922 16924 16743 16942 16965
refl 14886
law 16967
subst 16921 14885 16743 16966 16968
subst 16869 16903 16870 16920 16969
subst 16869 16870 16744 16902 16970
refl 16866
law 16972
subst 16868 14886 16744 16971 16973
= 16611 14926
spec 16156 1 16157
refl 16607
law 16977
subst 16975 8 13 16976 16978
subst 16742 16866 16745 16974 16979
subst 16742 16745 16642 16865 16980
refl 16608
law 16982
subst 16741 16607 16642 16981 16983
subst 16637 16643 16635 16740 16984
subst 16636 16608 16635 16985 16983
+ 16632 16752
+ 6556 127
+ 9666 16988
+ 17 16989
+ 16990 16755
= 16991 1
+ 10173 16631
+ 16629 16993
+ 1 16994
+ 5 16995
+ 7507 16989
+ 10881 16997
+ 5 16998
+ 17 16999
= 17000 1
+ 5 16994
+ 1 17002
+ 17 16998
+ 5 17004
= 17005 8
= 17004 1
+ 5 16993
+ 16629 17008
+ 17 16997
+ 10881 17010
= 17011 16661
+ 17 16668
+ 7507 25
= 17013 17014
+ 5 113
= 16694 17016
all 17017
spec 34 5 2453
spec 17018 10173 17019
spec 17015 16631 17020
refl 17009
law 17022
subst 17012 17008 16633 17021 17023
+ 17 16661
+ 10881 25
= 17025 17026
spec 17018 16629 17019
spec 17027 16993 17028
subst 17007 17009 16634 17024 17029
refl 17003
law 17031
subst 17006 17002 16634 17030 17032
spec 17018 1 17019
spec 32 16994 17034
subst 17001 17003 16635 17033 17035
+ 16631 16752
+ 5 17037
+ 16989 16755
+ 17 17039
= 17040 25
= 17039 1
+ 10173 16630
+ 16629 17043
+ 1 17044
+ 9646 17045
+ 7507 16988
+ 10881 17047
+ 5 17048
+ 9666 17049
= 17050 1
+ 9646 17044
+ 1 17052
+ 9666 17048
+ 5 17054
= 17055 8
= 17054 1
+ 9646 17043
+ 16629 17058
+ 9666 17047
+ 10881 17060
= 17061 16661
+ 9666 16668
+ 9666 1
+ 7507 17064
= 17063 17065
+ 9803 1
+ 5 17067
= 16682 17068
all 17069
spec 34 9646 2453
spec 17070 10173 17071
spec 17066 16630 17072
refl 17059
law 17074
subst 17062 17058 16993 17073 17075
+ 9666 16661
+ 10881 17064
= 17077 17078
spec 17070 16629 17071
spec 17079 17043 17080
subst 17057 17059 16994 17076 17081
refl 17053
law 17083
subst 17056 17052 16994 17082 17084
+ 9666 8
+ 5 17064
= 17086 17087
spec 17070 1 17071
spec 17088 17044 17089
subst 17051 17053 16995 17085 17090
+ 16630 16752
+ 9646 17092
+ 16988 16755
+ 9666 17094
= 17095 17064
= 17094 1
+ 10173 112
+ 16629 17098
+ 1 17099
+ 6554 17100
+ 7507 127
+ 10881 17102
+ 5 17103
+ 6556 17104
= 17105 1
+ 6554 17099
+ 1 17107
+ 6556 17103
+ 5 17109
= 17110 8
= 17109 1
+ 6554 17098
+ 16629 17113
+ 6556 17102
+ 10881 17115
= 17116 16661
+ 6556 16668
+ 7507 16677
= 17118 17119
+ 9091 8
+ 5 9107
= 17121 17122
all 17123
spec 34 6554 2453
spec 17124 10173 17125
spec 17120 112 17126
refl 17114
law 17128
subst 17117 17113 17043 17127 17129
+ 6556 16661
+ 10881 16677
= 17131 17132
spec 17124 16629 17125
spec 17133 17098 17134
subst 17112 17114 17044 17130 17135
refl 17108
law 17137
subst 17111 17107 17044 17136 17138
+ 6556 8
+ 5 16677
= 17140 17141
spec 17124 1 17125
spec 17142 17099 17143
subst 17106 17108 17045 17139 17144
+ 112 16752
+ 6554 17146
+ 127 16755
+ 6556 17148
= 17149 16677
= 17148 1
+ 112 16751
+ 1 17152
+ 127 16754
+ 5 17154
= 17155 8
= 17154 1
+ 112 10173
+ 16629 17158
+ 127 7507
+ 10881 17160
= 17161 16661
= 128 11782
spec 15 112 2453
spec 17163 10173 17164
refl 17159
law 17166
subst 17162 17158 17098 17165 17167
+ 127 16661
+ 10881 128
= 17169 17170
+ 248 8
+ 5 2357
= 17172 17173
all 17174
spec 34 112 2453
spec 17175 16629 17176
spec 17171 10173 17177
subst 17157 17159 17099 17168 17178
refl 17153
law 17180
subst 17156 17152 17099 17179 17181
+ 5 128
= 9135 17183
spec 17175 1 17176
spec 17184 16751 17185
subst 17151 17153 17100 17182 17186
refl 17147
law 17188
subst 17150 17146 17100 17187 17189
+ 16988 1
+ 6556 128
= 17191 17192
+ 9091 5
+ 17194 1
= 17195 17121
all 17196
spec 23 6554 2453
spec 17197 112 17198
spec 17193 16752 17199
subst 17097 17147 17101 17190 17200
subst 17097 17101 17045 17145 17201
refl 17093
law 17203
subst 17096 17092 17045 17202 17204
+ 16989 1
+ 9666 17191
= 17206 17207
spec 16684 16630 16685
spec 17208 16752 17209
subst 17042 17093 17046 17205 17210
subst 17042 17046 16995 17091 17211
refl 17038
law 17213
subst 17041 17037 16995 17212 17214
+ 16990 1
+ 17 17206
= 17216 17217
spec 16696 16631 16697
spec 17218 16752 17219
subst 16992 17038 16996 17215 17220
subst 16992 16996 16635 17036 17221
+ 16632 15470
+ 16990 16621
= 17224 17216
= 16621 1
* 16744 1
* 16748 5
= 17228 1
* 16743 1
+ 55 17230
* 16747 5
+ 252 17232
= 17233 1
+ 1 17230
+ 5 17232
= 17236 8
= 17232 1
* 9645 1
+ 17239 10181
* 9637 5
+ 17241 7515
= 17242 1
+ 16629 10181
+ 10881 7515
= 17245 16661
refl 17244
law 17247
subst 17246 10181 10173 10186 17248
= 17242 10845
= 17241 1
* 127 10173
* 248 7507
= 17253 1
* 10222 248
* 6554 1
* 5 10181
= 17256 17257
spec 85 127 10178
spec 17258 248 17259
* 3077 248
* 6567 389
= 17262 6547
= 10181 10173
spec 66 127 2453
spec 17264 1 17265
refl 17261
law 17267
subst 17263 3077 10222 17266 17268
= 1 17262
spec 10560 1 10561
spec 10129 248 17271
subst 17270 17261 17252 17272 17268
subst 17254 17261 17255 17269 17273
subst 17254 17255 16629 17260 17274
* 127 10181
* 248 7515
= 17277 10181
refl 17276
law 17279
subst 17278 10181 10173 10186 17280
spec 11055 1 11056
subst 17251 17276 17252 17281 17282
subst 17251 17252 16629 17275 17283
refl 17240
law 17285
subst 17250 17239 16629 17284 17286
subst 17243 17244 16751 17249 17287
* 16747 1
+ 11053 6520
= 17289 17290
* 16894 1
+ 11079 59
= 17292 17293
all 17294
spec 80 9645 2453
spec 17295 248 17296
spec 17291 1 17297
subst 17238 17240 16751 17288 17298
refl 17235
law 17300
subst 17237 17230 16751 17299 17301
+ 1 17232
= 17233 17303
refl 17231
law 17305
subst 17304 55 1 10847 17306
subst 17234 17235 16752 17302 17307
* 16748 1
+ 55 17289
= 17309 17310
spec 9062 16743 9063
spec 17311 1 17312
subst 17229 17231 16752 17308 17313
= 16621 64
subst 17315 14886 16744 16971 16624
subst 17226 17227 16752 17314 17316
refl 17223
law 17318
subst 17225 15470 16752 17317 17319
+ 1 16621
= 16627 17321
= 16618 1
= 16618 11782
= 16617 1
= 16617 70
refl 16614
law 17327
subst 17326 14886 16744 16971 17328
subst 17325 16778 16639 16818 17329
refl 16615
law 17331
subst 17324 16614 16639 17330 17332
subst 17323 16664 16632 16700 17333
+ 16615 15470
refl 17335
law 17336
subst 17322 16615 16632 17334 17337
subst 16628 17223 16987 17320 17338
subst 16628 16987 16635 17222 17339
subst 16628 16635 16608 16986 17340
subst 16620 15470 17 16626 17341
subst 16613 16615 389 16616 17342
mp 16609 16610 17343
intro 17344
mp 16606 2453 17345
intro 17346
gen 17347
mp 16601 2453 17348
intro 17349
dne 17350
mp 16598 2453 17351
intro 17352
gen 17353
mp 698 16594 17354
intro 17355
dne 17356
mp 712 16588 17357
intro 17358
intro 17359
intro 17360
gen 17361
gen 17362
gen 17363
gen 17364
gen 17365
mp 722 16581 17366
intro 17367
+ 2991 17
* 893 17369
+ 112 17370
= 17371 1
* 1 6539
* 112 112
* 17 17374
* 1 17375
+ 17 6539
+ 5 17377
+ 17376 17378
+ 17373 17379
+ 9633 17380
+ 64 17381
* 5 17369
+ 17383 112
* 17384 349
+ 17385 17
= 1 17386
= 17386 1
+ 17376 17377
+ 17373 17389
+ 9633 17390
+ 64 17391
+ 17392 5
* 112 127
* 5 17394
* 127 127
* 112 17396
* 5 17397
+ 112 17394
+ 17398 17399
+ 17395 17400
+ 9679 17401
+ 6537 17402
+ 17403 17
= 17404 1
+ 17391 5
+ 64 17406
+ 17402 17
+ 6537 17408
= 17409 10397
= 17408 1
+ 17390 5
+ 9633 17412
+ 17401 17
+ 9679 17414
= 17415 9708
= 17414 1
+ 17389 5
+ 17373 17418
+ 17400 17
+ 17395 17420
+ 17395 1
= 17421 17422
= 17420 1
+ 17377 5
+ 17376 17425
+ 17399 17
+ 17398 17427
+ 17398 1
= 17428 17429
= 17427 1
+ 5 6539
+ 17 17432
+ 112 25
+ 17 113
= 17434 17435
all 17184
spec 34 17 2453
spec 17437 5 17438
spec 17436 6539 17439
+ 17 10375
+ 17394 17
+ 112 17442
= 17443 113
+ 17394 1
+ 1 17394
= 17445 17446
spec 15 6539 2453
spec 17447 5 17448
refl 17441
law 17450
subst 17444 10375 17432 17449 17451
+ 17399 1
+ 112 17445
= 17453 17454
spec 9137 6539 9138
spec 17455 5 17456
subst 17431 17441 17433 17452 17457
subst 17431 17433 17378 17440 17458
refl 17426
law 17460
subst 17430 17425 17378 17459 17461
+ 17400 1
+ 17398 17453
= 17463 17464
* 248 248
* 127 17466
* 17 17467
+ 17468 5
+ 17469 1
+ 17468 8
= 17470 17471
all 17472
spec 23 17376 2453
spec 17473 17377 17474
spec 17465 5 17475
subst 17424 17426 17379 17462 17476
refl 17419
law 17478
subst 17423 17418 17379 17477 17479
+ 17401 1
+ 17395 17463
= 17481 17482
* 17 9645
+ 17484 5
+ 17485 1
+ 17484 8
= 17486 17487
all 17488
spec 23 17373 2453
spec 17489 17389 17490
spec 17483 5 17491
subst 17417 17419 17380 17480 17492
refl 17413
law 17494
subst 17416 17412 17380 17493 17495
+ 17402 1
+ 9679 17481
= 17497 17498
spec 10084 17390 10085
spec 17499 5 17500
subst 17411 17413 17381 17496 17501
refl 17407
law 17503
subst 17410 17406 17381 17502 17504
+ 17403 1
+ 6537 17497
= 17506 17507
spec 11310 17391 11311
spec 17508 5 17509
subst 17405 17407 17382 17505 17510
= 17386 42
= 17385 1
+ 17373 17
+ 64 17514
+ 51 112
* 17515 17516
+ 17395 112
+ 6537 17518
* 17519 16923
= 17520 1
+ 64 9633
+ 17522 17390
+ 6537 9679
+ 17524 1
+ 6537 9708
= 17525 17526
spec 11310 9633 11311
spec 17527 17390 17528
* 64 17516
* 17514 17516
+ 17530 17531
* 6537 16923
* 17518 16923
+ 17533 17534
= 17535 1
+ 17522 17531
+ 17524 17534
= 17538 17525
= 17534 1
+ 17373 17376
+ 17541 17377
+ 17395 17398
+ 17543 1
+ 17395 17429
= 17544 17545
spec 17489 17376 17490
spec 17546 17377 17547
* 17373 17516
* 17 17516
+ 17549 17550
* 17395 16923
* 112 16923
+ 17552 17553
= 17554 1
+ 17541 17550
+ 17543 17553
= 17557 17544
= 17553 1
+ 16790 6539
* 112 51
+ 17561 17394
= 17562 17446
spec 53 17 2453
refl 17560
law 17565
subst 17563 16790 17 17564 17566
* 112 470
+ 17561 492
= 17568 17569
* 127 8
* 127 5
+ 17572 3077
= 17571 17573
all 17574
spec 74 17 2453
spec 17575 51 17576
spec 17570 112 17577
subst 17559 17560 17377 17567 17578
refl 17556
law 17580
subst 17558 17550 17377 17579 17581
+ 1 17553
= 17554 17583
= 17552 1
* 17373 51
* 17373 112
+ 17586 17587
* 17395 51
* 17395 127
+ 17589 17590
= 17591 1
+ 17373 17587
+ 17395 17590
= 17594 17422
= 17590 1
* 6539 112
* 1 17597
* 17394 127
* 5 17599
= 17600 59
* 17394 1
* 112 3077
= 17602 17603
* 17572 1
* 127 59
= 17605 17606
all 17607
spec 86 17 2453
spec 17608 112 17609
spec 17604 112 17610
refl 17598
law 17612
subst 17601 17597 17375 17611 17613
* 17395 1
* 5 17602
= 17615 17616
spec 85 6539 10178
spec 17617 112 17618
subst 17596 17598 17376 17614 17619
refl 17593
law 17621
subst 17595 17587 17376 17620 17622
+ 1 17590
= 17591 17624
spec 53 17373 2453
refl 17588
law 17627
subst 17625 17586 17373 17626 17628
subst 17592 17593 17541 17623 17629
* 17395 470
+ 17589 17615
= 17631 17632
* 17484 8
* 17484 5
* 17484 1
+ 17635 17636
= 17634 17637
all 17638
spec 74 17373 2453
spec 17639 51 17640
spec 17633 112 17641
subst 17585 17588 17541 17630 17642
refl 17551
law 17644
subst 17584 17549 17541 17643 17645
subst 17555 17556 17542 17582 17646
* 17518 1
+ 17615 492
= 17648 17649
* 17485 1
+ 17636 59
= 17651 17652
all 17653
spec 80 17373 2453
spec 17654 17 17655
spec 17650 17516 17656
subst 17540 17551 17542 17647 17657
subst 17540 17542 17390 17548 17658
refl 17537
law 17660
subst 17539 17531 17390 17659 17661
+ 1 17534
= 17535 17663
= 17533 1
* 64 51
+ 17666 10322
* 6537 51
+ 17668 10325
= 17669 1
+ 64 10322
+ 6537 10325
= 17672 10397
refl 17671
law 17674
subst 17673 10322 9633 10367 17675
+ 1 10325
= 17669 17677
spec 53 64 2453
refl 17667
law 17680
subst 17678 17666 64 17679 17681
subst 17670 17671 17522 17676 17682
* 6537 470
+ 17668 10363
= 17684 17685
spec 11270 51 11271
spec 17686 112 17687
subst 17665 17667 17522 17683 17688
refl 17532
law 17690
subst 17664 17530 17522 17689 17691
subst 17536 17537 17523 17662 17692
* 17519 1
+ 10363 17648
= 17694 17695
spec 10379 17514 10380
spec 17696 17516 17697
subst 17521 17532 17523 17693 17698
subst 17521 17523 17392 17529 17699
* 17515 387
* 17519 349
= 17702 17694
= 349 1
+ 112 51
spec 17163 51 17164
= 1 16945
= 16945 1
s 6186
= 16949 193
add0 112
law 17711
refl 17709
law 17713
subst 17710 6186 112 17712 17714
addS 112 0
law 17716
subst 17708 17709 387 17715 17717
refl 17705
law 17719
subst 17707 17705 387 17718 17720
subst 17704 17705 17516 17706 17721
refl 17701
law 17723
subst 17703 387 17516 17722 17724
* 1 349
= 17385 17726
= 17384 1
+ 64 17373
+ 17729 17
+ 6537 17395
+ 17731 1
+ 6537 17422
= 17732 17733
spec 11310 17373 11311
spec 17734 17 17735
= 17384 3712
= 17383 1
* 1 17432
* 5 25
+ 6537 59
= 17740 17741
spec 73 5 16836
spec 17742 6539 17743
= 17383 59
= 17369 1
= 17369 42
= 3077 10222
spec 66 112 2453
spec 17748 17 17749
refl 678
law 17751
subst 17747 586 6539 17750 17752
subst 17746 10375 17432 17449 17753
refl 681
law 17755
subst 17745 678 17432 17754 17756
subst 17738 17739 17729 17744 17757
refl 682
law 17759
subst 17737 681 17729 17758 17760
subst 17728 17730 17515 17736 17761
refl 683
law 17763
subst 17727 682 17515 17762 17764
subst 17513 17701 17517 17725 17765
subst 17513 17517 17392 17700 17766
refl 684
law 17768
subst 17512 683 17392 17767 17769
subst 17388 17393 17382 17511 17770
subst 17387 684 17382 17771 17769
+ 17376 17432
+ 17373 17773
+ 9633 17774
+ 64 17775
+ 17 17776
+ 17 17394
+ 17398 17778
+ 17395 17779
+ 9679 17780
+ 6537 17781
+ 112 17782
= 17783 1
+ 17 17775
+ 64 17785
+ 112 17781
+ 6537 17787
= 17788 10397
= 17787 1
+ 17 17774
+ 9633 17791
+ 112 17780
+ 9679 17793
= 17794 9708
= 17793 1
+ 17 17773
+ 17373 17797
+ 112 17779
+ 17395 17799
= 17800 17422
= 17799 1
+ 17376 17433
+ 112 17778
+ 17398 17804
= 17805 17429
refl 17803
law 17807
subst 17806 17433 17378 17440 17808
+ 112 17429
+ 17398 113
= 17810 17811
spec 17437 17376 17438
spec 17812 17432 17813
subst 17802 17803 17379 17809 17814
refl 17798
law 17816
subst 17801 17797 17379 17815 17817
+ 112 17422
+ 17395 113
= 17819 17820
spec 17437 17373 17438
spec 17821 17773 17822
subst 17796 17798 17380 17818 17823
refl 17792
law 17825
subst 17795 17791 17380 17824 17826
+ 112 9708
+ 9679 113
= 17828 17829
spec 17437 9633 17438
spec 17830 17774 17831
subst 17790 17792 17381 17827 17832
refl 17786
law 17834
subst 17789 17785 17381 17833 17835
+ 112 10397
+ 6537 113
= 17837 17838
spec 17437 64 17438
spec 17839 17775 17840
subst 17784 17786 17382 17836 17841
= 17371 113
= 17370 1
+ 1 6571
+ 51 17845
* 17846 17432
+ 5 9643
+ 51 17848
* 17849 17778
= 17850 1
+ 9633 17541
+ 64 17852
+ 17432 17853
+ 9679 17543
+ 6537 17855
+ 17778 17856
= 17857 1
+ 17376 6539
+ 17373 17859
+ 9633 17860
+ 64 17861
+ 5 17862
+ 17398 17394
+ 17395 17864
+ 9679 17865
+ 6537 17866
+ 17 17867
= 17868 1
+ 5 17861
+ 64 17870
+ 17 17866
+ 6537 17872
= 17873 10397
= 17872 1
+ 5 17860
+ 9633 17876
+ 17 17865
+ 9679 17878
= 17879 9708
= 17878 1
+ 5 17859
+ 17373 17882
+ 17 17864
+ 17395 17884
= 17885 17422
+ 17 17429
+ 17398 25
= 17887 17888
spec 17018 17376 17019
spec 17889 6539 17890
refl 17883
law 17892
subst 17886 17882 17773 17891 17893
+ 17 17422
+ 17395 25
= 17895 17896
spec 17018 17373 17019
spec 17897 17859 17898
subst 17881 17883 17774 17894 17899
refl 17877
law 17901
subst 17880 17876 17774 17900 17902
+ 17 9708
+ 9679 25
= 17904 17905
spec 17018 9633 17019
spec 17906 17860 17907
subst 17875 17877 17775 17903 17908
refl 17871
law 17910
subst 17874 17870 17775 17909 17911
+ 17 10397
+ 6537 25
= 17913 17914
spec 17018 64 17019
spec 17915 17861 17916
subst 17869 17871 17776 17912 17917
+ 6539 17853
+ 5 17919
+ 17394 17856
+ 17 17921
= 17922 25
= 17921 1
+ 6539 17852
+ 64 17925
+ 17394 17855
+ 6537 17927
= 17928 10397
= 17927 1
+ 6539 17541
+ 9633 17931
+ 17394 17543
+ 9679 17933
= 17934 9708
= 17933 1
+ 6539 17376
+ 17373 17937
+ 17394 17398
+ 17395 17939
= 17940 17422
spec 17447 17376 17448
refl 17938
law 17943
subst 17941 17937 17859 17942 17944
+ 17394 17422
+ 17395 17445
= 17946 17947
+ 9645 8
+ 9645 1
+ 5 17950
= 17949 17951
all 17952
spec 34 6539 2453
spec 17953 17373 17954
spec 17948 17376 17955
subst 17936 17938 17860 17945 17956
refl 17932
law 17958
subst 17935 17931 17860 17957 17959
+ 17394 9708
+ 9679 17445
= 17961 17962
spec 17953 9633 17954
spec 17963 17541 17964
subst 17930 17932 17861 17960 17965
refl 17926
law 17967
subst 17929 17925 17861 17966 17968
+ 17394 10397
+ 6537 17445
= 17970 17971
spec 17953 64 17954
spec 17972 17852 17973
subst 17924 17926 17862 17969 17974
refl 17920
law 17976
subst 17923 17919 17862 17975 17977
+ 17778 1
+ 17 17445
= 17979 17980
spec 16696 6539 16697
spec 17981 17853 17982
subst 17858 17920 17863 17978 17983
subst 17858 17863 17776 17918 17984
* 51 17432
* 17845 17432
+ 17986 17987
* 51 17778
* 17848 17778
+ 17989 17990
= 17991 1
+ 17432 17987
+ 17778 17990
= 17994 17979
= 17990 1
+ 9633 17376
+ 17729 17997
+ 9679 17398
+ 17731 17999
= 18000 1
+ 17373 17997
+ 64 18002
+ 17395 17999
+ 6537 18004
= 18005 10397
+ 17395 9708
+ 9679 17422
= 18007 18008
+ 17484 1
+ 5 18010
= 17487 18011
all 18012
spec 34 17373 2453
spec 18013 9633 18014
spec 18009 17376 18015
refl 18003
law 18017
subst 18006 18002 17852 18016 18018
spec 17734 17997 17735
subst 18001 18003 17853 18019 18020
* 6571 17432
+ 17739 18022
* 5 17778
* 9643 17778
+ 18024 18025
= 18026 1
+ 17729 18022
+ 17731 18025
= 18029 17732
= 18025 1
* 6571 5
* 6571 6539
+ 18032 18033
* 9643 17
* 9643 17394
+ 18035 18036
= 18037 1
+ 9633 18033
+ 9679 18036
= 18040 9708
= 18036 1
* 112 6539
* 1 18043
* 127 17394
* 5 18045
= 18046 59
= 18045 1
* 586 112
* 2991 127
= 18050 10222
refl 18049
law 18052
subst 18051 586 6539 17750 18053
= 1 18050
* 2991 1
* 127 492
= 18056 18057
spec 10130 17 10131
spec 18058 112 18059
subst 18055 18049 18043 18060 18053
subst 18048 18049 17597 18054 18061
subst 18048 17597 17375 17611 18062
refl 18044
law 18064
subst 18047 18043 17375 18063 18065
* 9643 1
* 5 3077
= 18067 18068
spec 85 112 10178
spec 18069 6539 18070
subst 18042 18044 17376 18066 18071
refl 18039
law 18073
subst 18041 18033 17376 18072 18074
+ 1 18036
= 18037 18076
= 18035 1
* 1 148
* 5 146
= 18080 59
spec 17748 5 17749
refl 18079
law 18083
subst 18081 148 9632 18082 18084
spec 18069 5 18070
subst 18078 18079 9633 18085 18086
refl 18034
law 18088
subst 18077 18032 9633 18087 18089
subst 18038 18039 17997 18075 18090
* 9643 25
+ 18035 18067
= 18092 18093
* 6532 8
* 6532 5
* 6532 1
+ 18096 18097
= 18095 18098
all 18099
spec 74 6571 2453
spec 18100 5 18101
spec 18094 6539 18102
subst 18031 18034 17997 18091 18103
refl 18028
law 18105
subst 18030 18022 17997 18104 18106
+ 1 18025
= 18026 18108
refl 18023
law 18110
subst 18109 17739 17729 17744 18111
subst 18027 18028 17998 18107 18112
* 17848 1
+ 59 18067
= 18114 18115
spec 79 6571 16861
spec 18116 17432 18117
subst 17996 18023 17998 18113 18118
subst 17996 17998 17853 18021 18119
refl 17993
law 18121
subst 17995 17987 17853 18120 18122
+ 1 17990
= 17991 18124
= 17989 1
* 51 6539
+ 252 18127
* 51 17394
+ 8998 18129
= 18130 1
+ 5 18127
+ 17 18129
= 18133 25
spec 56 6539 2453
refl 18132
law 18136
subst 18134 18127 6539 18135 18137
+ 1 18129
= 18130 18139
refl 18128
law 18141
subst 18140 252 5 10466 18142
subst 18131 18132 17432 18138 18143
* 51 25
+ 8998 55
= 18145 18146
spec 10299 5 10300
spec 18147 6539 18148
subst 18126 18128 17432 18144 18149
refl 17988
law 18151
subst 18125 17986 17432 18150 18152
subst 17992 17993 17854 18123 18153
* 17849 1
+ 55 18114
= 18155 18156
spec 9062 17845 9063
spec 18157 17432 18158
subst 17851 17988 17854 18154 18159
subst 17851 17854 17776 17985 18160
* 17846 678
* 17849 17369
= 18163 18155
refl 18162
law 18165
subst 18164 678 17432 17754 18166
* 1 17369
= 17370 18168
= 893 1
+ 17845 51
+ 17848 51
= 18172 1
+ 51 6571
+ 1 18174
+ 5 470
= 18176 8698
spec 34 1 2453
spec 33 51 18178
spec 18177 6571 18179
+ 6571 51
+ 1 18181
+ 9643 51
+ 5 18183
= 18184 8
+ 9643 1
+ 1 9643
= 18186 18187
spec 15 6571 2453
spec 18188 51 18189
refl 18182
law 18191
subst 18185 18181 18174 18190 18192
+ 17848 1
+ 5 18186
= 18194 18195
spec 22 6571 16737
spec 18196 51 18197
subst 18173 18182 18175 18193 18198
subst 18173 18175 17846 18180 18199
s 17845
= 1 18172
+ 17845 0
s 18203
+ 17848 0
s 18205
= 18206 193
add0 17845
law 18208
refl 18204
law 18210
subst 18207 18203 17845 18209 18211
addS 17845 0
law 18213
subst 18173 18204 18201 18212 18214
refl 18171
law 18216
subst 18202 18171 18201 18215 18217
= 893 193
= 796 1
* 17516 1
* 16923 5
= 18222 1
+ 55 492
+ 252 17572
= 18225 1
+ 1 492
+ 5 17572
= 18228 8
spec 17748 1 17749
refl 18227
law 18231
subst 18229 492 6571 18230 18232
+ 1 17572
= 18225 18234
refl 18224
law 18236
subst 18235 55 1 10847 18237
subst 18226 18227 17845 18233 18238
* 16923 1
+ 55 3077
= 18240 18241
spec 9062 112 9063
spec 18242 1 18243
subst 18223 18224 17845 18239 18244
= 796 64
refl 541
law 18247
subst 18246 387 17516 17722 18248
subst 18220 18221 17845 18245 18249
refl 677
law 18251
subst 18219 541 17845 18250 18252
subst 18170 18201 18171 18218 18253
subst 18170 18171 17846 18200 18254
refl 679
law 18256
subst 18169 677 17846 18255 18257
subst 17844 18162 17847 18167 18258
subst 17844 17847 17776 18161 18259
refl 680
law 18261
subst 17843 679 17776 18260 18262
subst 17372 17777 17382 17842 18263
subst 17372 17382 684 17772 18264
gen 18265
gen 18266
gen 18267
gen 18268
mp 689 17368 18269
intro 18270
imp 656 16183
all 18272
imp 18273 89
all 18274
imp 18275 89
imp 204 18276
all 18277
spec 18277 1 2453
spec 92 1 2453
mp 92 18279 18280
intro 18281
imp 540 16183
all 18283
imp 18284 89
all 18285
imp 18286 89
imp 612 18287
imp 18277 18288
all 18289
imp 1240 667
all 18291
imp 18292 89
all 18293
imp 18294 89
imp 97 18295
ind 18277
* 6 112
s 18298
* 18299 1
* 273 0
s 18301
= 18300 18302
imp 18303 89
all 18304
imp 18305 89
imp 1240 18306
all 18307
spec 18293 0 2453
spec 181 1 2453
imp 97 186
imp 454 18311
imp 108 12340
imp 1741 18313
all 18314
spec 125 193 2453
spec 18315 0 18316
spec 18312 1 18317
mp 1240 18318 2453
mp 97 18319 4035
mp 180 18310 18320
intro 18321
dne 18322
intro 18323
gen 18324
mp 18308 18309 18325
intro 18326
intro 18327
mp 18296 18297 18328
spec 15429 5 15430
mp 102 18330 15432
mp 612 18331 2453
mp 204 2453 18332
* 14921 17
s 18334
= 16193 18335
imp 18336 89
all 18337
imp 18338 89
imp 5970 18339
all 18340
imp 18341 89
all 18342
imp 18343 89
* 617 5
= 18345 16380
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
* 746 5
= 18352 16391
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
imp 2137 18359
imp 5789 18360
imp 14919 18361
imp 14912 18362
imp 14501 14969
imp 483 18364
all 18365
* 912 5
s 16416
= 18367 18368
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 612 18375
imp 4160 18376
imp 18366 18377
imp 14965 18378
all 18379
= 470 351
imp 18381 89
all 18382
imp 18383 89
= 59 312
imp 18385 89
all 18386
imp 18387 89
imp 601 18388
imp 483 18389
all 18390
* 944 5
* 14233 1
s 18393
= 18392 18394
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 612 18401
imp 234 18402
imp 18391 18403
imp 18384 18404
all 18405
all 18406
spec 633 112 2453
spec 18407 17 18408
spec 18380 17 18409
spec 18363 5 18410
mp 597 18411 2453
mp 608 18412 2453
spec 92 17 2453
mp 5733 18413 18414
mp 965 18415 2453
= 7 310
imp 18417 89
all 18418
imp 18419 89
* 16521 17
s 18421
= 16549 18422
imp 18423 89
all 18424
imp 18425 89
imp 18420 18426
all 18427
imp 18428 89
all 18429
imp 18430 89
= 7 390
imp 18432 89
all 18433
imp 18434 89
* 15182 1
* 15213 17
s 18437
= 18436 18438
imp 18439 89
all 18440
imp 18441 89
imp 18435 18442
all 18443
imp 18444 89
all 18445
imp 18446 89
* 127 18422
+ 18448 17
* 16521 18449
s 18450
= 16549 18451
imp 18452 89
all 18453
imp 18454 89
imp 18420 18455
all 18456
* 17 16380
+ 18458 1
spec 18445 18459 2453
* 944 1
= 18461 5
imp 18462 89
all 18463
imp 18464 89
s 16621
* 16242 18466
* 112 18466
+ 18468 5
* 14921 18469
s 18470
= 1 18451
* 16521 1
s 18473
* 127 18474
+ 18475 1
* 16521 18476
s 18477
* 16523 18474
= 18478 18479
* 15213 1
s 18481
* 5 18482
+ 18483 1
* 15213 18484
s 18485
* 15213 5
s 18487
* 18488 18482
= 18486 18489
all 18490
spec 644 14921 2453
spec 18491 112 18492
spec 18480 5 18493
refl 18471
law 18495
subst 18472 18471 18467 18494 18496
imp 4454 89
* 16523 18422
= 16549 18499
imp 18500 89
all 18501
imp 18502 89
* 15213 248
s 18504
= 18461 18505
imp 18506 89
all 18507
imp 18508 89
* 18505 5
= 18461 18510
imp 18511 89
all 18512
imp 18513 89
imp 18509 18514
= 16473 17
imp 18516 89
all 18517
imp 18518 89
= 16473 69
imp 18520 89
all 18521
imp 18522 89
imp 18519 18523
all 18524
* 193 389
s 18526
spec 503 18527 2453
spec 18525 16242 18528
spec 18515 18466 18529
= 18436 18505
imp 18531 89
all 18532
imp 18533 89
imp 2641 18534
spec 18535 1 2453
spec 209 127 16130
spec 506 1 2453
spec 505 127 18538
mp 18420 18539 2453
mp 3732 18537 18540
mp 18498 18541 2453
mp 2355 18536 18542
mp 16553 18530 18543
mp 18503 2453 18544
intro 18545
* 15213 112
s 18547
* 18505 18548
= 18436 18549
imp 18550 89
all 18551
imp 18552 89
subst 3079 1 127 2453 3222
* 390 312
s 18555
* 18556 1
= 18557 5
imp 18558 89
all 18559
imp 18560 89
* 18466 16242
= 1 18499
* 16523 1
* 1 16523
= 18564 18565
spec 66 16242 2453
spec 18566 18466 18567
refl 18467
law 18569
subst 18563 18467 18562 18568 18570
* 14203 1
= 18572 18422
imp 18573 89
all 18574
imp 18575 89
= 18557 18548
imp 18577 89
all 18578
imp 18579 89
* 18548 5
= 18557 18581
imp 18582 89
all 18583
imp 18584 89
imp 18580 18585
* 352 341
s 18587
* 18588 1
= 18589 17
imp 18590 89
all 18591
imp 18592 89
= 18589 69
imp 18594 89
all 18595
imp 18596 89
imp 18593 18597
all 18598
spec 503 14174 2453
spec 18599 18466 18600
spec 18586 16242 18601
* 14174 17
= 18603 18466
spec 18574 17 2453
mp 18604 18605 2453
intro 18606
mp 18576 18602 18607
subst 18561 18562 18467 18571 18608
subst 18553 127 1 18554 18609
mp 18503 2453 18610
intro 18611
mp 18498 18546 18612
intro 18613
dne 18614
subst 18465 18467 18471 18497 18615
intro 18616
gen 18617
mp 18457 18460 18618
intro 18619
mp 18447 2453 18620
intro 18621
gen 18622
mp 18348 2453 18623
intro 18624
dne 18625
mp 18431 2453 18626
intro 18627
gen 18628
mp 18351 18416 18629
intro 18630
dne 18631
mp 18344 2453 18632
intro 18633
gen 18634
mp 18275 18333 18635
intro 18636
dne 18637
intro 18638
intro 18639
gen 18640
mp 18290 18329 18641
mp 18278 18282 18642
intro 18643
intro 18644
gen 18645
gen 18646
mp 676 18271 18647
intro 18648
s 148
* 17 18650
+ 18651 5
* 112 18652
s 18653
= 18654 1
* 17 17
* 5 18656
* 1 18657
+ 10408 6537
+ 18658 18659
+ 51 18660
s 586
* 18662 18650
= 1 18663
= 18663 1
+ 51 6537
+ 51 10408
* 18666 18667
+ 51 6539
+ 51 9632
* 18669 18670
= 18671 1
+ 18658 6537
+ 18667 18673
* 5 17375
+ 18675 6539
+ 18670 18676
= 18677 1
+ 10408 18673
+ 51 18679
+ 9632 18676
+ 51 18681
= 18682 470
+ 18675 1
+ 9632 18684
+ 9632 1
+ 18675 18686
= 18685 18687
+ 9678 8
+ 9678 1
+ 5 18690
= 18689 18691
all 18692
spec 34 10408 2453
spec 18693 18658 18694
spec 18688 6537 18695
refl 18680
law 18697
subst 18683 18679 18660 18696 18698
+ 18670 1
+ 51 18686
= 18700 18701
spec 8700 10408 8701
spec 18702 18673 18703
subst 18678 18680 18661 18699 18704
* 51 18667
* 6537 18667
+ 18706 18707
* 51 18670
* 6539 18670
+ 18709 18710
= 18711 1
+ 18667 18707
+ 18670 18710
= 18714 18700
= 18710 1
+ 6537 18658
+ 6539 1
+ 1 6539
= 18718 18719
spec 15 6537 2453
spec 18720 18658 18721
* 6537 10408
+ 17668 18723
* 6539 51
* 6539 9632
+ 18725 18726
= 18727 1
+ 6537 18723
+ 6539 18726
= 18730 18718
= 18726 1
* 1 18656
* 5 18733
* 5 17374
* 17 18735
= 18736 1
* 64 18656
spec 10365 18656 10366
* 59 18656
* 69 17374
* 1 17374
= 18741 18742
refl 18740
law 18744
subst 18743 59 64 10411 18745
= 1 18741
spec 84 18656 10416
subst 18747 18740 18734 18748 18745
subst 18737 18740 18738 18746 18749
subst 18737 18738 18658 18739 18750
* 17 10408
* 5 18752
* 112 9632
* 17 18754
= 18755 70
= 18754 1
* 10408 17
* 9632 1
* 5 492
= 18759 18760
spec 85 17 10178
spec 18761 17 18762
* 70 17
* 148 112
= 18765 6571
spec 6594 1 6595
refl 18764
law 18768
subst 18766 70 10408 18767 18769
= 1 18765
spec 17608 1 17609
spec 6562 17 18772
subst 18771 18764 18752 18773 18769
subst 18757 18764 18758 18770 18774
subst 18757 18758 18733 18763 18775
refl 18753
law 18777
subst 18756 18752 18733 18776 18778
spec 6605 10408 6606
subst 18732 18753 18734 18779 18780
subst 18732 18734 18658 18751 18781
refl 18729
law 18783
subst 18731 18723 18658 18782 18784
+ 1 18726
= 18727 18786
spec 53 6537 2453
refl 18724
law 18789
subst 18787 17668 6537 18788 18790
subst 18728 18729 18717 18785 18791
* 6539 470
+ 18725 6603
= 18793 18794
* 17394 8
* 17394 5
+ 18797 17602
= 18796 18798
all 18799
spec 74 6537 2453
spec 18800 51 18801
spec 18795 10408 18802
subst 18716 18724 18717 18792 18803
subst 18716 18717 18673 18722 18804
refl 18713
law 18806
subst 18715 18707 18673 18805 18807
+ 1 18710
= 18711 18809
= 18709 1
* 51 51
* 51 10408
+ 18812 18813
* 51 9632
+ 18812 18815
= 18816 1
+ 51 18813
+ 51 18815
= 18819 470
spec 56 10408 2453
refl 18818
law 18822
subst 18820 18813 10408 18821 18823
+ 1 18815
= 18816 18825
spec 56 51 2453
refl 18814
law 18828
subst 18826 18812 51 18827 18829
subst 18817 18818 18667 18824 18830
* 51 470
+ 18812 55
= 18832 18833
spec 10299 51 10300
spec 18834 10408 18835
subst 18811 18814 18667 18831 18836
refl 18708
law 18838
subst 18810 18706 18667 18837 18839
subst 18712 18713 18674 18808 18840
* 18669 1
+ 55 6603
= 18842 18843
spec 9062 6537 9063
spec 18844 18667 18845
subst 18672 18708 18674 18841 18846
subst 18672 18674 18661 18705 18847
* 18666 635
* 18669 18650
= 18850 18842
= 18650 1
+ 10408 51
+ 1 9632
= 18686 18854
spec 15 10408 2453
spec 18855 51 18856
s 10408
+ 9632 51
= 1 18859
= 18859 1
+ 10408 0
s 18862
+ 9632 0
s 18864
= 18865 193
add0 10408
law 18867
refl 18863
law 18869
subst 18866 18862 10408 18868 18870
addS 10408 0
law 18872
subst 18861 18863 18858 18871 18873
refl 18853
law 18875
subst 18860 18853 18858 18874 18876
= 18650 193
refl 635
law 18879
subst 18878 70 10408 18767 18880
subst 18852 18858 18853 18877 18881
subst 18852 18853 18667 18857 18882
refl 18849
law 18884
subst 18851 635 18667 18883 18885
* 1 18650
= 18663 18887
= 18662 1
+ 6537 51
spec 18720 51 18721
s 6537
+ 6539 51
= 1 18893
= 18893 1
+ 6537 0
s 18896
+ 6539 0
s 18898
= 18899 193
add0 6537
law 18901
refl 18897
law 18903
subst 18900 18896 6537 18902 18904
addS 6537 0
law 18906
subst 18895 18897 18892 18905 18907
refl 18890
law 18909
subst 18894 18890 18892 18908 18910
= 18662 193
refl 640
law 18913
subst 18912 69 6537 6596 18914
subst 18889 18892 18890 18911 18915
subst 18889 18890 18666 18891 18916
refl 641
law 18918
subst 18888 640 18666 18917 18919
subst 18665 18849 18668 18886 18920
subst 18665 18668 18661 18848 18921
subst 18664 641 18661 18922 18919
+ 18660 51
+ 9632 6539
+ 18675 18925
+ 18926 51
= 18927 1
+ 51 18659
+ 18658 18929
+ 18675 470
+ 51 18684
= 18931 18932
* 17 17397
+ 18934 8
+ 18934 1
+ 5 18936
= 18935 18937
all 18938
spec 34 18658 2453
spec 18939 51 18940
spec 18933 18659 18941
+ 18659 51
+ 18658 18943
+ 18925 51
+ 18675 18945
= 18946 18684
= 18945 1
+ 10408 18666
+ 9632 470
= 18950 18701
spec 18693 51 18694
spec 18951 6537 18952
+ 10408 18890
+ 9632 18893
= 18955 18686
refl 18954
law 18957
subst 18956 18890 18666 18891 18958
+ 18925 1
+ 9632 18718
= 18960 18961
+ 9678 5
+ 18963 1
= 18964 18689
all 18965
spec 23 10408 2453
spec 18966 6537 18967
spec 18962 51 18968
subst 18948 18954 18949 18959 18969
subst 18948 18949 18929 18953 18970
refl 18944
law 18972
subst 18947 18943 18929 18971 18973
+ 18926 1
+ 18675 18960
= 18975 18976
+ 18934 5
+ 18978 1
= 18979 18935
all 18980
spec 23 18658 2453
spec 18981 18659 18982
spec 18977 51 18983
subst 18928 18944 18930 18974 18984
subst 18928 18930 18661 18942 18985
s 18660
= 1 18927
+ 18660 0
s 18989
+ 18926 0
s 18991
= 18992 193
add0 18660
law 18994
refl 18990
law 18996
subst 18993 18989 18660 18995 18997
addS 18660 0
law 18999
subst 18928 18990 18987 18998 19000
refl 18924
law 19002
subst 18988 18924 18987 19001 19003
= 18654 193
= 18653 1
* 1 6537
+ 19007 5
+ 1 19008
* 17 19009
* 5 6539
+ 19011 17
+ 5 19012
* 112 19013
= 19014 1
* 17 19008
+ 70 19016
* 112 19012
+ 148 19018
= 19019 1
+ 10408 19016
+ 9632 19018
= 19022 18686
= 19018 1
* 17 19007
+ 19025 69
* 112 19011
+ 19027 586
= 19028 1
+ 18658 69
+ 18675 586
= 19031 18684
refl 19030
law 19033
subst 19032 69 6537 6596 19034
+ 1 586
= 19028 19036
= 19027 1
* 17 6537
* 1 19039
* 5 18043
= 19041 59
= 18043 1
* 6537 17
spec 6605 17 6606
* 69 17
= 18049 6571
refl 19046
law 19048
subst 19047 69 6537 6596 19049
= 1 18049
* 586 1
* 112 70
= 19052 19053
spec 17608 5 17609
spec 19054 17 19055
subst 19051 19046 19039 19056 19049
subst 19043 19046 19044 19050 19057
subst 19043 19044 18657 19045 19058
refl 19040
law 19060
subst 19042 19039 18657 19059 19061
* 10408 6537
spec 18761 6537 18762
* 70 6537
* 148 6539
= 19066 17373
refl 19065
law 19068
subst 19067 70 10408 18767 19069
= 1 19066
spec 6562 6537 18772
subst 19071 19065 19025 19072 19069
subst 19038 19065 19063 19070 19073
subst 19038 19063 19040 19064 19074
subst 19038 19040 18658 19062 19075
refl 19026
law 19077
subst 19037 19025 18658 19076 19078
subst 19029 19030 18673 19035 19079
+ 19011 1
* 112 19081
+ 19027 492
= 19082 19083
spec 17575 19007 17576
spec 19084 5 19085
subst 19024 19026 18673 19080 19086
refl 19021
law 19088
subst 19023 19016 18673 19087 19089
+ 1 19018
= 19019 19091
refl 19017
law 19093
subst 19092 70 10408 18767 19094
subst 19020 19021 18679 19090 19095
spec 17575 1 17576
spec 10828 19008 19097
subst 19015 19017 18679 19096 19098
subst 19015 18679 18660 18696 19099
= 18653 492
= 18652 1
+ 19008 1
+ 19012 5
= 19104 1
+ 19007 13
+ 19011 8
+ 5 19081
= 19107 19108
* 17 17394
+ 19110 8
+ 19110 1
+ 5 19112
= 19111 19113
all 19114
spec 34 19007 2453
spec 19115 1 19116
spec 19109 5 19117
+ 19007 8
+ 19011 18
= 19120 19081
refl 19119
law 19122
subst 19121 8 13 16976 19123
+ 19012 1
+ 19011 25
= 19125 19126
+ 19110 5
+ 19128 1
= 19129 19111
all 19130
spec 23 19007 2453
spec 19131 5 19132
spec 19127 1 19133
subst 19105 19119 19106 19124 19134
subst 19105 19106 19009 19118 19135
= 18652 13
= 18651 1
* 5 18667
* 17 18670
= 19140 1
+ 5 19007
spec 16156 19007 16157
* 5 10408
+ 6392 19144
* 17 9632
+ 16790 19146
= 19147 1
+ 5 19144
+ 17 19146
= 19150 25
= 19146 1
* 64 17
spec 10365 17 10366
* 59 17
* 69 112
= 19156 6571
refl 19155
law 19158
subst 19157 59 64 10411 19159
= 1 19156
spec 84 17 10416
subst 19161 19155 19144 19162 19159
subst 19152 19155 19153 19160 19163
subst 19152 19153 19007 19154 19164
refl 19149
law 19166
subst 19151 19144 19007 19165 19167
+ 1 19146
= 19147 19169
refl 19145
law 19171
subst 19170 6392 5 16808 19172
subst 19148 19149 19142 19168 19173
spec 16815 10408 16816
subst 19141 19145 19142 19174 19175
subst 19141 19142 19008 19143 19176
= 18651 70
refl 636
law 19179
subst 19178 635 18667 18883 19180
subst 19138 19139 19008 19177 19181
refl 637
law 19183
subst 19137 636 19008 19182 19184
subst 19102 19103 19009 19136 19185
refl 638
law 19187
subst 19101 637 19009 19186 19188
subst 19006 19010 18660 19100 19189
refl 639
law 19191
subst 19005 638 18660 19190 19192
subst 18655 18987 18924 19004 19193
subst 18655 18924 18661 18986 19194
subst 18655 18661 641 18923 19195
gen 19196
gen 19197
gen 19198
mp 645 18649 19199
intro 19200
* 13564 5
* 14174 1
s 19203
= 19202 19204
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
= 58 248
imp 19212 89
all 19213
spec 14918 193 2453
spec 474 1 2453
mp 474 19215 19216
imp 863 186
imp 3585 19218
spec 18315 17 18316
spec 19219 112 19220
+ 193 5
= 19222 17
spec 654 5 2453
+ 6 17
= 19225 1
+ 51 13
+ 168 5
= 1 19228
= 19228 1
+ 51 17
+ 19231 5
= 19232 1
+ 51 18
= 19234 470
refl 8698
law 19236
subst 19235 8 13 16976 19237
+ 19231 1
+ 51 25
= 19239 19240
spec 8700 5 8701
spec 19241 1 19242
subst 19233 8698 19227 19238 19243
= 19228 13
= 168 1
+ 5 51
spec 16156 51 16157
+ 17 51
= 1 19249
= 19249 1
s 6176
s 6178
= 19253 193
refl 19252
law 19255
subst 19254 6176 5 6387 19256
addS 5 0
law 19258
subst 19251 19252 6 19257 19259
refl 19247
law 19261
subst 19250 19247 6 19260 19262
subst 19246 19247 3635 19248 19263
refl 7
law 19265
subst 19245 6 3635 19264 19266
subst 19230 8697 19227 19244 19267
subst 19229 7 19227 19268 19266
+ 470 5
spec 8700 1 8701
spec 8699 5 19271
= 19225 42
= 6 1
+ 1 51
spec 15 1 2453
spec 14 51 19276
= 1 19247
= 19247 1
+ 1 0
s 19280
= 19252 193
add0 1
law 19283
refl 19281
law 19285
subst 19282 19280 1 19284 19286
addS 1 0
law 19288
subst 19279 19281 193 19287 19289
refl 19275
law 19291
subst 19278 19275 193 19290 19292
subst 19274 19275 470 19277 19293
refl 19222
law 19295
subst 19273 193 470 19294 19296
subst 19226 19270 19227 19272 19297
subst 19226 19227 7 19269 19298
subst 19226 7 17 2453 19299
mp 19223 19224 19300
intro 19301
mp 656 19221 19302
mp 1780 19303 2453
mp 2137 19217 19304
* 15064 5
s 18572
= 19306 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
* 13564 1
* 13563 13563
* 13563 19316
s 19317
= 19315 19318
imp 19319 89
all 19320
= 470 13563
imp 19322 89
all 19323
imp 19324 89
spec 584 613 2453
spec 7688 248 7689
mp 7678 19327 7691
mp 14965 19328 2453
mp 19325 19326 19329
* 310 312
s 19331
* 19332 5
s 18557
= 19333 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
* 349 17
* 349 15063
* 19342 19343
+ 19344 5
* 15064 19345
= 19346 19307
imp 19347 89
all 19348
imp 19349 89
* 387 13563
* 11753 19351
+ 19352 1
spec 19339 19353 2453
* 13564 19353
* 14174 19352
s 19356
= 19355 19357
spec 19348 19352 2453
= 19346 1
* 13564 19352
+ 19361 19315
* 15064 19344
+ 19363 19306
= 19364 1
+ 19361 19318
* 15063 15063
* 15063 19367
s 19368
+ 19363 19369
= 19370 1
* 745 19352
s 19372
+ 19361 19373
* 14112 19344
s 19375
+ 19363 19376
= 19377 1
+ 13564 745
* 19379 19352
s 19380
+ 15064 14112
* 19382 19344
s 19383
* 1 19344
s 19385
= 19384 19386
= 1 14203
= 14203 1
+ 387 168
* 19390 389
s 19391
+ 349 387
* 19393 351
s 19394
= 19395 1
+ 13563 745
s 19397
= 1 19382
+ 15064 1
+ 15063 1
s 19401
= 19400 19402
spec 11 13563 2453
spec 19403 745 19404
refl 19379
law 19406
subst 19399 19379 19398 19405 19407
= 19395 193
* 19393 1
+ 799 541
= 19410 19411
+ 310 5
* 19413 1
+ 7817 59
= 19414 19415
all 19416
spec 80 387 2453
spec 19417 168 19418
spec 19412 389 19419
refl 19392
law 19421
subst 19409 19391 19397 19420 19422
subst 19396 19398 19379 19408 19423
s 7487
= 14203 19425
s 1465
= 1 19393
addS 387 17
law 19429
refl 19390
law 19431
subst 19428 19390 19427 19430 19432
= 310 193
+ 349 112
= 1 19435
refl 1465
law 19437
subst 19436 1465 127 2453 19438
refl 349
law 19440
subst 19434 127 1465 19439 19441
subst 16944 19427 19390 19433 19442
refl 14174
law 19444
subst 19426 349 19390 19443 19445
subst 19389 19392 19379 19424 19446
subst 19388 14174 19379 19447 19445
refl 19381
law 19449
subst 19387 19379 14174 19448 19450
+ 19361 19372
s 19452
+ 19363 19375
s 19454
= 19455 193
= 1 19383
* 19382 1
* 15064 1
* 14112 1
+ 19459 19460
= 19458 19461
+ 19332 5
* 19463 1
* 19332 1
+ 19465 59
= 19464 19466
all 19467
spec 80 13564 2453
spec 19468 745 19469
spec 19462 19352 19470
refl 19380
law 19472
subst 19457 19380 19452 19471 19473
refl 19453
law 19475
subst 19456 19452 19380 19474 19476
addS 19361 19372
law 19478
subst 19378 19453 19381 19477 19479
subst 19378 19381 19357 19451 19480
+ 19363 193
= 19370 19482
= 1 19375
= 19375 1
* 168 11753
* 389 19351
* 19486 19487
* 351 19343
* 1 19489
= 19490 19368
* 387 19342
= 1 19492
= 19492 1
* 387 287
* 349 13328
= 19496 799
refl 19495
law 19498
subst 19497 287 389 2453 19499
+ 19011 9632
+ 6537 19501
+ 5 19502
= 1 19496
= 19496 1
+ 5 6537
* 17516 19506
* 16923 17377
= 19508 1
+ 19506 19501
+ 17377 1
+ 17 18718
= 19511 19512
spec 16696 6537 16697
spec 19513 19501 19514
* 51 19506
* 112 19506
+ 19516 19517
* 51 17377
* 127 17377
+ 19519 19520
= 19521 1
+ 19506 19517
+ 17377 19520
= 19524 19511
= 19520 1
+ 9632 19011
+ 1 9678
= 18690 19528
spec 15 9632 2453
spec 19529 19011 19530
* 112 6537
+ 148 19532
* 127 6539
+ 146 19534
= 19535 1
+ 9632 19532
+ 9678 19534
= 19538 18690
= 19534 1
* 5 586
* 17 2991
= 19542 70
refl 19541
law 19544
subst 19543 586 6539 17750 19545
* 9632 17
* 9678 1
* 17 3077
= 19548 19549
spec 6563 112 6564
spec 19550 17 19551
* 148 17
* 146 112
= 19554 6571
refl 19553
law 19556
subst 19555 148 9632 18082 19557
= 1 19554
* 146 1
* 127 70
= 19560 19561
spec 10130 5 10131
spec 19562 17 19563
subst 19559 19553 19532 19564 19557
subst 19540 19553 19547 19558 19565
subst 19540 19547 19541 19552 19566
subst 19540 19541 19011 19546 19567
refl 19537
law 19569
subst 19539 19532 19011 19568 19570
+ 1 19534
= 19535 19572
refl 19533
law 19574
subst 19573 148 9632 18082 19575
subst 19536 19537 19527 19571 19576
* 127 25
+ 146 3077
= 19578 19579
* 248 8
+ 6567 10181
= 19581 19582
all 19583
spec 74 112 2453
spec 19584 5 19585
spec 19580 6537 19586
subst 19526 19533 19527 19577 19587
subst 19526 19527 19501 19531 19588
refl 19523
law 19590
subst 19525 19517 19501 19589 19591
+ 1 19520
= 19521 19593
= 19519 1
* 51 6537
+ 252 19596
+ 8998 18127
= 19598 1
+ 5 19596
+ 17 18127
= 19601 25
spec 56 6537 2453
refl 19600
law 19604
subst 19602 19596 6537 19603 19605
+ 1 18127
= 19598 19607
refl 19597
law 19609
subst 19608 252 5 10466 19610
subst 19599 19600 19506 19606 19611
spec 18147 6537 18148
subst 19595 19597 19506 19612 19613
refl 19518
law 19615
subst 19594 19516 19506 19614 19616
subst 19522 19523 19510 19592 19617
spec 18242 19506 18243
subst 19509 19518 19510 19618 19619
subst 19509 19510 19503 19515 19620
* 17516 287
* 16923 13328
= 19623 18240
= 13328 1
* 19231 5
* 17516 17
= 19627 1
+ 252 69
+ 8998 586
= 19630 1
+ 5 69
+ 17 586
= 19633 25
refl 19632
law 19635
subst 19634 69 6537 6596 19636
= 19630 19036
refl 19629
law 19639
subst 19638 252 5 10466 19640
subst 19631 19632 19506 19637 19641
= 18221 18224
spec 9062 17 9063
spec 19643 5 19644
subst 19628 19629 19506 19642 19645
= 13328 10408
= 387 1
spec 14612 51 14613
= 1 17705
= 17705 1
= 17709 193
add0 17
law 19653
refl 19253
law 19655
subst 19652 6178 17 19654 19656
addS 17 0
law 19658
subst 19651 19253 168 19657 19659
refl 19249
law 19661
subst 19650 19249 168 19660 19662
subst 19648 19249 19231 19649 19663
refl 287
law 19665
subst 19647 168 19231 19664 19666
subst 19625 19626 19506 19646 19667
refl 19622
law 19669
subst 19624 287 19506 19668 19670
* 1 13328
= 19496 19672
subst 19673 387 17516 17722 19499
subst 19505 19622 19507 19671 19674
subst 19505 19507 19503 19621 19675
subst 19504 19495 19503 19676 19499
+ 5 9632
* 19231 19678
+ 17 9678
* 17516 19680
= 19681 1
+ 6537 19011
+ 19678 19683
+ 6539 19110
+ 19680 19685
= 19686 1
+ 9632 19683
+ 5 19688
+ 9678 19685
+ 17 19690
= 19691 25
= 19690 1
+ 6537 19527
+ 9678 19110
+ 6539 19695
= 19696 18718
refl 19694
law 19698
subst 19697 19527 19501 19531 19699
+ 9678 18718
+ 6539 18690
= 19701 19702
+ 9634 8
+ 9634 1
+ 5 19705
= 19704 19706
all 19707
spec 34 9632 2453
spec 19708 6537 19709
spec 19703 19011 19710
subst 19693 19694 19502 19700 19711
refl 19689
law 19713
subst 19692 19688 19502 19712 19714
+ 19680 1
+ 17 18690
= 19716 19717
spec 16696 9632 16697
spec 19718 19683 19719
subst 19687 19689 19503 19715 19720
* 51 19678
* 17 19678
+ 19722 19723
* 51 19680
* 112 19680
+ 19725 19726
= 19727 1
+ 19678 19723
+ 19680 19726
= 19730 19716
= 19726 1
+ 69 19146
* 112 9678
+ 586 19734
= 19735 1
+ 6537 19146
+ 6539 19734
= 19738 18718
= 19734 1
* 6537 112
spec 6605 112 6606
* 586 127
= 19743 10222
refl 19156
law 19745
subst 19744 69 6537 6596 19746
= 1 19743
spec 19054 112 19055
subst 19748 19156 19146 19749 19746
subst 19740 19156 19741 19747 19750
subst 19740 19741 19011 19742 19751
refl 19737
law 19753
subst 19739 19146 19011 19752 19754
+ 1 19734
= 19735 19756
refl 19733
law 19758
subst 19757 69 6537 6596 19759
subst 19736 19737 19683 19755 19760
* 112 25
+ 586 492
= 19762 19763
spec 17575 5 17576
spec 19764 9632 19765
subst 19732 19733 19683 19761 19766
refl 19729
law 19768
subst 19731 19723 19683 19767 19769
+ 1 19726
= 19727 19771
= 19725 1
+ 252 18815
* 51 9678
+ 8998 19775
= 19776 1
+ 5 18815
+ 17 19775
= 19779 25
spec 56 9632 2453
refl 19778
law 19782
subst 19780 18815 9632 19781 19783
+ 1 19775
= 19776 19785
refl 19774
law 19787
subst 19786 252 5 10466 19788
subst 19777 19778 19678 19784 19789
spec 18147 9632 18148
subst 19773 19774 19678 19790 19791
refl 19724
law 19793
subst 19772 19722 19678 19792 19794
subst 19728 19729 19684 19770 19795
spec 19643 19678 19644
subst 19682 19724 19684 19796 19797
subst 19682 19684 19503 19721 19798
* 19231 11753
* 17516 19342
= 19801 18221
= 19342 1
* 17516 5
* 16923 17
= 19805 1
+ 252 148
+ 8998 146
= 19808 1
+ 5 148
+ 17 146
= 19811 25
refl 19810
law 19813
subst 19812 148 9632 18082 19814
+ 1 146
= 19808 19816
refl 19807
law 19818
subst 19817 252 5 10466 19819
subst 19809 19810 19678 19815 19820
spec 18242 5 18243
subst 19806 19807 19678 19821 19822
= 19342 10408
refl 11753
law 19825
subst 19824 387 17516 17722 19826
subst 19803 19804 19678 19823 19827
refl 19800
law 19829
subst 19802 11753 19678 19828 19830
* 1 19342
= 19492 19832
refl 19486
law 19834
subst 19833 168 19231 19664 19835
subst 19494 19800 19679 19831 19836
subst 19494 19679 19503 19799 19837
subst 19494 19503 19495 19677 19838
subst 19494 19495 13563 19500 19839
subst 19493 19486 13563 19840 19835
* 15063 1
= 19842 19368
= 1 19489
= 19489 1
* 389 387
* 19846 13563
* 351 349
* 19848 15063
* 1 15063
= 19849 19850
spec 7501 387 7502
refl 19847
law 19853
subst 19851 19846 13563 19852 19854
= 1 19849
* 19848 1
* 351 799
= 19857 19858
spec 7532 387 7533
spec 19859 13563 19860
subst 19856 19847 19487 19861 19854
subst 19845 19847 19316 19855 19862
refl 19487
law 19864
subst 19844 19487 19316 19863 19865
refl 19317
law 19867
subst 19843 19316 19487 19866 19868
subst 19491 13563 19486 19841 19869
* 19342 1
* 14112 19871
* 19492 6519
= 19872 19873
* 14158 59
* 796 10681
= 19875 19876
all 19877
* 8973 59
* 1386 70
= 19879 19880
all 19881
all 19882
spec 592 168 2453
spec 19883 389 19884
spec 19878 11753 19885
spec 19874 19351 19886
subst 19485 19488 19317 19870 19887
refl 19372
law 19889
subst 19484 19372 19317 19888 19890
refl 19366
law 19892
subst 19483 19317 19372 19891 19893
subst 19371 19374 19357 19481 19894
+ 19363 1
= 19364 19896
refl 19362
law 19898
subst 19897 19315 19318 2453 19899
subst 19365 19366 19357 19895 19900
+ 19344 1
* 15064 19902
+ 19363 19459
= 19903 19904
* 19332 8
+ 19333 19465
= 19906 19907
all 19908
spec 74 13564 2453
spec 19909 19352 19910
spec 19905 1 19911
subst 19360 19362 19357 19901 19912
mp 19358 19359 19913
intro 19914
mp 19350 19354 19915
intro 19916
mp 19341 2453 19917
intro 19918
gen 19919
mp 19321 19330 19920
intro 19921
dne 19922
mp 19314 2453 19923
intro 19924
gen 19925
mp 19214 19305 19926
intro 19927
dne 19928
mp 19211 2453 19929
intro 19930
gen 19931
mp 611 2453 19932
intro 19933
dne 19934
intro 19935
intro 19936
intro 19937
intro 19938
gen 19939
gen 19940
gen 19941
gen 19942
mp 634 19201 19943
intro 19944
* 2991 69
= 19946 1
* 112 83
* 112 69
* 127 19949
= 19950 1
* 112 10364
* 146 148
= 1 19953
spec 19562 70 19563
refl 588
law 19956
subst 19954 588 19952 19955 19957
= 19950 3077
= 19949 1
* 17 148
= 1 19961
= 19961 1
= 19961 70
refl 10364
law 19965
subst 19964 70 10408 18767 19966
subst 19963 19144 19007 19165 19967
subst 19962 10364 19007 19968 19966
* 17 64
= 19532 1
* 1 69
= 19541 59
refl 19972
law 19974
subst 19973 69 6537 6596 19975
* 10408 5
spec 18761 5 18762
* 70 5
= 19553 10408
refl 19979
law 19981
subst 19980 70 10408 18767 19982
= 1 19553
spec 6562 5 18772
subst 19984 19979 19970 19985 19982
subst 19971 19979 19977 19983 19986
subst 19971 19977 19972 19978 19987
subst 19971 19972 19007 19976 19988
= 19949 492
refl 83
law 19991
subst 19990 59 64 10411 19992
subst 19960 19970 19007 19989 19993
subst 19960 19007 10364 19969 19994
refl 19948
law 19996
subst 19959 83 10364 19995 19997
subst 19951 19952 588 19958 19998
spec 18058 59 18059
subst 19947 19948 588 19999 20000
gen 20001
gen 20002
gen 20003
gen 20004
mp 593 19945 20005
intro 20006
spec 575 1 2453
mp 483 20008 2453
* 17 18656
s 20010
= 1413 20011
imp 20012 89
all 20013
imp 20014 89
s 59
* 6 20016
= 20017 579
spec 20013 20016 2453
s 64
* 193 20020
* 1 1
* 1 20022
s 20023
= 20021 20024
subst 2458 5 193 2453 2971
* 6 5
s 20027
* 13800 20028
= 20029 1
+ 20022 20023
+ 20022 20031
+ 20022 20032
+ 1 20033
+ 1 20034
+ 1 20035
+ 51 20036
+ 51 20037
* 193 193
* 193 20039
s 20040
* 6 6
* 6 20042
s 20043
= 1 20044
= 20044 1
+ 20037 51
+ 577 578
+ 577 20048
+ 577 20049
+ 5 20050
+ 5 20051
+ 5 20052
+ 51 20053
+ 20054 51
= 20055 1
+ 20036 51
+ 51 20057
+ 20053 51
+ 51 20059
= 20060 470
= 20059 1
+ 51 20035
+ 1 20063
spec 18177 20035 18179
+ 20035 51
+ 1 20066
+ 20052 51
+ 5 20068
= 20069 8
= 20068 1
+ 51 20034
+ 1 20072
spec 18177 20034 18179
+ 20034 51
+ 1 20075
+ 20051 51
+ 5 20077
= 20078 8
= 20077 1
+ 51 20033
+ 1 20081
spec 18177 20033 18179
+ 20033 51
+ 1 20084
+ 20050 51
+ 5 20086
= 20087 8
= 20086 1
+ 51 20032
+ 20022 20090
+ 577 470
+ 577 1
+ 51 20093
= 20092 20094
+ 18656 8
+ 18656 1
+ 5 20097
= 20096 20098
all 20099
spec 34 20022 2453
spec 20100 51 20101
spec 20095 20032 20102
+ 20032 51
+ 20022 20104
+ 20049 51
+ 577 20106
= 20107 20093
= 20106 1
+ 51 20031
+ 20022 20110
spec 20095 20031 20102
+ 20031 51
+ 20022 20113
+ 20048 51
+ 577 20115
= 20116 20093
= 20115 1
+ 51 20023
+ 20022 20119
spec 20095 20023 20102
+ 20023 51
+ 20022 20122
+ 578 51
+ 577 20124
= 20125 20093
+ 578 1
+ 1 578
= 20127 20128
spec 15 20023 2453
spec 20129 51 20130
refl 20123
law 20132
subst 20126 20122 20119 20131 20133
+ 20048 1
+ 577 20127
= 20135 20136
+ 18656 5
+ 20138 1
= 20139 20096
all 20140
spec 23 20022 2453
spec 20141 20023 20142
spec 20137 51 20143
subst 20118 20123 20120 20134 20144
subst 20118 20120 20110 20121 20145
refl 20114
law 20147
subst 20117 20113 20110 20146 20148
+ 20049 1
+ 577 20135
= 20150 20151
spec 20141 20031 20142
spec 20152 51 20153
subst 20109 20114 20111 20149 20154
subst 20109 20111 20090 20112 20155
refl 20105
law 20157
subst 20108 20104 20090 20156 20158
+ 20050 1
+ 577 20150
= 20160 20161
spec 20141 20032 20142
spec 20162 51 20163
subst 20089 20105 20091 20159 20164
subst 20089 20091 20081 20103 20165
refl 20085
law 20167
subst 20088 20084 20081 20166 20168
+ 20051 1
+ 5 20160
= 20170 20171
spec 22 20033 16737
spec 20172 51 20173
subst 20080 20085 20082 20169 20174
subst 20080 20082 20072 20083 20175
refl 20076
law 20177
subst 20079 20075 20072 20176 20178
+ 20052 1
+ 5 20170
= 20180 20181
spec 22 20034 16737
spec 20182 51 20183
subst 20071 20076 20073 20179 20184
subst 20071 20073 20063 20074 20185
refl 20067
law 20187
subst 20070 20066 20063 20186 20188
+ 20053 1
+ 5 20180
= 20190 20191
spec 22 20035 16737
spec 20192 51 20193
subst 20062 20067 20064 20189 20194
subst 20062 20064 20037 20065 20195
refl 20058
law 20197
subst 20061 20057 20037 20196 20198
+ 20054 1
+ 51 20190
= 20200 20201
spec 8700 20036 8701
spec 20202 51 20203
subst 20056 20058 20038 20199 20204
s 20037
= 1 20055
+ 20037 0
s 20208
+ 20054 0
s 20210
= 20211 193
add0 20037
law 20213
refl 20209
law 20215
subst 20212 20208 20037 20214 20216
addS 20037 0
law 20218
subst 20056 20209 20206 20217 20219
refl 20047
law 20221
subst 20207 20047 20206 20220 20222
= 20044 193
= 20043 1
+ 1 20022
+ 1 20226
+ 51 20227
* 470 20228
+ 5 577
+ 5 20230
+ 51 20231
* 3635 20232
= 20233 1
+ 1 20032
+ 20228 20235
+ 5 20049
+ 20232 20237
= 20238 1
+ 20227 20235
+ 51 20240
+ 20231 20237
+ 51 20242
= 20243 470
= 20242 1
+ 20226 20235
+ 1 20246
+ 20230 20237
+ 5 20248
= 20249 8
= 20248 1
+ 20022 20235
+ 1 20252
+ 577 20237
+ 5 20254
= 20255 8
+ 577 8
+ 5 20093
= 20257 20258
spec 20100 1 20101
spec 20259 20032 20260
refl 20253
law 20262
subst 20256 20252 20034 20261 20263
+ 20230 1
= 20265 20258
spec 22 20022 16737
spec 20266 20235 20267
subst 20251 20253 20035 20264 20268
refl 20247
law 20270
subst 20250 20246 20035 20269 20271
+ 20231 1
+ 5 20265
= 20273 20274
spec 22 20226 16737
spec 20275 20235 20276
subst 20245 20247 20036 20272 20277
refl 20241
law 20279
subst 20244 20240 20036 20278 20280
+ 20232 1
+ 51 20273
= 20282 20283
spec 8700 20227 8701
spec 20284 20235 20285
subst 20239 20241 20037 20281 20286
* 51 20228
* 1 20228
+ 20288 20289
* 51 20232
* 5 20232
+ 20291 20292
= 20293 1
+ 20228 20289
+ 20232 20292
= 20296 20282
= 20292 1
* 1 20227
+ 52 20299
* 5 20231
+ 6392 20301
= 20302 1
+ 1 20299
+ 5 20301
= 20305 8
= 20301 1
* 1 20226
+ 20022 20308
* 5 20230
+ 577 20310
= 20311 20093
* 5 8
+ 577 59
= 20313 20314
spec 73 1 16836
spec 20315 20022 20316
refl 20309
law 20318
subst 20312 20308 20031 20317 20319
spec 20315 20226 20316
subst 20307 20309 20032 20320 20321
refl 20304
law 20323
subst 20306 20299 20032 20322 20324
+ 1 20301
= 20302 20326
refl 20300
law 20328
subst 20327 52 1 6395 20329
subst 20303 20304 20235 20325 20330
spec 16850 20227 16851
subst 20298 20300 20235 20331 20332
refl 20295
law 20334
subst 20297 20289 20235 20333 20335
+ 1 20292
= 20293 20337
= 20291 1
* 51 20227
+ 18812 20340
* 51 20231
+ 18812 20342
= 20343 1
+ 51 20340
+ 51 20342
= 20346 470
= 20342 1
* 51 20226
+ 55 20349
* 51 20230
+ 252 20351
= 20352 1
+ 1 20349
+ 5 20351
= 20355 8
= 20351 1
* 51 20022
+ 55 20358
* 51 577
+ 252 20360
= 20361 1
+ 1 20358
+ 5 20360
= 20364 8
spec 56 20022 2453
refl 20363
law 20367
subst 20365 20358 20022 20366 20368
+ 1 20360
= 20361 20370
refl 20359
law 20372
subst 20371 55 1 10847 20373
subst 20362 20363 20226 20369 20374
spec 10299 1 10300
spec 10298 20022 20376
subst 20357 20359 20226 20375 20377
refl 20354
law 20379
subst 20356 20349 20226 20378 20380
+ 1 20351
= 20352 20382
refl 20350
law 20384
subst 20383 55 1 10847 20385
subst 20353 20354 20227 20381 20386
spec 10298 20226 20376
subst 20348 20350 20227 20387 20388
refl 20345
law 20390
subst 20347 20340 20227 20389 20391
+ 1 20342
= 20343 20393
refl 20341
law 20395
subst 20394 18812 51 18827 20396
subst 20344 20345 20228 20392 20397
spec 18834 20227 18835
subst 20339 20341 20228 20398 20399
refl 20290
law 20401
subst 20338 20288 20228 20400 20402
subst 20294 20295 20236 20336 20403
spec 9062 1 9063
spec 9061 20228 20405
subst 20234 20290 20236 20404 20406
subst 20234 20236 20037 20287 20407
* 470 20039
* 3635 20042
= 20410 9059
= 20042 1
* 470 470
* 3635 3635
= 20414 1
+ 470 20226
spec 8699 20226 19271
* 1 470
+ 18832 20418
* 51 3635
* 5 3635
+ 20420 20421
= 20422 1
+ 470 20418
+ 3635 20421
= 20425 8697
= 20421 1
+ 52 20022
+ 6392 577
+ 1 577
= 20429 20430
refl 20428
law 20432
subst 20431 52 1 6395 20433
spec 16850 1 16851
subst 20427 20428 20226 20434 20435
refl 20424
law 20437
subst 20426 20418 20226 20436 20438
+ 1 20421
= 20422 20440
= 20420 1
+ 18812 252
= 20443 1
+ 51 55
+ 51 252
= 20446 470
refl 20445
law 20448
subst 20447 55 1 10847 20449
+ 1 252
= 20443 20451
refl 18833
law 20453
subst 20452 18812 51 18827 20454
subst 20444 20445 470 20450 20455
spec 18834 1 18835
subst 20442 18833 470 20456 20457
refl 20419
law 20459
subst 20441 18832 470 20458 20460
subst 20423 20424 20416 20439 20461
spec 9061 470 20405
subst 20415 20419 20416 20462 20463
subst 20415 20416 20228 20417 20464
* 470 193
* 3635 6
= 20467 9059
refl 20466
law 20469
subst 20468 193 470 19294 20470
* 1 6
= 20042 20472
refl 20039
law 20474
subst 20473 193 470 19294 20475
subst 20412 20466 20413 20471 20476
subst 20412 20413 20228 20465 20477
refl 20409
law 20479
subst 20411 20039 20228 20478 20480
* 1 20042
= 20043 20482
refl 20040
law 20484
subst 20483 193 470 19294 20485
subst 20225 20409 20229 20481 20486
subst 20225 20229 20037 20408 20487
refl 20041
law 20489
subst 20224 20040 20037 20488 20490
subst 20046 20206 20047 20223 20491
subst 20046 20047 20038 20205 20492
subst 20045 20041 20038 20493 20490
+ 51 470
+ 51 20226
* 20495 20496
+ 51 3635
+ 51 20230
* 20498 20499
= 20500 1
+ 1 20235
+ 51 20502
+ 20496 20503
+ 5 20237
+ 51 20505
+ 20499 20506
= 20507 1
+ 20226 20503
+ 51 20509
+ 20230 20506
+ 51 20511
= 20512 470
= 20511 1
+ 20022 20503
+ 1 20515
+ 577 20506
+ 5 20517
= 20518 8
= 20517 1
+ 20022 20502
+ 51 20521
+ 577 20505
+ 51 20523
= 20524 470
= 20523 1
spec 20259 20235 20260
subst 20526 20253 20035 20264 20527
refl 20522
law 20529
subst 20525 20521 20035 20528 20530
spec 20095 20502 20102
subst 20520 20522 20063 20531 20532
refl 20516
law 20534
subst 20519 20515 20063 20533 20535
spec 20266 20503 20267
subst 20514 20516 20064 20536 20537
subst 20514 20064 20037 20065 20538
refl 20510
law 20540
subst 20513 20509 20037 20539 20541
+ 20499 1
+ 51 20265
= 20543 20544
spec 8700 20226 8701
spec 20545 20503 20546
subst 20508 20510 20038 20542 20547
* 51 20496
* 470 20496
+ 20549 20550
* 51 20499
* 3635 20499
+ 20552 20553
= 20554 1
+ 20496 20550
+ 20499 20553
= 20557 20543
= 20553 1
+ 1 20031
+ 20496 20560
+ 5 20048
+ 20499 20562
= 20563 1
+ 20226 20560
+ 51 20565
+ 20230 20562
+ 51 20567
= 20568 470
= 20567 1
+ 20022 20560
+ 1 20571
+ 577 20562
+ 5 20573
= 20574 8
spec 20259 20031 20260
refl 20572
law 20577
subst 20575 20571 20235 20576 20578
spec 20266 20560 20267
subst 20570 20572 20502 20579 20580
refl 20566
law 20582
subst 20569 20565 20502 20581 20583
spec 20545 20560 20546
subst 20564 20566 20503 20584 20585
* 1 20496
+ 20549 20587
* 5 20499
+ 20552 20589
= 20590 1
+ 20496 20587
+ 20499 20589
= 20593 20543
= 20589 1
+ 52 20308
+ 6392 20310
= 20597 1
+ 1 20308
+ 5 20310
= 20600 8
refl 20599
law 20602
subst 20601 20308 20031 20317 20603
+ 1 20310
= 20597 20605
refl 20596
law 20607
subst 20606 52 1 6395 20608
subst 20598 20599 20560 20604 20609
spec 16850 20226 16851
subst 20595 20596 20560 20610 20611
refl 20592
law 20613
subst 20594 20587 20560 20612 20614
+ 1 20589
= 20590 20616
= 20552 1
+ 18812 20349
+ 18812 20351
= 20620 1
+ 51 20349
+ 51 20351
= 20623 470
refl 20622
law 20625
subst 20624 20349 20226 20378 20626
= 20620 20382
refl 20619
law 20629
subst 20628 18812 51 18827 20630
subst 20621 20622 20496 20627 20631
spec 18834 20226 18835
subst 20618 20619 20496 20632 20633
refl 20588
law 20635
subst 20617 20549 20496 20634 20636
subst 20591 20592 20561 20615 20637
spec 9061 20496 20405
subst 20559 20588 20561 20638 20639
subst 20559 20561 20503 20586 20640
refl 20556
law 20642
subst 20558 20550 20503 20641 20643
+ 1 20553
= 20554 20645
refl 20551
law 20647
subst 20646 20549 20496 20634 20648
subst 20555 20556 20504 20644 20649
* 20498 1
+ 55 9059
= 20651 20652
spec 9062 470 9063
spec 20653 20496 20654
subst 20501 20551 20504 20650 20655
subst 20501 20504 20038 20548 20656
* 193 1
s 20658
* 20495 20659
* 20498 20028
= 20661 20651
= 20028 1
+ 20226 51
+ 20230 51
= 20665 1
+ 51 20022
+ 1 20667
spec 18177 20022 18179
+ 20022 51
+ 1 20670
+ 577 51
+ 5 20672
= 20673 8
= 20093 20430
spec 15 20022 2453
spec 20675 51 20676
refl 20671
law 20678
subst 20674 20670 20667 20677 20679
spec 20266 51 20267
subst 20666 20671 20668 20680 20681
subst 20666 20668 20496 20669 20682
s 20226
= 1 20665
+ 20226 0
s 20686
+ 20230 0
s 20688
= 20689 193
add0 20226
law 20691
refl 20687
law 20693
subst 20690 20686 20226 20692 20694
addS 20226 0
law 20696
subst 20666 20687 20684 20695 20697
refl 20664
law 20699
subst 20685 20664 20684 20698 20700
= 20028 193
= 20027 1
* 470 1
* 3635 5
= 20705 1
+ 55 20022
+ 252 577
= 20708 20430
refl 20707
law 20710
subst 20709 55 1 10847 20711
spec 9061 1 20405
subst 20706 20707 20226 20712 20713
= 20027 64
refl 20658
law 20716
subst 20715 193 470 19294 20717
subst 20703 20704 20226 20714 20718
refl 20659
law 20720
subst 20702 20658 20226 20719 20721
subst 20663 20684 20664 20701 20722
subst 20663 20664 20496 20683 20723
refl 20660
law 20725
subst 20662 20659 20496 20724 20726
* 1 20028
= 20029 20728
s 193
= 13800 1
+ 470 51
+ 3635 51
= 20733 1
+ 51 19275
+ 51 19247
= 20736 470
refl 20735
law 20738
subst 20737 19275 470 19277 20739
spec 8699 51 19271
subst 20734 20735 20495 20740 20741
s 470
= 1 20733
+ 470 0
s 20745
+ 3635 0
s 20747
= 20748 193
add0 470
law 20750
refl 20746
law 20752
subst 20749 20745 470 20751 20753
addS 470 0
law 20755
subst 20734 20746 20743 20754 20756
refl 20732
law 20758
subst 20744 20732 20743 20757 20759
= 13800 193
refl 20730
law 20762
subst 20761 193 470 19294 20763
subst 20731 20743 20732 20760 20764
subst 20731 20732 20495 20742 20765
* 20730 20659
refl 20767
law 20768
subst 20729 20730 20495 20766 20769
subst 20030 20660 20497 20727 20770
subst 20030 20497 20038 20657 20771
subst 20030 20038 20041 20494 20772
subst 20025 193 5 20026 20773
mp 20018 20019 20774
intro 20775
mp 20015 2453 20776
intro 20777
gen 20778
mp 196 20009 20779
intro 20780
dne 20781
intro 20782
gen 20783
mp 585 20007 20784
intro 20785
spec 6450 1 6451
mp 483 20787 2453
mp 4029 20788 4071
intro 20789
mp 192 4083 20790
intro 20791
gen 20792
mp 576 20786 20793
intro 20794
imp 563 89
all 20796
= 15450 17
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 844 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
* 193 5
spec 553 20808 2453
spec 20807 17 20809
imp 852 89
all 20811
imp 20812 89
spec 20811 1 2453
imp 15457 852
* 614 1
+ 20816 5
= 20817 389
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 13293 20822
imp 20823 89
imp 20824 13302
all 20825
= 556 351
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 277 20831
imp 20832 89
= 351 279
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 277 20838
imp 20839 89
imp 20833 20840
all 20841
all 20842
spec 567 112 2453
spec 20843 17 20844
spec 20826 5 20845
spec 20815 1 20846
mp 563 20847 2453
mp 286 20814 20848
intro 20849
mp 20813 2453 20850
intro 20851
gen 20852
mp 20797 20810 20853
intro 20854
dne 20855
gen 20856
gen 20857
gen 20858
mp 574 20795 20859
intro 20860
mp 562 2453 15596
intro 20862
dne 20863
mp 277 2453 20864
mp 560 2453 2453
intro 20866
intro 20867
mp 562 2453 20868
intro 20869
dne 20870
spec 697 1 2453
= 1 15609
subst 20873 556 127 2453 15617
subst 2990 556 279 15618 20874
mp 280 20872 20875
intro 20876
mp 699 2453 20877
intro 20878
gen 20879
mp 559 20871 20880
intro 20881
dne 20882
mp 283 20865 20883
intro 20884
intro 20885
gen 20886
gen 20887
gen 20888
gen 20889
mp 568 20861 20890
intro 20891
= 542 168
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 540 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 552 20902
all 20903
= 7 168
imp 20905 89
all 20906
imp 20907 89
+ 1413 5
= 20909 0
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20908 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
ind 552
+ 58 0
= 20921 0
imp 20922 89
all 20923
imp 20924 89
imp 20925 89
imp 474 20926
imp 20927 89
spec 20917 0 2453
mp 474 2453 19216
* 193 0
+ 20931 0
= 20932 0
spec 20923 0 2453
* 6 0
+ 20935 0
= 20936 1
mul0 193
law 20938
add0 20931
law 20940
subst 20937 20931 0 20939 20941
mp 20933 20934 20942
intro 20943
mp 20925 20930 20944
intro 20945
mp 20928 20929 20946
intro 20947
mp 20919 20920 20948
+ 799 5
= 20950 387
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 5970 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
mp 546 2453 2453
intro 20961
intro 20962
mp 548 2453 20963
intro 20964
dne 20965
+ 7817 5
= 20967 349
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 18420 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
= 6 387
imp 20978 89
= 4946 349
imp 20980 89
all 20981
imp 20982 89
+ 799 168
= 20984 387
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
imp 20983 20989
imp 20990 89
spec 20975 6 2453
imp 19246 89
imp 20993 5016
imp 12340 20994
spec 210 6 2453
spec 20995 387 20996
mp 14798 20997 2453
mp 20979 20998 2453
mp 20983 2453 20999
+ 541 6
= 21001 168
spec 20986 1 2453
+ 796 168
= 21004 1
s 542
s 15639
= 21007 193
refl 21006
law 21009
subst 21008 542 17 2453 21010
addS 541 5
law 21012
subst 21005 21006 168 21011 21013
mp 21002 21003 21014
intro 21015
mp 20988 21000 21016
intro 21017
mp 20991 20992 21018
intro 21019
mp 20977 2453 21020
intro 21021
+ 799 0
= 21023 387
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 7682 21028
imp 21029 89
spec 20975 0 2453
spec 474 112 2453
mp 7682 2453 21032
* 387 193
+ 21034 0
= 21035 168
spec 21025 193 2453
+ 16042 0
= 21038 1
+ 541 387
= 15887 1
+ 64 1
+ 64 168
= 21042 21043
= 1 349
= 1 168
refl 6
law 21047
subst 21046 6 387 2453 21048
refl 387
law 21050
subst 21045 387 6 21049 21051
+ 58 6
refl 21053
law 21054
subst 21044 6 387 21052 21055
subst 21041 21001 168 21014 21056
mulS 387 1
law 21058
add0 21034
law 21060
subst 21039 21034 21040 21059 21061
subst 21039 21040 168 21057 21062
mp 21036 21037 21063
intro 21064
mp 21027 21033 21065
intro 21066
mp 21030 21031 21067
intro 21068
mp 20977 2453 21069
intro 21070
mp 20979 21022 21071
intro 21072
dne 21073
mp 20977 2453 21074
intro 21075
gen 21076
mp 545 20966 21077
intro 21078
dne 21079
intro 21080
mp 548 2453 15778
intro 21082
dne 21083
mp 540 21081 21084
mp 20960 2453 21085
intro 21086
gen 21087
mp 551 2453 21088
intro 21089
dne 21090
intro 21091
gen 21092
mp 20904 20949 21093
gen 21094
mp 554 20892 21095
intro 21096
imp 5021 522
imp 483 21098
all 21099
imp 21100 526
imp 21101 89
imp 21102 89
imp 483 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 534 21108
all 21109
imp 4002 522
imp 483 21111
all 21112
imp 21113 200
imp 21114 89
imp 21115 89
imp 483 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
ind 534
= 59 168
imp 21123 89
all 21124
imp 21125 89
imp 4002 21126
imp 483 21127
all 21128
imp 102 89
imp 21129 21130
imp 21131 89
imp 21132 89
imp 474 21133
imp 21134 89
spec 21119 193 2453
= 470 0
imp 21137 89
all 21138
imp 21139 89
spec 181 0 2453
imp 108 483
imp 479 21142
all 21143
spec 125 51 2453
spec 21144 1 21145
spec 21143 0 21146
mp 483 21147 2453
mp 4002 21148 2453
mp 21140 21141 21149
intro 21150
dne 21151
intro 21152
intro 21153
gen 21154
mp 21129 2453 21155
mp 102 21156 15432
intro 21157
mp 21132 20930 21158
intro 21159
mp 21135 21136 21160
intro 21161
mp 21121 21122 21162
= 8 349
imp 21164 89
all 21165
imp 21166 89
imp 21167 522
imp 483 21168
all 21169
imp 863 89
imp 21170 21171
imp 21172 89
imp 21173 89
imp 483 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
* 5 168
= 470 21180
imp 21181 89
all 21182
imp 21183 89
* 17 387
= 59 21185
imp 21186 89
all 21187
imp 21188 89
imp 5021 21189
imp 483 21190
all 21191
= 113 21180
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
imp 21192 21197
imp 21198 89
imp 21199 89
imp 21184 21200
imp 21201 89
spec 21177 20472 2453
= 470 168
imp 21204 89
all 21205
imp 21206 89
spec 490 1 2453
spec 489 6 21208
mp 483 21209 2453
spec 474 5 2453
mp 21207 21210 21211
mp 21184 2453 21212
imp 21046 89
= 70 112
imp 21215 89
all 21216
imp 21217 89
= 70 148
imp 21219 89
all 21220
imp 21221 89
imp 21218 21222
spec 503 1 2453
spec 502 5 21224
spec 21223 168 21225
imp 601 649
imp 483 21227
spec 21228 1 2453
mp 483 21229 2453
spec 505 17 18538
spec 209 168 16130
mp 5021 21232 2453
mp 21214 21233 2453
mp 540 21231 21234
mp 518 21230 21235
mp 522 21226 21236
mp 21189 2453 21237
intro 21238
= 64 21180
spec 21187 5 2453
= 10408 21185
subst 3079 1 168 2453 3222
* 1 387
= 541 21244
spec 66 168 2453
spec 21245 5 21246
subst 21242 168 1 21243 21247
mp 21240 21241 21248
intro 21249
mp 21189 2453 21250
intro 21251
mp 21214 21239 21252
intro 21253
dne 21254
intro 21255
intro 21256
gen 21257
mp 21192 2453 21258
= 8 21180
imp 21260 89
all 21261
imp 21262 89
spec 14605 1 14606
spec 16281 20472 21264
mp 121 21265 2453
spec 513 1 2453
spec 512 6 21267
mp 21207 21268 21211
mp 21263 21266 21269
mp 21196 21259 21270
intro 21271
mp 21199 21213 21272
intro 21273
mp 21202 21203 21274
intro 21275
intro 21276
mp 121 2453 2453
intro 21278
intro 21279
mp 527 2453 21280
intro 21281
dne 21282
mp 121 21277 21283
intro 21284
mp 525 2453 2453
intro 21286
intro 21287
mp 527 2453 21288
intro 21289
dne 21290
mp 525 21285 21291
intro 21292
mp 528 2453 2453
intro 21294
intro 21295
mp 530 2453 21296
intro 21297
dne 21298
mp 528 21293 21299
intro 21300
mp 530 2453 14763
intro 21302
dne 21303
mp 483 21301 21304
intro 21305
mp 531 21306 2453
mp 21179 2453 21307
intro 21308
gen 21309
mp 533 2453 21310
intro 21311
dne 21312
intro 21313
gen 21314
mp 21110 21163 21315
gen 21316
mp 536 21097 21317
intro 21318
+ 16790 1
= 21320 69
imp 21321 89
all 21322
imp 21323 89
= 25 16790
imp 21325 89
all 21326
imp 21327 89
= 113 17561
imp 21329 89
all 21330
imp 21331 89
+ 17561 1
= 21333 5
imp 21334 89
all 21335
imp 21336 89
imp 21337 121
imp 21332 21338
spec 16282 6392 16283
spec 21339 59 21340
= 5 6392
spec 16137 6392 16138
= 1 16790
refl 6392
law 21345
subst 21344 6392 5 16808 21346
mp 21342 21343 21347
mp 21328 21341 21348
= 21333 148
imp 21350 89
all 21351
imp 21352 89
imp 483 21353
imp 5733 21354
= 147 17572
imp 21356 89
all 21357
imp 21358 89
imp 108 21359
imp 5789 21360
all 21361
= 2357 112
imp 21363 89
all 21364
imp 21365 89
+ 6542 1
= 21367 148
imp 21368 89
all 21369
imp 21370 89
imp 108 21371
imp 21366 21372
all 21373
all 21374
spec 157 5 2453
spec 21375 5 21376
spec 21362 51 21377
spec 21355 1 21378
mp 6148 21379 14792
mp 483 21380 2453
mp 21324 21349 21381
intro 21382
gen 21383
gen 21384
mp 514 21319 21385
intro 21386
+ 19249 1
= 21388 19247
imp 21389 89
all 21390
imp 21391 89
= 9134 18
imp 21393 89
all 21394
imp 21395 89
imp 21396 3590
all 21397
spec 166 5 2453
spec 21398 1 21399
spec 164 51 21400
= 169 19247
imp 21402 89
all 21403
imp 21404 89
= 21388 168
imp 21406 89
all 21407
imp 21408 89
+ 17705 1
= 21410 387
imp 21411 89
all 21412
imp 21413 89
= 21410 5
imp 21415 89
all 21416
imp 21417 89
imp 12340 21418
imp 21414 21419
+ 16945 1
= 21421 17
imp 21422 89
all 21423
imp 21424 89
= 21421 5
imp 21426 89
all 21427
imp 21428 89
imp 108 21429
imp 21425 21430
all 21431
spec 125 19247 2453
spec 21432 6 21433
spec 21420 19275 21434
= 19247 6
imp 19251 21418
spec 110 19247 2453
spec 21437 6 21438
subst 21046 6 3635 19264 21048
subst 19251 3635 6 21440 19248
mp 21436 21439 21441
mp 21409 21435 21442
= 7 19247
imp 21444 89
all 21445
imp 21446 89
= 388 168
imp 21448 89
all 21449
imp 21450 89
imp 186 12340
imp 21451 21452
spec 12345 193 12346
spec 21453 19275 21454
mp 173 21455 2453
= 193 19275
imp 19274 186
spec 110 193 2453
spec 21458 19275 21459
subst 19278 19275 470 19277 19292
subst 19274 470 19275 21461 19294
mp 21457 21460 21462
mp 21447 21456 21463
mp 21405 21443 21464
mp 21392 21401 21465
intro 21466
gen 21467
gen 21468
mp 507 21387 21469
intro 21470
= 3077 586
imp 21472 89
all 21473
imp 21474 89
* 112 64
= 21476 69
spec 21473 64 2453
* 127 6537
= 21479 1
* 492 5
* 17572 17
= 21482 10408
refl 21481
law 21484
subst 21483 492 17 2453 21485
= 1 21482
spec 10130 1 10131
spec 17607 5 21488
subst 21487 21481 21476 21489 21485
subst 21480 21481 69 21486 21490
mp 21477 21478 21491
intro 21492
mp 21475 2453 21493
intro 21494
gen 21495
mp 495 2453 21496
intro 21497
dne 21498
intro 21499
gen 21500
gen 21501
gen 21502
mp 504 21471 21503
intro 21504
+ 18812 1
= 21506 69
imp 21507 89
all 21508
imp 21509 89
= 470 18812
imp 21511 89
all 21512
imp 21513 89
= 21506 5
imp 21515 89
all 21516
imp 21517 89
imp 21518 483
imp 21514 21519
spec 21144 18812 21145
spec 21520 59 21521
= 51 18812
= 51 1
imp 21524 483
spec 110 51 2453
spec 21525 18812 21526
= 1 18812
refl 18812
law 21529
subst 21528 18812 51 18827 21530
mp 21523 21527 21531
mp 21514 21522 21532
= 21506 148
imp 21534 89
all 21535
imp 21536 89
imp 483 21537
imp 726 21538
= 16339 17572
imp 21540 89
all 21541
imp 21542 89
imp 108 21543
imp 597 21544
all 21545
spec 16354 5 16355
spec 21546 51 21547
spec 21539 1 21548
mp 479 21549 2453
mp 483 21550 2453
mp 21510 21533 21551
intro 21552
intro 21553
gen 21554
gen 21555
mp 491 21505 21556
intro 21557
imp 97 474
spec 175 0 2453
spec 21559 1 21560
mp 97 21561 4035
gen 21562
mp 475 21558 21563
intro 21564
= 51 259
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
imp 257 21570
imp 21571 89
= 51 279
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
imp 277 21577
imp 21578 89
= 51 298
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 296 21584
imp 21585 89
imp 21579 21586
imp 454 21587
all 21588
all 21589
imp 21572 89
imp 21590 21591
imp 21592 89
imp 21593 89
imp 21572 21594
imp 21595 89
imp 21596 89
all 21597
imp 21598 89
spec 467 51 2453
s 18812
= 251 21601
imp 21602 89
all 21603
imp 21604 89
* 1 21601
+ 21606 51
= 51 21607
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 21605 21612
imp 21613 89
* 168 51
s 21615
= 7 21616
imp 21617 89
all 21618
imp 21619 89
* 1 21616
+ 21621 5
= 51 21622
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 21620 21627
imp 21628 89
* 290 51
s 21630
= 289 21631
imp 21632 89
all 21633
imp 21634 89
* 1 21631
+ 21636 287
= 51 21637
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 21635 21642
imp 21643 89
imp 21629 21644
imp 454 21645
all 21646
all 21647
imp 21614 89
imp 21648 21649
imp 21650 89
imp 21651 89
imp 21614 21652
imp 21653 89
spec 21597 51 2453
+ 250 0
= 21656 21601
spec 21603 0 2453
= 21656 1
+ 51 51
= 1 21601
= 21601 1
= 1 21660
= 21660 1
+ 51 0
s 21665
= 21666 193
refl 21666
law 21668
subst 21667 21665 51 5978 21669
addS 51 0
law 21671
subst 21664 21666 250 21670 21672
refl 21660
law 21674
subst 21663 21660 250 21673 21675
= 21601 193
refl 21601
law 21678
subst 21677 18812 51 18827 21679
subst 21662 250 21660 21676 21680
subst 21661 21601 21660 21681 21679
+ 21660 0
add0 21660
law 21684
= 21656 19280
refl 21656
law 21687
subst 21686 250 21660 21676 21688
subst 21659 21683 21660 21685 21689
subst 21659 21660 21601 21682 21690
mp 21657 21658 21691
intro 21692
mp 21605 2453 21693
* 0 21601
+ 21695 51
= 51 21696
spec 21609 0 2453
= 1 21696
= 21696 1
+ 0 51
spec 3 51 2453
= 21696 19275
= 21695 1
* 0 21660
spec 49 21660 2453
= 21695 48
refl 21695
law 21708
subst 21707 21601 21660 21681 21709
subst 21704 21705 0 21706 21710
refl 21696
law 21712
subst 21703 21695 0 21711 21713
subst 21700 21701 51 21702 21714
subst 21699 21696 51 21715 21713
mp 21697 21698 21716
intro 21717
mp 21611 21694 21718
intro 21719
mp 21614 2453 21720
mp 21648 2453 14842
mp 21614 21722 21720
intro 21723
mp 21651 21721 21724
intro 21725
mp 21654 21655 21726
intro 21727
mp 21599 21600 21728
intro 21729
mp 469 21565 21730
intro 21731
intro 4038
mp 246 2453 21733
spec 12345 1 12346
spec 18314 5 21735
mp 186 21736 2453
mp 204 21737 2453
mp 6143 14828 21738
intro 21739
dne 21740
intro 21741
mp 444 21734 21742
intro 21743
intro 21744
gen 21745
gen 21746
mp 450 21732 21747
intro 21748
imp 2113 89
all 21750
imp 21751 89
spec 21750 1 2453
intro 2453
mp 235 2453 21754
mp 117 2453 2453
intro 21756
dne 21757
intro 21758
mp 236 21755 21759
intro 21760
mp 239 21753 21761
intro 21762
mp 21752 2453 21763
intro 21764
gen 21765
mp 203 16135 21766
intro 21767
dne 21768
mp 242 2453 21769
intro 21770
= 19280 5
imp 204 21772
imp 108 245
imp 21774 89
imp 21773 21775
imp 21776 89
spec 240 0 2453
= 6176 1
spec 214 1 2453
spec 213 5 21780
mp 204 21781 2453
mp 108 21782 2453
subst 21779 1 5 21783 19284
intro 21784
mp 21773 2453 21785
mp 21774 21786 21733
intro 21787
mp 21777 21778 21788
intro 21789
mp 242 2453 21790
intro 21791
mp 200 21771 21792
intro 21793
dne 21794
gen 21795
gen 21796
mp 244 21749 21797
intro 21798
imp 117 89
= 221 220
* 112 193
= 220 21802
imp 21803 5062
imp 1780 21804
= 21802 221
imp 21806 3714
imp 3590 21807
all 21808
spec 226 5 2453
spec 21809 17 21810
spec 21805 1 21811
imp 21171 601
spec 206 17 2453
spec 21813 5 21814
mp 21800 21815 2453
mp 234 21812 21816
* 112 6
= 1 21818
refl 220
law 21820
subst 21819 220 221 2453 21821
mp 21801 21817 21822
subst 2458 5 17 21823 2971
mp 37 2453 21824
intro 21825
= 21802 220
imp 21827 5060
imp 132 21828
* 127 193
= 21830 221
= 127 5
imp 21831 21832
imp 3289 21833
all 21834
spec 226 17 2453
spec 21835 5 21836
spec 21829 1 21837
mp 117 21838 2453
mp 222 21839 2453
mp 37 2453 21840
intro 21841
mp 21800 21826 21842
intro 21843
dne 21844
intro 21845
gen 21846
gen 21847
gen 21848
mp 230 21799 21849
intro 21850
= 20472 0
= 127 128
= 1 6219
refl 6186
law 21855
subst 21854 6186 112 17712 21856
subst 21853 0 1 4071 21857
subst 6528 113 17 2453 21858
intro 21859
= 21042 0
= 10397 0
imp 21862 191
spec 218 64 2453
spec 21863 1 21864
+ 6537 5
= 21866 1
= 1 21180
mulS 1 5
law 21869
refl 20472
law 21871
subst 21868 20472 21042 21870 21872
subst 21867 20472 0 2453 21873
mp 21861 21865 21874
mp 191 21860 21875
intro 21876
+ 21818 20472
+ 21818 0
= 21878 21879
+ 1 21180
= 21881 19280
= 21180 0
imp 21882 21883
+ 1 21185
= 21885 13
= 21185 5
imp 21886 21887
all 21888
spec 46 20472 2453
spec 21889 0 21890
spec 21884 21818 21891
* 127 168
+ 21893 21180
= 21894 1
* 113 6
* 9133 168
= 21897 1
* 17 6
* 112 168
= 21900 1
+ 21893 0
= 1 21902
add0 21818
law 21904
refl 21879
law 21906
subst 21903 21879 21818 21905 21907
= 1 21893
refl 21818
law 21910
subst 21909 21818 21899 2453 21911
subst 21901 21818 21879 21908 21912
* 1 168
= 21897 21914
refl 21896
law 21916
subst 21915 113 17 2453 21917
subst 21898 21899 21879 21913 21918
+ 9632 112
+ 64 21920
+ 1 21921
= 1 21897
* 3712 3635
+ 5 127
* 21925 19231
= 21926 1
+ 1 64
+ 21928 21920
+ 19506 1
+ 5 10397
= 21930 21931
spec 22 64 16737
spec 21932 21920 21933
* 1 3635
* 112 3635
+ 21935 21936
* 5 19231
* 127 19231
+ 21938 21939
= 21940 1
+ 21928 21936
+ 19506 21939
= 21943 21930
= 21939 1
+ 112 9632
spec 17163 9632 17164
+ 17561 148
* 127 51
+ 21949 146
= 21950 1
+ 112 148
+ 127 146
= 21953 128
refl 21952
law 21955
subst 21954 148 9632 18082 21956
= 21950 19816
spec 53 112 2453
refl 21948
law 21960
subst 21958 17561 112 21959 21961
subst 21951 21952 21946 21957 21962
* 127 470
+ 21949 3077
= 21964 21965
spec 19584 51 19585
spec 21966 5 21967
subst 21945 21948 21946 21963 21968
subst 21945 21946 21920 21947 21969
refl 21942
law 21971
subst 21944 21936 21920 21970 21972
+ 1 21939
= 21940 21974
= 21938 1
+ 52 64
+ 6392 6537
+ 1 6537
= 21978 21979
refl 21977
law 21981
subst 21980 52 1 6395 21982
spec 16850 5 16851
subst 21976 21977 21928 21983 21984
refl 21937
law 21986
subst 21975 21935 21928 21985 21987
subst 21941 21942 21929 21973 21988
* 21925 1
+ 59 3077
= 21990 21991
spec 79 112 16861
spec 21992 3635 21993
subst 21927 21937 21929 21989 21994
subst 21927 21929 21922 21934 21995
* 3712 6
* 21925 168
= 21998 21990
refl 21997
law 22000
subst 21999 6 3635 19264 22001
spec 17163 1 17164
subst 21915 113 3712 22003 21917
subst 21898 21997 21924 22002 22004
subst 21898 21924 21922 21996 22005
subst 21923 21896 21922 22006 21917
+ 21920 21928
+ 9678 127
+ 22009 19506
= 22010 1
+ 64 112
+ 1 22012
+ 9632 22013
+ 6537 127
+ 5 22015
+ 9678 22016
= 22017 1
+ 9632 22012
+ 1 22019
+ 9678 22015
+ 5 22021
= 22022 8
+ 9678 10397
+ 6537 18690
= 22024 22025
spec 19708 64 19709
spec 22026 112 22027
refl 22020
law 22029
subst 22023 22019 21921 22028 22030
spec 19708 1 19709
spec 18692 22012 22032
subst 22018 22020 21922 22031 22033
+ 112 21928
+ 9632 22035
+ 127 19506
+ 9678 22037
= 22038 18690
= 22037 1
+ 112 64
+ 1 22041
+ 127 6537
+ 5 22043
= 22044 8
spec 17163 64 17164
refl 22042
law 22047
subst 22045 22041 22012 22046 22048
spec 17184 64 17185
subst 22040 22042 22013 22049 22050
refl 22036
law 22052
subst 22039 22035 22013 22051 22053
+ 22009 1
+ 9678 128
= 22055 22056
+ 9634 5
+ 22058 1
= 22059 19704
all 22060
spec 23 9632 2453
spec 22061 112 22062
spec 22057 21928 22063
subst 22011 22036 22014 22054 22064
subst 22011 22014 21922 22034 22065
+ 21920 20472
+ 22009 21180
= 22068 22055
= 21180 1
= 21180 59
subst 22071 6 3635 19264 21872
subst 22070 21935 21928 21985 22072
refl 22067
law 22074
subst 22069 20472 21928 22073 22075
= 21894 21881
= 21893 1
= 21893 3077
subst 22079 6 3635 19264 21911
subst 22078 21936 21920 21970 22080
refl 21878
law 22082
subst 22077 21818 21920 22081 22083
subst 21895 22067 22008 22076 22084
subst 21895 22008 21922 22066 22085
subst 21895 21922 21896 22007 22086
subst 21895 21896 21879 21919 22087
mp 21880 21892 22088
mp 21852 21877 22089
mp 5060 2453 22090
intro 22091
gen 22092
mp 116 2453 22093
intro 22094
dne 22095
intro 22096
intro 22097
gen 22098
gen 22099
gen 22100
mp 227 21851 22101
intro 22102
+ 5 193
= 22104 0
= 193 0
imp 22105 22106
imp 217 22107
all 22108
= 19280 0
imp 22110 245
ind 217
mp 22111 22112 21733
= 9 0
nz 8
law 22115
s 18
= 22117 1
+ 17 6
= 1 22119
addS 5 1
law 22121
refl 22104
law 22123
subst 22120 22104 9 22122 22124
subst 22118 22104 0 2453 22125
mp 22114 22116 22126
intro 22127
dne 22128
intro 22129
intro 22130
gen 22131
mp 22109 22113 22132
gen 22133
mp 219 22103 22134
intro 22135
spec 13781 1 13782
mp 108 22137 2453
mp 187 22138 2453
mp 186 21736 22139
mp 204 22140 2453
mp 6143 14828 22141
intro 22142
dne 22143
intro 22144
intro 22145
gen 22146
gen 22147
mp 215 22136 22148
intro 22149
spec 1773 1 2453
= 5162 1
= 1 133
refl 135
law 22154
subst 22153 135 17 2453 22155
subst 5083 17 135 22156 5085
= 5162 128
+ 51 3712
+ 112 193
+ 127 6
= 1 22161
= 22161 1
+ 112 470
+ 127 3635
= 22165 1
+ 51 113
+ 51 9133
= 22168 470
refl 22167
law 22170
subst 22169 113 3712 22003 22171
+ 127 470
+ 51 128
= 22173 22174
spec 17175 51 17176
spec 22175 1 22176
subst 22166 22167 22159 22172 22177
= 22161 128
refl 22160
law 22180
subst 22179 193 470 19294 22181
subst 22163 22164 22159 22178 22182
subst 22162 22160 22159 22183 22181
+ 17516 1
+ 16923 5
= 22186 1
+ 16923 1
= 22188 22174
spec 8700 112 8701
spec 22189 1 22190
subst 22187 22167 22159 22172 22191
= 5162 13
refl 388
law 22194
subst 22193 387 17516 17722 22195
subst 22152 22185 22159 22192 22196
subst 22152 22159 22160 22184 22197
subst 22158 193 5 20026 22198
subst 22152 135 17 22157 22199
mp 1738 22151 22200
intro 22201
mp 1775 2453 22202
intro 22203
gen 22204
mp 196 4084 22205
intro 22206
dne 22207
mp 1741 2453 22208
intro 22209
= 112 113
= 1 6186
refl 6178
law 22213
subst 22212 6178 17 19654 22214
subst 22211 0 1 4071 22215
subst 3340 25 5 2453 22216
mp 37 2453 22217
intro 22218
dne 22219
mp 1741 2453 22220
intro 22221
mp 192 22210 22222
intro 22223
dne 22224
mp 1741 2453 22225
intro 22226
gen 22227
mp 107 2453 22228
intro 22229
dne 22230
intro 22231
intro 22232
gen 22233
gen 22234
mp 211 22150 22235
intro 22236
imp 1324 4955
all 22238
imp 206 22239
all 22240
imp 97 89
imp 22242 4002
all 22243
ind 206
mp 97 2453 4035
intro 22246
dne 22247
intro 22248
gen 22249
mp 22244 22245 22250
spec 175 1 2453
spec 174 17 22252
spec 21813 1 2453
= 350 6
imp 22255 89
all 22256
imp 22257 89
imp 863 22258
spec 175 17 2453
spec 22259 1 22260
mp 121 22261 2453
subst 5068 193 5 20026 22262
mp 1741 2453 22263
intro 22264
mp 526 22254 22265
mp 518 22253 22266
subst 21167 193 5 20026 22267
mp 3890 2453 22268
intro 22269
gen 22270
mp 196 4084 22271
intro 22272
dne 22273
mp 4955 2453 22274
intro 22275
spec 97 6 2453
subst 5021 0 1 4071 22277
mp 4955 2453 22278
intro 22279
mp 192 22276 22280
intro 22281
dne 22282
intro 22283
gen 22284
intro 22285
gen 22286
mp 22241 22251 22287
mp 207 22237 22288
intro 22289
imp 22106 89
= 6 193
imp 22292 89
all 22293
imp 22294 89
imp 22291 22295
imp 198 22296
all 22297
imp 245 89
= 0 193
imp 22300 89
all 22301
imp 22302 89
imp 22299 22303
ind 198
mp 245 2453 4038
intro 22306
dne 22307
intro 22308
mp 22304 22305 22309
= 193 193
spec 22293 1 2453
refl 193
law 22313
mp 22311 22312 22314
intro 22315
intro 22316
intro 22317
gen 22318
mp 22298 22310 22319
mp 199 22290 22320
intro 22321
spec 110 1 2453
spec 109 5 22323
subst 2458 5 1 2453 2971
mp 3079 22324 22325
mp 204 21737 22326
mp 6143 14828 22327
intro 22328
intro 22329
gen 22330
gen 22331
mp 190 22322 22332
intro 22333
nz 1
law 22335
= 22104 6176
+ 1 6
= 22338 19280
= 6 0
imp 22339 22340
+ 1 168
= 22342 13
= 168 5
imp 22343 22344
all 22345
spec 46 193 2453
spec 22346 0 22347
spec 22341 5 22348
= 22119 1
= 1 6178
refl 6176
law 22352
subst 22351 6176 5 6387 22353
subst 19230 5 6176 22354 2453
+ 17 3635
= 22356 1
+ 17 470
= 22358 19240
spec 17018 51 17019
spec 22359 1 22360
subst 22357 8698 19227 19238 22361
= 22119 25
subst 22363 193 470 19294 22124
subst 22350 18176 19227 22362 22364
subst 22350 19227 7 19269 22365
subst 22350 7 6176 22355 22366
mp 22337 22349 22367
mp 22106 22336 22368
mp 89 2453 22369
intro 22370
gen 22371
mp 179 2453 22372
intro 22373
dne 22374
intro 22375
gen 22376
mp 182 22334 22377
intro 22378
spec 21449 1 2453
+ 387 5
= 22381 193
subst 3721 25 5 2453 3739
subst 2458 5 25 22383 2971
= 22381 1
+ 51 42
s 25
s 135
= 1 22388
= 22388 1
+ 42 51
+ 5 112
+ 22392 51
= 22393 1
+ 1 19231
spec 18177 17 18179
+ 1 19249
+ 5 17705
= 22398 8
refl 22397
law 22400
subst 22399 19249 19231 19649 22401
+ 22392 1
= 22403 17016
spec 22 17 16737
spec 22404 51 22405
subst 22394 22397 22395 22402 22406
subst 22394 22395 22386 22396 22407
s 42
= 1 22393
+ 42 0
s 22411
+ 22392 0
s 22413
= 22414 193
add0 42
law 22416
refl 22412
law 22418
subst 22415 22411 42 22417 22419
addS 42 0
law 22421
subst 22394 22412 22409 22420 22422
refl 22391
law 22424
subst 22410 22391 22409 22423 22425
= 22388 193
spec 14612 1 14613
refl 22387
law 22429
subst 22427 25 42 22428 22430
subst 22390 22409 22391 22426 22431
subst 22390 22391 22386 22408 22432
subst 22389 22387 22386 22433 22430
+ 17516 5
= 22435 1
+ 51 135
= 22437 470
refl 19240
law 22439
subst 22438 25 42 22428 22440
= 22185 22167
spec 8700 17 8701
spec 22442 1 22443
subst 22436 19240 22386 22441 22444
= 22381 13
refl 169
law 22447
subst 22446 168 19231 19664 22448
subst 22385 19239 22386 22445 22449
subst 22385 22386 22387 22434 22450
subst 22382 25 5 22384 22451
mp 170 22380 22452
intro 22453
mp 21451 2453 22454
intro 22455
gen 22456
mp 107 2453 22457
intro 22458
dne 22459
intro 22460
gen 22461
gen 22462
mp 176 22379 22463
intro 22464
spec 130 1 2453
+ 113 5
= 22467 18
= 9134 113
= 9133 112
imp 22469 22470
= 14320 8
= 14319 5
imp 22472 22473
all 22474
spec 40 113 2453
spec 22475 17 22476
spec 22471 5 22477
+ 9133 17
= 22479 1
+ 1 22392
+ 133 5
= 1 22482
= 22482 1
+ 17 127
+ 22485 5
= 22486 1
+ 5 3712
spec 32 112 17034
+ 17 9133
= 22490 25
refl 17016
law 22492
subst 22491 113 3712 22003 22493
+ 22485 1
+ 17 128
= 22495 22496
spec 16696 112 16697
spec 22497 1 22498
subst 22487 17016 22488 22494 22499
subst 22487 22488 22481 22489 22500
= 22482 13
spec 17163 5 17164
refl 159
law 22504
subst 22502 135 22392 22503 22505
subst 22484 22403 22481 22501 22506
subst 22483 159 22481 22507 22505
+ 3712 5
+ 21925 17
= 22510 1
+ 1 135
+ 5 133
= 22513 8
refl 22512
law 22515
subst 22514 135 22392 22503 22516
+ 21925 1
= 22518 17183
spec 22 112 16737
spec 22519 5 22520
subst 22511 22512 22481 22517 22521
= 22479 42
refl 22467
law 22524
subst 22523 113 3712 22003 22525
subst 22480 22509 22481 22522 22526
subst 22480 22481 159 22508 22527
subst 22480 159 18 2453 22528
mp 22468 22478 22529
mp 114 22466 22530
intro 22531
mp 132 2453 22532
intro 22533
gen 22534
mp 162 2453 22535
intro 22536
dne 22537
intro 22538
gen 22539
gen 22540
gen 22541
mp 167 22465 22542
intro 22543
+ 10134 1
= 22545 146
imp 22546 89
all 22547
imp 22548 89
+ 10136 1
= 22550 10134
imp 22551 89
all 22552
imp 22553 89
+ 9632 3077
+ 10134 22555
= 22556 146
spec 22552 22555 2453
+ 9678 64
+ 10136 22559
= 22560 6571
= 1 2433
refl 708
law 22563
subst 22562 708 127 2453 22564
subst 11668 127 708 22565 11806
* 2433 5
+ 9678 22567
+ 10136 22568
* 2433 1
= 22569 22570
= 1 9133
refl 113
law 22573
subst 22572 113 17 2453 22574
subst 5083 17 113 22575 5085
= 22569 1
+ 9632 9634
+ 10173 22578
+ 64 22579
* 708 113
* 2433 9133
= 1 22582
= 22582 1
+ 5 248
* 22585 3712
+ 17 389
* 22587 21925
= 22588 1
+ 64 9632
+ 10173 9634
+ 22590 22591
+ 6537 9678
+ 7507 9651
+ 22593 22594
= 22595 1
+ 9632 22591
+ 64 22597
+ 9678 22594
+ 6537 22599
= 22600 10397
+ 9678 16668
+ 7507 18690
= 22602 22603
spec 19708 10173 19709
spec 22604 9634 22605
refl 22598
law 22607
subst 22601 22597 22579 22606 22608
+ 22593 1
= 22610 22025
spec 11310 9632 11311
spec 22611 22591 22612
subst 22596 22598 22580 22609 22613
* 5 3712
* 248 3712
+ 22615 22616
* 17 21925
* 389 21925
+ 22618 22619
= 22620 1
+ 22590 22616
+ 22593 22619
= 22623 22610
= 22619 1
+ 10181 10134
+ 7515 10136
= 22627 1
+ 10173 10134
+ 7507 10136
= 22630 16668
refl 22629
law 22632
subst 22631 10134 9634 10139 22633
+ 1 10136
= 22627 22635
refl 22626
law 22637
subst 22636 10181 10173 10186 22638
subst 22628 22629 22591 22634 22639
* 389 8
+ 7515 6520
= 22641 22642
spec 10261 1 10262
spec 22643 112 22644
subst 22625 22626 22591 22640 22645
refl 22622
law 22647
subst 22624 22616 22591 22646 22648
+ 1 22619
= 22620 22650
= 22618 1
+ 59 9632
+ 69 9678
= 22654 19528
refl 22653
law 22656
subst 22655 59 64 10411 22657
spec 72 112 10831
subst 22652 22653 22590 22658 22659
refl 22617
law 22661
subst 22651 22615 22590 22660 22662
subst 22621 22622 22592 22649 22663
* 22587 1
+ 70 6520
= 22665 22666
spec 10445 248 10446
spec 22667 3712 22668
subst 22589 22617 22592 22664 22669
subst 22589 22592 22580 22614 22670
* 22585 113
* 22587 9133
= 22673 22665
refl 22672
law 22675
subst 22674 113 3712 22003 22676
* 1 9133
= 22582 22678
spec 8801 5 8802
refl 22581
law 22681
subst 22679 708 22585 22680 22682
subst 22584 22672 22586 22677 22683
subst 22584 22586 22580 22671 22684
subst 22583 22581 22580 22685 22682
+ 10173 9632
+ 64 22687
+ 9634 22688
+ 7507 9678
+ 6537 22690
+ 9651 22691
= 22692 1
+ 9634 22687
+ 64 22694
+ 9651 22690
+ 6537 22696
= 22697 10397
= 22696 1
+ 9634 9632
+ 10173 22700
+ 9651 9678
+ 7507 22702
= 22703 16668
+ 9651 1
+ 1 9651
= 22705 22706
spec 15 9634 2453
spec 22707 9632 22708
refl 22701
law 22710
subst 22704 22700 22578 22709 22711
+ 9651 16668
+ 7507 22705
= 22713 22714
+ 9672 8
+ 9672 1
+ 5 22717
= 22716 22718
all 22719
spec 34 9634 2453
spec 22720 10173 22721
spec 22715 9632 22722
subst 22699 22701 22579 22712 22723
refl 22695
law 22725
subst 22698 22694 22579 22724 22726
+ 9651 10397
+ 6537 22705
= 22728 22729
spec 22720 64 22721
spec 22730 22687 22731
subst 22693 22695 22580 22727 22732
* 708 1
+ 9632 22734
+ 9634 22735
+ 9651 22568
= 22737 22705
= 22568 1
+ 64 10173
+ 9632 22740
+ 6537 7507
+ 9678 22742
= 22743 1
+ 9632 10173
+ 64 22745
+ 9678 7507
+ 6537 22747
= 22748 10397
spec 19529 10173 19530
refl 22746
law 22751
subst 22749 22745 22687 22750 22752
spec 22026 10173 22027
subst 22744 22746 22688 22753 22754
= 22568 18690
= 22567 1
* 22585 1
* 22587 5
= 22759 1
+ 59 10181
+ 69 7515
= 22762 1
+ 64 10181
+ 6537 7515
= 22765 10397
refl 22764
law 22767
subst 22766 10181 10173 10186 22768
= 22762 10845
refl 22761
law 22771
subst 22770 59 64 10411 22772
subst 22763 22764 22740 22769 22773
spec 22667 1 22668
subst 22760 22761 22740 22774 22775
= 22567 64
refl 22734
law 22778
subst 22777 708 22585 22680 22779
subst 22757 22758 22740 22776 22780
refl 22735
law 22782
subst 22756 22734 22740 22781 22783
subst 22739 22741 22688 22755 22784
refl 22736
law 22786
subst 22738 22735 22688 22785 22787
+ 1 22568
= 22569 22789
+ 10134 22735
refl 22791
law 22792
subst 22790 10134 9634 10139 22793
subst 22577 22736 22689 22788 22794
subst 22577 22689 22580 22733 22795
subst 22577 22580 22581 22686 22796
subst 22571 113 17 22576 22797
subst 22561 708 127 22566 22798
mp 22557 22558 22799
intro 22800
mp 22554 2453 22801
intro 22802
gen 22803
mp 116 2453 22804
intro 22805
dne 22806
mp 22549 2453 22807
intro 22808
gen 22809
mp 131 2453 22810
intro 22811
dne 22812
intro 22813
intro 22814
gen 22815
gen 22816
gen 22817
gen 22818
mp 158 22544 22819
intro 22820
+ 1043 1
= 22822 133
imp 22823 89
all 22824
imp 22825 89
+ 4561 1
= 22827 1043
imp 22828 89
all 22829
imp 22830 89
+ 1043 8
= 22832 133
spec 22829 8 2453
+ 4561 18
= 22835 3712
+ 2433 1
= 22835 22837
= 22835 1
+ 112 248
+ 5 22840
+ 1 22841
+ 708 113
+ 2433 9133
= 1 22844
= 22844 1
+ 22585 3712
+ 22587 21925
= 22848 1
+ 1 22840
+ 5 22850
spec 32 22840 17034
+ 248 3712
+ 5 22853
+ 389 21925
+ 17 22855
= 22856 25
= 22855 1
+ 1 1043
+ 5 4561
= 22860 8
spec 8801 112 8802
refl 22859
law 22863
subst 22861 1043 22840 22862 22864
+ 389 8
+ 5 1114
= 22866 22867
spec 8663 1 8664
spec 22868 112 22869
subst 22858 22859 22850 22865 22870
refl 22854
law 22872
subst 22857 22853 22850 22871 22873
+ 22587 1
+ 17 1114
= 22875 22876
spec 16696 248 16697
spec 22877 3712 22878
subst 22849 22854 22851 22874 22879
subst 22849 22851 22842 22852 22880
+ 22585 113
+ 22587 9133
= 22883 22875
refl 22882
law 22885
subst 22884 113 3712 22003 22886
+ 1 9133
= 22844 22888
refl 22843
law 22890
subst 22889 708 22585 22680 22891
subst 22846 22882 22847 22887 22892
subst 22846 22847 22842 22881 22893
subst 22845 22843 22842 22894 22891
+ 22840 13
+ 127 389
+ 22897 16746
= 22898 1
+ 1 22585
+ 112 22900
+ 5 22587
+ 127 22902
= 22903 1
+ 112 22585
+ 1 22905
+ 127 22587
+ 5 22907
= 22908 8
+ 127 25
= 22910 22496
spec 17175 5 17176
spec 22911 248 22912
refl 22906
law 22914
subst 22909 22905 22841 22913 22915
spec 17184 22585 17185
subst 22904 22906 22842 22916 22917
+ 248 13
+ 112 22919
+ 389 16746
+ 127 22921
= 22922 128
= 22921 1
+ 1 708
+ 5 2433
= 22926 8
refl 22925
law 22928
subst 22927 708 22585 22680 22929
spec 22868 5 22869
subst 22924 22925 22900 22930 22931
refl 22920
law 22933
subst 22923 22919 22900 22932 22934
+ 22897 1
+ 127 1114
= 22936 22937
+ 708 1
= 22939 17172
all 22940
spec 23 112 2453
spec 22941 248 22942
spec 22938 13 22943
subst 22899 22920 22901 22935 22944
subst 22899 22901 22842 22918 22945
+ 22840 8
+ 22897 18
= 22948 22936
refl 22947
law 22950
subst 22949 8 13 16976 22951
+ 1 18
= 22835 22953
refl 22832
law 22955
subst 22954 1043 22840 22862 22956
subst 22839 22947 22896 22952 22957
subst 22839 22896 22842 22946 22958
subst 22839 22842 22843 22895 22959
subst 22838 113 17 22576 22960
subst 22836 708 127 22566 22961
mp 22833 22834 22962
intro 22963
mp 22831 2453 22964
intro 22965
gen 22966
mp 116 2453 22967
intro 22968
dne 22969
mp 22826 2453 22970
intro 22971
gen 22972
mp 131 2453 22973
intro 22974
dne 22975
intro 22976
intro 22977
gen 22978
gen 22979
gen 22980
gen 22981
mp 145 22821 22982
intro 22983
= 9135 17
spec 21364 8 2453
+ 248 18
= 22987 1
= 22987 13
= 1 14319
subst 22990 9133 112 2453 14440
subst 4454 112 9133 22991 4456
+ 1 21925
+ 14319 5
= 1 22994
= 22994 1
+ 14609 5
= 22997 1
+ 5 11782
spec 32 127 17034
+ 17 708
= 23001 25
spec 11290 1 11291
refl 17183
law 23004
subst 23002 128 11782 23003 23005
+ 14609 1
+ 17 2357
= 23007 23008
spec 16696 127 16697
spec 23009 1 23010
subst 22998 17183 22999 23006 23011
subst 22998 22999 22993 23000 23012
= 22994 13
spec 11290 5 11291
refl 9134
law 23016
subst 23014 9133 21925 23015 23017
subst 22996 22518 22993 23013 23018
subst 22995 9134 22993 23019 23017
+ 127 13
+ 248 16746
= 23022 1
+ 5 14319
= 23024 8
refl 22888
law 23026
subst 23025 9133 21925 23015 23027
all 22868
spec 34 127 2453
spec 23029 1 23030
spec 17174 5 23031
subst 23023 22888 22993 23028 23032
= 22987 2357
refl 9135
law 23035
subst 23034 8 13 16976 23036
subst 22988 23021 22993 23033 23037
subst 22988 22993 9134 23020 23038
subst 22989 9133 112 22992 23039
subst 22988 113 17 22576 23040
mp 22985 22986 23041
intro 23042
mp 21366 2453 23043
intro 23044
gen 23045
mp 116 2453 23046
intro 23047
dne 23048
mp 3590 2453 23049
intro 23050
gen 23051
mp 116 2453 23052
intro 23053
dne 23054
intro 23055
intro 23056
gen 23057
gen 23058
gen 23059
mp 126 22984 23060
intro 23061
spec 106 0 2453
= 6178 1
subst 23064 5 1 2453 6387
mp 21779 23063 23065
intro 23066
intro 23067
gen 23068
gen 23069
mp 111 23062 23070
intro 23071
= 19275 193
spec 100 51 2453
= 1 6
subst 23075 193 470 19294 22314
subst 19279 470 193 23076 19277
mp 23073 23074 23077
intro 23078
gen 23079
mp 103 23072 23080
intro 23081
spec 95 1 2453
spec 3 1 2453
mp 3 23083 23084
intro 23085
gen 23086
mp 98 23082 23087
intro 23088
= 19280 1
spec 90 0 2453
mp 23090 23091 19284
intro 23092
gen 23093
mp 93 23089 23094
intro 23095
* 69 193
* 17 221
= 23097 23098
imp 84 23099
all 23100
* 1 0
* 5 23102
= 418 23103
ind 84
* 69 0
= 23106 1
* 5 0
* 17 0
= 23109 70
= 1 23108
mul0 1
law 23112
refl 23102
law 23114
subst 23111 23102 0 23113 23115
refl 23108
law 23117
subst 23110 0 23102 23116 23118
= 1 23109
mul0 5
law 23121
subst 23120 23108 0 23122 23118
subst 4029 23108 23103 23119 23123
mul0 59
law 23125
subst 23107 0 23103 23124 23126
mp 23104 23105 23127
* 586 6
= 23129 1
+ 82 69
* 586 5
+ 23132 586
= 23133 1
+ 83 69
+ 19949 586
= 23136 1
+ 59 5
* 17 23138
+ 69 17
* 112 23140
= 23141 492
= 1 21899
mulS 5 1
law 23144
refl 221
law 23146
subst 23143 221 23138 23145 23147
refl 23139
law 23149
subst 23142 23138 221 23148 23150
= 1 23141
+ 69 1
* 112 23153
+ 19949 492
= 23154 23155
spec 17575 59 17576
spec 23156 5 23157
subst 23152 23139 23135 23158 23150
subst 23137 23139 23098 23151 23159
= 23133 19036
refl 23131
law 23162
subst 23161 82 83 2453 23163
subst 23134 23135 23098 23160 23164
mulS 69 1
law 23166
subst 23130 23131 23098 23165 23167
intro 23168
gen 23169
mp 23101 23128 23170
gen 23171
gen 23172
mp 87 23096 23173
intro 23174
* 2057 5
= 23176 1
* 1 18
* 5 2057
= 23179 1
+ 10408 64
+ 9632 6537
= 23182 1
+ 70 64
+ 148 6537
+ 148 1
= 23185 23186
spec 66 1 2453
spec 65 5 23188
refl 23184
law 23190
subst 23187 64 59 23189 23191
= 23182 21979
spec 65 17 23188
refl 23181
law 23195
subst 23193 10408 70 23194 23196
subst 23183 23184 77 23192 23197
* 5 113
+ 9632 59
= 23199 23200
spec 73 17 16836
spec 23201 5 23202
subst 23180 23181 77 23198 23203
* 2057 1
* 1 2057
= 23205 23206
spec 66 18 2453
spec 23207 1 23208
subst 23177 23178 77 23204 23209
gen 23210
gen 23211
gen 23212
mp 81 23175 23213
intro 23214
* 17 22104
+ 69 220
= 23216 23217
imp 72 23218
all 23219
* 5 19280
+ 59 23108
= 23221 23222
ind 72
* 17 6176
= 23225 1
= 69 1
+ 59 0
+ 69 0
= 23229 23153
refl 23228
law 23231
subst 23230 0 23108 23123 23232
= 1 23229
add0 59
law 23235
subst 23234 23228 59 23236 23232
subst 23227 23228 23222 23233 23237
= 23225 70
refl 23221
law 23240
subst 23239 19280 1 19284 23241
subst 23226 59 23222 23238 23242
mp 23223 23224 23243
* 112 22119
= 23245 1
* 17 9
* 112 22117
= 23248 1
+ 68 17
* 112 18
+ 23251 112
= 23252 1
+ 71 17
+ 586 148
+ 23255 112
= 23256 1
+ 70 17
+ 69 23258
+ 148 112
+ 586 23260
+ 586 1
= 23261 23262
mulS 17 1
law 23264
subst 21819 220 23258 23265 21821
refl 23259
law 23267
subst 23263 23258 220 23266 23268
+ 23255 1
+ 586 23186
= 23270 23271
+ 2991 5
+ 23273 1
+ 2991 8
= 23274 23275
all 23276
spec 23 69 2453
spec 23277 70 23278
spec 23272 17 23279
subst 23257 23259 23217 23269 23280
= 23252 3712
refl 23250
law 23283
subst 23282 68 71 2453 23284
subst 23253 23254 23217 23281 23285
mulS 17 8
law 23287
subst 23249 23250 23217 23286 23288
= 23245 492
refl 23216
law 23291
subst 23290 22104 9 22122 23292
subst 23246 23247 23217 23289 23293
intro 23294
gen 23295
mp 23220 23244 23296
gen 23297
gen 23298
mp 75 23215 23299
intro 23300
= 221 20808
imp 65 23302
all 23303
= 23102 48
ind 65
= 23108 1
* 0 5
= 1 23308
spec 49 1 2453
refl 48
law 23311
subst 23309 48 0 23310 23312
subst 23307 0 48 23313 23113
mp 23305 23306 23314
= 21899 1
= 23140 1
+ 64 5
= 1 13797
spec 62 1 2453
spec 61 5 23320
refl 20808
law 23322
subst 23319 20808 23318 23321 23323
= 23140 42
refl 23138
law 23326
subst 23325 59 64 2453 23327
subst 23317 23318 20808 23324 23328
subst 23316 23138 20808 23329 23145
intro 23330
gen 23331
mp 23304 23315 23332
gen 23333
mp 67 23301 23334
intro 23335
* 6 193
+ 221 193
= 23337 23338
imp 61 23339
all 23340
+ 23102 0
= 20931 23342
ind 61
= 20935 1
+ 23108 0
= 1 23346
add0 23102
law 23348
refl 23342
law 23350
subst 23347 23342 23102 23349 23351
subst 4029 23102 23342 23352 23116
subst 23345 0 23342 23353 20939
mp 23343 23344 23354
* 168 6
= 23356 1
+ 287 168
= 23358 1
+ 60 6
+ 69 5
+ 23361 168
= 23362 1
+ 60 5
s 23364
+ 23361 17
s 23366
= 23367 1
+ 23138 1
s 23369
+ 23140 5
s 23371
= 23372 1
+ 23138 193
+ 23140 6
= 23375 22338
refl 23374
law 23377
subst 23376 23138 221 23148 23378
= 1 23375
addS 23138 1
law 23381
subst 23380 23374 23370 23382 23378
subst 23373 23374 23338 23379 23383
= 23367 193
+ 23361 1
+ 23153 5
= 23386 23387
+ 678 1
+ 23262 5
= 23389 23390
all 23391
spec 29 59 2453
spec 23392 1 23393
spec 23388 5 23394
refl 23365
law 23396
subst 23385 23364 23369 23395 23397
subst 23368 23370 23338 23384 23398
addS 60 5
law 23400
subst 23363 23365 23338 23399 23401
= 23358 22342
subst 23403 58 60 2453 21055
subst 23359 23360 23338 23402 23404
mulS 6 1
law 23406
subst 23357 21053 23338 23405 23407
intro 23408
gen 23409
mp 23341 23355 23410
gen 23411
mp 63 23336 23412
intro 23413
* 51 193
= 23415 193
imp 56 23416
all 23417
* 51 0
= 23419 0
ind 56
mul0 51
law 23422
mp 23420 23421 23423
* 51 6
= 23425 1
+ 55 51
+ 252 51
= 23428 1
+ 55 0
s 23430
+ 252 0
s 23432
= 23433 1
s 55
= 253 193
refl 23435
law 23437
subst 23436 55 1 2453 23438
= 23433 193
add0 55
law 23441
refl 23431
law 23443
subst 23440 23430 55 23442 23444
subst 23434 23435 193 23439 23445
addS 55 0
law 23447
subst 23429 23431 193 23446 23448
mulS 51 1
law 23450
subst 23426 23427 193 23449 23451
intro 23452
gen 23453
mp 23418 23424 23454
mp 57 23414 23455
intro 23456
= 6392 1
+ 23102 1
+ 23108 5
= 23460 1
= 23460 13
refl 23459
law 23463
subst 23462 23102 0 23113 23464
subst 23461 2 1 23084 23465
mulS 1 0
law 23467
subst 23458 23459 1 23466 23468
gen 23469
mp 54 23457 23470
intro 23471
* 0 193
= 23473 0
imp 49 23474
all 23475
* 0 0
= 23477 0
ind 49
mul0 0
law 23480
mp 23478 23479 23481
* 0 6
= 23483 1
+ 48 0
+ 23308 0
= 23486 1
add0 48
law 23488
subst 23487 48 0 2453 23489
mulS 0 1
law 23491
subst 23484 23485 0 23490 23492
intro 23493
gen 23494
mp 23476 23482 23495
mp 50 23472 23496
intro 23497
= 113 25
imp 23499 5060
= 128 8
imp 23501 21832
all 23502
spec 40 17 2453
spec 23503 5 23504
spec 23500 1 23505
= 135 1
= 22392 1
spec 14 5 19276
subst 23508 13 8 23509 2453
subst 23507 42 8 23510 22428
mp 36 23506 23511
intro 23512
gen 23513
gen 23514
gen 23515
mp 47 23498 23516
intro 23517
+ 17 193
= 23519 22104
imp 23520 37
imp 38 23521
all 23522
= 6176 19280
imp 23524 104
ind 38
subst 23064 19280 1 19284 2453
subst 3041 6176 1 23527 22354
intro 23528
mp 23525 23526 23529
= 22387 9
inj 25 8
law 23532
+ 112 6
= 23534 1
subst 23535 22104 9 22122 2453
= 1 23534
addS 17 1
law 23538
refl 23519
law 23540
subst 23537 23519 22387 23539 23541
subst 22390 23519 9 23536 23542
mp 23531 23533 23543
mp 36 2453 23544
intro 23545
intro 23546
gen 23547
mp 23523 23530 23548
gen 23549
gen 23550
mp 41 23518 23551
intro 23552
+ 112 18
= 23554 1
+ 2057 5
= 23556 1
+ 16746 1
+ 17 112
+ 23559 1
= 23560 17435
spec 16696 17 16697
spec 23561 1 23562
= 23556 13
spec 14612 5 14613
refl 19
law 23566
subst 23564 18 16746 23565 23567
subst 23557 23558 31 23563 23568
= 1 23556
= 3786 17434
spec 9137 5 9138
spec 23571 1 23572
subst 23570 19 20 23573 23567
subst 23555 19 31 23569 23574
gen 23575
gen 23576
gen 23577
mp 35 23553 23578
intro 23579
+ 17 13
+ 135 17
= 1 23582
spec 9137 1 9138
spec 16695 5 23584
refl 26
law 23586
subst 23583 26 23581 23585 23587
= 23554 113
refl 20
law 23590
subst 23589 8 13 16976 23591
subst 23555 23581 26 23588 23592
subst 23557 20 26 23593 23573
gen 23594
gen 23595
gen 23596
mp 30 23580 23597
intro 23598
+ 18 193
+ 17 22104
= 23600 23601
imp 21 23602
all 23603
+ 8 0
+ 5 19280
= 23605 23606
ind 21
+ 18 0
= 23609 1
= 1 6176
refl 19280
law 23612
subst 23611 19280 1 19284 23613
subst 3711 1 19280 23614 5982
add0 8
law 23616
subst 23610 8 23606 23615 23617
mp 23607 23608 23618
+ 2057 6
= 23620 1
s 19
s 23556
= 23623 1
s 20
s 23554
= 23626 1
+ 17 9
+ 112 22117
= 23629 113
refl 23628
law 23631
subst 23630 9 22104 22125 23632
= 1 23629
addS 17 8
law 23635
subst 23634 23628 23625 23636 23632
subst 23627 23628 23601 23633 23637
= 23623 193
refl 23622
law 23640
subst 23639 19 20 2453 23641
subst 23624 23625 23601 23638 23642
addS 18 1
law 23644
subst 23621 23622 23601 23643 23645
intro 23646
gen 23647
mp 23604 23619 23648
gen 23649
gen 23650
mp 24 23599 23651
intro 23652
= 22104 19222
imp 14 23654
all 23655
= 19280 2
ind 14
= 1 12773
refl 2
law 23660
subst 23659 2 1 23084 23661
subst 21779 1 2 23662 19284
mp 23657 23658 23663
s 13
= 1 19225
spec 11 1 2453
spec 10 5 23667
subst 23666 19222 23665 23668 19296
= 22117 193
refl 9
law 23671
subst 23670 8 13 2453 23672
subst 22118 23665 19222 23669 23673
subst 22350 9 19222 23674 22122
intro 23675
gen 23676
mp 23656 23664 23677
gen 23678
mp 16 23653 23679
intro 23680
+ 6 193
s 22104
= 23682 23683
imp 10 23684
all 23685
+ 193 0
= 23687 19281
ind 10
+ 6 0
= 23690 1
subst 22292 1 19280 23614 22314
add0 193
law 23693
subst 23691 193 19281 23692 23694
mp 23688 23689 23695
+ 168 6
= 23697 1
s 7
s 19228
= 23700 1
s 9
s 22117
= 23703 193
refl 23702
law 23705
subst 23704 9 22104 22125 23706
= 23700 193
refl 23699
law 23709
subst 23708 7 9 2453 23710
subst 23701 23702 23683 23707 23711
addS 6 1
law 23713
subst 23698 23699 23683 23712 23714
intro 23715
gen 23716
mp 23686 23696 23717
gen 23718
mp 12 23681 23719
intro 23720
+ 0 193
= 23722 193
imp 3 23723
all 23724
+ 0 0
= 23726 0
ind 3
mp 23727 23728 6078
+ 0 6
= 23730 1
s 2
s 12773
= 23733 193
refl 23732
law 23735
subst 23734 2 1 2453 23736
addS 0 1
law 23738
subst 23731 23732 193 23737 23739
intro 23740
gen 23741
mp 23725 23729 23742
mp 4 23721 23743"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n6) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))) :=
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
