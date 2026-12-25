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
v n6
s 139
+ 140 3
= 141 74
imp 142 9
all 143
imp 144 9
= 3 0
imp 145 146
+ 74 3
= 148 139
imp 149 9
all 150
imp 151 9
v n8
+ 153 32
= 154 103
v n14
= 24 156
imp 157 9
all 158
imp 159 9
imp 160 68
all 161
all 162
+ 75 3
v n12
s 165
* 166 5
s 167
= 164 168
imp 169 9
all 170
imp 171 9
* 3 168
+ 173 74
= 13 174
imp 175 9
all 176
imp 177 9
imp 178 9
imp 172 179
imp 180 9
imp 181 9
imp 163 182
imp 183 9
imp 184 9
imp 22 185
imp 186 9
imp 187 9
all 188
imp 189 9
imp 190 9
all 191
imp 192 9
v n13
= 24 194
imp 195 9
all 196
imp 197 9
imp 198 68
all 199
all 200
v n11
s 202
* 203 5
s 204
= 73 205
imp 206 9
all 207
imp 208 9
* 3 205
+ 210 39
= 13 211
imp 212 9
all 213
imp 214 9
imp 215 9
imp 209 216
imp 217 9
imp 218 9
imp 201 219
imp 220 9
imp 221 9
imp 22 222
imp 223 9
imp 224 9
all 225
imp 226 9
imp 227 9
all 228
imp 229 9
= 24 153
imp 231 9
all 232
imp 233 9
imp 234 68
all 235
all 236
s 32
+ 238 3
* 140 5
s 240
= 239 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 32
= 13 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 237 255
imp 256 9
imp 257 9
imp 22 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
* 5 3
* 267 39
= 268 13
imp 269 9
imp 266 270
imp 271 9
imp 272 9
imp 230 273
imp 274 9
imp 275 9
imp 193 276
imp 277 9
imp 278 9
imp 155 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 287 9
all 288
imp 289 9
imp 290 9
all 291
imp 292 9
imp 152 293
imp 294 9
imp 147 295
imp 296 9
= 13 267
imp 298 9
imp 297 299
imp 300 9
imp 301 9
imp 138 302
imp 303 9
imp 304 9
all 305
imp 306 9
imp 307 9
all 308
imp 309 9
* 13 3
= 311 5
imp 312 9
all 313
imp 314 9
imp 310 315
imp 102 316
all 317
all 318
all 319
all 320"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 252 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 403 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 403 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 252 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 336 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 252 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 403 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 252 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 785 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 987 469
all 1725
all 1726
= 374 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 252 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 233 127
imp 365 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 252 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 252 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 336 378
imp 2081 89
all 2082
imp 2083 89
+ 383 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 372 2093
imp 2094 89
imp 2095 89
imp 252 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
imp 2129 89
all 2139
+ 376 1
= 2141 17
imp 2142 89
all 2143
imp 2144 89
imp 2145 191
= 25 375
imp 2147 89
all 2148
imp 2149 89
= 1033 327
= 297 1159
imp 2152 89
all 2153
imp 2154 89
+ 1164 234
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 1155 2164
imp 2165 89
imp 2166 89
imp 252 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 1735
imp 2176 89
imp 2177 89
imp 2151 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2150 2192
imp 2193 89
imp 2146 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
hyp
spec 2041 112 2200
spec 2199 17 2201
= 70 5
spec 480 1 2200
= 1 17
= 297 378
imp 2206 89
all 2207
imp 2208 89
+ 383 234
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 372 2218
imp 2219 89
imp 2220 89
imp 252 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 112 59
imp 2230 89
imp 2067 2231
imp 2232 89
imp 2233 89
imp 1094 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
+ 299 1
= 2243 337
imp 2244 89
all 2245
imp 2246 89
imp 2247 191
+ 337 1
= 2249 298
imp 2250 89
all 2251
imp 2252 89
+ 253 112
= 2254 1035
v n16
= 169 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 292
all 2261
all 2262
s 1148
* 2264 5
s 2265
= 297 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 234
= 17 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
imp 2279 89
imp 2263 2280
imp 2281 89
imp 2282 89
imp 252 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
= 336 1122
imp 2292 89
all 2293
imp 2294 89
+ 1127 127
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
imp 2303 89
imp 1118 2304
imp 2305 89
imp 2306 89
imp 252 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 1618
imp 2316 89
imp 2317 89
imp 2291 2318
imp 2319 89
imp 2320 89
imp 2255 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2253 2335
imp 2336 89
imp 2248 2337
imp 2338 89
imp 2339 2069
imp 2340 89
imp 2341 89
imp 1820 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 2141 340
imp 2351 89
all 2352
imp 2353 89
+ 345 375
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 334 2363
imp 2364 89
imp 2365 89
imp 252 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
= 2141 234
imp 2375 89
all 2376
imp 2377 89
imp 2378 191
+ 234 1
= 2380 375
imp 2381 89
all 2382
imp 2383 89
+ 298 112
= 2385 327
= 336 1478
imp 2387 89
all 2388
imp 2389 89
+ 1483 127
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
imp 2398 89
imp 1475 2399
imp 2400 89
imp 2401 89
imp 252 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 1618
imp 2411 89
imp 2412 89
imp 2175 2413
imp 2414 89
imp 2415 89
imp 2386 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2384 2430
imp 2431 89
imp 2379 2432
imp 2433 89
= 17 478
imp 2434 2435
imp 2374 2436
imp 2350 2437
+ 1043 1
= 2439 298
imp 2440 89
all 2441
imp 2442 89
imp 2443 191
+ 298 1
= 2445 327
imp 2446 89
all 2447
imp 2448 89
+ 1035 112
= 2450 1156
v n17
= 169 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 292
all 2457
all 2458
s 1111
* 2460 5
s 2461
= 297 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 234
= 17 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
imp 2475 89
imp 2459 2476
imp 2477 89
imp 2478 89
imp 252 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
= 336 2266
imp 2488 89
all 2489
imp 2490 89
+ 2271 127
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
imp 2499 89
imp 2263 2500
imp 2501 89
imp 2502 89
imp 252 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 1618
imp 2512 89
imp 2513 89
imp 2487 2514
imp 2515 89
imp 2516 89
imp 2451 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2449 2531
imp 2532 89
imp 2444 2533
imp 2534 89
= 234 59
imp 2536 89
imp 2535 2537
imp 2538 89
imp 2539 89
imp 1538 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2067 2230
imp 1094 2549
imp 2548 2550
all 2551
+ 1511 1
= 2553 327
imp 2554 89
all 2555
imp 2556 89
imp 2557 191
+ 327 1
= 2559 253
imp 2560 89
all 2561
imp 2562 89
+ 1156 112
= 2564 1119
v n18
= 169 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 292
all 2571
all 2572
s 2256
* 2574 5
s 2575
= 297 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 234
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2573 2590
imp 2591 89
imp 2592 89
imp 252 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 336 2462
imp 2602 89
all 2603
imp 2604 89
+ 2467 127
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 89
imp 2459 2614
imp 2615 89
imp 2616 89
imp 252 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 1618
imp 2626 89
imp 2627 89
imp 2601 2628
imp 2629 89
imp 2630 89
imp 2565 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2563 2645
imp 2646 89
imp 2558 2647
imp 2648 89
imp 2649 2069
imp 2650 89
imp 2651 89
imp 2410 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2339 2130
imp 1820 2661
imp 2660 2662
all 2663
all 2664
+ 1476 1
= 2666 375
imp 2667 89
all 2668
imp 2669 89
imp 2670 191
= 1104 1035
imp 2672 89
all 2673
imp 2674 89
= 1109 1148
v n19
= 169 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 292
all 2682
all 2683
s 2452
* 2685 5
s 2686
= 297 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 234
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2684 2701
imp 2702 89
imp 2703 89
imp 252 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 2046
imp 2713 89
imp 2714 89
imp 2676 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2675 2729
imp 2730 89
imp 2671 2731
imp 2732 89
imp 2733 2069
imp 2734 89
imp 2735 89
imp 1094 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 2439 127
imp 2745 89
all 2746
imp 2747 89
imp 2748 191
= 128 327
imp 2750 89
all 2751
imp 2752 89
= 1467 1156
imp 2487 2108
imp 2755 89
imp 2756 89
imp 2754 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2753 2771
imp 2772 89
imp 2749 2773
imp 2774 89
imp 2775 2130
imp 2104 2776
imp 2744 2777
all 2778
all 2779
all 2780
spec 2137 127 2200
spec 2781 112 2782
spec 2665 5 2783
spec 2552 17 2784
spec 2438 1 2785
mp 2242 2786 2200
mp 2229 2787 2200
mp 2129 2788 2200
refl 5
law 2790
subst 2205 5 70 2789 2791
mp 2203 2204 2792
intro 2793
mp 482 2200 2794
intro 2795
gen 2796
mp 2140 2202 2797
intro 2798
dne 2799
intro 2800
intro 2801
gen 2802
gen 2803
gen 2804
gen 2805
intro 2806
= 112 69
= 127 572
= 234 1
* 127 112
= 64 2811
= 2141 301
imp 2813 89
all 2814
imp 2815 89
+ 306 375
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 295 2825
imp 2826 89
imp 2827 89
imp 252 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
= 374 1045
imp 2837 89
all 2838
imp 2839 89
+ 1050 112
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
imp 1042 2849
imp 2850 89
imp 2851 89
imp 252 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
= 17 1
imp 2860 2861
imp 1070 2862
= 374 1513
imp 2864 89
all 2865
imp 2866 89
+ 1518 112
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 1510 2876
imp 2877 89
imp 2878 89
imp 252 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 104
imp 1538 2888
all 2889
spec 1441 234 2200
spec 2890 5 2891
spec 2863 112 2892
mp 1094 2893 2200
mp 2836 2894 2200
subst 2205 5 112 2895 2791
* 127 1
= 2897 2811
= 1 5
= 17 0
imp 1101 2900
* 59 375
= 2902 17
imp 2903 89
imp 403 2904
imp 2905 89
imp 2906 89
imp 1184 2907
imp 2908 89
imp 2909 89
imp 1147 2910
imp 2911 89
imp 2912 89
imp 1110 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 1108 2927
imp 2928 89
imp 2901 2929
imp 2930 89
imp 2247 1461
imp 2315 1544
imp 2933 89
imp 2934 89
imp 2291 2935
imp 2936 89
imp 2937 89
imp 2255 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2253 2952
imp 2953 89
imp 2932 2954
imp 2955 89
imp 2339 104
imp 2956 2957
imp 2443 1461
imp 2511 1544
imp 2960 89
imp 2961 89
imp 2487 2962
imp 2963 89
imp 2964 89
imp 2451 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2449 2979
imp 2980 89
imp 2959 2981
imp 2982 89
imp 2535 104
imp 2983 2984
all 2985
= 2553 112
imp 2987 89
all 2988
imp 2989 89
imp 2990 1461
= 113 253
imp 2992 89
all 2993
imp 2994 89
= 1771 1119
imp 2601 1823
imp 2997 89
imp 2998 89
imp 2996 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2995 3013
imp 3014 89
imp 2991 3015
imp 3016 89
imp 2990 191
imp 2601 1848
imp 3019 89
imp 3020 89
imp 2996 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2995 3035
imp 3036 89
imp 3018 3037
imp 3038 89
imp 3039 104
imp 3017 3040
all 3041
all 3042
spec 1874 375 2200
spec 3043 234 3044
spec 2986 1 3045
spec 2958 17 3046
mp 2067 3047 2200
mp 2931 3048 2200
refl 1
law 3050
subst 2899 1 17 3049 3051
refl 572
law 3053
subst 2898 17 1 3052 3054
subst 2812 112 5 2896 3055
subst 2810 59 572 3056 2200
intro 3057
mp 2068 2200 2200
intro 3059
intro 3060
mp 2070 2200 3061
intro 3062
dne 3063
mp 2068 3058 3064
intro 3065
mp 2067 2200 2200
intro 3067
intro 3068
mp 2070 2200 3069
intro 3070
dne 3071
mp 2067 3066 3072
intro 3073
mp 2071 2200 2200
intro 3075
intro 3076
mp 2073 2200 3077
intro 3078
dne 3079
mp 2071 3074 3080
intro 3081
mp 1094 2200 2200
intro 3083
intro 3084
mp 2073 2200 3085
intro 3086
dne 3087
mp 1094 3082 3088
intro 3089
mp 2074 3090 2200
mp 2809 2200 3091
intro 3092
gen 3093
mp 2076 2200 3094
intro 3095
dne 3096
mp 2808 2200 3097
intro 3098
gen 3099
mp 2079 2200 3100
intro 3101
dne 3102
intro 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
gen 3109
gen 3110
mp 2138 2807 3111
intro 3112
s 373
+ 3114 1
= 3115 17
imp 3116 89
all 3117
imp 3118 89
imp 3119 191
= 25 373
imp 3121 89
all 3122
imp 3123 89
= 1033 376
= 297 1923
imp 3126 89
all 3127
imp 3128 89
+ 1928 234
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 3137 89
imp 1920 3138
imp 3139 89
imp 3140 89
imp 252 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 1735
imp 3150 89
imp 3151 89
imp 3125 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3124 3166
imp 3167 89
imp 3120 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
all 3173
imp 2041 3174
all 3175
imp 465 191
= 25 0
imp 3178 89
all 3179
imp 3180 89
= 1033 0
= 297 239
imp 3183 89
all 3184
imp 3185 89
+ 244 234
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 443 3195
imp 3196 89
imp 3197 89
imp 252 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 1735
imp 3207 89
imp 3208 89
imp 3182 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3181 3223
imp 3224 89
imp 3177 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
all 3230
ind 2041
imp 469 231
imp 216 89
all 3234
imp 3235 89
= 233 0
imp 3206 412
imp 3238 89
imp 3239 89
imp 3237 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3236 3254
imp 3255 89
imp 3233 3256
imp 3257 89
spec 3228 0 2200
imp 469 3258
spec 435 0 2200
spec 3260 1 3261
= 0 1
imp 3263 89
imp 3264 469
imp 97 3265
spec 210 0 2200
spec 3266 1 3267
spec 97 1 2200
mp 97 3268 3269
refl 0
law 3271
subst 191 0 1 2200 3272
mp 191 2200 3273
intro 3274
mp 3264 3270 3275
mp 469 3262 3276
mp 3258 3259 3277
intro 3278
mp 3230 2200 3279
intro 3280
imp 469 1231
imp 3206 1880
imp 3283 89
imp 3284 89
imp 3237 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3236 3299
imp 3300 89
imp 3282 3301
imp 3302 89
spec 3228 51 2200
subst 2899 1 0 2200 3051
spec 1312 0 2200
subst 3303 0 1 3305 3306
mp 3303 3304 3307
intro 3308
mp 3230 2200 3309
intro 3310
mp 192 3281 3311
intro 3312
dne 3313
gen 3314
mp 3231 3232 3315
spec 198 1 2200
mp 192 3317 2200
= 1973 112
imp 3319 89
all 3320
imp 3321 89
imp 3322 191
= 113 335
imp 3324 89
all 3325
imp 3326 89
= 1771 338
imp 2007 1848
imp 3329 89
imp 3330 89
imp 3328 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3327 3345
imp 3346 89
imp 3323 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
= 336 17
imp 3353 89
all 3354
imp 3355 89
imp 3356 191
= 25 127
imp 3358 89
all 3359
imp 3360 89
= 1033 337
imp 1796 1735
imp 3363 89
imp 3364 89
imp 3362 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3361 3379
imp 3380 89
imp 3357 3381
imp 3382 89
imp 3383 89
all 3384
= 297 17
imp 3386 89
all 3387
imp 3388 89
imp 3389 191
= 25 234
imp 3391 89
all 3392
imp 3393 89
= 1033 298
imp 1503 1735
imp 3396 89
imp 3397 89
imp 3395 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3394 3412
imp 3413 89
imp 3390 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
spec 3419 1 2200
= 1644 127
imp 3421 89
all 3422
imp 3423 89
imp 3424 191
= 128 296
imp 3426 89
all 3427
imp 3428 89
= 1467 299
imp 1685 2108
imp 3431 89
imp 3432 89
imp 3430 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3429 3447
imp 3448 89
imp 3425 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
= 297 373
imp 3455 89
all 3456
imp 3457 89
imp 3458 191
= 374 234
imp 3460 89
all 3461
imp 3462 89
= 1912 298
imp 1503 1951
imp 3465 89
imp 3466 89
imp 3464 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3463 3481
imp 3482 89
imp 3459 3483
imp 3484 89
imp 3485 89
all 3486
spec 2199 6 2200
s 376
+ 3489 1
= 3490 234
imp 3491 89
all 3492
imp 3493 89
imp 3494 191
= 2380 376
imp 3496 89
all 3497
imp 3498 89
= 2385 1043
= 169 2264
imp 3501 89
all 3502
imp 3503 89
imp 3504 292
all 3505
all 3506
s 1157
* 3508 5
s 3509
= 297 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 234
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
imp 3523 89
imp 3507 3524
imp 3525 89
imp 3526 89
imp 252 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 2413
imp 3536 89
imp 3537 89
imp 3500 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3499 3552
imp 3553 89
imp 3495 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3424 216
imp 1538 1692
imp 3561 89
imp 3562 89
imp 1685 3563
imp 3564 89
imp 3565 89
imp 3430 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3429 3580
imp 3581 89
imp 3560 3582
imp 3583 89
spec 3557 8 2200
= 3490 5
imp 3586 89
all 3587
imp 3588 89
= 18 0
imp 3589 3590
= 8 376
imp 3592 89
all 3593
imp 3594 89
= 233 1043
+ 375 234
* 59 3597
= 3598 17
imp 3599 89
imp 403 3600
imp 3601 89
imp 3602 89
imp 365 3603
imp 3604 89
imp 3605 89
imp 3535 3606
imp 3607 89
imp 3608 89
imp 3596 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3595 3623
imp 3624 89
imp 3591 3625
imp 3626 89
= 1 127
refl 112
law 3629
subst 3628 112 168 2200 3630
= 297 112
imp 3632 89
all 3633
imp 3634 89
imp 3635 1461
= 113 234
imp 3637 89
all 3638
imp 3639 89
= 1771 298
imp 1503 1823
imp 3642 89
imp 3643 89
imp 3641 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3640 3658
imp 3659 89
imp 3636 3660
imp 3661 89
= 2141 127
imp 3663 89
all 3664
imp 3665 89
imp 3666 2900
= 128 375
imp 3668 89
all 3669
imp 3670 89
= 1467 327
imp 1538 2907
imp 3673 89
imp 3674 89
imp 2175 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3671 3692
imp 3693 89
imp 3667 3694
imp 3695 89
= 2141 335
imp 3697 89
all 3698
imp 3699 89
imp 3700 191
= 336 375
imp 3702 89
all 3703
imp 3704 89
= 1578 327
imp 2175 1621
imp 3707 89
imp 3708 89
imp 3706 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3705 3723
imp 3724 89
imp 3701 3725
imp 3726 89
= 3490 335
imp 3728 89
all 3729
imp 3730 89
imp 3731 3178
= 336 376
imp 3733 89
all 3734
imp 3735 89
= 1578 1043
+ 375 127
* 59 3738
= 3739 17
imp 3740 89
imp 403 3741
imp 3742 89
imp 3743 89
imp 1614 3744
imp 3745 89
imp 3746 89
imp 3535 3747
imp 3748 89
imp 3749 89
imp 3737 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3736 3764
imp 3765 89
imp 3732 3766
imp 3767 89
imp 3727 3768
imp 3696 3769
= 1097 234
imp 3771 89
all 3772
imp 3773 89
imp 3774 1461
= 2380 337
imp 3776 89
all 3777
imp 3778 89
= 2385 253
imp 2410 1544
imp 3781 89
imp 3782 89
imp 1147 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3779 3800
imp 3801 89
imp 3775 3802
imp 3803 89
= 1097 296
imp 3805 89
all 3806
imp 3807 89
imp 3808 191
= 297 337
imp 3810 89
all 3811
imp 3812 89
+ 299 112
= 3814 253
= 336 1660
imp 3816 89
all 3817
imp 3818 89
+ 1665 127
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 1657 3828
imp 3829 89
imp 3830 89
imp 252 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 1618
imp 3840 89
imp 3841 89
imp 1147 3842
imp 3843 89
imp 3844 89
imp 3815 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3813 3859
imp 3860 89
imp 3809 3861
imp 3862 89
s 338
+ 3864 1
= 3865 296
imp 3866 89
all 3867
imp 3868 89
imp 3869 216
= 297 338
imp 3871 89
all 3872
imp 3873 89
= 3814 1511
= 169 2460
imp 3876 89
all 3877
imp 3878 89
imp 3879 292
all 3880
all 3881
s 1120
* 3883 5
s 3884
= 297 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 234
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 89
imp 3882 3899
imp 3900 89
imp 3901 89
imp 252 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3839 1692
imp 3911 89
imp 3912 89
imp 3910 3913
imp 3914 89
imp 3915 89
imp 3875 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3874 3930
imp 3931 89
imp 3870 3932
imp 3933 89
imp 3863 3934
imp 3804 3935
all 3936
= 2243 112
imp 3938 89
all 3939
imp 3940 89
imp 3941 1461
= 113 298
imp 3943 89
all 3944
imp 3945 89
= 1771 1035
imp 2291 1823
imp 3948 89
imp 3949 89
imp 3947 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3946 3964
imp 3965 89
imp 3942 3966
imp 3967 89
= 2243 373
imp 3969 89
all 3970
imp 3971 89
imp 3972 191
= 374 298
imp 3974 89
all 3975
imp 3976 89
= 1912 1035
imp 2291 1951
imp 3979 89
imp 3980 89
imp 3978 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3977 3995
imp 3996 89
imp 3973 3997
imp 3998 89
s 299
+ 4000 1
= 4001 373
imp 4002 89
all 4003
imp 4004 89
imp 4005 216
= 374 299
imp 4007 89
all 4008
imp 4009 89
= 1912 1476
= 169 2574
imp 4012 89
all 4013
imp 4014 89
imp 4015 292
all 4016
all 4017
s 2264
* 4019 5
s 4020
= 297 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 234
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
imp 4034 89
imp 4018 4035
imp 4036 89
imp 4037 89
imp 252 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 2010
imp 4047 89
imp 4048 89
imp 4011 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4010 4063
imp 4064 89
imp 4006 4065
imp 4066 89
imp 3999 4067
imp 3968 4068
all 4069
all 4070
spec 2036 127 2200
spec 4071 17 4072
spec 3937 5 4073
spec 3770 1 4074
mp 3662 4075 2200
mp 3485 4076 2200
subst 3627 168 112 3631 4077
mp 3584 3585 4078
intro 4079
mp 3559 2200 4080
intro 4081
gen 4082
mp 3487 3488 4083
intro 4084
dne 4085
mp 3454 2200 4086
intro 4087
gen 4088
mp 3385 3420 4089
intro 4090
dne 4091
mp 3352 2200 4092
intro 4093
gen 4094
mp 196 3318 4095
intro 4096
dne 4097
mp 3173 2200 4098
intro 4099
+ 276 1
= 4101 5
imp 4102 89
all 4103
imp 4104 89
imp 4105 1231
= 8 168
imp 4107 89
all 4108
imp 4109 89
= 233 296
= 169 1511
imp 4112 89
all 4113
imp 4114 89
imp 4115 292
all 4116
all 4117
* 4000 5
s 4119
= 297 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 234
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
imp 4133 89
imp 4118 4134
imp 4135 89
imp 4136 89
imp 252 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 1880
imp 4146 89
imp 4147 89
imp 4111 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4110 4162
imp 4163 89
imp 4106 4164
imp 4165 89
spec 3171 51 2200
= 3115 5
imp 4168 89
all 4169
imp 4170 89
imp 4171 1231
= 8 373
imp 4173 89
all 4174
imp 4175 89
= 233 376
imp 3149 1880
imp 4178 89
imp 4179 89
imp 4177 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4176 4194
imp 4195 89
imp 4172 4196
imp 4197 89
spec 1312 6 2200
subst 4198 0 1 3305 4199
mp 4166 4167 4200
intro 4201
mp 3173 2200 4202
intro 4203
mp 192 4100 4204
intro 4205
dne 4206
gen 4207
intro 4208
gen 4209
mp 3176 3316 4210
mp 2042 3113 4211
intro 4212
imp 1765 89
= 112 17
imp 4215 89
= 17 112
imp 4217 89
= 112 1
imp 4219 89
= 336 5
imp 4221 89
all 4222
imp 4223 89
imp 4220 4224
imp 853 4225
spec 210 17 2200
spec 4226 112 4227
= 297 5
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
= 8 234
imp 4234 89
all 4235
imp 4236 89
imp 4233 4237
spec 1316 112 2200
spec 4238 17 4239
mp 4214 4240 2200
mp 1770 4228 4241
= 1 112
refl 17
law 4244
subst 4243 17 112 2200 4245
mp 4215 2200 4246
intro 4247
mp 4218 4242 4248
imp 1648 3590
imp 1614 3603
imp 4251 89
imp 4252 89
imp 1685 4253
imp 4254 89
imp 4255 89
imp 1650 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 785 4270
imp 4271 89
imp 4250 4272
imp 4273 89
imp 1572 1461
imp 1614 1544
imp 4276 89
imp 4277 89
imp 1503 4278
imp 4279 89
imp 4280 89
imp 1579 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 1577 4295
imp 4296 89
imp 4275 4297
imp 4298 89
imp 1460 2900
imp 1503 3675
imp 4301 89
imp 4302 89
imp 1468 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 1466 4317
imp 4318 89
imp 4300 4319
imp 4320 89
+ 335 5
= 4322 234
= 112 0
imp 2378 4324
* 59 337
= 4326 17
imp 4327 89
imp 403 4328
imp 4329 89
imp 4330 89
imp 2410 4331
imp 4332 89
imp 4333 89
imp 2175 4334
imp 4335 89
imp 4336 89
imp 2386 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 2384 4351
imp 4352 89
imp 4325 4353
imp 4354 89
= 2141 296
imp 4356 89
all 4357
imp 4358 89
imp 4359 191
= 297 375
imp 4361 89
all 4362
imp 4363 89
= 3814 327
imp 2175 3842
imp 4366 89
imp 4367 89
imp 4365 4368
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
imp 4379 89
all 4380
imp 4381 89
imp 4364 4382
imp 4383 89
imp 4360 4384
imp 4385 89
= 3490 296
imp 4387 89
all 4388
imp 4389 89
= 113 0
imp 4390 4391
= 297 376
imp 4393 89
all 4394
imp 4395 89
= 3814 1043
+ 337 127
* 59 4398
= 4399 17
imp 4400 89
imp 403 4401
imp 4402 89
imp 4403 89
imp 3839 4404
imp 4405 89
imp 4406 89
imp 3535 4407
imp 4408 89
imp 4409 89
imp 4397 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4396 4424
imp 4425 89
imp 4392 4426
imp 4427 89
imp 4386 4428
imp 4355 4429
imp 4323 4430
+ 296 17
= 4432 375
imp 1101 1461
imp 1184 1544
imp 4435 89
imp 4436 89
imp 1147 4437
imp 4438 89
imp 4439 89
imp 1110 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 1108 4454
imp 4455 89
imp 4434 4456
imp 4457 89
= 1097 376
imp 4459 89
all 4460
imp 4461 89
imp 4462 191
= 2141 337
imp 4464 89
all 4465
imp 4466 89
+ 1043 112
= 4468 253
= 336 3510
imp 4470 89
all 4471
imp 4472 89
+ 3515 127
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 3507 4482
imp 4483 89
imp 4484 89
imp 252 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 1618
imp 4494 89
imp 4495 89
imp 1147 4496
imp 4497 89
imp 4498 89
imp 4469 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4467 4513
imp 4514 89
imp 4463 4515
imp 4516 89
= 3865 376
imp 4518 89
all 4519
imp 4520 89
imp 4521 216
= 2141 338
imp 4523 89
all 4524
imp 4525 89
= 4468 1511
imp 4493 1692
imp 4528 89
imp 4529 89
imp 3910 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4526 4547
imp 4548 89
imp 4522 4549
imp 4550 89
imp 4517 4551
imp 4458 4552
imp 4433 4553
all 4554
+ 376 17
= 4556 337
= 2243 338
imp 4558 89
all 4559
imp 4560 89
imp 4561 191
= 1097 298
imp 4563 89
all 4564
imp 4565 89
+ 1511 112
= 4567 1035
= 336 3885
imp 4569 89
all 4570
imp 4571 89
+ 3890 127
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 3882 4581
imp 4582 89
imp 4583 89
imp 252 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 1618
imp 4593 89
imp 4594 89
imp 2291 4595
imp 4596 89
imp 4597 89
imp 4568 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4566 4612
imp 4613 89
imp 4562 4614
imp 4615 89
= 4001 338
imp 4617 89
all 4618
imp 4619 89
imp 4620 216
= 1097 299
imp 4622 89
all 4623
imp 4624 89
= 4567 1476
imp 4592 1692
imp 4627 89
imp 4628 89
imp 4046 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4625 4646
imp 4647 89
imp 4621 4648
imp 4649 89
imp 4616 4650
imp 2956 4651
imp 4557 4652
all 4653
all 4654
= 1455 298
imp 2748 1461
imp 2487 1547
imp 4658 89
imp 4659 89
imp 2754 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 2753 4674
imp 4675 89
imp 4657 4676
imp 4677 89
= 2439 335
imp 4679 89
all 4680
imp 4681 89
imp 4682 191
= 336 327
imp 4684 89
all 4685
imp 4686 89
= 1578 1156
imp 2487 1621
imp 4689 89
imp 4690 89
imp 4688 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4687 4705
imp 4706 89
imp 4683 4707
imp 4708 89
+ 1921 1
= 4710 335
imp 4711 89
all 4712
imp 4713 89
imp 4714 216
= 336 1043
imp 4716 89
all 4717
imp 4718 89
= 1578 1157
= 169 2685
imp 4721 89
all 4722
imp 4723 89
imp 4724 292
all 4725
all 4726
s 2460
* 4728 5
s 4729
= 297 4730
imp 4731 89
all 4732
imp 4733 89
* 1 4730
+ 4735 234
= 17 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4734 4741
imp 4742 89
imp 4743 89
imp 4727 4744
imp 4745 89
imp 4746 89
imp 252 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 1695
imp 4756 89
imp 4757 89
imp 4720 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4719 4772
imp 4773 89
imp 4715 4774
imp 4775 89
imp 4709 4776
imp 4678 4777
imp 4656 4778
all 4779
all 4780
all 4781
spec 1723 127 2200
spec 4782 112 4783
spec 4655 1 4784
spec 4555 17 4785
spec 4431 5 4786
mp 1908 4787 2200
mp 4321 4788 2200
mp 4299 4789 2200
mp 4274 2200 4790
intro 4791
gen 4792
mp 1910 4249 4793
intro 4794
dne 4795
mp 2031 2200 4796
intro 4797
imp 1648 191
imp 1685 1621
imp 4800 89
imp 4801 89
imp 1650 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 785 4816
imp 4817 89
imp 4799 4818
imp 4819 89
= 1 18
= 13 51
= 374 112
imp 4823 89
all 4824
imp 4825 89
imp 4826 1231
= 113 112
imp 4828 89
all 4829
imp 4830 89
= 1771 375
imp 1820 1288
imp 4833 89
imp 4834 89
imp 1070 4835
imp 4836 89
imp 4837 89
imp 4832 4838
imp 4839 89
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
imp 4831 4852
imp 4853 89
imp 4827 4854
imp 4855 89
imp 4826 1461
imp 1070 1823
imp 4858 89
imp 4859 89
imp 4832 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4831 4874
imp 4875 89
imp 4857 4876
imp 4877 89
= 336 127
imp 4879 89
all 4880
imp 4881 89
imp 4882 2900
= 128 127
imp 4884 89
all 4885
imp 4886 89
= 1467 337
imp 1796 3675
imp 4889 89
imp 4890 89
imp 4888 4891
imp 4892 89
imp 4893 89
all 4894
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
imp 4887 4905
imp 4906 89
imp 4883 4907
imp 4908 89
imp 4882 191
imp 1796 2108
imp 4911 89
imp 4912 89
imp 4888 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4887 4927
imp 4928 89
imp 4910 4929
imp 4930 89
imp 4931 2861
imp 4909 4932
= 297 234
imp 4934 89
all 4935
imp 4936 89
imp 4937 1461
= 2380 234
imp 4939 89
all 4940
imp 4941 89
= 2385 298
imp 1503 3783
imp 4944 89
imp 4945 89
imp 4943 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4942 4960
imp 4961 89
imp 4938 4962
imp 4963 89
imp 4937 191
imp 1503 2413
imp 4966 89
imp 4967 89
imp 4943 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4942 4982
imp 4983 89
imp 4965 4984
imp 4985 89
imp 4986 104
imp 4964 4987
all 4988
= 2141 112
imp 4990 89
all 4991
imp 4992 89
imp 4993 1461
= 113 375
imp 4995 89
all 4996
imp 4997 89
= 1771 327
imp 2175 1823
imp 5000 89
imp 5001 89
imp 4999 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4998 5016
imp 5017 89
imp 4994 5018
imp 5019 89
imp 4993 191
imp 2175 1848
imp 5022 89
imp 5023 89
imp 4999 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 4998 5038
imp 5039 89
imp 5021 5040
imp 5041 89
imp 5042 104
imp 5020 5043
all 5044
all 5045
spec 1874 17 2200
spec 5046 17 5047
spec 4989 5 5048
spec 4933 51 5049
= 7 127
imp 5051 89
all 5052
imp 5053 89
imp 5054 2900
= 1467 127
imp 1258 3675
imp 5057 89
imp 5058 89
imp 5056 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 853 5073
imp 5074 89
imp 5055 5075
imp 5076 89
subst 5077 112 17 2200 2200
mp 4878 5050 5078
spec 1901 17 2200
mp 4856 5079 5080
subst 2205 5 51 5081 2791
= 456 51
imp 1642 191
imp 1572 5084
imp 2196 191
imp 2145 5086
all 5087
spec 1760 112 2200
spec 5088 168 5089
spec 5085 1 5090
= 7 335
imp 5092 89
all 5093
imp 5094 89
subst 3628 112 17 2200 3630
spec 92 168 2200
subst 5095 17 112 5096 5097
mp 1906 5091 5098
mp 1972 5099 2200
subst 2899 1 0 5100 3051
add0 51
law 5102
subst 5083 0 1 5101 5103
subst 4822 51 5 5082 5104
refl 8
law 5106
subst 4821 8 51 5105 5107
imp 5095 1231
= 1578 127
imp 1614 1288
imp 5111 89
imp 5112 89
imp 1258 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 4224 5130
imp 5131 89
imp 5109 5132
imp 5133 89
= 373 193
refl 168
law 5136
subst 5135 17 112 5096 5137
spec 1901 168 2200
subst 5134 168 373 5138 5139
subst 4820 51 8 5108 5140
mp 2031 2200 5141
intro 5142
mp 4216 4798 5143
intro 5144
dne 5145
mp 2031 2200 5146
intro 5147
= 13 0
imp 2129 191
imp 1460 5150
spec 5088 17 5089
spec 5151 5 5152
mp 1765 5153 2200
mp 1844 5154 2200
subst 2205 5 0 5155 2791
= 2 0
= 113 373
imp 5158 89
all 5159
imp 5160 89
imp 853 4232
imp 1460 5162
= 2141 5
imp 5164 89
all 5165
imp 5166 89
imp 108 5167
imp 2145 5168
all 5169
spec 125 373 2200
spec 5170 17 5171
spec 5163 168 5172
mp 1765 5173 2200
spec 102 17 2200
mp 5161 5174 5175
mp 1906 5091 5176
mp 1972 5177 2200
subst 2899 1 0 5178 3051
add0 0
law 5180
subst 5157 0 1 5179 5181
subst 5149 0 5 5156 5182
subst 4821 8 0 5183 5107
= 1644 5
imp 5185 89
all 5186
imp 5187 89
imp 5188 231
= 8 296
imp 5190 89
all 5191
imp 5192 89
= 233 299
imp 1685 412
imp 5195 89
imp 5196 89
imp 5194 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5193 5211
imp 5212 89
imp 5189 5213
imp 5214 89
imp 5188 5215
spec 435 373 2200
spec 5216 168 5217
= 1644 6
imp 5219 89
all 5220
imp 5221 89
imp 4232 5222
spec 175 373 2200
spec 5223 17 5224
mp 1765 5225 2200
mp 1977 5218 5226
subst 4820 0 8 5184 5227
mp 2031 2200 5228
intro 5229
mp 4214 5148 5230
intro 5231
dne 5232
intro 5233
intro 5234
gen 5235
gen 5236
gen 5237
gen 5238
mp 2037 4213 5239
intro 5240
spec 1031 1 2200
= 169 17
imp 5243 89
all 5244
imp 5245 89
imp 5246 1231
= 25 17
imp 5248 89
all 5249
imp 5250 89
= 1033 234
imp 1094 1288
imp 5253 89
imp 5254 89
imp 326 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5251 5272
imp 5273 89
imp 5247 5274
imp 5275 89
* 52 51
= 5277 1
+ 5 0
= 5279 5
+ 17 0
= 5281 17
= 1283 5
imp 5283 4856
imp 1341 5284
imp 1437 5285
imp 1437 5286
imp 5282 5287
+ 112 0
= 5289 112
imp 4882 1231
imp 1538 1288
imp 5292 89
imp 5293 89
imp 1796 5294
imp 5295 89
imp 5296 89
imp 4888 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 4887 5311
imp 5312 89
imp 5291 5313
imp 5314 89
imp 1284 5315
imp 1341 5316
imp 2104 5317
imp 2229 5318
imp 5290 5319
all 5320
+ 127 0
= 5322 127
imp 4937 1231
imp 2410 1288
imp 5325 89
imp 5326 89
imp 1503 5327
imp 5328 89
imp 5329 89
imp 4943 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 4942 5344
imp 5345 89
imp 5324 5346
imp 5347 89
imp 1284 5348
imp 1341 5349
imp 365 5350
imp 1258 5351
imp 5323 5352
all 5353
all 5354
= 2141 375
imp 5356 89
all 5357
imp 5358 89
imp 5359 1231
= 1104 375
imp 5361 89
all 5362
imp 5363 89
= 1109 327
imp 1184 1288
imp 5366 89
imp 5367 89
imp 2175 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5364 5385
imp 5386 89
imp 5360 5387
imp 5388 89
imp 1284 5389
imp 403 5390
imp 1094 5391
imp 326 5392
imp 5252 5393
all 5394
all 5395
all 5396
= 1097 337
imp 5398 89
all 5399
imp 5400 89
imp 5401 1102
= 2249 337
imp 5403 89
all 5404
imp 5405 89
= 2254 253
imp 2315 1190
imp 5408 89
imp 5409 89
imp 1147 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5406 5427
imp 5428 89
imp 5402 5429
imp 5430 89
imp 1096 5431
imp 403 5432
imp 1820 5433
imp 1070 5434
imp 4832 5435
all 5436
all 5437
all 5438
all 5439
= 2243 375
imp 5441 89
all 5442
imp 5443 89
imp 5444 1102
= 1104 298
imp 5446 89
all 5447
imp 5448 89
= 1109 1035
imp 2291 1193
imp 5451 89
imp 5452 89
imp 5450 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5449 5467
imp 5468 89
imp 5445 5469
imp 5470 89
imp 1096 5471
imp 403 5472
imp 1094 5473
imp 1796 5474
imp 3362 5475
all 5476
all 5477
all 5478
all 5479
all 5480
spec 1225 5 2200
spec 5481 5 5482
spec 5440 51 5483
spec 5397 0 5484
spec 5355 1 5485
spec 5321 1 5486
spec 5288 51 5487
add0 5
law 5489
mp 5280 5488 5490
mp 987 5491 2200
mp 987 5492 2200
mp 455 5493 2200
* 5 51
* 5495 51
= 5496 1
spec 53 1 2200
= 5496 52
refl 5277
law 5500
subst 5499 52 1 5498 5501
subst 5497 52 1 5498 5502
mp 5278 5494 5503
mp 5276 2200 5504
intro 5505
gen 5506
mp 1030 5242 5507
intro 5508
dne 5509
gen 5510
mp 1902 5241 5511
intro 5512
= 374 301
imp 5514 89
all 5515
imp 5516 89
+ 306 112
= 17 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 89
imp 295 5526
imp 5527 89
imp 5528 89
imp 252 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
spec 1031 127 2200
= 127 112
imp 403 89
all 5542
spec 1031 17 2200
= 234 127
= 69 193
imp 5546 89
all 5547
= 59 0
imp 5549 89
spec 198 59 2200
= 0 59
imp 469 3264
spec 189 0 2200
spec 5553 59 5554
= 456 148
imp 5556 89
all 5557
imp 5558 89
imp 469 5559
imp 716 5560
spec 476 5 2200
spec 5561 1 5562
imp 2887 469
spec 1726 375 2200
spec 5564 5 5565
mp 1820 5566 2200
mp 465 5563 5567
= 374 340
imp 5569 89
all 5570
imp 5571 89
+ 345 112
= 17 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
imp 334 5581
imp 5582 89
imp 5583 89
imp 252 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 469
spec 1726 112 2200
spec 5593 1 5594
mp 403 5595 2200
mp 469 5568 5596
mp 473 5555 5597
= 1 69
refl 59
law 5600
subst 5599 59 0 2200 5601
mp 5552 5598 5602
intro 5603
mp 5550 5551 5604
= 375 234
* 375 193
* 234 193
= 5607 5608
* 337 193
= 5610 5607
= 337 375
imp 5611 5612
* 298 193
= 5614 221
= 298 5
imp 5615 5616
all 5617
spec 229 375 2200
spec 5618 234 5619
spec 5613 1 5620
* 337 1
* 375 1
= 5622 5623
* 337 572
= 5625 1
* 69 375
* 234 69
* 572 337
= 5629 1
= 127 1
* 69 234
* 572 375
= 5633 1
* 17 234
* 5 5635
* 375 572
= 1 5637
= 5637 1
* 5 17
* 234 5640
* 17 112
* 375 5642
= 5643 1
* 234 17
* 5 5645
* 375 112
* 17 5647
= 5648 70
* 1 375
= 5623 5650
spec 66 234 2200
spec 5651 17 5652
refl 5646
law 5654
subst 5649 5645 5635 5653 5655
* 5 234
* 5657 17
* 17 375
* 5659 1
* 17 5623
= 5660 5661
* 148 1
* 112 59
= 5663 5664
all 5665
spec 86 5 2200
spec 5666 234 5667
spec 5662 17 5668
* 234 5
* 5670 17
* 375 17
* 5672 112
* 1 112
= 5673 5674
spec 5651 5 5652
refl 5671
law 5677
subst 5675 5670 5657 5676 5678
= 1 5673
* 5672 1
* 375 70
= 5681 5682
* 337 5
* 5684 1
* 337 59
= 5685 5686
all 5687
spec 86 234 2200
spec 5688 5 5689
spec 5683 17 5690
subst 5680 5671 5641 5691 5678
subst 5644 5671 5658 5679 5692
subst 5644 5658 5646 5669 5693
subst 5644 5646 5636 5656 5694
= 5637 5623
= 478 5674
spec 66 17 2200
spec 5697 5 5698
refl 5628
law 5700
subst 5696 69 5640 5699 5701
subst 5639 5641 5636 5695 5702
subst 5638 5628 5636 5703 5701
* 5640 234
* 5642 1
* 17 478
= 5706 5707
spec 5666 17 5667
spec 5708 234 5709
= 5633 5650
refl 5632
law 5712
subst 5711 69 5640 5699 5713
subst 5634 5705 5636 5710 5714
subst 5634 5636 5628 5704 5715
= 1 5633
= 2141 1478
imp 5718 89
all 5719
imp 5720 89
+ 1483 375
= 17 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 89
imp 1475 5730
imp 5731 89
imp 5732 89
imp 252 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
= 4398 298
= 234 0
imp 2443 5743
* 59 327
= 5745 17
imp 5746 89
imp 403 5747
imp 5748 89
imp 5749 89
imp 2511 5750
imp 5751 89
imp 5752 89
imp 2487 5753
imp 5754 89
imp 5755 89
imp 2451 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 2449 5770
imp 5771 89
imp 5744 5772
imp 5773 89
= 375 0
imp 2557 5775
* 59 253
= 5777 17
imp 5778 89
imp 403 5779
imp 5780 89
imp 5781 89
imp 2625 5782
imp 5783 89
imp 5784 89
imp 2601 5785
imp 5786 89
imp 5787 89
imp 2565 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 2563 5802
imp 5803 89
imp 5776 5804
imp 5805 89
+ 298 234
= 5807 327
= 1097 1159
imp 5809 89
all 5810
imp 5811 89
+ 1164 337
= 17 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5812 5818
imp 5819 89
imp 5820 89
imp 1155 5821
imp 5822 89
imp 5823 89
imp 252 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
* 478 375
= 5833 127
imp 5537 5834
imp 5741 5835
imp 5832 5836
imp 5808 5837
imp 5806 5838
= 2666 253
imp 5840 89
all 5841
imp 5842 89
= 337 0
imp 5843 5844
+ 253 1
= 5846 1035
imp 5847 89
all 5848
imp 5849 89
+ 1119 112
= 5851 1148
= 336 2576
imp 5853 89
all 5854
imp 5855 89
+ 2581 127
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5856 5862
imp 5863 89
imp 5864 89
imp 2573 5865
imp 5866 89
imp 5867 89
imp 252 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
* 59 1035
= 5877 17
imp 5878 89
imp 403 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 2712 5885
imp 5886 89
imp 5887 89
imp 5852 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5850 5902
imp 5903 89
imp 5845 5904
imp 5905 89
+ 327 375
= 5907 253
= 2243 1122
imp 5909 89
all 5910
imp 5911 89
+ 1127 298
= 17 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5912 5918
imp 5919 89
imp 5920 89
imp 1118 5921
imp 5922 89
imp 5923 89
imp 252 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
= 4326 234
imp 2860 5933
imp 1184 5934
imp 5932 5935
imp 5908 5936
imp 5906 5937
all 5938
+ 1157 1
= 5940 1035
imp 5941 89
all 5942
imp 5943 89
= 298 0
imp 5944 5945
+ 1035 1
= 5947 1156
imp 5948 89
all 5949
imp 5950 89
+ 1148 112
= 5952 1111
v n20
= 169 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 292
all 5959
all 5960
s 2566
* 5962 5
s 5963
= 297 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 234
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 5961 5978
imp 5979 89
imp 5980 89
imp 252 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
= 336 2687
imp 5990 89
all 5991
imp 5992 89
+ 2692 127
= 17 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 6001 89
imp 2684 6002
imp 6003 89
imp 6004 89
imp 252 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
* 59 1156
= 6014 17
imp 6015 89
imp 403 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 89
imp 5989 6022
imp 6023 89
imp 6024 89
imp 5953 6025
imp 6026 89
imp 6027 89
all 6028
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
imp 5951 6039
imp 6040 89
imp 5946 6041
imp 6042 89
+ 253 337
= 6044 1035
imp 2887 1186
imp 2315 6046
imp 2291 6047
imp 6045 6048
imp 6043 6049
all 6050
all 6051
+ 1120 1
= 6053 1156
imp 6054 89
all 6055
imp 6056 89
= 327 0
imp 6057 6058
+ 1156 1
= 6060 1119
imp 6061 89
all 6062
imp 6063 89
+ 1111 112
= 6065 2256
v n21
= 169 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 292
all 6072
all 6073
s 2677
* 6075 5
s 6076
= 297 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 234
= 17 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
imp 6090 89
imp 6074 6091
imp 6092 89
imp 6093 89
imp 252 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
= 336 5964
imp 6103 89
all 6104
imp 6105 89
+ 5969 127
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 6114 89
imp 5961 6115
imp 6116 89
imp 6117 89
imp 252 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
* 59 1119
= 6127 17
imp 6128 89
imp 403 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 6134 89
imp 6102 6135
imp 6136 89
imp 6137 89
imp 6066 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6064 6152
imp 6153 89
imp 6059 6154
imp 6155 89
imp 403 5746
imp 2511 6157
imp 2487 6158
imp 2451 6159
imp 6156 6160
all 6161
all 6162
all 6163
+ 2264 1
= 6165 1119
imp 6166 89
all 6167
imp 6168 89
imp 6169 1102
+ 1119 1
= 6171 1148
imp 6172 89
all 6173
imp 6174 89
+ 2256 112
= 6176 2452
v n22
= 169 6178
imp 6179 89
all 6180
imp 6181 89
imp 6182 292
all 6183
all 6184
s 5954
* 6186 5
s 6187
= 297 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 234
= 17 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
imp 6201 89
imp 6185 6202
imp 6203 89
imp 6204 89
imp 252 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
= 336 6077
imp 6214 89
all 6215
imp 6216 89
+ 6082 127
= 17 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
imp 6225 89
imp 6074 6226
imp 6227 89
imp 6228 89
imp 252 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 1190
imp 6238 89
imp 6239 89
imp 6213 6240
imp 6241 89
imp 6242 89
imp 6177 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6175 6257
imp 6258 89
imp 6170 6259
imp 6260 89
imp 2625 1443
imp 2601 6262
imp 2565 6263
imp 6261 6264
all 6265
all 6266
all 6267
all 6268
+ 2460 1
= 6270 375
imp 6271 89
all 6272
imp 6273 89
imp 6274 1102
= 1104 1111
imp 6276 89
all 6277
imp 6278 89
= 1109 2566
v n23
= 169 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 292
all 6286
all 6287
s 6067
* 6289 5
s 6290
= 297 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 234
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
imp 6304 89
imp 6288 6305
imp 6306 89
imp 6307 89
imp 252 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 1193
imp 6317 89
imp 6318 89
imp 6280 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6279 6333
imp 6334 89
imp 6275 6335
imp 6336 89
= 1033 1148
imp 2712 1444
imp 6338 6339
imp 6337 6340
all 6341
all 6342
all 6343
all 6344
all 6345
spec 1453 298 2200
spec 6346 337 6347
spec 6269 234 6348
spec 6164 127 6349
spec 6052 112 6350
spec 5939 17 6351
spec 5839 5 6352
mp 5774 6353 2200
mp 5742 6354 2200
mp 5741 6355 2200
mp 1796 6356 2200
mp 365 6357 2200
subst 5717 5632 112 6358 5713
subst 5631 5632 5628 5716 6359
imp 2443 5775
imp 2511 5782
imp 6362 89
imp 6363 89
imp 2487 6364
imp 6365 89
imp 6366 89
imp 2451 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 2449 6381
imp 6382 89
imp 6361 6383
imp 6384 89
imp 2557 5844
imp 2625 5882
imp 6387 89
imp 6388 89
imp 2601 6389
imp 6390 89
imp 6391 89
imp 2565 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 2563 6406
imp 6407 89
imp 6386 6408
imp 6409 89
* 478 337
= 6411 127
imp 5537 6412
imp 5741 6413
imp 5832 6414
imp 5808 6415
imp 6410 6416
imp 5843 5945
imp 5876 6019
imp 6419 89
imp 6420 89
imp 2712 6421
imp 6422 89
imp 6423 89
imp 5852 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 5850 6438
imp 6439 89
imp 6418 6440
imp 6441 89
= 1185 234
imp 2860 6443
imp 1184 6444
imp 5932 6445
imp 5908 6446
imp 6442 6447
all 6448
imp 5944 6058
imp 6013 6132
imp 6451 89
imp 6452 89
imp 5989 6453
imp 6454 89
imp 6455 89
imp 5953 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 5951 6470
imp 6471 89
imp 6450 6472
imp 6473 89
imp 2887 5746
imp 2315 6475
imp 2291 6476
imp 6045 6477
imp 6474 6478
all 6479
all 6480
= 253 0
imp 6057 6482
* 59 1148
= 6484 17
imp 6485 89
imp 403 6486
imp 6487 89
imp 6488 89
imp 6126 6489
imp 6490 89
imp 6491 89
imp 6102 6492
imp 6493 89
imp 6494 89
imp 6066 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6064 6509
imp 6510 89
imp 6483 6511
imp 6512 89
imp 403 5778
imp 2511 6514
imp 2487 6515
imp 2451 6516
imp 6513 6517
all 6518
all 6519
all 6520
spec 6269 375 6348
spec 6521 127 6522
spec 6481 112 6523
spec 6449 17 6524
spec 6417 5 6525
mp 6385 6526 2200
mp 5742 6527 2200
mp 5741 6528 2200
mp 1796 6529 2200
mp 365 6530 2200
subst 5630 112 5628 6360 6531
* 5 5659
= 1 5629
* 5640 375
spec 5708 375 5709
* 1 337
= 5629 6537
refl 5627
law 6539
subst 6538 69 5640 5699 6540
subst 5630 6535 6533 6536 6541
subst 6534 5627 6533 6542 6540
* 375 5640
* 337 5642
= 6545 1
* 5 5672
* 337 112
* 17 6548
= 6549 70
= 5622 6537
spec 66 375 2200
spec 6551 17 6552
refl 6547
law 6554
subst 6550 5672 5659 6553 6555
* 5 375
* 6557 17
* 17 337
* 6559 1
* 17 5622
= 6560 6561
spec 5666 375 5667
spec 6562 17 6563
* 375 5
* 6565 17
* 337 17
* 6567 112
= 6568 5674
spec 6551 5 6552
refl 6566
law 6571
subst 6569 6565 6557 6570 6572
= 1 6568
* 6567 1
* 337 70
= 6575 6576
* 298 5
* 6578 1
* 298 59
= 6579 6580
all 6581
spec 86 375 2200
spec 6582 5 6583
spec 6577 17 6584
subst 6574 6566 6544 6585 6572
subst 6546 6566 6558 6573 6586
subst 6546 6558 6547 6564 6587
subst 6546 6547 6533 6556 6588
= 5625 5622
* 375 69
refl 6591
law 6592
subst 6590 69 5640 5699 6593
subst 5626 6544 6533 6589 6594
subst 5626 6533 5627 6543 6595
subst 5626 5627 5628 6532 6596
subst 5624 69 193 2200 6597
mp 5609 5621 6598
mp 5606 2200 6599
intro 6600
gen 6601
mp 5548 5605 6602
intro 6603
dne 6604
mp 5545 2200 6605
intro 6606
gen 6607
mp 5543 5544 6608
intro 6609
dne 6610
mp 5541 2200 6611
intro 6612
gen 6613
mp 5539 5540 6614
intro 6615
dne 6616
mp 4215 2200 6617
intro 6618
gen 6619
mp 5539 5540 6620
intro 6621
dne 6622
mp 37 2200 6623
intro 6624
gen 6625
mp 1769 4241 6626
intro 6627
dne 6628
mp 104 2200 6629
intro 6630
spec 5151 1 5152
mp 1765 6632 2200
mp 1869 6633 2200
subst 2899 1 0 6634 3051
subst 2861 0 1 6635 5155
mp 104 2200 6636
intro 6637
mp 4214 6631 6638
intro 6639
dne 6640
intro 6641
intro 6642
gen 6643
gen 6644
gen 6645
gen 6646
mp 1875 5513 6647
intro 6648
mp 1732 2200 2200
intro 6650
intro 6651
mp 1755 2200 6652
intro 6653
dne 6654
mp 1731 6655 2200
intro 6656
intro 6657
gen 6658
gen 6659
gen 6660
mp 1761 6649 6661
intro 6662
imp 1368 469
all 6664
imp 1726 6665
all 6666
imp 1341 469
all 6668
ind 1726
spec 1343 1 2200
mp 1341 6671 2200
subst 2899 1 51 6672 3051
spec 460 0 2200
subst 469 51 1 6673 6674
intro 6675
gen 6676
mp 6669 6670 6677
= 169 338
imp 6679 89
all 6680
imp 6681 89
imp 6682 292
all 6683
all 6684
* 1643 5
s 6686
= 374 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 112
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
imp 6700 89
imp 6685 6701
imp 6702 89
imp 6703 89
imp 252 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
= 5 527
imp 6713 89
imp 403 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6712 6719
spec 1412 5 2200
spec 6720 1 6721
mp 1368 6722 2200
subst 2205 5 1403 2200 2791
= 456 373
imp 6725 89
all 6726
imp 6727 89
= 456 335
imp 6729 89
all 6730
imp 6731 89
= 456 786
imp 6733 89
all 6734
imp 6735 89
imp 469 6736
imp 6732 6737
spec 476 168 2200
spec 6738 1 6739
spec 460 17 2200
mp 6728 6740 6741
imp 403 469
spec 6743 1 2200
mp 1402 6744 2200
mp 469 6742 6745
subst 469 1403 5 6724 6746
intro 6747
mp 1404 2200 2200
intro 6749
intro 6750
mp 1406 2200 6751
intro 6752
dne 6753
mp 1404 6748 6754
intro 6755
mp 1402 2200 2200
intro 6757
intro 6758
mp 1406 2200 6759
intro 6760
dne 6761
mp 1402 6756 6762
intro 6763
mp 1407 6764 2200
mp 465 2200 6765
intro 6766
gen 6767
mp 1409 6723 6768
intro 6769
dne 6770
intro 6771
gen 6772
intro 6773
gen 6774
mp 6667 6678 6775
mp 1727 6663 6776
intro 6777
imp 4390 3590
imp 3839 3603
imp 6780 89
imp 6781 89
imp 3535 6782
imp 6783 89
imp 6784 89
imp 4397 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 4396 6799
imp 6800 89
imp 6779 6801
imp 6802 89
+ 112 17
= 6804 0
imp 4521 6805
+ 337 375
* 59 6807
= 6808 17
imp 6809 89
imp 403 6810
imp 6811 89
imp 6812 89
imp 4493 6813
imp 6814 89
imp 6815 89
imp 3910 6816
imp 6817 89
imp 6818 89
imp 4527 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 4526 6833
imp 6834 89
imp 6806 6835
imp 6836 89
imp 4620 3237
+ 298 337
* 59 6839
= 6840 17
imp 6841 89
imp 403 6842
imp 6843 89
imp 6844 89
imp 4592 6845
imp 6846 89
imp 6847 89
imp 4046 6848
imp 6849 89
imp 6850 89
imp 4626 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 4625 6865
imp 6866 89
imp 6838 6867
imp 6868 89
* 296 1
* 377 6870
* 6871 233
* 338 17
= 6872 6873
* 299 112
s 6875
+ 6876 1
= 6877 4120
imp 6878 89
all 6879
imp 6880 89
+ 4125 6875
= 17 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 89
imp 4118 6890
imp 6891 89
imp 6892 89
imp 252 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
* 1043 127
s 6902
+ 6903 1
= 6904 1923
imp 6905 89
all 6906
imp 6907 89
+ 1928 6902
= 17 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6916 89
imp 1920 6917
imp 6918 89
imp 6919 89
imp 252 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
* 1511 234
s 6929
+ 6930 1
= 6931 1589
imp 6932 89
all 6933
imp 6934 89
+ 1594 6929
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6935 6941
imp 6942 89
imp 6943 89
imp 1586 6944
imp 6945 89
imp 6946 89
imp 252 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
+ 376 296
= 6956 338
+ 338 376
= 6958 299
* 1476 375
s 6960
+ 6961 1
= 6962 1660
imp 6963 89
all 6964
imp 6965 89
+ 1665 6960
= 17 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6966 6972
imp 6973 89
imp 6974 89
imp 1657 6975
imp 6976 89
imp 6977 89
imp 252 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
= 374 1923
imp 6987 89
all 6988
imp 6989 89
+ 1928 112
= 17 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6990 6996
imp 6997 89
imp 6998 89
imp 1920 6999
imp 7000 89
imp 7001 89
imp 252 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
* 6873 1
* 7011 1686
= 7012 6875
= 4710 299
imp 7014 89
all 7015
imp 7016 89
= 1686 0
imp 7017 7018
= 2243 1043
imp 7020 89
all 7021
imp 7022 89
+ 1476 112
= 7024 1157
= 336 4021
imp 7026 89
all 7027
imp 7028 89
+ 4026 127
= 17 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7029 7035
imp 7036 89
imp 7037 89
imp 4018 7038
imp 7039 89
imp 7040 89
imp 252 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
+ 327 298
* 59 7050
= 7051 17
imp 7052 89
imp 403 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7058 89
imp 4755 7059
imp 7060 89
imp 7061 89
imp 7025 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7023 7076
imp 7077 89
imp 7019 7078
imp 7079 89
imp 7013 7080
imp 7010 7081
imp 6955 7082
imp 6986 7083
imp 6959 7084
+ 299 338
= 7086 1043
* 1157 337
s 7088
+ 7089 1
= 7090 3510
imp 7091 89
all 7092
imp 7093 89
+ 3515 7088
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 89
imp 3507 7103
imp 7104 89
imp 7105 89
imp 252 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
= 374 1589
imp 7115 89
all 7116
imp 7117 89
+ 1594 112
= 17 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 89
imp 1586 7127
imp 7128 89
imp 7129 89
imp 252 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
= 3598 6902
+ 1587 1
= 7140 1043
imp 7141 89
all 7142
imp 7143 89
= 3597 0
imp 7144 7145
= 2439 1511
imp 7147 89
all 7148
imp 7149 89
+ 1157 112
= 7151 1120
= 169 5962
imp 7153 89
all 7154
imp 7155 89
imp 7156 292
all 7157
all 7158
s 2574
* 7160 5
s 7161
= 297 7162
imp 7163 89
all 7164
imp 7165 89
* 1 7162
+ 7167 234
= 17 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7166 7173
imp 7174 89
imp 7175 89
imp 7159 7176
imp 7177 89
imp 7178 89
imp 252 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
= 336 4730
imp 7188 89
all 7189
imp 7190 89
+ 4735 127
= 17 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7191 7197
imp 7198 89
imp 7199 89
imp 4727 7200
imp 7201 89
imp 7202 89
imp 252 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
+ 253 327
* 59 7212
= 7213 17
imp 7214 89
imp 403 7215
imp 7216 89
imp 7217 89
imp 7211 7218
imp 7219 89
imp 7220 89
imp 7187 7221
imp 7222 89
imp 7223 89
imp 7152 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7150 7238
imp 7239 89
imp 7146 7240
imp 7241 89
imp 7139 7242
imp 7138 7243
imp 3839 7244
imp 7114 7245
imp 7087 7246
all 7247
+ 1043 299
= 7249 1511
= 374 1660
imp 7251 89
all 7252
imp 7253 89
+ 1665 112
= 17 7255
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7254 7260
imp 7261 89
imp 7262 89
imp 1657 7263
imp 7264 89
imp 7265 89
imp 252 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
+ 1658 1
= 7275 1511
imp 7276 89
all 7277
imp 7278 89
= 6807 0
imp 7279 7280
= 2553 1476
imp 7282 89
all 7283
imp 7284 89
+ 1120 112
= 7286 2264
= 169 6075
imp 7288 89
all 7289
imp 7290 89
imp 7291 292
all 7292
all 7293
s 2685
* 7295 5
s 7296
= 297 7297
imp 7298 89
all 7299
imp 7300 89
* 1 7297
+ 7302 234
= 17 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
imp 7310 89
imp 7294 7311
imp 7312 89
imp 7313 89
imp 252 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
= 336 7162
imp 7323 89
all 7324
imp 7325 89
+ 7167 127
= 17 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 89
imp 7159 7335
imp 7336 89
imp 7337 89
imp 252 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
+ 1035 253
* 59 7347
= 7348 17
imp 7349 89
imp 403 7350
imp 7351 89
imp 7352 89
imp 7346 7353
imp 7354 89
imp 7355 89
imp 7322 7356
imp 7357 89
imp 7358 89
imp 7287 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7285 7373
imp 7374 89
imp 7281 7375
imp 7376 89
imp 6809 7377
imp 7274 7378
imp 4493 7379
imp 3910 7380
imp 7250 7381
all 7382
all 7383
+ 3508 1
= 7385 1476
imp 7386 89
all 7387
imp 7388 89
= 6839 0
imp 7389 7390
= 2666 1157
imp 7392 89
all 7393
imp 7394 89
+ 2264 112
= 7396 2460
= 169 6186
imp 7398 89
all 7399
imp 7400 89
imp 7401 292
all 7402
all 7403
s 5962
* 7405 5
s 7406
= 297 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 234
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 89
imp 7404 7421
imp 7422 89
imp 7423 89
imp 252 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
= 336 7297
imp 7433 89
all 7434
imp 7435 89
+ 7302 127
= 17 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 7294 7445
imp 7446 89
imp 7447 89
imp 252 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
+ 1156 1035
* 59 7457
= 7458 17
imp 7459 89
imp 403 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
imp 7465 89
imp 7432 7466
imp 7467 89
imp 7468 89
imp 7397 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7395 7483
imp 7484 89
imp 7391 7485
imp 7486 89
imp 6841 7487
imp 403 7488
imp 4592 7489
imp 4046 7490
imp 4626 7491
all 7492
all 7493
all 7494
+ 3883 1
= 7496 1157
imp 7497 89
all 7498
imp 7499 89
imp 7500 1102
= 5940 1120
imp 7502 89
all 7503
imp 7504 89
+ 2460 112
= 7506 2574
= 169 6289
imp 7508 89
all 7509
imp 7510 89
imp 7511 292
all 7512
all 7513
s 6075
* 7515 5
s 7516
= 297 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 234
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
imp 7514 7531
imp 7532 89
imp 7533 89
imp 252 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
= 336 7407
imp 7543 89
all 7544
imp 7545 89
+ 7412 127
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 89
imp 7404 7555
imp 7556 89
imp 7557 89
imp 252 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 1190
imp 7567 89
imp 7568 89
imp 7542 7569
imp 7570 89
imp 7571 89
imp 7507 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7505 7586
imp 7587 89
imp 7501 7588
imp 7589 89
imp 1096 7590
imp 403 7591
imp 7049 7592
imp 4755 7593
imp 7025 7594
all 7595
all 7596
all 7597
all 7598
= 1033 1120
+ 4019 1
= 7601 375
imp 7602 89
all 7603
imp 7604 89
imp 7605 1102
= 1104 2264
imp 7607 89
all 7608
imp 7609 89
= 1109 2685
s 6178
= 169 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 292
all 7617
all 7618
s 6186
* 7620 5
s 7621
= 297 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 234
= 17 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
imp 7635 89
imp 7619 7636
imp 7637 89
imp 7638 89
imp 252 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 1193
imp 7648 89
imp 7649 89
imp 7611 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7610 7664
imp 7665 89
imp 7606 7666
imp 7667 89
imp 1096 7668
imp 403 7669
imp 1094 7670
imp 7187 7671
imp 7600 7672
all 7673
all 7674
all 7675
all 7676
all 7677
spec 1225 338 2200
spec 7678 376 7679
spec 7599 233 7680
spec 7495 296 7681
spec 7384 6873 7682
spec 7248 377 7683
spec 7085 6870 7684
= 6958 1
+ 376 234
s 7687
+ 338 375
s 7689
= 7690 193
refl 7688
law 7692
subst 7691 7687 337 2200 7693
+ 234 375
+ 51 7695
+ 51 7696
= 1 7690
= 7690 1
+ 7696 51
+ 375 337
+ 51 7701
+ 7702 51
= 7703 1
+ 7695 51
+ 51 7705
+ 7701 51
+ 51 7707
= 7708 456
= 7707 1
+ 51 375
+ 234 7711
+ 375 456
+ 51 1104
= 7713 7714
+ 337 8
+ 5 2249
= 7716 7717
all 7718
spec 34 234 2200
spec 7719 51 7720
spec 7715 375 7721
+ 375 51
+ 234 7723
+ 337 51
+ 375 7725
= 7726 1104
+ 1 337
= 2249 7728
spec 15 375 2200
spec 7729 51 7730
refl 7724
law 7732
subst 7727 7723 7711 7731 7733
+ 7701 1
+ 375 2249
= 7735 7736
+ 337 5
+ 7738 1
= 7739 7716
all 7740
spec 23 234 2200
spec 7741 375 7742
spec 7737 51 7743
subst 7710 7724 7712 7734 7744
subst 7710 7712 7696 7722 7745
refl 7706
law 7747
subst 7709 7705 7696 7746 7748
+ 7702 1
+ 51 7735
= 7750 7751
+ 51 5
+ 7753 1
+ 51 8
= 7754 7755
all 7756
spec 23 51 2200
spec 7757 7695 7758
spec 7752 51 7759
subst 7704 7706 7697 7749 7760
s 7696
= 1 7703
+ 7696 0
s 7764
+ 7702 0
s 7766
= 7767 193
add0 7696
law 7769
refl 7765
law 7771
subst 7768 7764 7696 7770 7772
addS 7696 0
law 7774
subst 7704 7765 7762 7773 7775
refl 7700
law 7777
subst 7763 7700 7762 7776 7778
= 7689 1
+ 7711 234
+ 51 337
+ 7782 375
= 7783 1
+ 51 3597
+ 51 6807
= 7786 456
spec 7729 234 7730
refl 7785
law 7789
subst 7787 3597 7695 7788 7790
+ 7782 1
+ 51 2249
= 7792 7793
spec 7757 375 7758
spec 7794 234 7795
subst 7784 7785 7696 7791 7796
+ 1 375
= 7689 7798
= 338 1
= 1 7725
= 7725 1
+ 375 0
s 7803
+ 337 0
s 7805
= 7806 193
add0 375
law 7808
refl 7804
law 7810
subst 7807 7803 375 7809 7811
addS 375 0
law 7813
subst 7802 7804 376 7812 7814
refl 7723
law 7816
subst 7801 7723 376 7815 7817
subst 7800 7723 7711 7731 7818
refl 7687
law 7820
subst 7799 376 7711 7819 7821
subst 7780 7781 7696 7797 7822
subst 7691 7687 7696 7823 7693
subst 7699 7762 7700 7779 7824
subst 7699 7700 7697 7761 7825
subst 7698 7688 7697 7826 7693
+ 51 234
+ 7711 7828
+ 7782 7711
= 7830 1
+ 375 7828
+ 51 7832
+ 337 7711
+ 51 7834
= 7835 456
= 7834 1
+ 337 456
= 7838 7793
+ 298 8
+ 5 2445
= 7840 7841
all 7842
spec 34 375 2200
spec 7843 51 7844
spec 7839 234 7845
subst 7837 7785 7696 7791 7846
refl 7833
law 7848
subst 7836 7832 7696 7847 7849
spec 7794 7828 7795
subst 7831 7833 7697 7850 7851
+ 7711 296
+ 7782 376
= 7854 7792
= 376 1
+ 234 51
= 1104 7798
spec 15 234 2200
spec 7858 51 7859
= 1 7723
= 7723 1
+ 234 0
s 7863
= 7804 193
add0 234
law 7866
refl 7864
law 7868
subst 7865 7863 234 7867 7869
addS 234 0
law 7871
subst 7862 7864 296 7870 7872
refl 7857
law 7874
subst 7861 7857 296 7873 7875
subst 7856 7857 7828 7860 7876
refl 7853
law 7878
subst 7855 296 7828 7877 7879
+ 1 376
= 6958 7881
refl 6956
law 7883
subst 7882 376 7711 7819 7884
subst 7686 7853 7829 7880 7885
subst 7686 7829 7697 7852 7886
subst 7686 7697 7688 7827 7887
subst 7686 7688 338 7694 7888
mp 6957 7685 7889
= 374 1478
imp 7891 89
all 7892
imp 7893 89
+ 1483 112
= 17 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 89
imp 1475 7903
imp 7904 89
imp 7905 89
imp 252 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
* 1476 112
s 7915
+ 7916 1
= 7917 1660
imp 7918 89
all 7919
imp 7920 89
+ 1665 7915
= 17 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7921 7927
imp 7928 89
imp 7929 89
imp 1657 7930
imp 7931 89
imp 7932 89
imp 252 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7914 7941
spec 1027 337 2200
spec 7942 17 7943
mp 1796 7944 2200
mp 6955 7890 7945
* 1511 112
s 7947
+ 7948 1
= 7949 1589
imp 7950 89
all 7951
imp 7952 89
+ 1594 7947
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
imp 1586 7962
imp 7963 89
imp 7964 89
imp 252 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 2887 7973
spec 1027 375 2200
spec 7974 5 7975
mp 1820 7976 2200
mp 6928 7946 7977
* 1043 112
s 7979
+ 7980 1
= 7981 1923
imp 7982 89
all 7983
imp 7984 89
+ 1928 7979
= 17 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
imp 7993 89
imp 1920 7994
imp 7995 89
imp 7996 89
imp 252 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 2860 8005
spec 1027 234 2200
spec 8006 1 8007
mp 5537 8008 2200
mp 6901 7978 8009
* 6873 377
* 8011 1686
= 8012 1
* 5 6870
* 8014 127
* 376 8015
* 377 1
* 8017 112
* 296 8018
+ 8016 8019
* 17 377
* 8021 234
* 338 8022
* 6873 5
* 8024 127
* 376 8025
+ 8023 8026
= 8027 1
* 376 17
* 296 17
+ 8029 8030
* 338 112
* 376 112
+ 8032 8033
* 193 112
= 8034 8035
= 1 298
= 1 7689
subst 8038 7687 337 2200 7821
refl 337
law 8040
subst 8037 337 7687 8039 8041
= 8034 1
+ 5635 5659
+ 17 8044
+ 17 8045
* 7688 17
* 7690 112
= 1 8048
= 8048 1
* 7697 17
+ 51 7702
* 8052 112
= 8053 1
* 51 17
* 7696 17
+ 8055 8056
* 51 112
* 7702 112
+ 8058 8059
= 8060 1
+ 17 8056
+ 112 8059
= 8063 113
= 8059 1
* 7695 17
+ 8055 8066
* 7701 112
+ 8058 8068
= 8069 1
+ 17 8066
+ 112 8068
= 8072 113
= 8068 1
+ 5645 5672
+ 5647 6548
= 8076 1
+ 5635 5672
* 112 375
+ 8079 6548
+ 8079 1
= 8080 8081
refl 8078
law 8083
subst 8082 5672 5659 6553 8084
+ 1 6548
= 8076 8086
refl 8075
law 8088
subst 8087 5645 5635 5653 8089
subst 8077 8078 8044 8085 8090
* 7701 1
+ 5623 5622
= 8092 8093
* 7738 1
+ 5622 59
= 8095 8096
all 8097
spec 80 234 2200
spec 8098 375 8099
spec 8094 17 8100
subst 8074 8075 8044 8091 8101
refl 8071
law 8103
subst 8073 8066 8044 8102 8104
+ 1 8068
= 8069 8106
spec 56 17 2200
refl 8067
law 8109
subst 8107 8055 17 8108 8110
subst 8070 8071 8045 8105 8111
* 7702 1
+ 55 8092
= 8113 8114
* 7753 1
+ 55 59
= 8116 8117
all 8118
spec 80 51 2200
spec 8119 7695 8120
spec 8115 17 8121
subst 8065 8067 8045 8112 8122
refl 8062
law 8124
subst 8064 8056 8045 8123 8125
+ 1 8059
= 8060 8127
refl 8057
law 8129
subst 8128 8055 17 8108 8130
subst 8061 8062 8046 8126 8131
* 8052 1
+ 55 8113
= 8133 8134
spec 8119 7696 8120
spec 8135 17 8136
subst 8054 8057 8046 8132 8137
= 8048 5674
refl 8047
law 8140
subst 8139 7688 7697 7826 8141
subst 8050 8051 8046 8138 8142
subst 8049 8047 8046 8143 8141
+ 17 5659
+ 17 5635
+ 8145 8146
* 112 337
+ 112 8148
+ 112 8079
+ 8149 8150
= 8151 1
+ 5659 8146
+ 17 8153
+ 8148 8150
+ 112 8155
= 8156 113
= 8155 1
+ 5659 5635
+ 17 8159
+ 8148 8079
+ 112 8161
= 8162 113
+ 8148 1
+ 1 8148
= 8164 8165
spec 15 5659 2200
spec 8166 5635 8167
refl 8160
law 8169
subst 8163 8159 8044 8168 8170
+ 8148 113
+ 112 8164
= 8172 8173
* 127 298
+ 8175 8
+ 8175 1
+ 5 8177
= 8176 8178
all 8179
spec 34 5659 2200
spec 8180 17 8181
spec 8174 5635 8182
subst 8158 8160 8045 8171 8183
refl 8154
law 8185
subst 8157 8153 8045 8184 8186
+ 8149 1
= 8188 8173
+ 127 5
+ 8190 1
+ 127 8
= 8191 8192
all 8193
spec 23 17 2200
spec 8194 5659 8195
spec 8189 8146 8196
subst 8152 8154 8046 8187 8197
+ 8145 8030
+ 8149 8033
= 8200 8188
= 8033 1
* 7828 17
* 7711 112
= 8204 1
+ 8055 5645
+ 8058 5647
= 8207 1
+ 17 5645
+ 112 5647
= 8210 113
refl 8209
law 8212
subst 8211 5645 5635 5653 8213
+ 1 5647
= 8207 8215
refl 8206
law 8217
subst 8216 8055 17 8108 8218
subst 8208 8209 8146 8214 8219
* 7711 1
+ 55 5623
= 8221 8222
spec 8119 234 8120
spec 8223 17 8224
subst 8205 8206 8146 8220 8225
= 8033 5674
refl 8030
law 8228
subst 8227 296 7828 7877 8229
subst 8202 8203 8146 8226 8230
refl 8199
law 8232
subst 8201 8030 8146 8231 8233
+ 1 8033
= 8034 8235
= 8032 1
* 7711 17
* 7782 112
= 8239 1
+ 8055 5672
+ 8058 6548
= 8242 1
+ 17 5672
+ 112 6548
= 8245 113
refl 8244
law 8247
subst 8246 5672 5659 6553 8248
= 8242 8086
refl 8241
law 8251
subst 8250 8055 17 8108 8252
subst 8243 8244 8145 8249 8253
* 7782 1
+ 55 5622
= 8255 8256
spec 8119 375 8120
spec 8257 17 8258
subst 8240 8241 8145 8254 8259
= 8032 5674
refl 8029
law 8262
subst 8261 376 7711 7819 8263
subst 8237 8238 8145 8260 8264
refl 8031
law 8266
subst 8236 8029 8145 8265 8267
subst 8043 8199 8147 8234 8268
subst 8043 8147 8046 8198 8269
subst 8043 8046 8047 8144 8270
subst 8036 7687 337 8042 8271
* 338 1
+ 8273 8026
= 8274 8034
= 1 8022
+ 375 296
= 8277 337
imp 2247 1102
imp 2291 5410
imp 8280 89
imp 8281 89
imp 2255 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 2253 8296
imp 8297 89
imp 8279 8298
imp 8299 89
+ 337 376
= 8301 298
* 70 234
= 8303 112
imp 7010 8304
imp 1796 8305
imp 5741 8306
imp 8302 8307
imp 5774 8308
+ 298 338
= 8310 327
= 2902 127
imp 7138 8312
imp 2410 8313
imp 5832 8314
imp 8311 8315
imp 5806 8316
all 8317
+ 327 299
= 8319 253
imp 7274 4327
imp 1184 8321
imp 1147 8322
imp 8320 8323
imp 5906 8324
all 8325
all 8326
imp 403 1186
imp 2315 8328
imp 2291 8329
imp 2255 8330
imp 6043 8331
all 8332
all 8333
all 8334
imp 6057 1102
imp 6126 1190
imp 8337 89
imp 8338 89
imp 6102 8339
imp 8340 89
imp 8341 89
imp 6066 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 6064 8356
imp 8357 89
imp 8336 8358
imp 8359 89
imp 2511 1443
imp 2487 8361
imp 2451 8362
imp 8360 8363
all 8364
all 8365
all 8366
all 8367
= 6165 375
imp 8369 89
all 8370
imp 8371 89
imp 8372 1102
= 1104 1148
imp 8374 89
all 8375
imp 8376 89
= 1109 2452
imp 6213 1193
imp 8379 89
imp 8380 89
imp 8378 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8377 8395
imp 8396 89
imp 8373 8397
imp 8398 89
= 1033 1119
imp 2601 1444
imp 8400 8401
imp 8399 8402
all 8403
all 8404
all 8405
all 8406
all 8407
spec 1453 337 2200
spec 8408 375 8409
spec 8368 127 8410
spec 8335 296 8411
spec 8327 17 8412
spec 8318 5 8413
spec 8309 6870 8414
mp 8300 8415 2200
= 8301 1
subst 8038 7687 7696 7823 7821
= 8301 2249
refl 8277
law 8420
subst 8419 296 7828 7877 8421
subst 8417 7832 7696 7847 8422
subst 8417 7696 7687 8418 8423
subst 8417 7687 337 2200 8424
mp 8278 8416 8425
mp 1796 8426 2200
mp 1820 8427 2200
mp 6901 8428 8009
refl 8015
law 8430
subst 8276 8015 17 8429 8431
* 376 1
+ 8032 8433
= 8434 8034
= 1 8025
= 7687 337
imp 4561 4324
imp 4592 4331
imp 8439 89
imp 8440 89
imp 2291 8441
imp 8442 89
imp 8443 89
imp 4568 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 4566 8458
imp 8459 89
imp 8438 8460
imp 8461 89
= 2439 299
imp 8463 89
all 8464
imp 8465 89
imp 8466 1102
= 2243 327
imp 8468 89
all 8469
imp 8470 89
= 7024 1156
imp 7049 1190
imp 8473 89
imp 8474 89
imp 2487 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8471 8492
imp 8493 89
imp 8467 8494
imp 8495 89
= 7689 298
* 7011 127
= 8498 112
imp 2860 8499
imp 6955 8500
imp 5741 8501
imp 8497 8502
imp 8496 8503
= 2553 1043
imp 8505 89
all 8506
imp 8507 89
imp 8508 5743
= 2439 253
imp 8510 89
all 8511
imp 8512 89
= 7151 1119
imp 7211 5750
imp 8515 89
imp 8516 89
imp 2601 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8513 8534
imp 8535 89
imp 8509 8536
imp 8537 89
+ 299 337
= 8539 327
= 1539 127
imp 2887 8541
imp 3839 8542
imp 5832 8543
imp 8540 8544
imp 8538 8545
all 8546
= 2666 1511
imp 8548 89
all 8549
imp 8550 89
imp 8551 5775
= 2553 1035
imp 8553 89
all 8554
imp 8555 89
= 7286 1148
imp 7346 5782
imp 8558 89
imp 8559 89
imp 2712 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8556 8577
imp 8578 89
imp 8552 8579
imp 8580 89
+ 1043 298
= 8582 253
imp 7914 2903
imp 4493 8584
imp 1147 8585
imp 8583 8586
imp 8581 8587
all 8588
all 8589
= 5940 1476
imp 8591 89
all 8592
imp 8593 89
imp 8594 5844
= 2666 1156
imp 8596 89
all 8597
imp 8598 89
= 7396 1111
imp 7456 5882
imp 8601 89
imp 8602 89
imp 5989 8603
imp 8604 89
imp 8605 89
imp 8600 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8599 8620
imp 8621 89
imp 8595 8622
imp 8623 89
imp 403 4327
imp 4592 8625
imp 2291 8626
imp 4568 8627
imp 8624 8628
all 8629
all 8630
all 8631
= 6053 1157
imp 8633 89
all 8634
imp 8635 89
imp 8636 1102
= 5940 1119
imp 8638 89
all 8639
imp 8640 89
= 7506 2256
imp 6102 7569
imp 8643 89
imp 8644 89
imp 8642 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8641 8659
imp 8660 89
imp 8637 8661
imp 8662 89
imp 7049 1443
imp 2487 8664
imp 8472 8665
imp 8663 8666
all 8667
all 8668
all 8669
all 8670
spec 8408 376 8409
spec 8671 112 8672
spec 8632 234 8673
spec 8590 17 8674
spec 8547 377 8675
spec 8504 1 8676
mp 8462 8677 2200
mp 8437 8678 2200
mp 1796 8679 2200
mp 6928 8680 7977
mp 5537 8681 2200
refl 8018
law 8683
subst 8436 8018 17 8682 8684
subst 8435 17 8018 8685 8267
subst 8275 17 8015 8432 8686
subst 8028 8031 6873 8272 8687
* 5 112
* 1 8689
* 112 234
* 5 8691
* 1 8692
* 234 375
* 112 8694
* 5 8695
* 1 8696
* 5 8079
* 1 8698
* 5 127
* 1 8700
* 127 234
* 5 8702
* 1 8703
* 127 8694
* 5 8705
* 1 8706
* 127 375
* 5 8708
* 1 8709
+ 8707 8710
+ 8704 8711
+ 8701 8712
+ 8699 8713
+ 8697 8714
+ 8693 8715
+ 8690 8716
= 1 8027
+ 8697 8699
+ 8693 8719
+ 8690 8720
+ 8713 8721
* 17 8694
* 5 8723
* 375 337
* 234 8725
* 17 8726
* 5 8727
* 234 337
* 17 8729
* 5 8730
+ 8728 8731
+ 8724 8732
+ 5636 8733
* 17 127
* 5 8735
* 17 8708
* 5 8737
* 127 8725
* 17 8739
* 5 8740
* 127 337
* 17 8742
* 5 8743
+ 8741 8744
+ 8738 8745
+ 8736 8746
+ 8734 8747
= 8748 1
+ 8699 8712
+ 8697 8750
+ 8693 8751
+ 8690 8752
+ 8701 8753
+ 8744 8733
+ 8741 8755
+ 8738 8756
+ 8736 8757
+ 5636 8758
= 8759 1
+ 8701 8752
+ 8690 8761
+ 5636 8757
+ 8736 8763
+ 8736 1
= 8764 8765
= 8763 1
+ 8701 8751
+ 8693 8768
+ 5636 8756
+ 8738 8770
+ 8738 1
= 8771 8772
= 8770 1
+ 8701 8750
+ 8697 8775
+ 5636 8755
+ 8741 8777
+ 8741 1
= 8778 8779
+ 8744 1
+ 5636 8781
+ 5636 1
+ 8744 8783
= 8782 8784
* 17 8079
+ 8786 8
+ 8786 1
+ 5 8788
= 8787 8789
all 8790
spec 34 8701 2200
spec 8791 8699 8792
spec 8785 8712 8793
refl 8776
law 8795
subst 8780 8775 8714 8794 8796
+ 5636 8779
+ 8741 8783
= 8798 8799
spec 8791 8697 8792
spec 8800 8750 8801
subst 8774 8776 8715 8797 8802
refl 8769
law 8804
subst 8773 8768 8715 8803 8805
+ 5636 8772
+ 8738 8783
= 8807 8808
spec 8791 8693 8792
spec 8809 8751 8810
subst 8767 8769 8716 8806 8811
refl 8762
law 8813
subst 8766 8761 8716 8812 8814
+ 5636 8765
+ 8736 8783
= 8816 8817
spec 8791 8690 8792
spec 8818 8752 8819
subst 8760 8762 8717 8815 8820
+ 8712 8721
+ 8701 8822
+ 8733 8747
+ 5636 8824
= 8825 8783
= 8824 1
+ 8699 8711
+ 8697 8828
+ 8693 8829
+ 8690 8830
+ 8704 8831
+ 8744 8732
+ 8741 8833
+ 8738 8834
+ 8736 8835
+ 8724 8836
= 8837 1
+ 8704 8830
+ 8690 8839
+ 8724 8835
+ 8736 8841
= 8842 8765
= 8841 1
+ 8704 8829
+ 8693 8845
+ 8724 8834
+ 8738 8847
= 8848 8772
= 8847 1
+ 8704 8828
+ 8697 8851
+ 8724 8833
+ 8741 8853
= 8854 8779
+ 8724 8781
+ 8724 1
+ 8744 8857
= 8856 8858
* 112 8725
* 17 8860
+ 8861 8
+ 8861 1
+ 5 8863
= 8862 8864
all 8865
spec 34 8704 2200
spec 8866 8699 8867
spec 8859 8711 8868
refl 8852
law 8870
subst 8855 8851 8750 8869 8871
+ 8724 8779
+ 8741 8857
= 8873 8874
spec 8866 8697 8867
spec 8875 8828 8876
subst 8850 8852 8751 8872 8877
refl 8846
law 8879
subst 8849 8845 8751 8878 8880
+ 8724 8772
+ 8738 8857
= 8882 8883
spec 8866 8693 8867
spec 8884 8829 8885
subst 8844 8846 8752 8881 8886
refl 8840
law 8888
subst 8843 8839 8752 8887 8889
+ 8724 8765
+ 8736 8857
= 8891 8892
spec 8866 8690 8867
spec 8893 8830 8894
subst 8838 8840 8753 8890 8895
+ 8711 8721
+ 8704 8897
+ 8732 8747
+ 8724 8899
= 8900 8857
= 8899 1
+ 8699 8710
+ 8697 8903
+ 8693 8904
+ 8690 8905
+ 8707 8906
+ 8744 8731
+ 8741 8908
+ 8738 8909
+ 8736 8910
+ 8728 8911
= 8912 1
+ 8707 8905
+ 8690 8914
+ 8728 8910
+ 8736 8916
= 8917 8765
= 8916 1
+ 8707 8904
+ 8693 8920
+ 8728 8909
+ 8738 8922
= 8923 8772
= 8922 1
+ 8707 8903
+ 8697 8926
+ 8728 8908
+ 8741 8928
= 8929 8779
+ 8728 8781
+ 8728 1
+ 8744 8932
= 8931 8933
* 337 298
* 375 8935
* 112 8936
* 17 8937
+ 8938 8
+ 8938 1
+ 5 8940
= 8939 8941
all 8942
spec 34 8707 2200
spec 8943 8699 8944
spec 8934 8710 8945
refl 8927
law 8947
subst 8930 8926 8828 8946 8948
+ 8728 8779
+ 8741 8932
= 8950 8951
spec 8943 8697 8944
spec 8952 8903 8953
subst 8925 8927 8829 8949 8954
refl 8921
law 8956
subst 8924 8920 8829 8955 8957
+ 8728 8772
+ 8738 8932
= 8959 8960
spec 8943 8693 8944
spec 8961 8904 8962
subst 8919 8921 8830 8958 8963
refl 8915
law 8965
subst 8918 8914 8830 8964 8966
+ 8728 8765
+ 8736 8932
= 8968 8969
spec 8943 8690 8944
spec 8970 8905 8971
subst 8913 8915 8831 8967 8972
+ 8710 8721
+ 8707 8974
+ 8731 8747
+ 8728 8976
= 8977 8932
= 8976 1
+ 8710 8720
+ 8690 8980
+ 8731 8746
+ 8736 8982
= 8983 8765
= 8982 1
+ 8710 8719
+ 8693 8986
+ 8731 8745
+ 8738 8988
= 8989 8772
= 8988 1
+ 8710 8699
+ 8697 8992
+ 8731 8744
+ 8741 8994
= 8995 8779
+ 8731 1
+ 1 8731
= 8997 8998
spec 15 8710 2200
spec 8999 8699 9000
refl 8993
law 9002
subst 8996 8992 8903 9001 9003
+ 8731 8779
+ 8741 8997
= 9005 9006
* 375 298
* 112 9008
* 17 9009
+ 9010 8
+ 9010 1
+ 5 9012
= 9011 9013
all 9014
spec 34 8710 2200
spec 9015 8697 9016
spec 9007 8699 9017
subst 8991 8993 8904 9004 9018
refl 8987
law 9020
subst 8990 8986 8904 9019 9021
+ 8731 8772
+ 8738 8997
= 9023 9024
spec 9015 8693 9016
spec 9025 8719 9026
subst 8985 8987 8905 9022 9027
refl 8981
law 9029
subst 8984 8980 8905 9028 9030
+ 8731 8765
+ 8736 8997
= 9032 9033
spec 9015 8690 9016
spec 9034 8720 9035
subst 8979 8981 8906 9031 9036
refl 8975
law 9038
subst 8978 8974 8906 9037 9039
+ 8732 1
+ 8728 8997
= 9041 9042
+ 8938 5
+ 9044 1
= 9045 8939
all 9046
spec 23 8707 2200
spec 9047 8710 9048
spec 9043 8721 9049
subst 8902 8975 8907 9040 9050
subst 8902 8907 8831 8973 9051
refl 8898
law 9053
subst 8901 8897 8831 9052 9054
+ 8733 1
+ 8724 9041
= 9056 9057
+ 8861 5
+ 9059 1
= 9060 8862
all 9061
spec 23 8704 2200
spec 9062 8711 9063
spec 9058 8721 9064
subst 8827 8898 8832 9055 9065
subst 8827 8832 8753 8896 9066
refl 8823
law 9068
subst 8826 8822 8753 9067 9069
+ 8734 1
+ 5636 9056
= 9071 9072
+ 8786 5
+ 9074 1
= 9075 8787
all 9076
spec 23 8701 2200
spec 9077 8712 9078
spec 9073 8721 9079
subst 8749 8823 8754 9070 9080
subst 8749 8754 8717 8821 9081
+ 8713 8019
+ 8734 8026
= 9084 9071
= 8026 1
+ 8690 8699
* 7828 9087
+ 8736 8744
* 7711 9089
= 9090 1
+ 8693 8697
+ 9087 9092
+ 8738 8741
+ 9089 9094
= 9095 1
+ 8699 9092
+ 8690 9097
+ 8744 9094
+ 8736 9099
= 9100 8765
= 9099 1
+ 8699 8697
+ 8693 9103
+ 8744 8741
+ 8738 9105
= 9106 8772
+ 1 8744
= 8781 9108
spec 15 8699 2200
spec 9109 8697 9110
refl 9104
law 9112
subst 9107 9103 8719 9111 9113
+ 8744 8772
+ 8738 8781
= 9115 9116
* 234 298
* 112 9118
* 17 9119
+ 9120 8
+ 9120 1
+ 5 9122
= 9121 9123
all 9124
spec 34 8699 2200
spec 9125 8693 9126
spec 9117 8697 9127
subst 9102 9104 8720 9114 9128
refl 9098
law 9130
subst 9101 9097 8720 9129 9131
+ 9089 1
+ 8736 8781
= 9133 9134
* 17 8691
+ 9136 5
+ 9137 1
+ 9136 8
= 9138 9139
all 9140
spec 23 8690 2200
spec 9141 8699 9142
spec 9135 9092 9143
subst 9096 9098 8721 9132 9144
* 51 9087
* 234 9087
+ 9146 9147
* 51 9089
* 375 9089
+ 9149 9150
= 9151 1
+ 9087 9147
+ 9089 9150
= 9154 9133
= 9150 1
* 234 8690
* 234 8699
+ 9157 9158
* 375 8736
* 375 8744
+ 9160 9161
= 9162 1
+ 8693 9158
+ 8738 9161
= 9165 8772
= 9161 1
* 234 8698
* 1 9168
* 375 8743
* 5 9170
= 9171 59
= 9170 1
* 234 8079
* 5 9174
* 375 8742
* 17 9176
= 9177 70
= 9176 1
* 8691 375
* 8708 1
* 127 5623
= 9181 9182
* 5670 1
* 234 59
= 9184 9185
all 9186
spec 86 112 2200
spec 9187 234 9188
spec 9183 375 9189
* 234 112
* 9191 375
* 375 127
* 9193 337
= 9194 6537
spec 5651 112 5652
refl 9192
law 9197
subst 9195 9191 8691 9196 9198
= 1 9194
* 9193 1
* 375 2897
= 9201 9202
spec 5688 112 5689
spec 9203 375 9204
subst 9200 9192 9174 9205 9198
subst 9179 9192 9180 9199 9206
subst 9179 9180 8695 9190 9207
refl 9175
law 9209
subst 9178 9174 8695 9208 9210
* 5657 8079
spec 5662 8079 5668
* 5670 8079
* 5672 8742
* 1 8742
= 9215 9216
refl 9214
law 9218
subst 9217 5670 5657 5676 9219
= 1 9215
spec 5683 8079 5690
subst 9221 9214 9168 9222 9219
subst 9173 9214 9212 9220 9223
subst 9173 9212 9175 9213 9224
subst 9173 9175 8696 9211 9225
refl 9169
law 9227
subst 9172 9168 8696 9226 9228
* 1 234
* 9230 8698
* 6557 1
* 5 5623
= 9232 9233
spec 86 1 2200
spec 85 234 9235
spec 9234 8698 9236
* 234 1
* 9238 8698
* 6565 8743
* 1 8743
= 9240 9241
spec 5651 1 5652
refl 9239
law 9244
subst 9242 9238 9230 9243 9245
= 1 9240
* 6565 1
* 375 59
= 9248 9249
spec 5688 1 5689
spec 9250 8698 9251
subst 9247 9239 9158 9252 9245
subst 9167 9239 9231 9246 9253
subst 9167 9231 9169 9237 9254
subst 9167 9169 8697 9229 9255
refl 9164
law 9257
subst 9166 9158 8697 9256 9258
+ 1 9161
= 9162 9260
= 9160 1
* 234 8689
* 1 9263
* 375 8735
* 5 9265
= 9266 59
= 9265 1
* 5 9191
* 17 9193
= 9270 70
refl 9269
law 9272
subst 9271 9191 8691 9196 9273
* 5657 112
spec 5662 112 5668
* 5670 112
* 5672 127
* 1 127
= 9278 9279
refl 9277
law 9281
subst 9280 5670 5657 5676 9282
= 1 9278
spec 5683 112 5690
subst 9284 9277 9263 9285 9282
subst 9268 9277 9275 9283 9286
subst 9268 9275 9269 9276 9287
subst 9268 9269 8692 9274 9288
refl 9264
law 9290
subst 9267 9263 8692 9289 9291
* 9230 8689
spec 9234 8689 9236
* 9238 8689
* 6565 8735
* 1 8735
= 9296 9297
refl 9295
law 9299
subst 9298 9238 9230 9243 9300
= 1 9296
spec 9250 8689 9251
subst 9302 9295 9157 9303 9300
subst 9262 9295 9293 9301 9304
subst 9262 9293 9264 9294 9305
subst 9262 9264 8693 9292 9306
refl 9159
law 9308
subst 9261 9157 8693 9307 9309
subst 9163 9164 9092 9259 9310
* 375 8765
+ 9160 5623
= 9312 9313
* 337 8
+ 5684 5622
= 9315 9316
all 9317
spec 74 234 2200
spec 9318 8690 9319
spec 9314 8699 9320
subst 9156 9159 9092 9311 9321
refl 9153
law 9323
subst 9155 9147 9092 9322 9324
+ 1 9150
= 9151 9326
= 9149 1
* 51 8690
* 51 8699
+ 9329 9330
* 51 8736
* 51 8744
+ 9332 9333
= 9334 1
+ 8690 9330
+ 8736 9333
= 9337 8765
spec 56 8699 2200
refl 9336
law 9340
subst 9338 9330 8699 9339 9341
+ 1 9333
= 9334 9343
spec 56 8690 2200
refl 9331
law 9346
subst 9344 9329 8690 9345 9347
subst 9335 9336 9087 9342 9348
* 51 8765
+ 9332 55
= 9350 9351
* 51 8
+ 238 55
= 9353 9354
all 9355
spec 74 51 2200
spec 9356 8690 9357
spec 9352 8699 9358
subst 9328 9331 9087 9349 9359
refl 9148
law 9361
subst 9327 9146 9087 9360 9362
subst 9152 9153 9093 9325 9363
spec 8223 9087 8224
subst 9091 9148 9093 9364 9365
subst 9091 9093 8721 9145 9366
* 7828 8018
* 7711 8025
= 9369 8221
= 8025 1
* 1 6557
+ 64 9372
* 9373 112
* 5 6559
+ 5640 9375
* 9376 127
= 9377 1
* 64 112
* 9372 112
+ 9379 9380
* 5640 127
* 9375 127
+ 9382 9383
= 9384 1
+ 8690 9380
+ 8736 9383
= 9387 8765
= 9383 1
* 6557 112
* 1 9390
* 6559 127
* 5 9392
= 9393 59
= 9392 1
* 5 5647
* 337 127
* 17 9397
= 9398 70
spec 6551 112 6552
refl 9396
law 9401
subst 9399 5647 8079 9400 9402
spec 6562 112 6563
subst 9395 9396 8698 9403 9404
refl 9391
law 9406
subst 9394 9390 8698 9405 9407
* 9375 1
* 5 6560
= 9409 9410
spec 85 6557 9235
spec 9411 112 9412
subst 9389 9391 8699 9408 9413
refl 9386
law 9415
subst 9388 9380 8699 9414 9416
+ 1 9383
= 9384 9418
* 5640 1
* 5 70
= 9420 9421
spec 85 5 9235
spec 9422 112 9423
refl 9381
law 9425
subst 9419 9379 8690 9424 9426
subst 9385 9386 9087 9417 9427
* 9376 1
+ 9420 9409
= 9429 9430
+ 5642 5
* 9432 1
+ 5706 59
= 9433 9434
all 9435
spec 80 64 2200
spec 9436 9372 9437
spec 9431 112 9438
subst 9378 9381 9087 9428 9439
= 8025 9279
= 8024 1
+ 5 6557
* 9443 1
+ 17 6559
* 9445 5
= 9446 1
+ 59 9232
* 6559 5
+ 69 9449
= 9450 1
+ 64 9232
+ 5640 9449
+ 5640 1
= 9453 9454
= 9449 1
* 5 5650
* 5 337
* 17 9458
= 9459 1
* 64 375
spec 9422 375 9423
* 69 337
= 9463 6537
* 1 17
= 70 9465
spec 66 5 2200
spec 9466 1 9467
refl 2902
law 9469
subst 9464 59 64 9468 9470
= 1 9463
spec 5666 1 5667
spec 84 375 9473
subst 9472 2902 9457 9474 9470
subst 9460 2902 9461 9471 9475
subst 9460 9461 9372 9462 9476
* 17 5684
= 9478 70
spec 6551 1 6552
refl 9233
law 9481
subst 9479 5623 5650 9480 9482
spec 6562 1 6563
subst 9456 9233 9457 9483 9484
subst 9456 9457 9372 9477 9485
refl 9452
law 9487
subst 9455 9232 9372 9486 9488
+ 1 9449
= 9450 9490
refl 9448
law 9492
subst 9491 59 64 9468 9493
subst 9451 9452 9373 9489 9494
* 9445 1
+ 70 6560
= 9496 9497
* 135 1
+ 478 59
= 9499 9500
all 9501
spec 80 5 2200
spec 9502 6557 9503
spec 9498 1 9504
subst 9447 9448 9373 9495 9505
= 8024 64
= 6873 1
* 7711 5
* 7782 17
= 9510 1
+ 238 6565
+ 8055 6567
= 9513 1
+ 5 6565
+ 17 6567
= 9516 25
refl 9515
law 9518
subst 9517 6565 6557 6570 9519
+ 1 6567
= 9513 9521
spec 56 5 2200
refl 9512
law 9524
subst 9522 238 5 9523 9525
subst 9514 9515 9443 9520 9526
spec 8257 5 8258
subst 9511 9512 9443 9527 9528
= 6873 9465
refl 377
law 9531
subst 9530 376 7711 7819 9532
subst 9508 9509 9443 9529 9533
refl 8017
law 9535
subst 9507 377 9443 9534 9536
subst 9442 9444 9373 9506 9537
subst 9441 8017 9373 9538 8684
subst 9371 9374 9087 9440 9539
refl 9368
law 9541
subst 9370 8018 9087 9540 9542
* 1 8025
= 8026 9544
refl 8019
law 9546
subst 9545 296 7828 7877 9547
subst 9086 9368 9088 9543 9548
subst 9086 9088 8721 9367 9549
refl 9083
law 9551
subst 9085 8019 8721 9550 9552
+ 1 8026
= 8027 9554
= 8023 1
+ 8701 8704
* 7711 9557
+ 5636 8724
* 7782 9559
= 9560 1
+ 9557 8711
+ 9559 1
+ 5636 8857
= 9563 9564
spec 9077 8704 9078
spec 9565 8711 9566
* 51 9557
* 375 9557
+ 9568 9569
* 51 9559
* 337 9559
+ 9571 9572
= 9573 1
+ 9557 9569
+ 9559 9572
= 9576 9563
= 9572 1
+ 8710 8707
spec 8999 8707 9000
* 375 8701
* 375 8704
+ 9581 9582
* 337 5636
* 337 8724
+ 9584 9585
= 9586 1
+ 8710 9582
+ 8731 9585
= 9589 8997
= 9585 1
* 375 8703
* 1 9592
* 337 8723
* 5 9594
= 9595 59
= 9594 1
* 375 8702
* 5 9598
* 337 8694
* 17 9600
= 9601 70
= 9600 1
* 375 234
* 127 9604
* 337 375
* 234 9606
= 9607 9238
spec 6551 234 6552
refl 9605
law 9610
subst 9608 9604 8694 9609 9611
* 8708 234
* 8729 1
* 234 5622
= 9614 9615
all 9250
spec 86 127 2200
spec 9617 375 9618
spec 9616 234 9619
* 9193 234
* 337 234
* 9622 375
= 9623 5650
spec 6551 127 6552
refl 9621
law 9626
subst 9624 9193 8708 9625 9627
= 1 9623
* 9622 1
* 337 9238
= 9630 9631
spec 6582 127 6583
spec 9632 234 9633
subst 9629 9621 9598 9634 9627
subst 9603 9621 9613 9628 9635
subst 9603 9613 9605 9620 9636
subst 9603 9605 8705 9612 9637
refl 9599
law 9639
subst 9602 9598 8705 9638 9640
* 6557 8702
spec 6562 8702 6563
* 6565 8702
* 6567 8694
* 1 8694
= 9645 9646
refl 9644
law 9648
subst 9647 6565 6557 6570 9649
= 1 9645
spec 6577 8702 6584
subst 9651 9644 9592 9652 9649
subst 9597 9644 9642 9650 9653
subst 9597 9642 9599 9643 9654
subst 9597 9599 8706 9641 9655
refl 9593
law 9657
subst 9596 9592 8706 9656 9658
* 5650 8703
* 9458 1
* 5 5622
= 9661 9662
spec 85 375 9235
spec 9663 8703 9664
* 5623 8703
* 5684 8723
* 1 8723
= 9667 9668
refl 9666
law 9670
subst 9669 5623 5650 9480 9671
= 1 9667
spec 6582 1 6583
spec 5687 8703 9674
subst 9673 9666 9582 9675 9671
subst 9591 9666 9660 9672 9676
subst 9591 9660 9593 9665 9677
subst 9591 9593 8707 9659 9678
refl 9588
law 9680
subst 9590 9582 8707 9679 9681
+ 1 9585
= 9586 9683
= 9584 1
* 375 8700
* 1 9686
* 337 5635
* 5 9688
= 9689 59
= 9688 1
* 5 9193
* 17 9622
= 9693 70
refl 9692
law 9695
subst 9694 9193 8708 9625 9696
* 6557 127
spec 6562 127 6563
* 6565 127
* 6567 234
= 9701 9230
refl 9700
law 9703
subst 9702 6565 6557 6570 9704
= 1 9701
spec 6577 127 6584
subst 9706 9700 9686 9707 9704
subst 9691 9700 9698 9705 9708
subst 9691 9698 9692 9699 9709
subst 9691 9692 8709 9697 9710
refl 9687
law 9712
subst 9690 9686 8709 9711 9713
* 5650 8700
spec 9663 8700 9664
* 5623 8700
* 5684 5635
* 1 5635
= 9718 9719
refl 9717
law 9721
subst 9720 5623 5650 9480 9722
= 1 9718
spec 5687 8700 9674
subst 9724 9717 9581 9725 9722
subst 9685 9717 9715 9723 9726
subst 9685 9715 9687 9716 9727
subst 9685 9687 8710 9714 9728
refl 9583
law 9730
subst 9684 9581 8710 9729 9731
subst 9587 9588 9579 9682 9732
* 337 8783
+ 9584 5622
= 9734 9735
* 298 8
* 298 1
+ 6578 9738
= 9737 9739
all 9740
spec 74 375 2200
spec 9741 8701 9742
spec 9736 8704 9743
subst 9578 9583 9579 9733 9744
subst 9578 9579 8711 9580 9745
refl 9575
law 9747
subst 9577 9569 8711 9746 9748
+ 1 9572
= 9573 9750
= 9571 1
* 51 8701
* 51 8704
+ 9753 9754
* 51 5636
* 51 8724
+ 9756 9757
= 9758 1
+ 8701 9754
+ 5636 9757
= 9761 8783
spec 56 8704 2200
refl 9760
law 9764
subst 9762 9754 8704 9763 9765
+ 1 9757
= 9758 9767
spec 56 8701 2200
refl 9755
law 9770
subst 9768 9753 8701 9769 9771
subst 9759 9760 9557 9766 9772
* 51 8783
+ 9756 55
= 9774 9775
spec 9356 8701 9357
spec 9776 8704 9777
subst 9752 9755 9557 9773 9778
refl 9570
law 9780
subst 9751 9568 9557 9779 9781
subst 9574 9575 9562 9749 9782
spec 8257 9557 8258
subst 9561 9570 9562 9783 9784
subst 9561 9562 8713 9567 9785
* 7711 8015
* 7782 8022
= 9788 8255
= 8022 1
* 1 5657
+ 64 9791
* 9792 127
+ 5640 6533
* 9794 234
= 9795 1
* 64 127
* 9791 127
+ 9797 9798
* 6533 234
+ 5705 9800
= 9801 1
+ 8701 9798
+ 5636 9800
= 9804 8783
= 9800 1
* 5657 127
* 1 9807
* 5659 234
* 5 9809
= 9810 59
= 9809 1
* 234 127
* 5 9813
* 17 9604
= 9815 70
spec 5651 127 5652
refl 9814
law 9818
subst 9816 9813 8702 9817 9819
spec 5662 127 5668
subst 9812 9814 8703 9820 9821
refl 9808
law 9823
subst 9811 9807 8703 9822 9824
* 6533 1
* 5 5660
= 9826 9827
spec 85 5657 9235
spec 9828 127 9829
subst 9806 9808 8704 9825 9830
refl 9803
law 9832
subst 9805 9798 8704 9831 9833
+ 1 9800
= 9801 9835
spec 9422 127 9423
refl 9799
law 9838
subst 9836 9797 8701 9837 9839
subst 9802 9803 9557 9834 9840
* 9794 1
+ 9420 9826
= 9842 9843
spec 9436 9791 9437
spec 9844 127 9845
subst 9796 9799 9557 9841 9846
= 8022 9230
= 8021 1
+ 1 9230
* 5 9850
* 17 9443
= 9852 1
* 5 9230
+ 59 9854
* 17 6557
+ 69 9856
= 9857 1
+ 64 9854
+ 5640 9856
= 9860 9454
= 9856 1
* 64 234
spec 9422 234 9423
= 5627 5650
refl 1539
law 9866
subst 9865 59 64 9468 9867
= 1 5627
spec 84 234 9473
subst 9869 1539 9854 9870 9867
subst 9862 1539 9863 9868 9871
subst 9862 9863 9791 9864 9872
refl 9859
law 9874
subst 9861 9854 9791 9873 9875
+ 1 9856
= 9857 9877
refl 9855
law 9879
subst 9878 59 64 9468 9880
subst 9858 9859 9792 9876 9881
* 112 8
+ 148 478
= 9883 9884
all 9885
spec 74 5 2200
spec 9886 1 9887
spec 72 9230 9888
subst 9853 9855 9792 9882 9889
= 8021 70
= 377 1
* 7828 1
= 9509 1
+ 55 9238
= 9512 1
+ 1 9238
= 9515 8
refl 9897
law 9899
subst 9898 9238 9230 9243 9900
+ 1 6565
= 9512 9902
spec 56 1 2200
refl 9895
law 9905
subst 9903 55 1 9904 9906
subst 9896 9897 9850 9901 9907
spec 8223 1 8224
subst 9894 9895 9850 9908 9909
= 377 64
refl 6870
law 9912
subst 9911 296 7828 7877 9913
subst 9892 9893 9850 9910 9914
refl 8014
law 9916
subst 9891 6870 9850 9915 9917
subst 9849 9851 9792 9890 9918
subst 9848 8014 9792 9919 8431
subst 9790 9793 9557 9847 9920
refl 9787
law 9922
subst 9789 8015 9557 9921 9923
* 1 8022
= 8023 9925
refl 8016
law 9927
subst 9926 376 7711 7819 9928
subst 9556 9787 9558 9924 9929
subst 9556 9558 8713 9786 9930
refl 8020
law 9932
subst 9555 8016 8713 9931 9933
subst 8028 9083 8722 9553 9934
subst 8028 8722 8717 9082 9935
subst 8718 8020 8717 9936 9933
* 5 8694
* 1 9938
+ 9939 9372
+ 9791 9940
+ 64 9941
+ 112 127
* 9942 9943
* 17 8725
* 5 9945
+ 9946 9375
+ 6533 9947
+ 5640 9948
+ 127 234
* 9949 9950
= 9951 1
+ 8690 8701
+ 9953 8752
+ 8736 5636
+ 9955 8757
= 9956 1
+ 9955 1
= 9958 8817
spec 9141 8701 9142
spec 9959 8752 9960
subst 9957 8762 8717 8815 9961
* 64 9943
* 9941 9943
+ 9963 9964
* 5640 9950
* 9948 9950
+ 9966 9967
= 9968 1
+ 9953 9964
+ 9955 9967
= 9971 9958
= 9967 1
+ 8693 8704
+ 9974 8829
+ 8738 8724
+ 9976 8834
= 9977 1
+ 9976 1
= 9979 8883
* 112 8729
* 17 9981
+ 9982 5
+ 9983 1
+ 9982 8
= 9984 9985
all 9986
spec 23 8693 2200
spec 9987 8704 9988
spec 9980 8829 9989
subst 9978 8846 8752 8881 9990
* 9791 9943
* 9940 9943
+ 9992 9993
* 6533 9950
* 9947 9950
+ 9995 9996
= 9997 1
+ 9974 9993
+ 9976 9996
= 10000 9979
= 9996 1
+ 8697 8707
+ 10003 8903
+ 8741 8728
+ 10005 8908
= 10006 1
+ 10005 1
= 10008 8951
* 234 8935
* 112 10010
* 17 10011
+ 10012 5
+ 10013 1
+ 10012 8
= 10014 10015
all 10016
spec 23 8697 2200
spec 10017 8707 10018
spec 10009 8903 10019
subst 10007 8927 8829 8949 10020
* 9939 9943
* 9372 9943
+ 10022 10023
* 9946 9950
* 9375 9950
+ 10025 10026
= 10027 1
+ 10003 10023
+ 10005 10026
= 10030 10008
= 10026 1
* 9372 127
+ 9380 10033
* 9375 234
+ 9383 10035
= 10036 1
+ 8699 10033
+ 8744 10035
= 10039 8781
= 10035 1
* 1 9698
* 6559 234
* 5 10043
= 10044 59
= 10043 1
subst 10046 9692 8709 9697 9699
refl 10042
law 10048
subst 10045 9698 8709 10047 10049
spec 9411 127 9412
subst 10041 10042 8710 10050 10051
refl 10038
law 10053
subst 10040 10033 8710 10052 10054
+ 1 10035
= 10036 10056
refl 10034
law 10058
subst 10057 9380 8699 9414 10059
subst 10037 10038 8903 10055 10060
* 9375 128
+ 9383 9409
= 10062 10063
* 112 298
* 17 10065
* 10066 8
* 10066 5
* 10066 1
+ 10068 10069
= 10067 10070
all 10071
spec 74 9372 2200
spec 10072 112 10073
spec 10064 127 10074
subst 10032 10034 8903 10061 10075
refl 10029
law 10077
subst 10031 10023 8903 10076 10078
+ 1 10026
= 10027 10080
= 10025 1
* 9939 112
* 9939 127
+ 10083 10084
* 9946 127
* 9946 234
+ 10086 10087
= 10088 1
+ 8697 10084
+ 8741 10087
= 10091 8779
= 10087 1
* 9938 127
* 1 10094
* 9945 234
* 5 10096
= 10097 59
= 10096 1
* 8694 127
* 5 10100
* 8725 234
* 17 10102
= 10103 70
= 10102 1
* 234 8708
* 375 8729
= 10107 1
* 8702 375
* 8694 1
* 234 5623
= 10110 10111
spec 9617 234 9618
spec 10112 375 10113
* 9813 375
* 9604 337
= 10116 6537
refl 10115
law 10118
subst 10117 9813 8702 9817 10119
= 1 10116
* 9604 1
* 375 9238
= 10122 10123
spec 5688 127 5689
spec 10124 375 10125
subst 10121 10115 10106 10126 10119
subst 10108 10115 10109 10120 10127
subst 10108 10109 8705 10114 10128
* 234 9193
* 375 9622
= 10131 5623
refl 10130
law 10133
subst 10132 9193 8708 9625 10134
* 8725 1
* 375 5622
= 10136 10137
spec 5688 375 5689
spec 10138 127 10139
subst 10105 10130 10106 10135 10140
subst 10105 10106 8705 10129 10141
refl 10101
law 10143
subst 10104 10100 8705 10142 10144
* 9945 1
* 17 10136
= 10146 10147
spec 5666 8694 5667
spec 10148 127 10149
subst 10099 10101 8706 10145 10150
refl 10095
law 10152
subst 10098 10094 8706 10151 10153
* 9946 1
* 5 10146
= 10155 10156
spec 85 9938 9235
spec 10157 127 10158
subst 10093 10095 8707 10154 10159
refl 10090
law 10161
subst 10092 10084 8707 10160 10162
+ 1 10087
= 10088 10164
= 10086 1
* 9938 112
* 1 10167
* 9945 127
* 5 10169
= 10170 59
= 10169 1
* 8694 112
* 5 10173
* 8725 127
* 17 10175
= 10176 70
= 10175 1
* 234 5647
* 375 9397
= 10180 5623
refl 10179
law 10182
subst 10181 5647 8079 9400 10183
spec 10138 112 10139
subst 10178 10179 9174 10184 10185
subst 10178 9174 8695 9208 10186
refl 10174
law 10188
subst 10177 10173 8695 10187 10189
spec 10148 112 10149
subst 10172 10174 8696 10190 10191
refl 10168
law 10193
subst 10171 10167 8696 10192 10194
spec 10157 112 10158
subst 10166 10168 8697 10195 10196
refl 10085
law 10198
subst 10165 10083 8697 10197 10199
subst 10089 10090 10003 10163 10200
* 9946 128
+ 10086 10155
= 10202 10203
* 112 8935
* 17 10205
* 10206 8
* 10206 5
* 10206 1
+ 10208 10209
= 10207 10210
all 10211
spec 74 9939 2200
spec 10212 112 10213
spec 10204 127 10214
subst 10082 10085 10003 10201 10215
refl 10024
law 10217
subst 10081 10022 10003 10216 10218
subst 10028 10029 10004 10079 10219
* 9947 1
+ 10155 9409
= 10221 10222
+ 10206 5
* 10224 1
+ 10209 59
= 10225 10226
all 10227
spec 80 9939 2200
spec 10228 9372 10229
spec 10223 9943 10230
subst 10002 10024 10004 10220 10231
subst 10002 10004 8829 10021 10232
refl 9999
law 10234
subst 10001 9993 8829 10233 10235
+ 1 9996
= 9997 10237
= 9995 1
* 9791 112
+ 10240 9798
* 6533 127
+ 10242 9800
= 10243 1
+ 8693 9798
+ 8738 9800
= 10246 8772
refl 10245
law 10248
subst 10247 9798 8704 9831 10249
= 10243 9835
= 10242 1
* 1 9275
* 5659 127
* 5 10254
= 10255 59
= 10254 1
subst 10257 9269 8692 9274 9276
refl 10253
law 10259
subst 10256 9275 8692 10258 10260
spec 9828 112 9829
subst 10252 10253 8693 10261 10262
refl 10241
law 10264
subst 10251 10240 8693 10263 10265
subst 10244 10245 9974 10250 10266
* 6533 128
+ 10242 9826
= 10268 10269
* 17 8148
* 10271 8
* 10271 5
* 10271 1
+ 10273 10274
= 10272 10275
all 10276
spec 74 9791 2200
spec 10277 112 10278
spec 10270 127 10279
subst 10239 10241 9974 10267 10280
refl 9994
law 10282
subst 10238 9992 9974 10281 10283
subst 9998 9999 9975 10236 10284
* 9948 1
+ 9826 10221
= 10286 10287
+ 10271 5
* 10289 1
+ 10274 59
= 10290 10291
all 10292
spec 80 9791 2200
spec 10293 9940 10294
spec 10288 9943 10295
subst 9973 9994 9975 10285 10296
subst 9973 9975 8752 9991 10297
refl 9970
law 10299
subst 9972 9964 8752 10298 10300
+ 1 9967
= 9968 10302
= 9966 1
+ 9379 9797
+ 9382 5705
= 10306 1
+ 8690 9797
+ 8736 5705
= 10309 8765
refl 10308
law 10311
subst 10310 9797 8701 9837 10312
+ 1 5705
= 10306 10314
refl 10305
law 10316
subst 10315 9379 8690 9424 10317
subst 10307 10308 9953 10313 10318
* 5640 128
+ 9382 9420
= 10320 10321
* 5642 8
* 5642 5
+ 10324 5706
= 10323 10325
all 10326
spec 74 64 2200
spec 10327 112 10328
spec 10322 127 10329
subst 10304 10305 9953 10319 10330
refl 9965
law 10332
subst 10303 9963 9953 10331 10333
subst 9969 9970 9954 10301 10334
* 9949 1
+ 9420 10286
= 10336 10337
spec 9436 9941 9437
spec 10338 9943 10339
subst 9952 9965 9954 10335 10340
subst 9952 9954 8717 9962 10341
* 9942 233
* 9949 1686
= 10344 10336
+ 1 234
= 2380 10346
spec 15 127 2200
spec 10347 112 10348
refl 10343
law 10350
subst 10345 233 9943 10349 10351
* 1 1686
= 8012 10353
= 8011 1
* 9443 9850
* 9445 9443
= 10357 1
+ 9792 9940
+ 9794 1
+ 6533 1
+ 5640 10361
= 10360 10362
+ 9432 1
+ 5642 8
= 10364 10365
all 10366
spec 23 64 2200
spec 10367 9791 10368
spec 10363 9940 10369
* 6557 9850
+ 9851 10371
* 6559 9443
+ 9852 10373
= 10374 1
+ 9792 10371
+ 9794 10373
= 10377 10360
= 10373 1
+ 9372 9939
+ 9375 1
+ 1 9375
= 10381 10382
spec 15 9372 2200
spec 10383 9939 10384
* 6557 9230
+ 9232 10386
* 6559 6557
+ 9449 10388
= 10389 1
+ 9372 10386
+ 9375 10388
= 10392 10381
= 10388 1
* 5 9646
* 5 8725
* 17 10396
= 10397 1
* 64 8694
spec 9422 8694 9423
* 59 8694
* 69 8725
* 1 8725
= 10402 10403
refl 10401
law 10405
subst 10404 59 64 9468 10406
= 1 10402
spec 84 8694 9473
subst 10408 10401 10395 10409 10406
subst 10398 10401 10399 10407 10410
subst 10398 10399 9939 10400 10411
* 375 9230
* 5 10413
* 337 6557
* 17 10415
= 10416 70
= 10415 1
* 1 9604
* 5 9606
= 10420 59
refl 10419
law 10422
subst 10421 9604 8694 9609 10423
* 5650 234
spec 9663 234 9664
* 5623 234
* 5684 375
= 10428 5650
refl 10427
law 10430
subst 10429 5623 5650 9480 10431
= 1 10428
spec 5687 234 9674
subst 10433 10427 10413 10434 10431
subst 10418 10427 10425 10432 10435
subst 10418 10425 10419 10426 10436
subst 10418 10419 9646 10424 10437
refl 10414
law 10439
subst 10417 10413 9646 10438 10440
spec 6562 9230 6563
subst 10394 10414 10395 10441 10442
subst 10394 10395 9939 10412 10443
refl 10391
law 10445
subst 10393 10386 9939 10444 10446
+ 1 10388
= 10389 10448
refl 10387
law 10450
subst 10449 9232 9372 9486 10451
subst 10390 10391 10380 10447 10452
* 6559 8
+ 9449 6560
= 10454 10455
* 10065 8
* 10065 5
* 10065 1
+ 10458 10459
= 10457 10460
all 10461
spec 74 6557 2200
spec 10462 1 10463
spec 10456 9230 10464
subst 10379 10387 10380 10453 10465
subst 10379 10380 9940 10385 10466
refl 10376
law 10468
subst 10378 10371 9940 10467 10469
+ 1 10373
= 10374 10471
refl 10372
law 10473
subst 10472 9851 9792 9890 10474
subst 10375 10376 10359 10470 10475
spec 9498 9850 9504
subst 10358 10372 10359 10476 10477
subst 10358 10359 9942 10370 10478
* 9443 6870
* 9445 377
= 10481 9496
refl 10480
law 10483
subst 10482 6870 9850 9915 10484
* 1 377
= 8011 10486
refl 6871
law 10488
subst 10487 377 9443 9534 10489
subst 10355 10480 10356 10485 10490
subst 10355 10356 9942 10479 10491
refl 6872
law 10493
subst 10354 6871 9942 10492 10494
subst 8013 10343 9944 10352 10495
subst 8013 9944 8717 10342 10496
subst 8013 8717 8020 9937 10497
subst 8013 8020 6873 8688 10498
mp 6874 8010 10499
mp 6869 2200 10500
intro 10501
gen 10502
mp 5539 5540 10503
intro 10504
dne 10505
mp 6837 2200 10506
intro 10507
gen 10508
mp 5539 5540 10509
intro 10510
dne 10511
mp 6803 2200 10512
intro 10513
gen 10514
mp 5539 5540 10515
intro 10516
dne 10517
intro 10518
intro 10519
intro 10520
gen 10521
gen 10522
gen 10523
gen 10524
gen 10525
mp 1724 6778 10526
intro 10527
mp 1211 2200 2200
intro 10529
intro 10530
mp 1213 2200 10531
intro 10532
dne 10533
spec 1106 112 2200
mp 1034 10535 2200
intro 10536
mp 1108 10534 10537
= 5632 112
= 5633 127
* 2811 337
= 10541 234
* 9813 298
= 10543 375
* 9604 327
= 10545 1
= 1 337
= 2439 1122
imp 10548 89
all 10549
imp 10550 89
+ 1127 327
= 17 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 89
imp 1118 10560
imp 10561 89
imp 10562 89
imp 252 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
= 2553 2266
imp 10572 89
all 10573
imp 10574 89
+ 2271 253
= 17 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10575 10581
imp 10582 89
imp 10583 89
imp 2263 10584
imp 10585 89
imp 10586 89
imp 252 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
= 374 2266
imp 10596 89
all 10597
imp 10598 89
+ 2271 112
= 17 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10599 10605
imp 10606 89
imp 10607 89
imp 2263 10608
imp 10609 89
imp 10610 89
imp 252 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
= 337 1
imp 10619 10620
imp 10595 10621
= 374 2462
imp 10623 89
all 10624
imp 10625 89
+ 2467 112
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 89
imp 2459 10635
imp 10636 89
imp 10637 89
imp 252 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 104
imp 2625 10647
all 10648
spec 1441 253 2200
spec 10649 375 10650
spec 10622 17 10651
mp 10571 10652 2200
mp 1147 10653 2200
refl 375
law 10655
subst 10547 375 17 10654 10656
* 9230 327
= 10658 112
= 1 375
= 2243 1159
imp 10661 89
all 10662
imp 10663 89
+ 1164 298
= 17 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 89
imp 1155 10673
imp 10674 89
imp 10675 89
imp 252 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
= 374 1122
imp 10685 89
all 10686
imp 10687 89
+ 1127 112
= 17 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
imp 10696 89
imp 1118 10697
imp 10698 89
imp 10699 89
imp 252 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
= 375 1
imp 10708 10709
imp 10571 10710
imp 10619 104
imp 2511 10712
all 10713
spec 1441 327 2200
spec 10714 234 10715
spec 10711 5 10716
mp 10684 10717 2200
mp 1184 10718 2200
refl 234
law 10720
subst 10660 234 5 10719 10721
* 70 327
= 10723 112
= 1 234
= 1097 1513
imp 10726 89
all 10727
imp 10728 89
+ 1518 337
= 17 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
imp 10737 89
imp 1510 10738
imp 10739 89
imp 10740 89
imp 252 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
= 2243 1478
imp 10750 89
all 10751
imp 10752 89
+ 1483 298
= 17 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 10761 89
imp 1475 10762
imp 10763 89
imp 10764 89
imp 252 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 7914 2810
imp 10773 10774
= 374 1159
imp 10776 89
all 10777
imp 10778 89
+ 1164 112
= 17 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
imp 10787 89
imp 1155 10788
imp 10789 89
imp 10790 89
imp 252 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 104
imp 1184 10800
all 10801
spec 1441 337 2200
spec 10802 127 10803
spec 10775 1 10804
mp 10749 10805 2200
imp 734 292
all 10807
all 10808
* 373 5
s 10810
= 336 10811
imp 10812 89
all 10813
imp 10814 89
* 1 10811
+ 10816 127
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10815 10822
imp 10823 89
imp 10824 89
imp 10809 10825
imp 10826 89
imp 10827 89
imp 252 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
+ 327 337
= 1109 10837
+ 1 127
+ 1 298
= 10839 10840
= 127 298
imp 10841 10842
= 10346 13
= 234 5
imp 10844 10845
all 10846
spec 46 112 2200
spec 10847 337 10848
spec 10843 327 10849
+ 253 127
= 10851 1
+ 253 298
= 1 10853
refl 10837
law 10855
subst 10854 10837 253 2200 10856
subst 10852 253 10837 10857 2200
mp 10838 10850 10858
subst 10836 112 337 10859 2200
mp 2887 10806 10860
refl 127
law 10862
subst 10725 127 1 10861 10863
subst 10724 1 127 10864 2200
subst 10659 5 234 10722 10865
subst 10546 17 375 10657 10866
intro 10867
mp 1186 2200 2200
intro 10869
intro 10870
mp 1188 2200 10871
intro 10872
dne 10873
mp 1186 10868 10874
intro 10875
mp 403 2200 2200
intro 10877
intro 10878
mp 1188 2200 10879
intro 10880
dne 10881
mp 403 10876 10882
intro 10883
mp 1189 2200 2200
intro 10885
intro 10886
mp 1191 2200 10887
intro 10888
dne 10889
mp 1189 10884 10890
intro 10891
mp 1184 2200 2200
intro 10893
intro 10894
mp 1191 2200 10895
intro 10896
dne 10897
mp 1184 10892 10898
intro 10899
mp 1192 2200 2200
intro 10901
intro 10902
mp 1194 2200 10903
intro 10904
dne 10905
mp 1192 10900 10906
intro 10907
mp 1147 2200 2200
intro 10909
intro 10910
mp 1194 2200 10911
intro 10912
dne 10913
mp 1147 10908 10914
intro 10915
mp 1195 2200 2200
intro 10917
intro 10918
mp 1197 2200 10919
intro 10920
dne 10921
mp 1195 10916 10922
intro 10923
mp 1110 2200 2200
intro 10925
intro 10926
mp 1197 2200 10927
intro 10928
dne 10929
mp 1110 10924 10930
intro 10931
mp 1198 10932 2200
mp 10544 2200 10933
intro 10934
gen 10935
mp 1200 2200 10936
intro 10937
dne 10938
mp 10542 2200 10939
intro 10940
gen 10941
mp 1203 2200 10942
intro 10943
dne 10944
mp 10540 2200 10945
intro 10946
gen 10947
mp 1206 2200 10948
intro 10949
dne 10950
mp 10539 2200 10951
intro 10952
gen 10953
mp 1209 10538 10954
intro 10955
dne 10956
intro 10957
intro 10958
intro 10959
intro 10960
intro 10961
gen 10962
gen 10963
gen 10964
gen 10965
gen 10966
gen 10967
gen 10968
mp 1454 10528 10969
intro 10970
= 336 6687
imp 10972 89
all 10973
imp 10974 89
+ 6692 127
= 17 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 89
imp 6685 10984
imp 10985 89
imp 10986 89
imp 252 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 6712 104
imp 10995 10996
all 10997
all 10998
imp 1441 10999
all 11000
imp 1341 104
imp 1282 11002
all 11003
all 11004
ind 1441
spec 1343 5 2200
mp 1282 11007 2200
subst 2861 51 1 6673 11008
intro 11009
intro 11010
gen 11011
gen 11012
mp 11005 11006 11013
= 17 527
imp 11015 89
imp 403 11016
imp 11017 89
imp 11018 89
all 11019
= 169 299
imp 11021 89
all 11022
imp 11023 89
imp 11024 292
all 11025
all 11026
* 3489 5
s 11028
= 374 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 112
= 17 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
imp 11042 89
imp 11027 11043
imp 11044 89
imp 11045 89
imp 252 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
= 5 789
imp 11055 89
imp 5592 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11054 11061
spec 1412 17 2200
spec 11062 5 11063
mp 10995 11064 2200
= 17 789
imp 11066 89
imp 5592 11067
imp 11068 89
imp 11069 89
all 11070
= 336 11029
imp 11072 89
all 11073
imp 11074 89
+ 11034 127
= 17 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11075 11081
imp 11082 89
imp 11083 89
imp 11027 11084
imp 11085 89
imp 11086 89
imp 252 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
= 169 1043
imp 11096 89
all 11097
imp 11098 89
imp 11099 292
all 11100
all 11101
* 3864 5
s 11103
= 374 11104
imp 11105 89
all 11106
imp 11107 89
* 1 11104
+ 11109 112
= 17 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11108 11115
imp 11116 89
imp 11117 89
imp 11102 11118
imp 11119 89
imp 11120 89
imp 252 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
= 5 6870
imp 11130 89
imp 5537 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11129 11136
spec 1412 112 2200
spec 11137 5 11138
mp 11095 11139 2200
= 8030 1
mp 11066 2200 2200
intro 11142
intro 11143
mp 11068 2200 11144
intro 11145
dne 11146
subst 4243 17 789 11147 4245
= 8030 6870
imp 5537 2861
imp 326 11150
imp 2860 104
imp 1820 11152
all 11153
spec 11154 5 2200
spec 11151 1 11155
= 112 786
imp 11157 89
imp 365 11158
mp 365 2200 2200
intro 11160
intro 11161
mp 11159 2200 11162
intro 11163
dne 11164
mp 365 11156 11165
mp 5592 2200 2200
intro 11167
intro 11168
mp 11068 2200 11169
intro 11170
dne 11171
mp 5592 11166 11172
refl 786
law 11174
subst 11149 5 1 11173 11175
subst 11141 789 17 11148 11176
mp 11157 2200 2200
intro 11178
intro 11179
mp 11159 2200 11180
intro 11181
dne 11182
subst 5631 786 17 11177 11183
mp 4215 2200 11184
intro 11185
gen 11186
mp 11071 11140 11187
intro 11188
dne 11189
mp 37 2200 11190
intro 11191
gen 11192
mp 11020 11065 11193
intro 11194
dne 11195
intro 11196
intro 11197
gen 11198
gen 11199
intro 11200
gen 11201
mp 11001 11014 11202
mp 1442 10971 11203
intro 11204
imp 11020 89
= 112 789
imp 11207 89
imp 5592 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
s 8030
= 7 11214
imp 11215 89
all 11216
imp 11217 89
* 1 11214
+ 11219 5
= 112 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11218 11225
imp 11226 89
imp 11227 89
all 11228
= 234 265
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 263 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
all 11239
spec 559 5 2200
spec 11240 1 11241
spec 557 112 11242
= 127 6870
imp 11244 89
imp 5537 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
spec 11248 1 2200
= 127 245
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 243 11256
imp 11257 89
= 375 265
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 263 11263
imp 11264 89
= 375 284
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 282 11270
imp 11271 89
imp 11265 11272
imp 369 11273
all 11274
all 11275
= 169 378
imp 11277 89
all 11278
imp 11279 89
+ 383 17
= 127 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 11288 89
imp 11276 11289
imp 11290 89
imp 11291 89
imp 11258 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
spec 5590 17 2200
s 8055
= 237 11299
imp 11300 89
all 11301
imp 11302 89
* 1 11299
+ 11304 51
= 112 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11303 11310
imp 11311 89
* 276 127
s 11313
= 275 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 273
= 234 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
imp 962 11327
imp 1372 11328
all 11329
all 11330
imp 11331 11228
imp 11332 89
imp 11333 89
imp 11312 11334
imp 11335 89
spec 11295 5 2200
mp 11312 2200 2200
= 7 607
imp 11339 89
all 11340
imp 11341 89
* 1 607
+ 11343 5
= 375 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
+ 10811 1
* 3114 234
s 11353
= 11352 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 10810
= 375 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
imp 11351 11367
imp 4010 11368
* 276 375
s 11370
= 275 11371
imp 11372 89
all 11373
imp 11374 89
* 1 11371
+ 11376 273
= 337 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11375 11382
imp 11383 89
imp 749 11384
imp 11099 11385
all 11386
spec 11387 5 2200
spec 11369 1 11388
= 2249 338
imp 11390 89
all 11391
imp 11392 89
= 2445 5
imp 11394 89
all 11395
imp 11396 89
= 374 5
imp 11398 89
all 11399
imp 11400 89
imp 11397 11401
imp 3977 11402
imp 108 4224
imp 3356 11404
all 11405
spec 125 6 2200
spec 11406 375 11407
spec 11403 376 11408
mp 1372 11409 2200
spec 102 375 2200
mp 11393 11410 11411
mp 6682 11389 11412
mp 962 11413 2200
intro 11414
intro 11415
gen 11416
gen 11417
mp 11331 2200 11418
mp 11227 11419 2200
intro 11420
mp 11333 11338 11421
intro 11422
mp 11336 11337 11423
intro 11424
mp 11297 11298 11425
intro 11426
mp 5592 2200 11427
+ 1377 1
* 1643 17
s 11430
= 11429 11431
imp 11432 89
all 11433
imp 11434 89
* 1 11431
+ 11436 1376
= 112 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
= 336 11431
imp 11445 89
all 11446
imp 11447 89
+ 11436 127
= 112 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
* 3489 112
s 11457
= 297 11458
imp 11459 89
all 11460
imp 11461 89
* 1 11458
+ 11463 234
= 127 11464
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 11462 11469
imp 11470 89
= 7 11458
imp 11472 89
all 11473
imp 11474 89
+ 11463 5
= 127 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11475 11481
imp 11482 89
imp 11483 5631
imp 11471 11484
* 3864 127
s 11486
= 169 11487
imp 11488 89
all 11489
imp 11490 89
* 1 11487
+ 11492 17
= 234 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11491 11498
imp 11499 89
= 7 11487
imp 11501 89
all 11502
imp 11503 89
+ 11492 5
= 234 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 11512 104
imp 11500 11513
all 11514
= 169 607
imp 11516 89
all 11517
imp 11518 89
+ 11343 17
= 375 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 11519 11525
imp 11526 89
imp 11351 104
imp 11527 11528
all 11529
all 11530
= 337 685
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 683 11536
imp 11537 89
= 337 835
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 834 11543
imp 11544 89
imp 11545 104
imp 11538 11546
all 11547
all 11548
all 11549
spec 848 17 2200
spec 11550 5 11551
spec 11531 335 11552
spec 11515 112 11553
spec 11485 789 11554
mp 11456 11555 2200
= 297 296
imp 11557 89
all 11558
imp 11559 89
= 2141 376
imp 11561 89
all 11562
imp 11563 89
s 8033
= 7 11565
imp 11566 89
all 11567
imp 11568 89
* 1 11565
+ 11570 5
= 127 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11569 11576
imp 11577 89
+ 378 1
= 11579 11458
imp 11580 89
all 11581
imp 11582 89
+ 11463 377
= 127 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11583 11589
imp 11590 89
imp 11578 11591
imp 11564 11592
imp 6682 11328
all 11594
spec 11595 127 2200
spec 11593 1 11596
spec 92 335 2200
mp 11560 11597 11598
mp 11227 11599 2200
mp 11444 11556 11600
mp 11207 11428 11601
intro 11602
mp 11210 11251 11603
intro 11604
mp 11250 2200 11605
intro 11606
gen 11607
mp 11229 11243 11608
intro 11609
dne 11610
intro 11611
mp 1356 2200 2200
intro 11613
intro 11614
mp 1358 2200 11615
intro 11616
dne 11617
mp 1356 11612 11618
intro 11619
mp 994 2200 2200
intro 11621
intro 11622
mp 1358 2200 11623
intro 11624
dne 11625
mp 994 11620 11626
intro 11627
mp 1359 2200 2200
intro 11629
intro 11630
mp 1361 2200 11631
intro 11632
dne 11633
mp 1359 11628 11634
intro 11635
mp 252 2200 2200
intro 11637
intro 11638
mp 1361 2200 11639
intro 11640
dne 11641
mp 252 11636 11642
intro 11643
mp 1362 11644 2200
mp 11213 2200 11645
intro 11646
gen 11647
mp 1364 2200 11648
intro 11649
dne 11650
mp 11206 2200 11651
intro 11652
gen 11653
mp 1367 2200 11654
intro 11655
dne 11656
intro 11657
gen 11658
gen 11659
mp 1413 11205 11660
intro 11661
= 5 51
= 17 51
= 336 11299
imp 11665 89
all 11666
imp 11667 89
+ 11304 127
= 112 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11668 11674
imp 11675 89
= 7 11299
imp 11677 89
all 11678
imp 11679 89
+ 11304 5
= 112 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11680 11686
imp 11687 89
imp 11688 4219
imp 11676 11689
s 8058
= 169 11691
imp 11692 89
all 11693
imp 11694 89
* 1 11691
+ 11696 17
= 127 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11695 11702
imp 11703 89
= 7 11691
imp 11705 89
all 11706
imp 11707 89
+ 11696 5
= 127 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11708 11714
imp 11715 89
imp 11716 104
imp 11704 11717
all 11718
= 375 685
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 683 11724
imp 11725 89
= 375 835
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 834 11731
imp 11732 89
imp 11733 104
imp 11726 11734
all 11735
all 11736
all 11737
spec 848 5 2200
spec 11738 1 11739
spec 846 0 11740
spec 11719 17 11741
spec 11690 51 11742
mp 1329 11743 2200
mp 252 11744 2200
intro 11745
mp 1329 2200 2200
intro 11747
intro 11748
mp 1331 2200 11749
intro 11750
dne 11751
mp 1329 11746 11752
intro 11753
mp 443 2200 2200
intro 11755
intro 11756
mp 1331 2200 11757
intro 11758
dne 11759
mp 443 11754 11760
intro 11761
mp 1332 2200 2200
intro 11763
intro 11764
mp 1334 2200 11765
intro 11766
dne 11767
mp 1332 11762 11768
intro 11769
mp 1334 2200 11639
intro 11771
dne 11772
mp 252 11770 11773
intro 11774
mp 1335 11775 2200
mp 11664 2200 11776
intro 11777
gen 11778
mp 1337 2200 11779
intro 11780
dne 11781
mp 11663 2200 11782
intro 11783
gen 11784
mp 1340 2200 11785
intro 11786
dne 11787
intro 11788
gen 11789
mp 1344 11662 11790
intro 11791
imp 204 89
spec 780 1 2200
spec 779 5 11794
mp 11793 11795 2200
mp 186 2200 11796
intro 11797
dne 11798
intro 11799
gen 11800
gen 11801
mp 1317 11792 11802
intro 11803
imp 440 1231
= 2 17
imp 11806 89
all 11807
imp 11808 89
= 1233 234
imp 326 1291
imp 11811 89
imp 11812 89
imp 11810 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11809 11827
imp 11828 89
imp 11805 11829
imp 11830 89
* 55 51
= 11832 1
+ 0 5
= 11834 5
+ 0 17
= 11836 17
= 11832 5
= 374 0
imp 11839 89
all 11840
imp 11841 89
imp 11842 1231
= 2 112
imp 11844 89
all 11845
imp 11846 89
= 1233 375
imp 1070 1291
imp 11849 89
imp 11850 89
imp 11848 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11847 11865
imp 11866 89
imp 11843 11867
imp 11868 89
imp 11838 11869
imp 1402 11870
imp 455 11871
imp 1437 11872
imp 11837 11873
= 1233 112
= 336 0
imp 11876 89
all 11877
imp 11878 89
imp 11879 1231
= 2 127
imp 11881 89
all 11882
imp 11883 89
= 1233 337
imp 1796 1291
imp 11886 89
imp 11887 89
imp 11885 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11884 11902
imp 11903 89
imp 11880 11904
imp 11905 89
imp 1284 11906
imp 403 11907
imp 1282 11908
imp 2229 11909
imp 11875 11910
all 11911
+ 0 127
= 11913 127
= 297 0
imp 11915 89
all 11916
imp 11917 89
imp 11918 1231
= 2 234
imp 11920 89
all 11921
imp 11922 89
= 1233 298
imp 1503 1291
imp 11925 89
imp 11926 89
imp 11924 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11923 11941
imp 11942 89
imp 11919 11943
imp 11944 89
imp 1284 11945
imp 5592 11946
imp 1282 11947
imp 1258 11948
imp 11914 11949
all 11950
all 11951
= 2141 0
imp 11953 89
all 11954
imp 11955 89
imp 11956 1231
= 2 375
imp 11958 89
all 11959
imp 11960 89
= 1233 327
imp 2175 1291
imp 11963 89
imp 11964 89
imp 11962 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11961 11979
imp 11980 89
imp 11957 11981
imp 11982 89
imp 1284 11983
imp 403 11984
imp 1282 11985
imp 326 11986
imp 11810 11987
all 11988
all 11989
all 11990
= 1097 0
imp 11992 89
all 11993
imp 11994 89
imp 11995 1102
= 2 337
imp 11997 89
all 11998
imp 11999 89
= 1233 253
imp 1282 1190
imp 12002 89
imp 12003 89
imp 1147 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12000 12021
imp 12022 89
imp 11996 12023
imp 12024 89
imp 1096 12025
imp 403 12026
imp 1282 12027
imp 1070 12028
imp 11848 12029
all 12030
all 12031
all 12032
all 12033
spec 5481 0 5482
spec 12034 51 12035
spec 11991 5 12036
spec 11952 1 12037
spec 11912 51 12038
spec 11874 1 12039
spec 3 5 2200
mp 11835 12040 12041
mp 987 12042 2200
mp 455 12043 2200
mp 987 12044 2200
* 238 51
= 12046 1
= 12046 52
refl 11832
law 12049
subst 12048 55 1 9904 12050
subst 12047 52 1 5498 12051
mp 11833 12045 12052
mp 11831 2200 12053
intro 12054
gen 12055
mp 1030 5242 12056
intro 12057
dne 12058
gen 12059
mp 1313 11804 12060
intro 12061
spec 181 375 2200
= 2249 5
imp 12064 89
all 12065
imp 12066 89
= 2243 5
imp 12068 89
all 12069
imp 12070 89
imp 12067 12071
imp 2247 12072
= 2439 17
imp 12074 89
all 12075
imp 12076 89
= 2439 5
imp 12078 89
all 12079
imp 12080 89
imp 108 12081
imp 12077 12082
all 12083
spec 125 376 2200
spec 12084 234 12085
spec 12073 375 12086
mp 1101 12087 2200
mp 1108 12088 10537
mp 5401 12063 12089
intro 12090
dne 12091
intro 12092
mp 1103 2200 12093
+ 298 375
= 12095 327
imp 2860 4328
imp 12097 89
imp 12098 89
imp 2410 12099
imp 12100 89
imp 12101 89
imp 2175 12102
imp 12103 89
imp 12104 89
imp 12096 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
spec 1208 112 2200
+ 337 234
= 12118 298
= 1097 1478
imp 12120 89
all 12121
imp 12122 89
+ 1483 337
= 17 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12123 12129
imp 12130 89
imp 12131 89
imp 1475 12132
imp 12133 89
imp 12134 89
imp 252 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 8312 89
imp 5537 12144
imp 12145 89
imp 12146 89
imp 1538 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
imp 12152 89
imp 12119 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
spec 12114 17 2200
= 3738 337
= 2141 1513
imp 12164 89
all 12165
imp 12166 89
+ 1518 375
= 17 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
imp 12175 89
imp 1510 12176
imp 12177 89
imp 12178 89
imp 252 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 8304 89
imp 5592 12188
imp 12189 89
imp 12190 89
imp 1070 12191
imp 12192 89
imp 12193 89
imp 12187 12194
imp 12195 89
imp 12196 89
imp 12163 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
spec 12159 5 2200
spec 12200 1 2200
mp 1034 2200 2200
mp 1070 2200 2200
mp 1096 10877 2200
intro 12207
mp 1617 3083 12208
intro 12209
mp 1734 12206 12210
intro 12211
mp 1737 12205 12212
intro 12213
mp 1740 12204 12214
intro 12215
mp 12202 12203 12216
intro 12217
mp 12161 12162 12218
intro 12219
mp 12116 12117 12220
intro 12221
intro 12222
mp 1211 12094 12223
intro 12224
intro 12225
intro 12226
intro 12227
intro 12228
intro 12229
gen 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
gen 12236
mp 1226 12062 12237
intro 12238
imp 1368 89
all 12240
imp 12241 89
imp 1031 12242
all 12243
imp 1341 89
all 12245
imp 12246 89
ind 1031
spec 12245 51 2200
mp 455 12249 2200
intro 12250
mp 12247 12248 12251
imp 6712 89
all 12253
imp 12254 89
spec 12253 58 2200
* 296 112
s 12257
+ 12258 1
= 12259 6687
imp 12260 89
all 12261
imp 12262 89
+ 6692 12257
= 17 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
imp 12271 89
imp 6685 12272
imp 12273 89
imp 12274 89
imp 252 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 1402 12283
spec 1027 5 2200
spec 12284 1 12285
mp 987 12286 2200
mp 1025 12256 12287
intro 12288
mp 12255 2200 12289
intro 12290
gen 12291
mp 1030 2200 12292
intro 12293
dne 12294
intro 12295
gen 12296
mp 12244 12252 12297
mp 1032 12239 12298
intro 12299
* 296 127
s 12301
+ 12302 1
= 12303 6687
imp 12304 89
all 12305
imp 12306 89
+ 6692 12301
= 17 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12315 89
imp 6685 12316
imp 12317 89
imp 12318 89
imp 252 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
* 376 234
s 12328
+ 12329 1
= 12330 11029
imp 12331 89
all 12332
imp 12333 89
+ 11034 12328
= 17 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12334 12340
imp 12341 89
imp 12342 89
imp 11027 12343
imp 12344 89
imp 12345 89
imp 252 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
= 7 604
imp 12355 89
all 12356
imp 12357 89
* 1 604
+ 12359 5
= 375 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 12358 12365
imp 12366 89
imp 12367 272
imp 11024 12368
all 12369
all 12370
imp 12371 89
imp 12342 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 749 272
imp 11099 12380
all 12381
all 12382
imp 12383 89
imp 11117 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
* 373 17
= 327 908
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 906 12398
imp 12399 89
imp 12400 272
imp 900 12401
all 12402
all 12403
imp 12404 89
imp 896 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
all 12413
all 12414
spec 931 5 2200
spec 12415 1 12416
spec 929 373 12417
spec 12392 12393 12418
* 338 375
s 12420
+ 12421 1
= 12422 11104
imp 12423 89
all 12424
imp 12425 89
+ 11109 12420
= 17 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12426 12432
imp 12433 89
imp 12434 89
imp 11102 12435
imp 12436 89
imp 12437 89
imp 252 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
* 299 337
s 12447
+ 12448 1
= 12449 4120
imp 12450 89
all 12451
imp 12452 89
+ 4125 12447
= 17 12454
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 12453 12459
imp 12460 89
imp 12461 89
imp 4118 12462
imp 12463 89
imp 12464 89
imp 252 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
= 112 245
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 243 12478
imp 12479 89
= 234 284
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 282 12485
imp 12486 89
imp 11236 12487
imp 11099 12488
all 12489
all 12490
= 112 12427
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12426 12496
imp 12497 89
imp 12498 89
imp 12491 12499
imp 12500 89
imp 12501 89
imp 12480 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
spec 12471 5 2200
spec 12505 1 2200
= 237 11691
imp 12510 89
all 12511
imp 12512 89
+ 11696 51
= 127 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12513 12519
imp 12520 89
= 456 376
imp 12522 89
all 12523
imp 12524 89
= 456 338
imp 12526 89
all 12527
imp 12528 89
* 51 127
s 12530
= 7 12531
imp 12532 89
all 12533
imp 12534 89
* 1 12531
+ 12536 5
= 234 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12535 12542
imp 12543 89
imp 12544 11688
imp 12529 12545
spec 12370 0 2200
spec 12546 51 12547
spec 460 234 2200
mp 12525 12548 12549
mp 12521 12550 2200
mp 252 2200 12551
= 5 337
imp 12553 89
* 276 234
s 12555
= 275 12556
imp 12557 89
all 12558
imp 12559 89
* 1 12556
+ 12561 273
= 375 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12560 12567
imp 12568 89
= 4101 299
imp 12570 89
all 12571
imp 12572 89
= 3115 1043
imp 12574 89
all 12575
imp 12576 89
* 3114 375
s 12578
= 7 12579
imp 12580 89
all 12581
imp 12582 89
* 1 12579
+ 12584 5
= 337 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12583 12590
imp 12591 89
* 3114 127
s 12593
= 7 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 5
= 234 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
imp 12592 12607
imp 12577 12608
imp 915 12367
imp 4115 12610
all 12611
spec 12612 6 2200
spec 12609 58 12613
= 3115 6
imp 12615 89
all 12616
imp 12617 89
imp 11401 12618
spec 175 6 2200
spec 12619 337 12620
mp 369 12621 2200
mp 12573 12614 12622
= 374 327
imp 12624 89
all 12625
imp 12626 89
* 373 375
s 12628
= 7 12629
imp 12630 89
all 12631
imp 12632 89
* 1 12629
+ 12634 5
= 337 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
= 11352 12579
imp 12643 89
all 12644
imp 12645 89
+ 12584 10810
= 337 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12646 12652
imp 12653 89
imp 12642 12654
imp 12627 12655
* 276 337
s 12657
= 275 12658
imp 12659 89
all 12660
imp 12661 89
* 1 12658
+ 12663 273
= 298 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 12662 12669
imp 12670 89
imp 915 12671
imp 257 12672
all 12673
spec 12674 5 2200
spec 12656 1 12675
mp 369 12676 2200
all 12612
imp 1917 948
all 12679
all 12680
= 374 1043
imp 12682 89
all 12683
imp 12684 89
imp 842 12642
imp 12685 12686
imp 12681 12687
* 168 327
s 12689
= 7 12690
imp 12691 89
all 12692
imp 12693 89
* 1 12690
+ 12695 5
= 253 12696
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 12694 12701
imp 12702 89
imp 12703 915
imp 1583 12704
all 12705
all 12706
imp 12367 915
imp 4115 12708
imp 12707 12709
all 12710
* 168 253
s 12712
= 7 12713
imp 12714 89
all 12715
imp 12716 89
* 1 12713
+ 12718 5
= 1035 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12717 12724
imp 12725 89
imp 12726 947
imp 734 12727
all 12728
all 12729
imp 749 947
imp 955 12731
imp 12730 12732
all 12733
all 12734
* 168 1035
s 12736
= 7 12737
imp 12738 89
all 12739
imp 12740 89
* 1 12737
+ 12742 5
= 1156 12743
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
imp 12741 12748
imp 12749 89
= 253 742
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 740 12755
imp 12756 89
imp 12750 12757
imp 734 12758
all 12759
all 12760
= 298 861
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 859 12766
imp 12767 89
imp 12768 12703
imp 955 12769
imp 12761 12770
all 12771
all 12772
all 12773
* 168 1156
s 12775
= 7 12776
imp 12777 89
all 12778
imp 12779 89
* 1 12776
+ 12781 5
= 1119 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12780 12787
imp 12788 89
imp 12789 749
imp 734 12790
all 12791
all 12792
imp 962 12726
imp 955 12794
imp 12793 12795
all 12796
all 12797
all 12798
all 12799
= 1148 940
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 938 12805
imp 12806 89
imp 12807 749
imp 734 12808
all 12809
all 12810
= 1156 742
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 740 12816
imp 12817 89
imp 962 12818
imp 955 12819
imp 12811 12820
all 12821
all 12822
all 12823
all 12824
all 12825
spec 971 234 2200
spec 12826 127 12827
spec 12800 112 12828
spec 12774 17 12829
spec 12735 338 12830
spec 12711 5 12831
spec 12688 1 12832
mp 12678 12833 2200
mp 11024 12834 2200
mp 272 12835 2200
mp 12367 12677 12836
mp 12569 12623 12837
intro 12838
= 25 298
imp 12840 89
all 12841
imp 12842 89
imp 2861 89
imp 12844 11401
imp 121 12845
spec 210 5 2200
spec 12846 337 12847
= 374 6
imp 12849 89
all 12850
imp 12851 89
imp 12852 121
spec 492 5 2200
spec 12853 337 12854
mp 11024 12855 2200
mp 12843 12848 12856
mp 12554 12857 2200
mp 369 12839 12858
mp 291 2200 12859
intro 12860
* 6 17
s 12862
+ 12863 1
s 6
* 12865 127
s 12866
= 12864 12867
imp 12868 89
all 12869
imp 12870 89
* 1 12867
+ 12872 12862
= 234 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12871 12878
imp 12879 89
subst 2205 5 337 2200 2791
+ 1045 1
* 1921 127
s 12883
= 12882 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 1044
= 234 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
= 7 6876
imp 12898 89
all 12899
imp 12900 89
* 1 6876
+ 12902 5
= 127 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12901 12908
imp 12909 89
= 1097 6876
imp 12911 89
all 12912
imp 12913 89
+ 12902 337
= 127 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
= 2243 6903
imp 12923 89
all 12924
imp 12925 89
* 1 6903
+ 12927 298
= 234 12928
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 12926 12933
imp 12934 89
= 7 6903
imp 12936 89
all 12937
imp 12938 89
+ 12927 5
= 234 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12939 12945
imp 12946 89
imp 12947 10620
imp 12935 12948
= 169 6930
imp 12950 89
all 12951
imp 12952 89
* 1 6930
+ 12954 17
= 375 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
= 7 6930
imp 12963 89
all 12964
imp 12965 89
+ 12954 5
= 375 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
imp 12974 104
imp 12962 12975
all 12976
= 169 12629
imp 12978 89
all 12979
imp 12980 89
+ 12634 17
= 337 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12981 12987
imp 12988 89
imp 12642 104
imp 12989 12990
all 12991
all 12992
= 298 685
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 683 12998
imp 12999 89
= 298 835
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 834 13005
imp 13006 89
imp 13007 104
imp 13000 13008
all 13009
all 13010
all 13011
spec 848 112 2200
spec 13012 17 13013
spec 12993 337 13014
spec 12977 375 13015
spec 12949 1 13016
* 299 234
s 13018
= 1097 13019
imp 13020 89
all 13021
imp 13022 89
* 1 13019
+ 13024 337
= 375 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13023 13030
imp 13031 89
= 2243 299
imp 13033 89
all 13034
imp 13035 89
= 2439 1043
imp 13037 89
all 13038
imp 13039 89
* 1043 375
s 13041
= 7 13042
imp 13043 89
all 13044
imp 13045 89
* 1 13042
+ 13047 5
= 337 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13046 13053
imp 13054 89
imp 13055 12947
imp 13040 13056
spec 12612 337 2200
spec 13057 375 13058
spec 92 338 2200
mp 13036 13059 13060
mp 13032 13061 2200
mp 12922 13017 13062
= 169 648
imp 13064 89
all 13065
imp 13066 89
* 1 648
+ 13068 17
= 234 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13067 13074
imp 13075 89
subst 13076 5 337 2200 2200
mp 12910 13063 13077
subst 12897 375 1 13078 2200
subst 12880 337 5 12881 13079
mp 291 2200 13080
intro 13081
mp 12554 12861 13082
intro 13083
dne 13084
intro 13085
intro 13086
gen 13087
gen 13088
mp 11027 2200 13089
mp 12342 13090 2200
intro 13091
mp 12345 12552 13092
intro 13093
mp 12348 12509 13094
intro 13095
mp 12507 12508 13096
intro 13097
intro 13098
mp 12371 2200 2200
intro 13100
intro 13101
mp 12373 2200 13102
intro 13103
dne 13104
mp 12371 13099 13105
intro 13106
mp 12342 2200 2200
intro 13108
intro 13109
mp 12373 2200 13110
intro 13111
dne 13112
mp 12342 13107 13113
intro 13114
mp 12374 13115 2200
mp 12473 2200 13116
intro 13117
gen 13118
mp 12376 2200 13119
intro 13120
dne 13121
mp 12446 2200 13122
intro 13123
gen 13124
mp 12379 12419 13125
intro 13126
dne 13127
intro 13128
mp 896 2200 2200
intro 13130
intro 13131
mp 977 2200 13132
intro 13133
dne 13134
mp 896 13129 13135
intro 13136
mp 975 2200 2200
intro 13138
intro 13139
mp 977 2200 13140
intro 13141
dne 13142
mp 975 13137 13143
intro 13144
mp 978 2200 2200
intro 13146
intro 13147
mp 980 2200 13148
intro 13149
dne 13150
mp 978 13145 13151
intro 13152
mp 980 2200 11639
intro 13154
dne 13155
mp 252 13153 13156
intro 13157
mp 981 13158 2200
mp 12354 2200 13159
intro 13160
gen 13161
mp 983 2200 13162
intro 13163
dne 13164
mp 12327 2200 13165
intro 13166
gen 13167
mp 986 2200 13168
intro 13169
dne 13170
intro 13171
gen 13172
gen 13173
mp 1028 12300 13174
intro 13175
* 373 337
s 13177
= 7 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 5
= 298 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
imp 13191 89
all 13192
imp 947 89
all 13194
imp 13195 89
= 253 265
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 263 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
all 13206
spec 559 375 2200
spec 13207 234 13208
spec 13196 5 13209
= 169 13178
imp 13211 89
all 13212
imp 13213 89
+ 13183 17
= 298 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 13214 13220
imp 13221 89
* 335 298
s 13223
= 7 13224
imp 13225 89
all 13226
imp 13227 89
* 1 13224
+ 13229 5
= 327 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13228 13235
imp 13236 89
* 335 375
s 13238
= 169 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 17
= 337 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
= 7 13239
imp 13253 89
all 13254
imp 13255 89
+ 13244 5
= 337 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 104
imp 13252 13265
* 296 337
s 13267
= 169 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 17
= 298 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
= 7 13268
imp 13282 89
all 13283
imp 13284 89
+ 13273 5
= 298 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13285 13291
imp 13292 89
imp 13293 104
imp 13281 13294
all 13295
* 373 298
s 13297
= 169 13298
imp 13299 89
all 13300
imp 13301 89
* 1 13298
+ 13303 17
= 327 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13302 13309
imp 13310 89
= 7 13298
imp 13312 89
all 13313
imp 13314 89
+ 13303 5
= 327 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13315 13321
imp 13322 89
imp 13323 104
imp 13311 13324
all 13325
all 13326
= 253 685
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 683 13332
imp 13333 89
= 253 835
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 834 13339
imp 13340 89
imp 13341 104
imp 13334 13342
all 13343
all 13344
all 13345
spec 848 234 2200
spec 13346 127 13347
spec 13327 17 13348
spec 13296 1 13349
spec 13266 5 13350
imp 13237 13264
imp 1577 13352
imp 900 12704
all 13354
spec 13355 17 2200
spec 13353 1 13356
mp 1911 13357 2200
mp 13191 13358 2200
mp 11351 13351 13359
mp 11527 13360 2200
subst 13237 1 5 13361 2200
mp 13222 2200 13362
intro 13363
gen 13364
mp 13193 13210 13365
intro 13366
dne 13367
intro 13368
intro 13369
intro 13370
gen 13371
gen 13372
gen 13373
gen 13374
gen 13375
gen 13376
gen 13377
mp 972 13176 13378
intro 13379
imp 587 508
imp 469 13381
all 13382
+ 234 17
+ 13384 1
= 13385 5
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13383 13390
imp 13391 89
imp 13392 89
imp 469 13393
imp 13394 89
imp 13395 89
all 13396
+ 1771 1
= 13398 5
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 511 13403
imp 13404 89
imp 13405 89
imp 469 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
spec 521 113 2200
spec 13411 5 13412
imp 947 272
imp 1372 13414
all 13415
all 13416
imp 13417 89
imp 1425 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 915 868
imp 900 13427
all 13428
all 13429
imp 13430 89
all 13431
= 2380 5
imp 13433 89
all 13434
imp 13435 89
imp 4237 508
imp 469 13437
all 13438
= 1104 5
imp 13440 89
all 13441
imp 13442 89
imp 947 868
imp 1372 13444
all 13445
all 13446
imp 13447 89
all 13448
imp 13449 89
imp 13443 13450
imp 13439 13451
imp 469 13452
imp 12703 868
imp 734 13454
all 13455
all 13456
imp 13457 89
all 13458
imp 13459 89
imp 12067 13460
imp 511 13461
imp 469 13462
all 13463
= 1035 742
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 740 13469
imp 13470 89
imp 13471 868
imp 734 13472
all 13473
all 13474
imp 13475 89
all 13476
imp 13477 89
imp 11397 13478
imp 511 13479
imp 469 13480
all 13481
all 13482
spec 881 127 2200
spec 13483 112 13484
spec 13464 17 13485
spec 13453 1 13486
mp 469 13487 2200
mp 13383 13488 2200
= 2380 13384
imp 13490 89
all 13491
imp 13492 89
= 1104 1771
imp 13494 89
all 13495
imp 13496 89
imp 13402 13443
imp 13497 13498
= 2249 17
imp 13500 89
all 13501
imp 13502 89
imp 108 12067
imp 13503 13504
all 13505
spec 125 127 2200
spec 13506 8190 13507
spec 13499 1 13508
= 8190 8190
spec 13491 5 2200
refl 8190
law 13512
mp 13510 13511 13513
intro 13514
mp 13493 13509 13515
mp 13389 13516 2200
mp 13436 13489 13517
imp 12703 272
imp 369 13519
all 13520
all 13521
imp 13522 89
imp 2217 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
= 336 12258
imp 13532 89
all 13533
imp 13534 89
* 1 12258
+ 13536 127
= 5 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
= 127 12360
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 12358 13549
imp 13550 89
= 112 12360
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 12358 13556
imp 13557 89
imp 13551 13558
imp 1372 13559
all 13560
all 13561
imp 13562 89
imp 13544 13563
imp 13564 89
imp 13565 89
all 13566
imp 4237 639
imp 469 13568
all 13569
= 8 375
imp 13571 89
all 13572
imp 13573 89
imp 13574 720
imp 469 13575
all 13576
* 376 127
s 13578
= 169 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 17
= 5 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
= 234 742
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
imp 740 13597
imp 13598 89
imp 13599 756
imp 369 13600
all 13601
all 13602
imp 13603 89
imp 13592 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 504 13609
imp 13577 13610
imp 716 13611
imp 504 591
imp 469 13613
all 13614
= 5 11520
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 11519 13620
imp 13621 89
= 375 908
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 906 13627
imp 13628 89
= 112 908
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 906 13634
imp 13635 89
imp 13629 13636
imp 734 13637
all 13638
all 13639
imp 13640 89
imp 13622 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 587 13646
imp 13615 13647
imp 583 13648
all 13649
spec 772 1 2200
spec 771 5 13651
spec 13650 112 13652
spec 13612 17 13653
mp 465 13654 2200
mp 13570 13655 2200
= 13398 17
imp 13657 89
all 13658
imp 13659 89
= 113 1771
imp 13661 89
all 13662
imp 13663 89
= 128 4398
imp 13665 89
all 13666
imp 13667 89
+ 4398 1
= 13669 5
imp 13670 89
all 13671
imp 13672 89
imp 13673 853
imp 13668 13674
= 2380 17
imp 13676 89
all 13677
imp 13678 89
imp 108 13436
imp 13679 13680
all 13681
spec 125 17 2200
spec 13682 13384 13683
spec 13675 5 13684
+ 17 234
= 13686 13384
spec 13662 234 2200
+ 1 112
= 113 13689
spec 15 17 2200
spec 13690 234 13691
mp 13687 13688 13692
intro 13693
mp 13664 13685 13694
mp 13660 13695 2200
mp 117 13656 13696
imp 12726 272
imp 331 13698
all 13699
all 13700
imp 13701 89
imp 2362 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
spec 13708 1 2200
imp 947 13558
imp 1372 13712
all 13713
all 13714
imp 13715 89
imp 13544 13716
imp 13717 89
spec 13526 17 2200
mp 13544 2200 2200
= 234 12635
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 12633 13725
imp 13726 89
= 127 12635
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 12633 13732
imp 13733 89
imp 13727 13734
imp 3977 13735
= 234 908
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 906 13741
imp 13742 89
imp 13629 13743
imp 331 13744
all 13745
spec 13746 5 2200
spec 13736 1 13747
mp 1372 13748 2200
* 373 327
s 13750
= 7 13751
imp 13752 89
all 13753
imp 13754 89
* 1 13751
+ 13756 5
= 253 13757
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
imp 13755 13762
imp 13763 89
imp 13764 13727
imp 3977 13765
imp 12726 13629
imp 331 13767
all 13768
spec 13769 5 2200
spec 13766 1 13770
mp 1372 13771 2200
mp 947 13772 2200
mp 13551 13749 13773
intro 13774
intro 13775
gen 13776
gen 13777
mp 13715 13720 13778
intro 13779
mp 13718 13719 13780
intro 13781
mp 13528 13711 13782
intro 13783
intro 13784
mp 13562 2200 2200
intro 13786
intro 13787
mp 13564 2200 13788
intro 13789
dne 13790
mp 13562 13785 13791
intro 13792
intro 13720
intro 13794
mp 13564 2200 13795
intro 13796
dne 13797
mp 13544 13793 13798
intro 13799
mp 13565 13800 2200
mp 13710 2200 13801
intro 13802
gen 13803
mp 13567 13697 13804
intro 13805
dne 13806
mp 13531 2200 13807
intro 13808
gen 13809
mp 13432 13518 13810
intro 13811
dne 13812
intro 13813
mp 13389 2200 2200
intro 13815
intro 13816
mp 13391 2200 13817
intro 13818
dne 13819
mp 13389 13814 13820
intro 13821
mp 13383 2200 2200
intro 13823
intro 13824
mp 13391 2200 13825
intro 13826
dne 13827
mp 13383 13822 13828
intro 13829
mp 13392 2200 2200
intro 13831
intro 13832
mp 13394 2200 13833
intro 13834
dne 13835
mp 13392 13830 13836
intro 13837
mp 469 2200 2200
intro 13839
intro 13840
mp 13394 2200 13841
intro 13842
dne 13843
mp 469 13838 13844
intro 13845
mp 13395 13846 2200
mp 13426 2200 13847
intro 13848
gen 13849
mp 13397 13413 13850
intro 13851
dne 13852
gen 13853
gen 13854
gen 13855
gen 13856
mp 932 13380 13857
intro 13858
= 169 127
imp 13860 89
all 13861
imp 13862 89
imp 915 13558
imp 13863 13864
all 13865
all 13866
imp 13867 89
all 13868
imp 13869 89
imp 504 13870
all 13871
spec 13871 5 2200
spec 92 5 2200
mp 5251 13873 13874
intro 13875
= 169 335
imp 13877 89
all 13878
imp 13879 89
imp 13880 13864
all 13881
all 13882
imp 13883 89
all 13884
imp 13885 89
imp 646 13886
imp 13871 13887
all 13888
imp 440 869
all 13890
all 13891
imp 13892 89
all 13893
imp 13894 89
imp 11809 13895
ind 13871
= 0 265
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 263 13902
imp 13903 89
imp 12367 13904
imp 440 13905
all 13906
all 13907
spec 13893 0 2200
spec 181 5 2200
imp 97 11401
imp 11842 13911
spec 11406 0 11407
spec 13912 5 13913
mp 440 13914 2200
spec 97 5 2200
mp 11809 13915 13916
mp 5246 13910 13917
intro 13918
dne 13919
intro 13920
intro 13921
gen 13922
gen 13923
mp 13908 13909 13924
intro 13925
intro 13926
mp 13896 13897 13927
mp 504 2200 2200
= 169 296
imp 13930 89
all 13931
imp 13932 89
imp 947 756
imp 13933 13934
all 13935
all 13936
imp 13937 89
all 13938
imp 13939 89
imp 12642 89
all 13941
imp 915 89
all 13943
imp 13944 89
= 327 265
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 263 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
all 13955
spec 559 234 2200
spec 13956 127 13957
spec 13945 5 13958
imp 12703 13636
imp 991 13960
all 13961
all 13962
imp 13963 89
all 13964
imp 13965 89
* 335 234
s 13967
= 169 13968
imp 13969 89
all 13970
imp 13971 89
* 1 13968
+ 13973 17
= 5 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13972 13979
imp 13980 89
imp 13743 13636
imp 900 13982
all 13983
all 13984
imp 13985 89
imp 13981 13986
imp 13987 89
imp 13988 89
all 13989
= 456 234
imp 13991 89
all 13992
imp 13993 89
= 59 375
imp 13995 89
all 13996
imp 13997 89
imp 4237 13998
imp 469 13999
all 14000
* 296 375
s 14002
= 169 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 17
= 5 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
= 375 940
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 938 14021
imp 14022 89
= 112 940
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 938 14028
imp 14029 89
imp 14023 14030
imp 1372 14031
all 14032
all 14033
imp 14034 89
imp 14016 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 4237 14040
imp 14001 14041
imp 13994 14042
= 456 375
imp 14044 89
all 14045
imp 14046 89
= 59 337
imp 14048 89
all 14049
imp 14050 89
imp 504 14051
imp 469 14052
all 14053
= 5 13215
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 13214 14059
imp 14060 89
= 337 12696
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 12694 14066
imp 14067 89
= 112 12696
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 12694 14073
imp 14074 89
imp 14068 14075
imp 734 14076
all 14077
all 14078
imp 14079 89
imp 14061 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 13574 14085
imp 14054 14086
imp 14047 14087
all 14088
= 298 742
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 740 14094
imp 14095 89
imp 14096 756
imp 734 14097
all 14098
all 14099
imp 14100 89
imp 730 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 504 14106
imp 723 14107
imp 716 14108
all 14109
all 14110
spec 772 5 2200
spec 14111 112 14112
spec 14089 17 14113
spec 14043 1 14114
mp 583 14115 2200
= 8 337
imp 14117 89
all 14118
imp 14119 89
imp 14120 13998
imp 469 14121
spec 14122 1 2200
mp 469 14123 2200
imp 13436 108
imp 3394 14125
spec 125 1 2200
spec 124 112 14127
spec 14126 234 14128
mp 587 14129 2200
mp 3671 14130 2200
mp 13574 14124 14131
intro 14132
intro 14133
gen 14134
mp 594 14116 14135
= 2249 127
imp 14137 89
all 14138
imp 14139 89
imp 11397 108
imp 12843 14141
spec 124 375 14127
spec 14142 112 14143
* 335 337
s 14145
= 7 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 5
= 298 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
= 8 298
imp 14160 89
all 14161
imp 14162 89
imp 14159 14163
= 8 327
imp 14165 89
all 14166
imp 14167 89
imp 947 14168
all 14169
= 8 253
imp 14171 89
all 14172
imp 14173 89
imp 13203 14174
all 14175
all 14176
spec 777 375 2200
spec 14177 234 14178
spec 14170 17 14179
spec 14164 1 14180
mp 12642 14181 2200
mp 14120 14144 14182
mp 14140 14183 2200
mp 587 14136 14184
imp 12726 14030
imp 6682 14186
all 14187
all 14188
imp 14189 89
all 14190
imp 14191 89
spec 14190 1 2200
= 5 234
imp 14194 89
= 374 337
imp 14196 89
all 14197
imp 14198 89
= 375 13316
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 13315 14204
imp 14205 89
= 127 13316
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 13315 14211
imp 14212 89
imp 14206 14213
imp 14199 14214
= 234 12696
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 12694 14220
imp 14221 89
imp 14068 14222
imp 369 14223
all 14224
spec 14225 5 2200
spec 14215 1 14226
mp 900 14227 2200
* 373 253
s 14229
= 7 14230
imp 14231 89
all 14232
imp 14233 89
* 1 14230
+ 14235 5
= 1035 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14234 14241
imp 14242 89
imp 14243 14206
imp 14199 14244
imp 12750 14068
imp 369 14246
all 14247
spec 14248 5 2200
spec 14245 1 14249
mp 900 14250 2200
mp 12703 14251 2200
mp 13743 14228 14252
intro 14253
spec 12846 234 12847
spec 12853 234 12854
mp 991 14256 2200
mp 2150 14255 14257
mp 14195 14258 2200
mp 900 14254 14259
mp 13636 2200 14260
intro 14261
* 6 298
s 14263
= 169 14264
imp 14265 89
all 14266
imp 14267 89
* 1 14264
+ 14269 17
= 127 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14268 14275
imp 14276 89
subst 2205 5 234 2200 2791
* 376 327
s 14279
= 7 14280
imp 14281 89
all 14282
imp 14283 89
* 1 14280
+ 14285 5
= 253 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14284 14291
imp 14292 89
* 338 298
s 14294
= 7 14295
imp 14296 89
all 14297
imp 14298 89
* 1 14295
+ 14300 5
= 127 14301
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 14299 14306
imp 14307 89
= 336 14280
imp 14309 89
all 14310
imp 14311 89
+ 14285 127
= 253 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 14312 14318
imp 14319 89
* 338 253
s 14321
= 297 14322
imp 14323 89
all 14324
imp 14325 89
* 1 14322
+ 14327 234
= 1035 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14326 14333
imp 14334 89
= 7 14322
imp 14336 89
all 14337
imp 14338 89
+ 14327 5
= 1035 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14339 14345
imp 14346 89
imp 14347 5631
imp 14335 14348
* 299 1035
s 14350
= 169 14351
imp 14352 89
all 14353
imp 14354 89
* 1 14351
+ 14356 17
= 1156 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14355 14362
imp 14363 89
= 7 14351
imp 14365 89
all 14366
imp 14367 89
+ 14356 5
= 1156 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 104
imp 14364 14377
all 14378
* 373 1156
s 14380
= 169 14381
imp 14382 89
all 14383
imp 14384 89
* 1 14381
+ 14386 17
= 1119 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
= 7 14381
imp 14395 89
all 14396
imp 14397 89
+ 14386 5
= 1119 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14406 104
imp 14394 14407
all 14408
all 14409
= 1148 685
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 683 14415
imp 14416 89
= 1148 835
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 834 14422
imp 14423 89
imp 14424 104
imp 14417 14425
all 14426
all 14427
all 14428
spec 848 327 2200
spec 14429 298 14430
spec 14410 234 14431
spec 14379 112 14432
spec 14349 1 14433
mp 14320 14434 2200
mp 14293 14435 2200
subst 14308 112 1 14436 2200
intro 14437
* 6 253
s 14439
= 169 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 17
= 1035 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
subst 10660 234 5 14278 10721
subst 14453 5 234 14454 2200
mp 14293 14438 14455
subst 14277 234 5 14278 14456
mp 13636 2200 14457
intro 14458
mp 14195 14262 14459
intro 14460
dne 14461
intro 14462
intro 14463
gen 14464
gen 14465
mp 13963 14193 14466
intro 14467
intro 14468
mp 13985 2200 2200
intro 14470
intro 14471
mp 13987 2200 14472
intro 14473
dne 14474
mp 13985 14469 14475
intro 14476
mp 13981 2200 2200
intro 14478
intro 14479
mp 13987 2200 14480
intro 14481
dne 14482
mp 13981 14477 14483
intro 14484
mp 13988 14485 2200
mp 14192 2200 14486
intro 14487
gen 14488
mp 13990 14185 14489
intro 14490
dne 14491
mp 13966 2200 14492
intro 14493
gen 14494
mp 13942 13959 14495
intro 14496
dne 14497
mp 13940 2200 14498
intro 14499
gen 14500
mp 13869 13929 14501
intro 14502
dne 14503
intro 14504
= 25 168
imp 14506 89
all 14507
imp 14508 89
imp 186 108
imp 14509 14510
spec 124 193 14127
spec 14511 17 14512
spec 102 1 2200
mp 102 14513 14514
mp 646 14515 2200
mp 504 14505 14516
intro 14517
intro 14518
gen 14519
mp 13889 13928 14520
mp 13872 13876 14521
intro 14522
intro 14523
intro 14524
gen 14525
gen 14526
gen 14527
gen 14528
mp 882 13859 14529
intro 14530
+ 693 5
= 14532 234
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 834 14537
imp 14538 89
+ 693 17
= 14540 234
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 683 14545
imp 14546 89
= 374 13968
imp 14548 89
all 14549
imp 14550 89
* 13968 1
+ 14552 112
= 14553 375
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14551 14558
imp 14559 89
= 7 13968
imp 14561 89
all 14562
imp 14563 89
+ 14552 5
= 14565 375
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14564 14570
imp 14571 89
imp 14572 2861
imp 14560 14573
* 14003 1
+ 14575 17
= 14576 337
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
imp 14007 14581
imp 14582 89
= 7 14003
imp 14584 89
all 14585
imp 14586 89
+ 14575 5
= 14588 337
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14587 14593
imp 14594 89
imp 14595 104
imp 14583 14596
all 14597
= 805 298
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 804 14603
imp 14604 89
= 528 298
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 526 14610
imp 14611 89
imp 14612 104
imp 14605 14613
all 14614
all 14615
spec 824 127 2200
spec 14616 258 14617
spec 14598 5 14618
spec 14574 1 14619
+ 13973 5
= 375 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14564 14626
imp 14627 89
imp 14628 14572
* 736 1
+ 14630 5
= 14631 337
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 740 14636
imp 14637 89
imp 749 14638
all 14639
= 298 265
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 263 14645
imp 14646 89
= 542 298
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 263 14652
imp 14653 89
imp 14647 14654
all 14655
all 14656
spec 829 127 2200
spec 14657 112 14658
spec 14640 17 14659
spec 14629 5 14660
mp 692 14661 2200
mp 14547 14620 14662
spec 14629 1 14660
mp 842 14664 2200
mp 14539 14663 14665
intro 14666
intro 14667
gen 14668
gen 14669
gen 14670
gen 14671
gen 14672
mp 849 14531 14673
intro 14674
mp 263 2200 2200
intro 14676
intro 14677
mp 271 2200 14678
intro 14679
dne 14680
mp 263 2200 14681
mp 269 2200 2200
intro 14683
intro 14684
mp 271 2200 14685
intro 14686
dne 14687
spec 14542 1 2200
* 651 5
+ 14690 17
= 14691 1
subst 10725 127 265 2200 10863
= 14691 42
= 693 684
spec 66 259 2200
spec 14695 1 14696
refl 542
law 14698
subst 14694 541 264 14697 14699
subst 14692 265 127 14693 14700
mp 543 14689 14701
intro 14702
mp 14544 2200 14703
intro 14704
gen 14705
mp 268 14688 14706
intro 14707
dne 14708
mp 546 14682 14709
intro 14710
intro 14711
gen 14712
gen 14713
gen 14714
gen 14715
mp 830 14675 14716
intro 14717
imp 791 89
all 14719
+ 786 17
= 787 14721
= 10839 13689
imp 14723 5541
spec 10847 17 10848
spec 14724 786 14725
+ 8030 127
= 14727 1
+ 6870 112
+ 8030 112
= 14729 14730
imp 504 2861
imp 121 14732
spec 214 5 2200
spec 14733 1 14734
= 374 296
imp 14736 89
all 14737
imp 14738 89
+ 1376 112
= 14740 375
+ 6870 127
= 14742 375
imp 14743 204
imp 14741 14744
imp 3736 14745
+ 377 127
= 14747 337
+ 8433 234
= 14749 337
imp 14750 204
imp 14748 14751
imp 3874 14752
all 14753
= 2141 299
imp 14755 89
all 14756
imp 14757 89
+ 339 234
= 14759 298
+ 8273 17
= 14761 298
imp 14762 204
imp 14760 14763
imp 14758 14764
all 14765
all 14766
+ 300 112
= 14768 327
* 299 1
+ 14770 17
= 14771 327
imp 14772 204
imp 14769 14773
imp 4719 14774
all 14775
all 14776
all 14777
= 787 253
= 790 253
imp 14780 204
imp 14779 14781
imp 785 14782
all 14783
all 14784
all 14785
all 14786
spec 799 234 2200
spec 14787 127 14788
spec 14778 17 14789
spec 14767 112 14790
spec 14754 1 14791
spec 14746 5 14792
mp 14739 14793 2200
mp 791 14794 2200
mp 788 14795 2200
mp 108 14735 14796
= 14727 375
= 14729 375
imp 14799 504
imp 14798 14800
imp 4396 14801
+ 377 234
= 14803 337
+ 8433 127
= 14805 337
imp 14806 204
imp 14804 14807
imp 4526 14808
all 14809
+ 339 375
= 14811 298
imp 14812 14763
imp 4625 14813
all 14814
all 14815
spec 14778 112 14789
spec 14816 17 14817
spec 14810 5 14818
spec 14802 1 14819
mp 785 14820 2200
mp 788 14821 2200
mp 791 14822 2200
mp 204 14797 14823
subst 2205 5 1 14824 2791
subst 2899 1 5 14825 3051
refl 14721
law 14827
subst 14731 5 1 14826 14828
= 1 14740
refl 790
law 14831
subst 14830 790 234 2200 14832
subst 10709 790 14721 14829 14833
subst 14728 234 14721 14834 2200
mp 14722 14726 14835
mp 4215 2200 14836
intro 14837
gen 14838
mp 14720 2200 14839
intro 14840
dne 14841
mp 37 2200 14842
intro 14843
gen 14844
mp 808 2200 14845
intro 14846
dne 14847
intro 14848
mp 816 2200 2200
intro 14850
intro 14851
mp 818 2200 14852
intro 14853
dne 14854
mp 816 14849 14855
intro 14856
mp 526 2200 2200
intro 14858
intro 14859
mp 818 2200 14860
intro 14861
dne 14862
mp 526 14857 14863
intro 14864
mp 819 14865 2200
intro 14866
mp 809 2200 2200
intro 14868
intro 14869
mp 811 2200 14870
intro 14871
dne 14872
mp 809 14867 14873
intro 14874
mp 804 2200 2200
intro 14876
intro 14877
mp 811 2200 14878
intro 14879
dne 14880
mp 804 14875 14881
intro 14882
mp 812 14883 2200
intro 14884
intro 14885
gen 14886
gen 14887
gen 14888
gen 14889
mp 825 14718 14890
intro 14891
s 14727
+ 14893 1
= 14894 14727
imp 14895 89
all 14896
imp 14897 89
spec 181 787 2200
+ 14740 1
= 14900 14727
imp 14901 89
all 14902
imp 14903 89
= 14894 14740
imp 14905 89
all 14906
imp 14907 89
+ 8033 234
s 14909
+ 14910 1
+ 8029 127
= 14911 14912
imp 14913 89
all 14914
imp 14915 89
+ 14912 1
= 14917 5
imp 14918 89
all 14919
imp 14920 89
= 14911 5
imp 14922 89
all 14923
imp 14924 89
imp 14921 14925
imp 14916 14926
* 338 127
+ 14928 375
s 14929
+ 14930 1
= 14931 17
imp 14932 89
all 14933
imp 14934 89
= 14931 5
imp 14936 89
all 14937
imp 14938 89
imp 108 14939
imp 14935 14940
all 14941
s 787
spec 125 14943 2200
spec 14942 790 14944
spec 14927 787 14945
+ 8030 296
+ 14947 1
= 14948 14740
imp 14949 89
all 14950
imp 14951 89
= 14894 14947
imp 14953 89
all 14954
imp 14955 89
+ 8033 376
= 14911 14957
imp 14958 89
all 14959
imp 14960 89
+ 14957 1
= 14962 5
imp 14963 89
all 14964
imp 14965 89
imp 14966 14925
imp 14961 14967
+ 786 335
spec 14942 14969 14944
spec 14968 790 14970
+ 8030 335
+ 14972 1
= 14973 14947
imp 14974 89
all 14975
imp 14976 89
= 14894 14972
imp 14978 89
all 14979
imp 14980 89
+ 8033 296
= 14911 14982
imp 14983 89
all 14984
imp 14985 89
+ 14982 1
= 14987 5
imp 14988 89
all 14989
imp 14990 89
imp 14991 14925
imp 14986 14992
+ 786 373
spec 14942 14994 14944
spec 14993 14969 14995
= 14943 14994
= 14893 1
imp 14998 14925
spec 110 14943 2200
spec 14999 14994 15000
= 1 14972
addS 786 112
law 15003
refl 14994
law 15005
subst 15002 14994 14943 15004 15006
mp 14997 15001 15007
mp 14981 14996 15008
+ 8030 1
= 15010 8030
imp 15011 89
all 15012
imp 15013 89
+ 8033 1
= 15015 8033
imp 15016 89
all 15017
imp 15018 89
+ 8033 5
= 14987 15020
imp 15021 89
all 15022
imp 15023 89
imp 4232 15024
imp 15019 15025
+ 14928 1
= 15027 14928
imp 15028 89
all 15029
imp 15030 89
+ 14928 17
+ 15032 1
+ 14928 5
= 15033 15034
imp 15035 89
all 15036
imp 15037 89
imp 108 15038
imp 15031 15039
all 15040
+ 13018 1
= 15042 112
imp 15043 89
all 15044
imp 15045 89
+ 13018 17
+ 15047 1
= 15048 135
imp 15049 89
all 15050
imp 15051 89
imp 108 15052
imp 15046 15053
all 15054
all 15055
spec 144 786 2200
spec 15056 786 15057
spec 15041 373 15058
spec 15026 335 15059
spec 92 786 2200
mp 15014 15060 15061
mp 785 15062 2200
mp 14977 15009 15063
mp 14956 14971 15064
+ 1376 1
= 15066 14740
imp 15067 89
all 15068
imp 15069 89
= 14948 1376
imp 15071 89
all 15072
imp 15073 89
= 14962 8029
imp 15075 89
all 15076
imp 15077 89
+ 8029 1
= 15079 5
imp 15080 89
all 15081
imp 15082 89
imp 15083 14966
imp 15078 15084
+ 14928 338
+ 15086 1
= 15087 17
imp 15088 89
all 15089
imp 15090 89
= 15087 5
imp 15092 89
all 15093
imp 15094 89
imp 108 15095
imp 15091 15096
all 15097
spec 125 14969 2200
spec 15098 789 15099
spec 15085 790 15100
* 296 168
+ 15102 1
= 15103 1376
imp 15104 89
all 15105
imp 15106 89
= 14948 15102
imp 15108 89
all 15109
imp 15110 89
* 376 373
= 14962 15112
imp 15113 89
all 15114
imp 15115 89
+ 15112 1
= 15117 5
imp 15118 89
all 15119
imp 15120 89
imp 15121 14966
imp 15116 15122
* 335 6
spec 15098 15124 15099
spec 15123 789 15125
= 14969 15124
= 14947 1
imp 15128 14966
spec 110 14969 2200
spec 15129 15124 15130
= 1 15102
mulS 335 5
law 15133
refl 15124
law 15135
subst 15132 15124 14969 15134 15136
mp 15127 15131 15137
mp 15111 15126 15138
= 15117 377
imp 15140 89
all 15141
imp 15142 89
imp 11401 15143
imp 11564 15144
= 1097 338
imp 15146 89
all 15147
imp 15148 89
+ 6873 1
= 15150 339
imp 15151 89
all 15152
imp 15153 89
imp 108 15154
imp 15149 15155
all 15156
* 299 17
+ 15158 1
= 15159 148
imp 15160 89
all 15161
imp 15162 89
imp 108 15163
imp 3941 15164
all 15165
all 15166
spec 157 335 2200
spec 15167 335 15168
spec 15157 6 15169
spec 15145 1 15170
mp 11560 15171 11598
mp 186 15172 2200
mp 15107 15139 15173
mp 15074 15101 15174
= 790 790
spec 15068 17 2200
mp 15176 15177 14832
intro 15178
mp 15070 15175 15179
mp 14952 15065 15180
mp 14908 14946 15181
= 790 787
= 14740 1
imp 15184 14921
spec 110 790 2200
spec 15185 787 15186
= 1 14727
refl 787
law 15189
subst 15188 787 234 2200 15190
subst 15184 234 787 15191 2200
mp 15183 15187 15192
mp 14904 15182 15193
mp 14898 14899 15194
intro 15195
mp 186 15196 11796
intro 15197
dne 15198
intro 15199
intro 15200
intro 15201
gen 15202
gen 15203
gen 15204
gen 15205
gen 15206
gen 15207
mp 800 14892 15208
intro 15209
imp 2899 89
spec 210 1 2200
spec 209 5 15212
imp 512 504
spec 206 5 2200
spec 15214 1 15215
mp 200 15216 2200
mp 204 15213 15217
imp 2861 121
spec 110 5 2200
spec 15219 1 15220
subst 2899 1 5 2200 3051
mp 104 15221 15222
mp 108 2200 15223
intro 15224
mp 15211 15218 15225
intro 15226
gen 15227
gen 15228
mp 781 15210 15229
intro 15230
+ 5 264
= 15232 127
spec 3392 264 2200
* 5 651
+ 17 15235
= 15236 1
= 25 42
spec 15 5 2200
spec 15238 264 15239
subst 15237 265 127 14693 15240
mp 15233 15234 15241
intro 15242
mp 3394 2200 15243
intro 15244
gen 15245
mp 268 14688 15246
intro 15247
dne 15248
intro 15249
gen 15250
gen 15251
gen 15252
gen 15253
mp 778 15231 15254
intro 15255
* 6 234
s 15257
* 15258 1
* 13968 17
s 15260
= 15259 15261
imp 15262 89
all 15263
imp 15264 89
imp 5054 15265
all 15266
imp 15267 89
all 15268
imp 204 591
imp 469 15270
all 15271
* 6 375
s 15273
* 15274 1
* 12629 17
s 15276
= 15275 15277
imp 15278 89
all 15279
imp 15280 89
imp 646 15281
all 15282
imp 15283 89
all 15284
imp 15285 89
imp 15272 15286
imp 583 15287
spec 665 17 2200
spec 15288 5 15289
mp 716 15290 2200
mp 723 15291 2200
+ 13973 112
= 5 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 14551 15298
imp 15299 89
imp 915 13636
imp 900 15301
all 15302
all 15303
imp 15304 89
imp 15300 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
s 14690
* 650 234
+ 15312 17
* 15311 15313
+ 234 15314
= 15315 685
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 683 15320
imp 15321 89
* 14003 112
s 15323
* 14002 337
+ 15325 127
* 15324 15326
+ 337 15327
= 15328 742
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
imp 740 15333
imp 15334 89
imp 749 15335
imp 734 15336
all 15337
all 15338
imp 15339 89
imp 15322 15340
imp 15341 89
s 541
* 258 127
+ 15344 5
* 15343 15345
+ 127 15346
spec 15308 15347 2200
= 25 650
imp 15349 89
all 15350
imp 15351 89
imp 121 12852
spec 175 5 2200
spec 15353 258 15354
= 128 650
imp 15356 89
all 15357
imp 15358 89
imp 13436 121
imp 3640 15360
= 128 17
imp 15362 89
all 15363
imp 15364 89
imp 108 853
imp 15365 15366
all 15367
spec 125 5 2200
spec 15368 112 15369
spec 15361 258 15370
mp 3361 15371 2200
+ 12530 1
= 15373 650
imp 15374 89
all 15375
imp 15376 89
= 128 12530
imp 15378 89
all 15379
imp 15380 89
* 51 234
= 2380 15382
imp 15383 89
all 15384
imp 15385 89
+ 15382 1
= 15387 5
imp 15388 89
all 15389
imp 15390 89
imp 15391 13436
imp 15386 15392
= 1104 17
imp 15394 89
all 15395
imp 15396 89
imp 108 13443
imp 15397 15398
all 15399
spec 125 112 2200
spec 15400 8058 15401
spec 15393 258 15402
= 112 8058
imp 5631 13436
spec 110 112 2200
spec 15405 8058 15406
= 1 12530
spec 56 112 2200
refl 8058
law 15410
subst 15408 8058 112 15409 15411
mp 15404 15407 15412
mp 15381 15403 15413
= 15387 786
imp 15415 89
all 15416
imp 15417 89
imp 13436 15418
imp 6732 15419
= 456 296
imp 15421 89
all 15422
imp 15423 89
+ 8055 1
= 15425 1376
imp 15426 89
all 15427
imp 15428 89
imp 108 15429
imp 15424 15430
all 15431
= 15425 148
imp 15433 89
all 15434
imp 15435 89
imp 108 15436
imp 716 15437
all 15438
all 15439
spec 157 51 2200
spec 15440 168 15441
spec 15432 112 15442
spec 15420 112 15443
mp 6728 15444 6741
spec 92 112 2200
mp 4887 15445 15446
mp 15377 15414 15447
mp 15359 15372 15448
mp 15352 15355 15449
mp 683 2200 15450
* 1 15345
+ 15452 127
* 15453 259
+ 15454 5
= 15347 15455
spec 15317 15453 2200
s 693
* 15458 15313
+ 234 15459
* 1 15313
+ 15461 234
* 15462 651
+ 15463 17
= 15460 15464
s 14552
* 13967 375
+ 15467 5
* 15466 15468
+ 375 15469
* 1 15468
+ 15471 375
* 15472 13968
+ 15473 5
= 15470 15474
all 15475
s 14575
* 14002 17
+ 15478 5
* 15477 15479
+ 17 15480
* 1 15479
+ 15482 17
* 15483 14003
+ 15484 5
= 15481 15485
all 15486
all 15487
spec 678 258 2200
spec 15488 127 15489
spec 15476 5 15490
spec 15465 1 15491
mp 15456 15457 15492
intro 15493
mp 15319 15451 15494
intro 15495
mp 15322 2200 15496
= 14630 15327
imp 15498 89
all 15499
imp 15500 89
* 13178 1
= 15502 5
imp 15503 89
all 15504
imp 15505 89
+ 298 5
= 15507 13215
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 13214 15512
imp 15513 89
imp 15506 15514
imp 13222 15515
+ 15467 112
* 15261 15517
= 169 13224
imp 15519 89
all 15520
imp 15521 89
+ 13229 17
= 327 15523
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 15522 15528
imp 15529 89
* 13224 1
= 15531 5
imp 15532 89
all 15533
imp 15534 89
+ 327 5
= 15536 15523
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 15522 15541
imp 15542 89
imp 15535 15543
imp 15530 15544
all 15545
= 169 13751
imp 15547 89
all 15548
imp 15549 89
+ 13756 17
= 253 15551
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15550 15556
imp 15557 89
* 13751 1
= 15559 5
imp 15560 89
all 15561
imp 15562 89
+ 253 5
= 15564 15551
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
imp 15550 15569
imp 15570 89
imp 15563 15571
imp 15558 15572
all 15573
all 15574
= 1035 685
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 683 15580
imp 15581 89
+ 1035 5
= 15583 685
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
imp 683 15588
imp 15589 89
imp 697 15590
imp 15582 15591
all 15592
all 15593
all 15594
spec 711 375 2200
spec 15595 234 15596
spec 15575 5 15597
spec 15546 1 15598
spec 15516 15518 15599
mp 749 15600 2200
= 14630 15324
imp 15602 89
all 15603
imp 15604 89
* 376 337
s 15606
* 15607 127
s 15608
= 15502 15609
imp 15610 89
all 15611
imp 15612 89
* 15609 5
= 15502 15614
imp 15615 89
all 15616
imp 15617 89
imp 15613 15618
= 15531 17
imp 15620 89
all 15621
imp 15622 89
= 15531 69
imp 15624 89
all 15625
imp 15626 89
imp 15623 15627
all 15628
spec 489 15258 2200
spec 15629 15261 15630
spec 15619 15517 15631
= 7 375
imp 15633 89
all 15634
imp 15635 89
* 6 337
s 15637
* 15638 1
= 15639 15609
imp 15640 89
all 15641
imp 15642 89
imp 15636 15643
spec 15644 5 2200
mp 734 15645 2200
mp 15605 15632 15646
mp 15501 15601 15647
intro 15648
intro 15649
gen 15650
gen 15651
mp 15339 15497 15652
intro 15653
mp 15342 15348 15654
intro 15655
mp 15310 2200 15656
intro 15657
gen 15658
mp 15269 15292 15659
intro 15660
dne 15661
intro 15662
intro 15663
intro 15664
gen 15665
gen 15666
gen 15667
gen 15668
mp 773 15256 15669
intro 15670
mp 683 2200 2200
intro 15672
intro 15673
mp 691 2200 15674
intro 15675
dne 15676
mp 683 2200 15677
mp 689 2200 2200
intro 15679
intro 15680
mp 691 2200 15681
intro 15682
dne 15683
+ 375 17
= 15685 15293
imp 15686 89
all 15687
imp 15688 89
= 14552 17
imp 15690 89
all 15691
+ 14008 127
= 1467 15693
imp 15694 89
all 15695
imp 15696 89
* 8 13968
+ 15698 112
= 15685 15699
spec 15695 8 2200
* 18 14003
+ 15702 127
= 13689 15703
* 5 13968
+ 15705 112
subst 10547 375 15706 2200 10656
* 17 14003
+ 15708 127
+ 15709 1
= 15710 15703
* 14003 5
= 1 15712
refl 14552
law 15714
subst 15713 14552 17 2200 15715
subst 4243 17 14552 15716 4245
+ 15709 15712
= 15718 1
* 1 8702
+ 5657 112
+ 8703 15721
+ 5 15722
+ 9230 15723
+ 15720 15724
+ 1 15725
= 1 15703
= 15703 1
+ 8703 5657
+ 5 15729
+ 9230 15730
+ 15720 15731
+ 1 15732
+ 15733 112
+ 8723 5659
+ 17 15735
+ 6557 15736
+ 9938 15737
+ 5 15738
+ 15739 127
= 15740 1
+ 15732 112
+ 1 15742
+ 15738 127
+ 5 15744
= 15745 8
= 15744 1
+ 15731 112
+ 15720 15748
+ 15737 127
+ 9938 15750
+ 9938 1
= 15751 15752
= 15750 1
+ 15730 112
+ 9230 15755
+ 15736 127
+ 6557 15757
+ 6557 1
= 15758 15759
= 15757 1
+ 15729 112
+ 5 15762
+ 15735 127
+ 17 15764
= 15765 25
+ 15735 1
+ 5659 1
+ 8723 15768
= 15767 15769
+ 8860 5
+ 15771 1
+ 8860 8
= 15772 15773
all 15774
spec 23 8703 2200
spec 15775 5657 15776
spec 15770 112 15777
refl 15763
law 15779
subst 15766 15762 15722 15778 15780
+ 15736 1
+ 17 15767
= 15782 15783
+ 112 8
= 159 15785
all 15786
spec 23 5 2200
spec 15787 15729 15788
spec 15784 112 15789
subst 15761 15763 15723 15781 15790
refl 15756
law 15792
subst 15760 15755 15723 15791 15793
+ 15737 1
+ 6557 15782
= 15795 15796
+ 6559 5
+ 15798 1
+ 6559 8
= 15799 15800
all 15801
spec 23 9230 2200
spec 15802 15730 15803
spec 15797 112 15804
subst 15754 15756 15724 15794 15805
refl 15749
law 15807
subst 15753 15748 15724 15806 15808
+ 15738 1
+ 9938 15795
= 15810 15811
+ 9945 5
+ 15813 1
+ 9945 8
= 15814 15815
all 15816
spec 23 15720 2200
spec 15817 15731 15818
spec 15812 112 15819
subst 15747 15749 15725 15809 15820
refl 15743
law 15822
subst 15746 15742 15725 15821 15823
+ 15739 1
+ 5 15810
= 15825 15826
spec 23 1 2200
spec 22 15732 15828
spec 15827 112 15829
subst 15741 15743 15726 15824 15830
= 15703 10839
= 15702 1
+ 8702 234
+ 51 15834
* 13 15835
+ 5 17
+ 8694 375
+ 51 15838
* 15837 15839
= 15840 1
+ 15720 9230
+ 1 15842
+ 15843 15730
+ 9938 6557
+ 5 15845
+ 15846 15736
= 15847 1
+ 15842 15730
+ 1 15849
+ 15845 15736
+ 5 15851
= 15852 8
+ 15845 1
+ 9938 15759
= 15854 15855
spec 15817 9230 15818
spec 15856 15730 15857
refl 15850
law 15859
subst 15853 15849 15732 15858 15860
+ 15846 1
+ 5 15854
= 15862 15863
spec 22 15842 15828
spec 15864 15730 15865
subst 15848 15850 15733 15861 15866
* 1 15835
* 5 15835
+ 15868 15869
* 5 15839
* 17 15839
+ 15871 15872
= 15873 1
+ 15843 15869
+ 15846 15872
= 15876 15862
= 15872 1
* 5 15834
+ 5495 15879
* 17 51
* 17 15838
+ 15881 15882
= 15883 1
+ 5 15879
+ 17 15882
= 15886 25
+ 8694 1
* 17 15888
+ 8723 70
= 15889 15890
spec 9886 8702 9887
spec 15891 234 15892
refl 15885
law 15894
subst 15887 15879 15729 15893 15895
+ 1 15882
= 15883 15897
spec 53 5 2200
refl 15880
law 15900
subst 15898 5495 5 15899 15901
subst 15884 15885 15730 15896 15902
* 17 456
+ 15881 70
= 15904 15905
spec 9886 51 9887
spec 15906 15834 15907
subst 15878 15880 15730 15903 15908
refl 15875
law 15910
subst 15877 15869 15730 15909 15911
+ 1 15872
= 15873 15913
= 15871 1
* 1 15834
+ 52 15916
* 5 15838
+ 5495 15918
= 15919 1
+ 1 15916
+ 5 15918
= 15922 8
* 5 15888
+ 9938 59
= 15924 15925
spec 74 1 2200
spec 73 8702 15927
spec 15926 234 15928
refl 15921
law 15930
subst 15923 15916 15842 15929 15931
+ 1 15918
= 15919 15933
refl 15917
law 15935
subst 15934 52 1 5498 15936
subst 15920 15921 15843 15932 15937
* 5 456
+ 5495 59
= 15939 15940
spec 73 51 15927
spec 15941 15834 15942
subst 15915 15917 15843 15938 15943
refl 15870
law 15945
subst 15914 15868 15843 15944 15946
subst 15874 15875 15844 15912 15947
* 15837 1
+ 59 70
= 15949 15950
spec 80 1 2200
spec 79 5 15952
spec 15951 15835 15953
subst 15841 15870 15844 15948 15954
subst 15841 15844 15733 15867 15955
* 13 13968
* 15837 14003
= 15958 15949
= 14003 1
+ 15834 51
+ 15838 51
= 15962 1
+ 8702 7828
+ 8694 456
+ 51 15888
= 15965 15966
+ 8725 8
+ 8725 1
+ 5 15969
= 15968 15970
all 15971
spec 34 8702 2200
spec 15972 51 15973
spec 15967 234 15974
+ 8702 7857
+ 8694 7723
= 15977 15888
refl 15976
law 15979
subst 15978 7857 7828 7860 15980
+ 15838 1
+ 8694 1104
= 15982 15983
+ 8725 5
+ 15985 1
= 15986 15968
all 15987
spec 23 8702 2200
spec 15988 234 15989
spec 15984 51 15990
subst 15963 15976 15964 15981 15991
subst 15963 15964 15835 15975 15992
s 15834
= 1 15962
+ 15834 0
s 15996
+ 15838 0
s 15998
= 15999 193
add0 15834
law 16001
refl 15997
law 16003
subst 16000 15996 15834 16002 16004
addS 15834 0
law 16006
subst 15963 15997 15994 16005 16007
refl 15961
law 16009
subst 15995 15961 15994 16008 16010
= 14003 193
= 14002 1
+ 51 127
* 16014 234
* 7828 375
= 16016 1
+ 234 8702
spec 7858 8702 7859
+ 15382 8702
* 51 375
+ 16021 8694
+ 1 8694
= 16022 16023
spec 56 234 2200
refl 16020
law 16026
subst 16024 15382 234 16025 16027
= 9893 9895
spec 8119 127 8120
spec 16029 234 16030
subst 16017 16020 16018 16028 16031
subst 16017 16018 15834 16019 16032
= 14002 5650
= 296 1
+ 127 51
spec 10347 51 10348
= 1 7857
= 7857 1
s 5322
= 7864 193
add0 127
law 16042
refl 16040
law 16044
subst 16041 5322 127 16043 16045
addS 127 0
law 16047
subst 16039 16040 335 16046 16048
refl 16036
law 16050
subst 16038 16036 335 16049 16051
subst 16035 16036 16014 16037 16052
refl 13967
law 16054
subst 16034 335 16014 16053 16055
subst 16013 16015 15834 16033 16056
refl 13968
law 16058
subst 16012 13967 15834 16057 16059
subst 15960 15994 15961 16011 16060
subst 15960 15961 15835 15993 16061
refl 15957
law 16063
subst 15959 13968 15835 16062 16064
= 15702 14008
spec 15238 1 15239
refl 15698
law 16068
subst 16066 8 13 16067 16069
subst 15833 15957 15836 16065 16070
subst 15833 15836 15733 15956 16071
refl 15699
law 16073
subst 15832 15698 15733 16072 16074
subst 15728 15734 15726 15831 16075
subst 15727 15699 15726 16076 16074
+ 15723 15843
+ 5659 127
+ 8723 16079
+ 17 16080
+ 16081 15846
= 16082 1
+ 9230 15722
+ 15720 16084
+ 1 16085
+ 5 16086
+ 6557 16080
+ 9938 16088
+ 5 16089
+ 17 16090
= 16091 1
+ 5 16085
+ 1 16093
+ 17 16089
+ 5 16095
= 16096 8
= 16095 1
+ 5 16084
+ 15720 16099
+ 17 16088
+ 9938 16101
= 16102 15752
+ 17 15759
+ 6557 25
= 16104 16105
+ 5 113
= 15785 16107
all 16108
spec 34 5 2200
spec 16109 9230 16110
spec 16106 15722 16111
refl 16100
law 16113
subst 16103 16099 15724 16112 16114
+ 17 15752
+ 9938 25
= 16116 16117
spec 16109 15720 16110
spec 16118 16084 16119
subst 16098 16100 15725 16115 16120
refl 16094
law 16122
subst 16097 16093 15725 16121 16123
spec 16109 1 16110
spec 32 16085 16125
subst 16092 16094 15726 16124 16126
+ 15722 15843
+ 5 16128
+ 16080 15846
+ 17 16130
= 16131 25
= 16130 1
+ 9230 15721
+ 15720 16134
+ 1 16135
+ 8703 16136
+ 6557 16079
+ 9938 16138
+ 5 16139
+ 8723 16140
= 16141 1
+ 8703 16135
+ 1 16143
+ 8723 16139
+ 5 16145
= 16146 8
= 16145 1
+ 8703 16134
+ 15720 16149
+ 8723 16138
+ 9938 16151
= 16152 15752
+ 8723 15759
+ 8723 1
+ 6557 16155
= 16154 16156
+ 8860 1
+ 5 16158
= 15773 16159
all 16160
spec 34 8703 2200
spec 16161 9230 16162
spec 16157 15721 16163
refl 16150
law 16165
subst 16153 16149 16084 16164 16166
+ 8723 15752
+ 9938 16155
= 16168 16169
spec 16161 15720 16162
spec 16170 16134 16171
subst 16148 16150 16085 16167 16172
refl 16144
law 16174
subst 16147 16143 16085 16173 16175
+ 8723 8
+ 5 16155
= 16177 16178
spec 16161 1 16162
spec 16179 16135 16180
subst 16142 16144 16086 16176 16181
+ 15721 15843
+ 8703 16183
+ 16079 15846
+ 8723 16185
= 16186 16155
= 16185 1
+ 9230 112
+ 15720 16189
+ 1 16190
+ 5657 16191
+ 6557 127
+ 9938 16193
+ 5 16194
+ 5659 16195
= 16196 1
+ 5657 16190
+ 1 16198
+ 5659 16194
+ 5 16200
= 16201 8
= 16200 1
+ 5657 16189
+ 15720 16204
+ 5659 16193
+ 9938 16206
= 16207 15752
+ 5659 15759
+ 6557 15768
= 16209 16210
+ 8148 8
+ 5 8164
= 16212 16213
all 16214
spec 34 5657 2200
spec 16215 9230 16216
spec 16211 112 16217
refl 16205
law 16219
subst 16208 16204 16134 16218 16220
+ 5659 15752
+ 9938 15768
= 16222 16223
spec 16215 15720 16216
spec 16224 16189 16225
subst 16203 16205 16135 16221 16226
refl 16199
law 16228
subst 16202 16198 16135 16227 16229
+ 5659 8
+ 5 15768
= 16231 16232
spec 16215 1 16216
spec 16233 16190 16234
subst 16197 16199 16136 16230 16235
+ 112 15843
+ 5657 16237
+ 127 15846
+ 5659 16239
= 16240 15768
= 16239 1
+ 112 15842
+ 1 16243
+ 127 15845
+ 5 16245
= 16246 8
= 16245 1
+ 112 9230
+ 15720 16249
+ 127 6557
+ 9938 16251
= 16252 15752
= 128 10839
spec 15 112 2200
spec 16254 9230 16255
refl 16250
law 16257
subst 16253 16249 16189 16256 16258
+ 127 15752
+ 9938 128
= 16260 16261
+ 234 8
+ 5 2380
= 16263 16264
all 16265
spec 34 112 2200
spec 16266 15720 16267
spec 16262 9230 16268
subst 16248 16250 16190 16259 16269
refl 16244
law 16271
subst 16247 16243 16190 16270 16272
+ 5 128
= 8192 16274
spec 16266 1 16267
spec 16275 15842 16276
subst 16242 16244 16191 16273 16277
refl 16238
law 16279
subst 16241 16237 16191 16278 16280
+ 16079 1
+ 5659 128
= 16282 16283
+ 8148 5
+ 16285 1
= 16286 16212
all 16287
spec 23 5657 2200
spec 16288 112 16289
spec 16284 15843 16290
subst 16188 16238 16192 16281 16291
subst 16188 16192 16136 16236 16292
refl 16184
law 16294
subst 16187 16183 16136 16293 16295
+ 16080 1
+ 8723 16282
= 16297 16298
spec 15775 15721 15776
spec 16299 15843 16300
subst 16133 16184 16137 16296 16301
subst 16133 16137 16086 16182 16302
refl 16129
law 16304
subst 16132 16128 16086 16303 16305
+ 16081 1
+ 17 16297
= 16307 16308
spec 15787 15722 15788
spec 16309 15843 16310
subst 16083 16129 16087 16306 16311
subst 16083 16087 15726 16127 16312
+ 15723 14552
+ 16081 15712
= 16315 16307
= 15712 1
* 15835 1
* 15839 5
= 16319 1
* 15834 1
+ 55 16321
* 15838 5
+ 238 16323
= 16324 1
+ 1 16321
+ 5 16323
= 16327 8
= 16323 1
* 8702 1
+ 16330 9238
* 8694 5
+ 16332 6565
= 16333 1
+ 15720 9238
+ 9938 6565
= 16336 15752
refl 16335
law 16338
subst 16337 9238 9230 9243 16339
= 16333 9902
= 16332 1
* 127 9230
* 234 6557
= 16344 1
* 9279 234
* 5657 1
* 5 9238
= 16347 16348
spec 85 127 9235
spec 16349 234 16350
* 2897 234
* 5670 375
= 16353 5650
= 9238 9230
spec 66 127 2200
spec 16355 1 16356
refl 16352
law 16358
subst 16354 2897 9279 16357 16359
= 1 16353
spec 9617 1 9618
spec 9186 234 16362
subst 16361 16352 16343 16363 16359
subst 16345 16352 16346 16360 16364
subst 16345 16346 15720 16351 16365
* 127 9238
* 234 6565
= 16368 9238
refl 16367
law 16370
subst 16369 9238 9230 9243 16371
spec 10112 1 10113
subst 16342 16367 16343 16372 16373
subst 16342 16343 15720 16366 16374
refl 16331
law 16376
subst 16341 16330 15720 16375 16377
subst 16334 16335 15842 16340 16378
* 15838 1
+ 10110 5623
= 16380 16381
* 15985 1
+ 10136 59
= 16383 16384
all 16385
spec 80 8702 2200
spec 16386 234 16387
spec 16382 1 16388
subst 16329 16331 15842 16379 16389
refl 16326
law 16391
subst 16328 16321 15842 16390 16392
+ 1 16323
= 16324 16394
refl 16322
law 16396
subst 16395 55 1 9904 16397
subst 16325 16326 15843 16393 16398
* 15839 1
+ 55 16380
= 16400 16401
spec 8119 15834 8120
spec 16402 1 16403
subst 16320 16322 15843 16399 16404
= 15712 64
subst 16406 13968 15835 16062 15715
subst 16317 16318 15843 16405 16407
refl 16314
law 16409
subst 16316 14552 15843 16408 16410
+ 1 15712
= 15718 16412
= 15709 1
= 15709 10839
= 15708 1
= 15708 70
refl 15705
law 16418
subst 16417 13968 15835 16062 16419
subst 16416 15869 15730 15909 16420
refl 15706
law 16422
subst 16415 15705 15730 16421 16423
subst 16414 15755 15723 15791 16424
+ 15706 14552
refl 16426
law 16427
subst 16413 15706 15723 16425 16428
subst 15719 16314 16078 16411 16429
subst 15719 16078 15726 16313 16430
subst 15719 15726 15699 16077 16431
subst 15711 14552 17 15717 16432
subst 15704 15706 375 15707 16433
mp 15700 15701 16434
intro 16435
mp 15697 2200 16436
intro 16437
gen 16438
mp 15692 2200 16439
intro 16440
dne 16441
mp 15689 2200 16442
intro 16443
gen 16444
mp 688 15684 16445
intro 16446
dne 16447
mp 702 15678 16448
intro 16449
intro 16450
intro 16451
gen 16452
gen 16453
gen 16454
gen 16455
gen 16456
mp 712 15671 16457
intro 16458
+ 2811 17
* 883 16460
+ 112 16461
= 16462 1
* 1 5642
* 112 112
* 17 16465
* 1 16466
+ 17 5642
+ 5 16468
+ 16467 16469
+ 16464 16470
+ 8690 16471
+ 64 16472
* 5 16460
+ 16474 112
* 16475 335
+ 16476 17
= 1 16477
= 16477 1
+ 16467 16468
+ 16464 16480
+ 8690 16481
+ 64 16482
+ 16483 5
* 112 127
* 5 16485
* 127 127
* 112 16487
* 5 16488
+ 112 16485
+ 16489 16490
+ 16486 16491
+ 8736 16492
+ 5640 16493
+ 16494 17
= 16495 1
+ 16482 5
+ 64 16497
+ 16493 17
+ 5640 16499
= 16500 9454
= 16499 1
+ 16481 5
+ 8690 16503
+ 16492 17
+ 8736 16505
= 16506 8765
= 16505 1
+ 16480 5
+ 16464 16509
+ 16491 17
+ 16486 16511
+ 16486 1
= 16512 16513
= 16511 1
+ 16468 5
+ 16467 16516
+ 16490 17
+ 16489 16518
+ 16489 1
= 16519 16520
= 16518 1
+ 5 5642
+ 17 16523
+ 112 25
+ 17 113
= 16525 16526
all 16275
spec 34 17 2200
spec 16528 5 16529
spec 16527 5642 16530
+ 17 9432
+ 16485 17
+ 112 16533
= 16534 113
+ 16485 1
+ 1 16485
= 16536 16537
spec 15 5642 2200
spec 16538 5 16539
refl 16532
law 16541
subst 16535 9432 16523 16540 16542
+ 16490 1
+ 112 16536
= 16544 16545
spec 8194 5642 8195
spec 16546 5 16547
subst 16522 16532 16524 16543 16548
subst 16522 16524 16469 16531 16549
refl 16517
law 16551
subst 16521 16516 16469 16550 16552
+ 16491 1
+ 16489 16544
= 16554 16555
* 234 234
* 127 16557
* 17 16558
+ 16559 5
+ 16560 1
+ 16559 8
= 16561 16562
all 16563
spec 23 16467 2200
spec 16564 16468 16565
spec 16556 5 16566
subst 16515 16517 16470 16553 16567
refl 16510
law 16569
subst 16514 16509 16470 16568 16570
+ 16492 1
+ 16486 16554
= 16572 16573
* 17 8702
+ 16575 5
+ 16576 1
+ 16575 8
= 16577 16578
all 16579
spec 23 16464 2200
spec 16580 16480 16581
spec 16574 5 16582
subst 16508 16510 16471 16571 16583
refl 16504
law 16585
subst 16507 16503 16471 16584 16586
+ 16493 1
+ 8736 16572
= 16588 16589
spec 9141 16481 9142
spec 16590 5 16591
subst 16502 16504 16472 16587 16592
refl 16498
law 16594
subst 16501 16497 16472 16593 16595
+ 16494 1
+ 5640 16588
= 16597 16598
spec 10367 16482 10368
spec 16599 5 16600
subst 16496 16498 16473 16596 16601
= 16477 42
= 16476 1
+ 16464 17
+ 64 16605
+ 51 112
* 16606 16607
+ 16486 112
+ 5640 16609
* 16610 16014
= 16611 1
+ 64 8690
+ 16613 16481
+ 5640 8736
+ 16615 1
+ 5640 8765
= 16616 16617
spec 10367 8690 10368
spec 16618 16481 16619
* 64 16607
* 16605 16607
+ 16621 16622
* 5640 16014
* 16609 16014
+ 16624 16625
= 16626 1
+ 16613 16622
+ 16615 16625
= 16629 16616
= 16625 1
+ 16464 16467
+ 16632 16468
+ 16486 16489
+ 16634 1
+ 16486 16520
= 16635 16636
spec 16580 16467 16581
spec 16637 16468 16638
* 16464 16607
* 17 16607
+ 16640 16641
* 16486 16014
* 112 16014
+ 16643 16644
= 16645 1
+ 16632 16641
+ 16634 16644
= 16648 16635
= 16644 1
+ 15881 5642
* 112 51
+ 16652 16485
= 16653 16537
spec 53 17 2200
refl 16651
law 16656
subst 16654 15881 17 16655 16657
* 112 456
+ 16652 478
= 16659 16660
* 127 8
* 127 5
+ 16663 2897
= 16662 16664
all 16665
spec 74 17 2200
spec 16666 51 16667
spec 16661 112 16668
subst 16650 16651 16468 16658 16669
refl 16647
law 16671
subst 16649 16641 16468 16670 16672
+ 1 16644
= 16645 16674
= 16643 1
* 16464 51
* 16464 112
+ 16677 16678
* 16486 51
* 16486 127
+ 16680 16681
= 16682 1
+ 16464 16678
+ 16486 16681
= 16685 16513
= 16681 1
* 5642 112
* 1 16688
* 16485 127
* 5 16690
= 16691 59
* 16485 1
* 112 2897
= 16693 16694
* 16663 1
* 127 59
= 16696 16697
all 16698
spec 86 17 2200
spec 16699 112 16700
spec 16695 112 16701
refl 16689
law 16703
subst 16692 16688 16466 16702 16704
* 16486 1
* 5 16693
= 16706 16707
spec 85 5642 9235
spec 16708 112 16709
subst 16687 16689 16467 16705 16710
refl 16684
law 16712
subst 16686 16678 16467 16711 16713
+ 1 16681
= 16682 16715
spec 53 16464 2200
refl 16679
law 16718
subst 16716 16677 16464 16717 16719
subst 16683 16684 16632 16714 16720
* 16486 456
+ 16680 16706
= 16722 16723
* 16575 8
* 16575 5
* 16575 1
+ 16726 16727
= 16725 16728
all 16729
spec 74 16464 2200
spec 16730 51 16731
spec 16724 112 16732
subst 16676 16679 16632 16721 16733
refl 16642
law 16735
subst 16675 16640 16632 16734 16736
subst 16646 16647 16633 16673 16737
* 16609 1
+ 16706 478
= 16739 16740
* 16576 1
+ 16727 59
= 16742 16743
all 16744
spec 80 16464 2200
spec 16745 17 16746
spec 16741 16607 16747
subst 16631 16642 16633 16738 16748
subst 16631 16633 16481 16639 16749
refl 16628
law 16751
subst 16630 16622 16481 16750 16752
+ 1 16625
= 16626 16754
= 16624 1
* 64 51
+ 16757 9379
* 5640 51
+ 16759 9382
= 16760 1
+ 64 9379
+ 5640 9382
= 16763 9454
refl 16762
law 16765
subst 16764 9379 8690 9424 16766
+ 1 9382
= 16760 16768
spec 53 64 2200
refl 16758
law 16771
subst 16769 16757 64 16770 16772
subst 16761 16762 16613 16767 16773
* 5640 456
+ 16759 9420
= 16775 16776
spec 10327 51 10328
spec 16777 112 16778
subst 16756 16758 16613 16774 16779
refl 16623
law 16781
subst 16755 16621 16613 16780 16782
subst 16627 16628 16614 16753 16783
* 16610 1
+ 9420 16739
= 16785 16786
spec 9436 16605 9437
spec 16787 16607 16788
subst 16612 16623 16614 16784 16789
subst 16612 16614 16483 16620 16790
* 16606 373
* 16610 335
= 16793 16785
= 335 1
+ 112 51
spec 16254 51 16255
= 1 16036
= 16036 1
s 5289
= 16040 193
add0 112
law 16802
refl 16800
law 16804
subst 16801 5289 112 16803 16805
addS 112 0
law 16807
subst 16799 16800 373 16806 16808
refl 16796
law 16810
subst 16798 16796 373 16809 16811
subst 16795 16796 16607 16797 16812
refl 16792
law 16814
subst 16794 373 16607 16813 16815
* 1 335
= 16476 16817
= 16475 1
+ 64 16464
+ 16820 17
+ 5640 16486
+ 16822 1
+ 5640 16513
= 16823 16824
spec 10367 16464 10368
spec 16825 17 16826
= 16475 13689
= 16474 1
* 1 16523
* 5 25
+ 5640 59
= 16831 16832
spec 73 5 15927
spec 16833 5642 16834
= 16474 59
= 16460 1
= 16460 42
= 2897 9279
spec 66 112 2200
spec 16839 17 16840
refl 668
law 16842
subst 16838 572 5642 16841 16843
subst 16837 9432 16523 16540 16844
refl 671
law 16846
subst 16836 668 16523 16845 16847
subst 16829 16830 16820 16835 16848
refl 672
law 16850
subst 16828 671 16820 16849 16851
subst 16819 16821 16606 16827 16852
refl 673
law 16854
subst 16818 672 16606 16853 16855
subst 16604 16792 16608 16816 16856
subst 16604 16608 16483 16791 16857
refl 674
law 16859
subst 16603 673 16483 16858 16860
subst 16479 16484 16473 16602 16861
subst 16478 674 16473 16862 16860
+ 16467 16523
+ 16464 16864
+ 8690 16865
+ 64 16866
+ 17 16867
+ 17 16485
+ 16489 16869
+ 16486 16870
+ 8736 16871
+ 5640 16872
+ 112 16873
= 16874 1
+ 17 16866
+ 64 16876
+ 112 16872
+ 5640 16878
= 16879 9454
= 16878 1
+ 17 16865
+ 8690 16882
+ 112 16871
+ 8736 16884
= 16885 8765
= 16884 1
+ 17 16864
+ 16464 16888
+ 112 16870
+ 16486 16890
= 16891 16513
= 16890 1
+ 16467 16524
+ 112 16869
+ 16489 16895
= 16896 16520
refl 16894
law 16898
subst 16897 16524 16469 16531 16899
+ 112 16520
+ 16489 113
= 16901 16902
spec 16528 16467 16529
spec 16903 16523 16904
subst 16893 16894 16470 16900 16905
refl 16889
law 16907
subst 16892 16888 16470 16906 16908
+ 112 16513
+ 16486 113
= 16910 16911
spec 16528 16464 16529
spec 16912 16864 16913
subst 16887 16889 16471 16909 16914
refl 16883
law 16916
subst 16886 16882 16471 16915 16917
+ 112 8765
+ 8736 113
= 16919 16920
spec 16528 8690 16529
spec 16921 16865 16922
subst 16881 16883 16472 16918 16923
refl 16877
law 16925
subst 16880 16876 16472 16924 16926
+ 112 9454
+ 5640 113
= 16928 16929
spec 16528 64 16529
spec 16930 16866 16931
subst 16875 16877 16473 16927 16932
= 16462 113
= 16461 1
+ 1 5674
+ 51 16936
* 16937 16523
+ 5 8700
+ 51 16939
* 16940 16869
= 16941 1
+ 8690 16632
+ 64 16943
+ 16523 16944
+ 8736 16634
+ 5640 16946
+ 16869 16947
= 16948 1
+ 16467 5642
+ 16464 16950
+ 8690 16951
+ 64 16952
+ 5 16953
+ 16489 16485
+ 16486 16955
+ 8736 16956
+ 5640 16957
+ 17 16958
= 16959 1
+ 5 16952
+ 64 16961
+ 17 16957
+ 5640 16963
= 16964 9454
= 16963 1
+ 5 16951
+ 8690 16967
+ 17 16956
+ 8736 16969
= 16970 8765
= 16969 1
+ 5 16950
+ 16464 16973
+ 17 16955
+ 16486 16975
= 16976 16513
+ 17 16520
+ 16489 25
= 16978 16979
spec 16109 16467 16110
spec 16980 5642 16981
refl 16974
law 16983
subst 16977 16973 16864 16982 16984
+ 17 16513
+ 16486 25
= 16986 16987
spec 16109 16464 16110
spec 16988 16950 16989
subst 16972 16974 16865 16985 16990
refl 16968
law 16992
subst 16971 16967 16865 16991 16993
+ 17 8765
+ 8736 25
= 16995 16996
spec 16109 8690 16110
spec 16997 16951 16998
subst 16966 16968 16866 16994 16999
refl 16962
law 17001
subst 16965 16961 16866 17000 17002
+ 17 9454
+ 5640 25
= 17004 17005
spec 16109 64 16110
spec 17006 16952 17007
subst 16960 16962 16867 17003 17008
+ 5642 16944
+ 5 17010
+ 16485 16947
+ 17 17012
= 17013 25
= 17012 1
+ 5642 16943
+ 64 17016
+ 16485 16946
+ 5640 17018
= 17019 9454
= 17018 1
+ 5642 16632
+ 8690 17022
+ 16485 16634
+ 8736 17024
= 17025 8765
= 17024 1
+ 5642 16467
+ 16464 17028
+ 16485 16489
+ 16486 17030
= 17031 16513
spec 16538 16467 16539
refl 17029
law 17034
subst 17032 17028 16950 17033 17035
+ 16485 16513
+ 16486 16536
= 17037 17038
+ 8702 8
+ 8702 1
+ 5 17041
= 17040 17042
all 17043
spec 34 5642 2200
spec 17044 16464 17045
spec 17039 16467 17046
subst 17027 17029 16951 17036 17047
refl 17023
law 17049
subst 17026 17022 16951 17048 17050
+ 16485 8765
+ 8736 16536
= 17052 17053
spec 17044 8690 17045
spec 17054 16632 17055
subst 17021 17023 16952 17051 17056
refl 17017
law 17058
subst 17020 17016 16952 17057 17059
+ 16485 9454
+ 5640 16536
= 17061 17062
spec 17044 64 17045
spec 17063 16943 17064
subst 17015 17017 16953 17060 17065
refl 17011
law 17067
subst 17014 17010 16953 17066 17068
+ 16869 1
+ 17 16536
= 17070 17071
spec 15787 5642 15788
spec 17072 16944 17073
subst 16949 17011 16954 17069 17074
subst 16949 16954 16867 17009 17075
* 51 16523
* 16936 16523
+ 17077 17078
* 51 16869
* 16939 16869
+ 17080 17081
= 17082 1
+ 16523 17078
+ 16869 17081
= 17085 17070
= 17081 1
+ 8690 16467
+ 16820 17088
+ 8736 16489
+ 16822 17090
= 17091 1
+ 16464 17088
+ 64 17093
+ 16486 17090
+ 5640 17095
= 17096 9454
+ 16486 8765
+ 8736 16513
= 17098 17099
+ 16575 1
+ 5 17101
= 16578 17102
all 17103
spec 34 16464 2200
spec 17104 8690 17105
spec 17100 16467 17106
refl 17094
law 17108
subst 17097 17093 16943 17107 17109
spec 16825 17088 16826
subst 17092 17094 16944 17110 17111
* 5674 16523
+ 16830 17113
* 5 16869
* 8700 16869
+ 17115 17116
= 17117 1
+ 16820 17113
+ 16822 17116
= 17120 16823
= 17116 1
* 5674 5
* 5674 5642
+ 17123 17124
* 8700 17
* 8700 16485
+ 17126 17127
= 17128 1
+ 8690 17124
+ 8736 17127
= 17131 8765
= 17127 1
* 112 5642
* 1 17134
* 127 16485
* 5 17136
= 17137 59
= 17136 1
* 572 112
* 2811 127
= 17141 9279
refl 17140
law 17143
subst 17142 572 5642 16841 17144
= 1 17141
* 2811 1
* 127 478
= 17147 17148
spec 9187 17 9188
spec 17149 112 17150
subst 17146 17140 17134 17151 17144
subst 17139 17140 16688 17145 17152
subst 17139 16688 16466 16702 17153
refl 17135
law 17155
subst 17138 17134 16466 17154 17156
* 8700 1
* 5 2897
= 17158 17159
spec 85 112 9235
spec 17160 5642 17161
subst 17133 17135 16467 17157 17162
refl 17130
law 17164
subst 17132 17124 16467 17163 17165
+ 1 17127
= 17128 17167
= 17126 1
* 1 148
* 5 146
= 17171 59
spec 16839 5 16840
refl 17170
law 17174
subst 17172 148 8689 17173 17175
spec 17160 5 17161
subst 17169 17170 8690 17176 17177
refl 17125
law 17179
subst 17168 17123 8690 17178 17180
subst 17129 17130 17088 17166 17181
* 8700 25
+ 17126 17158
= 17183 17184
* 5635 8
* 5635 5
* 5635 1
+ 17187 17188
= 17186 17189
all 17190
spec 74 5674 2200
spec 17191 5 17192
spec 17185 5642 17193
subst 17122 17125 17088 17182 17194
refl 17119
law 17196
subst 17121 17113 17088 17195 17197
+ 1 17116
= 17117 17199
refl 17114
law 17201
subst 17200 16830 16820 16835 17202
subst 17118 17119 17089 17198 17203
* 16939 1
+ 59 17158
= 17205 17206
spec 79 5674 15952
spec 17207 16523 17208
subst 17087 17114 17089 17204 17209
subst 17087 17089 16944 17112 17210
refl 17084
law 17212
subst 17086 17078 16944 17211 17213
+ 1 17081
= 17082 17215
= 17080 1
* 51 5642
+ 238 17218
* 51 16485
+ 8055 17220
= 17221 1
+ 5 17218
+ 17 17220
= 17224 25
spec 56 5642 2200
refl 17223
law 17227
subst 17225 17218 5642 17226 17228
+ 1 17220
= 17221 17230
refl 17219
law 17232
subst 17231 238 5 9523 17233
subst 17222 17223 16523 17229 17234
* 51 25
+ 8055 55
= 17236 17237
spec 9356 5 9357
spec 17238 5642 17239
subst 17217 17219 16523 17235 17240
refl 17079
law 17242
subst 17216 17077 16523 17241 17243
subst 17083 17084 16945 17214 17244
* 16940 1
+ 55 17205
= 17246 17247
spec 8119 16936 8120
spec 17248 16523 17249
subst 16942 17079 16945 17245 17250
subst 16942 16945 16867 17076 17251
* 16937 668
* 16940 16460
= 17254 17246
refl 17253
law 17256
subst 17255 668 16523 16845 17257
* 1 16460
= 16461 17259
= 883 1
+ 16936 51
+ 16939 51
= 17263 1
+ 51 5674
+ 1 17265
+ 5 456
= 17267 7755
spec 34 1 2200
spec 33 51 17269
spec 17268 5674 17270
+ 5674 51
+ 1 17272
+ 8700 51
+ 5 17274
= 17275 8
+ 8700 1
+ 1 8700
= 17277 17278
spec 15 5674 2200
spec 17279 51 17280
refl 17273
law 17282
subst 17276 17272 17265 17281 17283
+ 16939 1
+ 5 17277
= 17285 17286
spec 22 5674 15828
spec 17287 51 17288
subst 17264 17273 17266 17284 17289
subst 17264 17266 16937 17271 17290
s 16936
= 1 17263
+ 16936 0
s 17294
+ 16939 0
s 17296
= 17297 193
add0 16936
law 17299
refl 17295
law 17301
subst 17298 17294 16936 17300 17302
addS 16936 0
law 17304
subst 17264 17295 17292 17303 17305
refl 17262
law 17307
subst 17293 17262 17292 17306 17308
= 883 193
= 786 1
* 16607 1
* 16014 5
= 17313 1
+ 55 478
+ 238 16663
= 17316 1
+ 1 478
+ 5 16663
= 17319 8
spec 16839 1 16840
refl 17318
law 17322
subst 17320 478 5674 17321 17323
+ 1 16663
= 17316 17325
refl 17315
law 17327
subst 17326 55 1 9904 17328
subst 17317 17318 16936 17324 17329
* 16014 1
+ 55 2897
= 17331 17332
spec 8119 112 8120
spec 17333 1 17334
subst 17314 17315 16936 17330 17335
= 786 64
refl 527
law 17338
subst 17337 373 16607 16813 17339
subst 17311 17312 16936 17336 17340
refl 667
law 17342
subst 17310 527 16936 17341 17343
subst 17261 17292 17262 17309 17344
subst 17261 17262 16937 17291 17345
refl 669
law 17347
subst 17260 667 16937 17346 17348
subst 16935 17253 16938 17258 17349
subst 16935 16938 16867 17252 17350
refl 670
law 17352
subst 16934 669 16867 17351 17353
subst 16463 16868 16473 16933 17354
subst 16463 16473 674 16863 17355
gen 17356
gen 17357
gen 17358
gen 17359
mp 679 16459 17360
intro 17361
imp 646 15265
all 17363
imp 17364 89
all 17365
imp 17366 89
imp 204 17367
all 17368
spec 17368 1 2200
spec 92 1 2200
mp 92 17370 17371
intro 17372
imp 526 15265
all 17374
imp 17375 89
all 17376
imp 17377 89
imp 602 17378
imp 17368 17379
all 17380
imp 1230 657
all 17382
imp 17383 89
all 17384
imp 17385 89
imp 97 17386
ind 17368
* 6 112
s 17389
* 17390 1
* 259 0
s 17392
= 17391 17393
imp 17394 89
all 17395
imp 17396 89
imp 1230 17397
all 17398
spec 17384 0 2200
spec 181 1 2200
imp 97 186
imp 440 17402
imp 108 11401
imp 1731 17404
all 17405
spec 125 193 2200
spec 17406 0 17407
spec 17403 1 17408
mp 1230 17409 2200
mp 97 17410 3269
mp 180 17401 17411
intro 17412
dne 17413
intro 17414
gen 17415
mp 17399 17400 17416
intro 17417
intro 17418
mp 17387 17388 17419
spec 14511 5 14512
mp 102 17421 14514
mp 602 17422 2200
mp 204 2200 17423
* 14003 17
s 17425
= 15275 17426
imp 17427 89
all 17428
imp 17429 89
imp 5095 17430
all 17431
imp 17432 89
all 17433
imp 17434 89
* 607 5
= 17436 15466
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
* 736 5
= 17443 15477
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 5054 17450
imp 4887 17451
imp 14001 17452
imp 13994 17453
imp 13574 14051
imp 469 17455
all 17456
* 902 5
s 15502
= 17458 17459
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 602 17466
imp 3394 17467
imp 17457 17468
imp 14047 17469
all 17470
= 456 337
imp 17472 89
all 17473
imp 17474 89
= 59 298
imp 17476 89
all 17477
imp 17478 89
imp 587 17479
imp 469 17480
all 17481
* 934 5
* 13298 1
s 17484
= 17483 17485
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 602 17492
imp 598 17493
imp 17482 17494
imp 17475 17495
all 17496
all 17497
spec 623 112 2200
spec 17498 17 17499
spec 17471 17 17500
spec 17454 5 17501
mp 583 17502 2200
mp 594 17503 2200
spec 92 17 2200
mp 4831 17504 17505
mp 955 17506 2200
= 7 296
imp 17508 89
all 17509
imp 17510 89
* 15607 17
s 17512
= 15639 17513
imp 17514 89
all 17515
imp 17516 89
imp 17511 17517
all 17518
imp 17519 89
all 17520
imp 17521 89
= 7 376
imp 17523 89
all 17524
imp 17525 89
* 14264 1
* 14295 17
s 17528
= 17527 17529
imp 17530 89
all 17531
imp 17532 89
imp 17526 17533
all 17534
imp 17535 89
all 17536
imp 17537 89
* 127 17513
+ 17539 17
* 15607 17540
s 17541
= 15639 17542
imp 17543 89
all 17544
imp 17545 89
imp 17511 17546
all 17547
* 17 15466
+ 17549 1
spec 17536 17550 2200
* 934 1
= 17552 5
imp 17553 89
all 17554
imp 17555 89
s 15712
* 15324 17557
* 112 17557
+ 17559 5
* 14003 17560
s 17561
= 1 17542
* 15607 1
s 17564
* 127 17565
+ 17566 1
* 15607 17567
s 17568
* 15609 17565
= 17569 17570
* 14295 1
s 17572
* 5 17573
+ 17574 1
* 14295 17575
s 17576
* 14295 5
s 17578
* 17579 17573
= 17577 17580
all 17581
spec 634 14003 2200
spec 17582 112 17583
spec 17571 5 17584
refl 17562
law 17586
subst 17563 17562 17558 17585 17587
imp 3628 89
* 15609 17513
= 15639 17590
imp 17591 89
all 17592
imp 17593 89
* 14295 234
s 17595
= 17552 17596
imp 17597 89
all 17598
imp 17599 89
* 17596 5
= 17552 17601
imp 17602 89
all 17603
imp 17604 89
imp 17600 17605
= 15559 17
imp 17607 89
all 17608
imp 17609 89
= 15559 69
imp 17611 89
all 17612
imp 17613 89
imp 17610 17614
all 17615
* 193 375
s 17617
spec 489 17618 2200
spec 17616 15324 17619
spec 17606 17557 17620
= 7 234
imp 17622 89
all 17623
imp 17624 89
= 17527 17596
imp 17626 89
all 17627
imp 17628 89
imp 15636 17629
spec 17630 1 2200
spec 209 127 15212
spec 492 1 2200
spec 491 127 17633
mp 17511 17634 2200
mp 4237 17632 17635
mp 17589 17636 2200
mp 17625 17631 17637
mp 15643 17621 17638
mp 17594 2200 17639
intro 17640
* 14295 112
s 17642
* 17596 17643
= 17527 17644
imp 17645 89
all 17646
imp 17647 89
subst 2899 1 127 2200 3051
* 376 298
s 17650
* 17651 1
= 17652 5
imp 17653 89
all 17654
imp 17655 89
* 17557 15324
= 1 17590
* 15609 1
* 1 15609
= 17659 17660
spec 66 15324 2200
spec 17661 17557 17662
refl 17558
law 17664
subst 17658 17558 17657 17663 17665
* 13268 1
= 17667 17513
imp 17668 89
all 17669
imp 17670 89
= 17652 17643
imp 17672 89
all 17673
imp 17674 89
* 17643 5
= 17652 17676
imp 17677 89
all 17678
imp 17679 89
imp 17675 17680
* 338 327
s 17682
* 17683 1
= 17684 17
imp 17685 89
all 17686
imp 17687 89
= 17684 69
imp 17689 89
all 17690
imp 17691 89
imp 17688 17692
all 17693
spec 489 13239 2200
spec 17694 17557 17695
spec 17681 15324 17696
* 13239 17
= 17698 17557
spec 17669 17 2200
mp 17699 17700 2200
intro 17701
mp 17671 17697 17702
subst 17656 17657 17558 17666 17703
subst 17648 127 1 17649 17704
mp 17594 2200 17705
intro 17706
mp 17589 17641 17707
intro 17708
dne 17709
subst 17556 17558 17562 17588 17710
intro 17711
gen 17712
mp 17548 17551 17713
intro 17714
mp 17538 2200 17715
intro 17716
gen 17717
mp 17439 2200 17718
intro 17719
dne 17720
mp 17522 2200 17721
intro 17722
gen 17723
mp 17442 17507 17724
intro 17725
dne 17726
mp 17435 2200 17727
intro 17728
gen 17729
mp 17366 17424 17730
intro 17731
dne 17732
intro 17733
intro 17734
gen 17735
mp 17381 17420 17736
mp 17369 17373 17737
intro 17738
intro 17739
gen 17740
gen 17741
mp 666 17362 17742
intro 17743
s 148
* 17 17745
+ 17746 5
* 112 17747
s 17748
= 17749 1
* 17 17
* 5 17751
* 1 17752
+ 9465 5640
+ 17753 17754
+ 51 17755
s 572
* 17757 17745
= 1 17758
= 17758 1
+ 51 5640
+ 51 9465
* 17761 17762
+ 51 5642
+ 51 8689
* 17764 17765
= 17766 1
+ 17753 5640
+ 17762 17768
* 5 16466
+ 17770 5642
+ 17765 17771
= 17772 1
+ 9465 17768
+ 51 17774
+ 8689 17771
+ 51 17776
= 17777 456
+ 17770 1
+ 8689 17779
+ 8689 1
+ 17770 17781
= 17780 17782
+ 8735 8
+ 8735 1
+ 5 17785
= 17784 17786
all 17787
spec 34 9465 2200
spec 17788 17753 17789
spec 17783 5640 17790
refl 17775
law 17792
subst 17778 17774 17755 17791 17793
+ 17765 1
+ 51 17781
= 17795 17796
spec 7757 9465 7758
spec 17797 17768 17798
subst 17773 17775 17756 17794 17799
* 51 17762
* 5640 17762
+ 17801 17802
* 51 17765
* 5642 17765
+ 17804 17805
= 17806 1
+ 17762 17802
+ 17765 17805
= 17809 17795
= 17805 1
+ 5640 17753
+ 5642 1
+ 1 5642
= 17813 17814
spec 15 5640 2200
spec 17815 17753 17816
* 5640 9465
+ 16759 17818
* 5642 51
* 5642 8689
+ 17820 17821
= 17822 1
+ 5640 17818
+ 5642 17821
= 17825 17813
= 17821 1
* 1 17751
* 5 17828
* 5 16465
* 17 17830
= 17831 1
* 64 17751
spec 9422 17751 9423
* 59 17751
* 69 16465
* 1 16465
= 17836 17837
refl 17835
law 17839
subst 17838 59 64 9468 17840
= 1 17836
spec 84 17751 9473
subst 17842 17835 17829 17843 17840
subst 17832 17835 17833 17841 17844
subst 17832 17833 17753 17834 17845
* 17 9465
* 5 17847
* 112 8689
* 17 17849
= 17850 70
= 17849 1
* 9465 17
* 8689 1
* 5 478
= 17854 17855
spec 85 17 9235
spec 17856 17 17857
* 70 17
* 148 112
= 17860 5674
spec 5697 1 5698
refl 17859
law 17863
subst 17861 70 9465 17862 17864
= 1 17860
spec 16699 1 16700
spec 5665 17 17867
subst 17866 17859 17847 17868 17864
subst 17852 17859 17853 17865 17869
subst 17852 17853 17828 17858 17870
refl 17848
law 17872
subst 17851 17847 17828 17871 17873
spec 5708 9465 5709
subst 17827 17848 17829 17874 17875
subst 17827 17829 17753 17846 17876
refl 17824
law 17878
subst 17826 17818 17753 17877 17879
+ 1 17821
= 17822 17881
spec 53 5640 2200
refl 17819
law 17884
subst 17882 16759 5640 17883 17885
subst 17823 17824 17812 17880 17886
* 5642 456
+ 17820 5706
= 17888 17889
* 16485 8
* 16485 5
+ 17892 16693
= 17891 17893
all 17894
spec 74 5640 2200
spec 17895 51 17896
spec 17890 9465 17897
subst 17811 17819 17812 17887 17898
subst 17811 17812 17768 17817 17899
refl 17808
law 17901
subst 17810 17802 17768 17900 17902
+ 1 17805
= 17806 17904
= 17804 1
* 51 51
* 51 9465
+ 17907 17908
* 51 8689
+ 17907 17910
= 17911 1
+ 51 17908
+ 51 17910
= 17914 456
spec 56 9465 2200
refl 17913
law 17917
subst 17915 17908 9465 17916 17918
+ 1 17910
= 17911 17920
spec 56 51 2200
refl 17909
law 17923
subst 17921 17907 51 17922 17924
subst 17912 17913 17762 17919 17925
* 51 456
+ 17907 55
= 17927 17928
spec 9356 51 9357
spec 17929 9465 17930
subst 17906 17909 17762 17926 17931
refl 17803
law 17933
subst 17905 17801 17762 17932 17934
subst 17807 17808 17769 17903 17935
* 17764 1
+ 55 5706
= 17937 17938
spec 8119 5640 8120
spec 17939 17762 17940
subst 17767 17803 17769 17936 17941
subst 17767 17769 17756 17800 17942
* 17761 625
* 17764 17745
= 17945 17937
= 17745 1
+ 9465 51
+ 1 8689
= 17781 17949
spec 15 9465 2200
spec 17950 51 17951
s 9465
+ 8689 51
= 1 17954
= 17954 1
+ 9465 0
s 17957
+ 8689 0
s 17959
= 17960 193
add0 9465
law 17962
refl 17958
law 17964
subst 17961 17957 9465 17963 17965
addS 9465 0
law 17967
subst 17956 17958 17953 17966 17968
refl 17948
law 17970
subst 17955 17948 17953 17969 17971
= 17745 193
refl 625
law 17974
subst 17973 70 9465 17862 17975
subst 17947 17953 17948 17972 17976
subst 17947 17948 17762 17952 17977
refl 17944
law 17979
subst 17946 625 17762 17978 17980
* 1 17745
= 17758 17982
= 17757 1
+ 5640 51
spec 17815 51 17816
s 5640
+ 5642 51
= 1 17988
= 17988 1
+ 5640 0
s 17991
+ 5642 0
s 17993
= 17994 193
add0 5640
law 17996
refl 17992
law 17998
subst 17995 17991 5640 17997 17999
addS 5640 0
law 18001
subst 17990 17992 17987 18000 18002
refl 17985
law 18004
subst 17989 17985 17987 18003 18005
= 17757 193
refl 630
law 18008
subst 18007 69 5640 5699 18009
subst 17984 17987 17985 18006 18010
subst 17984 17985 17761 17986 18011
refl 631
law 18013
subst 17983 630 17761 18012 18014
subst 17760 17944 17763 17981 18015
subst 17760 17763 17756 17943 18016
subst 17759 631 17756 18017 18014
+ 17755 51
+ 8689 5642
+ 17770 18020
+ 18021 51
= 18022 1
+ 51 17754
+ 17753 18024
+ 17770 456
+ 51 17779
= 18026 18027
* 17 16488
+ 18029 8
+ 18029 1
+ 5 18031
= 18030 18032
all 18033
spec 34 17753 2200
spec 18034 51 18035
spec 18028 17754 18036
+ 17754 51
+ 17753 18038
+ 18020 51
+ 17770 18040
= 18041 17779
= 18040 1
+ 9465 17761
+ 8689 456
= 18045 17796
spec 17788 51 17789
spec 18046 5640 18047
+ 9465 17985
+ 8689 17988
= 18050 17781
refl 18049
law 18052
subst 18051 17985 17761 17986 18053
+ 18020 1
+ 8689 17813
= 18055 18056
+ 8735 5
+ 18058 1
= 18059 17784
all 18060
spec 23 9465 2200
spec 18061 5640 18062
spec 18057 51 18063
subst 18043 18049 18044 18054 18064
subst 18043 18044 18024 18048 18065
refl 18039
law 18067
subst 18042 18038 18024 18066 18068
+ 18021 1
+ 17770 18055
= 18070 18071
+ 18029 5
+ 18073 1
= 18074 18030
all 18075
spec 23 17753 2200
spec 18076 17754 18077
spec 18072 51 18078
subst 18023 18039 18025 18069 18079
subst 18023 18025 17756 18037 18080
s 17755
= 1 18022
+ 17755 0
s 18084
+ 18021 0
s 18086
= 18087 193
add0 17755
law 18089
refl 18085
law 18091
subst 18088 18084 17755 18090 18092
addS 17755 0
law 18094
subst 18023 18085 18082 18093 18095
refl 18019
law 18097
subst 18083 18019 18082 18096 18098
= 17749 193
= 17748 1
* 1 5640
+ 18102 5
+ 1 18103
* 17 18104
* 5 5642
+ 18106 17
+ 5 18107
* 112 18108
= 18109 1
* 17 18103
+ 70 18111
* 112 18107
+ 148 18113
= 18114 1
+ 9465 18111
+ 8689 18113
= 18117 17781
= 18113 1
* 17 18102
+ 18120 69
* 112 18106
+ 18122 572
= 18123 1
+ 17753 69
+ 17770 572
= 18126 17779
refl 18125
law 18128
subst 18127 69 5640 5699 18129
+ 1 572
= 18123 18131
= 18122 1
* 17 5640
* 1 18134
* 5 17134
= 18136 59
= 17134 1
* 5640 17
spec 5708 17 5709
* 69 17
= 17140 5674
refl 18141
law 18143
subst 18142 69 5640 5699 18144
= 1 17140
* 572 1
* 112 70
= 18147 18148
spec 16699 5 16700
spec 18149 17 18150
subst 18146 18141 18134 18151 18144
subst 18138 18141 18139 18145 18152
subst 18138 18139 17752 18140 18153
refl 18135
law 18155
subst 18137 18134 17752 18154 18156
* 9465 5640
spec 17856 5640 17857
* 70 5640
* 148 5642
= 18161 16464
refl 18160
law 18163
subst 18162 70 9465 17862 18164
= 1 18161
spec 5665 5640 17867
subst 18166 18160 18120 18167 18164
subst 18133 18160 18158 18165 18168
subst 18133 18158 18135 18159 18169
subst 18133 18135 17753 18157 18170
refl 18121
law 18172
subst 18132 18120 17753 18171 18173
subst 18124 18125 17768 18130 18174
+ 18106 1
* 112 18176
+ 18122 478
= 18177 18178
spec 16666 18102 16667
spec 18179 5 18180
subst 18119 18121 17768 18175 18181
refl 18116
law 18183
subst 18118 18111 17768 18182 18184
+ 1 18113
= 18114 18186
refl 18112
law 18188
subst 18187 70 9465 17862 18189
subst 18115 18116 17774 18185 18190
spec 16666 1 16667
spec 9885 18103 18192
subst 18110 18112 17774 18191 18193
subst 18110 17774 17755 17791 18194
= 17748 478
= 17747 1
+ 18103 1
+ 18107 5
= 18199 1
+ 18102 13
+ 18106 8
+ 5 18176
= 18202 18203
* 17 16485
+ 18205 8
+ 18205 1
+ 5 18207
= 18206 18208
all 18209
spec 34 18102 2200
spec 18210 1 18211
spec 18204 5 18212
+ 18102 8
+ 18106 18
= 18215 18176
refl 18214
law 18217
subst 18216 8 13 16067 18218
+ 18107 1
+ 18106 25
= 18220 18221
+ 18205 5
+ 18223 1
= 18224 18206
all 18225
spec 23 18102 2200
spec 18226 5 18227
spec 18222 1 18228
subst 18200 18214 18201 18219 18229
subst 18200 18201 18104 18213 18230
= 17747 13
= 17746 1
* 5 17762
* 17 17765
= 18235 1
+ 5 18102
spec 15238 18102 15239
* 5 9465
+ 5495 18239
* 17 8689
+ 15881 18241
= 18242 1
+ 5 18239
+ 17 18241
= 18245 25
= 18241 1
* 64 17
spec 9422 17 9423
* 59 17
* 69 112
= 18251 5674
refl 18250
law 18253
subst 18252 59 64 9468 18254
= 1 18251
spec 84 17 9473
subst 18256 18250 18239 18257 18254
subst 18247 18250 18248 18255 18258
subst 18247 18248 18102 18249 18259
refl 18244
law 18261
subst 18246 18239 18102 18260 18262
+ 1 18241
= 18242 18264
refl 18240
law 18266
subst 18265 5495 5 15899 18267
subst 18243 18244 18237 18263 18268
spec 15906 9465 15907
subst 18236 18240 18237 18269 18270
subst 18236 18237 18103 18238 18271
= 17746 70
refl 626
law 18274
subst 18273 625 17762 17978 18275
subst 18233 18234 18103 18272 18276
refl 627
law 18278
subst 18232 626 18103 18277 18279
subst 18197 18198 18104 18231 18280
refl 628
law 18282
subst 18196 627 18104 18281 18283
subst 18101 18105 17755 18195 18284
refl 629
law 18286
subst 18100 628 17755 18285 18287
subst 17750 18082 18019 18099 18288
subst 17750 18019 17756 18081 18289
subst 17750 17756 631 18018 18290
gen 18291
gen 18292
gen 18293
mp 635 17744 18294
intro 18295
* 12629 5
* 13239 1
s 18298
= 18297 18299
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
= 58 234
imp 18307 89
all 18308
spec 14000 193 2200
spec 460 1 2200
mp 460 18310 18311
imp 853 186
imp 13863 18313
spec 17406 17 17407
spec 18314 112 18315
+ 193 5
= 18317 17
spec 644 5 2200
+ 6 17
= 18320 1
+ 51 13
+ 168 5
= 1 18323
= 18323 1
+ 51 17
+ 18326 5
= 18327 1
+ 51 18
= 18329 456
refl 7755
law 18331
subst 18330 8 13 16067 18332
+ 18326 1
+ 51 25
= 18334 18335
spec 7757 5 7758
spec 18336 1 18337
subst 18328 7755 18322 18333 18338
= 18323 13
= 168 1
+ 5 51
spec 15238 51 15239
+ 17 51
= 1 18344
= 18344 1
s 5279
s 5281
= 18348 193
refl 18347
law 18350
subst 18349 5279 5 5490 18351
addS 5 0
law 18353
subst 18346 18347 6 18352 18354
refl 18342
law 18356
subst 18345 18342 6 18355 18357
subst 18341 18342 7753 18343 18358
refl 7
law 18360
subst 18340 6 7753 18359 18361
subst 18325 7754 18322 18339 18362
subst 18324 7 18322 18363 18361
+ 456 5
spec 7757 1 7758
spec 7756 5 18366
= 18320 42
= 6 1
+ 1 51
spec 15 1 2200
spec 14 51 18371
= 1 18342
= 18342 1
+ 1 0
s 18375
= 18347 193
add0 1
law 18378
refl 18376
law 18380
subst 18377 18375 1 18379 18381
addS 1 0
law 18383
subst 18374 18376 193 18382 18384
refl 18370
law 18386
subst 18373 18370 193 18385 18387
subst 18369 18370 456 18372 18388
refl 18317
law 18390
subst 18368 193 456 18389 18391
subst 18321 18365 18322 18367 18392
subst 18321 18322 7 18364 18393
subst 18321 7 17 2200 18394
mp 18318 18319 18395
intro 18396
mp 646 18316 18397
mp 1770 18398 2200
mp 5054 18312 18399
* 14146 5
s 17667
= 18401 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
* 12629 1
* 12628 12628
* 12628 18411
s 18412
= 18410 18413
imp 18414 89
all 18415
= 456 12628
imp 18417 89
all 18418
imp 18419 89
spec 570 603 2200
spec 6738 234 6739
mp 6728 18422 6741
mp 14047 18423 2200
mp 18420 18421 18424
* 296 298
s 18426
* 18427 5
s 17652
= 18428 18429
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
* 335 17
* 335 14145
* 18437 18438
+ 18439 5
* 14146 18440
= 18441 18402
imp 18442 89
all 18443
imp 18444 89
* 373 12628
* 10810 18446
+ 18447 1
spec 18434 18448 2200
* 12629 18448
* 13239 18447
s 18451
= 18450 18452
spec 18443 18447 2200
= 18441 1
* 12629 18447
+ 18456 18410
* 14146 18439
+ 18458 18401
= 18459 1
+ 18456 18413
* 14145 14145
* 14145 18462
s 18463
+ 18458 18464
= 18465 1
* 735 18447
s 18467
+ 18456 18468
* 13177 18439
s 18470
+ 18458 18471
= 18472 1
+ 12629 735
* 18474 18447
s 18475
+ 14146 13177
* 18477 18439
s 18478
* 1 18439
s 18480
= 18479 18481
= 1 13268
= 13268 1
+ 373 168
* 18485 375
s 18486
+ 335 373
* 18488 337
s 18489
= 18490 1
+ 12628 735
s 18492
= 1 18477
+ 14146 1
+ 14145 1
s 18496
= 18495 18497
spec 11 12628 2200
spec 18498 735 18499
refl 18474
law 18501
subst 18494 18474 18493 18500 18502
= 18490 193
* 18488 1
+ 789 527
= 18505 18506
+ 296 5
* 18508 1
+ 6870 59
= 18509 18510
all 18511
spec 80 373 2200
spec 18512 168 18513
spec 18507 375 18514
refl 18487
law 18516
subst 18504 18486 18492 18515 18517
subst 18491 18493 18474 18503 18518
s 6537
= 13268 18520
s 1455
= 1 18488
addS 373 17
law 18524
refl 18485
law 18526
subst 18523 18485 18522 18525 18527
= 296 193
+ 335 112
= 1 18530
refl 1455
law 18532
subst 18531 1455 127 2200 18533
refl 335
law 18535
subst 18529 127 1455 18534 18536
subst 16035 18522 18485 18528 18537
refl 13239
law 18539
subst 18521 335 18485 18538 18540
subst 18484 18487 18474 18519 18541
subst 18483 13239 18474 18542 18540
refl 18476
law 18544
subst 18482 18474 13239 18543 18545
+ 18456 18467
s 18547
+ 18458 18470
s 18549
= 18550 193
= 1 18478
* 18477 1
* 14146 1
* 13177 1
+ 18554 18555
= 18553 18556
+ 18427 5
* 18558 1
* 18427 1
+ 18560 59
= 18559 18561
all 18562
spec 80 12629 2200
spec 18563 735 18564
spec 18557 18447 18565
refl 18475
law 18567
subst 18552 18475 18547 18566 18568
refl 18548
law 18570
subst 18551 18547 18475 18569 18571
addS 18456 18467
law 18573
subst 18473 18548 18476 18572 18574
subst 18473 18476 18452 18546 18575
+ 18458 193
= 18465 18577
= 1 18470
= 18470 1
* 168 10810
* 375 18446
* 18581 18582
* 337 18438
* 1 18584
= 18585 18463
* 373 18437
= 1 18587
= 18587 1
* 373 273
* 335 12393
= 18591 789
refl 18590
law 18593
subst 18592 273 375 2200 18594
+ 18106 8689
+ 5640 18596
+ 5 18597
= 1 18591
= 18591 1
+ 5 5640
* 16607 18601
* 16014 16468
= 18603 1
+ 18601 18596
+ 16468 1
+ 17 17813
= 18606 18607
spec 15787 5640 15788
spec 18608 18596 18609
* 51 18601
* 112 18601
+ 18611 18612
* 51 16468
* 127 16468
+ 18614 18615
= 18616 1
+ 18601 18612
+ 16468 18615
= 18619 18606
= 18615 1
+ 8689 18106
+ 1 8735
= 17785 18623
spec 15 8689 2200
spec 18624 18106 18625
* 112 5640
+ 148 18627
* 127 5642
+ 146 18629
= 18630 1
+ 8689 18627
+ 8735 18629
= 18633 17785
= 18629 1
* 5 572
* 17 2811
= 18637 70
refl 18636
law 18639
subst 18638 572 5642 16841 18640
* 8689 17
* 8735 1
* 17 2897
= 18643 18644
spec 5666 112 5667
spec 18645 17 18646
* 148 17
* 146 112
= 18649 5674
refl 18648
law 18651
subst 18650 148 8689 17173 18652
= 1 18649
* 146 1
* 127 70
= 18655 18656
spec 9187 5 9188
spec 18657 17 18658
subst 18654 18648 18627 18659 18652
subst 18635 18648 18642 18653 18660
subst 18635 18642 18636 18647 18661
subst 18635 18636 18106 18641 18662
refl 18632
law 18664
subst 18634 18627 18106 18663 18665
+ 1 18629
= 18630 18667
refl 18628
law 18669
subst 18668 148 8689 17173 18670
subst 18631 18632 18622 18666 18671
* 127 25
+ 146 2897
= 18673 18674
* 234 8
+ 5670 9238
= 18676 18677
all 18678
spec 74 112 2200
spec 18679 5 18680
spec 18675 5640 18681
subst 18621 18628 18622 18672 18682
subst 18621 18622 18596 18626 18683
refl 18618
law 18685
subst 18620 18612 18596 18684 18686
+ 1 18615
= 18616 18688
= 18614 1
* 51 5640
+ 238 18691
+ 8055 17218
= 18693 1
+ 5 18691
+ 17 17218
= 18696 25
spec 56 5640 2200
refl 18695
law 18699
subst 18697 18691 5640 18698 18700
+ 1 17218
= 18693 18702
refl 18692
law 18704
subst 18703 238 5 9523 18705
subst 18694 18695 18601 18701 18706
spec 17238 5640 17239
subst 18690 18692 18601 18707 18708
refl 18613
law 18710
subst 18689 18611 18601 18709 18711
subst 18617 18618 18605 18687 18712
spec 17333 18601 17334
subst 18604 18613 18605 18713 18714
subst 18604 18605 18598 18610 18715
* 16607 273
* 16014 12393
= 18718 17331
= 12393 1
* 18326 5
* 16607 17
= 18722 1
+ 238 69
+ 8055 572
= 18725 1
+ 5 69
+ 17 572
= 18728 25
refl 18727
law 18730
subst 18729 69 5640 5699 18731
= 18725 18131
refl 18724
law 18734
subst 18733 238 5 9523 18735
subst 18726 18727 18601 18732 18736
= 17312 17315
spec 8119 17 8120
spec 18738 5 18739
subst 18723 18724 18601 18737 18740
= 12393 9465
= 373 1
spec 13690 51 13691
= 1 16796
= 16796 1
= 16800 193
add0 17
law 18748
refl 18348
law 18750
subst 18747 5281 17 18749 18751
addS 17 0
law 18753
subst 18746 18348 168 18752 18754
refl 18344
law 18756
subst 18745 18344 168 18755 18757
subst 18743 18344 18326 18744 18758
refl 273
law 18760
subst 18742 168 18326 18759 18761
subst 18720 18721 18601 18741 18762
refl 18717
law 18764
subst 18719 273 18601 18763 18765
* 1 12393
= 18591 18767
subst 18768 373 16607 16813 18594
subst 18600 18717 18602 18766 18769
subst 18600 18602 18598 18716 18770
subst 18599 18590 18598 18771 18594
+ 5 8689
* 18326 18773
+ 17 8735
* 16607 18775
= 18776 1
+ 5640 18106
+ 18773 18778
+ 5642 18205
+ 18775 18780
= 18781 1
+ 8689 18778
+ 5 18783
+ 8735 18780
+ 17 18785
= 18786 25
= 18785 1
+ 5640 18622
+ 8735 18205
+ 5642 18790
= 18791 17813
refl 18789
law 18793
subst 18792 18622 18596 18626 18794
+ 8735 17813
+ 5642 17785
= 18796 18797
+ 8691 8
+ 8691 1
+ 5 18800
= 18799 18801
all 18802
spec 34 8689 2200
spec 18803 5640 18804
spec 18798 18106 18805
subst 18788 18789 18597 18795 18806
refl 18784
law 18808
subst 18787 18783 18597 18807 18809
+ 18775 1
+ 17 17785
= 18811 18812
spec 15787 8689 15788
spec 18813 18778 18814
subst 18782 18784 18598 18810 18815
* 51 18773
* 17 18773
+ 18817 18818
* 51 18775
* 112 18775
+ 18820 18821
= 18822 1
+ 18773 18818
+ 18775 18821
= 18825 18811
= 18821 1
+ 69 18241
* 112 8735
+ 572 18829
= 18830 1
+ 5640 18241
+ 5642 18829
= 18833 17813
= 18829 1
* 5640 112
spec 5708 112 5709
* 572 127
= 18838 9279
refl 18251
law 18840
subst 18839 69 5640 5699 18841
= 1 18838
spec 18149 112 18150
subst 18843 18251 18241 18844 18841
subst 18835 18251 18836 18842 18845
subst 18835 18836 18106 18837 18846
refl 18832
law 18848
subst 18834 18241 18106 18847 18849
+ 1 18829
= 18830 18851
refl 18828
law 18853
subst 18852 69 5640 5699 18854
subst 18831 18832 18778 18850 18855
* 112 25
+ 572 478
= 18857 18858
spec 16666 5 16667
spec 18859 8689 18860
subst 18827 18828 18778 18856 18861
refl 18824
law 18863
subst 18826 18818 18778 18862 18864
+ 1 18821
= 18822 18866
= 18820 1
+ 238 17910
* 51 8735
+ 8055 18870
= 18871 1
+ 5 17910
+ 17 18870
= 18874 25
spec 56 8689 2200
refl 18873
law 18877
subst 18875 17910 8689 18876 18878
+ 1 18870
= 18871 18880
refl 18869
law 18882
subst 18881 238 5 9523 18883
subst 18872 18873 18773 18879 18884
spec 17238 8689 17239
subst 18868 18869 18773 18885 18886
refl 18819
law 18888
subst 18867 18817 18773 18887 18889
subst 18823 18824 18779 18865 18890
spec 18738 18773 18739
subst 18777 18819 18779 18891 18892
subst 18777 18779 18598 18816 18893
* 18326 10810
* 16607 18437
= 18896 17312
= 18437 1
* 16607 5
* 16014 17
= 18900 1
+ 238 148
+ 8055 146
= 18903 1
+ 5 148
+ 17 146
= 18906 25
refl 18905
law 18908
subst 18907 148 8689 17173 18909
+ 1 146
= 18903 18911
refl 18902
law 18913
subst 18912 238 5 9523 18914
subst 18904 18905 18773 18910 18915
spec 17333 5 17334
subst 18901 18902 18773 18916 18917
= 18437 9465
refl 10810
law 18920
subst 18919 373 16607 16813 18921
subst 18898 18899 18773 18918 18922
refl 18895
law 18924
subst 18897 10810 18773 18923 18925
* 1 18437
= 18587 18927
refl 18581
law 18929
subst 18928 168 18326 18759 18930
subst 18589 18895 18774 18926 18931
subst 18589 18774 18598 18894 18932
subst 18589 18598 18590 18772 18933
subst 18589 18590 12628 18595 18934
subst 18588 18581 12628 18935 18930
* 14145 1
= 18937 18463
= 1 18584
= 18584 1
* 375 373
* 18941 12628
* 337 335
* 18943 14145
* 1 14145
= 18944 18945
spec 6551 373 6552
refl 18942
law 18948
subst 18946 18941 12628 18947 18949
= 1 18944
* 18943 1
* 337 789
= 18952 18953
spec 6582 373 6583
spec 18954 12628 18955
subst 18951 18942 18582 18956 18949
subst 18940 18942 18411 18950 18957
refl 18582
law 18959
subst 18939 18582 18411 18958 18960
refl 18412
law 18962
subst 18938 18411 18582 18961 18963
subst 18586 12628 18581 18936 18964
* 18437 1
* 13177 18966
* 18587 5622
= 18967 18968
* 13223 59
* 786 9738
= 18970 18971
all 18972
* 8030 59
* 1376 70
= 18974 18975
all 18976
all 18977
spec 578 168 2200
spec 18978 375 18979
spec 18973 10810 18980
spec 18969 18446 18981
subst 18580 18583 18412 18965 18982
refl 18467
law 18984
subst 18579 18467 18412 18983 18985
refl 18461
law 18987
subst 18578 18412 18467 18986 18988
subst 18466 18469 18452 18576 18989
+ 18458 1
= 18459 18991
refl 18457
law 18993
subst 18992 18410 18413 2200 18994
subst 18460 18461 18452 18990 18995
+ 18439 1
* 14146 18997
+ 18458 18554
= 18998 18999
* 18427 8
+ 18428 18560
= 19001 19002
all 19003
spec 74 12629 2200
spec 19004 18447 19005
spec 19000 1 19006
subst 18455 18457 18452 18996 19007
mp 18453 18454 19008
intro 19009
mp 18445 18449 19010
intro 19011
mp 18436 2200 19012
intro 19013
gen 19014
mp 18416 18425 19015
intro 19016
dne 19017
mp 18409 2200 19018
intro 19019
gen 19020
mp 18309 18400 19021
intro 19022
dne 19023
mp 18306 2200 19024
intro 19025
gen 19026
mp 601 2200 19027
intro 19028
dne 19029
intro 19030
intro 19031
intro 19032
intro 19033
gen 19034
gen 19035
gen 19036
gen 19037
mp 624 18296 19038
intro 19039
* 2811 69
= 19041 1
* 112 83
* 112 69
* 127 19044
= 19045 1
* 112 9421
* 146 148
= 1 19048
spec 18657 70 18658
refl 574
law 19051
subst 19049 574 19047 19050 19052
= 19045 2897
= 19044 1
* 17 148
= 1 19056
= 19056 1
= 19056 70
refl 9421
law 19060
subst 19059 70 9465 17862 19061
subst 19058 18239 18102 18260 19062
subst 19057 9421 18102 19063 19061
* 17 64
= 18627 1
* 1 69
= 18636 59
refl 19067
law 19069
subst 19068 69 5640 5699 19070
* 9465 5
spec 17856 5 17857
* 70 5
= 18648 9465
refl 19074
law 19076
subst 19075 70 9465 17862 19077
= 1 18648
spec 5665 5 17867
subst 19079 19074 19065 19080 19077
subst 19066 19074 19072 19078 19081
subst 19066 19072 19067 19073 19082
subst 19066 19067 18102 19071 19083
= 19044 478
refl 83
law 19086
subst 19085 59 64 9468 19087
subst 19055 19065 18102 19084 19088
subst 19055 18102 9421 19064 19089
refl 19043
law 19091
subst 19054 83 9421 19090 19092
subst 19046 19047 574 19053 19093
spec 17149 59 17150
subst 19042 19043 574 19094 19095
gen 19096
gen 19097
gen 19098
gen 19099
mp 579 19040 19100
intro 19101
spec 561 1 2200
mp 469 19103 2200
* 17 17751
s 19105
= 1403 19106
imp 19107 89
all 19108
imp 19109 89
s 59
* 6 19111
= 19112 565
spec 19108 19111 2200
s 64
* 193 19115
* 1 1
* 1 19117
s 19118
= 19116 19119
subst 2205 5 193 2200 2791
* 6 5
s 19122
* 12865 19123
= 19124 1
+ 19117 19118
+ 19117 19126
+ 19117 19127
+ 1 19128
+ 1 19129
+ 1 19130
+ 51 19131
+ 51 19132
* 193 193
* 193 19134
s 19135
* 6 6
* 6 19137
s 19138
= 1 19139
= 19139 1
+ 19132 51
+ 563 564
+ 563 19143
+ 563 19144
+ 5 19145
+ 5 19146
+ 5 19147
+ 51 19148
+ 19149 51
= 19150 1
+ 19131 51
+ 51 19152
+ 19148 51
+ 51 19154
= 19155 456
= 19154 1
+ 51 19130
+ 1 19158
spec 17268 19130 17270
+ 19130 51
+ 1 19161
+ 19147 51
+ 5 19163
= 19164 8
= 19163 1
+ 51 19129
+ 1 19167
spec 17268 19129 17270
+ 19129 51
+ 1 19170
+ 19146 51
+ 5 19172
= 19173 8
= 19172 1
+ 51 19128
+ 1 19176
spec 17268 19128 17270
+ 19128 51
+ 1 19179
+ 19145 51
+ 5 19181
= 19182 8
= 19181 1
+ 51 19127
+ 19117 19185
+ 563 456
+ 563 1
+ 51 19188
= 19187 19189
+ 17751 8
+ 17751 1
+ 5 19192
= 19191 19193
all 19194
spec 34 19117 2200
spec 19195 51 19196
spec 19190 19127 19197
+ 19127 51
+ 19117 19199
+ 19144 51
+ 563 19201
= 19202 19188
= 19201 1
+ 51 19126
+ 19117 19205
spec 19190 19126 19197
+ 19126 51
+ 19117 19208
+ 19143 51
+ 563 19210
= 19211 19188
= 19210 1
+ 51 19118
+ 19117 19214
spec 19190 19118 19197
+ 19118 51
+ 19117 19217
+ 564 51
+ 563 19219
= 19220 19188
+ 564 1
+ 1 564
= 19222 19223
spec 15 19118 2200
spec 19224 51 19225
refl 19218
law 19227
subst 19221 19217 19214 19226 19228
+ 19143 1
+ 563 19222
= 19230 19231
+ 17751 5
+ 19233 1
= 19234 19191
all 19235
spec 23 19117 2200
spec 19236 19118 19237
spec 19232 51 19238
subst 19213 19218 19215 19229 19239
subst 19213 19215 19205 19216 19240
refl 19209
law 19242
subst 19212 19208 19205 19241 19243
+ 19144 1
+ 563 19230
= 19245 19246
spec 19236 19126 19237
spec 19247 51 19248
subst 19204 19209 19206 19244 19249
subst 19204 19206 19185 19207 19250
refl 19200
law 19252
subst 19203 19199 19185 19251 19253
+ 19145 1
+ 563 19245
= 19255 19256
spec 19236 19127 19237
spec 19257 51 19258
subst 19184 19200 19186 19254 19259
subst 19184 19186 19176 19198 19260
refl 19180
law 19262
subst 19183 19179 19176 19261 19263
+ 19146 1
+ 5 19255
= 19265 19266
spec 22 19128 15828
spec 19267 51 19268
subst 19175 19180 19177 19264 19269
subst 19175 19177 19167 19178 19270
refl 19171
law 19272
subst 19174 19170 19167 19271 19273
+ 19147 1
+ 5 19265
= 19275 19276
spec 22 19129 15828
spec 19277 51 19278
subst 19166 19171 19168 19274 19279
subst 19166 19168 19158 19169 19280
refl 19162
law 19282
subst 19165 19161 19158 19281 19283
+ 19148 1
+ 5 19275
= 19285 19286
spec 22 19130 15828
spec 19287 51 19288
subst 19157 19162 19159 19284 19289
subst 19157 19159 19132 19160 19290
refl 19153
law 19292
subst 19156 19152 19132 19291 19293
+ 19149 1
+ 51 19285
= 19295 19296
spec 7757 19131 7758
spec 19297 51 19298
subst 19151 19153 19133 19294 19299
s 19132
= 1 19150
+ 19132 0
s 19303
+ 19149 0
s 19305
= 19306 193
add0 19132
law 19308
refl 19304
law 19310
subst 19307 19303 19132 19309 19311
addS 19132 0
law 19313
subst 19151 19304 19301 19312 19314
refl 19142
law 19316
subst 19302 19142 19301 19315 19317
= 19139 193
= 19138 1
+ 1 19117
+ 1 19321
+ 51 19322
* 456 19323
+ 5 563
+ 5 19325
+ 51 19326
* 7753 19327
= 19328 1
+ 1 19127
+ 19323 19330
+ 5 19144
+ 19327 19332
= 19333 1
+ 19322 19330
+ 51 19335
+ 19326 19332
+ 51 19337
= 19338 456
= 19337 1
+ 19321 19330
+ 1 19341
+ 19325 19332
+ 5 19343
= 19344 8
= 19343 1
+ 19117 19330
+ 1 19347
+ 563 19332
+ 5 19349
= 19350 8
+ 563 8
+ 5 19188
= 19352 19353
spec 19195 1 19196
spec 19354 19127 19355
refl 19348
law 19357
subst 19351 19347 19129 19356 19358
+ 19325 1
= 19360 19353
spec 22 19117 15828
spec 19361 19330 19362
subst 19346 19348 19130 19359 19363
refl 19342
law 19365
subst 19345 19341 19130 19364 19366
+ 19326 1
+ 5 19360
= 19368 19369
spec 22 19321 15828
spec 19370 19330 19371
subst 19340 19342 19131 19367 19372
refl 19336
law 19374
subst 19339 19335 19131 19373 19375
+ 19327 1
+ 51 19368
= 19377 19378
spec 7757 19322 7758
spec 19379 19330 19380
subst 19334 19336 19132 19376 19381
* 51 19323
* 1 19323
+ 19383 19384
* 51 19327
* 5 19327
+ 19386 19387
= 19388 1
+ 19323 19384
+ 19327 19387
= 19391 19377
= 19387 1
* 1 19322
+ 52 19394
* 5 19326
+ 5495 19396
= 19397 1
+ 1 19394
+ 5 19396
= 19400 8
= 19396 1
* 1 19321
+ 19117 19403
* 5 19325
+ 563 19405
= 19406 19188
* 5 8
+ 563 59
= 19408 19409
spec 73 1 15927
spec 19410 19117 19411
refl 19404
law 19413
subst 19407 19403 19126 19412 19414
spec 19410 19321 19411
subst 19402 19404 19127 19415 19416
refl 19399
law 19418
subst 19401 19394 19127 19417 19419
+ 1 19396
= 19397 19421
refl 19395
law 19423
subst 19422 52 1 5498 19424
subst 19398 19399 19330 19420 19425
spec 15941 19322 15942
subst 19393 19395 19330 19426 19427
refl 19390
law 19429
subst 19392 19384 19330 19428 19430
+ 1 19387
= 19388 19432
= 19386 1
* 51 19322
+ 17907 19435
* 51 19326
+ 17907 19437
= 19438 1
+ 51 19435
+ 51 19437
= 19441 456
= 19437 1
* 51 19321
+ 55 19444
* 51 19325
+ 238 19446
= 19447 1
+ 1 19444
+ 5 19446
= 19450 8
= 19446 1
* 51 19117
+ 55 19453
* 51 563
+ 238 19455
= 19456 1
+ 1 19453
+ 5 19455
= 19459 8
spec 56 19117 2200
refl 19458
law 19462
subst 19460 19453 19117 19461 19463
+ 1 19455
= 19456 19465
refl 19454
law 19467
subst 19466 55 1 9904 19468
subst 19457 19458 19321 19464 19469
spec 9356 1 9357
spec 9355 19117 19471
subst 19452 19454 19321 19470 19472
refl 19449
law 19474
subst 19451 19444 19321 19473 19475
+ 1 19446
= 19447 19477
refl 19445
law 19479
subst 19478 55 1 9904 19480
subst 19448 19449 19322 19476 19481
spec 9355 19321 19471
subst 19443 19445 19322 19482 19483
refl 19440
law 19485
subst 19442 19435 19322 19484 19486
+ 1 19437
= 19438 19488
refl 19436
law 19490
subst 19489 17907 51 17922 19491
subst 19439 19440 19323 19487 19492
spec 17929 19322 17930
subst 19434 19436 19323 19493 19494
refl 19385
law 19496
subst 19433 19383 19323 19495 19497
subst 19389 19390 19331 19431 19498
spec 8119 1 8120
spec 8118 19323 19500
subst 19329 19385 19331 19499 19501
subst 19329 19331 19132 19382 19502
* 456 19134
* 7753 19137
= 19505 8116
= 19137 1
* 456 456
* 7753 7753
= 19509 1
+ 456 19321
spec 7756 19321 18366
* 1 456
+ 17927 19513
* 51 7753
* 5 7753
+ 19515 19516
= 19517 1
+ 456 19513
+ 7753 19516
= 19520 7754
= 19516 1
+ 52 19117
+ 5495 563
+ 1 563
= 19524 19525
refl 19523
law 19527
subst 19526 52 1 5498 19528
spec 15941 1 15942
subst 19522 19523 19321 19529 19530
refl 19519
law 19532
subst 19521 19513 19321 19531 19533
+ 1 19516
= 19517 19535
= 19515 1
+ 17907 238
= 19538 1
+ 51 55
+ 51 238
= 19541 456
refl 19540
law 19543
subst 19542 55 1 9904 19544
+ 1 238
= 19538 19546
refl 17928
law 19548
subst 19547 17907 51 17922 19549
subst 19539 19540 456 19545 19550
spec 17929 1 17930
subst 19537 17928 456 19551 19552
refl 19514
law 19554
subst 19536 17927 456 19553 19555
subst 19518 19519 19511 19534 19556
spec 8118 456 19500
subst 19510 19514 19511 19557 19558
subst 19510 19511 19323 19512 19559
* 456 193
* 7753 6
= 19562 8116
refl 19561
law 19564
subst 19563 193 456 18389 19565
* 1 6
= 19137 19567
refl 19134
law 19569
subst 19568 193 456 18389 19570
subst 19507 19561 19508 19566 19571
subst 19507 19508 19323 19560 19572
refl 19504
law 19574
subst 19506 19134 19323 19573 19575
* 1 19137
= 19138 19577
refl 19135
law 19579
subst 19578 193 456 18389 19580
subst 19320 19504 19324 19576 19581
subst 19320 19324 19132 19503 19582
refl 19136
law 19584
subst 19319 19135 19132 19583 19585
subst 19141 19301 19142 19318 19586
subst 19141 19142 19133 19300 19587
subst 19140 19136 19133 19588 19585
+ 51 456
+ 51 19321
* 19590 19591
+ 51 7753
+ 51 19325
* 19593 19594
= 19595 1
+ 1 19330
+ 51 19597
+ 19591 19598
+ 5 19332
+ 51 19600
+ 19594 19601
= 19602 1
+ 19321 19598
+ 51 19604
+ 19325 19601
+ 51 19606
= 19607 456
= 19606 1
+ 19117 19598
+ 1 19610
+ 563 19601
+ 5 19612
= 19613 8
= 19612 1
+ 19117 19597
+ 51 19616
+ 563 19600
+ 51 19618
= 19619 456
= 19618 1
spec 19354 19330 19355
subst 19621 19348 19130 19359 19622
refl 19617
law 19624
subst 19620 19616 19130 19623 19625
spec 19190 19597 19197
subst 19615 19617 19158 19626 19627
refl 19611
law 19629
subst 19614 19610 19158 19628 19630
spec 19361 19598 19362
subst 19609 19611 19159 19631 19632
subst 19609 19159 19132 19160 19633
refl 19605
law 19635
subst 19608 19604 19132 19634 19636
+ 19594 1
+ 51 19360
= 19638 19639
spec 7757 19321 7758
spec 19640 19598 19641
subst 19603 19605 19133 19637 19642
* 51 19591
* 456 19591
+ 19644 19645
* 51 19594
* 7753 19594
+ 19647 19648
= 19649 1
+ 19591 19645
+ 19594 19648
= 19652 19638
= 19648 1
+ 1 19126
+ 19591 19655
+ 5 19143
+ 19594 19657
= 19658 1
+ 19321 19655
+ 51 19660
+ 19325 19657
+ 51 19662
= 19663 456
= 19662 1
+ 19117 19655
+ 1 19666
+ 563 19657
+ 5 19668
= 19669 8
spec 19354 19126 19355
refl 19667
law 19672
subst 19670 19666 19330 19671 19673
spec 19361 19655 19362
subst 19665 19667 19597 19674 19675
refl 19661
law 19677
subst 19664 19660 19597 19676 19678
spec 19640 19655 19641
subst 19659 19661 19598 19679 19680
* 1 19591
+ 19644 19682
* 5 19594
+ 19647 19684
= 19685 1
+ 19591 19682
+ 19594 19684
= 19688 19638
= 19684 1
+ 52 19403
+ 5495 19405
= 19692 1
+ 1 19403
+ 5 19405
= 19695 8
refl 19694
law 19697
subst 19696 19403 19126 19412 19698
+ 1 19405
= 19692 19700
refl 19691
law 19702
subst 19701 52 1 5498 19703
subst 19693 19694 19655 19699 19704
spec 15941 19321 15942
subst 19690 19691 19655 19705 19706
refl 19687
law 19708
subst 19689 19682 19655 19707 19709
+ 1 19684
= 19685 19711
= 19647 1
+ 17907 19444
+ 17907 19446
= 19715 1
+ 51 19444
+ 51 19446
= 19718 456
refl 19717
law 19720
subst 19719 19444 19321 19473 19721
= 19715 19477
refl 19714
law 19724
subst 19723 17907 51 17922 19725
subst 19716 19717 19591 19722 19726
spec 17929 19321 17930
subst 19713 19714 19591 19727 19728
refl 19683
law 19730
subst 19712 19644 19591 19729 19731
subst 19686 19687 19656 19710 19732
spec 8118 19591 19500
subst 19654 19683 19656 19733 19734
subst 19654 19656 19598 19681 19735
refl 19651
law 19737
subst 19653 19645 19598 19736 19738
+ 1 19648
= 19649 19740
refl 19646
law 19742
subst 19741 19644 19591 19729 19743
subst 19650 19651 19599 19739 19744
* 19593 1
+ 55 8116
= 19746 19747
spec 8119 456 8120
spec 19748 19591 19749
subst 19596 19646 19599 19745 19750
subst 19596 19599 19133 19643 19751
* 193 1
s 19753
* 19590 19754
* 19593 19123
= 19756 19746
= 19123 1
+ 19321 51
+ 19325 51
= 19760 1
+ 51 19117
+ 1 19762
spec 17268 19117 17270
+ 19117 51
+ 1 19765
+ 563 51
+ 5 19767
= 19768 8
= 19188 19525
spec 15 19117 2200
spec 19770 51 19771
refl 19766
law 19773
subst 19769 19765 19762 19772 19774
spec 19361 51 19362
subst 19761 19766 19763 19775 19776
subst 19761 19763 19591 19764 19777
s 19321
= 1 19760
+ 19321 0
s 19781
+ 19325 0
s 19783
= 19784 193
add0 19321
law 19786
refl 19782
law 19788
subst 19785 19781 19321 19787 19789
addS 19321 0
law 19791
subst 19761 19782 19779 19790 19792
refl 19759
law 19794
subst 19780 19759 19779 19793 19795
= 19123 193
= 19122 1
* 456 1
* 7753 5
= 19800 1
+ 55 19117
+ 238 563
= 19803 19525
refl 19802
law 19805
subst 19804 55 1 9904 19806
spec 8118 1 19500
subst 19801 19802 19321 19807 19808
= 19122 64
refl 19753
law 19811
subst 19810 193 456 18389 19812
subst 19798 19799 19321 19809 19813
refl 19754
law 19815
subst 19797 19753 19321 19814 19816
subst 19758 19779 19759 19796 19817
subst 19758 19759 19591 19778 19818
refl 19755
law 19820
subst 19757 19754 19591 19819 19821
* 1 19123
= 19124 19823
s 193
= 12865 1
+ 456 51
+ 7753 51
= 19828 1
+ 51 18370
+ 51 18342
= 19831 456
refl 19830
law 19833
subst 19832 18370 456 18372 19834
spec 7756 51 18366
subst 19829 19830 19590 19835 19836
s 456
= 1 19828
+ 456 0
s 19840
+ 7753 0
s 19842
= 19843 193
add0 456
law 19845
refl 19841
law 19847
subst 19844 19840 456 19846 19848
addS 456 0
law 19850
subst 19829 19841 19838 19849 19851
refl 19827
law 19853
subst 19839 19827 19838 19852 19854
= 12865 193
refl 19825
law 19857
subst 19856 193 456 18389 19858
subst 19826 19838 19827 19855 19859
subst 19826 19827 19590 19837 19860
* 19825 19754
refl 19862
law 19863
subst 19824 19825 19590 19861 19864
subst 19125 19755 19592 19822 19865
subst 19125 19592 19133 19752 19866
subst 19125 19133 19136 19589 19867
subst 19120 193 5 19121 19868
mp 19113 19114 19869
intro 19870
mp 19110 2200 19871
intro 19872
gen 19873
mp 196 19104 19874
intro 19875
dne 19876
intro 19877
gen 19878
mp 571 19102 19879
intro 19880
spec 5553 1 5554
mp 469 19882 2200
mp 3263 19883 3305
intro 19884
mp 192 3317 19885
intro 19886
gen 19887
mp 562 19881 19888
intro 19889
imp 549 89
all 19891
= 14532 17
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 834 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
* 193 5
spec 539 19903 2200
spec 19902 17 19904
imp 842 89
all 19906
imp 19907 89
spec 19906 1 2200
imp 14539 842
* 604 1
+ 19911 5
= 19912 375
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 12358 19917
imp 19918 89
imp 19919 12367
all 19920
= 542 337
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 263 19926
imp 19927 89
= 337 265
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 263 19933
imp 19934 89
imp 19928 19935
all 19936
all 19937
spec 553 112 2200
spec 19938 17 19939
spec 19921 5 19940
spec 19910 1 19941
mp 549 19942 2200
mp 272 19909 19943
intro 19944
mp 19908 2200 19945
intro 19946
gen 19947
mp 19892 19905 19948
intro 19949
dne 19950
gen 19951
gen 19952
gen 19953
mp 560 19890 19954
intro 19955
mp 548 2200 14678
intro 19957
dne 19958
mp 263 2200 19959
mp 546 2200 2200
intro 19961
intro 19962
mp 548 2200 19963
intro 19964
dne 19965
spec 687 1 2200
= 1 14691
subst 19968 542 127 2200 14699
subst 2810 542 265 14700 19969
mp 266 19967 19970
intro 19971
mp 689 2200 19972
intro 19973
gen 19974
mp 545 19966 19975
intro 19976
dne 19977
mp 269 19960 19978
intro 19979
intro 19980
gen 19981
gen 19982
gen 19983
gen 19984
mp 554 19956 19985
intro 19986
= 528 168
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
imp 526 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 538 19997
all 19998
= 7 168
imp 20000 89
all 20001
imp 20002 89
+ 1403 5
= 20004 0
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 20003 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
ind 538
+ 58 0
= 20016 0
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
imp 460 20021
imp 20022 89
spec 20012 0 2200
mp 460 2200 18311
* 193 0
+ 20026 0
= 20027 0
spec 20018 0 2200
* 6 0
+ 20030 0
= 20031 1
mul0 193
law 20033
add0 20026
law 20035
subst 20032 20026 0 20034 20036
mp 20028 20029 20037
intro 20038
mp 20020 20025 20039
intro 20040
mp 20023 20024 20041
intro 20042
mp 20014 20015 20043
+ 789 5
= 20045 373
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 5095 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
mp 532 2200 2200
intro 20056
intro 20057
mp 534 2200 20058
intro 20059
dne 20060
+ 6870 5
= 20062 335
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 17511 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
= 6 373
imp 20073 89
= 4101 335
imp 20075 89
all 20076
imp 20077 89
+ 789 168
= 20079 373
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
imp 20078 20084
imp 20085 89
spec 20070 6 2200
imp 18341 89
imp 20088 4171
imp 11401 20089
spec 210 6 2200
spec 20090 373 20091
mp 13880 20092 2200
mp 20074 20093 2200
mp 20078 2200 20094
+ 527 6
= 20096 168
spec 20081 1 2200
+ 786 168
= 20099 1
s 528
s 14721
= 20102 193
refl 20101
law 20104
subst 20103 528 17 2200 20105
addS 527 5
law 20107
subst 20100 20101 168 20106 20108
mp 20097 20098 20109
intro 20110
mp 20083 20095 20111
intro 20112
mp 20086 20087 20113
intro 20114
mp 20072 2200 20115
intro 20116
+ 789 0
= 20118 373
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 6732 20123
imp 20124 89
spec 20070 0 2200
spec 460 112 2200
mp 6732 2200 20127
* 373 193
+ 20129 0
= 20130 168
spec 20120 193 2200
+ 15124 0
= 20133 1
+ 527 373
= 14969 1
+ 64 1
+ 64 168
= 20137 20138
= 1 335
= 1 168
refl 6
law 20142
subst 20141 6 373 2200 20143
refl 373
law 20145
subst 20140 373 6 20144 20146
+ 58 6
refl 20148
law 20149
subst 20139 6 373 20147 20150
subst 20136 20096 168 20109 20151
mulS 373 1
law 20153
add0 20129
law 20155
subst 20134 20129 20135 20154 20156
subst 20134 20135 168 20152 20157
mp 20131 20132 20158
intro 20159
mp 20122 20128 20160
intro 20161
mp 20125 20126 20162
intro 20163
mp 20072 2200 20164
intro 20165
mp 20074 20117 20166
intro 20167
dne 20168
mp 20072 2200 20169
intro 20170
gen 20171
mp 531 20061 20172
intro 20173
dne 20174
intro 20175
mp 534 2200 14860
intro 20177
dne 20178
mp 526 20176 20179
mp 20055 2200 20180
intro 20181
gen 20182
mp 537 2200 20183
intro 20184
dne 20185
intro 20186
gen 20187
mp 19999 20044 20188
gen 20189
mp 540 19987 20190
intro 20191
imp 4176 508
imp 469 20193
all 20194
imp 20195 512
imp 20196 89
imp 20197 89
imp 469 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 520 20203
all 20204
imp 3236 508
imp 469 20206
all 20207
imp 20208 200
imp 20209 89
imp 20210 89
imp 469 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
ind 520
= 59 168
imp 20218 89
all 20219
imp 20220 89
imp 3236 20221
imp 469 20222
all 20223
imp 102 89
imp 20224 20225
imp 20226 89
imp 20227 89
imp 460 20228
imp 20229 89
spec 20214 193 2200
= 456 0
imp 20232 89
all 20233
imp 20234 89
spec 181 0 2200
imp 108 469
imp 465 20237
all 20238
spec 125 51 2200
spec 20239 1 20240
spec 20238 0 20241
mp 469 20242 2200
mp 3236 20243 2200
mp 20235 20236 20244
intro 20245
dne 20246
intro 20247
intro 20248
gen 20249
mp 20224 2200 20250
mp 102 20251 14514
intro 20252
mp 20227 20025 20253
intro 20254
mp 20230 20231 20255
intro 20256
mp 20216 20217 20257
= 8 335
imp 20259 89
all 20260
imp 20261 89
imp 20262 508
imp 469 20263
all 20264
imp 853 89
imp 20265 20266
imp 20267 89
imp 20268 89
imp 469 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
* 5 168
= 456 20275
imp 20276 89
all 20277
imp 20278 89
* 17 373
= 59 20280
imp 20281 89
all 20282
imp 20283 89
imp 4176 20284
imp 469 20285
all 20286
= 113 20275
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20287 20292
imp 20293 89
imp 20294 89
imp 20279 20295
imp 20296 89
spec 20272 19567 2200
= 456 168
imp 20299 89
all 20300
imp 20301 89
spec 476 1 2200
spec 475 6 20303
mp 469 20304 2200
spec 460 5 2200
mp 20302 20305 20306
mp 20279 2200 20307
imp 20141 89
= 70 112
imp 20310 89
all 20311
imp 20312 89
= 70 148
imp 20314 89
all 20315
imp 20316 89
imp 20313 20317
spec 489 1 2200
spec 488 5 20319
spec 20318 168 20320
imp 587 639
imp 469 20322
spec 20323 1 2200
mp 469 20324 2200
spec 491 17 17633
spec 209 168 15212
mp 4176 20327 2200
mp 20309 20328 2200
mp 526 20326 20329
mp 504 20325 20330
mp 508 20321 20331
mp 20284 2200 20332
intro 20333
= 64 20275
spec 20282 5 2200
= 9465 20280
subst 2899 1 168 2200 3051
* 1 373
= 527 20339
spec 66 168 2200
spec 20340 5 20341
subst 20337 168 1 20338 20342
mp 20335 20336 20343
intro 20344
mp 20284 2200 20345
intro 20346
mp 20309 20334 20347
intro 20348
dne 20349
intro 20350
intro 20351
gen 20352
mp 20287 2200 20353
= 8 20275
imp 20355 89
all 20356
imp 20357 89
spec 13682 1 13683
spec 15367 19567 20359
mp 121 20360 2200
spec 499 1 2200
spec 498 6 20362
mp 20302 20363 20306
mp 20358 20361 20364
mp 20291 20354 20365
intro 20366
mp 20294 20308 20367
intro 20368
mp 20297 20298 20369
intro 20370
intro 20371
mp 121 2200 2200
intro 20373
intro 20374
mp 513 2200 20375
intro 20376
dne 20377
mp 121 20372 20378
intro 20379
mp 511 2200 2200
intro 20381
intro 20382
mp 513 2200 20383
intro 20384
dne 20385
mp 511 20380 20386
intro 20387
mp 514 2200 2200
intro 20389
intro 20390
mp 516 2200 20391
intro 20392
dne 20393
mp 514 20388 20394
intro 20395
mp 516 2200 13841
intro 20397
dne 20398
mp 469 20396 20399
intro 20400
mp 517 20401 2200
mp 20274 2200 20402
intro 20403
gen 20404
mp 519 2200 20405
intro 20406
dne 20407
intro 20408
gen 20409
mp 20205 20258 20410
gen 20411
mp 522 20192 20412
intro 20413
+ 15881 1
= 20415 69
imp 20416 89
all 20417
imp 20418 89
= 25 15881
imp 20420 89
all 20421
imp 20422 89
= 113 16652
imp 20424 89
all 20425
imp 20426 89
+ 16652 1
= 20428 5
imp 20429 89
all 20430
imp 20431 89
imp 20432 121
imp 20427 20433
spec 15368 5495 15369
spec 20434 59 20435
= 5 5495
spec 15219 5495 15220
= 1 15881
refl 5495
law 20440
subst 20439 5495 5 15899 20441
mp 20437 20438 20442
mp 20423 20436 20443
= 20428 148
imp 20445 89
all 20446
imp 20447 89
imp 469 20448
imp 4831 20449
= 147 16663
imp 20451 89
all 20452
imp 20453 89
imp 108 20454
imp 4887 20455
all 20456
= 2380 112
imp 20458 89
all 20459
imp 20460 89
+ 5645 1
= 20462 148
imp 20463 89
all 20464
imp 20465 89
imp 108 20466
imp 20461 20467
all 20468
all 20469
spec 157 5 2200
spec 20470 5 20471
spec 20457 51 20472
spec 20450 1 20473
mp 5251 20474 13874
mp 469 20475 2200
mp 20419 20444 20476
intro 20477
gen 20478
gen 20479
mp 500 20414 20480
intro 20481
+ 18344 1
= 20483 18342
imp 20484 89
all 20485
imp 20486 89
= 8191 18
imp 20488 89
all 20489
imp 20490 89
imp 20491 15365
all 20492
spec 166 5 2200
spec 20493 1 20494
spec 164 51 20495
= 169 18342
imp 20497 89
all 20498
imp 20499 89
= 20483 168
imp 20501 89
all 20502
imp 20503 89
+ 16796 1
= 20505 373
imp 20506 89
all 20507
imp 20508 89
= 20505 5
imp 20510 89
all 20511
imp 20512 89
imp 11401 20513
imp 20509 20514
+ 16036 1
= 20516 17
imp 20517 89
all 20518
imp 20519 89
= 20516 5
imp 20521 89
all 20522
imp 20523 89
imp 108 20524
imp 20520 20525
all 20526
spec 125 18342 2200
spec 20527 6 20528
spec 20515 18370 20529
= 18342 6
imp 18346 20513
spec 110 18342 2200
spec 20532 6 20533
subst 20141 6 7753 18359 20143
subst 18346 7753 6 20535 18343
mp 20531 20534 20536
mp 20504 20530 20537
= 7 18342
imp 20539 89
all 20540
imp 20541 89
= 374 168
imp 20543 89
all 20544
imp 20545 89
imp 186 11401
imp 20546 20547
spec 11406 193 11407
spec 20548 18370 20549
mp 173 20550 2200
= 193 18370
imp 18369 186
spec 110 193 2200
spec 20553 18370 20554
subst 18373 18370 456 18372 18387
subst 18369 456 18370 20556 18389
mp 20552 20555 20557
mp 20542 20551 20558
mp 20500 20538 20559
mp 20487 20496 20560
intro 20561
gen 20562
gen 20563
mp 493 20482 20564
intro 20565
= 2897 572
imp 20567 89
all 20568
imp 20569 89
* 112 64
= 20571 69
spec 20568 64 2200
* 127 5640
= 20574 1
* 478 5
* 16663 17
= 20577 9465
refl 20576
law 20579
subst 20578 478 17 2200 20580
= 1 20577
spec 9187 1 9188
spec 16698 5 20583
subst 20582 20576 20571 20584 20580
subst 20575 20576 69 20581 20585
mp 20572 20573 20586
intro 20587
mp 20570 2200 20588
intro 20589
gen 20590
mp 481 2200 20591
intro 20592
dne 20593
intro 20594
gen 20595
gen 20596
gen 20597
mp 490 20566 20598
intro 20599
+ 17907 1
= 20601 69
imp 20602 89
all 20603
imp 20604 89
= 456 17907
imp 20606 89
all 20607
imp 20608 89
= 20601 5
imp 20610 89
all 20611
imp 20612 89
imp 20613 469
imp 20609 20614
spec 20239 17907 20240
spec 20615 59 20616
= 51 17907
= 51 1
imp 20619 469
spec 110 51 2200
spec 20620 17907 20621
= 1 17907
refl 17907
law 20624
subst 20623 17907 51 17922 20625
mp 20618 20622 20626
mp 20609 20617 20627
= 20601 148
imp 20629 89
all 20630
imp 20631 89
imp 469 20632
imp 716 20633
= 15425 16663
imp 20635 89
all 20636
imp 20637 89
imp 108 20638
imp 583 20639
all 20640
spec 15440 5 15441
spec 20641 51 20642
spec 20634 1 20643
mp 465 20644 2200
mp 469 20645 2200
mp 20605 20628 20646
intro 20647
intro 20648
gen 20649
gen 20650
mp 477 20600 20651
intro 20652
imp 97 460
spec 175 0 2200
spec 20654 1 20655
mp 97 20656 3269
gen 20657
mp 461 20653 20658
intro 20659
= 51 245
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 243 20665
imp 20666 89
= 51 265
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 263 20672
imp 20673 89
= 51 284
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 282 20679
imp 20680 89
imp 20674 20681
imp 440 20682
all 20683
all 20684
imp 20667 89
imp 20685 20686
imp 20687 89
imp 20688 89
imp 20667 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
spec 453 51 2200
s 17907
= 237 20696
imp 20697 89
all 20698
imp 20699 89
* 1 20696
+ 20701 51
= 51 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 20700 20707
imp 20708 89
* 168 51
s 20710
= 7 20711
imp 20712 89
all 20713
imp 20714 89
* 1 20711
+ 20716 5
= 51 20717
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 20715 20722
imp 20723 89
* 276 51
s 20725
= 275 20726
imp 20727 89
all 20728
imp 20729 89
* 1 20726
+ 20731 273
= 51 20732
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
imp 20730 20737
imp 20738 89
imp 20724 20739
imp 440 20740
all 20741
all 20742
imp 20709 89
imp 20743 20744
imp 20745 89
imp 20746 89
imp 20709 20747
imp 20748 89
spec 20692 51 2200
+ 236 0
= 20751 20696
spec 20698 0 2200
= 20751 1
+ 51 51
= 1 20696
= 20696 1
= 1 20755
= 20755 1
+ 51 0
s 20760
= 20761 193
refl 20761
law 20763
subst 20762 20760 51 5103 20764
addS 51 0
law 20766
subst 20759 20761 236 20765 20767
refl 20755
law 20769
subst 20758 20755 236 20768 20770
= 20696 193
refl 20696
law 20773
subst 20772 17907 51 17922 20774
subst 20757 236 20755 20771 20775
subst 20756 20696 20755 20776 20774
+ 20755 0
add0 20755
law 20779
= 20751 18375
refl 20751
law 20782
subst 20781 236 20755 20771 20783
subst 20754 20778 20755 20780 20784
subst 20754 20755 20696 20777 20785
mp 20752 20753 20786
intro 20787
mp 20700 2200 20788
* 0 20696
+ 20790 51
= 51 20791
spec 20704 0 2200
= 1 20791
= 20791 1
+ 0 51
spec 3 51 2200
= 20791 18370
= 20790 1
* 0 20755
spec 49 20755 2200
= 20790 48
refl 20790
law 20803
subst 20802 20696 20755 20776 20804
subst 20799 20800 0 20801 20805
refl 20791
law 20807
subst 20798 20790 0 20806 20808
subst 20795 20796 51 20797 20809
subst 20794 20791 51 20810 20808
mp 20792 20793 20811
intro 20812
mp 20706 20789 20813
intro 20814
mp 20709 2200 20815
mp 20743 2200 13924
mp 20709 20817 20815
intro 20818
mp 20746 20816 20819
intro 20820
mp 20749 20750 20821
intro 20822
mp 20694 20695 20823
intro 20824
mp 455 20660 20825
intro 20826
intro 3272
mp 232 2200 20828
spec 11406 1 11407
spec 17405 5 20830
mp 186 20831 2200
mp 204 20832 2200
mp 5246 13910 20833
intro 20834
dne 20835
intro 20836
mp 430 20829 20837
intro 20838
intro 20839
gen 20840
gen 20841
mp 436 20827 20842
intro 20843
imp 117 89
= 221 220
* 112 193
= 220 20847
imp 20848 4217
imp 1770 20849
= 20847 221
= 112 5
imp 20851 20852
imp 15365 20853
all 20854
spec 226 5 2200
spec 20855 17 20856
spec 20850 1 20857
imp 20266 587
spec 206 17 2200
spec 20859 5 20860
mp 20845 20861 2200
mp 598 20858 20862
* 112 6
= 1 20864
refl 220
law 20866
subst 20865 220 221 2200 20867
mp 20846 20863 20868
subst 2205 5 17 20869 2791
mp 37 2200 20870
intro 20871
= 20847 220
imp 20873 4215
imp 132 20874
* 127 193
= 20876 221
= 127 5
imp 20877 20878
imp 13679 20879
all 20880
spec 226 17 2200
spec 20881 5 20882
spec 20875 1 20883
mp 117 20884 2200
mp 222 20885 2200
mp 37 2200 20886
intro 20887
mp 20845 20872 20888
intro 20889
dne 20890
intro 20891
gen 20892
gen 20893
gen 20894
mp 230 20844 20895
intro 20896
= 19567 0
= 127 128
= 1 5322
refl 5289
law 20901
subst 20900 5289 112 16803 20902
subst 20899 0 1 3305 20903
subst 5631 113 17 2200 20904
intro 20905
= 20137 0
= 9454 0
imp 20908 191
spec 218 64 2200
spec 20909 1 20910
+ 5640 5
= 20912 1
= 1 20275
mulS 1 5
law 20915
refl 19567
law 20917
subst 20914 19567 20137 20916 20918
subst 20913 19567 0 2200 20919
mp 20907 20911 20920
mp 191 20906 20921
intro 20922
+ 20864 19567
+ 20864 0
= 20924 20925
+ 1 20275
= 20927 18375
= 20275 0
imp 20928 20929
+ 1 20280
= 20931 13
= 20280 5
imp 20932 20933
all 20934
spec 46 19567 2200
spec 20935 0 20936
spec 20930 20864 20937
* 127 168
+ 20939 20275
= 20940 1
* 113 6
* 8190 168
= 20943 1
* 17 6
* 112 168
= 20946 1
+ 20939 0
= 1 20948
add0 20864
law 20950
refl 20925
law 20952
subst 20949 20925 20864 20951 20953
= 1 20939
refl 20864
law 20956
subst 20955 20864 20945 2200 20957
subst 20947 20864 20925 20954 20958
* 1 168
= 20943 20960
refl 20942
law 20962
subst 20961 113 17 2200 20963
subst 20944 20945 20925 20959 20964
+ 8689 112
+ 64 20966
+ 1 20967
= 1 20943
* 13689 7753
+ 5 127
* 20971 18326
= 20972 1
+ 1 64
+ 20974 20966
+ 18601 1
+ 5 9454
= 20976 20977
spec 22 64 15828
spec 20978 20966 20979
* 1 7753
* 112 7753
+ 20981 20982
* 5 18326
* 127 18326
+ 20984 20985
= 20986 1
+ 20974 20982
+ 18601 20985
= 20989 20976
= 20985 1
+ 112 8689
spec 16254 8689 16255
+ 16652 148
* 127 51
+ 20995 146
= 20996 1
+ 112 148
+ 127 146
= 20999 128
refl 20998
law 21001
subst 21000 148 8689 17173 21002
= 20996 18911
spec 53 112 2200
refl 20994
law 21006
subst 21004 16652 112 21005 21007
subst 20997 20998 20992 21003 21008
* 127 456
+ 20995 2897
= 21010 21011
spec 18679 51 18680
spec 21012 5 21013
subst 20991 20994 20992 21009 21014
subst 20991 20992 20966 20993 21015
refl 20988
law 21017
subst 20990 20982 20966 21016 21018
+ 1 20985
= 20986 21020
= 20984 1
+ 52 64
+ 5495 5640
+ 1 5640
= 21024 21025
refl 21023
law 21027
subst 21026 52 1 5498 21028
spec 15941 5 15942
subst 21022 21023 20974 21029 21030
refl 20983
law 21032
subst 21021 20981 20974 21031 21033
subst 20987 20988 20975 21019 21034
* 20971 1
+ 59 2897
= 21036 21037
spec 79 112 15952
spec 21038 7753 21039
subst 20973 20983 20975 21035 21040
subst 20973 20975 20968 20980 21041
* 13689 6
* 20971 168
= 21044 21036
refl 21043
law 21046
subst 21045 6 7753 18359 21047
spec 16254 1 16255
subst 20961 113 13689 21049 20963
subst 20944 21043 20970 21048 21050
subst 20944 20970 20968 21042 21051
subst 20969 20942 20968 21052 20963
+ 20966 20974
+ 8735 127
+ 21055 18601
= 21056 1
+ 64 112
+ 1 21058
+ 8689 21059
+ 5640 127
+ 5 21061
+ 8735 21062
= 21063 1
+ 8689 21058
+ 1 21065
+ 8735 21061
+ 5 21067
= 21068 8
+ 8735 9454
+ 5640 17785
= 21070 21071
spec 18803 64 18804
spec 21072 112 21073
refl 21066
law 21075
subst 21069 21065 20967 21074 21076
spec 18803 1 18804
spec 17787 21058 21078
subst 21064 21066 20968 21077 21079
+ 112 20974
+ 8689 21081
+ 127 18601
+ 8735 21083
= 21084 17785
= 21083 1
+ 112 64
+ 1 21087
+ 127 5640
+ 5 21089
= 21090 8
spec 16254 64 16255
refl 21088
law 21093
subst 21091 21087 21058 21092 21094
spec 16275 64 16276
subst 21086 21088 21059 21095 21096
refl 21082
law 21098
subst 21085 21081 21059 21097 21099
+ 21055 1
+ 8735 128
= 21101 21102
+ 8691 5
+ 21104 1
= 21105 18799
all 21106
spec 23 8689 2200
spec 21107 112 21108
spec 21103 20974 21109
subst 21057 21082 21060 21100 21110
subst 21057 21060 20968 21080 21111
+ 20966 19567
+ 21055 20275
= 21114 21101
= 20275 1
= 20275 59
subst 21117 6 7753 18359 20918
subst 21116 20981 20974 21031 21118
refl 21113
law 21120
subst 21115 19567 20974 21119 21121
= 20940 20927
= 20939 1
= 20939 2897
subst 21125 6 7753 18359 20957
subst 21124 20982 20966 21016 21126
refl 20924
law 21128
subst 21123 20864 20966 21127 21129
subst 20941 21113 21054 21122 21130
subst 20941 21054 20968 21112 21131
subst 20941 20968 20942 21053 21132
subst 20941 20942 20925 20965 21133
mp 20926 20938 21134
mp 20898 20923 21135
mp 4215 2200 21136
intro 21137
gen 21138
mp 116 2200 21139
intro 21140
dne 21141
intro 21142
intro 21143
gen 21144
gen 21145
gen 21146
mp 227 20897 21147
intro 21148
+ 5 193
= 21150 0
= 193 0
imp 21151 21152
imp 217 21153
all 21154
= 18375 0
imp 21156 231
ind 217
mp 21157 21158 20828
= 9 0
nz 8
law 21161
s 18
= 21163 1
+ 17 6
= 1 21165
addS 5 1
law 21167
refl 21150
law 21169
subst 21166 21150 9 21168 21170
subst 21164 21150 0 2200 21171
mp 21160 21162 21172
intro 21173
dne 21174
intro 21175
intro 21176
gen 21177
mp 21155 21159 21178
gen 21179
mp 219 21149 21180
intro 21181
spec 12846 1 12847
mp 108 21183 2200
mp 187 21184 2200
mp 186 20831 21185
mp 204 21186 2200
mp 5246 13910 21187
intro 21188
dne 21189
intro 21190
intro 21191
gen 21192
gen 21193
mp 215 21182 21194
intro 21195
spec 1763 1 2200
= 4322 1
= 1 133
refl 135
law 21200
subst 21199 135 17 2200 21201
subst 4243 17 135 21202 4245
= 4322 128
+ 51 13689
+ 112 193
+ 127 6
= 1 21207
= 21207 1
+ 112 456
+ 127 7753
= 21211 1
+ 51 113
+ 51 8190
= 21214 456
refl 21213
law 21216
subst 21215 113 13689 21049 21217
+ 127 456
+ 51 128
= 21219 21220
spec 16266 51 16267
spec 21221 1 21222
subst 21212 21213 21205 21218 21223
= 21207 128
refl 21206
law 21226
subst 21225 193 456 18389 21227
subst 21209 21210 21205 21224 21228
subst 21208 21206 21205 21229 21227
+ 16607 1
+ 16014 5
= 21232 1
+ 16014 1
= 21234 21220
spec 7757 112 7758
spec 21235 1 21236
subst 21233 21213 21205 21218 21237
= 4322 13
refl 374
law 21240
subst 21239 373 16607 16813 21241
subst 21198 21231 21205 21238 21242
subst 21198 21205 21206 21230 21243
subst 21204 193 5 19121 21244
subst 21198 135 17 21203 21245
mp 1728 21197 21246
intro 21247
mp 1765 2200 21248
intro 21249
gen 21250
mp 196 3318 21251
intro 21252
dne 21253
mp 1731 2200 21254
intro 21255
= 112 113
= 1 5289
refl 5281
law 21259
subst 21258 5281 17 18749 21260
subst 21257 0 1 3305 21261
subst 4219 25 5 2200 21262
mp 37 2200 21263
intro 21264
dne 21265
mp 1731 2200 21266
intro 21267
mp 192 21256 21268
intro 21269
dne 21270
mp 1731 2200 21271
intro 21272
gen 21273
mp 107 2200 21274
intro 21275
dne 21276
intro 21277
intro 21278
gen 21279
gen 21280
mp 211 21196 21281
intro 21282
imp 1314 4110
all 21284
imp 206 21285
all 21286
imp 97 89
imp 21288 3236
all 21289
ind 206
mp 97 2200 3269
intro 21292
dne 21293
intro 21294
gen 21295
mp 21290 21291 21296
spec 175 1 2200
spec 174 17 21298
spec 20859 1 2200
= 336 6
imp 21301 89
all 21302
imp 21303 89
imp 853 21304
spec 175 17 2200
spec 21305 1 21306
mp 121 21307 2200
subst 4224 193 5 19121 21308
mp 1731 2200 21309
intro 21310
mp 512 21300 21311
mp 504 21299 21312
subst 20262 193 5 19121 21313
mp 3124 2200 21314
intro 21315
gen 21316
mp 196 3318 21317
intro 21318
dne 21319
mp 4110 2200 21320
intro 21321
spec 97 6 2200
subst 4176 0 1 3305 21323
mp 4110 2200 21324
intro 21325
mp 192 21322 21326
intro 21327
dne 21328
intro 21329
gen 21330
intro 21331
gen 21332
mp 21287 21297 21333
mp 207 21283 21334
intro 21335
imp 21152 89
= 6 193
imp 21338 89
all 21339
imp 21340 89
imp 21337 21341
imp 198 21342
all 21343
imp 231 89
= 0 193
imp 21346 89
all 21347
imp 21348 89
imp 21345 21349
ind 198
mp 231 2200 3272
intro 21352
dne 21353
intro 21354
mp 21350 21351 21355
= 193 193
spec 21339 1 2200
refl 193
law 21359
mp 21357 21358 21360
intro 21361
intro 21362
intro 21363
gen 21364
mp 21344 21356 21365
mp 199 21336 21366
intro 21367
spec 110 1 2200
spec 109 5 21369
subst 2205 5 1 2200 2791
mp 2899 21370 21371
mp 204 20832 21372
mp 5246 13910 21373
intro 21374
intro 21375
gen 21376
gen 21377
mp 190 21368 21378
intro 21379
nz 1
law 21381
= 21150 5279
+ 1 6
= 21384 18375
= 6 0
imp 21385 21386
+ 1 168
= 21388 13
= 168 5
imp 21389 21390
all 21391
spec 46 193 2200
spec 21392 0 21393
spec 21387 5 21394
= 21165 1
= 1 5281
refl 5279
law 21398
subst 21397 5279 5 5490 21399
subst 18325 5 5279 21400 2200
+ 17 7753
= 21402 1
+ 17 456
= 21404 18335
spec 16109 51 16110
spec 21405 1 21406
subst 21403 7755 18322 18333 21407
= 21165 25
subst 21409 193 456 18389 21170
subst 21396 17267 18322 21408 21410
subst 21396 18322 7 18364 21411
subst 21396 7 5279 21401 21412
mp 21383 21395 21413
mp 21152 21382 21414
mp 89 2200 21415
intro 21416
gen 21417
mp 179 2200 21418
intro 21419
dne 21420
intro 21421
gen 21422
mp 182 21380 21423
intro 21424
spec 20544 1 2200
+ 373 5
= 21427 193
= 1 135
refl 25
law 21430
subst 21429 25 5 2200 21431
subst 2205 5 25 21432 2791
= 21427 1
+ 51 42
s 25
s 135
= 1 21437
= 21437 1
+ 42 51
+ 5 112
+ 21441 51
= 21442 1
+ 1 18326
spec 17268 17 17270
+ 1 18344
+ 5 16796
= 21447 8
refl 21446
law 21449
subst 21448 18344 18326 18744 21450
+ 21441 1
= 21452 16107
spec 22 17 15828
spec 21453 51 21454
subst 21443 21446 21444 21451 21455
subst 21443 21444 21435 21445 21456
s 42
= 1 21442
+ 42 0
s 21460
+ 21441 0
s 21462
= 21463 193
add0 42
law 21465
refl 21461
law 21467
subst 21464 21460 42 21466 21468
addS 42 0
law 21470
subst 21443 21461 21458 21469 21471
refl 21440
law 21473
subst 21459 21440 21458 21472 21474
= 21437 193
spec 13690 1 13691
refl 21436
law 21478
subst 21476 25 42 21477 21479
subst 21439 21458 21440 21475 21480
subst 21439 21440 21435 21457 21481
subst 21438 21436 21435 21482 21479
+ 16607 5
= 21484 1
+ 51 135
= 21486 456
refl 18335
law 21488
subst 21487 25 42 21477 21489
= 21231 21213
spec 7757 17 7758
spec 21491 1 21492
subst 21485 18335 21435 21490 21493
= 21427 13
refl 169
law 21496
subst 21495 168 18326 18759 21497
subst 21434 18334 21435 21494 21498
subst 21434 21435 21436 21483 21499
subst 21428 25 5 21433 21500
mp 170 21426 21501
intro 21502
mp 20546 2200 21503
intro 21504
gen 21505
mp 107 2200 21506
intro 21507
dne 21508
intro 21509
gen 21510
gen 21511
mp 176 21425 21512
intro 21513
spec 130 1 2200
+ 113 5
= 21516 18
= 8191 113
= 8190 112
imp 21518 21519
= 13385 8
= 13384 5
imp 21521 21522
all 21523
spec 40 113 2200
spec 21524 17 21525
spec 21520 5 21526
+ 8190 17
= 21528 1
+ 1 21441
+ 133 5
= 1 21531
= 21531 1
+ 17 127
+ 21534 5
= 21535 1
+ 5 13689
spec 32 112 16125
+ 17 8190
= 21539 25
refl 16107
law 21541
subst 21540 113 13689 21049 21542
+ 21534 1
+ 17 128
= 21544 21545
spec 15787 112 15788
spec 21546 1 21547
subst 21536 16107 21537 21543 21548
subst 21536 21537 21530 21538 21549
= 21531 13
spec 16254 5 16255
refl 159
law 21553
subst 21551 135 21441 21552 21554
subst 21533 21452 21530 21550 21555
subst 21532 159 21530 21556 21554
+ 13689 5
+ 20971 17
= 21559 1
+ 1 135
+ 5 133
= 21562 8
refl 21561
law 21564
subst 21563 135 21441 21552 21565
+ 20971 1
= 21567 16274
spec 22 112 15828
spec 21568 5 21569
subst 21560 21561 21530 21566 21570
= 21528 42
refl 21516
law 21573
subst 21572 113 13689 21049 21574
subst 21529 21558 21530 21571 21575
subst 21529 21530 159 21557 21576
subst 21529 159 18 2200 21577
mp 21517 21527 21578
mp 114 21515 21579
intro 21580
mp 132 2200 21581
intro 21582
gen 21583
mp 162 2200 21584
intro 21585
dne 21586
intro 21587
gen 21588
gen 21589
gen 21590
mp 167 21514 21591
intro 21592
+ 9191 1
= 21594 146
imp 21595 89
all 21596
imp 21597 89
+ 9193 1
= 21599 9191
imp 21600 89
all 21601
imp 21602 89
+ 8689 2897
+ 9191 21604
= 21605 146
spec 21601 21604 2200
+ 8735 64
+ 9193 21608
= 21609 5674
= 1 15685
refl 698
law 21612
subst 21611 698 127 2200 21613
subst 10725 127 698 21614 10863
* 15685 5
+ 8735 21616
+ 9193 21617
* 15685 1
= 21618 21619
= 1 8190
refl 113
law 21622
subst 21621 113 17 2200 21623
subst 4243 17 113 21624 4245
= 21618 1
+ 8689 8691
+ 9230 21627
+ 64 21628
* 698 113
* 15685 8190
= 1 21631
= 21631 1
+ 5 234
* 21634 13689
+ 17 375
* 21636 20971
= 21637 1
+ 64 8689
+ 9230 8691
+ 21639 21640
+ 5640 8735
+ 6557 8708
+ 21642 21643
= 21644 1
+ 8689 21640
+ 64 21646
+ 8735 21643
+ 5640 21648
= 21649 9454
+ 8735 15759
+ 6557 17785
= 21651 21652
spec 18803 9230 18804
spec 21653 8691 21654
refl 21647
law 21656
subst 21650 21646 21628 21655 21657
+ 21642 1
= 21659 21071
spec 10367 8689 10368
spec 21660 21640 21661
subst 21645 21647 21629 21658 21662
* 5 13689
* 234 13689
+ 21664 21665
* 17 20971
* 375 20971
+ 21667 21668
= 21669 1
+ 21639 21665
+ 21642 21668
= 21672 21659
= 21668 1
+ 9238 9191
+ 6565 9193
= 21676 1
+ 9230 9191
+ 6557 9193
= 21679 15759
refl 21678
law 21681
subst 21680 9191 8691 9196 21682
+ 1 9193
= 21676 21684
refl 21675
law 21686
subst 21685 9238 9230 9243 21687
subst 21677 21678 21640 21683 21688
* 375 8
+ 6565 5623
= 21690 21691
spec 9318 1 9319
spec 21692 112 21693
subst 21674 21675 21640 21689 21694
refl 21671
law 21696
subst 21673 21665 21640 21695 21697
+ 1 21668
= 21669 21699
= 21667 1
+ 59 8689
+ 69 8735
= 21703 18623
refl 21702
law 21705
subst 21704 59 64 9468 21706
spec 72 112 9888
subst 21701 21702 21639 21707 21708
refl 21666
law 21710
subst 21700 21664 21639 21709 21711
subst 21670 21671 21641 21698 21712
* 21636 1
+ 70 5623
= 21714 21715
spec 9502 234 9503
spec 21716 13689 21717
subst 21638 21666 21641 21713 21718
subst 21638 21641 21629 21663 21719
* 21634 113
* 21636 8190
= 21722 21714
refl 21721
law 21724
subst 21723 113 13689 21049 21725
* 1 8190
= 21631 21727
spec 7858 5 7859
refl 21630
law 21730
subst 21728 698 21634 21729 21731
subst 21633 21721 21635 21726 21732
subst 21633 21635 21629 21720 21733
subst 21632 21630 21629 21734 21731
+ 9230 8689
+ 64 21736
+ 8691 21737
+ 6557 8735
+ 5640 21739
+ 8708 21740
= 21741 1
+ 8691 21736
+ 64 21743
+ 8708 21739
+ 5640 21745
= 21746 9454
= 21745 1
+ 8691 8689
+ 9230 21749
+ 8708 8735
+ 6557 21751
= 21752 15759
+ 8708 1
+ 1 8708
= 21754 21755
spec 15 8691 2200
spec 21756 8689 21757
refl 21750
law 21759
subst 21753 21749 21627 21758 21760
+ 8708 15759
+ 6557 21754
= 21762 21763
+ 8729 8
+ 8729 1
+ 5 21766
= 21765 21767
all 21768
spec 34 8691 2200
spec 21769 9230 21770
spec 21764 8689 21771
subst 21748 21750 21628 21761 21772
refl 21744
law 21774
subst 21747 21743 21628 21773 21775
+ 8708 9454
+ 5640 21754
= 21777 21778
spec 21769 64 21770
spec 21779 21736 21780
subst 21742 21744 21629 21776 21781
* 698 1
+ 8689 21783
+ 8691 21784
+ 8708 21617
= 21786 21754
= 21617 1
+ 64 9230
+ 8689 21789
+ 5640 6557
+ 8735 21791
= 21792 1
+ 8689 9230
+ 64 21794
+ 8735 6557
+ 5640 21796
= 21797 9454
spec 18624 9230 18625
refl 21795
law 21800
subst 21798 21794 21736 21799 21801
spec 21072 9230 21073
subst 21793 21795 21737 21802 21803
= 21617 17785
= 21616 1
* 21634 1
* 21636 5
= 21808 1
+ 59 9238
+ 69 6565
= 21811 1
+ 64 9238
+ 5640 6565
= 21814 9454
refl 21813
law 21816
subst 21815 9238 9230 9243 21817
= 21811 9902
refl 21810
law 21820
subst 21819 59 64 9468 21821
subst 21812 21813 21789 21818 21822
spec 21716 1 21717
subst 21809 21810 21789 21823 21824
= 21616 64
refl 21783
law 21827
subst 21826 698 21634 21729 21828
subst 21806 21807 21789 21825 21829
refl 21784
law 21831
subst 21805 21783 21789 21830 21832
subst 21788 21790 21737 21804 21833
refl 21785
law 21835
subst 21787 21784 21737 21834 21836
+ 1 21617
= 21618 21838
+ 9191 21784
refl 21840
law 21841
subst 21839 9191 8691 9196 21842
subst 21626 21785 21738 21837 21843
subst 21626 21738 21629 21782 21844
subst 21626 21629 21630 21735 21845
subst 21620 113 17 21625 21846
subst 21610 698 127 21615 21847
mp 21606 21607 21848
intro 21849
mp 21603 2200 21850
intro 21851
gen 21852
mp 116 2200 21853
intro 21854
dne 21855
mp 21598 2200 21856
intro 21857
gen 21858
mp 131 2200 21859
intro 21860
dne 21861
intro 21862
intro 21863
gen 21864
gen 21865
gen 21866
gen 21867
mp 158 21593 21868
intro 21869
+ 1033 1
= 21871 133
imp 21872 89
all 21873
imp 21874 89
+ 3738 1
= 21876 1033
imp 21877 89
all 21878
imp 21879 89
+ 1033 8
= 21881 133
spec 21878 8 2200
+ 3738 18
= 21884 13689
+ 15685 1
= 21884 21886
= 21884 1
+ 112 234
+ 5 21889
+ 1 21890
+ 698 113
+ 15685 8190
= 1 21893
= 21893 1
+ 21634 13689
+ 21636 20971
= 21897 1
+ 1 21889
+ 5 21899
spec 32 21889 16125
+ 234 13689
+ 5 21902
+ 375 20971
+ 17 21904
= 21905 25
= 21904 1
+ 1 1033
+ 5 3738
= 21909 8
spec 7858 112 7859
refl 21908
law 21912
subst 21910 1033 21889 21911 21913
+ 375 8
+ 5 1104
= 21915 21916
spec 7719 1 7720
spec 21917 112 21918
subst 21907 21908 21899 21914 21919
refl 21903
law 21921
subst 21906 21902 21899 21920 21922
+ 21636 1
+ 17 1104
= 21924 21925
spec 15787 234 15788
spec 21926 13689 21927
subst 21898 21903 21900 21923 21928
subst 21898 21900 21891 21901 21929
+ 21634 113
+ 21636 8190
= 21932 21924
refl 21931
law 21934
subst 21933 113 13689 21049 21935
+ 1 8190
= 21893 21937
refl 21892
law 21939
subst 21938 698 21634 21729 21940
subst 21895 21931 21896 21936 21941
subst 21895 21896 21891 21930 21942
subst 21894 21892 21891 21943 21940
+ 21889 13
+ 127 375
+ 21946 15837
= 21947 1
+ 1 21634
+ 112 21949
+ 5 21636
+ 127 21951
= 21952 1
+ 112 21634
+ 1 21954
+ 127 21636
+ 5 21956
= 21957 8
+ 127 25
= 21959 21545
spec 16266 5 16267
spec 21960 234 21961
refl 21955
law 21963
subst 21958 21954 21890 21962 21964
spec 16275 21634 16276
subst 21953 21955 21891 21965 21966
+ 234 13
+ 112 21968
+ 375 15837
+ 127 21970
= 21971 128
= 21970 1
+ 1 698
+ 5 15685
= 21975 8
refl 21974
law 21977
subst 21976 698 21634 21729 21978
spec 21917 5 21918
subst 21973 21974 21949 21979 21980
refl 21969
law 21982
subst 21972 21968 21949 21981 21983
+ 21946 1
+ 127 1104
= 21985 21986
+ 698 1
= 21988 16263
all 21989
spec 23 112 2200
spec 21990 234 21991
spec 21987 13 21992
subst 21948 21969 21950 21984 21993
subst 21948 21950 21891 21967 21994
+ 21889 8
+ 21946 18
= 21997 21985
refl 21996
law 21999
subst 21998 8 13 16067 22000
+ 1 18
= 21884 22002
refl 21881
law 22004
subst 22003 1033 21889 21911 22005
subst 21888 21996 21945 22001 22006
subst 21888 21945 21891 21995 22007
subst 21888 21891 21892 21944 22008
subst 21887 113 17 21625 22009
subst 21885 698 127 21615 22010
mp 21882 21883 22011
intro 22012
mp 21880 2200 22013
intro 22014
gen 22015
mp 116 2200 22016
intro 22017
dne 22018
mp 21875 2200 22019
intro 22020
gen 22021
mp 131 2200 22022
intro 22023
dne 22024
intro 22025
intro 22026
gen 22027
gen 22028
gen 22029
gen 22030
mp 145 21870 22031
intro 22032
= 8192 17
spec 20459 8 2200
+ 234 18
= 22036 1
= 22036 13
= 1 13384
subst 22039 8190 112 2200 13513
subst 3628 112 8190 22040 3630
+ 1 20971
+ 13384 5
= 1 22043
= 22043 1
+ 13686 5
= 22046 1
+ 5 10839
spec 32 127 16125
+ 17 698
= 22050 25
spec 10347 1 10348
refl 16274
law 22053
subst 22051 128 10839 22052 22054
+ 13686 1
+ 17 2380
= 22056 22057
spec 15787 127 15788
spec 22058 1 22059
subst 22047 16274 22048 22055 22060
subst 22047 22048 22042 22049 22061
= 22043 13
spec 10347 5 10348
refl 8191
law 22065
subst 22063 8190 20971 22064 22066
subst 22045 21567 22042 22062 22067
subst 22044 8191 22042 22068 22066
+ 127 13
+ 234 15837
= 22071 1
+ 5 13384
= 22073 8
refl 21937
law 22075
subst 22074 8190 20971 22064 22076
all 21917
spec 34 127 2200
spec 22078 1 22079
spec 16265 5 22080
subst 22072 21937 22042 22077 22081
= 22036 2380
refl 8192
law 22084
subst 22083 8 13 16067 22085
subst 22037 22070 22042 22082 22086
subst 22037 22042 8191 22069 22087
subst 22038 8190 112 22041 22088
subst 22037 113 17 21625 22089
mp 22034 22035 22090
intro 22091
mp 20461 2200 22092
intro 22093
gen 22094
mp 116 2200 22095
intro 22096
dne 22097
mp 15365 2200 22098
intro 22099
gen 22100
mp 116 2200 22101
intro 22102
dne 22103
intro 22104
intro 22105
gen 22106
gen 22107
gen 22108
mp 126 22033 22109
intro 22110
= 5279 1
spec 106 0 2200
= 5281 1
subst 22114 5 1 2200 5490
mp 22112 22113 22115
intro 22116
intro 22117
gen 22118
gen 22119
mp 111 22111 22120
intro 22121
= 18370 193
spec 100 51 2200
= 1 6
subst 22125 193 456 18389 21360
subst 18374 456 193 22126 18372
mp 22123 22124 22127
intro 22128
gen 22129
mp 103 22122 22130
intro 22131
spec 95 1 2200
spec 3 1 2200
mp 3 22133 22134
intro 22135
gen 22136
mp 98 22132 22137
intro 22138
= 18375 1
spec 90 0 2200
mp 22140 22141 18379
intro 22142
gen 22143
mp 93 22139 22144
intro 22145
* 69 193
* 17 221
= 22147 22148
imp 84 22149
all 22150
* 1 0
* 5 22152
= 404 22153
ind 84
* 69 0
= 22156 1
* 5 0
* 17 0
= 22159 70
= 1 22158
mul0 1
law 22162
refl 22152
law 22164
subst 22161 22152 0 22163 22165
refl 22158
law 22167
subst 22160 0 22152 22166 22168
= 1 22159
mul0 5
law 22171
subst 22170 22158 0 22172 22168
subst 3263 22158 22153 22169 22173
mul0 59
law 22175
subst 22157 0 22153 22174 22176
mp 22154 22155 22177
* 572 6
= 22179 1
+ 82 69
* 572 5
+ 22182 572
= 22183 1
+ 83 69
+ 19044 572
= 22186 1
+ 59 5
* 17 22188
+ 69 17
* 112 22190
= 22191 478
= 1 20945
mulS 5 1
law 22194
refl 221
law 22196
subst 22193 221 22188 22195 22197
refl 22189
law 22199
subst 22192 22188 221 22198 22200
= 1 22191
+ 69 1
* 112 22203
+ 19044 478
= 22204 22205
spec 16666 59 16667
spec 22206 5 22207
subst 22202 22189 22185 22208 22200
subst 22187 22189 22148 22201 22209
= 22183 18131
refl 22181
law 22212
subst 22211 82 83 2200 22213
subst 22184 22185 22148 22210 22214
mulS 69 1
law 22216
subst 22180 22181 22148 22215 22217
intro 22218
gen 22219
mp 22151 22178 22220
gen 22221
gen 22222
mp 87 22146 22223
intro 22224
* 6804 5
= 22226 1
* 1 18
* 5 6804
= 22229 1
+ 9465 64
+ 8689 5640
= 22232 1
+ 70 64
+ 148 5640
+ 148 1
= 22235 22236
spec 66 1 2200
spec 65 5 22238
refl 22234
law 22240
subst 22237 64 59 22239 22241
= 22232 21025
spec 65 17 22238
refl 22231
law 22245
subst 22243 9465 70 22244 22246
subst 22233 22234 77 22242 22247
* 5 113
+ 8689 59
= 22249 22250
spec 73 17 15927
spec 22251 5 22252
subst 22230 22231 77 22248 22253
* 6804 1
* 1 6804
= 22255 22256
spec 66 18 2200
spec 22257 1 22258
subst 22227 22228 77 22254 22259
gen 22260
gen 22261
gen 22262
mp 81 22225 22263
intro 22264
* 17 21150
+ 69 220
= 22266 22267
imp 72 22268
all 22269
* 5 18375
+ 59 22158
= 22271 22272
ind 72
* 17 5279
= 22275 1
= 69 1
+ 59 0
+ 69 0
= 22279 22203
refl 22278
law 22281
subst 22280 0 22158 22173 22282
= 1 22279
add0 59
law 22285
subst 22284 22278 59 22286 22282
subst 22277 22278 22272 22283 22287
= 22275 70
refl 22271
law 22290
subst 22289 18375 1 18379 22291
subst 22276 59 22272 22288 22292
mp 22273 22274 22293
* 112 21165
= 22295 1
* 17 9
* 112 21163
= 22298 1
+ 68 17
* 112 18
+ 22301 112
= 22302 1
+ 71 17
+ 572 148
+ 22305 112
= 22306 1
+ 70 17
+ 69 22308
+ 148 112
+ 572 22310
+ 572 1
= 22311 22312
mulS 17 1
law 22314
subst 20865 220 22308 22315 20867
refl 22309
law 22317
subst 22313 22308 220 22316 22318
+ 22305 1
+ 572 22236
= 22320 22321
+ 2811 5
+ 22323 1
+ 2811 8
= 22324 22325
all 22326
spec 23 69 2200
spec 22327 70 22328
spec 22322 17 22329
subst 22307 22309 22267 22319 22330
= 22302 13689
refl 22300
law 22333
subst 22332 68 71 2200 22334
subst 22303 22304 22267 22331 22335
mulS 17 8
law 22337
subst 22299 22300 22267 22336 22338
= 22295 478
refl 22266
law 22341
subst 22340 21150 9 21168 22342
subst 22296 22297 22267 22339 22343
intro 22344
gen 22345
mp 22270 22294 22346
gen 22347
gen 22348
mp 75 22265 22349
intro 22350
= 221 19903
imp 65 22352
all 22353
= 22152 48
ind 65
= 22158 1
* 0 5
= 1 22358
spec 49 1 2200
refl 48
law 22361
subst 22359 48 0 22360 22362
subst 22357 0 48 22363 22163
mp 22355 22356 22364
= 20945 1
= 22190 1
+ 64 5
= 1 12862
spec 62 1 2200
spec 61 5 22370
refl 19903
law 22372
subst 22369 19903 22368 22371 22373
= 22190 42
refl 22188
law 22376
subst 22375 59 64 2200 22377
subst 22367 22368 19903 22374 22378
subst 22366 22188 19903 22379 22195
intro 22380
gen 22381
mp 22354 22365 22382
gen 22383
mp 67 22351 22384
intro 22385
* 6 193
+ 221 193
= 22387 22388
imp 61 22389
all 22390
+ 22152 0
= 20026 22392
ind 61
= 20030 1
+ 22158 0
= 1 22396
add0 22152
law 22398
refl 22392
law 22400
subst 22397 22392 22152 22399 22401
subst 3263 22152 22392 22402 22166
subst 22395 0 22392 22403 20034
mp 22393 22394 22404
* 168 6
= 22406 1
+ 273 168
= 22408 1
+ 60 6
+ 69 5
+ 22411 168
= 22412 1
+ 60 5
s 22414
+ 22411 17
s 22416
= 22417 1
+ 22188 1
s 22419
+ 22190 5
s 22421
= 22422 1
+ 22188 193
+ 22190 6
= 22425 21384
refl 22424
law 22427
subst 22426 22188 221 22198 22428
= 1 22425
addS 22188 1
law 22431
subst 22430 22424 22420 22432 22428
subst 22423 22424 22388 22429 22433
= 22417 193
+ 22411 1
+ 22203 5
= 22436 22437
+ 668 1
+ 22312 5
= 22439 22440
all 22441
spec 29 59 2200
spec 22442 1 22443
spec 22438 5 22444
refl 22415
law 22446
subst 22435 22414 22419 22445 22447
subst 22418 22420 22388 22434 22448
addS 60 5
law 22450
subst 22413 22415 22388 22449 22451
= 22408 21388
subst 22453 58 60 2200 20150
subst 22409 22410 22388 22452 22454
mulS 6 1
law 22456
subst 22407 20148 22388 22455 22457
intro 22458
gen 22459
mp 22391 22405 22460
gen 22461
mp 63 22386 22462
intro 22463
* 51 193
= 22465 193
imp 56 22466
all 22467
* 51 0
= 22469 0
ind 56
mul0 51
law 22472
mp 22470 22471 22473
* 51 6
= 22475 1
+ 55 51
+ 238 51
= 22478 1
+ 55 0
s 22480
+ 238 0
s 22482
= 22483 1
s 55
= 239 193
refl 22485
law 22487
subst 22486 55 1 2200 22488
= 22483 193
add0 55
law 22491
refl 22481
law 22493
subst 22490 22480 55 22492 22494
subst 22484 22485 193 22489 22495
addS 55 0
law 22497
subst 22479 22481 193 22496 22498
mulS 51 1
law 22500
subst 22476 22477 193 22499 22501
intro 22502
gen 22503
mp 22468 22474 22504
mp 57 22464 22505
intro 22506
= 5495 1
+ 22152 1
+ 22158 5
= 22510 1
= 22510 13
refl 22509
law 22513
subst 22512 22152 0 22163 22514
subst 22511 2 1 22134 22515
mulS 1 0
law 22517
subst 22508 22509 1 22516 22518
gen 22519
mp 54 22507 22520
intro 22521
* 0 193
= 22523 0
imp 49 22524
all 22525
* 0 0
= 22527 0
ind 49
mul0 0
law 22530
mp 22528 22529 22531
* 0 6
= 22533 1
+ 48 0
+ 22358 0
= 22536 1
add0 48
law 22538
subst 22537 48 0 2200 22539
mulS 0 1
law 22541
subst 22534 22535 0 22540 22542
intro 22543
gen 22544
mp 22526 22532 22545
mp 50 22522 22546
intro 22547
= 113 25
imp 22549 4215
= 128 8
imp 22551 20878
all 22552
spec 40 17 2200
spec 22553 5 22554
spec 22550 1 22555
= 135 1
= 21441 1
spec 14 5 18371
subst 22558 13 8 22559 2200
subst 22557 42 8 22560 21477
mp 36 22556 22561
intro 22562
gen 22563
gen 22564
gen 22565
mp 47 22548 22566
intro 22567
+ 17 193
= 22569 21150
imp 22570 37
imp 38 22571
all 22572
= 5279 18375
imp 22574 104
ind 38
subst 22114 18375 1 18379 2200
subst 2861 5279 1 22577 21400
intro 22578
mp 22575 22576 22579
= 21436 9
inj 25 8
law 22582
+ 112 6
= 22584 1
subst 22585 21150 9 21168 2200
= 1 22584
addS 17 1
law 22588
refl 22569
law 22590
subst 22587 22569 21436 22589 22591
subst 21439 22569 9 22586 22592
mp 22581 22583 22593
mp 36 2200 22594
intro 22595
intro 22596
gen 22597
mp 22573 22580 22598
gen 22599
gen 22600
mp 41 22568 22601
intro 22602
+ 112 18
= 22604 1
+ 6804 5
= 22606 1
+ 15837 1
+ 17 112
+ 22609 1
= 22610 16526
spec 15787 17 15788
spec 22611 1 22612
= 22606 13
spec 13690 5 13691
refl 19
law 22616
subst 22614 18 15837 22615 22617
subst 22607 22608 31 22613 22618
= 1 22606
+ 6804 1
= 22621 16525
spec 8194 5 8195
spec 22622 1 22623
subst 22620 19 20 22624 22617
subst 22605 19 31 22619 22625
gen 22626
gen 22627
gen 22628
mp 35 22603 22629
intro 22630
+ 17 13
+ 135 17
= 1 22633
spec 8194 1 8195
spec 15786 5 22635
refl 26
law 22637
subst 22634 26 22632 22636 22638
= 22604 113
refl 20
law 22641
subst 22640 8 13 16067 22642
subst 22605 22632 26 22639 22643
subst 22607 20 26 22644 22624
gen 22645
gen 22646
gen 22647
mp 30 22631 22648
intro 22649
+ 18 193
+ 17 21150
= 22651 22652
imp 21 22653
all 22654
+ 8 0
+ 5 18375
= 22656 22657
ind 21
+ 18 0
= 22660 1
= 18 25
= 1 5279
refl 18375
law 22664
subst 22663 18375 1 18379 22665
subst 22662 1 18375 22666 5107
add0 8
law 22668
subst 22661 8 22657 22667 22669
mp 22658 22659 22670
+ 6804 6
= 22672 1
s 19
s 22606
= 22675 1
s 20
s 22604
= 22678 1
+ 17 9
+ 112 21163
= 22681 113
refl 22680
law 22683
subst 22682 9 21150 21171 22684
= 1 22681
addS 17 8
law 22687
subst 22686 22680 22677 22688 22684
subst 22679 22680 22652 22685 22689
= 22675 193
refl 22674
law 22692
subst 22691 19 20 2200 22693
subst 22676 22677 22652 22690 22694
addS 18 1
law 22696
subst 22673 22674 22652 22695 22697
intro 22698
gen 22699
mp 22655 22671 22700
gen 22701
gen 22702
mp 24 22650 22703
intro 22704
= 21150 18317
imp 14 22706
all 22707
= 18375 2
ind 14
= 1 11834
refl 2
law 22712
subst 22711 2 1 22134 22713
subst 22112 1 2 22714 18379
mp 22709 22710 22715
s 13
= 1 18320
spec 11 1 2200
spec 10 5 22719
subst 22718 18317 22717 22720 18391
= 21163 193
refl 9
law 22723
subst 22722 8 13 2200 22724
subst 21164 22717 18317 22721 22725
subst 21396 9 18317 22726 21168
intro 22727
gen 22728
mp 22708 22716 22729
gen 22730
mp 16 22705 22731
intro 22732
+ 6 193
s 21150
= 22734 22735
imp 10 22736
all 22737
+ 193 0
= 22739 18376
ind 10
+ 6 0
= 22742 1
subst 21338 1 18375 22666 21360
add0 193
law 22745
subst 22743 193 18376 22744 22746
mp 22740 22741 22747
+ 168 6
= 22749 1
s 7
s 18323
= 22752 1
s 9
s 21163
= 22755 193
refl 22754
law 22757
subst 22756 9 21150 21171 22758
= 22752 193
refl 22751
law 22761
subst 22760 7 9 2200 22762
subst 22753 22754 22735 22759 22763
addS 6 1
law 22765
subst 22750 22751 22735 22764 22766
intro 22767
gen 22768
mp 22738 22748 22769
gen 22770
mp 12 22733 22771
intro 22772
+ 0 193
= 22774 193
imp 3 22775
all 22776
+ 0 0
= 22778 0
ind 3
mp 22779 22780 5181
+ 0 6
= 22782 1
s 2
s 11834
= 22785 193
refl 22784
law 22787
subst 22786 2 1 2200 22788
addS 0 1
law 22790
subst 22783 22784 193 22789 22791
intro 22792
gen 22793
mp 22777 22781 22794
mp 4 22773 22795"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))) :=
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
