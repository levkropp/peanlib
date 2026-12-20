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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
* 10 3
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 0 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 0
+ 28 1
v n8
= 29 30
imp 31 5
all 32
imp 33 5
s 3
+ 35 1
v n3
* 28 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 28 3
s 54
+ 55 1
s 28
* 57 37
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 54
= 44 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 1
v n6
s 79
* 80 3
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 0 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 95 5
imp 76 96
imp 97 5
imp 98 5
imp 27 99
imp 100 5
imp 101 5
all 102
imp 103 5
imp 104 5
all 105
imp 106 5
v n7
= 29 108
imp 109 5
all 110
imp 111 5
imp 112 73
all 113
all 114
s 37
+ 116 1
v n5
s 118
* 119 3
s 120
= 117 121
imp 122 5
all 123
imp 124 5
* 1 121
+ 126 37
= 0 127
imp 128 5
all 129
imp 130 5
imp 131 5
imp 125 132
imp 133 5
imp 134 5
imp 115 135
imp 136 5
imp 137 5
imp 27 138
imp 139 5
imp 140 5
all 141
imp 142 5
imp 143 5
all 144
imp 145 5
* 0 1
= 147 3
imp 148 5
all 149
imp 150 5
imp 146 151
imp 107 152
all 153
all 154
imp 8 155
all 156
all 157"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 113 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 109 89
= 165 5
imp 197 89
all 198
imp 199 89
imp 196 200
imp 113 201
all 202
all 203
imp 192 109
imp 113 205
all 206
all 207
= 70 5
imp 209 89
all 210
imp 211 89
imp 109 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 188 219
all 220
all 221
s 132
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 117
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 192
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 117
= 165 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 132
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 132
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 109
imp 259 272
all 273
all 274
all 275
all 276
* 164 117
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 132 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 132
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 132
s 307
= 165 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 109
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 165 0
imp 358 89
all 359
imp 360 89
* 164 5
s 362
+ 363 1
s 164
* 365 117
s 366
= 364 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 362
= 132 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 292 380
imp 361 381
all 382
all 383
+ 246 1
= 385 344
imp 386 89
all 387
imp 388 89
+ 349 117
= 17 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 389 395
imp 396 89
imp 397 89
imp 384 398
imp 399 89
imp 400 89
imp 357 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
= 1 51
imp 409 410
all 411
+ 51 1
= 413 6
imp 414 89
all 415
imp 416 89
all 417
= 264 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 263 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 301 292
all 431
all 432
all 433
all 434
imp 292 89
all 436
imp 437 89
all 438
all 439
all 440
v n6
s 442
= 165 443
imp 444 89
all 445
imp 446 89
imp 447 381
all 448
all 449
s 223
* 451 5
s 452
= 385 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 117
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 466 89
imp 450 467
imp 468 89
imp 469 89
imp 357 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
v n7
= 165 479
imp 480 89
all 481
imp 482 89
imp 483 381
all 484
all 485
* 226 5
s 487
= 385 488
imp 489 89
all 490
imp 491 89
* 1 488
+ 493 117
= 17 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 501 89
imp 486 502
imp 503 89
imp 504 89
imp 357 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
* 164 1
= 5 514
imp 515 89
imp 513 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 478 521
all 522
all 523
= 224 488
imp 525 89
all 526
imp 527 89
+ 493 132
= 17 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 536 89
imp 486 537
imp 538 89
imp 539 89
imp 357 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 513 109
imp 548 549
all 550
all 551
all 552
* 117 1
= 554 17
imp 555 89
all 556
imp 557 89
= 554 69
imp 559 89
all 560
imp 561 89
imp 558 562
all 563
all 564
all 565
= 165 442
imp 567 89
all 568
imp 569 89
imp 570 381
all 571
all 572
s 231
= 385 574
imp 575 89
all 576
imp 577 89
* 1 574
+ 579 117
= 17 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
imp 587 89
imp 573 588
imp 589 89
imp 590 89
imp 357 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
v n8
+ 600 442
= 165 601
imp 602 89
all 603
imp 604 89
imp 605 381
all 606
all 607
+ 442 132
s 609
* 610 5
s 611
= 385 612
imp 613 89
all 614
imp 615 89
* 1 612
+ 617 117
= 17 618
imp 619 89
all 620
imp 621 89
imp 622 89
imp 616 623
imp 624 89
imp 625 89
imp 608 626
imp 627 89
imp 628 89
imp 357 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
= 554 5
imp 638 89
all 639
imp 640 89
imp 637 641
all 642
all 643
imp 599 644
all 645
all 646
hyp
v n9
+ 649 225
= 165 650
imp 651 89
all 652
imp 653 89
imp 654 381
all 655
all 656
+ 479 117
s 658
* 659 5
s 660
= 224 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 132
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 89
imp 657 675
imp 676 89
imp 677 89
imp 357 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
v n10
+ 687 442
= 165 688
imp 689 89
all 690
imp 691 89
imp 692 381
all 693
all 694
+ 600 132
s 696
* 697 5
s 698
= 385 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 117
= 17 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 712 89
imp 695 713
imp 714 89
imp 715 89
imp 357 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
* 132 1
= 725 5
imp 726 89
all 727
imp 728 89
imp 724 729
v n11
+ 731 442
= 165 732
imp 733 89
all 734
imp 735 89
imp 736 381
all 737
all 738
+ 649 132
s 740
* 741 5
s 742
= 385 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 756 89
imp 739 757
imp 758 89
imp 759 89
imp 357 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
* 225 1
= 769 5
imp 770 89
all 771
imp 772 89
imp 768 773
all 774
= 165 649
imp 776 89
all 777
imp 778 89
imp 779 381
all 780
all 781
+ 226 1
s 479
* 784 5
s 785
= 783 786
imp 787 89
all 788
imp 789 89
* 1 786
+ 791 225
= 17 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 790 797
imp 798 89
imp 799 89
imp 782 800
imp 801 89
imp 802 89
imp 357 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
= 165 687
imp 812 89
all 813
imp 814 89
imp 815 381
all 816
all 817
s 600
* 819 5
s 820
= 385 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 117
= 17 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 89
imp 818 835
imp 836 89
imp 837 89
imp 357 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
v n12
+ 847 442
= 165 848
imp 849 89
all 850
imp 851 89
imp 852 381
all 853
all 854
+ 687 132
s 856
* 857 5
s 858
= 385 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 117
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 855 873
imp 874 89
imp 875 89
imp 357 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 641
all 885
all 886
imp 846 887
spec 646 132 648
spec 888 17 889
mp 811 890 648
spec 775 1 891
spec 730 5 892
= 165 225
imp 894 89
all 895
imp 896 89
imp 897 381
all 898
all 899
* 246 5
s 901
= 783 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 225
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 89
imp 900 916
imp 917 89
imp 918 89
imp 357 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
+ 225 5
= 1 928
refl 133
law 930
subst 929 133 117 648 931
subst 927 117 133 932 648
mp 686 893 933
mp 558 648 934
intro 935
gen 936
mp 136 648 937
intro 938
dne 939
intro 940
intro 941
gen 942
gen 943
intro 944
gen 945
gen 946
intro 947
+ 600 443
= 165 949
imp 950 89
all 951
imp 952 89
imp 953 381
all 954
all 955
+ 442 223
s 957
* 958 5
s 959
= 385 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 117
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 89
imp 956 974
imp 975 89
imp 976 89
imp 357 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 641
all 986
imp 643 987
all 988
+ 479 0
= 165 990
imp 991 89
all 992
imp 993 89
imp 994 381
all 995
all 996
+ 225 0
s 998
* 999 5
s 1000
= 385 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 117
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 1014 89
imp 997 1015
imp 1016 89
imp 1017 89
imp 357 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 212
all 1027
ind 643
= 17 1
imp 1030 641
spec 214 5 648
spec 1031 1 1032
= 165 600
imp 1034 89
all 1035
imp 1036 89
imp 1037 381
all 1038
all 1039
* 443 5
s 1041
= 783 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 225
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 1040 1056
imp 1057 89
imp 1058 89
imp 357 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
= 385 1042
imp 1068 89
all 1069
imp 1070 89
+ 1047 117
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1040 1080
imp 1081 89
imp 1082 89
imp 357 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 1030
imp 1067 1092
= 224 786
imp 1094 89
all 1095
imp 1096 89
+ 791 132
= 17 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 1105 89
imp 782 1106
imp 1107 89
imp 1108 89
imp 357 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
= 385 786
imp 1118 89
all 1119
imp 1120 89
+ 791 117
= 17 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 1129 89
imp 782 1130
imp 1131 89
imp 1132 89
imp 357 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 109
imp 1117 1142
all 1143
spec 552 17 648
spec 1144 5 1145
spec 1093 1 1146
mp 548 1147 648
= 224 902
imp 1149 89
all 1150
imp 1151 89
+ 907 132
= 17 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1152 1158
imp 1159 89
imp 1160 89
imp 900 1161
imp 1162 89
imp 1163 89
imp 357 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
+ 17 0
add0 17
law 1174
subst 1172 1173 17 1175 648
mp 513 1148 1176
mp 109 1033 1177
intro 1178
gen 1179
mp 1028 1029 1180
+ 649 479
= 165 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 381
all 1187
all 1188
+ 479 225
s 1190
* 1191 5
s 1192
= 385 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 117
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1189 1207
imp 1208 89
imp 1209 89
imp 357 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
s 138
* 1219 1
= 5 1220
imp 1221 89
imp 1218 1222
imp 1223 89
imp 1224 89
all 1225
s 601
= 165 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 381
all 1232
all 1233
s 610
* 1235 5
s 1236
= 385 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 117
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 89
imp 1234 1251
imp 1252 89
imp 1253 89
imp 357 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
s 1182
= 165 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 381
all 1268
all 1269
s 1191
* 1271 5
s 1272
= 385 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 117
= 17 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 1286 89
imp 1270 1287
imp 1288 89
imp 1289 89
imp 357 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
+ 687 600
= 165 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 381
all 1304
all 1305
* 1227 5
s 1307
= 385 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 117
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1306 1322
imp 1323 89
imp 1324 89
imp 357 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
+ 225 117
s 1334
* 1335 1
= 5 1336
imp 1337 89
imp 1333 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1298 1343
spec 523 140 648
spec 1344 1 1345
+ 117 6
s 140
+ 132 164
= 1349 1
+ 5 117
+ 51 1351
= 1 1219
= 1219 1
+ 1351 51
+ 17 132
+ 1356 51
= 1357 1
+ 51 117
+ 5 1359
+ 17 413
+ 51 25
= 1361 1362
+ 117 8
+ 5 118
= 1364 1365
all 1366
spec 34 5 648
spec 1367 51 1368
spec 1363 117 1369
+ 117 51
+ 5 1371
+ 132 51
+ 17 1373
= 1374 25
+ 1 132
= 133 1376
spec 15 117 648
spec 1377 51 1378
refl 1372
law 1380
subst 1375 1371 1359 1379 1381
+ 1356 1
+ 17 133
= 1383 1384
+ 140 1
= 1386 1364
all 1387
spec 23 5 648
spec 1388 117 1389
spec 1385 51 1390
subst 1358 1372 1360 1382 1391
subst 1358 1360 1352 1370 1392
s 1351
= 1 1357
+ 1351 0
s 1396
+ 1356 0
s 1398
= 1399 181
add0 1351
law 1401
refl 1397
law 1403
subst 1400 1396 1351 1402 1404
addS 1351 0
law 1406
subst 1358 1397 1394 1405 1407
refl 1355
law 1409
subst 1395 1355 1394 1408 1410
= 1219 181
spec 1377 5 1378
refl 1348
law 1414
subst 1412 140 1351 1413 1415
subst 1354 1394 1355 1411 1416
subst 1354 1355 1352 1393 1417
subst 1353 1348 1352 1418 1415
+ 51 5
+ 117 1420
+ 51 17
+ 132 1422
= 1423 1
+ 51 140
+ 51 138
= 1426 413
refl 1425
law 1428
subst 1427 140 1351 1413 1429
+ 132 413
+ 51 133
= 1431 1432
+ 225 8
+ 225 1
+ 5 1435
= 1434 1436
all 1437
spec 34 117 648
spec 1438 51 1439
spec 1433 5 1440
subst 1424 1425 1352 1430 1441
= 1349 133
= 164 1
+ 5 51
= 25 42
spec 15 5 648
spec 1446 51 1447
+ 17 51
= 1 1449
= 1449 1
+ 5 0
s 1452
s 1173
= 1454 181
add0 5
law 1456
refl 1453
law 1458
subst 1455 1452 5 1457 1459
addS 5 0
law 1461
subst 1451 1453 6 1460 1462
refl 1445
law 1464
subst 1450 1445 6 1463 1465
subst 1444 1445 1420 1448 1466
refl 1347
law 1468
subst 1443 6 1420 1467 1469
subst 1350 1421 1352 1442 1470
subst 1350 1352 1348 1419 1471
subst 1172 1347 1348 1472 648
mp 1262 1346 1473
= 725 17
imp 1475 89
all 1476
imp 1477 89
= 1 17
refl 5
law 1480
subst 1479 5 1220 648 1481
* 1 1219
* 5 1335
= 1484 1
* 1 17
* 1 132
+ 1486 1487
+ 1 1488
* 1335 5
= 1 1490
= 1490 1
+ 51 1356
* 1493 1
+ 117 225
+ 51 1495
* 1496 5
= 1497 1
* 1356 1
+ 55 1499
* 1495 5
+ 343 1501
= 1502 1
+ 1 1499
+ 5 1501
= 1505 8
= 1501 1
+ 70 725
* 225 5
+ 153 1509
= 1510 1
+ 1486 725
* 5 117
+ 1513 1509
+ 1513 1
= 1514 1515
* 1 225
= 769 1517
spec 66 132 648
spec 1518 1 1519
refl 1512
law 1521
subst 1516 725 1487 1520 1522
+ 1 1509
= 1510 1524
* 1 117
= 554 1526
spec 66 17 648
spec 1527 1 1528
refl 1508
law 1530
subst 1525 70 1486 1529 1531
subst 1511 1512 1488 1523 1532
* 1495 1
+ 554 769
= 1534 1535
+ 132 5
* 1537 1
+ 725 59
= 1538 1539
all 1540
spec 80 17 648
spec 1541 132 1542
spec 1536 1 1543
subst 1507 1508 1488 1533 1544
refl 1504
law 1546
subst 1506 1499 1488 1545 1547
+ 1 1501
= 1502 1549
spec 56 1 648
refl 1500
law 1552
subst 1550 55 1 1551 1553
subst 1503 1504 1489 1548 1554
* 1496 1
+ 55 1534
= 1556 1557
* 1420 1
+ 55 59
= 1559 1560
all 1561
spec 80 51 648
spec 1562 1356 1563
spec 1558 1 1564
subst 1498 1500 1489 1555 1565
= 1490 64
= 1335 1
+ 1495 51
= 1569 1
+ 51 132
+ 17 1571
+ 117 413
+ 51 118
= 1573 1574
+ 132 8
+ 5 133
= 1576 1577
all 1578
spec 34 17 648
spec 1579 51 1580
spec 1575 132 1581
+ 225 51
+ 117 1583
= 1584 118
+ 1 225
= 1435 1586
spec 15 132 648
spec 1587 51 1588
refl 1374
law 1590
subst 1585 1373 1571 1589 1591
+ 1495 1
+ 117 1435
= 1593 1594
+ 1537 1
= 1596 1576
all 1597
spec 23 17 648
spec 1598 132 1599
spec 1595 51 1600
subst 1570 1374 1572 1592 1601
subst 1570 1572 1493 1582 1602
s 1356
= 1 1569
+ 1495 0
s 1606
= 1607 181
add0 1356
law 1609
refl 1399
law 1611
subst 1608 1398 1356 1610 1612
addS 1356 0
law 1614
subst 1570 1399 1604 1613 1615
refl 1357
law 1617
subst 1605 1357 1604 1616 1618
= 1335 181
spec 1587 17 1588
refl 1219
law 1622
subst 1620 138 1356 1621 1623
subst 1568 1604 1357 1619 1624
subst 1568 1357 1493 1603 1625
refl 1220
law 1627
subst 1567 1219 1493 1626 1628
subst 1492 1494 1489 1566 1629
subst 1491 1220 1489 1630 1628
* 1 1493
* 5 1496
= 1633 1
* 1 1356
+ 52 1635
* 5 51
* 5 1495
+ 1637 1638
= 1639 1
+ 1 1635
+ 5 1638
= 1642 8
* 5 118
+ 1513 59
= 1644 1645
spec 74 1 648
spec 73 17 1647
spec 1646 132 1648
refl 1641
law 1650
subst 1643 1635 1488 1649 1651
+ 1 1638
= 1639 1653
spec 53 1 648
refl 1636
law 1656
subst 1654 52 1 1655 1657
subst 1640 1641 1489 1652 1658
* 5 413
+ 1637 59
= 1660 1661
spec 73 51 1647
spec 1662 1356 1663
subst 1634 1636 1489 1659 1664
= 1484 59
refl 1483
law 1667
subst 1666 1219 1493 1626 1668
subst 1485 1632 1489 1665 1669
subst 1485 1489 1220 1631 1670
= 769 17
imp 1672 89
all 1673
imp 1674 89
= 769 69
imp 1676 89
all 1677
imp 1678 89
imp 1675 1679
* 442 1
= 1681 17
imp 1682 89
all 1683
imp 1684 89
= 1681 69
imp 1686 89
all 1687
imp 1688 89
imp 1685 1689
all 1690
spec 565 117 648
spec 1691 1 1692
spec 1680 1219 1693
imp 1333 773
spec 1695 1 648
mp 1218 1696 648
mp 729 1694 1697
subst 773 1483 1220 1671 1698
subst 773 1220 5 1482 1699
intro 1700
mp 1221 648 648
intro 1702
intro 1703
mp 1223 648 1704
intro 1705
dne 1706
mp 1221 1701 1707
intro 1708
mp 1218 648 648
intro 1710
intro 1711
mp 1223 648 1712
intro 1713
dne 1714
mp 1218 1709 1715
intro 1716
mp 1224 1717 648
mp 1478 648 1718
intro 1719
gen 1720
mp 1226 1474 1721
intro 1722
dne 1723
intro 1724
gen 1725
intro 1726
gen 1727
mp 989 1181 1728
intro 1729
gen 1730
gen 1731
mp 647 948 1732
intro 1733
* 117 17
= 725 1735
imp 1736 89
all 1737
imp 1738 89
* 117 64
= 1740 69
spec 1737 64 648
* 5 17
* 132 1743
= 1744 1
* 554 5
* 132 5
* 1747 17
= 1748 1486
refl 1746
law 1750
subst 1749 554 17 648 1751
= 1 1748
* 1747 1
* 132 59
= 1754 1755
* 1509 1
* 225 59
= 1757 1758
all 1759
spec 86 117 648
spec 1760 1 1761
spec 1756 5 1762
subst 1753 1746 1740 1763 1751
subst 1745 1746 69 1752 1764
mp 1741 1742 1765
intro 1766
mp 1739 648 1767
intro 1768
gen 1769
mp 557 648 1770
intro 1771
dne 1772
intro 1773
gen 1774
gen 1775
gen 1776
mp 566 1734 1777
intro 1778
= 165 784
imp 1780 89
all 1781
imp 1782 89
imp 1783 381
all 1784
all 1785
s 226
* 1787 5
s 1788
= 224 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 132
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1786 1803
imp 1804 89
imp 1805 89
imp 357 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
= 385 1789
imp 1815 89
all 1816
imp 1817 89
+ 1794 117
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 89
imp 1786 1827
imp 1828 89
imp 1829 89
imp 357 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 109
imp 1814 1839
all 1840
all 1841
imp 552 1842
all 1843
= 224 344
imp 1845 89
all 1846
imp 1847 89
+ 349 132
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 384 1857
imp 1858 89
imp 1859 89
imp 357 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 409 109
imp 1868 1869
all 1870
all 1871
ind 552
= 1 5
spec 411 1 648
mp 409 1875 648
refl 1
law 1877
subst 1874 1 51 1876 1878
spec 411 5 648
mp 1868 1880 648
subst 1030 51 1 1879 1881
intro 1882
intro 1883
gen 1884
gen 1885
mp 1872 1873 1886
= 17 251
imp 1888 89
imp 1091 1889
imp 1890 89
imp 1891 89
all 1892
= 165 819
imp 1894 89
all 1895
imp 1896 89
imp 1897 381
all 1898
all 1899
s 443
* 1901 5
s 1902
= 385 1903
imp 1904 89
all 1905
imp 1906 89
* 1 1903
+ 1908 117
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1907 1914
imp 1915 89
imp 1916 89
imp 1900 1917
imp 1918 89
imp 1919 89
imp 357 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 5 234
imp 1929 89
imp 1141 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1928 1935
spec 523 17 648
spec 1936 5 1937
mp 1814 1938 648
= 17 234
imp 1940 89
imp 1141 1941
imp 1942 89
imp 1943 89
all 1944
= 224 1903
imp 1946 89
all 1947
imp 1948 89
+ 1908 132
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
imp 1957 89
imp 1900 1958
imp 1959 89
imp 1960 89
imp 357 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
s 649
= 165 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 381
all 1975
all 1976
s 784
* 1978 5
s 1979
= 385 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 117
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 89
imp 1977 1994
imp 1995 89
imp 1996 89
imp 357 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
* 226 1
= 5 2006
imp 2007 89
imp 846 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2005 2013
spec 523 117 648
spec 2014 5 2015
mp 1969 2016 648
= 117 17
= 132 1
* 226 17
= 2020 1
= 1 117
mp 1940 648 648
intro 2023
intro 2024
mp 1942 648 2025
intro 2026
dne 2027
refl 17
law 2029
subst 2022 17 234 2028 2030
= 2020 2006
= 783 821
imp 2033 89
all 2034
imp 2035 89
+ 826 225
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 2044 89
imp 818 2045
imp 2046 89
imp 2047 89
imp 357 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 846 1030
imp 2056 2057
= 165 731
imp 2059 89
all 2060
imp 2061 89
imp 2062 381
all 2063
all 2064
* 1970 5
s 2066
= 224 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 132
= 17 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 2080 89
imp 2065 2081
imp 2082 89
imp 2083 89
imp 357 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
= 385 2067
imp 2093 89
all 2094
imp 2095 89
+ 2072 117
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2096 2102
imp 2103 89
imp 2104 89
imp 2065 2105
imp 2106 89
imp 2107 89
imp 357 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 109
imp 2092 2117
all 2118
spec 2119 5 648
spec 2058 1 2120
= 117 231
imp 2122 89
imp 1117 2123
mp 1117 648 648
intro 2125
intro 2126
mp 2124 648 2127
intro 2128
dne 2129
mp 1117 2121 2130
mp 1141 648 648
intro 2132
intro 2133
mp 1942 648 2134
intro 2135
dne 2136
mp 1141 2131 2137
refl 231
law 2139
subst 2032 5 1 2138 2140
subst 2021 234 17 2031 2141
mp 2122 648 648
intro 2143
intro 2144
mp 2124 648 2145
intro 2146
dne 2147
subst 2019 231 17 2142 2148
mp 2018 648 2149
intro 2150
gen 2151
mp 1945 2017 2152
intro 2153
dne 2154
mp 37 648 2155
intro 2156
gen 2157
mp 1893 1939 2158
intro 2159
dne 2160
intro 2161
intro 2162
gen 2163
gen 2164
intro 2165
gen 2166
mp 1844 1887 2167
mp 553 1779 2168
intro 2169
imp 1893 89
= 117 234
imp 2172 89
imp 1141 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
s 2020
= 7 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 5
= 117 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
all 2193
= 225 285
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 283 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
all 2204
spec 440 5 648
spec 2205 1 2206
spec 438 117 2207
= 132 2006
imp 2209 89
imp 846 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
spec 2213 1 648
= 132 350
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 348 2221
imp 2222 89
= 442 285
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 283 2228
imp 2229 89
= 442 373
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 371 2235
imp 2236 89
imp 2230 2237
imp 1037 2238
all 2239
all 2240
= 165 1042
imp 2242 89
all 2243
imp 2244 89
+ 1047 17
= 132 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 2241 2254
imp 2255 89
imp 2256 89
imp 2223 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
spec 1139 17 648
* 51 17
s 2264
= 342 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 51
= 117 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
* 164 132
s 2279
= 7 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 5
= 225 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
* 365 132
s 2294
= 364 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 362
= 225 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2293 2308
imp 483 2309
all 2310
all 2311
imp 2312 2193
imp 2313 89
imp 2314 89
imp 2278 2315
imp 2316 89
spec 2260 5 648
mp 2278 648 648
= 385 819
imp 2320 89
all 2321
imp 2322 89
* 246 225
s 2324
= 7 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 5
= 442 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
+ 902 1
s 246
* 2340 225
s 2341
= 2339 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 901
= 442 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
imp 2338 2355
imp 2323 2356
* 164 442
s 2358
= 7 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 5
= 479 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
* 365 442
s 2373
= 364 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 362
= 479 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2372 2387
imp 1974 2388
all 2389
spec 2390 5 648
spec 2357 1 2391
+ 479 1
= 2393 784
imp 2394 89
all 2395
imp 2396 89
= 385 600
imp 2398 89
all 2399
imp 2400 89
+ 600 1
= 2402 5
imp 2403 89
all 2404
imp 2405 89
= 385 5
imp 2407 89
all 2408
imp 2409 89
imp 2406 2410
imp 2401 2411
= 224 17
imp 2413 89
all 2414
imp 2415 89
= 224 5
imp 2417 89
all 2418
imp 2419 89
imp 113 2420
imp 2416 2421
all 2422
spec 130 6 648
spec 2423 442 2424
spec 2412 443 2425
mp 483 2426 648
spec 107 442 648
mp 2397 2427 2428
mp 1783 2392 2429
mp 2293 2430 648
intro 2431
intro 2432
gen 2433
gen 2434
mp 2312 648 2435
mp 2192 2436 648
intro 2437
mp 2314 2319 2438
intro 2439
mp 2317 2318 2440
intro 2441
mp 2262 2263 2442
intro 2443
mp 1141 648 2444
+ 488 1
* 1787 17
s 2447
= 2446 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 487
= 117 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 224 2448
imp 2462 89
all 2463
imp 2464 89
+ 2453 132
= 117 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
* 1901 117
s 2474
= 783 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 225
= 132 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 7 2475
imp 2489 89
all 2490
imp 2491 89
+ 2480 5
= 132 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 2019
imp 2488 2501
* 1978 132
s 2503
= 165 2504
imp 2505 89
all 2506
imp 2507 89
* 1 2504
+ 2509 17
= 225 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2508 2515
imp 2516 89
= 7 2504
imp 2518 89
all 2519
imp 2520 89
+ 2509 5
= 225 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 109
imp 2517 2530
all 2531
= 165 2325
imp 2533 89
all 2534
imp 2535 89
+ 2330 17
= 442 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2338 109
imp 2544 2545
all 2546
all 2547
= 479 314
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 312 2553
imp 2554 89
= 479 326
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 325 2560
imp 2561 89
imp 2562 109
imp 2555 2563
all 2564
all 2565
all 2566
spec 339 17 648
spec 2567 5 2568
spec 2548 223 2569
spec 2532 117 2570
spec 2502 234 2571
mp 2473 2572 648
= 783 226
imp 2574 89
all 2575
imp 2576 89
+ 443 1
= 2578 443
imp 2579 89
all 2580
imp 2581 89
* 443 117
s 2583
= 7 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 5
= 132 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
+ 1042 1
= 2598 2475
imp 2599 89
all 2600
imp 2601 89
+ 2480 1041
= 132 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2597 2610
imp 2582 2611
imp 1783 2309
all 2613
spec 2614 132 648
spec 2612 1 2615
spec 97 223 648
mp 2577 2616 2617
mp 2192 2618 648
mp 2461 2573 2619
mp 2172 2445 2620
intro 2621
mp 2175 2216 2622
intro 2623
mp 2215 648 2624
intro 2625
gen 2626
mp 2194 2208 2627
intro 2628
dne 2629
intro 2630
mp 466 648 648
intro 2632
intro 2633
mp 468 648 2634
intro 2635
dne 2636
mp 466 2631 2637
intro 2638
mp 450 648 648
intro 2640
intro 2641
mp 468 648 2642
intro 2643
dne 2644
mp 450 2639 2645
intro 2646
mp 469 648 648
intro 2648
intro 2649
mp 471 648 2650
intro 2651
dne 2652
mp 469 2647 2653
intro 2654
mp 357 648 648
intro 2656
intro 2657
mp 471 648 2658
intro 2659
dne 2660
mp 357 2655 2661
intro 2662
mp 472 2663 648
mp 2178 648 2664
intro 2665
gen 2666
mp 474 648 2667
intro 2668
dne 2669
mp 2171 648 2670
intro 2671
gen 2672
mp 477 648 2673
intro 2674
dne 2675
intro 2676
gen 2677
gen 2678
mp 524 2170 2679
intro 2680
imp 301 89
all 2682
* 308 1
+ 2684 5
= 2685 17
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 325 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
* 181 5
spec 429 2696 648
spec 2695 17 2697
imp 333 89
all 2699
imp 2700 89
spec 2699 1 648
= 2685 225
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 325 2707
imp 2708 89
imp 2709 333
* 164 225
s 2711
= 7 2712
imp 2713 89
all 2714
imp 2715 89
* 2712 1
+ 2717 5
= 2718 442
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
* 1 2712
+ 2726 5
= 442 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2716 2732
imp 2733 89
imp 2725 2734
all 2735
= 294 479
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 283 2741
imp 2742 89
= 479 285
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 283 2748
imp 2749 89
imp 2743 2750
all 2751
all 2752
spec 434 117 648
spec 2753 17 2754
spec 2736 5 2755
spec 2710 1 2756
mp 301 2757 648
mp 292 2702 2758
intro 2759
mp 2701 648 2760
intro 2761
gen 2762
mp 2683 2698 2763
intro 2764
dne 2765
gen 2766
gen 2767
gen 2768
mp 441 2681 2769
intro 2770
mp 283 648 648
intro 2772
intro 2773
mp 300 648 2774
intro 2775
dne 2776
mp 283 648 2777
mp 298 648 648
intro 2779
intro 2780
mp 300 648 2781
intro 2782
dne 2783
spec 316 1 648
= 225 1
* 308 5
+ 2787 17
= 2788 42
= 2684 313
spec 66 279 648
spec 2790 1 2791
refl 294
law 2793
subst 2789 293 284 2792 2794
= 1 2788
subst 2796 294 132 648 2794
subst 2786 294 285 2795 2797
mp 286 2785 2798
intro 2799
mp 318 648 2800
intro 2801
gen 2802
mp 297 2784 2803
intro 2804
dne 2805
mp 289 2778 2806
intro 2807
intro 2808
gen 2809
gen 2810
gen 2811
gen 2812
mp 435 2771 2813
intro 2814
= 264 164
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 263 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 428 2825
all 2826
= 7 164
imp 2828 89
all 2829
imp 2830 89
+ 514 5
= 2832 0
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
ind 428
+ 58 0
= 2844 0
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 417 2849
imp 2850 89
spec 2840 0 648
spec 417 1 648
mp 417 648 2853
* 181 0
+ 2855 0
= 2856 0
spec 2846 0 648
* 6 0
+ 2859 0
= 2860 1
mul0 181
law 2862
add0 2855
law 2864
subst 2861 2855 0 2863 2865
mp 2857 2858 2866
intro 2867
mp 2848 2854 2868
intro 2869
mp 2851 2852 2870
intro 2871
mp 2842 2843 2872
= 7 223
imp 2874 89
all 2875
imp 2876 89
+ 234 5
= 2878 246
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
mp 422 648 648
intro 2889
intro 2890
mp 424 648 2891
intro 2892
dne 2893
= 7 226
imp 2895 89
all 2896
imp 2897 89
+ 2006 5
= 2899 223
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 6 246
imp 2910 89
+ 365 1
= 2912 223
imp 2913 89
all 2914
imp 2915 89
+ 234 164
= 2917 246
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
spec 2907 6 648
= 165 223
imp 2926 89
all 2927
imp 2928 89
imp 1444 89
+ 2340 1
= 2931 5
imp 2932 89
all 2933
imp 2934 89
imp 2930 2935
imp 2410 2936
spec 203 6 648
spec 2937 246 2938
mp 2929 2939 648
mp 2911 2940 648
mp 2916 648 2941
+ 251 6
= 2943 164
spec 2919 1 648
+ 231 164
= 2946 1
s 264
+ 231 17
s 2949
= 2950 181
refl 2948
law 2952
subst 2951 264 17 648 2953
addS 251 5
law 2955
subst 2947 2948 164 2954 2956
mp 2944 2945 2957
intro 2958
mp 2921 2942 2959
intro 2960
mp 2924 2925 2961
intro 2962
mp 2909 648 2963
intro 2964
= 413 223
imp 2966 89
all 2967
imp 2968 89
+ 234 0
= 2970 246
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
spec 2907 0 648
spec 417 117 648
mp 2969 648 2979
* 246 181
+ 2981 0
= 2982 164
spec 2972 181 648
* 223 6
+ 2985 0
= 2986 1
+ 251 246
+ 231 223
= 2989 1
+ 64 1
+ 64 164
= 2991 2992
= 1 223
= 1 164
refl 6
law 2996
subst 2995 6 246 648 2997
refl 246
law 2999
subst 2994 246 6 2998 3000
+ 58 6
refl 3002
law 3003
subst 2993 6 246 3001 3004
subst 2990 2943 164 2957 3005
mulS 246 1
law 3007
add0 2981
law 3009
subst 2987 2981 2988 3008 3010
subst 2987 2988 164 3006 3011
mp 2983 2984 3012
intro 3013
mp 2974 2980 3014
intro 3015
mp 2977 2978 3016
intro 3017
mp 2909 648 3018
intro 3019
mp 2911 2965 3020
intro 3021
dne 3022
mp 2909 648 3023
intro 3024
gen 3025
mp 421 2894 3026
intro 3027
dne 3028
intro 3029
mp 263 648 648
intro 3031
intro 3032
mp 424 648 3033
intro 3034
dne 3035
mp 263 3030 3036
mp 2888 648 3037
intro 3038
gen 3039
mp 427 648 3040
intro 3041
dne 3042
intro 3043
gen 3044
mp 2827 2873 3045
gen 3046
mp 430 2815 3047
intro 3048
imp 102 417
spec 171 0 648
spec 3050 1 3051
spec 102 1 648
mp 102 3052 3053
gen 3054
mp 418 3049 3055
intro 3056
= 5 51
= 17 51
= 224 2265
imp 3060 89
all 3061
imp 3062 89
+ 2270 132
= 117 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3063 3069
imp 3070 89
= 7 2265
imp 3072 89
all 3073
imp 3074 89
+ 2270 5
= 117 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
= 117 1
imp 3083 3084
imp 3071 3085
* 51 117
s 3087
= 165 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 17
= 132 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
= 7 3088
imp 3102 89
all 3103
imp 3104 89
+ 3093 5
= 132 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 3113 109
imp 3101 3114
all 3115
= 442 314
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 312 3121
imp 3122 89
= 442 326
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 325 3128
imp 3129 89
imp 3130 109
imp 3123 3131
all 3132
all 3133
all 3134
spec 339 5 648
spec 3135 1 3136
spec 337 0 3137
spec 3116 17 3138
spec 3086 51 3139
mp 397 3140 648
mp 357 3141 648
intro 3142
mp 397 648 648
intro 3144
intro 3145
mp 399 648 3146
intro 3147
dne 3148
mp 397 3143 3149
intro 3150
mp 384 648 648
intro 3152
intro 3153
mp 399 648 3154
intro 3155
dne 3156
mp 384 3151 3157
intro 3158
mp 400 648 648
intro 3160
intro 3161
mp 402 648 3162
intro 3163
dne 3164
mp 400 3159 3165
intro 3166
mp 402 648 2658
intro 3168
dne 3169
mp 357 3167 3170
intro 3171
mp 403 3172 648
mp 3059 648 3173
intro 3174
gen 3175
mp 405 648 3176
intro 3177
dne 3178
mp 3058 648 3179
intro 3180
gen 3181
mp 408 648 3182
intro 3183
dne 3184
intro 3185
gen 3186
mp 412 3057 3187
intro 3188
+ 2684 17
= 3190 225
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 312 3195
imp 3196 89
* 223 225
s 3198
= 385 3199
imp 3200 89
all 3201
imp 3202 89
* 3199 1
+ 3204 117
= 3205 442
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
= 7 3199
imp 3213 89
all 3214
imp 3215 89
+ 3204 5
= 3217 442
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 1030
imp 3212 3225
* 226 442
s 3227
= 165 3228
imp 3229 89
all 3230
imp 3231 89
* 3228 1
+ 3233 17
= 3234 479
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
= 7 3228
imp 3242 89
all 3243
imp 3244 89
+ 3233 5
= 3246 479
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 109
imp 3241 3254
all 3255
= 252 600
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 250 3261
imp 3262 89
= 264 600
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 263 3268
imp 3269 89
imp 3270 109
imp 3263 3271
all 3272
all 3273
spec 276 132 648
spec 3274 278 3275
spec 3256 5 3276
spec 3226 1 3277
* 1 3199
+ 3279 5
= 442 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3216 3285
imp 3286 89
imp 3287 3224
* 2359 1
+ 3289 5
= 3290 479
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 2363 3295
imp 3296 89
imp 2372 3297
all 3298
= 600 285
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 283 3304
imp 3305 89
= 294 600
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 283 3311
imp 3312 89
imp 3306 3313
all 3314
all 3315
spec 305 132 648
spec 3316 117 3317
spec 3299 17 3318
spec 3288 5 3319
mp 321 3320 648
mp 3197 3278 3321
spec 3288 1 3319
mp 333 3323 648
mp 2709 3322 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
gen 3330
gen 3331
mp 340 3189 3332
intro 3333
mp 291 648 2774
intro 3335
dne 3336
mp 283 648 3337
mp 289 648 648
intro 3339
intro 3340
mp 291 648 3341
intro 3342
dne 3343
spec 3192 1 648
= 2788 1
= 1 225
refl 132
law 3348
subst 3347 132 285 648 3349
subst 3346 285 132 3350 2795
mp 295 3345 3351
intro 3352
mp 3194 648 3353
intro 3354
gen 3355
mp 288 3344 3356
intro 3357
dne 3358
mp 298 3338 3359
intro 3360
intro 3361
gen 3362
gen 3363
gen 3364
gen 3365
mp 306 3334 3366
intro 3367
imp 236 89
all 3369
= 232 2949
+ 1 117
= 1376 3372
= 132 117
imp 3373 3374
= 1586 13
= 225 5
imp 3376 3377
all 3378
spec 46 117 648
spec 3379 17 3380
spec 3375 231 3381
+ 2020 132
= 3383 1
= 442 1
+ 2006 117
+ 2020 117
= 3386 3387
= 8 117
imp 3389 89
all 3390
imp 3391 89
imp 3392 1030
imp 126 3393
spec 207 5 648
spec 3394 1 3395
= 385 226
imp 3397 89
all 3398
imp 3399 89
= 224 443
imp 3401 89
all 3402
imp 3403 89
+ 487 117
= 3405 442
+ 2006 132
= 3407 442
imp 3408 192
imp 3406 3409
imp 3404 3410
= 783 784
imp 3412 89
all 3413
imp 3414 89
+ 1041 132
= 3416 479
* 443 1
+ 3418 225
= 3419 479
imp 3420 192
imp 3417 3421
imp 3415 3422
all 3423
= 2578 819
imp 3425 89
all 3426
imp 3427 89
+ 785 225
= 3429 600
* 784 1
+ 3431 17
= 3432 600
imp 3433 192
imp 3430 3434
imp 3428 3435
all 3436
all 3437
= 224 1970
imp 3439 89
all 3440
imp 3441 89
+ 820 117
= 3443 649
* 819 1
+ 3445 17
= 3446 649
imp 3447 192
imp 3444 3448
imp 3442 3449
all 3450
all 3451
all 3452
= 232 687
= 235 687
imp 3455 192
imp 3454 3456
imp 230 3457
all 3458
all 3459
all 3460
all 3461
spec 244 225 648
spec 3462 132 3463
spec 3453 17 3464
spec 3438 117 3465
spec 3424 1 3466
spec 3411 5 3467
mp 3400 3468 648
mp 236 3469 648
mp 233 3470 648
mp 113 3396 3471
= 783 443
imp 3473 89
all 3474
imp 3475 89
= 3383 442
= 3386 442
imp 3478 3392
imp 3477 3479
imp 3476 3480
= 2578 784
imp 3482 89
all 3483
imp 3484 89
+ 1041 225
= 3486 479
+ 3418 132
= 3488 479
imp 3489 192
imp 3487 3490
imp 3485 3491
all 3492
+ 784 1
= 3494 819
imp 3495 89
all 3496
imp 3497 89
+ 785 442
= 3499 600
imp 3500 3434
imp 3498 3501
all 3502
all 3503
spec 3453 117 3464
spec 3504 17 3505
spec 3493 5 3506
spec 3481 1 3507
mp 230 3508 648
mp 233 3509 648
mp 236 3510 648
mp 192 3472 3511
subst 1479 5 1 3512 1481
subst 1874 1 5 3513 1878
refl 2949
law 3515
subst 3388 5 1 3514 3516
= 1 3405
refl 235
law 3519
subst 3518 235 225 648 3520
subst 3385 235 2949 3517 3521
subst 3384 225 2949 3522 648
mp 3371 3382 3523
mp 2018 648 3524
intro 3525
gen 3526
mp 3370 648 3527
intro 3528
dne 3529
mp 37 648 3530
intro 3531
gen 3532
mp 255 648 3533
intro 3534
dne 3535
intro 3536
mp 268 648 648
intro 3538
intro 3539
mp 270 648 3540
intro 3541
dne 3542
mp 268 3537 3543
intro 3544
mp 270 648 3033
intro 3546
dne 3547
mp 263 3545 3548
intro 3549
mp 271 3550 648
intro 3551
mp 256 648 648
intro 3553
intro 3554
mp 258 648 3555
intro 3556
dne 3557
mp 256 3552 3558
intro 3559
mp 250 648 648
intro 3561
intro 3562
mp 258 648 3563
intro 3564
dne 3565
mp 250 3560 3566
intro 3567
mp 259 3568 648
intro 3569
intro 3570
gen 3571
gen 3572
gen 3573
gen 3574
mp 277 3368 3575
intro 3576
s 3383
+ 3578 1
= 3579 3383
imp 3580 89
all 3581
imp 3582 89
spec 177 232 648
+ 3405 1
= 3585 3383
imp 3586 89
all 3587
imp 3588 89
= 3579 3405
imp 3590 89
all 3591
imp 3592 89
+ 2583 225
s 3594
+ 3595 1
* 443 17
+ 3597 132
= 3596 3598
imp 3599 89
all 3600
imp 3601 89
+ 3598 1
= 3603 5
imp 3604 89
all 3605
imp 3606 89
= 3596 5
imp 3608 89
all 3609
imp 3610 89
imp 3607 3611
imp 3602 3612
* 784 132
+ 3614 442
s 3615
+ 3616 1
= 3617 17
imp 3618 89
all 3619
imp 3620 89
= 3617 5
imp 3622 89
all 3623
imp 3624 89
imp 113 3625
imp 3621 3626
all 3627
s 232
spec 130 3629 648
spec 3628 235 3630
spec 3613 232 3631
+ 2020 226
+ 3633 1
= 3634 3405
imp 3635 89
all 3636
imp 3637 89
= 3579 3633
imp 3639 89
all 3640
imp 3641 89
+ 2583 443
= 3596 3643
imp 3644 89
all 3645
imp 3646 89
+ 3643 1
= 3648 5
imp 3649 89
all 3650
imp 3651 89
imp 3652 3611
imp 3647 3653
spec 3628 2989 3630
spec 3654 235 3655
+ 2020 223
+ 3657 1
= 3658 3633
imp 3659 89
all 3660
imp 3661 89
= 3579 3657
imp 3663 89
all 3664
imp 3665 89
+ 2583 226
= 3596 3667
imp 3668 89
all 3669
imp 3670 89
+ 3667 1
= 3672 5
imp 3673 89
all 3674
imp 3675 89
imp 3676 3611
imp 3671 3677
+ 231 246
spec 3628 3679 3630
spec 3678 2989 3680
= 3629 3679
= 3578 1
imp 3683 3611
spec 115 3629 648
spec 3684 3679 3685
= 1 3657
addS 231 117
law 3688
refl 3679
law 3690
subst 3687 3679 3629 3689 3691
mp 3682 3686 3692
mp 3666 3681 3693
+ 2020 1
= 3695 2020
imp 3696 89
all 3697
imp 3698 89
+ 2583 1
= 3700 2583
imp 3701 89
all 3702
imp 3703 89
= 783 5
imp 3705 89
all 3706
imp 3707 89
+ 2583 5
= 3672 3709
imp 3710 89
all 3711
imp 3712 89
imp 3708 3713
imp 3704 3714
+ 3614 1
= 3716 3614
imp 3717 89
all 3718
imp 3719 89
+ 3614 17
+ 3721 1
+ 3614 5
= 3722 3723
imp 3724 89
all 3725
imp 3726 89
imp 113 3727
imp 3720 3728
all 3729
* 819 225
+ 3731 1
= 3732 117
imp 3733 89
all 3734
imp 3735 89
+ 3731 17
+ 3737 1
= 3738 140
imp 3739 89
all 3740
imp 3741 89
imp 113 3742
imp 3736 3743
all 3744
all 3745
spec 149 231 648
spec 3746 231 3747
spec 3730 246 3748
spec 3715 223 3749
spec 97 231 648
mp 3699 3750 3751
mp 230 3752 648
mp 3662 3694 3753
mp 3642 3656 3754
+ 487 1
= 3756 3405
imp 3757 89
all 3758
imp 3759 89
= 3634 487
imp 3761 89
all 3762
imp 3763 89
= 3648 3597
imp 3765 89
all 3766
imp 3767 89
+ 3597 1
= 3769 5
imp 3770 89
all 3771
imp 3772 89
imp 3773 3652
imp 3768 3774
+ 3614 784
+ 3776 1
= 3777 17
imp 3778 89
all 3779
imp 3780 89
= 3777 5
imp 3782 89
all 3783
imp 3784 89
imp 113 3785
imp 3781 3786
all 3787
spec 130 2989 648
spec 3788 234 3789
spec 3775 235 3790
* 226 164
+ 3792 1
= 3793 487
imp 3794 89
all 3795
imp 3796 89
= 3634 3792
imp 3798 89
all 3799
imp 3800 89
* 443 246
= 3648 3802
imp 3803 89
all 3804
imp 3805 89
+ 3802 1
= 3807 5
imp 3808 89
all 3809
imp 3810 89
imp 3811 3652
imp 3806 3812
spec 3788 2985 3789
spec 3813 234 3814
= 2989 2985
= 3633 1
imp 3817 3652
spec 115 2989 648
spec 3818 2985 3819
= 1 3792
mulS 223 5
law 3822
refl 2985
law 3824
subst 3821 2985 2989 3823 3825
mp 3816 3820 3826
mp 3801 3815 3827
= 3807 1041
imp 3829 89
all 3830
imp 3831 89
imp 2410 3832
imp 2582 3833
= 3494 784
imp 3835 89
all 3836
imp 3837 89
* 784 17
+ 3839 1
= 3840 785
imp 3841 89
all 3842
imp 3843 89
imp 113 3844
imp 3838 3845
all 3846
+ 819 1
= 3848 117
imp 3849 89
all 3850
imp 3851 89
* 819 17
+ 3853 1
= 3854 153
imp 3855 89
all 3856
imp 3857 89
imp 113 3858
imp 3852 3859
all 3860
all 3861
spec 162 223 648
spec 3862 223 3863
spec 3847 6 3864
spec 3834 1 3865
mp 2577 3866 2617
mp 200 3867 648
mp 3797 3828 3868
mp 3764 3791 3869
= 235 235
spec 3758 17 648
mp 3871 3872 3520
intro 3873
mp 3760 3870 3874
mp 3638 3755 3875
mp 3593 3632 3876
= 235 232
= 3405 1
imp 3879 3607
spec 115 235 648
spec 3880 232 3881
= 1 3383
refl 232
law 3884
subst 3883 232 225 648 3885
subst 3879 225 232 3886 648
mp 3878 3882 3887
mp 3589 3877 3888
mp 3583 3584 3889
intro 3890
imp 192 89
spec 221 1 648
spec 220 5 3893
mp 3892 3894 648
mp 200 3891 3895
intro 3896
dne 3897
intro 3898
intro 3899
intro 3900
gen 3901
gen 3902
gen 3903
gen 3904
gen 3905
gen 3906
mp 245 3577 3907
intro 3908
imp 1874 89
spec 203 1 648
spec 202 5 3911
imp 126 89
imp 3913 3392
spec 194 5 648
spec 3914 1 3915
mp 188 3916 648
mp 192 3912 3917
imp 1030 126
spec 115 5 648
spec 3919 1 3920
subst 1874 1 5 648 1878
mp 109 3921 3922
mp 113 648 3923
intro 3924
mp 3910 3918 3925
intro 3926
gen 3927
gen 3928
mp 222 3909 3929
intro 3930
spec 92 5 648
subst 641 5 1 648 3932
intro 3933
gen 3934
gen 3935
mp 215 3931 3936
intro 3937
= 165 17
imp 3939 89
all 3940
imp 3941 89
spec 177 5 648
= 385 17
imp 3944 89
all 3945
imp 3946 89
imp 113 2410
imp 3947 3948
spec 2423 1 2424
spec 3949 5 3950
imp 1030 89
imp 3952 2410
imp 126 3953
spec 203 5 648
spec 3954 1 3955
mp 113 3956 648
mp 196 3957 648
mp 200 3951 3958
mp 192 3959 648
mp 3942 3943 3960
intro 3961
dne 3962
intro 3963
intro 3964
gen 3965
gen 3966
mp 208 3938 3967
intro 3968
spec 186 1 648
mp 180 3970 648
= 224 117
imp 3972 89
all 3973
imp 3974 89
spec 3973 1 648
+ 223 5
= 3977 1
= 1 138
refl 140
law 3980
subst 3979 140 17 648 3981
subst 2022 17 140 3982 2030
= 3977 133
subst 1479 5 181 648 1481
+ 51 3372
+ 117 181
+ 132 6
= 1 3988
= 3988 1
+ 132 1420
= 3991 1
+ 51 1537
= 3993 413
spec 1377 1 1378
refl 1574
law 3996
subst 3994 118 3372 3995 3997
spec 1433 1 1440
subst 3992 1574 3986 3998 3999
= 3988 133
= 6 1
+ 1 51
spec 15 1 648
spec 14 51 4004
= 1 1445
= 1445 1
+ 1 0
s 4008
= 1453 181
add0 1
law 4011
refl 4009
law 4013
subst 4010 4008 1 4012 4014
addS 1 0
law 4016
subst 4007 4009 181 4015 4017
refl 4003
law 4019
subst 4006 4003 181 4018 4020
subst 4002 4003 413 4005 4021
refl 3987
law 4023
subst 4001 181 413 4022 4024
subst 3990 1573 3986 4000 4025
subst 3989 3987 3986 4026 4024
+ 1359 1
+ 1571 5
= 4029 1
+ 1571 1
= 4031 1432
+ 1420 1
+ 51 8
= 4033 4034
all 4035
spec 23 51 648
spec 4036 117 4037
spec 4032 1 4038
subst 4030 1574 3986 3998 4039
= 3977 13
= 223 1
= 1 1373
= 1373 1
+ 117 0
s 4045
+ 132 0
s 4047
= 4048 181
add0 117
law 4050
refl 4046
law 4052
subst 4049 4045 117 4051 4053
addS 117 0
law 4055
subst 4044 4046 246 4054 4056
refl 1371
law 4058
subst 4043 1371 246 4057 4059
subst 4042 1371 1359 1379 4060
refl 385
law 4062
subst 4041 246 1359 4061 4063
subst 3978 4028 3986 4040 4064
subst 3978 3986 3987 4027 4065
subst 3984 181 5 3985 4066
subst 3978 140 17 3983 4067
mp 3944 3976 4068
intro 4069
mp 3975 648 4070
intro 4071
gen 4072
mp 184 3971 4073
intro 4074
dne 4075
mp 3947 648 4076
intro 4077
= 117 118
subst 1874 1 0 648 1878
= 1 4045
refl 1173
law 4082
subst 4081 1173 17 1175 4083
subst 4079 0 1 4080 4084
subst 3084 25 5 648 4085
mp 37 648 4086
intro 4087
dne 4088
mp 3947 648 4089
intro 4090
mp 180 4078 4091
intro 4092
dne 4093
mp 3947 648 4094
intro 4095
gen 4096
mp 112 648 4097
intro 4098
dne 4099
intro 4100
intro 4101
gen 4102
gen 4103
mp 204 3969 4104
intro 4105
imp 200 89
= 8 164
imp 4108 89
all 4109
imp 4110 89
imp 4107 4111
all 4112
imp 194 4113
all 4114
imp 102 89
= 8 0
imp 4117 89
all 4118
imp 4119 89
imp 4116 4120
all 4121
ind 194
mp 102 648 3053
intro 4124
dne 4125
intro 4126
gen 4127
mp 4122 4123 4128
= 25 246
imp 4130 89
all 4131
imp 4132 89
= 8 223
imp 4134 89
all 4135
imp 4136 89
spec 171 1 648
spec 170 17 4138
= 133 5
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
= 8 132
imp 4145 89
all 4146
imp 4147 89
imp 4144 4148
spec 4149 1 648
= 224 6
imp 4151 89
all 4152
imp 4153 89
imp 4143 4154
spec 171 17 648
spec 4155 1 4156
mp 126 4157 648
subst 2420 181 5 3985 4158
mp 3947 648 4159
intro 4160
mp 3913 4150 4161
mp 3392 4139 4162
subst 4137 181 5 3985 4163
mp 4133 648 4164
intro 4165
gen 4166
mp 184 3971 4167
intro 4168
dne 4169
mp 4111 648 4170
intro 4171
= 8 246
imp 4173 89
all 4174
imp 4175 89
spec 102 6 648
subst 4176 0 1 4080 4177
mp 4111 648 4178
intro 4179
mp 180 4172 4180
intro 4181
dne 4182
intro 4183
gen 4184
intro 4185
gen 4186
mp 4115 4129 4187
mp 195 4106 4188
intro 4189
= 181 0
imp 4191 89
= 6 181
imp 4193 89
all 4194
imp 4195 89
imp 4192 4196
imp 186 4197
all 4198
= 0 0
imp 4200 89
= 0 181
imp 4202 89
all 4203
imp 4204 89
imp 4201 4205
ind 186
refl 0
law 4208
mp 4200 648 4209
intro 4210
dne 4211
intro 4212
mp 4206 4207 4213
= 181 181
spec 4194 1 648
refl 181
law 4217
mp 4215 4216 4218
intro 4219
intro 4220
intro 4221
gen 4222
mp 4199 4214 4223
mp 187 4190 4224
intro 4225
nz 1
law 4227
+ 5 181
= 4229 1452
+ 1 6
= 4231 4008
= 6 0
imp 4232 4233
+ 1 164
= 4235 13
= 164 5
imp 4236 4237
all 4238
spec 46 181 648
spec 4239 0 4240
spec 4234 5 4241
+ 17 6
= 4243 1
+ 164 5
= 4245 1
= 1 1173
refl 1452
law 4248
subst 4247 1452 5 1457 4249
subst 4246 5 1452 4250 648
+ 51 13
= 1 4245
+ 1422 5
= 4254 1
+ 51 18
= 4256 413
spec 1446 1 1447
refl 4034
law 4259
subst 4257 8 13 4258 4260
+ 1422 1
= 4262 1362
spec 4036 5 4037
spec 4263 1 4264
subst 4255 4034 4252 4261 4265
= 4245 13
refl 7
law 4268
subst 4267 6 1420 1467 4269
subst 4246 4033 4252 4266 4270
subst 4253 7 4252 4271 4269
+ 5 413
+ 17 1420
= 4274 1
spec 1363 1 1369
subst 4275 4034 4252 4261 4276
= 4243 25
refl 4229
law 4279
subst 4278 181 413 4022 4280
subst 4244 4273 4252 4277 4281
subst 4244 4252 7 4272 4282
subst 4244 7 1452 4251 4283
mp 4230 4242 4284
mp 4191 4228 4285
mp 89 648 4286
intro 4287
gen 4288
mp 175 648 4289
intro 4290
dne 4291
intro 4292
gen 4293
mp 178 4226 4294
intro 4295
= 385 164
imp 4297 89
all 4298
imp 4299 89
spec 4298 1 648
+ 246 5
= 4302 181
= 1 140
refl 25
law 4305
subst 4304 25 5 648 4306
subst 1479 5 25 4307 1481
= 4302 1
+ 51 42
s 25
= 1 1348
= 1348 1
+ 42 51
= 1355 1
+ 1 1422
= 4273 4034
spec 34 1 648
spec 33 51 4318
spec 4317 17 4319
+ 1 1449
= 1372 8
= 118 3372
spec 15 17 648
spec 4323 51 4324
refl 4321
law 4326
subst 4322 1449 1422 4325 4327
+ 1351 1
= 4329 1365
spec 23 1 648
spec 22 17 4331
spec 4330 51 4332
subst 4315 4321 4316 4328 4333
subst 4315 4316 4310 4320 4334
s 42
= 1 1355
+ 42 0
s 4338
= 1397 181
add0 42
law 4341
refl 4339
law 4343
subst 4340 4338 42 4342 4344
addS 42 0
law 4346
subst 4315 4339 4336 4345 4347
refl 4314
law 4349
subst 4337 4314 4336 4348 4350
= 1348 181
spec 4323 1 4324
refl 4311
law 4354
subst 4352 25 42 4353 4355
subst 4313 4336 4314 4351 4356
subst 4313 4314 4310 4335 4357
subst 4312 4311 4310 4358 4355
+ 1359 5
= 4360 1
= 1425 413
refl 1362
law 4363
subst 4362 25 42 4353 4364
= 4028 1574
spec 4036 17 4037
spec 4366 1 4367
subst 4361 1362 4310 4365 4368
= 4302 13
= 246 1
= 1 1371
= 1371 1
= 4046 181
refl 1454
law 4375
subst 4374 1173 17 1175 4376
addS 17 0
law 4378
subst 4373 1454 164 4377 4379
refl 1449
law 4381
subst 4372 1449 164 4380 4382
subst 4371 1449 1422 4325 4383
refl 165
law 4385
subst 4370 164 1422 4384 4386
subst 4309 4262 4310 4369 4387
subst 4309 4310 4311 4359 4388
subst 4303 25 5 4308 4389
mp 166 4301 4390
intro 4391
mp 4300 648 4392
intro 4393
gen 4394
mp 112 648 4395
intro 4396
dne 4397
intro 4398
gen 4399
gen 4400
mp 172 4296 4401
intro 4402
* 225 117
+ 4404 1
= 4405 151
imp 4406 89
all 4407
imp 4408 89
* 442 132
+ 4410 1
= 4411 4404
imp 4412 89
all 4413
imp 4414 89
+ 1513 725
+ 4404 4416
= 4417 151
spec 4413 4416 648
* 17 132
+ 4420 64
+ 4410 4421
= 4422 1526
+ 442 17
= 1 4424
refl 928
law 4426
subst 4425 928 132 648 4427
subst 3347 132 928 4428 3349
* 4424 5
+ 4420 4430
+ 4410 4431
* 4424 1
= 4432 4433
= 1 1537
refl 118
law 4436
subst 4435 118 17 648 4437
subst 2022 17 118 4438 2030
= 4432 1
* 117 225
+ 1513 4441
+ 1517 4442
+ 64 4443
* 928 118
* 4424 1537
= 1 4446
= 4446 1
+ 5 225
* 4449 3372
+ 17 442
+ 5 132
* 4451 4452
= 4453 1
+ 64 1513
+ 1517 4441
+ 4455 4456
+ 1743 4420
* 5 442
* 132 442
+ 4459 4460
+ 4458 4461
= 4462 1
+ 1513 4456
+ 64 4464
+ 4420 4461
+ 1743 4466
+ 1743 1
= 4467 4468
+ 4459 1
+ 4420 4470
+ 4420 1
+ 4459 4472
= 4471 4473
+ 4441 8
+ 4441 1
+ 5 4476
= 4475 4477
all 4478
spec 34 1513 648
spec 4479 1517 4480
spec 4474 4441 4481
refl 4465
law 4483
subst 4469 4464 4443 4482 4484
+ 4458 1
+ 1743 4472
= 4486 4487
* 17 117
+ 4489 5
+ 4490 1
+ 4489 8
= 4491 4492
all 4493
spec 23 64 648
spec 4494 1513 4495
spec 4488 4456 4496
subst 4463 4465 4444 4485 4497
* 5 3372
* 225 3372
+ 4499 4500
* 17 4452
* 442 4452
+ 4502 4503
= 4504 1
+ 4455 4500
+ 4458 4503
= 4507 4486
= 4503 1
+ 769 4404
* 442 5
+ 4511 4410
= 4512 1
+ 1517 4404
+ 4459 4410
= 4515 4470
* 1 442
= 1681 4517
spec 66 225 648
spec 4518 117 4519
refl 4514
law 4521
subst 4516 4404 4441 4520 4522
+ 1 4410
= 4512 4524
spec 4518 1 4519
refl 4510
law 4527
subst 4525 769 1517 4526 4528
subst 4513 4514 4456 4523 4529
* 442 8
+ 4511 1681
= 4531 4532
* 479 8
* 479 5
* 479 1
+ 4535 4536
= 4534 4537
all 4538
spec 74 225 648
spec 4539 1 4540
spec 4533 117 4541
subst 4509 4510 4456 4530 4542
refl 4506
law 4544
subst 4508 4500 4456 4543 4545
+ 1 4503
= 4504 4547
= 4502 1
+ 59 1513
+ 69 4420
+ 1 4420
= 4551 4552
= 70 1486
spec 66 5 648
spec 4554 1 4555
refl 4550
law 4557
subst 4553 59 64 4556 4558
* 117 8
+ 153 554
= 4560 4561
all 4562
spec 74 5 648
spec 4563 1 4564
spec 72 117 4565
subst 4549 4550 4455 4559 4566
refl 4501
law 4568
subst 4548 4499 4455 4567 4569
subst 4505 4506 4457 4546 4570
* 4451 1
+ 70 1681
= 4572 4573
* 140 1
+ 554 59
= 4575 4576
all 4577
spec 80 5 648
spec 4578 225 4579
spec 4574 3372 4580
subst 4454 4501 4457 4571 4581
subst 4454 4457 4444 4498 4582
* 4449 118
* 4451 1537
= 4585 4572
refl 4584
law 4587
subst 4586 118 3372 3995 4588
* 1 1537
= 4446 4590
+ 442 1
+ 1 442
= 4592 4593
spec 15 225 648
spec 4594 5 4595
refl 4445
law 4597
subst 4591 928 4449 4596 4598
subst 4448 4584 4450 4589 4599
subst 4448 4450 4444 4583 4600
subst 4447 4445 4444 4601 4598
+ 1517 1513
+ 64 4603
+ 4441 4604
+ 4459 4420
+ 1743 4606
+ 4460 4607
= 4608 1
+ 4441 4603
+ 64 4610
+ 4460 4606
+ 1743 4612
= 4613 4468
= 4612 1
+ 4441 1513
+ 1517 4616
+ 4460 4420
+ 4459 4618
= 4619 4470
+ 4460 1
+ 1 4460
= 4621 4622
spec 15 4441 648
spec 4623 1513 4624
refl 4617
law 4626
subst 4620 4616 4442 4625 4627
+ 4460 4470
+ 4459 4621
= 4629 4630
* 225 479
+ 4632 8
+ 4632 1
+ 5 4634
= 4633 4635
all 4636
spec 34 4441 648
spec 4637 1517 4638
spec 4631 1513 4639
subst 4615 4617 4443 4628 4640
refl 4611
law 4642
subst 4614 4610 4443 4641 4643
+ 4460 4468
+ 1743 4621
= 4645 4646
spec 4637 64 4638
spec 4647 4603 4648
subst 4609 4611 4444 4644 4649
* 928 1
+ 1513 4651
+ 4441 4652
+ 4460 4431
= 4654 4621
= 4431 1
+ 64 1517
+ 1513 4657
+ 1743 4459
+ 4420 4659
= 4660 1
+ 1513 1517
+ 64 4662
+ 4420 4459
+ 1743 4664
= 4665 4468
= 4472 4552
spec 15 1513 648
spec 4667 1517 4668
refl 4663
law 4670
subst 4666 4662 4603 4669 4671
+ 4420 4468
= 4673 4487
spec 4479 64 4480
spec 4674 1517 4675
subst 4661 4663 4604 4672 4676
= 4431 4472
= 4430 1
* 4449 1
* 4451 5
= 4681 1
+ 59 769
+ 69 4511
= 4684 1
+ 64 769
+ 1743 4511
= 4687 4468
refl 4686
law 4689
subst 4688 769 1517 4526 4690
+ 1 4511
= 4684 4692
refl 4683
law 4694
subst 4693 59 64 4556 4695
subst 4685 4686 4657 4691 4696
spec 4574 1 4580
subst 4682 4683 4657 4697 4698
= 4430 64
refl 4651
law 4701
subst 4700 928 4449 4596 4702
subst 4679 4680 4657 4699 4703
refl 4652
law 4705
subst 4678 4651 4657 4704 4706
subst 4656 4658 4604 4677 4707
refl 4653
law 4709
subst 4655 4652 4604 4708 4710
+ 1 4431
= 4432 4712
+ 4404 4652
refl 4714
law 4715
subst 4713 4404 4441 4520 4716
subst 4440 4653 4605 4711 4717
subst 4440 4605 4444 4650 4718
subst 4440 4444 4445 4602 4719
subst 4434 118 17 4439 4720
subst 4423 928 132 4429 4721
mp 4418 4419 4722
intro 4723
mp 4415 648 4724
intro 4725
gen 4726
mp 121 648 4727
intro 4728
dne 4729
mp 4409 648 4730
intro 4731
gen 4732
mp 136 648 4733
intro 4734
dne 4735
intro 4736
intro 4737
gen 4738
gen 4739
gen 4740
gen 4741
mp 163 4403 4742
intro 4743
+ 1334 1
= 4745 138
imp 4746 89
all 4747
imp 4748 89
+ 609 1
= 4750 1334
imp 4751 89
all 4752
imp 4753 89
+ 1334 8
= 4755 138
spec 4752 8 648
+ 609 18
= 4758 3372
+ 4424 1
= 4758 4760
= 4758 1
+ 5 1495
+ 1 4763
+ 928 118
+ 4424 1537
= 1 4766
= 4766 1
+ 4449 3372
+ 4451 4452
= 4770 1
+ 1 1495
+ 5 4772
spec 1367 1 1368
spec 32 1495 4774
+ 225 3372
+ 5 4776
+ 442 4452
+ 17 4778
= 4779 25
= 4778 1
+ 1 1334
+ 5 609
= 4783 8
spec 4594 117 4595
refl 4782
law 4786
subst 4784 1334 1495 4785 4787
+ 442 8
+ 5 4592
= 4789 4790
+ 479 8
+ 5 2393
= 4792 4793
all 4794
spec 34 225 648
spec 4795 1 4796
spec 4791 117 4797
subst 4781 4782 4772 4788 4798
refl 4777
law 4800
subst 4780 4776 4772 4799 4801
+ 4451 1
+ 17 4592
= 4803 4804
spec 1388 225 1389
spec 4805 3372 4806
subst 4771 4777 4773 4802 4807
subst 4771 4773 4764 4775 4808
+ 4449 118
+ 4451 1537
= 4811 4803
refl 4810
law 4813
subst 4812 118 3372 3995 4814
+ 1 1537
= 4766 4816
refl 4765
law 4818
subst 4817 928 4449 4596 4819
subst 4768 4810 4769 4815 4820
subst 4768 4769 4764 4809 4821
subst 4767 4765 4764 4822 4819
+ 1495 13
+ 132 442
+ 5 17
+ 4825 4826
= 4827 1
+ 1 4449
+ 117 4829
+ 5 4451
+ 132 4831
= 4832 1
+ 117 4449
+ 1 4834
+ 132 4451
+ 5 4836
= 4837 8
+ 132 25
= 4839 1384
spec 1438 5 1439
spec 4840 225 4841
refl 4835
law 4843
subst 4838 4834 4763 4842 4844
spec 1438 1 1439
spec 1578 4449 4846
subst 4833 4835 4764 4845 4847
+ 225 13
+ 117 4849
+ 442 4826
+ 132 4851
= 4852 133
= 4851 1
+ 1 928
+ 5 4424
= 4856 8
refl 4855
law 4858
subst 4857 928 4449 4596 4859
spec 4791 5 4797
subst 4854 4855 4829 4860 4861
refl 4850
law 4863
subst 4853 4849 4829 4862 4864
+ 4825 1
+ 132 4592
= 4866 4867
+ 928 1
= 4869 1434
all 4870
spec 23 117 648
spec 4871 225 4872
spec 4868 13 4873
subst 4828 4850 4830 4865 4874
subst 4828 4830 4764 4848 4875
+ 1495 8
+ 4825 18
= 4878 4866
refl 4877
law 4880
subst 4879 8 13 4258 4881
+ 1 18
= 4758 4883
refl 4755
law 4885
subst 4884 1334 1495 4785 4886
subst 4762 4877 4824 4882 4887
subst 4762 4824 4764 4876 4888
subst 4762 4764 4765 4823 4889
subst 4761 118 17 4439 4890
subst 4759 928 132 4429 4891
mp 4756 4757 4892
intro 4893
mp 4754 648 4894
intro 4895
gen 4896
mp 121 648 4897
intro 4898
dne 4899
mp 4749 648 4900
intro 4901
gen 4902
mp 136 648 4903
intro 4904
dne 4905
intro 4906
intro 4907
gen 4908
gen 4909
gen 4910
gen 4911
mp 150 4744 4912
intro 4913
= 133 17
imp 4915 89
all 4916
imp 4917 89
= 1435 117
imp 4919 89
all 4920
imp 4921 89
= 1576 17
spec 4920 8 648
+ 225 18
= 4925 1
= 4925 13
= 1 132
+ 225 17
= 1 4929
refl 1537
law 4931
subst 4930 1537 117 648 4932
refl 117
law 4934
subst 4928 117 1537 4933 4935
+ 1 4452
+ 4929 5
= 1 4938
= 4938 1
+ 4452 1
+ 17 225
+ 4942 5
= 4943 1
+ 5 1376
spec 32 132 4774
+ 17 928
= 4947 25
spec 1587 1 1588
refl 1577
law 4950
subst 4948 133 1376 4949 4951
+ 4942 1
+ 17 1435
= 4953 4954
spec 1388 132 1389
spec 4955 1 4956
subst 4944 1577 4945 4952 4957
subst 4944 4945 4937 4946 4958
= 4938 13
spec 1587 5 1588
refl 1596
law 4962
subst 4960 1537 4452 4961 4963
subst 4940 4941 4937 4959 4964
subst 4939 1596 4937 4965 4963
+ 132 13
+ 225 4826
= 4968 1
+ 5 4929
= 4970 8
refl 4816
law 4972
subst 4971 1537 4452 4961 4973
all 4791
spec 34 132 648
spec 4975 1 4976
spec 1437 5 4977
subst 4969 4816 4937 4974 4978
= 4925 1435
refl 1576
law 4981
subst 4980 8 13 4258 4982
subst 4926 4967 4937 4979 4983
subst 4926 4937 1596 4966 4984
subst 4927 1537 117 4936 4985
subst 4926 118 17 4439 4986
mp 4923 4924 4987
intro 4988
mp 4922 648 4989
intro 4990
gen 4991
mp 121 648 4992
intro 4993
dne 4994
mp 4918 648 4995
intro 4996
gen 4997
mp 121 648 4998
intro 4999
dne 5000
intro 5001
intro 5002
gen 5003
gen 5004
gen 5005
mp 131 4914 5006
intro 5007
= 1452 1
spec 111 0 648
= 1173 1
subst 5011 5 1 648 1457
mp 5009 5010 5012
intro 5013
intro 5014
gen 5015
gen 5016
mp 116 5008 5017
intro 5018
= 4003 181
spec 105 51 648
= 1 6
subst 5022 181 413 4022 4218
subst 4007 413 181 5023 4005
mp 5020 5021 5024
intro 5025
gen 5026
mp 108 5019 5027
intro 5028
spec 100 1 648
spec 3 1 648
mp 3 5030 5031
intro 5032
gen 5033
mp 103 5029 5034
intro 5035
= 4008 1
spec 95 0 648
mp 5037 5038 4012
intro 5039
gen 5040
mp 98 5036 5041
intro 5042
spec 90 51 648
mp 53 5044 1655
intro 5045
gen 5046
mp 93 5043 5047
intro 5048
* 69 181
* 5 181
* 17 5051
= 5050 5052
imp 84 5053
all 5054
* 59 0
* 1 0
* 5 5057
= 5056 5058
ind 84
* 69 0
= 5061 1
= 0 1
* 5 0
* 17 0
= 5065 70
= 1 5064
mul0 1
law 5068
refl 5057
law 5070
subst 5067 5057 0 5069 5071
refl 5064
law 5073
subst 5066 0 5057 5072 5074
= 1 5065
mul0 5
law 5077
subst 5076 5064 0 5078 5074
subst 5063 5064 5058 5075 5079
mul0 59
law 5081
subst 5062 0 5058 5080 5082
mp 5059 5060 5083
* 1735 6
= 5085 1
+ 82 69
* 1735 5
+ 5088 1735
= 5089 1
+ 83 69
* 117 69
+ 5092 1735
= 5093 1
+ 59 5
* 17 5095
+ 69 17
* 117 5097
= 5098 554
* 17 6
= 1 5100
mulS 5 1
law 5102
refl 5051
law 5104
subst 5101 5051 5095 5103 5105
refl 5096
law 5107
subst 5099 5095 5051 5106 5108
= 1 5098
+ 69 1
* 117 5111
+ 5092 554
= 5112 5113
* 132 8
+ 1747 725
= 5115 5116
all 5117
spec 74 17 648
spec 5118 59 5119
spec 5114 5 5120
subst 5110 5096 5091 5121 5108
subst 5094 5096 5052 5109 5122
+ 1 1735
= 5089 5124
refl 5087
law 5126
subst 5125 82 83 648 5127
subst 5090 5091 5052 5123 5128
mulS 69 1
law 5130
subst 5086 5087 5052 5129 5131
intro 5132
gen 5133
mp 5055 5084 5134
gen 5135
gen 5136
mp 87 5049 5137
intro 5138
+ 117 17
* 5140 5
= 5141 1
* 1 18
* 5 5140
= 5144 1
+ 1486 64
+ 1513 1743
= 5147 1
+ 70 64
+ 153 1743
+ 153 1
= 5150 5151
spec 66 1 648
spec 65 5 5153
refl 5149
law 5155
subst 5152 64 59 5154 5156
+ 1 1743
= 5147 5158
spec 65 17 5153
refl 5146
law 5161
subst 5159 1486 70 5160 5162
subst 5148 5149 77 5157 5163
spec 1646 5 1648
subst 5145 5146 77 5164 5165
* 5140 1
* 1 5140
= 5167 5168
spec 66 18 648
spec 5169 1 5170
subst 5142 5143 77 5166 5171
gen 5172
gen 5173
gen 5174
mp 81 5139 5175
intro 5176
* 17 4229
* 17 181
+ 69 5179
= 5178 5180
imp 72 5181
all 5182
* 5 4008
+ 59 5064
= 5184 5185
ind 72
* 17 1452
= 5188 1
= 69 1
+ 59 0
+ 69 0
= 5192 5111
refl 5191
law 5194
subst 5193 0 5064 5079 5195
= 1 5192
add0 59
law 5198
subst 5197 5191 59 5199 5195
subst 5190 5191 5185 5196 5200
= 5188 70
refl 5184
law 5203
subst 5202 4008 1 4012 5204
subst 5189 59 5185 5201 5205
mp 5186 5187 5206
* 117 4243
= 5208 1
* 17 9
s 18
* 117 5211
= 5212 1
+ 68 17
* 117 18
+ 5215 117
= 5216 1
+ 71 17
+ 1735 153
+ 5219 117
= 5220 1
+ 70 17
+ 69 5222
+ 153 117
+ 1735 5224
+ 1735 1
= 5225 5226
* 117 6
= 1 5228
mulS 17 1
law 5230
refl 5179
law 5232
subst 5229 5179 5222 5231 5233
refl 5223
law 5235
subst 5227 5222 5179 5234 5236
+ 5219 1
+ 1735 5151
= 5238 5239
* 132 117
+ 5241 5
+ 5242 1
+ 5241 8
= 5243 5244
all 5245
spec 23 69 648
spec 5246 70 5247
spec 5240 17 5248
subst 5221 5223 5180 5237 5249
= 5216 3372
refl 5214
law 5252
subst 5251 68 71 648 5253
subst 5217 5218 5180 5250 5254
mulS 17 8
law 5256
subst 5213 5214 5180 5255 5257
= 5208 554
addS 5 1
law 5260
refl 5178
law 5262
subst 5259 4229 9 5261 5263
subst 5209 5210 5180 5258 5264
intro 5265
gen 5266
mp 5183 5207 5267
gen 5268
gen 5269
mp 75 5177 5270
intro 5271
= 5051 2696
imp 65 5273
all 5274
= 5057 48
ind 65
= 5064 1
* 0 5
= 1 5279
spec 49 1 648
refl 48
law 5282
subst 5280 48 0 5281 5283
subst 5278 0 48 5284 5069
mp 5276 5277 5285
= 5100 1
= 5097 1
+ 64 5
* 6 17
= 1 5290
spec 62 1 648
spec 61 5 5292
refl 2696
law 5294
subst 5291 2696 5289 5293 5295
= 5097 42
refl 5095
law 5298
subst 5297 59 64 648 5299
subst 5288 5289 2696 5296 5300
subst 5287 5095 2696 5301 5103
intro 5302
gen 5303
mp 5275 5286 5304
gen 5305
mp 67 5272 5306
intro 5307
* 6 181
+ 5051 181
= 5309 5310
imp 61 5311
all 5312
+ 5057 0
= 2855 5314
ind 61
= 2859 1
+ 5064 0
= 1 5318
add0 5057
law 5320
refl 5314
law 5322
subst 5319 5314 5057 5321 5323
subst 5063 5057 5314 5324 5072
subst 5317 0 5314 5325 2863
mp 5315 5316 5326
* 164 6
= 5328 1
+ 362 164
= 5330 1
+ 60 6
+ 69 5
+ 5333 164
= 5334 1
+ 60 5
s 5336
+ 5333 17
s 5338
= 5339 1
+ 5095 1
s 5341
+ 5097 5
s 5343
= 5344 1
+ 5095 181
+ 5097 6
= 5347 4231
refl 5346
law 5349
subst 5348 5095 5051 5106 5350
= 1 5347
addS 5095 1
law 5353
subst 5352 5346 5342 5354 5350
subst 5345 5346 5310 5351 5355
= 5339 181
+ 5333 1
+ 5111 5
= 5358 5359
+ 1735 5
+ 5361 1
+ 5226 5
= 5362 5363
all 5364
spec 29 59 648
spec 5365 1 5366
spec 5360 5 5367
refl 5337
law 5369
subst 5357 5336 5341 5368 5370
subst 5340 5342 5310 5356 5371
addS 60 5
law 5373
subst 5335 5337 5310 5372 5374
= 5330 4235
subst 5376 58 60 648 3004
subst 5331 5332 5310 5375 5377
mulS 6 1
law 5379
subst 5329 3002 5310 5378 5380
intro 5381
gen 5382
mp 5313 5327 5383
gen 5384
mp 63 5308 5385
intro 5386
* 51 181
= 5388 181
imp 56 5389
all 5390
* 51 0
= 5392 0
ind 56
mul0 51
law 5395
mp 5393 5394 5396
* 51 6
= 5398 1
+ 55 51
+ 343 51
= 5401 1
+ 55 0
s 5403
+ 343 0
s 5405
= 5406 1
s 55
= 344 181
refl 5408
law 5410
subst 5409 55 1 648 5411
= 5406 181
add0 55
law 5414
refl 5404
law 5416
subst 5413 5403 55 5415 5417
subst 5407 5408 181 5412 5418
addS 55 0
law 5420
subst 5402 5404 181 5419 5421
mulS 51 1
law 5423
subst 5399 5400 181 5422 5424
intro 5425
gen 5426
mp 5391 5397 5427
mp 57 5387 5428
intro 5429
= 1637 1
+ 5057 1
+ 5064 5
= 5433 1
= 5433 13
refl 5432
law 5436
subst 5435 5057 0 5069 5437
subst 5434 2 1 5031 5438
mulS 1 0
law 5440
subst 5431 5432 1 5439 5441
gen 5442
mp 54 5430 5443
intro 5444
* 0 181
= 5446 0
imp 49 5447
all 5448
* 0 0
= 5450 0
ind 49
mul0 0
law 5453
mp 5451 5452 5454
* 0 6
= 5456 1
+ 48 0
+ 5279 0
= 5459 1
add0 48
law 5461
subst 5460 48 0 648 5462
mulS 0 1
law 5464
subst 5457 5458 0 5463 5465
intro 5466
gen 5467
mp 5449 5455 5468
mp 50 5445 5469
intro 5470
= 118 25
imp 5472 2018
= 133 8
= 132 5
imp 5474 5475
all 5476
spec 40 17 648
spec 5477 5 5478
spec 5473 1 5479
= 140 1
= 1351 1
spec 14 5 4004
subst 5482 13 8 5483 648
subst 5481 42 8 5484 4353
mp 36 5480 5485
intro 5486
gen 5487
gen 5488
gen 5489
mp 47 5471 5490
intro 5491
+ 17 181
= 5493 4229
imp 5494 37
imp 38 5495
all 5496
= 1452 4008
imp 5498 109
ind 38
subst 5011 4008 1 4012 648
subst 1030 1452 1 5501 4250
intro 5502
mp 5499 5500 5503
= 4311 9
inj 25 8
law 5506
= 1347 1
subst 5508 4229 9 5261 648
= 1 1347
addS 17 1
law 5511
refl 5493
law 5513
subst 5510 5493 4311 5512 5514
subst 4313 5493 9 5509 5515
mp 5505 5507 5516
mp 36 648 5517
intro 5518
intro 5519
gen 5520
mp 5497 5504 5521
gen 5522
gen 5523
mp 41 5492 5524
intro 5525
+ 117 18
= 5527 1
+ 5140 5
= 5529 1
+ 4826 1
+ 17 117
+ 5532 1
+ 17 118
= 5533 5534
spec 1388 17 1389
spec 5535 1 5536
= 5529 13
spec 4323 5 4324
refl 19
law 5540
subst 5538 18 4826 5539 5541
subst 5530 5531 31 5537 5542
= 1 5529
+ 5140 1
+ 117 25
= 5545 5546
spec 1598 5 1599
spec 5547 1 5548
subst 5544 19 20 5549 5541
subst 5528 19 31 5543 5550
gen 5551
gen 5552
gen 5553
mp 35 5526 5554
intro 5555
+ 17 13
+ 140 17
= 1 5558
spec 1598 1 1599
spec 1387 5 5560
refl 26
law 5562
subst 5559 26 5557 5561 5563
= 5527 118
refl 20
law 5566
subst 5565 8 13 4258 5567
subst 5528 5557 26 5564 5568
subst 5530 20 26 5569 5549
gen 5570
gen 5571
gen 5572
mp 30 5556 5573
intro 5574
+ 18 181
+ 17 4229
= 5576 5577
imp 21 5578
all 5579
+ 8 0
+ 5 4008
= 5581 5582
ind 21
+ 18 0
= 5585 1
= 18 25
= 1 1452
refl 4008
law 5589
subst 5588 4008 1 4012 5590
refl 8
law 5592
subst 5587 1 4008 5591 5593
add0 8
law 5595
subst 5586 8 5582 5594 5596
mp 5583 5584 5597
+ 5140 6
= 5599 1
s 19
s 5529
= 5602 1
s 20
s 5527
= 5605 1
+ 17 9
+ 117 5211
= 5608 118
= 1 4243
subst 5610 4229 9 5261 4280
refl 5607
law 5612
subst 5609 9 4229 5611 5613
= 1 5608
addS 17 8
law 5616
subst 5615 5607 5604 5617 5613
subst 5606 5607 5577 5614 5618
= 5602 181
refl 5601
law 5621
subst 5620 19 20 648 5622
subst 5603 5604 5577 5619 5623
addS 18 1
law 5625
subst 5600 5601 5577 5624 5626
intro 5627
gen 5628
mp 5580 5598 5629
gen 5630
gen 5631
mp 24 5575 5632
intro 5633
+ 181 5
= 4229 5635
imp 14 5636
all 5637
= 4008 2
ind 14
+ 0 5
= 1 5641
refl 2
law 5643
subst 5642 2 1 5031 5644
subst 5009 1 2 5645 4012
mp 5639 5640 5646
= 5211 1
s 13
+ 6 17
= 1 5650
spec 11 1 648
spec 10 5 5652
refl 5635
law 5654
subst 5651 5635 5649 5653 5655
= 5211 181
refl 9
law 5658
subst 5657 8 13 648 5659
subst 5648 5649 5635 5656 5660
subst 4244 9 5635 5661 5261
intro 5662
gen 5663
mp 5638 5647 5664
gen 5665
mp 16 5634 5666
intro 5667
+ 6 181
s 4229
= 5669 5670
imp 10 5671
all 5672
+ 181 0
= 5674 4009
ind 10
+ 6 0
= 5677 1
subst 4193 1 4008 5591 4218
add0 181
law 5680
subst 5678 181 4009 5679 5681
mp 5675 5676 5682
+ 164 6
= 5684 1
s 7
s 4245
= 5687 1
s 9
s 5211
= 5690 181
refl 5689
law 5692
subst 5691 9 4229 5611 5693
= 5687 181
refl 5686
law 5696
subst 5695 7 9 648 5697
subst 5688 5689 5670 5694 5698
addS 6 1
law 5700
subst 5685 5686 5670 5699 5701
intro 5702
gen 5703
mp 5673 5683 5704
gen 5705
mp 12 5668 5706
intro 5707
+ 0 181
= 5709 181
imp 3 5710
all 5711
+ 0 0
= 5713 0
ind 3
add0 0
law 5716
mp 5714 5715 5717
+ 0 6
= 5719 1
s 2
s 5641
= 5722 181
refl 5721
law 5724
subst 5723 2 1 648 5725
addS 0 1
law 5727
subst 5720 5721 181 5726 5728
intro 5729
gen 5730
mp 5712 5718 5731
mp 4 5708 5732"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3))))))))) :=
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
