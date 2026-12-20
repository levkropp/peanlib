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
v n6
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
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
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
= 3 1
imp 101 102
all 103
+ 5 3
= 105 1
imp 106 9
all 107
imp 108 9
imp 104 109
imp 109 104
imp 111 9
imp 110 112
imp 113 9
all 114"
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
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
imp 191 89
imp 228 209
all 229
all 230
s 51
+ 232 1
* 51 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
= 174 0
imp 249 89
all 250
imp 251 89
* 173 117
s 253
= 7 254
imp 255 89
all 256
imp 257 89
* 1 254
+ 259 5
= 132 260
imp 261 89
all 262
imp 263 89
imp 264 89
imp 258 265
imp 266 89
* 173 5
s 268
+ 269 1
s 173
* 271 117
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 132 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 267 286
imp 252 287
all 288
all 289
imp 248 89
imp 290 291
imp 292 89
imp 293 89
imp 248 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
+ 51 1
= 303 6
imp 304 89
all 305
imp 306 89
all 307
= 303 17
imp 309 89
all 310
imp 311 89
= 303 5
imp 313 89
all 314
imp 315 89
= 303 69
imp 317 89
all 318
imp 319 89
imp 316 320
imp 312 321
all 322
all 323
* 117 1
= 325 17
imp 326 89
all 327
imp 328 89
= 325 69
imp 330 89
all 331
imp 332 89
imp 329 333
all 334
all 335
all 336
imp 178 113
all 338
all 339
= 25 69
imp 341 89
all 342
imp 343 89
imp 316 344
all 345
all 346
= 8 117
imp 348 89
all 349
imp 350 89
= 59 17
imp 352 89
all 353
imp 354 89
imp 351 355
imp 316 356
all 357
imp 126 89
imp 358 359
imp 360 89
imp 361 89
imp 316 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
s 117
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
* 254 1
+ 389 5
= 390 132
imp 391 89
all 392
imp 393 89
imp 394 89
imp 258 395
imp 396 89
imp 397 267
all 398
all 399
all 400
all 401
imp 267 89
all 403
imp 404 89
all 405
all 406
all 407
imp 316 202
all 409
* 5 5
* 5 411
s 412
= 58 413
imp 414 89
all 415
imp 416 89
imp 316 417
all 418
* 117 17
* 420 59
* 153 70
= 421 422
all 423
all 424
all 425
all 426
= 303 132
imp 428 89
all 429
imp 430 89
= 8 132
imp 432 89
all 433
imp 434 89
v n5
= 59 436
imp 437 89
all 438
imp 439 89
imp 435 440
imp 316 441
all 442
= 25 117
imp 444 89
all 445
imp 446 89
* 173 436
s 448
* 449 5
* 370 436
s 451
* 452 1
s 453
= 450 454
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 224 461
imp 447 462
imp 443 463
imp 431 464
all 465
all 466
all 467
all 468
s 70
* 5 470
+ 471 1
* 17 472
s 473
s 69
* 475 470
= 474 476
all 477
all 478
all 479
= 59 117
imp 481 89
all 482
imp 483 89
imp 209 484
imp 316 485
all 486
= 7 117
imp 488 89
all 489
imp 490 89
* 6 132
s 492
* 493 1
* 370 132
s 495
* 496 17
s 497
= 494 498
imp 499 89
all 500
imp 501 89
imp 491 502
all 503
imp 504 89
all 505
imp 506 89
imp 487 507
imp 312 508
all 509
all 510
s 375
+ 420 5
* 512 513
+ 17 514
* 1 513
+ 516 17
* 517 370
+ 518 5
= 515 519
all 520
all 521
all 522
all 523
= 174 496
imp 525 89
all 526
imp 527 89
* 1 496
+ 529 17
= 436 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 528 535
imp 536 89
* 496 1
= 538 5
imp 539 89
all 540
imp 541 89
+ 436 5
= 543 530
imp 544 89
all 545
imp 546 89
imp 547 89
imp 528 548
imp 549 89
imp 542 550
imp 537 551
all 552
all 553
all 554
all 555
all 556
= 303 117
imp 558 89
all 559
imp 560 89
= 59 132
imp 562 89
all 563
imp 564 89
imp 351 565
imp 316 566
all 567
= 5 530
imp 569 89
all 570
imp 571 89
imp 572 89
imp 528 573
imp 574 89
= 174 436
imp 576 89
all 577
imp 578 89
v n6
* 173 580
s 581
= 7 582
imp 583 89
all 584
imp 585 89
v n7
* 1 582
+ 588 5
= 587 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 586 594
imp 595 89
= 117 589
imp 597 89
all 598
imp 599 89
imp 600 89
imp 586 601
imp 602 89
imp 596 603
imp 579 604
all 605
all 606
imp 607 89
imp 575 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 351 613
imp 568 614
imp 561 615
all 616
all 617
all 618
all 619
imp 267 435
all 621
all 622
all 623
all 624
s 132
+ 626 1
s 436
= 627 628
imp 629 89
all 630
imp 631 89
* 626 5
+ 633 117
= 634 436
* 626 1
+ 636 17
= 637 436
imp 638 209
imp 635 639
imp 632 640
all 641
all 642
all 643
all 644
all 645
all 646
= 174 370
imp 648 89
all 649
imp 650 89
+ 375 17
= 652 132
imp 653 89
all 654
imp 655 89
imp 656 89
imp 651 657
imp 658 89
= 376 132
imp 660 89
all 661
imp 662 89
imp 663 89
imp 374 664
imp 665 89
imp 666 109
imp 659 667
all 668
all 669
all 670
all 671
imp 267 397
all 673
all 674
all 675
all 676
= 7 496
imp 678 89
all 679
imp 680 89
+ 529 5
= 436 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
imp 689 109
imp 537 690
all 691
all 692
all 693
all 694
all 695
= 133 5
imp 697 89
all 698
imp 699 89
* 173 132
s 701
= 7 702
imp 703 89
all 704
imp 705 89
* 1 702
+ 707 5
= 117 708
imp 709 89
all 710
imp 711 89
imp 712 89
imp 706 713
imp 714 89
imp 596 715
imp 579 716
all 717
all 718
imp 719 89
all 720
imp 721 89
imp 700 722
imp 358 723
imp 316 724
all 725
all 726
all 727
all 728
+ 370 1
s 633
= 730 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 117
= 17 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 174 580
imp 745 89
all 746
imp 747 89
* 173 587
s 749
= 7 750
imp 751 89
all 752
imp 753 89
v n8
* 1 750
+ 756 5
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
imp 764 267
imp 748 765
all 766
all 767
imp 768 89
imp 744 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
all 779
all 780
* 173 755
s 782
= 7 783
imp 784 89
all 785
imp 786 89
v n9
* 1 783
+ 789 5
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
imp 797 596
imp 579 798
all 799
all 800
= 174 117
imp 802 89
all 803
imp 804 89
= 436 708
imp 806 89
all 807
imp 808 89
imp 809 89
imp 706 810
imp 811 89
imp 812 596
imp 805 813
imp 801 814
all 815
all 816
all 817
all 818
all 819
all 820
all 821
imp 748 287
all 823
all 824
imp 744 89
imp 825 826
imp 827 89
imp 828 89
imp 248 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
s 580
= 174 838
imp 839 89
all 840
imp 841 89
imp 842 287
all 843
all 844
* 626 117
s 846
+ 847 1
s 626
* 849 5
s 850
= 848 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 846
= 17 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 89
imp 845 865
imp 866 89
imp 867 89
imp 248 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 837 876
all 877
all 878
imp 837 89
all 880
imp 881 89
all 882
= 627 117
imp 884 89
all 885
imp 886 89
s 151
+ 888 1
= 889 153
imp 890 89
all 891
imp 892 89
imp 113 893
imp 312 894
imp 887 895
all 896
all 897
all 898
all 899
= 730 235
imp 901 89
all 902
imp 903 89
+ 240 117
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 89
imp 290 913
imp 914 89
imp 915 89
imp 248 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
= 1 51
imp 924 925
all 926
= 730 851
imp 928 89
all 929
imp 930 89
+ 856 117
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 845 940
imp 941 89
imp 942 89
imp 248 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 174 587
imp 952 89
all 953
imp 954 89
imp 955 287
all 956
all 957
* 628 5
s 959
= 730 960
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
imp 958 974
imp 975 89
imp 976 89
imp 248 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
* 173 1
= 5 986
imp 987 89
imp 985 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 951 993
all 994
all 995
imp 837 316
all 997
all 998
= 70 5
imp 1000 89
all 1001
imp 1002 89
imp 197 113
imp 1003 1004
all 1005
all 1006
imp 109 1003
all 1008
all 1009
= 627 960
imp 1011 89
all 1012
imp 1013 89
+ 965 132
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1022 89
imp 958 1023
imp 1024 89
imp 1025 89
imp 248 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 985 109
imp 1034 1035
all 1036
all 1037
all 1038
+ 755 580
= 174 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 287
all 1045
all 1046
+ 580 132
s 1048
* 1049 5
s 1050
= 730 1051
imp 1052 89
all 1053
imp 1054 89
* 1 1051
+ 1056 117
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1055 1062
imp 1063 89
imp 1064 89
imp 1047 1065
imp 1066 89
imp 1067 89
imp 248 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 325 5
imp 1077 89
all 1078
imp 1079 89
imp 1076 1080
all 1081
all 1082
imp 837 1083
all 1084
all 1085
= 174 755
imp 1087 89
all 1088
imp 1089 89
imp 1090 287
all 1091
all 1092
* 838 5
s 1094
= 627 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 132
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 1093 1109
imp 1110 89
imp 1111 89
imp 248 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 985 1003
imp 1120 1121
all 1122
all 1123
imp 113 1124
all 1125
all 1126
imp 985 113
imp 1120 1128
all 1129
all 1130
imp 113 1131
all 1132
all 1133
= 730 1095
imp 1135 89
all 1136
imp 1137 89
+ 1100 117
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1093 1147
imp 1148 89
imp 1149 89
imp 248 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 191
imp 1034 1159
all 1160
all 1161
imp 224 1162
imp 316 1163
all 1164
all 1165
= 174 51
imp 1167 89
all 1168
imp 1169 89
imp 1170 287
all 1171
all 1172
* 232 5
s 1174
= 233 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 51
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 248 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
= 8 51
imp 1201 89
all 1202
imp 1203 89
imp 837 925
all 1205
imp 1204 1206
imp 1206 1204
hyp
= 233 5
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1214 1204
spec 230 51 1209
spec 1215 1 1216
spec 882 1 1209
= 51 1
imp 1219 89
imp 1213 1220
spec 194 51 1209
spec 1221 1 1222
imp 985 1213
imp 1200 1224
= 627 1175
imp 1226 89
all 1227
imp 1228 89
+ 1180 132
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1237 89
imp 1173 1238
imp 1239 89
imp 1240 89
imp 248 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 1159
all 1250
= 233 17
imp 1252 89
all 1253
imp 1254 89
= 303 51
imp 1256 89
all 1257
imp 1258 89
= 174 788
imp 1260 89
all 1261
imp 1262 89
imp 1263 287
all 1264
all 1265
s 587
* 1267 5
s 1268
= 730 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 117
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1266 1283
imp 1284 89
imp 1285 89
imp 248 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 191
imp 1034 1295
all 1296
all 1297
imp 491 1298
imp 316 1299
spec 1165 5 1209
spec 1300 51 1301
spec 307 0 1209
mp 1259 1302 1303
mp 1255 1304 1209
spec 1251 51 1305
spec 1225 1 1306
mp 1200 1307 1209
mp 837 1308 1209
mp 1213 1223 1309
= 1 5
imp 985 925
spec 1312 1 1209
mp 837 1313 1209
refl 1
law 1315
subst 1311 1 51 1314 1316
mp 1219 1310 1317
mp 89 1209 1318
intro 1319
gen 1320
mp 881 1218 1321
intro 1322
dne 1323
intro 1324
mp 1214 1217 1325
intro 1326
mp 1208 1209 1327
spec 219 1 1209
spec 218 51 1329
= 730 1175
imp 1331 89
all 1332
imp 1333 89
+ 1180 117
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1173 1343
imp 1344 89
imp 1345 89
imp 248 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 113
imp 1034 1355
imp 1120 1355
all 1357
= 25 51
imp 1359 89
all 1360
imp 1361 89
= 627 1269
imp 1363 89
all 1364
imp 1365 89
+ 1274 132
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1366 1372
imp 1373 89
imp 1374 89
imp 1266 1375
imp 1376 89
imp 1377 89
imp 248 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 1128
all 1387
all 1388
imp 126 1389
spec 1133 5 1209
spec 1390 51 1391
mp 1362 1392 1209
spec 1358 1 1393
spec 1356 51 1394
mp 837 1395 1209
mp 1200 1396 1209
mp 1204 1330 1397
imp 985 316
spec 998 5 1209
spec 1399 1 1400
mp 837 1401 1209
mp 316 1398 1402
intro 1403
gen 1404
intro 1405
mp 1207 1328 1406
intro 1407
gen 1408
intro 1409
* 51 51
spec 56 51 1209
* 51 117
s 1413
+ 1414 1
= 1415 1175
imp 1416 89
all 1417
imp 1418 89
+ 1180 1413
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 1173 1428
imp 1429 89
imp 1430 89
imp 248 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 924 1439
spec 878 0 1209
spec 1440 51 1441
mp 302 1442 1209
subst 1354 1411 51 1412 1443
mp 1200 1410 1444
intro 1445
* 370 17
+ 1447 1
= 1448 5
imp 1449 89
all 1450
imp 1451 89
= 174 1447
imp 1453 89
all 1454
imp 1455 89
= 730 846
imp 1457 89
all 1458
imp 1459 89
+ 846 1
= 1461 5
imp 1462 89
all 1463
imp 1464 89
= 730 5
imp 1466 89
all 1467
imp 1468 89
imp 1465 1469
imp 1460 1470
= 627 17
imp 1472 89
all 1473
imp 1474 89
= 627 5
imp 1476 89
all 1477
imp 1478 89
imp 113 1479
imp 1475 1480
all 1481
spec 130 6 1209
spec 1482 268 1483
spec 1471 1 1484
= 7 846
imp 1486 89
all 1487
imp 1488 89
spec 56 5 1209
= 25 17
imp 1491 89
all 1492
imp 1493 89
= 233 370
imp 1495 89
all 1496
imp 1497 89
= 233 626
imp 1499 89
all 1500
imp 1501 89
= 1415 633
imp 1503 89
all 1504
imp 1505 89
imp 126 1506
imp 561 1507
imp 1502 1508
= 233 628
imp 1510 89
all 1511
imp 1512 89
* 51 17
s 1514
+ 1515 1
= 1516 959
imp 1517 89
all 1518
imp 1519 89
imp 113 1520
imp 312 1521
imp 1513 1522
all 1523
= 233 117
imp 1525 89
all 1526
imp 1527 89
= 1516 153
imp 1529 89
all 1530
imp 1531 89
imp 113 1532
imp 312 1533
imp 1528 1534
all 1535
all 1536
spec 899 51 1209
spec 1537 173 1538
spec 1524 5 1539
spec 1509 5 1540
= 233 6
imp 1542 89
all 1543
imp 1544 89
imp 316 1545
spec 180 51 1209
spec 1546 17 1547
mp 561 1548 1209
mp 1498 1541 1549
imp 1158 316
spec 998 17 1209
spec 1551 5 1552
mp 1034 1553 1209
mp 312 1550 1554
spec 97 5 1209
mp 1494 1555 1556
subst 1489 234 5 1490 1557
mp 1456 1485 1558
= 174 1267
imp 1560 89
all 1561
imp 1562 89
imp 1563 287
all 1564
all 1565
* 628 132
s 1567
+ 1568 1
s 628
* 1570 5
s 1571
= 1569 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 1567
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1566 1586
imp 1587 89
imp 1588 89
imp 248 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
s 755
= 174 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 287
all 1603
all 1604
* 838 436
s 1606
+ 1607 1
s 838
* 1609 5
s 1610
= 1608 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 1606
= 17 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
imp 1624 89
imp 1605 1625
imp 1626 89
imp 1627 89
imp 248 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1294 1465
imp 1636 1637
s 788
= 174 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 287
all 1644
all 1645
s 1267
* 1647 5
s 1648
= 627 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 132
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1646 1663
imp 1664 89
imp 1665 89
imp 248 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
v n10
= 174 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 287
all 1680
all 1681
* 1598 5
s 1683
= 730 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 117
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 89
imp 1682 1698
imp 1699 89
imp 1700 89
imp 248 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 113
imp 1674 1710
all 1711
= 730 132
imp 1713 89
all 1714
imp 1715 89
s 1675
= 174 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 287
all 1722
all 1723
s 1598
* 1725 5
s 1726
= 627 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 132
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
imp 1724 1741
imp 1742 89
imp 1743 89
imp 248 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 1128
all 1753
all 1754
imp 1479 1755
spec 1133 173 1209
spec 1756 117 1757
mp 1716 1758 1209
spec 1712 268 1759
spec 1638 1 1760
* 838 117
s 1762
+ 1763 1
= 1764 1611
imp 1765 89
all 1766
imp 1767 89
+ 1616 1762
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 89
imp 1605 1777
imp 1778 89
imp 1779 89
imp 248 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1158 1788
spec 878 17 1209
spec 1789 5 1790
mp 1034 1791 1209
mp 1597 1761 1792
mp 1158 1793 1209
mp 1452 1559 1794
intro 1795
intro 1796
gen 1797
gen 1798
intro 1799
intro 1800
gen 1801
gen 1802
mp 1166 1446 1803
intro 1804
imp 197 126
imp 1080 1806
spec 1006 5 1209
spec 1807 1 1808
+ 628 1
= 1810 1269
imp 1811 89
all 1812
imp 1813 89
+ 1274 436
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1266 1823
imp 1824 89
imp 1825 89
imp 248 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1158 1080
imp 1834 1835
= 627 1684
imp 1837 89
all 1838
imp 1839 89
+ 1689 132
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 89
imp 1682 1849
imp 1850 89
imp 1851 89
imp 248 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1294 1003
imp 1860 1861
all 1862
+ 436 1
= 1864 5
imp 1865 89
all 1866
imp 1867 89
v n11
= 174 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 287
all 1874
all 1875
* 1639 5
s 1877
= 627 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 132
= 17 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1891 89
imp 1876 1892
imp 1893 89
imp 1894 89
imp 248 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 1121
all 1904
all 1905
imp 1868 1906
spec 1126 117 1209
spec 1907 17 1908
mp 137 1909 1209
spec 1863 5 1910
spec 1836 1 1911
mp 1120 1912 1209
mp 985 1913 1209
mp 1003 1809 1914
= 0 1
imp 1916 89
imp 316 1917
spec 194 0 1209
spec 1918 1 1919
spec 1551 1 1552
mp 985 1921 1209
mp 316 1920 1922
subst 1311 1 0 1209 1316
mp 1916 1923 1924
intro 1925
mp 197 1915 1926
intro 1927
intro 1928
gen 1929
gen 1930
intro 1931
gen 1932
gen 1933
mp 1134 1805 1934
intro 1935
+ 788 436
= 174 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 287
all 1942
all 1943
+ 587 117
s 1945
* 1946 5
s 1947
= 627 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 132
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
imp 1961 89
imp 1944 1962
imp 1963 89
imp 1964 89
imp 248 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
+ 1675 580
= 174 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 287
all 1979
all 1980
+ 755 132
s 1982
* 1983 5
s 1984
= 730 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 117
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1998 89
imp 1981 1999
imp 2000 89
imp 2001 89
imp 248 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
* 132 1
= 2011 5
imp 2012 89
all 2013
imp 2014 89
imp 2010 2015
+ 1869 580
= 174 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 287
all 2022
all 2023
+ 788 132
s 2025
* 2026 5
s 2027
= 730 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 117
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2041 89
imp 2024 2042
imp 2043 89
imp 2044 89
imp 248 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
* 436 1
= 2054 5
imp 2055 89
all 2056
imp 2057 89
imp 2053 2058
all 2059
v n12
+ 2061 580
= 174 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 287
all 2067
all 2068
+ 1675 132
s 2070
* 2071 5
s 2072
= 730 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 117
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2069 2087
imp 2088 89
imp 2089 89
imp 248 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 1080
all 2099
all 2100
imp 1709 2101
spec 1085 132 1209
spec 2102 17 2103
mp 1834 2104 1209
spec 2060 1 2105
spec 2016 5 2106
imp 579 287
all 2108
all 2109
* 370 5
s 2111
= 1810 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 436
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
imp 2125 89
imp 2110 2126
imp 2127 89
imp 2128 89
imp 248 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 1 543
refl 133
law 2139
subst 2138 133 117 1209 2140
subst 2137 117 133 2141 1209
mp 1973 2107 2142
mp 329 1209 2143
intro 2144
gen 2145
mp 136 1209 2146
intro 2147
dne 2148
intro 2149
intro 2150
gen 2151
gen 2152
intro 2153
gen 2154
gen 2155
mp 1127 1936 2156
intro 2157
+ 755 838
= 174 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 287
all 2164
all 2165
+ 580 626
s 2167
* 2168 5
s 2169
= 730 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 117
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2166 2184
imp 2185 89
imp 2186 89
imp 248 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 1080
all 2196
imp 1082 2197
all 2198
+ 587 0
= 174 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 287
all 2205
all 2206
+ 436 0
s 2208
* 2209 5
s 2210
= 730 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 117
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 89
imp 2207 2225
imp 2226 89
imp 2227 89
imp 248 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 1003
all 2237
ind 1082
= 17 1
imp 2240 1080
spec 1009 5 1209
spec 2241 1 2242
= 1810 1095
imp 2244 89
all 2245
imp 2246 89
+ 1100 436
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 2255 89
imp 1093 2256
imp 2257 89
imp 2258 89
imp 248 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 1158 2240
imp 2267 2268
imp 1294 109
imp 1386 2270
all 2271
spec 1038 17 1209
spec 2272 5 2273
spec 2269 1 2274
mp 1034 2275 1209
= 627 2112
imp 2277 89
all 2278
imp 2279 89
+ 2117 132
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
imp 2288 89
imp 2110 2289
imp 2290 89
imp 2291 89
imp 248 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
+ 17 0
add0 17
law 2302
subst 2300 2301 17 2303 1209
mp 985 2276 2304
mp 109 2243 2305
intro 2306
gen 2307
mp 2238 2239 2308
+ 788 587
= 174 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 287
all 2315
all 2316
+ 587 436
s 2318
* 2319 5
s 2320
= 730 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 117
= 17 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
imp 2334 89
imp 2317 2335
imp 2336 89
imp 2337 89
imp 248 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
s 138
* 2347 1
= 5 2348
imp 2349 89
imp 2346 2350
imp 2351 89
imp 2352 89
all 2353
s 1040
= 174 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 287
all 2360
all 2361
s 1049
* 2363 5
s 2364
= 730 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 117
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
imp 2362 2379
imp 2380 89
imp 2381 89
imp 248 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
s 2310
= 174 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 287
all 2396
all 2397
s 2319
* 2399 5
s 2400
= 730 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 117
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2398 2415
imp 2416 89
imp 2417 89
imp 248 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
+ 1675 755
= 174 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 287
all 2432
all 2433
* 2355 5
s 2435
= 730 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 117
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2434 2450
imp 2451 89
imp 2452 89
imp 248 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
+ 436 117
s 2462
* 2463 1
= 5 2464
imp 2465 89
imp 2461 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2426 2471
spec 995 140 1209
spec 2472 1 2473
+ 117 6
s 140
+ 132 173
= 2477 1
+ 5 117
+ 51 2479
= 1 2347
= 2347 1
+ 2479 51
+ 17 132
+ 2484 51
= 2485 1
+ 51 117
+ 5 2487
+ 17 303
+ 51 25
= 2489 2490
+ 117 8
+ 5 118
= 2492 2493
all 2494
spec 34 5 1209
spec 2495 51 2496
spec 2491 117 2497
+ 117 51
+ 5 2499
+ 132 51
+ 17 2501
= 2502 25
+ 1 132
= 133 2504
spec 15 117 1209
spec 2505 51 2506
refl 2500
law 2508
subst 2503 2499 2487 2507 2509
+ 2484 1
+ 17 133
= 2511 2512
= 164 2492
all 2514
spec 23 5 1209
spec 2515 117 2516
spec 2513 51 2517
subst 2486 2500 2488 2510 2518
subst 2486 2488 2480 2498 2519
s 2479
= 1 2485
+ 2479 0
s 2523
+ 2484 0
s 2525
= 2526 198
add0 2479
law 2528
refl 2524
law 2530
subst 2527 2523 2479 2529 2531
addS 2479 0
law 2533
subst 2486 2524 2521 2532 2534
refl 2483
law 2536
subst 2522 2483 2521 2535 2537
= 2347 198
spec 2505 5 2506
refl 2476
law 2541
subst 2539 140 2479 2540 2542
subst 2482 2521 2483 2538 2543
subst 2482 2483 2480 2520 2544
subst 2481 2476 2480 2545 2542
+ 51 5
+ 117 2547
+ 51 17
+ 132 2549
= 2550 1
+ 51 140
+ 51 138
= 2553 303
refl 2552
law 2555
subst 2554 140 2479 2540 2556
+ 132 303
+ 51 133
= 2558 2559
+ 436 8
+ 5 1864
= 2561 2562
all 2563
spec 34 117 1209
spec 2564 51 2565
spec 2560 5 2566
subst 2551 2552 2480 2557 2567
= 2477 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1209
spec 2572 51 2573
+ 17 51
= 1 2575
= 2575 1
+ 5 0
s 2578
s 2301
= 2580 198
add0 5
law 2582
refl 2579
law 2584
subst 2581 2578 5 2583 2585
addS 5 0
law 2587
subst 2577 2579 6 2586 2588
refl 2571
law 2590
subst 2576 2571 6 2589 2591
subst 2570 2571 2547 2574 2592
refl 2475
law 2594
subst 2569 6 2547 2593 2595
subst 2478 2548 2480 2568 2596
subst 2478 2480 2476 2546 2597
subst 2300 2475 2476 2598 1209
mp 2390 2474 2599
= 2011 17
imp 2601 89
all 2602
imp 2603 89
= 1 17
refl 5
law 2606
subst 2605 5 2348 1209 2607
* 1 2347
* 5 2463
= 2610 1
* 1 17
* 1 132
+ 2612 2613
+ 1 2614
* 2463 5
= 1 2616
= 2616 1
+ 51 2484
* 2619 1
+ 117 436
+ 51 2621
* 2622 5
= 2623 1
* 2484 1
+ 55 2625
* 2621 5
+ 234 2627
= 2628 1
+ 1 2625
+ 5 2627
= 2631 8
= 2627 1
+ 70 2011
* 436 5
+ 153 2635
= 2636 1
+ 2612 2011
* 5 117
+ 2639 2635
+ 2639 1
= 2640 2641
* 1 436
= 2054 2643
spec 66 132 1209
spec 2644 1 2645
refl 2638
law 2647
subst 2642 2011 2613 2646 2648
+ 1 2635
= 2636 2650
* 1 117
= 325 2652
spec 66 17 1209
spec 2653 1 2654
refl 2634
law 2656
subst 2651 70 2612 2655 2657
subst 2637 2638 2614 2649 2658
* 2621 1
+ 325 2054
= 2660 2661
+ 132 5
* 2663 1
+ 2011 59
= 2664 2665
all 2666
spec 80 17 1209
spec 2667 132 2668
spec 2662 1 2669
subst 2633 2634 2614 2659 2670
refl 2630
law 2672
subst 2632 2625 2614 2671 2673
+ 1 2627
= 2628 2675
spec 56 1 1209
refl 2626
law 2678
subst 2676 55 1 2677 2679
subst 2629 2630 2615 2674 2680
* 2622 1
+ 55 2660
= 2682 2683
* 2547 1
+ 55 59
= 2685 2686
all 2687
spec 80 51 1209
spec 2688 2484 2689
spec 2684 1 2690
subst 2624 2626 2615 2681 2691
= 2616 64
= 2463 1
+ 2621 51
= 2695 1
+ 51 132
+ 17 2697
+ 117 303
+ 51 118
= 2699 2700
+ 132 8
+ 5 133
= 2702 2703
all 2704
spec 34 17 1209
spec 2705 51 2706
spec 2701 132 2707
+ 436 51
+ 117 2709
= 2710 118
+ 1 436
= 1864 2712
spec 15 132 1209
spec 2713 51 2714
refl 2502
law 2716
subst 2711 2501 2697 2715 2717
+ 2621 1
+ 117 1864
= 2719 2720
+ 2663 1
= 2722 2702
all 2723
spec 23 17 1209
spec 2724 132 2725
spec 2721 51 2726
subst 2696 2502 2698 2718 2727
subst 2696 2698 2619 2708 2728
s 2484
= 1 2695
+ 2621 0
s 2732
= 2733 198
add0 2484
law 2735
refl 2526
law 2737
subst 2734 2525 2484 2736 2738
addS 2484 0
law 2740
subst 2696 2526 2730 2739 2741
refl 2485
law 2743
subst 2731 2485 2730 2742 2744
= 2463 198
spec 2713 17 2714
refl 2347
law 2748
subst 2746 138 2484 2747 2749
subst 2694 2730 2485 2745 2750
subst 2694 2485 2619 2729 2751
refl 2348
law 2753
subst 2693 2347 2619 2752 2754
subst 2618 2620 2615 2692 2755
subst 2617 2348 2615 2756 2754
* 1 2619
* 5 2622
= 2759 1
* 1 2484
+ 52 2761
* 5 51
* 5 2621
+ 2763 2764
= 2765 1
+ 1 2761
+ 5 2764
= 2768 8
* 5 118
+ 2639 59
= 2770 2771
spec 74 1 1209
spec 73 17 2773
spec 2772 132 2774
refl 2767
law 2776
subst 2769 2761 2614 2775 2777
+ 1 2764
= 2765 2779
spec 53 1 1209
refl 2762
law 2782
subst 2780 52 1 2781 2783
subst 2766 2767 2615 2778 2784
* 5 303
+ 2763 59
= 2786 2787
spec 73 51 2773
spec 2788 2484 2789
subst 2760 2762 2615 2785 2790
= 2610 59
refl 2609
law 2793
subst 2792 2347 2619 2752 2794
subst 2611 2758 2615 2791 2795
subst 2611 2615 2348 2757 2796
= 2054 17
imp 2798 89
all 2799
imp 2800 89
= 2054 69
imp 2802 89
all 2803
imp 2804 89
imp 2801 2805
* 580 1
= 2807 17
imp 2808 89
all 2809
imp 2810 89
= 2807 69
imp 2812 89
all 2813
imp 2814 89
imp 2811 2815
all 2816
spec 336 117 1209
spec 2817 1 2818
spec 2806 2347 2819
imp 2461 2058
spec 2821 1 1209
mp 2346 2822 1209
mp 2015 2820 2823
subst 2058 2609 2348 2797 2824
subst 2058 2348 5 2608 2825
intro 2826
mp 2349 1209 1209
intro 2828
intro 2829
mp 2351 1209 2830
intro 2831
dne 2832
mp 2349 2827 2833
intro 2834
mp 2346 1209 1209
intro 2836
intro 2837
mp 2351 1209 2838
intro 2839
dne 2840
mp 2346 2835 2841
intro 2842
mp 2352 2843 1209
mp 2604 1209 2844
intro 2845
gen 2846
mp 2354 2600 2847
intro 2848
dne 2849
intro 2850
gen 2851
intro 2852
gen 2853
mp 2199 2309 2854
intro 2855
gen 2856
gen 2857
mp 1086 2158 2858
intro 2859
= 627 1572
imp 2861 89
all 2862
imp 2863 89
+ 1577 132
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 2872 89
imp 1566 2873
imp 2874 89
imp 2875 89
imp 248 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
= 730 1572
imp 2885 89
all 2886
imp 2887 89
+ 1577 117
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
imp 1566 2897
imp 2898 89
imp 2899 89
imp 248 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 109
imp 2884 2909
all 2910
all 2911
imp 1038 2912
all 2913
= 627 235
imp 2915 89
all 2916
imp 2917 89
+ 240 132
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 290 2927
imp 2928 89
imp 2929 89
imp 248 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 924 109
imp 2938 2939
all 2940
all 2941
ind 1038
spec 926 1 1209
mp 924 2944 1209
subst 1311 1 51 2945 1316
spec 926 5 1209
mp 2938 2947 1209
subst 2240 51 1 2946 2948
intro 2949
intro 2950
gen 2951
gen 2952
mp 2942 2943 2953
= 17 375
imp 2955 89
imp 1158 2956
imp 2957 89
imp 2958 89
all 2959
= 730 1611
imp 2961 89
all 2962
imp 2963 89
+ 1616 117
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 2972 89
imp 1605 2973
imp 2974 89
imp 2975 89
imp 248 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
= 5 636
imp 2985 89
imp 1294 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2984 2991
spec 995 17 1209
spec 2992 5 2993
mp 2884 2994 1209
= 17 636
imp 2996 89
imp 1294 2997
imp 2998 89
imp 2999 89
all 3000
= 627 1611
imp 3002 89
all 3003
imp 3004 89
+ 1616 132
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 3013 89
imp 1605 3014
imp 3015 89
imp 3016 89
imp 248 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
= 730 1649
imp 3026 89
all 3027
imp 3028 89
+ 1654 117
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 1646 3038
imp 3039 89
imp 3040 89
imp 248 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
* 628 1
= 5 3050
imp 3051 89
imp 1709 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3049 3057
spec 995 117 1209
spec 3058 5 3059
mp 3025 3060 1209
= 117 17
= 132 1
* 628 17
= 3064 1
= 1 117
mp 2996 1209 1209
intro 3067
intro 3068
mp 2998 1209 3069
intro 3070
dne 3071
refl 17
law 3073
subst 3066 17 636 3072 3074
= 3064 3050
= 1810 1684
imp 3077 89
all 3078
imp 3079 89
+ 1689 436
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 89
imp 1682 3089
imp 3090 89
imp 3091 89
imp 248 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 1709 2240
imp 3100 3101
= 730 1878
imp 3103 89
all 3104
imp 3105 89
+ 1883 117
= 17 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
imp 3114 89
imp 1876 3115
imp 3116 89
imp 3117 89
imp 248 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 109
imp 1903 3127
all 3128
spec 3129 5 1209
spec 3102 1 3130
= 117 633
imp 3132 89
imp 1386 3133
mp 1386 1209 1209
intro 3135
intro 3136
mp 3134 1209 3137
intro 3138
dne 3139
mp 1386 3131 3140
mp 1294 1209 1209
intro 3142
intro 3143
mp 2998 1209 3144
intro 3145
dne 3146
mp 1294 3141 3147
refl 633
law 3149
subst 3076 5 1 3148 3150
subst 3065 636 17 3075 3151
mp 3132 1209 1209
intro 3153
intro 3154
mp 3134 1209 3155
intro 3156
dne 3157
subst 3063 633 17 3152 3158
mp 3062 1209 3159
intro 3160
gen 3161
mp 3001 3061 3162
intro 3163
dne 3164
mp 37 1209 3165
intro 3166
gen 3167
mp 2960 2995 3168
intro 3169
dne 3170
intro 3171
intro 3172
gen 3173
gen 3174
intro 3175
gen 3176
mp 2914 2954 3177
mp 1039 2860 3178
intro 3179
spec 92 5 1209
subst 1080 5 1 1209 3181
intro 3182
gen 3183
gen 3184
mp 1010 3180 3185
intro 3186
+ 153 1
= 3188 17
imp 3189 89
all 3190
imp 3191 89
= 118 153
imp 3193 89
all 3194
imp 3195 89
= 133 151
imp 3197 89
all 3198
imp 3199 89
= 152 5
imp 3201 89
all 3202
imp 3203 89
imp 3204 700
imp 3200 3205
= 1864 17
imp 3207 89
all 3208
imp 3209 89
imp 113 1868
imp 3210 3211
all 3212
spec 130 17 1209
spec 3213 70 3214
spec 3206 5 3215
* 132 5
= 133 3217
imp 3218 89
all 3219
imp 3220 89
imp 316 3221
spec 346 17 1209
spec 3222 1 3223
imp 1917 316
imp 102 3225
spec 215 0 1209
spec 3226 1 3227
spec 102 1 1209
mp 102 3228 3229
refl 0
law 3231
subst 196 0 1 1209 3232
mp 196 1209 3233
intro 3234
mp 1917 3230 3235
mp 316 3224 3236
mp 3196 3216 3237
= 153 1
imp 3239 3204
spec 115 70 1209
spec 3240 5 3241
mp 1000 3242 1209
mp 3192 3238 3243
intro 3244
= 5 0
* 17 0
mul0 17
law 3248
= 153 325
refl 70
law 3251
subst 3250 1 0 1209 3252
subst 3239 3247 0 3249 3253
= 1 153
subst 3255 70 5 1209 3252
subst 2240 70 0 3254 3256
mp 3246 1209 3257
intro 3258
mp 197 3245 3259
mp 122 1209 3260
intro 3261
gen 3262
mp 1002 1209 3263
intro 3264
dne 3265
intro 3266
intro 3267
gen 3268
gen 3269
mp 1007 3187 3270
intro 3271
imp 951 316
all 3273
imp 998 3274
all 3275
imp 924 316
all 3277
ind 998
subst 316 51 1 2946 1303
intro 3280
gen 3281
mp 3278 3279 3282
= 5 375
imp 3284 89
imp 1158 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 2908 3290
spec 995 5 1209
spec 3291 1 3292
mp 951 3293 1209
subst 2605 5 986 1209 2607
= 303 370
imp 3296 89
all 3297
imp 3298 89
= 303 626
imp 3300 89
all 3301
imp 3302 89
= 303 633
imp 3304 89
all 3305
imp 3306 89
imp 316 3307
imp 3303 3308
spec 323 173 1209
spec 3309 1 3310
spec 307 17 1209
mp 3299 3311 3312
spec 1551 1 1209
mp 985 3314 1209
mp 316 3313 3315
subst 316 986 5 3295 3316
intro 3317
mp 987 1209 1209
intro 3319
intro 3320
mp 989 1209 3321
intro 3322
dne 3323
mp 987 3318 3324
intro 3325
mp 985 1209 1209
intro 3327
intro 3328
mp 989 1209 3329
intro 3330
dne 3331
mp 985 3326 3332
intro 3333
mp 990 3334 1209
mp 312 1209 3335
intro 3336
gen 3337
mp 992 3294 3338
intro 3339
dne 3340
intro 3341
gen 3342
intro 3343
gen 3344
mp 3276 3283 3345
mp 999 3272 3346
intro 3347
imp 2960 89
= 117 636
imp 3350 89
imp 1294 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
s 3064
= 7 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 5
= 117 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
all 3371
= 436 260
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 258 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
all 3382
spec 407 5 1209
spec 3383 1 3384
spec 405 117 3385
= 132 3050
imp 3387 89
imp 1709 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
spec 3391 1 1209
= 132 241
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 239 3399
imp 3400 89
= 580 260
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 258 3406
imp 3407 89
= 580 279
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 277 3413
imp 3414 89
imp 3408 3415
imp 1090 3416
all 3417
all 3418
= 174 1095
imp 3420 89
all 3421
imp 3422 89
+ 1100 17
= 132 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3423 3429
imp 3430 89
imp 3431 89
imp 3419 3432
imp 3433 89
imp 3434 89
imp 3401 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
spec 1292 17 1209
= 233 1515
imp 3442 89
all 3443
imp 3444 89
* 1 1515
+ 3446 51
= 117 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
* 271 132
s 3455
= 270 3456
imp 3457 89
all 3458
imp 3459 89
* 1 3456
+ 3461 268
= 436 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
imp 812 3469
imp 955 3470
all 3471
all 3472
imp 3473 3371
imp 3474 89
imp 3475 89
imp 3454 3476
imp 3477 89
spec 3438 5 1209
mp 3454 1209 1209
= 730 1598
imp 3481 89
all 3482
imp 3483 89
= 7 452
imp 3485 89
all 3486
imp 3487 89
* 1 452
+ 3489 5
= 580 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
+ 2112 1
s 370
* 3499 436
s 3500
= 3498 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 2111
= 580 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3497 3514
imp 3484 3515
* 271 580
s 3517
= 270 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 268
= 587 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
imp 596 3531
imp 1643 3532
all 3533
spec 3534 5 1209
spec 3516 1 3535
+ 587 1
= 3537 1267
imp 3538 89
all 3539
imp 3540 89
= 730 755
imp 3542 89
all 3543
imp 3544 89
+ 755 1
= 3546 5
imp 3547 89
all 3548
imp 3549 89
imp 3550 1469
imp 3545 3551
spec 1482 580 1483
spec 3552 838 3553
mp 955 3554 1209
spec 107 580 1209
mp 3541 3555 3556
mp 1563 3536 3557
mp 812 3558 1209
intro 3559
intro 3560
gen 3561
gen 3562
mp 3473 1209 3563
mp 3370 3564 1209
intro 3565
mp 3475 3480 3566
intro 3567
mp 3478 3479 3568
intro 3569
mp 3440 3441 3570
intro 3571
mp 1294 1209 3572
+ 960 1
* 1570 17
s 3575
= 3574 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 959
= 117 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
= 627 3576
imp 3590 89
all 3591
imp 3592 89
+ 3581 132
= 117 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
* 1609 117
s 3602
= 1810 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 436
= 132 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
= 7 3603
imp 3617 89
all 3618
imp 3619 89
+ 3608 5
= 132 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
imp 3628 3063
imp 3616 3629
* 1647 132
s 3631
= 174 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 17
= 436 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
= 7 3632
imp 3646 89
all 3647
imp 3648 89
+ 3637 5
= 436 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 109
imp 3645 3658
all 3659
= 174 452
imp 3661 89
all 3662
imp 3663 89
+ 3489 17
= 580 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3497 109
imp 3672 3673
all 3674
all 3675
= 587 530
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 528 3681
imp 3682 89
= 587 682
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 681 3688
imp 3689 89
imp 3690 109
imp 3683 3691
all 3692
all 3693
all 3694
spec 695 17 1209
spec 3695 5 3696
spec 3676 626 3697
spec 3660 117 3698
spec 3630 636 3699
mp 3601 3700 1209
= 1810 628
imp 3702 89
all 3703
imp 3704 89
+ 838 1
= 3706 838
imp 3707 89
all 3708
imp 3709 89
= 7 1763
imp 3711 89
all 3712
imp 3713 89
* 1 1763
+ 3715 5
= 132 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
+ 1095 1
= 3724 3603
imp 3725 89
all 3726
imp 3727 89
+ 3608 1094
= 132 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3728 3734
imp 3735 89
imp 3723 3736
imp 3710 3737
imp 1563 3470
all 3739
spec 3740 132 1209
spec 3738 1 3741
spec 97 626 1209
mp 3705 3742 3743
mp 3370 3744 1209
mp 3589 3701 3745
mp 3350 3573 3746
intro 3747
mp 3353 3394 3748
intro 3749
mp 3393 1209 3750
intro 3751
gen 3752
mp 3372 3386 3753
intro 3754
dne 3755
intro 3756
mp 939 1209 1209
intro 3758
intro 3759
mp 941 1209 3760
intro 3761
dne 3762
mp 939 3757 3763
intro 3764
mp 845 1209 1209
intro 3766
intro 3767
mp 941 1209 3768
intro 3769
dne 3770
mp 845 3765 3771
intro 3772
mp 942 1209 1209
intro 3774
intro 3775
mp 944 1209 3776
intro 3777
dne 3778
mp 942 3773 3779
intro 3780
mp 248 1209 1209
intro 3782
intro 3783
mp 944 1209 3784
intro 3785
dne 3786
mp 248 3781 3787
intro 3788
mp 945 3789 1209
mp 3356 1209 3790
intro 3791
gen 3792
mp 947 1209 3793
intro 3794
dne 3795
mp 3349 1209 3796
intro 3797
gen 3798
mp 950 1209 3799
intro 3800
dne 3801
intro 3802
gen 3803
gen 3804
mp 996 3348 3805
intro 3806
= 5 51
= 17 51
= 627 1515
imp 3810 89
all 3811
imp 3812 89
+ 3446 132
= 117 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3813 3819
imp 3820 89
= 7 1515
imp 3822 89
all 3823
imp 3824 89
+ 3446 5
= 117 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
= 117 1
imp 3833 3834
imp 3821 3835
= 174 1414
imp 3837 89
all 3838
imp 3839 89
* 1 1414
+ 3841 17
= 132 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
= 7 1414
imp 3850 89
all 3851
imp 3852 89
+ 3841 5
= 132 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 109
imp 3849 3862
all 3863
= 580 530
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 528 3869
imp 3870 89
= 580 682
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 681 3876
imp 3877 89
imp 3878 109
imp 3871 3879
all 3880
all 3881
all 3882
spec 695 5 1209
spec 3883 1 3884
spec 693 0 3885
spec 3864 17 3886
spec 3836 51 3887
mp 912 3888 1209
mp 248 3889 1209
intro 3890
mp 912 1209 1209
intro 3892
intro 3893
mp 914 1209 3894
intro 3895
dne 3896
mp 912 3891 3897
intro 3898
mp 290 1209 1209
intro 3900
intro 3901
mp 914 1209 3902
intro 3903
dne 3904
mp 290 3899 3905
intro 3906
mp 915 1209 1209
intro 3908
intro 3909
mp 917 1209 3910
intro 3911
dne 3912
mp 915 3907 3913
intro 3914
mp 917 1209 3784
intro 3916
dne 3917
mp 248 3915 3918
intro 3919
mp 918 3920 1209
mp 3809 1209 3921
intro 3922
gen 3923
mp 920 1209 3924
intro 3925
dne 3926
mp 3808 1209 3927
intro 3928
gen 3929
mp 923 1209 3930
intro 3931
dne 3932
intro 3933
gen 3934
mp 927 3807 3935
intro 3936
* 626 17
+ 3938 1
= 3939 153
imp 3940 89
all 3941
imp 3942 89
= 889 3938
imp 3944 89
all 3945
imp 3946 89
* 436 117
s 3948
+ 3949 1
* 628 117
= 3950 3951
imp 3952 89
all 3953
imp 3954 89
+ 3951 1
= 3956 5
imp 3957 89
all 3958
imp 3959 89
= 3950 5
imp 3961 89
all 3962
imp 3963 89
imp 3960 3964
imp 3955 3965
* 580 132
s 3967
+ 3968 1
= 3969 17
imp 3970 89
all 3971
imp 3972 89
= 3969 5
imp 3974 89
all 3975
imp 3976 89
imp 113 3977
imp 3973 3978
all 3979
s 153
spec 130 3981 1209
spec 3980 2111 3982
spec 3966 70 3983
+ 151 51
+ 3985 1
= 3986 3938
imp 3987 89
all 3988
imp 3989 89
= 889 3985
imp 3991 89
all 3992
imp 3993 89
+ 3948 51
= 3950 3995
imp 3996 89
all 3997
imp 3998 89
+ 3995 1
= 4000 5
imp 4001 89
all 4002
imp 4003 89
imp 4004 3964
imp 3999 4005
+ 153 51
spec 3980 4007 3982
spec 4006 2111 4008
= 3981 4007
= 888 1
imp 4011 3964
spec 115 3981 1209
spec 4012 4007 4013
+ 51 2639
= 1 3985
= 3985 1
+ 2639 51
* 17 132
+ 4019 1
+ 1 4019
= 4020 4021
spec 15 2639 1209
spec 4022 51 4023
+ 1 51
= 3985 4025
= 2011 2613
spec 66 117 1209
spec 4027 5 4028
refl 4007
law 4030
subst 4026 153 2639 4029 4031
subst 4017 4018 4015 4024 4032
subst 4016 4007 4015 4033 4031
s 2639
+ 4019 51
= 1 4036
= 4036 1
+ 2639 0
s 4039
+ 4019 0
s 4041
= 4042 198
add0 2639
law 4044
refl 4040
law 4046
subst 4043 4039 2639 4045 4047
addS 2639 0
law 4049
subst 4038 4040 4035 4048 4050
refl 4018
law 4052
subst 4037 4018 4035 4051 4053
= 888 198
refl 3981
law 4056
subst 4055 153 2639 4029 4057
subst 4011 4035 4018 4054 4058
subst 4011 4018 4015 4024 4059
subst 4011 4015 4007 4034 4060
mp 4010 4014 4061
mp 3994 4009 4062
+ 151 17
+ 4064 1
= 4065 3938
imp 4066 89
all 4067
imp 4068 89
= 3986 4064
imp 4070 89
all 4071
imp 4072 89
+ 3948 117
= 4000 4074
imp 4075 89
all 4076
imp 4077 89
+ 4074 1
= 4079 5
imp 4080 89
all 4081
imp 4082 89
imp 4083 4004
imp 4078 4084
+ 3967 51
+ 4086 1
= 4087 17
imp 4088 89
all 4089
imp 4090 89
= 4087 5
imp 4092 89
all 4093
imp 4094 89
imp 113 4095
imp 4091 4096
all 4097
+ 153 5
spec 130 4007 1209
spec 4098 4099 4100
spec 4085 2111 4101
= 152 151
imp 4103 89
all 4104
imp 4105 89
+ 3948 1
= 4107 3948
imp 4108 89
all 4109
imp 4110 89
+ 3948 5
= 4000 4112
imp 4113 89
all 4114
imp 4115 89
imp 316 4116
imp 4111 4117
+ 3967 1
= 4119 3967
imp 4120 89
all 4121
imp 4122 89
+ 3967 17
+ 4124 1
+ 3967 5
= 4125 4126
imp 4127 89
all 4128
imp 4129 89
imp 113 4130
imp 4123 4131
all 4132
* 587 436
+ 4134 1
= 4135 117
imp 4136 89
all 4137
imp 4138 89
+ 4134 17
+ 4140 1
= 4141 140
imp 4142 89
all 4143
imp 4144 89
imp 113 4145
imp 4139 4146
all 4147
all 4148
spec 149 153 1209
spec 4149 153 4150
spec 4133 51 4151
spec 4118 5 4152
spec 97 153 1209
mp 4106 4153 4154
mp 312 4155 1209
mp 4073 4102 4156
= 4099 2111
= 4064 1
imp 4159 4083
spec 115 4099 1209
spec 4160 2111 4161
+ 5 2639
= 1 3938
= 3938 1
* 2487 5
* 2697 17
= 4167 1
+ 234 153
+ 1514 151
= 4170 1
+ 5 153
+ 17 151
= 4173 25
refl 4172
law 4175
subst 4174 153 2639 4029 4176
+ 1 151
= 4170 4178
refl 4169
law 4180
subst 4179 234 5 1490 4181
subst 4171 4172 4163 4177 4182
* 2697 1
+ 55 2011
= 4184 4185
spec 2688 117 2689
spec 4186 5 4187
subst 4168 4169 4163 4183 4188
= 3938 2612
= 626 1
= 1 2501
= 2501 1
+ 117 0
s 4194
+ 132 0
s 4196
= 4197 198
add0 117
law 4199
refl 4195
law 4201
subst 4198 4194 117 4200 4202
addS 117 0
law 4204
subst 4193 4195 370 4203 4205
refl 2499
law 4207
subst 4192 2499 370 4206 4208
subst 4191 2499 2487 2507 4209
refl 2111
law 4211
subst 4190 370 2487 4210 4212
subst 4165 4166 4163 4189 4213
subst 4164 2111 4163 4214 4212
+ 2639 5
spec 4022 5 4023
= 4064 42
refl 4099
law 4219
subst 4218 153 2639 4029 4220
subst 4159 4216 4163 4217 4221
subst 4159 4163 2111 4215 4222
mp 4158 4162 4223
mp 4069 4157 4224
mp 3990 4063 4225
mp 3947 3984 4226
= 1810 132
imp 4228 89
all 4229
imp 4230 89
= 3956 3217
imp 4232 89
all 4233
imp 4234 89
imp 126 4235
imp 4231 4236
= 3706 436
imp 4238 89
all 4239
imp 4240 89
* 838 17
+ 4242 1
= 4243 2635
imp 4244 89
all 4245
imp 4246 89
imp 113 4247
imp 4241 4248
all 4249
+ 1267 1
= 4251 117
imp 4252 89
all 4253
imp 4254 89
* 1267 17
+ 4256 1
= 4257 153
imp 4258 89
all 4259
imp 4260 89
imp 113 4261
imp 4255 4262
all 4263
all 4264
spec 162 370 1209
spec 4265 17 4266
spec 4250 5 4267
spec 4237 1 4268
mp 887 4269 1209
mp 113 4270 1209
mp 3943 4227 4271
intro 4272
intro 4273
intro 4274
gen 4275
gen 4276
gen 4277
gen 4278
mp 900 3937 4279
intro 4280
imp 951 89
all 4282
imp 4283 89
imp 882 4284
all 4285
imp 924 89
all 4287
imp 4288 89
ind 882
spec 4287 51 1209
mp 302 4291 1209
intro 4292
mp 4289 4290 4293
imp 2908 89
all 4295
imp 4296 89
spec 4295 58 1209
s 3951
+ 4299 1
= 4300 1572
imp 4301 89
all 4302
imp 4303 89
+ 1577 3951
= 17 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 4312 89
imp 1566 4313
imp 4314 89
imp 4315 89
imp 248 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 985 4324
spec 878 5 1209
spec 4325 1 4326
mp 837 4327 1209
mp 876 4298 4328
intro 4329
mp 4297 1209 4330
intro 4331
gen 4332
mp 881 1209 4333
intro 4334
dne 4335
intro 4336
gen 4337
mp 4286 4294 4338
mp 883 4281 4339
intro 4340
= 7 449
imp 4342 89
all 4343
imp 4344 89
* 1 449
+ 4346 5
= 580 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 267
imp 1602 4355
all 4356
all 4357
imp 4358 89
imp 1624 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 596 267
imp 1643 4367
all 4368
all 4369
imp 4370 89
imp 3037 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 788 757
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 754 4384
imp 4385 89
imp 4386 267
imp 748 4387
all 4388
all 4389
imp 4390 89
imp 744 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
all 4399
all 4400
spec 780 5 1209
spec 4401 1 4402
spec 778 370 4403
spec 4379 1447 4404
* 1267 580
s 4406
+ 4407 1
= 4408 1649
imp 4409 89
all 4410
imp 4411 89
+ 1654 4406
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 1646 4421
imp 4422 89
imp 4423 89
imp 248 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
* 1598 587
s 4433
+ 4434 1
= 4435 1727
imp 4436 89
all 4437
imp 4438 89
+ 1732 4433
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 1724 4448
imp 4449 89
imp 4450 89
imp 248 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 117 241
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 239 4464
imp 4465 89
= 436 279
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 277 4471
imp 4472 89
imp 3379 4473
imp 1643 4474
all 4475
all 4476
= 117 4413
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4412 4482
imp 4483 89
imp 4484 89
imp 4477 4485
imp 4486 89
imp 4487 89
imp 4466 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
spec 4457 5 1209
spec 4491 1 1209
= 233 1414
imp 4496 89
all 4497
imp 4498 89
+ 3841 51
= 132 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4499 4505
imp 4506 89
= 303 838
imp 4508 89
all 4509
imp 4510 89
= 303 1267
imp 4512 89
all 4513
imp 4514 89
* 51 132
s 4516
= 7 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 5
= 436 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
imp 4530 3833
imp 4515 4531
spec 4357 0 1209
spec 4532 51 4533
spec 307 436 1209
mp 4511 4534 4535
mp 4507 4536 1209
mp 248 1209 4537
= 5 587
imp 4539 89
* 271 436
s 4541
= 270 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 268
= 580 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
+ 271 1
= 4556 1598
imp 4557 89
all 4558
imp 4559 89
+ 3499 1
= 4561 1639
imp 4562 89
all 4563
imp 4564 89
* 3499 580
s 4566
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 5
= 587 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
* 3499 132
s 4581
= 7 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 5
= 436 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4580 4595
imp 4565 4596
imp 764 4354
imp 1721 4598
all 4599
spec 4600 6 1209
spec 4597 58 4601
= 4561 6
imp 4603 89
all 4604
imp 4605 89
imp 1469 4606
spec 180 6 1209
spec 4607 587 4608
mp 1090 4609 1209
mp 4560 4602 4610
= 730 788
imp 4612 89
all 4613
imp 4614 89
* 370 580
s 4616
= 7 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 5
= 587 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
= 3498 4567
imp 4631 89
all 4632
imp 4633 89
+ 4572 2111
= 587 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4630 4642
imp 4615 4643
* 271 587
s 4645
= 270 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 268
= 755 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 764 4659
imp 1679 4660
all 4661
spec 4662 5 1209
spec 4644 1 4663
mp 1090 4664 1209
all 4600
s 1869
= 174 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 798
all 4672
all 4673
= 730 1639
imp 4675 89
all 4676
imp 4677 89
imp 689 4630
imp 4678 4679
imp 4674 4680
s 2061
= 174 4682
imp 4683 89
all 4684
imp 4685 89
* 173 788
s 4687
= 7 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 5
= 1675 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
imp 4701 764
imp 4686 4702
all 4703
all 4704
imp 4354 764
imp 1721 4706
imp 4705 4707
all 4708
* 173 1675
s 4710
= 7 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 5
= 1869 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 797
imp 579 4725
all 4726
all 4727
imp 596 797
imp 805 4729
imp 4728 4730
all 4731
all 4732
* 173 1869
s 4734
= 7 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 5
= 2061 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
= 1675 589
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 586 4753
imp 4754 89
imp 4748 4755
imp 579 4756
all 4757
all 4758
= 755 708
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 706 4764
imp 4765 89
imp 4766 4701
imp 805 4767
imp 4759 4768
all 4769
all 4770
all 4771
* 173 2061
s 4773
= 7 4774
imp 4775 89
all 4776
imp 4777 89
v n13
* 1 4774
+ 4780 5
= 4779 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4778 4786
imp 4787 89
imp 4788 596
imp 579 4789
all 4790
all 4791
imp 812 4724
imp 805 4793
imp 4792 4794
all 4795
all 4796
all 4797
all 4798
v n14
= 4800 790
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 787 4805
imp 4806 89
imp 4807 596
imp 579 4808
all 4809
all 4810
= 2061 589
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 586 4816
imp 4817 89
imp 812 4818
imp 805 4819
imp 4811 4820
all 4821
all 4822
all 4823
all 4824
all 4825
spec 821 436 1209
spec 4826 132 4827
spec 4799 117 4828
spec 4772 17 4829
spec 4733 1267 4830
spec 4709 5 4831
spec 4681 1 4832
mp 4666 4833 1209
mp 1602 4834 1209
mp 267 4835 1209
mp 4354 4665 4836
mp 4555 4611 4837
intro 4838
= 25 755
imp 4840 89
all 4841
imp 4842 89
imp 2240 89
imp 4844 1469
imp 126 4845
spec 215 5 1209
spec 4846 587 4847
= 730 6
imp 4849 89
all 4850
imp 4851 89
imp 4852 126
spec 339 5 1209
spec 4853 587 4854
mp 1602 4855 1209
mp 4843 4848 4856
mp 4540 4857 1209
mp 1090 4839 4858
mp 286 1209 4859
intro 4860
* 6 17
s 4862
+ 4863 1
s 6
* 4865 132
s 4866
= 4864 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 4862
= 436 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
subst 2605 5 587 1209 2607
+ 1878 1
s 1639
* 4883 132
s 4884
= 4882 4885
imp 4886 89
all 4887
imp 4888 89
* 1 4885
+ 4890 1877
= 436 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4889 4896
imp 4897 89
* 1598 117
s 4899
= 7 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 5
= 132 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
= 4251 4900
imp 4914 89
all 4915
imp 4916 89
+ 4905 587
= 132 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
+ 1598 1
* 1639 132
s 4927
= 4926 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 755
= 436 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
= 7 4928
imp 4942 89
all 4943
imp 4944 89
+ 4933 5
= 436 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
= 587 1
imp 4953 4954
imp 4941 4955
* 1717 436
s 4957
= 174 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 17
= 580 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
= 7 4958
imp 4972 89
all 4973
imp 4974 89
+ 4963 5
= 580 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 109
imp 4971 4984
all 4985
= 174 4617
imp 4987 89
all 4988
imp 4989 89
+ 4622 17
= 587 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4630 109
imp 4998 4999
all 5000
all 5001
= 755 530
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 528 5007
imp 5008 89
= 755 682
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 681 5014
imp 5015 89
imp 5016 109
imp 5009 5017
all 5018
all 5019
all 5020
spec 695 117 1209
spec 5021 17 5022
spec 5002 587 5023
spec 4986 580 5024
spec 4956 1 5025
* 1598 436
s 5027
= 4251 5028
imp 5029 89
all 5030
imp 5031 89
* 1 5028
+ 5033 587
= 580 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5032 5039
imp 5040 89
= 4926 1598
imp 5042 89
all 5043
imp 5044 89
+ 1639 1
= 5046 1639
imp 5047 89
all 5048
imp 5049 89
* 1639 580
s 5051
= 7 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 5
= 587 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 4953
imp 5050 5066
spec 4600 587 1209
spec 5067 580 5068
spec 97 1267 1209
mp 5045 5069 5070
mp 5041 5071 1209
mp 4925 5026 5072
= 174 493
imp 5074 89
all 5075
imp 5076 89
* 1 493
+ 5078 17
= 436 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
subst 5086 5 587 1209 1209
mp 4913 5073 5087
subst 4898 580 1 5088 1209
subst 4880 587 5 4881 5089
mp 286 1209 5090
intro 5091
mp 4540 4861 5092
intro 5093
dne 5094
intro 5095
intro 5096
gen 5097
gen 5098
mp 1605 1209 5099
mp 1624 5100 1209
intro 5101
mp 1627 4538 5102
intro 5103
mp 1630 4495 5104
intro 5105
mp 4493 4494 5106
intro 5107
intro 5108
mp 4358 1209 1209
intro 5110
intro 5111
mp 4360 1209 5112
intro 5113
dne 5114
mp 4358 5109 5115
intro 5116
mp 1624 1209 1209
intro 5118
intro 5119
mp 4360 1209 5120
intro 5121
dne 5122
mp 1624 5117 5123
intro 5124
mp 4361 5125 1209
mp 4459 1209 5126
intro 5127
gen 5128
mp 4363 1209 5129
intro 5130
dne 5131
mp 4432 1209 5132
intro 5133
gen 5134
mp 4366 4405 5135
intro 5136
dne 5137
intro 5138
mp 744 1209 1209
intro 5140
intro 5141
mp 827 1209 5142
intro 5143
dne 5144
mp 744 5139 5145
intro 5146
mp 825 1209 1209
intro 5148
intro 5149
mp 827 1209 5150
intro 5151
dne 5152
mp 825 5147 5153
intro 5154
mp 828 1209 1209
intro 5156
intro 5157
mp 830 1209 5158
intro 5159
dne 5160
mp 828 5155 5161
intro 5162
mp 830 1209 3784
intro 5164
dne 5165
mp 248 5163 5166
intro 5167
mp 831 5168 1209
mp 1636 1209 5169
intro 5170
gen 5171
mp 833 1209 5172
intro 5173
dne 5174
mp 1597 1209 5175
intro 5176
gen 5177
mp 836 1209 5178
intro 5179
dne 5180
intro 5181
gen 5182
gen 5183
mp 879 4341 5184
intro 5185
* 370 587
s 5187
= 7 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 5
= 755 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
imp 5201 89
all 5202
imp 797 89
all 5204
imp 5205 89
= 1675 260
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 258 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
all 5216
spec 407 580 1209
spec 5217 436 5218
spec 5206 5 5219
= 174 5188
imp 5221 89
all 5222
imp 5223 89
+ 5193 17
= 755 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
* 626 755
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 788 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
* 626 580
s 5248
= 174 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 17
= 587 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
= 7 5249
imp 5263 89
all 5264
imp 5265 89
+ 5254 5
= 587 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5266 5272
imp 5273 89
imp 5274 109
imp 5262 5275
* 628 587
s 5277
= 174 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 17
= 755 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
= 7 5278
imp 5292 89
all 5293
imp 5294 89
+ 5283 5
= 755 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 109
imp 5291 5304
all 5305
* 370 755
s 5307
= 174 5308
imp 5309 89
all 5310
imp 5311 89
* 1 5308
+ 5313 17
= 788 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5312 5319
imp 5320 89
= 7 5308
imp 5322 89
all 5323
imp 5324 89
+ 5313 5
= 788 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 109
imp 5321 5334
all 5335
all 5336
= 1675 530
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 528 5342
imp 5343 89
= 1675 682
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 681 5349
imp 5350 89
imp 5351 109
imp 5344 5352
all 5353
all 5354
all 5355
spec 695 436 1209
spec 5356 132 5357
spec 5337 17 5358
spec 5306 1 5359
spec 5276 5 5360
= 627 436
imp 5362 89
all 5363
imp 5364 89
imp 5247 5274
imp 5365 5366
imp 748 4702
all 5368
spec 5369 17 1209
spec 5367 1 5370
mp 1716 5371 1209
mp 5201 5372 1209
mp 3497 5361 5373
mp 3672 5374 1209
subst 5247 1 5 5375 1209
mp 5232 1209 5376
intro 5377
gen 5378
mp 5203 5220 5379
intro 5380
dne 5381
intro 5382
intro 5383
intro 5384
gen 5385
gen 5386
gen 5387
gen 5388
gen 5389
gen 5390
gen 5391
mp 822 5186 5392
intro 5393
imp 435 355
imp 316 5395
all 5396
+ 436 17
+ 5398 1
= 5399 5
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 89
imp 316 5407
imp 5408 89
imp 5409 89
all 5410
+ 580 117
+ 5412 1
= 5413 5
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 358 5418
imp 5419 89
imp 5420 89
imp 316 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
spec 368 118 1209
spec 5426 5 5427
imp 797 267
imp 955 5429
all 5430
all 5431
imp 5432 89
imp 1022 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 764 715
imp 748 5442
all 5443
all 5444
imp 5445 89
all 5446
= 8 436
imp 5448 89
all 5449
imp 5450 89
imp 5451 355
imp 316 5452
all 5453
+ 580 1
= 5455 5
imp 5456 89
all 5457
imp 5458 89
imp 797 715
imp 955 5460
all 5461
all 5462
imp 5463 89
all 5464
imp 5465 89
imp 5459 5466
imp 5454 5467
imp 316 5468
= 3537 5
imp 5470 89
all 5471
imp 5472 89
imp 4701 715
imp 579 5474
all 5475
all 5476
imp 5477 89
all 5478
imp 5479 89
imp 5473 5480
imp 358 5481
imp 316 5482
all 5483
= 1869 589
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 586 5489
imp 5490 89
imp 5491 715
imp 579 5492
all 5493
all 5494
imp 5495 89
all 5496
imp 5497 89
imp 3550 5498
imp 358 5499
imp 316 5500
all 5501
all 5502
spec 728 132 1209
spec 5503 117 5504
spec 5484 17 5505
spec 5469 1 5506
mp 316 5507 1209
mp 5397 5508 1209
= 1864 5398
imp 5510 89
all 5511
imp 5512 89
= 5455 5412
imp 5514 89
all 5515
imp 5516 89
imp 5417 5459
imp 5517 5518
= 3537 17
imp 5520 89
all 5521
imp 5522 89
imp 113 5473
imp 5523 5524
all 5525
spec 130 132 1209
spec 5526 2663 5527
spec 5519 1 5528
= 2663 2663
spec 5511 5 1209
refl 2663
law 5532
mp 5530 5531 5533
intro 5534
mp 5513 5529 5535
mp 5403 5536 1209
mp 1868 5509 5537
imp 4701 267
imp 1090 5539
all 5540
all 5541
imp 5542 89
imp 2255 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 627 4299
imp 5552 89
all 5553
imp 5554 89
* 1 4299
+ 5556 132
= 5 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
= 132 4347
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 4345 5569
imp 5570 89
= 117 4347
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 4345 5576
imp 5577 89
imp 5571 5578
imp 955 5579
all 5580
all 5581
imp 5582 89
imp 5564 5583
imp 5584 89
imp 5585 89
all 5586
imp 5451 484
imp 316 5588
all 5589
= 8 580
imp 5591 89
all 5592
imp 5593 89
imp 5594 565
imp 316 5595
all 5596
* 838 132
s 5598
= 174 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 17
= 5 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
= 436 589
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 586 5617
imp 5618 89
imp 5619 603
imp 1090 5620
all 5621
all 5622
imp 5623 89
imp 5612 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 351 5629
imp 5597 5630
imp 561 5631
imp 351 440
imp 316 5633
all 5634
= 5 3665
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 3664 5640
imp 5641 89
= 580 757
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 754 5647
imp 5648 89
= 117 757
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 754 5654
imp 5655 89
imp 5649 5656
imp 579 5657
all 5658
all 5659
imp 5660 89
imp 5642 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 435 5666
imp 5635 5667
imp 431 5668
all 5669
spec 619 1 1209
spec 618 5 5671
spec 5670 117 5672
spec 5632 17 5673
mp 312 5674 1209
mp 5590 5675 1209
= 5413 17
imp 5677 89
all 5678
imp 5679 89
= 118 5412
imp 5681 89
all 5682
imp 5683 89
+ 587 132
= 133 5685
imp 5686 89
all 5687
imp 5688 89
+ 5685 1
= 5690 5
imp 5691 89
all 5692
imp 5693 89
imp 5694 700
imp 5689 5695
spec 3213 5398 3214
spec 5696 5 5697
+ 17 436
= 5699 5398
spec 5682 436 1209
+ 1 117
= 118 5702
spec 15 17 1209
spec 5703 436 5704
mp 5700 5701 5705
intro 5706
mp 5684 5698 5707
mp 5680 5708 1209
mp 122 5676 5709
= 3706 1269
imp 5711 89
all 5712
imp 5713 89
+ 1274 580
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 4724 267
imp 1263 5723
all 5724
all 5725
imp 5726 89
imp 5722 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
spec 5733 1 1209
imp 797 5578
imp 955 5737
all 5738
all 5739
imp 5740 89
imp 5564 5741
imp 5742 89
spec 5546 17 1209
mp 5564 1209 1209
= 436 4623
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 4621 5750
imp 5751 89
= 132 4623
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 4621 5757
imp 5758 89
imp 5752 5759
imp 3545 5760
= 436 757
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 754 5766
imp 5767 89
imp 5649 5768
imp 1263 5769
all 5770
spec 5771 5 1209
spec 5761 1 5772
mp 955 5773 1209
* 370 788
s 5775
= 7 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 5
= 1675 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
imp 5789 5752
imp 3545 5790
imp 4724 5649
imp 1263 5792
all 5793
spec 5794 5 1209
spec 5791 1 5795
mp 955 5796 1209
mp 797 5797 1209
mp 5571 5774 5798
intro 5799
intro 5800
gen 5801
gen 5802
mp 5740 5745 5803
intro 5804
mp 5743 5744 5805
intro 5806
mp 5548 5736 5807
intro 5808
intro 5809
mp 5582 1209 1209
intro 5811
intro 5812
mp 5584 1209 5813
intro 5814
dne 5815
mp 5582 5810 5816
intro 5817
intro 5745
intro 5819
mp 5584 1209 5820
intro 5821
dne 5822
mp 5564 5818 5823
intro 5824
mp 5585 5825 1209
mp 5735 1209 5826
intro 5827
gen 5828
mp 5587 5710 5829
intro 5830
dne 5831
mp 5551 1209 5832
intro 5833
gen 5834
mp 5447 5538 5835
intro 5836
dne 5837
intro 5838
mp 5403 1209 1209
intro 5840
intro 5841
mp 5405 1209 5842
intro 5843
dne 5844
mp 5403 5839 5845
intro 5846
mp 5397 1209 1209
intro 5848
intro 5849
mp 5405 1209 5850
intro 5851
dne 5852
mp 5397 5847 5853
intro 5854
mp 5406 1209 1209
intro 5856
intro 5857
mp 5408 1209 5858
intro 5859
dne 5860
mp 5406 5855 5861
intro 5862
mp 316 1209 1209
intro 5864
intro 5865
mp 5408 1209 5866
intro 5867
dne 5868
mp 316 5863 5869
intro 5870
mp 5409 5871 1209
mp 5441 1209 5872
intro 5873
gen 5874
mp 5411 5428 5875
intro 5876
dne 5877
gen 5878
gen 5879
gen 5880
gen 5881
mp 781 5394 5882
intro 5883
= 174 132
imp 5885 89
all 5886
imp 5887 89
imp 764 5578
imp 5888 5889
all 5890
all 5891
imp 5892 89
all 5893
imp 5894 89
imp 351 5895
all 5896
spec 5896 5 1209
mp 1494 5898 1556
intro 5899
= 174 626
imp 5901 89
all 5902
imp 5903 89
imp 5904 5889
all 5905
all 5906
imp 5907 89
all 5908
imp 5909 89
imp 491 5910
imp 5896 5911
all 5912
= 2 17
imp 5914 89
all 5915
imp 5916 89
imp 252 716
all 5918
all 5919
imp 5920 89
all 5921
imp 5922 89
imp 5917 5923
ind 5896
= 0 260
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 258 5930
imp 5931 89
imp 4354 5932
imp 252 5933
all 5934
all 5935
spec 5921 0 1209
= 174 17
imp 5938 89
all 5939
imp 5940 89
spec 186 5 1209
= 730 0
imp 5943 89
all 5944
imp 5945 89
imp 102 1469
imp 5946 5947
spec 1482 0 1483
spec 5948 5 5949
mp 252 5950 1209
spec 102 5 1209
mp 5917 5951 5952
mp 5941 5942 5953
intro 5954
dne 5955
intro 5956
intro 5957
gen 5958
gen 5959
mp 5936 5937 5960
intro 5961
intro 5962
mp 5924 5925 5963
mp 351 1209 1209
= 174 628
imp 5966 89
all 5967
imp 5968 89
imp 797 603
imp 5969 5970
all 5971
all 5972
imp 5973 89
all 5974
imp 5975 89
imp 4630 89
all 5977
imp 764 89
all 5979
imp 5980 89
= 788 260
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 258 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
all 5991
spec 407 436 1209
spec 5992 132 5993
spec 5981 5 5994
imp 4701 5656
imp 842 5996
all 5997
all 5998
imp 5999 89
all 6000
imp 6001 89
* 626 436
s 6003
= 174 6004
imp 6005 89
all 6006
imp 6007 89
* 1 6004
+ 6009 17
= 5 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6008 6015
imp 6016 89
imp 5768 5656
imp 748 6018
all 6019
all 6020
imp 6021 89
imp 6017 6022
imp 6023 89
imp 6024 89
all 6025
= 303 436
imp 6027 89
all 6028
imp 6029 89
= 59 580
imp 6031 89
all 6032
imp 6033 89
imp 5451 6034
imp 316 6035
all 6036
* 628 580
s 6038
= 174 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 17
= 5 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
= 580 790
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 787 6057
imp 6058 89
= 117 790
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 787 6064
imp 6065 89
imp 6059 6066
imp 955 6067
all 6068
all 6069
imp 6070 89
imp 6052 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5451 6076
imp 6037 6077
imp 6030 6078
= 303 580
imp 6080 89
all 6081
imp 6082 89
= 59 587
imp 6084 89
all 6085
imp 6086 89
imp 351 6087
imp 316 6088
all 6089
= 5 5225
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 5224 6095
imp 6096 89
= 587 4694
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 4692 6102
imp 6103 89
= 117 4694
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 4692 6109
imp 6110 89
imp 6104 6111
imp 579 6112
all 6113
all 6114
imp 6115 89
imp 6097 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 5594 6121
imp 6090 6122
imp 6083 6123
all 6124
= 755 589
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 586 6130
imp 6131 89
imp 6132 603
imp 579 6133
all 6134
all 6135
imp 6136 89
imp 575 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 351 6142
imp 568 6143
imp 561 6144
all 6145
all 6146
spec 619 5 1209
spec 6147 117 6148
spec 6125 17 6149
spec 6079 1 6150
mp 431 6151 1209
= 8 587
imp 6153 89
all 6154
imp 6155 89
imp 6156 6034
imp 316 6157
spec 6158 1 1209
mp 316 6159 1209
= 133 580
imp 6161 89
all 6162
imp 6163 89
= 25 436
imp 6165 89
all 6166
imp 6167 89
imp 1868 113
imp 6168 6169
spec 130 1 1209
spec 129 117 6171
spec 6170 436 6172
mp 435 6173 1209
mp 6164 6174 1209
mp 5594 6160 6175
intro 6176
intro 6177
gen 6178
mp 443 6152 6179
= 3537 132
imp 6181 89
all 6182
imp 6183 89
imp 3550 113
imp 4843 6185
spec 129 580 6171
spec 6186 117 6187
* 626 587
s 6189
= 7 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 5
= 755 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
= 8 755
imp 6204 89
all 6205
imp 6206 89
imp 6203 6207
= 8 788
imp 6209 89
all 6210
imp 6211 89
imp 797 6212
all 6213
= 8 1675
imp 6215 89
all 6216
imp 6217 89
imp 5213 6218
all 6219
all 6220
spec 624 580 1209
spec 6221 436 6222
spec 6214 17 6223
spec 6208 1 6224
mp 4630 6225 1209
mp 6156 6188 6226
mp 6184 6227 1209
mp 435 6180 6228
imp 4724 6066
imp 1563 6230
all 6231
all 6232
imp 6233 89
all 6234
imp 6235 89
spec 6234 1 1209
= 5 436
imp 6238 89
= 730 587
imp 6240 89
all 6241
imp 6242 89
= 580 5326
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 5325 6248
imp 6249 89
= 132 5326
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 5325 6255
imp 6256 89
imp 6250 6257
imp 6243 6258
= 436 4694
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 4692 6264
imp 6265 89
imp 6104 6266
imp 1090 6267
all 6268
spec 6269 5 1209
spec 6259 1 6270
mp 748 6271 1209
* 370 1675
s 6273
= 7 6274
imp 6275 89
all 6276
imp 6277 89
* 1 6274
+ 6279 5
= 1869 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6278 6285
imp 6286 89
imp 6287 6250
imp 6243 6288
imp 4748 6104
imp 1090 6290
all 6291
spec 6292 5 1209
spec 6289 1 6293
mp 748 6294 1209
mp 4701 6295 1209
mp 5768 6272 6296
intro 6297
= 25 580
imp 6299 89
all 6300
imp 6301 89
spec 4846 436 4847
spec 4853 436 4854
mp 842 6304 1209
mp 6302 6303 6305
mp 6239 6306 1209
mp 748 6298 6307
mp 5656 1209 6308
intro 6309
* 6 755
s 6311
= 174 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 17
= 132 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
subst 2605 5 436 1209 2607
* 838 788
s 6327
= 7 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 5
= 1675 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
* 1267 755
s 6342
= 7 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 5
= 132 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
= 627 6328
imp 6357 89
all 6358
imp 6359 89
+ 6333 132
= 1675 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
* 1267 1675
s 6369
= 1810 6370
imp 6371 89
all 6372
imp 6373 89
* 1 6370
+ 6375 436
= 1869 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6374 6381
imp 6382 89
= 7 6370
imp 6384 89
all 6385
imp 6386 89
+ 6375 5
= 1869 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6395 3063
imp 6383 6396
* 1598 1869
s 6398
= 174 6399
imp 6400 89
all 6401
imp 6402 89
* 1 6399
+ 6404 17
= 2061 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6403 6410
imp 6411 89
= 7 6399
imp 6413 89
all 6414
imp 6415 89
+ 6404 5
= 2061 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
imp 6424 109
imp 6412 6425
all 6426
* 370 2061
s 6428
= 174 6429
imp 6430 89
all 6431
imp 6432 89
* 1 6429
+ 6434 17
= 4779 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6433 6440
imp 6441 89
= 7 6429
imp 6443 89
all 6444
imp 6445 89
+ 6434 5
= 4779 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6446 6452
imp 6453 89
imp 6454 109
imp 6442 6455
all 6456
all 6457
= 4800 530
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 528 6463
imp 6464 89
= 4800 682
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 681 6470
imp 6471 89
imp 6472 109
imp 6465 6473
all 6474
all 6475
all 6476
spec 695 788 1209
spec 6477 755 6478
spec 6458 436 6479
spec 6427 117 6480
spec 6397 1 6481
mp 6368 6482 1209
mp 6341 6483 1209
subst 6356 117 1 6484 1209
intro 6485
* 6 1675
s 6487
= 174 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 17
= 1869 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
= 1 580
refl 436
law 6503
subst 6502 436 5 6326 6504
subst 6501 5 436 6505 1209
mp 6341 6486 6506
subst 6325 436 5 6326 6507
mp 5656 1209 6508
intro 6509
mp 6239 6310 6510
intro 6511
dne 6512
intro 6513
intro 6514
gen 6515
gen 6516
mp 5999 6237 6517
intro 6518
intro 6519
mp 6021 1209 1209
intro 6521
intro 6522
mp 6023 1209 6523
intro 6524
dne 6525
mp 6021 6520 6526
intro 6527
mp 6017 1209 1209
intro 6529
intro 6530
mp 6023 1209 6531
intro 6532
dne 6533
mp 6017 6528 6534
intro 6535
mp 6024 6536 1209
mp 6236 1209 6537
intro 6538
gen 6539
mp 6026 6229 6540
intro 6541
dne 6542
mp 6002 1209 6543
intro 6544
gen 6545
mp 5978 5995 6546
intro 6547
dne 6548
mp 5976 1209 6549
intro 6550
gen 6551
mp 5894 5965 6552
intro 6553
dne 6554
intro 6555
= 25 173
imp 6557 89
all 6558
imp 6559 89
imp 191 113
imp 6560 6561
spec 129 198 6171
spec 6562 17 6563
spec 107 1 1209
mp 107 6564 6565
mp 491 6566 1209
mp 351 6556 6567
intro 6568
intro 6569
gen 6570
mp 5913 5964 6571
mp 5897 5900 6572
intro 6573
intro 6574
intro 6575
gen 6576
gen 6577
gen 6578
gen 6579
mp 729 5884 6580
intro 6581
+ 538 5
= 6583 436
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 681 6588
imp 6589 89
+ 538 17
= 6591 436
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 528 6596
imp 6597 89
= 730 6004
imp 6599 89
all 6600
imp 6601 89
* 6004 1
+ 6603 117
= 6604 580
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
= 7 6004
imp 6612 89
all 6613
imp 6614 89
+ 6603 5
= 6616 580
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 2240
imp 6611 6624
* 6039 1
+ 6626 17
= 6627 587
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6043 6632
imp 6633 89
= 7 6039
imp 6635 89
all 6636
imp 6637 89
+ 6626 5
= 6639 587
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 6646 109
imp 6634 6647
all 6648
= 652 755
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 651 6654
imp 6655 89
= 376 755
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 374 6661
imp 6662 89
imp 6663 109
imp 6656 6664
all 6665
all 6666
spec 671 132 1209
spec 6667 253 6668
spec 6649 5 6669
spec 6625 1 6670
+ 6009 5
= 580 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6615 6677
imp 6678 89
imp 6679 6623
* 582 1
+ 6681 5
= 6682 587
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 586 6687
imp 6688 89
imp 596 6689
all 6690
= 755 260
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 258 6696
imp 6697 89
= 390 755
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 258 6703
imp 6704 89
imp 6698 6705
all 6706
all 6707
spec 676 132 1209
spec 6708 117 6709
spec 6691 17 6710
spec 6680 5 6711
mp 537 6712 1209
mp 6598 6671 6713
spec 6680 1 6711
mp 689 6715 1209
mp 6590 6714 6716
intro 6717
intro 6718
gen 6719
gen 6720
gen 6721
gen 6722
gen 6723
mp 696 6582 6724
intro 6725
mp 258 1209 1209
intro 6727
intro 6728
mp 266 1209 6729
intro 6730
dne 6731
mp 258 1209 6732
mp 264 1209 1209
intro 6734
intro 6735
mp 266 1209 6736
intro 6737
dne 6738
spec 6593 1 1209
* 496 5
+ 6741 17
= 6742 1
= 1 436
refl 132
law 6745
subst 6744 132 260 1209 6746
= 6742 42
= 538 529
spec 66 254 1209
spec 6749 1 6750
refl 390
law 6752
subst 6748 389 259 6751 6753
subst 6743 260 132 6747 6754
mp 391 6740 6755
intro 6756
mp 6595 1209 6757
intro 6758
gen 6759
mp 263 6739 6760
intro 6761
dne 6762
mp 394 6733 6763
intro 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
mp 677 6726 6770
intro 6771
imp 638 89
all 6773
+ 633 17
= 634 6775
= 2504 5702
= 132 117
imp 6777 6778
= 2712 13
= 436 5
imp 6780 6781
all 6782
spec 46 117 1209
spec 6783 17 6784
spec 6779 633 6785
+ 3064 132
= 6787 1
= 580 1
+ 3050 117
+ 3064 117
= 6790 6791
imp 351 2240
imp 126 6793
spec 219 5 1209
spec 6794 1 6795
= 730 628
imp 6797 89
all 6798
imp 6799 89
= 627 838
imp 6801 89
all 6802
imp 6803 89
+ 959 117
= 6805 580
+ 3050 132
= 6807 580
imp 6808 209
imp 6806 6809
imp 6804 6810
= 1810 1267
imp 6812 89
all 6813
imp 6814 89
+ 1094 132
= 6816 587
* 838 1
+ 6818 436
= 6819 587
imp 6820 209
imp 6817 6821
imp 6815 6822
all 6823
= 3706 1598
imp 6825 89
all 6826
imp 6827 89
+ 1268 436
= 6829 755
* 1267 1
+ 6831 17
= 6832 755
imp 6833 209
imp 6830 6834
imp 6828 6835
all 6836
all 6837
= 627 1639
imp 6839 89
all 6840
imp 6841 89
+ 1683 117
= 6843 788
* 1598 1
+ 6845 17
= 6846 788
imp 6847 209
imp 6844 6848
imp 6842 6849
all 6850
all 6851
all 6852
= 634 1675
= 637 1675
imp 6855 209
imp 6854 6856
imp 632 6857
all 6858
all 6859
all 6860
all 6861
spec 646 436 1209
spec 6862 132 6863
spec 6853 17 6864
spec 6838 117 6865
spec 6824 1 6866
spec 6811 5 6867
mp 6800 6868 1209
mp 638 6869 1209
mp 635 6870 1209
mp 113 6796 6871
= 1810 838
imp 6873 89
all 6874
imp 6875 89
= 6787 580
= 6790 580
imp 6878 351
imp 6877 6879
imp 6876 6880
= 3706 1267
imp 6882 89
all 6883
imp 6884 89
+ 1094 436
= 6886 587
+ 6818 132
= 6888 587
imp 6889 209
imp 6887 6890
imp 6885 6891
all 6892
= 4251 1598
imp 6894 89
all 6895
imp 6896 89
+ 1268 580
= 6898 755
imp 6899 6834
imp 6897 6900
all 6901
all 6902
spec 6853 117 6864
spec 6903 17 6904
spec 6893 5 6905
spec 6881 1 6906
mp 632 6907 1209
mp 635 6908 1209
mp 638 6909 1209
mp 209 6872 6910
subst 2605 5 1 6911 2607
subst 1311 1 5 6912 1316
refl 6775
law 6914
subst 6792 5 1 6913 6915
= 1 6805
refl 637
law 6918
subst 6917 637 436 1209 6919
subst 6789 637 6775 6916 6920
subst 6788 436 6775 6921 1209
mp 6776 6786 6922
mp 3062 1209 6923
intro 6924
gen 6925
mp 6774 1209 6926
intro 6927
dne 6928
mp 37 1209 6929
intro 6930
gen 6931
mp 655 1209 6932
intro 6933
dne 6934
intro 6935
mp 663 1209 1209
intro 6937
intro 6938
mp 665 1209 6939
intro 6940
dne 6941
mp 663 6936 6942
intro 6943
mp 374 1209 1209
intro 6945
intro 6946
mp 665 1209 6947
intro 6948
dne 6949
mp 374 6944 6950
intro 6951
mp 666 6952 1209
intro 6953
mp 656 1209 1209
intro 6955
intro 6956
mp 658 1209 6957
intro 6958
dne 6959
mp 656 6954 6960
intro 6961
mp 651 1209 1209
intro 6963
intro 6964
mp 658 1209 6965
intro 6966
dne 6967
mp 651 6962 6968
intro 6969
mp 659 6970 1209
intro 6971
intro 6972
gen 6973
gen 6974
gen 6975
gen 6976
mp 672 6772 6977
intro 6978
s 6787
+ 6980 1
= 6981 6787
imp 6982 89
all 6983
imp 6984 89
spec 186 634 1209
+ 6805 1
= 6987 6787
imp 6988 89
all 6989
imp 6990 89
= 6981 6805
imp 6992 89
all 6993
imp 6994 89
+ 1762 436
s 6996
+ 6997 1
+ 4242 132
= 6998 6999
imp 7000 89
all 7001
imp 7002 89
+ 6999 1
= 7004 5
imp 7005 89
all 7006
imp 7007 89
= 6998 5
imp 7009 89
all 7010
imp 7011 89
imp 7008 7012
imp 7003 7013
* 1267 132
+ 7015 580
s 7016
+ 7017 1
= 7018 17
imp 7019 89
all 7020
imp 7021 89
= 7018 5
imp 7023 89
all 7024
imp 7025 89
imp 113 7026
imp 7022 7027
all 7028
s 634
spec 130 7030 1209
spec 7029 637 7031
spec 7014 634 7032
+ 3064 628
+ 7034 1
= 7035 6805
imp 7036 89
all 7037
imp 7038 89
= 6981 7034
imp 7040 89
all 7041
imp 7042 89
+ 1762 838
= 6998 7044
imp 7045 89
all 7046
imp 7047 89
+ 7044 1
= 7049 5
imp 7050 89
all 7051
imp 7052 89
imp 7053 7012
imp 7048 7054
+ 633 626
spec 7029 7056 7031
spec 7055 637 7057
+ 3064 626
+ 7059 1
= 7060 7034
imp 7061 89
all 7062
imp 7063 89
= 6981 7059
imp 7065 89
all 7066
imp 7067 89
+ 1762 628
= 6998 7069
imp 7070 89
all 7071
imp 7072 89
+ 7069 1
= 7074 5
imp 7075 89
all 7076
imp 7077 89
imp 7078 7012
imp 7073 7079
+ 633 370
spec 7029 7081 7031
spec 7080 7056 7082
= 7030 7081
= 6980 1
imp 7085 7012
spec 115 7030 1209
spec 7086 7081 7087
= 1 7059
addS 633 117
law 7090
refl 7081
law 7092
subst 7089 7081 7030 7091 7093
mp 7084 7088 7094
mp 7068 7083 7095
+ 3064 1
= 7097 3064
imp 7098 89
all 7099
imp 7100 89
+ 1762 1
= 7102 1762
imp 7103 89
all 7104
imp 7105 89
= 1810 5
imp 7107 89
all 7108
imp 7109 89
+ 1762 5
= 7074 7111
imp 7112 89
all 7113
imp 7114 89
imp 7110 7115
imp 7106 7116
+ 7015 1
= 7118 7015
imp 7119 89
all 7120
imp 7121 89
+ 7015 17
+ 7123 1
+ 7015 5
= 7124 7125
imp 7126 89
all 7127
imp 7128 89
imp 113 7129
imp 7122 7130
all 7131
+ 5027 1
= 7133 117
imp 7134 89
all 7135
imp 7136 89
+ 5027 17
+ 7138 1
= 7139 140
imp 7140 89
all 7141
imp 7142 89
imp 113 7143
imp 7137 7144
all 7145
all 7146
spec 149 633 1209
spec 7147 633 7148
spec 7132 370 7149
spec 7117 626 7150
spec 97 633 1209
mp 7101 7151 7152
mp 632 7153 1209
mp 7064 7096 7154
mp 7043 7058 7155
+ 959 1
= 7157 6805
imp 7158 89
all 7159
imp 7160 89
= 7035 959
imp 7162 89
all 7163
imp 7164 89
= 7049 4242
imp 7166 89
all 7167
imp 7168 89
= 4243 5
imp 7170 89
all 7171
imp 7172 89
imp 7173 7053
imp 7169 7174
+ 7015 1267
+ 7176 1
= 7177 17
imp 7178 89
all 7179
imp 7180 89
= 7177 5
imp 7182 89
all 7183
imp 7184 89
imp 113 7185
imp 7181 7186
all 7187
spec 130 7056 1209
spec 7188 636 7189
spec 7175 637 7190
* 628 173
+ 7192 1
= 7193 959
imp 7194 89
all 7195
imp 7196 89
= 7035 7192
imp 7198 89
all 7199
imp 7200 89
* 838 370
= 7049 7202
imp 7203 89
all 7204
imp 7205 89
+ 7202 1
= 7207 5
imp 7208 89
all 7209
imp 7210 89
imp 7211 7053
imp 7206 7212
* 626 6
spec 7188 7214 7189
spec 7213 636 7215
= 7056 7214
= 7034 1
imp 7218 7053
spec 115 7056 1209
spec 7219 7214 7220
= 1 7192
mulS 626 5
law 7223
refl 7214
law 7225
subst 7222 7214 7056 7224 7226
mp 7217 7221 7227
mp 7201 7216 7228
= 7207 1094
imp 7230 89
all 7231
imp 7232 89
imp 1469 7233
imp 3710 7234
= 4251 1267
imp 7236 89
all 7237
imp 7238 89
= 4257 1268
imp 7240 89
all 7241
imp 7242 89
imp 113 7243
imp 7239 7244
all 7245
= 4926 117
imp 7247 89
all 7248
imp 7249 89
* 1598 17
+ 7251 1
= 7252 153
imp 7253 89
all 7254
imp 7255 89
imp 113 7256
imp 7250 7257
all 7258
all 7259
spec 162 626 1209
spec 7260 626 7261
spec 7246 6 7262
spec 7235 1 7263
mp 3705 7264 3743
mp 191 7265 1209
mp 7197 7229 7266
mp 7165 7191 7267
= 637 637
spec 7159 17 1209
mp 7269 7270 6919
intro 7271
mp 7161 7268 7272
mp 7039 7156 7273
mp 6995 7033 7274
= 637 634
= 6805 1
imp 7277 7008
spec 115 637 1209
spec 7278 634 7279
= 1 6787
refl 634
law 7282
subst 7281 634 436 1209 7283
subst 7277 436 634 7284 1209
mp 7276 7280 7285
mp 6991 7275 7286
mp 6985 6986 7287
intro 7288
imp 209 89
spec 226 1 1209
spec 225 5 7291
mp 7290 7292 1209
mp 191 7289 7293
intro 7294
dne 7295
intro 7296
intro 7297
intro 7298
gen 7299
gen 7300
gen 7301
gen 7302
gen 7303
gen 7304
mp 647 6979 7305
intro 7306
+ 5 259
= 7308 132
spec 6166 259 1209
* 5 496
+ 17 7311
= 7312 1
spec 2572 259 2573
subst 7313 260 132 6747 7314
mp 7309 7310 7315
intro 7316
mp 6168 1209 7317
intro 7318
gen 7319
mp 263 6739 7320
intro 7321
dne 7322
intro 7323
gen 7324
gen 7325
gen 7326
gen 7327
mp 625 7307 7328
intro 7329
= 7 132
imp 7331 89
all 7332
imp 7333 89
* 6 436
s 7335
* 7336 1
* 6004 17
s 7338
= 7337 7339
imp 7340 89
all 7341
imp 7342 89
imp 7334 7343
all 7344
imp 7345 89
all 7346
imp 209 440
imp 316 7348
all 7349
* 6 580
s 7351
* 7352 1
* 4617 17
s 7354
= 7353 7355
imp 7356 89
all 7357
imp 7358 89
imp 491 7359
all 7360
imp 7361 89
all 7362
imp 7363 89
imp 7350 7364
imp 431 7365
spec 510 17 1209
spec 7366 5 7367
mp 561 7368 1209
mp 568 7369 1209
+ 6009 117
= 5 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 6602 7376
imp 7377 89
imp 764 5656
imp 748 7379
all 7380
all 7381
imp 7382 89
imp 7378 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
s 6741
* 495 436
+ 7390 17
* 7389 7391
+ 436 7392
= 7393 530
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 528 7398
imp 7399 89
* 6039 117
s 7401
* 6038 587
+ 7403 132
* 7402 7404
+ 587 7405
= 7406 589
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 586 7411
imp 7412 89
imp 596 7413
imp 579 7414
all 7415
all 7416
imp 7417 89
imp 7400 7418
imp 7419 89
s 389
* 253 132
+ 7422 5
* 7421 7423
+ 132 7424
spec 7386 7425 1209
= 25 495
imp 7427 89
all 7428
imp 7429 89
imp 126 4852
spec 180 5 1209
spec 7431 253 7432
= 133 495
imp 7434 89
all 7435
imp 7436 89
= 25 132
imp 7438 89
all 7439
imp 7440 89
= 118 436
imp 7442 89
all 7443
imp 7444 89
imp 1868 126
imp 7445 7446
= 133 17
imp 7448 89
all 7449
imp 7450 89
imp 113 700
imp 7451 7452
all 7453
spec 130 5 1209
spec 7454 117 7455
spec 7447 253 7456
mp 7441 7457 1209
+ 4516 1
= 7459 495
imp 7460 89
all 7461
imp 7462 89
= 133 4516
imp 7464 89
all 7465
imp 7466 89
* 51 436
= 1864 7468
imp 7469 89
all 7470
imp 7471 89
+ 7468 1
= 7473 5
imp 7474 89
all 7475
imp 7476 89
imp 7477 1868
imp 7472 7478
= 5455 17
imp 7480 89
all 7481
imp 7482 89
imp 113 5459
imp 7483 7484
all 7485
spec 130 117 1209
spec 7486 1413 7487
spec 7479 253 7488
= 117 1413
imp 3063 1868
spec 115 117 1209
spec 7491 1413 7492
= 1 4516
spec 56 117 1209
refl 1413
law 7496
subst 7494 1413 117 7495 7497
mp 7490 7493 7498
mp 7467 7489 7499
= 133 132
imp 7501 89
all 7502
imp 7503 89
= 7473 633
imp 7505 89
all 7506
imp 7507 89
imp 1868 7508
imp 3303 7509
= 303 628
imp 7511 89
all 7512
imp 7513 89
+ 1514 1
= 7515 959
imp 7516 89
all 7517
imp 7518 89
imp 113 7519
imp 7514 7520
all 7521
= 7515 153
imp 7523 89
all 7524
imp 7525 89
imp 113 7526
imp 561 7527
all 7528
all 7529
spec 162 51 1209
spec 7530 173 7531
spec 7522 117 7532
spec 7510 117 7533
mp 3299 7534 3312
spec 97 117 1209
mp 7504 7535 7536
mp 7463 7500 7537
mp 7437 7458 7538
mp 7430 7433 7539
mp 528 1209 7540
* 1 7423
+ 7542 132
* 7543 254
+ 7544 5
= 7425 7545
spec 7395 7543 1209
s 538
* 7548 7391
+ 436 7549
* 1 7391
+ 7551 436
* 7552 496
+ 7553 17
= 7550 7554
s 6603
* 6003 580
+ 7557 5
* 7556 7558
+ 580 7559
* 1 7558
+ 7561 580
* 7562 6004
+ 7563 5
= 7560 7564
all 7565
s 6626
* 6038 17
+ 7568 5
* 7567 7569
+ 17 7570
* 1 7569
+ 7572 17
* 7573 6039
+ 7574 5
= 7571 7575
all 7576
all 7577
spec 523 253 1209
spec 7578 132 7579
spec 7566 5 7580
spec 7555 1 7581
mp 7546 7547 7582
intro 7583
mp 7397 7541 7584
intro 7585
mp 7400 1209 7586
= 6681 7405
imp 7588 89
all 7589
imp 7590 89
* 5188 1
= 7592 5
imp 7593 89
all 7594
imp 7595 89
+ 755 5
= 7597 5225
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 5224 7602
imp 7603 89
imp 7596 7604
imp 5232 7605
+ 7557 117
* 7339 7607
= 174 5234
imp 7609 89
all 7610
imp 7611 89
+ 5239 17
= 788 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
* 5234 1
= 7621 5
imp 7622 89
all 7623
imp 7624 89
+ 788 5
= 7626 7613
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7612 7631
imp 7632 89
imp 7625 7633
imp 7620 7634
all 7635
= 174 5776
imp 7637 89
all 7638
imp 7639 89
+ 5781 17
= 1675 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
* 5776 1
= 7649 5
imp 7650 89
all 7651
imp 7652 89
+ 1675 5
= 7654 7641
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7640 7659
imp 7660 89
imp 7653 7661
imp 7648 7662
all 7663
all 7664
= 1869 530
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 528 7670
imp 7671 89
+ 1869 5
= 7673 530
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 528 7678
imp 7679 89
imp 542 7680
imp 7672 7681
all 7682
all 7683
all 7684
spec 556 580 1209
spec 7685 436 7686
spec 7665 5 7687
spec 7636 1 7688
spec 7606 7608 7689
mp 596 7690 1209
= 6681 7402
imp 7692 89
all 7693
imp 7694 89
* 838 587
s 7696
* 7697 132
s 7698
= 7592 7699
imp 7700 89
all 7701
imp 7702 89
* 7699 5
= 7592 7704
imp 7705 89
all 7706
imp 7707 89
imp 7703 7708
= 7621 17
imp 7710 89
all 7711
imp 7712 89
= 7621 69
imp 7714 89
all 7715
imp 7716 89
imp 7713 7717
all 7718
spec 336 7336 1209
spec 7719 7339 7720
spec 7709 7607 7721
= 7 580
imp 7723 89
all 7724
imp 7725 89
* 6 587
s 7727
* 7728 1
= 7729 7699
imp 7730 89
all 7731
imp 7732 89
imp 7726 7733
spec 7734 5 1209
mp 579 7735 1209
mp 7695 7722 7736
mp 7591 7691 7737
intro 7738
intro 7739
gen 7740
gen 7741
mp 7417 7587 7742
intro 7743
mp 7420 7426 7744
intro 7745
mp 7388 1209 7746
intro 7747
gen 7748
mp 7347 7370 7749
intro 7750
dne 7751
intro 7752
intro 7753
intro 7754
gen 7755
gen 7756
gen 7757
gen 7758
mp 620 7330 7759
intro 7760
mp 528 1209 1209
intro 7762
intro 7763
mp 536 1209 7764
intro 7765
dne 7766
mp 528 1209 7767
mp 534 1209 1209
intro 7769
intro 7770
mp 536 1209 7771
intro 7772
dne 7773
+ 580 17
= 7775 7371
imp 7776 89
all 7777
imp 7778 89
= 6603 17
imp 7780 89
all 7781
+ 6044 132
= 1945 7783
imp 7784 89
all 7785
imp 7786 89
* 8 6004
+ 7788 117
= 7775 7789
spec 7785 8 1209
* 18 6039
+ 7792 132
= 5702 7793
* 5 6004
+ 7795 117
= 1 587
refl 580
law 7798
subst 7797 580 7796 1209 7799
* 17 6039
+ 7801 132
+ 7802 1
= 7803 7793
* 6039 5
= 1 7805
refl 6603
law 7807
subst 7806 6603 17 1209 7808
subst 3066 17 6603 7809 3074
+ 7802 7805
= 7811 1
* 132 436
* 1 7813
* 5 7813
* 5 436
+ 7816 117
+ 7815 7817
+ 5 7818
+ 2643 7819
+ 7814 7820
+ 1 7821
= 1 7793
= 7793 1
+ 7815 7816
+ 5 7825
+ 2643 7826
+ 7814 7827
+ 1 7828
+ 7829 117
* 436 580
* 5 7831
* 5 580
* 17 7831
* 17 580
+ 7834 7835
+ 17 7836
+ 7833 7837
+ 7832 7838
+ 5 7839
+ 7840 132
= 7841 1
+ 7828 117
+ 1 7843
+ 7839 132
+ 5 7845
= 7846 8
= 7845 1
+ 7827 117
+ 7814 7849
+ 7838 132
+ 7832 7851
+ 7832 1
= 7852 7853
= 7851 1
+ 7826 117
+ 2643 7856
+ 7837 132
+ 7833 7858
+ 7833 1
= 7859 7860
= 7858 1
+ 7825 117
+ 5 7863
+ 7836 132
+ 17 7865
= 7866 25
+ 7836 1
+ 7835 1
+ 7834 7869
= 7868 7870
* 580 587
* 117 7872
+ 7873 5
+ 7874 1
+ 7873 8
= 7875 7876
all 7877
spec 23 7815 1209
spec 7878 7816 7879
spec 7871 117 7880
refl 7864
law 7882
subst 7867 7863 7818 7881 7883
+ 7837 1
+ 17 7868
= 7885 7886
spec 2515 7825 2516
spec 7887 117 7888
subst 7862 7864 7819 7884 7889
refl 7857
law 7891
subst 7861 7856 7819 7890 7892
+ 7838 1
+ 7833 7885
= 7894 7895
* 17 587
+ 7897 5
+ 7898 1
+ 7897 8
= 7899 7900
all 7901
spec 23 2643 1209
spec 7902 7826 7903
spec 7896 117 7904
subst 7855 7857 7820 7893 7905
refl 7850
law 7907
subst 7854 7849 7820 7906 7908
+ 7839 1
+ 7832 7894
= 7910 7911
* 17 7872
+ 7913 5
+ 7914 1
+ 7913 8
= 7915 7916
all 7917
spec 23 7814 1209
spec 7918 7827 7919
spec 7912 117 7920
subst 7848 7850 7821 7909 7921
refl 7844
law 7923
subst 7847 7843 7821 7922 7924
+ 7840 1
+ 5 7910
= 7926 7927
spec 23 1 1209
spec 22 7828 7929
spec 7928 117 7930
subst 7842 7844 7822 7925 7931
= 7793 2504
= 7792 1
+ 7813 436
+ 51 7935
* 13 7936
+ 5 17
+ 7831 580
+ 51 7939
* 7938 7940
= 7941 1
+ 7814 2643
+ 1 7943
+ 7944 7826
+ 7832 7833
+ 5 7946
+ 7947 7837
= 7948 1
+ 7943 7826
+ 1 7950
+ 7946 7837
+ 5 7952
= 7953 8
+ 7946 1
+ 7832 7860
= 7955 7956
spec 7918 2643 7919
spec 7957 7826 7958
refl 7951
law 7960
subst 7954 7950 7828 7959 7961
+ 7947 1
+ 5 7955
= 7963 7964
spec 22 7943 7929
spec 7965 7826 7966
subst 7949 7951 7829 7962 7967
* 1 7936
* 5 7936
+ 7969 7970
* 5 7940
* 17 7940
+ 7972 7973
= 7974 1
+ 7944 7970
+ 7947 7973
= 7977 7963
= 7973 1
* 5 7935
+ 2763 7980
* 17 51
* 17 7939
+ 7982 7983
= 7984 1
+ 5 7980
+ 17 7983
= 7987 25
+ 7831 1
* 17 7989
+ 7834 70
= 7990 7991
* 117 8
+ 153 325
= 7993 7994
all 7995
spec 74 5 1209
spec 7996 7813 7997
spec 7992 436 7998
refl 7986
law 8000
subst 7988 7980 7825 7999 8001
+ 1 7983
= 7984 8003
spec 53 5 1209
refl 7981
law 8006
subst 8004 2763 5 8005 8007
subst 7985 7986 7826 8002 8008
* 17 303
+ 7982 70
= 8010 8011
spec 7996 51 7997
spec 8012 7935 8013
subst 7979 7981 7826 8009 8014
refl 7976
law 8016
subst 7978 7970 7826 8015 8017
+ 1 7973
= 7974 8019
= 7972 1
* 1 7935
+ 52 8022
* 5 7939
+ 2763 8024
= 8025 1
+ 1 8022
+ 5 8024
= 8028 8
* 5 7989
+ 7832 59
= 8030 8031
spec 73 7813 2773
spec 8032 436 8033
refl 8027
law 8035
subst 8029 8022 7943 8034 8036
+ 1 8024
= 8025 8038
refl 8023
law 8040
subst 8039 52 1 2781 8041
subst 8026 8027 7944 8037 8042
spec 2788 7935 2789
subst 8021 8023 7944 8043 8044
refl 7971
law 8046
subst 8020 7969 7944 8045 8047
subst 7975 7976 7945 8018 8048
* 7938 1
+ 59 70
= 8050 8051
spec 80 1 1209
spec 79 5 8053
spec 8052 7936 8054
subst 7942 7971 7945 8049 8055
subst 7942 7945 7829 7968 8056
* 13 6004
* 7938 6039
= 8059 8050
= 6039 1
+ 7935 51
+ 7939 51
= 8063 1
+ 51 436
+ 7813 8065
+ 7831 303
+ 51 7989
= 8067 8068
+ 7872 8
+ 7872 1
+ 5 8071
= 8070 8072
all 8073
spec 34 7813 1209
spec 8074 51 8075
spec 8069 436 8076
+ 7813 2709
+ 580 51
+ 7831 8079
= 8080 7989
+ 1 580
= 5455 8082
spec 15 436 1209
spec 8083 51 8084
refl 8078
law 8086
subst 8081 2709 8065 8085 8087
+ 7939 1
+ 7831 5455
= 8089 8090
+ 7872 5
+ 8092 1
= 8093 8070
all 8094
spec 23 7813 1209
spec 8095 436 8096
spec 8091 51 8097
subst 8064 8078 8066 8088 8098
subst 8064 8066 7936 8077 8099
s 7935
= 1 8063
+ 7935 0
s 8103
+ 7939 0
s 8105
= 8106 198
add0 7935
law 8108
refl 8104
law 8110
subst 8107 8103 7935 8109 8111
addS 7935 0
law 8113
subst 8064 8104 8101 8112 8114
refl 8062
law 8116
subst 8102 8062 8101 8115 8117
= 6039 198
= 6038 1
* 2697 436
* 8065 580
= 8122 1
+ 436 7813
spec 8083 7813 8084
+ 7468 7813
* 51 580
+ 8127 7831
+ 1 7831
= 8128 8129
spec 56 436 1209
refl 8126
law 8132
subst 8130 7468 436 8131 8133
* 8065 1
+ 55 2054
= 8135 8136
spec 2688 132 2689
spec 8137 436 8138
subst 8123 8126 8124 8134 8139
subst 8123 8124 7935 8125 8140
* 1 580
= 6038 8142
= 628 1
= 1 2709
= 2709 1
= 2209 198
add0 132
law 8148
refl 4197
law 8150
subst 8147 4196 132 8149 8151
addS 132 0
law 8153
subst 8146 4197 626 8152 8154
refl 2501
law 8156
subst 8145 2501 626 8155 8157
subst 8144 2501 2697 2715 8158
refl 6003
law 8160
subst 8143 626 2697 8159 8161
subst 8120 8121 7935 8141 8162
refl 6004
law 8164
subst 8119 6003 7935 8163 8165
subst 8061 8101 8062 8118 8166
subst 8061 8062 7936 8100 8167
refl 8058
law 8169
subst 8060 6004 7936 8168 8170
= 7792 6044
spec 2572 1 2573
refl 7788
law 8174
subst 8172 8 13 8173 8175
subst 7934 8058 7937 8171 8176
subst 7934 7937 7829 8057 8177
refl 7789
law 8179
subst 7933 7788 7829 8178 8180
subst 7824 7830 7822 7932 8181
subst 7823 7789 7822 8182 8180
+ 7819 7944
+ 7835 132
+ 7834 8185
+ 17 8186
+ 8187 7947
= 8188 1
+ 2643 7818
+ 7814 8190
+ 1 8191
+ 5 8192
+ 7833 8186
+ 7832 8194
+ 5 8195
+ 17 8196
= 8197 1
+ 5 8191
+ 1 8199
+ 17 8195
+ 5 8201
= 8202 8
= 8201 1
+ 5 8190
+ 7814 8205
+ 17 8194
+ 7832 8207
= 8208 7853
+ 17 7860
+ 7833 25
= 8210 8211
spec 2495 2643 2496
spec 8212 7818 8213
refl 8206
law 8215
subst 8209 8205 7820 8214 8216
+ 17 7853
+ 7832 25
= 8218 8219
spec 2495 7814 2496
spec 8220 8190 8221
subst 8204 8206 7821 8217 8222
refl 8200
law 8224
subst 8203 8199 7821 8223 8225
spec 2495 1 2496
spec 32 8191 8227
subst 8198 8200 7822 8226 8228
+ 7818 7944
+ 5 8230
+ 8186 7947
+ 17 8232
= 8233 25
= 8232 1
+ 2643 7817
+ 7814 8236
+ 1 8237
+ 7815 8238
+ 7833 8185
+ 7832 8240
+ 5 8241
+ 7834 8242
= 8243 1
+ 7815 8237
+ 1 8245
+ 7834 8241
+ 5 8247
= 8248 8
= 8247 1
+ 7815 8236
+ 7814 8251
+ 7834 8240
+ 7832 8253
= 8254 7853
+ 7834 7860
+ 7834 1
+ 7833 8257
= 8256 8258
+ 7873 1
+ 5 8260
= 7876 8261
all 8262
spec 34 7815 1209
spec 8263 2643 8264
spec 8259 7817 8265
refl 8252
law 8267
subst 8255 8251 8190 8266 8268
+ 7834 7853
+ 7832 8257
= 8270 8271
spec 8263 7814 8264
spec 8272 8236 8273
subst 8250 8252 8191 8269 8274
refl 8246
law 8276
subst 8249 8245 8191 8275 8277
+ 7834 8
+ 5 8257
= 8279 8280
spec 8263 1 8264
spec 8281 8237 8282
subst 8244 8246 8192 8278 8283
+ 7817 7944
+ 7815 8285
+ 8185 7947
+ 7834 8287
= 8288 8257
= 8287 1
+ 2643 117
+ 7814 8291
+ 1 8292
+ 7816 8293
+ 7833 132
+ 7832 8295
+ 5 8296
+ 7835 8297
= 8298 1
+ 7816 8292
+ 1 8300
+ 7835 8296
+ 5 8302
= 8303 8
= 8302 1
+ 7816 8291
+ 7814 8306
+ 7835 8295
+ 7832 8308
= 8309 7853
+ 7835 7860
+ 7833 7869
= 8311 8312
* 117 587
+ 8314 8
+ 8314 1
+ 5 8316
= 8315 8317
all 8318
spec 34 7816 1209
spec 8319 2643 8320
spec 8313 117 8321
refl 8307
law 8323
subst 8310 8306 8236 8322 8324
+ 7835 7853
+ 7832 7869
= 8326 8327
spec 8319 7814 8320
spec 8328 8291 8329
subst 8305 8307 8237 8325 8330
refl 8301
law 8332
subst 8304 8300 8237 8331 8333
+ 7835 8
+ 5 7869
= 8335 8336
spec 8319 1 8320
spec 8337 8292 8338
subst 8299 8301 8238 8334 8339
+ 117 7944
+ 7816 8341
+ 132 7947
+ 7835 8343
= 8344 7869
= 8343 1
+ 117 7943
+ 1 8347
+ 132 7946
+ 5 8349
= 8350 8
= 8349 1
+ 117 2643
+ 7814 8353
+ 132 7833
+ 7832 8355
= 8356 7853
spec 2505 2643 2506
refl 8354
law 8359
subst 8357 8353 8291 8358 8360
+ 132 7853
+ 7832 133
= 8362 8363
spec 2564 7814 2565
spec 8364 2643 8365
subst 8352 8354 8292 8361 8366
refl 8348
law 8368
subst 8351 8347 8292 8367 8369
spec 2564 1 2565
spec 2704 7943 8371
subst 8346 8348 8293 8370 8372
refl 8342
law 8374
subst 8345 8341 8293 8373 8375
+ 8185 1
+ 7835 133
= 8377 8378
+ 8314 5
+ 8380 1
= 8381 8315
all 8382
spec 23 7816 1209
spec 8383 117 8384
spec 8379 7944 8385
subst 8290 8342 8294 8376 8386
subst 8290 8294 8238 8340 8387
refl 8286
law 8389
subst 8289 8285 8238 8388 8390
+ 8186 1
+ 7834 8377
= 8392 8393
spec 7878 7817 7879
spec 8394 7944 8395
subst 8235 8286 8239 8391 8396
subst 8235 8239 8192 8284 8397
refl 8231
law 8399
subst 8234 8230 8192 8398 8400
+ 8187 1
+ 17 8392
= 8402 8403
spec 2515 7818 2516
spec 8404 7944 8405
subst 8189 8231 8193 8401 8406
subst 8189 8193 7822 8229 8407
+ 7819 6603
+ 8187 7805
= 8410 8402
= 7805 1
* 7936 1
* 7940 5
= 8414 1
* 7935 1
+ 55 8416
* 7939 5
+ 234 8418
= 8419 1
+ 1 8416
+ 5 8418
= 8422 8
= 8418 1
* 7813 1
+ 8425 2054
* 7831 5
* 580 5
+ 8427 8428
= 8429 1
+ 7814 2054
+ 7832 8428
= 8432 7853
= 2807 8142
spec 66 436 1209
spec 8434 1 8435
refl 8431
law 8437
subst 8433 2054 2643 8436 8438
+ 1 8428
= 8429 8440
= 8427 1
* 132 2643
* 436 7833
= 8444 1
* 2613 436
* 7816 1
* 5 2054
= 8447 8448
spec 86 1 1209
spec 85 132 8450
spec 8449 436 8451
* 2011 436
* 2635 580
= 8454 8142
refl 8453
law 8456
subst 8455 2011 2613 2646 8457
= 1 8454
* 2635 1
* 436 59
= 8460 8461
* 8428 1
* 580 59
= 8463 8464
all 8465
spec 86 132 1209
spec 8466 1 8467
spec 8462 436 8468
subst 8459 8453 8443 8469 8457
subst 8445 8453 8446 8458 8470
subst 8445 8446 7814 8452 8471
* 132 2054
* 436 8428
= 8474 2054
refl 8473
law 8476
subst 8475 2054 2643 8436 8477
* 7831 1
* 436 2807
= 8479 8480
spec 8466 436 8467
spec 8481 1 8482
subst 8442 8473 8443 8478 8483
subst 8442 8443 7814 8472 8484
refl 8426
law 8486
subst 8441 8425 7814 8485 8487
subst 8430 8431 7943 8439 8488
* 7939 1
+ 8479 2807
= 8490 8491
* 8092 1
* 7872 1
+ 8494 59
= 8493 8495
all 8496
spec 80 7813 1209
spec 8497 436 8498
spec 8492 1 8499
subst 8424 8426 7943 8489 8500
refl 8421
law 8502
subst 8423 8416 7943 8501 8503
+ 1 8418
= 8419 8505
refl 8417
law 8507
subst 8506 55 1 2677 8508
subst 8420 8421 7944 8504 8509
* 7940 1
+ 55 8490
= 8511 8512
spec 2688 7935 2689
spec 8513 1 8514
subst 8415 8417 7944 8510 8515
= 7805 64
subst 8517 6004 7936 8168 7808
subst 8412 8413 7944 8516 8518
refl 8409
law 8520
subst 8411 6603 7944 8519 8521
+ 1 7805
= 7811 8523
= 7802 1
= 7802 2504
= 7801 1
= 7801 70
refl 7795
law 8529
subst 8528 6004 7936 8168 8530
subst 8527 7970 7826 8015 8531
refl 7796
law 8533
subst 8526 7795 7826 8532 8534
subst 8525 7856 7819 7890 8535
+ 7796 6603
refl 8537
law 8538
subst 8524 7796 7819 8536 8539
subst 7812 8409 8184 8522 8540
subst 7812 8184 7822 8408 8541
subst 7812 7822 7789 8183 8542
subst 7804 6603 17 7810 8543
subst 7794 7796 580 7800 8544
mp 7790 7791 8545
intro 8546
mp 7787 1209 8547
intro 8548
gen 8549
mp 7782 1209 8550
intro 8551
dne 8552
mp 7779 1209 8553
intro 8554
gen 8555
mp 533 7774 8556
intro 8557
dne 8558
mp 547 7768 8559
intro 8560
intro 8561
intro 8562
gen 8563
gen 8564
gen 8565
gen 8566
gen 8567
mp 557 7761 8568
intro 8569
* 132 117
+ 8571 17
* 731 8572
+ 117 8573
= 8574 1
* 1 2639
* 17 117
* 1 8577
* 117 117
* 17 8579
* 1 8580
+ 17 8577
+ 5 8582
+ 8581 8583
+ 8578 8584
+ 8576 8585
+ 64 8586
* 5 8572
+ 8588 117
* 8589 626
+ 8590 17
= 1 8591
= 8591 1
+ 8581 8582
+ 8578 8594
+ 8576 8595
+ 64 8596
+ 8597 5
* 5 17
* 5 4019
* 117 132
* 5 8601
* 132 132
* 117 8603
* 5 8604
+ 117 8601
+ 8605 8606
+ 8602 8607
+ 8600 8608
+ 8599 8609
+ 8610 17
= 8611 1
+ 8596 5
+ 64 8613
+ 8609 17
+ 8599 8615
+ 8599 1
= 8616 8617
= 8615 1
+ 8595 5
+ 8576 8620
+ 8608 17
+ 8600 8622
+ 8600 1
= 8623 8624
= 8622 1
+ 8594 5
+ 8578 8627
+ 8607 17
+ 8602 8629
+ 8602 1
= 8630 8631
= 8629 1
+ 8582 5
+ 8581 8634
+ 8606 17
+ 8605 8636
+ 8605 1
= 8637 8638
= 8636 1
+ 5 8577
+ 17 8641
+ 117 25
+ 17 118
= 8643 8644
spec 2705 5 2706
spec 8645 8577 8646
+ 8577 5
+ 17 8648
+ 8601 17
+ 117 8650
= 8651 118
+ 8601 1
+ 1 8601
= 8653 8654
spec 15 8577 1209
spec 8655 5 8656
refl 8649
law 8658
subst 8652 8648 8641 8657 8659
+ 8606 1
+ 117 8653
= 8661 8662
spec 2724 8577 2725
spec 8663 5 8664
subst 8640 8649 8642 8660 8665
subst 8640 8642 8583 8647 8666
refl 8635
law 8668
subst 8639 8634 8583 8667 8669
+ 8607 1
+ 8605 8661
= 8671 8672
* 436 436
* 132 8674
* 17 8675
+ 8676 5
+ 8677 1
+ 8676 8
= 8678 8679
all 8680
spec 23 8581 1209
spec 8681 8582 8682
spec 8673 5 8683
subst 8633 8635 8584 8670 8684
refl 8628
law 8686
subst 8632 8627 8584 8685 8687
+ 8608 1
+ 8602 8671
= 8689 8690
* 17 7813
+ 8692 5
+ 8693 1
+ 8692 8
= 8694 8695
all 8696
spec 23 8578 1209
spec 8697 8594 8698
spec 8691 5 8699
subst 8626 8628 8585 8688 8700
refl 8621
law 8702
subst 8625 8620 8585 8701 8703
+ 8609 1
+ 8600 8689
= 8705 8706
* 117 436
* 17 8708
+ 8709 5
+ 8710 1
+ 8709 8
= 8711 8712
all 8713
spec 23 8576 1209
spec 8714 8595 8715
spec 8707 5 8716
subst 8619 8621 8586 8704 8717
refl 8614
law 8719
subst 8618 8613 8586 8718 8720
+ 8610 1
+ 8599 8705
= 8722 8723
+ 8648 1
+ 8577 8
= 8725 8726
all 8727
spec 23 64 1209
spec 8728 8596 8729
spec 8724 5 8730
subst 8612 8614 8587 8721 8731
= 8591 42
= 8590 1
+ 8578 17
+ 64 8735
* 8736 2487
+ 8602 117
+ 8599 8738
* 8739 2697
= 8740 1
+ 64 8576
+ 8742 8595
+ 8599 8600
+ 8744 1
+ 8599 8624
= 8745 8746
spec 8728 8576 8729
spec 8747 8595 8748
* 64 2487
* 8735 2487
+ 8750 8751
* 8599 2697
* 8738 2697
+ 8753 8754
= 8755 1
+ 8742 8751
+ 8744 8754
= 8758 8745
= 8754 1
+ 8578 8581
+ 8761 8582
+ 8602 8605
+ 8763 1
+ 8602 8638
= 8764 8765
spec 8697 8581 8698
spec 8766 8582 8767
* 8578 2487
* 17 2487
+ 8769 8770
* 8602 2697
* 117 2697
+ 8772 8773
= 8774 1
+ 8761 8770
+ 8763 8773
= 8777 8764
= 8773 1
+ 7982 8577
* 117 51
+ 8781 8601
= 8782 8654
spec 53 17 1209
refl 8780
law 8785
subst 8783 7982 17 8784 8786
* 117 303
+ 8781 325
= 8788 8789
* 132 8
+ 3217 2011
= 8791 8792
all 8793
spec 74 17 1209
spec 8794 51 8795
spec 8790 117 8796
subst 8779 8780 8582 8787 8797
refl 8776
law 8799
subst 8778 8770 8582 8798 8800
+ 1 8773
= 8774 8802
= 8772 1
* 8578 51
* 8578 117
+ 8805 8806
* 8602 51
* 8602 132
+ 8808 8809
= 8810 1
+ 8578 8806
+ 8602 8809
= 8813 8631
= 8809 1
* 8577 117
* 1 8816
* 8601 132
* 5 8818
= 8819 59
* 8601 1
* 117 2011
= 8821 8822
* 3217 1
* 132 59
= 8824 8825
all 8826
spec 86 17 1209
spec 8827 117 8828
spec 8823 117 8829
refl 8817
law 8831
subst 8820 8816 8580 8830 8832
* 8602 1
* 5 8821
= 8834 8835
spec 85 8577 8450
spec 8836 117 8837
subst 8815 8817 8581 8833 8838
refl 8812
law 8840
subst 8814 8806 8581 8839 8841
+ 1 8809
= 8810 8843
spec 53 8578 1209
refl 8807
law 8846
subst 8844 8805 8578 8845 8847
subst 8811 8812 8761 8842 8848
* 8602 303
+ 8808 8834
= 8850 8851
* 8692 8
* 8692 5
* 8692 1
+ 8854 8855
= 8853 8856
all 8857
spec 74 8578 1209
spec 8858 51 8859
spec 8852 117 8860
subst 8804 8807 8761 8849 8861
refl 8771
law 8863
subst 8803 8769 8761 8862 8864
subst 8775 8776 8762 8801 8865
* 8738 1
+ 8834 325
= 8867 8868
* 8693 1
+ 8855 59
= 8870 8871
all 8872
spec 80 8578 1209
spec 8873 17 8874
spec 8869 2487 8875
subst 8760 8771 8762 8866 8876
subst 8760 8762 8595 8768 8877
refl 8757
law 8879
subst 8759 8751 8595 8878 8880
+ 1 8754
= 8755 8882
= 8753 1
* 64 51
* 64 117
+ 8885 8886
* 8599 51
* 8599 132
+ 8888 8889
= 8890 1
+ 64 8886
+ 8599 8889
= 8893 8617
* 8599 1
* 5 70
= 8895 8896
spec 85 5 8450
spec 8897 117 8898
refl 8892
law 8900
subst 8894 8886 8576 8899 8901
+ 1 8889
= 8890 8903
spec 53 64 1209
refl 8887
law 8906
subst 8904 8885 64 8905 8907
subst 8891 8892 8742 8902 8908
* 8599 303
+ 8888 8895
= 8910 8911
* 8577 8
* 8577 5
* 8577 1
+ 8914 8915
= 8913 8916
all 8917
spec 74 64 1209
spec 8918 51 8919
spec 8912 117 8920
subst 8884 8887 8742 8909 8921
refl 8752
law 8923
subst 8883 8750 8742 8922 8924
subst 8756 8757 8743 8881 8925
* 8739 1
+ 8895 8867
= 8927 8928
* 8648 1
+ 8915 59
= 8930 8931
all 8932
spec 80 64 1209
spec 8933 8735 8934
spec 8929 2487 8935
subst 8741 8752 8743 8926 8936
subst 8741 8743 8597 8749 8937
* 8736 370
* 8739 626
= 8940 8927
refl 8939
law 8942
subst 8941 370 2487 4210 8943
* 1 626
= 8590 8945
= 8589 1
+ 64 8578
+ 8948 17
+ 8599 8602
+ 8950 1
+ 8599 8631
= 8951 8952
spec 8728 8578 8729
spec 8953 17 8954
= 8589 5702
= 8588 1
* 1 8641
* 5 25
+ 8599 59
= 8959 8960
spec 73 5 2773
spec 8961 8577 8962
= 8588 59
= 8572 1
= 8572 42
spec 4027 17 4028
refl 513
law 8968
subst 8966 420 8577 8967 8969
subst 8965 8648 8641 8657 8970
refl 516
law 8972
subst 8964 513 8641 8971 8973
subst 8957 8958 8948 8963 8974
refl 517
law 8976
subst 8956 516 8948 8975 8977
subst 8947 8949 8736 8955 8978
refl 518
law 8980
subst 8946 517 8736 8979 8981
subst 8734 8939 8737 8944 8982
subst 8734 8737 8597 8938 8983
refl 519
law 8985
subst 8733 518 8597 8984 8986
subst 8593 8598 8587 8732 8987
subst 8592 519 8587 8988 8986
+ 8581 8641
+ 8578 8990
+ 8576 8991
+ 64 8992
+ 17 8993
+ 17 8601
+ 8605 8995
+ 8602 8996
+ 8600 8997
+ 8599 8998
+ 117 8999
= 9000 1
+ 17 8992
+ 64 9002
+ 117 8998
+ 8599 9004
= 9005 8617
= 9004 1
+ 17 8991
+ 8576 9008
+ 117 8997
+ 8600 9010
= 9011 8624
= 9010 1
+ 17 8990
+ 8578 9014
+ 117 8996
+ 8602 9016
= 9017 8631
= 9016 1
+ 8581 8642
+ 117 8995
+ 8605 9021
= 9022 8638
refl 9020
law 9024
subst 9023 8642 8583 8647 9025
+ 117 8638
+ 8605 118
= 9027 9028
spec 2705 8581 2706
spec 9029 8641 9030
subst 9019 9020 8584 9026 9031
refl 9015
law 9033
subst 9018 9014 8584 9032 9034
+ 117 8631
+ 8602 118
= 9036 9037
spec 2705 8578 2706
spec 9038 8990 9039
subst 9013 9015 8585 9035 9040
refl 9009
law 9042
subst 9012 9008 8585 9041 9043
+ 117 8624
+ 8600 118
= 9045 9046
spec 2705 8576 2706
spec 9047 8991 9048
subst 9007 9009 8586 9044 9049
refl 9003
law 9051
subst 9006 9002 8586 9050 9052
+ 117 8617
+ 8599 118
= 9054 9055
spec 2705 64 2706
spec 9056 8992 9057
subst 9001 9003 8587 9053 9058
= 8574 118
= 8573 1
+ 1 2652
+ 51 9062
* 9063 8641
* 5 132
+ 5 9065
+ 51 9066
* 9067 8995
= 9068 1
+ 8576 8761
+ 64 9070
+ 8641 9071
+ 8600 8763
+ 8599 9073
+ 8995 9074
= 9075 1
+ 8581 8577
+ 8578 9077
+ 8576 9078
+ 64 9079
+ 5 9080
+ 8605 8601
+ 8602 9082
+ 8600 9083
+ 8599 9084
+ 17 9085
= 9086 1
+ 5 9079
+ 64 9088
+ 17 9084
+ 8599 9090
= 9091 8617
= 9090 1
+ 5 9078
+ 8576 9094
+ 17 9083
+ 8600 9096
= 9097 8624
= 9096 1
+ 5 9077
+ 8578 9100
+ 17 9082
+ 8602 9102
= 9103 8631
+ 17 8638
+ 8605 25
= 9105 9106
spec 2495 8581 2496
spec 9107 8577 9108
refl 9101
law 9110
subst 9104 9100 8990 9109 9111
+ 17 8631
+ 8602 25
= 9113 9114
spec 2495 8578 2496
spec 9115 9077 9116
subst 9099 9101 8991 9112 9117
refl 9095
law 9119
subst 9098 9094 8991 9118 9120
+ 17 8624
+ 8600 25
= 9122 9123
spec 2495 8576 2496
spec 9124 9078 9125
subst 9093 9095 8992 9121 9126
refl 9089
law 9128
subst 9092 9088 8992 9127 9129
+ 17 8617
+ 8599 25
= 9131 9132
spec 2495 64 2496
spec 9133 9079 9134
subst 9087 9089 8993 9130 9135
+ 8577 9071
+ 5 9137
+ 8601 9074
+ 17 9139
= 9140 25
= 9139 1
+ 8577 9070
+ 64 9143
+ 8601 9073
+ 8599 9145
= 9146 8617
= 9145 1
+ 8577 8761
+ 8576 9149
+ 8601 8763
+ 8600 9151
= 9152 8624
= 9151 1
+ 8577 8581
+ 8578 9155
+ 8601 8605
+ 8602 9157
= 9158 8631
spec 8655 8581 8656
refl 9156
law 9161
subst 9159 9155 9077 9160 9162
+ 8601 8631
+ 8602 8653
= 9164 9165
+ 7813 8
+ 7813 1
+ 5 9168
= 9167 9169
all 9170
spec 34 8577 1209
spec 9171 8578 9172
spec 9166 8581 9173
subst 9154 9156 9078 9163 9174
refl 9150
law 9176
subst 9153 9149 9078 9175 9177
+ 8601 8624
+ 8600 8653
= 9179 9180
spec 9171 8576 9172
spec 9181 8761 9182
subst 9148 9150 9079 9178 9183
refl 9144
law 9185
subst 9147 9143 9079 9184 9186
+ 8601 8617
+ 8599 8653
= 9188 9189
spec 9171 64 9172
spec 9190 9070 9191
subst 9142 9144 9080 9187 9192
refl 9138
law 9194
subst 9141 9137 9080 9193 9195
+ 8995 1
+ 17 8653
= 9197 9198
spec 2515 8577 2516
spec 9199 9071 9200
subst 9076 9138 9081 9196 9201
subst 9076 9081 8993 9136 9202
* 51 8641
* 9062 8641
+ 9204 9205
* 51 8995
* 9066 8995
+ 9207 9208
= 9209 1
+ 8641 9205
+ 8995 9208
= 9212 9197
= 9208 1
+ 8576 8581
+ 8948 9215
+ 8600 8605
+ 8950 9217
= 9218 1
+ 8578 9215
+ 64 9220
+ 8602 9217
+ 8599 9222
= 9223 8617
+ 8602 8624
+ 8600 8631
= 9225 9226
+ 8692 1
+ 5 9228
= 8695 9229
all 9230
spec 34 8578 1209
spec 9231 8576 9232
spec 9227 8581 9233
refl 9221
law 9235
subst 9224 9220 9070 9234 9236
spec 8953 9215 8954
subst 9219 9221 9071 9237 9238
* 2652 8641
+ 8958 9240
* 5 8995
* 9065 8995
+ 9242 9243
= 9244 1
+ 8948 9240
+ 8950 9243
= 9247 8951
= 9243 1
* 2652 5
* 2652 8577
+ 9250 9251
* 9065 17
* 9065 8601
+ 9253 9254
= 9255 1
+ 8576 9251
+ 8600 9254
= 9258 8624
= 9254 1
* 117 8577
* 1 9261
* 132 8601
* 5 9263
= 9264 59
= 9263 1
* 420 117
* 8571 132
= 9268 2613
refl 9267
law 9270
subst 9269 420 8577 8967 9271
= 1 9268
* 8571 1
* 132 325
= 9274 9275
all 8462
spec 86 117 1209
spec 9277 17 9278
spec 9276 117 9279
subst 9273 9267 9261 9280 9271
subst 9266 9267 8816 9272 9281
subst 9266 8816 8580 8830 9282
refl 9262
law 9284
subst 9265 9261 8580 9283 9285
* 9065 1
* 5 2011
= 9287 9288
spec 85 117 8450
spec 9289 8577 9290
subst 9260 9262 8581 9286 9291
refl 9257
law 9293
subst 9259 9251 8581 9292 9294
+ 1 9254
= 9255 9296
= 9253 1
* 1 153
* 5 151
= 9300 59
refl 9299
law 9302
subst 9301 153 2639 4029 9303
spec 9289 5 9290
subst 9298 9299 8576 9304 9305
refl 9252
law 9307
subst 9297 9250 8576 9306 9308
subst 9256 9257 9215 9295 9309
* 9065 25
+ 9253 9287
= 9311 9312
* 17 436
* 9314 8
* 9314 5
* 9314 1
+ 9316 9317
= 9315 9318
all 9319
spec 74 2652 1209
spec 9320 5 9321
spec 9313 8577 9322
subst 9249 9252 9215 9310 9323
refl 9246
law 9325
subst 9248 9240 9215 9324 9326
+ 1 9243
= 9244 9328
refl 9241
law 9330
subst 9329 8958 8948 8963 9331
subst 9245 9246 9216 9327 9332
* 9066 1
+ 59 9287
= 9334 9335
spec 79 2652 8053
spec 9336 8641 9337
subst 9214 9241 9216 9333 9338
subst 9214 9216 9071 9239 9339
refl 9211
law 9341
subst 9213 9205 9071 9340 9342
+ 1 9208
= 9209 9344
= 9207 1
* 51 8577
+ 234 9347
* 51 8601
+ 1514 9349
= 9350 1
+ 5 9347
+ 17 9349
= 9353 25
spec 56 8577 1209
refl 9352
law 9356
subst 9354 9347 8577 9355 9357
+ 1 9349
= 9350 9359
refl 9348
law 9361
subst 9360 234 5 1490 9362
subst 9351 9352 8641 9358 9363
* 51 25
+ 1514 55
= 9365 9366
* 51 8
+ 234 55
= 9368 9369
all 9370
spec 74 51 1209
spec 9371 5 9372
spec 9367 8577 9373
subst 9346 9348 8641 9364 9374
refl 9206
law 9376
subst 9345 9204 8641 9375 9377
subst 9210 9211 9072 9343 9378
* 9067 1
+ 55 9334
= 9380 9381
spec 2688 9062 2689
spec 9382 8641 9383
subst 9069 9206 9072 9379 9384
subst 9069 9072 8993 9203 9385
* 9063 513
* 9067 8572
= 9388 9380
refl 9387
law 9390
subst 9389 513 8641 8971 9391
* 1 8572
= 8573 9393
= 731 1
+ 9062 51
+ 9066 51
= 9397 1
+ 51 2652
+ 1 9399
+ 5 303
+ 51 8
= 9401 9402
spec 34 1 1209
spec 33 51 9404
spec 9403 2652 9405
+ 2652 51
+ 1 9407
+ 9065 51
+ 5 9409
= 9410 8
+ 9065 1
+ 1 9065
= 9412 9413
spec 15 2652 1209
spec 9414 51 9415
refl 9408
law 9417
subst 9411 9407 9399 9416 9418
+ 9066 1
+ 5 9412
= 9420 9421
spec 22 2652 7929
spec 9422 51 9423
subst 9398 9408 9400 9419 9424
subst 9398 9400 9063 9406 9425
s 9062
= 1 9397
+ 9062 0
s 9429
+ 9066 0
s 9431
= 9432 198
add0 9062
law 9434
refl 9430
law 9436
subst 9433 9429 9062 9435 9437
addS 9062 0
law 9439
subst 9398 9430 9427 9438 9440
refl 9396
law 9442
subst 9428 9396 9427 9441 9443
= 731 198
= 633 1
* 2487 1
* 2697 5
= 9448 1
+ 55 325
+ 234 3217
= 9451 1
+ 1 325
+ 5 3217
= 9454 8
spec 4027 1 4028
refl 9453
law 9457
subst 9455 325 2652 9456 9458
+ 1 3217
= 9451 9460
refl 9450
law 9462
subst 9461 55 1 2677 9463
subst 9452 9453 9062 9459 9464
spec 4186 1 4187
subst 9449 9450 9062 9465 9466
= 633 64
refl 375
law 9469
subst 9468 370 2487 4210 9470
subst 9446 9447 9062 9467 9471
refl 512
law 9473
subst 9445 375 9062 9472 9474
subst 9395 9427 9396 9444 9475
subst 9395 9396 9063 9426 9476
refl 514
law 9478
subst 9394 512 9063 9477 9479
subst 9061 9387 9064 9392 9480
subst 9061 9064 8993 9386 9481
refl 515
law 9483
subst 9060 514 8993 9482 9484
subst 8575 8994 8587 9059 9485
subst 8575 8587 519 8989 9486
gen 9487
gen 9488
gen 9489
gen 9490
mp 524 8570 9491
intro 9492
imp 491 7343
all 9494
imp 9495 89
all 9496
imp 9497 89
imp 209 9498
all 9499
spec 9499 1 1209
spec 97 1 1209
mp 97 9501 9502
intro 9503
imp 374 7343
all 9505
imp 9506 89
all 9507
imp 9508 89
imp 224 9509
imp 9499 9510
all 9511
= 7 0
imp 9513 89
all 9514
imp 9515 89
imp 9516 502
all 9517
imp 9518 89
all 9519
imp 9520 89
imp 102 9521
ind 9499
* 6 117
s 9524
* 9525 1
* 254 0
s 9527
= 9526 9528
imp 9529 89
all 9530
imp 9531 89
imp 9516 9532
all 9533
spec 9519 0 1209
spec 186 1 1209
imp 102 191
imp 252 9537
= 730 17
imp 9539 89
all 9540
imp 9541 89
imp 113 1469
imp 9542 9543
all 9544
spec 130 198 1209
spec 9545 0 9546
spec 9538 1 9547
mp 9516 9548 1209
mp 102 9549 3229
mp 185 9536 9550
intro 9551
dne 9552
intro 9553
gen 9554
mp 9534 9535 9555
intro 9556
intro 9557
mp 9522 9523 9558
spec 6562 5 6563
mp 107 9560 6565
mp 224 9561 1209
mp 209 1209 9562
= 7 626
imp 9564 89
all 9565
imp 9566 89
* 6039 17
s 9568
= 7353 9569
imp 9570 89
all 9571
imp 9572 89
imp 9567 9573
all 9574
imp 9575 89
all 9576
imp 9577 89
* 452 5
= 9579 7556
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
= 118 117
imp 9586 89
all 9587
imp 9588 89
* 582 5
= 9590 7567
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 7334 9597
imp 7504 9598
imp 6037 9599
imp 6030 9600
imp 5594 6087
imp 316 9602
all 9603
* 750 5
s 7592
= 9605 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 224 9613
imp 6168 9614
imp 9604 9615
imp 6083 9616
all 9617
= 303 587
imp 9619 89
all 9620
imp 9621 89
= 59 755
imp 9623 89
all 9624
imp 9625 89
imp 435 9626
imp 316 9627
all 9628
* 783 5
* 5308 1
s 9631
= 9630 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 224 9639
imp 447 9640
imp 9629 9641
imp 9622 9642
all 9643
all 9644
spec 468 117 1209
spec 9645 17 9646
spec 9618 17 9647
spec 9601 5 9648
mp 431 9649 1209
mp 443 9650 1209
spec 97 17 1209
mp 9589 9651 9652
mp 805 9653 1209
= 7 628
imp 9655 89
all 9656
imp 9657 89
* 7697 17
s 9659
= 7729 9660
imp 9661 89
all 9662
imp 9663 89
imp 9658 9664
all 9665
imp 9666 89
all 9667
imp 9668 89
= 7 838
imp 9670 89
all 9671
imp 9672 89
* 6312 1
* 6343 17
s 9675
= 9674 9676
imp 9677 89
all 9678
imp 9679 89
imp 9673 9680
all 9681
imp 9682 89
all 9683
imp 9684 89
* 132 9660
+ 9686 17
* 7697 9687
s 9688
= 7729 9689
imp 9690 89
all 9691
imp 9692 89
imp 9658 9693
all 9694
* 17 7556
+ 9696 1
spec 9683 9697 1209
* 783 1
= 9699 5
imp 9700 89
all 9701
imp 9702 89
s 7805
* 7402 9704
* 117 9704
+ 9706 5
* 6039 9707
s 9708
= 1 9689
* 7697 1
s 9711
* 132 9712
+ 9713 1
* 7697 9714
s 9715
* 7699 9712
= 9716 9717
* 6343 1
s 9719
* 5 9720
+ 9721 1
* 6343 9722
s 9723
* 6343 5
s 9725
* 9726 9720
= 9724 9727
all 9728
spec 479 6039 1209
spec 9729 117 9730
spec 9718 5 9731
refl 9709
law 9733
subst 9710 9709 9705 9732 9734
= 1 132
imp 9736 89
* 7699 9660
= 7729 9738
imp 9739 89
all 9740
imp 9741 89
* 6343 436
s 9743
= 9699 9744
imp 9745 89
all 9746
imp 9747 89
* 9744 5
= 9699 9749
imp 9750 89
all 9751
imp 9752 89
imp 9748 9753
= 7649 17
imp 9755 89
all 9756
imp 9757 89
= 7649 69
imp 9759 89
all 9760
imp 9761 89
imp 9758 9762
all 9763
* 198 580
s 9765
spec 336 9766 1209
spec 9764 7402 9767
spec 9754 9704 9768
= 7 436
imp 9770 89
all 9771
imp 9772 89
= 9674 9744
imp 9774 89
all 9775
imp 9776 89
imp 7726 9777
spec 9778 1 1209
spec 215 1 1209
spec 214 132 9780
spec 339 1 1209
spec 338 132 9782
mp 9658 9783 1209
mp 5451 9781 9784
mp 9737 9785 1209
mp 9773 9779 9786
mp 7733 9769 9787
mp 9742 1209 9788
intro 9789
* 6343 117
s 9791
* 9744 9792
= 9674 9793
imp 9794 89
all 9795
imp 9796 89
subst 1311 1 132 1209 1316
* 838 755
s 9799
* 9800 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
* 9704 7402
= 1 9738
* 7699 1
* 1 7699
= 9808 9809
spec 66 7402 1209
spec 9810 9704 9811
refl 9705
law 9813
subst 9807 9705 9806 9812 9814
* 5278 1
= 9816 9660
imp 9817 89
all 9818
imp 9819 89
= 9801 9792
imp 9821 89
all 9822
imp 9823 89
* 9792 5
= 9801 9825
imp 9826 89
all 9827
imp 9828 89
imp 9824 9829
* 1267 788
s 9831
* 9832 1
= 9833 17
imp 9834 89
all 9835
imp 9836 89
= 9833 69
imp 9838 89
all 9839
imp 9840 89
imp 9837 9841
all 9842
spec 336 5249 1209
spec 9843 9704 9844
spec 9830 7402 9845
* 5249 17
= 9847 9704
spec 9818 17 1209
mp 9848 9849 1209
intro 9850
mp 9820 9846 9851
subst 9805 9806 9705 9815 9852
subst 9797 132 1 9798 9853
mp 9742 1209 9854
intro 9855
mp 9737 9790 9856
intro 9857
dne 9858
subst 9703 9705 9709 9735 9859
intro 9860
gen 9861
mp 9695 9698 9862
intro 9863
mp 9685 1209 9864
intro 9865
gen 9866
mp 9582 1209 9867
intro 9868
dne 9869
mp 9669 1209 9870
intro 9871
gen 9872
mp 9585 9654 9873
intro 9874
dne 9875
mp 9578 1209 9876
intro 9877
gen 9878
mp 9497 9563 9879
intro 9880
dne 9881
intro 9882
intro 9883
gen 9884
mp 9512 9559 9885
mp 9500 9504 9886
intro 9887
intro 9888
gen 9889
gen 9890
mp 511 9493 9891
intro 9892
* 17 3981
+ 9894 5
* 117 9895
s 9896
= 9897 1
* 17 17
* 5 9899
* 1 9900
+ 2612 8599
+ 9901 9902
+ 51 9903
s 420
* 9905 3981
= 1 9906
= 9906 1
+ 51 8599
+ 51 2612
* 9909 9910
+ 51 8577
* 9912 4015
= 9913 1
+ 9901 8599
+ 9910 9915
* 5 8580
+ 9917 8577
+ 4015 9918
= 9919 1
+ 2612 9915
+ 51 9921
+ 2639 9918
+ 51 9923
= 9924 303
+ 9917 1
+ 2639 9926
+ 9917 2641
= 9927 9928
+ 4019 8
+ 5 4020
= 9930 9931
all 9932
spec 34 2612 1209
spec 9933 9901 9934
spec 9929 8599 9935
refl 9922
law 9937
subst 9925 9921 9903 9936 9938
+ 4015 1
+ 51 2641
= 9940 9941
+ 2547 1
= 9943 9402
all 9944
spec 23 51 1209
spec 9945 2612 9946
spec 9942 9915 9947
subst 9920 9922 9904 9939 9948
* 51 9910
* 8599 9910
+ 9950 9951
* 51 4015
* 8577 4015
+ 9953 9954
= 9955 1
+ 9910 9951
+ 4015 9954
= 9958 9940
= 9954 1
+ 8599 9901
+ 8577 1
+ 1 8577
= 9962 9963
spec 15 8599 1209
spec 9964 9901 9965
* 8599 2612
+ 8888 9967
* 8577 51
* 8577 2639
+ 9969 9970
= 9971 1
+ 8599 9967
+ 8577 9970
= 9974 9962
= 9970 1
* 1 9899
* 5 9977
* 5 8579
* 17 9979
= 9980 1
* 64 9899
spec 8897 9899 8898
* 59 9899
* 69 8579
* 1 8579
= 9985 9986
= 70 2612
spec 66 5 1209
spec 9988 1 9989
refl 9984
law 9991
subst 9987 59 64 9990 9992
= 1 9985
* 153 1
* 117 59
= 9995 9996
all 9997
spec 86 5 1209
spec 9998 1 9999
spec 84 9899 10000
subst 9994 9984 9978 10001 9992
subst 9981 9984 9982 9993 10002
subst 9981 9982 9901 9983 10003
* 17 2612
* 5 10005
* 117 2639
* 17 10007
= 10008 70
= 10007 1
* 2612 17
* 2639 1
* 5 325
= 10012 10013
spec 85 17 8450
spec 10014 17 10015
* 70 17
* 153 117
= 10018 2652
refl 10017
law 10020
subst 10019 70 2612 2655 10021
= 1 10018
spec 8827 1 8828
spec 9997 17 10024
subst 10023 10017 10005 10025 10021
subst 10010 10017 10011 10022 10026
subst 10010 10011 9977 10016 10027
refl 10006
law 10029
subst 10009 10005 9977 10028 10030
* 17 325
= 8915 10032
spec 9998 17 9999
spec 10033 2612 10034
subst 9976 10006 9978 10031 10035
subst 9976 9978 9901 10004 10036
refl 9973
law 10038
subst 9975 9967 9901 10037 10039
+ 1 9970
= 9971 10041
spec 53 8599 1209
refl 9968
law 10044
subst 10042 8888 8599 10043 10045
subst 9972 9973 9961 10040 10046
* 8577 303
+ 9969 8915
= 10048 10049
* 8601 8
* 8601 5
+ 10052 8821
= 10051 10053
all 10054
spec 74 8599 1209
spec 10055 51 10056
spec 10050 2612 10057
subst 9960 9968 9961 10047 10058
subst 9960 9961 9915 9966 10059
refl 9957
law 10061
subst 9959 9951 9915 10060 10062
+ 1 9954
= 9955 10064
= 9953 1
* 51 2612
+ 1411 10067
* 51 2639
+ 1411 10069
= 10070 1
+ 51 10067
+ 51 10069
= 10073 303
spec 56 2612 1209
refl 10072
law 10076
subst 10074 10067 2612 10075 10077
+ 1 10069
= 10070 10079
refl 10068
law 10081
subst 10080 1411 51 1412 10082
subst 10071 10072 9910 10078 10083
* 51 303
+ 1411 55
= 10085 10086
spec 9371 51 9372
spec 10087 2612 10088
subst 10066 10068 9910 10084 10089
refl 9952
law 10091
subst 10065 9950 9910 10090 10092
subst 9956 9957 9916 10063 10093
* 9912 1
+ 55 8915
= 10095 10096
spec 2688 8599 2689
spec 10097 9910 10098
subst 9914 9952 9916 10094 10099
subst 9914 9916 9904 9949 10100
* 9909 470
* 9912 3981
= 10103 10095
= 3981 1
+ 2612 51
+ 1 2639
= 2641 10107
spec 15 2612 1209
spec 10108 51 10109
s 2612
= 1 4018
= 4018 1
+ 2612 0
s 10114
= 4040 198
add0 2612
law 10117
refl 10115
law 10119
subst 10116 10114 2612 10118 10120
addS 2612 0
law 10122
subst 10113 10115 10111 10121 10123
refl 10106
law 10125
subst 10112 10106 10111 10124 10126
= 3981 198
refl 470
law 10129
subst 10128 70 2612 2655 10130
subst 10105 10111 10106 10127 10131
subst 10105 10106 9910 10110 10132
refl 10102
law 10134
subst 10104 470 9910 10133 10135
* 1 3981
= 9906 10137
= 9905 1
+ 8599 51
spec 9964 51 9965
s 8599
+ 8577 51
= 1 10143
= 10143 1
+ 8599 0
s 10146
+ 8577 0
s 10148
= 10149 198
add0 8599
law 10151
refl 10147
law 10153
subst 10150 10146 8599 10152 10154
addS 8599 0
law 10156
subst 10145 10147 10142 10155 10157
refl 10140
law 10159
subst 10144 10140 10142 10158 10160
= 9905 198
spec 2653 5 2654
refl 475
law 10164
subst 10162 69 8599 10163 10165
subst 10139 10142 10140 10161 10166
subst 10139 10140 9909 10141 10167
refl 476
law 10169
subst 10138 475 9909 10168 10170
subst 9908 10102 9911 10136 10171
subst 9908 9911 9904 10101 10172
subst 9907 476 9904 10173 10170
+ 9903 51
+ 2639 8577
+ 9917 10176
+ 10177 51
= 10178 1
+ 51 9902
+ 9901 10180
+ 9917 303
+ 51 9926
= 10182 10183
* 17 8604
+ 10185 8
+ 10185 1
+ 5 10187
= 10186 10188
all 10189
spec 34 9901 1209
spec 10190 51 10191
spec 10184 9902 10192
+ 9902 51
+ 9901 10194
+ 10176 51
+ 9917 10196
= 10197 9926
= 10196 1
+ 2612 9909
+ 2639 303
= 10201 9941
spec 9933 51 9934
spec 10202 8599 10203
+ 2612 10140
+ 2639 10143
= 10206 2641
refl 10205
law 10208
subst 10207 10140 9909 10141 10209
+ 10176 1
+ 2639 9962
= 10211 10212
+ 4019 5
+ 10214 1
= 10215 9930
all 10216
spec 23 2612 1209
spec 10217 8599 10218
spec 10213 51 10219
subst 10199 10205 10200 10210 10220
subst 10199 10200 10180 10204 10221
refl 10195
law 10223
subst 10198 10194 10180 10222 10224
+ 10177 1
+ 9917 10211
= 10226 10227
+ 10185 5
+ 10229 1
= 10230 10186
all 10231
spec 23 9901 1209
spec 10232 9902 10233
spec 10228 51 10234
subst 10179 10195 10181 10225 10235
subst 10179 10181 9904 10193 10236
s 9903
= 1 10178
+ 9903 0
s 10240
+ 10177 0
s 10242
= 10243 198
add0 9903
law 10245
refl 10241
law 10247
subst 10244 10240 9903 10246 10248
addS 9903 0
law 10250
subst 10179 10241 10238 10249 10251
refl 10175
law 10253
subst 10239 10175 10238 10252 10254
= 9897 198
= 9896 1
* 1 8599
+ 10258 5
+ 1 10259
* 17 10260
* 5 8577
+ 10262 17
+ 5 10263
* 117 10264
= 10265 1
* 17 10259
+ 70 10267
* 117 10263
+ 153 10269
= 10270 1
+ 2612 10267
+ 2639 10269
= 10273 2641
= 10269 1
* 17 10258
+ 10276 69
* 117 10262
+ 10278 420
= 10279 1
+ 9901 69
+ 9917 420
= 10282 9926
refl 10281
law 10284
subst 10283 69 8599 10163 10285
+ 1 420
= 10279 10287
= 10278 1
* 17 8599
* 1 10290
* 5 9261
= 10292 59
= 9261 1
* 8599 17
spec 10033 17 10034
* 69 17
= 9267 2652
refl 10297
law 10299
subst 10298 69 8599 10163 10300
= 1 9267
* 420 1
* 117 70
= 10303 10304
spec 8827 5 8828
spec 10305 17 10306
subst 10302 10297 10290 10307 10300
subst 10294 10297 10295 10301 10308
subst 10294 10295 9900 10296 10309
refl 10291
law 10311
subst 10293 10290 9900 10310 10312
* 2612 8599
spec 10014 8599 10015
* 70 8599
* 153 8577
= 10317 8578
refl 10316
law 10319
subst 10318 70 2612 2655 10320
= 1 10317
spec 9997 8599 10024
subst 10322 10316 10276 10323 10320
subst 10289 10316 10314 10321 10324
subst 10289 10314 10291 10315 10325
subst 10289 10291 9901 10313 10326
refl 10277
law 10328
subst 10288 10276 9901 10327 10329
subst 10280 10281 9915 10286 10330
+ 10262 1
* 117 10332
+ 10278 325
= 10333 10334
spec 8794 10258 8795
spec 10335 5 10336
subst 10275 10277 9915 10331 10337
refl 10272
law 10339
subst 10274 10267 9915 10338 10340
+ 1 10269
= 10270 10342
refl 10268
law 10344
subst 10343 70 2612 2655 10345
subst 10271 10272 9921 10341 10346
spec 8794 1 8795
spec 7995 10259 10348
subst 10266 10268 9921 10347 10349
subst 10266 9921 9903 9936 10350
= 9896 325
= 9895 1
+ 10259 1
+ 10263 5
= 10355 1
+ 10258 13
+ 10262 8
+ 5 10332
= 10358 10359
* 17 8601
+ 10361 8
+ 10361 1
+ 5 10363
= 10362 10364
all 10365
spec 34 10258 1209
spec 10366 1 10367
spec 10360 5 10368
+ 10258 8
+ 10262 18
= 10371 10332
refl 10370
law 10373
subst 10372 8 13 8173 10374
+ 10263 1
+ 10262 25
= 10376 10377
+ 10361 5
+ 10379 1
= 10380 10362
all 10381
spec 23 10258 1209
spec 10382 5 10383
spec 10378 1 10384
subst 10356 10370 10357 10375 10385
subst 10356 10357 10260 10369 10386
= 9895 13
= 9894 1
* 5 9910
* 17 4015
= 10391 1
+ 5 10258
spec 2572 10258 2573
* 5 2612
+ 2763 10395
* 17 2639
+ 7982 10397
= 10398 1
+ 5 10395
+ 17 10397
= 10401 25
= 10397 1
* 64 17
spec 8897 17 8898
* 59 17
* 69 117
= 10407 2652
refl 10406
law 10409
subst 10408 59 64 9990 10410
= 1 10407
spec 84 17 10000
subst 10412 10406 10395 10413 10410
subst 10403 10406 10404 10411 10414
subst 10403 10404 10258 10405 10415
refl 10400
law 10417
subst 10402 10395 10258 10416 10418
+ 1 10397
= 10398 10420
refl 10396
law 10422
subst 10421 2763 5 8005 10423
subst 10399 10400 10393 10419 10424
spec 8012 2612 8013
subst 10392 10396 10393 10425 10426
subst 10392 10393 10259 10394 10427
= 9894 70
refl 471
law 10430
subst 10429 470 9910 10133 10431
subst 10389 10390 10259 10428 10432
refl 472
law 10434
subst 10388 471 10259 10433 10435
subst 10353 10354 10260 10387 10436
refl 473
law 10438
subst 10352 472 10260 10437 10439
subst 10257 10261 9903 10351 10440
refl 474
law 10442
subst 10256 473 9903 10441 10443
subst 9898 10238 10175 10255 10444
subst 9898 10175 9904 10237 10445
subst 9898 9904 476 10174 10446
gen 10447
gen 10448
gen 10449
mp 480 9893 10450
intro 10451
* 4617 5
* 5249 1
s 10454
= 10453 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
= 58 436
imp 10463 89
all 10464
spec 6036 198 1209
spec 307 1 1209
mp 307 10466 10467
= 118 132
imp 10469 89
all 10470
imp 10471 89
imp 700 191
imp 5888 10473
spec 9545 17 9546
spec 10474 117 10475
+ 198 5
= 10477 17
spec 489 5 1209
+ 6 17
= 10480 1
+ 51 13
+ 173 5
= 1 10483
= 10483 1
+ 2549 5
= 10486 1
+ 51 18
= 10488 303
refl 9402
law 10490
subst 10489 8 13 8173 10491
+ 2549 1
= 10493 2490
spec 9945 5 9946
spec 10494 1 10495
subst 10487 9402 10482 10492 10496
= 10483 13
refl 7
law 10499
subst 10498 6 2547 2593 10500
subst 10485 9943 10482 10497 10501
subst 10484 7 10482 10502 10500
+ 303 5
spec 9945 1 9946
spec 9944 5 10505
= 10480 42
= 6 1
spec 15 1 1209
spec 14 51 10509
= 1 2571
= 2571 1
+ 1 0
s 10513
= 2579 198
add0 1
law 10516
refl 10514
law 10518
subst 10515 10513 1 10517 10519
addS 1 0
law 10521
subst 10512 10514 198 10520 10522
refl 4025
law 10524
subst 10511 4025 198 10523 10525
subst 10508 4025 303 10510 10526
refl 10477
law 10528
subst 10507 198 303 10527 10529
subst 10481 10504 10482 10506 10530
subst 10481 10482 7 10503 10531
subst 10481 7 17 1209 10532
mp 10478 10479 10533
intro 10534
mp 491 10476 10535
mp 10472 10536 1209
mp 7334 10468 10537
* 6190 5
s 9816
= 10539 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
* 4617 1
* 4616 4616
* 4616 10549
s 10550
= 10548 10551
imp 10552 89
all 10553
= 303 4616
imp 10555 89
all 10556
imp 10557 89
spec 418 448 1209
spec 3309 436 3310
mp 3299 10560 3312
mp 6083 10561 1209
mp 10558 10559 10562
* 628 755
s 10564
* 10565 5
s 9801
= 10566 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
* 626 6189
* 3938 10575
+ 10576 5
* 6190 10577
= 10578 10540
imp 10579 89
all 10580
imp 10581 89
* 370 4616
* 2111 10583
+ 10584 1
spec 10572 10585 1209
* 4617 10585
* 5249 10584
s 10588
= 10587 10589
spec 10580 10584 1209
= 10578 1
* 4617 10584
+ 10593 10548
* 6190 10576
+ 10595 10539
= 10596 1
+ 10593 10551
* 6189 6189
* 6189 10599
s 10600
+ 10595 10601
= 10602 1
* 581 10584
s 10604
+ 10593 10605
* 5187 10576
s 10607
+ 10595 10608
= 10609 1
+ 4617 581
* 10611 10584
s 10612
+ 6190 5187
* 10614 10576
s 10615
* 1 10576
s 10617
= 10616 10618
= 1 5278
= 5278 1
+ 370 173
* 10622 580
s 10623
+ 626 370
* 10625 587
s 10626
= 10627 1
+ 4616 581
s 10629
= 1 10614
+ 6190 1
+ 6189 1
s 10633
= 10632 10634
spec 11 4616 1209
spec 10635 581 10636
refl 10611
law 10638
subst 10631 10611 10630 10637 10639
= 10627 198
* 10625 1
+ 636 375
= 10642 10643
+ 628 5
* 10645 1
+ 3050 59
= 10646 10647
all 10648
spec 80 370 1209
spec 10649 173 10650
spec 10644 580 10651
refl 10624
law 10653
subst 10641 10623 10629 10652 10654
subst 10628 10630 10611 10640 10655
* 1 587
s 10657
= 5278 10658
+ 370 17
s 10660
= 1 10625
addS 370 17
law 10663
refl 10622
law 10665
subst 10662 10622 10661 10664 10666
= 628 198
+ 626 117
= 1 10669
refl 10660
law 10671
subst 10670 10660 132 1209 10672
refl 626
law 10674
subst 10668 132 10660 10673 10675
subst 8144 10661 10622 10667 10676
refl 5249
law 10678
subst 10659 626 10622 10677 10679
subst 10621 10624 10611 10656 10680
subst 10620 5249 10611 10681 10679
refl 10613
law 10683
subst 10619 10611 5249 10682 10684
+ 10593 10604
s 10686
+ 10595 10607
s 10688
= 10689 198
= 1 10615
* 10614 1
* 6190 1
* 5187 1
+ 10693 10694
= 10692 10695
+ 10565 5
* 10697 1
* 10565 1
+ 10699 59
= 10698 10700
all 10701
spec 80 4617 1209
spec 10702 581 10703
spec 10696 10584 10704
refl 10612
law 10706
subst 10691 10612 10686 10705 10707
refl 10687
law 10709
subst 10690 10686 10612 10708 10710
addS 10593 10604
law 10712
subst 10610 10687 10613 10711 10713
subst 10610 10613 10589 10685 10714
+ 10595 198
= 10602 10716
= 1 10607
= 10607 1
* 173 2111
* 580 10583
* 10720 10721
* 587 10575
* 1 10723
= 10724 10600
* 370 3938
= 1 10726
= 10726 1
* 370 268
* 626 1447
= 10730 636
refl 10729
law 10732
subst 10731 268 580 1209 10733
+ 10262 2639
+ 8599 10735
+ 5 10736
= 1 10730
= 10730 1
+ 5 8599
* 2487 10740
* 2697 8582
= 10742 1
+ 10740 10735
+ 8582 1
+ 17 9962
= 10745 10746
spec 2515 8599 2516
spec 10747 10735 10748
* 51 10740
* 117 10740
+ 10750 10751
* 51 8582
* 132 8582
+ 10753 10754
= 10755 1
+ 10740 10751
+ 8582 10754
= 10758 10745
= 10754 1
+ 2639 10262
spec 4022 10262 4023
* 117 8599
+ 153 10763
* 132 8577
+ 151 10765
= 10766 1
+ 2639 10763
+ 4019 10765
= 10769 4020
= 10765 1
* 5 420
* 17 8571
= 10773 70
refl 10772
law 10775
subst 10774 420 8577 8967 10776
* 2639 17
* 4019 1
* 17 2011
= 10779 10780
spec 9998 117 9999
spec 10781 17 10782
* 153 17
* 151 117
= 10785 2652
refl 10784
law 10787
subst 10786 153 2639 4029 10788
= 1 10785
* 151 1
* 132 70
= 10791 10792
spec 9277 5 9278
spec 10793 17 10794
subst 10790 10784 10763 10795 10788
subst 10771 10784 10778 10789 10796
subst 10771 10778 10772 10783 10797
subst 10771 10772 10262 10777 10798
refl 10768
law 10800
subst 10770 10763 10262 10799 10801
+ 1 10765
= 10766 10803
refl 10764
law 10805
subst 10804 153 2639 4029 10806
subst 10767 10768 10761 10802 10807
* 132 25
+ 151 2011
= 10809 10810
* 436 8
+ 2635 2054
= 10812 10813
all 10814
spec 74 117 1209
spec 10815 5 10816
spec 10811 8599 10817
subst 10760 10764 10761 10808 10818
subst 10760 10761 10735 10762 10819
refl 10757
law 10821
subst 10759 10751 10735 10820 10822
+ 1 10754
= 10755 10824
= 10753 1
* 51 8599
+ 234 10827
+ 1514 9347
= 10829 1
+ 5 10827
+ 17 9347
= 10832 25
spec 56 8599 1209
refl 10831
law 10835
subst 10833 10827 8599 10834 10836
+ 1 9347
= 10829 10838
refl 10828
law 10840
subst 10839 234 5 1490 10841
subst 10830 10831 10740 10837 10842
spec 9367 8599 9373
subst 10826 10828 10740 10843 10844
refl 10752
law 10846
subst 10825 10750 10740 10845 10847
subst 10756 10757 10744 10823 10848
spec 4186 10740 4187
subst 10743 10752 10744 10849 10850
subst 10743 10744 10737 10749 10851
* 2487 268
* 2697 1447
= 10854 4184
= 1447 1
* 2549 5
* 2487 17
= 10858 1
+ 234 69
+ 1514 420
= 10861 1
+ 5 69
+ 17 420
= 10864 25
refl 10863
law 10866
subst 10865 69 8599 10163 10867
= 10861 10287
refl 10860
law 10870
subst 10869 234 5 1490 10871
subst 10862 10863 10740 10868 10872
= 9447 9450
spec 2688 17 2689
spec 10874 5 10875
subst 10859 10860 10740 10873 10876
= 1447 2612
= 370 1
spec 5703 51 5704
= 1 2499
= 2499 1
= 4195 198
refl 2580
law 10884
subst 10883 2301 17 2303 10885
addS 17 0
law 10887
subst 10882 2580 173 10886 10888
refl 2575
law 10890
subst 10881 2575 173 10889 10891
subst 10879 2575 2549 10880 10892
refl 268
law 10894
subst 10878 173 2549 10893 10895
subst 10856 10857 10740 10877 10896
refl 10853
law 10898
subst 10855 268 10740 10897 10899
* 1 1447
= 10730 10901
subst 10902 370 2487 4210 10733
subst 10739 10853 10741 10900 10903
subst 10739 10741 10737 10852 10904
subst 10738 10729 10737 10905 10733
* 2549 4163
+ 17 4019
* 2487 10908
= 10909 1
+ 8599 10262
+ 4163 10911
+ 8577 10361
+ 10908 10913
= 10914 1
+ 2639 10911
+ 5 10916
+ 4019 10913
+ 17 10918
= 10919 25
= 10918 1
+ 8599 10761
+ 4019 10361
+ 8577 10923
= 10924 9962
refl 10922
law 10926
subst 10925 10761 10735 10762 10927
+ 4019 9962
+ 8577 4020
= 10929 10930
+ 8708 8
+ 8708 1
+ 5 10933
= 10932 10934
all 10935
spec 34 2639 1209
spec 10936 8599 10937
spec 10931 10262 10938
subst 10921 10922 10736 10928 10939
refl 10917
law 10941
subst 10920 10916 10736 10940 10942
+ 10908 1
+ 17 4020
= 10944 10945
spec 2515 2639 2516
spec 10946 10911 10947
subst 10915 10917 10737 10943 10948
* 51 4163
* 17 4163
+ 10950 10951
* 51 10908
* 117 10908
+ 10953 10954
= 10955 1
+ 4163 10951
+ 10908 10954
= 10958 10944
= 10954 1
+ 69 10397
* 117 4019
+ 420 10962
= 10963 1
+ 8599 10397
+ 8577 10962
= 10966 9962
= 10962 1
* 8599 117
spec 10033 117 10034
* 420 132
= 10971 2613
refl 10407
law 10973
subst 10972 69 8599 10163 10974
= 1 10971
spec 10305 117 10306
subst 10976 10407 10397 10977 10974
subst 10968 10407 10969 10975 10978
subst 10968 10969 10262 10970 10979
refl 10965
law 10981
subst 10967 10397 10262 10980 10982
+ 1 10962
= 10963 10984
refl 10961
law 10986
subst 10985 69 8599 10163 10987
subst 10964 10965 10911 10983 10988
* 117 25
+ 420 325
= 10990 10991
spec 8794 5 8795
spec 10992 2639 10993
subst 10960 10961 10911 10989 10994
refl 10957
law 10996
subst 10959 10951 10911 10995 10997
+ 1 10954
= 10955 10999
= 10953 1
+ 234 10069
* 51 4019
+ 1514 11003
= 11004 1
+ 5 10069
+ 17 11003
= 11007 25
spec 56 2639 1209
refl 11006
law 11010
subst 11008 10069 2639 11009 11011
+ 1 11003
= 11004 11013
refl 11002
law 11015
subst 11014 234 5 1490 11016
subst 11005 11006 4163 11012 11017
spec 9367 2639 9373
subst 11001 11002 4163 11018 11019
refl 10952
law 11021
subst 11000 10950 4163 11020 11022
subst 10956 10957 10912 10998 11023
spec 10874 4163 10875
subst 10910 10952 10912 11024 11025
subst 10910 10912 10737 10949 11026
* 2549 2111
* 2487 3938
= 11029 9447
refl 11028
law 11031
subst 11030 2111 4163 4214 11032
* 1 3938
= 10726 11034
refl 10720
law 11036
subst 11035 173 2549 10893 11037
subst 10728 11028 10907 11033 11038
subst 10728 10907 10737 11027 11039
subst 10728 10737 10729 10906 11040
subst 10728 10729 4616 10734 11041
subst 10727 10720 4616 11042 11037
* 6189 1
= 11044 10600
= 1 10723
= 10723 1
* 580 370
* 11048 4616
* 587 626
* 11050 6189
* 1 6189
= 11051 11052
* 587 1
= 11054 10657
spec 66 580 1209
spec 11055 370 11056
refl 11049
law 11058
subst 11053 11048 4616 11057 11059
= 1 11051
* 11050 1
* 587 636
= 11062 11063
* 755 5
* 11065 1
* 755 59
= 11066 11067
all 11068
spec 86 580 1209
spec 11069 370 11070
spec 11064 4616 11071
subst 11061 11049 10721 11072 11059
subst 11047 11049 10549 11060 11073
refl 10721
law 11075
subst 11046 10721 10549 11074 11076
refl 10550
law 11078
subst 11045 10549 10721 11077 11079
subst 10725 4616 10720 11043 11080
* 3938 1
* 5187 11082
* 10726 11054
= 11083 11084
* 5233 59
* 755 1
* 633 11087
= 11086 11088
all 11089
* 3064 59
* 959 70
= 11091 11092
all 11093
all 11094
spec 426 173 1209
spec 11095 580 11096
spec 11090 2111 11097
spec 11085 10583 11098
subst 10719 10722 10550 11081 11099
refl 10604
law 11101
subst 10718 10604 10550 11100 11102
refl 10598
law 11104
subst 10717 10550 10604 11103 11105
subst 10603 10606 10589 10715 11106
+ 10595 1
= 10596 11108
refl 10594
law 11110
subst 11109 10548 10551 1209 11111
subst 10597 10598 10589 11107 11112
+ 10576 1
* 6190 11114
+ 10595 10693
= 11115 11116
* 10565 8
+ 10566 10699
= 11118 11119
all 11120
spec 74 4617 1209
spec 11121 10584 11122
spec 11117 1 11123
subst 10592 10594 10589 11113 11124
mp 10590 10591 11125
intro 11126
mp 10582 10586 11127
intro 11128
mp 10574 1209 11129
intro 11130
gen 11131
mp 10554 10563 11132
intro 11133
dne 11134
mp 10547 1209 11135
intro 11136
gen 11137
mp 10465 10538 11138
intro 11139
dne 11140
mp 10462 1209 11141
intro 11142
gen 11143
mp 223 1209 11144
intro 11145
dne 11146
intro 11147
intro 11148
intro 11149
intro 11150
gen 11151
gen 11152
gen 11153
gen 11154
mp 469 10452 11155
intro 11156
* 8571 69
= 11158 1
* 117 83
* 117 69
* 132 11161
= 11162 1
* 117 8896
* 151 153
= 1 11165
spec 10793 70 10794
refl 422
law 11168
subst 11166 422 11164 11167 11169
= 11162 2011
= 11161 1
* 17 153
= 1 11173
= 11173 1
= 11173 70
refl 8896
law 11177
subst 11176 70 2612 2655 11178
subst 11175 10395 10258 10416 11179
subst 11174 8896 10258 11180 11178
* 17 64
= 10763 1
* 1 69
= 10772 59
refl 11184
law 11186
subst 11185 69 8599 10163 11187
* 2612 5
spec 10014 5 10015
* 70 5
= 10784 2612
refl 11191
law 11193
subst 11192 70 2612 2655 11194
= 1 10784
spec 9997 5 10024
subst 11196 11191 11182 11197 11194
subst 11183 11191 11189 11195 11198
subst 11183 11189 11184 11190 11199
subst 11183 11184 10258 11188 11200
= 11161 325
refl 83
law 11203
subst 11202 59 64 9990 11204
subst 11172 11182 10258 11201 11205
subst 11172 10258 8896 11181 11206
refl 11160
law 11208
subst 11171 83 8896 11207 11209
subst 11163 11164 422 11170 11210
spec 9276 59 9279
subst 11159 11160 422 11211 11212
gen 11213
gen 11214
gen 11215
gen 11216
mp 427 11157 11217
intro 11218
spec 409 1 1209
mp 316 11220 1209
* 17 9899
s 11222
= 986 11223
imp 11224 89
all 11225
imp 11226 89
s 59
* 6 11228
= 11229 413
spec 11225 11228 1209
s 64
* 198 11232
* 1 1
* 1 11234
s 11235
= 11233 11236
subst 2605 5 198 1209 2607
* 6 5
s 11239
* 4865 11240
= 11241 1
+ 11234 11235
+ 11234 11243
+ 11234 11244
+ 1 11245
+ 1 11246
+ 1 11247
+ 51 11248
+ 51 11249
* 198 198
* 198 11251
s 11252
* 6 6
* 6 11254
s 11255
= 1 11256
= 11256 1
+ 11249 51
+ 411 412
+ 411 11260
+ 411 11261
+ 5 11262
+ 5 11263
+ 5 11264
+ 51 11265
+ 11266 51
= 11267 1
+ 11248 51
+ 51 11269
+ 11265 51
+ 51 11271
= 11272 303
= 11271 1
+ 51 11247
+ 1 11275
spec 9403 11247 9405
+ 11247 51
+ 1 11278
+ 11264 51
+ 5 11280
= 11281 8
= 11280 1
+ 51 11246
+ 1 11284
spec 9403 11246 9405
+ 11246 51
+ 1 11287
+ 11263 51
+ 5 11289
= 11290 8
= 11289 1
+ 51 11245
+ 1 11293
spec 9403 11245 9405
+ 11245 51
+ 1 11296
+ 11262 51
+ 5 11298
= 11299 8
= 11298 1
+ 51 11244
+ 11234 11302
+ 411 303
+ 411 1
+ 51 11305
= 11304 11306
+ 9899 8
+ 9899 1
+ 5 11309
= 11308 11310
all 11311
spec 34 11234 1209
spec 11312 51 11313
spec 11307 11244 11314
+ 11244 51
+ 11234 11316
+ 11261 51
+ 411 11318
= 11319 11305
= 11318 1
+ 51 11243
+ 11234 11322
spec 11307 11243 11314
+ 11243 51
+ 11234 11325
+ 11260 51
+ 411 11327
= 11328 11305
= 11327 1
+ 51 11235
+ 11234 11331
spec 11307 11235 11314
+ 11235 51
+ 11234 11334
+ 412 51
+ 411 11336
= 11337 11305
+ 412 1
+ 1 412
= 11339 11340
spec 15 11235 1209
spec 11341 51 11342
refl 11335
law 11344
subst 11338 11334 11331 11343 11345
+ 11260 1
+ 411 11339
= 11347 11348
+ 9899 5
+ 11350 1
= 11351 11308
all 11352
spec 23 11234 1209
spec 11353 11235 11354
spec 11349 51 11355
subst 11330 11335 11332 11346 11356
subst 11330 11332 11322 11333 11357
refl 11326
law 11359
subst 11329 11325 11322 11358 11360
+ 11261 1
+ 411 11347
= 11362 11363
spec 11353 11243 11354
spec 11364 51 11365
subst 11321 11326 11323 11361 11366
subst 11321 11323 11302 11324 11367
refl 11317
law 11369
subst 11320 11316 11302 11368 11370
+ 11262 1
+ 411 11362
= 11372 11373
spec 11353 11244 11354
spec 11374 51 11375
subst 11301 11317 11303 11371 11376
subst 11301 11303 11293 11315 11377
refl 11297
law 11379
subst 11300 11296 11293 11378 11380
+ 11263 1
+ 5 11372
= 11382 11383
spec 22 11245 7929
spec 11384 51 11385
subst 11292 11297 11294 11381 11386
subst 11292 11294 11284 11295 11387
refl 11288
law 11389
subst 11291 11287 11284 11388 11390
+ 11264 1
+ 5 11382
= 11392 11393
spec 22 11246 7929
spec 11394 51 11395
subst 11283 11288 11285 11391 11396
subst 11283 11285 11275 11286 11397
refl 11279
law 11399
subst 11282 11278 11275 11398 11400
+ 11265 1
+ 5 11392
= 11402 11403
spec 22 11247 7929
spec 11404 51 11405
subst 11274 11279 11276 11401 11406
subst 11274 11276 11249 11277 11407
refl 11270
law 11409
subst 11273 11269 11249 11408 11410
+ 11266 1
+ 51 11402
= 11412 11413
spec 9945 11248 9946
spec 11414 51 11415
subst 11268 11270 11250 11411 11416
s 11249
= 1 11267
+ 11249 0
s 11420
+ 11266 0
s 11422
= 11423 198
add0 11249
law 11425
refl 11421
law 11427
subst 11424 11420 11249 11426 11428
addS 11249 0
law 11430
subst 11268 11421 11418 11429 11431
refl 11259
law 11433
subst 11419 11259 11418 11432 11434
= 11256 198
= 11255 1
+ 1 11234
+ 1 11438
+ 51 11439
* 303 11440
+ 5 411
+ 5 11442
+ 51 11443
* 2547 11444
= 11445 1
+ 1 11244
+ 11440 11447
+ 5 11261
+ 11444 11449
= 11450 1
+ 11439 11447
+ 51 11452
+ 11443 11449
+ 51 11454
= 11455 303
= 11454 1
+ 11438 11447
+ 1 11458
+ 11442 11449
+ 5 11460
= 11461 8
= 11460 1
+ 11234 11447
+ 1 11464
+ 411 11449
+ 5 11466
= 11467 8
+ 411 8
+ 5 11305
= 11469 11470
spec 11312 1 11313
spec 11471 11244 11472
refl 11465
law 11474
subst 11468 11464 11246 11473 11475
+ 11442 1
= 11477 11470
spec 22 11234 7929
spec 11478 11447 11479
subst 11463 11465 11247 11476 11480
refl 11459
law 11482
subst 11462 11458 11247 11481 11483
+ 11443 1
+ 5 11477
= 11485 11486
spec 22 11438 7929
spec 11487 11447 11488
subst 11457 11459 11248 11484 11489
refl 11453
law 11491
subst 11456 11452 11248 11490 11492
+ 11444 1
+ 51 11485
= 11494 11495
spec 9945 11439 9946
spec 11496 11447 11497
subst 11451 11453 11249 11493 11498
* 51 11440
* 1 11440
+ 11500 11501
* 51 11444
* 5 11444
+ 11503 11504
= 11505 1
+ 11440 11501
+ 11444 11504
= 11508 11494
= 11504 1
* 1 11439
+ 52 11511
* 5 11443
+ 2763 11513
= 11514 1
+ 1 11511
+ 5 11513
= 11517 8
= 11513 1
* 1 11438
+ 11234 11520
* 5 11442
+ 411 11522
= 11523 11305
* 5 8
+ 411 59
= 11525 11526
spec 73 1 2773
spec 11527 11234 11528
refl 11521
law 11530
subst 11524 11520 11243 11529 11531
spec 11527 11438 11528
subst 11519 11521 11244 11532 11533
refl 11516
law 11535
subst 11518 11511 11244 11534 11536
+ 1 11513
= 11514 11538
refl 11512
law 11540
subst 11539 52 1 2781 11541
subst 11515 11516 11447 11537 11542
spec 2788 11439 2789
subst 11510 11512 11447 11543 11544
refl 11507
law 11546
subst 11509 11501 11447 11545 11547
+ 1 11504
= 11505 11549
= 11503 1
* 51 11439
+ 1411 11552
* 51 11443
+ 1411 11554
= 11555 1
+ 51 11552
+ 51 11554
= 11558 303
= 11554 1
* 51 11438
+ 55 11561
* 51 11442
+ 234 11563
= 11564 1
+ 1 11561
+ 5 11563
= 11567 8
= 11563 1
* 51 11234
+ 55 11570
* 51 411
+ 234 11572
= 11573 1
+ 1 11570
+ 5 11572
= 11576 8
spec 56 11234 1209
refl 11575
law 11579
subst 11577 11570 11234 11578 11580
+ 1 11572
= 11573 11582
refl 11571
law 11584
subst 11583 55 1 2677 11585
subst 11574 11575 11438 11581 11586
spec 9371 1 9372
spec 9370 11234 11588
subst 11569 11571 11438 11587 11589
refl 11566
law 11591
subst 11568 11561 11438 11590 11592
+ 1 11563
= 11564 11594
refl 11562
law 11596
subst 11595 55 1 2677 11597
subst 11565 11566 11439 11593 11598
spec 9370 11438 11588
subst 11560 11562 11439 11599 11600
refl 11557
law 11602
subst 11559 11552 11439 11601 11603
+ 1 11554
= 11555 11605
refl 11553
law 11607
subst 11606 1411 51 1412 11608
subst 11556 11557 11440 11604 11609
spec 10087 11439 10088
subst 11551 11553 11440 11610 11611
refl 11502
law 11613
subst 11550 11500 11440 11612 11614
subst 11506 11507 11448 11548 11615
spec 2688 1 2689
spec 2687 11440 11617
subst 11446 11502 11448 11616 11618
subst 11446 11448 11249 11499 11619
* 303 11251
* 2547 11254
= 11622 2685
= 11254 1
* 303 303
* 2547 2547
= 11626 1
+ 303 11438
spec 9944 11438 10505
* 1 303
+ 10085 11630
* 51 2547
* 5 2547
+ 11632 11633
= 11634 1
+ 303 11630
+ 2547 11633
= 11637 9943
= 11633 1
+ 52 11234
+ 2763 411
+ 1 411
= 11641 11642
refl 11640
law 11644
subst 11643 52 1 2781 11645
spec 2788 1 2789
subst 11639 11640 11438 11646 11647
refl 11636
law 11649
subst 11638 11630 11438 11648 11650
+ 1 11633
= 11634 11652
= 11632 1
+ 1411 234
= 11655 1
+ 51 55
+ 51 234
= 11658 303
refl 11657
law 11660
subst 11659 55 1 2677 11661
+ 1 234
= 11655 11663
refl 10086
law 11665
subst 11664 1411 51 1412 11666
subst 11656 11657 303 11662 11667
spec 10087 1 10088
subst 11654 10086 303 11668 11669
refl 11631
law 11671
subst 11653 10085 303 11670 11672
subst 11635 11636 11628 11651 11673
spec 2687 303 11617
subst 11627 11631 11628 11674 11675
subst 11627 11628 11440 11629 11676
* 303 198
* 2547 6
= 11679 2685
refl 11678
law 11681
subst 11680 198 303 10527 11682
* 1 6
= 11254 11684
refl 11251
law 11686
subst 11685 198 303 10527 11687
subst 11624 11678 11625 11683 11688
subst 11624 11625 11440 11677 11689
refl 11621
law 11691
subst 11623 11251 11440 11690 11692
* 1 11254
= 11255 11694
refl 11252
law 11696
subst 11695 198 303 10527 11697
subst 11437 11621 11441 11693 11698
subst 11437 11441 11249 11620 11699
refl 11253
law 11701
subst 11436 11252 11249 11700 11702
subst 11258 11418 11259 11435 11703
subst 11258 11259 11250 11417 11704
subst 11257 11253 11250 11705 11702
+ 51 303
+ 51 11438
* 11707 11708
+ 51 2547
+ 51 11442
* 11710 11711
= 11712 1
+ 1 11447
+ 51 11714
+ 11708 11715
+ 5 11449
+ 51 11717
+ 11711 11718
= 11719 1
+ 11438 11715
+ 51 11721
+ 11442 11718
+ 51 11723
= 11724 303
= 11723 1
+ 11234 11715
+ 1 11727
+ 411 11718
+ 5 11729
= 11730 8
= 11729 1
+ 11234 11714
+ 51 11733
+ 411 11717
+ 51 11735
= 11736 303
= 11735 1
spec 11471 11447 11472
subst 11738 11465 11247 11476 11739
refl 11734
law 11741
subst 11737 11733 11247 11740 11742
spec 11307 11714 11314
subst 11732 11734 11275 11743 11744
refl 11728
law 11746
subst 11731 11727 11275 11745 11747
spec 11478 11715 11479
subst 11726 11728 11276 11748 11749
subst 11726 11276 11249 11277 11750
refl 11722
law 11752
subst 11725 11721 11249 11751 11753
+ 11711 1
+ 51 11477
= 11755 11756
spec 9945 11438 9946
spec 11757 11715 11758
subst 11720 11722 11250 11754 11759
* 51 11708
* 303 11708
+ 11761 11762
* 51 11711
* 2547 11711
+ 11764 11765
= 11766 1
+ 11708 11762
+ 11711 11765
= 11769 11755
= 11765 1
+ 1 11243
+ 11708 11772
+ 5 11260
+ 11711 11774
= 11775 1
+ 11438 11772
+ 51 11777
+ 11442 11774
+ 51 11779
= 11780 303
= 11779 1
+ 11234 11772
+ 1 11783
+ 411 11774
+ 5 11785
= 11786 8
spec 11471 11243 11472
refl 11784
law 11789
subst 11787 11783 11447 11788 11790
spec 11478 11772 11479
subst 11782 11784 11714 11791 11792
refl 11778
law 11794
subst 11781 11777 11714 11793 11795
spec 11757 11772 11758
subst 11776 11778 11715 11796 11797
* 1 11708
+ 11761 11799
* 5 11711
+ 11764 11801
= 11802 1
+ 11708 11799
+ 11711 11801
= 11805 11755
= 11801 1
+ 52 11520
+ 2763 11522
= 11809 1
+ 1 11520
+ 5 11522
= 11812 8
refl 11811
law 11814
subst 11813 11520 11243 11529 11815
+ 1 11522
= 11809 11817
refl 11808
law 11819
subst 11818 52 1 2781 11820
subst 11810 11811 11772 11816 11821
spec 2788 11438 2789
subst 11807 11808 11772 11822 11823
refl 11804
law 11825
subst 11806 11799 11772 11824 11826
+ 1 11801
= 11802 11828
= 11764 1
+ 1411 11561
+ 1411 11563
= 11832 1
+ 51 11561
+ 51 11563
= 11835 303
refl 11834
law 11837
subst 11836 11561 11438 11590 11838
= 11832 11594
refl 11831
law 11841
subst 11840 1411 51 1412 11842
subst 11833 11834 11708 11839 11843
spec 10087 11438 10088
subst 11830 11831 11708 11844 11845
refl 11800
law 11847
subst 11829 11761 11708 11846 11848
subst 11803 11804 11773 11827 11849
spec 2687 11708 11617
subst 11771 11800 11773 11850 11851
subst 11771 11773 11715 11798 11852
refl 11768
law 11854
subst 11770 11762 11715 11853 11855
+ 1 11765
= 11766 11857
refl 11763
law 11859
subst 11858 11761 11708 11846 11860
subst 11767 11768 11716 11856 11861
* 11710 1
+ 55 2685
= 11863 11864
spec 2688 303 2689
spec 11865 11708 11866
subst 11713 11763 11716 11862 11867
subst 11713 11716 11250 11760 11868
* 198 1
s 11870
* 11707 11871
* 11710 11240
= 11873 11863
= 11240 1
+ 11438 51
+ 11442 51
= 11877 1
+ 51 11234
+ 1 11879
spec 9403 11234 9405
+ 11234 51
+ 1 11882
+ 411 51
+ 5 11884
= 11885 8
= 11305 11642
spec 15 11234 1209
spec 11887 51 11888
refl 11883
law 11890
subst 11886 11882 11879 11889 11891
spec 11478 51 11479
subst 11878 11883 11880 11892 11893
subst 11878 11880 11708 11881 11894
s 11438
= 1 11877
+ 11438 0
s 11898
+ 11442 0
s 11900
= 11901 198
add0 11438
law 11903
refl 11899
law 11905
subst 11902 11898 11438 11904 11906
addS 11438 0
law 11908
subst 11878 11899 11896 11907 11909
refl 11876
law 11911
subst 11897 11876 11896 11910 11912
= 11240 198
= 11239 1
* 303 1
* 2547 5
= 11917 1
+ 55 11234
+ 234 411
= 11920 11642
refl 11919
law 11922
subst 11921 55 1 2677 11923
spec 2687 1 11617
subst 11918 11919 11438 11924 11925
= 11239 64
refl 11870
law 11928
subst 11927 198 303 10527 11929
subst 11915 11916 11438 11926 11930
refl 11871
law 11932
subst 11914 11870 11438 11931 11933
subst 11875 11896 11876 11913 11934
subst 11875 11876 11708 11895 11935
refl 11872
law 11937
subst 11874 11871 11708 11936 11938
* 1 11240
= 11241 11940
s 198
= 4865 1
+ 303 51
+ 2547 51
= 11945 1
+ 51 4025
+ 51 2571
= 11948 303
refl 11947
law 11950
subst 11949 4025 303 10510 11951
spec 9944 51 10505
subst 11946 11947 11707 11952 11953
s 303
= 1 11945
+ 303 0
s 11957
+ 2547 0
s 11959
= 11960 198
add0 303
law 11962
refl 11958
law 11964
subst 11961 11957 303 11963 11965
addS 303 0
law 11967
subst 11946 11958 11955 11966 11968
refl 11944
law 11970
subst 11956 11944 11955 11969 11971
= 4865 198
refl 11942
law 11974
subst 11973 198 303 10527 11975
subst 11943 11955 11944 11972 11976
subst 11943 11944 11707 11954 11977
* 11942 11871
refl 11979
law 11980
subst 11941 11942 11707 11978 11981
subst 11242 11872 11709 11939 11982
subst 11242 11709 11250 11869 11983
subst 11242 11250 11253 11706 11984
subst 11237 198 5 11238 11985
mp 11230 11231 11986
intro 11987
mp 11227 1209 11988
intro 11989
gen 11990
mp 201 11221 11991
intro 11992
dne 11993
intro 11994
gen 11995
mp 419 11219 11996
intro 11997
spec 203 1 1209
mp 316 1920 1209
mp 1916 12000 1924
intro 12001
mp 197 11999 12002
intro 12003
gen 12004
mp 410 11998 12005
intro 12006
imp 397 89
all 12008
= 6583 17
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 681 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
* 198 5
spec 387 12020 1209
spec 12019 17 12021
imp 689 89
all 12023
imp 12024 89
spec 12023 1 1209
imp 6590 689
* 449 1
+ 12028 5
= 12029 580
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 4345 12034
imp 12035 89
imp 12036 4354
all 12037
= 390 587
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 258 12043
imp 12044 89
= 587 260
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 258 12050
imp 12051 89
imp 12045 12052
all 12053
all 12054
spec 401 117 1209
spec 12055 17 12056
spec 12038 5 12057
spec 12027 1 12058
mp 397 12059 1209
mp 267 12026 12060
intro 12061
mp 12025 1209 12062
intro 12063
gen 12064
mp 12009 12022 12065
intro 12066
dne 12067
gen 12068
gen 12069
gen 12070
mp 408 12007 12071
intro 12072
mp 396 1209 6729
intro 12074
dne 12075
mp 258 1209 12076
mp 394 1209 1209
intro 12078
intro 12079
mp 396 1209 12080
intro 12081
dne 12082
spec 532 1 1209
= 436 1
= 1 6742
subst 12086 390 132 1209 6753
subst 12085 390 260 6754 12087
mp 261 12084 12088
intro 12089
mp 534 1209 12090
intro 12091
gen 12092
mp 393 12083 12093
intro 12094
dne 12095
mp 264 12077 12096
intro 12097
intro 12098
gen 12099
gen 12100
gen 12101
gen 12102
mp 402 12073 12103
intro 12104
= 376 173
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 374 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 386 12115
all 12116
= 7 173
imp 12118 89
all 12119
imp 12120 89
+ 986 5
= 12122 0
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12121 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
ind 386
+ 58 0
= 12134 0
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 307 12139
imp 12140 89
spec 12130 0 1209
mp 307 1209 10467
* 198 0
+ 12144 0
= 12145 0
spec 12136 0 1209
* 6 0
+ 12148 0
= 12149 1
mul0 198
law 12151
add0 12144
law 12153
subst 12150 12144 0 12152 12154
mp 12146 12147 12155
intro 12156
mp 12138 12143 12157
intro 12158
mp 12141 12142 12159
intro 12160
mp 12132 12133 12161
+ 636 5
= 12163 370
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 9567 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
mp 380 1209 1209
intro 12174
intro 12175
mp 382 1209 12176
intro 12177
dne 12178
+ 3050 5
= 12180 626
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 9658 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
= 6 370
imp 12191 89
= 4556 626
imp 12193 89
all 12194
imp 12195 89
+ 636 173
= 12197 370
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
spec 12188 6 1209
imp 2570 89
= 4561 5
imp 12207 89
all 12208
imp 12209 89
imp 12206 12210
imp 1469 12211
spec 215 6 1209
spec 12212 370 12213
mp 5904 12214 1209
mp 12192 12215 1209
mp 12196 1209 12216
+ 375 6
= 12218 173
spec 12199 1 1209
+ 633 173
= 12221 1
s 376
s 6775
= 12224 198
refl 12223
law 12226
subst 12225 376 17 1209 12227
addS 375 5
law 12229
subst 12222 12223 173 12228 12230
mp 12219 12220 12231
intro 12232
mp 12201 12217 12233
intro 12234
mp 12204 12205 12235
intro 12236
mp 12190 1209 12237
intro 12238
+ 636 0
= 12240 370
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 3303 12245
imp 12246 89
spec 12188 0 1209
spec 307 117 1209
mp 3303 1209 12249
* 370 198
+ 12251 0
= 12252 173
spec 12242 198 1209
+ 7214 0
= 12255 1
+ 375 370
= 7056 1
+ 64 1
+ 64 173
= 12259 12260
= 1 626
= 1 173
refl 6
law 12264
subst 12263 6 370 1209 12265
refl 370
law 12267
subst 12262 370 6 12266 12268
+ 58 6
refl 12270
law 12271
subst 12261 6 370 12269 12272
subst 12258 12218 173 12231 12273
mulS 370 1
law 12275
add0 12251
law 12277
subst 12256 12251 12257 12276 12278
subst 12256 12257 173 12274 12279
mp 12253 12254 12280
intro 12281
mp 12244 12250 12282
intro 12283
mp 12247 12248 12284
intro 12285
mp 12190 1209 12286
intro 12287
mp 12192 12239 12288
intro 12289
dne 12290
mp 12190 1209 12291
intro 12292
gen 12293
mp 379 12179 12294
intro 12295
dne 12296
intro 12297
mp 382 1209 6947
intro 12299
dne 12300
mp 374 12298 12301
mp 12173 1209 12302
intro 12303
gen 12304
mp 385 1209 12305
intro 12306
dne 12307
intro 12308
gen 12309
mp 12117 12162 12310
gen 12311
mp 388 12105 12312
intro 12313
= 8 370
imp 12315 89
all 12316
imp 12317 89
imp 12318 355
imp 316 12319
all 12320
imp 12321 359
imp 12322 89
imp 12323 89
imp 316 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 367 12329
all 12330
= 8 0
imp 12332 89
all 12333
imp 12334 89
imp 12335 355
imp 316 12336
all 12337
imp 12338 205
imp 12339 89
imp 12340 89
imp 316 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
ind 367
= 59 173
imp 12348 89
all 12349
imp 12350 89
imp 12335 12351
imp 316 12352
all 12353
imp 107 89
imp 12354 12355
imp 12356 89
imp 12357 89
imp 307 12358
imp 12359 89
spec 12344 198 1209
= 303 0
imp 12362 89
all 12363
imp 12364 89
spec 186 0 1209
imp 113 316
imp 312 12367
all 12368
spec 130 51 1209
spec 12369 1 12370
spec 12368 0 12371
mp 316 12372 1209
mp 12335 12373 1209
mp 12365 12366 12374
intro 12375
dne 12376
intro 12377
intro 12378
gen 12379
mp 12354 1209 12380
mp 107 12381 6565
intro 12382
mp 12357 12143 12383
intro 12384
mp 12360 12361 12385
intro 12386
mp 12346 12347 12387
= 8 626
imp 12389 89
all 12390
imp 12391 89
imp 12392 355
imp 316 12393
all 12394
imp 700 89
imp 12395 12396
imp 12397 89
imp 12398 89
imp 316 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
* 5 173
= 303 12405
imp 12406 89
all 12407
imp 12408 89
* 17 370
= 59 12410
imp 12411 89
all 12412
imp 12413 89
imp 12318 12414
imp 316 12415
all 12416
= 118 12405
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
imp 12417 12422
imp 12423 89
imp 12424 89
imp 12409 12425
imp 12426 89
spec 12402 11684 1209
= 303 173
imp 12429 89
all 12430
imp 12431 89
spec 323 1 1209
spec 322 6 12433
mp 316 12434 1209
spec 307 5 1209
mp 12432 12435 12436
mp 12409 1209 12437
imp 12263 89
= 70 117
imp 12440 89
all 12441
imp 12442 89
= 70 153
imp 12444 89
all 12445
imp 12446 89
imp 12443 12447
spec 336 1 1209
spec 335 5 12449
spec 12448 173 12450
imp 435 484
imp 316 12452
spec 12453 1 1209
mp 316 12454 1209
spec 338 17 9782
spec 214 173 9780
mp 12318 12457 1209
mp 12439 12458 1209
mp 374 12456 12459
mp 351 12455 12460
mp 355 12451 12461
mp 12414 1209 12462
intro 12463
= 64 12405
spec 12412 5 1209
= 2612 12410
subst 1311 1 173 1209 1316
* 1 370
= 375 12469
spec 66 173 1209
spec 12470 5 12471
subst 12467 173 1 12468 12472
mp 12465 12466 12473
intro 12474
mp 12414 1209 12475
intro 12476
mp 12439 12464 12477
intro 12478
dne 12479
intro 12480
intro 12481
gen 12482
mp 12417 1209 12483
= 8 12405
imp 12485 89
all 12486
imp 12487 89
spec 3213 1 3214
spec 7453 11684 12489
mp 126 12490 1209
spec 346 1 1209
spec 345 6 12492
mp 12432 12493 12436
mp 12488 12491 12494
mp 12421 12484 12495
intro 12496
mp 12424 12438 12497
intro 12498
mp 12427 12428 12499
intro 12500
intro 12501
mp 126 1209 1209
intro 12503
intro 12504
mp 360 1209 12505
intro 12506
dne 12507
mp 126 12502 12508
intro 12509
mp 358 1209 1209
intro 12511
intro 12512
mp 360 1209 12513
intro 12514
dne 12515
mp 358 12510 12516
intro 12517
mp 361 1209 1209
intro 12519
intro 12520
mp 363 1209 12521
intro 12522
dne 12523
mp 361 12518 12524
intro 12525
mp 363 1209 5866
intro 12527
dne 12528
mp 316 12526 12529
intro 12530
mp 364 12531 1209
mp 12404 1209 12532
intro 12533
gen 12534
mp 366 1209 12535
intro 12536
dne 12537
intro 12538
gen 12539
mp 12331 12388 12540
gen 12541
mp 369 12314 12542
intro 12543
+ 7982 1
= 12545 69
imp 12546 89
all 12547
imp 12548 89
= 25 7982
imp 12550 89
all 12551
imp 12552 89
= 118 8781
imp 12554 89
all 12555
imp 12556 89
+ 8781 1
= 12558 5
imp 12559 89
all 12560
imp 12561 89
imp 12562 126
imp 12557 12563
spec 7454 2763 7455
spec 12564 59 12565
= 5 2763
imp 2240 126
spec 115 5 1209
spec 12568 2763 12569
= 1 7982
refl 2763
law 12572
subst 12571 2763 5 8005 12573
mp 12567 12570 12574
mp 12553 12566 12575
= 12558 153
imp 12577 89
all 12578
imp 12579 89
imp 316 12580
imp 9589 12581
= 152 3217
imp 12583 89
all 12584
imp 12585 89
imp 113 12586
imp 7504 12587
all 12588
= 1864 117
imp 12590 89
all 12591
imp 12592 89
* 436 17
+ 12594 1
= 12595 153
imp 12596 89
all 12597
imp 12598 89
imp 113 12599
imp 12593 12600
all 12601
all 12602
spec 162 5 1209
spec 12603 5 12604
spec 12589 51 12605
spec 12582 1 12606
mp 1494 12607 1556
mp 316 12608 1209
mp 12549 12576 12609
intro 12610
gen 12611
gen 12612
mp 347 12544 12613
intro 12614
+ 2575 1
= 12616 2571
imp 12617 89
all 12618
imp 12619 89
= 2722 18
imp 12621 89
all 12622
imp 12623 89
imp 12624 7451
all 12625
spec 171 5 1209
spec 12626 1 12627
spec 169 51 12628
= 174 2571
imp 12630 89
all 12631
imp 12632 89
= 12616 173
imp 12634 89
all 12635
imp 12636 89
+ 2499 1
= 12638 370
imp 12639 89
all 12640
imp 12641 89
= 12638 5
imp 12643 89
all 12644
imp 12645 89
imp 1469 12646
imp 12642 12647
+ 2501 1
= 12649 17
imp 12650 89
all 12651
imp 12652 89
= 12649 5
imp 12654 89
all 12655
imp 12656 89
imp 113 12657
imp 12653 12658
all 12659
spec 130 2571 1209
spec 12660 6 12661
spec 12648 4025 12662
= 2571 6
imp 2577 12646
spec 115 2571 1209
spec 12665 6 12666
subst 12263 6 2547 2593 12265
subst 2577 2547 6 12668 2574
mp 12664 12667 12669
mp 12637 12663 12670
= 7 2571
imp 12672 89
all 12673
imp 12674 89
= 730 173
imp 12676 89
all 12677
imp 12678 89
imp 191 1469
imp 12679 12680
spec 1482 198 1483
spec 12681 4025 12682
mp 178 12683 1209
= 198 4025
imp 10508 191
spec 115 198 1209
spec 12686 4025 12687
subst 10511 4025 303 10510 10525
subst 10508 303 4025 12689 10527
mp 12685 12688 12690
mp 12675 12684 12691
mp 12633 12671 12692
mp 12620 12629 12693
intro 12694
gen 12695
gen 12696
mp 340 12615 12697
intro 12698
= 2011 420
imp 12700 89
all 12701
imp 12702 89
* 117 64
= 12704 69
spec 12701 64 1209
* 132 8599
= 12707 1
* 325 5
* 3217 17
= 12710 2612
refl 12709
law 12712
subst 12711 325 17 1209 12713
= 1 12710
spec 9277 1 9278
spec 8826 5 12716
subst 12715 12709 12704 12717 12713
subst 12708 12709 69 12714 12718
mp 12705 12706 12719
intro 12720
mp 12703 1209 12721
intro 12722
gen 12723
mp 328 1209 12724
intro 12725
dne 12726
intro 12727
gen 12728
gen 12729
gen 12730
mp 337 12699 12731
intro 12732
+ 1411 1
= 12734 69
imp 12735 89
all 12736
imp 12737 89
= 303 1411
imp 12739 89
all 12740
imp 12741 89
= 12734 5
imp 12743 89
all 12744
imp 12745 89
imp 12746 316
imp 12742 12747
spec 12369 1411 12370
spec 12748 59 12749
= 51 1411
imp 1219 316
spec 115 51 1209
spec 12752 1411 12753
= 1 1411
refl 1411
law 12756
subst 12755 1411 51 1412 12757
mp 12751 12754 12758
mp 12742 12750 12759
= 12734 153
imp 12761 89
all 12762
imp 12763 89
imp 316 12764
imp 561 12765
= 7515 3217
imp 12767 89
all 12768
imp 12769 89
imp 113 12770
imp 431 12771
all 12772
spec 7530 5 7531
spec 12773 51 12774
spec 12766 1 12775
mp 312 12776 1209
mp 316 12777 1209
mp 12738 12760 12778
intro 12779
intro 12780
gen 12781
gen 12782
mp 324 12733 12783
intro 12784
imp 102 307
spec 180 0 1209
spec 12786 1 12787
mp 102 12788 3229
gen 12789
mp 308 12785 12790
intro 12791
= 51 241
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 239 12797
imp 12798 89
= 51 260
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 258 12804
imp 12805 89
= 51 279
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 277 12811
imp 12812 89
imp 12806 12813
imp 252 12814
all 12815
all 12816
imp 12799 89
imp 12817 12818
imp 12819 89
imp 12820 89
imp 12799 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
spec 300 51 1209
s 1411
= 233 12828
imp 12829 89
all 12830
imp 12831 89
* 1 12828
+ 12833 51
= 51 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12832 12839
imp 12840 89
* 173 51
s 12842
= 7 12843
imp 12844 89
all 12845
imp 12846 89
* 1 12843
+ 12848 5
= 51 12849
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 12847 12854
imp 12855 89
* 271 51
s 12857
= 270 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 268
= 51 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12856 12871
imp 252 12872
all 12873
all 12874
imp 12841 89
imp 12875 12876
imp 12877 89
imp 12878 89
imp 12841 12879
imp 12880 89
spec 12824 51 1209
+ 232 0
= 12883 12828
spec 12830 0 1209
= 12883 1
+ 51 51
= 1 12828
= 12828 1
= 1 12887
= 12887 1
+ 51 0
s 12892
= 12893 198
add0 51
law 12895
refl 12893
law 12897
subst 12894 12892 51 12896 12898
addS 51 0
law 12900
subst 12891 12893 232 12899 12901
refl 12887
law 12903
subst 12890 12887 232 12902 12904
= 12828 198
refl 12828
law 12907
subst 12906 1411 51 1412 12908
subst 12889 232 12887 12905 12909
subst 12888 12828 12887 12910 12908
+ 12887 0
add0 12887
law 12913
= 12883 10513
refl 12883
law 12916
subst 12915 232 12887 12905 12917
subst 12886 12912 12887 12914 12918
subst 12886 12887 12828 12911 12919
mp 12884 12885 12920
intro 12921
mp 12832 1209 12922
* 0 12828
+ 12924 51
= 51 12925
spec 12836 0 1209
= 1 12925
= 12925 1
+ 0 51
spec 3 51 1209
= 12925 4025
= 12924 1
* 0 12887
spec 49 12887 1209
= 12924 48
refl 12924
law 12937
subst 12936 12828 12887 12910 12938
subst 12933 12934 0 12935 12939
refl 12925
law 12941
subst 12932 12924 0 12940 12942
subst 12929 12930 51 12931 12943
subst 12928 12925 51 12944 12942
mp 12926 12927 12945
intro 12946
mp 12838 12923 12947
intro 12948
mp 12841 1209 12949
mp 12875 1209 5960
mp 12841 12951 12949
intro 12952
mp 12878 12950 12953
intro 12954
mp 12881 12882 12955
intro 12956
mp 12826 12827 12957
intro 12958
mp 302 12792 12959
intro 12960
mp 191 1209 7293
intro 12962
dne 12963
intro 12964
gen 12965
gen 12966
mp 231 12961 12967
intro 12968
imp 1311 89
spec 214 5 9780
imp 359 351
spec 211 5 1209
spec 12972 1 12973
mp 205 12974 1209
mp 209 12971 12975
spec 12568 1 12569
subst 1311 1 5 1209 1316
mp 109 12977 12978
mp 113 1209 12979
intro 12980
mp 12970 12976 12981
intro 12982
gen 12983
gen 12984
mp 227 12969 12985
intro 12986
spec 1482 1 1483
spec 9544 5 12988
spec 4846 1 4847
mp 113 12990 1209
mp 192 12991 1209
mp 191 12989 12992
mp 209 12993 1209
mp 5941 5942 12994
intro 12995
dne 12996
intro 12997
intro 12998
gen 12999
gen 13000
mp 220 12987 13001
intro 13002
mp 197 11999 1209
spec 885 1 1209
+ 626 5
= 13006 1
= 1 138
refl 140
law 13009
subst 13008 140 17 1209 13010
subst 3066 17 140 13011 3074
= 13006 133
+ 51 5702
+ 117 198
+ 132 6
= 1 13016
= 13016 1
+ 132 2547
= 13019 1
+ 51 2663
= 13021 303
spec 2505 1 2506
refl 2700
law 13024
subst 13022 118 5702 13023 13025
spec 2560 1 2566
subst 13020 2700 13014 13026 13027
= 13016 133
refl 13015
law 13030
subst 13029 198 303 10527 13031
subst 13018 2699 13014 13028 13032
subst 13017 13015 13014 13033 13031
+ 2487 1
+ 2697 5
= 13036 1
+ 2697 1
= 13038 2559
spec 9945 117 9946
spec 13039 1 13040
subst 13037 2700 13014 13026 13041
= 13006 13
refl 730
law 13044
subst 13043 370 2487 4210 13045
subst 13007 13035 13014 13042 13046
subst 13007 13014 13015 13034 13047
subst 13013 198 5 11238 13048
subst 13007 140 17 13012 13049
mp 9539 13005 13050
intro 13051
mp 887 1209 13052
intro 13053
gen 13054
mp 201 13004 13055
intro 13056
dne 13057
mp 9542 1209 13058
intro 13059
= 117 118
= 1 4194
refl 2301
law 13063
subst 13062 2301 17 2303 13064
subst 13061 0 1 1924 13065
subst 3834 25 5 1209 13066
mp 37 1209 13067
intro 13068
dne 13069
mp 9542 1209 13070
intro 13071
mp 197 13060 13072
intro 13073
dne 13074
mp 9542 1209 13075
intro 13076
gen 13077
mp 112 1209 13078
intro 13079
dne 13080
intro 13081
intro 13082
gen 13083
gen 13084
mp 216 13003 13085
intro 13086
= 8 173
imp 13088 89
all 13089
imp 13090 89
imp 228 13091
all 13092
imp 211 13093
all 13094
imp 102 89
imp 13096 12335
all 13097
ind 211
mp 102 1209 3229
intro 13100
dne 13101
intro 13102
gen 13103
mp 13098 13099 13104
= 25 370
imp 13106 89
all 13107
imp 13108 89
spec 180 1 1209
spec 179 17 13110
imp 12396 435
spec 13112 1 1209
= 627 6
imp 13114 89
all 13115
imp 13116 89
imp 700 13117
spec 180 17 1209
spec 13118 1 13119
mp 126 13120 1209
subst 1479 198 5 11238 13121
mp 9542 1209 13122
intro 13123
mp 359 13113 13124
mp 351 13111 13125
subst 12392 198 5 11238 13126
mp 13109 1209 13127
intro 13128
gen 13129
mp 201 13004 13130
intro 13131
dne 13132
mp 13091 1209 13133
intro 13134
spec 102 6 1209
subst 12318 0 1 1924 13136
mp 13091 1209 13137
intro 13138
mp 197 13135 13139
intro 13140
dne 13141
intro 13142
gen 13143
intro 13144
gen 13145
mp 13095 13105 13146
mp 212 13087 13147
intro 13148
= 198 0
imp 13150 89
= 6 198
imp 13152 89
all 13153
imp 13154 89
imp 13151 13155
imp 203 13156
all 13157
= 0 0
imp 13159 89
= 0 198
imp 13161 89
all 13162
imp 13163 89
imp 13160 13164
ind 203
mp 13159 1209 3232
intro 13167
dne 13168
intro 13169
mp 13165 13166 13170
= 198 198
spec 13153 1 1209
refl 198
law 13174
mp 13172 13173 13175
intro 13176
intro 13177
intro 13178
gen 13179
mp 13158 13171 13180
mp 204 13149 13181
intro 13182
mp 191 12989 1209
spec 115 1 1209
spec 114 5 13185
subst 2605 5 1 1209 2607
mp 1311 13186 13187
mp 209 13184 13188
mp 5941 5942 13189
intro 13190
intro 13191
gen 13192
gen 13193
mp 195 13183 13194
intro 13195
nz 1
law 13197
+ 5 198
= 13199 2578
+ 1 6
= 13201 10513
= 6 0
imp 13202 13203
+ 1 173
= 13205 13
= 173 5
imp 13206 13207
all 13208
spec 46 198 1209
spec 13209 0 13210
spec 13204 5 13211
+ 17 6
= 13213 1
= 1 2301
refl 2578
law 13216
subst 13215 2578 5 2583 13217
subst 10485 5 2578 13218 1209
+ 17 2547
= 13220 1
spec 2491 1 2497
subst 13221 9402 10482 10492 13222
= 13213 25
refl 13199
law 13225
subst 13224 198 303 10527 13226
subst 13214 9401 10482 13223 13227
subst 13214 10482 7 10503 13228
subst 13214 7 2578 13219 13229
mp 13200 13212 13230
mp 13150 13198 13231
mp 89 1209 13232
intro 13233
gen 13234
mp 184 1209 13235
intro 13236
dne 13237
intro 13238
gen 13239
mp 187 13196 13240
intro 13241
spec 12677 1 1209
+ 370 5
= 13244 198
= 1 140
refl 25
law 13247
subst 13246 25 5 1209 13248
subst 2605 5 25 13249 2607
= 13244 1
+ 51 42
s 25
= 1 2476
= 2476 1
+ 42 51
= 2483 1
+ 1 2549
spec 9403 17 9405
+ 1 2575
= 2500 8
refl 13260
law 13262
subst 13261 2575 2549 10880 13263
+ 2479 1
= 13265 2493
spec 22 17 7929
spec 13266 51 13267
subst 13257 13260 13258 13264 13268
subst 13257 13258 13252 13259 13269
s 42
= 1 2483
+ 42 0
s 13273
= 2524 198
add0 42
law 13276
refl 13274
law 13278
subst 13275 13273 42 13277 13279
addS 42 0
law 13281
subst 13257 13274 13271 13280 13282
refl 13256
law 13284
subst 13272 13256 13271 13283 13285
= 2476 198
spec 5703 1 5704
refl 13253
law 13289
subst 13287 25 42 13288 13290
subst 13255 13271 13256 13286 13291
subst 13255 13256 13252 13270 13292
subst 13254 13253 13252 13293 13290
+ 2487 5
= 13295 1
= 2552 303
refl 2490
law 13298
subst 13297 25 42 13288 13299
= 13035 2700
spec 9945 17 9946
spec 13301 1 13302
subst 13296 2490 13252 13300 13303
= 13244 13
refl 174
law 13306
subst 13305 173 2549 10893 13307
subst 13251 10493 13252 13304 13308
subst 13251 13252 13253 13294 13309
subst 13245 25 5 13250 13310
mp 175 13243 13311
intro 13312
mp 12679 1209 13313
intro 13314
gen 13315
mp 112 1209 13316
intro 13317
dne 13318
intro 13319
gen 13320
gen 13321
mp 181 13242 13322
intro 13323
spec 135 1 1209
+ 118 5
= 13326 18
= 2722 118
= 2663 117
imp 13328 13329
= 5399 8
= 5398 5
imp 13331 13332
all 13333
spec 40 118 1209
spec 13334 17 13335
spec 13330 5 13336
+ 2663 17
= 13338 1
+ 1 2479
+ 138 5
= 1 13341
= 13341 1
+ 2484 5
= 13344 1
+ 5 5702
spec 32 117 8227
+ 17 2663
= 13348 25
refl 2493
law 13350
subst 13349 118 5702 13023 13351
spec 2513 1 2517
subst 13345 2493 13346 13352 13353
subst 13345 13346 13340 13347 13354
= 13341 13
refl 164
law 13357
subst 13356 140 2479 2540 13358
subst 13343 13265 13340 13355 13359
subst 13342 164 13340 13360 13358
+ 5702 5
+ 5 132
+ 13363 17
= 13364 1
+ 1 140
+ 5 138
= 13367 8
refl 13366
law 13369
subst 13368 140 2479 2540 13370
+ 13363 1
= 13372 2703
spec 22 117 7929
spec 13373 5 13374
subst 13365 13366 13340 13371 13375
= 13338 42
refl 13326
law 13378
subst 13377 118 5702 13023 13379
subst 13339 13362 13340 13376 13380
subst 13339 13340 164 13361 13381
subst 13339 164 18 1209 13382
mp 13327 13337 13383
mp 119 13325 13384
intro 13385
mp 137 1209 13386
intro 13387
gen 13388
mp 167 1209 13389
intro 13390
dne 13391
intro 13392
gen 13393
gen 13394
gen 13395
mp 172 13324 13396
intro 13397
= 4107 151
imp 13399 89
all 13400
imp 13401 89
= 4119 3948
imp 13403 89
all 13404
imp 13405 89
+ 2639 2011
+ 3948 13407
= 13408 151
spec 13404 13407 1209
+ 4019 64
+ 3967 13411
= 13412 2652
= 1 7775
refl 543
law 13415
subst 13414 543 132 1209 13416
subst 6744 132 543 13417 6746
* 7775 5
+ 4019 13419
+ 3967 13420
* 7775 1
= 13421 13422
= 1 2663
refl 118
law 13425
subst 13424 118 17 1209 13426
subst 3066 17 118 13427 3074
= 13421 1
+ 2639 8708
+ 2643 13430
+ 64 13431
* 543 118
* 7775 2663
= 1 13434
= 13434 1
+ 5 436
* 13437 5702
+ 17 580
* 13439 13363
= 13440 1
+ 64 2639
+ 2643 8708
+ 13442 13443
+ 8599 4019
* 132 580
+ 7833 13446
+ 13445 13447
= 13448 1
+ 2639 13443
+ 64 13450
+ 4019 13447
+ 8599 13452
= 13453 8617
+ 4019 7860
+ 7833 4020
= 13455 13456
spec 10936 2643 10937
spec 13457 8708 13458
refl 13451
law 13460
subst 13454 13450 13431 13459 13461
+ 13445 1
+ 8599 4020
= 13463 13464
spec 8728 2639 8729
spec 13465 13443 13466
subst 13449 13451 13432 13462 13467
* 5 5702
* 436 5702
+ 13469 13470
* 17 13363
* 580 13363
+ 13472 13473
= 13474 1
+ 13442 13470
+ 13445 13473
= 13477 13463
= 13473 1
+ 2054 3948
+ 8428 3967
= 13481 1
+ 2643 3948
+ 7833 3967
= 13484 7860
spec 8434 117 8435
refl 13483
law 13487
subst 13485 3948 8708 13486 13488
+ 1 3967
= 13481 13490
refl 13480
law 13492
subst 13491 2054 2643 8436 13493
subst 13482 13483 13443 13489 13494
* 580 8
+ 8428 2807
= 13496 13497
* 587 8
* 587 5
+ 13500 11054
= 13499 13501
all 13502
spec 74 436 1209
spec 13503 1 13504
spec 13498 117 13505
subst 13479 13480 13443 13495 13506
refl 13476
law 13508
subst 13478 13470 13443 13507 13509
+ 1 13473
= 13474 13511
= 13472 1
+ 59 2639
+ 69 4019
= 13515 4021
refl 13514
law 13517
subst 13516 59 64 9990 13518
spec 7996 1 7997
spec 72 117 13520
subst 13513 13514 13442 13519 13521
refl 13471
law 13523
subst 13512 13469 13442 13522 13524
subst 13475 13476 13444 13510 13525
* 13439 1
+ 70 2807
= 13527 13528
* 140 1
+ 325 59
= 13530 13531
all 13532
spec 80 5 1209
spec 13533 436 13534
spec 13529 5702 13535
subst 13441 13471 13444 13526 13536
subst 13441 13444 13432 13468 13537
* 13437 118
* 13439 2663
= 13540 13527
refl 13539
law 13542
subst 13541 118 5702 13023 13543
* 1 2663
= 13434 13545
spec 8083 5 8084
refl 13433
law 13548
subst 13546 543 13437 13547 13549
subst 13436 13539 13438 13544 13550
subst 13436 13438 13432 13538 13551
subst 13435 13433 13432 13552 13549
+ 2643 2639
+ 64 13554
+ 8708 13555
+ 7833 4019
+ 8599 13557
+ 13446 13558
= 13559 1
+ 8708 13554
+ 64 13561
+ 13446 13557
+ 8599 13563
= 13564 8617
= 13563 1
+ 8708 2639
+ 2643 13567
+ 13446 4019
+ 7833 13569
= 13570 7860
+ 13446 1
+ 1 13446
= 13572 13573
spec 15 8708 1209
spec 13574 2639 13575
refl 13568
law 13577
subst 13571 13567 13430 13576 13578
+ 13446 7860
+ 7833 13572
= 13580 13581
* 436 587
+ 13583 8
+ 13583 1
+ 5 13585
= 13584 13586
all 13587
spec 34 8708 1209
spec 13588 2643 13589
spec 13582 2639 13590
subst 13566 13568 13431 13579 13591
refl 13562
law 13593
subst 13565 13561 13431 13592 13594
+ 13446 8617
+ 8599 13572
= 13596 13597
spec 13588 64 13589
spec 13598 13554 13599
subst 13560 13562 13432 13595 13600
* 543 1
+ 2639 13602
+ 8708 13603
+ 13446 13420
= 13605 13572
= 13420 1
+ 64 2643
+ 2639 13608
+ 8599 7833
+ 4019 13610
= 13611 1
+ 2639 2643
+ 64 13613
+ 4019 7833
+ 8599 13615
= 13616 8617
spec 4022 2643 4023
refl 13614
law 13619
subst 13617 13613 13554 13618 13620
+ 4019 8617
= 13622 13464
spec 10936 64 10937
spec 13623 2643 13624
subst 13612 13614 13555 13621 13625
= 13420 4020
= 13419 1
* 13437 1
* 13439 5
= 13630 1
+ 59 2054
+ 69 8428
= 13633 1
+ 64 2054
+ 8599 8428
= 13636 8617
refl 13635
law 13638
subst 13637 2054 2643 8436 13639
= 13633 8440
refl 13632
law 13642
subst 13641 59 64 9990 13643
subst 13634 13635 13608 13640 13644
spec 13529 1 13535
subst 13631 13632 13608 13645 13646
= 13419 64
refl 13602
law 13649
subst 13648 543 13437 13547 13650
subst 13628 13629 13608 13647 13651
refl 13603
law 13653
subst 13627 13602 13608 13652 13654
subst 13607 13609 13555 13626 13655
refl 13604
law 13657
subst 13606 13603 13555 13656 13658
+ 1 13420
= 13421 13660
+ 3948 13603
refl 13662
law 13663
subst 13661 3948 8708 13486 13664
subst 13429 13604 13556 13659 13665
subst 13429 13556 13432 13601 13666
subst 13429 13432 13433 13553 13667
subst 13423 118 17 13428 13668
subst 13413 543 132 13418 13669
mp 13409 13410 13670
intro 13671
mp 13406 1209 13672
intro 13673
gen 13674
mp 121 1209 13675
intro 13676
dne 13677
mp 13402 1209 13678
intro 13679
gen 13680
mp 136 1209 13681
intro 13682
dne 13683
intro 13684
intro 13685
gen 13686
gen 13687
gen 13688
gen 13689
mp 163 13398 13690
intro 13691
+ 2462 1
= 13693 138
imp 13694 89
all 13695
imp 13696 89
+ 1048 1
= 13698 2462
imp 13699 89
all 13700
imp 13701 89
+ 2462 8
= 13703 138
spec 13700 8 1209
+ 1048 18
= 13706 5702
+ 7775 1
= 13706 13708
= 13706 1
+ 5 2621
+ 1 13711
+ 543 118
+ 7775 2663
= 1 13714
= 13714 1
+ 13437 5702
+ 13439 13363
= 13718 1
+ 1 2621
+ 5 13720
spec 32 2621 8227
+ 436 5702
+ 5 13723
+ 580 13363
+ 17 13725
= 13726 25
= 13725 1
+ 1 2462
+ 5 1048
= 13730 8
spec 8083 117 8084
refl 13729
law 13733
subst 13731 2462 2621 13732 13734
+ 580 8
+ 5 5455
= 13736 13737
+ 587 8
+ 5 3537
= 13739 13740
all 13741
spec 34 436 1209
spec 13742 1 13743
spec 13738 117 13744
subst 13728 13729 13720 13735 13745
refl 13724
law 13747
subst 13727 13723 13720 13746 13748
+ 13439 1
+ 17 5455
= 13750 13751
spec 2515 436 2516
spec 13752 5702 13753
subst 13719 13724 13721 13749 13754
subst 13719 13721 13712 13722 13755
+ 13437 118
+ 13439 2663
= 13758 13750
refl 13757
law 13760
subst 13759 118 5702 13023 13761
+ 1 2663
= 13714 13763
refl 13713
law 13765
subst 13764 543 13437 13547 13766
subst 13716 13757 13717 13762 13767
subst 13716 13717 13712 13756 13768
subst 13715 13713 13712 13769 13766
+ 2621 13
+ 132 580
+ 13772 7938
= 13773 1
+ 1 13437
+ 117 13775
+ 5 13439
+ 132 13777
= 13778 1
+ 117 13437
+ 1 13780
+ 132 13439
+ 5 13782
= 13783 8
+ 132 25
= 13785 2512
spec 2564 5 2565
spec 13786 436 13787
refl 13781
law 13789
subst 13784 13780 13711 13788 13790
spec 2704 13437 8371
subst 13779 13781 13712 13791 13792
+ 436 13
+ 117 13794
+ 580 7938
+ 132 13796
= 13797 133
= 13796 1
+ 1 543
+ 5 7775
= 13801 8
refl 13800
law 13803
subst 13802 543 13437 13547 13804
spec 13738 5 13744
subst 13799 13800 13775 13805 13806
refl 13795
law 13808
subst 13798 13794 13775 13807 13809
+ 13772 1
+ 132 5455
= 13811 13812
+ 543 1
= 13814 2561
all 13815
spec 23 117 1209
spec 13816 436 13817
spec 13813 13 13818
subst 13774 13795 13776 13810 13819
subst 13774 13776 13712 13793 13820
+ 2621 8
+ 13772 18
= 13823 13811
refl 13822
law 13825
subst 13824 8 13 8173 13826
+ 1 18
= 13706 13828
refl 13703
law 13830
subst 13829 2462 2621 13732 13831
subst 13710 13822 13771 13827 13832
subst 13710 13771 13712 13821 13833
subst 13710 13712 13713 13770 13834
subst 13709 118 17 13428 13835
subst 13707 543 132 13418 13836
mp 13704 13705 13837
intro 13838
mp 13702 1209 13839
intro 13840
gen 13841
mp 121 1209 13842
intro 13843
dne 13844
mp 13697 1209 13845
intro 13846
gen 13847
mp 136 1209 13848
intro 13849
dne 13850
intro 13851
intro 13852
gen 13853
gen 13854
gen 13855
gen 13856
mp 150 13692 13857
intro 13858
= 2702 17
spec 12591 8 1209
+ 436 18
= 13862 1
= 13862 13
= 1 5398
subst 13865 2663 117 1209 5533
refl 117
law 13867
subst 9736 117 2663 13866 13868
+ 1 13363
+ 5398 5
= 1 13871
= 13871 1
+ 5699 5
= 13874 1
+ 5 2504
spec 32 132 8227
+ 17 543
= 13878 25
spec 2713 1 2714
refl 2703
law 13881
subst 13879 133 2504 13880 13882
+ 5699 1
+ 17 1864
= 13884 13885
spec 2515 132 2516
spec 13886 1 13887
subst 13875 2703 13876 13883 13888
subst 13875 13876 13870 13877 13889
= 13871 13
spec 2713 5 2714
refl 2722
law 13893
subst 13891 2663 13363 13892 13894
subst 13873 13372 13870 13890 13895
subst 13872 2722 13870 13896 13894
+ 132 13
+ 436 7938
= 13899 1
+ 5 5398
= 13901 8
refl 13763
law 13903
subst 13902 2663 13363 13892 13904
all 13738
spec 34 132 1209
spec 13906 1 13907
spec 2563 5 13908
subst 13900 13763 13870 13905 13909
= 13862 1864
refl 2702
law 13912
subst 13911 8 13 8173 13913
subst 13863 13898 13870 13910 13914
subst 13863 13870 2722 13897 13915
subst 13864 2663 117 13869 13916
subst 13863 118 17 13428 13917
mp 13860 13861 13918
intro 13919
mp 12593 1209 13920
intro 13921
gen 13922
mp 121 1209 13923
intro 13924
dne 13925
mp 7451 1209 13926
intro 13927
gen 13928
mp 121 1209 13929
intro 13930
dne 13931
intro 13932
intro 13933
gen 13934
gen 13935
gen 13936
mp 131 13859 13937
intro 13938
= 2578 1
spec 111 0 1209
= 2301 1
subst 13942 5 1 1209 2583
mp 13940 13941 13943
intro 13944
intro 13945
gen 13946
gen 13947
mp 116 13939 13948
intro 13949
= 4025 198
spec 105 51 1209
= 1 6
subst 13953 198 303 10527 13175
subst 10512 303 198 13954 10510
mp 13951 13952 13955
intro 13956
gen 13957
mp 108 13950 13958
intro 13959
spec 100 1 1209
spec 3 1 1209
mp 3 13961 13962
intro 13963
gen 13964
mp 103 13960 13965
intro 13966
= 10513 1
spec 95 0 1209
mp 13968 13969 10517
intro 13970
gen 13971
mp 98 13967 13972
intro 13973
spec 90 51 1209
mp 53 13975 2781
intro 13976
gen 13977
mp 93 13974 13978
intro 13979
* 69 198
* 5 198
* 17 13982
= 13981 13983
imp 84 13984
all 13985
* 59 0
* 1 0
* 5 13988
= 13987 13989
ind 84
* 69 0
= 13992 1
* 5 0
= 3247 70
= 1 13994
mul0 1
law 13997
refl 13988
law 13999
subst 13996 13988 0 13998 14000
refl 13994
law 14002
subst 13995 0 13988 14001 14003
= 1 3247
mul0 5
law 14006
subst 14005 13994 0 14007 14003
subst 1916 13994 13989 14004 14008
mul0 59
law 14010
subst 13993 0 13989 14009 14011
mp 13990 13991 14012
* 420 6
= 14014 1
+ 82 69
* 420 5
+ 14017 420
= 14018 1
+ 83 69
+ 11161 420
= 14021 1
+ 59 5
* 17 14023
+ 69 17
* 117 14025
= 14026 325
* 17 6
= 1 14028
mulS 5 1
law 14030
refl 13982
law 14032
subst 14029 13982 14023 14031 14033
refl 14024
law 14035
subst 14027 14023 13982 14034 14036
= 1 14026
+ 69 1
* 117 14039
+ 11161 325
= 14040 14041
spec 8794 59 8795
spec 14042 5 14043
subst 14038 14024 14020 14044 14036
subst 14022 14024 13983 14037 14045
= 14018 10287
refl 14016
law 14048
subst 14047 82 83 1209 14049
subst 14019 14020 13983 14046 14050
mulS 69 1
law 14052
subst 14015 14016 13983 14051 14053
intro 14054
gen 14055
mp 13986 14013 14056
gen 14057
gen 14058
mp 87 13980 14059
intro 14060
+ 117 17
* 14062 5
= 14063 1
* 1 18
* 5 14062
= 14066 1
+ 2612 64
+ 2639 8599
= 14069 1
+ 70 64
+ 153 8599
= 14072 3188
spec 66 1 1209
spec 65 5 14074
refl 14071
law 14076
subst 14073 64 59 14075 14077
+ 1 8599
= 14069 14079
spec 65 17 14074
refl 14068
law 14082
subst 14080 2612 70 14081 14083
subst 14070 14071 77 14078 14084
spec 2772 5 2774
subst 14067 14068 77 14085 14086
* 14062 1
* 1 14062
= 14088 14089
spec 66 18 1209
spec 14090 1 14091
subst 14064 14065 77 14087 14092
gen 14093
gen 14094
gen 14095
mp 81 14061 14096
intro 14097
* 17 13199
* 17 198
+ 69 14100
= 14099 14101
imp 72 14102
all 14103
* 5 10513
+ 59 13994
= 14105 14106
ind 72
* 17 2578
= 14109 1
= 69 1
+ 59 0
+ 69 0
= 14113 14039
refl 14112
law 14115
subst 14114 0 13994 14008 14116
= 1 14113
add0 59
law 14119
subst 14118 14112 59 14120 14116
subst 14111 14112 14106 14117 14121
= 14109 70
refl 14105
law 14124
subst 14123 10513 1 10517 14125
subst 14110 59 14106 14122 14126
mp 14107 14108 14127
* 117 13213
= 14129 1
* 17 9
s 18
* 117 14132
= 14133 1
+ 68 17
* 117 18
+ 14136 117
= 14137 1
+ 71 17
+ 420 153
+ 14140 117
= 14141 1
+ 70 17
+ 69 14143
+ 153 117
+ 420 14145
+ 420 1
= 14146 14147
* 117 6
= 1 14149
mulS 17 1
law 14151
refl 14100
law 14153
subst 14150 14100 14143 14152 14154
refl 14144
law 14156
subst 14148 14143 14100 14155 14157
+ 14140 1
+ 420 3188
= 14159 14160
+ 8571 5
+ 14162 1
+ 8571 8
= 14163 14164
all 14165
spec 23 69 1209
spec 14166 70 14167
spec 14161 17 14168
subst 14142 14144 14101 14158 14169
= 14137 5702
refl 14135
law 14172
subst 14171 68 71 1209 14173
subst 14138 14139 14101 14170 14174
mulS 17 8
law 14176
subst 14134 14135 14101 14175 14177
= 14129 325
addS 5 1
law 14180
refl 14099
law 14182
subst 14179 13199 9 14181 14183
subst 14130 14131 14101 14178 14184
intro 14185
gen 14186
mp 14104 14128 14187
gen 14188
gen 14189
mp 75 14098 14190
intro 14191
= 13982 12020
imp 65 14193
all 14194
= 13988 48
ind 65
= 13994 1
* 0 5
= 1 14199
spec 49 1 1209
refl 48
law 14202
subst 14200 48 0 14201 14203
subst 14198 0 48 14204 13998
mp 14196 14197 14205
= 14028 1
= 14025 1
+ 64 5
= 1 4862
spec 62 1 1209
spec 61 5 14211
refl 12020
law 14213
subst 14210 12020 14209 14212 14214
= 14025 42
refl 14023
law 14217
subst 14216 59 64 1209 14218
subst 14208 14209 12020 14215 14219
subst 14207 14023 12020 14220 14031
intro 14221
gen 14222
mp 14195 14206 14223
gen 14224
mp 67 14192 14225
intro 14226
* 6 198
+ 13982 198
= 14228 14229
imp 61 14230
all 14231
+ 13988 0
= 12144 14233
ind 61
= 12148 1
+ 13994 0
= 1 14237
add0 13988
law 14239
refl 14233
law 14241
subst 14238 14233 13988 14240 14242
subst 1916 13988 14233 14243 14001
subst 14236 0 14233 14244 12152
mp 14234 14235 14245
* 173 6
= 14247 1
+ 268 173
= 14249 1
+ 60 6
+ 69 5
+ 14252 173
= 14253 1
+ 60 5
s 14255
+ 14252 17
s 14257
= 14258 1
+ 14023 1
s 14260
+ 14025 5
s 14262
= 14263 1
+ 14023 198
+ 14025 6
= 14266 13201
refl 14265
law 14268
subst 14267 14023 13982 14034 14269
= 1 14266
addS 14023 1
law 14272
subst 14271 14265 14261 14273 14269
subst 14264 14265 14229 14270 14274
= 14258 198
+ 14252 1
+ 14039 5
= 14277 14278
+ 513 1
+ 14147 5
= 14280 14281
all 14282
spec 29 59 1209
spec 14283 1 14284
spec 14279 5 14285
refl 14256
law 14287
subst 14276 14255 14260 14286 14288
subst 14259 14261 14229 14275 14289
addS 60 5
law 14291
subst 14254 14256 14229 14290 14292
= 14249 13205
subst 14294 58 60 1209 12272
subst 14250 14251 14229 14293 14295
mulS 6 1
law 14297
subst 14248 12270 14229 14296 14298
intro 14299
gen 14300
mp 14232 14246 14301
gen 14302
mp 63 14227 14303
intro 14304
* 51 198
= 14306 198
imp 56 14307
all 14308
* 51 0
= 14310 0
ind 56
mul0 51
law 14313
mp 14311 14312 14314
* 51 6
= 14316 1
+ 55 51
+ 234 51
= 14319 1
+ 55 0
s 14321
+ 234 0
s 14323
= 14324 1
s 55
= 235 198
refl 14326
law 14328
subst 14327 55 1 1209 14329
= 14324 198
add0 55
law 14332
refl 14322
law 14334
subst 14331 14321 55 14333 14335
subst 14325 14326 198 14330 14336
addS 55 0
law 14338
subst 14320 14322 198 14337 14339
mulS 51 1
law 14341
subst 14317 14318 198 14340 14342
intro 14343
gen 14344
mp 14309 14315 14345
mp 57 14305 14346
intro 14347
= 2763 1
+ 13988 1
+ 13994 5
= 14351 1
= 14351 13
refl 14350
law 14354
subst 14353 13988 0 13998 14355
subst 14352 2 1 13962 14356
mulS 1 0
law 14358
subst 14349 14350 1 14357 14359
gen 14360
mp 54 14348 14361
intro 14362
* 0 198
= 14364 0
imp 49 14365
all 14366
* 0 0
= 14368 0
ind 49
mul0 0
law 14371
mp 14369 14370 14372
* 0 6
= 14374 1
+ 48 0
+ 14199 0
= 14377 1
add0 48
law 14379
subst 14378 48 0 1209 14380
mulS 0 1
law 14382
subst 14375 14376 0 14381 14383
intro 14384
gen 14385
mp 14367 14373 14386
mp 50 14363 14387
intro 14388
= 118 25
imp 14390 3062
= 133 8
= 132 5
imp 14392 14393
all 14394
spec 40 17 1209
spec 14395 5 14396
spec 14391 1 14397
= 140 1
= 2479 1
spec 14 5 10509
subst 14400 13 8 14401 1209
subst 14399 42 8 14402 13288
mp 36 14398 14403
intro 14404
gen 14405
gen 14406
gen 14407
mp 47 14389 14408
intro 14409
+ 17 198
= 14411 13199
imp 14412 37
imp 38 14413
all 14414
= 2578 10513
imp 14416 109
ind 38
subst 13942 10513 1 10517 1209
subst 2240 2578 1 14419 13218
intro 14420
mp 14417 14418 14421
= 13253 9
inj 25 8
law 14424
= 2475 1
subst 14426 13199 9 14181 1209
= 1 2475
addS 17 1
law 14429
refl 14411
law 14431
subst 14428 14411 13253 14430 14432
subst 13255 14411 9 14427 14433
mp 14423 14425 14434
mp 36 1209 14435
intro 14436
intro 14437
gen 14438
mp 14415 14422 14439
gen 14440
gen 14441
mp 41 14410 14442
intro 14443
+ 117 18
= 14445 1
+ 14062 5
= 14447 1
+ 7938 1
+ 17 117
+ 14450 1
= 14451 8644
spec 2515 17 2516
spec 14452 1 14453
= 14447 13
spec 5703 5 5704
refl 19
law 14457
subst 14455 18 7938 14456 14458
subst 14448 14449 31 14454 14459
= 1 14447
+ 14062 1
= 14462 8643
spec 2724 5 2725
spec 14463 1 14464
subst 14461 19 20 14465 14458
subst 14446 19 31 14460 14466
gen 14467
gen 14468
gen 14469
mp 35 14444 14470
intro 14471
+ 17 13
+ 140 17
= 1 14474
spec 2724 1 2725
spec 2514 5 14476
refl 26
law 14478
subst 14475 26 14473 14477 14479
= 14445 118
refl 20
law 14482
subst 14481 8 13 8173 14483
subst 14446 14473 26 14480 14484
subst 14448 20 26 14485 14465
gen 14486
gen 14487
gen 14488
mp 30 14472 14489
intro 14490
+ 18 198
+ 17 13199
= 14492 14493
imp 21 14494
all 14495
+ 8 0
+ 5 10513
= 14497 14498
ind 21
+ 18 0
= 14501 1
= 18 25
= 1 2578
refl 10513
law 14505
subst 14504 10513 1 10517 14506
refl 8
law 14508
subst 14503 1 10513 14507 14509
add0 8
law 14511
subst 14502 8 14498 14510 14512
mp 14499 14500 14513
+ 14062 6
= 14515 1
s 19
s 14447
= 14518 1
s 20
s 14445
= 14521 1
+ 17 9
+ 117 14132
= 14524 118
= 1 13213
subst 14526 13199 9 14181 13226
refl 14523
law 14528
subst 14525 9 13199 14527 14529
= 1 14524
addS 17 8
law 14532
subst 14531 14523 14520 14533 14529
subst 14522 14523 14493 14530 14534
= 14518 198
refl 14517
law 14537
subst 14536 19 20 1209 14538
subst 14519 14520 14493 14535 14539
addS 18 1
law 14541
subst 14516 14517 14493 14540 14542
intro 14543
gen 14544
mp 14496 14514 14545
gen 14546
gen 14547
mp 24 14491 14548
intro 14549
= 13199 10477
imp 14 14551
all 14552
= 10513 2
ind 14
+ 0 5
= 1 14556
refl 2
law 14558
subst 14557 2 1 13962 14559
subst 13940 1 2 14560 10517
mp 14554 14555 14561
= 14132 1
s 13
= 1 10480
spec 11 1 1209
spec 10 5 14566
subst 14565 10477 14564 14567 10529
= 14132 198
refl 9
law 14570
subst 14569 8 13 1209 14571
subst 14563 14564 10477 14568 14572
subst 13214 9 10477 14573 14181
intro 14574
gen 14575
mp 14553 14562 14576
gen 14577
mp 16 14550 14578
intro 14579
+ 6 198
s 13199
= 14581 14582
imp 10 14583
all 14584
+ 198 0
= 14586 10514
ind 10
+ 6 0
= 14589 1
subst 13152 1 10513 14507 13175
add0 198
law 14592
subst 14590 198 10514 14591 14593
mp 14587 14588 14594
+ 173 6
= 14596 1
s 7
s 10483
= 14599 1
s 9
s 14132
= 14602 198
refl 14601
law 14604
subst 14603 9 13199 14527 14605
= 14599 198
refl 14598
law 14608
subst 14607 7 9 1209 14609
subst 14600 14601 14582 14606 14610
addS 6 1
law 14612
subst 14597 14598 14582 14611 14613
intro 14614
gen 14615
mp 14585 14595 14616
gen 14617
mp 12 14580 14618
intro 14619
+ 0 198
= 14621 198
imp 3 14622
all 14623
+ 0 0
= 14625 0
ind 3
add0 0
law 14628
mp 14626 14627 14629
+ 0 6
= 14631 1
s 2
s 14556
= 14634 198
refl 14633
law 14636
subst 14635 2 1 1209 14637
addS 0 1
law 14639
subst 14632 14633 198 14638 14640
intro 14641
gen 14642
mp 14624 14630 14643
mp 4 14620 14644"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → ((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0)))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0)))) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))))) :=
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
