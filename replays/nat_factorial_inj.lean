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
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
* 27 5
s 53
+ 54 3
s 27
* 56 36
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 53
= 43 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
imp 52 71
imp 33 72
all 73
all 74
s 43
+ 76 3
v n5
s 78
* 79 5
s 80
= 77 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 43
= 17 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 75 95
imp 96 7
imp 97 7
imp 26 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
v n8
= 28 107
imp 108 7
all 109
imp 110 7
imp 111 72
all 112
all 113
s 36
+ 115 3
v n6
s 117
* 118 5
s 119
= 116 120
imp 121 7
all 122
imp 123 7
* 3 120
+ 125 36
= 17 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 114 134
imp 135 7
imp 136 7
imp 26 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
= 5 3
imp 145 146
imp 106 147
all 148
all 149
= 3 5
imp 150 151
imp 151 150
imp 153 7
imp 152 154
imp 155 7
imp 10 156
all 157
all 158"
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
* 173 5
s 257
+ 258 1
s 173
* 260 117
s 261
= 259 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 257
= 132 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
imp 256 275
imp 241 276
all 277
all 278
imp 237 89
imp 279 280
imp 281 89
imp 282 89
imp 237 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
+ 51 1
= 292 6
imp 293 89
all 294
imp 295 89
all 296
= 292 17
imp 298 89
all 299
imp 300 89
= 292 5
imp 302 89
all 303
imp 304 89
= 292 69
imp 306 89
all 307
imp 308 89
imp 305 309
imp 301 310
all 311
all 312
* 117 1
= 314 17
imp 315 89
all 316
imp 317 89
= 314 69
imp 319 89
all 320
imp 321 89
imp 318 322
all 323
all 324
all 325
imp 178 113
all 327
all 328
= 25 69
imp 330 89
all 331
imp 332 89
imp 305 333
all 334
all 335
= 8 117
imp 337 89
all 338
imp 339 89
= 59 17
imp 341 89
all 342
imp 343 89
imp 340 344
imp 305 345
all 346
imp 126 89
imp 347 348
imp 349 89
imp 350 89
imp 305 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
s 117
= 7 359
imp 360 89
all 361
imp 362 89
* 359 1
+ 364 5
= 365 17
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 372 89
all 373
imp 374 89
all 375
all 376
* 243 1
+ 378 5
= 379 132
imp 380 89
all 381
imp 382 89
imp 383 89
imp 247 384
imp 385 89
imp 386 256
all 387
all 388
all 389
all 390
imp 256 89
all 392
imp 393 89
all 394
all 395
all 396
imp 305 202
all 398
* 5 5
* 5 400
s 401
= 58 402
imp 403 89
all 404
imp 405 89
imp 305 406
all 407
* 117 17
* 409 59
* 153 70
= 410 411
all 412
all 413
all 414
all 415
= 292 132
imp 417 89
all 418
imp 419 89
= 8 132
imp 421 89
all 422
imp 423 89
v n5
= 59 425
imp 426 89
all 427
imp 428 89
imp 424 429
imp 305 430
all 431
= 25 117
imp 433 89
all 434
imp 435 89
= 7 17
imp 437 89
all 438
imp 439 89
* 173 425
s 441
* 442 5
* 359 425
s 444
* 445 1
s 446
= 443 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 440 454
imp 436 455
imp 432 456
imp 420 457
all 458
all 459
all 460
all 461
s 70
* 5 463
+ 464 1
* 17 465
s 466
s 69
* 468 463
= 467 469
all 470
all 471
all 472
= 59 117
imp 474 89
all 475
imp 476 89
imp 209 477
imp 305 478
all 479
= 7 117
imp 481 89
all 482
imp 483 89
* 6 132
s 485
* 486 1
* 359 132
s 488
* 489 17
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 484 495
all 496
imp 497 89
all 498
imp 499 89
imp 480 500
imp 301 501
all 502
all 503
s 364
+ 409 5
* 505 506
+ 17 507
* 1 506
+ 509 17
* 510 359
+ 511 5
= 508 512
all 513
all 514
all 515
all 516
= 174 489
imp 518 89
all 519
imp 520 89
* 1 489
+ 522 17
= 425 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
* 489 1
= 531 5
imp 532 89
all 533
imp 534 89
+ 425 5
= 536 523
imp 537 89
all 538
imp 539 89
imp 540 89
imp 521 541
imp 542 89
imp 535 543
imp 530 544
all 545
all 546
all 547
all 548
all 549
= 292 117
imp 551 89
all 552
imp 553 89
= 59 132
imp 555 89
all 556
imp 557 89
imp 340 558
imp 305 559
all 560
= 5 523
imp 562 89
all 563
imp 564 89
imp 565 89
imp 521 566
imp 567 89
= 174 425
imp 569 89
all 570
imp 571 89
v n6
* 173 573
s 574
= 7 575
imp 576 89
all 577
imp 578 89
v n7
* 1 575
+ 581 5
= 580 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 579 587
imp 588 89
= 117 582
imp 590 89
all 591
imp 592 89
imp 593 89
imp 579 594
imp 595 89
imp 589 596
imp 572 597
all 598
all 599
imp 600 89
imp 568 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 340 606
imp 561 607
imp 554 608
all 609
all 610
all 611
all 612
imp 256 424
all 614
all 615
all 616
all 617
imp 205 440
all 619
all 620
s 132
+ 622 1
s 425
= 623 624
imp 625 89
all 626
imp 627 89
* 622 5
+ 629 117
= 630 425
* 622 1
+ 632 17
= 633 425
imp 634 209
imp 631 635
imp 628 636
all 637
all 638
all 639
all 640
all 641
all 642
= 174 359
imp 644 89
all 645
imp 646 89
+ 364 17
= 648 132
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
= 365 132
imp 656 89
all 657
imp 658 89
imp 659 89
imp 363 660
imp 661 89
imp 662 109
imp 655 663
all 664
all 665
all 666
all 667
imp 256 386
all 669
all 670
all 671
all 672
= 7 489
imp 674 89
all 675
imp 676 89
+ 522 5
= 425 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 109
imp 530 686
all 687
all 688
all 689
all 690
all 691
= 133 5
imp 693 89
all 694
imp 695 89
* 173 132
s 697
= 7 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 5
= 117 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 589 711
imp 572 712
all 713
all 714
imp 715 89
all 716
imp 717 89
imp 696 718
imp 347 719
imp 305 720
all 721
all 722
all 723
all 724
+ 359 1
s 629
= 726 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 117
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 174 573
imp 741 89
all 742
imp 743 89
* 173 580
s 745
= 7 746
imp 747 89
all 748
imp 749 89
v n8
* 1 746
+ 752 5
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 750 758
imp 759 89
imp 760 256
imp 744 761
all 762
all 763
imp 764 89
imp 740 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
all 775
all 776
* 173 751
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n9
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 589
imp 572 794
all 795
all 796
= 174 117
imp 798 89
all 799
imp 800 89
= 425 704
imp 802 89
all 803
imp 804 89
imp 805 89
imp 702 806
imp 807 89
imp 808 589
imp 801 809
imp 797 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
imp 744 276
all 819
all 820
imp 740 89
imp 821 822
imp 823 89
imp 824 89
imp 237 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
s 573
= 174 834
imp 835 89
all 836
imp 837 89
imp 838 276
all 839
all 840
* 622 117
s 842
+ 843 1
s 622
* 845 5
s 846
= 844 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 842
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
imp 860 89
imp 841 861
imp 862 89
imp 863 89
imp 237 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 833 872
all 873
all 874
imp 833 89
all 876
imp 877 89
all 878
imp 191 89
imp 880 209
all 881
all 882
= 623 117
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
imp 301 894
imp 887 895
all 896
all 897
all 898
all 899
= 726 224
imp 901 89
all 902
imp 903 89
+ 229 117
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 89
imp 279 913
imp 914 89
imp 915 89
imp 237 916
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
= 726 847
imp 928 89
all 929
imp 930 89
+ 852 117
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 841 940
imp 941 89
imp 942 89
imp 237 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 174 580
imp 952 89
all 953
imp 954 89
imp 955 276
all 956
all 957
* 624 5
s 959
= 726 960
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
imp 237 977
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
imp 833 305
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
= 623 960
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
imp 237 1026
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
+ 751 573
= 174 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 276
all 1045
all 1046
+ 573 132
s 1048
* 1049 5
s 1050
= 726 1051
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
imp 237 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 314 5
imp 1077 89
all 1078
imp 1079 89
imp 1076 1080
all 1081
all 1082
imp 833 1083
all 1084
all 1085
= 174 751
imp 1087 89
all 1088
imp 1089 89
imp 1090 276
all 1091
all 1092
* 834 5
s 1094
= 623 1095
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
imp 237 1112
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
= 726 1095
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
imp 237 1150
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
imp 440 1162
imp 305 1163
all 1164
all 1165
= 174 51
imp 1167 89
all 1168
imp 1169 89
imp 1170 276
all 1171
all 1172
* 221 5
s 1174
= 222 1175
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
imp 237 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
= 222 132
imp 1201 89
all 1202
imp 1203 89
= 117 17
imp 109 1205
imp 985 1206
imp 1120 1207
imp 1204 1208
all 1209
all 1210
all 1211
all 1212
= 1 5
imp 1158 109
imp 1034 1215
all 1216
all 1217
imp 1214 1218
imp 1218 1214
hyp
spec 878 1 1221
= 5 17
imp 1158 89
all 1224
spec 878 17 1221
= 17 117
= 222 117
imp 1228 89
all 1229
imp 1230 89
+ 624 1
= 1232 1095
imp 1233 89
all 1234
imp 1235 89
+ 1100 425
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 1093 1245
imp 1246 89
imp 1247 89
imp 237 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 174 784
imp 1257 89
all 1258
imp 1259 89
imp 1260 276
all 1261
all 1262
s 580
* 1264 5
s 1265
= 726 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 117
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1263 1280
imp 1281 89
imp 1282 89
imp 237 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
= 17 1
= 117 132
imp 1292 1293
imp 1291 1294
imp 1256 1295
imp 1204 1296
= 222 425
imp 1298 89
all 1299
imp 1300 89
= 623 1266
imp 1302 89
all 1303
imp 1304 89
+ 1271 132
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1263 1314
imp 1315 89
imp 1316 89
imp 237 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
v n10
= 174 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 276
all 1331
all 1332
s 751
* 1334 5
s 1335
= 726 1336
imp 1337 89
all 1338
imp 1339 89
* 1 1336
+ 1341 117
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
imp 1333 1350
imp 1351 89
imp 1352 89
imp 237 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
= 132 425
imp 109 1362
imp 1361 1363
imp 1325 1364
imp 1301 1365
all 1366
= 222 573
imp 1368 89
all 1369
imp 1370 89
= 623 1336
imp 1372 89
all 1373
imp 1374 89
+ 1341 132
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 1383 89
imp 1333 1384
imp 1385 89
imp 1386 89
imp 237 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
= 425 17
imp 109 1396
imp 985 1397
imp 1395 1398
imp 1371 1399
all 1400
all 1401
spec 1212 17 1221
spec 1402 117 1403
spec 1367 5 1404
spec 1297 1 1405
mp 1231 1406 1221
mp 1034 1407 1221
mp 1158 1408 1221
mp 109 1409 1221
intro 1410
imp 1291 1292
imp 1256 1412
imp 1361 109
imp 1325 1414
all 1415
spec 1416 5 1221
spec 1413 1 1417
mp 1034 1418 1221
mp 1158 1419 1221
mp 109 1411 1420
mp 1227 1221 1421
intro 1422
gen 1423
mp 1225 1226 1424
intro 1425
dne 1426
mp 1223 1221 1427
intro 1428
gen 1429
mp 877 1222 1430
intro 1431
dne 1432
intro 1433
mp 1220 1221 1434
= 1232 1266
imp 1436 89
all 1437
imp 1438 89
+ 1271 425
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
imp 1447 89
imp 1263 1448
imp 1449 89
imp 1450 89
imp 237 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 1412
imp 1395 1414
all 1461
spec 1038 117 1221
spec 1462 5 1463
spec 1460 1 1464
imp 572 276
all 1466
all 1467
* 359 5
s 1469
= 1232 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 425
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 237 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
subst 1495 17 117 1221 1221
mp 1120 1465 1496
mp 1158 1497 1221
intro 1498
intro 1499
gen 1500
gen 1501
intro 1502
mp 1219 1435 1503
intro 1504
intro 1505
gen 1506
gen 1507
intro 1508
= 118 132
imp 1510 89
all 1511
imp 1512 89
+ 425 1
= 1514 5
imp 1515 89
all 1516
imp 1517 89
= 8 425
imp 1519 89
all 1520
imp 1521 89
= 132 1
imp 1522 1523
imp 1518 1524
spec 219 117 1221
spec 1525 17 1526
= 726 132
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
= 623 5
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1537 424
spec 882 17 1221
spec 1538 117 1539
spec 194 1 1221
spec 193 5 1541
imp 1291 191
imp 1120 1543
imp 1361 191
imp 1325 1545
all 1546
= 7 425
imp 1548 89
all 1549
imp 1550 89
v n11
= 174 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 276
all 1557
all 1558
s 784
* 1560 5
s 1561
= 726 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 117
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 237 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 191
imp 1034 1588
all 1589
all 1590
imp 1551 1591
imp 305 1592
spec 1165 117 1221
spec 1593 17 1594
= 292 221
imp 1596 89
all 1597
imp 1598 89
= 222 5
imp 1600 89
all 1601
imp 1602 89
imp 1603 305
imp 1599 1604
imp 113 305
imp 301 1606
all 1607
spec 130 51 1221
spec 1608 221 1609
spec 1605 17 1610
spec 107 51 1221
mp 1599 1611 1612
= 222 51
imp 1614 89
all 1615
imp 1616 89
spec 186 51 1221
= 8 51
imp 1619 89
all 1620
imp 1621 89
= 222 17
imp 1623 89
all 1624
imp 1625 89
imp 113 1603
imp 1626 1627
all 1628
spec 130 221 1221
spec 1629 1 1630
spec 1628 51 1631
imp 1291 1603
imp 1200 1633
= 623 1175
imp 1635 89
all 1636
imp 1637 89
+ 1180 132
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1173 1647
imp 1648 89
imp 1649 89
imp 237 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 1545
all 1659
= 292 51
imp 1661 89
all 1662
imp 1663 89
spec 1593 51 1594
spec 296 0 1221
mp 1664 1665 1666
mp 1204 1667 1221
spec 1660 51 1668
spec 1634 5 1669
mp 1200 1670 1221
mp 1120 1671 1221
subst 1603 5 1 1221 1672
mp 1603 1632 1673
= 726 1175
imp 1675 89
all 1676
imp 1677 89
+ 1180 117
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1173 1687
imp 1688 89
imp 1689 89
imp 237 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 113
imp 1120 1699
imp 1325 1699
all 1701
= 118 51
imp 1703 89
all 1704
imp 1705 89
imp 1395 1128
all 1707
all 1708
imp 696 1709
spec 1133 17 1221
spec 1710 51 1711
imp 1231 89
imp 1603 89
imp 1714 1622
spec 882 51 1221
spec 1715 17 1716
mp 1713 1717 1221
mp 1706 1712 1718
spec 1702 1 1719
spec 1700 51 1720
mp 985 1721 1221
mp 1200 1722 1221
mp 1622 1674 1723
mp 1617 1618 1724
intro 1725
dne 1726
mp 1231 1613 1727
mp 554 1595 1728
mp 1531 1729 1221
spec 1547 1 1730
spec 1544 5 1731
mp 985 1732 1221
mp 1120 1733 1221
mp 440 1542 1734
= 1 17
refl 5
law 1737
subst 1736 5 1 1221 1738
mp 1214 1735 1739
intro 1740
mp 1532 1540 1741
mp 137 1527 1742
imp 887 89
= 1232 5
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1749 1522
spec 882 117 1221
spec 1750 17 1751
= 726 5
imp 1753 89
all 1754
imp 1755 89
imp 1292 89
imp 1756 1757
spec 194 5 1221
spec 1758 1 1759
imp 1158 1756
imp 1459 1761
imp 1395 1543
all 1763
= 7 132
imp 1765 89
all 1766
imp 1767 89
imp 1034 1545
all 1769
all 1770
imp 1768 1771
imp 305 1772
spec 1165 17 1221
spec 1773 117 1774
spec 1605 117 1610
mp 1599 1776 1612
mp 1204 1777 1221
mp 420 1775 1778
mp 887 1779 1221
spec 1764 5 1780
spec 1762 1 1781
mp 1120 1782 1221
mp 985 1783 1221
mp 191 1760 1784
mp 109 1785 1221
intro 1786
mp 1744 1752 1787
mp 1513 1743 1788
intro 1789
intro 1790
intro 1791
intro 1792
gen 1793
gen 1794
gen 1795
gen 1796
mp 1213 1509 1797
intro 1798
* 51 51
spec 56 51 1221
* 51 117
s 1802
+ 1803 1
= 1804 1175
imp 1805 89
all 1806
imp 1807 89
+ 1180 1802
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 1173 1817
imp 1818 89
imp 1819 89
imp 237 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 924 1828
spec 874 0 1221
spec 1829 51 1830
mp 291 1831 1221
subst 1698 1800 51 1801 1832
mp 1200 1799 1833
intro 1834
* 359 17
+ 1836 1
= 1837 5
imp 1838 89
all 1839
imp 1840 89
= 174 1836
imp 1842 89
all 1843
imp 1844 89
= 726 842
imp 1846 89
all 1847
imp 1848 89
+ 842 1
= 1850 5
imp 1851 89
all 1852
imp 1853 89
imp 1854 1756
imp 1849 1855
= 623 17
imp 1857 89
all 1858
imp 1859 89
imp 113 1536
imp 1860 1861
all 1862
spec 130 6 1221
spec 1863 257 1864
spec 1856 1 1865
= 7 842
imp 1867 89
all 1868
imp 1869 89
spec 56 5 1221
= 25 17
imp 1872 89
all 1873
imp 1874 89
= 222 359
imp 1876 89
all 1877
imp 1878 89
= 222 622
imp 1880 89
all 1881
imp 1882 89
= 1804 629
imp 1884 89
all 1885
imp 1886 89
imp 126 1887
imp 554 1888
imp 1883 1889
= 222 624
imp 1891 89
all 1892
imp 1893 89
* 51 17
s 1895
+ 1896 1
= 1897 959
imp 1898 89
all 1899
imp 1900 89
imp 113 1901
imp 301 1902
imp 1894 1903
all 1904
= 1897 153
imp 1906 89
all 1907
imp 1908 89
imp 113 1909
imp 301 1910
imp 1231 1911
all 1912
all 1913
spec 899 51 1221
spec 1914 173 1915
spec 1905 5 1916
spec 1890 5 1917
= 222 6
imp 1919 89
all 1920
imp 1921 89
imp 305 1922
spec 180 51 1221
spec 1923 17 1924
mp 554 1925 1221
mp 1879 1918 1926
imp 1158 305
spec 998 17 1221
spec 1928 5 1929
mp 1034 1930 1221
mp 301 1927 1931
spec 97 5 1221
mp 1875 1932 1933
subst 1870 223 5 1871 1934
mp 1845 1866 1935
= 174 1264
imp 1937 89
all 1938
imp 1939 89
imp 1940 276
all 1941
all 1942
* 624 132
s 1944
+ 1945 1
s 624
* 1947 5
s 1948
= 1946 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 1944
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 1943 1963
imp 1964 89
imp 1965 89
imp 237 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 174 1334
imp 1975 89
all 1976
imp 1977 89
imp 1978 276
all 1979
all 1980
* 834 425
s 1982
+ 1983 1
s 834
* 1985 5
s 1986
= 1984 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 1982
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
imp 2000 89
imp 1981 2001
imp 2002 89
imp 2003 89
imp 237 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1291 1854
imp 2012 2013
= 174 1560
imp 2015 89
all 2016
imp 2017 89
imp 2018 276
all 2019
all 2020
s 1264
* 2022 5
s 2023
= 623 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 132
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2021 2038
imp 2039 89
imp 2040 89
imp 237 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1361 113
imp 2049 2050
all 2051
s 1326
= 174 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 276
all 2058
all 2059
s 1334
* 2061 5
s 2062
= 623 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 132
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2060 2077
imp 2078 89
imp 2079 89
imp 237 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 1128
all 2089
all 2090
imp 1536 2091
spec 1133 173 1221
spec 2092 117 2093
mp 1531 2094 1221
spec 2052 257 2095
spec 2014 1 2096
* 834 117
s 2098
+ 2099 1
= 2100 1987
imp 2101 89
all 2102
imp 2103 89
+ 1992 2098
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 2112 89
imp 1981 2113
imp 2114 89
imp 2115 89
imp 237 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 1158 2124
spec 874 17 1221
spec 2125 5 2126
mp 1034 2127 1221
mp 1974 2097 2128
mp 1158 2129 1221
mp 1841 1936 2130
intro 2131
intro 2132
gen 2133
gen 2134
intro 2135
intro 2136
gen 2137
gen 2138
mp 1166 1835 2139
intro 2140
imp 197 126
imp 1080 2142
spec 1006 5 1221
spec 2143 1 2144
imp 1158 1080
imp 1459 2146
imp 1291 1003
imp 1395 2148
all 2149
= 623 1562
imp 2151 89
all 2152
imp 2153 89
+ 1567 132
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 1559 2163
imp 2164 89
imp 2165 89
imp 237 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1121
all 2175
all 2176
imp 1518 2177
spec 1126 117 1221
spec 2178 17 2179
mp 137 2180 1221
spec 2150 5 2181
spec 2147 1 2182
mp 1120 2183 1221
mp 985 2184 1221
mp 1003 2145 2185
= 0 1
imp 2187 89
imp 305 2188
spec 194 0 1221
spec 2189 1 2190
spec 1928 1 1929
mp 985 2192 1221
mp 305 2191 2193
refl 1
law 2195
subst 1214 1 0 1221 2196
mp 2187 2194 2197
intro 2198
mp 197 2186 2199
intro 2200
intro 2201
gen 2202
gen 2203
intro 2204
gen 2205
gen 2206
mp 1134 2141 2207
intro 2208
+ 784 425
= 174 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 276
all 2215
all 2216
+ 580 117
s 2218
* 2219 5
s 2220
= 623 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 132
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 2217 2235
imp 2236 89
imp 2237 89
imp 237 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
+ 1326 573
= 174 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 276
all 2252
all 2253
+ 751 132
s 2255
* 2256 5
s 2257
= 726 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 117
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2254 2272
imp 2273 89
imp 2274 89
imp 237 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
* 132 1
= 2284 5
imp 2285 89
all 2286
imp 2287 89
imp 2283 2288
+ 1552 573
= 174 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 276
all 2295
all 2296
+ 784 132
s 2298
* 2299 5
s 2300
= 726 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 117
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
imp 2314 89
imp 2297 2315
imp 2316 89
imp 2317 89
imp 237 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
* 425 1
= 2327 5
imp 2328 89
all 2329
imp 2330 89
imp 2326 2331
all 2332
v n12
+ 2334 573
= 174 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 276
all 2340
all 2341
+ 1326 132
s 2343
* 2344 5
s 2345
= 726 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 117
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2359 89
imp 2342 2360
imp 2361 89
imp 2362 89
imp 237 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 1080
all 2372
all 2373
imp 1361 2374
spec 1085 132 1221
spec 2375 17 2376
mp 1459 2377 1221
spec 2333 1 2378
spec 2289 5 2379
= 1 536
refl 133
law 2382
subst 2381 133 117 1221 2383
subst 1495 117 133 2384 1221
mp 2246 2380 2385
mp 318 1221 2386
intro 2387
gen 2388
mp 136 1221 2389
intro 2390
dne 2391
intro 2392
intro 2393
gen 2394
gen 2395
intro 2396
gen 2397
gen 2398
mp 1127 2209 2399
intro 2400
+ 751 834
= 174 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 276
all 2407
all 2408
+ 573 622
s 2410
* 2411 5
s 2412
= 726 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 117
= 17 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
imp 2426 89
imp 2409 2427
imp 2428 89
imp 2429 89
imp 237 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 1080
all 2439
imp 1082 2440
all 2441
+ 580 0
= 174 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 276
all 2448
all 2449
+ 425 0
s 2451
* 2452 5
s 2453
= 726 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 117
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2450 2468
imp 2469 89
imp 2470 89
imp 237 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 1003
all 2480
ind 1082
imp 1292 1080
spec 1009 5 1221
spec 2483 1 2484
imp 1158 1292
imp 1256 2486
imp 1291 109
imp 1325 2488
all 2489
spec 1038 17 1221
spec 2490 5 2491
spec 2487 1 2492
mp 1034 2493 1221
= 623 1470
imp 2495 89
all 2496
imp 2497 89
+ 1475 132
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
imp 1468 2507
imp 2508 89
imp 2509 89
imp 237 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
+ 17 0
add0 17
law 2520
subst 2518 2519 17 2521 1221
mp 985 2494 2522
mp 109 2485 2523
intro 2524
gen 2525
mp 2481 2482 2526
+ 784 580
= 174 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 276
all 2533
all 2534
+ 580 425
s 2536
* 2537 5
s 2538
= 726 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 117
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2552 89
imp 2535 2553
imp 2554 89
imp 2555 89
imp 237 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
s 138
* 2565 1
= 5 2566
imp 2567 89
imp 2564 2568
imp 2569 89
imp 2570 89
all 2571
s 1040
= 174 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 276
all 2578
all 2579
s 1049
* 2581 5
s 2582
= 726 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 117
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 237 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
s 2528
= 174 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 276
all 2614
all 2615
s 2537
* 2617 5
s 2618
= 726 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 117
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
imp 2632 89
imp 2616 2633
imp 2634 89
imp 2635 89
imp 237 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
+ 1326 751
= 174 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 276
all 2650
all 2651
* 2573 5
s 2653
= 726 2654
imp 2655 89
all 2656
imp 2657 89
* 1 2654
+ 2659 117
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2658 2665
imp 2666 89
imp 2667 89
imp 2652 2668
imp 2669 89
imp 2670 89
imp 237 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
+ 425 117
s 2680
* 2681 1
= 5 2682
imp 2683 89
imp 2679 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2644 2689
spec 995 140 1221
spec 2690 1 2691
+ 117 6
s 140
+ 132 173
= 2695 1
+ 5 117
+ 51 2697
= 1 2565
= 2565 1
+ 2697 51
+ 17 132
+ 2702 51
= 2703 1
+ 51 117
+ 5 2705
+ 17 292
+ 51 25
= 2707 2708
+ 117 8
+ 5 118
= 2710 2711
all 2712
spec 34 5 1221
spec 2713 51 2714
spec 2709 117 2715
+ 117 51
+ 5 2717
+ 132 51
+ 17 2719
= 2720 25
+ 1 132
= 133 2722
spec 15 117 1221
spec 2723 51 2724
refl 2718
law 2726
subst 2721 2717 2705 2725 2727
+ 2702 1
+ 17 133
= 2729 2730
= 164 2710
all 2732
spec 23 5 1221
spec 2733 117 2734
spec 2731 51 2735
subst 2704 2718 2706 2728 2736
subst 2704 2706 2698 2716 2737
s 2697
= 1 2703
+ 2697 0
s 2741
+ 2702 0
s 2743
= 2744 198
add0 2697
law 2746
refl 2742
law 2748
subst 2745 2741 2697 2747 2749
addS 2697 0
law 2751
subst 2704 2742 2739 2750 2752
refl 2701
law 2754
subst 2740 2701 2739 2753 2755
= 2565 198
spec 2723 5 2724
refl 2694
law 2759
subst 2757 140 2697 2758 2760
subst 2700 2739 2701 2756 2761
subst 2700 2701 2698 2738 2762
subst 2699 2694 2698 2763 2760
+ 51 5
+ 117 2765
+ 51 17
+ 132 2767
= 2768 1
+ 51 140
+ 51 138
= 2771 292
refl 2770
law 2773
subst 2772 140 2697 2758 2774
+ 132 292
+ 51 133
= 2776 2777
+ 425 8
+ 5 1514
= 2779 2780
all 2781
spec 34 117 1221
spec 2782 51 2783
spec 2778 5 2784
subst 2769 2770 2698 2775 2785
= 2695 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1221
spec 2790 51 2791
+ 17 51
= 1 2793
= 2793 1
+ 5 0
s 2796
s 2519
= 2798 198
add0 5
law 2800
refl 2797
law 2802
subst 2799 2796 5 2801 2803
addS 5 0
law 2805
subst 2795 2797 6 2804 2806
refl 2789
law 2808
subst 2794 2789 6 2807 2809
subst 2788 2789 2765 2792 2810
refl 2693
law 2812
subst 2787 6 2765 2811 2813
subst 2696 2766 2698 2786 2814
subst 2696 2698 2694 2764 2815
subst 2518 2693 2694 2816 1221
mp 2608 2692 2817
= 2284 17
imp 2819 89
all 2820
imp 2821 89
subst 1736 5 2566 1221 1738
* 1 2565
* 5 2681
= 2825 1
* 1 17
* 1 132
+ 2827 2828
+ 1 2829
* 2681 5
= 1 2831
= 2831 1
+ 51 2702
* 2834 1
+ 117 425
+ 51 2836
* 2837 5
= 2838 1
* 2702 1
+ 55 2840
* 2836 5
+ 223 2842
= 2843 1
+ 1 2840
+ 5 2842
= 2846 8
= 2842 1
+ 70 2284
* 425 5
+ 153 2850
= 2851 1
+ 2827 2284
* 5 117
+ 2854 2850
+ 2854 1
= 2855 2856
* 1 425
= 2327 2858
spec 66 132 1221
spec 2859 1 2860
refl 2853
law 2862
subst 2857 2284 2828 2861 2863
+ 1 2850
= 2851 2865
* 1 117
= 314 2867
spec 66 17 1221
spec 2868 1 2869
refl 2849
law 2871
subst 2866 70 2827 2870 2872
subst 2852 2853 2829 2864 2873
* 2836 1
+ 314 2327
= 2875 2876
+ 132 5
* 2878 1
+ 2284 59
= 2879 2880
all 2881
spec 80 17 1221
spec 2882 132 2883
spec 2877 1 2884
subst 2848 2849 2829 2874 2885
refl 2845
law 2887
subst 2847 2840 2829 2886 2888
+ 1 2842
= 2843 2890
spec 56 1 1221
refl 2841
law 2893
subst 2891 55 1 2892 2894
subst 2844 2845 2830 2889 2895
* 2837 1
+ 55 2875
= 2897 2898
* 2765 1
+ 55 59
= 2900 2901
all 2902
spec 80 51 1221
spec 2903 2702 2904
spec 2899 1 2905
subst 2839 2841 2830 2896 2906
= 2831 64
= 2681 1
+ 2836 51
= 2910 1
+ 51 132
+ 17 2912
+ 117 292
+ 51 118
= 2914 2915
+ 132 8
+ 5 133
= 2917 2918
all 2919
spec 34 17 1221
spec 2920 51 2921
spec 2916 132 2922
+ 425 51
+ 117 2924
= 2925 118
+ 1 425
= 1514 2927
spec 15 132 1221
spec 2928 51 2929
refl 2720
law 2931
subst 2926 2719 2912 2930 2932
+ 2836 1
+ 117 1514
= 2934 2935
+ 2878 1
= 2937 2917
all 2938
spec 23 17 1221
spec 2939 132 2940
spec 2936 51 2941
subst 2911 2720 2913 2933 2942
subst 2911 2913 2834 2923 2943
s 2702
= 1 2910
+ 2836 0
s 2947
= 2948 198
add0 2702
law 2950
refl 2744
law 2952
subst 2949 2743 2702 2951 2953
addS 2702 0
law 2955
subst 2911 2744 2945 2954 2956
refl 2703
law 2958
subst 2946 2703 2945 2957 2959
= 2681 198
spec 2928 17 2929
refl 2565
law 2963
subst 2961 138 2702 2962 2964
subst 2909 2945 2703 2960 2965
subst 2909 2703 2834 2944 2966
refl 2566
law 2968
subst 2908 2565 2834 2967 2969
subst 2833 2835 2830 2907 2970
subst 2832 2566 2830 2971 2969
* 1 2834
* 5 2837
= 2974 1
* 1 2702
+ 52 2976
* 5 51
* 5 2836
+ 2978 2979
= 2980 1
+ 1 2976
+ 5 2979
= 2983 8
* 5 118
+ 2854 59
= 2985 2986
spec 74 1 1221
spec 73 17 2988
spec 2987 132 2989
refl 2982
law 2991
subst 2984 2976 2829 2990 2992
+ 1 2979
= 2980 2994
spec 53 1 1221
refl 2977
law 2997
subst 2995 52 1 2996 2998
subst 2981 2982 2830 2993 2999
* 5 292
+ 2978 59
= 3001 3002
spec 73 51 2988
spec 3003 2702 3004
subst 2975 2977 2830 3000 3005
= 2825 59
refl 2824
law 3008
subst 3007 2565 2834 2967 3009
subst 2826 2973 2830 3006 3010
subst 2826 2830 2566 2972 3011
= 2327 17
imp 3013 89
all 3014
imp 3015 89
= 2327 69
imp 3017 89
all 3018
imp 3019 89
imp 3016 3020
* 573 1
= 3022 17
imp 3023 89
all 3024
imp 3025 89
= 3022 69
imp 3027 89
all 3028
imp 3029 89
imp 3026 3030
all 3031
spec 325 117 1221
spec 3032 1 3033
spec 3021 2565 3034
imp 2679 2331
spec 3036 1 1221
mp 2564 3037 1221
mp 2288 3035 3038
subst 2331 2824 2566 3012 3039
subst 2331 2566 5 2823 3040
intro 3041
mp 2567 1221 1221
intro 3043
intro 3044
mp 2569 1221 3045
intro 3046
dne 3047
mp 2567 3042 3048
intro 3049
mp 2564 1221 1221
intro 3051
intro 3052
mp 2569 1221 3053
intro 3054
dne 3055
mp 2564 3050 3056
intro 3057
mp 2570 3058 1221
mp 2822 1221 3059
intro 3060
gen 3061
mp 2572 2818 3062
intro 3063
dne 3064
intro 3065
gen 3066
intro 3067
gen 3068
mp 2442 2527 3069
intro 3070
gen 3071
gen 3072
mp 1086 2401 3073
intro 3074
= 623 1949
imp 3076 89
all 3077
imp 3078 89
+ 1954 132
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3079 3085
imp 3086 89
imp 3087 89
imp 1943 3088
imp 3089 89
imp 3090 89
imp 237 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
= 726 1949
imp 3100 89
all 3101
imp 3102 89
+ 1954 117
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 1943 3112
imp 3113 89
imp 3114 89
imp 237 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 109
imp 3099 3124
all 3125
all 3126
imp 1038 3127
all 3128
= 623 224
imp 3130 89
all 3131
imp 3132 89
+ 229 132
= 17 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3133 3139
imp 3140 89
imp 3141 89
imp 279 3142
imp 3143 89
imp 3144 89
imp 237 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 924 109
imp 3153 3154
all 3155
all 3156
ind 1038
spec 926 1 1221
mp 924 3159 1221
subst 1214 1 51 3160 2196
spec 926 5 1221
mp 3153 3162 1221
subst 1292 51 1 3161 3163
intro 3164
intro 3165
gen 3166
gen 3167
mp 3157 3158 3168
= 17 364
imp 3170 89
imp 1158 3171
imp 3172 89
imp 3173 89
all 3174
= 726 1987
imp 3176 89
all 3177
imp 3178 89
+ 1992 117
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 1981 3188
imp 3189 89
imp 3190 89
imp 237 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 5 632
imp 3200 89
imp 1291 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3199 3206
spec 995 17 1221
spec 3207 5 3208
mp 3099 3209 1221
= 17 632
imp 3211 89
imp 1291 3212
imp 3213 89
imp 3214 89
all 3215
= 623 1987
imp 3217 89
all 3218
imp 3219 89
+ 1992 132
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 3228 89
imp 1981 3229
imp 3230 89
imp 3231 89
imp 237 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
= 726 2024
imp 3241 89
all 3242
imp 3243 89
+ 2029 117
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 2021 3253
imp 3254 89
imp 3255 89
imp 237 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
* 624 1
= 5 3265
imp 3266 89
imp 1361 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3264 3272
spec 995 117 1221
spec 3273 5 3274
mp 3240 3275 1221
* 624 17
= 3277 1
= 1 117
mp 3211 1221 1221
intro 3280
intro 3281
mp 3213 1221 3282
intro 3283
dne 3284
refl 17
law 3286
subst 3279 17 632 3285 3287
= 3277 3265
= 1232 1336
imp 3290 89
all 3291
imp 3292 89
+ 1341 425
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 1333 3302
imp 3303 89
imp 3304 89
imp 237 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 1361 1292
imp 3313 3314
imp 1587 109
imp 2174 3316
all 3317
spec 3318 5 1221
spec 3315 1 3319
= 117 629
imp 3321 89
imp 1325 3322
mp 1325 1221 1221
intro 3324
intro 3325
mp 3323 1221 3326
intro 3327
dne 3328
mp 1325 3320 3329
mp 1291 1221 1221
intro 3331
intro 3332
mp 3213 1221 3333
intro 3334
dne 3335
mp 1291 3330 3336
refl 629
law 3338
subst 3289 5 1 3337 3339
subst 3278 632 17 3288 3340
mp 3321 1221 1221
intro 3342
intro 3343
mp 3323 1221 3344
intro 3345
dne 3346
subst 1523 629 17 3341 3347
mp 1205 1221 3348
intro 3349
gen 3350
mp 3216 3276 3351
intro 3352
dne 3353
mp 37 1221 3354
intro 3355
gen 3356
mp 3175 3210 3357
intro 3358
dne 3359
intro 3360
intro 3361
gen 3362
gen 3363
intro 3364
gen 3365
mp 3129 3169 3366
mp 1039 3075 3367
intro 3368
spec 92 5 1221
subst 1080 5 1 1221 3370
intro 3371
gen 3372
gen 3373
mp 1010 3369 3374
intro 3375
+ 153 1
= 3377 17
imp 3378 89
all 3379
imp 3380 89
= 118 153
imp 3382 89
all 3383
imp 3384 89
= 133 151
imp 3386 89
all 3387
imp 3388 89
= 152 5
imp 3390 89
all 3391
imp 3392 89
imp 3393 696
imp 3389 3394
= 1514 17
imp 3396 89
all 3397
imp 3398 89
imp 113 1518
imp 3399 3400
all 3401
spec 130 17 1221
spec 3402 70 3403
spec 3395 5 3404
* 132 5
= 133 3406
imp 3407 89
all 3408
imp 3409 89
imp 305 3410
spec 335 17 1221
spec 3411 1 3412
imp 2188 305
imp 102 3414
spec 215 0 1221
spec 3415 1 3416
spec 102 1 1221
mp 102 3417 3418
refl 0
law 3420
subst 196 0 1 1221 3421
mp 196 1221 3422
intro 3423
mp 2188 3419 3424
mp 305 3413 3425
mp 3385 3405 3426
= 153 1
imp 3428 3393
spec 115 70 1221
spec 3429 5 3430
mp 1000 3431 1221
mp 3381 3427 3432
intro 3433
= 5 0
* 17 0
mul0 17
law 3437
= 153 314
refl 70
law 3440
subst 3439 1 0 1221 3441
subst 3428 3436 0 3438 3442
= 1 153
subst 3444 70 5 1221 3441
subst 1292 70 0 3443 3445
mp 3435 1221 3446
intro 3447
mp 197 3434 3448
mp 122 1221 3449
intro 3450
gen 3451
mp 1002 1221 3452
intro 3453
dne 3454
intro 3455
intro 3456
gen 3457
gen 3458
mp 1007 3376 3459
intro 3460
imp 951 305
all 3462
imp 998 3463
all 3464
imp 924 305
all 3466
ind 998
subst 305 51 1 3161 1666
intro 3469
gen 3470
mp 3467 3468 3471
= 5 364
imp 3473 89
imp 1158 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3123 3479
spec 995 5 1221
spec 3480 1 3481
mp 951 3482 1221
subst 1736 5 986 1221 1738
= 292 359
imp 3485 89
all 3486
imp 3487 89
= 292 622
imp 3489 89
all 3490
imp 3491 89
= 292 629
imp 3493 89
all 3494
imp 3495 89
imp 305 3496
imp 3492 3497
spec 312 173 1221
spec 3498 1 3499
spec 296 17 1221
mp 3488 3500 3501
spec 1928 1 1221
mp 985 3503 1221
mp 305 3502 3504
subst 305 986 5 3484 3505
intro 3506
mp 987 1221 1221
intro 3508
intro 3509
mp 989 1221 3510
intro 3511
dne 3512
mp 987 3507 3513
intro 3514
mp 985 1221 1221
intro 3516
intro 3517
mp 989 1221 3518
intro 3519
dne 3520
mp 985 3515 3521
intro 3522
mp 990 3523 1221
mp 301 1221 3524
intro 3525
gen 3526
mp 992 3483 3527
intro 3528
dne 3529
intro 3530
gen 3531
intro 3532
gen 3533
mp 3465 3472 3534
mp 999 3461 3535
intro 3536
imp 3175 89
= 117 632
imp 3539 89
imp 1291 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
s 3277
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 117 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
all 3560
= 425 249
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 247 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
all 3571
spec 396 5 1221
spec 3572 1 3573
spec 394 117 3574
= 132 3265
imp 3576 89
imp 1361 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
spec 3580 1 1221
= 132 230
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 228 3588
imp 3589 89
= 573 249
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 247 3595
imp 3596 89
= 573 268
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 266 3602
imp 3603 89
imp 3597 3604
imp 1090 3605
all 3606
all 3607
= 174 1095
imp 3609 89
all 3610
imp 3611 89
+ 1100 17
= 132 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 3608 3621
imp 3622 89
imp 3623 89
imp 3590 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
spec 1289 17 1221
= 222 1896
imp 3631 89
all 3632
imp 3633 89
* 1 1896
+ 3635 51
= 117 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
* 260 132
s 3644
= 259 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 257
= 425 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
imp 808 3658
imp 955 3659
all 3660
all 3661
imp 3662 3560
imp 3663 89
imp 3664 89
imp 3643 3665
imp 3666 89
spec 3627 5 1221
mp 3643 1221 1221
= 726 1334
imp 3670 89
all 3671
imp 3672 89
= 7 445
imp 3674 89
all 3675
imp 3676 89
* 1 445
+ 3678 5
= 573 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
+ 1470 1
s 359
* 3688 425
s 3689
= 3687 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 1469
= 573 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3686 3703
imp 3673 3704
* 260 573
s 3706
= 259 3707
imp 3708 89
all 3709
imp 3710 89
* 1 3707
+ 3712 257
= 580 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
imp 589 3720
imp 2018 3721
all 3722
spec 3723 5 1221
spec 3705 1 3724
+ 580 1
= 3726 1264
imp 3727 89
all 3728
imp 3729 89
= 726 751
imp 3731 89
all 3732
imp 3733 89
+ 751 1
= 3735 5
imp 3736 89
all 3737
imp 3738 89
imp 3739 1756
imp 3734 3740
spec 1863 573 1864
spec 3741 834 3742
mp 955 3743 1221
spec 107 573 1221
mp 3730 3744 3745
mp 1940 3725 3746
mp 808 3747 1221
intro 3748
intro 3749
gen 3750
gen 3751
mp 3662 1221 3752
mp 3559 3753 1221
intro 3754
mp 3664 3669 3755
intro 3756
mp 3667 3668 3757
intro 3758
mp 3629 3630 3759
intro 3760
mp 1291 1221 3761
+ 960 1
* 1947 17
s 3764
= 3763 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 959
= 117 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
= 623 3765
imp 3779 89
all 3780
imp 3781 89
+ 3770 132
= 117 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
* 1985 117
s 3791
= 1232 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 425
= 132 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
= 7 3792
imp 3806 89
all 3807
imp 3808 89
+ 3797 5
= 132 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 1523
imp 3805 3818
* 2022 132
s 3820
= 174 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 17
= 425 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
= 7 3821
imp 3835 89
all 3836
imp 3837 89
+ 3826 5
= 425 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 109
imp 3834 3847
all 3848
= 174 445
imp 3850 89
all 3851
imp 3852 89
+ 3678 17
= 573 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3686 109
imp 3861 3862
all 3863
all 3864
= 580 523
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 521 3870
imp 3871 89
= 580 678
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 677 3877
imp 3878 89
imp 3879 109
imp 3872 3880
all 3881
all 3882
all 3883
spec 691 17 1221
spec 3884 5 3885
spec 3865 622 3886
spec 3849 117 3887
spec 3819 632 3888
mp 3790 3889 1221
= 1232 624
imp 3891 89
all 3892
imp 3893 89
+ 834 1
= 3895 834
imp 3896 89
all 3897
imp 3898 89
= 7 2099
imp 3900 89
all 3901
imp 3902 89
* 1 2099
+ 3904 5
= 132 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
+ 1095 1
= 3913 3792
imp 3914 89
all 3915
imp 3916 89
+ 3797 1094
= 132 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3912 3925
imp 3899 3926
imp 1940 3659
all 3928
spec 3929 132 1221
spec 3927 1 3930
spec 97 622 1221
mp 3894 3931 3932
mp 3559 3933 1221
mp 3778 3890 3934
mp 3539 3762 3935
intro 3936
mp 3542 3583 3937
intro 3938
mp 3582 1221 3939
intro 3940
gen 3941
mp 3561 3575 3942
intro 3943
dne 3944
intro 3945
mp 939 1221 1221
intro 3947
intro 3948
mp 941 1221 3949
intro 3950
dne 3951
mp 939 3946 3952
intro 3953
mp 841 1221 1221
intro 3955
intro 3956
mp 941 1221 3957
intro 3958
dne 3959
mp 841 3954 3960
intro 3961
mp 942 1221 1221
intro 3963
intro 3964
mp 944 1221 3965
intro 3966
dne 3967
mp 942 3962 3968
intro 3969
mp 237 1221 1221
intro 3971
intro 3972
mp 944 1221 3973
intro 3974
dne 3975
mp 237 3970 3976
intro 3977
mp 945 3978 1221
mp 3545 1221 3979
intro 3980
gen 3981
mp 947 1221 3982
intro 3983
dne 3984
mp 3538 1221 3985
intro 3986
gen 3987
mp 950 1221 3988
intro 3989
dne 3990
intro 3991
gen 3992
gen 3993
mp 996 3537 3994
intro 3995
= 5 51
= 17 51
= 623 1896
imp 3999 89
all 4000
imp 4001 89
+ 3635 132
= 117 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
= 7 1896
imp 4011 89
all 4012
imp 4013 89
+ 3635 5
= 117 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
= 117 1
imp 4022 4023
imp 4010 4024
= 174 1803
imp 4026 89
all 4027
imp 4028 89
* 1 1803
+ 4030 17
= 132 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
= 7 1803
imp 4039 89
all 4040
imp 4041 89
+ 4030 5
= 132 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
imp 4050 109
imp 4038 4051
all 4052
= 573 523
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 521 4058
imp 4059 89
= 573 678
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 677 4065
imp 4066 89
imp 4067 109
imp 4060 4068
all 4069
all 4070
all 4071
spec 691 5 1221
spec 4072 1 4073
spec 689 0 4074
spec 4053 17 4075
spec 4025 51 4076
mp 912 4077 1221
mp 237 4078 1221
intro 4079
mp 912 1221 1221
intro 4081
intro 4082
mp 914 1221 4083
intro 4084
dne 4085
mp 912 4080 4086
intro 4087
mp 279 1221 1221
intro 4089
intro 4090
mp 914 1221 4091
intro 4092
dne 4093
mp 279 4088 4094
intro 4095
mp 915 1221 1221
intro 4097
intro 4098
mp 917 1221 4099
intro 4100
dne 4101
mp 915 4096 4102
intro 4103
mp 917 1221 3973
intro 4105
dne 4106
mp 237 4104 4107
intro 4108
mp 918 4109 1221
mp 3998 1221 4110
intro 4111
gen 4112
mp 920 1221 4113
intro 4114
dne 4115
mp 3997 1221 4116
intro 4117
gen 4118
mp 923 1221 4119
intro 4120
dne 4121
intro 4122
gen 4123
mp 927 3996 4124
intro 4125
* 622 17
+ 4127 1
= 4128 153
imp 4129 89
all 4130
imp 4131 89
= 889 4127
imp 4133 89
all 4134
imp 4135 89
* 425 117
s 4137
+ 4138 1
* 624 117
= 4139 4140
imp 4141 89
all 4142
imp 4143 89
+ 4140 1
= 4145 5
imp 4146 89
all 4147
imp 4148 89
= 4139 5
imp 4150 89
all 4151
imp 4152 89
imp 4149 4153
imp 4144 4154
* 573 132
s 4156
+ 4157 1
= 4158 17
imp 4159 89
all 4160
imp 4161 89
= 4158 5
imp 4163 89
all 4164
imp 4165 89
imp 113 4166
imp 4162 4167
all 4168
s 153
spec 130 4170 1221
spec 4169 1469 4171
spec 4155 70 4172
+ 151 51
+ 4174 1
= 4175 4127
imp 4176 89
all 4177
imp 4178 89
= 889 4174
imp 4180 89
all 4181
imp 4182 89
+ 4137 51
= 4139 4184
imp 4185 89
all 4186
imp 4187 89
+ 4184 1
= 4189 5
imp 4190 89
all 4191
imp 4192 89
imp 4193 4153
imp 4188 4194
+ 153 51
spec 4169 4196 4171
spec 4195 1469 4197
= 4170 4196
= 888 1
imp 4200 4153
spec 115 4170 1221
spec 4201 4196 4202
+ 51 2854
= 1 4174
= 4174 1
+ 2854 51
* 17 132
+ 4208 1
+ 1 4208
= 4209 4210
spec 15 2854 1221
spec 4211 51 4212
+ 1 51
= 4174 4214
= 2284 2828
spec 66 117 1221
spec 4216 5 4217
refl 4196
law 4219
subst 4215 153 2854 4218 4220
subst 4206 4207 4204 4213 4221
subst 4205 4196 4204 4222 4220
s 2854
+ 4208 51
= 1 4225
= 4225 1
+ 2854 0
s 4228
+ 4208 0
s 4230
= 4231 198
add0 2854
law 4233
refl 4229
law 4235
subst 4232 4228 2854 4234 4236
addS 2854 0
law 4238
subst 4227 4229 4224 4237 4239
refl 4207
law 4241
subst 4226 4207 4224 4240 4242
= 888 198
refl 4170
law 4245
subst 4244 153 2854 4218 4246
subst 4200 4224 4207 4243 4247
subst 4200 4207 4204 4213 4248
subst 4200 4204 4196 4223 4249
mp 4199 4203 4250
mp 4183 4198 4251
+ 151 17
+ 4253 1
= 4254 4127
imp 4255 89
all 4256
imp 4257 89
= 4175 4253
imp 4259 89
all 4260
imp 4261 89
+ 4137 117
= 4189 4263
imp 4264 89
all 4265
imp 4266 89
+ 4263 1
= 4268 5
imp 4269 89
all 4270
imp 4271 89
imp 4272 4193
imp 4267 4273
+ 4156 51
+ 4275 1
= 4276 17
imp 4277 89
all 4278
imp 4279 89
= 4276 5
imp 4281 89
all 4282
imp 4283 89
imp 113 4284
imp 4280 4285
all 4286
+ 153 5
spec 130 4196 1221
spec 4287 4288 4289
spec 4274 1469 4290
= 152 151
imp 4292 89
all 4293
imp 4294 89
+ 4137 1
= 4296 4137
imp 4297 89
all 4298
imp 4299 89
+ 4137 5
= 4189 4301
imp 4302 89
all 4303
imp 4304 89
imp 305 4305
imp 4300 4306
+ 4156 1
= 4308 4156
imp 4309 89
all 4310
imp 4311 89
+ 4156 17
+ 4313 1
+ 4156 5
= 4314 4315
imp 4316 89
all 4317
imp 4318 89
imp 113 4319
imp 4312 4320
all 4321
* 580 425
+ 4323 1
= 4324 117
imp 4325 89
all 4326
imp 4327 89
+ 4323 17
+ 4329 1
= 4330 140
imp 4331 89
all 4332
imp 4333 89
imp 113 4334
imp 4328 4335
all 4336
all 4337
spec 149 153 1221
spec 4338 153 4339
spec 4322 51 4340
spec 4307 5 4341
spec 97 153 1221
mp 4295 4342 4343
mp 301 4344 1221
mp 4262 4291 4345
= 4288 1469
= 4253 1
imp 4348 4272
spec 115 4288 1221
spec 4349 1469 4350
+ 5 2854
= 1 4127
= 4127 1
* 2705 5
* 2912 17
= 4356 1
+ 223 153
+ 1895 151
= 4359 1
+ 5 153
+ 17 151
= 4362 25
refl 4361
law 4364
subst 4363 153 2854 4218 4365
+ 1 151
= 4359 4367
refl 4358
law 4369
subst 4368 223 5 1871 4370
subst 4360 4361 4352 4366 4371
* 2912 1
+ 55 2284
= 4373 4374
spec 2903 117 2904
spec 4375 5 4376
subst 4357 4358 4352 4372 4377
= 4127 2827
= 622 1
= 1 2719
= 2719 1
+ 117 0
s 4383
+ 132 0
s 4385
= 4386 198
add0 117
law 4388
refl 4384
law 4390
subst 4387 4383 117 4389 4391
addS 117 0
law 4393
subst 4382 4384 359 4392 4394
refl 2717
law 4396
subst 4381 2717 359 4395 4397
subst 4380 2717 2705 2725 4398
refl 1469
law 4400
subst 4379 359 2705 4399 4401
subst 4354 4355 4352 4378 4402
subst 4353 1469 4352 4403 4401
+ 2854 5
spec 4211 5 4212
= 4253 42
refl 4288
law 4408
subst 4407 153 2854 4218 4409
subst 4348 4405 4352 4406 4410
subst 4348 4352 1469 4404 4411
mp 4347 4351 4412
mp 4258 4346 4413
mp 4179 4252 4414
mp 4136 4173 4415
= 1232 132
imp 4417 89
all 4418
imp 4419 89
= 4145 3406
imp 4421 89
all 4422
imp 4423 89
imp 126 4424
imp 4420 4425
= 3895 425
imp 4427 89
all 4428
imp 4429 89
* 834 17
+ 4431 1
= 4432 2850
imp 4433 89
all 4434
imp 4435 89
imp 113 4436
imp 4430 4437
all 4438
+ 1264 1
= 4440 117
imp 4441 89
all 4442
imp 4443 89
* 1264 17
+ 4445 1
= 4446 153
imp 4447 89
all 4448
imp 4449 89
imp 113 4450
imp 4444 4451
all 4452
all 4453
spec 162 359 1221
spec 4454 17 4455
spec 4439 5 4456
spec 4426 1 4457
mp 887 4458 1221
mp 113 4459 1221
mp 4132 4416 4460
intro 4461
intro 4462
intro 4463
gen 4464
gen 4465
gen 4466
gen 4467
mp 900 4126 4468
intro 4469
imp 209 89
spec 620 1 1221
spec 619 5 4472
mp 4471 4473 1221
mp 191 1221 4474
intro 4475
dne 4476
intro 4477
gen 4478
gen 4479
mp 883 4470 4480
intro 4481
imp 951 89
all 4483
imp 4484 89
imp 878 4485
all 4486
imp 924 89
all 4488
imp 4489 89
ind 878
spec 4488 51 1221
mp 291 4492 1221
intro 4493
mp 4490 4491 4494
imp 3123 89
all 4496
imp 4497 89
spec 4496 58 1221
s 4140
+ 4500 1
= 4501 1949
imp 4502 89
all 4503
imp 4504 89
+ 1954 4140
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 1943 4514
imp 4515 89
imp 4516 89
imp 237 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 985 4525
spec 874 5 1221
spec 4526 1 4527
mp 833 4528 1221
mp 872 4499 4529
intro 4530
mp 4498 1221 4531
intro 4532
gen 4533
mp 877 1221 4534
intro 4535
dne 4536
intro 4537
gen 4538
mp 4487 4495 4539
mp 879 4482 4540
intro 4541
= 7 442
imp 4543 89
all 4544
imp 4545 89
* 1 442
+ 4547 5
= 573 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 256
imp 1978 4556
all 4557
all 4558
imp 4559 89
imp 2000 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 589 256
imp 2018 4568
all 4569
all 4570
imp 4571 89
imp 3252 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 784 753
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 750 4585
imp 4586 89
imp 4587 256
imp 744 4588
all 4589
all 4590
imp 4591 89
imp 740 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
all 4600
all 4601
spec 776 5 1221
spec 4602 1 4603
spec 774 359 4604
spec 4580 1836 4605
* 1264 573
s 4607
+ 4608 1
= 4609 2024
imp 4610 89
all 4611
imp 4612 89
+ 2029 4607
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 4621 89
imp 2021 4622
imp 4623 89
imp 4624 89
imp 237 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 1334 580
s 4634
+ 4635 1
= 4636 2063
imp 4637 89
all 4638
imp 4639 89
+ 2068 4634
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 2060 4649
imp 4650 89
imp 4651 89
imp 237 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
= 117 230
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 228 4665
imp 4666 89
= 425 268
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 266 4672
imp 4673 89
imp 3568 4674
imp 2018 4675
all 4676
all 4677
= 117 4614
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4613 4683
imp 4684 89
imp 4685 89
imp 4678 4686
imp 4687 89
imp 4688 89
imp 4667 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
spec 4658 5 1221
spec 4692 1 1221
= 222 1803
imp 4697 89
all 4698
imp 4699 89
+ 4030 51
= 132 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
= 292 834
imp 4709 89
all 4710
imp 4711 89
= 292 1264
imp 4713 89
all 4714
imp 4715 89
* 51 132
s 4717
= 7 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 5
= 425 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
imp 4731 4022
imp 4716 4732
spec 4558 0 1221
spec 4733 51 4734
spec 296 425 1221
mp 4712 4735 4736
mp 4708 4737 1221
mp 237 1221 4738
= 5 580
imp 4740 89
* 260 425
s 4742
= 259 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 257
= 573 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
+ 260 1
= 4757 1334
imp 4758 89
all 4759
imp 4760 89
+ 3688 1
= 4762 1560
imp 4763 89
all 4764
imp 4765 89
* 3688 573
s 4767
= 7 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 5
= 580 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
* 3688 132
s 4782
= 7 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 5
= 425 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4781 4796
imp 4766 4797
imp 760 4555
imp 2057 4799
all 4800
spec 4801 6 1221
spec 4798 58 4802
= 4762 6
imp 4804 89
all 4805
imp 4806 89
imp 1756 4807
spec 180 6 1221
spec 4808 580 4809
mp 1090 4810 1221
mp 4761 4803 4811
= 726 784
imp 4813 89
all 4814
imp 4815 89
* 359 573
s 4817
= 7 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 5
= 580 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
= 3687 4768
imp 4832 89
all 4833
imp 4834 89
+ 4773 1469
= 580 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4831 4843
imp 4816 4844
* 260 580
s 4846
= 259 4847
imp 4848 89
all 4849
imp 4850 89
* 1 4847
+ 4852 257
= 751 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4851 4858
imp 4859 89
imp 760 4860
imp 1330 4861
all 4862
spec 4863 5 1221
spec 4845 1 4864
mp 1090 4865 1221
all 4801
s 1552
= 174 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 794
all 4873
all 4874
= 726 1560
imp 4876 89
all 4877
imp 4878 89
imp 685 4831
imp 4879 4880
imp 4875 4881
s 2334
= 174 4883
imp 4884 89
all 4885
imp 4886 89
* 173 784
s 4888
= 7 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 5
= 1326 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 760
imp 4887 4903
all 4904
all 4905
imp 4555 760
imp 2057 4907
imp 4906 4908
all 4909
* 173 1326
s 4911
= 7 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 5
= 1552 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 793
imp 572 4926
all 4927
all 4928
imp 589 793
imp 801 4930
imp 4929 4931
all 4932
all 4933
* 173 1552
s 4935
= 7 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 5
= 2334 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
= 1326 582
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 579 4954
imp 4955 89
imp 4949 4956
imp 572 4957
all 4958
all 4959
= 751 704
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 702 4965
imp 4966 89
imp 4967 4902
imp 801 4968
imp 4960 4969
all 4970
all 4971
all 4972
* 173 2334
s 4974
= 7 4975
imp 4976 89
all 4977
imp 4978 89
v n13
* 1 4975
+ 4981 5
= 4980 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4979 4987
imp 4988 89
imp 4989 589
imp 572 4990
all 4991
all 4992
imp 808 4925
imp 801 4994
imp 4993 4995
all 4996
all 4997
all 4998
all 4999
v n14
= 5001 786
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 783 5006
imp 5007 89
imp 5008 589
imp 572 5009
all 5010
all 5011
= 2334 582
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 579 5017
imp 5018 89
imp 808 5019
imp 801 5020
imp 5012 5021
all 5022
all 5023
all 5024
all 5025
all 5026
spec 817 425 1221
spec 5027 132 5028
spec 5000 117 5029
spec 4973 17 5030
spec 4934 1264 5031
spec 4910 5 5032
spec 4882 1 5033
mp 4867 5034 1221
mp 1978 5035 1221
mp 256 5036 1221
mp 4555 4866 5037
mp 4756 4812 5038
intro 5039
= 25 751
imp 5041 89
all 5042
imp 5043 89
imp 1757 1756
imp 126 5045
spec 215 5 1221
spec 5046 580 5047
= 726 6
imp 5049 89
all 5050
imp 5051 89
imp 5052 126
spec 328 5 1221
spec 5053 580 5054
mp 1978 5055 1221
mp 5044 5048 5056
mp 4741 5057 1221
mp 1090 5040 5058
mp 275 1221 5059
intro 5060
* 6 17
s 5062
+ 5063 1
s 6
* 5065 132
s 5066
= 5064 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5062
= 425 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
subst 1736 5 580 1221 1738
+ 1562 1
s 1560
* 5083 132
s 5084
= 5082 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 1561
= 425 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
* 1334 117
s 5099
= 7 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 5
= 132 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
= 4440 5100
imp 5114 89
all 5115
imp 5116 89
+ 5105 580
= 132 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
+ 1334 1
* 1560 132
s 5127
= 5126 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 751
= 425 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
= 7 5128
imp 5142 89
all 5143
imp 5144 89
+ 5133 5
= 425 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
= 580 1
imp 5153 5154
imp 5141 5155
* 2053 425
s 5157
= 174 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 17
= 573 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
= 7 5158
imp 5172 89
all 5173
imp 5174 89
+ 5163 5
= 573 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 109
imp 5171 5184
all 5185
= 174 4818
imp 5187 89
all 5188
imp 5189 89
+ 4823 17
= 580 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5190 5196
imp 5197 89
imp 4831 109
imp 5198 5199
all 5200
all 5201
= 751 523
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 521 5207
imp 5208 89
= 751 678
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 677 5214
imp 5215 89
imp 5216 109
imp 5209 5217
all 5218
all 5219
all 5220
spec 691 117 1221
spec 5221 17 5222
spec 5202 580 5223
spec 5186 573 5224
spec 5156 1 5225
* 1334 425
s 5227
= 4440 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 580
= 573 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
= 5126 1334
imp 5242 89
all 5243
imp 5244 89
+ 1560 1
= 5246 1560
imp 5247 89
all 5248
imp 5249 89
* 1560 573
s 5251
= 7 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 5
= 580 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
imp 5265 5153
imp 5250 5266
spec 4801 580 1221
spec 5267 573 5268
spec 97 1264 1221
mp 5245 5269 5270
mp 5241 5271 1221
mp 5125 5226 5272
= 174 486
imp 5274 89
all 5275
imp 5276 89
* 1 486
+ 5278 17
= 425 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
subst 5286 5 580 1221 1221
mp 5113 5273 5287
subst 5098 573 1 5288 1221
subst 5080 580 5 5081 5289
mp 275 1221 5290
intro 5291
mp 4741 5061 5292
intro 5293
dne 5294
intro 5295
intro 5296
gen 5297
gen 5298
mp 1981 1221 5299
mp 2000 5300 1221
intro 5301
mp 2003 4739 5302
intro 5303
mp 2006 4696 5304
intro 5305
mp 4694 4695 5306
intro 5307
intro 5308
mp 4559 1221 1221
intro 5310
intro 5311
mp 4561 1221 5312
intro 5313
dne 5314
mp 4559 5309 5315
intro 5316
mp 2000 1221 1221
intro 5318
intro 5319
mp 4561 1221 5320
intro 5321
dne 5322
mp 2000 5317 5323
intro 5324
mp 4562 5325 1221
mp 4660 1221 5326
intro 5327
gen 5328
mp 4564 1221 5329
intro 5330
dne 5331
mp 4633 1221 5332
intro 5333
gen 5334
mp 4567 4606 5335
intro 5336
dne 5337
intro 5338
mp 740 1221 1221
intro 5340
intro 5341
mp 823 1221 5342
intro 5343
dne 5344
mp 740 5339 5345
intro 5346
mp 821 1221 1221
intro 5348
intro 5349
mp 823 1221 5350
intro 5351
dne 5352
mp 821 5347 5353
intro 5354
mp 824 1221 1221
intro 5356
intro 5357
mp 826 1221 5358
intro 5359
dne 5360
mp 824 5355 5361
intro 5362
mp 826 1221 3973
intro 5364
dne 5365
mp 237 5363 5366
intro 5367
mp 827 5368 1221
mp 2012 1221 5369
intro 5370
gen 5371
mp 829 1221 5372
intro 5373
dne 5374
mp 1974 1221 5375
intro 5376
gen 5377
mp 832 1221 5378
intro 5379
dne 5380
intro 5381
gen 5382
gen 5383
mp 875 4542 5384
intro 5385
* 359 580
s 5387
= 7 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 5
= 751 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
imp 5401 89
all 5402
imp 793 89
all 5404
imp 5405 89
= 1326 249
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 247 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
all 5416
spec 396 573 1221
spec 5417 425 5418
spec 5406 5 5419
= 174 5388
imp 5421 89
all 5422
imp 5423 89
+ 5393 17
= 751 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
* 622 751
s 5433
= 7 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 5
= 784 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
* 622 573
s 5448
= 174 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 17
= 580 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
= 7 5449
imp 5463 89
all 5464
imp 5465 89
+ 5454 5
= 580 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5474 109
imp 5462 5475
* 624 580
s 5477
= 174 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 17
= 751 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
= 7 5478
imp 5492 89
all 5493
imp 5494 89
+ 5483 5
= 751 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 5503 109
imp 5491 5504
all 5505
* 359 751
s 5507
= 174 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 17
= 784 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
= 7 5508
imp 5522 89
all 5523
imp 5524 89
+ 5513 5
= 784 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
imp 5533 109
imp 5521 5534
all 5535
all 5536
= 1326 523
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 521 5542
imp 5543 89
= 1326 678
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 677 5549
imp 5550 89
imp 5551 109
imp 5544 5552
all 5553
all 5554
all 5555
spec 691 425 1221
spec 5556 132 5557
spec 5537 17 5558
spec 5506 1 5559
spec 5476 5 5560
= 623 425
imp 5562 89
all 5563
imp 5564 89
imp 5447 5474
imp 5565 5566
imp 744 4903
all 5568
spec 5569 17 1221
spec 5567 1 5570
mp 1531 5571 1221
mp 5401 5572 1221
mp 3686 5561 5573
mp 3861 5574 1221
subst 5447 1 5 5575 1221
mp 5432 1221 5576
intro 5577
gen 5578
mp 5403 5420 5579
intro 5580
dne 5581
intro 5582
intro 5583
intro 5584
gen 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
gen 5591
mp 818 5386 5592
intro 5593
imp 424 344
imp 305 5595
all 5596
+ 425 17
+ 5598 1
= 5599 5
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
imp 5606 89
imp 305 5607
imp 5608 89
imp 5609 89
all 5610
+ 573 117
+ 5612 1
= 5613 5
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 347 5618
imp 5619 89
imp 5620 89
imp 305 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
spec 357 118 1221
spec 5626 5 5627
imp 793 256
imp 955 5629
all 5630
all 5631
imp 5632 89
imp 1022 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 760 711
imp 744 5642
all 5643
all 5644
imp 5645 89
all 5646
imp 1522 344
imp 305 5648
all 5649
+ 573 1
= 5651 5
imp 5652 89
all 5653
imp 5654 89
imp 793 711
imp 955 5656
all 5657
all 5658
imp 5659 89
all 5660
imp 5661 89
imp 5655 5662
imp 5650 5663
imp 305 5664
= 3726 5
imp 5666 89
all 5667
imp 5668 89
imp 4902 711
imp 572 5670
all 5671
all 5672
imp 5673 89
all 5674
imp 5675 89
imp 5669 5676
imp 347 5677
imp 305 5678
all 5679
= 1552 582
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 579 5685
imp 5686 89
imp 5687 711
imp 572 5688
all 5689
all 5690
imp 5691 89
all 5692
imp 5693 89
imp 3739 5694
imp 347 5695
imp 305 5696
all 5697
all 5698
spec 724 132 1221
spec 5699 117 5700
spec 5680 17 5701
spec 5665 1 5702
mp 305 5703 1221
mp 5597 5704 1221
= 1514 5598
imp 5706 89
all 5707
imp 5708 89
= 5651 5612
imp 5710 89
all 5711
imp 5712 89
imp 5617 5655
imp 5713 5714
= 3726 17
imp 5716 89
all 5717
imp 5718 89
imp 113 5669
imp 5719 5720
all 5721
spec 130 132 1221
spec 5722 2878 5723
spec 5715 1 5724
= 2878 2878
spec 5707 5 1221
refl 2878
law 5728
mp 5726 5727 5729
intro 5730
mp 5709 5725 5731
mp 5603 5732 1221
mp 1518 5705 5733
imp 4902 256
imp 1090 5735
all 5736
all 5737
imp 5738 89
imp 1244 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
= 623 4500
imp 5748 89
all 5749
imp 5750 89
* 1 4500
+ 5752 132
= 5 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
= 132 4548
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 4546 5765
imp 5766 89
= 117 4548
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 4546 5772
imp 5773 89
imp 5767 5774
imp 955 5775
all 5776
all 5777
imp 5778 89
imp 5760 5779
imp 5780 89
imp 5781 89
all 5782
imp 1522 477
imp 305 5784
all 5785
= 8 573
imp 5787 89
all 5788
imp 5789 89
imp 5790 558
imp 305 5791
all 5792
* 834 132
s 5794
= 174 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 17
= 5 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
= 425 582
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 579 5813
imp 5814 89
imp 5815 596
imp 1090 5816
all 5817
all 5818
imp 5819 89
imp 5808 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 340 5825
imp 5793 5826
imp 554 5827
imp 340 429
imp 305 5829
all 5830
= 5 3854
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 3853 5836
imp 5837 89
= 573 753
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 750 5843
imp 5844 89
= 117 753
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 750 5850
imp 5851 89
imp 5845 5852
imp 572 5853
all 5854
all 5855
imp 5856 89
imp 5838 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 424 5862
imp 5831 5863
imp 420 5864
all 5865
spec 612 1 1221
spec 611 5 5867
spec 5866 117 5868
spec 5828 17 5869
mp 301 5870 1221
mp 5786 5871 1221
= 5613 17
imp 5873 89
all 5874
imp 5875 89
= 118 5612
imp 5877 89
all 5878
imp 5879 89
+ 580 132
= 133 5881
imp 5882 89
all 5883
imp 5884 89
+ 5881 1
= 5886 5
imp 5887 89
all 5888
imp 5889 89
imp 5890 696
imp 5885 5891
spec 3402 5598 3403
spec 5892 5 5893
+ 17 425
= 5895 5598
spec 5878 425 1221
+ 1 117
= 118 5898
spec 15 17 1221
spec 5899 425 5900
mp 5896 5897 5901
intro 5902
mp 5880 5894 5903
mp 5876 5904 1221
mp 122 5872 5905
= 3895 1266
imp 5907 89
all 5908
imp 5909 89
+ 1271 573
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 4925 256
imp 1260 5919
all 5920
all 5921
imp 5922 89
imp 5918 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
spec 5929 1 1221
imp 793 5774
imp 955 5933
all 5934
all 5935
imp 5936 89
imp 5760 5937
imp 5938 89
spec 5742 17 1221
mp 5760 1221 1221
= 425 4824
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 4822 5946
imp 5947 89
= 132 4824
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 4822 5953
imp 5954 89
imp 5948 5955
imp 3734 5956
= 425 753
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 750 5962
imp 5963 89
imp 5845 5964
imp 1260 5965
all 5966
spec 5967 5 1221
spec 5957 1 5968
mp 955 5969 1221
* 359 784
s 5971
= 7 5972
imp 5973 89
all 5974
imp 5975 89
* 1 5972
+ 5977 5
= 1326 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5976 5983
imp 5984 89
imp 5985 5948
imp 3734 5986
imp 4925 5845
imp 1260 5988
all 5989
spec 5990 5 1221
spec 5987 1 5991
mp 955 5992 1221
mp 793 5993 1221
mp 5767 5970 5994
intro 5995
intro 5996
gen 5997
gen 5998
mp 5936 5941 5999
intro 6000
mp 5939 5940 6001
intro 6002
mp 5744 5932 6003
intro 6004
intro 6005
mp 5778 1221 1221
intro 6007
intro 6008
mp 5780 1221 6009
intro 6010
dne 6011
mp 5778 6006 6012
intro 6013
intro 5941
intro 6015
mp 5780 1221 6016
intro 6017
dne 6018
mp 5760 6014 6019
intro 6020
mp 5781 6021 1221
mp 5931 1221 6022
intro 6023
gen 6024
mp 5783 5906 6025
intro 6026
dne 6027
mp 5747 1221 6028
intro 6029
gen 6030
mp 5647 5734 6031
intro 6032
dne 6033
intro 6034
mp 5603 1221 1221
intro 6036
intro 6037
mp 5605 1221 6038
intro 6039
dne 6040
mp 5603 6035 6041
intro 6042
mp 5597 1221 1221
intro 6044
intro 6045
mp 5605 1221 6046
intro 6047
dne 6048
mp 5597 6043 6049
intro 6050
mp 5606 1221 1221
intro 6052
intro 6053
mp 5608 1221 6054
intro 6055
dne 6056
mp 5606 6051 6057
intro 6058
mp 305 1221 1221
intro 6060
intro 6061
mp 5608 1221 6062
intro 6063
dne 6064
mp 305 6059 6065
intro 6066
mp 5609 6067 1221
mp 5641 1221 6068
intro 6069
gen 6070
mp 5611 5628 6071
intro 6072
dne 6073
gen 6074
gen 6075
gen 6076
gen 6077
mp 777 5594 6078
intro 6079
= 174 132
imp 6081 89
all 6082
imp 6083 89
imp 760 5774
imp 6084 6085
all 6086
all 6087
imp 6088 89
all 6089
imp 6090 89
imp 340 6091
all 6092
spec 6092 5 1221
mp 1875 6094 1933
intro 6095
= 174 622
imp 6097 89
all 6098
imp 6099 89
imp 6100 6085
all 6101
all 6102
imp 6103 89
all 6104
imp 6105 89
imp 484 6106
imp 6092 6107
all 6108
= 2 17
imp 6110 89
all 6111
imp 6112 89
imp 241 712
all 6114
all 6115
imp 6116 89
all 6117
imp 6118 89
imp 6113 6119
ind 6092
= 0 249
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 247 6126
imp 6127 89
imp 4555 6128
imp 241 6129
all 6130
all 6131
spec 6117 0 1221
= 174 17
imp 6134 89
all 6135
imp 6136 89
spec 186 5 1221
= 726 0
imp 6139 89
all 6140
imp 6141 89
imp 102 1756
imp 6142 6143
spec 1863 0 1864
spec 6144 5 6145
mp 241 6146 1221
spec 102 5 1221
mp 6113 6147 6148
mp 6137 6138 6149
intro 6150
dne 6151
intro 6152
intro 6153
gen 6154
gen 6155
mp 6132 6133 6156
intro 6157
intro 6158
mp 6120 6121 6159
mp 340 1221 1221
= 174 624
imp 6162 89
all 6163
imp 6164 89
imp 793 596
imp 6165 6166
all 6167
all 6168
imp 6169 89
all 6170
imp 6171 89
imp 4831 89
all 6173
imp 760 89
all 6175
imp 6176 89
= 784 249
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 247 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
all 6187
spec 396 425 1221
spec 6188 132 6189
spec 6177 5 6190
imp 4902 5852
imp 838 6192
all 6193
all 6194
imp 6195 89
all 6196
imp 6197 89
* 622 425
s 6199
= 174 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 17
= 5 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 5964 5852
imp 744 6214
all 6215
all 6216
imp 6217 89
imp 6213 6218
imp 6219 89
imp 6220 89
all 6221
= 292 425
imp 6223 89
all 6224
imp 6225 89
= 59 573
imp 6227 89
all 6228
imp 6229 89
imp 1522 6230
imp 305 6231
all 6232
* 624 573
s 6234
= 174 6235
imp 6236 89
all 6237
imp 6238 89
* 1 6235
+ 6240 17
= 5 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6239 6246
imp 6247 89
= 573 786
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 783 6253
imp 6254 89
= 117 786
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 783 6260
imp 6261 89
imp 6255 6262
imp 955 6263
all 6264
all 6265
imp 6266 89
imp 6248 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 1522 6272
imp 6233 6273
imp 6226 6274
= 292 573
imp 6276 89
all 6277
imp 6278 89
= 59 580
imp 6280 89
all 6281
imp 6282 89
imp 340 6283
imp 305 6284
all 6285
= 5 5425
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 5424 6291
imp 6292 89
= 580 4895
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 4893 6298
imp 6299 89
= 117 4895
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 4893 6305
imp 6306 89
imp 6300 6307
imp 572 6308
all 6309
all 6310
imp 6311 89
imp 6293 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 5790 6317
imp 6286 6318
imp 6279 6319
all 6320
= 751 582
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 579 6326
imp 6327 89
imp 6328 596
imp 572 6329
all 6330
all 6331
imp 6332 89
imp 568 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 340 6338
imp 561 6339
imp 554 6340
all 6341
all 6342
spec 612 5 1221
spec 6343 117 6344
spec 6321 17 6345
spec 6275 1 6346
mp 420 6347 1221
= 8 580
imp 6349 89
all 6350
imp 6351 89
imp 6352 6230
imp 305 6353
spec 6354 1 1221
mp 305 6355 1221
= 133 573
imp 6357 89
all 6358
imp 6359 89
= 25 425
imp 6361 89
all 6362
imp 6363 89
imp 1518 113
imp 6364 6365
spec 130 1 1221
spec 129 117 6367
spec 6366 425 6368
mp 424 6369 1221
mp 6360 6370 1221
mp 5790 6356 6371
intro 6372
intro 6373
gen 6374
mp 432 6348 6375
= 3726 132
imp 6377 89
all 6378
imp 6379 89
imp 3739 113
imp 5044 6381
spec 129 573 6367
spec 6382 117 6383
* 622 580
s 6385
= 7 6386
imp 6387 89
all 6388
imp 6389 89
* 1 6386
+ 6391 5
= 751 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
= 8 751
imp 6400 89
all 6401
imp 6402 89
imp 6399 6403
= 8 784
imp 6405 89
all 6406
imp 6407 89
imp 793 6408
all 6409
= 8 1326
imp 6411 89
all 6412
imp 6413 89
imp 5413 6414
all 6415
all 6416
spec 617 573 1221
spec 6417 425 6418
spec 6410 17 6419
spec 6404 1 6420
mp 4831 6421 1221
mp 6352 6384 6422
mp 6380 6423 1221
mp 424 6376 6424
imp 4925 6262
imp 1940 6426
all 6427
all 6428
imp 6429 89
all 6430
imp 6431 89
spec 6430 1 1221
= 5 425
imp 6434 89
= 726 580
imp 6436 89
all 6437
imp 6438 89
= 573 5526
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 5525 6444
imp 6445 89
= 132 5526
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 5525 6451
imp 6452 89
imp 6446 6453
imp 6439 6454
= 425 4895
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 4893 6460
imp 6461 89
imp 6300 6462
imp 1090 6463
all 6464
spec 6465 5 1221
spec 6455 1 6466
mp 744 6467 1221
* 359 1326
s 6469
= 7 6470
imp 6471 89
all 6472
imp 6473 89
* 1 6470
+ 6475 5
= 1552 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6474 6481
imp 6482 89
imp 6483 6446
imp 6439 6484
imp 4949 6300
imp 1090 6486
all 6487
spec 6488 5 1221
spec 6485 1 6489
mp 744 6490 1221
mp 4902 6491 1221
mp 5964 6468 6492
intro 6493
= 25 573
imp 6495 89
all 6496
imp 6497 89
spec 5046 425 5047
spec 5053 425 5054
mp 838 6500 1221
mp 6498 6499 6501
mp 6435 6502 1221
mp 744 6494 6503
mp 5852 1221 6504
intro 6505
* 6 751
s 6507
= 174 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 17
= 132 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
subst 1736 5 425 1221 1738
* 834 784
s 6523
= 7 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 5
= 1326 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
* 1264 751
s 6538
= 7 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 5
= 132 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
= 623 6524
imp 6553 89
all 6554
imp 6555 89
+ 6529 132
= 1326 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
* 1264 1326
s 6565
= 1232 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 425
= 1552 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
= 7 6566
imp 6580 89
all 6581
imp 6582 89
+ 6571 5
= 1552 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 1523
imp 6579 6592
* 1334 1552
s 6594
= 174 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 17
= 2334 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
= 7 6595
imp 6609 89
all 6610
imp 6611 89
+ 6600 5
= 2334 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 6620 109
imp 6608 6621
all 6622
* 359 2334
s 6624
= 174 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 17
= 4980 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
= 7 6625
imp 6639 89
all 6640
imp 6641 89
+ 6630 5
= 4980 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6642 6648
imp 6649 89
imp 6650 109
imp 6638 6651
all 6652
all 6653
= 5001 523
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 521 6659
imp 6660 89
= 5001 678
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 677 6666
imp 6667 89
imp 6668 109
imp 6661 6669
all 6670
all 6671
all 6672
spec 691 784 1221
spec 6673 751 6674
spec 6654 425 6675
spec 6623 117 6676
spec 6593 1 6677
mp 6564 6678 1221
mp 6537 6679 1221
subst 6552 117 1 6680 1221
intro 6681
* 6 1326
s 6683
= 174 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 17
= 1552 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
= 1 573
refl 425
law 6699
subst 6698 425 5 6522 6700
subst 6697 5 425 6701 1221
mp 6537 6682 6702
subst 6521 425 5 6522 6703
mp 5852 1221 6704
intro 6705
mp 6435 6506 6706
intro 6707
dne 6708
intro 6709
intro 6710
gen 6711
gen 6712
mp 6195 6433 6713
intro 6714
intro 6715
mp 6217 1221 1221
intro 6717
intro 6718
mp 6219 1221 6719
intro 6720
dne 6721
mp 6217 6716 6722
intro 6723
mp 6213 1221 1221
intro 6725
intro 6726
mp 6219 1221 6727
intro 6728
dne 6729
mp 6213 6724 6730
intro 6731
mp 6220 6732 1221
mp 6432 1221 6733
intro 6734
gen 6735
mp 6222 6425 6736
intro 6737
dne 6738
mp 6198 1221 6739
intro 6740
gen 6741
mp 6174 6191 6742
intro 6743
dne 6744
mp 6172 1221 6745
intro 6746
gen 6747
mp 6090 6161 6748
intro 6749
dne 6750
intro 6751
= 25 173
imp 6753 89
all 6754
imp 6755 89
imp 191 113
imp 6756 6757
spec 129 198 6367
spec 6758 17 6759
spec 107 1 1221
mp 107 6760 6761
mp 484 6762 1221
mp 340 6752 6763
intro 6764
intro 6765
gen 6766
mp 6109 6160 6767
mp 6093 6096 6768
intro 6769
intro 6770
intro 6771
gen 6772
gen 6773
gen 6774
gen 6775
mp 725 6080 6776
intro 6777
+ 531 5
= 6779 425
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 677 6784
imp 6785 89
+ 531 17
= 6787 425
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 521 6792
imp 6793 89
= 726 6200
imp 6795 89
all 6796
imp 6797 89
* 6200 1
+ 6799 117
= 6800 573
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
= 7 6200
imp 6808 89
all 6809
imp 6810 89
+ 6799 5
= 6812 573
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6811 6817
imp 6818 89
imp 6819 1292
imp 6807 6820
* 6235 1
+ 6822 17
= 6823 580
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6239 6828
imp 6829 89
= 7 6235
imp 6831 89
all 6832
imp 6833 89
+ 6822 5
= 6835 580
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 109
imp 6830 6843
all 6844
= 648 751
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 647 6850
imp 6851 89
= 365 751
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 363 6857
imp 6858 89
imp 6859 109
imp 6852 6860
all 6861
all 6862
spec 667 132 1221
spec 6863 242 6864
spec 6845 5 6865
spec 6821 1 6866
+ 6205 5
= 573 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6811 6873
imp 6874 89
imp 6875 6819
* 575 1
+ 6877 5
= 6878 580
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 579 6883
imp 6884 89
imp 589 6885
all 6886
= 751 249
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 247 6892
imp 6893 89
= 379 751
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 247 6899
imp 6900 89
imp 6894 6901
all 6902
all 6903
spec 672 132 1221
spec 6904 117 6905
spec 6887 17 6906
spec 6876 5 6907
mp 530 6908 1221
mp 6794 6867 6909
spec 6876 1 6907
mp 685 6911 1221
mp 6786 6910 6912
intro 6913
intro 6914
gen 6915
gen 6916
gen 6917
gen 6918
gen 6919
mp 692 6778 6920
intro 6921
mp 247 1221 1221
intro 6923
intro 6924
mp 255 1221 6925
intro 6926
dne 6927
mp 247 1221 6928
mp 253 1221 1221
intro 6930
intro 6931
mp 255 1221 6932
intro 6933
dne 6934
spec 6789 1 1221
* 489 5
+ 6937 17
= 6938 1
= 1 425
refl 132
law 6941
subst 6940 132 249 1221 6942
= 6938 42
= 531 522
spec 66 243 1221
spec 6945 1 6946
refl 379
law 6948
subst 6944 378 248 6947 6949
subst 6939 249 132 6943 6950
mp 380 6936 6951
intro 6952
mp 6791 1221 6953
intro 6954
gen 6955
mp 252 6935 6956
intro 6957
dne 6958
mp 383 6929 6959
intro 6960
intro 6961
gen 6962
gen 6963
gen 6964
gen 6965
mp 673 6922 6966
intro 6967
imp 634 89
all 6969
+ 629 17
= 630 6971
= 2722 5898
= 132 117
imp 6973 6974
= 2927 13
= 425 5
imp 6976 6977
all 6978
spec 46 117 1221
spec 6979 17 6980
spec 6975 629 6981
+ 3277 132
= 6983 1
= 573 1
+ 3265 117
+ 3277 117
= 6986 6987
imp 340 1292
imp 126 6989
spec 219 5 1221
spec 6990 1 6991
= 726 624
imp 6993 89
all 6994
imp 6995 89
= 623 834
imp 6997 89
all 6998
imp 6999 89
+ 959 117
= 7001 573
+ 3265 132
= 7003 573
imp 7004 209
imp 7002 7005
imp 7000 7006
= 1232 1264
imp 7008 89
all 7009
imp 7010 89
+ 1094 132
= 7012 580
* 834 1
+ 7014 425
= 7015 580
imp 7016 209
imp 7013 7017
imp 7011 7018
all 7019
= 3895 1334
imp 7021 89
all 7022
imp 7023 89
+ 1265 425
= 7025 751
* 1264 1
+ 7027 17
= 7028 751
imp 7029 209
imp 7026 7030
imp 7024 7031
all 7032
all 7033
= 623 1560
imp 7035 89
all 7036
imp 7037 89
+ 1335 117
= 7039 784
* 1334 1
+ 7041 17
= 7042 784
imp 7043 209
imp 7040 7044
imp 7038 7045
all 7046
all 7047
all 7048
= 630 1326
= 633 1326
imp 7051 209
imp 7050 7052
imp 628 7053
all 7054
all 7055
all 7056
all 7057
spec 642 425 1221
spec 7058 132 7059
spec 7049 17 7060
spec 7034 117 7061
spec 7020 1 7062
spec 7007 5 7063
mp 6996 7064 1221
mp 634 7065 1221
mp 631 7066 1221
mp 113 6992 7067
= 1232 834
imp 7069 89
all 7070
imp 7071 89
= 6983 573
= 6986 573
imp 7074 340
imp 7073 7075
imp 7072 7076
= 3895 1264
imp 7078 89
all 7079
imp 7080 89
+ 1094 425
= 7082 580
+ 7014 132
= 7084 580
imp 7085 209
imp 7083 7086
imp 7081 7087
all 7088
= 4440 1334
imp 7090 89
all 7091
imp 7092 89
+ 1265 573
= 7094 751
imp 7095 7030
imp 7093 7096
all 7097
all 7098
spec 7049 117 7060
spec 7099 17 7100
spec 7089 5 7101
spec 7077 1 7102
mp 628 7103 1221
mp 631 7104 1221
mp 634 7105 1221
mp 209 7068 7106
subst 1736 5 1 7107 1738
subst 1214 1 5 7108 2196
refl 6971
law 7110
subst 6988 5 1 7109 7111
= 1 7001
refl 633
law 7114
subst 7113 633 425 1221 7115
subst 6985 633 6971 7112 7116
subst 6984 425 6971 7117 1221
mp 6972 6982 7118
mp 1205 1221 7119
intro 7120
gen 7121
mp 6970 1221 7122
intro 7123
dne 7124
mp 37 1221 7125
intro 7126
gen 7127
mp 651 1221 7128
intro 7129
dne 7130
intro 7131
mp 659 1221 1221
intro 7133
intro 7134
mp 661 1221 7135
intro 7136
dne 7137
mp 659 7132 7138
intro 7139
mp 363 1221 1221
intro 7141
intro 7142
mp 661 1221 7143
intro 7144
dne 7145
mp 363 7140 7146
intro 7147
mp 662 7148 1221
intro 7149
mp 652 1221 1221
intro 7151
intro 7152
mp 654 1221 7153
intro 7154
dne 7155
mp 652 7150 7156
intro 7157
mp 647 1221 1221
intro 7159
intro 7160
mp 654 1221 7161
intro 7162
dne 7163
mp 647 7158 7164
intro 7165
mp 655 7166 1221
intro 7167
intro 7168
gen 7169
gen 7170
gen 7171
gen 7172
mp 668 6968 7173
intro 7174
s 6983
+ 7176 1
= 7177 6983
imp 7178 89
all 7179
imp 7180 89
spec 186 630 1221
+ 7001 1
= 7183 6983
imp 7184 89
all 7185
imp 7186 89
= 7177 7001
imp 7188 89
all 7189
imp 7190 89
+ 2098 425
s 7192
+ 7193 1
+ 4431 132
= 7194 7195
imp 7196 89
all 7197
imp 7198 89
+ 7195 1
= 7200 5
imp 7201 89
all 7202
imp 7203 89
= 7194 5
imp 7205 89
all 7206
imp 7207 89
imp 7204 7208
imp 7199 7209
* 1264 132
+ 7211 573
s 7212
+ 7213 1
= 7214 17
imp 7215 89
all 7216
imp 7217 89
= 7214 5
imp 7219 89
all 7220
imp 7221 89
imp 113 7222
imp 7218 7223
all 7224
s 630
spec 130 7226 1221
spec 7225 633 7227
spec 7210 630 7228
+ 3277 624
+ 7230 1
= 7231 7001
imp 7232 89
all 7233
imp 7234 89
= 7177 7230
imp 7236 89
all 7237
imp 7238 89
+ 2098 834
= 7194 7240
imp 7241 89
all 7242
imp 7243 89
+ 7240 1
= 7245 5
imp 7246 89
all 7247
imp 7248 89
imp 7249 7208
imp 7244 7250
+ 629 622
spec 7225 7252 7227
spec 7251 633 7253
+ 3277 622
+ 7255 1
= 7256 7230
imp 7257 89
all 7258
imp 7259 89
= 7177 7255
imp 7261 89
all 7262
imp 7263 89
+ 2098 624
= 7194 7265
imp 7266 89
all 7267
imp 7268 89
+ 7265 1
= 7270 5
imp 7271 89
all 7272
imp 7273 89
imp 7274 7208
imp 7269 7275
+ 629 359
spec 7225 7277 7227
spec 7276 7252 7278
= 7226 7277
= 7176 1
imp 7281 7208
spec 115 7226 1221
spec 7282 7277 7283
= 1 7255
addS 629 117
law 7286
refl 7277
law 7288
subst 7285 7277 7226 7287 7289
mp 7280 7284 7290
mp 7264 7279 7291
+ 3277 1
= 7293 3277
imp 7294 89
all 7295
imp 7296 89
+ 2098 1
= 7298 2098
imp 7299 89
all 7300
imp 7301 89
+ 2098 5
= 7270 7303
imp 7304 89
all 7305
imp 7306 89
imp 1748 7307
imp 7302 7308
+ 7211 1
= 7310 7211
imp 7311 89
all 7312
imp 7313 89
+ 7211 17
+ 7315 1
+ 7211 5
= 7316 7317
imp 7318 89
all 7319
imp 7320 89
imp 113 7321
imp 7314 7322
all 7323
+ 5227 1
= 7325 117
imp 7326 89
all 7327
imp 7328 89
+ 5227 17
+ 7330 1
= 7331 140
imp 7332 89
all 7333
imp 7334 89
imp 113 7335
imp 7329 7336
all 7337
all 7338
spec 149 629 1221
spec 7339 629 7340
spec 7324 359 7341
spec 7309 622 7342
spec 97 629 1221
mp 7297 7343 7344
mp 628 7345 1221
mp 7260 7292 7346
mp 7239 7254 7347
+ 959 1
= 7349 7001
imp 7350 89
all 7351
imp 7352 89
= 7231 959
imp 7354 89
all 7355
imp 7356 89
= 7245 4431
imp 7358 89
all 7359
imp 7360 89
= 4432 5
imp 7362 89
all 7363
imp 7364 89
imp 7365 7249
imp 7361 7366
+ 7211 1264
+ 7368 1
= 7369 17
imp 7370 89
all 7371
imp 7372 89
= 7369 5
imp 7374 89
all 7375
imp 7376 89
imp 113 7377
imp 7373 7378
all 7379
spec 130 7252 1221
spec 7380 632 7381
spec 7367 633 7382
* 624 173
+ 7384 1
= 7385 959
imp 7386 89
all 7387
imp 7388 89
= 7231 7384
imp 7390 89
all 7391
imp 7392 89
* 834 359
= 7245 7394
imp 7395 89
all 7396
imp 7397 89
+ 7394 1
= 7399 5
imp 7400 89
all 7401
imp 7402 89
imp 7403 7249
imp 7398 7404
* 622 6
spec 7380 7406 7381
spec 7405 632 7407
= 7252 7406
= 7230 1
imp 7410 7249
spec 115 7252 1221
spec 7411 7406 7412
= 1 7384
mulS 622 5
law 7415
refl 7406
law 7417
subst 7414 7406 7252 7416 7418
mp 7409 7413 7419
mp 7393 7408 7420
= 7399 1094
imp 7422 89
all 7423
imp 7424 89
imp 1756 7425
imp 3899 7426
= 4440 1264
imp 7428 89
all 7429
imp 7430 89
= 4446 1265
imp 7432 89
all 7433
imp 7434 89
imp 113 7435
imp 7431 7436
all 7437
= 5126 117
imp 7439 89
all 7440
imp 7441 89
* 1334 17
+ 7443 1
= 7444 153
imp 7445 89
all 7446
imp 7447 89
imp 113 7448
imp 7442 7449
all 7450
all 7451
spec 162 622 1221
spec 7452 622 7453
spec 7438 6 7454
spec 7427 1 7455
mp 3894 7456 3932
mp 191 7457 1221
mp 7389 7421 7458
mp 7357 7383 7459
= 633 633
spec 7351 17 1221
mp 7461 7462 7115
intro 7463
mp 7353 7460 7464
mp 7235 7348 7465
mp 7191 7229 7466
= 633 630
= 7001 1
imp 7469 7204
spec 115 633 1221
spec 7470 630 7471
= 1 6983
refl 630
law 7474
subst 7473 630 425 1221 7475
subst 7469 425 630 7476 1221
mp 7468 7472 7477
mp 7187 7467 7478
mp 7181 7182 7479
intro 7480
mp 191 7481 4474
intro 7482
dne 7483
intro 7484
intro 7485
intro 7486
gen 7487
gen 7488
gen 7489
gen 7490
gen 7491
gen 7492
mp 643 7175 7493
intro 7494
imp 1214 89
spec 215 1 1221
spec 214 5 7497
imp 348 340
spec 211 5 1221
spec 7499 1 7500
mp 205 7501 1221
mp 209 7498 7502
imp 1292 126
spec 115 5 1221
spec 7504 1 7505
subst 1214 1 5 1221 2196
mp 109 7506 7507
mp 113 1221 7508
intro 7509
mp 7496 7503 7510
intro 7511
gen 7512
gen 7513
mp 621 7495 7514
intro 7515
+ 5 248
= 7517 132
spec 6362 248 1221
* 5 489
+ 17 7520
= 7521 1
spec 2790 248 2791
subst 7522 249 132 6943 7523
mp 7518 7519 7524
intro 7525
mp 6364 1221 7526
intro 7527
gen 7528
mp 252 6935 7529
intro 7530
dne 7531
intro 7532
gen 7533
gen 7534
gen 7535
gen 7536
mp 618 7516 7537
intro 7538
* 6 425
s 7540
* 7541 1
* 6200 17
s 7543
= 7542 7544
imp 7545 89
all 7546
imp 7547 89
imp 1768 7548
all 7549
imp 7550 89
all 7551
imp 209 429
imp 305 7553
all 7554
* 6 573
s 7556
* 7557 1
* 4818 17
s 7559
= 7558 7560
imp 7561 89
all 7562
imp 7563 89
imp 484 7564
all 7565
imp 7566 89
all 7567
imp 7568 89
imp 7555 7569
imp 420 7570
spec 503 17 1221
spec 7571 5 7572
mp 554 7573 1221
mp 561 7574 1221
+ 6205 117
= 5 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 6798 7581
imp 7582 89
imp 760 5852
imp 744 7584
all 7585
all 7586
imp 7587 89
imp 7583 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
s 6937
* 488 425
+ 7595 17
* 7594 7596
+ 425 7597
= 7598 523
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 521 7603
imp 7604 89
* 6235 117
s 7606
* 6234 580
+ 7608 132
* 7607 7609
+ 580 7610
= 7611 582
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 579 7616
imp 7617 89
imp 589 7618
imp 572 7619
all 7620
all 7621
imp 7622 89
imp 7605 7623
imp 7624 89
s 378
* 242 132
+ 7627 5
* 7626 7628
+ 132 7629
spec 7591 7630 1221
= 25 488
imp 7632 89
all 7633
imp 7634 89
imp 126 5052
spec 180 5 1221
spec 7636 242 7637
= 133 488
imp 7639 89
all 7640
imp 7641 89
= 25 132
imp 7643 89
all 7644
imp 7645 89
= 118 425
imp 7647 89
all 7648
imp 7649 89
imp 1518 126
imp 7650 7651
= 133 17
imp 7653 89
all 7654
imp 7655 89
imp 113 696
imp 7656 7657
all 7658
spec 130 5 1221
spec 7659 117 7660
spec 7652 242 7661
mp 7646 7662 1221
+ 4717 1
= 7664 488
imp 7665 89
all 7666
imp 7667 89
= 133 4717
imp 7669 89
all 7670
imp 7671 89
* 51 425
= 1514 7673
imp 7674 89
all 7675
imp 7676 89
+ 7673 1
= 7678 5
imp 7679 89
all 7680
imp 7681 89
imp 7682 1518
imp 7677 7683
= 5651 17
imp 7685 89
all 7686
imp 7687 89
imp 113 5655
imp 7688 7689
all 7690
spec 130 117 1221
spec 7691 1802 7692
spec 7684 242 7693
= 117 1802
imp 1523 1518
spec 115 117 1221
spec 7696 1802 7697
= 1 4717
spec 56 117 1221
refl 1802
law 7701
subst 7699 1802 117 7700 7702
mp 7695 7698 7703
mp 7672 7694 7704
= 133 132
imp 7706 89
all 7707
imp 7708 89
= 7678 629
imp 7710 89
all 7711
imp 7712 89
imp 1518 7713
imp 3492 7714
= 292 624
imp 7716 89
all 7717
imp 7718 89
+ 1895 1
= 7720 959
imp 7721 89
all 7722
imp 7723 89
imp 113 7724
imp 7719 7725
all 7726
= 7720 153
imp 7728 89
all 7729
imp 7730 89
imp 113 7731
imp 554 7732
all 7733
all 7734
spec 162 51 1221
spec 7735 173 7736
spec 7727 117 7737
spec 7715 117 7738
mp 3488 7739 3501
spec 97 117 1221
mp 7709 7740 7741
mp 7668 7705 7742
mp 7642 7663 7743
mp 7635 7638 7744
mp 521 1221 7745
* 1 7628
+ 7747 132
* 7748 243
+ 7749 5
= 7630 7750
spec 7600 7748 1221
s 531
* 7753 7596
+ 425 7754
* 1 7596
+ 7756 425
* 7757 489
+ 7758 17
= 7755 7759
s 6799
* 6199 573
+ 7762 5
* 7761 7763
+ 573 7764
* 1 7763
+ 7766 573
* 7767 6200
+ 7768 5
= 7765 7769
all 7770
s 6822
* 6234 17
+ 7773 5
* 7772 7774
+ 17 7775
* 1 7774
+ 7777 17
* 7778 6235
+ 7779 5
= 7776 7780
all 7781
all 7782
spec 516 242 1221
spec 7783 132 7784
spec 7771 5 7785
spec 7760 1 7786
mp 7751 7752 7787
intro 7788
mp 7602 7746 7789
intro 7790
mp 7605 1221 7791
= 6877 7610
imp 7793 89
all 7794
imp 7795 89
* 5388 1
= 7797 5
imp 7798 89
all 7799
imp 7800 89
+ 751 5
= 7802 5425
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 5424 7807
imp 7808 89
imp 7801 7809
imp 5432 7810
+ 7762 117
* 7544 7812
= 174 5434
imp 7814 89
all 7815
imp 7816 89
+ 5439 17
= 784 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
* 5434 1
= 7826 5
imp 7827 89
all 7828
imp 7829 89
+ 784 5
= 7831 7818
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7817 7836
imp 7837 89
imp 7830 7838
imp 7825 7839
all 7840
= 174 5972
imp 7842 89
all 7843
imp 7844 89
+ 5977 17
= 1326 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
* 5972 1
= 7854 5
imp 7855 89
all 7856
imp 7857 89
+ 1326 5
= 7859 7846
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7845 7864
imp 7865 89
imp 7858 7866
imp 7853 7867
all 7868
all 7869
= 1552 523
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 521 7875
imp 7876 89
+ 1552 5
= 7878 523
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 521 7883
imp 7884 89
imp 535 7885
imp 7877 7886
all 7887
all 7888
all 7889
spec 549 573 1221
spec 7890 425 7891
spec 7870 5 7892
spec 7841 1 7893
spec 7811 7813 7894
mp 589 7895 1221
= 6877 7607
imp 7897 89
all 7898
imp 7899 89
* 834 580
s 7901
* 7902 132
s 7903
= 7797 7904
imp 7905 89
all 7906
imp 7907 89
* 7904 5
= 7797 7909
imp 7910 89
all 7911
imp 7912 89
imp 7908 7913
= 7826 17
imp 7915 89
all 7916
imp 7917 89
= 7826 69
imp 7919 89
all 7920
imp 7921 89
imp 7918 7922
all 7923
spec 325 7541 1221
spec 7924 7544 7925
spec 7914 7812 7926
= 7 573
imp 7928 89
all 7929
imp 7930 89
* 6 580
s 7932
* 7933 1
= 7934 7904
imp 7935 89
all 7936
imp 7937 89
imp 7931 7938
spec 7939 5 1221
mp 572 7940 1221
mp 7900 7927 7941
mp 7796 7896 7942
intro 7943
intro 7944
gen 7945
gen 7946
mp 7622 7792 7947
intro 7948
mp 7625 7631 7949
intro 7950
mp 7593 1221 7951
intro 7952
gen 7953
mp 7552 7575 7954
intro 7955
dne 7956
intro 7957
intro 7958
intro 7959
gen 7960
gen 7961
gen 7962
gen 7963
mp 613 7539 7964
intro 7965
mp 521 1221 1221
intro 7967
intro 7968
mp 529 1221 7969
intro 7970
dne 7971
mp 521 1221 7972
mp 527 1221 1221
intro 7974
intro 7975
mp 529 1221 7976
intro 7977
dne 7978
+ 573 17
= 7980 7576
imp 7981 89
all 7982
imp 7983 89
= 6799 17
imp 7985 89
all 7986
+ 6240 132
= 2218 7988
imp 7989 89
all 7990
imp 7991 89
* 8 6200
+ 7993 117
= 7980 7994
spec 7990 8 1221
* 18 6235
+ 7997 132
= 5898 7998
* 5 6200
+ 8000 117
= 1 580
refl 573
law 8003
subst 8002 573 8001 1221 8004
* 17 6235
+ 8006 132
+ 8007 1
= 8008 7998
* 6235 5
= 1 8010
refl 6799
law 8012
subst 8011 6799 17 1221 8013
subst 3279 17 6799 8014 3287
+ 8007 8010
= 8016 1
* 132 425
* 1 8018
* 5 8018
* 5 425
+ 8021 117
+ 8020 8022
+ 5 8023
+ 2858 8024
+ 8019 8025
+ 1 8026
= 1 7998
= 7998 1
+ 8020 8021
+ 5 8030
+ 2858 8031
+ 8019 8032
+ 1 8033
+ 8034 117
* 425 573
* 5 8036
* 5 573
* 17 8036
* 17 573
+ 8039 8040
+ 17 8041
+ 8038 8042
+ 8037 8043
+ 5 8044
+ 8045 132
= 8046 1
+ 8033 117
+ 1 8048
+ 8044 132
+ 5 8050
= 8051 8
= 8050 1
+ 8032 117
+ 8019 8054
+ 8043 132
+ 8037 8056
+ 8037 1
= 8057 8058
= 8056 1
+ 8031 117
+ 2858 8061
+ 8042 132
+ 8038 8063
+ 8038 1
= 8064 8065
= 8063 1
+ 8030 117
+ 5 8068
+ 8041 132
+ 17 8070
= 8071 25
+ 8041 1
+ 8040 1
+ 8039 8074
= 8073 8075
* 573 580
* 117 8077
+ 8078 5
+ 8079 1
+ 8078 8
= 8080 8081
all 8082
spec 23 8020 1221
spec 8083 8021 8084
spec 8076 117 8085
refl 8069
law 8087
subst 8072 8068 8023 8086 8088
+ 8042 1
+ 17 8073
= 8090 8091
spec 2733 8030 2734
spec 8092 117 8093
subst 8067 8069 8024 8089 8094
refl 8062
law 8096
subst 8066 8061 8024 8095 8097
+ 8043 1
+ 8038 8090
= 8099 8100
* 17 580
+ 8102 5
+ 8103 1
+ 8102 8
= 8104 8105
all 8106
spec 23 2858 1221
spec 8107 8031 8108
spec 8101 117 8109
subst 8060 8062 8025 8098 8110
refl 8055
law 8112
subst 8059 8054 8025 8111 8113
+ 8044 1
+ 8037 8099
= 8115 8116
* 17 8077
+ 8118 5
+ 8119 1
+ 8118 8
= 8120 8121
all 8122
spec 23 8019 1221
spec 8123 8032 8124
spec 8117 117 8125
subst 8053 8055 8026 8114 8126
refl 8049
law 8128
subst 8052 8048 8026 8127 8129
+ 8045 1
+ 5 8115
= 8131 8132
spec 23 1 1221
spec 22 8033 8134
spec 8133 117 8135
subst 8047 8049 8027 8130 8136
= 7998 2722
= 7997 1
+ 8018 425
+ 51 8140
* 13 8141
+ 5 17
+ 8036 573
+ 51 8144
* 8143 8145
= 8146 1
+ 8019 2858
+ 1 8148
+ 8149 8031
+ 8037 8038
+ 5 8151
+ 8152 8042
= 8153 1
+ 8148 8031
+ 1 8155
+ 8151 8042
+ 5 8157
= 8158 8
+ 8151 1
+ 8037 8065
= 8160 8161
spec 8123 2858 8124
spec 8162 8031 8163
refl 8156
law 8165
subst 8159 8155 8033 8164 8166
+ 8152 1
+ 5 8160
= 8168 8169
spec 22 8148 8134
spec 8170 8031 8171
subst 8154 8156 8034 8167 8172
* 1 8141
* 5 8141
+ 8174 8175
* 5 8145
* 17 8145
+ 8177 8178
= 8179 1
+ 8149 8175
+ 8152 8178
= 8182 8168
= 8178 1
* 5 8140
+ 2978 8185
* 17 51
* 17 8144
+ 8187 8188
= 8189 1
+ 5 8185
+ 17 8188
= 8192 25
+ 8036 1
* 17 8194
+ 8039 70
= 8195 8196
* 117 8
+ 153 314
= 8198 8199
all 8200
spec 74 5 1221
spec 8201 8018 8202
spec 8197 425 8203
refl 8191
law 8205
subst 8193 8185 8030 8204 8206
+ 1 8188
= 8189 8208
spec 53 5 1221
refl 8186
law 8211
subst 8209 2978 5 8210 8212
subst 8190 8191 8031 8207 8213
* 17 292
+ 8187 70
= 8215 8216
spec 8201 51 8202
spec 8217 8140 8218
subst 8184 8186 8031 8214 8219
refl 8181
law 8221
subst 8183 8175 8031 8220 8222
+ 1 8178
= 8179 8224
= 8177 1
* 1 8140
+ 52 8227
* 5 8144
+ 2978 8229
= 8230 1
+ 1 8227
+ 5 8229
= 8233 8
* 5 8194
+ 8037 59
= 8235 8236
spec 73 8018 2988
spec 8237 425 8238
refl 8232
law 8240
subst 8234 8227 8148 8239 8241
+ 1 8229
= 8230 8243
refl 8228
law 8245
subst 8244 52 1 2996 8246
subst 8231 8232 8149 8242 8247
spec 3003 8140 3004
subst 8226 8228 8149 8248 8249
refl 8176
law 8251
subst 8225 8174 8149 8250 8252
subst 8180 8181 8150 8223 8253
* 8143 1
+ 59 70
= 8255 8256
spec 80 1 1221
spec 79 5 8258
spec 8257 8141 8259
subst 8147 8176 8150 8254 8260
subst 8147 8150 8034 8173 8261
* 13 6200
* 8143 6235
= 8264 8255
= 6235 1
+ 8140 51
+ 8144 51
= 8268 1
+ 51 425
+ 8018 8270
+ 8036 292
+ 51 8194
= 8272 8273
+ 8077 8
+ 8077 1
+ 5 8276
= 8275 8277
all 8278
spec 34 8018 1221
spec 8279 51 8280
spec 8274 425 8281
+ 8018 2924
+ 573 51
+ 8036 8284
= 8285 8194
+ 1 573
= 5651 8287
spec 15 425 1221
spec 8288 51 8289
refl 8283
law 8291
subst 8286 2924 8270 8290 8292
+ 8144 1
+ 8036 5651
= 8294 8295
+ 8077 5
+ 8297 1
= 8298 8275
all 8299
spec 23 8018 1221
spec 8300 425 8301
spec 8296 51 8302
subst 8269 8283 8271 8293 8303
subst 8269 8271 8141 8282 8304
s 8140
= 1 8268
+ 8140 0
s 8308
+ 8144 0
s 8310
= 8311 198
add0 8140
law 8313
refl 8309
law 8315
subst 8312 8308 8140 8314 8316
addS 8140 0
law 8318
subst 8269 8309 8306 8317 8319
refl 8267
law 8321
subst 8307 8267 8306 8320 8322
= 6235 198
= 6234 1
* 2912 425
* 8270 573
= 8327 1
+ 425 8018
spec 8288 8018 8289
+ 7673 8018
* 51 573
+ 8332 8036
+ 1 8036
= 8333 8334
spec 56 425 1221
refl 8331
law 8337
subst 8335 7673 425 8336 8338
* 8270 1
+ 55 2327
= 8340 8341
spec 2903 132 2904
spec 8342 425 8343
subst 8328 8331 8329 8339 8344
subst 8328 8329 8140 8330 8345
* 1 573
= 6234 8347
= 624 1
= 1 2924
= 2924 1
= 2452 198
add0 132
law 8353
refl 4386
law 8355
subst 8352 4385 132 8354 8356
addS 132 0
law 8358
subst 8351 4386 622 8357 8359
refl 2719
law 8361
subst 8350 2719 622 8360 8362
subst 8349 2719 2912 2930 8363
refl 6199
law 8365
subst 8348 622 2912 8364 8366
subst 8325 8326 8140 8346 8367
refl 6200
law 8369
subst 8324 6199 8140 8368 8370
subst 8266 8306 8267 8323 8371
subst 8266 8267 8141 8305 8372
refl 8263
law 8374
subst 8265 6200 8141 8373 8375
= 7997 6240
spec 2790 1 2791
refl 7993
law 8379
subst 8377 8 13 8378 8380
subst 8139 8263 8142 8376 8381
subst 8139 8142 8034 8262 8382
refl 7994
law 8384
subst 8138 7993 8034 8383 8385
subst 8029 8035 8027 8137 8386
subst 8028 7994 8027 8387 8385
+ 8024 8149
+ 8040 132
+ 8039 8390
+ 17 8391
+ 8392 8152
= 8393 1
+ 2858 8023
+ 8019 8395
+ 1 8396
+ 5 8397
+ 8038 8391
+ 8037 8399
+ 5 8400
+ 17 8401
= 8402 1
+ 5 8396
+ 1 8404
+ 17 8400
+ 5 8406
= 8407 8
= 8406 1
+ 5 8395
+ 8019 8410
+ 17 8399
+ 8037 8412
= 8413 8058
+ 17 8065
+ 8038 25
= 8415 8416
spec 2713 2858 2714
spec 8417 8023 8418
refl 8411
law 8420
subst 8414 8410 8025 8419 8421
+ 17 8058
+ 8037 25
= 8423 8424
spec 2713 8019 2714
spec 8425 8395 8426
subst 8409 8411 8026 8422 8427
refl 8405
law 8429
subst 8408 8404 8026 8428 8430
spec 2713 1 2714
spec 32 8396 8432
subst 8403 8405 8027 8431 8433
+ 8023 8149
+ 5 8435
+ 8391 8152
+ 17 8437
= 8438 25
= 8437 1
+ 2858 8022
+ 8019 8441
+ 1 8442
+ 8020 8443
+ 8038 8390
+ 8037 8445
+ 5 8446
+ 8039 8447
= 8448 1
+ 8020 8442
+ 1 8450
+ 8039 8446
+ 5 8452
= 8453 8
= 8452 1
+ 8020 8441
+ 8019 8456
+ 8039 8445
+ 8037 8458
= 8459 8058
+ 8039 8065
+ 8039 1
+ 8038 8462
= 8461 8463
+ 8078 1
+ 5 8465
= 8081 8466
all 8467
spec 34 8020 1221
spec 8468 2858 8469
spec 8464 8022 8470
refl 8457
law 8472
subst 8460 8456 8395 8471 8473
+ 8039 8058
+ 8037 8462
= 8475 8476
spec 8468 8019 8469
spec 8477 8441 8478
subst 8455 8457 8396 8474 8479
refl 8451
law 8481
subst 8454 8450 8396 8480 8482
+ 8039 8
+ 5 8462
= 8484 8485
spec 8468 1 8469
spec 8486 8442 8487
subst 8449 8451 8397 8483 8488
+ 8022 8149
+ 8020 8490
+ 8390 8152
+ 8039 8492
= 8493 8462
= 8492 1
+ 2858 117
+ 8019 8496
+ 1 8497
+ 8021 8498
+ 8038 132
+ 8037 8500
+ 5 8501
+ 8040 8502
= 8503 1
+ 8021 8497
+ 1 8505
+ 8040 8501
+ 5 8507
= 8508 8
= 8507 1
+ 8021 8496
+ 8019 8511
+ 8040 8500
+ 8037 8513
= 8514 8058
+ 8040 8065
+ 8038 8074
= 8516 8517
* 117 580
+ 8519 8
+ 8519 1
+ 5 8521
= 8520 8522
all 8523
spec 34 8021 1221
spec 8524 2858 8525
spec 8518 117 8526
refl 8512
law 8528
subst 8515 8511 8441 8527 8529
+ 8040 8058
+ 8037 8074
= 8531 8532
spec 8524 8019 8525
spec 8533 8496 8534
subst 8510 8512 8442 8530 8535
refl 8506
law 8537
subst 8509 8505 8442 8536 8538
+ 8040 8
+ 5 8074
= 8540 8541
spec 8524 1 8525
spec 8542 8497 8543
subst 8504 8506 8443 8539 8544
+ 117 8149
+ 8021 8546
+ 132 8152
+ 8040 8548
= 8549 8074
= 8548 1
+ 117 8148
+ 1 8552
+ 132 8151
+ 5 8554
= 8555 8
= 8554 1
+ 117 2858
+ 8019 8558
+ 132 8038
+ 8037 8560
= 8561 8058
spec 2723 2858 2724
refl 8559
law 8564
subst 8562 8558 8496 8563 8565
+ 132 8058
+ 8037 133
= 8567 8568
spec 2782 8019 2783
spec 8569 2858 8570
subst 8557 8559 8497 8566 8571
refl 8553
law 8573
subst 8556 8552 8497 8572 8574
spec 2782 1 2783
spec 2919 8148 8576
subst 8551 8553 8498 8575 8577
refl 8547
law 8579
subst 8550 8546 8498 8578 8580
+ 8390 1
+ 8040 133
= 8582 8583
+ 8519 5
+ 8585 1
= 8586 8520
all 8587
spec 23 8021 1221
spec 8588 117 8589
spec 8584 8149 8590
subst 8495 8547 8499 8581 8591
subst 8495 8499 8443 8545 8592
refl 8491
law 8594
subst 8494 8490 8443 8593 8595
+ 8391 1
+ 8039 8582
= 8597 8598
spec 8083 8022 8084
spec 8599 8149 8600
subst 8440 8491 8444 8596 8601
subst 8440 8444 8397 8489 8602
refl 8436
law 8604
subst 8439 8435 8397 8603 8605
+ 8392 1
+ 17 8597
= 8607 8608
spec 2733 8023 2734
spec 8609 8149 8610
subst 8394 8436 8398 8606 8611
subst 8394 8398 8027 8434 8612
+ 8024 6799
+ 8392 8010
= 8615 8607
= 8010 1
* 8141 1
* 8145 5
= 8619 1
* 8140 1
+ 55 8621
* 8144 5
+ 223 8623
= 8624 1
+ 1 8621
+ 5 8623
= 8627 8
= 8623 1
* 8018 1
+ 8630 2327
* 8036 5
* 573 5
+ 8632 8633
= 8634 1
+ 8019 2327
+ 8037 8633
= 8637 8058
= 3022 8347
spec 66 425 1221
spec 8639 1 8640
refl 8636
law 8642
subst 8638 2327 2858 8641 8643
+ 1 8633
= 8634 8645
= 8632 1
* 132 2858
* 425 8038
= 8649 1
* 2828 425
* 8021 1
* 5 2327
= 8652 8653
spec 86 1 1221
spec 85 132 8655
spec 8654 425 8656
* 2284 425
* 2850 573
= 8659 8347
refl 8658
law 8661
subst 8660 2284 2828 2861 8662
= 1 8659
* 2850 1
* 425 59
= 8665 8666
* 8633 1
* 573 59
= 8668 8669
all 8670
spec 86 132 1221
spec 8671 1 8672
spec 8667 425 8673
subst 8664 8658 8648 8674 8662
subst 8650 8658 8651 8663 8675
subst 8650 8651 8019 8657 8676
* 132 2327
* 425 8633
= 8679 2327
refl 8678
law 8681
subst 8680 2327 2858 8641 8682
* 8036 1
* 425 3022
= 8684 8685
spec 8671 425 8672
spec 8686 1 8687
subst 8647 8678 8648 8683 8688
subst 8647 8648 8019 8677 8689
refl 8631
law 8691
subst 8646 8630 8019 8690 8692
subst 8635 8636 8148 8644 8693
* 8144 1
+ 8684 3022
= 8695 8696
* 8297 1
* 8077 1
+ 8699 59
= 8698 8700
all 8701
spec 80 8018 1221
spec 8702 425 8703
spec 8697 1 8704
subst 8629 8631 8148 8694 8705
refl 8626
law 8707
subst 8628 8621 8148 8706 8708
+ 1 8623
= 8624 8710
refl 8622
law 8712
subst 8711 55 1 2892 8713
subst 8625 8626 8149 8709 8714
* 8145 1
+ 55 8695
= 8716 8717
spec 2903 8140 2904
spec 8718 1 8719
subst 8620 8622 8149 8715 8720
= 8010 64
subst 8722 6200 8141 8373 8013
subst 8617 8618 8149 8721 8723
refl 8614
law 8725
subst 8616 6799 8149 8724 8726
+ 1 8010
= 8016 8728
= 8007 1
= 8007 2722
= 8006 1
= 8006 70
refl 8000
law 8734
subst 8733 6200 8141 8373 8735
subst 8732 8175 8031 8220 8736
refl 8001
law 8738
subst 8731 8000 8031 8737 8739
subst 8730 8061 8024 8095 8740
+ 8001 6799
refl 8742
law 8743
subst 8729 8001 8024 8741 8744
subst 8017 8614 8389 8727 8745
subst 8017 8389 8027 8613 8746
subst 8017 8027 7994 8388 8747
subst 8009 6799 17 8015 8748
subst 7999 8001 573 8005 8749
mp 7995 7996 8750
intro 8751
mp 7992 1221 8752
intro 8753
gen 8754
mp 7987 1221 8755
intro 8756
dne 8757
mp 7984 1221 8758
intro 8759
gen 8760
mp 526 7979 8761
intro 8762
dne 8763
mp 540 7973 8764
intro 8765
intro 8766
intro 8767
gen 8768
gen 8769
gen 8770
gen 8771
gen 8772
mp 550 7966 8773
intro 8774
* 132 117
+ 8776 17
* 727 8777
+ 117 8778
= 8779 1
* 1 2854
* 17 117
* 1 8782
* 117 117
* 17 8784
* 1 8785
+ 17 8782
+ 5 8787
+ 8786 8788
+ 8783 8789
+ 8781 8790
+ 64 8791
* 5 8777
+ 8793 117
* 8794 622
+ 8795 17
= 1 8796
= 8796 1
+ 8786 8787
+ 8783 8799
+ 8781 8800
+ 64 8801
+ 8802 5
* 5 17
* 5 4208
* 117 132
* 5 8806
* 132 132
* 117 8808
* 5 8809
+ 117 8806
+ 8810 8811
+ 8807 8812
+ 8805 8813
+ 8804 8814
+ 8815 17
= 8816 1
+ 8801 5
+ 64 8818
+ 8814 17
+ 8804 8820
+ 8804 1
= 8821 8822
= 8820 1
+ 8800 5
+ 8781 8825
+ 8813 17
+ 8805 8827
+ 8805 1
= 8828 8829
= 8827 1
+ 8799 5
+ 8783 8832
+ 8812 17
+ 8807 8834
+ 8807 1
= 8835 8836
= 8834 1
+ 8787 5
+ 8786 8839
+ 8811 17
+ 8810 8841
+ 8810 1
= 8842 8843
= 8841 1
+ 5 8782
+ 17 8846
+ 117 25
+ 17 118
= 8848 8849
spec 2920 5 2921
spec 8850 8782 8851
+ 8782 5
+ 17 8853
+ 8806 17
+ 117 8855
= 8856 118
+ 8806 1
+ 1 8806
= 8858 8859
spec 15 8782 1221
spec 8860 5 8861
refl 8854
law 8863
subst 8857 8853 8846 8862 8864
+ 8811 1
+ 117 8858
= 8866 8867
spec 2939 8782 2940
spec 8868 5 8869
subst 8845 8854 8847 8865 8870
subst 8845 8847 8788 8852 8871
refl 8840
law 8873
subst 8844 8839 8788 8872 8874
+ 8812 1
+ 8810 8866
= 8876 8877
* 425 425
* 132 8879
* 17 8880
+ 8881 5
+ 8882 1
+ 8881 8
= 8883 8884
all 8885
spec 23 8786 1221
spec 8886 8787 8887
spec 8878 5 8888
subst 8838 8840 8789 8875 8889
refl 8833
law 8891
subst 8837 8832 8789 8890 8892
+ 8813 1
+ 8807 8876
= 8894 8895
* 17 8018
+ 8897 5
+ 8898 1
+ 8897 8
= 8899 8900
all 8901
spec 23 8783 1221
spec 8902 8799 8903
spec 8896 5 8904
subst 8831 8833 8790 8893 8905
refl 8826
law 8907
subst 8830 8825 8790 8906 8908
+ 8814 1
+ 8805 8894
= 8910 8911
* 117 425
* 17 8913
+ 8914 5
+ 8915 1
+ 8914 8
= 8916 8917
all 8918
spec 23 8781 1221
spec 8919 8800 8920
spec 8912 5 8921
subst 8824 8826 8791 8909 8922
refl 8819
law 8924
subst 8823 8818 8791 8923 8925
+ 8815 1
+ 8804 8910
= 8927 8928
+ 8853 1
+ 8782 8
= 8930 8931
all 8932
spec 23 64 1221
spec 8933 8801 8934
spec 8929 5 8935
subst 8817 8819 8792 8926 8936
= 8796 42
= 8795 1
+ 8783 17
+ 64 8940
* 8941 2705
+ 8807 117
+ 8804 8943
* 8944 2912
= 8945 1
+ 64 8781
+ 8947 8800
+ 8804 8805
+ 8949 1
+ 8804 8829
= 8950 8951
spec 8933 8781 8934
spec 8952 8800 8953
* 64 2705
* 8940 2705
+ 8955 8956
* 8804 2912
* 8943 2912
+ 8958 8959
= 8960 1
+ 8947 8956
+ 8949 8959
= 8963 8950
= 8959 1
+ 8783 8786
+ 8966 8787
+ 8807 8810
+ 8968 1
+ 8807 8843
= 8969 8970
spec 8902 8786 8903
spec 8971 8787 8972
* 8783 2705
* 17 2705
+ 8974 8975
* 8807 2912
* 117 2912
+ 8977 8978
= 8979 1
+ 8966 8975
+ 8968 8978
= 8982 8969
= 8978 1
+ 8187 8782
* 117 51
+ 8986 8806
= 8987 8859
spec 53 17 1221
refl 8985
law 8990
subst 8988 8187 17 8989 8991
* 117 292
+ 8986 314
= 8993 8994
* 132 8
+ 3406 2284
= 8996 8997
all 8998
spec 74 17 1221
spec 8999 51 9000
spec 8995 117 9001
subst 8984 8985 8787 8992 9002
refl 8981
law 9004
subst 8983 8975 8787 9003 9005
+ 1 8978
= 8979 9007
= 8977 1
* 8783 51
* 8783 117
+ 9010 9011
* 8807 51
* 8807 132
+ 9013 9014
= 9015 1
+ 8783 9011
+ 8807 9014
= 9018 8836
= 9014 1
* 8782 117
* 1 9021
* 8806 132
* 5 9023
= 9024 59
* 8806 1
* 117 2284
= 9026 9027
* 3406 1
* 132 59
= 9029 9030
all 9031
spec 86 17 1221
spec 9032 117 9033
spec 9028 117 9034
refl 9022
law 9036
subst 9025 9021 8785 9035 9037
* 8807 1
* 5 9026
= 9039 9040
spec 85 8782 8655
spec 9041 117 9042
subst 9020 9022 8786 9038 9043
refl 9017
law 9045
subst 9019 9011 8786 9044 9046
+ 1 9014
= 9015 9048
spec 53 8783 1221
refl 9012
law 9051
subst 9049 9010 8783 9050 9052
subst 9016 9017 8966 9047 9053
* 8807 292
+ 9013 9039
= 9055 9056
* 8897 8
* 8897 5
* 8897 1
+ 9059 9060
= 9058 9061
all 9062
spec 74 8783 1221
spec 9063 51 9064
spec 9057 117 9065
subst 9009 9012 8966 9054 9066
refl 8976
law 9068
subst 9008 8974 8966 9067 9069
subst 8980 8981 8967 9006 9070
* 8943 1
+ 9039 314
= 9072 9073
* 8898 1
+ 9060 59
= 9075 9076
all 9077
spec 80 8783 1221
spec 9078 17 9079
spec 9074 2705 9080
subst 8965 8976 8967 9071 9081
subst 8965 8967 8800 8973 9082
refl 8962
law 9084
subst 8964 8956 8800 9083 9085
+ 1 8959
= 8960 9087
= 8958 1
* 64 51
* 64 117
+ 9090 9091
* 8804 51
* 8804 132
+ 9093 9094
= 9095 1
+ 64 9091
+ 8804 9094
= 9098 8822
* 8804 1
* 5 70
= 9100 9101
spec 85 5 8655
spec 9102 117 9103
refl 9097
law 9105
subst 9099 9091 8781 9104 9106
+ 1 9094
= 9095 9108
spec 53 64 1221
refl 9092
law 9111
subst 9109 9090 64 9110 9112
subst 9096 9097 8947 9107 9113
* 8804 292
+ 9093 9100
= 9115 9116
* 8782 8
* 8782 5
* 8782 1
+ 9119 9120
= 9118 9121
all 9122
spec 74 64 1221
spec 9123 51 9124
spec 9117 117 9125
subst 9089 9092 8947 9114 9126
refl 8957
law 9128
subst 9088 8955 8947 9127 9129
subst 8961 8962 8948 9086 9130
* 8944 1
+ 9100 9072
= 9132 9133
* 8853 1
+ 9120 59
= 9135 9136
all 9137
spec 80 64 1221
spec 9138 8940 9139
spec 9134 2705 9140
subst 8946 8957 8948 9131 9141
subst 8946 8948 8802 8954 9142
* 8941 359
* 8944 622
= 9145 9132
refl 9144
law 9147
subst 9146 359 2705 4399 9148
* 1 622
= 8795 9150
= 8794 1
+ 64 8783
+ 9153 17
+ 8804 8807
+ 9155 1
+ 8804 8836
= 9156 9157
spec 8933 8783 8934
spec 9158 17 9159
= 8794 5898
= 8793 1
* 1 8846
* 5 25
+ 8804 59
= 9164 9165
spec 73 5 2988
spec 9166 8782 9167
= 8793 59
= 8777 1
= 8777 42
spec 4216 17 4217
refl 506
law 9173
subst 9171 409 8782 9172 9174
subst 9170 8853 8846 8862 9175
refl 509
law 9177
subst 9169 506 8846 9176 9178
subst 9162 9163 9153 9168 9179
refl 510
law 9181
subst 9161 509 9153 9180 9182
subst 9152 9154 8941 9160 9183
refl 511
law 9185
subst 9151 510 8941 9184 9186
subst 8939 9144 8942 9149 9187
subst 8939 8942 8802 9143 9188
refl 512
law 9190
subst 8938 511 8802 9189 9191
subst 8798 8803 8792 8937 9192
subst 8797 512 8792 9193 9191
+ 8786 8846
+ 8783 9195
+ 8781 9196
+ 64 9197
+ 17 9198
+ 17 8806
+ 8810 9200
+ 8807 9201
+ 8805 9202
+ 8804 9203
+ 117 9204
= 9205 1
+ 17 9197
+ 64 9207
+ 117 9203
+ 8804 9209
= 9210 8822
= 9209 1
+ 17 9196
+ 8781 9213
+ 117 9202
+ 8805 9215
= 9216 8829
= 9215 1
+ 17 9195
+ 8783 9219
+ 117 9201
+ 8807 9221
= 9222 8836
= 9221 1
+ 8786 8847
+ 117 9200
+ 8810 9226
= 9227 8843
refl 9225
law 9229
subst 9228 8847 8788 8852 9230
+ 117 8843
+ 8810 118
= 9232 9233
spec 2920 8786 2921
spec 9234 8846 9235
subst 9224 9225 8789 9231 9236
refl 9220
law 9238
subst 9223 9219 8789 9237 9239
+ 117 8836
+ 8807 118
= 9241 9242
spec 2920 8783 2921
spec 9243 9195 9244
subst 9218 9220 8790 9240 9245
refl 9214
law 9247
subst 9217 9213 8790 9246 9248
+ 117 8829
+ 8805 118
= 9250 9251
spec 2920 8781 2921
spec 9252 9196 9253
subst 9212 9214 8791 9249 9254
refl 9208
law 9256
subst 9211 9207 8791 9255 9257
+ 117 8822
+ 8804 118
= 9259 9260
spec 2920 64 2921
spec 9261 9197 9262
subst 9206 9208 8792 9258 9263
= 8779 118
= 8778 1
+ 1 2867
+ 51 9267
* 9268 8846
* 5 132
+ 5 9270
+ 51 9271
* 9272 9200
= 9273 1
+ 8781 8966
+ 64 9275
+ 8846 9276
+ 8805 8968
+ 8804 9278
+ 9200 9279
= 9280 1
+ 8786 8782
+ 8783 9282
+ 8781 9283
+ 64 9284
+ 5 9285
+ 8810 8806
+ 8807 9287
+ 8805 9288
+ 8804 9289
+ 17 9290
= 9291 1
+ 5 9284
+ 64 9293
+ 17 9289
+ 8804 9295
= 9296 8822
= 9295 1
+ 5 9283
+ 8781 9299
+ 17 9288
+ 8805 9301
= 9302 8829
= 9301 1
+ 5 9282
+ 8783 9305
+ 17 9287
+ 8807 9307
= 9308 8836
+ 17 8843
+ 8810 25
= 9310 9311
spec 2713 8786 2714
spec 9312 8782 9313
refl 9306
law 9315
subst 9309 9305 9195 9314 9316
+ 17 8836
+ 8807 25
= 9318 9319
spec 2713 8783 2714
spec 9320 9282 9321
subst 9304 9306 9196 9317 9322
refl 9300
law 9324
subst 9303 9299 9196 9323 9325
+ 17 8829
+ 8805 25
= 9327 9328
spec 2713 8781 2714
spec 9329 9283 9330
subst 9298 9300 9197 9326 9331
refl 9294
law 9333
subst 9297 9293 9197 9332 9334
+ 17 8822
+ 8804 25
= 9336 9337
spec 2713 64 2714
spec 9338 9284 9339
subst 9292 9294 9198 9335 9340
+ 8782 9276
+ 5 9342
+ 8806 9279
+ 17 9344
= 9345 25
= 9344 1
+ 8782 9275
+ 64 9348
+ 8806 9278
+ 8804 9350
= 9351 8822
= 9350 1
+ 8782 8966
+ 8781 9354
+ 8806 8968
+ 8805 9356
= 9357 8829
= 9356 1
+ 8782 8786
+ 8783 9360
+ 8806 8810
+ 8807 9362
= 9363 8836
spec 8860 8786 8861
refl 9361
law 9366
subst 9364 9360 9282 9365 9367
+ 8806 8836
+ 8807 8858
= 9369 9370
+ 8018 8
+ 8018 1
+ 5 9373
= 9372 9374
all 9375
spec 34 8782 1221
spec 9376 8783 9377
spec 9371 8786 9378
subst 9359 9361 9283 9368 9379
refl 9355
law 9381
subst 9358 9354 9283 9380 9382
+ 8806 8829
+ 8805 8858
= 9384 9385
spec 9376 8781 9377
spec 9386 8966 9387
subst 9353 9355 9284 9383 9388
refl 9349
law 9390
subst 9352 9348 9284 9389 9391
+ 8806 8822
+ 8804 8858
= 9393 9394
spec 9376 64 9377
spec 9395 9275 9396
subst 9347 9349 9285 9392 9397
refl 9343
law 9399
subst 9346 9342 9285 9398 9400
+ 9200 1
+ 17 8858
= 9402 9403
spec 2733 8782 2734
spec 9404 9276 9405
subst 9281 9343 9286 9401 9406
subst 9281 9286 9198 9341 9407
* 51 8846
* 9267 8846
+ 9409 9410
* 51 9200
* 9271 9200
+ 9412 9413
= 9414 1
+ 8846 9410
+ 9200 9413
= 9417 9402
= 9413 1
+ 8781 8786
+ 9153 9420
+ 8805 8810
+ 9155 9422
= 9423 1
+ 8783 9420
+ 64 9425
+ 8807 9422
+ 8804 9427
= 9428 8822
+ 8807 8829
+ 8805 8836
= 9430 9431
+ 8897 1
+ 5 9433
= 8900 9434
all 9435
spec 34 8783 1221
spec 9436 8781 9437
spec 9432 8786 9438
refl 9426
law 9440
subst 9429 9425 9275 9439 9441
spec 9158 9420 9159
subst 9424 9426 9276 9442 9443
* 2867 8846
+ 9163 9445
* 5 9200
* 9270 9200
+ 9447 9448
= 9449 1
+ 9153 9445
+ 9155 9448
= 9452 9156
= 9448 1
* 2867 5
* 2867 8782
+ 9455 9456
* 9270 17
* 9270 8806
+ 9458 9459
= 9460 1
+ 8781 9456
+ 8805 9459
= 9463 8829
= 9459 1
* 117 8782
* 1 9466
* 132 8806
* 5 9468
= 9469 59
= 9468 1
* 409 117
* 8776 132
= 9473 2828
refl 9472
law 9475
subst 9474 409 8782 9172 9476
= 1 9473
* 8776 1
* 132 314
= 9479 9480
all 8667
spec 86 117 1221
spec 9482 17 9483
spec 9481 117 9484
subst 9478 9472 9466 9485 9476
subst 9471 9472 9021 9477 9486
subst 9471 9021 8785 9035 9487
refl 9467
law 9489
subst 9470 9466 8785 9488 9490
* 9270 1
* 5 2284
= 9492 9493
spec 85 117 8655
spec 9494 8782 9495
subst 9465 9467 8786 9491 9496
refl 9462
law 9498
subst 9464 9456 8786 9497 9499
+ 1 9459
= 9460 9501
= 9458 1
* 1 153
* 5 151
= 9505 59
refl 9504
law 9507
subst 9506 153 2854 4218 9508
spec 9494 5 9495
subst 9503 9504 8781 9509 9510
refl 9457
law 9512
subst 9502 9455 8781 9511 9513
subst 9461 9462 9420 9500 9514
* 9270 25
+ 9458 9492
= 9516 9517
* 17 425
* 9519 8
* 9519 5
* 9519 1
+ 9521 9522
= 9520 9523
all 9524
spec 74 2867 1221
spec 9525 5 9526
spec 9518 8782 9527
subst 9454 9457 9420 9515 9528
refl 9451
law 9530
subst 9453 9445 9420 9529 9531
+ 1 9448
= 9449 9533
refl 9446
law 9535
subst 9534 9163 9153 9168 9536
subst 9450 9451 9421 9532 9537
* 9271 1
+ 59 9492
= 9539 9540
spec 79 2867 8258
spec 9541 8846 9542
subst 9419 9446 9421 9538 9543
subst 9419 9421 9276 9444 9544
refl 9416
law 9546
subst 9418 9410 9276 9545 9547
+ 1 9413
= 9414 9549
= 9412 1
* 51 8782
+ 223 9552
* 51 8806
+ 1895 9554
= 9555 1
+ 5 9552
+ 17 9554
= 9558 25
spec 56 8782 1221
refl 9557
law 9561
subst 9559 9552 8782 9560 9562
+ 1 9554
= 9555 9564
refl 9553
law 9566
subst 9565 223 5 1871 9567
subst 9556 9557 8846 9563 9568
* 51 25
+ 1895 55
= 9570 9571
* 51 8
+ 223 55
= 9573 9574
all 9575
spec 74 51 1221
spec 9576 5 9577
spec 9572 8782 9578
subst 9551 9553 8846 9569 9579
refl 9411
law 9581
subst 9550 9409 8846 9580 9582
subst 9415 9416 9277 9548 9583
* 9272 1
+ 55 9539
= 9585 9586
spec 2903 9267 2904
spec 9587 8846 9588
subst 9274 9411 9277 9584 9589
subst 9274 9277 9198 9408 9590
* 9268 506
* 9272 8777
= 9593 9585
refl 9592
law 9595
subst 9594 506 8846 9176 9596
* 1 8777
= 8778 9598
= 727 1
+ 9267 51
+ 9271 51
= 9602 1
+ 51 2867
+ 1 9604
+ 5 292
+ 51 8
= 9606 9607
spec 34 1 1221
spec 33 51 9609
spec 9608 2867 9610
+ 2867 51
+ 1 9612
+ 9270 51
+ 5 9614
= 9615 8
+ 9270 1
+ 1 9270
= 9617 9618
spec 15 2867 1221
spec 9619 51 9620
refl 9613
law 9622
subst 9616 9612 9604 9621 9623
+ 9271 1
+ 5 9617
= 9625 9626
spec 22 2867 8134
spec 9627 51 9628
subst 9603 9613 9605 9624 9629
subst 9603 9605 9268 9611 9630
s 9267
= 1 9602
+ 9267 0
s 9634
+ 9271 0
s 9636
= 9637 198
add0 9267
law 9639
refl 9635
law 9641
subst 9638 9634 9267 9640 9642
addS 9267 0
law 9644
subst 9603 9635 9632 9643 9645
refl 9601
law 9647
subst 9633 9601 9632 9646 9648
= 727 198
= 629 1
* 2705 1
* 2912 5
= 9653 1
+ 55 314
+ 223 3406
= 9656 1
+ 1 314
+ 5 3406
= 9659 8
spec 4216 1 4217
refl 9658
law 9662
subst 9660 314 2867 9661 9663
+ 1 3406
= 9656 9665
refl 9655
law 9667
subst 9666 55 1 2892 9668
subst 9657 9658 9267 9664 9669
spec 4375 1 4376
subst 9654 9655 9267 9670 9671
= 629 64
refl 364
law 9674
subst 9673 359 2705 4399 9675
subst 9651 9652 9267 9672 9676
refl 505
law 9678
subst 9650 364 9267 9677 9679
subst 9600 9632 9601 9649 9680
subst 9600 9601 9268 9631 9681
refl 507
law 9683
subst 9599 505 9268 9682 9684
subst 9266 9592 9269 9597 9685
subst 9266 9269 9198 9591 9686
refl 508
law 9688
subst 9265 507 9198 9687 9689
subst 8780 9199 8792 9264 9690
subst 8780 8792 512 9194 9691
gen 9692
gen 9693
gen 9694
gen 9695
mp 517 8775 9696
intro 9697
imp 484 7548
all 9699
imp 9700 89
all 9701
imp 9702 89
imp 209 9703
all 9704
spec 9704 1 1221
spec 97 1 1221
mp 97 9706 9707
intro 9708
imp 363 7548
all 9710
imp 9711 89
all 9712
imp 9713 89
imp 440 9714
imp 9704 9715
all 9716
= 7 0
imp 9718 89
all 9719
imp 9720 89
imp 9721 495
all 9722
imp 9723 89
all 9724
imp 9725 89
imp 102 9726
ind 9704
* 6 117
s 9729
* 9730 1
* 243 0
s 9732
= 9731 9733
imp 9734 89
all 9735
imp 9736 89
imp 9721 9737
all 9738
spec 9724 0 1221
spec 186 1 1221
imp 102 191
imp 241 9742
= 726 17
imp 9744 89
all 9745
imp 9746 89
imp 113 1756
imp 9747 9748
all 9749
spec 130 198 1221
spec 9750 0 9751
spec 9743 1 9752
mp 9721 9753 1221
mp 102 9754 3418
mp 185 9741 9755
intro 9756
dne 9757
intro 9758
gen 9759
mp 9739 9740 9760
intro 9761
intro 9762
mp 9727 9728 9763
spec 6758 5 6759
mp 107 9765 6761
mp 440 9766 1221
mp 209 1221 9767
= 7 622
imp 9769 89
all 9770
imp 9771 89
* 6235 17
s 9773
= 7558 9774
imp 9775 89
all 9776
imp 9777 89
imp 9772 9778
all 9779
imp 9780 89
all 9781
imp 9782 89
* 445 5
= 9784 7761
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
= 118 117
imp 9791 89
all 9792
imp 9793 89
* 575 5
= 9795 7772
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 1768 9802
imp 7709 9803
imp 6233 9804
imp 6226 9805
imp 5790 6283
imp 305 9807
all 9808
* 746 5
s 7797
= 9810 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 440 9818
imp 6364 9819
imp 9809 9820
imp 6279 9821
all 9822
= 292 580
imp 9824 89
all 9825
imp 9826 89
= 59 751
imp 9828 89
all 9829
imp 9830 89
imp 424 9831
imp 305 9832
all 9833
* 779 5
* 5508 1
s 9836
= 9835 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 440 9844
imp 436 9845
imp 9834 9846
imp 9827 9847
all 9848
all 9849
spec 461 117 1221
spec 9850 17 9851
spec 9823 17 9852
spec 9806 5 9853
mp 420 9854 1221
mp 432 9855 1221
spec 97 17 1221
mp 9794 9856 9857
mp 801 9858 1221
= 7 624
imp 9860 89
all 9861
imp 9862 89
* 7902 17
s 9864
= 7934 9865
imp 9866 89
all 9867
imp 9868 89
imp 9863 9869
all 9870
imp 9871 89
all 9872
imp 9873 89
= 7 834
imp 9875 89
all 9876
imp 9877 89
* 6508 1
* 6539 17
s 9880
= 9879 9881
imp 9882 89
all 9883
imp 9884 89
imp 9878 9885
all 9886
imp 9887 89
all 9888
imp 9889 89
* 132 9865
+ 9891 17
* 7902 9892
s 9893
= 7934 9894
imp 9895 89
all 9896
imp 9897 89
imp 9863 9898
all 9899
* 17 7761
+ 9901 1
spec 9888 9902 1221
* 779 1
= 9904 5
imp 9905 89
all 9906
imp 9907 89
s 8010
* 7607 9909
* 117 9909
+ 9911 5
* 6235 9912
s 9913
= 1 9894
* 7902 1
s 9916
* 132 9917
+ 9918 1
* 7902 9919
s 9920
* 7904 9917
= 9921 9922
* 6539 1
s 9924
* 5 9925
+ 9926 1
* 6539 9927
s 9928
* 6539 5
s 9930
* 9931 9925
= 9929 9932
all 9933
spec 472 6235 1221
spec 9934 117 9935
spec 9923 5 9936
refl 9914
law 9938
subst 9915 9914 9910 9937 9939
= 1 132
imp 9941 89
* 7904 9865
= 7934 9943
imp 9944 89
all 9945
imp 9946 89
* 6539 425
s 9948
= 9904 9949
imp 9950 89
all 9951
imp 9952 89
* 9949 5
= 9904 9954
imp 9955 89
all 9956
imp 9957 89
imp 9953 9958
= 7854 17
imp 9960 89
all 9961
imp 9962 89
= 7854 69
imp 9964 89
all 9965
imp 9966 89
imp 9963 9967
all 9968
* 198 573
s 9970
spec 325 9971 1221
spec 9969 7607 9972
spec 9959 9909 9973
= 9879 9949
imp 9975 89
all 9976
imp 9977 89
imp 7931 9978
spec 9979 1 1221
spec 214 132 7497
spec 328 1 1221
spec 327 132 9982
mp 9863 9983 1221
mp 1522 9981 9984
mp 9942 9985 1221
mp 1551 9980 9986
mp 7938 9974 9987
mp 9947 1221 9988
intro 9989
* 6539 117
s 9991
* 9949 9992
= 9879 9993
imp 9994 89
all 9995
imp 9996 89
subst 1214 1 132 1221 2196
* 834 751
s 9999
* 10000 1
= 10001 5
imp 10002 89
all 10003
imp 10004 89
* 9909 7607
= 1 9943
* 7904 1
* 1 7904
= 10008 10009
spec 66 7607 1221
spec 10010 9909 10011
refl 9910
law 10013
subst 10007 9910 10006 10012 10014
* 5478 1
= 10016 9865
imp 10017 89
all 10018
imp 10019 89
= 10001 9992
imp 10021 89
all 10022
imp 10023 89
* 9992 5
= 10001 10025
imp 10026 89
all 10027
imp 10028 89
imp 10024 10029
* 1264 784
s 10031
* 10032 1
= 10033 17
imp 10034 89
all 10035
imp 10036 89
= 10033 69
imp 10038 89
all 10039
imp 10040 89
imp 10037 10041
all 10042
spec 325 5449 1221
spec 10043 9909 10044
spec 10030 7607 10045
* 5449 17
= 10047 9909
spec 10018 17 1221
mp 10048 10049 1221
intro 10050
mp 10020 10046 10051
subst 10005 10006 9910 10015 10052
subst 9997 132 1 9998 10053
mp 9947 1221 10054
intro 10055
mp 9942 9990 10056
intro 10057
dne 10058
subst 9908 9910 9914 9940 10059
intro 10060
gen 10061
mp 9900 9903 10062
intro 10063
mp 9890 1221 10064
intro 10065
gen 10066
mp 9787 1221 10067
intro 10068
dne 10069
mp 9874 1221 10070
intro 10071
gen 10072
mp 9790 9859 10073
intro 10074
dne 10075
mp 9783 1221 10076
intro 10077
gen 10078
mp 9702 9768 10079
intro 10080
dne 10081
intro 10082
intro 10083
gen 10084
mp 9717 9764 10085
mp 9705 9709 10086
intro 10087
intro 10088
gen 10089
gen 10090
mp 504 9698 10091
intro 10092
* 17 4170
+ 10094 5
* 117 10095
s 10096
= 10097 1
* 17 17
* 5 10099
* 1 10100
+ 2827 8804
+ 10101 10102
+ 51 10103
s 409
* 10105 4170
= 1 10106
= 10106 1
+ 51 8804
+ 51 2827
* 10109 10110
+ 51 8782
* 10112 4204
= 10113 1
+ 10101 8804
+ 10110 10115
* 5 8785
+ 10117 8782
+ 4204 10118
= 10119 1
+ 2827 10115
+ 51 10121
+ 2854 10118
+ 51 10123
= 10124 292
+ 10117 1
+ 2854 10126
+ 10117 2856
= 10127 10128
+ 4208 8
+ 5 4209
= 10130 10131
all 10132
spec 34 2827 1221
spec 10133 10101 10134
spec 10129 8804 10135
refl 10122
law 10137
subst 10125 10121 10103 10136 10138
+ 4204 1
+ 51 2856
= 10140 10141
+ 2765 1
= 10143 9607
all 10144
spec 23 51 1221
spec 10145 2827 10146
spec 10142 10115 10147
subst 10120 10122 10104 10139 10148
* 51 10110
* 8804 10110
+ 10150 10151
* 51 4204
* 8782 4204
+ 10153 10154
= 10155 1
+ 10110 10151
+ 4204 10154
= 10158 10140
= 10154 1
+ 8804 10101
+ 8782 1
+ 1 8782
= 10162 10163
spec 15 8804 1221
spec 10164 10101 10165
* 8804 2827
+ 9093 10167
* 8782 51
* 8782 2854
+ 10169 10170
= 10171 1
+ 8804 10167
+ 8782 10170
= 10174 10162
= 10170 1
* 1 10099
* 5 10177
* 5 8784
* 17 10179
= 10180 1
* 64 10099
spec 9102 10099 9103
* 59 10099
* 69 8784
* 1 8784
= 10185 10186
= 70 2827
spec 66 5 1221
spec 10188 1 10189
refl 10184
law 10191
subst 10187 59 64 10190 10192
= 1 10185
* 153 1
* 117 59
= 10195 10196
all 10197
spec 86 5 1221
spec 10198 1 10199
spec 84 10099 10200
subst 10194 10184 10178 10201 10192
subst 10181 10184 10182 10193 10202
subst 10181 10182 10101 10183 10203
* 17 2827
* 5 10205
* 117 2854
* 17 10207
= 10208 70
= 10207 1
* 2827 17
* 2854 1
* 5 314
= 10212 10213
spec 85 17 8655
spec 10214 17 10215
* 70 17
* 153 117
= 10218 2867
refl 10217
law 10220
subst 10219 70 2827 2870 10221
= 1 10218
spec 9032 1 9033
spec 10197 17 10224
subst 10223 10217 10205 10225 10221
subst 10210 10217 10211 10222 10226
subst 10210 10211 10177 10216 10227
refl 10206
law 10229
subst 10209 10205 10177 10228 10230
* 17 314
= 9120 10232
spec 10198 17 10199
spec 10233 2827 10234
subst 10176 10206 10178 10231 10235
subst 10176 10178 10101 10204 10236
refl 10173
law 10238
subst 10175 10167 10101 10237 10239
+ 1 10170
= 10171 10241
spec 53 8804 1221
refl 10168
law 10244
subst 10242 9093 8804 10243 10245
subst 10172 10173 10161 10240 10246
* 8782 292
+ 10169 9120
= 10248 10249
* 8806 8
* 8806 5
+ 10252 9026
= 10251 10253
all 10254
spec 74 8804 1221
spec 10255 51 10256
spec 10250 2827 10257
subst 10160 10168 10161 10247 10258
subst 10160 10161 10115 10166 10259
refl 10157
law 10261
subst 10159 10151 10115 10260 10262
+ 1 10154
= 10155 10264
= 10153 1
* 51 2827
+ 1800 10267
* 51 2854
+ 1800 10269
= 10270 1
+ 51 10267
+ 51 10269
= 10273 292
spec 56 2827 1221
refl 10272
law 10276
subst 10274 10267 2827 10275 10277
+ 1 10269
= 10270 10279
refl 10268
law 10281
subst 10280 1800 51 1801 10282
subst 10271 10272 10110 10278 10283
* 51 292
+ 1800 55
= 10285 10286
spec 9576 51 9577
spec 10287 2827 10288
subst 10266 10268 10110 10284 10289
refl 10152
law 10291
subst 10265 10150 10110 10290 10292
subst 10156 10157 10116 10263 10293
* 10112 1
+ 55 9120
= 10295 10296
spec 2903 8804 2904
spec 10297 10110 10298
subst 10114 10152 10116 10294 10299
subst 10114 10116 10104 10149 10300
* 10109 463
* 10112 4170
= 10303 10295
= 4170 1
+ 2827 51
+ 1 2854
= 2856 10307
spec 15 2827 1221
spec 10308 51 10309
s 2827
= 1 4207
= 4207 1
+ 2827 0
s 10314
= 4229 198
add0 2827
law 10317
refl 10315
law 10319
subst 10316 10314 2827 10318 10320
addS 2827 0
law 10322
subst 10313 10315 10311 10321 10323
refl 10306
law 10325
subst 10312 10306 10311 10324 10326
= 4170 198
refl 463
law 10329
subst 10328 70 2827 2870 10330
subst 10305 10311 10306 10327 10331
subst 10305 10306 10110 10310 10332
refl 10302
law 10334
subst 10304 463 10110 10333 10335
* 1 4170
= 10106 10337
= 10105 1
+ 8804 51
spec 10164 51 10165
s 8804
+ 8782 51
= 1 10343
= 10343 1
+ 8804 0
s 10346
+ 8782 0
s 10348
= 10349 198
add0 8804
law 10351
refl 10347
law 10353
subst 10350 10346 8804 10352 10354
addS 8804 0
law 10356
subst 10345 10347 10342 10355 10357
refl 10340
law 10359
subst 10344 10340 10342 10358 10360
= 10105 198
spec 2868 5 2869
refl 468
law 10364
subst 10362 69 8804 10363 10365
subst 10339 10342 10340 10361 10366
subst 10339 10340 10109 10341 10367
refl 469
law 10369
subst 10338 468 10109 10368 10370
subst 10108 10302 10111 10336 10371
subst 10108 10111 10104 10301 10372
subst 10107 469 10104 10373 10370
+ 10103 51
+ 2854 8782
+ 10117 10376
+ 10377 51
= 10378 1
+ 51 10102
+ 10101 10380
+ 10117 292
+ 51 10126
= 10382 10383
* 17 8809
+ 10385 8
+ 10385 1
+ 5 10387
= 10386 10388
all 10389
spec 34 10101 1221
spec 10390 51 10391
spec 10384 10102 10392
+ 10102 51
+ 10101 10394
+ 10376 51
+ 10117 10396
= 10397 10126
= 10396 1
+ 2827 10109
+ 2854 292
= 10401 10141
spec 10133 51 10134
spec 10402 8804 10403
+ 2827 10340
+ 2854 10343
= 10406 2856
refl 10405
law 10408
subst 10407 10340 10109 10341 10409
+ 10376 1
+ 2854 10162
= 10411 10412
+ 4208 5
+ 10414 1
= 10415 10130
all 10416
spec 23 2827 1221
spec 10417 8804 10418
spec 10413 51 10419
subst 10399 10405 10400 10410 10420
subst 10399 10400 10380 10404 10421
refl 10395
law 10423
subst 10398 10394 10380 10422 10424
+ 10377 1
+ 10117 10411
= 10426 10427
+ 10385 5
+ 10429 1
= 10430 10386
all 10431
spec 23 10101 1221
spec 10432 10102 10433
spec 10428 51 10434
subst 10379 10395 10381 10425 10435
subst 10379 10381 10104 10393 10436
s 10103
= 1 10378
+ 10103 0
s 10440
+ 10377 0
s 10442
= 10443 198
add0 10103
law 10445
refl 10441
law 10447
subst 10444 10440 10103 10446 10448
addS 10103 0
law 10450
subst 10379 10441 10438 10449 10451
refl 10375
law 10453
subst 10439 10375 10438 10452 10454
= 10097 198
= 10096 1
* 1 8804
+ 10458 5
+ 1 10459
* 17 10460
* 5 8782
+ 10462 17
+ 5 10463
* 117 10464
= 10465 1
* 17 10459
+ 70 10467
* 117 10463
+ 153 10469
= 10470 1
+ 2827 10467
+ 2854 10469
= 10473 2856
= 10469 1
* 17 10458
+ 10476 69
* 117 10462
+ 10478 409
= 10479 1
+ 10101 69
+ 10117 409
= 10482 10126
refl 10481
law 10484
subst 10483 69 8804 10363 10485
+ 1 409
= 10479 10487
= 10478 1
* 17 8804
* 1 10490
* 5 9466
= 10492 59
= 9466 1
* 8804 17
spec 10233 17 10234
* 69 17
= 9472 2867
refl 10497
law 10499
subst 10498 69 8804 10363 10500
= 1 9472
* 409 1
* 117 70
= 10503 10504
spec 9032 5 9033
spec 10505 17 10506
subst 10502 10497 10490 10507 10500
subst 10494 10497 10495 10501 10508
subst 10494 10495 10100 10496 10509
refl 10491
law 10511
subst 10493 10490 10100 10510 10512
* 2827 8804
spec 10214 8804 10215
* 70 8804
* 153 8782
= 10517 8783
refl 10516
law 10519
subst 10518 70 2827 2870 10520
= 1 10517
spec 10197 8804 10224
subst 10522 10516 10476 10523 10520
subst 10489 10516 10514 10521 10524
subst 10489 10514 10491 10515 10525
subst 10489 10491 10101 10513 10526
refl 10477
law 10528
subst 10488 10476 10101 10527 10529
subst 10480 10481 10115 10486 10530
+ 10462 1
* 117 10532
+ 10478 314
= 10533 10534
spec 8999 10458 9000
spec 10535 5 10536
subst 10475 10477 10115 10531 10537
refl 10472
law 10539
subst 10474 10467 10115 10538 10540
+ 1 10469
= 10470 10542
refl 10468
law 10544
subst 10543 70 2827 2870 10545
subst 10471 10472 10121 10541 10546
spec 8999 1 9000
spec 8200 10459 10548
subst 10466 10468 10121 10547 10549
subst 10466 10121 10103 10136 10550
= 10096 314
= 10095 1
+ 10459 1
+ 10463 5
= 10555 1
+ 10458 13
+ 10462 8
+ 5 10532
= 10558 10559
* 17 8806
+ 10561 8
+ 10561 1
+ 5 10563
= 10562 10564
all 10565
spec 34 10458 1221
spec 10566 1 10567
spec 10560 5 10568
+ 10458 8
+ 10462 18
= 10571 10532
refl 10570
law 10573
subst 10572 8 13 8378 10574
+ 10463 1
+ 10462 25
= 10576 10577
+ 10561 5
+ 10579 1
= 10580 10562
all 10581
spec 23 10458 1221
spec 10582 5 10583
spec 10578 1 10584
subst 10556 10570 10557 10575 10585
subst 10556 10557 10460 10569 10586
= 10095 13
= 10094 1
* 5 10110
* 17 4204
= 10591 1
+ 5 10458
spec 2790 10458 2791
* 5 2827
+ 2978 10595
* 17 2854
+ 8187 10597
= 10598 1
+ 5 10595
+ 17 10597
= 10601 25
= 10597 1
* 64 17
spec 9102 17 9103
* 59 17
* 69 117
= 10607 2867
refl 10606
law 10609
subst 10608 59 64 10190 10610
= 1 10607
spec 84 17 10200
subst 10612 10606 10595 10613 10610
subst 10603 10606 10604 10611 10614
subst 10603 10604 10458 10605 10615
refl 10600
law 10617
subst 10602 10595 10458 10616 10618
+ 1 10597
= 10598 10620
refl 10596
law 10622
subst 10621 2978 5 8210 10623
subst 10599 10600 10593 10619 10624
spec 8217 2827 8218
subst 10592 10596 10593 10625 10626
subst 10592 10593 10459 10594 10627
= 10094 70
refl 464
law 10630
subst 10629 463 10110 10333 10631
subst 10589 10590 10459 10628 10632
refl 465
law 10634
subst 10588 464 10459 10633 10635
subst 10553 10554 10460 10587 10636
refl 466
law 10638
subst 10552 465 10460 10637 10639
subst 10457 10461 10103 10551 10640
refl 467
law 10642
subst 10456 466 10103 10641 10643
subst 10098 10438 10375 10455 10644
subst 10098 10375 10104 10437 10645
subst 10098 10104 469 10374 10646
gen 10647
gen 10648
gen 10649
mp 473 10093 10650
intro 10651
* 4818 5
* 5449 1
s 10654
= 10653 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
= 58 425
imp 10663 89
all 10664
spec 6232 198 1221
spec 296 1 1221
mp 296 10666 10667
imp 696 191
imp 6084 10669
spec 9750 17 9751
spec 10670 117 10671
+ 198 5
= 10673 17
spec 482 5 1221
+ 6 17
= 10676 1
+ 51 13
+ 173 5
= 1 10679
= 10679 1
+ 2767 5
= 10682 1
+ 51 18
= 10684 292
refl 9607
law 10686
subst 10685 8 13 8378 10687
+ 2767 1
= 10689 2708
spec 10145 5 10146
spec 10690 1 10691
subst 10683 9607 10678 10688 10692
= 10679 13
refl 7
law 10695
subst 10694 6 2765 2811 10696
subst 10681 10143 10678 10693 10697
subst 10680 7 10678 10698 10696
+ 292 5
spec 10145 1 10146
spec 10144 5 10701
= 10676 42
= 6 1
spec 15 1 1221
spec 14 51 10705
= 1 2789
= 2789 1
+ 1 0
s 10709
= 2797 198
add0 1
law 10712
refl 10710
law 10714
subst 10711 10709 1 10713 10715
addS 1 0
law 10717
subst 10708 10710 198 10716 10718
refl 4214
law 10720
subst 10707 4214 198 10719 10721
subst 10704 4214 292 10706 10722
refl 10673
law 10724
subst 10703 198 292 10723 10725
subst 10677 10700 10678 10702 10726
subst 10677 10678 7 10699 10727
subst 10677 7 17 1221 10728
mp 10674 10675 10729
intro 10730
mp 484 10672 10731
mp 1513 10732 1221
mp 1768 10668 10733
* 6386 5
s 10016
= 10735 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
* 4818 1
* 4817 4817
* 4817 10745
s 10746
= 10744 10747
imp 10748 89
all 10749
= 292 4817
imp 10751 89
all 10752
imp 10753 89
spec 407 441 1221
spec 3498 425 3499
mp 3488 10756 3501
mp 6279 10757 1221
mp 10754 10755 10758
* 624 751
s 10760
* 10761 5
s 10001
= 10762 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
* 622 6385
* 4127 10771
+ 10772 5
* 6386 10773
= 10774 10736
imp 10775 89
all 10776
imp 10777 89
* 359 4817
* 1469 10779
+ 10780 1
spec 10768 10781 1221
* 4818 10781
* 5449 10780
s 10784
= 10783 10785
spec 10776 10780 1221
= 10774 1
* 4818 10780
+ 10789 10744
* 6386 10772
+ 10791 10735
= 10792 1
+ 10789 10747
* 6385 6385
* 6385 10795
s 10796
+ 10791 10797
= 10798 1
* 574 10780
s 10800
+ 10789 10801
* 5387 10772
s 10803
+ 10791 10804
= 10805 1
+ 4818 574
* 10807 10780
s 10808
+ 6386 5387
* 10810 10772
s 10811
* 1 10772
s 10813
= 10812 10814
= 1 5478
= 5478 1
+ 359 173
* 10818 573
s 10819
+ 622 359
* 10821 580
s 10822
= 10823 1
+ 4817 574
s 10825
= 1 10810
+ 6386 1
+ 6385 1
s 10829
= 10828 10830
spec 11 4817 1221
spec 10831 574 10832
refl 10807
law 10834
subst 10827 10807 10826 10833 10835
= 10823 198
* 10821 1
+ 632 364
= 10838 10839
+ 624 5
* 10841 1
+ 3265 59
= 10842 10843
all 10844
spec 80 359 1221
spec 10845 173 10846
spec 10840 573 10847
refl 10820
law 10849
subst 10837 10819 10825 10848 10850
subst 10824 10826 10807 10836 10851
* 1 580
s 10853
= 5478 10854
+ 359 17
s 10856
= 1 10821
addS 359 17
law 10859
refl 10818
law 10861
subst 10858 10818 10857 10860 10862
= 624 198
+ 622 117
= 1 10865
refl 10856
law 10867
subst 10866 10856 132 1221 10868
refl 622
law 10870
subst 10864 132 10856 10869 10871
subst 8349 10857 10818 10863 10872
refl 5449
law 10874
subst 10855 622 10818 10873 10875
subst 10817 10820 10807 10852 10876
subst 10816 5449 10807 10877 10875
refl 10809
law 10879
subst 10815 10807 5449 10878 10880
+ 10789 10800
s 10882
+ 10791 10803
s 10884
= 10885 198
= 1 10811
* 10810 1
* 6386 1
* 5387 1
+ 10889 10890
= 10888 10891
+ 10761 5
* 10893 1
* 10761 1
+ 10895 59
= 10894 10896
all 10897
spec 80 4818 1221
spec 10898 574 10899
spec 10892 10780 10900
refl 10808
law 10902
subst 10887 10808 10882 10901 10903
refl 10883
law 10905
subst 10886 10882 10808 10904 10906
addS 10789 10800
law 10908
subst 10806 10883 10809 10907 10909
subst 10806 10809 10785 10881 10910
+ 10791 198
= 10798 10912
= 1 10803
= 10803 1
* 173 1469
* 573 10779
* 10916 10917
* 580 10771
* 1 10919
= 10920 10796
* 359 4127
= 1 10922
= 10922 1
* 359 257
* 622 1836
= 10926 632
refl 10925
law 10928
subst 10927 257 573 1221 10929
+ 10462 2854
+ 8804 10931
+ 5 10932
= 1 10926
= 10926 1
+ 5 8804
* 2705 10936
* 2912 8787
= 10938 1
+ 10936 10931
+ 8787 1
+ 17 10162
= 10941 10942
spec 2733 8804 2734
spec 10943 10931 10944
* 51 10936
* 117 10936
+ 10946 10947
* 51 8787
* 132 8787
+ 10949 10950
= 10951 1
+ 10936 10947
+ 8787 10950
= 10954 10941
= 10950 1
+ 2854 10462
spec 4211 10462 4212
* 117 8804
+ 153 10959
* 132 8782
+ 151 10961
= 10962 1
+ 2854 10959
+ 4208 10961
= 10965 4209
= 10961 1
* 5 409
* 17 8776
= 10969 70
refl 10968
law 10971
subst 10970 409 8782 9172 10972
* 2854 17
* 4208 1
* 17 2284
= 10975 10976
spec 10198 117 10199
spec 10977 17 10978
* 153 17
* 151 117
= 10981 2867
refl 10980
law 10983
subst 10982 153 2854 4218 10984
= 1 10981
* 151 1
* 132 70
= 10987 10988
spec 9482 5 9483
spec 10989 17 10990
subst 10986 10980 10959 10991 10984
subst 10967 10980 10974 10985 10992
subst 10967 10974 10968 10979 10993
subst 10967 10968 10462 10973 10994
refl 10964
law 10996
subst 10966 10959 10462 10995 10997
+ 1 10961
= 10962 10999
refl 10960
law 11001
subst 11000 153 2854 4218 11002
subst 10963 10964 10957 10998 11003
* 132 25
+ 151 2284
= 11005 11006
* 425 8
+ 2850 2327
= 11008 11009
all 11010
spec 74 117 1221
spec 11011 5 11012
spec 11007 8804 11013
subst 10956 10960 10957 11004 11014
subst 10956 10957 10931 10958 11015
refl 10953
law 11017
subst 10955 10947 10931 11016 11018
+ 1 10950
= 10951 11020
= 10949 1
* 51 8804
+ 223 11023
+ 1895 9552
= 11025 1
+ 5 11023
+ 17 9552
= 11028 25
spec 56 8804 1221
refl 11027
law 11031
subst 11029 11023 8804 11030 11032
+ 1 9552
= 11025 11034
refl 11024
law 11036
subst 11035 223 5 1871 11037
subst 11026 11027 10936 11033 11038
spec 9572 8804 9578
subst 11022 11024 10936 11039 11040
refl 10948
law 11042
subst 11021 10946 10936 11041 11043
subst 10952 10953 10940 11019 11044
spec 4375 10936 4376
subst 10939 10948 10940 11045 11046
subst 10939 10940 10933 10945 11047
* 2705 257
* 2912 1836
= 11050 4373
= 1836 1
* 2767 5
* 2705 17
= 11054 1
+ 223 69
+ 1895 409
= 11057 1
+ 5 69
+ 17 409
= 11060 25
refl 11059
law 11062
subst 11061 69 8804 10363 11063
= 11057 10487
refl 11056
law 11066
subst 11065 223 5 1871 11067
subst 11058 11059 10936 11064 11068
= 9652 9655
spec 2903 17 2904
spec 11070 5 11071
subst 11055 11056 10936 11069 11072
= 1836 2827
= 359 1
spec 5899 51 5900
= 1 2717
= 2717 1
= 4384 198
refl 2798
law 11080
subst 11079 2519 17 2521 11081
addS 17 0
law 11083
subst 11078 2798 173 11082 11084
refl 2793
law 11086
subst 11077 2793 173 11085 11087
subst 11075 2793 2767 11076 11088
refl 257
law 11090
subst 11074 173 2767 11089 11091
subst 11052 11053 10936 11073 11092
refl 11049
law 11094
subst 11051 257 10936 11093 11095
* 1 1836
= 10926 11097
subst 11098 359 2705 4399 10929
subst 10935 11049 10937 11096 11099
subst 10935 10937 10933 11048 11100
subst 10934 10925 10933 11101 10929
* 2767 4352
+ 17 4208
* 2705 11104
= 11105 1
+ 8804 10462
+ 4352 11107
+ 8782 10561
+ 11104 11109
= 11110 1
+ 2854 11107
+ 5 11112
+ 4208 11109
+ 17 11114
= 11115 25
= 11114 1
+ 8804 10957
+ 4208 10561
+ 8782 11119
= 11120 10162
refl 11118
law 11122
subst 11121 10957 10931 10958 11123
+ 4208 10162
+ 8782 4209
= 11125 11126
+ 8913 8
+ 8913 1
+ 5 11129
= 11128 11130
all 11131
spec 34 2854 1221
spec 11132 8804 11133
spec 11127 10462 11134
subst 11117 11118 10932 11124 11135
refl 11113
law 11137
subst 11116 11112 10932 11136 11138
+ 11104 1
+ 17 4209
= 11140 11141
spec 2733 2854 2734
spec 11142 11107 11143
subst 11111 11113 10933 11139 11144
* 51 4352
* 17 4352
+ 11146 11147
* 51 11104
* 117 11104
+ 11149 11150
= 11151 1
+ 4352 11147
+ 11104 11150
= 11154 11140
= 11150 1
+ 69 10597
* 117 4208
+ 409 11158
= 11159 1
+ 8804 10597
+ 8782 11158
= 11162 10162
= 11158 1
* 8804 117
spec 10233 117 10234
* 409 132
= 11167 2828
refl 10607
law 11169
subst 11168 69 8804 10363 11170
= 1 11167
spec 10505 117 10506
subst 11172 10607 10597 11173 11170
subst 11164 10607 11165 11171 11174
subst 11164 11165 10462 11166 11175
refl 11161
law 11177
subst 11163 10597 10462 11176 11178
+ 1 11158
= 11159 11180
refl 11157
law 11182
subst 11181 69 8804 10363 11183
subst 11160 11161 11107 11179 11184
* 117 25
+ 409 314
= 11186 11187
spec 8999 5 9000
spec 11188 2854 11189
subst 11156 11157 11107 11185 11190
refl 11153
law 11192
subst 11155 11147 11107 11191 11193
+ 1 11150
= 11151 11195
= 11149 1
+ 223 10269
* 51 4208
+ 1895 11199
= 11200 1
+ 5 10269
+ 17 11199
= 11203 25
spec 56 2854 1221
refl 11202
law 11206
subst 11204 10269 2854 11205 11207
+ 1 11199
= 11200 11209
refl 11198
law 11211
subst 11210 223 5 1871 11212
subst 11201 11202 4352 11208 11213
spec 9572 2854 9578
subst 11197 11198 4352 11214 11215
refl 11148
law 11217
subst 11196 11146 4352 11216 11218
subst 11152 11153 11108 11194 11219
spec 11070 4352 11071
subst 11106 11148 11108 11220 11221
subst 11106 11108 10933 11145 11222
* 2767 1469
* 2705 4127
= 11225 9652
refl 11224
law 11227
subst 11226 1469 4352 4403 11228
* 1 4127
= 10922 11230
refl 10916
law 11232
subst 11231 173 2767 11089 11233
subst 10924 11224 11103 11229 11234
subst 10924 11103 10933 11223 11235
subst 10924 10933 10925 11102 11236
subst 10924 10925 4817 10930 11237
subst 10923 10916 4817 11238 11233
* 6385 1
= 11240 10796
= 1 10919
= 10919 1
* 573 359
* 11244 4817
* 580 622
* 11246 6385
* 1 6385
= 11247 11248
* 580 1
= 11250 10853
spec 66 573 1221
spec 11251 359 11252
refl 11245
law 11254
subst 11249 11244 4817 11253 11255
= 1 11247
* 11246 1
* 580 632
= 11258 11259
* 751 5
* 11261 1
* 751 59
= 11262 11263
all 11264
spec 86 573 1221
spec 11265 359 11266
spec 11260 4817 11267
subst 11257 11245 10917 11268 11255
subst 11243 11245 10745 11256 11269
refl 10917
law 11271
subst 11242 10917 10745 11270 11272
refl 10746
law 11274
subst 11241 10745 10917 11273 11275
subst 10921 4817 10916 11239 11276
* 4127 1
* 5387 11278
* 10922 11250
= 11279 11280
* 5433 59
* 751 1
* 629 11283
= 11282 11284
all 11285
* 3277 59
* 959 70
= 11287 11288
all 11289
all 11290
spec 415 173 1221
spec 11291 573 11292
spec 11286 1469 11293
spec 11281 10779 11294
subst 10915 10918 10746 11277 11295
refl 10800
law 11297
subst 10914 10800 10746 11296 11298
refl 10794
law 11300
subst 10913 10746 10800 11299 11301
subst 10799 10802 10785 10911 11302
+ 10791 1
= 10792 11304
refl 10790
law 11306
subst 11305 10744 10747 1221 11307
subst 10793 10794 10785 11303 11308
+ 10772 1
* 6386 11310
+ 10791 10889
= 11311 11312
* 10761 8
+ 10762 10895
= 11314 11315
all 11316
spec 74 4818 1221
spec 11317 10780 11318
spec 11313 1 11319
subst 10788 10790 10785 11309 11320
mp 10786 10787 11321
intro 11322
mp 10778 10782 11323
intro 11324
mp 10770 1221 11325
intro 11326
gen 11327
mp 10750 10759 11328
intro 11329
dne 11330
mp 10743 1221 11331
intro 11332
gen 11333
mp 10665 10734 11334
intro 11335
dne 11336
mp 10662 1221 11337
intro 11338
gen 11339
mp 439 1221 11340
intro 11341
dne 11342
intro 11343
intro 11344
intro 11345
intro 11346
gen 11347
gen 11348
gen 11349
gen 11350
mp 462 10652 11351
intro 11352
* 8776 69
= 11354 1
* 117 83
* 117 69
* 132 11357
= 11358 1
* 117 9101
* 151 153
= 1 11361
spec 10989 70 10990
refl 411
law 11364
subst 11362 411 11360 11363 11365
= 11358 2284
= 11357 1
* 17 153
= 1 11369
= 11369 1
= 11369 70
refl 9101
law 11373
subst 11372 70 2827 2870 11374
subst 11371 10595 10458 10616 11375
subst 11370 9101 10458 11376 11374
* 17 64
= 10959 1
* 1 69
= 10968 59
refl 11380
law 11382
subst 11381 69 8804 10363 11383
* 2827 5
spec 10214 5 10215
* 70 5
= 10980 2827
refl 11387
law 11389
subst 11388 70 2827 2870 11390
= 1 10980
spec 10197 5 10224
subst 11392 11387 11378 11393 11390
subst 11379 11387 11385 11391 11394
subst 11379 11385 11380 11386 11395
subst 11379 11380 10458 11384 11396
= 11357 314
refl 83
law 11399
subst 11398 59 64 10190 11400
subst 11368 11378 10458 11397 11401
subst 11368 10458 9101 11377 11402
refl 11356
law 11404
subst 11367 83 9101 11403 11405
subst 11359 11360 411 11366 11406
spec 9481 59 9484
subst 11355 11356 411 11407 11408
gen 11409
gen 11410
gen 11411
gen 11412
mp 416 11353 11413
intro 11414
spec 398 1 1221
mp 305 11416 1221
* 17 10099
s 11418
= 986 11419
imp 11420 89
all 11421
imp 11422 89
s 59
* 6 11424
= 11425 402
spec 11421 11424 1221
s 64
* 198 11428
* 1 1
* 1 11430
s 11431
= 11429 11432
subst 1736 5 198 1221 1738
* 6 5
s 11435
* 5065 11436
= 11437 1
+ 11430 11431
+ 11430 11439
+ 11430 11440
+ 1 11441
+ 1 11442
+ 1 11443
+ 51 11444
+ 51 11445
* 198 198
* 198 11447
s 11448
* 6 6
* 6 11450
s 11451
= 1 11452
= 11452 1
+ 11445 51
+ 400 401
+ 400 11456
+ 400 11457
+ 5 11458
+ 5 11459
+ 5 11460
+ 51 11461
+ 11462 51
= 11463 1
+ 11444 51
+ 51 11465
+ 11461 51
+ 51 11467
= 11468 292
= 11467 1
+ 51 11443
+ 1 11471
spec 9608 11443 9610
+ 11443 51
+ 1 11474
+ 11460 51
+ 5 11476
= 11477 8
= 11476 1
+ 51 11442
+ 1 11480
spec 9608 11442 9610
+ 11442 51
+ 1 11483
+ 11459 51
+ 5 11485
= 11486 8
= 11485 1
+ 51 11441
+ 1 11489
spec 9608 11441 9610
+ 11441 51
+ 1 11492
+ 11458 51
+ 5 11494
= 11495 8
= 11494 1
+ 51 11440
+ 11430 11498
+ 400 292
+ 400 1
+ 51 11501
= 11500 11502
+ 10099 8
+ 10099 1
+ 5 11505
= 11504 11506
all 11507
spec 34 11430 1221
spec 11508 51 11509
spec 11503 11440 11510
+ 11440 51
+ 11430 11512
+ 11457 51
+ 400 11514
= 11515 11501
= 11514 1
+ 51 11439
+ 11430 11518
spec 11503 11439 11510
+ 11439 51
+ 11430 11521
+ 11456 51
+ 400 11523
= 11524 11501
= 11523 1
+ 51 11431
+ 11430 11527
spec 11503 11431 11510
+ 11431 51
+ 11430 11530
+ 401 51
+ 400 11532
= 11533 11501
+ 401 1
+ 1 401
= 11535 11536
spec 15 11431 1221
spec 11537 51 11538
refl 11531
law 11540
subst 11534 11530 11527 11539 11541
+ 11456 1
+ 400 11535
= 11543 11544
+ 10099 5
+ 11546 1
= 11547 11504
all 11548
spec 23 11430 1221
spec 11549 11431 11550
spec 11545 51 11551
subst 11526 11531 11528 11542 11552
subst 11526 11528 11518 11529 11553
refl 11522
law 11555
subst 11525 11521 11518 11554 11556
+ 11457 1
+ 400 11543
= 11558 11559
spec 11549 11439 11550
spec 11560 51 11561
subst 11517 11522 11519 11557 11562
subst 11517 11519 11498 11520 11563
refl 11513
law 11565
subst 11516 11512 11498 11564 11566
+ 11458 1
+ 400 11558
= 11568 11569
spec 11549 11440 11550
spec 11570 51 11571
subst 11497 11513 11499 11567 11572
subst 11497 11499 11489 11511 11573
refl 11493
law 11575
subst 11496 11492 11489 11574 11576
+ 11459 1
+ 5 11568
= 11578 11579
spec 22 11441 8134
spec 11580 51 11581
subst 11488 11493 11490 11577 11582
subst 11488 11490 11480 11491 11583
refl 11484
law 11585
subst 11487 11483 11480 11584 11586
+ 11460 1
+ 5 11578
= 11588 11589
spec 22 11442 8134
spec 11590 51 11591
subst 11479 11484 11481 11587 11592
subst 11479 11481 11471 11482 11593
refl 11475
law 11595
subst 11478 11474 11471 11594 11596
+ 11461 1
+ 5 11588
= 11598 11599
spec 22 11443 8134
spec 11600 51 11601
subst 11470 11475 11472 11597 11602
subst 11470 11472 11445 11473 11603
refl 11466
law 11605
subst 11469 11465 11445 11604 11606
+ 11462 1
+ 51 11598
= 11608 11609
spec 10145 11444 10146
spec 11610 51 11611
subst 11464 11466 11446 11607 11612
s 11445
= 1 11463
+ 11445 0
s 11616
+ 11462 0
s 11618
= 11619 198
add0 11445
law 11621
refl 11617
law 11623
subst 11620 11616 11445 11622 11624
addS 11445 0
law 11626
subst 11464 11617 11614 11625 11627
refl 11455
law 11629
subst 11615 11455 11614 11628 11630
= 11452 198
= 11451 1
+ 1 11430
+ 1 11634
+ 51 11635
* 292 11636
+ 5 400
+ 5 11638
+ 51 11639
* 2765 11640
= 11641 1
+ 1 11440
+ 11636 11643
+ 5 11457
+ 11640 11645
= 11646 1
+ 11635 11643
+ 51 11648
+ 11639 11645
+ 51 11650
= 11651 292
= 11650 1
+ 11634 11643
+ 1 11654
+ 11638 11645
+ 5 11656
= 11657 8
= 11656 1
+ 11430 11643
+ 1 11660
+ 400 11645
+ 5 11662
= 11663 8
+ 400 8
+ 5 11501
= 11665 11666
spec 11508 1 11509
spec 11667 11440 11668
refl 11661
law 11670
subst 11664 11660 11442 11669 11671
+ 11638 1
= 11673 11666
spec 22 11430 8134
spec 11674 11643 11675
subst 11659 11661 11443 11672 11676
refl 11655
law 11678
subst 11658 11654 11443 11677 11679
+ 11639 1
+ 5 11673
= 11681 11682
spec 22 11634 8134
spec 11683 11643 11684
subst 11653 11655 11444 11680 11685
refl 11649
law 11687
subst 11652 11648 11444 11686 11688
+ 11640 1
+ 51 11681
= 11690 11691
spec 10145 11635 10146
spec 11692 11643 11693
subst 11647 11649 11445 11689 11694
* 51 11636
* 1 11636
+ 11696 11697
* 51 11640
* 5 11640
+ 11699 11700
= 11701 1
+ 11636 11697
+ 11640 11700
= 11704 11690
= 11700 1
* 1 11635
+ 52 11707
* 5 11639
+ 2978 11709
= 11710 1
+ 1 11707
+ 5 11709
= 11713 8
= 11709 1
* 1 11634
+ 11430 11716
* 5 11638
+ 400 11718
= 11719 11501
* 5 8
+ 400 59
= 11721 11722
spec 73 1 2988
spec 11723 11430 11724
refl 11717
law 11726
subst 11720 11716 11439 11725 11727
spec 11723 11634 11724
subst 11715 11717 11440 11728 11729
refl 11712
law 11731
subst 11714 11707 11440 11730 11732
+ 1 11709
= 11710 11734
refl 11708
law 11736
subst 11735 52 1 2996 11737
subst 11711 11712 11643 11733 11738
spec 3003 11635 3004
subst 11706 11708 11643 11739 11740
refl 11703
law 11742
subst 11705 11697 11643 11741 11743
+ 1 11700
= 11701 11745
= 11699 1
* 51 11635
+ 1800 11748
* 51 11639
+ 1800 11750
= 11751 1
+ 51 11748
+ 51 11750
= 11754 292
= 11750 1
* 51 11634
+ 55 11757
* 51 11638
+ 223 11759
= 11760 1
+ 1 11757
+ 5 11759
= 11763 8
= 11759 1
* 51 11430
+ 55 11766
* 51 400
+ 223 11768
= 11769 1
+ 1 11766
+ 5 11768
= 11772 8
spec 56 11430 1221
refl 11771
law 11775
subst 11773 11766 11430 11774 11776
+ 1 11768
= 11769 11778
refl 11767
law 11780
subst 11779 55 1 2892 11781
subst 11770 11771 11634 11777 11782
spec 9576 1 9577
spec 9575 11430 11784
subst 11765 11767 11634 11783 11785
refl 11762
law 11787
subst 11764 11757 11634 11786 11788
+ 1 11759
= 11760 11790
refl 11758
law 11792
subst 11791 55 1 2892 11793
subst 11761 11762 11635 11789 11794
spec 9575 11634 11784
subst 11756 11758 11635 11795 11796
refl 11753
law 11798
subst 11755 11748 11635 11797 11799
+ 1 11750
= 11751 11801
refl 11749
law 11803
subst 11802 1800 51 1801 11804
subst 11752 11753 11636 11800 11805
spec 10287 11635 10288
subst 11747 11749 11636 11806 11807
refl 11698
law 11809
subst 11746 11696 11636 11808 11810
subst 11702 11703 11644 11744 11811
spec 2903 1 2904
spec 2902 11636 11813
subst 11642 11698 11644 11812 11814
subst 11642 11644 11445 11695 11815
* 292 11447
* 2765 11450
= 11818 2900
= 11450 1
* 292 292
* 2765 2765
= 11822 1
+ 292 11634
spec 10144 11634 10701
* 1 292
+ 10285 11826
* 51 2765
* 5 2765
+ 11828 11829
= 11830 1
+ 292 11826
+ 2765 11829
= 11833 10143
= 11829 1
+ 52 11430
+ 2978 400
+ 1 400
= 11837 11838
refl 11836
law 11840
subst 11839 52 1 2996 11841
spec 3003 1 3004
subst 11835 11836 11634 11842 11843
refl 11832
law 11845
subst 11834 11826 11634 11844 11846
+ 1 11829
= 11830 11848
= 11828 1
+ 1800 223
= 11851 1
+ 51 55
+ 51 223
= 11854 292
refl 11853
law 11856
subst 11855 55 1 2892 11857
+ 1 223
= 11851 11859
refl 10286
law 11861
subst 11860 1800 51 1801 11862
subst 11852 11853 292 11858 11863
spec 10287 1 10288
subst 11850 10286 292 11864 11865
refl 11827
law 11867
subst 11849 10285 292 11866 11868
subst 11831 11832 11824 11847 11869
spec 2902 292 11813
subst 11823 11827 11824 11870 11871
subst 11823 11824 11636 11825 11872
* 292 198
* 2765 6
= 11875 2900
refl 11874
law 11877
subst 11876 198 292 10723 11878
* 1 6
= 11450 11880
refl 11447
law 11882
subst 11881 198 292 10723 11883
subst 11820 11874 11821 11879 11884
subst 11820 11821 11636 11873 11885
refl 11817
law 11887
subst 11819 11447 11636 11886 11888
* 1 11450
= 11451 11890
refl 11448
law 11892
subst 11891 198 292 10723 11893
subst 11633 11817 11637 11889 11894
subst 11633 11637 11445 11816 11895
refl 11449
law 11897
subst 11632 11448 11445 11896 11898
subst 11454 11614 11455 11631 11899
subst 11454 11455 11446 11613 11900
subst 11453 11449 11446 11901 11898
+ 51 292
+ 51 11634
* 11903 11904
+ 51 2765
+ 51 11638
* 11906 11907
= 11908 1
+ 1 11643
+ 51 11910
+ 11904 11911
+ 5 11645
+ 51 11913
+ 11907 11914
= 11915 1
+ 11634 11911
+ 51 11917
+ 11638 11914
+ 51 11919
= 11920 292
= 11919 1
+ 11430 11911
+ 1 11923
+ 400 11914
+ 5 11925
= 11926 8
= 11925 1
+ 11430 11910
+ 51 11929
+ 400 11913
+ 51 11931
= 11932 292
= 11931 1
spec 11667 11643 11668
subst 11934 11661 11443 11672 11935
refl 11930
law 11937
subst 11933 11929 11443 11936 11938
spec 11503 11910 11510
subst 11928 11930 11471 11939 11940
refl 11924
law 11942
subst 11927 11923 11471 11941 11943
spec 11674 11911 11675
subst 11922 11924 11472 11944 11945
subst 11922 11472 11445 11473 11946
refl 11918
law 11948
subst 11921 11917 11445 11947 11949
+ 11907 1
+ 51 11673
= 11951 11952
spec 10145 11634 10146
spec 11953 11911 11954
subst 11916 11918 11446 11950 11955
* 51 11904
* 292 11904
+ 11957 11958
* 51 11907
* 2765 11907
+ 11960 11961
= 11962 1
+ 11904 11958
+ 11907 11961
= 11965 11951
= 11961 1
+ 1 11439
+ 11904 11968
+ 5 11456
+ 11907 11970
= 11971 1
+ 11634 11968
+ 51 11973
+ 11638 11970
+ 51 11975
= 11976 292
= 11975 1
+ 11430 11968
+ 1 11979
+ 400 11970
+ 5 11981
= 11982 8
spec 11667 11439 11668
refl 11980
law 11985
subst 11983 11979 11643 11984 11986
spec 11674 11968 11675
subst 11978 11980 11910 11987 11988
refl 11974
law 11990
subst 11977 11973 11910 11989 11991
spec 11953 11968 11954
subst 11972 11974 11911 11992 11993
* 1 11904
+ 11957 11995
* 5 11907
+ 11960 11997
= 11998 1
+ 11904 11995
+ 11907 11997
= 12001 11951
= 11997 1
+ 52 11716
+ 2978 11718
= 12005 1
+ 1 11716
+ 5 11718
= 12008 8
refl 12007
law 12010
subst 12009 11716 11439 11725 12011
+ 1 11718
= 12005 12013
refl 12004
law 12015
subst 12014 52 1 2996 12016
subst 12006 12007 11968 12012 12017
spec 3003 11634 3004
subst 12003 12004 11968 12018 12019
refl 12000
law 12021
subst 12002 11995 11968 12020 12022
+ 1 11997
= 11998 12024
= 11960 1
+ 1800 11757
+ 1800 11759
= 12028 1
+ 51 11757
+ 51 11759
= 12031 292
refl 12030
law 12033
subst 12032 11757 11634 11786 12034
= 12028 11790
refl 12027
law 12037
subst 12036 1800 51 1801 12038
subst 12029 12030 11904 12035 12039
spec 10287 11634 10288
subst 12026 12027 11904 12040 12041
refl 11996
law 12043
subst 12025 11957 11904 12042 12044
subst 11999 12000 11969 12023 12045
spec 2902 11904 11813
subst 11967 11996 11969 12046 12047
subst 11967 11969 11911 11994 12048
refl 11964
law 12050
subst 11966 11958 11911 12049 12051
+ 1 11961
= 11962 12053
refl 11959
law 12055
subst 12054 11957 11904 12042 12056
subst 11963 11964 11912 12052 12057
* 11906 1
+ 55 2900
= 12059 12060
spec 2903 292 2904
spec 12061 11904 12062
subst 11909 11959 11912 12058 12063
subst 11909 11912 11446 11956 12064
* 198 1
s 12066
* 11903 12067
* 11906 11436
= 12069 12059
= 11436 1
+ 11634 51
+ 11638 51
= 12073 1
+ 51 11430
+ 1 12075
spec 9608 11430 9610
+ 11430 51
+ 1 12078
+ 400 51
+ 5 12080
= 12081 8
= 11501 11838
spec 15 11430 1221
spec 12083 51 12084
refl 12079
law 12086
subst 12082 12078 12075 12085 12087
spec 11674 51 11675
subst 12074 12079 12076 12088 12089
subst 12074 12076 11904 12077 12090
s 11634
= 1 12073
+ 11634 0
s 12094
+ 11638 0
s 12096
= 12097 198
add0 11634
law 12099
refl 12095
law 12101
subst 12098 12094 11634 12100 12102
addS 11634 0
law 12104
subst 12074 12095 12092 12103 12105
refl 12072
law 12107
subst 12093 12072 12092 12106 12108
= 11436 198
= 11435 1
* 292 1
* 2765 5
= 12113 1
+ 55 11430
+ 223 400
= 12116 11838
refl 12115
law 12118
subst 12117 55 1 2892 12119
spec 2902 1 11813
subst 12114 12115 11634 12120 12121
= 11435 64
refl 12066
law 12124
subst 12123 198 292 10723 12125
subst 12111 12112 11634 12122 12126
refl 12067
law 12128
subst 12110 12066 11634 12127 12129
subst 12071 12092 12072 12109 12130
subst 12071 12072 11904 12091 12131
refl 12068
law 12133
subst 12070 12067 11904 12132 12134
* 1 11436
= 11437 12136
s 198
= 5065 1
+ 292 51
+ 2765 51
= 12141 1
+ 51 4214
+ 51 2789
= 12144 292
refl 12143
law 12146
subst 12145 4214 292 10706 12147
spec 10144 51 10701
subst 12142 12143 11903 12148 12149
s 292
= 1 12141
+ 292 0
s 12153
+ 2765 0
s 12155
= 12156 198
add0 292
law 12158
refl 12154
law 12160
subst 12157 12153 292 12159 12161
addS 292 0
law 12163
subst 12142 12154 12151 12162 12164
refl 12140
law 12166
subst 12152 12140 12151 12165 12167
= 5065 198
refl 12138
law 12170
subst 12169 198 292 10723 12171
subst 12139 12151 12140 12168 12172
subst 12139 12140 11903 12150 12173
* 12138 12067
refl 12175
law 12176
subst 12137 12138 11903 12174 12177
subst 11438 12068 11905 12135 12178
subst 11438 11905 11446 12065 12179
subst 11438 11446 11449 11902 12180
subst 11433 198 5 11434 12181
mp 11426 11427 12182
intro 12183
mp 11423 1221 12184
intro 12185
gen 12186
mp 201 11417 12187
intro 12188
dne 12189
intro 12190
gen 12191
mp 408 11415 12192
intro 12193
spec 203 1 1221
mp 305 2191 1221
mp 2187 12196 2197
intro 12197
mp 197 12195 12198
intro 12199
gen 12200
mp 399 12194 12201
intro 12202
imp 386 89
all 12204
= 6779 17
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 677 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
* 198 5
spec 376 12216 1221
spec 12215 17 12217
imp 685 89
all 12219
imp 12220 89
spec 12219 1 1221
imp 6786 685
* 442 1
+ 12224 5
= 12225 573
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 4546 12230
imp 12231 89
imp 12232 4555
all 12233
= 379 580
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 247 12239
imp 12240 89
= 580 249
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 247 12246
imp 12247 89
imp 12241 12248
all 12249
all 12250
spec 390 117 1221
spec 12251 17 12252
spec 12234 5 12253
spec 12223 1 12254
mp 386 12255 1221
mp 256 12222 12256
intro 12257
mp 12221 1221 12258
intro 12259
gen 12260
mp 12205 12218 12261
intro 12262
dne 12263
gen 12264
gen 12265
gen 12266
mp 397 12203 12267
intro 12268
mp 385 1221 6925
intro 12270
dne 12271
mp 247 1221 12272
mp 383 1221 1221
intro 12274
intro 12275
mp 385 1221 12276
intro 12277
dne 12278
spec 525 1 1221
= 425 1
= 1 6938
subst 12282 379 132 1221 6949
subst 12281 379 249 6950 12283
mp 250 12280 12284
intro 12285
mp 527 1221 12286
intro 12287
gen 12288
mp 382 12279 12289
intro 12290
dne 12291
mp 253 12273 12292
intro 12293
intro 12294
gen 12295
gen 12296
gen 12297
gen 12298
mp 391 12269 12299
intro 12300
= 365 173
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 363 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 375 12311
all 12312
= 7 173
imp 12314 89
all 12315
imp 12316 89
+ 986 5
= 12318 0
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
ind 375
+ 58 0
= 12330 0
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 296 12335
imp 12336 89
spec 12326 0 1221
mp 296 1221 10667
* 198 0
+ 12340 0
= 12341 0
spec 12332 0 1221
* 6 0
+ 12344 0
= 12345 1
mul0 198
law 12347
add0 12340
law 12349
subst 12346 12340 0 12348 12350
mp 12342 12343 12351
intro 12352
mp 12334 12339 12353
intro 12354
mp 12337 12338 12355
intro 12356
mp 12328 12329 12357
+ 632 5
= 12359 359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 9772 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
mp 369 1221 1221
intro 12370
intro 12371
mp 371 1221 12372
intro 12373
dne 12374
+ 3265 5
= 12376 622
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 9863 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
= 6 359
imp 12387 89
= 4757 622
imp 12389 89
all 12390
imp 12391 89
+ 632 173
= 12393 359
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12392 12398
imp 12399 89
spec 12384 6 1221
imp 2788 89
= 4762 5
imp 12403 89
all 12404
imp 12405 89
imp 12402 12406
imp 1756 12407
spec 215 6 1221
spec 12408 359 12409
mp 6100 12410 1221
mp 12388 12411 1221
mp 12392 1221 12412
+ 364 6
= 12414 173
spec 12395 1 1221
+ 629 173
= 12417 1
s 365
s 6971
= 12420 198
refl 12419
law 12422
subst 12421 365 17 1221 12423
addS 364 5
law 12425
subst 12418 12419 173 12424 12426
mp 12415 12416 12427
intro 12428
mp 12397 12413 12429
intro 12430
mp 12400 12401 12431
intro 12432
mp 12386 1221 12433
intro 12434
+ 632 0
= 12436 359
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 3492 12441
imp 12442 89
spec 12384 0 1221
spec 296 117 1221
mp 3492 1221 12445
* 359 198
+ 12447 0
= 12448 173
spec 12438 198 1221
+ 7406 0
= 12451 1
+ 364 359
= 7252 1
+ 64 1
+ 64 173
= 12455 12456
= 1 622
= 1 173
refl 6
law 12460
subst 12459 6 359 1221 12461
refl 359
law 12463
subst 12458 359 6 12462 12464
+ 58 6
refl 12466
law 12467
subst 12457 6 359 12465 12468
subst 12454 12414 173 12427 12469
mulS 359 1
law 12471
add0 12447
law 12473
subst 12452 12447 12453 12472 12474
subst 12452 12453 173 12470 12475
mp 12449 12450 12476
intro 12477
mp 12440 12446 12478
intro 12479
mp 12443 12444 12480
intro 12481
mp 12386 1221 12482
intro 12483
mp 12388 12435 12484
intro 12485
dne 12486
mp 12386 1221 12487
intro 12488
gen 12489
mp 368 12375 12490
intro 12491
dne 12492
intro 12493
mp 371 1221 7143
intro 12495
dne 12496
mp 363 12494 12497
mp 12369 1221 12498
intro 12499
gen 12500
mp 374 1221 12501
intro 12502
dne 12503
intro 12504
gen 12505
mp 12313 12358 12506
gen 12507
mp 377 12301 12508
intro 12509
= 8 359
imp 12511 89
all 12512
imp 12513 89
imp 12514 344
imp 305 12515
all 12516
imp 12517 348
imp 12518 89
imp 12519 89
imp 305 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 356 12525
all 12526
= 8 0
imp 12528 89
all 12529
imp 12530 89
imp 12531 344
imp 305 12532
all 12533
imp 12534 205
imp 12535 89
imp 12536 89
imp 305 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
ind 356
= 59 173
imp 12544 89
all 12545
imp 12546 89
imp 12531 12547
imp 305 12548
all 12549
imp 107 89
imp 12550 12551
imp 12552 89
imp 12553 89
imp 296 12554
imp 12555 89
spec 12540 198 1221
= 292 0
imp 12558 89
all 12559
imp 12560 89
spec 186 0 1221
spec 1608 1 1609
spec 1607 0 12563
mp 305 12564 1221
mp 12531 12565 1221
mp 12561 12562 12566
intro 12567
dne 12568
intro 12569
intro 12570
gen 12571
mp 12550 1221 12572
mp 107 12573 6761
intro 12574
mp 12553 12339 12575
intro 12576
mp 12556 12557 12577
intro 12578
mp 12542 12543 12579
= 8 622
imp 12581 89
all 12582
imp 12583 89
imp 12584 344
imp 305 12585
all 12586
imp 696 89
imp 12587 12588
imp 12589 89
imp 12590 89
imp 305 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
* 5 173
= 292 12597
imp 12598 89
all 12599
imp 12600 89
* 17 359
= 59 12602
imp 12603 89
all 12604
imp 12605 89
imp 12514 12606
imp 305 12607
all 12608
= 118 12597
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 12609 12614
imp 12615 89
imp 12616 89
imp 12601 12617
imp 12618 89
spec 12594 11880 1221
= 292 173
imp 12621 89
all 12622
imp 12623 89
spec 312 1 1221
spec 311 6 12625
mp 305 12626 1221
spec 296 5 1221
mp 12624 12627 12628
mp 12601 1221 12629
imp 12459 89
= 70 117
imp 12632 89
all 12633
imp 12634 89
= 70 153
imp 12636 89
all 12637
imp 12638 89
imp 12635 12639
spec 325 1 1221
spec 324 5 12641
spec 12640 173 12642
imp 424 477
imp 305 12644
spec 12645 1 1221
mp 305 12646 1221
spec 327 17 9982
spec 214 173 7497
mp 12514 12649 1221
mp 12631 12650 1221
mp 363 12648 12651
mp 340 12647 12652
mp 344 12643 12653
mp 12606 1221 12654
intro 12655
= 64 12597
spec 12604 5 1221
= 2827 12602
subst 1214 1 173 1221 2196
* 1 359
= 364 12661
spec 66 173 1221
spec 12662 5 12663
subst 12659 173 1 12660 12664
mp 12657 12658 12665
intro 12666
mp 12606 1221 12667
intro 12668
mp 12631 12656 12669
intro 12670
dne 12671
intro 12672
intro 12673
gen 12674
mp 12609 1221 12675
= 8 12597
imp 12677 89
all 12678
imp 12679 89
spec 3402 1 3403
spec 7658 11880 12681
mp 126 12682 1221
spec 335 1 1221
spec 334 6 12684
mp 12624 12685 12628
mp 12680 12683 12686
mp 12613 12676 12687
intro 12688
mp 12616 12630 12689
intro 12690
mp 12619 12620 12691
intro 12692
intro 12693
mp 126 1221 1221
intro 12695
intro 12696
mp 349 1221 12697
intro 12698
dne 12699
mp 126 12694 12700
intro 12701
mp 347 1221 1221
intro 12703
intro 12704
mp 349 1221 12705
intro 12706
dne 12707
mp 347 12702 12708
intro 12709
mp 350 1221 1221
intro 12711
intro 12712
mp 352 1221 12713
intro 12714
dne 12715
mp 350 12710 12716
intro 12717
mp 352 1221 6062
intro 12719
dne 12720
mp 305 12718 12721
intro 12722
mp 353 12723 1221
mp 12596 1221 12724
intro 12725
gen 12726
mp 355 1221 12727
intro 12728
dne 12729
intro 12730
gen 12731
mp 12527 12580 12732
gen 12733
mp 358 12510 12734
intro 12735
+ 8187 1
= 12737 69
imp 12738 89
all 12739
imp 12740 89
= 25 8187
imp 12742 89
all 12743
imp 12744 89
= 118 8986
imp 12746 89
all 12747
imp 12748 89
+ 8986 1
= 12750 5
imp 12751 89
all 12752
imp 12753 89
imp 12754 126
imp 12749 12755
spec 7659 2978 7660
spec 12756 59 12757
= 5 2978
spec 7504 2978 7505
= 1 8187
refl 2978
law 12762
subst 12761 2978 5 8210 12763
mp 12759 12760 12764
mp 12745 12758 12765
= 12750 153
imp 12767 89
all 12768
imp 12769 89
imp 305 12770
imp 9794 12771
= 152 3406
imp 12773 89
all 12774
imp 12775 89
imp 113 12776
imp 7709 12777
all 12778
= 1514 117
imp 12780 89
all 12781
imp 12782 89
* 425 17
+ 12784 1
= 12785 153
imp 12786 89
all 12787
imp 12788 89
imp 113 12789
imp 12783 12790
all 12791
all 12792
spec 162 5 1221
spec 12793 5 12794
spec 12779 51 12795
spec 12772 1 12796
mp 1875 12797 1933
mp 305 12798 1221
mp 12741 12766 12799
intro 12800
gen 12801
gen 12802
mp 336 12736 12803
intro 12804
+ 2793 1
= 12806 2789
imp 12807 89
all 12808
imp 12809 89
= 2937 18
imp 12811 89
all 12812
imp 12813 89
imp 12814 7656
all 12815
spec 171 5 1221
spec 12816 1 12817
spec 169 51 12818
= 174 2789
imp 12820 89
all 12821
imp 12822 89
= 12806 173
imp 12824 89
all 12825
imp 12826 89
+ 2717 1
= 12828 359
imp 12829 89
all 12830
imp 12831 89
= 12828 5
imp 12833 89
all 12834
imp 12835 89
imp 1756 12836
imp 12832 12837
+ 2719 1
= 12839 17
imp 12840 89
all 12841
imp 12842 89
= 12839 5
imp 12844 89
all 12845
imp 12846 89
imp 113 12847
imp 12843 12848
all 12849
spec 130 2789 1221
spec 12850 6 12851
spec 12838 4214 12852
= 2789 6
imp 2795 12836
spec 115 2789 1221
spec 12855 6 12856
subst 12459 6 2765 2811 12461
subst 2795 2765 6 12858 2792
mp 12854 12857 12859
mp 12827 12853 12860
= 7 2789
imp 12862 89
all 12863
imp 12864 89
= 726 173
imp 12866 89
all 12867
imp 12868 89
imp 191 1756
imp 12869 12870
spec 1863 198 1864
spec 12871 4214 12872
mp 178 12873 1221
= 198 4214
imp 10704 191
spec 115 198 1221
spec 12876 4214 12877
subst 10707 4214 292 10706 10721
subst 10704 292 4214 12879 10723
mp 12875 12878 12880
mp 12865 12874 12881
mp 12823 12861 12882
mp 12810 12819 12883
intro 12884
gen 12885
gen 12886
mp 329 12805 12887
intro 12888
= 2284 409
imp 12890 89
all 12891
imp 12892 89
* 117 64
= 12894 69
spec 12891 64 1221
* 132 8804
= 12897 1
* 314 5
* 3406 17
= 12900 2827
refl 12899
law 12902
subst 12901 314 17 1221 12903
= 1 12900
spec 9482 1 9483
spec 9031 5 12906
subst 12905 12899 12894 12907 12903
subst 12898 12899 69 12904 12908
mp 12895 12896 12909
intro 12910
mp 12893 1221 12911
intro 12912
gen 12913
mp 317 1221 12914
intro 12915
dne 12916
intro 12917
gen 12918
gen 12919
gen 12920
mp 326 12889 12921
intro 12922
+ 1800 1
= 12924 69
imp 12925 89
all 12926
imp 12927 89
= 292 1800
imp 12929 89
all 12930
imp 12931 89
= 12924 5
imp 12933 89
all 12934
imp 12935 89
imp 12936 305
imp 12932 12937
spec 1608 1800 1609
spec 12938 59 12939
= 51 1800
= 51 1
imp 12942 305
spec 115 51 1221
spec 12943 1800 12944
= 1 1800
refl 1800
law 12947
subst 12946 1800 51 1801 12948
mp 12941 12945 12949
mp 12932 12940 12950
= 12924 153
imp 12952 89
all 12953
imp 12954 89
imp 305 12955
imp 554 12956
= 7720 3406
imp 12958 89
all 12959
imp 12960 89
imp 113 12961
imp 420 12962
all 12963
spec 7735 5 7736
spec 12964 51 12965
spec 12957 1 12966
mp 301 12967 1221
mp 305 12968 1221
mp 12928 12951 12969
intro 12970
intro 12971
gen 12972
gen 12973
mp 313 12923 12974
intro 12975
imp 102 296
spec 180 0 1221
spec 12977 1 12978
mp 102 12979 3418
gen 12980
mp 297 12976 12981
intro 12982
= 51 230
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 228 12988
imp 12989 89
= 51 249
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 247 12995
imp 12996 89
= 51 268
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 266 13002
imp 13003 89
imp 12997 13004
imp 241 13005
all 13006
all 13007
imp 12990 89
imp 13008 13009
imp 13010 89
imp 13011 89
imp 12990 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
spec 289 51 1221
s 1800
= 222 13019
imp 13020 89
all 13021
imp 13022 89
* 1 13019
+ 13024 51
= 51 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13023 13030
imp 13031 89
* 173 51
s 13033
= 7 13034
imp 13035 89
all 13036
imp 13037 89
* 1 13034
+ 13039 5
= 51 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13038 13045
imp 13046 89
* 260 51
s 13048
= 259 13049
imp 13050 89
all 13051
imp 13052 89
* 1 13049
+ 13054 257
= 51 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13053 13060
imp 13061 89
imp 13047 13062
imp 241 13063
all 13064
all 13065
imp 13032 89
imp 13066 13067
imp 13068 89
imp 13069 89
imp 13032 13070
imp 13071 89
spec 13015 51 1221
+ 221 0
= 13074 13019
spec 13021 0 1221
= 13074 1
+ 51 51
= 1 13019
= 13019 1
= 1 13078
= 13078 1
+ 51 0
s 13083
= 13084 198
add0 51
law 13086
refl 13084
law 13088
subst 13085 13083 51 13087 13089
addS 51 0
law 13091
subst 13082 13084 221 13090 13092
refl 13078
law 13094
subst 13081 13078 221 13093 13095
= 13019 198
refl 13019
law 13098
subst 13097 1800 51 1801 13099
subst 13080 221 13078 13096 13100
subst 13079 13019 13078 13101 13099
+ 13078 0
add0 13078
law 13104
= 13074 10709
refl 13074
law 13107
subst 13106 221 13078 13096 13108
subst 13077 13103 13078 13105 13109
subst 13077 13078 13019 13102 13110
mp 13075 13076 13111
intro 13112
mp 13023 1221 13113
* 0 13019
+ 13115 51
= 51 13116
spec 13027 0 1221
= 1 13116
= 13116 1
+ 0 51
spec 3 51 1221
= 13116 4214
= 13115 1
* 0 13078
spec 49 13078 1221
= 13115 48
refl 13115
law 13128
subst 13127 13019 13078 13101 13129
subst 13124 13125 0 13126 13130
refl 13116
law 13132
subst 13123 13115 0 13131 13133
subst 13120 13121 51 13122 13134
subst 13119 13116 51 13135 13133
mp 13117 13118 13136
intro 13137
mp 13029 13114 13138
intro 13139
mp 13032 1221 13140
mp 13066 1221 6156
mp 13032 13142 13140
intro 13143
mp 13069 13141 13144
intro 13145
mp 13072 13073 13146
intro 13147
mp 13017 13018 13148
intro 13149
mp 291 12983 13150
intro 13151
spec 1863 1 1864
spec 9749 5 13153
spec 5046 1 5047
mp 113 13155 1221
mp 192 13156 1221
mp 191 13154 13157
mp 209 13158 1221
mp 6137 6138 13159
intro 13160
dne 13161
intro 13162
intro 13163
gen 13164
gen 13165
mp 220 13152 13166
intro 13167
mp 197 12195 1221
spec 885 1 1221
+ 622 5
= 13171 1
= 1 138
refl 140
law 13174
subst 13173 140 17 1221 13175
subst 3279 17 140 13176 3287
= 13171 133
+ 51 5898
+ 117 198
+ 132 6
= 1 13181
= 13181 1
+ 132 2765
= 13184 1
+ 51 2878
= 13186 292
spec 2723 1 2724
refl 2915
law 13189
subst 13187 118 5898 13188 13190
spec 2778 1 2784
subst 13185 2915 13179 13191 13192
= 13181 133
refl 13180
law 13195
subst 13194 198 292 10723 13196
subst 13183 2914 13179 13193 13197
subst 13182 13180 13179 13198 13196
+ 2705 1
+ 2912 5
= 13201 1
+ 2912 1
= 13203 2777
spec 10145 117 10146
spec 13204 1 13205
subst 13202 2915 13179 13191 13206
= 13171 13
refl 726
law 13209
subst 13208 359 2705 4399 13210
subst 13172 13200 13179 13207 13211
subst 13172 13179 13180 13199 13212
subst 13178 198 5 11434 13213
subst 13172 140 17 13177 13214
mp 9744 13170 13215
intro 13216
mp 887 1221 13217
intro 13218
gen 13219
mp 201 13169 13220
intro 13221
dne 13222
mp 9747 1221 13223
intro 13224
= 117 118
= 1 4383
refl 2519
law 13228
subst 13227 2519 17 2521 13229
subst 13226 0 1 2197 13230
subst 4023 25 5 1221 13231
mp 37 1221 13232
intro 13233
dne 13234
mp 9747 1221 13235
intro 13236
mp 197 13225 13237
intro 13238
dne 13239
mp 9747 1221 13240
intro 13241
gen 13242
mp 112 1221 13243
intro 13244
dne 13245
intro 13246
intro 13247
gen 13248
gen 13249
mp 216 13168 13250
intro 13251
= 8 173
imp 13253 89
all 13254
imp 13255 89
imp 880 13256
all 13257
imp 211 13258
all 13259
imp 102 89
imp 13261 12531
all 13262
ind 211
mp 102 1221 3418
intro 13265
dne 13266
intro 13267
gen 13268
mp 13263 13264 13269
= 25 359
imp 13271 89
all 13272
imp 13273 89
spec 180 1 1221
spec 179 17 13275
imp 12588 424
spec 13277 1 1221
= 623 6
imp 13279 89
all 13280
imp 13281 89
imp 696 13282
spec 180 17 1221
spec 13283 1 13284
mp 126 13285 1221
subst 1536 198 5 11434 13286
mp 9747 1221 13287
intro 13288
mp 348 13278 13289
mp 340 13276 13290
subst 12584 198 5 11434 13291
mp 13274 1221 13292
intro 13293
gen 13294
mp 201 13169 13295
intro 13296
dne 13297
mp 13256 1221 13298
intro 13299
spec 102 6 1221
subst 12514 0 1 2197 13301
mp 13256 1221 13302
intro 13303
mp 197 13300 13304
intro 13305
dne 13306
intro 13307
gen 13308
intro 13309
gen 13310
mp 13260 13270 13311
mp 212 13252 13312
intro 13313
= 198 0
imp 13315 89
= 6 198
imp 13317 89
all 13318
imp 13319 89
imp 13316 13320
imp 203 13321
all 13322
= 0 0
imp 13324 89
= 0 198
imp 13326 89
all 13327
imp 13328 89
imp 13325 13329
ind 203
mp 13324 1221 3421
intro 13332
dne 13333
intro 13334
mp 13330 13331 13335
= 198 198
spec 13318 1 1221
refl 198
law 13339
mp 13337 13338 13340
intro 13341
intro 13342
intro 13343
gen 13344
mp 13323 13336 13345
mp 204 13314 13346
intro 13347
mp 191 13154 1221
spec 115 1 1221
spec 114 5 13350
mp 1214 13351 1739
mp 209 13349 13352
mp 6137 6138 13353
intro 13354
intro 13355
gen 13356
gen 13357
mp 195 13348 13358
intro 13359
nz 1
law 13361
+ 5 198
= 13363 2796
+ 1 6
= 13365 10709
= 6 0
imp 13366 13367
+ 1 173
= 13369 13
= 173 5
imp 13370 13371
all 13372
spec 46 198 1221
spec 13373 0 13374
spec 13368 5 13375
+ 17 6
= 13377 1
= 1 2519
refl 2796
law 13380
subst 13379 2796 5 2801 13381
subst 10681 5 2796 13382 1221
+ 17 2765
= 13384 1
spec 2709 1 2715
subst 13385 9607 10678 10688 13386
= 13377 25
refl 13363
law 13389
subst 13388 198 292 10723 13390
subst 13378 9606 10678 13387 13391
subst 13378 10678 7 10699 13392
subst 13378 7 2796 13383 13393
mp 13364 13376 13394
mp 13315 13362 13395
mp 89 1221 13396
intro 13397
gen 13398
mp 184 1221 13399
intro 13400
dne 13401
intro 13402
gen 13403
mp 187 13360 13404
intro 13405
spec 12867 1 1221
+ 359 5
= 13408 198
= 1 140
refl 25
law 13411
subst 13410 25 5 1221 13412
subst 1736 5 25 13413 1738
= 13408 1
+ 51 42
s 25
= 1 2694
= 2694 1
+ 42 51
= 2701 1
+ 1 2767
spec 9608 17 9610
+ 1 2793
= 2718 8
refl 13424
law 13426
subst 13425 2793 2767 11076 13427
+ 2697 1
= 13429 2711
spec 22 17 8134
spec 13430 51 13431
subst 13421 13424 13422 13428 13432
subst 13421 13422 13416 13423 13433
s 42
= 1 2701
+ 42 0
s 13437
= 2742 198
add0 42
law 13440
refl 13438
law 13442
subst 13439 13437 42 13441 13443
addS 42 0
law 13445
subst 13421 13438 13435 13444 13446
refl 13420
law 13448
subst 13436 13420 13435 13447 13449
= 2694 198
spec 5899 1 5900
refl 13417
law 13453
subst 13451 25 42 13452 13454
subst 13419 13435 13420 13450 13455
subst 13419 13420 13416 13434 13456
subst 13418 13417 13416 13457 13454
+ 2705 5
= 13459 1
= 2770 292
refl 2708
law 13462
subst 13461 25 42 13452 13463
= 13200 2915
spec 10145 17 10146
spec 13465 1 13466
subst 13460 2708 13416 13464 13467
= 13408 13
refl 174
law 13470
subst 13469 173 2767 11089 13471
subst 13415 10689 13416 13468 13472
subst 13415 13416 13417 13458 13473
subst 13409 25 5 13414 13474
mp 175 13407 13475
intro 13476
mp 12869 1221 13477
intro 13478
gen 13479
mp 112 1221 13480
intro 13481
dne 13482
intro 13483
gen 13484
gen 13485
mp 181 13406 13486
intro 13487
spec 135 1 1221
+ 118 5
= 13490 18
= 2937 118
= 2878 117
imp 13492 13493
= 5599 8
= 5598 5
imp 13495 13496
all 13497
spec 40 118 1221
spec 13498 17 13499
spec 13494 5 13500
+ 2878 17
= 13502 1
+ 1 2697
+ 138 5
= 1 13505
= 13505 1
+ 2702 5
= 13508 1
+ 5 5898
spec 32 117 8432
+ 17 2878
= 13512 25
refl 2711
law 13514
subst 13513 118 5898 13188 13515
spec 2731 1 2735
subst 13509 2711 13510 13516 13517
subst 13509 13510 13504 13511 13518
= 13505 13
refl 164
law 13521
subst 13520 140 2697 2758 13522
subst 13507 13429 13504 13519 13523
subst 13506 164 13504 13524 13522
+ 5898 5
+ 5 132
+ 13527 17
= 13528 1
+ 1 140
+ 5 138
= 13531 8
refl 13530
law 13533
subst 13532 140 2697 2758 13534
+ 13527 1
= 13536 2918
spec 22 117 8134
spec 13537 5 13538
subst 13529 13530 13504 13535 13539
= 13502 42
refl 13490
law 13542
subst 13541 118 5898 13188 13543
subst 13503 13526 13504 13540 13544
subst 13503 13504 164 13525 13545
subst 13503 164 18 1221 13546
mp 13491 13501 13547
mp 119 13489 13548
intro 13549
mp 137 1221 13550
intro 13551
gen 13552
mp 167 1221 13553
intro 13554
dne 13555
intro 13556
gen 13557
gen 13558
gen 13559
mp 172 13488 13560
intro 13561
= 4296 151
imp 13563 89
all 13564
imp 13565 89
= 4308 4137
imp 13567 89
all 13568
imp 13569 89
+ 2854 2284
+ 4137 13571
= 13572 151
spec 13568 13571 1221
+ 4208 64
+ 4156 13575
= 13576 2867
= 1 7980
refl 536
law 13579
subst 13578 536 132 1221 13580
subst 6940 132 536 13581 6942
* 7980 5
+ 4208 13583
+ 4156 13584
* 7980 1
= 13585 13586
= 1 2878
refl 118
law 13589
subst 13588 118 17 1221 13590
subst 3279 17 118 13591 3287
= 13585 1
+ 2854 8913
+ 2858 13594
+ 64 13595
* 536 118
* 7980 2878
= 1 13598
= 13598 1
+ 5 425
* 13601 5898
+ 17 573
* 13603 13527
= 13604 1
+ 64 2854
+ 2858 8913
+ 13606 13607
+ 8804 4208
* 132 573
+ 8038 13610
+ 13609 13611
= 13612 1
+ 2854 13607
+ 64 13614
+ 4208 13611
+ 8804 13616
= 13617 8822
+ 4208 8065
+ 8038 4209
= 13619 13620
spec 11132 2858 11133
spec 13621 8913 13622
refl 13615
law 13624
subst 13618 13614 13595 13623 13625
+ 13609 1
+ 8804 4209
= 13627 13628
spec 8933 2854 8934
spec 13629 13607 13630
subst 13613 13615 13596 13626 13631
* 5 5898
* 425 5898
+ 13633 13634
* 17 13527
* 573 13527
+ 13636 13637
= 13638 1
+ 13606 13634
+ 13609 13637
= 13641 13627
= 13637 1
+ 2327 4137
+ 8633 4156
= 13645 1
+ 2858 4137
+ 8038 4156
= 13648 8065
spec 8639 117 8640
refl 13647
law 13651
subst 13649 4137 8913 13650 13652
+ 1 4156
= 13645 13654
refl 13644
law 13656
subst 13655 2327 2858 8641 13657
subst 13646 13647 13607 13653 13658
* 573 8
+ 8633 3022
= 13660 13661
* 580 8
* 580 5
+ 13664 11250
= 13663 13665
all 13666
spec 74 425 1221
spec 13667 1 13668
spec 13662 117 13669
subst 13643 13644 13607 13659 13670
refl 13640
law 13672
subst 13642 13634 13607 13671 13673
+ 1 13637
= 13638 13675
= 13636 1
+ 59 2854
+ 69 4208
= 13679 4210
refl 13678
law 13681
subst 13680 59 64 10190 13682
spec 8201 1 8202
spec 72 117 13684
subst 13677 13678 13606 13683 13685
refl 13635
law 13687
subst 13676 13633 13606 13686 13688
subst 13639 13640 13608 13674 13689
* 13603 1
+ 70 3022
= 13691 13692
* 140 1
+ 314 59
= 13694 13695
all 13696
spec 80 5 1221
spec 13697 425 13698
spec 13693 5898 13699
subst 13605 13635 13608 13690 13700
subst 13605 13608 13596 13632 13701
* 13601 118
* 13603 2878
= 13704 13691
refl 13703
law 13706
subst 13705 118 5898 13188 13707
* 1 2878
= 13598 13709
spec 8288 5 8289
refl 13597
law 13712
subst 13710 536 13601 13711 13713
subst 13600 13703 13602 13708 13714
subst 13600 13602 13596 13702 13715
subst 13599 13597 13596 13716 13713
+ 2858 2854
+ 64 13718
+ 8913 13719
+ 8038 4208
+ 8804 13721
+ 13610 13722
= 13723 1
+ 8913 13718
+ 64 13725
+ 13610 13721
+ 8804 13727
= 13728 8822
= 13727 1
+ 8913 2854
+ 2858 13731
+ 13610 4208
+ 8038 13733
= 13734 8065
+ 13610 1
+ 1 13610
= 13736 13737
spec 15 8913 1221
spec 13738 2854 13739
refl 13732
law 13741
subst 13735 13731 13594 13740 13742
+ 13610 8065
+ 8038 13736
= 13744 13745
* 425 580
+ 13747 8
+ 13747 1
+ 5 13749
= 13748 13750
all 13751
spec 34 8913 1221
spec 13752 2858 13753
spec 13746 2854 13754
subst 13730 13732 13595 13743 13755
refl 13726
law 13757
subst 13729 13725 13595 13756 13758
+ 13610 8822
+ 8804 13736
= 13760 13761
spec 13752 64 13753
spec 13762 13718 13763
subst 13724 13726 13596 13759 13764
* 536 1
+ 2854 13766
+ 8913 13767
+ 13610 13584
= 13769 13736
= 13584 1
+ 64 2858
+ 2854 13772
+ 8804 8038
+ 4208 13774
= 13775 1
+ 2854 2858
+ 64 13777
+ 4208 8038
+ 8804 13779
= 13780 8822
spec 4211 2858 4212
refl 13778
law 13783
subst 13781 13777 13718 13782 13784
+ 4208 8822
= 13786 13628
spec 11132 64 11133
spec 13787 2858 13788
subst 13776 13778 13719 13785 13789
= 13584 4209
= 13583 1
* 13601 1
* 13603 5
= 13794 1
+ 59 2327
+ 69 8633
= 13797 1
+ 64 2327
+ 8804 8633
= 13800 8822
refl 13799
law 13802
subst 13801 2327 2858 8641 13803
= 13797 8645
refl 13796
law 13806
subst 13805 59 64 10190 13807
subst 13798 13799 13772 13804 13808
spec 13693 1 13699
subst 13795 13796 13772 13809 13810
= 13583 64
refl 13766
law 13813
subst 13812 536 13601 13711 13814
subst 13792 13793 13772 13811 13815
refl 13767
law 13817
subst 13791 13766 13772 13816 13818
subst 13771 13773 13719 13790 13819
refl 13768
law 13821
subst 13770 13767 13719 13820 13822
+ 1 13584
= 13585 13824
+ 4137 13767
refl 13826
law 13827
subst 13825 4137 8913 13650 13828
subst 13593 13768 13720 13823 13829
subst 13593 13720 13596 13765 13830
subst 13593 13596 13597 13717 13831
subst 13587 118 17 13592 13832
subst 13577 536 132 13582 13833
mp 13573 13574 13834
intro 13835
mp 13570 1221 13836
intro 13837
gen 13838
mp 121 1221 13839
intro 13840
dne 13841
mp 13566 1221 13842
intro 13843
gen 13844
mp 136 1221 13845
intro 13846
dne 13847
intro 13848
intro 13849
gen 13850
gen 13851
gen 13852
gen 13853
mp 163 13562 13854
intro 13855
+ 2680 1
= 13857 138
imp 13858 89
all 13859
imp 13860 89
+ 1048 1
= 13862 2680
imp 13863 89
all 13864
imp 13865 89
+ 2680 8
= 13867 138
spec 13864 8 1221
+ 1048 18
= 13870 5898
+ 7980 1
= 13870 13872
= 13870 1
+ 5 2836
+ 1 13875
+ 536 118
+ 7980 2878
= 1 13878
= 13878 1
+ 13601 5898
+ 13603 13527
= 13882 1
+ 1 2836
+ 5 13884
spec 32 2836 8432
+ 425 5898
+ 5 13887
+ 573 13527
+ 17 13889
= 13890 25
= 13889 1
+ 1 2680
+ 5 1048
= 13894 8
spec 8288 117 8289
refl 13893
law 13897
subst 13895 2680 2836 13896 13898
+ 573 8
+ 5 5651
= 13900 13901
+ 580 8
+ 5 3726
= 13903 13904
all 13905
spec 34 425 1221
spec 13906 1 13907
spec 13902 117 13908
subst 13892 13893 13884 13899 13909
refl 13888
law 13911
subst 13891 13887 13884 13910 13912
+ 13603 1
+ 17 5651
= 13914 13915
spec 2733 425 2734
spec 13916 5898 13917
subst 13883 13888 13885 13913 13918
subst 13883 13885 13876 13886 13919
+ 13601 118
+ 13603 2878
= 13922 13914
refl 13921
law 13924
subst 13923 118 5898 13188 13925
+ 1 2878
= 13878 13927
refl 13877
law 13929
subst 13928 536 13601 13711 13930
subst 13880 13921 13881 13926 13931
subst 13880 13881 13876 13920 13932
subst 13879 13877 13876 13933 13930
+ 2836 13
+ 132 573
+ 13936 8143
= 13937 1
+ 1 13601
+ 117 13939
+ 5 13603
+ 132 13941
= 13942 1
+ 117 13601
+ 1 13944
+ 132 13603
+ 5 13946
= 13947 8
+ 132 25
= 13949 2730
spec 2782 5 2783
spec 13950 425 13951
refl 13945
law 13953
subst 13948 13944 13875 13952 13954
spec 2919 13601 8576
subst 13943 13945 13876 13955 13956
+ 425 13
+ 117 13958
+ 573 8143
+ 132 13960
= 13961 133
= 13960 1
+ 1 536
+ 5 7980
= 13965 8
refl 13964
law 13967
subst 13966 536 13601 13711 13968
spec 13902 5 13908
subst 13963 13964 13939 13969 13970
refl 13959
law 13972
subst 13962 13958 13939 13971 13973
+ 13936 1
+ 132 5651
= 13975 13976
+ 536 1
= 13978 2779
all 13979
spec 23 117 1221
spec 13980 425 13981
spec 13977 13 13982
subst 13938 13959 13940 13974 13983
subst 13938 13940 13876 13957 13984
+ 2836 8
+ 13936 18
= 13987 13975
refl 13986
law 13989
subst 13988 8 13 8378 13990
+ 1 18
= 13870 13992
refl 13867
law 13994
subst 13993 2680 2836 13896 13995
subst 13874 13986 13935 13991 13996
subst 13874 13935 13876 13985 13997
subst 13874 13876 13877 13934 13998
subst 13873 118 17 13592 13999
subst 13871 536 132 13582 14000
mp 13868 13869 14001
intro 14002
mp 13866 1221 14003
intro 14004
gen 14005
mp 121 1221 14006
intro 14007
dne 14008
mp 13861 1221 14009
intro 14010
gen 14011
mp 136 1221 14012
intro 14013
dne 14014
intro 14015
intro 14016
gen 14017
gen 14018
gen 14019
gen 14020
mp 150 13856 14021
intro 14022
= 2917 17
spec 12781 8 1221
+ 425 18
= 14026 1
= 14026 13
= 1 5598
subst 14029 2878 117 1221 5729
refl 117
law 14031
subst 9941 117 2878 14030 14032
+ 1 13527
+ 5598 5
= 1 14035
= 14035 1
+ 5895 5
= 14038 1
+ 5 2722
spec 32 132 8432
+ 17 536
= 14042 25
spec 2928 1 2929
refl 2918
law 14045
subst 14043 133 2722 14044 14046
+ 5895 1
+ 17 1514
= 14048 14049
spec 2733 132 2734
spec 14050 1 14051
subst 14039 2918 14040 14047 14052
subst 14039 14040 14034 14041 14053
= 14035 13
spec 2928 5 2929
refl 2937
law 14057
subst 14055 2878 13527 14056 14058
subst 14037 13536 14034 14054 14059
subst 14036 2937 14034 14060 14058
+ 132 13
+ 425 8143
= 14063 1
+ 5 5598
= 14065 8
refl 13927
law 14067
subst 14066 2878 13527 14056 14068
all 13902
spec 34 132 1221
spec 14070 1 14071
spec 2781 5 14072
subst 14064 13927 14034 14069 14073
= 14026 1514
refl 2917
law 14076
subst 14075 8 13 8378 14077
subst 14027 14062 14034 14074 14078
subst 14027 14034 2937 14061 14079
subst 14028 2878 117 14033 14080
subst 14027 118 17 13592 14081
mp 14024 14025 14082
intro 14083
mp 12783 1221 14084
intro 14085
gen 14086
mp 121 1221 14087
intro 14088
dne 14089
mp 7656 1221 14090
intro 14091
gen 14092
mp 121 1221 14093
intro 14094
dne 14095
intro 14096
intro 14097
gen 14098
gen 14099
gen 14100
mp 131 14023 14101
intro 14102
= 2796 1
spec 111 0 1221
= 2519 1
subst 14106 5 1 1221 2801
mp 14104 14105 14107
intro 14108
intro 14109
gen 14110
gen 14111
mp 116 14103 14112
intro 14113
= 4214 198
spec 105 51 1221
= 1 6
subst 14117 198 292 10723 13340
subst 10708 292 198 14118 10706
mp 14115 14116 14119
intro 14120
gen 14121
mp 108 14114 14122
intro 14123
spec 100 1 1221
spec 3 1 1221
mp 3 14125 14126
intro 14127
gen 14128
mp 103 14124 14129
intro 14130
= 10709 1
spec 95 0 1221
mp 14132 14133 10713
intro 14134
gen 14135
mp 98 14131 14136
intro 14137
spec 90 51 1221
mp 53 14139 2996
intro 14140
gen 14141
mp 93 14138 14142
intro 14143
* 69 198
* 5 198
* 17 14146
= 14145 14147
imp 84 14148
all 14149
* 59 0
* 1 0
* 5 14152
= 14151 14153
ind 84
* 69 0
= 14156 1
* 5 0
= 3436 70
= 1 14158
mul0 1
law 14161
refl 14152
law 14163
subst 14160 14152 0 14162 14164
refl 14158
law 14166
subst 14159 0 14152 14165 14167
= 1 3436
mul0 5
law 14170
subst 14169 14158 0 14171 14167
subst 2187 14158 14153 14168 14172
mul0 59
law 14174
subst 14157 0 14153 14173 14175
mp 14154 14155 14176
* 409 6
= 14178 1
+ 82 69
* 409 5
+ 14181 409
= 14182 1
+ 83 69
+ 11357 409
= 14185 1
+ 59 5
* 17 14187
+ 69 17
* 117 14189
= 14190 314
* 17 6
= 1 14192
mulS 5 1
law 14194
refl 14146
law 14196
subst 14193 14146 14187 14195 14197
refl 14188
law 14199
subst 14191 14187 14146 14198 14200
= 1 14190
+ 69 1
* 117 14203
+ 11357 314
= 14204 14205
spec 8999 59 9000
spec 14206 5 14207
subst 14202 14188 14184 14208 14200
subst 14186 14188 14147 14201 14209
= 14182 10487
refl 14180
law 14212
subst 14211 82 83 1221 14213
subst 14183 14184 14147 14210 14214
mulS 69 1
law 14216
subst 14179 14180 14147 14215 14217
intro 14218
gen 14219
mp 14150 14177 14220
gen 14221
gen 14222
mp 87 14144 14223
intro 14224
+ 117 17
* 14226 5
= 14227 1
* 1 18
* 5 14226
= 14230 1
+ 2827 64
+ 2854 8804
= 14233 1
+ 70 64
+ 153 8804
= 14236 3377
spec 66 1 1221
spec 65 5 14238
refl 14235
law 14240
subst 14237 64 59 14239 14241
+ 1 8804
= 14233 14243
spec 65 17 14238
refl 14232
law 14246
subst 14244 2827 70 14245 14247
subst 14234 14235 77 14242 14248
spec 2987 5 2989
subst 14231 14232 77 14249 14250
* 14226 1
* 1 14226
= 14252 14253
spec 66 18 1221
spec 14254 1 14255
subst 14228 14229 77 14251 14256
gen 14257
gen 14258
gen 14259
mp 81 14225 14260
intro 14261
* 17 13363
* 17 198
+ 69 14264
= 14263 14265
imp 72 14266
all 14267
* 5 10709
+ 59 14158
= 14269 14270
ind 72
* 17 2796
= 14273 1
= 69 1
+ 59 0
+ 69 0
= 14277 14203
refl 14276
law 14279
subst 14278 0 14158 14172 14280
= 1 14277
add0 59
law 14283
subst 14282 14276 59 14284 14280
subst 14275 14276 14270 14281 14285
= 14273 70
refl 14269
law 14288
subst 14287 10709 1 10713 14289
subst 14274 59 14270 14286 14290
mp 14271 14272 14291
* 117 13377
= 14293 1
* 17 9
s 18
* 117 14296
= 14297 1
+ 68 17
* 117 18
+ 14300 117
= 14301 1
+ 71 17
+ 409 153
+ 14304 117
= 14305 1
+ 70 17
+ 69 14307
+ 153 117
+ 409 14309
+ 409 1
= 14310 14311
* 117 6
= 1 14313
mulS 17 1
law 14315
refl 14264
law 14317
subst 14314 14264 14307 14316 14318
refl 14308
law 14320
subst 14312 14307 14264 14319 14321
+ 14304 1
+ 409 3377
= 14323 14324
+ 8776 5
+ 14326 1
+ 8776 8
= 14327 14328
all 14329
spec 23 69 1221
spec 14330 70 14331
spec 14325 17 14332
subst 14306 14308 14265 14322 14333
= 14301 5898
refl 14299
law 14336
subst 14335 68 71 1221 14337
subst 14302 14303 14265 14334 14338
mulS 17 8
law 14340
subst 14298 14299 14265 14339 14341
= 14293 314
addS 5 1
law 14344
refl 14263
law 14346
subst 14343 13363 9 14345 14347
subst 14294 14295 14265 14342 14348
intro 14349
gen 14350
mp 14268 14292 14351
gen 14352
gen 14353
mp 75 14262 14354
intro 14355
= 14146 12216
imp 65 14357
all 14358
= 14152 48
ind 65
= 14158 1
* 0 5
= 1 14363
spec 49 1 1221
refl 48
law 14366
subst 14364 48 0 14365 14367
subst 14362 0 48 14368 14162
mp 14360 14361 14369
= 14192 1
= 14189 1
+ 64 5
= 1 5062
spec 62 1 1221
spec 61 5 14375
refl 12216
law 14377
subst 14374 12216 14373 14376 14378
= 14189 42
refl 14187
law 14381
subst 14380 59 64 1221 14382
subst 14372 14373 12216 14379 14383
subst 14371 14187 12216 14384 14195
intro 14385
gen 14386
mp 14359 14370 14387
gen 14388
mp 67 14356 14389
intro 14390
* 6 198
+ 14146 198
= 14392 14393
imp 61 14394
all 14395
+ 14152 0
= 12340 14397
ind 61
= 12344 1
+ 14158 0
= 1 14401
add0 14152
law 14403
refl 14397
law 14405
subst 14402 14397 14152 14404 14406
subst 2187 14152 14397 14407 14165
subst 14400 0 14397 14408 12348
mp 14398 14399 14409
* 173 6
= 14411 1
+ 257 173
= 14413 1
+ 60 6
+ 69 5
+ 14416 173
= 14417 1
+ 60 5
s 14419
+ 14416 17
s 14421
= 14422 1
+ 14187 1
s 14424
+ 14189 5
s 14426
= 14427 1
+ 14187 198
+ 14189 6
= 14430 13365
refl 14429
law 14432
subst 14431 14187 14146 14198 14433
= 1 14430
addS 14187 1
law 14436
subst 14435 14429 14425 14437 14433
subst 14428 14429 14393 14434 14438
= 14422 198
+ 14416 1
+ 14203 5
= 14441 14442
+ 506 1
+ 14311 5
= 14444 14445
all 14446
spec 29 59 1221
spec 14447 1 14448
spec 14443 5 14449
refl 14420
law 14451
subst 14440 14419 14424 14450 14452
subst 14423 14425 14393 14439 14453
addS 60 5
law 14455
subst 14418 14420 14393 14454 14456
= 14413 13369
subst 14458 58 60 1221 12468
subst 14414 14415 14393 14457 14459
mulS 6 1
law 14461
subst 14412 12466 14393 14460 14462
intro 14463
gen 14464
mp 14396 14410 14465
gen 14466
mp 63 14391 14467
intro 14468
* 51 198
= 14470 198
imp 56 14471
all 14472
* 51 0
= 14474 0
ind 56
mul0 51
law 14477
mp 14475 14476 14478
* 51 6
= 14480 1
+ 55 51
+ 223 51
= 14483 1
+ 55 0
s 14485
+ 223 0
s 14487
= 14488 1
s 55
= 224 198
refl 14490
law 14492
subst 14491 55 1 1221 14493
= 14488 198
add0 55
law 14496
refl 14486
law 14498
subst 14495 14485 55 14497 14499
subst 14489 14490 198 14494 14500
addS 55 0
law 14502
subst 14484 14486 198 14501 14503
mulS 51 1
law 14505
subst 14481 14482 198 14504 14506
intro 14507
gen 14508
mp 14473 14479 14509
mp 57 14469 14510
intro 14511
= 2978 1
+ 14152 1
+ 14158 5
= 14515 1
= 14515 13
refl 14514
law 14518
subst 14517 14152 0 14162 14519
subst 14516 2 1 14126 14520
mulS 1 0
law 14522
subst 14513 14514 1 14521 14523
gen 14524
mp 54 14512 14525
intro 14526
* 0 198
= 14528 0
imp 49 14529
all 14530
* 0 0
= 14532 0
ind 49
mul0 0
law 14535
mp 14533 14534 14536
* 0 6
= 14538 1
+ 48 0
+ 14363 0
= 14541 1
add0 48
law 14543
subst 14542 48 0 1221 14544
mulS 0 1
law 14546
subst 14539 14540 0 14545 14547
intro 14548
gen 14549
mp 14531 14537 14550
mp 50 14527 14551
intro 14552
= 118 25
imp 14554 1205
= 133 8
= 132 5
imp 14556 14557
all 14558
spec 40 17 1221
spec 14559 5 14560
spec 14555 1 14561
= 140 1
= 2697 1
spec 14 5 10705
subst 14564 13 8 14565 1221
subst 14563 42 8 14566 13452
mp 36 14562 14567
intro 14568
gen 14569
gen 14570
gen 14571
mp 47 14553 14572
intro 14573
+ 17 198
= 14575 13363
imp 14576 37
imp 38 14577
all 14578
= 2796 10709
imp 14580 109
ind 38
subst 14106 10709 1 10713 1221
subst 1292 2796 1 14583 13382
intro 14584
mp 14581 14582 14585
= 13417 9
inj 25 8
law 14588
= 2693 1
subst 14590 13363 9 14345 1221
= 1 2693
addS 17 1
law 14593
refl 14575
law 14595
subst 14592 14575 13417 14594 14596
subst 13419 14575 9 14591 14597
mp 14587 14589 14598
mp 36 1221 14599
intro 14600
intro 14601
gen 14602
mp 14579 14586 14603
gen 14604
gen 14605
mp 41 14574 14606
intro 14607
+ 117 18
= 14609 1
+ 14226 5
= 14611 1
+ 8143 1
+ 17 117
+ 14614 1
= 14615 8849
spec 2733 17 2734
spec 14616 1 14617
= 14611 13
spec 5899 5 5900
refl 19
law 14621
subst 14619 18 8143 14620 14622
subst 14612 14613 31 14618 14623
= 1 14611
+ 14226 1
= 14626 8848
spec 2939 5 2940
spec 14627 1 14628
subst 14625 19 20 14629 14622
subst 14610 19 31 14624 14630
gen 14631
gen 14632
gen 14633
mp 35 14608 14634
intro 14635
+ 17 13
+ 140 17
= 1 14638
spec 2939 1 2940
spec 2732 5 14640
refl 26
law 14642
subst 14639 26 14637 14641 14643
= 14609 118
refl 20
law 14646
subst 14645 8 13 8378 14647
subst 14610 14637 26 14644 14648
subst 14612 20 26 14649 14629
gen 14650
gen 14651
gen 14652
mp 30 14636 14653
intro 14654
+ 18 198
+ 17 13363
= 14656 14657
imp 21 14658
all 14659
+ 8 0
+ 5 10709
= 14661 14662
ind 21
+ 18 0
= 14665 1
= 18 25
= 1 2796
refl 10709
law 14669
subst 14668 10709 1 10713 14670
refl 8
law 14672
subst 14667 1 10709 14671 14673
add0 8
law 14675
subst 14666 8 14662 14674 14676
mp 14663 14664 14677
+ 14226 6
= 14679 1
s 19
s 14611
= 14682 1
s 20
s 14609
= 14685 1
+ 17 9
+ 117 14296
= 14688 118
= 1 13377
subst 14690 13363 9 14345 13390
refl 14687
law 14692
subst 14689 9 13363 14691 14693
= 1 14688
addS 17 8
law 14696
subst 14695 14687 14684 14697 14693
subst 14686 14687 14657 14694 14698
= 14682 198
refl 14681
law 14701
subst 14700 19 20 1221 14702
subst 14683 14684 14657 14699 14703
addS 18 1
law 14705
subst 14680 14681 14657 14704 14706
intro 14707
gen 14708
mp 14660 14678 14709
gen 14710
gen 14711
mp 24 14655 14712
intro 14713
= 13363 10673
imp 14 14715
all 14716
= 10709 2
ind 14
+ 0 5
= 1 14720
refl 2
law 14722
subst 14721 2 1 14126 14723
subst 14104 1 2 14724 10713
mp 14718 14719 14725
= 14296 1
s 13
= 1 10676
spec 11 1 1221
spec 10 5 14730
subst 14729 10673 14728 14731 10725
= 14296 198
refl 9
law 14734
subst 14733 8 13 1221 14735
subst 14727 14728 10673 14732 14736
subst 13378 9 10673 14737 14345
intro 14738
gen 14739
mp 14717 14726 14740
gen 14741
mp 16 14714 14742
intro 14743
+ 6 198
s 13363
= 14745 14746
imp 10 14747
all 14748
+ 198 0
= 14750 10710
ind 10
+ 6 0
= 14753 1
subst 13317 1 10709 14671 13340
add0 198
law 14756
subst 14754 198 10710 14755 14757
mp 14751 14752 14758
+ 173 6
= 14760 1
s 7
s 10679
= 14763 1
s 9
s 14296
= 14766 198
refl 14765
law 14768
subst 14767 9 13363 14691 14769
= 14763 198
refl 14762
law 14772
subst 14771 7 9 1221 14773
subst 14764 14765 14746 14770 14774
addS 6 1
law 14776
subst 14761 14762 14746 14775 14777
intro 14778
gen 14779
mp 14749 14759 14780
gen 14781
mp 12 14744 14782
intro 14783
+ 0 198
= 14785 198
imp 3 14786
all 14787
+ 0 0
= 14789 0
ind 3
add0 0
law 14792
mp 14790 14791 14793
+ 0 6
= 14795 1
s 2
s 14720
= 14798 198
refl 14797
law 14800
subst 14799 2 1 1221 14801
addS 0 1
law 14803
subst 14796 14797 198 14802 14804
intro 14805
gen 14806
mp 14788 14794 14807
mp 4 14784 14808"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))) → (n1 = n0)) → (((n1 = n0) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n2 = n3))))) → (n1 = n0)) ∧ ((n1 = n0) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n2 = n3)))))))))) :=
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
