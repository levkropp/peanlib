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
imp 10 7
v n2
= 4 12
imp 13 7
all 14
imp 15 7
imp 11 16
* 1 5
s 18
= 4 19
imp 20 7
all 21
imp 22 7
* 3 19
+ 24 1
= 12 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 23 30
imp 31 7
s 12
+ 33 3
v n7
= 34 35
imp 36 7
all 37
imp 38 7
s 5
+ 40 3
v n3
* 33 42
s 43
= 41 44
imp 45 7
all 46
imp 47 7
v n4
* 3 44
+ 50 5
= 49 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 48 56
imp 57 7
* 33 5
s 59
+ 60 3
s 33
* 62 42
s 63
= 61 64
imp 65 7
all 66
imp 67 7
* 3 64
+ 69 59
= 49 70
imp 71 7
all 72
imp 73 7
imp 74 7
imp 68 75
imp 76 7
imp 58 77
imp 39 78
all 79
all 80
s 49
+ 82 3
v n5
s 84
* 85 5
s 86
= 83 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 49
= 12 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 100 7
imp 81 101
imp 102 7
imp 103 7
imp 32 104
imp 105 7
imp 106 7
all 107
imp 108 7
imp 109 7
all 110
imp 111 7
v n8
= 34 113
imp 114 7
all 115
imp 116 7
imp 117 78
all 118
all 119
s 42
+ 121 3
v n6
s 123
* 124 5
s 125
= 122 126
imp 127 7
all 128
imp 129 7
* 3 126
+ 131 42
= 12 132
imp 133 7
all 134
imp 135 7
imp 136 7
imp 130 137
imp 138 7
imp 139 7
imp 120 140
imp 141 7
imp 142 7
imp 32 143
imp 144 7
imp 145 7
all 146
imp 147 7
imp 148 7
all 149
imp 150 7
= 5 3
imp 151 152
imp 112 153
all 154
all 155
= 3 5
imp 156 157
imp 157 156
imp 159 7
imp 158 160
imp 161 7
imp 17 162
all 163
all 164"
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
imp 1231 89
= 1 132
= 222 425
imp 1234 89
all 1235
imp 1236 89
= 174 784
imp 1238 89
all 1239
imp 1240 89
imp 1241 276
all 1242
all 1243
s 580
* 1245 5
s 1246
= 623 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 132
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
imp 1260 89
imp 1244 1261
imp 1262 89
imp 1263 89
imp 237 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
= 132 117
imp 109 1273
imp 1158 1274
imp 1272 1275
imp 1237 1276
= 222 573
imp 1278 89
all 1279
imp 1280 89
v n10
= 174 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 276
all 1287
all 1288
s 751
* 1290 5
s 1291
= 623 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 132
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 1289 1306
imp 1307 89
imp 1308 89
imp 237 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
= 726 1247
imp 1318 89
all 1319
imp 1320 89
+ 1252 117
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 1244 1330
imp 1331 89
imp 1332 89
imp 237 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 425 132
imp 109 1342
imp 1341 1343
imp 1317 1344
imp 1281 1345
all 1346
= 222 580
imp 1348 89
all 1349
imp 1350 89
v n11
= 174 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 276
all 1357
all 1358
s 784
* 1360 5
s 1361
= 623 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 132
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1359 1376
imp 1377 89
imp 1378 89
imp 237 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
= 573 17
imp 109 1388
imp 985 1389
imp 1387 1390
imp 1351 1391
all 1392
all 1393
spec 1212 117 1221
spec 1394 17 1395
spec 1347 1 1396
spec 1277 5 1397
mp 1232 1221 1221
mp 1204 1398 1399
mp 1158 1400 1221
mp 1034 1401 1221
= 1 17
refl 5
law 1404
subst 1403 5 1 1221 1405
mp 1214 1402 1406
refl 117
law 1408
subst 1233 117 17 1407 1409
mp 1227 1221 1410
intro 1411
+ 624 1
= 1413 1095
imp 1414 89
all 1415
imp 1416 89
+ 1100 425
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1093 1426
imp 1427 89
imp 1428 89
imp 237 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
= 17 1
= 117 132
imp 1438 1439
imp 1341 1440
imp 1437 1441
imp 1204 1442
= 726 1292
imp 1444 89
all 1445
imp 1446 89
+ 1297 117
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 1289 1456
imp 1457 89
imp 1458 89
imp 237 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
= 132 425
imp 109 1468
imp 1467 1469
imp 1272 1470
imp 1237 1471
all 1472
= 425 17
imp 109 1474
imp 985 1475
imp 1317 1476
imp 1281 1477
all 1478
all 1479
spec 1212 17 1221
spec 1480 117 1481
spec 1473 5 1482
spec 1443 1 1483
mp 1231 1484 1221
mp 1034 1485 1221
mp 1158 1486 1221
mp 109 1487 1221
mp 1227 1221 1488
intro 1489
mp 1232 1412 1490
intro 1491
dne 1492
intro 1493
imp 1341 1438
imp 1437 1495
imp 1467 109
imp 1272 1497
all 1498
spec 1499 5 1221
spec 1496 1 1500
mp 1034 1501 1221
mp 1158 1502 1221
mp 109 1494 1503
mp 1227 1221 1504
intro 1505
gen 1506
mp 1225 1226 1507
intro 1508
dne 1509
mp 1223 1221 1510
intro 1511
gen 1512
mp 877 1222 1513
intro 1514
dne 1515
intro 1516
mp 1220 1221 1517
= 1413 1247
imp 1519 89
all 1520
imp 1521 89
+ 1252 425
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 1530 89
imp 1244 1531
imp 1532 89
imp 1533 89
imp 237 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 1495
imp 1317 1497
all 1544
spec 1038 117 1221
spec 1545 5 1546
spec 1543 1 1547
imp 572 276
all 1549
all 1550
* 359 5
s 1552
= 1413 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 425
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1551 1567
imp 1568 89
imp 1569 89
imp 237 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
subst 1578 17 117 1221 1221
mp 1120 1548 1579
mp 1158 1580 1221
intro 1581
intro 1582
gen 1583
gen 1584
intro 1585
mp 1219 1518 1586
intro 1587
intro 1588
gen 1589
gen 1590
intro 1591
= 118 132
imp 1593 89
all 1594
imp 1595 89
+ 425 1
= 1597 5
imp 1598 89
all 1599
imp 1600 89
= 8 425
imp 1602 89
all 1603
imp 1604 89
= 132 1
imp 1605 1606
imp 1601 1607
spec 219 117 1221
spec 1608 17 1609
= 726 132
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
= 623 5
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1620 424
spec 882 17 1221
spec 1621 117 1622
spec 194 1 1221
spec 193 5 1624
imp 1341 191
imp 1120 1626
imp 1467 191
imp 1272 1628
all 1629
= 7 425
imp 1631 89
all 1632
imp 1633 89
= 726 1362
imp 1635 89
all 1636
imp 1637 89
+ 1367 117
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1359 1647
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
imp 1658 191
imp 1034 1659
all 1660
all 1661
imp 1634 1662
imp 305 1663
spec 1165 117 1221
spec 1664 17 1665
= 292 221
imp 1667 89
all 1668
imp 1669 89
= 222 5
imp 1671 89
all 1672
imp 1673 89
imp 1674 305
imp 1670 1675
imp 113 305
imp 301 1677
all 1678
spec 130 51 1221
spec 1679 221 1680
spec 1676 17 1681
spec 107 51 1221
mp 1670 1682 1683
= 222 51
imp 1685 89
all 1686
imp 1687 89
spec 186 51 1221
= 8 51
imp 1690 89
all 1691
imp 1692 89
= 222 17
imp 1694 89
all 1695
imp 1696 89
imp 113 1674
imp 1697 1698
all 1699
spec 130 221 1221
spec 1700 1 1701
spec 1699 51 1702
imp 1341 1674
imp 1200 1704
= 623 1175
imp 1706 89
all 1707
imp 1708 89
+ 1180 132
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 89
imp 1173 1718
imp 1719 89
imp 1720 89
imp 237 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 1628
all 1730
= 292 51
imp 1732 89
all 1733
imp 1734 89
spec 1664 51 1665
spec 296 0 1221
mp 1735 1736 1737
mp 1204 1738 1221
spec 1731 51 1739
spec 1705 5 1740
mp 1200 1741 1221
mp 1120 1742 1221
subst 1674 5 1 1221 1743
mp 1674 1703 1744
= 726 1175
imp 1746 89
all 1747
imp 1748 89
+ 1180 117
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 1757 89
imp 1173 1758
imp 1759 89
imp 1760 89
imp 237 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 113
imp 1120 1770
imp 1272 1770
all 1772
= 118 51
imp 1774 89
all 1775
imp 1776 89
imp 1317 1128
all 1778
all 1779
imp 696 1780
spec 1133 17 1221
spec 1781 51 1782
imp 1674 89
imp 1784 1693
spec 882 51 1221
spec 1785 17 1786
mp 1232 1787 1221
mp 1777 1783 1788
spec 1773 1 1789
spec 1771 51 1790
mp 985 1791 1221
mp 1200 1792 1221
mp 1693 1745 1793
mp 1688 1689 1794
intro 1795
dne 1796
mp 1231 1684 1797
mp 554 1666 1798
mp 1614 1799 1221
spec 1630 1 1800
spec 1627 5 1801
mp 985 1802 1221
mp 1120 1803 1221
mp 440 1625 1804
mp 1214 1805 1406
intro 1806
mp 1615 1623 1807
mp 137 1610 1808
imp 887 89
= 1413 5
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1815 1605
spec 882 117 1221
spec 1816 17 1817
= 726 5
imp 1819 89
all 1820
imp 1821 89
imp 1438 89
imp 1822 1823
spec 194 5 1221
spec 1824 1 1825
imp 1158 1822
imp 1542 1827
imp 1317 1626
all 1829
= 7 132
imp 1831 89
all 1832
imp 1833 89
imp 1034 1628
all 1835
all 1836
imp 1834 1837
imp 305 1838
spec 1165 17 1221
spec 1839 117 1840
spec 1676 117 1681
mp 1670 1842 1683
mp 1204 1843 1221
mp 420 1841 1844
mp 887 1845 1221
spec 1830 5 1846
spec 1828 1 1847
mp 1120 1848 1221
mp 985 1849 1221
mp 191 1826 1850
mp 109 1851 1221
intro 1852
mp 1810 1818 1853
mp 1596 1809 1854
intro 1855
intro 1856
intro 1857
intro 1858
gen 1859
gen 1860
gen 1861
gen 1862
mp 1213 1592 1863
intro 1864
* 51 51
spec 56 51 1221
* 51 117
s 1868
+ 1869 1
= 1870 1175
imp 1871 89
all 1872
imp 1873 89
+ 1180 1868
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1882 89
imp 1173 1883
imp 1884 89
imp 1885 89
imp 237 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 924 1894
spec 874 0 1221
spec 1895 51 1896
mp 291 1897 1221
subst 1769 1866 51 1867 1898
mp 1200 1865 1899
intro 1900
* 359 17
+ 1902 1
= 1903 5
imp 1904 89
all 1905
imp 1906 89
= 174 1902
imp 1908 89
all 1909
imp 1910 89
= 726 842
imp 1912 89
all 1913
imp 1914 89
+ 842 1
= 1916 5
imp 1917 89
all 1918
imp 1919 89
imp 1920 1822
imp 1915 1921
= 623 17
imp 1923 89
all 1924
imp 1925 89
imp 113 1619
imp 1926 1927
all 1928
spec 130 6 1221
spec 1929 257 1930
spec 1922 1 1931
= 7 842
imp 1933 89
all 1934
imp 1935 89
spec 56 5 1221
= 25 17
imp 1938 89
all 1939
imp 1940 89
= 222 359
imp 1942 89
all 1943
imp 1944 89
= 222 622
imp 1946 89
all 1947
imp 1948 89
= 1870 629
imp 1950 89
all 1951
imp 1952 89
imp 126 1953
imp 554 1954
imp 1949 1955
= 222 624
imp 1957 89
all 1958
imp 1959 89
* 51 17
s 1961
+ 1962 1
= 1963 959
imp 1964 89
all 1965
imp 1966 89
imp 113 1967
imp 301 1968
imp 1960 1969
all 1970
= 1963 153
imp 1972 89
all 1973
imp 1974 89
imp 113 1975
imp 301 1976
imp 1231 1977
all 1978
all 1979
spec 899 51 1221
spec 1980 173 1981
spec 1971 5 1982
spec 1956 5 1983
= 222 6
imp 1985 89
all 1986
imp 1987 89
imp 305 1988
spec 180 51 1221
spec 1989 17 1990
mp 554 1991 1221
mp 1945 1984 1992
imp 1158 305
spec 998 17 1221
spec 1994 5 1995
mp 1034 1996 1221
mp 301 1993 1997
spec 97 5 1221
mp 1941 1998 1999
subst 1936 223 5 1937 2000
mp 1911 1932 2001
= 174 1245
imp 2003 89
all 2004
imp 2005 89
imp 2006 276
all 2007
all 2008
* 624 132
s 2010
+ 2011 1
s 624
* 2013 5
s 2014
= 2012 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 2010
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2009 2029
imp 2030 89
imp 2031 89
imp 237 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 174 1290
imp 2041 89
all 2042
imp 2043 89
imp 2044 276
all 2045
all 2046
* 834 425
s 2048
+ 2049 1
s 834
* 2051 5
s 2052
= 2050 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 2048
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2047 2067
imp 2068 89
imp 2069 89
imp 237 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 1341 1920
imp 2078 2079
= 174 1360
imp 2081 89
all 2082
imp 2083 89
imp 2084 276
all 2085
all 2086
s 1245
* 2088 5
s 2089
= 623 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 132
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 89
imp 2087 2104
imp 2105 89
imp 2106 89
imp 237 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 1467 113
imp 2115 2116
all 2117
s 1282
= 174 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 276
all 2124
all 2125
s 1290
* 2127 5
s 2128
= 623 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 132
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2126 2143
imp 2144 89
imp 2145 89
imp 237 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 1128
all 2155
all 2156
imp 1619 2157
spec 1133 173 1221
spec 2158 117 2159
mp 1614 2160 1221
spec 2118 257 2161
spec 2080 1 2162
* 834 117
s 2164
+ 2165 1
= 2166 2053
imp 2167 89
all 2168
imp 2169 89
+ 2058 2164
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 89
imp 2047 2179
imp 2180 89
imp 2181 89
imp 237 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 1158 2190
spec 874 17 1221
spec 2191 5 2192
mp 1034 2193 1221
mp 2040 2163 2194
mp 1158 2195 1221
mp 1907 2002 2196
intro 2197
intro 2198
gen 2199
gen 2200
intro 2201
intro 2202
gen 2203
gen 2204
mp 1166 1901 2205
intro 2206
imp 197 126
imp 1080 2208
spec 1006 5 1221
spec 2209 1 2210
imp 1158 1080
imp 1542 2212
imp 1341 1003
imp 1317 2214
all 2215
imp 1387 1121
all 2217
all 2218
imp 1601 2219
spec 1126 117 1221
spec 2220 17 2221
mp 137 2222 1221
spec 2216 5 2223
spec 2213 1 2224
mp 1120 2225 1221
mp 985 2226 1221
mp 1003 2211 2227
= 0 1
imp 2229 89
imp 305 2230
spec 194 0 1221
spec 2231 1 2232
spec 1994 1 1995
mp 985 2234 1221
mp 305 2233 2235
refl 1
law 2237
subst 1214 1 0 1221 2238
mp 2229 2236 2239
intro 2240
mp 197 2228 2241
intro 2242
intro 2243
gen 2244
gen 2245
intro 2246
gen 2247
gen 2248
mp 1134 2207 2249
intro 2250
+ 784 425
= 174 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 276
all 2257
all 2258
+ 580 117
s 2260
* 2261 5
s 2262
= 623 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 132
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2259 2277
imp 2278 89
imp 2279 89
imp 237 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
+ 1282 573
= 174 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 276
all 2294
all 2295
+ 751 132
s 2297
* 2298 5
s 2299
= 726 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 117
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 89
imp 2296 2314
imp 2315 89
imp 2316 89
imp 237 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
* 132 1
= 2326 5
imp 2327 89
all 2328
imp 2329 89
imp 2325 2330
+ 1352 573
= 174 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 276
all 2337
all 2338
+ 784 132
s 2340
* 2341 5
s 2342
= 726 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 117
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2339 2357
imp 2358 89
imp 2359 89
imp 237 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
* 425 1
= 2369 5
imp 2370 89
all 2371
imp 2372 89
imp 2368 2373
all 2374
v n12
+ 2376 573
= 174 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 276
all 2382
all 2383
+ 1282 132
s 2385
* 2386 5
s 2387
= 726 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 117
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2384 2402
imp 2403 89
imp 2404 89
imp 237 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 1080
all 2414
all 2415
imp 1467 2416
spec 1085 132 1221
spec 2417 17 2418
mp 1542 2419 1221
spec 2375 1 2420
spec 2331 5 2421
= 1 536
refl 133
law 2424
subst 2423 133 117 1221 2425
subst 1578 117 133 2426 1221
mp 2288 2422 2427
mp 318 1221 2428
intro 2429
gen 2430
mp 136 1221 2431
intro 2432
dne 2433
intro 2434
intro 2435
gen 2436
gen 2437
intro 2438
gen 2439
gen 2440
mp 1127 2251 2441
intro 2442
+ 751 834
= 174 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 276
all 2449
all 2450
+ 573 622
s 2452
* 2453 5
s 2454
= 726 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 117
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2468 89
imp 2451 2469
imp 2470 89
imp 2471 89
imp 237 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 1080
all 2481
imp 1082 2482
all 2483
+ 580 0
= 174 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 276
all 2490
all 2491
+ 425 0
s 2493
* 2494 5
s 2495
= 726 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 117
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2492 2510
imp 2511 89
imp 2512 89
imp 237 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 1003
all 2522
ind 1082
imp 1438 1080
spec 1009 5 1221
spec 2525 1 2526
imp 1158 1438
imp 1437 2528
imp 1341 109
imp 1272 2530
all 2531
spec 1038 17 1221
spec 2532 5 2533
spec 2529 1 2534
mp 1034 2535 1221
= 623 1553
imp 2537 89
all 2538
imp 2539 89
+ 1558 132
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 1551 2549
imp 2550 89
imp 2551 89
imp 237 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
+ 17 0
add0 17
law 2562
subst 2560 2561 17 2563 1221
mp 985 2536 2564
mp 109 2527 2565
intro 2566
gen 2567
mp 2523 2524 2568
+ 784 580
= 174 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 276
all 2575
all 2576
+ 580 425
s 2578
* 2579 5
s 2580
= 726 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 117
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 2577 2595
imp 2596 89
imp 2597 89
imp 237 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
s 138
* 2607 1
= 5 2608
imp 2609 89
imp 2606 2610
imp 2611 89
imp 2612 89
all 2613
s 1040
= 174 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 276
all 2620
all 2621
s 1049
* 2623 5
s 2624
= 726 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 117
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
imp 2638 89
imp 2622 2639
imp 2640 89
imp 2641 89
imp 237 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
s 2570
= 174 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 276
all 2656
all 2657
s 2579
* 2659 5
s 2660
= 726 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 117
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 2658 2675
imp 2676 89
imp 2677 89
imp 237 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
+ 1282 751
= 174 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 276
all 2692
all 2693
* 2615 5
s 2695
= 726 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 117
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2694 2710
imp 2711 89
imp 2712 89
imp 237 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
+ 425 117
s 2722
* 2723 1
= 5 2724
imp 2725 89
imp 2721 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2686 2731
spec 995 140 1221
spec 2732 1 2733
+ 117 6
s 140
+ 132 173
= 2737 1
+ 5 117
+ 51 2739
= 1 2607
= 2607 1
+ 2739 51
+ 17 132
+ 2744 51
= 2745 1
+ 51 117
+ 5 2747
+ 17 292
+ 51 25
= 2749 2750
+ 117 8
+ 5 118
= 2752 2753
all 2754
spec 34 5 1221
spec 2755 51 2756
spec 2751 117 2757
+ 117 51
+ 5 2759
+ 132 51
+ 17 2761
= 2762 25
+ 1 132
= 133 2764
spec 15 117 1221
spec 2765 51 2766
refl 2760
law 2768
subst 2763 2759 2747 2767 2769
+ 2744 1
+ 17 133
= 2771 2772
= 164 2752
all 2774
spec 23 5 1221
spec 2775 117 2776
spec 2773 51 2777
subst 2746 2760 2748 2770 2778
subst 2746 2748 2740 2758 2779
s 2739
= 1 2745
+ 2739 0
s 2783
+ 2744 0
s 2785
= 2786 198
add0 2739
law 2788
refl 2784
law 2790
subst 2787 2783 2739 2789 2791
addS 2739 0
law 2793
subst 2746 2784 2781 2792 2794
refl 2743
law 2796
subst 2782 2743 2781 2795 2797
= 2607 198
spec 2765 5 2766
refl 2736
law 2801
subst 2799 140 2739 2800 2802
subst 2742 2781 2743 2798 2803
subst 2742 2743 2740 2780 2804
subst 2741 2736 2740 2805 2802
+ 51 5
+ 117 2807
+ 51 17
+ 132 2809
= 2810 1
+ 51 140
+ 51 138
= 2813 292
refl 2812
law 2815
subst 2814 140 2739 2800 2816
+ 132 292
+ 51 133
= 2818 2819
+ 425 8
+ 5 1597
= 2821 2822
all 2823
spec 34 117 1221
spec 2824 51 2825
spec 2820 5 2826
subst 2811 2812 2740 2817 2827
= 2737 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1221
spec 2832 51 2833
+ 17 51
= 1 2835
= 2835 1
+ 5 0
s 2838
s 2561
= 2840 198
add0 5
law 2842
refl 2839
law 2844
subst 2841 2838 5 2843 2845
addS 5 0
law 2847
subst 2837 2839 6 2846 2848
refl 2831
law 2850
subst 2836 2831 6 2849 2851
subst 2830 2831 2807 2834 2852
refl 2735
law 2854
subst 2829 6 2807 2853 2855
subst 2738 2808 2740 2828 2856
subst 2738 2740 2736 2806 2857
subst 2560 2735 2736 2858 1221
mp 2650 2734 2859
= 2326 17
imp 2861 89
all 2862
imp 2863 89
subst 1403 5 2608 1221 1405
* 1 2607
* 5 2723
= 2867 1
* 1 17
* 1 132
+ 2869 2870
+ 1 2871
* 2723 5
= 1 2873
= 2873 1
+ 51 2744
* 2876 1
+ 117 425
+ 51 2878
* 2879 5
= 2880 1
* 2744 1
+ 55 2882
* 2878 5
+ 223 2884
= 2885 1
+ 1 2882
+ 5 2884
= 2888 8
= 2884 1
+ 70 2326
* 425 5
+ 153 2892
= 2893 1
+ 2869 2326
* 5 117
+ 2896 2892
+ 2896 1
= 2897 2898
* 1 425
= 2369 2900
spec 66 132 1221
spec 2901 1 2902
refl 2895
law 2904
subst 2899 2326 2870 2903 2905
+ 1 2892
= 2893 2907
* 1 117
= 314 2909
spec 66 17 1221
spec 2910 1 2911
refl 2891
law 2913
subst 2908 70 2869 2912 2914
subst 2894 2895 2871 2906 2915
* 2878 1
+ 314 2369
= 2917 2918
+ 132 5
* 2920 1
+ 2326 59
= 2921 2922
all 2923
spec 80 17 1221
spec 2924 132 2925
spec 2919 1 2926
subst 2890 2891 2871 2916 2927
refl 2887
law 2929
subst 2889 2882 2871 2928 2930
+ 1 2884
= 2885 2932
spec 56 1 1221
refl 2883
law 2935
subst 2933 55 1 2934 2936
subst 2886 2887 2872 2931 2937
* 2879 1
+ 55 2917
= 2939 2940
* 2807 1
+ 55 59
= 2942 2943
all 2944
spec 80 51 1221
spec 2945 2744 2946
spec 2941 1 2947
subst 2881 2883 2872 2938 2948
= 2873 64
= 2723 1
+ 2878 51
= 2952 1
+ 51 132
+ 17 2954
+ 117 292
+ 51 118
= 2956 2957
+ 132 8
+ 5 133
= 2959 2960
all 2961
spec 34 17 1221
spec 2962 51 2963
spec 2958 132 2964
+ 425 51
+ 117 2966
= 2967 118
+ 1 425
= 1597 2969
spec 15 132 1221
spec 2970 51 2971
refl 2762
law 2973
subst 2968 2761 2954 2972 2974
+ 2878 1
+ 117 1597
= 2976 2977
+ 2920 1
= 2979 2959
all 2980
spec 23 17 1221
spec 2981 132 2982
spec 2978 51 2983
subst 2953 2762 2955 2975 2984
subst 2953 2955 2876 2965 2985
s 2744
= 1 2952
+ 2878 0
s 2989
= 2990 198
add0 2744
law 2992
refl 2786
law 2994
subst 2991 2785 2744 2993 2995
addS 2744 0
law 2997
subst 2953 2786 2987 2996 2998
refl 2745
law 3000
subst 2988 2745 2987 2999 3001
= 2723 198
spec 2970 17 2971
refl 2607
law 3005
subst 3003 138 2744 3004 3006
subst 2951 2987 2745 3002 3007
subst 2951 2745 2876 2986 3008
refl 2608
law 3010
subst 2950 2607 2876 3009 3011
subst 2875 2877 2872 2949 3012
subst 2874 2608 2872 3013 3011
* 1 2876
* 5 2879
= 3016 1
* 1 2744
+ 52 3018
* 5 51
* 5 2878
+ 3020 3021
= 3022 1
+ 1 3018
+ 5 3021
= 3025 8
* 5 118
+ 2896 59
= 3027 3028
spec 74 1 1221
spec 73 17 3030
spec 3029 132 3031
refl 3024
law 3033
subst 3026 3018 2871 3032 3034
+ 1 3021
= 3022 3036
spec 53 1 1221
refl 3019
law 3039
subst 3037 52 1 3038 3040
subst 3023 3024 2872 3035 3041
* 5 292
+ 3020 59
= 3043 3044
spec 73 51 3030
spec 3045 2744 3046
subst 3017 3019 2872 3042 3047
= 2867 59
refl 2866
law 3050
subst 3049 2607 2876 3009 3051
subst 2868 3015 2872 3048 3052
subst 2868 2872 2608 3014 3053
= 2369 17
imp 3055 89
all 3056
imp 3057 89
= 2369 69
imp 3059 89
all 3060
imp 3061 89
imp 3058 3062
* 573 1
= 3064 17
imp 3065 89
all 3066
imp 3067 89
= 3064 69
imp 3069 89
all 3070
imp 3071 89
imp 3068 3072
all 3073
spec 325 117 1221
spec 3074 1 3075
spec 3063 2607 3076
imp 2721 2373
spec 3078 1 1221
mp 2606 3079 1221
mp 2330 3077 3080
subst 2373 2866 2608 3054 3081
subst 2373 2608 5 2865 3082
intro 3083
mp 2609 1221 1221
intro 3085
intro 3086
mp 2611 1221 3087
intro 3088
dne 3089
mp 2609 3084 3090
intro 3091
mp 2606 1221 1221
intro 3093
intro 3094
mp 2611 1221 3095
intro 3096
dne 3097
mp 2606 3092 3098
intro 3099
mp 2612 3100 1221
mp 2864 1221 3101
intro 3102
gen 3103
mp 2614 2860 3104
intro 3105
dne 3106
intro 3107
gen 3108
intro 3109
gen 3110
mp 2484 2569 3111
intro 3112
gen 3113
gen 3114
mp 1086 2443 3115
intro 3116
= 623 2015
imp 3118 89
all 3119
imp 3120 89
+ 2020 132
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 3129 89
imp 2009 3130
imp 3131 89
imp 3132 89
imp 237 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 726 2015
imp 3142 89
all 3143
imp 3144 89
+ 2020 117
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 2009 3154
imp 3155 89
imp 3156 89
imp 237 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 109
imp 3141 3166
all 3167
all 3168
imp 1038 3169
all 3170
= 623 224
imp 3172 89
all 3173
imp 3174 89
+ 229 132
= 17 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 3183 89
imp 279 3184
imp 3185 89
imp 3186 89
imp 237 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 924 109
imp 3195 3196
all 3197
all 3198
ind 1038
spec 926 1 1221
mp 924 3201 1221
subst 1214 1 51 3202 2238
spec 926 5 1221
mp 3195 3204 1221
subst 1438 51 1 3203 3205
intro 3206
intro 3207
gen 3208
gen 3209
mp 3199 3200 3210
= 17 364
imp 3212 89
imp 1158 3213
imp 3214 89
imp 3215 89
all 3216
= 726 2053
imp 3218 89
all 3219
imp 3220 89
+ 2058 117
= 17 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3229 89
imp 2047 3230
imp 3231 89
imp 3232 89
imp 237 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
= 5 632
imp 3242 89
imp 1341 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3241 3248
spec 995 17 1221
spec 3249 5 3250
mp 3141 3251 1221
= 17 632
imp 3253 89
imp 1341 3254
imp 3255 89
imp 3256 89
all 3257
= 623 2053
imp 3259 89
all 3260
imp 3261 89
+ 2058 132
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 2047 3271
imp 3272 89
imp 3273 89
imp 237 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 726 2090
imp 3283 89
all 3284
imp 3285 89
+ 2095 117
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3286 3292
imp 3293 89
imp 3294 89
imp 2087 3295
imp 3296 89
imp 3297 89
imp 237 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
* 624 1
= 5 3307
imp 3308 89
imp 1467 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3306 3314
spec 995 117 1221
spec 3315 5 3316
mp 3282 3317 1221
* 624 17
= 3319 1
= 1 117
mp 3253 1221 1221
intro 3322
intro 3323
mp 3255 1221 3324
intro 3325
dne 3326
refl 17
law 3328
subst 3321 17 632 3327 3329
= 3319 3307
= 1413 1292
imp 3332 89
all 3333
imp 3334 89
+ 1297 425
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 1289 3344
imp 3345 89
imp 3346 89
imp 237 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 1467 1438
imp 3355 3356
imp 1658 109
imp 1387 3358
all 3359
spec 3360 5 1221
spec 3357 1 3361
= 117 629
imp 3363 89
imp 1272 3364
mp 1272 1221 1221
intro 3366
intro 3367
mp 3365 1221 3368
intro 3369
dne 3370
mp 1272 3362 3371
mp 1341 1221 1221
intro 3373
intro 3374
mp 3255 1221 3375
intro 3376
dne 3377
mp 1341 3372 3378
refl 629
law 3380
subst 3331 5 1 3379 3381
subst 3320 632 17 3330 3382
mp 3363 1221 1221
intro 3384
intro 3385
mp 3365 1221 3386
intro 3387
dne 3388
subst 1606 629 17 3383 3389
mp 1205 1221 3390
intro 3391
gen 3392
mp 3258 3318 3393
intro 3394
dne 3395
mp 37 1221 3396
intro 3397
gen 3398
mp 3217 3252 3399
intro 3400
dne 3401
intro 3402
intro 3403
gen 3404
gen 3405
intro 3406
gen 3407
mp 3171 3211 3408
mp 1039 3117 3409
intro 3410
spec 92 5 1221
subst 1080 5 1 1221 3412
intro 3413
gen 3414
gen 3415
mp 1010 3411 3416
intro 3417
+ 153 1
= 3419 17
imp 3420 89
all 3421
imp 3422 89
= 118 153
imp 3424 89
all 3425
imp 3426 89
= 133 151
imp 3428 89
all 3429
imp 3430 89
= 152 5
imp 3432 89
all 3433
imp 3434 89
imp 3435 696
imp 3431 3436
= 1597 17
imp 3438 89
all 3439
imp 3440 89
imp 113 1601
imp 3441 3442
all 3443
spec 130 17 1221
spec 3444 70 3445
spec 3437 5 3446
* 132 5
= 133 3448
imp 3449 89
all 3450
imp 3451 89
imp 305 3452
spec 335 17 1221
spec 3453 1 3454
imp 2230 305
imp 102 3456
spec 215 0 1221
spec 3457 1 3458
spec 102 1 1221
mp 102 3459 3460
refl 0
law 3462
subst 196 0 1 1221 3463
mp 196 1221 3464
intro 3465
mp 2230 3461 3466
mp 305 3455 3467
mp 3427 3447 3468
= 153 1
imp 3470 3435
spec 115 70 1221
spec 3471 5 3472
mp 1000 3473 1221
mp 3423 3469 3474
intro 3475
= 5 0
* 17 0
mul0 17
law 3479
= 153 314
refl 70
law 3482
subst 3481 1 0 1221 3483
subst 3470 3478 0 3480 3484
= 1 153
subst 3486 70 5 1221 3483
subst 1438 70 0 3485 3487
mp 3477 1221 3488
intro 3489
mp 197 3476 3490
mp 122 1221 3491
intro 3492
gen 3493
mp 1002 1221 3494
intro 3495
dne 3496
intro 3497
intro 3498
gen 3499
gen 3500
mp 1007 3418 3501
intro 3502
imp 951 305
all 3504
imp 998 3505
all 3506
imp 924 305
all 3508
ind 998
subst 305 51 1 3203 1737
intro 3511
gen 3512
mp 3509 3510 3513
= 5 364
imp 3515 89
imp 1158 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3165 3521
spec 995 5 1221
spec 3522 1 3523
mp 951 3524 1221
subst 1403 5 986 1221 1405
= 292 359
imp 3527 89
all 3528
imp 3529 89
= 292 622
imp 3531 89
all 3532
imp 3533 89
= 292 629
imp 3535 89
all 3536
imp 3537 89
imp 305 3538
imp 3534 3539
spec 312 173 1221
spec 3540 1 3541
spec 296 17 1221
mp 3530 3542 3543
spec 1994 1 1221
mp 985 3545 1221
mp 305 3544 3546
subst 305 986 5 3526 3547
intro 3548
mp 987 1221 1221
intro 3550
intro 3551
mp 989 1221 3552
intro 3553
dne 3554
mp 987 3549 3555
intro 3556
mp 985 1221 1221
intro 3558
intro 3559
mp 989 1221 3560
intro 3561
dne 3562
mp 985 3557 3563
intro 3564
mp 990 3565 1221
mp 301 1221 3566
intro 3567
gen 3568
mp 992 3525 3569
intro 3570
dne 3571
intro 3572
gen 3573
intro 3574
gen 3575
mp 3507 3514 3576
mp 999 3503 3577
intro 3578
imp 3217 89
= 117 632
imp 3581 89
imp 1341 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
s 3319
= 7 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 5
= 117 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
imp 3601 89
all 3602
= 425 249
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 247 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
all 3613
spec 396 5 1221
spec 3614 1 3615
spec 394 117 3616
= 132 3307
imp 3618 89
imp 1467 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
spec 3622 1 1221
= 132 230
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 228 3630
imp 3631 89
= 573 249
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 247 3637
imp 3638 89
= 573 268
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 266 3644
imp 3645 89
imp 3639 3646
imp 1090 3647
all 3648
all 3649
= 174 1095
imp 3651 89
all 3652
imp 3653 89
+ 1100 17
= 132 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 3650 3663
imp 3664 89
imp 3665 89
imp 3632 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
spec 1339 17 1221
= 222 1962
imp 3673 89
all 3674
imp 3675 89
* 1 1962
+ 3677 51
= 117 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
* 260 132
s 3686
= 259 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 257
= 425 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
imp 808 3700
imp 955 3701
all 3702
all 3703
imp 3704 3602
imp 3705 89
imp 3706 89
imp 3685 3707
imp 3708 89
spec 3669 5 1221
mp 3685 1221 1221
= 726 1290
imp 3712 89
all 3713
imp 3714 89
= 7 445
imp 3716 89
all 3717
imp 3718 89
* 1 445
+ 3720 5
= 573 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
+ 1553 1
s 359
* 3730 425
s 3731
= 3729 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 1552
= 573 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3728 3745
imp 3715 3746
* 260 573
s 3748
= 259 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 257
= 580 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
imp 589 3762
imp 2084 3763
all 3764
spec 3765 5 1221
spec 3747 1 3766
+ 580 1
= 3768 1245
imp 3769 89
all 3770
imp 3771 89
= 726 751
imp 3773 89
all 3774
imp 3775 89
+ 751 1
= 3777 5
imp 3778 89
all 3779
imp 3780 89
imp 3781 1822
imp 3776 3782
spec 1929 573 1930
spec 3783 834 3784
mp 955 3785 1221
spec 107 573 1221
mp 3772 3786 3787
mp 2006 3767 3788
mp 808 3789 1221
intro 3790
intro 3791
gen 3792
gen 3793
mp 3704 1221 3794
mp 3601 3795 1221
intro 3796
mp 3706 3711 3797
intro 3798
mp 3709 3710 3799
intro 3800
mp 3671 3672 3801
intro 3802
mp 1341 1221 3803
+ 960 1
* 2013 17
s 3806
= 3805 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 959
= 117 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
= 623 3807
imp 3821 89
all 3822
imp 3823 89
+ 3812 132
= 117 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
* 2051 117
s 3833
= 1413 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 425
= 132 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
= 7 3834
imp 3848 89
all 3849
imp 3850 89
+ 3839 5
= 132 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 1606
imp 3847 3860
* 2088 132
s 3862
= 174 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 17
= 425 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 7 3863
imp 3877 89
all 3878
imp 3879 89
+ 3868 5
= 425 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 109
imp 3876 3889
all 3890
= 174 445
imp 3892 89
all 3893
imp 3894 89
+ 3720 17
= 573 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3728 109
imp 3903 3904
all 3905
all 3906
= 580 523
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 521 3912
imp 3913 89
= 580 678
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 677 3919
imp 3920 89
imp 3921 109
imp 3914 3922
all 3923
all 3924
all 3925
spec 691 17 1221
spec 3926 5 3927
spec 3907 622 3928
spec 3891 117 3929
spec 3861 632 3930
mp 3832 3931 1221
= 1413 624
imp 3933 89
all 3934
imp 3935 89
+ 834 1
= 3937 834
imp 3938 89
all 3939
imp 3940 89
= 7 2165
imp 3942 89
all 3943
imp 3944 89
* 1 2165
+ 3946 5
= 132 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
+ 1095 1
= 3955 3834
imp 3956 89
all 3957
imp 3958 89
+ 3839 1094
= 132 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3954 3967
imp 3941 3968
imp 2006 3701
all 3970
spec 3971 132 1221
spec 3969 1 3972
spec 97 622 1221
mp 3936 3973 3974
mp 3601 3975 1221
mp 3820 3932 3976
mp 3581 3804 3977
intro 3978
mp 3584 3625 3979
intro 3980
mp 3624 1221 3981
intro 3982
gen 3983
mp 3603 3617 3984
intro 3985
dne 3986
intro 3987
mp 939 1221 1221
intro 3989
intro 3990
mp 941 1221 3991
intro 3992
dne 3993
mp 939 3988 3994
intro 3995
mp 841 1221 1221
intro 3997
intro 3998
mp 941 1221 3999
intro 4000
dne 4001
mp 841 3996 4002
intro 4003
mp 942 1221 1221
intro 4005
intro 4006
mp 944 1221 4007
intro 4008
dne 4009
mp 942 4004 4010
intro 4011
mp 237 1221 1221
intro 4013
intro 4014
mp 944 1221 4015
intro 4016
dne 4017
mp 237 4012 4018
intro 4019
mp 945 4020 1221
mp 3587 1221 4021
intro 4022
gen 4023
mp 947 1221 4024
intro 4025
dne 4026
mp 3580 1221 4027
intro 4028
gen 4029
mp 950 1221 4030
intro 4031
dne 4032
intro 4033
gen 4034
gen 4035
mp 996 3579 4036
intro 4037
= 5 51
= 17 51
= 623 1962
imp 4041 89
all 4042
imp 4043 89
+ 3677 132
= 117 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
= 7 1962
imp 4053 89
all 4054
imp 4055 89
+ 3677 5
= 117 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
= 117 1
imp 4064 4065
imp 4052 4066
= 174 1869
imp 4068 89
all 4069
imp 4070 89
* 1 1869
+ 4072 17
= 132 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
= 7 1869
imp 4081 89
all 4082
imp 4083 89
+ 4072 5
= 132 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
imp 4092 109
imp 4080 4093
all 4094
= 573 523
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 521 4100
imp 4101 89
= 573 678
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 677 4107
imp 4108 89
imp 4109 109
imp 4102 4110
all 4111
all 4112
all 4113
spec 691 5 1221
spec 4114 1 4115
spec 689 0 4116
spec 4095 17 4117
spec 4067 51 4118
mp 912 4119 1221
mp 237 4120 1221
intro 4121
mp 912 1221 1221
intro 4123
intro 4124
mp 914 1221 4125
intro 4126
dne 4127
mp 912 4122 4128
intro 4129
mp 279 1221 1221
intro 4131
intro 4132
mp 914 1221 4133
intro 4134
dne 4135
mp 279 4130 4136
intro 4137
mp 915 1221 1221
intro 4139
intro 4140
mp 917 1221 4141
intro 4142
dne 4143
mp 915 4138 4144
intro 4145
mp 917 1221 4015
intro 4147
dne 4148
mp 237 4146 4149
intro 4150
mp 918 4151 1221
mp 4040 1221 4152
intro 4153
gen 4154
mp 920 1221 4155
intro 4156
dne 4157
mp 4039 1221 4158
intro 4159
gen 4160
mp 923 1221 4161
intro 4162
dne 4163
intro 4164
gen 4165
mp 927 4038 4166
intro 4167
* 622 17
+ 4169 1
= 4170 153
imp 4171 89
all 4172
imp 4173 89
= 889 4169
imp 4175 89
all 4176
imp 4177 89
* 425 117
s 4179
+ 4180 1
* 624 117
= 4181 4182
imp 4183 89
all 4184
imp 4185 89
+ 4182 1
= 4187 5
imp 4188 89
all 4189
imp 4190 89
= 4181 5
imp 4192 89
all 4193
imp 4194 89
imp 4191 4195
imp 4186 4196
* 573 132
s 4198
+ 4199 1
= 4200 17
imp 4201 89
all 4202
imp 4203 89
= 4200 5
imp 4205 89
all 4206
imp 4207 89
imp 113 4208
imp 4204 4209
all 4210
s 153
spec 130 4212 1221
spec 4211 1552 4213
spec 4197 70 4214
+ 151 51
+ 4216 1
= 4217 4169
imp 4218 89
all 4219
imp 4220 89
= 889 4216
imp 4222 89
all 4223
imp 4224 89
+ 4179 51
= 4181 4226
imp 4227 89
all 4228
imp 4229 89
+ 4226 1
= 4231 5
imp 4232 89
all 4233
imp 4234 89
imp 4235 4195
imp 4230 4236
+ 153 51
spec 4211 4238 4213
spec 4237 1552 4239
= 4212 4238
= 888 1
imp 4242 4195
spec 115 4212 1221
spec 4243 4238 4244
+ 51 2896
= 1 4216
= 4216 1
+ 2896 51
* 17 132
+ 4250 1
+ 1 4250
= 4251 4252
spec 15 2896 1221
spec 4253 51 4254
+ 1 51
= 4216 4256
= 2326 2870
spec 66 117 1221
spec 4258 5 4259
refl 4238
law 4261
subst 4257 153 2896 4260 4262
subst 4248 4249 4246 4255 4263
subst 4247 4238 4246 4264 4262
s 2896
+ 4250 51
= 1 4267
= 4267 1
+ 2896 0
s 4270
+ 4250 0
s 4272
= 4273 198
add0 2896
law 4275
refl 4271
law 4277
subst 4274 4270 2896 4276 4278
addS 2896 0
law 4280
subst 4269 4271 4266 4279 4281
refl 4249
law 4283
subst 4268 4249 4266 4282 4284
= 888 198
refl 4212
law 4287
subst 4286 153 2896 4260 4288
subst 4242 4266 4249 4285 4289
subst 4242 4249 4246 4255 4290
subst 4242 4246 4238 4265 4291
mp 4241 4245 4292
mp 4225 4240 4293
+ 151 17
+ 4295 1
= 4296 4169
imp 4297 89
all 4298
imp 4299 89
= 4217 4295
imp 4301 89
all 4302
imp 4303 89
+ 4179 117
= 4231 4305
imp 4306 89
all 4307
imp 4308 89
+ 4305 1
= 4310 5
imp 4311 89
all 4312
imp 4313 89
imp 4314 4235
imp 4309 4315
+ 4198 51
+ 4317 1
= 4318 17
imp 4319 89
all 4320
imp 4321 89
= 4318 5
imp 4323 89
all 4324
imp 4325 89
imp 113 4326
imp 4322 4327
all 4328
+ 153 5
spec 130 4238 1221
spec 4329 4330 4331
spec 4316 1552 4332
= 152 151
imp 4334 89
all 4335
imp 4336 89
+ 4179 1
= 4338 4179
imp 4339 89
all 4340
imp 4341 89
+ 4179 5
= 4231 4343
imp 4344 89
all 4345
imp 4346 89
imp 305 4347
imp 4342 4348
+ 4198 1
= 4350 4198
imp 4351 89
all 4352
imp 4353 89
+ 4198 17
+ 4355 1
+ 4198 5
= 4356 4357
imp 4358 89
all 4359
imp 4360 89
imp 113 4361
imp 4354 4362
all 4363
* 580 425
+ 4365 1
= 4366 117
imp 4367 89
all 4368
imp 4369 89
+ 4365 17
+ 4371 1
= 4372 140
imp 4373 89
all 4374
imp 4375 89
imp 113 4376
imp 4370 4377
all 4378
all 4379
spec 149 153 1221
spec 4380 153 4381
spec 4364 51 4382
spec 4349 5 4383
spec 97 153 1221
mp 4337 4384 4385
mp 301 4386 1221
mp 4304 4333 4387
= 4330 1552
= 4295 1
imp 4390 4314
spec 115 4330 1221
spec 4391 1552 4392
+ 5 2896
= 1 4169
= 4169 1
* 2747 5
* 2954 17
= 4398 1
+ 223 153
+ 1961 151
= 4401 1
+ 5 153
+ 17 151
= 4404 25
refl 4403
law 4406
subst 4405 153 2896 4260 4407
+ 1 151
= 4401 4409
refl 4400
law 4411
subst 4410 223 5 1937 4412
subst 4402 4403 4394 4408 4413
* 2954 1
+ 55 2326
= 4415 4416
spec 2945 117 2946
spec 4417 5 4418
subst 4399 4400 4394 4414 4419
= 4169 2869
= 622 1
= 1 2761
= 2761 1
+ 117 0
s 4425
+ 132 0
s 4427
= 4428 198
add0 117
law 4430
refl 4426
law 4432
subst 4429 4425 117 4431 4433
addS 117 0
law 4435
subst 4424 4426 359 4434 4436
refl 2759
law 4438
subst 4423 2759 359 4437 4439
subst 4422 2759 2747 2767 4440
refl 1552
law 4442
subst 4421 359 2747 4441 4443
subst 4396 4397 4394 4420 4444
subst 4395 1552 4394 4445 4443
+ 2896 5
spec 4253 5 4254
= 4295 42
refl 4330
law 4450
subst 4449 153 2896 4260 4451
subst 4390 4447 4394 4448 4452
subst 4390 4394 1552 4446 4453
mp 4389 4393 4454
mp 4300 4388 4455
mp 4221 4294 4456
mp 4178 4215 4457
= 1413 132
imp 4459 89
all 4460
imp 4461 89
= 4187 3448
imp 4463 89
all 4464
imp 4465 89
imp 126 4466
imp 4462 4467
= 3937 425
imp 4469 89
all 4470
imp 4471 89
* 834 17
+ 4473 1
= 4474 2892
imp 4475 89
all 4476
imp 4477 89
imp 113 4478
imp 4472 4479
all 4480
+ 1245 1
= 4482 117
imp 4483 89
all 4484
imp 4485 89
* 1245 17
+ 4487 1
= 4488 153
imp 4489 89
all 4490
imp 4491 89
imp 113 4492
imp 4486 4493
all 4494
all 4495
spec 162 359 1221
spec 4496 17 4497
spec 4481 5 4498
spec 4468 1 4499
mp 887 4500 1221
mp 113 4501 1221
mp 4174 4458 4502
intro 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
gen 4509
mp 900 4168 4510
intro 4511
imp 209 89
spec 620 1 1221
spec 619 5 4514
mp 4513 4515 1221
mp 191 1221 4516
intro 4517
dne 4518
intro 4519
gen 4520
gen 4521
mp 883 4512 4522
intro 4523
imp 951 89
all 4525
imp 4526 89
imp 878 4527
all 4528
imp 924 89
all 4530
imp 4531 89
ind 878
spec 4530 51 1221
mp 291 4534 1221
intro 4535
mp 4532 4533 4536
imp 3165 89
all 4538
imp 4539 89
spec 4538 58 1221
s 4182
+ 4542 1
= 4543 2015
imp 4544 89
all 4545
imp 4546 89
+ 2020 4182
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 89
imp 2009 4556
imp 4557 89
imp 4558 89
imp 237 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 985 4567
spec 874 5 1221
spec 4568 1 4569
mp 833 4570 1221
mp 872 4541 4571
intro 4572
mp 4540 1221 4573
intro 4574
gen 4575
mp 877 1221 4576
intro 4577
dne 4578
intro 4579
gen 4580
mp 4529 4537 4581
mp 879 4524 4582
intro 4583
= 7 442
imp 4585 89
all 4586
imp 4587 89
* 1 442
+ 4589 5
= 573 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 256
imp 2044 4598
all 4599
all 4600
imp 4601 89
imp 2066 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 589 256
imp 2084 4610
all 4611
all 4612
imp 4613 89
imp 3294 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
= 784 753
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 750 4627
imp 4628 89
imp 4629 256
imp 744 4630
all 4631
all 4632
imp 4633 89
imp 740 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
all 4642
all 4643
spec 776 5 1221
spec 4644 1 4645
spec 774 359 4646
spec 4622 1902 4647
* 1245 573
s 4649
+ 4650 1
= 4651 2090
imp 4652 89
all 4653
imp 4654 89
+ 2095 4649
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 4663 89
imp 2087 4664
imp 4665 89
imp 4666 89
imp 237 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
* 1290 580
s 4676
+ 4677 1
= 4678 2129
imp 4679 89
all 4680
imp 4681 89
+ 2134 4676
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4690 89
imp 2126 4691
imp 4692 89
imp 4693 89
imp 237 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
= 117 230
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 228 4707
imp 4708 89
= 425 268
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 266 4714
imp 4715 89
imp 3610 4716
imp 2084 4717
all 4718
all 4719
= 117 4656
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4655 4725
imp 4726 89
imp 4727 89
imp 4720 4728
imp 4729 89
imp 4730 89
imp 4709 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
spec 4700 5 1221
spec 4734 1 1221
= 222 1869
imp 4739 89
all 4740
imp 4741 89
+ 4072 51
= 132 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
= 292 834
imp 4751 89
all 4752
imp 4753 89
= 292 1245
imp 4755 89
all 4756
imp 4757 89
* 51 132
s 4759
= 7 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 5
= 425 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
imp 4773 4064
imp 4758 4774
spec 4600 0 1221
spec 4775 51 4776
spec 296 425 1221
mp 4754 4777 4778
mp 4750 4779 1221
mp 237 1221 4780
= 5 580
imp 4782 89
* 260 425
s 4784
= 259 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 257
= 573 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
+ 260 1
= 4799 1290
imp 4800 89
all 4801
imp 4802 89
+ 3730 1
= 4804 1360
imp 4805 89
all 4806
imp 4807 89
* 3730 573
s 4809
= 7 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 5
= 580 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
* 3730 132
s 4824
= 7 4825
imp 4826 89
all 4827
imp 4828 89
* 1 4825
+ 4830 5
= 425 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4829 4836
imp 4837 89
imp 4823 4838
imp 4808 4839
imp 760 4597
imp 2123 4841
all 4842
spec 4843 6 1221
spec 4840 58 4844
= 4804 6
imp 4846 89
all 4847
imp 4848 89
imp 1822 4849
spec 180 6 1221
spec 4850 580 4851
mp 1090 4852 1221
mp 4803 4845 4853
= 726 784
imp 4855 89
all 4856
imp 4857 89
* 359 573
s 4859
= 7 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 5
= 580 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
= 3729 4810
imp 4874 89
all 4875
imp 4876 89
+ 4815 1552
= 580 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4877 4883
imp 4884 89
imp 4873 4885
imp 4858 4886
* 260 580
s 4888
= 259 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 257
= 751 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 760 4902
imp 1286 4903
all 4904
spec 4905 5 1221
spec 4887 1 4906
mp 1090 4907 1221
all 4843
s 1352
= 174 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 794
all 4915
all 4916
= 726 1360
imp 4918 89
all 4919
imp 4920 89
imp 685 4873
imp 4921 4922
imp 4917 4923
s 2376
= 174 4925
imp 4926 89
all 4927
imp 4928 89
* 173 784
s 4930
= 7 4931
imp 4932 89
all 4933
imp 4934 89
* 1 4931
+ 4936 5
= 1282 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4935 4942
imp 4943 89
imp 4944 760
imp 4929 4945
all 4946
all 4947
imp 4597 760
imp 2123 4949
imp 4948 4950
all 4951
* 173 1282
s 4953
= 7 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 5
= 1352 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
imp 4967 793
imp 572 4968
all 4969
all 4970
imp 589 793
imp 801 4972
imp 4971 4973
all 4974
all 4975
* 173 1352
s 4977
= 7 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 5
= 2376 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
= 1282 582
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 579 4996
imp 4997 89
imp 4991 4998
imp 572 4999
all 5000
all 5001
= 751 704
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 702 5007
imp 5008 89
imp 5009 4944
imp 801 5010
imp 5002 5011
all 5012
all 5013
all 5014
* 173 2376
s 5016
= 7 5017
imp 5018 89
all 5019
imp 5020 89
v n13
* 1 5017
+ 5023 5
= 5022 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5021 5029
imp 5030 89
imp 5031 589
imp 572 5032
all 5033
all 5034
imp 808 4967
imp 801 5036
imp 5035 5037
all 5038
all 5039
all 5040
all 5041
v n14
= 5043 786
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 783 5048
imp 5049 89
imp 5050 589
imp 572 5051
all 5052
all 5053
= 2376 582
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 579 5059
imp 5060 89
imp 808 5061
imp 801 5062
imp 5054 5063
all 5064
all 5065
all 5066
all 5067
all 5068
spec 817 425 1221
spec 5069 132 5070
spec 5042 117 5071
spec 5015 17 5072
spec 4976 1245 5073
spec 4952 5 5074
spec 4924 1 5075
mp 4909 5076 1221
mp 2044 5077 1221
mp 256 5078 1221
mp 4597 4908 5079
mp 4798 4854 5080
intro 5081
= 25 751
imp 5083 89
all 5084
imp 5085 89
imp 1823 1822
imp 126 5087
spec 215 5 1221
spec 5088 580 5089
= 726 6
imp 5091 89
all 5092
imp 5093 89
imp 5094 126
spec 328 5 1221
spec 5095 580 5096
mp 2044 5097 1221
mp 5086 5090 5098
mp 4783 5099 1221
mp 1090 5082 5100
mp 275 1221 5101
intro 5102
* 6 17
s 5104
+ 5105 1
s 6
* 5107 132
s 5108
= 5106 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 5104
= 425 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
subst 1403 5 580 1221 1405
+ 1362 1
s 1360
* 5125 132
s 5126
= 5124 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 1361
= 425 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
* 1290 117
s 5141
= 7 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 5
= 132 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
= 4482 5142
imp 5156 89
all 5157
imp 5158 89
+ 5147 580
= 132 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
+ 1290 1
* 1360 132
s 5169
= 5168 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 751
= 425 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
= 7 5170
imp 5184 89
all 5185
imp 5186 89
+ 5175 5
= 425 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5187 5193
imp 5194 89
= 580 1
imp 5195 5196
imp 5183 5197
* 2119 425
s 5199
= 174 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 17
= 573 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
= 7 5200
imp 5214 89
all 5215
imp 5216 89
+ 5205 5
= 573 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5217 5223
imp 5224 89
imp 5225 109
imp 5213 5226
all 5227
= 174 4860
imp 5229 89
all 5230
imp 5231 89
+ 4865 17
= 580 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 4873 109
imp 5240 5241
all 5242
all 5243
= 751 523
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 521 5249
imp 5250 89
= 751 678
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 677 5256
imp 5257 89
imp 5258 109
imp 5251 5259
all 5260
all 5261
all 5262
spec 691 117 1221
spec 5263 17 5264
spec 5244 580 5265
spec 5228 573 5266
spec 5198 1 5267
* 1290 425
s 5269
= 4482 5270
imp 5271 89
all 5272
imp 5273 89
* 1 5270
+ 5275 580
= 573 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5274 5281
imp 5282 89
= 5168 1290
imp 5284 89
all 5285
imp 5286 89
+ 1360 1
= 5288 1360
imp 5289 89
all 5290
imp 5291 89
* 1360 573
s 5293
= 7 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 5
= 580 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
imp 5307 5195
imp 5292 5308
spec 4843 580 1221
spec 5309 573 5310
spec 97 1245 1221
mp 5287 5311 5312
mp 5283 5313 1221
mp 5167 5268 5314
= 174 486
imp 5316 89
all 5317
imp 5318 89
* 1 486
+ 5320 17
= 425 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
subst 5328 5 580 1221 1221
mp 5155 5315 5329
subst 5140 573 1 5330 1221
subst 5122 580 5 5123 5331
mp 275 1221 5332
intro 5333
mp 4783 5103 5334
intro 5335
dne 5336
intro 5337
intro 5338
gen 5339
gen 5340
mp 2047 1221 5341
mp 2066 5342 1221
intro 5343
mp 2069 4781 5344
intro 5345
mp 2072 4738 5346
intro 5347
mp 4736 4737 5348
intro 5349
intro 5350
mp 4601 1221 1221
intro 5352
intro 5353
mp 4603 1221 5354
intro 5355
dne 5356
mp 4601 5351 5357
intro 5358
mp 2066 1221 1221
intro 5360
intro 5361
mp 4603 1221 5362
intro 5363
dne 5364
mp 2066 5359 5365
intro 5366
mp 4604 5367 1221
mp 4702 1221 5368
intro 5369
gen 5370
mp 4606 1221 5371
intro 5372
dne 5373
mp 4675 1221 5374
intro 5375
gen 5376
mp 4609 4648 5377
intro 5378
dne 5379
intro 5380
mp 740 1221 1221
intro 5382
intro 5383
mp 823 1221 5384
intro 5385
dne 5386
mp 740 5381 5387
intro 5388
mp 821 1221 1221
intro 5390
intro 5391
mp 823 1221 5392
intro 5393
dne 5394
mp 821 5389 5395
intro 5396
mp 824 1221 1221
intro 5398
intro 5399
mp 826 1221 5400
intro 5401
dne 5402
mp 824 5397 5403
intro 5404
mp 826 1221 4015
intro 5406
dne 5407
mp 237 5405 5408
intro 5409
mp 827 5410 1221
mp 2078 1221 5411
intro 5412
gen 5413
mp 829 1221 5414
intro 5415
dne 5416
mp 2040 1221 5417
intro 5418
gen 5419
mp 832 1221 5420
intro 5421
dne 5422
intro 5423
gen 5424
gen 5425
mp 875 4584 5426
intro 5427
* 359 580
s 5429
= 7 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 5
= 751 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
all 5444
imp 793 89
all 5446
imp 5447 89
= 1282 249
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 247 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
all 5458
spec 396 573 1221
spec 5459 425 5460
spec 5448 5 5461
= 174 5430
imp 5463 89
all 5464
imp 5465 89
+ 5435 17
= 751 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
* 622 751
s 5475
= 7 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 5
= 784 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
* 622 573
s 5490
= 174 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 17
= 580 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
= 7 5491
imp 5505 89
all 5506
imp 5507 89
+ 5496 5
= 580 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 109
imp 5504 5517
* 624 580
s 5519
= 174 5520
imp 5521 89
all 5522
imp 5523 89
* 1 5520
+ 5525 17
= 751 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5524 5531
imp 5532 89
= 7 5520
imp 5534 89
all 5535
imp 5536 89
+ 5525 5
= 751 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 109
imp 5533 5546
all 5547
* 359 751
s 5549
= 174 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 17
= 784 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
= 7 5550
imp 5564 89
all 5565
imp 5566 89
+ 5555 5
= 784 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 109
imp 5563 5576
all 5577
all 5578
= 1282 523
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 521 5584
imp 5585 89
= 1282 678
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 677 5591
imp 5592 89
imp 5593 109
imp 5586 5594
all 5595
all 5596
all 5597
spec 691 425 1221
spec 5598 132 5599
spec 5579 17 5600
spec 5548 1 5601
spec 5518 5 5602
= 623 425
imp 5604 89
all 5605
imp 5606 89
imp 5489 5516
imp 5607 5608
imp 744 4945
all 5610
spec 5611 17 1221
spec 5609 1 5612
mp 1614 5613 1221
mp 5443 5614 1221
mp 3728 5603 5615
mp 3903 5616 1221
subst 5489 1 5 5617 1221
mp 5474 1221 5618
intro 5619
gen 5620
mp 5445 5462 5621
intro 5622
dne 5623
intro 5624
intro 5625
intro 5626
gen 5627
gen 5628
gen 5629
gen 5630
gen 5631
gen 5632
gen 5633
mp 818 5428 5634
intro 5635
imp 424 344
imp 305 5637
all 5638
+ 425 17
+ 5640 1
= 5641 5
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 305 5649
imp 5650 89
imp 5651 89
all 5652
+ 573 117
+ 5654 1
= 5655 5
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 347 5660
imp 5661 89
imp 5662 89
imp 305 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
spec 357 118 1221
spec 5668 5 5669
imp 793 256
imp 955 5671
all 5672
all 5673
imp 5674 89
imp 1022 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 760 711
imp 744 5684
all 5685
all 5686
imp 5687 89
all 5688
imp 1605 344
imp 305 5690
all 5691
+ 573 1
= 5693 5
imp 5694 89
all 5695
imp 5696 89
imp 793 711
imp 955 5698
all 5699
all 5700
imp 5701 89
all 5702
imp 5703 89
imp 5697 5704
imp 5692 5705
imp 305 5706
= 3768 5
imp 5708 89
all 5709
imp 5710 89
imp 4944 711
imp 572 5712
all 5713
all 5714
imp 5715 89
all 5716
imp 5717 89
imp 5711 5718
imp 347 5719
imp 305 5720
all 5721
= 1352 582
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 579 5727
imp 5728 89
imp 5729 711
imp 572 5730
all 5731
all 5732
imp 5733 89
all 5734
imp 5735 89
imp 3781 5736
imp 347 5737
imp 305 5738
all 5739
all 5740
spec 724 132 1221
spec 5741 117 5742
spec 5722 17 5743
spec 5707 1 5744
mp 305 5745 1221
mp 5639 5746 1221
= 1597 5640
imp 5748 89
all 5749
imp 5750 89
= 5693 5654
imp 5752 89
all 5753
imp 5754 89
imp 5659 5697
imp 5755 5756
= 3768 17
imp 5758 89
all 5759
imp 5760 89
imp 113 5711
imp 5761 5762
all 5763
spec 130 132 1221
spec 5764 2920 5765
spec 5757 1 5766
= 2920 2920
spec 5749 5 1221
refl 2920
law 5770
mp 5768 5769 5771
intro 5772
mp 5751 5767 5773
mp 5645 5774 1221
mp 1601 5747 5775
imp 4944 256
imp 1090 5777
all 5778
all 5779
imp 5780 89
imp 1425 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
= 623 4542
imp 5790 89
all 5791
imp 5792 89
* 1 4542
+ 5794 132
= 5 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
= 132 4590
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 4588 5807
imp 5808 89
= 117 4590
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 4588 5814
imp 5815 89
imp 5809 5816
imp 955 5817
all 5818
all 5819
imp 5820 89
imp 5802 5821
imp 5822 89
imp 5823 89
all 5824
imp 1605 477
imp 305 5826
all 5827
= 8 573
imp 5829 89
all 5830
imp 5831 89
imp 5832 558
imp 305 5833
all 5834
* 834 132
s 5836
= 174 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 17
= 5 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
= 425 582
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 579 5855
imp 5856 89
imp 5857 596
imp 1090 5858
all 5859
all 5860
imp 5861 89
imp 5850 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 340 5867
imp 5835 5868
imp 554 5869
imp 340 429
imp 305 5871
all 5872
= 5 3896
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 3895 5878
imp 5879 89
= 573 753
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 750 5885
imp 5886 89
= 117 753
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 750 5892
imp 5893 89
imp 5887 5894
imp 572 5895
all 5896
all 5897
imp 5898 89
imp 5880 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 424 5904
imp 5873 5905
imp 420 5906
all 5907
spec 612 1 1221
spec 611 5 5909
spec 5908 117 5910
spec 5870 17 5911
mp 301 5912 1221
mp 5828 5913 1221
= 5655 17
imp 5915 89
all 5916
imp 5917 89
= 118 5654
imp 5919 89
all 5920
imp 5921 89
+ 580 132
= 133 5923
imp 5924 89
all 5925
imp 5926 89
+ 5923 1
= 5928 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 696
imp 5927 5933
spec 3444 5640 3445
spec 5934 5 5935
+ 17 425
= 5937 5640
spec 5920 425 1221
+ 1 117
= 118 5940
spec 15 17 1221
spec 5941 425 5942
mp 5938 5939 5943
intro 5944
mp 5922 5936 5945
mp 5918 5946 1221
mp 122 5914 5947
= 3937 1247
imp 5949 89
all 5950
imp 5951 89
+ 1252 573
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 4967 256
imp 1241 5961
all 5962
all 5963
imp 5964 89
imp 5960 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
spec 5971 1 1221
imp 793 5816
imp 955 5975
all 5976
all 5977
imp 5978 89
imp 5802 5979
imp 5980 89
spec 5784 17 1221
mp 5802 1221 1221
= 425 4866
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 4864 5988
imp 5989 89
= 132 4866
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 4864 5995
imp 5996 89
imp 5990 5997
imp 3776 5998
= 425 753
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 750 6004
imp 6005 89
imp 5887 6006
imp 1241 6007
all 6008
spec 6009 5 1221
spec 5999 1 6010
mp 955 6011 1221
* 359 784
s 6013
= 7 6014
imp 6015 89
all 6016
imp 6017 89
* 1 6014
+ 6019 5
= 1282 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6018 6025
imp 6026 89
imp 6027 5990
imp 3776 6028
imp 4967 5887
imp 1241 6030
all 6031
spec 6032 5 1221
spec 6029 1 6033
mp 955 6034 1221
mp 793 6035 1221
mp 5809 6012 6036
intro 6037
intro 6038
gen 6039
gen 6040
mp 5978 5983 6041
intro 6042
mp 5981 5982 6043
intro 6044
mp 5786 5974 6045
intro 6046
intro 6047
mp 5820 1221 1221
intro 6049
intro 6050
mp 5822 1221 6051
intro 6052
dne 6053
mp 5820 6048 6054
intro 6055
intro 5983
intro 6057
mp 5822 1221 6058
intro 6059
dne 6060
mp 5802 6056 6061
intro 6062
mp 5823 6063 1221
mp 5973 1221 6064
intro 6065
gen 6066
mp 5825 5948 6067
intro 6068
dne 6069
mp 5789 1221 6070
intro 6071
gen 6072
mp 5689 5776 6073
intro 6074
dne 6075
intro 6076
mp 5645 1221 1221
intro 6078
intro 6079
mp 5647 1221 6080
intro 6081
dne 6082
mp 5645 6077 6083
intro 6084
mp 5639 1221 1221
intro 6086
intro 6087
mp 5647 1221 6088
intro 6089
dne 6090
mp 5639 6085 6091
intro 6092
mp 5648 1221 1221
intro 6094
intro 6095
mp 5650 1221 6096
intro 6097
dne 6098
mp 5648 6093 6099
intro 6100
mp 305 1221 1221
intro 6102
intro 6103
mp 5650 1221 6104
intro 6105
dne 6106
mp 305 6101 6107
intro 6108
mp 5651 6109 1221
mp 5683 1221 6110
intro 6111
gen 6112
mp 5653 5670 6113
intro 6114
dne 6115
gen 6116
gen 6117
gen 6118
gen 6119
mp 777 5636 6120
intro 6121
= 174 132
imp 6123 89
all 6124
imp 6125 89
imp 760 5816
imp 6126 6127
all 6128
all 6129
imp 6130 89
all 6131
imp 6132 89
imp 340 6133
all 6134
spec 6134 5 1221
mp 1941 6136 1999
intro 6137
= 174 622
imp 6139 89
all 6140
imp 6141 89
imp 6142 6127
all 6143
all 6144
imp 6145 89
all 6146
imp 6147 89
imp 484 6148
imp 6134 6149
all 6150
= 2 17
imp 6152 89
all 6153
imp 6154 89
imp 241 712
all 6156
all 6157
imp 6158 89
all 6159
imp 6160 89
imp 6155 6161
ind 6134
= 0 249
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 247 6168
imp 6169 89
imp 4597 6170
imp 241 6171
all 6172
all 6173
spec 6159 0 1221
= 174 17
imp 6176 89
all 6177
imp 6178 89
spec 186 5 1221
= 726 0
imp 6181 89
all 6182
imp 6183 89
imp 102 1822
imp 6184 6185
spec 1929 0 1930
spec 6186 5 6187
mp 241 6188 1221
spec 102 5 1221
mp 6155 6189 6190
mp 6179 6180 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
mp 6174 6175 6198
intro 6199
intro 6200
mp 6162 6163 6201
mp 340 1221 1221
= 174 624
imp 6204 89
all 6205
imp 6206 89
imp 793 596
imp 6207 6208
all 6209
all 6210
imp 6211 89
all 6212
imp 6213 89
imp 4873 89
all 6215
imp 760 89
all 6217
imp 6218 89
= 784 249
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 247 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
all 6229
spec 396 425 1221
spec 6230 132 6231
spec 6219 5 6232
imp 4944 5894
imp 838 6234
all 6235
all 6236
imp 6237 89
all 6238
imp 6239 89
* 622 425
s 6241
= 174 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 17
= 5 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6006 5894
imp 744 6256
all 6257
all 6258
imp 6259 89
imp 6255 6260
imp 6261 89
imp 6262 89
all 6263
= 292 425
imp 6265 89
all 6266
imp 6267 89
= 59 573
imp 6269 89
all 6270
imp 6271 89
imp 1605 6272
imp 305 6273
all 6274
* 624 573
s 6276
= 174 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 17
= 5 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
= 573 786
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 783 6295
imp 6296 89
= 117 786
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 783 6302
imp 6303 89
imp 6297 6304
imp 955 6305
all 6306
all 6307
imp 6308 89
imp 6290 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 1605 6314
imp 6275 6315
imp 6268 6316
= 292 573
imp 6318 89
all 6319
imp 6320 89
= 59 580
imp 6322 89
all 6323
imp 6324 89
imp 340 6325
imp 305 6326
all 6327
= 5 5467
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 5466 6333
imp 6334 89
= 580 4937
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 4935 6340
imp 6341 89
= 117 4937
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 4935 6347
imp 6348 89
imp 6342 6349
imp 572 6350
all 6351
all 6352
imp 6353 89
imp 6335 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 5832 6359
imp 6328 6360
imp 6321 6361
all 6362
= 751 582
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 579 6368
imp 6369 89
imp 6370 596
imp 572 6371
all 6372
all 6373
imp 6374 89
imp 568 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 340 6380
imp 561 6381
imp 554 6382
all 6383
all 6384
spec 612 5 1221
spec 6385 117 6386
spec 6363 17 6387
spec 6317 1 6388
mp 420 6389 1221
= 8 580
imp 6391 89
all 6392
imp 6393 89
imp 6394 6272
imp 305 6395
spec 6396 1 1221
mp 305 6397 1221
= 133 573
imp 6399 89
all 6400
imp 6401 89
= 25 425
imp 6403 89
all 6404
imp 6405 89
imp 1601 113
imp 6406 6407
spec 130 1 1221
spec 129 117 6409
spec 6408 425 6410
mp 424 6411 1221
mp 6402 6412 1221
mp 5832 6398 6413
intro 6414
intro 6415
gen 6416
mp 432 6390 6417
= 3768 132
imp 6419 89
all 6420
imp 6421 89
imp 3781 113
imp 5086 6423
spec 129 573 6409
spec 6424 117 6425
* 622 580
s 6427
= 7 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 5
= 751 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
= 8 751
imp 6442 89
all 6443
imp 6444 89
imp 6441 6445
= 8 784
imp 6447 89
all 6448
imp 6449 89
imp 793 6450
all 6451
= 8 1282
imp 6453 89
all 6454
imp 6455 89
imp 5455 6456
all 6457
all 6458
spec 617 573 1221
spec 6459 425 6460
spec 6452 17 6461
spec 6446 1 6462
mp 4873 6463 1221
mp 6394 6426 6464
mp 6422 6465 1221
mp 424 6418 6466
imp 4967 6304
imp 2006 6468
all 6469
all 6470
imp 6471 89
all 6472
imp 6473 89
spec 6472 1 1221
= 5 425
imp 6476 89
= 726 580
imp 6478 89
all 6479
imp 6480 89
= 573 5568
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 5567 6486
imp 6487 89
= 132 5568
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 5567 6493
imp 6494 89
imp 6488 6495
imp 6481 6496
= 425 4937
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 4935 6502
imp 6503 89
imp 6342 6504
imp 1090 6505
all 6506
spec 6507 5 1221
spec 6497 1 6508
mp 744 6509 1221
* 359 1282
s 6511
= 7 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 5
= 1352 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
imp 6525 6488
imp 6481 6526
imp 4991 6342
imp 1090 6528
all 6529
spec 6530 5 1221
spec 6527 1 6531
mp 744 6532 1221
mp 4944 6533 1221
mp 6006 6510 6534
intro 6535
= 25 573
imp 6537 89
all 6538
imp 6539 89
spec 5088 425 5089
spec 5095 425 5096
mp 838 6542 1221
mp 6540 6541 6543
mp 6477 6544 1221
mp 744 6536 6545
mp 5894 1221 6546
intro 6547
* 6 751
s 6549
= 174 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 17
= 132 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
subst 1403 5 425 1221 1405
* 834 784
s 6565
= 7 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 5
= 1282 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
* 1245 751
s 6580
= 7 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 5
= 132 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
= 623 6566
imp 6595 89
all 6596
imp 6597 89
+ 6571 132
= 1282 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
* 1245 1282
s 6607
= 1413 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 425
= 1352 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
= 7 6608
imp 6622 89
all 6623
imp 6624 89
+ 6613 5
= 1352 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 1606
imp 6621 6634
* 1290 1352
s 6636
= 174 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 17
= 2376 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
= 7 6637
imp 6651 89
all 6652
imp 6653 89
+ 6642 5
= 2376 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 109
imp 6650 6663
all 6664
* 359 2376
s 6666
= 174 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 17
= 5022 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 7 6667
imp 6681 89
all 6682
imp 6683 89
+ 6672 5
= 5022 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 109
imp 6680 6693
all 6694
all 6695
= 5043 523
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 521 6701
imp 6702 89
= 5043 678
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 677 6708
imp 6709 89
imp 6710 109
imp 6703 6711
all 6712
all 6713
all 6714
spec 691 784 1221
spec 6715 751 6716
spec 6696 425 6717
spec 6665 117 6718
spec 6635 1 6719
mp 6606 6720 1221
mp 6579 6721 1221
subst 6594 117 1 6722 1221
intro 6723
* 6 1282
s 6725
= 174 6726
imp 6727 89
all 6728
imp 6729 89
* 1 6726
+ 6731 17
= 1352 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6730 6737
imp 6738 89
= 1 573
refl 425
law 6741
subst 6740 425 5 6564 6742
subst 6739 5 425 6743 1221
mp 6579 6724 6744
subst 6563 425 5 6564 6745
mp 5894 1221 6746
intro 6747
mp 6477 6548 6748
intro 6749
dne 6750
intro 6751
intro 6752
gen 6753
gen 6754
mp 6237 6475 6755
intro 6756
intro 6757
mp 6259 1221 1221
intro 6759
intro 6760
mp 6261 1221 6761
intro 6762
dne 6763
mp 6259 6758 6764
intro 6765
mp 6255 1221 1221
intro 6767
intro 6768
mp 6261 1221 6769
intro 6770
dne 6771
mp 6255 6766 6772
intro 6773
mp 6262 6774 1221
mp 6474 1221 6775
intro 6776
gen 6777
mp 6264 6467 6778
intro 6779
dne 6780
mp 6240 1221 6781
intro 6782
gen 6783
mp 6216 6233 6784
intro 6785
dne 6786
mp 6214 1221 6787
intro 6788
gen 6789
mp 6132 6203 6790
intro 6791
dne 6792
intro 6793
= 25 173
imp 6795 89
all 6796
imp 6797 89
imp 191 113
imp 6798 6799
spec 129 198 6409
spec 6800 17 6801
spec 107 1 1221
mp 107 6802 6803
mp 484 6804 1221
mp 340 6794 6805
intro 6806
intro 6807
gen 6808
mp 6151 6202 6809
mp 6135 6138 6810
intro 6811
intro 6812
intro 6813
gen 6814
gen 6815
gen 6816
gen 6817
mp 725 6122 6818
intro 6819
+ 531 5
= 6821 425
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 677 6826
imp 6827 89
+ 531 17
= 6829 425
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 521 6834
imp 6835 89
= 726 6242
imp 6837 89
all 6838
imp 6839 89
* 6242 1
+ 6841 117
= 6842 573
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
= 7 6242
imp 6850 89
all 6851
imp 6852 89
+ 6841 5
= 6854 573
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6853 6859
imp 6860 89
imp 6861 1438
imp 6849 6862
* 6277 1
+ 6864 17
= 6865 580
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6281 6870
imp 6871 89
= 7 6277
imp 6873 89
all 6874
imp 6875 89
+ 6864 5
= 6877 580
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6876 6882
imp 6883 89
imp 6884 109
imp 6872 6885
all 6886
= 648 751
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 647 6892
imp 6893 89
= 365 751
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 363 6899
imp 6900 89
imp 6901 109
imp 6894 6902
all 6903
all 6904
spec 667 132 1221
spec 6905 242 6906
spec 6887 5 6907
spec 6863 1 6908
+ 6247 5
= 573 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6853 6915
imp 6916 89
imp 6917 6861
* 575 1
+ 6919 5
= 6920 580
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 579 6925
imp 6926 89
imp 589 6927
all 6928
= 751 249
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 247 6934
imp 6935 89
= 379 751
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 247 6941
imp 6942 89
imp 6936 6943
all 6944
all 6945
spec 672 132 1221
spec 6946 117 6947
spec 6929 17 6948
spec 6918 5 6949
mp 530 6950 1221
mp 6836 6909 6951
spec 6918 1 6949
mp 685 6953 1221
mp 6828 6952 6954
intro 6955
intro 6956
gen 6957
gen 6958
gen 6959
gen 6960
gen 6961
mp 692 6820 6962
intro 6963
mp 247 1221 1221
intro 6965
intro 6966
mp 255 1221 6967
intro 6968
dne 6969
mp 247 1221 6970
mp 253 1221 1221
intro 6972
intro 6973
mp 255 1221 6974
intro 6975
dne 6976
spec 6831 1 1221
* 489 5
+ 6979 17
= 6980 1
= 1 425
refl 132
law 6983
subst 6982 132 249 1221 6984
= 6980 42
= 531 522
spec 66 243 1221
spec 6987 1 6988
refl 379
law 6990
subst 6986 378 248 6989 6991
subst 6981 249 132 6985 6992
mp 380 6978 6993
intro 6994
mp 6833 1221 6995
intro 6996
gen 6997
mp 252 6977 6998
intro 6999
dne 7000
mp 383 6971 7001
intro 7002
intro 7003
gen 7004
gen 7005
gen 7006
gen 7007
mp 673 6964 7008
intro 7009
imp 634 89
all 7011
+ 629 17
= 630 7013
= 2764 5940
imp 7015 1273
= 2969 13
= 425 5
imp 7017 7018
all 7019
spec 46 117 1221
spec 7020 17 7021
spec 7016 629 7022
+ 3319 132
= 7024 1
= 573 1
+ 3307 117
+ 3319 117
= 7027 7028
imp 340 1438
imp 126 7030
spec 219 5 1221
spec 7031 1 7032
= 726 624
imp 7034 89
all 7035
imp 7036 89
= 623 834
imp 7038 89
all 7039
imp 7040 89
+ 959 117
= 7042 573
+ 3307 132
= 7044 573
imp 7045 209
imp 7043 7046
imp 7041 7047
= 1413 1245
imp 7049 89
all 7050
imp 7051 89
+ 1094 132
= 7053 580
* 834 1
+ 7055 425
= 7056 580
imp 7057 209
imp 7054 7058
imp 7052 7059
all 7060
= 3937 1290
imp 7062 89
all 7063
imp 7064 89
+ 1246 425
= 7066 751
* 1245 1
+ 7068 17
= 7069 751
imp 7070 209
imp 7067 7071
imp 7065 7072
all 7073
all 7074
= 623 1360
imp 7076 89
all 7077
imp 7078 89
+ 1291 117
= 7080 784
* 1290 1
+ 7082 17
= 7083 784
imp 7084 209
imp 7081 7085
imp 7079 7086
all 7087
all 7088
all 7089
= 630 1282
= 633 1282
imp 7092 209
imp 7091 7093
imp 628 7094
all 7095
all 7096
all 7097
all 7098
spec 642 425 1221
spec 7099 132 7100
spec 7090 17 7101
spec 7075 117 7102
spec 7061 1 7103
spec 7048 5 7104
mp 7037 7105 1221
mp 634 7106 1221
mp 631 7107 1221
mp 113 7033 7108
= 1413 834
imp 7110 89
all 7111
imp 7112 89
= 7024 573
= 7027 573
imp 7115 340
imp 7114 7116
imp 7113 7117
= 3937 1245
imp 7119 89
all 7120
imp 7121 89
+ 1094 425
= 7123 580
+ 7055 132
= 7125 580
imp 7126 209
imp 7124 7127
imp 7122 7128
all 7129
= 4482 1290
imp 7131 89
all 7132
imp 7133 89
+ 1246 573
= 7135 751
imp 7136 7071
imp 7134 7137
all 7138
all 7139
spec 7090 117 7101
spec 7140 17 7141
spec 7130 5 7142
spec 7118 1 7143
mp 628 7144 1221
mp 631 7145 1221
mp 634 7146 1221
mp 209 7109 7147
subst 1403 5 1 7148 1405
subst 1214 1 5 7149 2238
refl 7013
law 7151
subst 7029 5 1 7150 7152
= 1 7042
refl 633
law 7155
subst 7154 633 425 1221 7156
subst 7026 633 7013 7153 7157
subst 7025 425 7013 7158 1221
mp 7014 7023 7159
mp 1205 1221 7160
intro 7161
gen 7162
mp 7012 1221 7163
intro 7164
dne 7165
mp 37 1221 7166
intro 7167
gen 7168
mp 651 1221 7169
intro 7170
dne 7171
intro 7172
mp 659 1221 1221
intro 7174
intro 7175
mp 661 1221 7176
intro 7177
dne 7178
mp 659 7173 7179
intro 7180
mp 363 1221 1221
intro 7182
intro 7183
mp 661 1221 7184
intro 7185
dne 7186
mp 363 7181 7187
intro 7188
mp 662 7189 1221
intro 7190
mp 652 1221 1221
intro 7192
intro 7193
mp 654 1221 7194
intro 7195
dne 7196
mp 652 7191 7197
intro 7198
mp 647 1221 1221
intro 7200
intro 7201
mp 654 1221 7202
intro 7203
dne 7204
mp 647 7199 7205
intro 7206
mp 655 7207 1221
intro 7208
intro 7209
gen 7210
gen 7211
gen 7212
gen 7213
mp 668 7010 7214
intro 7215
s 7024
+ 7217 1
= 7218 7024
imp 7219 89
all 7220
imp 7221 89
spec 186 630 1221
+ 7042 1
= 7224 7024
imp 7225 89
all 7226
imp 7227 89
= 7218 7042
imp 7229 89
all 7230
imp 7231 89
+ 2164 425
s 7233
+ 7234 1
+ 4473 132
= 7235 7236
imp 7237 89
all 7238
imp 7239 89
+ 7236 1
= 7241 5
imp 7242 89
all 7243
imp 7244 89
= 7235 5
imp 7246 89
all 7247
imp 7248 89
imp 7245 7249
imp 7240 7250
* 1245 132
+ 7252 573
s 7253
+ 7254 1
= 7255 17
imp 7256 89
all 7257
imp 7258 89
= 7255 5
imp 7260 89
all 7261
imp 7262 89
imp 113 7263
imp 7259 7264
all 7265
s 630
spec 130 7267 1221
spec 7266 633 7268
spec 7251 630 7269
+ 3319 624
+ 7271 1
= 7272 7042
imp 7273 89
all 7274
imp 7275 89
= 7218 7271
imp 7277 89
all 7278
imp 7279 89
+ 2164 834
= 7235 7281
imp 7282 89
all 7283
imp 7284 89
+ 7281 1
= 7286 5
imp 7287 89
all 7288
imp 7289 89
imp 7290 7249
imp 7285 7291
+ 629 622
spec 7266 7293 7268
spec 7292 633 7294
+ 3319 622
+ 7296 1
= 7297 7271
imp 7298 89
all 7299
imp 7300 89
= 7218 7296
imp 7302 89
all 7303
imp 7304 89
+ 2164 624
= 7235 7306
imp 7307 89
all 7308
imp 7309 89
+ 7306 1
= 7311 5
imp 7312 89
all 7313
imp 7314 89
imp 7315 7249
imp 7310 7316
+ 629 359
spec 7266 7318 7268
spec 7317 7293 7319
= 7267 7318
= 7217 1
imp 7322 7249
spec 115 7267 1221
spec 7323 7318 7324
= 1 7296
addS 629 117
law 7327
refl 7318
law 7329
subst 7326 7318 7267 7328 7330
mp 7321 7325 7331
mp 7305 7320 7332
+ 3319 1
= 7334 3319
imp 7335 89
all 7336
imp 7337 89
+ 2164 1
= 7339 2164
imp 7340 89
all 7341
imp 7342 89
+ 2164 5
= 7311 7344
imp 7345 89
all 7346
imp 7347 89
imp 1814 7348
imp 7343 7349
+ 7252 1
= 7351 7252
imp 7352 89
all 7353
imp 7354 89
+ 7252 17
+ 7356 1
+ 7252 5
= 7357 7358
imp 7359 89
all 7360
imp 7361 89
imp 113 7362
imp 7355 7363
all 7364
+ 5269 1
= 7366 117
imp 7367 89
all 7368
imp 7369 89
+ 5269 17
+ 7371 1
= 7372 140
imp 7373 89
all 7374
imp 7375 89
imp 113 7376
imp 7370 7377
all 7378
all 7379
spec 149 629 1221
spec 7380 629 7381
spec 7365 359 7382
spec 7350 622 7383
spec 97 629 1221
mp 7338 7384 7385
mp 628 7386 1221
mp 7301 7333 7387
mp 7280 7295 7388
+ 959 1
= 7390 7042
imp 7391 89
all 7392
imp 7393 89
= 7272 959
imp 7395 89
all 7396
imp 7397 89
= 7286 4473
imp 7399 89
all 7400
imp 7401 89
= 4474 5
imp 7403 89
all 7404
imp 7405 89
imp 7406 7290
imp 7402 7407
+ 7252 1245
+ 7409 1
= 7410 17
imp 7411 89
all 7412
imp 7413 89
= 7410 5
imp 7415 89
all 7416
imp 7417 89
imp 113 7418
imp 7414 7419
all 7420
spec 130 7293 1221
spec 7421 632 7422
spec 7408 633 7423
* 624 173
+ 7425 1
= 7426 959
imp 7427 89
all 7428
imp 7429 89
= 7272 7425
imp 7431 89
all 7432
imp 7433 89
* 834 359
= 7286 7435
imp 7436 89
all 7437
imp 7438 89
+ 7435 1
= 7440 5
imp 7441 89
all 7442
imp 7443 89
imp 7444 7290
imp 7439 7445
* 622 6
spec 7421 7447 7422
spec 7446 632 7448
= 7293 7447
= 7271 1
imp 7451 7290
spec 115 7293 1221
spec 7452 7447 7453
= 1 7425
mulS 622 5
law 7456
refl 7447
law 7458
subst 7455 7447 7293 7457 7459
mp 7450 7454 7460
mp 7434 7449 7461
= 7440 1094
imp 7463 89
all 7464
imp 7465 89
imp 1822 7466
imp 3941 7467
= 4482 1245
imp 7469 89
all 7470
imp 7471 89
= 4488 1246
imp 7473 89
all 7474
imp 7475 89
imp 113 7476
imp 7472 7477
all 7478
= 5168 117
imp 7480 89
all 7481
imp 7482 89
* 1290 17
+ 7484 1
= 7485 153
imp 7486 89
all 7487
imp 7488 89
imp 113 7489
imp 7483 7490
all 7491
all 7492
spec 162 622 1221
spec 7493 622 7494
spec 7479 6 7495
spec 7468 1 7496
mp 3936 7497 3974
mp 191 7498 1221
mp 7430 7462 7499
mp 7398 7424 7500
= 633 633
spec 7392 17 1221
mp 7502 7503 7156
intro 7504
mp 7394 7501 7505
mp 7276 7389 7506
mp 7232 7270 7507
= 633 630
= 7042 1
imp 7510 7245
spec 115 633 1221
spec 7511 630 7512
= 1 7024
refl 630
law 7515
subst 7514 630 425 1221 7516
subst 7510 425 630 7517 1221
mp 7509 7513 7518
mp 7228 7508 7519
mp 7222 7223 7520
intro 7521
mp 191 7522 4516
intro 7523
dne 7524
intro 7525
intro 7526
intro 7527
gen 7528
gen 7529
gen 7530
gen 7531
gen 7532
gen 7533
mp 643 7216 7534
intro 7535
imp 1214 89
spec 215 1 1221
spec 214 5 7538
imp 348 340
spec 211 5 1221
spec 7540 1 7541
mp 205 7542 1221
mp 209 7539 7543
imp 1438 126
spec 115 5 1221
spec 7545 1 7546
subst 1214 1 5 1221 2238
mp 109 7547 7548
mp 113 1221 7549
intro 7550
mp 7537 7544 7551
intro 7552
gen 7553
gen 7554
mp 621 7536 7555
intro 7556
+ 5 248
= 7558 132
spec 6404 248 1221
* 5 489
+ 17 7561
= 7562 1
spec 2832 248 2833
subst 7563 249 132 6985 7564
mp 7559 7560 7565
intro 7566
mp 6406 1221 7567
intro 7568
gen 7569
mp 252 6977 7570
intro 7571
dne 7572
intro 7573
gen 7574
gen 7575
gen 7576
gen 7577
mp 618 7557 7578
intro 7579
* 6 425
s 7581
* 7582 1
* 6242 17
s 7584
= 7583 7585
imp 7586 89
all 7587
imp 7588 89
imp 1834 7589
all 7590
imp 7591 89
all 7592
imp 209 429
imp 305 7594
all 7595
* 6 573
s 7597
* 7598 1
* 4860 17
s 7600
= 7599 7601
imp 7602 89
all 7603
imp 7604 89
imp 484 7605
all 7606
imp 7607 89
all 7608
imp 7609 89
imp 7596 7610
imp 420 7611
spec 503 17 1221
spec 7612 5 7613
mp 554 7614 1221
mp 561 7615 1221
+ 6247 117
= 5 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 6840 7622
imp 7623 89
imp 760 5894
imp 744 7625
all 7626
all 7627
imp 7628 89
imp 7624 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
s 6979
* 488 425
+ 7636 17
* 7635 7637
+ 425 7638
= 7639 523
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 521 7644
imp 7645 89
* 6277 117
s 7647
* 6276 580
+ 7649 132
* 7648 7650
+ 580 7651
= 7652 582
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 579 7657
imp 7658 89
imp 589 7659
imp 572 7660
all 7661
all 7662
imp 7663 89
imp 7646 7664
imp 7665 89
s 378
* 242 132
+ 7668 5
* 7667 7669
+ 132 7670
spec 7632 7671 1221
= 25 488
imp 7673 89
all 7674
imp 7675 89
imp 126 5094
spec 180 5 1221
spec 7677 242 7678
= 133 488
imp 7680 89
all 7681
imp 7682 89
= 25 132
imp 7684 89
all 7685
imp 7686 89
= 118 425
imp 7688 89
all 7689
imp 7690 89
imp 1601 126
imp 7691 7692
= 133 17
imp 7694 89
all 7695
imp 7696 89
imp 113 696
imp 7697 7698
all 7699
spec 130 5 1221
spec 7700 117 7701
spec 7693 242 7702
mp 7687 7703 1221
+ 4759 1
= 7705 488
imp 7706 89
all 7707
imp 7708 89
= 133 4759
imp 7710 89
all 7711
imp 7712 89
* 51 425
= 1597 7714
imp 7715 89
all 7716
imp 7717 89
+ 7714 1
= 7719 5
imp 7720 89
all 7721
imp 7722 89
imp 7723 1601
imp 7718 7724
= 5693 17
imp 7726 89
all 7727
imp 7728 89
imp 113 5697
imp 7729 7730
all 7731
spec 130 117 1221
spec 7732 1868 7733
spec 7725 242 7734
= 117 1868
imp 1606 1601
spec 115 117 1221
spec 7737 1868 7738
= 1 4759
spec 56 117 1221
refl 1868
law 7742
subst 7740 1868 117 7741 7743
mp 7736 7739 7744
mp 7713 7735 7745
= 133 132
imp 7747 89
all 7748
imp 7749 89
= 7719 629
imp 7751 89
all 7752
imp 7753 89
imp 1601 7754
imp 3534 7755
= 292 624
imp 7757 89
all 7758
imp 7759 89
+ 1961 1
= 7761 959
imp 7762 89
all 7763
imp 7764 89
imp 113 7765
imp 7760 7766
all 7767
= 7761 153
imp 7769 89
all 7770
imp 7771 89
imp 113 7772
imp 554 7773
all 7774
all 7775
spec 162 51 1221
spec 7776 173 7777
spec 7768 117 7778
spec 7756 117 7779
mp 3530 7780 3543
spec 97 117 1221
mp 7750 7781 7782
mp 7709 7746 7783
mp 7683 7704 7784
mp 7676 7679 7785
mp 521 1221 7786
* 1 7669
+ 7788 132
* 7789 243
+ 7790 5
= 7671 7791
spec 7641 7789 1221
s 531
* 7794 7637
+ 425 7795
* 1 7637
+ 7797 425
* 7798 489
+ 7799 17
= 7796 7800
s 6841
* 6241 573
+ 7803 5
* 7802 7804
+ 573 7805
* 1 7804
+ 7807 573
* 7808 6242
+ 7809 5
= 7806 7810
all 7811
s 6864
* 6276 17
+ 7814 5
* 7813 7815
+ 17 7816
* 1 7815
+ 7818 17
* 7819 6277
+ 7820 5
= 7817 7821
all 7822
all 7823
spec 516 242 1221
spec 7824 132 7825
spec 7812 5 7826
spec 7801 1 7827
mp 7792 7793 7828
intro 7829
mp 7643 7787 7830
intro 7831
mp 7646 1221 7832
= 6919 7651
imp 7834 89
all 7835
imp 7836 89
* 5430 1
= 7838 5
imp 7839 89
all 7840
imp 7841 89
+ 751 5
= 7843 5467
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 5466 7848
imp 7849 89
imp 7842 7850
imp 5474 7851
+ 7803 117
* 7585 7853
= 174 5476
imp 7855 89
all 7856
imp 7857 89
+ 5481 17
= 784 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7858 7864
imp 7865 89
* 5476 1
= 7867 5
imp 7868 89
all 7869
imp 7870 89
+ 784 5
= 7872 7859
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7858 7877
imp 7878 89
imp 7871 7879
imp 7866 7880
all 7881
= 174 6014
imp 7883 89
all 7884
imp 7885 89
+ 6019 17
= 1282 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
* 6014 1
= 7895 5
imp 7896 89
all 7897
imp 7898 89
+ 1282 5
= 7900 7887
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7886 7905
imp 7906 89
imp 7899 7907
imp 7894 7908
all 7909
all 7910
= 1352 523
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 521 7916
imp 7917 89
+ 1352 5
= 7919 523
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 521 7924
imp 7925 89
imp 535 7926
imp 7918 7927
all 7928
all 7929
all 7930
spec 549 573 1221
spec 7931 425 7932
spec 7911 5 7933
spec 7882 1 7934
spec 7852 7854 7935
mp 589 7936 1221
= 6919 7648
imp 7938 89
all 7939
imp 7940 89
* 834 580
s 7942
* 7943 132
s 7944
= 7838 7945
imp 7946 89
all 7947
imp 7948 89
* 7945 5
= 7838 7950
imp 7951 89
all 7952
imp 7953 89
imp 7949 7954
= 7867 17
imp 7956 89
all 7957
imp 7958 89
= 7867 69
imp 7960 89
all 7961
imp 7962 89
imp 7959 7963
all 7964
spec 325 7582 1221
spec 7965 7585 7966
spec 7955 7853 7967
= 7 573
imp 7969 89
all 7970
imp 7971 89
* 6 580
s 7973
* 7974 1
= 7975 7945
imp 7976 89
all 7977
imp 7978 89
imp 7972 7979
spec 7980 5 1221
mp 572 7981 1221
mp 7941 7968 7982
mp 7837 7937 7983
intro 7984
intro 7985
gen 7986
gen 7987
mp 7663 7833 7988
intro 7989
mp 7666 7672 7990
intro 7991
mp 7634 1221 7992
intro 7993
gen 7994
mp 7593 7616 7995
intro 7996
dne 7997
intro 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
gen 8004
mp 613 7580 8005
intro 8006
mp 521 1221 1221
intro 8008
intro 8009
mp 529 1221 8010
intro 8011
dne 8012
mp 521 1221 8013
mp 527 1221 1221
intro 8015
intro 8016
mp 529 1221 8017
intro 8018
dne 8019
+ 573 17
= 8021 7617
imp 8022 89
all 8023
imp 8024 89
= 6841 17
imp 8026 89
all 8027
+ 6282 132
= 2260 8029
imp 8030 89
all 8031
imp 8032 89
* 8 6242
+ 8034 117
= 8021 8035
spec 8031 8 1221
* 18 6277
+ 8038 132
= 5940 8039
* 5 6242
+ 8041 117
= 1 580
refl 573
law 8044
subst 8043 573 8042 1221 8045
* 17 6277
+ 8047 132
+ 8048 1
= 8049 8039
* 6277 5
= 1 8051
refl 6841
law 8053
subst 8052 6841 17 1221 8054
subst 3321 17 6841 8055 3329
+ 8048 8051
= 8057 1
* 132 425
* 1 8059
* 5 8059
* 5 425
+ 8062 117
+ 8061 8063
+ 5 8064
+ 2900 8065
+ 8060 8066
+ 1 8067
= 1 8039
= 8039 1
+ 8061 8062
+ 5 8071
+ 2900 8072
+ 8060 8073
+ 1 8074
+ 8075 117
* 425 573
* 5 8077
* 5 573
* 17 8077
* 17 573
+ 8080 8081
+ 17 8082
+ 8079 8083
+ 8078 8084
+ 5 8085
+ 8086 132
= 8087 1
+ 8074 117
+ 1 8089
+ 8085 132
+ 5 8091
= 8092 8
= 8091 1
+ 8073 117
+ 8060 8095
+ 8084 132
+ 8078 8097
+ 8078 1
= 8098 8099
= 8097 1
+ 8072 117
+ 2900 8102
+ 8083 132
+ 8079 8104
+ 8079 1
= 8105 8106
= 8104 1
+ 8071 117
+ 5 8109
+ 8082 132
+ 17 8111
= 8112 25
+ 8082 1
+ 8081 1
+ 8080 8115
= 8114 8116
* 573 580
* 117 8118
+ 8119 5
+ 8120 1
+ 8119 8
= 8121 8122
all 8123
spec 23 8061 1221
spec 8124 8062 8125
spec 8117 117 8126
refl 8110
law 8128
subst 8113 8109 8064 8127 8129
+ 8083 1
+ 17 8114
= 8131 8132
spec 2775 8071 2776
spec 8133 117 8134
subst 8108 8110 8065 8130 8135
refl 8103
law 8137
subst 8107 8102 8065 8136 8138
+ 8084 1
+ 8079 8131
= 8140 8141
* 17 580
+ 8143 5
+ 8144 1
+ 8143 8
= 8145 8146
all 8147
spec 23 2900 1221
spec 8148 8072 8149
spec 8142 117 8150
subst 8101 8103 8066 8139 8151
refl 8096
law 8153
subst 8100 8095 8066 8152 8154
+ 8085 1
+ 8078 8140
= 8156 8157
* 17 8118
+ 8159 5
+ 8160 1
+ 8159 8
= 8161 8162
all 8163
spec 23 8060 1221
spec 8164 8073 8165
spec 8158 117 8166
subst 8094 8096 8067 8155 8167
refl 8090
law 8169
subst 8093 8089 8067 8168 8170
+ 8086 1
+ 5 8156
= 8172 8173
spec 23 1 1221
spec 22 8074 8175
spec 8174 117 8176
subst 8088 8090 8068 8171 8177
= 8039 2764
= 8038 1
+ 8059 425
+ 51 8181
* 13 8182
+ 5 17
+ 8077 573
+ 51 8185
* 8184 8186
= 8187 1
+ 8060 2900
+ 1 8189
+ 8190 8072
+ 8078 8079
+ 5 8192
+ 8193 8083
= 8194 1
+ 8189 8072
+ 1 8196
+ 8192 8083
+ 5 8198
= 8199 8
+ 8192 1
+ 8078 8106
= 8201 8202
spec 8164 2900 8165
spec 8203 8072 8204
refl 8197
law 8206
subst 8200 8196 8074 8205 8207
+ 8193 1
+ 5 8201
= 8209 8210
spec 22 8189 8175
spec 8211 8072 8212
subst 8195 8197 8075 8208 8213
* 1 8182
* 5 8182
+ 8215 8216
* 5 8186
* 17 8186
+ 8218 8219
= 8220 1
+ 8190 8216
+ 8193 8219
= 8223 8209
= 8219 1
* 5 8181
+ 3020 8226
* 17 51
* 17 8185
+ 8228 8229
= 8230 1
+ 5 8226
+ 17 8229
= 8233 25
+ 8077 1
* 17 8235
+ 8080 70
= 8236 8237
* 117 8
+ 153 314
= 8239 8240
all 8241
spec 74 5 1221
spec 8242 8059 8243
spec 8238 425 8244
refl 8232
law 8246
subst 8234 8226 8071 8245 8247
+ 1 8229
= 8230 8249
spec 53 5 1221
refl 8227
law 8252
subst 8250 3020 5 8251 8253
subst 8231 8232 8072 8248 8254
* 17 292
+ 8228 70
= 8256 8257
spec 8242 51 8243
spec 8258 8181 8259
subst 8225 8227 8072 8255 8260
refl 8222
law 8262
subst 8224 8216 8072 8261 8263
+ 1 8219
= 8220 8265
= 8218 1
* 1 8181
+ 52 8268
* 5 8185
+ 3020 8270
= 8271 1
+ 1 8268
+ 5 8270
= 8274 8
* 5 8235
+ 8078 59
= 8276 8277
spec 73 8059 3030
spec 8278 425 8279
refl 8273
law 8281
subst 8275 8268 8189 8280 8282
+ 1 8270
= 8271 8284
refl 8269
law 8286
subst 8285 52 1 3038 8287
subst 8272 8273 8190 8283 8288
spec 3045 8181 3046
subst 8267 8269 8190 8289 8290
refl 8217
law 8292
subst 8266 8215 8190 8291 8293
subst 8221 8222 8191 8264 8294
* 8184 1
+ 59 70
= 8296 8297
spec 80 1 1221
spec 79 5 8299
spec 8298 8182 8300
subst 8188 8217 8191 8295 8301
subst 8188 8191 8075 8214 8302
* 13 6242
* 8184 6277
= 8305 8296
= 6277 1
+ 8181 51
+ 8185 51
= 8309 1
+ 51 425
+ 8059 8311
+ 8077 292
+ 51 8235
= 8313 8314
+ 8118 8
+ 8118 1
+ 5 8317
= 8316 8318
all 8319
spec 34 8059 1221
spec 8320 51 8321
spec 8315 425 8322
+ 8059 2966
+ 573 51
+ 8077 8325
= 8326 8235
+ 1 573
= 5693 8328
spec 15 425 1221
spec 8329 51 8330
refl 8324
law 8332
subst 8327 2966 8311 8331 8333
+ 8185 1
+ 8077 5693
= 8335 8336
+ 8118 5
+ 8338 1
= 8339 8316
all 8340
spec 23 8059 1221
spec 8341 425 8342
spec 8337 51 8343
subst 8310 8324 8312 8334 8344
subst 8310 8312 8182 8323 8345
s 8181
= 1 8309
+ 8181 0
s 8349
+ 8185 0
s 8351
= 8352 198
add0 8181
law 8354
refl 8350
law 8356
subst 8353 8349 8181 8355 8357
addS 8181 0
law 8359
subst 8310 8350 8347 8358 8360
refl 8308
law 8362
subst 8348 8308 8347 8361 8363
= 6277 198
= 6276 1
* 2954 425
* 8311 573
= 8368 1
+ 425 8059
spec 8329 8059 8330
+ 7714 8059
* 51 573
+ 8373 8077
+ 1 8077
= 8374 8375
spec 56 425 1221
refl 8372
law 8378
subst 8376 7714 425 8377 8379
* 8311 1
+ 55 2369
= 8381 8382
spec 2945 132 2946
spec 8383 425 8384
subst 8369 8372 8370 8380 8385
subst 8369 8370 8181 8371 8386
* 1 573
= 6276 8388
= 624 1
= 1 2966
= 2966 1
= 2494 198
add0 132
law 8394
refl 4428
law 8396
subst 8393 4427 132 8395 8397
addS 132 0
law 8399
subst 8392 4428 622 8398 8400
refl 2761
law 8402
subst 8391 2761 622 8401 8403
subst 8390 2761 2954 2972 8404
refl 6241
law 8406
subst 8389 622 2954 8405 8407
subst 8366 8367 8181 8387 8408
refl 6242
law 8410
subst 8365 6241 8181 8409 8411
subst 8307 8347 8308 8364 8412
subst 8307 8308 8182 8346 8413
refl 8304
law 8415
subst 8306 6242 8182 8414 8416
= 8038 6282
spec 2832 1 2833
refl 8034
law 8420
subst 8418 8 13 8419 8421
subst 8180 8304 8183 8417 8422
subst 8180 8183 8075 8303 8423
refl 8035
law 8425
subst 8179 8034 8075 8424 8426
subst 8070 8076 8068 8178 8427
subst 8069 8035 8068 8428 8426
+ 8065 8190
+ 8081 132
+ 8080 8431
+ 17 8432
+ 8433 8193
= 8434 1
+ 2900 8064
+ 8060 8436
+ 1 8437
+ 5 8438
+ 8079 8432
+ 8078 8440
+ 5 8441
+ 17 8442
= 8443 1
+ 5 8437
+ 1 8445
+ 17 8441
+ 5 8447
= 8448 8
= 8447 1
+ 5 8436
+ 8060 8451
+ 17 8440
+ 8078 8453
= 8454 8099
+ 17 8106
+ 8079 25
= 8456 8457
spec 2755 2900 2756
spec 8458 8064 8459
refl 8452
law 8461
subst 8455 8451 8066 8460 8462
+ 17 8099
+ 8078 25
= 8464 8465
spec 2755 8060 2756
spec 8466 8436 8467
subst 8450 8452 8067 8463 8468
refl 8446
law 8470
subst 8449 8445 8067 8469 8471
spec 2755 1 2756
spec 32 8437 8473
subst 8444 8446 8068 8472 8474
+ 8064 8190
+ 5 8476
+ 8432 8193
+ 17 8478
= 8479 25
= 8478 1
+ 2900 8063
+ 8060 8482
+ 1 8483
+ 8061 8484
+ 8079 8431
+ 8078 8486
+ 5 8487
+ 8080 8488
= 8489 1
+ 8061 8483
+ 1 8491
+ 8080 8487
+ 5 8493
= 8494 8
= 8493 1
+ 8061 8482
+ 8060 8497
+ 8080 8486
+ 8078 8499
= 8500 8099
+ 8080 8106
+ 8080 1
+ 8079 8503
= 8502 8504
+ 8119 1
+ 5 8506
= 8122 8507
all 8508
spec 34 8061 1221
spec 8509 2900 8510
spec 8505 8063 8511
refl 8498
law 8513
subst 8501 8497 8436 8512 8514
+ 8080 8099
+ 8078 8503
= 8516 8517
spec 8509 8060 8510
spec 8518 8482 8519
subst 8496 8498 8437 8515 8520
refl 8492
law 8522
subst 8495 8491 8437 8521 8523
+ 8080 8
+ 5 8503
= 8525 8526
spec 8509 1 8510
spec 8527 8483 8528
subst 8490 8492 8438 8524 8529
+ 8063 8190
+ 8061 8531
+ 8431 8193
+ 8080 8533
= 8534 8503
= 8533 1
+ 2900 117
+ 8060 8537
+ 1 8538
+ 8062 8539
+ 8079 132
+ 8078 8541
+ 5 8542
+ 8081 8543
= 8544 1
+ 8062 8538
+ 1 8546
+ 8081 8542
+ 5 8548
= 8549 8
= 8548 1
+ 8062 8537
+ 8060 8552
+ 8081 8541
+ 8078 8554
= 8555 8099
+ 8081 8106
+ 8079 8115
= 8557 8558
* 117 580
+ 8560 8
+ 8560 1
+ 5 8562
= 8561 8563
all 8564
spec 34 8062 1221
spec 8565 2900 8566
spec 8559 117 8567
refl 8553
law 8569
subst 8556 8552 8482 8568 8570
+ 8081 8099
+ 8078 8115
= 8572 8573
spec 8565 8060 8566
spec 8574 8537 8575
subst 8551 8553 8483 8571 8576
refl 8547
law 8578
subst 8550 8546 8483 8577 8579
+ 8081 8
+ 5 8115
= 8581 8582
spec 8565 1 8566
spec 8583 8538 8584
subst 8545 8547 8484 8580 8585
+ 117 8190
+ 8062 8587
+ 132 8193
+ 8081 8589
= 8590 8115
= 8589 1
+ 117 8189
+ 1 8593
+ 132 8192
+ 5 8595
= 8596 8
= 8595 1
+ 117 2900
+ 8060 8599
+ 132 8079
+ 8078 8601
= 8602 8099
spec 2765 2900 2766
refl 8600
law 8605
subst 8603 8599 8537 8604 8606
+ 132 8099
+ 8078 133
= 8608 8609
spec 2824 8060 2825
spec 8610 2900 8611
subst 8598 8600 8538 8607 8612
refl 8594
law 8614
subst 8597 8593 8538 8613 8615
spec 2824 1 2825
spec 2961 8189 8617
subst 8592 8594 8539 8616 8618
refl 8588
law 8620
subst 8591 8587 8539 8619 8621
+ 8431 1
+ 8081 133
= 8623 8624
+ 8560 5
+ 8626 1
= 8627 8561
all 8628
spec 23 8062 1221
spec 8629 117 8630
spec 8625 8190 8631
subst 8536 8588 8540 8622 8632
subst 8536 8540 8484 8586 8633
refl 8532
law 8635
subst 8535 8531 8484 8634 8636
+ 8432 1
+ 8080 8623
= 8638 8639
spec 8124 8063 8125
spec 8640 8190 8641
subst 8481 8532 8485 8637 8642
subst 8481 8485 8438 8530 8643
refl 8477
law 8645
subst 8480 8476 8438 8644 8646
+ 8433 1
+ 17 8638
= 8648 8649
spec 2775 8064 2776
spec 8650 8190 8651
subst 8435 8477 8439 8647 8652
subst 8435 8439 8068 8475 8653
+ 8065 6841
+ 8433 8051
= 8656 8648
= 8051 1
* 8182 1
* 8186 5
= 8660 1
* 8181 1
+ 55 8662
* 8185 5
+ 223 8664
= 8665 1
+ 1 8662
+ 5 8664
= 8668 8
= 8664 1
* 8059 1
+ 8671 2369
* 8077 5
* 573 5
+ 8673 8674
= 8675 1
+ 8060 2369
+ 8078 8674
= 8678 8099
= 3064 8388
spec 66 425 1221
spec 8680 1 8681
refl 8677
law 8683
subst 8679 2369 2900 8682 8684
+ 1 8674
= 8675 8686
= 8673 1
* 132 2900
* 425 8079
= 8690 1
* 2870 425
* 8062 1
* 5 2369
= 8693 8694
spec 86 1 1221
spec 85 132 8696
spec 8695 425 8697
* 2326 425
* 2892 573
= 8700 8388
refl 8699
law 8702
subst 8701 2326 2870 2903 8703
= 1 8700
* 2892 1
* 425 59
= 8706 8707
* 8674 1
* 573 59
= 8709 8710
all 8711
spec 86 132 1221
spec 8712 1 8713
spec 8708 425 8714
subst 8705 8699 8689 8715 8703
subst 8691 8699 8692 8704 8716
subst 8691 8692 8060 8698 8717
* 132 2369
* 425 8674
= 8720 2369
refl 8719
law 8722
subst 8721 2369 2900 8682 8723
* 8077 1
* 425 3064
= 8725 8726
spec 8712 425 8713
spec 8727 1 8728
subst 8688 8719 8689 8724 8729
subst 8688 8689 8060 8718 8730
refl 8672
law 8732
subst 8687 8671 8060 8731 8733
subst 8676 8677 8189 8685 8734
* 8185 1
+ 8725 3064
= 8736 8737
* 8338 1
* 8118 1
+ 8740 59
= 8739 8741
all 8742
spec 80 8059 1221
spec 8743 425 8744
spec 8738 1 8745
subst 8670 8672 8189 8735 8746
refl 8667
law 8748
subst 8669 8662 8189 8747 8749
+ 1 8664
= 8665 8751
refl 8663
law 8753
subst 8752 55 1 2934 8754
subst 8666 8667 8190 8750 8755
* 8186 1
+ 55 8736
= 8757 8758
spec 2945 8181 2946
spec 8759 1 8760
subst 8661 8663 8190 8756 8761
= 8051 64
subst 8763 6242 8182 8414 8054
subst 8658 8659 8190 8762 8764
refl 8655
law 8766
subst 8657 6841 8190 8765 8767
+ 1 8051
= 8057 8769
= 8048 1
= 8048 2764
= 8047 1
= 8047 70
refl 8041
law 8775
subst 8774 6242 8182 8414 8776
subst 8773 8216 8072 8261 8777
refl 8042
law 8779
subst 8772 8041 8072 8778 8780
subst 8771 8102 8065 8136 8781
+ 8042 6841
refl 8783
law 8784
subst 8770 8042 8065 8782 8785
subst 8058 8655 8430 8768 8786
subst 8058 8430 8068 8654 8787
subst 8058 8068 8035 8429 8788
subst 8050 6841 17 8056 8789
subst 8040 8042 573 8046 8790
mp 8036 8037 8791
intro 8792
mp 8033 1221 8793
intro 8794
gen 8795
mp 8028 1221 8796
intro 8797
dne 8798
mp 8025 1221 8799
intro 8800
gen 8801
mp 526 8020 8802
intro 8803
dne 8804
mp 540 8014 8805
intro 8806
intro 8807
intro 8808
gen 8809
gen 8810
gen 8811
gen 8812
gen 8813
mp 550 8007 8814
intro 8815
* 132 117
+ 8817 17
* 727 8818
+ 117 8819
= 8820 1
* 1 2896
* 17 117
* 1 8823
* 117 117
* 17 8825
* 1 8826
+ 17 8823
+ 5 8828
+ 8827 8829
+ 8824 8830
+ 8822 8831
+ 64 8832
* 5 8818
+ 8834 117
* 8835 622
+ 8836 17
= 1 8837
= 8837 1
+ 8827 8828
+ 8824 8840
+ 8822 8841
+ 64 8842
+ 8843 5
* 5 17
* 5 4250
* 117 132
* 5 8847
* 132 132
* 117 8849
* 5 8850
+ 117 8847
+ 8851 8852
+ 8848 8853
+ 8846 8854
+ 8845 8855
+ 8856 17
= 8857 1
+ 8842 5
+ 64 8859
+ 8855 17
+ 8845 8861
+ 8845 1
= 8862 8863
= 8861 1
+ 8841 5
+ 8822 8866
+ 8854 17
+ 8846 8868
+ 8846 1
= 8869 8870
= 8868 1
+ 8840 5
+ 8824 8873
+ 8853 17
+ 8848 8875
+ 8848 1
= 8876 8877
= 8875 1
+ 8828 5
+ 8827 8880
+ 8852 17
+ 8851 8882
+ 8851 1
= 8883 8884
= 8882 1
+ 5 8823
+ 17 8887
+ 117 25
+ 17 118
= 8889 8890
spec 2962 5 2963
spec 8891 8823 8892
+ 8823 5
+ 17 8894
+ 8847 17
+ 117 8896
= 8897 118
+ 8847 1
+ 1 8847
= 8899 8900
spec 15 8823 1221
spec 8901 5 8902
refl 8895
law 8904
subst 8898 8894 8887 8903 8905
+ 8852 1
+ 117 8899
= 8907 8908
spec 2981 8823 2982
spec 8909 5 8910
subst 8886 8895 8888 8906 8911
subst 8886 8888 8829 8893 8912
refl 8881
law 8914
subst 8885 8880 8829 8913 8915
+ 8853 1
+ 8851 8907
= 8917 8918
* 425 425
* 132 8920
* 17 8921
+ 8922 5
+ 8923 1
+ 8922 8
= 8924 8925
all 8926
spec 23 8827 1221
spec 8927 8828 8928
spec 8919 5 8929
subst 8879 8881 8830 8916 8930
refl 8874
law 8932
subst 8878 8873 8830 8931 8933
+ 8854 1
+ 8848 8917
= 8935 8936
* 17 8059
+ 8938 5
+ 8939 1
+ 8938 8
= 8940 8941
all 8942
spec 23 8824 1221
spec 8943 8840 8944
spec 8937 5 8945
subst 8872 8874 8831 8934 8946
refl 8867
law 8948
subst 8871 8866 8831 8947 8949
+ 8855 1
+ 8846 8935
= 8951 8952
* 117 425
* 17 8954
+ 8955 5
+ 8956 1
+ 8955 8
= 8957 8958
all 8959
spec 23 8822 1221
spec 8960 8841 8961
spec 8953 5 8962
subst 8865 8867 8832 8950 8963
refl 8860
law 8965
subst 8864 8859 8832 8964 8966
+ 8856 1
+ 8845 8951
= 8968 8969
+ 8894 1
+ 8823 8
= 8971 8972
all 8973
spec 23 64 1221
spec 8974 8842 8975
spec 8970 5 8976
subst 8858 8860 8833 8967 8977
= 8837 42
= 8836 1
+ 8824 17
+ 64 8981
* 8982 2747
+ 8848 117
+ 8845 8984
* 8985 2954
= 8986 1
+ 64 8822
+ 8988 8841
+ 8845 8846
+ 8990 1
+ 8845 8870
= 8991 8992
spec 8974 8822 8975
spec 8993 8841 8994
* 64 2747
* 8981 2747
+ 8996 8997
* 8845 2954
* 8984 2954
+ 8999 9000
= 9001 1
+ 8988 8997
+ 8990 9000
= 9004 8991
= 9000 1
+ 8824 8827
+ 9007 8828
+ 8848 8851
+ 9009 1
+ 8848 8884
= 9010 9011
spec 8943 8827 8944
spec 9012 8828 9013
* 8824 2747
* 17 2747
+ 9015 9016
* 8848 2954
* 117 2954
+ 9018 9019
= 9020 1
+ 9007 9016
+ 9009 9019
= 9023 9010
= 9019 1
+ 8228 8823
* 117 51
+ 9027 8847
= 9028 8900
spec 53 17 1221
refl 9026
law 9031
subst 9029 8228 17 9030 9032
* 117 292
+ 9027 314
= 9034 9035
* 132 8
+ 3448 2326
= 9037 9038
all 9039
spec 74 17 1221
spec 9040 51 9041
spec 9036 117 9042
subst 9025 9026 8828 9033 9043
refl 9022
law 9045
subst 9024 9016 8828 9044 9046
+ 1 9019
= 9020 9048
= 9018 1
* 8824 51
* 8824 117
+ 9051 9052
* 8848 51
* 8848 132
+ 9054 9055
= 9056 1
+ 8824 9052
+ 8848 9055
= 9059 8877
= 9055 1
* 8823 117
* 1 9062
* 8847 132
* 5 9064
= 9065 59
* 8847 1
* 117 2326
= 9067 9068
* 3448 1
* 132 59
= 9070 9071
all 9072
spec 86 17 1221
spec 9073 117 9074
spec 9069 117 9075
refl 9063
law 9077
subst 9066 9062 8826 9076 9078
* 8848 1
* 5 9067
= 9080 9081
spec 85 8823 8696
spec 9082 117 9083
subst 9061 9063 8827 9079 9084
refl 9058
law 9086
subst 9060 9052 8827 9085 9087
+ 1 9055
= 9056 9089
spec 53 8824 1221
refl 9053
law 9092
subst 9090 9051 8824 9091 9093
subst 9057 9058 9007 9088 9094
* 8848 292
+ 9054 9080
= 9096 9097
* 8938 8
* 8938 5
* 8938 1
+ 9100 9101
= 9099 9102
all 9103
spec 74 8824 1221
spec 9104 51 9105
spec 9098 117 9106
subst 9050 9053 9007 9095 9107
refl 9017
law 9109
subst 9049 9015 9007 9108 9110
subst 9021 9022 9008 9047 9111
* 8984 1
+ 9080 314
= 9113 9114
* 8939 1
+ 9101 59
= 9116 9117
all 9118
spec 80 8824 1221
spec 9119 17 9120
spec 9115 2747 9121
subst 9006 9017 9008 9112 9122
subst 9006 9008 8841 9014 9123
refl 9003
law 9125
subst 9005 8997 8841 9124 9126
+ 1 9000
= 9001 9128
= 8999 1
* 64 51
* 64 117
+ 9131 9132
* 8845 51
* 8845 132
+ 9134 9135
= 9136 1
+ 64 9132
+ 8845 9135
= 9139 8863
* 8845 1
* 5 70
= 9141 9142
spec 85 5 8696
spec 9143 117 9144
refl 9138
law 9146
subst 9140 9132 8822 9145 9147
+ 1 9135
= 9136 9149
spec 53 64 1221
refl 9133
law 9152
subst 9150 9131 64 9151 9153
subst 9137 9138 8988 9148 9154
* 8845 292
+ 9134 9141
= 9156 9157
* 8823 8
* 8823 5
* 8823 1
+ 9160 9161
= 9159 9162
all 9163
spec 74 64 1221
spec 9164 51 9165
spec 9158 117 9166
subst 9130 9133 8988 9155 9167
refl 8998
law 9169
subst 9129 8996 8988 9168 9170
subst 9002 9003 8989 9127 9171
* 8985 1
+ 9141 9113
= 9173 9174
* 8894 1
+ 9161 59
= 9176 9177
all 9178
spec 80 64 1221
spec 9179 8981 9180
spec 9175 2747 9181
subst 8987 8998 8989 9172 9182
subst 8987 8989 8843 8995 9183
* 8982 359
* 8985 622
= 9186 9173
refl 9185
law 9188
subst 9187 359 2747 4441 9189
* 1 622
= 8836 9191
= 8835 1
+ 64 8824
+ 9194 17
+ 8845 8848
+ 9196 1
+ 8845 8877
= 9197 9198
spec 8974 8824 8975
spec 9199 17 9200
= 8835 5940
= 8834 1
* 1 8887
* 5 25
+ 8845 59
= 9205 9206
spec 73 5 3030
spec 9207 8823 9208
= 8834 59
= 8818 1
= 8818 42
spec 4258 17 4259
refl 506
law 9214
subst 9212 409 8823 9213 9215
subst 9211 8894 8887 8903 9216
refl 509
law 9218
subst 9210 506 8887 9217 9219
subst 9203 9204 9194 9209 9220
refl 510
law 9222
subst 9202 509 9194 9221 9223
subst 9193 9195 8982 9201 9224
refl 511
law 9226
subst 9192 510 8982 9225 9227
subst 8980 9185 8983 9190 9228
subst 8980 8983 8843 9184 9229
refl 512
law 9231
subst 8979 511 8843 9230 9232
subst 8839 8844 8833 8978 9233
subst 8838 512 8833 9234 9232
+ 8827 8887
+ 8824 9236
+ 8822 9237
+ 64 9238
+ 17 9239
+ 17 8847
+ 8851 9241
+ 8848 9242
+ 8846 9243
+ 8845 9244
+ 117 9245
= 9246 1
+ 17 9238
+ 64 9248
+ 117 9244
+ 8845 9250
= 9251 8863
= 9250 1
+ 17 9237
+ 8822 9254
+ 117 9243
+ 8846 9256
= 9257 8870
= 9256 1
+ 17 9236
+ 8824 9260
+ 117 9242
+ 8848 9262
= 9263 8877
= 9262 1
+ 8827 8888
+ 117 9241
+ 8851 9267
= 9268 8884
refl 9266
law 9270
subst 9269 8888 8829 8893 9271
+ 117 8884
+ 8851 118
= 9273 9274
spec 2962 8827 2963
spec 9275 8887 9276
subst 9265 9266 8830 9272 9277
refl 9261
law 9279
subst 9264 9260 8830 9278 9280
+ 117 8877
+ 8848 118
= 9282 9283
spec 2962 8824 2963
spec 9284 9236 9285
subst 9259 9261 8831 9281 9286
refl 9255
law 9288
subst 9258 9254 8831 9287 9289
+ 117 8870
+ 8846 118
= 9291 9292
spec 2962 8822 2963
spec 9293 9237 9294
subst 9253 9255 8832 9290 9295
refl 9249
law 9297
subst 9252 9248 8832 9296 9298
+ 117 8863
+ 8845 118
= 9300 9301
spec 2962 64 2963
spec 9302 9238 9303
subst 9247 9249 8833 9299 9304
= 8820 118
= 8819 1
+ 1 2909
+ 51 9308
* 9309 8887
* 5 132
+ 5 9311
+ 51 9312
* 9313 9241
= 9314 1
+ 8822 9007
+ 64 9316
+ 8887 9317
+ 8846 9009
+ 8845 9319
+ 9241 9320
= 9321 1
+ 8827 8823
+ 8824 9323
+ 8822 9324
+ 64 9325
+ 5 9326
+ 8851 8847
+ 8848 9328
+ 8846 9329
+ 8845 9330
+ 17 9331
= 9332 1
+ 5 9325
+ 64 9334
+ 17 9330
+ 8845 9336
= 9337 8863
= 9336 1
+ 5 9324
+ 8822 9340
+ 17 9329
+ 8846 9342
= 9343 8870
= 9342 1
+ 5 9323
+ 8824 9346
+ 17 9328
+ 8848 9348
= 9349 8877
+ 17 8884
+ 8851 25
= 9351 9352
spec 2755 8827 2756
spec 9353 8823 9354
refl 9347
law 9356
subst 9350 9346 9236 9355 9357
+ 17 8877
+ 8848 25
= 9359 9360
spec 2755 8824 2756
spec 9361 9323 9362
subst 9345 9347 9237 9358 9363
refl 9341
law 9365
subst 9344 9340 9237 9364 9366
+ 17 8870
+ 8846 25
= 9368 9369
spec 2755 8822 2756
spec 9370 9324 9371
subst 9339 9341 9238 9367 9372
refl 9335
law 9374
subst 9338 9334 9238 9373 9375
+ 17 8863
+ 8845 25
= 9377 9378
spec 2755 64 2756
spec 9379 9325 9380
subst 9333 9335 9239 9376 9381
+ 8823 9317
+ 5 9383
+ 8847 9320
+ 17 9385
= 9386 25
= 9385 1
+ 8823 9316
+ 64 9389
+ 8847 9319
+ 8845 9391
= 9392 8863
= 9391 1
+ 8823 9007
+ 8822 9395
+ 8847 9009
+ 8846 9397
= 9398 8870
= 9397 1
+ 8823 8827
+ 8824 9401
+ 8847 8851
+ 8848 9403
= 9404 8877
spec 8901 8827 8902
refl 9402
law 9407
subst 9405 9401 9323 9406 9408
+ 8847 8877
+ 8848 8899
= 9410 9411
+ 8059 8
+ 8059 1
+ 5 9414
= 9413 9415
all 9416
spec 34 8823 1221
spec 9417 8824 9418
spec 9412 8827 9419
subst 9400 9402 9324 9409 9420
refl 9396
law 9422
subst 9399 9395 9324 9421 9423
+ 8847 8870
+ 8846 8899
= 9425 9426
spec 9417 8822 9418
spec 9427 9007 9428
subst 9394 9396 9325 9424 9429
refl 9390
law 9431
subst 9393 9389 9325 9430 9432
+ 8847 8863
+ 8845 8899
= 9434 9435
spec 9417 64 9418
spec 9436 9316 9437
subst 9388 9390 9326 9433 9438
refl 9384
law 9440
subst 9387 9383 9326 9439 9441
+ 9241 1
+ 17 8899
= 9443 9444
spec 2775 8823 2776
spec 9445 9317 9446
subst 9322 9384 9327 9442 9447
subst 9322 9327 9239 9382 9448
* 51 8887
* 9308 8887
+ 9450 9451
* 51 9241
* 9312 9241
+ 9453 9454
= 9455 1
+ 8887 9451
+ 9241 9454
= 9458 9443
= 9454 1
+ 8822 8827
+ 9194 9461
+ 8846 8851
+ 9196 9463
= 9464 1
+ 8824 9461
+ 64 9466
+ 8848 9463
+ 8845 9468
= 9469 8863
+ 8848 8870
+ 8846 8877
= 9471 9472
+ 8938 1
+ 5 9474
= 8941 9475
all 9476
spec 34 8824 1221
spec 9477 8822 9478
spec 9473 8827 9479
refl 9467
law 9481
subst 9470 9466 9316 9480 9482
spec 9199 9461 9200
subst 9465 9467 9317 9483 9484
* 2909 8887
+ 9204 9486
* 5 9241
* 9311 9241
+ 9488 9489
= 9490 1
+ 9194 9486
+ 9196 9489
= 9493 9197
= 9489 1
* 2909 5
* 2909 8823
+ 9496 9497
* 9311 17
* 9311 8847
+ 9499 9500
= 9501 1
+ 8822 9497
+ 8846 9500
= 9504 8870
= 9500 1
* 117 8823
* 1 9507
* 132 8847
* 5 9509
= 9510 59
= 9509 1
* 409 117
* 8817 132
= 9514 2870
refl 9513
law 9516
subst 9515 409 8823 9213 9517
= 1 9514
* 8817 1
* 132 314
= 9520 9521
all 8708
spec 86 117 1221
spec 9523 17 9524
spec 9522 117 9525
subst 9519 9513 9507 9526 9517
subst 9512 9513 9062 9518 9527
subst 9512 9062 8826 9076 9528
refl 9508
law 9530
subst 9511 9507 8826 9529 9531
* 9311 1
* 5 2326
= 9533 9534
spec 85 117 8696
spec 9535 8823 9536
subst 9506 9508 8827 9532 9537
refl 9503
law 9539
subst 9505 9497 8827 9538 9540
+ 1 9500
= 9501 9542
= 9499 1
* 1 153
* 5 151
= 9546 59
refl 9545
law 9548
subst 9547 153 2896 4260 9549
spec 9535 5 9536
subst 9544 9545 8822 9550 9551
refl 9498
law 9553
subst 9543 9496 8822 9552 9554
subst 9502 9503 9461 9541 9555
* 9311 25
+ 9499 9533
= 9557 9558
* 17 425
* 9560 8
* 9560 5
* 9560 1
+ 9562 9563
= 9561 9564
all 9565
spec 74 2909 1221
spec 9566 5 9567
spec 9559 8823 9568
subst 9495 9498 9461 9556 9569
refl 9492
law 9571
subst 9494 9486 9461 9570 9572
+ 1 9489
= 9490 9574
refl 9487
law 9576
subst 9575 9204 9194 9209 9577
subst 9491 9492 9462 9573 9578
* 9312 1
+ 59 9533
= 9580 9581
spec 79 2909 8299
spec 9582 8887 9583
subst 9460 9487 9462 9579 9584
subst 9460 9462 9317 9485 9585
refl 9457
law 9587
subst 9459 9451 9317 9586 9588
+ 1 9454
= 9455 9590
= 9453 1
* 51 8823
+ 223 9593
* 51 8847
+ 1961 9595
= 9596 1
+ 5 9593
+ 17 9595
= 9599 25
spec 56 8823 1221
refl 9598
law 9602
subst 9600 9593 8823 9601 9603
+ 1 9595
= 9596 9605
refl 9594
law 9607
subst 9606 223 5 1937 9608
subst 9597 9598 8887 9604 9609
* 51 25
+ 1961 55
= 9611 9612
* 51 8
+ 223 55
= 9614 9615
all 9616
spec 74 51 1221
spec 9617 5 9618
spec 9613 8823 9619
subst 9592 9594 8887 9610 9620
refl 9452
law 9622
subst 9591 9450 8887 9621 9623
subst 9456 9457 9318 9589 9624
* 9313 1
+ 55 9580
= 9626 9627
spec 2945 9308 2946
spec 9628 8887 9629
subst 9315 9452 9318 9625 9630
subst 9315 9318 9239 9449 9631
* 9309 506
* 9313 8818
= 9634 9626
refl 9633
law 9636
subst 9635 506 8887 9217 9637
* 1 8818
= 8819 9639
= 727 1
+ 9308 51
+ 9312 51
= 9643 1
+ 51 2909
+ 1 9645
+ 5 292
+ 51 8
= 9647 9648
spec 34 1 1221
spec 33 51 9650
spec 9649 2909 9651
+ 2909 51
+ 1 9653
+ 9311 51
+ 5 9655
= 9656 8
+ 9311 1
+ 1 9311
= 9658 9659
spec 15 2909 1221
spec 9660 51 9661
refl 9654
law 9663
subst 9657 9653 9645 9662 9664
+ 9312 1
+ 5 9658
= 9666 9667
spec 22 2909 8175
spec 9668 51 9669
subst 9644 9654 9646 9665 9670
subst 9644 9646 9309 9652 9671
s 9308
= 1 9643
+ 9308 0
s 9675
+ 9312 0
s 9677
= 9678 198
add0 9308
law 9680
refl 9676
law 9682
subst 9679 9675 9308 9681 9683
addS 9308 0
law 9685
subst 9644 9676 9673 9684 9686
refl 9642
law 9688
subst 9674 9642 9673 9687 9689
= 727 198
= 629 1
* 2747 1
* 2954 5
= 9694 1
+ 55 314
+ 223 3448
= 9697 1
+ 1 314
+ 5 3448
= 9700 8
spec 4258 1 4259
refl 9699
law 9703
subst 9701 314 2909 9702 9704
+ 1 3448
= 9697 9706
refl 9696
law 9708
subst 9707 55 1 2934 9709
subst 9698 9699 9308 9705 9710
spec 4417 1 4418
subst 9695 9696 9308 9711 9712
= 629 64
refl 364
law 9715
subst 9714 359 2747 4441 9716
subst 9692 9693 9308 9713 9717
refl 505
law 9719
subst 9691 364 9308 9718 9720
subst 9641 9673 9642 9690 9721
subst 9641 9642 9309 9672 9722
refl 507
law 9724
subst 9640 505 9309 9723 9725
subst 9307 9633 9310 9638 9726
subst 9307 9310 9239 9632 9727
refl 508
law 9729
subst 9306 507 9239 9728 9730
subst 8821 9240 8833 9305 9731
subst 8821 8833 512 9235 9732
gen 9733
gen 9734
gen 9735
gen 9736
mp 517 8816 9737
intro 9738
imp 484 7589
all 9740
imp 9741 89
all 9742
imp 9743 89
imp 209 9744
all 9745
spec 9745 1 1221
spec 97 1 1221
mp 97 9747 9748
intro 9749
imp 363 7589
all 9751
imp 9752 89
all 9753
imp 9754 89
imp 440 9755
imp 9745 9756
all 9757
= 7 0
imp 9759 89
all 9760
imp 9761 89
imp 9762 495
all 9763
imp 9764 89
all 9765
imp 9766 89
imp 102 9767
ind 9745
* 6 117
s 9770
* 9771 1
* 243 0
s 9773
= 9772 9774
imp 9775 89
all 9776
imp 9777 89
imp 9762 9778
all 9779
spec 9765 0 1221
spec 186 1 1221
imp 102 191
imp 241 9783
= 726 17
imp 9785 89
all 9786
imp 9787 89
imp 113 1822
imp 9788 9789
all 9790
spec 130 198 1221
spec 9791 0 9792
spec 9784 1 9793
mp 9762 9794 1221
mp 102 9795 3460
mp 185 9782 9796
intro 9797
dne 9798
intro 9799
gen 9800
mp 9780 9781 9801
intro 9802
intro 9803
mp 9768 9769 9804
spec 6800 5 6801
mp 107 9806 6803
mp 440 9807 1221
mp 209 1221 9808
= 7 622
imp 9810 89
all 9811
imp 9812 89
* 6277 17
s 9814
= 7599 9815
imp 9816 89
all 9817
imp 9818 89
imp 9813 9819
all 9820
imp 9821 89
all 9822
imp 9823 89
* 445 5
= 9825 7802
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
= 118 117
imp 9832 89
all 9833
imp 9834 89
* 575 5
= 9836 7813
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 1834 9843
imp 7750 9844
imp 6275 9845
imp 6268 9846
imp 5832 6325
imp 305 9848
all 9849
* 746 5
s 7838
= 9851 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 440 9859
imp 6406 9860
imp 9850 9861
imp 6321 9862
all 9863
= 292 580
imp 9865 89
all 9866
imp 9867 89
= 59 751
imp 9869 89
all 9870
imp 9871 89
imp 424 9872
imp 305 9873
all 9874
* 779 5
* 5550 1
s 9877
= 9876 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 440 9885
imp 436 9886
imp 9875 9887
imp 9868 9888
all 9889
all 9890
spec 461 117 1221
spec 9891 17 9892
spec 9864 17 9893
spec 9847 5 9894
mp 420 9895 1221
mp 432 9896 1221
spec 97 17 1221
mp 9835 9897 9898
mp 801 9899 1221
= 7 624
imp 9901 89
all 9902
imp 9903 89
* 7943 17
s 9905
= 7975 9906
imp 9907 89
all 9908
imp 9909 89
imp 9904 9910
all 9911
imp 9912 89
all 9913
imp 9914 89
= 7 834
imp 9916 89
all 9917
imp 9918 89
* 6550 1
* 6581 17
s 9921
= 9920 9922
imp 9923 89
all 9924
imp 9925 89
imp 9919 9926
all 9927
imp 9928 89
all 9929
imp 9930 89
* 132 9906
+ 9932 17
* 7943 9933
s 9934
= 7975 9935
imp 9936 89
all 9937
imp 9938 89
imp 9904 9939
all 9940
* 17 7802
+ 9942 1
spec 9929 9943 1221
* 779 1
= 9945 5
imp 9946 89
all 9947
imp 9948 89
s 8051
* 7648 9950
* 117 9950
+ 9952 5
* 6277 9953
s 9954
= 1 9935
* 7943 1
s 9957
* 132 9958
+ 9959 1
* 7943 9960
s 9961
* 7945 9958
= 9962 9963
* 6581 1
s 9965
* 5 9966
+ 9967 1
* 6581 9968
s 9969
* 6581 5
s 9971
* 9972 9966
= 9970 9973
all 9974
spec 472 6277 1221
spec 9975 117 9976
spec 9964 5 9977
refl 9955
law 9979
subst 9956 9955 9951 9978 9980
imp 1233 89
* 7945 9906
= 7975 9983
imp 9984 89
all 9985
imp 9986 89
* 6581 425
s 9988
= 9945 9989
imp 9990 89
all 9991
imp 9992 89
* 9989 5
= 9945 9994
imp 9995 89
all 9996
imp 9997 89
imp 9993 9998
= 7895 17
imp 10000 89
all 10001
imp 10002 89
= 7895 69
imp 10004 89
all 10005
imp 10006 89
imp 10003 10007
all 10008
* 198 573
s 10010
spec 325 10011 1221
spec 10009 7648 10012
spec 9999 9950 10013
= 9920 9989
imp 10015 89
all 10016
imp 10017 89
imp 7972 10018
spec 10019 1 1221
spec 214 132 7538
spec 328 1 1221
spec 327 132 10022
mp 9904 10023 1221
mp 1605 10021 10024
mp 9982 10025 1221
mp 1634 10020 10026
mp 7979 10014 10027
mp 9987 1221 10028
intro 10029
* 6581 117
s 10031
* 9989 10032
= 9920 10033
imp 10034 89
all 10035
imp 10036 89
subst 1214 1 132 1221 2238
* 834 751
s 10039
* 10040 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
* 9950 7648
= 1 9983
* 7945 1
* 1 7945
= 10048 10049
spec 66 7648 1221
spec 10050 9950 10051
refl 9951
law 10053
subst 10047 9951 10046 10052 10054
* 5520 1
= 10056 9906
imp 10057 89
all 10058
imp 10059 89
= 10041 10032
imp 10061 89
all 10062
imp 10063 89
* 10032 5
= 10041 10065
imp 10066 89
all 10067
imp 10068 89
imp 10064 10069
* 1245 784
s 10071
* 10072 1
= 10073 17
imp 10074 89
all 10075
imp 10076 89
= 10073 69
imp 10078 89
all 10079
imp 10080 89
imp 10077 10081
all 10082
spec 325 5491 1221
spec 10083 9950 10084
spec 10070 7648 10085
* 5491 17
= 10087 9950
spec 10058 17 1221
mp 10088 10089 1221
intro 10090
mp 10060 10086 10091
subst 10045 10046 9951 10055 10092
subst 10037 132 1 10038 10093
mp 9987 1221 10094
intro 10095
mp 9982 10030 10096
intro 10097
dne 10098
subst 9949 9951 9955 9981 10099
intro 10100
gen 10101
mp 9941 9944 10102
intro 10103
mp 9931 1221 10104
intro 10105
gen 10106
mp 9828 1221 10107
intro 10108
dne 10109
mp 9915 1221 10110
intro 10111
gen 10112
mp 9831 9900 10113
intro 10114
dne 10115
mp 9824 1221 10116
intro 10117
gen 10118
mp 9743 9809 10119
intro 10120
dne 10121
intro 10122
intro 10123
gen 10124
mp 9758 9805 10125
mp 9746 9750 10126
intro 10127
intro 10128
gen 10129
gen 10130
mp 504 9739 10131
intro 10132
* 17 4212
+ 10134 5
* 117 10135
s 10136
= 10137 1
* 17 17
* 5 10139
* 1 10140
+ 2869 8845
+ 10141 10142
+ 51 10143
s 409
* 10145 4212
= 1 10146
= 10146 1
+ 51 8845
+ 51 2869
* 10149 10150
+ 51 8823
* 10152 4246
= 10153 1
+ 10141 8845
+ 10150 10155
* 5 8826
+ 10157 8823
+ 4246 10158
= 10159 1
+ 2869 10155
+ 51 10161
+ 2896 10158
+ 51 10163
= 10164 292
+ 10157 1
+ 2896 10166
+ 10157 2898
= 10167 10168
+ 4250 8
+ 5 4251
= 10170 10171
all 10172
spec 34 2869 1221
spec 10173 10141 10174
spec 10169 8845 10175
refl 10162
law 10177
subst 10165 10161 10143 10176 10178
+ 4246 1
+ 51 2898
= 10180 10181
+ 2807 1
= 10183 9648
all 10184
spec 23 51 1221
spec 10185 2869 10186
spec 10182 10155 10187
subst 10160 10162 10144 10179 10188
* 51 10150
* 8845 10150
+ 10190 10191
* 51 4246
* 8823 4246
+ 10193 10194
= 10195 1
+ 10150 10191
+ 4246 10194
= 10198 10180
= 10194 1
+ 8845 10141
+ 8823 1
+ 1 8823
= 10202 10203
spec 15 8845 1221
spec 10204 10141 10205
* 8845 2869
+ 9134 10207
* 8823 51
* 8823 2896
+ 10209 10210
= 10211 1
+ 8845 10207
+ 8823 10210
= 10214 10202
= 10210 1
* 1 10139
* 5 10217
* 5 8825
* 17 10219
= 10220 1
* 64 10139
spec 9143 10139 9144
* 59 10139
* 69 8825
* 1 8825
= 10225 10226
= 70 2869
spec 66 5 1221
spec 10228 1 10229
refl 10224
law 10231
subst 10227 59 64 10230 10232
= 1 10225
* 153 1
* 117 59
= 10235 10236
all 10237
spec 86 5 1221
spec 10238 1 10239
spec 84 10139 10240
subst 10234 10224 10218 10241 10232
subst 10221 10224 10222 10233 10242
subst 10221 10222 10141 10223 10243
* 17 2869
* 5 10245
* 117 2896
* 17 10247
= 10248 70
= 10247 1
* 2869 17
* 2896 1
* 5 314
= 10252 10253
spec 85 17 8696
spec 10254 17 10255
* 70 17
* 153 117
= 10258 2909
refl 10257
law 10260
subst 10259 70 2869 2912 10261
= 1 10258
spec 9073 1 9074
spec 10237 17 10264
subst 10263 10257 10245 10265 10261
subst 10250 10257 10251 10262 10266
subst 10250 10251 10217 10256 10267
refl 10246
law 10269
subst 10249 10245 10217 10268 10270
* 17 314
= 9161 10272
spec 10238 17 10239
spec 10273 2869 10274
subst 10216 10246 10218 10271 10275
subst 10216 10218 10141 10244 10276
refl 10213
law 10278
subst 10215 10207 10141 10277 10279
+ 1 10210
= 10211 10281
spec 53 8845 1221
refl 10208
law 10284
subst 10282 9134 8845 10283 10285
subst 10212 10213 10201 10280 10286
* 8823 292
+ 10209 9161
= 10288 10289
* 8847 8
* 8847 5
+ 10292 9067
= 10291 10293
all 10294
spec 74 8845 1221
spec 10295 51 10296
spec 10290 2869 10297
subst 10200 10208 10201 10287 10298
subst 10200 10201 10155 10206 10299
refl 10197
law 10301
subst 10199 10191 10155 10300 10302
+ 1 10194
= 10195 10304
= 10193 1
* 51 2869
+ 1866 10307
* 51 2896
+ 1866 10309
= 10310 1
+ 51 10307
+ 51 10309
= 10313 292
spec 56 2869 1221
refl 10312
law 10316
subst 10314 10307 2869 10315 10317
+ 1 10309
= 10310 10319
refl 10308
law 10321
subst 10320 1866 51 1867 10322
subst 10311 10312 10150 10318 10323
* 51 292
+ 1866 55
= 10325 10326
spec 9617 51 9618
spec 10327 2869 10328
subst 10306 10308 10150 10324 10329
refl 10192
law 10331
subst 10305 10190 10150 10330 10332
subst 10196 10197 10156 10303 10333
* 10152 1
+ 55 9161
= 10335 10336
spec 2945 8845 2946
spec 10337 10150 10338
subst 10154 10192 10156 10334 10339
subst 10154 10156 10144 10189 10340
* 10149 463
* 10152 4212
= 10343 10335
= 4212 1
+ 2869 51
+ 1 2896
= 2898 10347
spec 15 2869 1221
spec 10348 51 10349
s 2869
= 1 4249
= 4249 1
+ 2869 0
s 10354
= 4271 198
add0 2869
law 10357
refl 10355
law 10359
subst 10356 10354 2869 10358 10360
addS 2869 0
law 10362
subst 10353 10355 10351 10361 10363
refl 10346
law 10365
subst 10352 10346 10351 10364 10366
= 4212 198
refl 463
law 10369
subst 10368 70 2869 2912 10370
subst 10345 10351 10346 10367 10371
subst 10345 10346 10150 10350 10372
refl 10342
law 10374
subst 10344 463 10150 10373 10375
* 1 4212
= 10146 10377
= 10145 1
+ 8845 51
spec 10204 51 10205
s 8845
+ 8823 51
= 1 10383
= 10383 1
+ 8845 0
s 10386
+ 8823 0
s 10388
= 10389 198
add0 8845
law 10391
refl 10387
law 10393
subst 10390 10386 8845 10392 10394
addS 8845 0
law 10396
subst 10385 10387 10382 10395 10397
refl 10380
law 10399
subst 10384 10380 10382 10398 10400
= 10145 198
spec 2910 5 2911
refl 468
law 10404
subst 10402 69 8845 10403 10405
subst 10379 10382 10380 10401 10406
subst 10379 10380 10149 10381 10407
refl 469
law 10409
subst 10378 468 10149 10408 10410
subst 10148 10342 10151 10376 10411
subst 10148 10151 10144 10341 10412
subst 10147 469 10144 10413 10410
+ 10143 51
+ 2896 8823
+ 10157 10416
+ 10417 51
= 10418 1
+ 51 10142
+ 10141 10420
+ 10157 292
+ 51 10166
= 10422 10423
* 17 8850
+ 10425 8
+ 10425 1
+ 5 10427
= 10426 10428
all 10429
spec 34 10141 1221
spec 10430 51 10431
spec 10424 10142 10432
+ 10142 51
+ 10141 10434
+ 10416 51
+ 10157 10436
= 10437 10166
= 10436 1
+ 2869 10149
+ 2896 292
= 10441 10181
spec 10173 51 10174
spec 10442 8845 10443
+ 2869 10380
+ 2896 10383
= 10446 2898
refl 10445
law 10448
subst 10447 10380 10149 10381 10449
+ 10416 1
+ 2896 10202
= 10451 10452
+ 4250 5
+ 10454 1
= 10455 10170
all 10456
spec 23 2869 1221
spec 10457 8845 10458
spec 10453 51 10459
subst 10439 10445 10440 10450 10460
subst 10439 10440 10420 10444 10461
refl 10435
law 10463
subst 10438 10434 10420 10462 10464
+ 10417 1
+ 10157 10451
= 10466 10467
+ 10425 5
+ 10469 1
= 10470 10426
all 10471
spec 23 10141 1221
spec 10472 10142 10473
spec 10468 51 10474
subst 10419 10435 10421 10465 10475
subst 10419 10421 10144 10433 10476
s 10143
= 1 10418
+ 10143 0
s 10480
+ 10417 0
s 10482
= 10483 198
add0 10143
law 10485
refl 10481
law 10487
subst 10484 10480 10143 10486 10488
addS 10143 0
law 10490
subst 10419 10481 10478 10489 10491
refl 10415
law 10493
subst 10479 10415 10478 10492 10494
= 10137 198
= 10136 1
* 1 8845
+ 10498 5
+ 1 10499
* 17 10500
* 5 8823
+ 10502 17
+ 5 10503
* 117 10504
= 10505 1
* 17 10499
+ 70 10507
* 117 10503
+ 153 10509
= 10510 1
+ 2869 10507
+ 2896 10509
= 10513 2898
= 10509 1
* 17 10498
+ 10516 69
* 117 10502
+ 10518 409
= 10519 1
+ 10141 69
+ 10157 409
= 10522 10166
refl 10521
law 10524
subst 10523 69 8845 10403 10525
+ 1 409
= 10519 10527
= 10518 1
* 17 8845
* 1 10530
* 5 9507
= 10532 59
= 9507 1
* 8845 17
spec 10273 17 10274
* 69 17
= 9513 2909
refl 10537
law 10539
subst 10538 69 8845 10403 10540
= 1 9513
* 409 1
* 117 70
= 10543 10544
spec 9073 5 9074
spec 10545 17 10546
subst 10542 10537 10530 10547 10540
subst 10534 10537 10535 10541 10548
subst 10534 10535 10140 10536 10549
refl 10531
law 10551
subst 10533 10530 10140 10550 10552
* 2869 8845
spec 10254 8845 10255
* 70 8845
* 153 8823
= 10557 8824
refl 10556
law 10559
subst 10558 70 2869 2912 10560
= 1 10557
spec 10237 8845 10264
subst 10562 10556 10516 10563 10560
subst 10529 10556 10554 10561 10564
subst 10529 10554 10531 10555 10565
subst 10529 10531 10141 10553 10566
refl 10517
law 10568
subst 10528 10516 10141 10567 10569
subst 10520 10521 10155 10526 10570
+ 10502 1
* 117 10572
+ 10518 314
= 10573 10574
spec 9040 10498 9041
spec 10575 5 10576
subst 10515 10517 10155 10571 10577
refl 10512
law 10579
subst 10514 10507 10155 10578 10580
+ 1 10509
= 10510 10582
refl 10508
law 10584
subst 10583 70 2869 2912 10585
subst 10511 10512 10161 10581 10586
spec 9040 1 9041
spec 8241 10499 10588
subst 10506 10508 10161 10587 10589
subst 10506 10161 10143 10176 10590
= 10136 314
= 10135 1
+ 10499 1
+ 10503 5
= 10595 1
+ 10498 13
+ 10502 8
+ 5 10572
= 10598 10599
* 17 8847
+ 10601 8
+ 10601 1
+ 5 10603
= 10602 10604
all 10605
spec 34 10498 1221
spec 10606 1 10607
spec 10600 5 10608
+ 10498 8
+ 10502 18
= 10611 10572
refl 10610
law 10613
subst 10612 8 13 8419 10614
+ 10503 1
+ 10502 25
= 10616 10617
+ 10601 5
+ 10619 1
= 10620 10602
all 10621
spec 23 10498 1221
spec 10622 5 10623
spec 10618 1 10624
subst 10596 10610 10597 10615 10625
subst 10596 10597 10500 10609 10626
= 10135 13
= 10134 1
* 5 10150
* 17 4246
= 10631 1
+ 5 10498
spec 2832 10498 2833
* 5 2869
+ 3020 10635
* 17 2896
+ 8228 10637
= 10638 1
+ 5 10635
+ 17 10637
= 10641 25
= 10637 1
* 64 17
spec 9143 17 9144
* 59 17
* 69 117
= 10647 2909
refl 10646
law 10649
subst 10648 59 64 10230 10650
= 1 10647
spec 84 17 10240
subst 10652 10646 10635 10653 10650
subst 10643 10646 10644 10651 10654
subst 10643 10644 10498 10645 10655
refl 10640
law 10657
subst 10642 10635 10498 10656 10658
+ 1 10637
= 10638 10660
refl 10636
law 10662
subst 10661 3020 5 8251 10663
subst 10639 10640 10633 10659 10664
spec 8258 2869 8259
subst 10632 10636 10633 10665 10666
subst 10632 10633 10499 10634 10667
= 10134 70
refl 464
law 10670
subst 10669 463 10150 10373 10671
subst 10629 10630 10499 10668 10672
refl 465
law 10674
subst 10628 464 10499 10673 10675
subst 10593 10594 10500 10627 10676
refl 466
law 10678
subst 10592 465 10500 10677 10679
subst 10497 10501 10143 10591 10680
refl 467
law 10682
subst 10496 466 10143 10681 10683
subst 10138 10478 10415 10495 10684
subst 10138 10415 10144 10477 10685
subst 10138 10144 469 10414 10686
gen 10687
gen 10688
gen 10689
mp 473 10133 10690
intro 10691
* 4860 5
* 5491 1
s 10694
= 10693 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
= 58 425
imp 10703 89
all 10704
spec 6274 198 1221
spec 296 1 1221
mp 296 10706 10707
imp 696 191
imp 6126 10709
spec 9791 17 9792
spec 10710 117 10711
+ 198 5
= 10713 17
spec 482 5 1221
+ 6 17
= 10716 1
+ 51 13
+ 173 5
= 1 10719
= 10719 1
+ 2809 5
= 10722 1
+ 51 18
= 10724 292
refl 9648
law 10726
subst 10725 8 13 8419 10727
+ 2809 1
= 10729 2750
spec 10185 5 10186
spec 10730 1 10731
subst 10723 9648 10718 10728 10732
= 10719 13
refl 7
law 10735
subst 10734 6 2807 2853 10736
subst 10721 10183 10718 10733 10737
subst 10720 7 10718 10738 10736
+ 292 5
spec 10185 1 10186
spec 10184 5 10741
= 10716 42
= 6 1
spec 15 1 1221
spec 14 51 10745
= 1 2831
= 2831 1
+ 1 0
s 10749
= 2839 198
add0 1
law 10752
refl 10750
law 10754
subst 10751 10749 1 10753 10755
addS 1 0
law 10757
subst 10748 10750 198 10756 10758
refl 4256
law 10760
subst 10747 4256 198 10759 10761
subst 10744 4256 292 10746 10762
refl 10713
law 10764
subst 10743 198 292 10763 10765
subst 10717 10740 10718 10742 10766
subst 10717 10718 7 10739 10767
subst 10717 7 17 1221 10768
mp 10714 10715 10769
intro 10770
mp 484 10712 10771
mp 1596 10772 1221
mp 1834 10708 10773
* 6428 5
s 10056
= 10775 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
* 4860 1
* 4859 4859
* 4859 10785
s 10786
= 10784 10787
imp 10788 89
all 10789
= 292 4859
imp 10791 89
all 10792
imp 10793 89
spec 407 441 1221
spec 3540 425 3541
mp 3530 10796 3543
mp 6321 10797 1221
mp 10794 10795 10798
* 624 751
s 10800
* 10801 5
s 10041
= 10802 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
* 622 6427
* 4169 10811
+ 10812 5
* 6428 10813
= 10814 10776
imp 10815 89
all 10816
imp 10817 89
* 359 4859
* 1552 10819
+ 10820 1
spec 10808 10821 1221
* 4860 10821
* 5491 10820
s 10824
= 10823 10825
spec 10816 10820 1221
= 10814 1
* 4860 10820
+ 10829 10784
* 6428 10812
+ 10831 10775
= 10832 1
+ 10829 10787
* 6427 6427
* 6427 10835
s 10836
+ 10831 10837
= 10838 1
* 574 10820
s 10840
+ 10829 10841
* 5429 10812
s 10843
+ 10831 10844
= 10845 1
+ 4860 574
* 10847 10820
s 10848
+ 6428 5429
* 10850 10812
s 10851
* 1 10812
s 10853
= 10852 10854
= 1 5520
= 5520 1
+ 359 173
* 10858 573
s 10859
+ 622 359
* 10861 580
s 10862
= 10863 1
+ 4859 574
s 10865
= 1 10850
+ 6428 1
+ 6427 1
s 10869
= 10868 10870
spec 11 4859 1221
spec 10871 574 10872
refl 10847
law 10874
subst 10867 10847 10866 10873 10875
= 10863 198
* 10861 1
+ 632 364
= 10878 10879
+ 624 5
* 10881 1
+ 3307 59
= 10882 10883
all 10884
spec 80 359 1221
spec 10885 173 10886
spec 10880 573 10887
refl 10860
law 10889
subst 10877 10859 10865 10888 10890
subst 10864 10866 10847 10876 10891
* 1 580
s 10893
= 5520 10894
+ 359 17
s 10896
= 1 10861
addS 359 17
law 10899
refl 10858
law 10901
subst 10898 10858 10897 10900 10902
= 624 198
+ 622 117
= 1 10905
refl 10896
law 10907
subst 10906 10896 132 1221 10908
refl 622
law 10910
subst 10904 132 10896 10909 10911
subst 8390 10897 10858 10903 10912
refl 5491
law 10914
subst 10895 622 10858 10913 10915
subst 10857 10860 10847 10892 10916
subst 10856 5491 10847 10917 10915
refl 10849
law 10919
subst 10855 10847 5491 10918 10920
+ 10829 10840
s 10922
+ 10831 10843
s 10924
= 10925 198
= 1 10851
* 10850 1
* 6428 1
* 5429 1
+ 10929 10930
= 10928 10931
+ 10801 5
* 10933 1
* 10801 1
+ 10935 59
= 10934 10936
all 10937
spec 80 4860 1221
spec 10938 574 10939
spec 10932 10820 10940
refl 10848
law 10942
subst 10927 10848 10922 10941 10943
refl 10923
law 10945
subst 10926 10922 10848 10944 10946
addS 10829 10840
law 10948
subst 10846 10923 10849 10947 10949
subst 10846 10849 10825 10921 10950
+ 10831 198
= 10838 10952
= 1 10843
= 10843 1
* 173 1552
* 573 10819
* 10956 10957
* 580 10811
* 1 10959
= 10960 10836
* 359 4169
= 1 10962
= 10962 1
* 359 257
* 622 1902
= 10966 632
refl 10965
law 10968
subst 10967 257 573 1221 10969
+ 10502 2896
+ 8845 10971
+ 5 10972
= 1 10966
= 10966 1
+ 5 8845
* 2747 10976
* 2954 8828
= 10978 1
+ 10976 10971
+ 8828 1
+ 17 10202
= 10981 10982
spec 2775 8845 2776
spec 10983 10971 10984
* 51 10976
* 117 10976
+ 10986 10987
* 51 8828
* 132 8828
+ 10989 10990
= 10991 1
+ 10976 10987
+ 8828 10990
= 10994 10981
= 10990 1
+ 2896 10502
spec 4253 10502 4254
* 117 8845
+ 153 10999
* 132 8823
+ 151 11001
= 11002 1
+ 2896 10999
+ 4250 11001
= 11005 4251
= 11001 1
* 5 409
* 17 8817
= 11009 70
refl 11008
law 11011
subst 11010 409 8823 9213 11012
* 2896 17
* 4250 1
* 17 2326
= 11015 11016
spec 10238 117 10239
spec 11017 17 11018
* 153 17
* 151 117
= 11021 2909
refl 11020
law 11023
subst 11022 153 2896 4260 11024
= 1 11021
* 151 1
* 132 70
= 11027 11028
spec 9523 5 9524
spec 11029 17 11030
subst 11026 11020 10999 11031 11024
subst 11007 11020 11014 11025 11032
subst 11007 11014 11008 11019 11033
subst 11007 11008 10502 11013 11034
refl 11004
law 11036
subst 11006 10999 10502 11035 11037
+ 1 11001
= 11002 11039
refl 11000
law 11041
subst 11040 153 2896 4260 11042
subst 11003 11004 10997 11038 11043
* 132 25
+ 151 2326
= 11045 11046
* 425 8
+ 2892 2369
= 11048 11049
all 11050
spec 74 117 1221
spec 11051 5 11052
spec 11047 8845 11053
subst 10996 11000 10997 11044 11054
subst 10996 10997 10971 10998 11055
refl 10993
law 11057
subst 10995 10987 10971 11056 11058
+ 1 10990
= 10991 11060
= 10989 1
* 51 8845
+ 223 11063
+ 1961 9593
= 11065 1
+ 5 11063
+ 17 9593
= 11068 25
spec 56 8845 1221
refl 11067
law 11071
subst 11069 11063 8845 11070 11072
+ 1 9593
= 11065 11074
refl 11064
law 11076
subst 11075 223 5 1937 11077
subst 11066 11067 10976 11073 11078
spec 9613 8845 9619
subst 11062 11064 10976 11079 11080
refl 10988
law 11082
subst 11061 10986 10976 11081 11083
subst 10992 10993 10980 11059 11084
spec 4417 10976 4418
subst 10979 10988 10980 11085 11086
subst 10979 10980 10973 10985 11087
* 2747 257
* 2954 1902
= 11090 4415
= 1902 1
* 2809 5
* 2747 17
= 11094 1
+ 223 69
+ 1961 409
= 11097 1
+ 5 69
+ 17 409
= 11100 25
refl 11099
law 11102
subst 11101 69 8845 10403 11103
= 11097 10527
refl 11096
law 11106
subst 11105 223 5 1937 11107
subst 11098 11099 10976 11104 11108
= 9693 9696
spec 2945 17 2946
spec 11110 5 11111
subst 11095 11096 10976 11109 11112
= 1902 2869
= 359 1
spec 5941 51 5942
= 1 2759
= 2759 1
= 4426 198
refl 2840
law 11120
subst 11119 2561 17 2563 11121
addS 17 0
law 11123
subst 11118 2840 173 11122 11124
refl 2835
law 11126
subst 11117 2835 173 11125 11127
subst 11115 2835 2809 11116 11128
refl 257
law 11130
subst 11114 173 2809 11129 11131
subst 11092 11093 10976 11113 11132
refl 11089
law 11134
subst 11091 257 10976 11133 11135
* 1 1902
= 10966 11137
subst 11138 359 2747 4441 10969
subst 10975 11089 10977 11136 11139
subst 10975 10977 10973 11088 11140
subst 10974 10965 10973 11141 10969
* 2809 4394
+ 17 4250
* 2747 11144
= 11145 1
+ 8845 10502
+ 4394 11147
+ 8823 10601
+ 11144 11149
= 11150 1
+ 2896 11147
+ 5 11152
+ 4250 11149
+ 17 11154
= 11155 25
= 11154 1
+ 8845 10997
+ 4250 10601
+ 8823 11159
= 11160 10202
refl 11158
law 11162
subst 11161 10997 10971 10998 11163
+ 4250 10202
+ 8823 4251
= 11165 11166
+ 8954 8
+ 8954 1
+ 5 11169
= 11168 11170
all 11171
spec 34 2896 1221
spec 11172 8845 11173
spec 11167 10502 11174
subst 11157 11158 10972 11164 11175
refl 11153
law 11177
subst 11156 11152 10972 11176 11178
+ 11144 1
+ 17 4251
= 11180 11181
spec 2775 2896 2776
spec 11182 11147 11183
subst 11151 11153 10973 11179 11184
* 51 4394
* 17 4394
+ 11186 11187
* 51 11144
* 117 11144
+ 11189 11190
= 11191 1
+ 4394 11187
+ 11144 11190
= 11194 11180
= 11190 1
+ 69 10637
* 117 4250
+ 409 11198
= 11199 1
+ 8845 10637
+ 8823 11198
= 11202 10202
= 11198 1
* 8845 117
spec 10273 117 10274
* 409 132
= 11207 2870
refl 10647
law 11209
subst 11208 69 8845 10403 11210
= 1 11207
spec 10545 117 10546
subst 11212 10647 10637 11213 11210
subst 11204 10647 11205 11211 11214
subst 11204 11205 10502 11206 11215
refl 11201
law 11217
subst 11203 10637 10502 11216 11218
+ 1 11198
= 11199 11220
refl 11197
law 11222
subst 11221 69 8845 10403 11223
subst 11200 11201 11147 11219 11224
* 117 25
+ 409 314
= 11226 11227
spec 9040 5 9041
spec 11228 2896 11229
subst 11196 11197 11147 11225 11230
refl 11193
law 11232
subst 11195 11187 11147 11231 11233
+ 1 11190
= 11191 11235
= 11189 1
+ 223 10309
* 51 4250
+ 1961 11239
= 11240 1
+ 5 10309
+ 17 11239
= 11243 25
spec 56 2896 1221
refl 11242
law 11246
subst 11244 10309 2896 11245 11247
+ 1 11239
= 11240 11249
refl 11238
law 11251
subst 11250 223 5 1937 11252
subst 11241 11242 4394 11248 11253
spec 9613 2896 9619
subst 11237 11238 4394 11254 11255
refl 11188
law 11257
subst 11236 11186 4394 11256 11258
subst 11192 11193 11148 11234 11259
spec 11110 4394 11111
subst 11146 11188 11148 11260 11261
subst 11146 11148 10973 11185 11262
* 2809 1552
* 2747 4169
= 11265 9693
refl 11264
law 11267
subst 11266 1552 4394 4445 11268
* 1 4169
= 10962 11270
refl 10956
law 11272
subst 11271 173 2809 11129 11273
subst 10964 11264 11143 11269 11274
subst 10964 11143 10973 11263 11275
subst 10964 10973 10965 11142 11276
subst 10964 10965 4859 10970 11277
subst 10963 10956 4859 11278 11273
* 6427 1
= 11280 10836
= 1 10959
= 10959 1
* 573 359
* 11284 4859
* 580 622
* 11286 6427
* 1 6427
= 11287 11288
* 580 1
= 11290 10893
spec 66 573 1221
spec 11291 359 11292
refl 11285
law 11294
subst 11289 11284 4859 11293 11295
= 1 11287
* 11286 1
* 580 632
= 11298 11299
* 751 5
* 11301 1
* 751 59
= 11302 11303
all 11304
spec 86 573 1221
spec 11305 359 11306
spec 11300 4859 11307
subst 11297 11285 10957 11308 11295
subst 11283 11285 10785 11296 11309
refl 10957
law 11311
subst 11282 10957 10785 11310 11312
refl 10786
law 11314
subst 11281 10785 10957 11313 11315
subst 10961 4859 10956 11279 11316
* 4169 1
* 5429 11318
* 10962 11290
= 11319 11320
* 5475 59
* 751 1
* 629 11323
= 11322 11324
all 11325
* 3319 59
* 959 70
= 11327 11328
all 11329
all 11330
spec 415 173 1221
spec 11331 573 11332
spec 11326 1552 11333
spec 11321 10819 11334
subst 10955 10958 10786 11317 11335
refl 10840
law 11337
subst 10954 10840 10786 11336 11338
refl 10834
law 11340
subst 10953 10786 10840 11339 11341
subst 10839 10842 10825 10951 11342
+ 10831 1
= 10832 11344
refl 10830
law 11346
subst 11345 10784 10787 1221 11347
subst 10833 10834 10825 11343 11348
+ 10812 1
* 6428 11350
+ 10831 10929
= 11351 11352
* 10801 8
+ 10802 10935
= 11354 11355
all 11356
spec 74 4860 1221
spec 11357 10820 11358
spec 11353 1 11359
subst 10828 10830 10825 11349 11360
mp 10826 10827 11361
intro 11362
mp 10818 10822 11363
intro 11364
mp 10810 1221 11365
intro 11366
gen 11367
mp 10790 10799 11368
intro 11369
dne 11370
mp 10783 1221 11371
intro 11372
gen 11373
mp 10705 10774 11374
intro 11375
dne 11376
mp 10702 1221 11377
intro 11378
gen 11379
mp 439 1221 11380
intro 11381
dne 11382
intro 11383
intro 11384
intro 11385
intro 11386
gen 11387
gen 11388
gen 11389
gen 11390
mp 462 10692 11391
intro 11392
* 8817 69
= 11394 1
* 117 83
* 117 69
* 132 11397
= 11398 1
* 117 9142
* 151 153
= 1 11401
spec 11029 70 11030
refl 411
law 11404
subst 11402 411 11400 11403 11405
= 11398 2326
= 11397 1
* 17 153
= 1 11409
= 11409 1
= 11409 70
refl 9142
law 11413
subst 11412 70 2869 2912 11414
subst 11411 10635 10498 10656 11415
subst 11410 9142 10498 11416 11414
* 17 64
= 10999 1
* 1 69
= 11008 59
refl 11420
law 11422
subst 11421 69 8845 10403 11423
* 2869 5
spec 10254 5 10255
* 70 5
= 11020 2869
refl 11427
law 11429
subst 11428 70 2869 2912 11430
= 1 11020
spec 10237 5 10264
subst 11432 11427 11418 11433 11430
subst 11419 11427 11425 11431 11434
subst 11419 11425 11420 11426 11435
subst 11419 11420 10498 11424 11436
= 11397 314
refl 83
law 11439
subst 11438 59 64 10230 11440
subst 11408 11418 10498 11437 11441
subst 11408 10498 9142 11417 11442
refl 11396
law 11444
subst 11407 83 9142 11443 11445
subst 11399 11400 411 11406 11446
spec 9522 59 9525
subst 11395 11396 411 11447 11448
gen 11449
gen 11450
gen 11451
gen 11452
mp 416 11393 11453
intro 11454
spec 398 1 1221
mp 305 11456 1221
* 17 10139
s 11458
= 986 11459
imp 11460 89
all 11461
imp 11462 89
s 59
* 6 11464
= 11465 402
spec 11461 11464 1221
s 64
* 198 11468
* 1 1
* 1 11470
s 11471
= 11469 11472
subst 1403 5 198 1221 1405
* 6 5
s 11475
* 5107 11476
= 11477 1
+ 11470 11471
+ 11470 11479
+ 11470 11480
+ 1 11481
+ 1 11482
+ 1 11483
+ 51 11484
+ 51 11485
* 198 198
* 198 11487
s 11488
* 6 6
* 6 11490
s 11491
= 1 11492
= 11492 1
+ 11485 51
+ 400 401
+ 400 11496
+ 400 11497
+ 5 11498
+ 5 11499
+ 5 11500
+ 51 11501
+ 11502 51
= 11503 1
+ 11484 51
+ 51 11505
+ 11501 51
+ 51 11507
= 11508 292
= 11507 1
+ 51 11483
+ 1 11511
spec 9649 11483 9651
+ 11483 51
+ 1 11514
+ 11500 51
+ 5 11516
= 11517 8
= 11516 1
+ 51 11482
+ 1 11520
spec 9649 11482 9651
+ 11482 51
+ 1 11523
+ 11499 51
+ 5 11525
= 11526 8
= 11525 1
+ 51 11481
+ 1 11529
spec 9649 11481 9651
+ 11481 51
+ 1 11532
+ 11498 51
+ 5 11534
= 11535 8
= 11534 1
+ 51 11480
+ 11470 11538
+ 400 292
+ 400 1
+ 51 11541
= 11540 11542
+ 10139 8
+ 10139 1
+ 5 11545
= 11544 11546
all 11547
spec 34 11470 1221
spec 11548 51 11549
spec 11543 11480 11550
+ 11480 51
+ 11470 11552
+ 11497 51
+ 400 11554
= 11555 11541
= 11554 1
+ 51 11479
+ 11470 11558
spec 11543 11479 11550
+ 11479 51
+ 11470 11561
+ 11496 51
+ 400 11563
= 11564 11541
= 11563 1
+ 51 11471
+ 11470 11567
spec 11543 11471 11550
+ 11471 51
+ 11470 11570
+ 401 51
+ 400 11572
= 11573 11541
+ 401 1
+ 1 401
= 11575 11576
spec 15 11471 1221
spec 11577 51 11578
refl 11571
law 11580
subst 11574 11570 11567 11579 11581
+ 11496 1
+ 400 11575
= 11583 11584
+ 10139 5
+ 11586 1
= 11587 11544
all 11588
spec 23 11470 1221
spec 11589 11471 11590
spec 11585 51 11591
subst 11566 11571 11568 11582 11592
subst 11566 11568 11558 11569 11593
refl 11562
law 11595
subst 11565 11561 11558 11594 11596
+ 11497 1
+ 400 11583
= 11598 11599
spec 11589 11479 11590
spec 11600 51 11601
subst 11557 11562 11559 11597 11602
subst 11557 11559 11538 11560 11603
refl 11553
law 11605
subst 11556 11552 11538 11604 11606
+ 11498 1
+ 400 11598
= 11608 11609
spec 11589 11480 11590
spec 11610 51 11611
subst 11537 11553 11539 11607 11612
subst 11537 11539 11529 11551 11613
refl 11533
law 11615
subst 11536 11532 11529 11614 11616
+ 11499 1
+ 5 11608
= 11618 11619
spec 22 11481 8175
spec 11620 51 11621
subst 11528 11533 11530 11617 11622
subst 11528 11530 11520 11531 11623
refl 11524
law 11625
subst 11527 11523 11520 11624 11626
+ 11500 1
+ 5 11618
= 11628 11629
spec 22 11482 8175
spec 11630 51 11631
subst 11519 11524 11521 11627 11632
subst 11519 11521 11511 11522 11633
refl 11515
law 11635
subst 11518 11514 11511 11634 11636
+ 11501 1
+ 5 11628
= 11638 11639
spec 22 11483 8175
spec 11640 51 11641
subst 11510 11515 11512 11637 11642
subst 11510 11512 11485 11513 11643
refl 11506
law 11645
subst 11509 11505 11485 11644 11646
+ 11502 1
+ 51 11638
= 11648 11649
spec 10185 11484 10186
spec 11650 51 11651
subst 11504 11506 11486 11647 11652
s 11485
= 1 11503
+ 11485 0
s 11656
+ 11502 0
s 11658
= 11659 198
add0 11485
law 11661
refl 11657
law 11663
subst 11660 11656 11485 11662 11664
addS 11485 0
law 11666
subst 11504 11657 11654 11665 11667
refl 11495
law 11669
subst 11655 11495 11654 11668 11670
= 11492 198
= 11491 1
+ 1 11470
+ 1 11674
+ 51 11675
* 292 11676
+ 5 400
+ 5 11678
+ 51 11679
* 2807 11680
= 11681 1
+ 1 11480
+ 11676 11683
+ 5 11497
+ 11680 11685
= 11686 1
+ 11675 11683
+ 51 11688
+ 11679 11685
+ 51 11690
= 11691 292
= 11690 1
+ 11674 11683
+ 1 11694
+ 11678 11685
+ 5 11696
= 11697 8
= 11696 1
+ 11470 11683
+ 1 11700
+ 400 11685
+ 5 11702
= 11703 8
+ 400 8
+ 5 11541
= 11705 11706
spec 11548 1 11549
spec 11707 11480 11708
refl 11701
law 11710
subst 11704 11700 11482 11709 11711
+ 11678 1
= 11713 11706
spec 22 11470 8175
spec 11714 11683 11715
subst 11699 11701 11483 11712 11716
refl 11695
law 11718
subst 11698 11694 11483 11717 11719
+ 11679 1
+ 5 11713
= 11721 11722
spec 22 11674 8175
spec 11723 11683 11724
subst 11693 11695 11484 11720 11725
refl 11689
law 11727
subst 11692 11688 11484 11726 11728
+ 11680 1
+ 51 11721
= 11730 11731
spec 10185 11675 10186
spec 11732 11683 11733
subst 11687 11689 11485 11729 11734
* 51 11676
* 1 11676
+ 11736 11737
* 51 11680
* 5 11680
+ 11739 11740
= 11741 1
+ 11676 11737
+ 11680 11740
= 11744 11730
= 11740 1
* 1 11675
+ 52 11747
* 5 11679
+ 3020 11749
= 11750 1
+ 1 11747
+ 5 11749
= 11753 8
= 11749 1
* 1 11674
+ 11470 11756
* 5 11678
+ 400 11758
= 11759 11541
* 5 8
+ 400 59
= 11761 11762
spec 73 1 3030
spec 11763 11470 11764
refl 11757
law 11766
subst 11760 11756 11479 11765 11767
spec 11763 11674 11764
subst 11755 11757 11480 11768 11769
refl 11752
law 11771
subst 11754 11747 11480 11770 11772
+ 1 11749
= 11750 11774
refl 11748
law 11776
subst 11775 52 1 3038 11777
subst 11751 11752 11683 11773 11778
spec 3045 11675 3046
subst 11746 11748 11683 11779 11780
refl 11743
law 11782
subst 11745 11737 11683 11781 11783
+ 1 11740
= 11741 11785
= 11739 1
* 51 11675
+ 1866 11788
* 51 11679
+ 1866 11790
= 11791 1
+ 51 11788
+ 51 11790
= 11794 292
= 11790 1
* 51 11674
+ 55 11797
* 51 11678
+ 223 11799
= 11800 1
+ 1 11797
+ 5 11799
= 11803 8
= 11799 1
* 51 11470
+ 55 11806
* 51 400
+ 223 11808
= 11809 1
+ 1 11806
+ 5 11808
= 11812 8
spec 56 11470 1221
refl 11811
law 11815
subst 11813 11806 11470 11814 11816
+ 1 11808
= 11809 11818
refl 11807
law 11820
subst 11819 55 1 2934 11821
subst 11810 11811 11674 11817 11822
spec 9617 1 9618
spec 9616 11470 11824
subst 11805 11807 11674 11823 11825
refl 11802
law 11827
subst 11804 11797 11674 11826 11828
+ 1 11799
= 11800 11830
refl 11798
law 11832
subst 11831 55 1 2934 11833
subst 11801 11802 11675 11829 11834
spec 9616 11674 11824
subst 11796 11798 11675 11835 11836
refl 11793
law 11838
subst 11795 11788 11675 11837 11839
+ 1 11790
= 11791 11841
refl 11789
law 11843
subst 11842 1866 51 1867 11844
subst 11792 11793 11676 11840 11845
spec 10327 11675 10328
subst 11787 11789 11676 11846 11847
refl 11738
law 11849
subst 11786 11736 11676 11848 11850
subst 11742 11743 11684 11784 11851
spec 2945 1 2946
spec 2944 11676 11853
subst 11682 11738 11684 11852 11854
subst 11682 11684 11485 11735 11855
* 292 11487
* 2807 11490
= 11858 2942
= 11490 1
* 292 292
* 2807 2807
= 11862 1
+ 292 11674
spec 10184 11674 10741
* 1 292
+ 10325 11866
* 51 2807
* 5 2807
+ 11868 11869
= 11870 1
+ 292 11866
+ 2807 11869
= 11873 10183
= 11869 1
+ 52 11470
+ 3020 400
+ 1 400
= 11877 11878
refl 11876
law 11880
subst 11879 52 1 3038 11881
spec 3045 1 3046
subst 11875 11876 11674 11882 11883
refl 11872
law 11885
subst 11874 11866 11674 11884 11886
+ 1 11869
= 11870 11888
= 11868 1
+ 1866 223
= 11891 1
+ 51 55
+ 51 223
= 11894 292
refl 11893
law 11896
subst 11895 55 1 2934 11897
+ 1 223
= 11891 11899
refl 10326
law 11901
subst 11900 1866 51 1867 11902
subst 11892 11893 292 11898 11903
spec 10327 1 10328
subst 11890 10326 292 11904 11905
refl 11867
law 11907
subst 11889 10325 292 11906 11908
subst 11871 11872 11864 11887 11909
spec 2944 292 11853
subst 11863 11867 11864 11910 11911
subst 11863 11864 11676 11865 11912
* 292 198
* 2807 6
= 11915 2942
refl 11914
law 11917
subst 11916 198 292 10763 11918
* 1 6
= 11490 11920
refl 11487
law 11922
subst 11921 198 292 10763 11923
subst 11860 11914 11861 11919 11924
subst 11860 11861 11676 11913 11925
refl 11857
law 11927
subst 11859 11487 11676 11926 11928
* 1 11490
= 11491 11930
refl 11488
law 11932
subst 11931 198 292 10763 11933
subst 11673 11857 11677 11929 11934
subst 11673 11677 11485 11856 11935
refl 11489
law 11937
subst 11672 11488 11485 11936 11938
subst 11494 11654 11495 11671 11939
subst 11494 11495 11486 11653 11940
subst 11493 11489 11486 11941 11938
+ 51 292
+ 51 11674
* 11943 11944
+ 51 2807
+ 51 11678
* 11946 11947
= 11948 1
+ 1 11683
+ 51 11950
+ 11944 11951
+ 5 11685
+ 51 11953
+ 11947 11954
= 11955 1
+ 11674 11951
+ 51 11957
+ 11678 11954
+ 51 11959
= 11960 292
= 11959 1
+ 11470 11951
+ 1 11963
+ 400 11954
+ 5 11965
= 11966 8
= 11965 1
+ 11470 11950
+ 51 11969
+ 400 11953
+ 51 11971
= 11972 292
= 11971 1
spec 11707 11683 11708
subst 11974 11701 11483 11712 11975
refl 11970
law 11977
subst 11973 11969 11483 11976 11978
spec 11543 11950 11550
subst 11968 11970 11511 11979 11980
refl 11964
law 11982
subst 11967 11963 11511 11981 11983
spec 11714 11951 11715
subst 11962 11964 11512 11984 11985
subst 11962 11512 11485 11513 11986
refl 11958
law 11988
subst 11961 11957 11485 11987 11989
+ 11947 1
+ 51 11713
= 11991 11992
spec 10185 11674 10186
spec 11993 11951 11994
subst 11956 11958 11486 11990 11995
* 51 11944
* 292 11944
+ 11997 11998
* 51 11947
* 2807 11947
+ 12000 12001
= 12002 1
+ 11944 11998
+ 11947 12001
= 12005 11991
= 12001 1
+ 1 11479
+ 11944 12008
+ 5 11496
+ 11947 12010
= 12011 1
+ 11674 12008
+ 51 12013
+ 11678 12010
+ 51 12015
= 12016 292
= 12015 1
+ 11470 12008
+ 1 12019
+ 400 12010
+ 5 12021
= 12022 8
spec 11707 11479 11708
refl 12020
law 12025
subst 12023 12019 11683 12024 12026
spec 11714 12008 11715
subst 12018 12020 11950 12027 12028
refl 12014
law 12030
subst 12017 12013 11950 12029 12031
spec 11993 12008 11994
subst 12012 12014 11951 12032 12033
* 1 11944
+ 11997 12035
* 5 11947
+ 12000 12037
= 12038 1
+ 11944 12035
+ 11947 12037
= 12041 11991
= 12037 1
+ 52 11756
+ 3020 11758
= 12045 1
+ 1 11756
+ 5 11758
= 12048 8
refl 12047
law 12050
subst 12049 11756 11479 11765 12051
+ 1 11758
= 12045 12053
refl 12044
law 12055
subst 12054 52 1 3038 12056
subst 12046 12047 12008 12052 12057
spec 3045 11674 3046
subst 12043 12044 12008 12058 12059
refl 12040
law 12061
subst 12042 12035 12008 12060 12062
+ 1 12037
= 12038 12064
= 12000 1
+ 1866 11797
+ 1866 11799
= 12068 1
+ 51 11797
+ 51 11799
= 12071 292
refl 12070
law 12073
subst 12072 11797 11674 11826 12074
= 12068 11830
refl 12067
law 12077
subst 12076 1866 51 1867 12078
subst 12069 12070 11944 12075 12079
spec 10327 11674 10328
subst 12066 12067 11944 12080 12081
refl 12036
law 12083
subst 12065 11997 11944 12082 12084
subst 12039 12040 12009 12063 12085
spec 2944 11944 11853
subst 12007 12036 12009 12086 12087
subst 12007 12009 11951 12034 12088
refl 12004
law 12090
subst 12006 11998 11951 12089 12091
+ 1 12001
= 12002 12093
refl 11999
law 12095
subst 12094 11997 11944 12082 12096
subst 12003 12004 11952 12092 12097
* 11946 1
+ 55 2942
= 12099 12100
spec 2945 292 2946
spec 12101 11944 12102
subst 11949 11999 11952 12098 12103
subst 11949 11952 11486 11996 12104
* 198 1
s 12106
* 11943 12107
* 11946 11476
= 12109 12099
= 11476 1
+ 11674 51
+ 11678 51
= 12113 1
+ 51 11470
+ 1 12115
spec 9649 11470 9651
+ 11470 51
+ 1 12118
+ 400 51
+ 5 12120
= 12121 8
= 11541 11878
spec 15 11470 1221
spec 12123 51 12124
refl 12119
law 12126
subst 12122 12118 12115 12125 12127
spec 11714 51 11715
subst 12114 12119 12116 12128 12129
subst 12114 12116 11944 12117 12130
s 11674
= 1 12113
+ 11674 0
s 12134
+ 11678 0
s 12136
= 12137 198
add0 11674
law 12139
refl 12135
law 12141
subst 12138 12134 11674 12140 12142
addS 11674 0
law 12144
subst 12114 12135 12132 12143 12145
refl 12112
law 12147
subst 12133 12112 12132 12146 12148
= 11476 198
= 11475 1
* 292 1
* 2807 5
= 12153 1
+ 55 11470
+ 223 400
= 12156 11878
refl 12155
law 12158
subst 12157 55 1 2934 12159
spec 2944 1 11853
subst 12154 12155 11674 12160 12161
= 11475 64
refl 12106
law 12164
subst 12163 198 292 10763 12165
subst 12151 12152 11674 12162 12166
refl 12107
law 12168
subst 12150 12106 11674 12167 12169
subst 12111 12132 12112 12149 12170
subst 12111 12112 11944 12131 12171
refl 12108
law 12173
subst 12110 12107 11944 12172 12174
* 1 11476
= 11477 12176
s 198
= 5107 1
+ 292 51
+ 2807 51
= 12181 1
+ 51 4256
+ 51 2831
= 12184 292
refl 12183
law 12186
subst 12185 4256 292 10746 12187
spec 10184 51 10741
subst 12182 12183 11943 12188 12189
s 292
= 1 12181
+ 292 0
s 12193
+ 2807 0
s 12195
= 12196 198
add0 292
law 12198
refl 12194
law 12200
subst 12197 12193 292 12199 12201
addS 292 0
law 12203
subst 12182 12194 12191 12202 12204
refl 12180
law 12206
subst 12192 12180 12191 12205 12207
= 5107 198
refl 12178
law 12210
subst 12209 198 292 10763 12211
subst 12179 12191 12180 12208 12212
subst 12179 12180 11943 12190 12213
* 12178 12107
refl 12215
law 12216
subst 12177 12178 11943 12214 12217
subst 11478 12108 11945 12175 12218
subst 11478 11945 11486 12105 12219
subst 11478 11486 11489 11942 12220
subst 11473 198 5 11474 12221
mp 11466 11467 12222
intro 12223
mp 11463 1221 12224
intro 12225
gen 12226
mp 201 11457 12227
intro 12228
dne 12229
intro 12230
gen 12231
mp 408 11455 12232
intro 12233
spec 203 1 1221
mp 305 2233 1221
mp 2229 12236 2239
intro 12237
mp 197 12235 12238
intro 12239
gen 12240
mp 399 12234 12241
intro 12242
imp 386 89
all 12244
= 6821 17
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 677 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
* 198 5
spec 376 12256 1221
spec 12255 17 12257
imp 685 89
all 12259
imp 12260 89
spec 12259 1 1221
imp 6828 685
* 442 1
+ 12264 5
= 12265 573
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 4588 12270
imp 12271 89
imp 12272 4597
all 12273
= 379 580
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 247 12279
imp 12280 89
= 580 249
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 247 12286
imp 12287 89
imp 12281 12288
all 12289
all 12290
spec 390 117 1221
spec 12291 17 12292
spec 12274 5 12293
spec 12263 1 12294
mp 386 12295 1221
mp 256 12262 12296
intro 12297
mp 12261 1221 12298
intro 12299
gen 12300
mp 12245 12258 12301
intro 12302
dne 12303
gen 12304
gen 12305
gen 12306
mp 397 12243 12307
intro 12308
mp 385 1221 6967
intro 12310
dne 12311
mp 247 1221 12312
mp 383 1221 1221
intro 12314
intro 12315
mp 385 1221 12316
intro 12317
dne 12318
spec 525 1 1221
= 425 1
= 1 6980
subst 12322 379 132 1221 6991
subst 12321 379 249 6992 12323
mp 250 12320 12324
intro 12325
mp 527 1221 12326
intro 12327
gen 12328
mp 382 12319 12329
intro 12330
dne 12331
mp 253 12313 12332
intro 12333
intro 12334
gen 12335
gen 12336
gen 12337
gen 12338
mp 391 12309 12339
intro 12340
= 365 173
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 363 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 375 12351
all 12352
= 7 173
imp 12354 89
all 12355
imp 12356 89
+ 986 5
= 12358 0
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 12357 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
ind 375
+ 58 0
= 12370 0
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 296 12375
imp 12376 89
spec 12366 0 1221
mp 296 1221 10707
* 198 0
+ 12380 0
= 12381 0
spec 12372 0 1221
* 6 0
+ 12384 0
= 12385 1
mul0 198
law 12387
add0 12380
law 12389
subst 12386 12380 0 12388 12390
mp 12382 12383 12391
intro 12392
mp 12374 12379 12393
intro 12394
mp 12377 12378 12395
intro 12396
mp 12368 12369 12397
+ 632 5
= 12399 359
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 9813 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
mp 369 1221 1221
intro 12410
intro 12411
mp 371 1221 12412
intro 12413
dne 12414
+ 3307 5
= 12416 622
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 9904 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
= 6 359
imp 12427 89
= 4799 622
imp 12429 89
all 12430
imp 12431 89
+ 632 173
= 12433 359
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 12432 12438
imp 12439 89
spec 12424 6 1221
imp 2830 89
= 4804 5
imp 12443 89
all 12444
imp 12445 89
imp 12442 12446
imp 1822 12447
spec 215 6 1221
spec 12448 359 12449
mp 6142 12450 1221
mp 12428 12451 1221
mp 12432 1221 12452
+ 364 6
= 12454 173
spec 12435 1 1221
+ 629 173
= 12457 1
s 365
s 7013
= 12460 198
refl 12459
law 12462
subst 12461 365 17 1221 12463
addS 364 5
law 12465
subst 12458 12459 173 12464 12466
mp 12455 12456 12467
intro 12468
mp 12437 12453 12469
intro 12470
mp 12440 12441 12471
intro 12472
mp 12426 1221 12473
intro 12474
+ 632 0
= 12476 359
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 3534 12481
imp 12482 89
spec 12424 0 1221
spec 296 117 1221
mp 3534 1221 12485
* 359 198
+ 12487 0
= 12488 173
spec 12478 198 1221
+ 7447 0
= 12491 1
+ 364 359
= 7293 1
+ 64 1
+ 64 173
= 12495 12496
= 1 622
= 1 173
refl 6
law 12500
subst 12499 6 359 1221 12501
refl 359
law 12503
subst 12498 359 6 12502 12504
+ 58 6
refl 12506
law 12507
subst 12497 6 359 12505 12508
subst 12494 12454 173 12467 12509
mulS 359 1
law 12511
add0 12487
law 12513
subst 12492 12487 12493 12512 12514
subst 12492 12493 173 12510 12515
mp 12489 12490 12516
intro 12517
mp 12480 12486 12518
intro 12519
mp 12483 12484 12520
intro 12521
mp 12426 1221 12522
intro 12523
mp 12428 12475 12524
intro 12525
dne 12526
mp 12426 1221 12527
intro 12528
gen 12529
mp 368 12415 12530
intro 12531
dne 12532
intro 12533
mp 371 1221 7184
intro 12535
dne 12536
mp 363 12534 12537
mp 12409 1221 12538
intro 12539
gen 12540
mp 374 1221 12541
intro 12542
dne 12543
intro 12544
gen 12545
mp 12353 12398 12546
gen 12547
mp 377 12341 12548
intro 12549
= 8 359
imp 12551 89
all 12552
imp 12553 89
imp 12554 344
imp 305 12555
all 12556
imp 12557 348
imp 12558 89
imp 12559 89
imp 305 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 356 12565
all 12566
= 8 0
imp 12568 89
all 12569
imp 12570 89
imp 12571 344
imp 305 12572
all 12573
imp 12574 205
imp 12575 89
imp 12576 89
imp 305 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
ind 356
= 59 173
imp 12584 89
all 12585
imp 12586 89
imp 12571 12587
imp 305 12588
all 12589
imp 107 89
imp 12590 12591
imp 12592 89
imp 12593 89
imp 296 12594
imp 12595 89
spec 12580 198 1221
= 292 0
imp 12598 89
all 12599
imp 12600 89
spec 186 0 1221
spec 1679 1 1680
spec 1678 0 12603
mp 305 12604 1221
mp 12571 12605 1221
mp 12601 12602 12606
intro 12607
dne 12608
intro 12609
intro 12610
gen 12611
mp 12590 1221 12612
mp 107 12613 6803
intro 12614
mp 12593 12379 12615
intro 12616
mp 12596 12597 12617
intro 12618
mp 12582 12583 12619
= 8 622
imp 12621 89
all 12622
imp 12623 89
imp 12624 344
imp 305 12625
all 12626
imp 696 89
imp 12627 12628
imp 12629 89
imp 12630 89
imp 305 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
* 5 173
= 292 12637
imp 12638 89
all 12639
imp 12640 89
* 17 359
= 59 12642
imp 12643 89
all 12644
imp 12645 89
imp 12554 12646
imp 305 12647
all 12648
= 118 12637
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12649 12654
imp 12655 89
imp 12656 89
imp 12641 12657
imp 12658 89
spec 12634 11920 1221
= 292 173
imp 12661 89
all 12662
imp 12663 89
spec 312 1 1221
spec 311 6 12665
mp 305 12666 1221
spec 296 5 1221
mp 12664 12667 12668
mp 12641 1221 12669
imp 12499 89
= 70 117
imp 12672 89
all 12673
imp 12674 89
= 70 153
imp 12676 89
all 12677
imp 12678 89
imp 12675 12679
spec 325 1 1221
spec 324 5 12681
spec 12680 173 12682
imp 424 477
imp 305 12684
spec 12685 1 1221
mp 305 12686 1221
spec 327 17 10022
spec 214 173 7538
mp 12554 12689 1221
mp 12671 12690 1221
mp 363 12688 12691
mp 340 12687 12692
mp 344 12683 12693
mp 12646 1221 12694
intro 12695
= 64 12637
spec 12644 5 1221
= 2869 12642
subst 1214 1 173 1221 2238
* 1 359
= 364 12701
spec 66 173 1221
spec 12702 5 12703
subst 12699 173 1 12700 12704
mp 12697 12698 12705
intro 12706
mp 12646 1221 12707
intro 12708
mp 12671 12696 12709
intro 12710
dne 12711
intro 12712
intro 12713
gen 12714
mp 12649 1221 12715
= 8 12637
imp 12717 89
all 12718
imp 12719 89
spec 3444 1 3445
spec 7699 11920 12721
mp 126 12722 1221
spec 335 1 1221
spec 334 6 12724
mp 12664 12725 12668
mp 12720 12723 12726
mp 12653 12716 12727
intro 12728
mp 12656 12670 12729
intro 12730
mp 12659 12660 12731
intro 12732
intro 12733
mp 126 1221 1221
intro 12735
intro 12736
mp 349 1221 12737
intro 12738
dne 12739
mp 126 12734 12740
intro 12741
mp 347 1221 1221
intro 12743
intro 12744
mp 349 1221 12745
intro 12746
dne 12747
mp 347 12742 12748
intro 12749
mp 350 1221 1221
intro 12751
intro 12752
mp 352 1221 12753
intro 12754
dne 12755
mp 350 12750 12756
intro 12757
mp 352 1221 6104
intro 12759
dne 12760
mp 305 12758 12761
intro 12762
mp 353 12763 1221
mp 12636 1221 12764
intro 12765
gen 12766
mp 355 1221 12767
intro 12768
dne 12769
intro 12770
gen 12771
mp 12567 12620 12772
gen 12773
mp 358 12550 12774
intro 12775
+ 8228 1
= 12777 69
imp 12778 89
all 12779
imp 12780 89
= 25 8228
imp 12782 89
all 12783
imp 12784 89
= 118 9027
imp 12786 89
all 12787
imp 12788 89
+ 9027 1
= 12790 5
imp 12791 89
all 12792
imp 12793 89
imp 12794 126
imp 12789 12795
spec 7700 3020 7701
spec 12796 59 12797
= 5 3020
spec 7545 3020 7546
= 1 8228
refl 3020
law 12802
subst 12801 3020 5 8251 12803
mp 12799 12800 12804
mp 12785 12798 12805
= 12790 153
imp 12807 89
all 12808
imp 12809 89
imp 305 12810
imp 9835 12811
= 152 3448
imp 12813 89
all 12814
imp 12815 89
imp 113 12816
imp 7750 12817
all 12818
= 1597 117
imp 12820 89
all 12821
imp 12822 89
* 425 17
+ 12824 1
= 12825 153
imp 12826 89
all 12827
imp 12828 89
imp 113 12829
imp 12823 12830
all 12831
all 12832
spec 162 5 1221
spec 12833 5 12834
spec 12819 51 12835
spec 12812 1 12836
mp 1941 12837 1999
mp 305 12838 1221
mp 12781 12806 12839
intro 12840
gen 12841
gen 12842
mp 336 12776 12843
intro 12844
+ 2835 1
= 12846 2831
imp 12847 89
all 12848
imp 12849 89
= 2979 18
imp 12851 89
all 12852
imp 12853 89
imp 12854 7697
all 12855
spec 171 5 1221
spec 12856 1 12857
spec 169 51 12858
= 174 2831
imp 12860 89
all 12861
imp 12862 89
= 12846 173
imp 12864 89
all 12865
imp 12866 89
+ 2759 1
= 12868 359
imp 12869 89
all 12870
imp 12871 89
= 12868 5
imp 12873 89
all 12874
imp 12875 89
imp 1822 12876
imp 12872 12877
+ 2761 1
= 12879 17
imp 12880 89
all 12881
imp 12882 89
= 12879 5
imp 12884 89
all 12885
imp 12886 89
imp 113 12887
imp 12883 12888
all 12889
spec 130 2831 1221
spec 12890 6 12891
spec 12878 4256 12892
= 2831 6
imp 2837 12876
spec 115 2831 1221
spec 12895 6 12896
subst 12499 6 2807 2853 12501
subst 2837 2807 6 12898 2834
mp 12894 12897 12899
mp 12867 12893 12900
= 7 2831
imp 12902 89
all 12903
imp 12904 89
= 726 173
imp 12906 89
all 12907
imp 12908 89
imp 191 1822
imp 12909 12910
spec 1929 198 1930
spec 12911 4256 12912
mp 178 12913 1221
= 198 4256
imp 10744 191
spec 115 198 1221
spec 12916 4256 12917
subst 10747 4256 292 10746 10761
subst 10744 292 4256 12919 10763
mp 12915 12918 12920
mp 12905 12914 12921
mp 12863 12901 12922
mp 12850 12859 12923
intro 12924
gen 12925
gen 12926
mp 329 12845 12927
intro 12928
= 2326 409
imp 12930 89
all 12931
imp 12932 89
* 117 64
= 12934 69
spec 12931 64 1221
* 132 8845
= 12937 1
* 314 5
* 3448 17
= 12940 2869
refl 12939
law 12942
subst 12941 314 17 1221 12943
= 1 12940
spec 9523 1 9524
spec 9072 5 12946
subst 12945 12939 12934 12947 12943
subst 12938 12939 69 12944 12948
mp 12935 12936 12949
intro 12950
mp 12933 1221 12951
intro 12952
gen 12953
mp 317 1221 12954
intro 12955
dne 12956
intro 12957
gen 12958
gen 12959
gen 12960
mp 326 12929 12961
intro 12962
+ 1866 1
= 12964 69
imp 12965 89
all 12966
imp 12967 89
= 292 1866
imp 12969 89
all 12970
imp 12971 89
= 12964 5
imp 12973 89
all 12974
imp 12975 89
imp 12976 305
imp 12972 12977
spec 1679 1866 1680
spec 12978 59 12979
= 51 1866
= 51 1
imp 12982 305
spec 115 51 1221
spec 12983 1866 12984
= 1 1866
refl 1866
law 12987
subst 12986 1866 51 1867 12988
mp 12981 12985 12989
mp 12972 12980 12990
= 12964 153
imp 12992 89
all 12993
imp 12994 89
imp 305 12995
imp 554 12996
= 7761 3448
imp 12998 89
all 12999
imp 13000 89
imp 113 13001
imp 420 13002
all 13003
spec 7776 5 7777
spec 13004 51 13005
spec 12997 1 13006
mp 301 13007 1221
mp 305 13008 1221
mp 12968 12991 13009
intro 13010
intro 13011
gen 13012
gen 13013
mp 313 12963 13014
intro 13015
imp 102 296
spec 180 0 1221
spec 13017 1 13018
mp 102 13019 3460
gen 13020
mp 297 13016 13021
intro 13022
= 51 230
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 228 13028
imp 13029 89
= 51 249
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 247 13035
imp 13036 89
= 51 268
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 266 13042
imp 13043 89
imp 13037 13044
imp 241 13045
all 13046
all 13047
imp 13030 89
imp 13048 13049
imp 13050 89
imp 13051 89
imp 13030 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
spec 289 51 1221
s 1866
= 222 13059
imp 13060 89
all 13061
imp 13062 89
* 1 13059
+ 13064 51
= 51 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 13063 13070
imp 13071 89
* 173 51
s 13073
= 7 13074
imp 13075 89
all 13076
imp 13077 89
* 1 13074
+ 13079 5
= 51 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
* 260 51
s 13088
= 259 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 257
= 51 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
imp 13087 13102
imp 241 13103
all 13104
all 13105
imp 13072 89
imp 13106 13107
imp 13108 89
imp 13109 89
imp 13072 13110
imp 13111 89
spec 13055 51 1221
+ 221 0
= 13114 13059
spec 13061 0 1221
= 13114 1
+ 51 51
= 1 13059
= 13059 1
= 1 13118
= 13118 1
+ 51 0
s 13123
= 13124 198
add0 51
law 13126
refl 13124
law 13128
subst 13125 13123 51 13127 13129
addS 51 0
law 13131
subst 13122 13124 221 13130 13132
refl 13118
law 13134
subst 13121 13118 221 13133 13135
= 13059 198
refl 13059
law 13138
subst 13137 1866 51 1867 13139
subst 13120 221 13118 13136 13140
subst 13119 13059 13118 13141 13139
+ 13118 0
add0 13118
law 13144
= 13114 10749
refl 13114
law 13147
subst 13146 221 13118 13136 13148
subst 13117 13143 13118 13145 13149
subst 13117 13118 13059 13142 13150
mp 13115 13116 13151
intro 13152
mp 13063 1221 13153
* 0 13059
+ 13155 51
= 51 13156
spec 13067 0 1221
= 1 13156
= 13156 1
+ 0 51
spec 3 51 1221
= 13156 4256
= 13155 1
* 0 13118
spec 49 13118 1221
= 13155 48
refl 13155
law 13168
subst 13167 13059 13118 13141 13169
subst 13164 13165 0 13166 13170
refl 13156
law 13172
subst 13163 13155 0 13171 13173
subst 13160 13161 51 13162 13174
subst 13159 13156 51 13175 13173
mp 13157 13158 13176
intro 13177
mp 13069 13154 13178
intro 13179
mp 13072 1221 13180
mp 13106 1221 6198
mp 13072 13182 13180
intro 13183
mp 13109 13181 13184
intro 13185
mp 13112 13113 13186
intro 13187
mp 13057 13058 13188
intro 13189
mp 291 13023 13190
intro 13191
spec 1929 1 1930
spec 9790 5 13193
spec 5088 1 5089
mp 113 13195 1221
mp 192 13196 1221
mp 191 13194 13197
mp 209 13198 1221
mp 6179 6180 13199
intro 13200
dne 13201
intro 13202
intro 13203
gen 13204
gen 13205
mp 220 13192 13206
intro 13207
mp 197 12235 1221
spec 885 1 1221
+ 622 5
= 13211 1
= 1 138
refl 140
law 13214
subst 13213 140 17 1221 13215
subst 3321 17 140 13216 3329
= 13211 133
+ 51 5940
+ 117 198
+ 132 6
= 1 13221
= 13221 1
+ 132 2807
= 13224 1
+ 51 2920
= 13226 292
spec 2765 1 2766
refl 2957
law 13229
subst 13227 118 5940 13228 13230
spec 2820 1 2826
subst 13225 2957 13219 13231 13232
= 13221 133
refl 13220
law 13235
subst 13234 198 292 10763 13236
subst 13223 2956 13219 13233 13237
subst 13222 13220 13219 13238 13236
+ 2747 1
+ 2954 5
= 13241 1
+ 2954 1
= 13243 2819
spec 10185 117 10186
spec 13244 1 13245
subst 13242 2957 13219 13231 13246
= 13211 13
refl 726
law 13249
subst 13248 359 2747 4441 13250
subst 13212 13240 13219 13247 13251
subst 13212 13219 13220 13239 13252
subst 13218 198 5 11474 13253
subst 13212 140 17 13217 13254
mp 9785 13210 13255
intro 13256
mp 887 1221 13257
intro 13258
gen 13259
mp 201 13209 13260
intro 13261
dne 13262
mp 9788 1221 13263
intro 13264
= 117 118
= 1 4425
refl 2561
law 13268
subst 13267 2561 17 2563 13269
subst 13266 0 1 2239 13270
subst 4065 25 5 1221 13271
mp 37 1221 13272
intro 13273
dne 13274
mp 9788 1221 13275
intro 13276
mp 197 13265 13277
intro 13278
dne 13279
mp 9788 1221 13280
intro 13281
gen 13282
mp 112 1221 13283
intro 13284
dne 13285
intro 13286
intro 13287
gen 13288
gen 13289
mp 216 13208 13290
intro 13291
= 8 173
imp 13293 89
all 13294
imp 13295 89
imp 880 13296
all 13297
imp 211 13298
all 13299
imp 102 89
imp 13301 12571
all 13302
ind 211
mp 102 1221 3460
intro 13305
dne 13306
intro 13307
gen 13308
mp 13303 13304 13309
= 25 359
imp 13311 89
all 13312
imp 13313 89
spec 180 1 1221
spec 179 17 13315
imp 12628 424
spec 13317 1 1221
= 623 6
imp 13319 89
all 13320
imp 13321 89
imp 696 13322
spec 180 17 1221
spec 13323 1 13324
mp 126 13325 1221
subst 1619 198 5 11474 13326
mp 9788 1221 13327
intro 13328
mp 348 13318 13329
mp 340 13316 13330
subst 12624 198 5 11474 13331
mp 13314 1221 13332
intro 13333
gen 13334
mp 201 13209 13335
intro 13336
dne 13337
mp 13296 1221 13338
intro 13339
spec 102 6 1221
subst 12554 0 1 2239 13341
mp 13296 1221 13342
intro 13343
mp 197 13340 13344
intro 13345
dne 13346
intro 13347
gen 13348
intro 13349
gen 13350
mp 13300 13310 13351
mp 212 13292 13352
intro 13353
= 198 0
imp 13355 89
= 6 198
imp 13357 89
all 13358
imp 13359 89
imp 13356 13360
imp 203 13361
all 13362
= 0 0
imp 13364 89
= 0 198
imp 13366 89
all 13367
imp 13368 89
imp 13365 13369
ind 203
mp 13364 1221 3463
intro 13372
dne 13373
intro 13374
mp 13370 13371 13375
= 198 198
spec 13358 1 1221
refl 198
law 13379
mp 13377 13378 13380
intro 13381
intro 13382
intro 13383
gen 13384
mp 13363 13376 13385
mp 204 13354 13386
intro 13387
mp 191 13194 1221
spec 115 1 1221
spec 114 5 13390
mp 1214 13391 1406
mp 209 13389 13392
mp 6179 6180 13393
intro 13394
intro 13395
gen 13396
gen 13397
mp 195 13388 13398
intro 13399
nz 1
law 13401
+ 5 198
= 13403 2838
+ 1 6
= 13405 10749
= 6 0
imp 13406 13407
+ 1 173
= 13409 13
= 173 5
imp 13410 13411
all 13412
spec 46 198 1221
spec 13413 0 13414
spec 13408 5 13415
+ 17 6
= 13417 1
= 1 2561
refl 2838
law 13420
subst 13419 2838 5 2843 13421
subst 10721 5 2838 13422 1221
+ 17 2807
= 13424 1
spec 2751 1 2757
subst 13425 9648 10718 10728 13426
= 13417 25
refl 13403
law 13429
subst 13428 198 292 10763 13430
subst 13418 9647 10718 13427 13431
subst 13418 10718 7 10739 13432
subst 13418 7 2838 13423 13433
mp 13404 13416 13434
mp 13355 13402 13435
mp 89 1221 13436
intro 13437
gen 13438
mp 184 1221 13439
intro 13440
dne 13441
intro 13442
gen 13443
mp 187 13400 13444
intro 13445
spec 12907 1 1221
+ 359 5
= 13448 198
= 1 140
refl 25
law 13451
subst 13450 25 5 1221 13452
subst 1403 5 25 13453 1405
= 13448 1
+ 51 42
s 25
= 1 2736
= 2736 1
+ 42 51
= 2743 1
+ 1 2809
spec 9649 17 9651
+ 1 2835
= 2760 8
refl 13464
law 13466
subst 13465 2835 2809 11116 13467
+ 2739 1
= 13469 2753
spec 22 17 8175
spec 13470 51 13471
subst 13461 13464 13462 13468 13472
subst 13461 13462 13456 13463 13473
s 42
= 1 2743
+ 42 0
s 13477
= 2784 198
add0 42
law 13480
refl 13478
law 13482
subst 13479 13477 42 13481 13483
addS 42 0
law 13485
subst 13461 13478 13475 13484 13486
refl 13460
law 13488
subst 13476 13460 13475 13487 13489
= 2736 198
spec 5941 1 5942
refl 13457
law 13493
subst 13491 25 42 13492 13494
subst 13459 13475 13460 13490 13495
subst 13459 13460 13456 13474 13496
subst 13458 13457 13456 13497 13494
+ 2747 5
= 13499 1
= 2812 292
refl 2750
law 13502
subst 13501 25 42 13492 13503
= 13240 2957
spec 10185 17 10186
spec 13505 1 13506
subst 13500 2750 13456 13504 13507
= 13448 13
refl 174
law 13510
subst 13509 173 2809 11129 13511
subst 13455 10729 13456 13508 13512
subst 13455 13456 13457 13498 13513
subst 13449 25 5 13454 13514
mp 175 13447 13515
intro 13516
mp 12909 1221 13517
intro 13518
gen 13519
mp 112 1221 13520
intro 13521
dne 13522
intro 13523
gen 13524
gen 13525
mp 181 13446 13526
intro 13527
spec 135 1 1221
+ 118 5
= 13530 18
= 2979 118
= 2920 117
imp 13532 13533
= 5641 8
= 5640 5
imp 13535 13536
all 13537
spec 40 118 1221
spec 13538 17 13539
spec 13534 5 13540
+ 2920 17
= 13542 1
+ 1 2739
+ 138 5
= 1 13545
= 13545 1
+ 2744 5
= 13548 1
+ 5 5940
spec 32 117 8473
+ 17 2920
= 13552 25
refl 2753
law 13554
subst 13553 118 5940 13228 13555
spec 2773 1 2777
subst 13549 2753 13550 13556 13557
subst 13549 13550 13544 13551 13558
= 13545 13
refl 164
law 13561
subst 13560 140 2739 2800 13562
subst 13547 13469 13544 13559 13563
subst 13546 164 13544 13564 13562
+ 5940 5
+ 5 132
+ 13567 17
= 13568 1
+ 1 140
+ 5 138
= 13571 8
refl 13570
law 13573
subst 13572 140 2739 2800 13574
+ 13567 1
= 13576 2960
spec 22 117 8175
spec 13577 5 13578
subst 13569 13570 13544 13575 13579
= 13542 42
refl 13530
law 13582
subst 13581 118 5940 13228 13583
subst 13543 13566 13544 13580 13584
subst 13543 13544 164 13565 13585
subst 13543 164 18 1221 13586
mp 13531 13541 13587
mp 119 13529 13588
intro 13589
mp 137 1221 13590
intro 13591
gen 13592
mp 167 1221 13593
intro 13594
dne 13595
intro 13596
gen 13597
gen 13598
gen 13599
mp 172 13528 13600
intro 13601
= 4338 151
imp 13603 89
all 13604
imp 13605 89
= 4350 4179
imp 13607 89
all 13608
imp 13609 89
+ 2896 2326
+ 4179 13611
= 13612 151
spec 13608 13611 1221
+ 4250 64
+ 4198 13615
= 13616 2909
= 1 8021
refl 536
law 13619
subst 13618 536 132 1221 13620
subst 6982 132 536 13621 6984
* 8021 5
+ 4250 13623
+ 4198 13624
* 8021 1
= 13625 13626
= 1 2920
refl 118
law 13629
subst 13628 118 17 1221 13630
subst 3321 17 118 13631 3329
= 13625 1
+ 2896 8954
+ 2900 13634
+ 64 13635
* 536 118
* 8021 2920
= 1 13638
= 13638 1
+ 5 425
* 13641 5940
+ 17 573
* 13643 13567
= 13644 1
+ 64 2896
+ 2900 8954
+ 13646 13647
+ 8845 4250
* 132 573
+ 8079 13650
+ 13649 13651
= 13652 1
+ 2896 13647
+ 64 13654
+ 4250 13651
+ 8845 13656
= 13657 8863
+ 4250 8106
+ 8079 4251
= 13659 13660
spec 11172 2900 11173
spec 13661 8954 13662
refl 13655
law 13664
subst 13658 13654 13635 13663 13665
+ 13649 1
+ 8845 4251
= 13667 13668
spec 8974 2896 8975
spec 13669 13647 13670
subst 13653 13655 13636 13666 13671
* 5 5940
* 425 5940
+ 13673 13674
* 17 13567
* 573 13567
+ 13676 13677
= 13678 1
+ 13646 13674
+ 13649 13677
= 13681 13667
= 13677 1
+ 2369 4179
+ 8674 4198
= 13685 1
+ 2900 4179
+ 8079 4198
= 13688 8106
spec 8680 117 8681
refl 13687
law 13691
subst 13689 4179 8954 13690 13692
+ 1 4198
= 13685 13694
refl 13684
law 13696
subst 13695 2369 2900 8682 13697
subst 13686 13687 13647 13693 13698
* 573 8
+ 8674 3064
= 13700 13701
* 580 8
* 580 5
+ 13704 11290
= 13703 13705
all 13706
spec 74 425 1221
spec 13707 1 13708
spec 13702 117 13709
subst 13683 13684 13647 13699 13710
refl 13680
law 13712
subst 13682 13674 13647 13711 13713
+ 1 13677
= 13678 13715
= 13676 1
+ 59 2896
+ 69 4250
= 13719 4252
refl 13718
law 13721
subst 13720 59 64 10230 13722
spec 8242 1 8243
spec 72 117 13724
subst 13717 13718 13646 13723 13725
refl 13675
law 13727
subst 13716 13673 13646 13726 13728
subst 13679 13680 13648 13714 13729
* 13643 1
+ 70 3064
= 13731 13732
* 140 1
+ 314 59
= 13734 13735
all 13736
spec 80 5 1221
spec 13737 425 13738
spec 13733 5940 13739
subst 13645 13675 13648 13730 13740
subst 13645 13648 13636 13672 13741
* 13641 118
* 13643 2920
= 13744 13731
refl 13743
law 13746
subst 13745 118 5940 13228 13747
* 1 2920
= 13638 13749
spec 8329 5 8330
refl 13637
law 13752
subst 13750 536 13641 13751 13753
subst 13640 13743 13642 13748 13754
subst 13640 13642 13636 13742 13755
subst 13639 13637 13636 13756 13753
+ 2900 2896
+ 64 13758
+ 8954 13759
+ 8079 4250
+ 8845 13761
+ 13650 13762
= 13763 1
+ 8954 13758
+ 64 13765
+ 13650 13761
+ 8845 13767
= 13768 8863
= 13767 1
+ 8954 2896
+ 2900 13771
+ 13650 4250
+ 8079 13773
= 13774 8106
+ 13650 1
+ 1 13650
= 13776 13777
spec 15 8954 1221
spec 13778 2896 13779
refl 13772
law 13781
subst 13775 13771 13634 13780 13782
+ 13650 8106
+ 8079 13776
= 13784 13785
* 425 580
+ 13787 8
+ 13787 1
+ 5 13789
= 13788 13790
all 13791
spec 34 8954 1221
spec 13792 2900 13793
spec 13786 2896 13794
subst 13770 13772 13635 13783 13795
refl 13766
law 13797
subst 13769 13765 13635 13796 13798
+ 13650 8863
+ 8845 13776
= 13800 13801
spec 13792 64 13793
spec 13802 13758 13803
subst 13764 13766 13636 13799 13804
* 536 1
+ 2896 13806
+ 8954 13807
+ 13650 13624
= 13809 13776
= 13624 1
+ 64 2900
+ 2896 13812
+ 8845 8079
+ 4250 13814
= 13815 1
+ 2896 2900
+ 64 13817
+ 4250 8079
+ 8845 13819
= 13820 8863
spec 4253 2900 4254
refl 13818
law 13823
subst 13821 13817 13758 13822 13824
+ 4250 8863
= 13826 13668
spec 11172 64 11173
spec 13827 2900 13828
subst 13816 13818 13759 13825 13829
= 13624 4251
= 13623 1
* 13641 1
* 13643 5
= 13834 1
+ 59 2369
+ 69 8674
= 13837 1
+ 64 2369
+ 8845 8674
= 13840 8863
refl 13839
law 13842
subst 13841 2369 2900 8682 13843
= 13837 8686
refl 13836
law 13846
subst 13845 59 64 10230 13847
subst 13838 13839 13812 13844 13848
spec 13733 1 13739
subst 13835 13836 13812 13849 13850
= 13623 64
refl 13806
law 13853
subst 13852 536 13641 13751 13854
subst 13832 13833 13812 13851 13855
refl 13807
law 13857
subst 13831 13806 13812 13856 13858
subst 13811 13813 13759 13830 13859
refl 13808
law 13861
subst 13810 13807 13759 13860 13862
+ 1 13624
= 13625 13864
+ 4179 13807
refl 13866
law 13867
subst 13865 4179 8954 13690 13868
subst 13633 13808 13760 13863 13869
subst 13633 13760 13636 13805 13870
subst 13633 13636 13637 13757 13871
subst 13627 118 17 13632 13872
subst 13617 536 132 13622 13873
mp 13613 13614 13874
intro 13875
mp 13610 1221 13876
intro 13877
gen 13878
mp 121 1221 13879
intro 13880
dne 13881
mp 13606 1221 13882
intro 13883
gen 13884
mp 136 1221 13885
intro 13886
dne 13887
intro 13888
intro 13889
gen 13890
gen 13891
gen 13892
gen 13893
mp 163 13602 13894
intro 13895
+ 2722 1
= 13897 138
imp 13898 89
all 13899
imp 13900 89
+ 1048 1
= 13902 2722
imp 13903 89
all 13904
imp 13905 89
+ 2722 8
= 13907 138
spec 13904 8 1221
+ 1048 18
= 13910 5940
+ 8021 1
= 13910 13912
= 13910 1
+ 5 2878
+ 1 13915
+ 536 118
+ 8021 2920
= 1 13918
= 13918 1
+ 13641 5940
+ 13643 13567
= 13922 1
+ 1 2878
+ 5 13924
spec 32 2878 8473
+ 425 5940
+ 5 13927
+ 573 13567
+ 17 13929
= 13930 25
= 13929 1
+ 1 2722
+ 5 1048
= 13934 8
spec 8329 117 8330
refl 13933
law 13937
subst 13935 2722 2878 13936 13938
+ 573 8
+ 5 5693
= 13940 13941
+ 580 8
+ 5 3768
= 13943 13944
all 13945
spec 34 425 1221
spec 13946 1 13947
spec 13942 117 13948
subst 13932 13933 13924 13939 13949
refl 13928
law 13951
subst 13931 13927 13924 13950 13952
+ 13643 1
+ 17 5693
= 13954 13955
spec 2775 425 2776
spec 13956 5940 13957
subst 13923 13928 13925 13953 13958
subst 13923 13925 13916 13926 13959
+ 13641 118
+ 13643 2920
= 13962 13954
refl 13961
law 13964
subst 13963 118 5940 13228 13965
+ 1 2920
= 13918 13967
refl 13917
law 13969
subst 13968 536 13641 13751 13970
subst 13920 13961 13921 13966 13971
subst 13920 13921 13916 13960 13972
subst 13919 13917 13916 13973 13970
+ 2878 13
+ 132 573
+ 13976 8184
= 13977 1
+ 1 13641
+ 117 13979
+ 5 13643
+ 132 13981
= 13982 1
+ 117 13641
+ 1 13984
+ 132 13643
+ 5 13986
= 13987 8
+ 132 25
= 13989 2772
spec 2824 5 2825
spec 13990 425 13991
refl 13985
law 13993
subst 13988 13984 13915 13992 13994
spec 2961 13641 8617
subst 13983 13985 13916 13995 13996
+ 425 13
+ 117 13998
+ 573 8184
+ 132 14000
= 14001 133
= 14000 1
+ 1 536
+ 5 8021
= 14005 8
refl 14004
law 14007
subst 14006 536 13641 13751 14008
spec 13942 5 13948
subst 14003 14004 13979 14009 14010
refl 13999
law 14012
subst 14002 13998 13979 14011 14013
+ 13976 1
+ 132 5693
= 14015 14016
+ 536 1
= 14018 2821
all 14019
spec 23 117 1221
spec 14020 425 14021
spec 14017 13 14022
subst 13978 13999 13980 14014 14023
subst 13978 13980 13916 13997 14024
+ 2878 8
+ 13976 18
= 14027 14015
refl 14026
law 14029
subst 14028 8 13 8419 14030
+ 1 18
= 13910 14032
refl 13907
law 14034
subst 14033 2722 2878 13936 14035
subst 13914 14026 13975 14031 14036
subst 13914 13975 13916 14025 14037
subst 13914 13916 13917 13974 14038
subst 13913 118 17 13632 14039
subst 13911 536 132 13622 14040
mp 13908 13909 14041
intro 14042
mp 13906 1221 14043
intro 14044
gen 14045
mp 121 1221 14046
intro 14047
dne 14048
mp 13901 1221 14049
intro 14050
gen 14051
mp 136 1221 14052
intro 14053
dne 14054
intro 14055
intro 14056
gen 14057
gen 14058
gen 14059
gen 14060
mp 150 13896 14061
intro 14062
= 2959 17
spec 12821 8 1221
+ 425 18
= 14066 1
= 14066 13
= 1 5640
subst 14069 2920 117 1221 5771
subst 1233 117 2920 14070 1409
+ 1 13567
+ 5640 5
= 1 14073
= 14073 1
+ 5937 5
= 14076 1
+ 5 2764
spec 32 132 8473
+ 17 536
= 14080 25
spec 2970 1 2971
refl 2960
law 14083
subst 14081 133 2764 14082 14084
+ 5937 1
+ 17 1597
= 14086 14087
spec 2775 132 2776
spec 14088 1 14089
subst 14077 2960 14078 14085 14090
subst 14077 14078 14072 14079 14091
= 14073 13
spec 2970 5 2971
refl 2979
law 14095
subst 14093 2920 13567 14094 14096
subst 14075 13576 14072 14092 14097
subst 14074 2979 14072 14098 14096
+ 132 13
+ 425 8184
= 14101 1
+ 5 5640
= 14103 8
refl 13967
law 14105
subst 14104 2920 13567 14094 14106
all 13942
spec 34 132 1221
spec 14108 1 14109
spec 2823 5 14110
subst 14102 13967 14072 14107 14111
= 14066 1597
refl 2959
law 14114
subst 14113 8 13 8419 14115
subst 14067 14100 14072 14112 14116
subst 14067 14072 2979 14099 14117
subst 14068 2920 117 14071 14118
subst 14067 118 17 13632 14119
mp 14064 14065 14120
intro 14121
mp 12823 1221 14122
intro 14123
gen 14124
mp 121 1221 14125
intro 14126
dne 14127
mp 7697 1221 14128
intro 14129
gen 14130
mp 121 1221 14131
intro 14132
dne 14133
intro 14134
intro 14135
gen 14136
gen 14137
gen 14138
mp 131 14063 14139
intro 14140
= 2838 1
spec 111 0 1221
= 2561 1
subst 14144 5 1 1221 2843
mp 14142 14143 14145
intro 14146
intro 14147
gen 14148
gen 14149
mp 116 14141 14150
intro 14151
= 4256 198
spec 105 51 1221
= 1 6
subst 14155 198 292 10763 13380
subst 10748 292 198 14156 10746
mp 14153 14154 14157
intro 14158
gen 14159
mp 108 14152 14160
intro 14161
spec 100 1 1221
spec 3 1 1221
mp 3 14163 14164
intro 14165
gen 14166
mp 103 14162 14167
intro 14168
= 10749 1
spec 95 0 1221
mp 14170 14171 10753
intro 14172
gen 14173
mp 98 14169 14174
intro 14175
spec 90 51 1221
mp 53 14177 3038
intro 14178
gen 14179
mp 93 14176 14180
intro 14181
* 69 198
* 5 198
* 17 14184
= 14183 14185
imp 84 14186
all 14187
* 59 0
* 1 0
* 5 14190
= 14189 14191
ind 84
* 69 0
= 14194 1
* 5 0
= 3478 70
= 1 14196
mul0 1
law 14199
refl 14190
law 14201
subst 14198 14190 0 14200 14202
refl 14196
law 14204
subst 14197 0 14190 14203 14205
= 1 3478
mul0 5
law 14208
subst 14207 14196 0 14209 14205
subst 2229 14196 14191 14206 14210
mul0 59
law 14212
subst 14195 0 14191 14211 14213
mp 14192 14193 14214
* 409 6
= 14216 1
+ 82 69
* 409 5
+ 14219 409
= 14220 1
+ 83 69
+ 11397 409
= 14223 1
+ 59 5
* 17 14225
+ 69 17
* 117 14227
= 14228 314
* 17 6
= 1 14230
mulS 5 1
law 14232
refl 14184
law 14234
subst 14231 14184 14225 14233 14235
refl 14226
law 14237
subst 14229 14225 14184 14236 14238
= 1 14228
+ 69 1
* 117 14241
+ 11397 314
= 14242 14243
spec 9040 59 9041
spec 14244 5 14245
subst 14240 14226 14222 14246 14238
subst 14224 14226 14185 14239 14247
= 14220 10527
refl 14218
law 14250
subst 14249 82 83 1221 14251
subst 14221 14222 14185 14248 14252
mulS 69 1
law 14254
subst 14217 14218 14185 14253 14255
intro 14256
gen 14257
mp 14188 14215 14258
gen 14259
gen 14260
mp 87 14182 14261
intro 14262
+ 117 17
* 14264 5
= 14265 1
* 1 18
* 5 14264
= 14268 1
+ 2869 64
+ 2896 8845
= 14271 1
+ 70 64
+ 153 8845
= 14274 3419
spec 66 1 1221
spec 65 5 14276
refl 14273
law 14278
subst 14275 64 59 14277 14279
+ 1 8845
= 14271 14281
spec 65 17 14276
refl 14270
law 14284
subst 14282 2869 70 14283 14285
subst 14272 14273 77 14280 14286
spec 3029 5 3031
subst 14269 14270 77 14287 14288
* 14264 1
* 1 14264
= 14290 14291
spec 66 18 1221
spec 14292 1 14293
subst 14266 14267 77 14289 14294
gen 14295
gen 14296
gen 14297
mp 81 14263 14298
intro 14299
* 17 13403
* 17 198
+ 69 14302
= 14301 14303
imp 72 14304
all 14305
* 5 10749
+ 59 14196
= 14307 14308
ind 72
* 17 2838
= 14311 1
= 69 1
+ 59 0
+ 69 0
= 14315 14241
refl 14314
law 14317
subst 14316 0 14196 14210 14318
= 1 14315
add0 59
law 14321
subst 14320 14314 59 14322 14318
subst 14313 14314 14308 14319 14323
= 14311 70
refl 14307
law 14326
subst 14325 10749 1 10753 14327
subst 14312 59 14308 14324 14328
mp 14309 14310 14329
* 117 13417
= 14331 1
* 17 9
s 18
* 117 14334
= 14335 1
+ 68 17
* 117 18
+ 14338 117
= 14339 1
+ 71 17
+ 409 153
+ 14342 117
= 14343 1
+ 70 17
+ 69 14345
+ 153 117
+ 409 14347
+ 409 1
= 14348 14349
* 117 6
= 1 14351
mulS 17 1
law 14353
refl 14302
law 14355
subst 14352 14302 14345 14354 14356
refl 14346
law 14358
subst 14350 14345 14302 14357 14359
+ 14342 1
+ 409 3419
= 14361 14362
+ 8817 5
+ 14364 1
+ 8817 8
= 14365 14366
all 14367
spec 23 69 1221
spec 14368 70 14369
spec 14363 17 14370
subst 14344 14346 14303 14360 14371
= 14339 5940
refl 14337
law 14374
subst 14373 68 71 1221 14375
subst 14340 14341 14303 14372 14376
mulS 17 8
law 14378
subst 14336 14337 14303 14377 14379
= 14331 314
addS 5 1
law 14382
refl 14301
law 14384
subst 14381 13403 9 14383 14385
subst 14332 14333 14303 14380 14386
intro 14387
gen 14388
mp 14306 14330 14389
gen 14390
gen 14391
mp 75 14300 14392
intro 14393
= 14184 12256
imp 65 14395
all 14396
= 14190 48
ind 65
= 14196 1
* 0 5
= 1 14401
spec 49 1 1221
refl 48
law 14404
subst 14402 48 0 14403 14405
subst 14400 0 48 14406 14200
mp 14398 14399 14407
= 14230 1
= 14227 1
+ 64 5
= 1 5104
spec 62 1 1221
spec 61 5 14413
refl 12256
law 14415
subst 14412 12256 14411 14414 14416
= 14227 42
refl 14225
law 14419
subst 14418 59 64 1221 14420
subst 14410 14411 12256 14417 14421
subst 14409 14225 12256 14422 14233
intro 14423
gen 14424
mp 14397 14408 14425
gen 14426
mp 67 14394 14427
intro 14428
* 6 198
+ 14184 198
= 14430 14431
imp 61 14432
all 14433
+ 14190 0
= 12380 14435
ind 61
= 12384 1
+ 14196 0
= 1 14439
add0 14190
law 14441
refl 14435
law 14443
subst 14440 14435 14190 14442 14444
subst 2229 14190 14435 14445 14203
subst 14438 0 14435 14446 12388
mp 14436 14437 14447
* 173 6
= 14449 1
+ 257 173
= 14451 1
+ 60 6
+ 69 5
+ 14454 173
= 14455 1
+ 60 5
s 14457
+ 14454 17
s 14459
= 14460 1
+ 14225 1
s 14462
+ 14227 5
s 14464
= 14465 1
+ 14225 198
+ 14227 6
= 14468 13405
refl 14467
law 14470
subst 14469 14225 14184 14236 14471
= 1 14468
addS 14225 1
law 14474
subst 14473 14467 14463 14475 14471
subst 14466 14467 14431 14472 14476
= 14460 198
+ 14454 1
+ 14241 5
= 14479 14480
+ 506 1
+ 14349 5
= 14482 14483
all 14484
spec 29 59 1221
spec 14485 1 14486
spec 14481 5 14487
refl 14458
law 14489
subst 14478 14457 14462 14488 14490
subst 14461 14463 14431 14477 14491
addS 60 5
law 14493
subst 14456 14458 14431 14492 14494
= 14451 13409
subst 14496 58 60 1221 12508
subst 14452 14453 14431 14495 14497
mulS 6 1
law 14499
subst 14450 12506 14431 14498 14500
intro 14501
gen 14502
mp 14434 14448 14503
gen 14504
mp 63 14429 14505
intro 14506
* 51 198
= 14508 198
imp 56 14509
all 14510
* 51 0
= 14512 0
ind 56
mul0 51
law 14515
mp 14513 14514 14516
* 51 6
= 14518 1
+ 55 51
+ 223 51
= 14521 1
+ 55 0
s 14523
+ 223 0
s 14525
= 14526 1
s 55
= 224 198
refl 14528
law 14530
subst 14529 55 1 1221 14531
= 14526 198
add0 55
law 14534
refl 14524
law 14536
subst 14533 14523 55 14535 14537
subst 14527 14528 198 14532 14538
addS 55 0
law 14540
subst 14522 14524 198 14539 14541
mulS 51 1
law 14543
subst 14519 14520 198 14542 14544
intro 14545
gen 14546
mp 14511 14517 14547
mp 57 14507 14548
intro 14549
= 3020 1
+ 14190 1
+ 14196 5
= 14553 1
= 14553 13
refl 14552
law 14556
subst 14555 14190 0 14200 14557
subst 14554 2 1 14164 14558
mulS 1 0
law 14560
subst 14551 14552 1 14559 14561
gen 14562
mp 54 14550 14563
intro 14564
* 0 198
= 14566 0
imp 49 14567
all 14568
* 0 0
= 14570 0
ind 49
mul0 0
law 14573
mp 14571 14572 14574
* 0 6
= 14576 1
+ 48 0
+ 14401 0
= 14579 1
add0 48
law 14581
subst 14580 48 0 1221 14582
mulS 0 1
law 14584
subst 14577 14578 0 14583 14585
intro 14586
gen 14587
mp 14569 14575 14588
mp 50 14565 14589
intro 14590
= 118 25
imp 14592 1205
= 133 8
= 132 5
imp 14594 14595
all 14596
spec 40 17 1221
spec 14597 5 14598
spec 14593 1 14599
= 140 1
= 2739 1
spec 14 5 10745
subst 14602 13 8 14603 1221
subst 14601 42 8 14604 13492
mp 36 14600 14605
intro 14606
gen 14607
gen 14608
gen 14609
mp 47 14591 14610
intro 14611
+ 17 198
= 14613 13403
imp 14614 37
imp 38 14615
all 14616
= 2838 10749
imp 14618 109
ind 38
subst 14144 10749 1 10753 1221
subst 1438 2838 1 14621 13422
intro 14622
mp 14619 14620 14623
= 13457 9
inj 25 8
law 14626
= 2735 1
subst 14628 13403 9 14383 1221
= 1 2735
addS 17 1
law 14631
refl 14613
law 14633
subst 14630 14613 13457 14632 14634
subst 13459 14613 9 14629 14635
mp 14625 14627 14636
mp 36 1221 14637
intro 14638
intro 14639
gen 14640
mp 14617 14624 14641
gen 14642
gen 14643
mp 41 14612 14644
intro 14645
+ 117 18
= 14647 1
+ 14264 5
= 14649 1
+ 8184 1
+ 17 117
+ 14652 1
= 14653 8890
spec 2775 17 2776
spec 14654 1 14655
= 14649 13
spec 5941 5 5942
refl 19
law 14659
subst 14657 18 8184 14658 14660
subst 14650 14651 31 14656 14661
= 1 14649
+ 14264 1
= 14664 8889
spec 2981 5 2982
spec 14665 1 14666
subst 14663 19 20 14667 14660
subst 14648 19 31 14662 14668
gen 14669
gen 14670
gen 14671
mp 35 14646 14672
intro 14673
+ 17 13
+ 140 17
= 1 14676
spec 2981 1 2982
spec 2774 5 14678
refl 26
law 14680
subst 14677 26 14675 14679 14681
= 14647 118
refl 20
law 14684
subst 14683 8 13 8419 14685
subst 14648 14675 26 14682 14686
subst 14650 20 26 14687 14667
gen 14688
gen 14689
gen 14690
mp 30 14674 14691
intro 14692
+ 18 198
+ 17 13403
= 14694 14695
imp 21 14696
all 14697
+ 8 0
+ 5 10749
= 14699 14700
ind 21
+ 18 0
= 14703 1
= 18 25
= 1 2838
refl 10749
law 14707
subst 14706 10749 1 10753 14708
refl 8
law 14710
subst 14705 1 10749 14709 14711
add0 8
law 14713
subst 14704 8 14700 14712 14714
mp 14701 14702 14715
+ 14264 6
= 14717 1
s 19
s 14649
= 14720 1
s 20
s 14647
= 14723 1
+ 17 9
+ 117 14334
= 14726 118
= 1 13417
subst 14728 13403 9 14383 13430
refl 14725
law 14730
subst 14727 9 13403 14729 14731
= 1 14726
addS 17 8
law 14734
subst 14733 14725 14722 14735 14731
subst 14724 14725 14695 14732 14736
= 14720 198
refl 14719
law 14739
subst 14738 19 20 1221 14740
subst 14721 14722 14695 14737 14741
addS 18 1
law 14743
subst 14718 14719 14695 14742 14744
intro 14745
gen 14746
mp 14698 14716 14747
gen 14748
gen 14749
mp 24 14693 14750
intro 14751
= 13403 10713
imp 14 14753
all 14754
= 10749 2
ind 14
+ 0 5
= 1 14758
refl 2
law 14760
subst 14759 2 1 14164 14761
subst 14142 1 2 14762 10753
mp 14756 14757 14763
= 14334 1
s 13
= 1 10716
spec 11 1 1221
spec 10 5 14768
subst 14767 10713 14766 14769 10765
= 14334 198
refl 9
law 14772
subst 14771 8 13 1221 14773
subst 14765 14766 10713 14770 14774
subst 13418 9 10713 14775 14383
intro 14776
gen 14777
mp 14755 14764 14778
gen 14779
mp 16 14752 14780
intro 14781
+ 6 198
s 13403
= 14783 14784
imp 10 14785
all 14786
+ 198 0
= 14788 10750
ind 10
+ 6 0
= 14791 1
subst 13357 1 10749 14709 13380
add0 198
law 14794
subst 14792 198 10750 14793 14795
mp 14789 14790 14796
+ 173 6
= 14798 1
s 7
s 10719
= 14801 1
s 9
s 14334
= 14804 198
refl 14803
law 14806
subst 14805 9 13403 14729 14807
= 14801 198
refl 14800
law 14810
subst 14809 7 9 1221 14811
subst 14802 14803 14784 14808 14812
addS 6 1
law 14814
subst 14799 14800 14784 14813 14815
intro 14816
gen 14817
mp 14787 14797 14818
gen 14819
mp 12 14782 14820
intro 14821
+ 0 198
= 14823 198
imp 3 14824
all 14825
+ 0 0
= 14827 0
ind 3
add0 0
law 14830
mp 14828 14829 14831
+ 0 6
= 14833 1
s 2
s 14758
= 14836 198
refl 14835
law 14838
subst 14837 2 1 1221 14839
addS 0 1
law 14841
subst 14834 14835 198 14840 14842
intro 14843
gen 14844
mp 14826 14832 14845
mp 4 14822 14846"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))) → (n1 = n0)) → (((n1 = n0) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → False) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0))) → (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n2 = n3))))) → (n1 = n0)) ∧ ((n1 = n0) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (n2 = n3)))))))))) :=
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
