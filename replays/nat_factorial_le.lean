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
imp 146 8
imp 107 147
all 148
all 149
imp 8 150
all 151
all 152"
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
= 165 5
imp 179 89
all 180
imp 181 89
imp 109 89
imp 182 183
all 184
all 185
= 1 0
imp 187 89
s 1
= 5 189
imp 190 89
all 191
imp 192 89
imp 188 193
all 194
imp 113 89
= 8 17
imp 197 89
all 198
imp 199 89
imp 196 200
all 201
all 202
imp 183 182
imp 113 204
all 205
all 206
imp 200 109
imp 113 208
all 209
all 210
+ 51 1
= 212 5
imp 213 89
all 214
imp 215 89
= 25 69
imp 217 89
all 218
imp 219 89
imp 216 220
all 221
all 222
= 70 5
imp 224 89
all 225
imp 226 89
imp 188 113
imp 227 228
all 229
all 230
imp 109 227
all 232
all 233
= 7 17
imp 235 89
all 236
imp 237 89
imp 196 238
all 239
all 240
s 132
+ 242 1
v n5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 242 5
+ 250 117
= 251 244
* 242 1
+ 253 17
= 254 244
imp 255 200
imp 252 256
imp 249 257
all 258
all 259
all 260
all 261
all 262
all 263
s 117
= 165 265
imp 266 89
all 267
imp 268 89
* 265 1
+ 270 17
= 271 132
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
= 7 265
imp 279 89
all 280
imp 281 89
+ 270 5
= 283 132
imp 284 89
all 285
imp 286 89
imp 287 89
imp 282 288
imp 289 89
imp 290 109
imp 278 291
all 292
all 293
all 294
all 295
* 164 117
s 297
= 7 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 5
= 132 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
* 298 1
+ 312 5
= 313 132
imp 314 89
all 315
imp 316 89
imp 317 89
imp 302 318
imp 319 89
imp 311 320
all 321
all 322
all 323
all 324
* 265 132
s 326
= 165 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 17
= 244 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 7 327
imp 341 89
all 342
imp 343 89
+ 332 5
= 244 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 352 109
imp 340 353
all 354
all 355
all 356
all 357
all 358
s 51
+ 360 1
* 51 5
s 362
= 361 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 51
= 17 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
= 165 0
imp 377 89
all 378
imp 379 89
* 164 5
s 381
+ 382 1
s 164
* 384 117
s 385
= 383 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 381
= 132 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 311 399
imp 380 400
all 401
all 402
+ 265 1
= 404 363
imp 405 89
all 406
imp 407 89
+ 368 117
= 17 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 408 414
imp 415 89
imp 416 89
imp 403 417
imp 418 89
imp 419 89
imp 376 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
= 1 51
imp 428 429
all 430
= 212 6
imp 432 89
all 433
imp 434 89
all 435
= 283 17
imp 437 89
all 438
imp 439 89
imp 440 89
imp 282 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
imp 320 311
all 449
all 450
all 451
all 452
imp 311 89
all 454
imp 455 89
all 456
all 457
all 458
v n6
s 460
= 165 461
imp 462 89
all 463
imp 464 89
imp 465 400
all 466
all 467
s 242
* 469 5
s 470
= 404 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 117
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 376 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
v n7
= 165 497
imp 498 89
all 499
imp 500 89
imp 501 400
all 502
all 503
* 245 5
s 505
= 404 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 117
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 504 520
imp 521 89
imp 522 89
imp 376 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
* 164 1
= 5 532
imp 533 89
imp 531 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 496 539
all 540
all 541
= 243 506
imp 543 89
all 544
imp 545 89
+ 511 132
= 17 547
imp 548 89
all 549
imp 550 89
imp 551 89
imp 546 552
imp 553 89
imp 554 89
imp 504 555
imp 556 89
imp 557 89
imp 376 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 531 109
imp 566 567
all 568
all 569
all 570
* 117 1
= 572 17
imp 573 89
all 574
imp 575 89
= 572 69
imp 577 89
all 578
imp 579 89
imp 576 580
all 581
all 582
all 583
= 165 460
imp 585 89
all 586
imp 587 89
imp 588 400
all 589
all 590
s 250
= 404 592
imp 593 89
all 594
imp 595 89
* 1 592
+ 597 117
= 17 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 596 603
imp 604 89
imp 605 89
imp 591 606
imp 607 89
imp 608 89
imp 376 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 89
all 615
imp 616 89
v n8
+ 618 460
= 165 619
imp 620 89
all 621
imp 622 89
imp 623 400
all 624
all 625
+ 460 132
s 627
* 628 5
s 629
= 404 630
imp 631 89
all 632
imp 633 89
* 1 630
+ 635 117
= 17 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 634 641
imp 642 89
imp 643 89
imp 626 644
imp 645 89
imp 646 89
imp 376 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
= 572 5
imp 656 89
all 657
imp 658 89
imp 655 659
all 660
all 661
imp 617 662
all 663
all 664
= 165 618
imp 666 89
all 667
imp 668 89
imp 669 400
all 670
all 671
* 461 5
s 673
= 243 674
imp 675 89
all 676
imp 677 89
* 1 674
+ 679 132
= 17 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 678 685
imp 686 89
imp 687 89
imp 672 688
imp 689 89
imp 690 89
imp 376 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
imp 531 227
imp 699 700
all 701
all 702
imp 113 703
all 704
all 705
= 212 17
imp 707 89
all 708
imp 709 89
= 212 69
imp 711 89
all 712
imp 713 89
imp 216 714
imp 710 715
all 716
all 717
imp 617 216
all 719
all 720
imp 188 126
imp 659 722
hyp
spec 230 5 724
spec 723 1 725
v n9
= 165 727
imp 728 89
all 729
imp 730 89
imp 731 400
all 732
all 733
+ 245 1
s 497
* 736 5
s 737
= 735 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 244
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 751 89
imp 734 752
imp 753 89
imp 754 89
imp 376 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
= 404 674
imp 764 89
all 765
imp 766 89
+ 679 117
= 17 768
imp 769 89
all 770
imp 771 89
imp 772 89
imp 767 773
imp 774 89
imp 775 89
imp 672 776
imp 777 89
imp 778 89
imp 376 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 659
imp 763 788
v n10
= 165 790
imp 791 89
all 792
imp 793 89
imp 794 400
all 795
all 796
s 618
* 798 5
s 799
= 243 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 132
= 17 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
imp 813 89
imp 797 814
imp 815 89
imp 816 89
imp 376 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
= 404 738
imp 826 89
all 827
imp 828 89
+ 743 117
= 17 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 837 89
imp 734 838
imp 839 89
imp 840 89
imp 376 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 227
imp 825 850
all 851
+ 244 1
= 853 5
imp 854 89
all 855
imp 856 89
v n11
= 165 858
imp 859 89
all 860
imp 861 89
imp 862 400
all 863
all 864
s 727
* 866 5
s 867
= 243 868
imp 869 89
all 870
imp 871 89
* 1 868
+ 873 132
= 17 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 872 879
imp 880 89
imp 881 89
imp 865 882
imp 883 89
imp 884 89
imp 376 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 700
all 894
all 895
imp 857 896
spec 705 117 724
spec 897 17 898
mp 137 899 724
spec 852 5 900
spec 789 1 901
mp 699 902 724
mp 531 903 724
mp 227 726 904
= 0 1
imp 906 89
imp 216 907
spec 185 0 724
spec 908 1 909
imp 787 216
spec 720 17 724
spec 911 1 912
mp 531 913 724
mp 216 910 914
= 1 5
refl 1
law 917
subst 916 1 0 724 918
mp 906 915 919
intro 920
mp 188 905 921
intro 922
intro 923
gen 924
gen 925
intro 926
gen 927
gen 928
intro 929
imp 496 216
all 931
imp 720 932
all 933
imp 428 216
all 935
ind 720
spec 430 1 724
mp 428 938 724
subst 916 1 51 939 918
spec 435 0 724
subst 216 51 1 940 941
intro 942
gen 943
mp 936 937 944
= 165 736
imp 946 89
all 947
imp 948 89
imp 949 400
all 950
all 951
s 245
* 953 5
s 954
= 404 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 117
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 89
imp 952 969
imp 970 89
imp 971 89
imp 376 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
= 5 270
imp 981 89
imp 787 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 980 987
spec 541 5 724
spec 988 1 989
mp 496 990 724
= 1 17
refl 5
law 993
subst 992 5 532 724 994
= 212 265
imp 996 89
all 997
imp 998 89
= 212 242
imp 1000 89
all 1001
imp 1002 89
= 212 250
imp 1004 89
all 1005
imp 1006 89
imp 216 1007
imp 1003 1008
spec 717 164 724
spec 1009 1 1010
spec 435 17 724
mp 999 1011 1012
spec 911 1 724
mp 531 1014 724
mp 216 1013 1015
subst 216 532 5 995 1016
intro 1017
mp 533 724 724
intro 1019
intro 1020
mp 535 724 1021
intro 1022
dne 1023
mp 533 1018 1024
intro 1025
mp 531 724 724
intro 1027
intro 1028
mp 535 724 1029
intro 1030
dne 1031
mp 531 1026 1032
intro 1033
mp 536 1034 724
mp 710 724 1035
intro 1036
gen 1037
mp 538 991 1038
intro 1039
dne 1040
intro 1041
gen 1042
intro 1043
gen 1044
mp 934 945 1045
mp 721 930 1046
intro 1047
* 51 51
+ 1049 1
= 1050 69
imp 1051 89
all 1052
imp 1053 89
= 212 1049
imp 1055 89
all 1056
imp 1057 89
= 1050 5
imp 1059 89
all 1060
imp 1061 89
imp 1062 216
imp 1058 1063
imp 113 216
imp 710 1065
all 1066
spec 130 51 724
spec 1067 1049 1068
spec 1064 59 1069
= 51 1049
= 51 1
imp 1072 216
spec 115 51 724
spec 1073 1049 1074
= 1 1049
spec 56 51 724
refl 1049
law 1078
subst 1076 1049 51 1077 1079
mp 1071 1075 1080
mp 1058 1070 1081
= 212 117
imp 1083 89
all 1084
imp 1085 89
= 1050 153
imp 1087 89
all 1088
imp 1089 89
imp 216 1090
imp 1086 1091
= 212 132
imp 1093 89
all 1094
imp 1095 89
* 51 17
+ 1097 1
* 132 5
= 1098 1099
imp 1100 89
all 1101
imp 1102 89
imp 113 1103
imp 1096 1104
all 1105
= 1098 153
imp 1107 89
all 1108
imp 1109 89
imp 113 1110
imp 1086 1111
all 1112
all 1113
spec 162 51 724
spec 1114 5 1115
spec 1106 51 1116
spec 1092 1 1117
mp 710 1118 724
mp 216 1119 724
mp 1054 1082 1120
intro 1121
intro 1122
gen 1123
gen 1124
mp 718 1048 1125
intro 1126
+ 727 244
= 165 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 400
all 1133
all 1134
+ 497 117
s 1136
* 1137 5
s 1138
= 243 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 132
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1135 1153
imp 1154 89
imp 1155 89
imp 376 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
+ 790 460
= 165 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 400
all 1170
all 1171
+ 618 132
s 1173
* 1174 5
s 1175
= 404 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 117
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1172 1190
imp 1191 89
imp 1192 89
imp 376 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
* 132 1
= 1202 5
imp 1203 89
all 1204
imp 1205 89
imp 1201 1206
+ 858 460
= 165 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 400
all 1213
all 1214
+ 727 132
s 1216
* 1217 5
s 1218
= 404 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 117
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
imp 1232 89
imp 1215 1233
imp 1234 89
imp 1235 89
imp 376 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
* 244 1
= 1245 5
imp 1246 89
all 1247
imp 1248 89
imp 1244 1249
all 1250
= 404 800
imp 1252 89
all 1253
imp 1254 89
+ 805 117
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 797 1264
imp 1265 89
imp 1266 89
imp 376 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
v n12
+ 1276 460
= 165 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 400
all 1282
all 1283
+ 790 132
s 1285
* 1286 5
s 1287
= 404 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1284 1302
imp 1303 89
imp 1304 89
imp 376 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 659
all 1314
all 1315
imp 1275 1316
spec 664 132 724
spec 1317 17 1318
mp 763 1319 724
spec 1251 1 1320
spec 1207 5 1321
= 165 244
imp 1323 89
all 1324
imp 1325 89
imp 1326 400
all 1327
all 1328
* 265 5
s 1330
= 735 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 244
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1329 1345
imp 1346 89
imp 1347 89
imp 376 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
+ 244 5
= 1 1357
refl 133
law 1359
subst 1358 133 117 724 1360
subst 1356 117 133 1361 724
mp 1164 1322 1362
mp 576 724 1363
intro 1364
gen 1365
mp 136 724 1366
intro 1367
dne 1368
intro 1369
intro 1370
gen 1371
gen 1372
intro 1373
gen 1374
gen 1375
mp 706 1127 1376
intro 1377
+ 618 461
= 165 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 400
all 1384
all 1385
+ 460 242
s 1387
* 1388 5
s 1389
= 404 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 117
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1386 1404
imp 1405 89
imp 1406 89
imp 376 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 659
all 1416
imp 661 1417
all 1418
+ 497 0
= 165 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 400
all 1425
all 1426
+ 244 0
s 1428
* 1429 5
s 1430
= 404 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 117
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
imp 1444 89
imp 1427 1445
imp 1446 89
imp 1447 89
imp 376 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 227
all 1457
ind 661
= 17 1
imp 1460 659
spec 233 5 724
spec 1461 1 1462
= 735 674
imp 1464 89
all 1465
imp 1466 89
+ 679 244
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 89
imp 672 1476
imp 1477 89
imp 1478 89
imp 376 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 787 1460
imp 1487 1488
= 243 738
imp 1490 89
all 1491
imp 1492 89
+ 743 132
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
imp 1501 89
imp 734 1502
imp 1503 89
imp 1504 89
imp 376 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 849 109
imp 1513 1514
all 1515
spec 570 17 724
spec 1516 5 1517
spec 1489 1 1518
mp 566 1519 724
= 243 1331
imp 1521 89
all 1522
imp 1523 89
+ 1336 132
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 1532 89
imp 1329 1533
imp 1534 89
imp 1535 89
imp 376 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
+ 17 0
add0 17
law 1546
subst 1544 1545 17 1547 724
mp 531 1520 1548
mp 109 1463 1549
intro 1550
gen 1551
mp 1458 1459 1552
+ 727 497
= 165 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 400
all 1559
all 1560
+ 497 244
s 1562
* 1563 5
s 1564
= 404 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 117
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1561 1579
imp 1580 89
imp 1581 89
imp 376 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
s 138
* 1591 1
= 5 1592
imp 1593 89
imp 1590 1594
imp 1595 89
imp 1596 89
all 1597
s 619
= 165 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 400
all 1604
all 1605
s 628
* 1607 5
s 1608
= 404 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 117
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1606 1623
imp 1624 89
imp 1625 89
imp 376 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
s 1554
= 165 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 400
all 1640
all 1641
s 1563
* 1643 5
s 1644
= 404 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 117
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
imp 1642 1659
imp 1660 89
imp 1661 89
imp 376 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
+ 790 618
= 165 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 400
all 1676
all 1677
* 1599 5
s 1679
= 404 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 117
= 17 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
imp 1693 89
imp 1678 1694
imp 1695 89
imp 1696 89
imp 376 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
+ 244 117
s 1706
* 1707 1
= 5 1708
imp 1709 89
imp 1705 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1670 1715
spec 541 140 724
spec 1716 1 1717
+ 117 6
s 140
+ 132 164
= 1721 1
+ 5 117
+ 51 1723
= 1 1591
= 1591 1
+ 1723 51
+ 17 132
+ 1728 51
= 1729 1
+ 51 117
+ 5 1731
+ 17 212
+ 51 25
= 1733 1734
+ 117 8
+ 5 118
= 1736 1737
all 1738
spec 34 5 724
spec 1739 51 1740
spec 1735 117 1741
+ 117 51
+ 5 1743
+ 132 51
+ 17 1745
= 1746 25
+ 1 132
= 133 1748
spec 15 117 724
spec 1749 51 1750
refl 1744
law 1752
subst 1747 1743 1731 1751 1753
+ 1728 1
+ 17 133
= 1755 1756
+ 140 1
= 1758 1736
all 1759
spec 23 5 724
spec 1760 117 1761
spec 1757 51 1762
subst 1730 1744 1732 1754 1763
subst 1730 1732 1724 1742 1764
s 1723
= 1 1729
+ 1723 0
s 1768
+ 1728 0
s 1770
= 1771 189
add0 1723
law 1773
refl 1769
law 1775
subst 1772 1768 1723 1774 1776
addS 1723 0
law 1778
subst 1730 1769 1766 1777 1779
refl 1727
law 1781
subst 1767 1727 1766 1780 1782
= 1591 189
spec 1749 5 1750
refl 1720
law 1786
subst 1784 140 1723 1785 1787
subst 1726 1766 1727 1783 1788
subst 1726 1727 1724 1765 1789
subst 1725 1720 1724 1790 1787
+ 51 5
+ 117 1792
+ 51 17
+ 132 1794
= 1795 1
+ 51 140
+ 51 138
= 1798 212
refl 1797
law 1800
subst 1799 140 1723 1785 1801
+ 132 212
+ 51 133
= 1803 1804
+ 244 8
+ 5 853
= 1806 1807
all 1808
spec 34 117 724
spec 1809 51 1810
spec 1805 5 1811
subst 1796 1797 1724 1802 1812
= 1721 133
= 164 1
+ 5 51
= 25 42
spec 15 5 724
spec 1817 51 1818
+ 17 51
= 1 1820
= 1820 1
+ 5 0
s 1823
s 1545
= 1825 189
add0 5
law 1827
refl 1824
law 1829
subst 1826 1823 5 1828 1830
addS 5 0
law 1832
subst 1822 1824 6 1831 1833
refl 1816
law 1835
subst 1821 1816 6 1834 1836
subst 1815 1816 1792 1819 1837
refl 1719
law 1839
subst 1814 6 1792 1838 1840
subst 1722 1793 1724 1813 1841
subst 1722 1724 1720 1791 1842
subst 1544 1719 1720 1843 724
mp 1634 1718 1844
= 1202 17
imp 1846 89
all 1847
imp 1848 89
subst 992 5 1592 724 994
* 1 1591
* 5 1707
= 1852 1
* 1 17
* 1 132
+ 1854 1855
+ 1 1856
* 1707 5
= 1 1858
= 1858 1
+ 51 1728
* 1861 1
+ 117 244
+ 51 1863
* 1864 5
= 1865 1
* 1728 1
+ 55 1867
* 1863 5
+ 362 1869
= 1870 1
+ 1 1867
+ 5 1869
= 1873 8
= 1869 1
+ 70 1202
* 244 5
+ 153 1877
= 1878 1
+ 1854 1202
* 5 117
+ 1881 1877
+ 1881 1
= 1882 1883
* 1 244
= 1245 1885
spec 66 132 724
spec 1886 1 1887
refl 1880
law 1889
subst 1884 1202 1855 1888 1890
+ 1 1877
= 1878 1892
* 1 117
= 572 1894
spec 66 17 724
spec 1895 1 1896
refl 1876
law 1898
subst 1893 70 1854 1897 1899
subst 1879 1880 1856 1891 1900
* 1863 1
+ 572 1245
= 1902 1903
+ 132 5
* 1905 1
+ 1202 59
= 1906 1907
all 1908
spec 80 17 724
spec 1909 132 1910
spec 1904 1 1911
subst 1875 1876 1856 1901 1912
refl 1872
law 1914
subst 1874 1867 1856 1913 1915
+ 1 1869
= 1870 1917
spec 56 1 724
refl 1868
law 1920
subst 1918 55 1 1919 1921
subst 1871 1872 1857 1916 1922
* 1864 1
+ 55 1902
= 1924 1925
* 1792 1
+ 55 59
= 1927 1928
all 1929
spec 80 51 724
spec 1930 1728 1931
spec 1926 1 1932
subst 1866 1868 1857 1923 1933
= 1858 64
= 1707 1
+ 1863 51
= 1937 1
+ 51 132
+ 17 1939
+ 117 212
+ 51 118
= 1941 1942
+ 132 8
+ 5 133
= 1944 1945
all 1946
spec 34 17 724
spec 1947 51 1948
spec 1943 132 1949
+ 244 51
+ 117 1951
= 1952 118
+ 1 244
= 853 1954
spec 15 132 724
spec 1955 51 1956
refl 1746
law 1958
subst 1953 1745 1939 1957 1959
+ 1863 1
+ 117 853
= 1961 1962
+ 1905 1
= 1964 1944
all 1965
spec 23 17 724
spec 1966 132 1967
spec 1963 51 1968
subst 1938 1746 1940 1960 1969
subst 1938 1940 1861 1950 1970
s 1728
= 1 1937
+ 1863 0
s 1974
= 1975 189
add0 1728
law 1977
refl 1771
law 1979
subst 1976 1770 1728 1978 1980
addS 1728 0
law 1982
subst 1938 1771 1972 1981 1983
refl 1729
law 1985
subst 1973 1729 1972 1984 1986
= 1707 189
spec 1955 17 1956
refl 1591
law 1990
subst 1988 138 1728 1989 1991
subst 1936 1972 1729 1987 1992
subst 1936 1729 1861 1971 1993
refl 1592
law 1995
subst 1935 1591 1861 1994 1996
subst 1860 1862 1857 1934 1997
subst 1859 1592 1857 1998 1996
* 1 1861
* 5 1864
= 2001 1
* 1 1728
+ 52 2003
* 5 51
* 5 1863
+ 2005 2006
= 2007 1
+ 1 2003
+ 5 2006
= 2010 8
* 5 118
+ 1881 59
= 2012 2013
spec 74 1 724
spec 73 17 2015
spec 2014 132 2016
refl 2009
law 2018
subst 2011 2003 1856 2017 2019
+ 1 2006
= 2007 2021
spec 53 1 724
refl 2004
law 2024
subst 2022 52 1 2023 2025
subst 2008 2009 1857 2020 2026
* 5 212
+ 2005 59
= 2028 2029
spec 73 51 2015
spec 2030 1728 2031
subst 2002 2004 1857 2027 2032
= 1852 59
refl 1851
law 2035
subst 2034 1591 1861 1994 2036
subst 1853 2000 1857 2033 2037
subst 1853 1857 1592 1999 2038
= 1245 17
imp 2040 89
all 2041
imp 2042 89
= 1245 69
imp 2044 89
all 2045
imp 2046 89
imp 2043 2047
* 460 1
= 2049 17
imp 2050 89
all 2051
imp 2052 89
= 2049 69
imp 2054 89
all 2055
imp 2056 89
imp 2053 2057
all 2058
spec 583 117 724
spec 2059 1 2060
spec 2048 1591 2061
imp 1705 1249
spec 2063 1 724
mp 1590 2064 724
mp 1206 2062 2065
subst 1249 1851 1592 2039 2066
subst 1249 1592 5 1850 2067
intro 2068
mp 1593 724 724
intro 2070
intro 2071
mp 1595 724 2072
intro 2073
dne 2074
mp 1593 2069 2075
intro 2076
mp 1590 724 724
intro 2078
intro 2079
mp 1595 724 2080
intro 2081
dne 2082
mp 1590 2077 2083
intro 2084
mp 1596 2085 724
mp 1849 724 2086
intro 2087
gen 2088
mp 1598 1845 2089
intro 2090
dne 2091
intro 2092
gen 2093
intro 2094
gen 2095
mp 1419 1553 2096
intro 2097
gen 2098
gen 2099
mp 665 1378 2100
intro 2101
* 117 17
= 1202 2103
imp 2104 89
all 2105
imp 2106 89
* 117 64
= 2108 69
spec 2105 64 724
* 5 17
* 132 2111
= 2112 1
* 572 5
* 1099 17
= 2115 1854
refl 2114
law 2117
subst 2116 572 17 724 2118
= 1 2115
* 1099 1
* 132 59
= 2121 2122
* 1877 1
* 244 59
= 2124 2125
all 2126
spec 86 117 724
spec 2127 1 2128
spec 2123 5 2129
subst 2120 2114 2108 2130 2118
subst 2113 2114 69 2119 2131
mp 2109 2110 2132
intro 2133
mp 2107 724 2134
intro 2135
gen 2136
mp 575 724 2137
intro 2138
dne 2139
intro 2140
gen 2141
gen 2142
gen 2143
mp 584 2102 2144
intro 2145
= 243 955
imp 2147 89
all 2148
imp 2149 89
+ 960 132
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 2158 89
imp 952 2159
imp 2160 89
imp 2161 89
imp 376 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 980 109
imp 2170 2171
all 2172
all 2173
imp 570 2174
all 2175
= 243 363
imp 2177 89
all 2178
imp 2179 89
+ 368 132
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 403 2189
imp 2190 89
imp 2191 89
imp 376 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 428 109
imp 2200 2201
all 2202
all 2203
ind 570
spec 430 5 724
mp 2200 2206 724
subst 1460 51 1 940 2207
intro 2208
intro 2209
gen 2210
gen 2211
mp 2204 2205 2212
= 17 270
imp 2214 89
imp 787 2215
imp 2216 89
imp 2217 89
all 2218
= 165 798
imp 2220 89
all 2221
imp 2222 89
imp 2223 400
all 2224
all 2225
s 461
* 2227 5
s 2228
= 404 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 117
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 89
imp 2226 2243
imp 2244 89
imp 2245 89
imp 376 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 5 253
imp 2255 89
imp 849 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2254 2261
spec 541 17 724
spec 2262 5 2263
mp 2170 2264 724
= 17 253
imp 2266 89
imp 849 2267
imp 2268 89
imp 2269 89
all 2270
= 243 2229
imp 2272 89
all 2273
imp 2274 89
+ 2234 132
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 2283 89
imp 2226 2284
imp 2285 89
imp 2286 89
imp 376 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 165 866
imp 2296 89
all 2297
imp 2298 89
imp 2299 400
all 2300
all 2301
s 736
* 2303 5
s 2304
= 404 2305
imp 2306 89
all 2307
imp 2308 89
* 1 2305
+ 2310 117
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2318 89
imp 2302 2319
imp 2320 89
imp 2321 89
imp 376 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
* 245 1
= 5 2331
imp 2332 89
imp 1275 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2330 2338
spec 541 117 724
spec 2339 5 2340
mp 2295 2341 724
= 117 17
= 132 1
* 245 17
= 2345 1
= 1 117
mp 2266 724 724
intro 2348
intro 2349
mp 2268 724 2350
intro 2351
dne 2352
refl 17
law 2354
subst 2347 17 253 2353 2355
= 2345 2331
= 735 800
imp 2358 89
all 2359
imp 2360 89
+ 805 244
= 17 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2361 2367
imp 2368 89
imp 2369 89
imp 797 2370
imp 2371 89
imp 2372 89
imp 376 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1275 1460
imp 2381 2382
= 404 868
imp 2384 89
all 2385
imp 2386 89
+ 873 117
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 2395 89
imp 865 2396
imp 2397 89
imp 2398 89
imp 376 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 109
imp 893 2408
all 2409
spec 2410 5 724
spec 2383 1 2411
= 117 250
imp 2413 89
imp 1513 2414
mp 1513 724 724
intro 2416
intro 2417
mp 2415 724 2418
intro 2419
dne 2420
mp 1513 2412 2421
mp 849 724 724
intro 2423
intro 2424
mp 2268 724 2425
intro 2426
dne 2427
mp 849 2422 2428
refl 250
law 2430
subst 2357 5 1 2429 2431
subst 2346 253 17 2356 2432
mp 2413 724 724
intro 2434
intro 2435
mp 2415 724 2436
intro 2437
dne 2438
subst 2344 250 17 2433 2439
mp 2343 724 2440
intro 2441
gen 2442
mp 2271 2342 2443
intro 2444
dne 2445
mp 37 724 2446
intro 2447
gen 2448
mp 2219 2265 2449
intro 2450
dne 2451
intro 2452
intro 2453
gen 2454
gen 2455
intro 2456
gen 2457
mp 2176 2213 2458
mp 571 2146 2459
intro 2460
imp 2219 89
= 117 253
imp 2463 89
imp 849 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
s 2345
= 7 2470
imp 2471 89
all 2472
imp 2473 89
* 1 2470
+ 2475 5
= 117 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2474 2481
imp 2482 89
imp 2483 89
all 2484
= 244 304
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 302 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
all 2495
spec 458 5 724
spec 2496 1 2497
spec 456 117 2498
= 132 2331
imp 2500 89
imp 1275 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
spec 2504 1 724
= 132 369
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 367 2512
imp 2513 89
= 460 304
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 302 2519
imp 2520 89
= 460 392
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 390 2526
imp 2527 89
imp 2521 2528
imp 669 2529
all 2530
all 2531
= 165 674
imp 2533 89
all 2534
imp 2535 89
+ 679 17
= 132 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 2532 2545
imp 2546 89
imp 2547 89
imp 2514 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
spec 847 17 724
s 1097
= 361 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 51
= 117 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
* 164 132
s 2569
= 7 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 5
= 244 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
* 384 132
s 2584
= 383 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 381
= 244 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2583 2598
imp 501 2599
all 2600
all 2601
imp 2602 2484
imp 2603 89
imp 2604 89
imp 2568 2605
imp 2606 89
spec 2551 5 724
mp 2568 724 724
= 404 798
imp 2610 89
all 2611
imp 2612 89
* 265 244
s 2614
= 7 2615
imp 2616 89
all 2617
imp 2618 89
* 1 2615
+ 2620 5
= 460 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 2619 2626
imp 2627 89
+ 1331 1
s 265
* 2630 244
s 2631
= 2629 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 1330
= 460 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2628 2645
imp 2613 2646
* 164 460
s 2648
= 7 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 5
= 497 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
* 384 460
s 2663
= 383 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 381
= 497 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2662 2677
imp 2299 2678
all 2679
spec 2680 5 724
spec 2647 1 2681
+ 497 1
= 2683 736
imp 2684 89
all 2685
imp 2686 89
= 404 618
imp 2688 89
all 2689
imp 2690 89
+ 618 1
= 2692 5
imp 2693 89
all 2694
imp 2695 89
= 404 5
imp 2697 89
all 2698
imp 2699 89
imp 2696 2700
imp 2691 2701
= 243 17
imp 2703 89
all 2704
imp 2705 89
= 243 5
imp 2707 89
all 2708
imp 2709 89
imp 113 2710
imp 2706 2711
all 2712
spec 130 6 724
spec 2713 460 2714
spec 2702 461 2715
mp 501 2716 724
spec 107 460 724
mp 2687 2717 2718
mp 949 2682 2719
mp 2583 2720 724
intro 2721
intro 2722
gen 2723
gen 2724
mp 2602 724 2725
mp 2483 2726 724
intro 2727
mp 2604 2609 2728
intro 2729
mp 2607 2608 2730
intro 2731
mp 2553 2554 2732
intro 2733
mp 849 724 2734
+ 506 1
* 953 17
s 2737
= 2736 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 505
= 117 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
= 243 2738
imp 2752 89
all 2753
imp 2754 89
+ 2743 132
= 117 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2755 2761
imp 2762 89
* 2227 117
s 2764
= 735 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 244
= 132 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
= 7 2765
imp 2779 89
all 2780
imp 2781 89
+ 2770 5
= 132 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 2344
imp 2778 2791
* 2303 132
s 2793
= 165 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 17
= 244 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
= 7 2794
imp 2808 89
all 2809
imp 2810 89
+ 2799 5
= 244 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 109
imp 2807 2820
all 2821
= 165 2615
imp 2823 89
all 2824
imp 2825 89
+ 2620 17
= 460 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2628 109
imp 2834 2835
all 2836
all 2837
= 497 333
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 331 2843
imp 2844 89
= 497 345
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 344 2850
imp 2851 89
imp 2852 109
imp 2845 2853
all 2854
all 2855
all 2856
spec 358 17 724
spec 2857 5 2858
spec 2838 242 2859
spec 2822 117 2860
spec 2792 253 2861
mp 2763 2862 724
= 735 245
imp 2864 89
all 2865
imp 2866 89
+ 461 1
= 2868 461
imp 2869 89
all 2870
imp 2871 89
* 461 117
s 2873
= 7 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 5
= 132 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
+ 674 1
= 2888 2765
imp 2889 89
all 2890
imp 2891 89
+ 2770 673
= 132 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2887 2900
imp 2872 2901
imp 949 2599
all 2903
spec 2904 132 724
spec 2902 1 2905
spec 97 242 724
mp 2867 2906 2907
mp 2483 2908 724
mp 2751 2863 2909
mp 2463 2735 2910
intro 2911
mp 2466 2507 2912
intro 2913
mp 2506 724 2914
intro 2915
gen 2916
mp 2485 2499 2917
intro 2918
dne 2919
intro 2920
mp 484 724 724
intro 2922
intro 2923
mp 486 724 2924
intro 2925
dne 2926
mp 484 2921 2927
intro 2928
mp 468 724 724
intro 2930
intro 2931
mp 486 724 2932
intro 2933
dne 2934
mp 468 2929 2935
intro 2936
mp 487 724 724
intro 2938
intro 2939
mp 489 724 2940
intro 2941
dne 2942
mp 487 2937 2943
intro 2944
mp 376 724 724
intro 2946
intro 2947
mp 489 724 2948
intro 2949
dne 2950
mp 376 2945 2951
intro 2952
mp 490 2953 724
mp 2469 724 2954
intro 2955
gen 2956
mp 492 724 2957
intro 2958
dne 2959
mp 2462 724 2960
intro 2961
gen 2962
mp 495 724 2963
intro 2964
dne 2965
intro 2966
gen 2967
gen 2968
mp 542 2461 2969
intro 2970
imp 320 89
all 2972
* 327 1
+ 2974 5
= 2975 17
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 344 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
* 189 5
spec 447 2986 724
spec 2985 17 2987
imp 352 89
all 2989
imp 2990 89
spec 2989 1 724
= 2975 244
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 344 2997
imp 2998 89
imp 2999 352
* 164 244
s 3001
= 7 3002
imp 3003 89
all 3004
imp 3005 89
* 3002 1
+ 3007 5
= 3008 460
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
* 1 3002
+ 3016 5
= 460 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3006 3022
imp 3023 89
imp 3015 3024
all 3025
= 313 497
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 302 3031
imp 3032 89
= 497 304
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 302 3038
imp 3039 89
imp 3033 3040
all 3041
all 3042
spec 452 117 724
spec 3043 17 3044
spec 3026 5 3045
spec 3000 1 3046
mp 320 3047 724
mp 311 2992 3048
intro 3049
mp 2991 724 3050
intro 3051
gen 3052
mp 2973 2988 3053
intro 3054
dne 3055
gen 3056
gen 3057
gen 3058
mp 459 2971 3059
intro 3060
mp 302 724 724
intro 3062
intro 3063
mp 319 724 3064
intro 3065
dne 3066
mp 302 724 3067
mp 317 724 724
intro 3069
intro 3070
mp 319 724 3071
intro 3072
dne 3073
spec 335 1 724
= 244 1
* 327 5
+ 3077 17
= 3078 42
= 2974 332
spec 66 298 724
spec 3080 1 3081
refl 313
law 3083
subst 3079 312 303 3082 3084
= 1 3078
subst 3086 313 132 724 3084
subst 3076 313 304 3085 3087
mp 305 3075 3088
intro 3089
mp 337 724 3090
intro 3091
gen 3092
mp 316 3074 3093
intro 3094
dne 3095
mp 308 3068 3096
intro 3097
intro 3098
gen 3099
gen 3100
gen 3101
gen 3102
mp 453 3061 3103
intro 3104
= 283 164
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 282 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 446 3115
all 3116
= 7 164
imp 3118 89
all 3119
imp 3120 89
+ 532 5
= 3122 0
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
ind 446
+ 58 0
= 3134 0
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 435 3139
imp 3140 89
spec 3130 0 724
spec 435 1 724
mp 435 724 3143
* 189 0
+ 3145 0
= 3146 0
spec 3136 0 724
* 6 0
+ 3149 0
= 3150 1
mul0 189
law 3152
add0 3145
law 3154
subst 3151 3145 0 3153 3155
mp 3147 3148 3156
intro 3157
mp 3138 3144 3158
intro 3159
mp 3141 3142 3160
intro 3161
mp 3132 3133 3162
= 7 242
imp 3164 89
all 3165
imp 3166 89
+ 253 5
= 3168 265
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
mp 440 724 724
intro 3179
intro 3180
mp 442 724 3181
intro 3182
dne 3183
= 7 245
imp 3185 89
all 3186
imp 3187 89
+ 2331 5
= 3189 242
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 6 265
imp 3200 89
+ 384 1
= 3202 242
imp 3203 89
all 3204
imp 3205 89
+ 253 164
= 3207 265
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
spec 3197 6 724
= 165 242
imp 3216 89
all 3217
imp 3218 89
imp 1815 89
+ 2630 1
= 3221 5
imp 3222 89
all 3223
imp 3224 89
imp 3220 3225
imp 2700 3226
spec 206 6 724
spec 3227 265 3228
mp 3219 3229 724
mp 3201 3230 724
mp 3206 724 3231
+ 270 6
= 3233 164
spec 3209 1 724
+ 250 164
= 3236 1
s 283
+ 250 17
s 3239
= 3240 189
refl 3238
law 3242
subst 3241 283 17 724 3243
addS 270 5
law 3245
subst 3237 3238 164 3244 3246
mp 3234 3235 3247
intro 3248
mp 3211 3232 3249
intro 3250
mp 3214 3215 3251
intro 3252
mp 3199 724 3253
intro 3254
+ 253 0
= 3256 265
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 1003 3261
imp 3262 89
spec 3197 0 724
spec 435 117 724
mp 1003 724 3265
* 265 189
+ 3267 0
= 3268 164
spec 3258 189 724
* 242 6
+ 3271 0
= 3272 1
+ 270 265
+ 250 242
= 3275 1
+ 64 1
+ 64 164
= 3277 3278
= 1 242
= 1 164
refl 6
law 3282
subst 3281 6 265 724 3283
refl 265
law 3285
subst 3280 265 6 3284 3286
+ 58 6
refl 3288
law 3289
subst 3279 6 265 3287 3290
subst 3276 3233 164 3247 3291
mulS 265 1
law 3293
add0 3267
law 3295
subst 3273 3267 3274 3294 3296
subst 3273 3274 164 3292 3297
mp 3269 3270 3298
intro 3299
mp 3260 3266 3300
intro 3301
mp 3263 3264 3302
intro 3303
mp 3199 724 3304
intro 3305
mp 3201 3255 3306
intro 3307
dne 3308
mp 3199 724 3309
intro 3310
gen 3311
mp 439 3184 3312
intro 3313
dne 3314
intro 3315
mp 282 724 724
intro 3317
intro 3318
mp 442 724 3319
intro 3320
dne 3321
mp 282 3316 3322
mp 3178 724 3323
intro 3324
gen 3325
mp 445 724 3326
intro 3327
dne 3328
intro 3329
gen 3330
mp 3117 3163 3331
gen 3332
mp 448 3105 3333
intro 3334
imp 102 435
spec 171 0 724
spec 3336 1 3337
spec 102 1 724
mp 102 3338 3339
gen 3340
mp 436 3335 3341
intro 3342
= 5 51
= 17 51
= 243 2555
imp 3346 89
all 3347
imp 3348 89
+ 2560 132
= 117 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
= 7 2555
imp 3358 89
all 3359
imp 3360 89
+ 2560 5
= 117 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3361 3367
imp 3368 89
= 117 1
imp 3369 3370
imp 3357 3371
* 51 117
s 3373
= 165 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 17
= 132 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
= 7 3374
imp 3388 89
all 3389
imp 3390 89
+ 3379 5
= 132 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3391 3397
imp 3398 89
imp 3399 109
imp 3387 3400
all 3401
= 460 333
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 331 3407
imp 3408 89
= 460 345
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 344 3414
imp 3415 89
imp 3416 109
imp 3409 3417
all 3418
all 3419
all 3420
spec 358 5 724
spec 3421 1 3422
spec 356 0 3423
spec 3402 17 3424
spec 3372 51 3425
mp 416 3426 724
mp 376 3427 724
intro 3428
mp 416 724 724
intro 3430
intro 3431
mp 418 724 3432
intro 3433
dne 3434
mp 416 3429 3435
intro 3436
mp 403 724 724
intro 3438
intro 3439
mp 418 724 3440
intro 3441
dne 3442
mp 403 3437 3443
intro 3444
mp 419 724 724
intro 3446
intro 3447
mp 421 724 3448
intro 3449
dne 3450
mp 419 3445 3451
intro 3452
mp 421 724 2948
intro 3454
dne 3455
mp 376 3453 3456
intro 3457
mp 422 3458 724
mp 3345 724 3459
intro 3460
gen 3461
mp 424 724 3462
intro 3463
dne 3464
mp 3344 724 3465
intro 3466
gen 3467
mp 427 724 3468
intro 3469
dne 3470
intro 3471
gen 3472
mp 431 3343 3473
intro 3474
+ 2974 17
= 3476 244
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 331 3481
imp 3482 89
* 242 244
s 3484
= 404 3485
imp 3486 89
all 3487
imp 3488 89
* 3485 1
+ 3490 117
= 3491 460
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
= 7 3485
imp 3499 89
all 3500
imp 3501 89
+ 3490 5
= 3503 460
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3510 1460
imp 3498 3511
* 245 460
s 3513
= 165 3514
imp 3515 89
all 3516
imp 3517 89
* 3514 1
+ 3519 17
= 3520 497
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
= 7 3514
imp 3528 89
all 3529
imp 3530 89
+ 3519 5
= 3532 497
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 3539 109
imp 3527 3540
all 3541
= 271 618
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 269 3547
imp 3548 89
= 283 618
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 282 3554
imp 3555 89
imp 3556 109
imp 3549 3557
all 3558
all 3559
spec 295 132 724
spec 3560 297 3561
spec 3542 5 3562
spec 3512 1 3563
* 1 3485
+ 3565 5
= 460 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3502 3571
imp 3572 89
imp 3573 3510
* 2649 1
+ 3575 5
= 3576 497
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 2653 3581
imp 3582 89
imp 2662 3583
all 3584
= 618 304
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 302 3590
imp 3591 89
= 313 618
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 302 3597
imp 3598 89
imp 3592 3599
all 3600
all 3601
spec 324 132 724
spec 3602 117 3603
spec 3585 17 3604
spec 3574 5 3605
mp 340 3606 724
mp 3483 3564 3607
spec 3574 1 3605
mp 352 3609 724
mp 2999 3608 3610
intro 3611
intro 3612
gen 3613
gen 3614
gen 3615
gen 3616
gen 3617
mp 359 3475 3618
intro 3619
mp 310 724 3064
intro 3621
dne 3622
mp 302 724 3623
mp 308 724 724
intro 3625
intro 3626
mp 310 724 3627
intro 3628
dne 3629
spec 3478 1 724
= 3078 1
= 1 244
refl 132
law 3634
subst 3633 132 304 724 3635
subst 3632 304 132 3636 3085
mp 314 3631 3637
intro 3638
mp 3480 724 3639
intro 3640
gen 3641
mp 307 3630 3642
intro 3643
dne 3644
mp 317 3624 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
mp 325 3620 3652
intro 3653
imp 255 89
all 3655
= 251 3239
+ 1 117
= 1748 3658
= 132 117
imp 3659 3660
= 1954 13
= 244 5
imp 3662 3663
all 3664
spec 46 117 724
spec 3665 17 3666
spec 3661 250 3667
+ 2345 132
= 3669 1
= 460 1
+ 2331 117
+ 2345 117
= 3672 3673
= 8 117
imp 3675 89
all 3676
imp 3677 89
imp 3678 1460
imp 126 3679
spec 210 5 724
spec 3680 1 3681
= 404 245
imp 3683 89
all 3684
imp 3685 89
= 243 461
imp 3687 89
all 3688
imp 3689 89
+ 505 117
= 3691 460
+ 2331 132
= 3693 460
imp 3694 200
imp 3692 3695
imp 3690 3696
= 735 736
imp 3698 89
all 3699
imp 3700 89
+ 673 132
= 3702 497
* 461 1
+ 3704 244
= 3705 497
imp 3706 200
imp 3703 3707
imp 3701 3708
all 3709
= 2868 798
imp 3711 89
all 3712
imp 3713 89
+ 737 244
= 3715 618
* 736 1
+ 3717 17
= 3718 618
imp 3719 200
imp 3716 3720
imp 3714 3721
all 3722
all 3723
= 243 866
imp 3725 89
all 3726
imp 3727 89
+ 799 117
= 3729 727
* 798 1
+ 3731 17
= 3732 727
imp 3733 200
imp 3730 3734
imp 3728 3735
all 3736
all 3737
all 3738
= 251 790
= 254 790
imp 3741 200
imp 3740 3742
imp 249 3743
all 3744
all 3745
all 3746
all 3747
spec 263 244 724
spec 3748 132 3749
spec 3739 17 3750
spec 3724 117 3751
spec 3710 1 3752
spec 3697 5 3753
mp 3686 3754 724
mp 255 3755 724
mp 252 3756 724
mp 113 3682 3757
= 735 461
imp 3759 89
all 3760
imp 3761 89
= 3669 460
= 3672 460
imp 3764 3678
imp 3763 3765
imp 3762 3766
= 2868 736
imp 3768 89
all 3769
imp 3770 89
+ 673 244
= 3772 497
+ 3704 132
= 3774 497
imp 3775 200
imp 3773 3776
imp 3771 3777
all 3778
+ 736 1
= 3780 798
imp 3781 89
all 3782
imp 3783 89
+ 737 460
= 3785 618
imp 3786 3720
imp 3784 3787
all 3788
all 3789
spec 3739 117 3750
spec 3790 17 3791
spec 3779 5 3792
spec 3767 1 3793
mp 249 3794 724
mp 252 3795 724
mp 255 3796 724
mp 200 3758 3797
subst 992 5 1 3798 994
subst 916 1 5 3799 918
refl 3239
law 3801
subst 3674 5 1 3800 3802
= 1 3691
refl 254
law 3805
subst 3804 254 244 724 3806
subst 3671 254 3239 3803 3807
subst 3670 244 3239 3808 724
mp 3657 3668 3809
mp 2343 724 3810
intro 3811
gen 3812
mp 3656 724 3813
intro 3814
dne 3815
mp 37 724 3816
intro 3817
gen 3818
mp 274 724 3819
intro 3820
dne 3821
intro 3822
mp 287 724 724
intro 3824
intro 3825
mp 289 724 3826
intro 3827
dne 3828
mp 287 3823 3829
intro 3830
mp 289 724 3319
intro 3832
dne 3833
mp 282 3831 3834
intro 3835
mp 290 3836 724
intro 3837
mp 275 724 724
intro 3839
intro 3840
mp 277 724 3841
intro 3842
dne 3843
mp 275 3838 3844
intro 3845
mp 269 724 724
intro 3847
intro 3848
mp 277 724 3849
intro 3850
dne 3851
mp 269 3846 3852
intro 3853
mp 278 3854 724
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 296 3654 3861
intro 3862
s 3669
+ 3864 1
= 3865 3669
imp 3866 89
all 3867
imp 3868 89
spec 177 251 724
+ 3691 1
= 3871 3669
imp 3872 89
all 3873
imp 3874 89
= 3865 3691
imp 3876 89
all 3877
imp 3878 89
+ 2873 244
s 3880
+ 3881 1
* 461 17
+ 3883 132
= 3882 3884
imp 3885 89
all 3886
imp 3887 89
+ 3884 1
= 3889 5
imp 3890 89
all 3891
imp 3892 89
= 3882 5
imp 3894 89
all 3895
imp 3896 89
imp 3893 3897
imp 3888 3898
* 736 132
+ 3900 460
s 3901
+ 3902 1
= 3903 17
imp 3904 89
all 3905
imp 3906 89
= 3903 5
imp 3908 89
all 3909
imp 3910 89
imp 113 3911
imp 3907 3912
all 3913
s 251
spec 130 3915 724
spec 3914 254 3916
spec 3899 251 3917
+ 2345 245
+ 3919 1
= 3920 3691
imp 3921 89
all 3922
imp 3923 89
= 3865 3919
imp 3925 89
all 3926
imp 3927 89
+ 2873 461
= 3882 3929
imp 3930 89
all 3931
imp 3932 89
+ 3929 1
= 3934 5
imp 3935 89
all 3936
imp 3937 89
imp 3938 3897
imp 3933 3939
spec 3914 3275 3916
spec 3940 254 3941
+ 2345 242
+ 3943 1
= 3944 3919
imp 3945 89
all 3946
imp 3947 89
= 3865 3943
imp 3949 89
all 3950
imp 3951 89
+ 2873 245
= 3882 3953
imp 3954 89
all 3955
imp 3956 89
+ 3953 1
= 3958 5
imp 3959 89
all 3960
imp 3961 89
imp 3962 3897
imp 3957 3963
+ 250 265
spec 3914 3965 3916
spec 3964 3275 3966
= 3915 3965
= 3864 1
imp 3969 3897
spec 115 3915 724
spec 3970 3965 3971
= 1 3943
addS 250 117
law 3974
refl 3965
law 3976
subst 3973 3965 3915 3975 3977
mp 3968 3972 3978
mp 3952 3967 3979
+ 2345 1
= 3981 2345
imp 3982 89
all 3983
imp 3984 89
+ 2873 1
= 3986 2873
imp 3987 89
all 3988
imp 3989 89
= 735 5
imp 3991 89
all 3992
imp 3993 89
+ 2873 5
= 3958 3995
imp 3996 89
all 3997
imp 3998 89
imp 3994 3999
imp 3990 4000
+ 3900 1
= 4002 3900
imp 4003 89
all 4004
imp 4005 89
+ 3900 17
+ 4007 1
+ 3900 5
= 4008 4009
imp 4010 89
all 4011
imp 4012 89
imp 113 4013
imp 4006 4014
all 4015
* 798 244
+ 4017 1
= 4018 117
imp 4019 89
all 4020
imp 4021 89
+ 4017 17
+ 4023 1
= 4024 140
imp 4025 89
all 4026
imp 4027 89
imp 113 4028
imp 4022 4029
all 4030
all 4031
spec 149 250 724
spec 4032 250 4033
spec 4016 265 4034
spec 4001 242 4035
spec 97 250 724
mp 3985 4036 4037
mp 249 4038 724
mp 3948 3980 4039
mp 3928 3942 4040
+ 505 1
= 4042 3691
imp 4043 89
all 4044
imp 4045 89
= 3920 505
imp 4047 89
all 4048
imp 4049 89
= 3934 3883
imp 4051 89
all 4052
imp 4053 89
+ 3883 1
= 4055 5
imp 4056 89
all 4057
imp 4058 89
imp 4059 3938
imp 4054 4060
+ 3900 736
+ 4062 1
= 4063 17
imp 4064 89
all 4065
imp 4066 89
= 4063 5
imp 4068 89
all 4069
imp 4070 89
imp 113 4071
imp 4067 4072
all 4073
spec 130 3275 724
spec 4074 253 4075
spec 4061 254 4076
* 245 164
+ 4078 1
= 4079 505
imp 4080 89
all 4081
imp 4082 89
= 3920 4078
imp 4084 89
all 4085
imp 4086 89
* 461 265
= 3934 4088
imp 4089 89
all 4090
imp 4091 89
+ 4088 1
= 4093 5
imp 4094 89
all 4095
imp 4096 89
imp 4097 3938
imp 4092 4098
spec 4074 3271 4075
spec 4099 253 4100
= 3275 3271
= 3919 1
imp 4103 3938
spec 115 3275 724
spec 4104 3271 4105
= 1 4078
mulS 242 5
law 4108
refl 3271
law 4110
subst 4107 3271 3275 4109 4111
mp 4102 4106 4112
mp 4087 4101 4113
= 4093 673
imp 4115 89
all 4116
imp 4117 89
imp 2700 4118
imp 2872 4119
= 3780 736
imp 4121 89
all 4122
imp 4123 89
* 736 17
+ 4125 1
= 4126 737
imp 4127 89
all 4128
imp 4129 89
imp 113 4130
imp 4124 4131
all 4132
+ 798 1
= 4134 117
imp 4135 89
all 4136
imp 4137 89
* 798 17
+ 4139 1
= 4140 153
imp 4141 89
all 4142
imp 4143 89
imp 113 4144
imp 4138 4145
all 4146
all 4147
spec 162 242 724
spec 4148 242 4149
spec 4133 6 4150
spec 4120 1 4151
mp 2867 4152 2907
mp 182 4153 724
mp 4083 4114 4154
mp 4050 4077 4155
= 254 254
spec 4044 17 724
mp 4157 4158 3806
intro 4159
mp 4046 4156 4160
mp 3924 4041 4161
mp 3879 3918 4162
= 254 251
= 3691 1
imp 4165 3893
spec 115 254 724
spec 4166 251 4167
= 1 3669
refl 251
law 4170
subst 4169 251 244 724 4171
subst 4165 244 251 4172 724
mp 4164 4168 4173
mp 3875 4163 4174
mp 3869 3870 4175
intro 4176
imp 200 89
spec 240 1 724
spec 239 5 4179
mp 4178 4180 724
mp 182 4177 4181
intro 4182
dne 4183
intro 4184
intro 4185
intro 4186
gen 4187
gen 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 264 3863 4193
intro 4194
imp 916 89
spec 206 1 724
spec 205 5 4197
imp 126 89
imp 4199 3678
spec 202 5 724
spec 4200 1 4201
mp 196 4202 724
mp 200 4198 4203
imp 1460 126
spec 115 5 724
spec 4205 1 4206
subst 916 1 5 724 918
mp 109 4207 4208
mp 113 724 4209
intro 4210
mp 4196 4204 4211
intro 4212
gen 4213
gen 4214
mp 241 4195 4215
intro 4216
spec 92 5 724
subst 659 5 1 724 4218
intro 4219
gen 4220
gen 4221
mp 234 4217 4222
intro 4223
+ 153 1
= 4225 17
imp 4226 89
all 4227
imp 4228 89
= 118 153
imp 4230 89
all 4231
imp 4232 89
= 133 151
imp 4234 89
all 4235
imp 4236 89
= 152 5
imp 4238 89
all 4239
imp 4240 89
= 133 5
imp 4242 89
all 4243
imp 4244 89
imp 4241 4245
imp 4237 4246
= 853 17
imp 4248 89
all 4249
imp 4250 89
imp 113 857
imp 4251 4252
all 4253
spec 130 17 724
spec 4254 70 4255
spec 4247 5 4256
= 133 1099
imp 4258 89
all 4259
imp 4260 89
imp 216 4261
spec 222 17 724
spec 4262 1 4263
imp 907 216
imp 102 4265
spec 206 0 724
spec 4266 1 4267
mp 102 4268 3339
refl 0
law 4270
subst 187 0 1 724 4271
mp 187 724 4272
intro 4273
mp 907 4269 4274
mp 216 4264 4275
mp 4233 4257 4276
= 153 1
imp 4278 4241
spec 115 70 724
spec 4279 5 4280
mp 224 4281 724
mp 4229 4277 4282
intro 4283
= 5 0
* 17 0
mul0 17
law 4287
= 153 572
refl 70
law 4290
subst 4289 1 0 724 4291
subst 4278 4286 0 4288 4292
= 1 153
subst 4294 70 5 724 4291
subst 1460 70 0 4293 4295
mp 4285 724 4296
intro 4297
mp 188 4284 4298
mp 122 724 4299
intro 4300
gen 4301
mp 226 724 4302
intro 4303
dne 4304
intro 4305
intro 4306
gen 4307
gen 4308
mp 231 4224 4309
intro 4310
* 17 51
+ 4312 1
= 4313 69
imp 4314 89
all 4315
imp 4316 89
= 25 4312
imp 4318 89
all 4319
imp 4320 89
* 117 51
= 118 4322
imp 4323 89
all 4324
imp 4325 89
+ 4322 1
= 4327 5
imp 4328 89
all 4329
imp 4330 89
imp 4331 126
imp 4326 4332
= 133 17
imp 4334 89
all 4335
imp 4336 89
imp 113 4245
imp 4337 4338
all 4339
spec 130 5 724
spec 4340 2005 4341
spec 4333 59 4342
= 5 2005
spec 4205 2005 4206
= 1 4312
spec 53 5 724
refl 2005
law 4348
subst 4346 2005 5 4347 4349
mp 4344 4345 4350
mp 4321 4343 4351
= 25 17
imp 4353 89
all 4354
imp 4355 89
= 118 117
imp 4357 89
all 4358
imp 4359 89
= 4327 153
imp 4361 89
all 4362
imp 4363 89
imp 216 4364
imp 4360 4365
= 133 132
imp 4367 89
all 4368
imp 4369 89
= 152 1099
imp 4371 89
all 4372
imp 4373 89
imp 113 4374
imp 4370 4375
all 4376
= 853 117
imp 4378 89
all 4379
imp 4380 89
* 244 17
+ 4382 1
= 4383 153
imp 4384 89
all 4385
imp 4386 89
imp 113 4387
imp 4381 4388
all 4389
all 4390
spec 162 5 724
spec 4391 5 4392
spec 4377 51 4393
spec 4366 1 4394
spec 97 5 724
mp 4356 4395 4396
mp 216 4397 724
mp 4317 4352 4398
intro 4399
gen 4400
gen 4401
mp 223 4311 4402
intro 4403
= 165 17
imp 4405 89
all 4406
imp 4407 89
spec 177 5 724
= 404 17
imp 4410 89
all 4411
imp 4412 89
imp 113 2700
imp 4413 4414
spec 2713 1 2714
spec 4415 5 4416
imp 1460 89
imp 4418 2700
imp 126 4419
spec 206 5 724
spec 4420 1 4421
mp 113 4422 724
mp 183 4423 724
mp 182 4417 4424
mp 200 4425 724
mp 4408 4409 4426
intro 4427
dne 4428
intro 4429
intro 4430
gen 4431
gen 4432
mp 211 4404 4433
intro 4434
spec 194 1 724
mp 188 4436 724
= 243 117
imp 4438 89
all 4439
imp 4440 89
spec 4439 1 724
+ 242 5
= 4443 1
= 1 138
refl 140
law 4446
subst 4445 140 17 724 4447
subst 2347 17 140 4448 2355
= 4443 133
subst 992 5 189 724 994
+ 51 3658
+ 117 189
+ 132 6
= 1 4454
= 4454 1
+ 132 1792
= 4457 1
+ 51 1905
= 4459 212
spec 1749 1 1750
refl 1942
law 4462
subst 4460 118 3658 4461 4463
spec 1805 1 1811
subst 4458 1942 4452 4464 4465
= 4454 133
= 6 1
+ 1 51
spec 15 1 724
spec 14 51 4470
= 1 1816
= 1816 1
+ 1 0
s 4474
= 1824 189
add0 1
law 4477
refl 4475
law 4479
subst 4476 4474 1 4478 4480
addS 1 0
law 4482
subst 4473 4475 189 4481 4483
refl 4469
law 4485
subst 4472 4469 189 4484 4486
subst 4468 4469 212 4471 4487
refl 4453
law 4489
subst 4467 189 212 4488 4490
subst 4456 1941 4452 4466 4491
subst 4455 4453 4452 4492 4490
+ 1731 1
+ 1939 5
= 4495 1
+ 1939 1
= 4497 1804
+ 1792 1
+ 51 8
= 4499 4500
all 4501
spec 23 51 724
spec 4502 117 4503
spec 4498 1 4504
subst 4496 1942 4452 4464 4505
= 4443 13
= 242 1
= 1 1745
= 1745 1
+ 117 0
s 4511
+ 132 0
s 4513
= 4514 189
add0 117
law 4516
refl 4512
law 4518
subst 4515 4511 117 4517 4519
addS 117 0
law 4521
subst 4510 4512 265 4520 4522
refl 1743
law 4524
subst 4509 1743 265 4523 4525
subst 4508 1743 1731 1751 4526
refl 404
law 4528
subst 4507 265 1731 4527 4529
subst 4444 4494 4452 4506 4530
subst 4444 4452 4453 4493 4531
subst 4450 189 5 4451 4532
subst 4444 140 17 4449 4533
mp 4410 4442 4534
intro 4535
mp 4441 724 4536
intro 4537
gen 4538
mp 192 4437 4539
intro 4540
dne 4541
mp 4413 724 4542
intro 4543
= 117 118
= 1 4511
refl 1545
law 4547
subst 4546 1545 17 1547 4548
subst 4545 0 1 919 4549
subst 3370 25 5 724 4550
mp 37 724 4551
intro 4552
dne 4553
mp 4413 724 4554
intro 4555
mp 188 4544 4556
intro 4557
dne 4558
mp 4413 724 4559
intro 4560
gen 4561
mp 112 724 4562
intro 4563
dne 4564
intro 4565
intro 4566
gen 4567
gen 4568
mp 207 4435 4569
intro 4570
imp 182 89
= 8 164
imp 4573 89
all 4574
imp 4575 89
imp 4572 4576
all 4577
imp 202 4578
all 4579
imp 102 89
= 8 0
imp 4582 89
all 4583
imp 4584 89
imp 4581 4585
all 4586
ind 202
mp 102 724 3339
intro 4589
dne 4590
intro 4591
gen 4592
mp 4587 4588 4593
= 25 265
imp 4595 89
all 4596
imp 4597 89
= 8 242
imp 4599 89
all 4600
imp 4601 89
spec 171 1 724
spec 170 17 4603
imp 4245 89
= 8 132
imp 4606 89
all 4607
imp 4608 89
imp 4605 4609
spec 4610 1 724
= 243 6
imp 4612 89
all 4613
imp 4614 89
imp 4245 4615
spec 171 17 724
spec 4616 1 4617
mp 126 4618 724
subst 2710 189 5 4451 4619
mp 4413 724 4620
intro 4621
mp 4199 4611 4622
mp 3678 4604 4623
subst 4602 189 5 4451 4624
mp 4598 724 4625
intro 4626
gen 4627
mp 192 4437 4628
intro 4629
dne 4630
mp 4576 724 4631
intro 4632
= 8 265
imp 4634 89
all 4635
imp 4636 89
spec 102 6 724
subst 4637 0 1 919 4638
mp 4576 724 4639
intro 4640
mp 188 4633 4641
intro 4642
dne 4643
intro 4644
gen 4645
intro 4646
gen 4647
mp 4580 4594 4648
mp 203 4571 4649
intro 4650
= 189 0
imp 4652 89
= 6 189
imp 4654 89
all 4655
imp 4656 89
imp 4653 4657
imp 194 4658
all 4659
= 0 0
imp 4661 89
= 0 189
imp 4663 89
all 4664
imp 4665 89
imp 4662 4666
ind 194
mp 4661 724 4271
intro 4669
dne 4670
intro 4671
mp 4667 4668 4672
= 189 189
spec 4655 1 724
refl 189
law 4676
mp 4674 4675 4677
intro 4678
intro 4679
intro 4680
gen 4681
mp 4660 4673 4682
mp 195 4651 4683
intro 4684
mp 182 4417 724
spec 115 1 724
spec 114 5 4687
subst 992 5 1 724 994
mp 916 4688 4689
mp 200 4686 4690
mp 4408 4409 4691
intro 4692
intro 4693
gen 4694
gen 4695
mp 186 4685 4696
intro 4697
nz 1
law 4699
+ 5 189
= 4701 1823
+ 1 6
= 4703 4474
= 6 0
imp 4704 4705
+ 1 164
= 4707 13
= 164 5
imp 4708 4709
all 4710
spec 46 189 724
spec 4711 0 4712
spec 4706 5 4713
+ 17 6
= 4715 1
+ 164 5
= 4717 1
= 1 1545
refl 1823
law 4720
subst 4719 1823 5 1828 4721
subst 4718 5 1823 4722 724
+ 51 13
= 1 4717
+ 1794 5
= 4726 1
+ 51 18
= 4728 212
spec 1817 1 1818
refl 4500
law 4731
subst 4729 8 13 4730 4732
+ 1794 1
= 4734 1734
spec 4502 5 4503
spec 4735 1 4736
subst 4727 4500 4724 4733 4737
= 4717 13
refl 7
law 4740
subst 4739 6 1792 1838 4741
subst 4718 4499 4724 4738 4742
subst 4725 7 4724 4743 4741
+ 5 212
+ 17 1792
= 4746 1
spec 1735 1 1741
subst 4747 4500 4724 4733 4748
= 4715 25
refl 4701
law 4751
subst 4750 189 212 4488 4752
subst 4716 4745 4724 4749 4753
subst 4716 4724 7 4744 4754
subst 4716 7 1823 4723 4755
mp 4702 4714 4756
mp 4652 4700 4757
mp 89 724 4758
intro 4759
gen 4760
mp 175 724 4761
intro 4762
dne 4763
intro 4764
gen 4765
mp 178 4698 4766
intro 4767
= 404 164
imp 4769 89
all 4770
imp 4771 89
spec 4770 1 724
+ 265 5
= 4774 189
= 1 140
refl 25
law 4777
subst 4776 25 5 724 4778
subst 992 5 25 4779 994
= 4774 1
+ 51 42
s 25
= 1 1720
= 1720 1
+ 42 51
= 1727 1
+ 1 1794
= 4745 4500
spec 34 1 724
spec 33 51 4790
spec 4789 17 4791
+ 1 1820
= 1744 8
= 118 3658
spec 15 17 724
spec 4795 51 4796
refl 4793
law 4798
subst 4794 1820 1794 4797 4799
+ 1723 1
= 4801 1737
spec 23 1 724
spec 22 17 4803
spec 4802 51 4804
subst 4787 4793 4788 4800 4805
subst 4787 4788 4782 4792 4806
s 42
= 1 1727
+ 42 0
s 4810
= 1769 189
add0 42
law 4813
refl 4811
law 4815
subst 4812 4810 42 4814 4816
addS 42 0
law 4818
subst 4787 4811 4808 4817 4819
refl 4786
law 4821
subst 4809 4786 4808 4820 4822
= 1720 189
spec 4795 1 4796
refl 4783
law 4826
subst 4824 25 42 4825 4827
subst 4785 4808 4786 4823 4828
subst 4785 4786 4782 4807 4829
subst 4784 4783 4782 4830 4827
+ 1731 5
= 4832 1
= 1797 212
refl 1734
law 4835
subst 4834 25 42 4825 4836
= 4494 1942
spec 4502 17 4503
spec 4838 1 4839
subst 4833 1734 4782 4837 4840
= 4774 13
= 265 1
= 1 1743
= 1743 1
= 4512 189
refl 1825
law 4847
subst 4846 1545 17 1547 4848
addS 17 0
law 4850
subst 4845 1825 164 4849 4851
refl 1820
law 4853
subst 4844 1820 164 4852 4854
subst 4843 1820 1794 4797 4855
refl 165
law 4857
subst 4842 164 1794 4856 4858
subst 4781 4734 4782 4841 4859
subst 4781 4782 4783 4831 4860
subst 4775 25 5 4780 4861
mp 166 4773 4862
intro 4863
mp 4772 724 4864
intro 4865
gen 4866
mp 112 724 4867
intro 4868
dne 4869
intro 4870
gen 4871
gen 4872
mp 172 4768 4873
intro 4874
* 244 117
+ 4876 1
= 4877 151
imp 4878 89
all 4879
imp 4880 89
* 460 132
+ 4882 1
= 4883 4876
imp 4884 89
all 4885
imp 4886 89
+ 1881 1202
+ 4876 4888
= 4889 151
spec 4885 4888 724
* 17 132
+ 4892 64
+ 4882 4893
= 4894 1894
+ 460 17
= 1 4896
refl 1357
law 4898
subst 4897 1357 132 724 4899
subst 3633 132 1357 4900 3635
* 4896 5
+ 4892 4902
+ 4882 4903
* 4896 1
= 4904 4905
= 1 1905
refl 118
law 4908
subst 4907 118 17 724 4909
subst 2347 17 118 4910 2355
= 4904 1
* 117 244
+ 1881 4913
+ 1885 4914
+ 64 4915
* 1357 118
* 4896 1905
= 1 4918
= 4918 1
+ 5 244
* 4921 3658
+ 17 460
+ 5 132
* 4923 4924
= 4925 1
+ 64 1881
+ 1885 4913
+ 4927 4928
+ 2111 4892
* 5 460
* 132 460
+ 4931 4932
+ 4930 4933
= 4934 1
+ 1881 4928
+ 64 4936
+ 4892 4933
+ 2111 4938
+ 2111 1
= 4939 4940
+ 4931 1
+ 4892 4942
+ 4892 1
+ 4931 4944
= 4943 4945
+ 4913 8
+ 4913 1
+ 5 4948
= 4947 4949
all 4950
spec 34 1881 724
spec 4951 1885 4952
spec 4946 4913 4953
refl 4937
law 4955
subst 4941 4936 4915 4954 4956
+ 4930 1
+ 2111 4944
= 4958 4959
* 17 117
+ 4961 5
+ 4962 1
+ 4961 8
= 4963 4964
all 4965
spec 23 64 724
spec 4966 1881 4967
spec 4960 4928 4968
subst 4935 4937 4916 4957 4969
* 5 3658
* 244 3658
+ 4971 4972
* 17 4924
* 460 4924
+ 4974 4975
= 4976 1
+ 4927 4972
+ 4930 4975
= 4979 4958
= 4975 1
+ 1245 4876
* 460 5
+ 4983 4882
= 4984 1
+ 1885 4876
+ 4931 4882
= 4987 4942
* 1 460
= 2049 4989
spec 66 244 724
spec 4990 117 4991
refl 4986
law 4993
subst 4988 4876 4913 4992 4994
+ 1 4882
= 4984 4996
spec 4990 1 4991
refl 4982
law 4999
subst 4997 1245 1885 4998 5000
subst 4985 4986 4928 4995 5001
* 460 8
+ 4983 2049
= 5003 5004
* 497 8
* 497 5
* 497 1
+ 5007 5008
= 5006 5009
all 5010
spec 74 244 724
spec 5011 1 5012
spec 5005 117 5013
subst 4981 4982 4928 5002 5014
refl 4978
law 5016
subst 4980 4972 4928 5015 5017
+ 1 4975
= 4976 5019
= 4974 1
+ 59 1881
+ 69 4892
+ 1 4892
= 5023 5024
= 70 1854
spec 66 5 724
spec 5026 1 5027
refl 5022
law 5029
subst 5025 59 64 5028 5030
* 117 8
+ 153 572
= 5032 5033
all 5034
spec 74 5 724
spec 5035 1 5036
spec 72 117 5037
subst 5021 5022 4927 5031 5038
refl 4973
law 5040
subst 5020 4971 4927 5039 5041
subst 4977 4978 4929 5018 5042
* 4923 1
+ 70 2049
= 5044 5045
* 140 1
+ 572 59
= 5047 5048
all 5049
spec 80 5 724
spec 5050 244 5051
spec 5046 3658 5052
subst 4926 4973 4929 5043 5053
subst 4926 4929 4916 4970 5054
* 4921 118
* 4923 1905
= 5057 5044
refl 5056
law 5059
subst 5058 118 3658 4461 5060
* 1 1905
= 4918 5062
+ 460 1
+ 1 460
= 5064 5065
spec 15 244 724
spec 5066 5 5067
refl 4917
law 5069
subst 5063 1357 4921 5068 5070
subst 4920 5056 4922 5061 5071
subst 4920 4922 4916 5055 5072
subst 4919 4917 4916 5073 5070
+ 1885 1881
+ 64 5075
+ 4913 5076
+ 4931 4892
+ 2111 5078
+ 4932 5079
= 5080 1
+ 4913 5075
+ 64 5082
+ 4932 5078
+ 2111 5084
= 5085 4940
= 5084 1
+ 4913 1881
+ 1885 5088
+ 4932 4892
+ 4931 5090
= 5091 4942
+ 4932 1
+ 1 4932
= 5093 5094
spec 15 4913 724
spec 5095 1881 5096
refl 5089
law 5098
subst 5092 5088 4914 5097 5099
+ 4932 4942
+ 4931 5093
= 5101 5102
* 244 497
+ 5104 8
+ 5104 1
+ 5 5106
= 5105 5107
all 5108
spec 34 4913 724
spec 5109 1885 5110
spec 5103 1881 5111
subst 5087 5089 4915 5100 5112
refl 5083
law 5114
subst 5086 5082 4915 5113 5115
+ 4932 4940
+ 2111 5093
= 5117 5118
spec 5109 64 5110
spec 5119 5075 5120
subst 5081 5083 4916 5116 5121
* 1357 1
+ 1881 5123
+ 4913 5124
+ 4932 4903
= 5126 5093
= 4903 1
+ 64 1885
+ 1881 5129
+ 2111 4931
+ 4892 5131
= 5132 1
+ 1881 1885
+ 64 5134
+ 4892 4931
+ 2111 5136
= 5137 4940
= 4944 5024
spec 15 1881 724
spec 5139 1885 5140
refl 5135
law 5142
subst 5138 5134 5075 5141 5143
+ 4892 4940
= 5145 4959
spec 4951 64 4952
spec 5146 1885 5147
subst 5133 5135 5076 5144 5148
= 4903 4944
= 4902 1
* 4921 1
* 4923 5
= 5153 1
+ 59 1245
+ 69 4983
= 5156 1
+ 64 1245
+ 2111 4983
= 5159 4940
refl 5158
law 5161
subst 5160 1245 1885 4998 5162
+ 1 4983
= 5156 5164
refl 5155
law 5166
subst 5165 59 64 5028 5167
subst 5157 5158 5129 5163 5168
spec 5046 1 5052
subst 5154 5155 5129 5169 5170
= 4902 64
refl 5123
law 5173
subst 5172 1357 4921 5068 5174
subst 5151 5152 5129 5171 5175
refl 5124
law 5177
subst 5150 5123 5129 5176 5178
subst 5128 5130 5076 5149 5179
refl 5125
law 5181
subst 5127 5124 5076 5180 5182
+ 1 4903
= 4904 5184
+ 4876 5124
refl 5186
law 5187
subst 5185 4876 4913 4992 5188
subst 4912 5125 5077 5183 5189
subst 4912 5077 4916 5122 5190
subst 4912 4916 4917 5074 5191
subst 4906 118 17 4911 5192
subst 4895 1357 132 4901 5193
mp 4890 4891 5194
intro 5195
mp 4887 724 5196
intro 5197
gen 5198
mp 121 724 5199
intro 5200
dne 5201
mp 4881 724 5202
intro 5203
gen 5204
mp 136 724 5205
intro 5206
dne 5207
intro 5208
intro 5209
gen 5210
gen 5211
gen 5212
gen 5213
mp 163 4875 5214
intro 5215
+ 1706 1
= 5217 138
imp 5218 89
all 5219
imp 5220 89
+ 627 1
= 5222 1706
imp 5223 89
all 5224
imp 5225 89
+ 1706 8
= 5227 138
spec 5224 8 724
+ 627 18
= 5230 3658
+ 4896 1
= 5230 5232
= 5230 1
+ 5 1863
+ 1 5235
+ 1357 118
+ 4896 1905
= 1 5238
= 5238 1
+ 4921 3658
+ 4923 4924
= 5242 1
+ 1 1863
+ 5 5244
spec 1739 1 1740
spec 32 1863 5246
+ 244 3658
+ 5 5248
+ 460 4924
+ 17 5250
= 5251 25
= 5250 1
+ 1 1706
+ 5 627
= 5255 8
spec 5066 117 5067
refl 5254
law 5258
subst 5256 1706 1863 5257 5259
+ 460 8
+ 5 5064
= 5261 5262
+ 497 8
+ 5 2683
= 5264 5265
all 5266
spec 34 244 724
spec 5267 1 5268
spec 5263 117 5269
subst 5253 5254 5244 5260 5270
refl 5249
law 5272
subst 5252 5248 5244 5271 5273
+ 4923 1
+ 17 5064
= 5275 5276
spec 1760 244 1761
spec 5277 3658 5278
subst 5243 5249 5245 5274 5279
subst 5243 5245 5236 5247 5280
+ 4921 118
+ 4923 1905
= 5283 5275
refl 5282
law 5285
subst 5284 118 3658 4461 5286
+ 1 1905
= 5238 5288
refl 5237
law 5290
subst 5289 1357 4921 5068 5291
subst 5240 5282 5241 5287 5292
subst 5240 5241 5236 5281 5293
subst 5239 5237 5236 5294 5291
+ 1863 13
+ 132 460
+ 5 17
+ 5297 5298
= 5299 1
+ 1 4921
+ 117 5301
+ 5 4923
+ 132 5303
= 5304 1
+ 117 4921
+ 1 5306
+ 132 4923
+ 5 5308
= 5309 8
+ 132 25
= 5311 1756
spec 1809 5 1810
spec 5312 244 5313
refl 5307
law 5315
subst 5310 5306 5235 5314 5316
spec 1809 1 1810
spec 1946 4921 5318
subst 5305 5307 5236 5317 5319
+ 244 13
+ 117 5321
+ 460 5298
+ 132 5323
= 5324 133
= 5323 1
+ 1 1357
+ 5 4896
= 5328 8
refl 5327
law 5330
subst 5329 1357 4921 5068 5331
spec 5263 5 5269
subst 5326 5327 5301 5332 5333
refl 5322
law 5335
subst 5325 5321 5301 5334 5336
+ 5297 1
+ 132 5064
= 5338 5339
+ 1357 1
= 5341 1806
all 5342
spec 23 117 724
spec 5343 244 5344
spec 5340 13 5345
subst 5300 5322 5302 5337 5346
subst 5300 5302 5236 5320 5347
+ 1863 8
+ 5297 18
= 5350 5338
refl 5349
law 5352
subst 5351 8 13 4730 5353
+ 1 18
= 5230 5355
refl 5227
law 5357
subst 5356 1706 1863 5257 5358
subst 5234 5349 5296 5354 5359
subst 5234 5296 5236 5348 5360
subst 5234 5236 5237 5295 5361
subst 5233 118 17 4911 5362
subst 5231 1357 132 4901 5363
mp 5228 5229 5364
intro 5365
mp 5226 724 5366
intro 5367
gen 5368
mp 121 724 5369
intro 5370
dne 5371
mp 5221 724 5372
intro 5373
gen 5374
mp 136 724 5375
intro 5376
dne 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
gen 5383
mp 150 5216 5384
intro 5385
= 1944 17
spec 4379 8 724
+ 244 18
= 5389 1
= 5389 13
= 1 132
+ 244 17
= 1 5393
refl 1905
law 5395
subst 5394 1905 117 724 5396
refl 117
law 5398
subst 5392 117 1905 5397 5399
+ 1 4924
+ 5393 5
= 1 5402
= 5402 1
+ 4924 1
+ 17 244
+ 5406 5
= 5407 1
+ 5 1748
spec 32 132 5246
+ 17 1357
= 5411 25
spec 1955 1 1956
refl 1945
law 5414
subst 5412 133 1748 5413 5415
+ 5406 1
+ 17 853
= 5417 5418
spec 1760 132 1761
spec 5419 1 5420
subst 5408 1945 5409 5416 5421
subst 5408 5409 5401 5410 5422
= 5402 13
spec 1955 5 1956
refl 1964
law 5426
subst 5424 1905 4924 5425 5427
subst 5404 5405 5401 5423 5428
subst 5403 1964 5401 5429 5427
+ 132 13
+ 244 5298
= 5432 1
+ 5 5393
= 5434 8
refl 5288
law 5436
subst 5435 1905 4924 5425 5437
all 5263
spec 34 132 724
spec 5439 1 5440
spec 1808 5 5441
subst 5433 5288 5401 5438 5442
= 5389 853
refl 1944
law 5445
subst 5444 8 13 4730 5446
subst 5390 5431 5401 5443 5447
subst 5390 5401 1964 5430 5448
subst 5391 1905 117 5400 5449
subst 5390 118 17 4911 5450
mp 5387 5388 5451
intro 5452
mp 4381 724 5453
intro 5454
gen 5455
mp 121 724 5456
intro 5457
dne 5458
mp 4337 724 5459
intro 5460
gen 5461
mp 121 724 5462
intro 5463
dne 5464
intro 5465
intro 5466
gen 5467
gen 5468
gen 5469
mp 131 5386 5470
intro 5471
= 1823 1
spec 111 0 724
= 1545 1
subst 5475 5 1 724 1828
mp 5473 5474 5476
intro 5477
intro 5478
gen 5479
gen 5480
mp 116 5472 5481
intro 5482
= 4469 189
spec 105 51 724
= 1 6
subst 5486 189 212 4488 4677
subst 4473 212 189 5487 4471
mp 5484 5485 5488
intro 5489
gen 5490
mp 108 5483 5491
intro 5492
spec 100 1 724
spec 3 1 724
mp 3 5494 5495
intro 5496
gen 5497
mp 103 5493 5498
intro 5499
= 4474 1
spec 95 0 724
mp 5501 5502 4478
intro 5503
gen 5504
mp 98 5500 5505
intro 5506
spec 90 51 724
mp 53 5508 2023
intro 5509
gen 5510
mp 93 5507 5511
intro 5512
* 69 189
* 5 189
* 17 5515
= 5514 5516
imp 84 5517
all 5518
* 59 0
* 1 0
* 5 5521
= 5520 5522
ind 84
* 69 0
= 5525 1
* 5 0
= 4286 70
= 1 5527
mul0 1
law 5530
refl 5521
law 5532
subst 5529 5521 0 5531 5533
refl 5527
law 5535
subst 5528 0 5521 5534 5536
= 1 4286
mul0 5
law 5539
subst 5538 5527 0 5540 5536
subst 906 5527 5522 5537 5541
mul0 59
law 5543
subst 5526 0 5522 5542 5544
mp 5523 5524 5545
* 2103 6
= 5547 1
+ 82 69
* 2103 5
+ 5550 2103
= 5551 1
+ 83 69
* 117 69
+ 5554 2103
= 5555 1
+ 59 5
* 17 5557
+ 69 17
* 117 5559
= 5560 572
* 17 6
= 1 5562
mulS 5 1
law 5564
refl 5515
law 5566
subst 5563 5515 5557 5565 5567
refl 5558
law 5569
subst 5561 5557 5515 5568 5570
= 1 5560
+ 69 1
* 117 5573
+ 5554 572
= 5574 5575
* 132 8
+ 1099 1202
= 5577 5578
all 5579
spec 74 17 724
spec 5580 59 5581
spec 5576 5 5582
subst 5572 5558 5553 5583 5570
subst 5556 5558 5516 5571 5584
+ 1 2103
= 5551 5586
refl 5549
law 5588
subst 5587 82 83 724 5589
subst 5552 5553 5516 5585 5590
mulS 69 1
law 5592
subst 5548 5549 5516 5591 5593
intro 5594
gen 5595
mp 5519 5546 5596
gen 5597
gen 5598
mp 87 5513 5599
intro 5600
+ 117 17
* 5602 5
= 5603 1
* 1 18
* 5 5602
= 5606 1
+ 1854 64
+ 1881 2111
= 5609 1
+ 70 64
+ 153 2111
= 5612 4225
spec 66 1 724
spec 65 5 5614
refl 5611
law 5616
subst 5613 64 59 5615 5617
+ 1 2111
= 5609 5619
spec 65 17 5614
refl 5608
law 5622
subst 5620 1854 70 5621 5623
subst 5610 5611 77 5618 5624
spec 2014 5 2016
subst 5607 5608 77 5625 5626
* 5602 1
* 1 5602
= 5628 5629
spec 66 18 724
spec 5630 1 5631
subst 5604 5605 77 5627 5632
gen 5633
gen 5634
gen 5635
mp 81 5601 5636
intro 5637
* 17 4701
* 17 189
+ 69 5640
= 5639 5641
imp 72 5642
all 5643
* 5 4474
+ 59 5527
= 5645 5646
ind 72
* 17 1823
= 5649 1
= 69 1
+ 59 0
+ 69 0
= 5653 5573
refl 5652
law 5655
subst 5654 0 5527 5541 5656
= 1 5653
add0 59
law 5659
subst 5658 5652 59 5660 5656
subst 5651 5652 5646 5657 5661
= 5649 70
refl 5645
law 5664
subst 5663 4474 1 4478 5665
subst 5650 59 5646 5662 5666
mp 5647 5648 5667
* 117 4715
= 5669 1
* 17 9
s 18
* 117 5672
= 5673 1
+ 68 17
* 117 18
+ 5676 117
= 5677 1
+ 71 17
+ 2103 153
+ 5680 117
= 5681 1
+ 70 17
+ 69 5683
+ 153 117
+ 2103 5685
+ 2103 1
= 5686 5687
* 117 6
= 1 5689
mulS 17 1
law 5691
refl 5640
law 5693
subst 5690 5640 5683 5692 5694
refl 5684
law 5696
subst 5688 5683 5640 5695 5697
+ 5680 1
+ 2103 4225
= 5699 5700
* 132 117
+ 5702 5
+ 5703 1
+ 5702 8
= 5704 5705
all 5706
spec 23 69 724
spec 5707 70 5708
spec 5701 17 5709
subst 5682 5684 5641 5698 5710
= 5677 3658
refl 5675
law 5713
subst 5712 68 71 724 5714
subst 5678 5679 5641 5711 5715
mulS 17 8
law 5717
subst 5674 5675 5641 5716 5718
= 5669 572
addS 5 1
law 5721
refl 5639
law 5723
subst 5720 4701 9 5722 5724
subst 5670 5671 5641 5719 5725
intro 5726
gen 5727
mp 5644 5668 5728
gen 5729
gen 5730
mp 75 5638 5731
intro 5732
= 5515 2986
imp 65 5734
all 5735
= 5521 48
ind 65
= 5527 1
* 0 5
= 1 5740
spec 49 1 724
refl 48
law 5743
subst 5741 48 0 5742 5744
subst 5739 0 48 5745 5531
mp 5737 5738 5746
= 5562 1
= 5559 1
+ 64 5
* 6 17
= 1 5751
spec 62 1 724
spec 61 5 5753
refl 2986
law 5755
subst 5752 2986 5750 5754 5756
= 5559 42
refl 5557
law 5759
subst 5758 59 64 724 5760
subst 5749 5750 2986 5757 5761
subst 5748 5557 2986 5762 5565
intro 5763
gen 5764
mp 5736 5747 5765
gen 5766
mp 67 5733 5767
intro 5768
* 6 189
+ 5515 189
= 5770 5771
imp 61 5772
all 5773
+ 5521 0
= 3145 5775
ind 61
= 3149 1
+ 5527 0
= 1 5779
add0 5521
law 5781
refl 5775
law 5783
subst 5780 5775 5521 5782 5784
subst 906 5521 5775 5785 5534
subst 5778 0 5775 5786 3153
mp 5776 5777 5787
* 164 6
= 5789 1
+ 381 164
= 5791 1
+ 60 6
+ 69 5
+ 5794 164
= 5795 1
+ 60 5
s 5797
+ 5794 17
s 5799
= 5800 1
+ 5557 1
s 5802
+ 5559 5
s 5804
= 5805 1
+ 5557 189
+ 5559 6
= 5808 4703
refl 5807
law 5810
subst 5809 5557 5515 5568 5811
= 1 5808
addS 5557 1
law 5814
subst 5813 5807 5803 5815 5811
subst 5806 5807 5771 5812 5816
= 5800 189
+ 5794 1
+ 5573 5
= 5819 5820
+ 2103 5
+ 5822 1
+ 5687 5
= 5823 5824
all 5825
spec 29 59 724
spec 5826 1 5827
spec 5821 5 5828
refl 5798
law 5830
subst 5818 5797 5802 5829 5831
subst 5801 5803 5771 5817 5832
addS 60 5
law 5834
subst 5796 5798 5771 5833 5835
= 5791 4707
subst 5837 58 60 724 3290
subst 5792 5793 5771 5836 5838
mulS 6 1
law 5840
subst 5790 3288 5771 5839 5841
intro 5842
gen 5843
mp 5774 5788 5844
gen 5845
mp 63 5769 5846
intro 5847
* 51 189
= 5849 189
imp 56 5850
all 5851
* 51 0
= 5853 0
ind 56
mul0 51
law 5856
mp 5854 5855 5857
* 51 6
= 5859 1
+ 55 51
+ 362 51
= 5862 1
+ 55 0
s 5864
+ 362 0
s 5866
= 5867 1
s 55
= 363 189
refl 5869
law 5871
subst 5870 55 1 724 5872
= 5867 189
add0 55
law 5875
refl 5865
law 5877
subst 5874 5864 55 5876 5878
subst 5868 5869 189 5873 5879
addS 55 0
law 5881
subst 5863 5865 189 5880 5882
mulS 51 1
law 5884
subst 5860 5861 189 5883 5885
intro 5886
gen 5887
mp 5852 5858 5888
mp 57 5848 5889
intro 5890
= 2005 1
+ 5521 1
+ 5527 5
= 5894 1
= 5894 13
refl 5893
law 5897
subst 5896 5521 0 5531 5898
subst 5895 2 1 5495 5899
mulS 1 0
law 5901
subst 5892 5893 1 5900 5902
gen 5903
mp 54 5891 5904
intro 5905
* 0 189
= 5907 0
imp 49 5908
all 5909
* 0 0
= 5911 0
ind 49
mul0 0
law 5914
mp 5912 5913 5915
* 0 6
= 5917 1
+ 48 0
+ 5740 0
= 5920 1
add0 48
law 5922
subst 5921 48 0 724 5923
mulS 0 1
law 5925
subst 5918 5919 0 5924 5926
intro 5927
gen 5928
mp 5910 5916 5929
mp 50 5906 5930
intro 5931
= 118 25
imp 5933 2343
= 133 8
= 132 5
imp 5935 5936
all 5937
spec 40 17 724
spec 5938 5 5939
spec 5934 1 5940
= 140 1
= 1723 1
spec 14 5 4470
subst 5943 13 8 5944 724
subst 5942 42 8 5945 4825
mp 36 5941 5946
intro 5947
gen 5948
gen 5949
gen 5950
mp 47 5932 5951
intro 5952
+ 17 189
= 5954 4701
imp 5955 37
imp 38 5956
all 5957
= 1823 4474
imp 5959 109
ind 38
subst 5475 4474 1 4478 724
subst 1460 1823 1 5962 4722
intro 5963
mp 5960 5961 5964
= 4783 9
inj 25 8
law 5967
= 1719 1
subst 5969 4701 9 5722 724
= 1 1719
addS 17 1
law 5972
refl 5954
law 5974
subst 5971 5954 4783 5973 5975
subst 4785 5954 9 5970 5976
mp 5966 5968 5977
mp 36 724 5978
intro 5979
intro 5980
gen 5981
mp 5958 5965 5982
gen 5983
gen 5984
mp 41 5953 5985
intro 5986
+ 117 18
= 5988 1
+ 5602 5
= 5990 1
+ 5298 1
+ 17 117
+ 5993 1
+ 17 118
= 5994 5995
spec 1760 17 1761
spec 5996 1 5997
= 5990 13
spec 4795 5 4796
refl 19
law 6001
subst 5999 18 5298 6000 6002
subst 5991 5992 31 5998 6003
= 1 5990
+ 5602 1
+ 117 25
= 6006 6007
spec 1966 5 1967
spec 6008 1 6009
subst 6005 19 20 6010 6002
subst 5989 19 31 6004 6011
gen 6012
gen 6013
gen 6014
mp 35 5987 6015
intro 6016
+ 17 13
+ 140 17
= 1 6019
spec 1966 1 1967
spec 1759 5 6021
refl 26
law 6023
subst 6020 26 6018 6022 6024
= 5988 118
refl 20
law 6027
subst 6026 8 13 4730 6028
subst 5989 6018 26 6025 6029
subst 5991 20 26 6030 6010
gen 6031
gen 6032
gen 6033
mp 30 6017 6034
intro 6035
+ 18 189
+ 17 4701
= 6037 6038
imp 21 6039
all 6040
+ 8 0
+ 5 4474
= 6042 6043
ind 21
+ 18 0
= 6046 1
= 18 25
= 1 1823
refl 4474
law 6050
subst 6049 4474 1 4478 6051
refl 8
law 6053
subst 6048 1 4474 6052 6054
add0 8
law 6056
subst 6047 8 6043 6055 6057
mp 6044 6045 6058
+ 5602 6
= 6060 1
s 19
s 5990
= 6063 1
s 20
s 5988
= 6066 1
+ 17 9
+ 117 5672
= 6069 118
= 1 4715
subst 6071 4701 9 5722 4752
refl 6068
law 6073
subst 6070 9 4701 6072 6074
= 1 6069
addS 17 8
law 6077
subst 6076 6068 6065 6078 6074
subst 6067 6068 6038 6075 6079
= 6063 189
refl 6062
law 6082
subst 6081 19 20 724 6083
subst 6064 6065 6038 6080 6084
addS 18 1
law 6086
subst 6061 6062 6038 6085 6087
intro 6088
gen 6089
mp 6041 6059 6090
gen 6091
gen 6092
mp 24 6036 6093
intro 6094
+ 189 5
= 4701 6096
imp 14 6097
all 6098
= 4474 2
ind 14
+ 0 5
= 1 6102
refl 2
law 6104
subst 6103 2 1 5495 6105
subst 5473 1 2 6106 4478
mp 6100 6101 6107
= 5672 1
s 13
+ 6 17
= 1 6111
spec 11 1 724
spec 10 5 6113
refl 6096
law 6115
subst 6112 6096 6110 6114 6116
= 5672 189
refl 9
law 6119
subst 6118 8 13 724 6120
subst 6109 6110 6096 6117 6121
subst 4716 9 6096 6122 5722
intro 6123
gen 6124
mp 6099 6108 6125
gen 6126
mp 16 6095 6127
intro 6128
+ 6 189
s 4701
= 6130 6131
imp 10 6132
all 6133
+ 189 0
= 6135 4475
ind 10
+ 6 0
= 6138 1
subst 4654 1 4474 6052 4677
add0 189
law 6141
subst 6139 189 4475 6140 6142
mp 6136 6137 6143
+ 164 6
= 6145 1
s 7
s 4717
= 6148 1
s 9
s 5672
= 6151 189
refl 6150
law 6153
subst 6152 9 4701 6072 6154
= 6148 189
refl 6147
law 6157
subst 6156 7 9 724 6158
subst 6149 6150 6131 6155 6159
addS 6 1
law 6161
subst 6146 6147 6131 6160 6162
intro 6163
gen 6164
mp 6134 6144 6165
gen 6166
mp 12 6129 6167
intro 6168
+ 0 189
= 6170 189
imp 3 6171
all 6172
+ 0 0
= 6174 0
ind 3
add0 0
law 6177
mp 6175 6176 6178
+ 0 6
= 6180 1
s 2
s 6102
= 6183 189
refl 6182
law 6185
subst 6184 2 1 724 6186
addS 0 1
law 6188
subst 6181 6182 189 6187 6189
intro 6190
gen 6191
mp 6173 6179 6192
mp 4 6169 6193"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
