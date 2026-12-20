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
* 5 25
s 103
+ 104 3
= 105 54
imp 106 9
all 107
imp 108 9
+ 59 103
= 39 110
imp 111 9
all 112
imp 113 9
imp 114 9
imp 109 115
imp 116 9
imp 48 117
imp 29 118
all 119
all 120
s 32
+ 122 3
= 123 77
imp 124 9
all 125
imp 126 9
+ 82 32
= 13 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 127 133
imp 134 9
imp 135 9
imp 121 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
+ 13 3
= 148 5
imp 149 9
all 150
imp 151 9
imp 147 152
imp 102 153
all 154
all 155
all 156"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
* 159 5
s 403
+ 404 1
= 405 356
imp 406 89
all 407
imp 408 89
+ 361 403
= 127 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 409 415
imp 416 89
imp 280 417
imp 349 418
all 419
all 420
imp 421 387
imp 422 89
imp 423 89
imp 345 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 399
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 252 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 251 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 289 280
all 453
all 454
all 455
all 456
imp 280 89
all 458
imp 459 89
all 460
all 461
all 462
s 350
= 160 464
imp 465 89
all 466
imp 467 89
imp 468 418
all 469
all 470
s 211
* 472 5
s 473
= 374 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 471 488
imp 489 89
imp 490 89
imp 345 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n7
= 160 500
imp 501 89
all 502
imp 503 89
imp 504 418
all 505
all 506
* 214 5
s 508
= 374 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 112
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 345 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
* 159 1
= 5 535
imp 536 89
imp 534 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 499 542
all 543
all 544
= 212 509
imp 546 89
all 547
imp 548 89
+ 514 127
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 549 555
imp 556 89
imp 557 89
imp 507 558
imp 559 89
imp 560 89
imp 345 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 534 104
imp 569 570
all 571
all 572
all 573
* 5 500
s 575
+ 576 1
= 577 356
imp 578 89
all 579
imp 580 89
+ 361 575
= 127 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 581 587
imp 588 89
imp 280 589
imp 468 590
all 591
all 592
imp 593 488
imp 594 89
imp 595 89
imp 345 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
v n8
* 5 605
s 606
+ 607 1
= 608 356
imp 609 89
all 610
imp 611 89
+ 361 606
= 127 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
imp 280 620
imp 504 621
all 622
all 623
imp 624 523
imp 625 89
imp 626 89
imp 345 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
* 1 112
= 5 636
imp 637 89
imp 635 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 604 643
all 644
all 645
all 646
v n9
* 5 648
s 649
+ 650 1
= 651 356
imp 652 89
all 653
imp 654 89
+ 361 649
= 127 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 655 661
imp 662 89
imp 280 663
imp 504 664
all 665
all 666
imp 667 558
imp 668 89
imp 669 89
imp 345 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
v n10
+ 679 500
= 160 680
imp 681 89
all 682
imp 683 89
imp 684 418
all 685
all 686
+ 605 213
s 688
* 689 5
s 690
= 374 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 112
= 17 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
imp 704 89
imp 687 705
imp 706 89
imp 707 89
imp 345 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
+ 350 112
+ 717 1
= 718 213
imp 719 89
all 720
imp 721 89
= 8 146
imp 723 89
all 724
imp 725 89
imp 722 726
imp 716 727
imp 678 728
all 729
all 730
all 731
imp 534 732
all 733
all 734
all 735
imp 345 89
imp 421 737
imp 738 89
imp 739 89
imp 345 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
= 25 17
imp 749 89
all 750
imp 751 89
= 113 112
imp 753 89
all 754
imp 755 89
imp 121 121
imp 756 757
= 128 17
imp 759 89
all 760
imp 761 89
= 128 5
imp 763 89
all 764
imp 765 89
imp 108 766
imp 762 767
all 768
hyp
spec 125 5 770
spec 769 5 771
spec 758 1 772
= 5 5
= 17 1
imp 775 121
spec 110 5 770
spec 776 5 777
refl 5
law 779
mp 774 778 780
mp 752 773 781
+ 331 1
= 783 5
imp 784 89
all 785
imp 786 89
= 25 331
imp 788 89
all 789
imp 790 89
* 51 17
= 113 792
imp 793 89
all 794
imp 795 89
+ 792 1
= 797 5
imp 798 89
all 799
imp 800 89
imp 801 121
imp 796 802
spec 769 55 771
spec 803 1 804
+ 0 112
+ 806 1
= 807 112
imp 808 89
all 809
imp 810 89
+ 0 500
= 160 812
imp 813 89
all 814
imp 815 89
imp 816 418
all 817
all 818
+ 0 213
s 820
* 821 5
s 822
= 212 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 127
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 819 837
imp 838 89
imp 839 89
imp 345 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 504 590
all 849
all 850
imp 851 523
imp 852 89
imp 853 89
imp 345 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
= 160 605
imp 863 89
all 864
imp 865 89
imp 866 621
all 867
all 868
* 464 5
s 870
= 212 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 127
= 17 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 89
imp 869 885
imp 886 89
imp 887 89
imp 345 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
+ 0 605
= 160 897
imp 898 89
all 899
imp 900 89
imp 901 418
all 902
all 903
+ 0 350
s 905
* 906 5
s 907
= 374 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 112
= 17 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 921 89
imp 904 922
imp 923 89
imp 924 89
imp 345 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
+ 0 127
+ 934 1
= 935 127
imp 936 89
all 937
imp 938 89
= 8 792
imp 940 89
all 941
imp 942 89
imp 939 943
imp 933 944
imp 896 945
= 160 648
imp 947 89
all 948
imp 949 89
imp 950 664
all 951
all 952
s 500
* 954 5
s 955
= 212 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 127
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
imp 969 89
imp 953 970
imp 971 89
imp 972 89
imp 345 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
+ 0 648
= 160 982
imp 983 89
all 984
imp 985 89
imp 986 418
all 987
all 988
s 812
* 990 5
s 991
= 374 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 112
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 89
imp 989 1006
imp 1007 89
imp 1008 89
imp 345 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
+ 820 1
= 1018 213
imp 1019 89
all 1020
imp 1021 89
imp 1022 943
imp 1017 1023
imp 981 1024
all 1025
* 5 679
s 1027
+ 1028 1
= 1029 356
imp 1030 89
all 1031
imp 1032 89
+ 361 1027
= 127 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 280 1041
imp 504 1042
all 1043
all 1044
imp 1045 558
imp 1046 89
imp 1047 89
imp 345 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
= 374 823
imp 1057 89
all 1058
imp 1059 89
+ 828 112
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 819 1069
imp 1070 89
imp 1071 89
imp 345 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 807 350
imp 1081 89
all 1082
imp 1083 89
imp 1084 943
imp 1080 1085
imp 1056 1086
all 1087
all 1088
v n11
* 5 1090
s 1091
+ 1092 1
= 1093 356
imp 1094 89
all 1095
imp 1096 89
+ 361 1091
= 127 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 280 1105
imp 504 1106
all 1107
all 1108
imp 1109 558
imp 1110 89
imp 1111 89
imp 345 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
= 807 500
imp 1121 89
all 1122
imp 1123 89
imp 1124 726
imp 1080 1125
imp 1120 1126
all 1127
all 1128
all 1129
imp 432 1130
= 807 213
imp 1132 89
all 1133
imp 1134 89
imp 1135 726
imp 1080 1136
imp 678 1137
all 1138
all 1139
all 1140
imp 432 1141
all 1142
spec 735 0 770
spec 1143 17 1144
spec 1131 51 1145
mp 748 1146 770
spec 1089 17 1147
spec 1026 1 1148
spec 946 5 1149
mp 862 1150 770
= 160 213
imp 1152 89
all 1153
imp 1154 89
imp 1155 418
all 1156
all 1157
+ 214 1
* 234 5
s 1160
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 213
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 345 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
+ 0 17
= 1 806
spec 3 17 770
refl 1187
law 1190
subst 1188 1187 17 1189 1191
subst 1186 17 1187 1192 770
mp 848 1151 1193
= 1187 17
= 806 1
= 935 5
imp 1197 89
all 1198
imp 1199 89
imp 1196 1200
spec 110 1187 770
spec 1201 17 1202
mp 1195 1203 1189
mp 811 1194 1204
mp 791 805 1205
= 331 1
imp 1207 801
spec 110 55 770
spec 1208 1 1209
spec 56 1 770
mp 56 1210 1211
mp 787 1206 1212
mp 108 782 1213
intro 1214
intro 1215
gen 1216
gen 1217
gen 1218
intro 1219
= 51 338
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 336 1225
imp 1226 89
= 51 273
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 271 1232
imp 1233 89
= 51 410
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 409 1239
imp 1240 89
imp 1234 1241
imp 349 1242
all 1243
all 1244
imp 1227 89
imp 1245 1246
imp 1247 89
imp 1248 89
imp 1227 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
spec 746 51 770
* 51 51
s 1256
= 330 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 51
= 51 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
* 159 51
s 1271
= 7 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 5
= 51 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
* 354 51
s 1286
= 405 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 403
= 51 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
imp 1285 1300
imp 349 1301
all 1302
all 1303
imp 1270 89
imp 1304 1305
imp 1306 89
imp 1307 89
imp 1270 1308
imp 1309 89
spec 1252 51 770
+ 329 0
= 1312 1257
spec 1259 0 770
= 1312 1
+ 51 51
= 1 1257
= 1257 1
= 1 1316
= 1316 1
+ 51 0
s 1321
= 1322 176
add0 51
law 1324
refl 1322
law 1326
subst 1323 1321 51 1325 1327
addS 51 0
law 1329
subst 1320 1322 329 1328 1330
refl 1316
law 1332
subst 1319 1316 329 1331 1333
= 1257 176
spec 56 51 770
refl 1257
law 1337
subst 1335 1256 51 1336 1338
subst 1318 329 1316 1334 1339
subst 1317 1257 1316 1340 1338
+ 1316 0
add0 1316
law 1343
+ 1 0
= 1312 1345
refl 1312
law 1347
subst 1346 329 1316 1334 1348
subst 1315 1342 1316 1344 1349
subst 1315 1316 1257 1341 1350
mp 1313 1314 1351
intro 1352
mp 1261 770 1353
* 0 1257
+ 1355 51
= 51 1356
spec 1265 0 770
= 1 1356
= 1356 1
+ 0 51
spec 3 51 770
+ 1 51
= 1356 1363
= 1355 1
* 0 1316
spec 49 1316 770
= 1355 48
refl 1355
law 1369
subst 1368 1257 1316 1340 1370
subst 1365 1366 0 1367 1371
refl 1356
law 1373
subst 1364 1355 0 1372 1374
subst 1360 1361 51 1362 1375
subst 1359 1356 51 1376 1374
mp 1357 1358 1377
intro 1378
mp 1267 1354 1379
intro 1380
mp 1270 770 1381
= 160 17
imp 1383 89
all 1384
imp 1385 89
spec 172 5 770
= 2 17
imp 1388 89
all 1389
imp 1390 89
= 374 0
imp 1392 89
all 1393
imp 1394 89
= 374 5
imp 1396 89
all 1397
imp 1398 89
imp 97 1399
imp 1395 1400
= 212 17
imp 1402 89
all 1403
imp 1404 89
= 212 5
imp 1406 89
all 1407
imp 1408 89
imp 108 1409
imp 1405 1410
all 1411
spec 125 6 770
spec 1412 0 1413
spec 1401 5 1414
mp 349 1415 770
spec 97 5 770
mp 1391 1416 1417
mp 1386 1387 1418
intro 1419
dne 1420
intro 1421
intro 1422
gen 1423
gen 1424
mp 1304 770 1425
mp 1270 1426 1381
intro 1427
mp 1307 1382 1428
intro 1429
mp 1310 1311 1430
intro 1431
mp 1254 1255 1432
intro 1433
mp 748 1220 1434
intro 1435
= 160 954
imp 1437 89
all 1438
imp 1439 89
imp 1440 664
all 1441
all 1442
s 214
* 1444 5
s 1445
= 212 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 127
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 89
imp 1443 1460
imp 1461 89
imp 1462 89
imp 345 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
+ 679 954
= 160 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 418
all 1477
all 1478
+ 605 214
s 1480
* 1481 5
s 1482
= 374 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 112
= 17 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 89
imp 1479 1497
imp 1498 89
imp 1499 89
imp 345 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
+ 350 234
+ 1509 1
= 1510 213
imp 1511 89
all 1512
imp 1513 89
imp 1514 726
imp 1508 1515
imp 1471 1516
all 1517
all 1518
imp 731 1519
all 1520
imp 349 621
all 1522
all 1523
= 212 332
imp 1525 89
all 1526
imp 1527 89
+ 337 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 1524 1537
imp 1538 89
imp 1539 89
imp 345 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
+ 648 0
= 160 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 418
all 1554
all 1555
+ 500 0
s 1557
* 1558 5
s 1559
= 374 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 112
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
imp 1573 89
imp 1556 1574
imp 1575 89
imp 1576 89
imp 345 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
+ 213 0
+ 1586 1
= 1587 127
imp 1588 89
all 1589
imp 1590 89
* 112 17
= 8 1592
imp 1593 89
all 1594
imp 1595 89
imp 1591 1596
imp 1585 1597
imp 1548 1598
all 1599
all 1600
ind 731
= 1 69
spec 110 1 770
spec 109 69 1604
= 1 1592
= 1592 1
* 17 51
* 112 51
= 1609 1
imp 950 418
all 1611
all 1612
= 374 956
imp 1614 89
all 1615
imp 1616 89
+ 961 112
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 1613 1626
imp 1627 89
imp 1628 89
imp 345 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 1159 956
imp 1638 89
all 1639
imp 1640 89
+ 961 213
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1613 1650
imp 1651 89
imp 1652 89
imp 345 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
= 160 679
imp 1662 89
all 1663
imp 1664 89
imp 1665 418
all 1666
all 1667
+ 464 1
s 605
* 1670 5
s 1671
= 1669 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 350
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1668 1686
imp 1687 89
imp 1688 89
imp 345 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
= 374 1672
imp 1698 89
all 1699
imp 1700 89
+ 1677 112
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1709 89
imp 1668 1710
imp 1711 89
imp 1712 89
imp 345 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
= 112 1
imp 1721 1722
imp 1697 1723
= 160 1090
imp 1725 89
all 1726
imp 1727 89
imp 1728 418
all 1729
all 1730
s 648
* 1732 5
s 1733
= 212 1734
imp 1735 89
all 1736
imp 1737 89
* 1 1734
+ 1739 127
= 17 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1738 1745
imp 1746 89
imp 1747 89
imp 1731 1748
imp 1749 89
imp 1750 89
imp 345 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
= 374 1734
imp 1760 89
all 1761
imp 1762 89
+ 1739 112
= 17 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 1771 89
imp 1731 1772
imp 1773 89
imp 1774 89
imp 345 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 104
imp 1759 1784
all 1785
spec 573 127 770
spec 1786 17 1787
spec 1724 1 1788
mp 1661 1789 770
= 212 1161
imp 1791 89
all 1792
imp 1793 89
+ 1166 127
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1158 1803
imp 1804 89
imp 1805 89
imp 345 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
+ 127 0
add0 127
law 1816
subst 1814 1815 127 1817 770
mp 1637 1790 1818
spec 53 17 770
subst 1610 17 1 1819 1820
* 112 1
= 1592 1822
imp 349 664
all 1824
all 1825
imp 1826 387
imp 1827 89
imp 1828 89
imp 345 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 399
spec 401 112 770
spec 1838 5 1839
mp 1548 1840 770
refl 69
law 1842
subst 1823 5 51 1841 1843
subst 1607 1608 1 1821 1844
subst 1606 69 1 1845 1843
mp 1603 1605 1846
intro 1847
intro 1848
intro 1849
gen 1850
gen 1851
mp 1601 1602 1852
imp 866 1042
all 1854
all 1855
= 374 871
imp 1857 89
all 1858
imp 1859 89
+ 876 112
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1856 1869
imp 1870 89
imp 1871 89
imp 345 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
* 1 213
= 17 1881
imp 1882 89
imp 1880 1883
imp 1884 89
imp 1885 89
all 1886
= 160 1670
imp 1888 89
all 1889
imp 1890 89
imp 1891 1042
all 1892
all 1893
s 464
* 1895 5
s 1896
= 374 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 112
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 89
imp 1894 1911
imp 1912 89
imp 1913 89
imp 345 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 950 1106
all 1923
all 1924
imp 1925 1626
imp 1926 89
imp 1927 89
imp 345 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
* 1 350
= 5 1937
imp 1938 89
imp 1936 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1922 1944
imp 468 1106
all 1946
all 1947
imp 1948 488
imp 1949 89
imp 1950 89
imp 345 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
v n12
* 5 1960
s 1961
+ 1962 1
= 1963 356
imp 1964 89
all 1965
imp 1966 89
+ 361 1961
= 127 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 280 1975
imp 504 1976
all 1977
all 1978
imp 1979 523
imp 1980 89
imp 1981 89
imp 345 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 1 500
= 5 1991
imp 1992 89
imp 1990 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1959 1998
all 1999
spec 646 127 770
spec 2000 17 2001
spec 1945 5 2002
mp 1471 2003 770
* 213 112
= 25 2005
imp 2006 89
all 2007
imp 2008 89
+ 1960 648
= 160 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 418
all 2015
all 2016
s 680
* 2018 5
s 2019
= 374 2020
imp 2021 89
all 2022
imp 2023 89
* 1 2020
+ 2025 112
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2024 2031
imp 2032 89
imp 2033 89
imp 2017 2034
imp 2035 89
imp 2036 89
imp 345 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
+ 500 127
s 2046
* 2047 1
= 17 2048
imp 2049 89
imp 2045 2050
imp 2051 89
imp 2052 89
all 2053
+ 1090 605
s 2055
= 160 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 418
all 2061
all 2062
+ 648 350
s 2064
s 2065
* 2066 5
s 2067
= 212 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2063 2082
imp 2083 89
imp 2084 89
imp 345 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
s 2010
= 160 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 418
all 2099
all 2100
s 2018
* 2102 5
s 2103
= 374 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 112
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 89
imp 2101 2118
imp 2119 89
imp 2120 89
imp 345 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
v n13
+ 2130 679
= 160 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 418
all 2136
all 2137
* 2056 5
s 2139
= 374 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 112
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2138 2154
imp 2155 89
imp 2156 89
imp 345 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
* 689 1
= 5 2166
imp 2167 89
imp 2165 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2129 2173
spec 544 717 770
spec 2174 5 2175
s 717
+ 500 211
= 2178 1
+ 112 350
+ 51 2180
= 1 2047
= 2047 1
+ 2180 51
+ 127 500
+ 2185 51
= 2186 1
+ 51 350
+ 112 2188
+ 127 435
+ 51 128
= 2190 2191
+ 213 8
+ 213 1
+ 5 2194
= 2193 2195
all 2196
spec 34 112 770
spec 2197 51 2198
spec 2192 350 2199
+ 350 51
+ 112 2201
+ 500 51
+ 127 2203
= 2204 128
+ 500 1
+ 1 500
= 2206 2207
spec 15 350 770
spec 2208 51 2209
refl 2202
law 2211
subst 2205 2201 2188 2210 2212
+ 2185 1
+ 127 2206
= 2214 2215
+ 213 5
+ 2217 1
= 2218 2193
all 2219
spec 23 112 770
spec 2220 350 2221
spec 2216 51 2222
subst 2187 2202 2189 2213 2223
subst 2187 2189 2181 2200 2224
s 2180
= 1 2186
+ 2180 0
s 2228
+ 2185 0
s 2230
= 2231 176
add0 2180
law 2233
refl 2229
law 2235
subst 2232 2228 2180 2234 2236
addS 2180 0
law 2238
subst 2187 2229 2226 2237 2239
refl 2184
law 2241
subst 2227 2184 2226 2240 2242
= 2047 176
spec 2208 112 2209
refl 2177
law 2246
subst 2244 717 2180 2245 2247
subst 2183 2226 2184 2243 2248
subst 2183 2184 2181 2225 2249
subst 2182 2177 2181 2250 2247
+ 51 112
+ 350 2252
+ 51 127
+ 500 2254
= 2255 1
+ 51 717
+ 51 2046
= 2258 435
refl 2257
law 2260
subst 2259 717 2180 2245 2261
+ 500 435
+ 51 2206
= 2263 2264
+ 605 8
+ 605 1
+ 5 2267
= 2266 2268
all 2269
spec 34 350 770
spec 2270 51 2271
spec 2265 112 2272
subst 2256 2257 2181 2262 2273
= 2178 2206
= 211 1
+ 112 51
+ 1 127
= 128 2278
spec 15 112 770
spec 2279 51 2280
+ 127 51
= 1 2282
= 2282 1
+ 112 0
s 2285
s 1815
= 2287 176
add0 112
law 2289
refl 2286
law 2291
subst 2288 2285 112 2290 2292
addS 112 0
law 2294
subst 2284 2286 234 2293 2295
refl 2277
law 2297
subst 2283 2277 234 2296 2298
subst 2276 2277 2252 2281 2299
refl 1509
law 2301
subst 2275 234 2252 2300 2302
subst 2179 2253 2181 2274 2303
subst 2179 2181 2177 2251 2304
subst 1186 1509 2177 2305 770
mp 2093 2176 2306
* 350 127
= 113 2308
imp 2309 89
all 2310
imp 2311 89
* 5 689
+ 2313 1
= 2314 2308
imp 2315 89
all 2316
imp 2317 89
= 113 2313
imp 2319 89
all 2320
imp 2321 89
* 17 2065
= 128 2323
imp 2324 89
all 2325
imp 2326 89
+ 2323 1
= 2328 5
imp 2329 89
all 2330
imp 2331 89
imp 2332 766
imp 2327 2333
= 2194 17
imp 2335 89
all 2336
imp 2337 89
= 2194 5
imp 2339 89
all 2340
imp 2341 89
imp 108 2342
imp 2338 2343
all 2344
* 1 2047
spec 125 17 770
spec 2345 2346 2347
spec 2334 2005 2348
= 17 2346
imp 1722 766
spec 110 17 770
spec 2351 2346 2352
= 690 1
* 1 127
+ 2355 1991
+ 1 2356
= 1 2313
= 2313 1
+ 51 2185
* 1 2360
+ 213 605
+ 51 2362
* 5 2363
= 2364 1
* 1 2185
+ 52 2366
* 5 51
* 5 2362
+ 2368 2369
= 2370 1
+ 1 2366
+ 5 2369
= 2373 8
* 5 2194
* 5 213
+ 2376 59
= 2375 2377
spec 74 1 770
spec 73 127 2379
spec 2378 500 2380
refl 2372
law 2382
subst 2374 2366 2356 2381 2383
+ 1 2369
= 2370 2385
spec 53 1 770
refl 2367
law 2388
subst 2386 52 1 2387 2389
subst 2371 2372 2357 2384 2390
* 5 435
+ 2368 59
= 2392 2393
spec 73 51 2379
spec 2394 2185 2395
subst 2365 2367 2357 2391 2396
= 2313 59
= 689 1
+ 2362 51
= 2400 1
+ 51 500
+ 127 2402
+ 213 435
+ 51 2194
= 2404 2405
+ 350 8
+ 350 1
+ 5 2408
= 2407 2409
all 2410
spec 34 127 770
spec 2411 51 2412
spec 2406 500 2413
+ 605 51
+ 213 2415
= 2416 2194
+ 1 605
= 2267 2418
spec 15 500 770
spec 2419 51 2420
refl 2204
law 2422
subst 2417 2203 2402 2421 2423
+ 2362 1
+ 213 2267
= 2425 2426
+ 350 5
+ 2428 1
= 2429 2407
all 2430
spec 23 127 770
spec 2431 500 2432
spec 2427 51 2433
subst 2401 2204 2403 2424 2434
subst 2401 2403 2360 2414 2435
s 2185
= 1 2400
+ 2362 0
s 2439
= 2440 176
add0 2185
law 2442
refl 2231
law 2444
subst 2441 2230 2185 2443 2445
addS 2185 0
law 2447
subst 2401 2231 2437 2446 2448
refl 2186
law 2450
subst 2438 2186 2437 2449 2451
= 689 176
spec 2419 127 2420
refl 2047
law 2455
subst 2453 2046 2185 2454 2456
subst 2399 2437 2186 2452 2457
subst 2399 2186 2360 2436 2458
refl 2346
law 2460
subst 2398 2047 2360 2459 2461
subst 2359 2361 2357 2397 2462
subst 2358 2346 2357 2463 2461
* 2360 1
* 2363 5
= 2466 1
* 2185 1
+ 55 2468
* 2362 5
+ 331 2470
= 2471 1
+ 1 2468
+ 5 2470
= 2474 8
= 2470 1
* 127 1
* 500 1
+ 2477 2478
* 213 5
* 605 5
+ 2480 2481
= 2482 1
+ 2355 2478
+ 2376 2481
+ 2376 1
= 2485 2486
* 605 1
* 1 605
= 2488 2489
spec 66 500 770
spec 2490 1 2491
refl 2484
law 2493
subst 2487 2478 1991 2492 2494
+ 1 2481
= 2482 2496
* 213 1
= 2498 1881
spec 66 127 770
spec 2499 1 2500
refl 2479
law 2502
subst 2497 2477 2355 2501 2503
subst 2483 2484 2356 2495 2504
* 2362 1
+ 2498 2488
= 2506 2507
* 2428 1
* 350 1
+ 2510 59
= 2509 2511
all 2512
spec 80 127 770
spec 2513 500 2514
spec 2508 1 2515
subst 2476 2479 2356 2505 2516
refl 2473
law 2518
subst 2475 2468 2356 2517 2519
+ 1 2470
= 2471 2521
refl 2469
law 2523
subst 2522 55 1 1211 2524
subst 2472 2473 2357 2520 2525
* 2363 1
+ 55 2506
= 2527 2528
+ 51 5
* 2530 1
+ 55 59
= 2531 2532
all 2533
spec 80 51 770
spec 2534 2185 2535
spec 2529 1 2536
subst 2467 2469 2357 2526 2537
= 690 64
refl 2048
law 2540
subst 2539 2047 2360 2459 2541
subst 2354 2465 2357 2538 2542
subst 2354 2357 2346 2464 2543
subst 1722 2048 2346 2544 770
mp 2350 2353 2545
mp 2322 2349 2546
* 350 17
* 2548 500
+ 2549 1
= 2550 2308
imp 2551 89
all 2552
imp 2553 89
= 2314 2549
imp 2555 89
all 2556
imp 2557 89
* 500 112
* 2559 605
= 2328 2560
imp 2561 89
all 2562
imp 2563 89
+ 2560 1
= 2565 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 2332
imp 2564 2570
* 112 2018
+ 2572 1
= 2573 17
imp 2574 89
all 2575
imp 2576 89
= 2573 5
imp 2578 89
all 2579
imp 2580 89
imp 108 2581
imp 2577 2582
all 2583
* 2480 350
spec 125 2346 770
spec 2584 2585 2586
spec 2571 2005 2587
+ 689 1
= 2589 500
imp 2590 89
all 2591
imp 2592 89
= 8 2548
imp 2594 89
all 2595
imp 2596 89
= 25 2559
imp 2598 89
all 2599
imp 2600 89
+ 2065 1
= 2602 5
imp 2603 89
all 2604
imp 2605 89
* 2559 5
= 2328 2607
imp 2608 89
all 2609
imp 2610 89
imp 2606 2611
imp 2601 2612
* 605 127
= 113 2614
imp 2615 89
all 2616
imp 2617 89
+ 1592 1
* 2614 5
= 2619 2620
imp 2621 89
all 2622
imp 2623 89
imp 108 2624
imp 2618 2625
all 2626
spec 157 1 770
spec 156 2480 2628
spec 2627 2047 2629
spec 2613 350 2630
+ 688 1
= 2632 500
imp 2633 89
all 2634
imp 2635 89
imp 1925 970
imp 2637 89
imp 2638 89
imp 345 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1665 1976
all 2648
all 2649
= 1159 1672
imp 2651 89
all 2652
imp 2653 89
+ 1677 213
= 17 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 89
imp 2650 2663
imp 2664 89
imp 2665 89
imp 345 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
+ 2064 1
= 2675 605
imp 2676 89
all 2677
imp 2678 89
= 8 2559
imp 2680 89
all 2681
imp 2682 89
imp 2679 2683
imp 2165 2684
imp 2674 2685
* 5 2130
s 2687
+ 2688 1
= 2689 356
imp 2690 89
all 2691
imp 2692 89
+ 361 2687
= 127 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 280 2701
imp 1728 2702
all 2703
all 2704
imp 2705 1748
imp 2706 89
imp 2707 89
imp 345 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
v n14
+ 2717 1090
= 160 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 418
all 2723
all 2724
* 2094 5
s 2726
= 374 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 112
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2725 2741
imp 2742 89
imp 2743 89
imp 345 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
+ 680 1
= 2753 648
imp 2754 89
all 2755
imp 2756 89
* 605 17
= 8 2758
imp 2759 89
all 2760
imp 2761 89
imp 2757 2762
imp 2752 2763
imp 2716 2764
all 2765
spec 2766 5 770
spec 2686 1 2767
mp 2647 2768 770
mp 2045 2769 770
= 2632 689
imp 2771 89
all 2772
imp 2773 89
= 2675 2065
imp 2775 89
all 2776
imp 2777 89
= 2675 5
imp 2779 89
all 2780
imp 2781 89
imp 2606 2782
imp 2778 2783
= 2753 17
imp 2785 89
all 2786
imp 2787 89
= 2753 5
imp 2789 89
all 2790
imp 2791 89
imp 108 2792
imp 2788 2793
all 2794
spec 125 2046 770
spec 2795 2047 2796
spec 2784 350 2797
spec 102 2046 770
mp 2774 2798 2799
+ 1480 1
= 2801 500
imp 2802 89
all 2803
imp 2804 89
= 2589 1480
imp 2806 89
all 2807
imp 2808 89
+ 648 464
= 2602 2810
imp 2811 89
all 2812
imp 2813 89
+ 2810 1
= 2815 5
imp 2816 89
all 2817
imp 2818 89
imp 2819 2606
imp 2814 2820
+ 2018 1
= 2822 17
imp 2823 89
all 2824
imp 2825 89
= 2822 5
imp 2827 89
all 2828
imp 2829 89
imp 108 2830
imp 2826 2831
all 2832
spec 125 2047 770
spec 2833 2178 2834
spec 2821 350 2835
= 2047 2178
imp 2399 2606
spec 110 2047 770
spec 2838 2178 2839
= 1 1480
= 1480 1
+ 51 213
+ 605 2843
= 2844 1
+ 51 688
= 2846 435
refl 2258
law 2848
subst 2847 2046 2185 2454 2849
+ 605 435
+ 51 2267
= 2851 2852
+ 648 8
+ 648 1
+ 5 2855
= 2854 2856
all 2857
spec 34 500 770
spec 2858 51 2859
spec 2853 127 2860
subst 2845 2258 2360 2850 2861
= 1480 2267
= 214 1
+ 1 213
= 2194 2865
spec 15 127 770
spec 2866 51 2867
+ 213 51
= 1 2869
= 2869 1
s 1586
= 2872 176
refl 2287
law 2874
subst 2873 1815 127 1817 2875
addS 127 0
law 2877
subst 2871 2287 211 2876 2878
refl 2282
law 2880
subst 2870 2282 211 2879 2881
subst 2864 2282 2254 2868 2882
refl 2178
law 2884
subst 2863 211 2254 2883 2885
subst 2842 2255 2360 2862 2886
subst 2841 2178 2360 2887 2885
subst 2399 2360 2178 2888 2459
mp 2837 2840 2889
mp 2809 2836 2890
= 2206 500
imp 2892 89
all 2893
imp 2894 89
= 2815 605
imp 2896 89
all 2897
imp 2898 89
= 2267 5
imp 2900 89
all 2901
imp 2902 89
imp 2903 2819
imp 2899 2904
+ 1472 1
= 2906 17
imp 2907 89
all 2908
imp 2909 89
= 2906 5
imp 2911 89
all 2912
imp 2913 89
imp 108 2914
imp 2910 2915
all 2916
spec 125 2178 770
spec 2917 350 2918
spec 2905 350 2919
mp 2805 2920 770
= 350 350
= 500 1
imp 2923 2903
spec 110 350 770
spec 2924 350 2925
refl 350
law 2927
mp 2922 2926 2928
mp 2895 2921 2929
mp 2805 2891 2930
mp 2593 2800 2931
mp 2636 2770 2932
mp 2597 2631 2933
mp 2593 2934 2931
mp 2558 2588 2935
= 2585 2005
= 2549 1
imp 2938 2569
spec 110 2585 770
spec 2939 2005 2940
= 1 2308
= 2308 1
* 213 351
* 17 500
* 350 2945
= 2946 1
* 213 350
* 5 2948
= 1 2549
* 2376 350
* 17 350
* 2952 1
* 17 2510
= 2953 2954
* 148 1
* 112 59
= 2956 2957
all 2958
spec 86 5 770
spec 2959 213 2960
spec 2955 350 2961
= 2549 1991
= 2510 1937
spec 66 213 770
spec 2964 5 2965
refl 2585
law 2967
subst 2963 2480 2376 2966 2968
subst 2938 2951 2949 2962 2969
subst 2950 2585 2949 2970 2968
* 2548 1
* 350 70
= 2972 2973
* 500 5
* 2975 1
* 500 59
= 2976 2977
all 2978
spec 86 213 770
spec 2979 5 2980
spec 2974 350 2981
subst 2950 2585 2944 2982 2968
subst 2947 2585 2951 2969 2983
subst 2947 2951 2949 2962 2984
subst 2947 2949 2585 2971 2985
= 2308 2510
refl 2005
law 2988
subst 2987 112 351 770 2989
subst 2943 2944 2585 2986 2990
subst 2942 2005 2585 2991 2989
mp 2937 2941 2992
mp 2554 2936 2993
mp 2318 2547 2994
intro 2995
mp 2049 770 770
intro 2997
intro 2998
mp 2051 770 2999
intro 3000
dne 3001
mp 2049 2996 3002
intro 3003
mp 2045 770 770
intro 3005
intro 3006
mp 2051 770 3007
intro 3008
dne 3009
mp 2045 3004 3010
intro 3011
mp 2052 3012 770
mp 2312 770 3013
intro 3014
gen 3015
mp 2054 2307 3016
intro 3017
dne 3018
intro 3019
mp 1882 770 770
intro 3021
intro 3022
mp 1884 770 3023
intro 3024
dne 3025
mp 1882 3020 3026
intro 3027
mp 1880 770 770
intro 3029
intro 3030
mp 1884 770 3031
intro 3032
dne 3033
mp 1880 3028 3034
intro 3035
mp 1885 3036 770
mp 2009 770 3037
intro 3038
gen 3039
mp 1887 2004 3040
intro 3041
dne 3042
intro 3043
intro 3044
intro 3045
gen 3046
gen 3047
intro 3048
gen 3049
mp 1521 1853 3050
intro 3051
gen 3052
gen 3053
gen 3054
mp 736 1436 3055
intro 3056
imp 866 664
all 3058
all 3059
imp 3060 1869
imp 3061 89
imp 3062 89
imp 345 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
= 17 2355
imp 3072 89
imp 3071 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 950 1042
all 3079
all 3080
imp 3081 1626
imp 3082 89
imp 3083 89
imp 345 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 112 1881
imp 3093 89
imp 3092 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
* 214 17
s 3100
= 7 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 5
= 112 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3114 89
all 3115
= 213 273
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 271 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
all 3126
spec 462 5 770
spec 3127 1 3128
spec 460 112 3129
imp 1665 1106
all 3131
all 3132
imp 3133 1710
imp 3134 89
imp 3135 89
imp 345 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 127 1937
imp 3145 89
imp 3144 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
spec 3149 1 770
= 127 338
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 336 3157
imp 3158 89
= 350 273
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 271 3164
imp 3165 89
= 350 656
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 655 3171
imp 3172 89
imp 3166 3173
imp 866 3174
all 3175
all 3176
= 160 871
imp 3178 89
all 3179
imp 3180 89
+ 876 17
= 127 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 3177 3190
imp 3191 89
imp 3192 89
imp 3159 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
spec 3090 17 770
s 792
= 330 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 51
= 112 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
* 159 127
s 3214
= 7 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 5
= 213 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
* 354 127
s 3229
= 608 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 606
= 213 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
imp 3228 3243
imp 504 3244
all 3245
all 3246
imp 3247 3115
imp 3248 89
imp 3249 89
imp 3213 3250
imp 3251 89
spec 3196 5 770
mp 3213 770 770
= 374 1670
imp 3255 89
all 3256
imp 3257 89
* 234 213
s 3259
= 7 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 5
= 350 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
s 234
* 3274 213
s 3275
= 651 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 649
= 350 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3273 3289
imp 3258 3290
= 160 1732
imp 3292 89
all 3293
imp 3294 89
* 159 350
s 3296
= 7 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 5
= 500 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
* 354 350
s 3311
= 1029 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 1027
= 500 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3310 3325
imp 3295 3326
all 3327
spec 3328 5 770
spec 3291 1 3329
= 2206 954
imp 3331 89
all 3332
imp 3333 89
= 374 605
imp 3335 89
all 3336
imp 3337 89
imp 2903 1399
imp 3338 3339
spec 1412 350 1413
spec 3340 464 3341
mp 504 3342 770
spec 102 350 770
mp 3334 3343 3344
mp 1440 3330 3345
mp 3228 3346 770
intro 3347
intro 3348
gen 3349
gen 3350
mp 3247 770 3351
mp 3114 3352 770
intro 3353
mp 3249 3254 3354
intro 3355
mp 3252 3253 3356
intro 3357
mp 3198 3199 3358
intro 3359
mp 3092 770 3360
* 1444 17
s 3362
= 353 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 351
= 112 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 212 3363
imp 3377 89
all 3378
imp 3379 89
+ 3368 127
= 112 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
* 1895 112
s 3389
= 1159 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 213
= 127 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
= 7 3390
imp 3404 89
all 3405
imp 3406 89
+ 3395 5
= 127 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
= 127 1
imp 3415 3416
imp 3403 3417
s 954
* 3419 127
s 3420
= 160 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 17
= 213 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
= 7 3421
imp 3435 89
all 3436
imp 3437 89
+ 3426 5
= 213 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 104
imp 3434 3447
all 3448
= 160 3260
imp 3450 89
all 3451
imp 3452 89
+ 3265 17
= 350 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3273 104
imp 3461 3462
all 3463
all 3464
= 500 302
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 300 3470
imp 3471 89
= 500 314
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 313 3477
imp 3478 89
imp 3479 104
imp 3472 3480
all 3481
all 3482
all 3483
spec 327 17 770
spec 3484 5 3485
spec 3465 211 3486
spec 3449 112 3487
spec 3418 1881 3488
mp 3388 3489 770
= 1159 214
imp 3491 89
all 3492
imp 3493 89
= 1669 464
imp 3495 89
all 3496
imp 3497 89
* 464 112
s 3499
= 7 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 5
= 127 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
= 577 3390
imp 3514 89
all 3515
imp 3516 89
+ 3395 575
= 127 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3513 3525
imp 3498 3526
imp 1440 3244
all 3528
spec 3529 127 770
spec 3527 1 3530
spec 92 211 770
mp 3494 3531 3532
mp 3114 3533 770
mp 3376 3490 3534
mp 3093 3361 3535
intro 3536
mp 3096 3152 3537
intro 3538
mp 3151 770 3539
intro 3540
gen 3541
mp 3116 3130 3542
intro 3543
dne 3544
intro 3545
mp 487 770 770
intro 3547
intro 3548
mp 594 770 3549
intro 3550
dne 3551
mp 487 3546 3552
intro 3553
mp 593 770 770
intro 3555
intro 3556
mp 594 770 3557
intro 3558
dne 3559
mp 593 3554 3560
intro 3561
mp 595 770 770
intro 3563
intro 3564
mp 597 770 3565
intro 3566
dne 3567
mp 595 3562 3568
intro 3569
mp 345 770 770
intro 3571
intro 3572
mp 597 770 3573
intro 3574
dne 3575
mp 345 3570 3576
intro 3577
mp 598 3578 770
mp 3099 770 3579
intro 3580
gen 3581
mp 600 770 3582
intro 3583
dne 3584
mp 3078 770 3585
intro 3586
gen 3587
mp 603 770 3588
intro 3589
dne 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 647 3057 3595
intro 3596
imp 1440 418
all 3598
all 3599
imp 3600 1460
imp 3601 89
imp 3602 89
imp 345 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
= 374 1446
imp 3612 89
all 3613
imp 3614 89
+ 1451 112
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3600 3624
imp 3625 89
imp 3626 89
imp 345 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 104
imp 3611 3636
all 3637
all 3638
imp 573 3639
all 3640
imp 421 1537
imp 3642 89
imp 3643 89
imp 345 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 432 104
imp 3652 3653
all 3654
all 3655
ind 573
= 1 5
spec 433 1 770
mp 432 3659 770
refl 1
law 3661
subst 3658 1 51 3660 3662
spec 433 5 770
mp 3652 3664 770
subst 775 51 1 3663 3665
intro 3666
intro 3667
gen 3668
gen 3669
mp 3656 3657 3670
imp 866 418
all 3672
all 3673
imp 3674 1869
imp 3675 89
imp 3676 89
imp 345 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 17 239
imp 3686 89
imp 3685 3687
imp 3688 89
imp 3689 89
all 3690
imp 1891 418
all 3692
all 3693
imp 3694 1911
imp 3695 89
imp 3696 89
imp 345 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 5 222
imp 3706 89
imp 1637 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3705 3712
spec 544 17 770
spec 3713 5 3714
mp 3611 3715 770
= 17 222
imp 3717 89
imp 1637 3718
imp 3719 89
imp 3720 89
all 3721
= 212 1897
imp 3723 89
all 3724
imp 3725 89
+ 1902 127
= 17 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 3734 89
imp 3694 3735
imp 3736 89
imp 3737 89
imp 345 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3295 418
all 3747
all 3748
* 3419 5
s 3750
= 374 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 112
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 89
imp 3749 3765
imp 3766 89
imp 3767 89
imp 345 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
* 214 1
= 5 3777
imp 3778 89
imp 1721 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3776 3784
spec 544 112 770
spec 3785 5 3786
mp 3746 3787 770
= 112 17
= 3100 1
= 1 112
mp 3717 770 770
intro 3792
intro 3793
mp 3719 770 3794
intro 3795
dne 3796
refl 17
law 3798
subst 3791 17 222 3797 3799
= 3100 3777
imp 1613 970
imp 3802 89
imp 3803 89
imp 345 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1668 2663
imp 3813 89
imp 3814 89
imp 345 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 1721 775
imp 3823 3824
spec 1786 5 770
spec 3825 1 3826
= 112 219
imp 3828 89
imp 3812 3829
mp 3812 770 770
intro 3831
intro 3832
mp 3830 770 3833
intro 3834
dne 3835
mp 3812 3827 3836
mp 1637 770 770
intro 3838
intro 3839
mp 3719 770 3840
intro 3841
dne 3842
mp 1637 3837 3843
refl 219
law 3845
subst 3801 5 1 3844 3846
subst 3790 222 17 3800 3847
mp 3828 770 770
intro 3849
intro 3850
mp 3830 770 3851
intro 3852
dne 3853
subst 3416 219 17 3848 3854
mp 3789 770 3855
intro 3856
gen 3857
mp 3722 3788 3858
intro 3859
dne 3860
mp 37 770 3861
intro 3862
gen 3863
mp 3691 3716 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
intro 3871
gen 3872
mp 3641 3671 3873
mp 574 3597 3874
intro 3875
imp 3691 89
= 112 222
imp 3878 89
imp 1637 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
= 127 3777
imp 3885 89
imp 1721 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
spec 3889 1 770
= 350 410
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 409 3897
imp 3898 89
imp 3166 3899
imp 866 3900
all 3901
all 3902
imp 3903 3190
imp 3904 89
imp 3905 89
imp 3159 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
spec 1635 17 770
= 405 3230
imp 3913 89
all 3914
imp 3915 89
+ 3235 403
= 213 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 3228 3924
imp 504 3925
all 3926
all 3927
imp 3928 3115
imp 3929 89
imp 3930 89
imp 3213 3931
imp 3932 89
spec 3909 5 770
+ 1161 1
= 3935 3276
imp 3936 89
all 3937
imp 3938 89
+ 3281 1160
= 350 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3939 3945
imp 3946 89
imp 3273 3947
imp 3258 3948
= 405 3312
imp 3950 89
all 3951
imp 3952 89
+ 3317 403
= 500 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3310 3961
imp 3295 3962
all 3963
spec 3964 5 770
spec 3949 1 3965
mp 1440 3966 3345
mp 3228 3967 770
intro 3968
intro 3969
gen 3970
gen 3971
mp 3928 770 3972
mp 3114 3973 770
intro 3974
mp 3930 3254 3975
intro 3976
mp 3933 3934 3977
intro 3978
mp 3911 3912 3979
intro 3980
mp 1637 770 3981
+ 509 1
= 3983 3363
imp 3984 89
all 3985
imp 3986 89
+ 3368 508
= 112 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
spec 3418 222 3488
mp 3388 3996 770
+ 871 1
= 3998 3390
imp 3999 89
all 4000
imp 4001 89
+ 3395 870
= 127 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 3513 4010
imp 3498 4011
imp 1440 3925
all 4013
spec 4014 127 770
spec 4012 1 4015
mp 3494 4016 3532
mp 3114 4017 770
mp 3995 3997 4018
mp 3878 3982 4019
intro 4020
mp 3881 3892 4021
intro 4022
mp 3891 770 4023
intro 4024
gen 4025
mp 3116 3130 4026
intro 4027
dne 4028
intro 4029
mp 489 770 3549
intro 4031
dne 4032
mp 487 4030 4033
intro 4034
mp 471 770 770
intro 4036
intro 4037
mp 489 770 4038
intro 4039
dne 4040
mp 471 4035 4041
intro 4042
mp 490 770 770
intro 4044
intro 4045
mp 492 770 4046
intro 4047
dne 4048
mp 490 4043 4049
intro 4050
mp 492 770 3573
intro 4052
dne 4053
mp 345 4051 4054
intro 4055
mp 493 4056 770
mp 3884 770 4057
intro 4058
gen 4059
mp 495 770 4060
intro 4061
dne 4062
mp 3877 770 4063
intro 4064
gen 4065
mp 498 770 4066
intro 4067
dne 4068
intro 4069
gen 4070
gen 4071
mp 545 3876 4072
intro 4073
imp 289 89
all 4075
* 296 1
+ 4077 5
= 4078 17
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 313 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
* 176 5
spec 451 4089 770
spec 4088 17 4090
imp 321 89
all 4092
imp 4093 89
spec 4092 1 770
= 4078 213
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 313 4100
imp 4101 89
imp 4102 321
* 159 213
s 4104
= 7 4105
imp 4106 89
all 4107
imp 4108 89
* 4105 1
+ 4110 5
= 4111 350
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
* 1 4105
+ 4119 5
= 350 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4109 4125
imp 4126 89
imp 4118 4127
all 4128
= 282 500
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 271 4134
imp 4135 89
= 500 273
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 271 4141
imp 4142 89
imp 4136 4143
all 4144
all 4145
spec 456 112 770
spec 4146 17 4147
spec 4129 5 4148
spec 4103 1 4149
mp 289 4150 770
mp 280 4095 4151
intro 4152
mp 4094 770 4153
intro 4154
gen 4155
mp 4076 4091 4156
intro 4157
dne 4158
gen 4159
gen 4160
gen 4161
mp 463 4074 4162
intro 4163
mp 271 770 770
intro 4165
intro 4166
mp 288 770 4167
intro 4168
dne 4169
mp 271 770 4170
mp 286 770 770
intro 4172
intro 4173
mp 288 770 4174
intro 4175
dne 4176
spec 304 1 770
= 213 1
* 296 5
+ 4180 17
= 4181 42
= 4077 301
spec 66 267 770
spec 4183 1 4184
refl 282
law 4186
subst 4182 281 272 4185 4187
= 1 4181
subst 4189 282 127 770 4187
subst 4179 282 273 4188 4190
mp 274 4178 4191
intro 4192
mp 306 770 4193
intro 4194
gen 4195
mp 285 4177 4196
intro 4197
dne 4198
mp 277 4171 4199
intro 4200
intro 4201
gen 4202
gen 4203
gen 4204
gen 4205
mp 457 4164 4206
intro 4207
= 252 159
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 251 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 450 4218
all 4219
= 7 159
imp 4221 89
all 4222
imp 4223 89
+ 535 5
= 4225 0
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
ind 450
+ 58 0
= 4237 0
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 439 4242
imp 4243 89
spec 4233 0 770
spec 439 1 770
mp 439 770 4246
* 176 0
+ 4248 0
= 4249 0
spec 4239 0 770
* 6 0
+ 4252 0
= 4253 1
mul0 176
law 4255
add0 4248
law 4257
subst 4254 4248 0 4256 4258
mp 4250 4251 4259
intro 4260
mp 4241 4247 4261
intro 4262
mp 4244 4245 4263
intro 4264
mp 4235 4236 4265
= 7 211
imp 4267 89
all 4268
imp 4269 89
+ 222 5
= 4271 234
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
mp 444 770 770
intro 4282
intro 4283
mp 446 770 4284
intro 4285
dne 4286
= 7 214
imp 4288 89
all 4289
imp 4290 89
+ 3777 5
= 4292 211
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 6 234
imp 4303 89
+ 354 1
= 4305 211
imp 4306 89
all 4307
imp 4308 89
+ 222 159
= 4310 234
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
spec 4300 6 770
= 160 211
imp 4319 89
all 4320
imp 4321 89
= 159 1
imp 4323 89
+ 3274 1
= 4325 5
imp 4326 89
all 4327
imp 4328 89
imp 4324 4329
imp 1399 4330
spec 198 6 770
spec 4331 234 4332
mp 4322 4333 770
mp 4304 4334 770
mp 4309 770 4335
+ 239 6
= 4337 159
spec 4312 1 770
+ 219 159
= 4340 1
s 252
+ 219 17
s 4343
= 4344 176
refl 4342
law 4346
subst 4345 252 17 770 4347
addS 239 5
law 4349
subst 4341 4342 159 4348 4350
mp 4338 4339 4351
intro 4352
mp 4314 4336 4353
intro 4354
mp 4317 4318 4355
intro 4356
mp 4302 770 4357
intro 4358
= 435 211
imp 4360 89
all 4361
imp 4362 89
+ 222 0
= 4364 234
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
spec 4300 0 770
spec 439 112 770
mp 4363 770 4373
* 234 176
+ 4375 0
= 4376 159
spec 4366 176 770
* 211 6
+ 4379 0
= 4380 1
+ 239 234
+ 219 211
= 4383 1
+ 64 1
+ 64 159
= 4385 4386
= 1 211
= 1 159
refl 6
law 4390
subst 4389 6 234 770 4391
refl 234
law 4393
subst 4388 234 6 4392 4394
+ 58 6
refl 4396
law 4397
subst 4387 6 234 4395 4398
subst 4384 4337 159 4351 4399
mulS 234 1
law 4401
add0 4375
law 4403
subst 4381 4375 4382 4402 4404
subst 4381 4382 159 4400 4405
mp 4377 4378 4406
intro 4407
mp 4368 4374 4408
intro 4409
mp 4371 4372 4410
intro 4411
mp 4302 770 4412
intro 4413
mp 4304 4359 4414
intro 4415
dne 4416
mp 4302 770 4417
intro 4418
gen 4419
mp 443 4287 4420
intro 4421
dne 4422
intro 4423
mp 251 770 770
intro 4425
intro 4426
mp 446 770 4427
intro 4428
dne 4429
mp 251 4424 4430
mp 4281 770 4431
intro 4432
gen 4433
mp 449 770 4434
intro 4435
dne 4436
intro 4437
gen 4438
mp 4220 4266 4439
gen 4440
mp 452 4208 4441
intro 4442
imp 97 439
spec 166 0 770
spec 4444 1 4445
spec 97 1 770
mp 97 4446 4447
gen 4448
mp 440 4443 4449
intro 4450
= 5 51
= 17 51
= 212 3200
imp 4454 89
all 4455
imp 4456 89
+ 3205 127
= 112 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
= 7 3200
imp 4466 89
all 4467
imp 4468 89
+ 3205 5
= 112 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 1722
imp 4465 4478
* 51 112
s 4480
= 160 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 17
= 127 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 4481
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 127 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 104
imp 4494 4507
all 4508
= 350 302
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 300 4514
imp 4515 89
= 350 314
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 313 4521
imp 4522 89
imp 4523 104
imp 4516 4524
all 4525
all 4526
all 4527
spec 327 5 770
spec 4528 1 4529
spec 325 0 4530
spec 4509 17 4531
spec 4479 51 4532
mp 386 4533 770
mp 345 4534 770
intro 4535
mp 386 770 770
intro 4537
intro 4538
mp 422 770 4539
intro 4540
dne 4541
mp 386 4536 4542
intro 4543
mp 421 770 770
intro 4545
intro 4546
mp 422 770 4547
intro 4548
dne 4549
mp 421 4544 4550
intro 4551
mp 423 770 770
intro 4553
intro 4554
mp 425 770 4555
intro 4556
dne 4557
mp 423 4552 4558
intro 4559
mp 425 770 3573
intro 4561
dne 4562
mp 345 4560 4563
intro 4564
mp 426 4565 770
mp 4453 770 4566
intro 4567
gen 4568
mp 428 770 4569
intro 4570
dne 4571
mp 4452 770 4572
intro 4573
gen 4574
mp 431 770 4575
intro 4576
dne 4577
intro 4578
gen 4579
mp 434 4451 4580
intro 4581
mp 388 770 4539
intro 4583
dne 4584
mp 386 4536 4585
intro 4586
mp 373 770 770
intro 4588
intro 4589
mp 388 770 4590
intro 4591
dne 4592
mp 373 4587 4593
intro 4594
mp 389 770 770
intro 4596
intro 4597
mp 391 770 4598
intro 4599
dne 4600
mp 389 4595 4601
intro 4602
mp 391 770 3573
intro 4604
dne 4605
mp 345 4603 4606
intro 4607
mp 392 4608 770
mp 4453 770 4609
intro 4610
gen 4611
mp 394 770 4612
intro 4613
dne 4614
mp 4452 770 4615
intro 4616
gen 4617
mp 397 770 4618
intro 4619
dne 4620
intro 4621
gen 4622
gen 4623
mp 402 4582 4624
intro 4625
+ 4077 17
= 4627 213
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 300 4632
imp 4633 89
* 211 213
s 4635
= 374 4636
imp 4637 89
all 4638
imp 4639 89
* 4636 1
+ 4641 112
= 4642 350
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
= 7 4636
imp 4650 89
all 4651
imp 4652 89
+ 4641 5
= 4654 350
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 775
imp 4649 4662
* 214 350
s 4664
= 160 4665
imp 4666 89
all 4667
imp 4668 89
* 4665 1
+ 4670 17
= 4671 500
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
= 7 4665
imp 4679 89
all 4680
imp 4681 89
+ 4670 5
= 4683 500
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4690 104
imp 4678 4691
all 4692
= 240 605
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 238 4698
imp 4699 89
= 252 605
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 251 4705
imp 4706 89
imp 4707 104
imp 4700 4708
all 4709
all 4710
spec 264 127 770
spec 4711 266 4712
spec 4693 5 4713
spec 4663 1 4714
* 1 4636
+ 4716 5
= 350 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4653 4722
imp 4723 89
imp 4724 4661
* 3297 1
+ 4726 5
= 4727 500
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 3301 4732
imp 4733 89
imp 3310 4734
all 4735
= 605 273
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 271 4741
imp 4742 89
= 282 605
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 271 4748
imp 4749 89
imp 4743 4750
all 4751
all 4752
spec 293 127 770
spec 4753 112 4754
spec 4736 17 4755
spec 4725 5 4756
mp 309 4757 770
mp 4634 4715 4758
spec 4725 1 4756
mp 321 4760 770
mp 4102 4759 4761
intro 4762
intro 4763
gen 4764
gen 4765
gen 4766
gen 4767
gen 4768
mp 328 4626 4769
intro 4770
mp 279 770 4167
intro 4772
dne 4773
mp 271 770 4774
mp 277 770 770
intro 4776
intro 4777
mp 279 770 4778
intro 4779
dne 4780
spec 4629 1 770
= 4181 1
= 1 213
refl 127
law 4785
subst 4784 127 273 770 4786
subst 4783 273 127 4787 4188
mp 283 4782 4788
intro 4789
mp 4631 770 4790
intro 4791
gen 4792
mp 276 4781 4793
intro 4794
dne 4795
mp 286 4775 4796
intro 4797
intro 4798
gen 4799
gen 4800
gen 4801
gen 4802
mp 294 4771 4803
intro 4804
imp 224 89
all 4806
= 220 4343
+ 1 112
= 2278 4809
= 127 112
imp 4810 4811
= 2865 13
= 213 5
imp 4813 4814
all 4815
spec 46 112 770
spec 4816 17 4817
spec 4812 219 4818
+ 3100 127
= 4820 1
= 350 1
+ 3777 112
+ 3100 112
= 4823 4824
= 1 17
= 8 112
imp 4827 89
all 4828
imp 4829 89
imp 4830 775
imp 121 4831
spec 202 5 770
spec 4832 1 4833
= 374 214
imp 4835 89
all 4836
imp 4837 89
= 212 464
imp 4839 89
all 4840
imp 4841 89
+ 508 112
= 4843 350
+ 3777 127
= 4845 350
imp 4846 187
imp 4844 4847
imp 4842 4848
= 1159 954
imp 4850 89
all 4851
imp 4852 89
+ 870 127
= 4854 500
* 464 1
+ 4856 213
= 4857 500
imp 4858 187
imp 4855 4859
imp 4853 4860
all 4861
= 1669 1670
imp 4863 89
all 4864
imp 4865 89
+ 955 213
= 4867 605
* 954 1
+ 4869 17
= 4870 605
imp 4871 187
imp 4868 4872
imp 4866 4873
all 4874
all 4875
= 212 1732
imp 4877 89
all 4878
imp 4879 89
+ 1671 112
= 4881 648
* 1670 1
+ 4883 17
= 4884 648
imp 4885 187
imp 4882 4886
imp 4880 4887
all 4888
all 4889
all 4890
= 220 679
= 223 679
imp 4893 187
imp 4892 4894
imp 218 4895
all 4896
all 4897
all 4898
all 4899
spec 232 213 770
spec 4900 127 4901
spec 4891 17 4902
spec 4876 112 4903
spec 4862 1 4904
spec 4849 5 4905
mp 4838 4906 770
mp 224 4907 770
mp 221 4908 770
mp 108 4834 4909
= 1159 464
imp 4911 89
all 4912
imp 4913 89
= 4820 350
= 4823 350
imp 4916 4830
imp 4915 4917
imp 4914 4918
= 1669 954
imp 4920 89
all 4921
imp 4922 89
+ 870 213
= 4924 500
+ 4856 127
= 4926 500
imp 4927 187
imp 4925 4928
imp 4923 4929
all 4930
+ 954 1
= 4932 1670
imp 4933 89
all 4934
imp 4935 89
+ 955 350
= 4937 605
imp 4938 4872
imp 4936 4939
all 4940
all 4941
spec 4891 112 4902
spec 4942 17 4943
spec 4931 5 4944
spec 4919 1 4945
mp 218 4946 770
mp 221 4947 770
mp 224 4948 770
mp 187 4910 4949
subst 4826 5 1 4950 780
subst 3658 1 5 4951 3662
refl 4343
law 4953
subst 4825 5 1 4952 4954
= 1 4843
refl 223
law 4957
subst 4956 223 213 770 4958
subst 4822 223 4343 4955 4959
subst 4821 213 4343 4960 770
mp 4808 4819 4961
mp 3789 770 4962
intro 4963
gen 4964
mp 4807 770 4965
intro 4966
dne 4967
mp 37 770 4968
intro 4969
gen 4970
mp 243 770 4971
intro 4972
dne 4973
intro 4974
mp 256 770 770
intro 4976
intro 4977
mp 258 770 4978
intro 4979
dne 4980
mp 256 4975 4981
intro 4982
mp 258 770 4427
intro 4984
dne 4985
mp 251 4983 4986
intro 4987
mp 259 4988 770
intro 4989
mp 244 770 770
intro 4991
intro 4992
mp 246 770 4993
intro 4994
dne 4995
mp 244 4990 4996
intro 4997
mp 238 770 770
intro 4999
intro 5000
mp 246 770 5001
intro 5002
dne 5003
mp 238 4998 5004
intro 5005
mp 247 5006 770
intro 5007
intro 5008
gen 5009
gen 5010
gen 5011
gen 5012
mp 265 4805 5013
intro 5014
s 4820
+ 5016 1
= 5017 4820
imp 5018 89
all 5019
imp 5020 89
spec 172 220 770
+ 4843 1
= 5023 4820
imp 5024 89
all 5025
imp 5026 89
= 5017 4843
imp 5028 89
all 5029
imp 5030 89
+ 3499 213
s 5032
+ 5033 1
* 464 17
+ 5035 127
= 5034 5036
imp 5037 89
all 5038
imp 5039 89
+ 5036 1
= 5041 5
imp 5042 89
all 5043
imp 5044 89
= 5034 5
imp 5046 89
all 5047
imp 5048 89
imp 5045 5049
imp 5040 5050
* 954 127
+ 5052 350
s 5053
+ 5054 1
= 5055 17
imp 5056 89
all 5057
imp 5058 89
= 5055 5
imp 5060 89
all 5061
imp 5062 89
imp 108 5063
imp 5059 5064
all 5065
s 220
spec 125 5067 770
spec 5066 223 5068
spec 5051 220 5069
+ 3100 214
+ 5071 1
= 5072 4843
imp 5073 89
all 5074
imp 5075 89
= 5017 5071
imp 5077 89
all 5078
imp 5079 89
+ 3499 464
= 5034 5081
imp 5082 89
all 5083
imp 5084 89
+ 5081 1
= 5086 5
imp 5087 89
all 5088
imp 5089 89
imp 5090 5049
imp 5085 5091
spec 5066 4383 5068
spec 5092 223 5093
+ 3100 211
+ 5095 1
= 5096 5071
imp 5097 89
all 5098
imp 5099 89
= 5017 5095
imp 5101 89
all 5102
imp 5103 89
+ 3499 214
= 5034 5105
imp 5106 89
all 5107
imp 5108 89
+ 5105 1
= 5110 5
imp 5111 89
all 5112
imp 5113 89
imp 5114 5049
imp 5109 5115
+ 219 234
spec 5066 5117 5068
spec 5116 4383 5118
= 5067 5117
= 5016 1
imp 5121 5049
spec 110 5067 770
spec 5122 5117 5123
= 1 5095
addS 219 112
law 5126
refl 5117
law 5128
subst 5125 5117 5067 5127 5129
mp 5120 5124 5130
mp 5104 5119 5131
+ 3100 1
= 5133 3100
imp 5134 89
all 5135
imp 5136 89
+ 3499 1
= 5138 3499
imp 5139 89
all 5140
imp 5141 89
= 1159 5
imp 5143 89
all 5144
imp 5145 89
+ 3499 5
= 5110 5147
imp 5148 89
all 5149
imp 5150 89
imp 5146 5151
imp 5142 5152
+ 5052 1
= 5154 5052
imp 5155 89
all 5156
imp 5157 89
+ 5052 17
+ 5159 1
+ 5052 5
= 5160 5161
imp 5162 89
all 5163
imp 5164 89
imp 108 5165
imp 5158 5166
all 5167
* 1670 213
+ 5169 1
= 5170 112
imp 5171 89
all 5172
imp 5173 89
+ 5169 17
+ 5175 1
= 5176 135
imp 5177 89
all 5178
imp 5179 89
imp 108 5180
imp 5174 5181
all 5182
all 5183
spec 144 219 770
spec 5184 219 5185
spec 5168 234 5186
spec 5153 211 5187
spec 92 219 770
mp 5137 5188 5189
mp 218 5190 770
mp 5100 5132 5191
mp 5080 5094 5192
+ 508 1
= 5194 4843
imp 5195 89
all 5196
imp 5197 89
= 5072 508
imp 5199 89
all 5200
imp 5201 89
= 5086 5035
imp 5203 89
all 5204
imp 5205 89
+ 5035 1
= 5207 5
imp 5208 89
all 5209
imp 5210 89
imp 5211 5090
imp 5206 5212
+ 5052 954
+ 5214 1
= 5215 17
imp 5216 89
all 5217
imp 5218 89
= 5215 5
imp 5220 89
all 5221
imp 5222 89
imp 108 5223
imp 5219 5224
all 5225
spec 125 4383 770
spec 5226 222 5227
spec 5213 223 5228
* 214 159
+ 5230 1
= 5231 508
imp 5232 89
all 5233
imp 5234 89
= 5072 5230
imp 5236 89
all 5237
imp 5238 89
* 464 234
= 5086 5240
imp 5241 89
all 5242
imp 5243 89
+ 5240 1
= 5245 5
imp 5246 89
all 5247
imp 5248 89
imp 5249 5090
imp 5244 5250
spec 5226 4379 5227
spec 5251 222 5252
= 4383 4379
= 5071 1
imp 5255 5090
spec 110 4383 770
spec 5256 4379 5257
= 1 5230
mulS 211 5
law 5260
refl 4379
law 5262
subst 5259 4379 4383 5261 5263
mp 5254 5258 5264
mp 5239 5253 5265
= 5245 870
imp 5267 89
all 5268
imp 5269 89
imp 1399 5270
imp 3498 5271
= 4932 954
imp 5273 89
all 5274
imp 5275 89
* 954 17
+ 5277 1
= 5278 955
imp 5279 89
all 5280
imp 5281 89
imp 108 5282
imp 5276 5283
all 5284
+ 1670 1
= 5286 112
imp 5287 89
all 5288
imp 5289 89
* 1670 17
+ 5291 1
= 5292 148
imp 5293 89
all 5294
imp 5295 89
imp 108 5296
imp 5290 5297
all 5298
all 5299
spec 157 211 770
spec 5300 211 5301
spec 5285 6 5302
spec 5272 1 5303
mp 3494 5304 3532
mp 195 5305 770
mp 5235 5266 5306
mp 5202 5229 5307
= 223 223
spec 5196 17 770
mp 5309 5310 4958
intro 5311
mp 5198 5308 5312
mp 5076 5193 5313
mp 5031 5070 5314
= 223 220
= 4843 1
imp 5317 5045
spec 110 223 770
spec 5318 220 5319
= 1 4820
refl 220
law 5322
subst 5321 220 213 770 5323
subst 5317 213 220 5324 770
mp 5316 5320 5325
mp 5027 5315 5326
mp 5021 5022 5327
intro 5328
imp 187 89
spec 209 1 770
spec 208 5 5331
mp 5330 5332 770
mp 195 5329 5333
intro 5334
dne 5335
intro 5336
intro 5337
intro 5338
gen 5339
gen 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 233 5015 5345
intro 5346
imp 3658 89
spec 198 1 770
spec 197 5 5349
imp 121 89
imp 5351 4830
spec 189 5 770
spec 5352 1 5353
mp 183 5354 770
mp 187 5350 5355
spec 776 1 777
subst 3658 1 5 770 3662
mp 104 5357 5358
mp 108 770 5359
intro 5360
mp 5348 5356 5361
intro 5362
gen 5363
gen 5364
mp 210 5347 5365
intro 5366
= 374 17
imp 5368 89
all 5369
imp 5370 89
imp 108 1399
imp 5371 5372
spec 1412 1 1413
spec 5373 5 5374
imp 775 89
imp 5376 1399
imp 121 5377
spec 198 5 770
spec 5378 1 5379
mp 108 5380 770
mp 191 5381 770
mp 195 5375 5382
mp 187 5383 770
mp 1386 1387 5384
intro 5385
dne 5386
intro 5387
intro 5388
gen 5389
gen 5390
mp 203 5367 5391
intro 5392
spec 181 1 770
mp 175 5394 770
= 212 112
imp 5396 89
all 5397
imp 5398 89
spec 5397 1 770
+ 211 5
= 5401 1
= 1 133
refl 135
law 5404
subst 5403 135 17 770 5405
subst 3791 17 135 5406 3799
= 5401 128
subst 4826 5 176 770 780
+ 51 4809
+ 112 176
+ 127 6
= 1 5412
= 5412 1
+ 112 435
+ 127 2530
= 5416 1
+ 51 113
+ 127 5
+ 51 5419
= 5420 435
spec 2279 1 2280
refl 5418
law 5423
subst 5421 113 4809 5422 5424
spec 2192 1 2199
subst 5417 5418 5410 5425 5426
= 5412 128
= 6 1
spec 15 1 770
spec 14 51 5430
+ 5 51
= 1 5432
= 5432 1
s 1345
+ 5 0
s 5436
= 5437 176
add0 1
law 5439
refl 5435
law 5441
subst 5438 1345 1 5440 5442
addS 1 0
law 5444
subst 5434 5435 176 5443 5445
refl 1363
law 5447
subst 5433 1363 176 5446 5448
subst 5429 1363 435 5431 5449
refl 5411
law 5451
subst 5428 176 435 5450 5452
subst 5414 5415 5410 5427 5453
subst 5413 5411 5410 5454 5452
+ 2252 1
+ 2254 5
= 5457 1
+ 2254 1
= 5459 2191
+ 2530 1
+ 51 8
= 5461 5462
all 5463
spec 23 51 770
spec 5464 112 5465
spec 5460 1 5466
subst 5458 5418 5410 5425 5467
= 5401 13
refl 374
law 5470
subst 5469 234 2252 2300 5471
subst 5402 5456 5410 5468 5472
subst 5402 5410 5411 5455 5473
subst 5408 176 5 5409 5474
subst 5402 135 17 5407 5475
mp 5368 5400 5476
intro 5477
mp 5399 770 5478
intro 5479
gen 5480
mp 179 5395 5481
intro 5482
dne 5483
mp 5371 770 5484
intro 5485
= 112 113
subst 3658 1 0 770 3662
= 1 2285
+ 17 0
add0 17
law 5491
refl 5490
law 5493
subst 5489 5490 17 5492 5494
subst 5487 0 1 5488 5495
subst 1722 25 5 770 5496
mp 37 770 5497
intro 5498
dne 5499
mp 5371 770 5500
intro 5501
mp 175 5486 5502
intro 5503
dne 5504
mp 5371 770 5505
intro 5506
gen 5507
mp 107 770 5508
intro 5509
dne 5510
intro 5511
intro 5512
gen 5513
gen 5514
mp 199 5393 5515
intro 5516
imp 195 89
= 8 159
imp 5519 89
all 5520
imp 5521 89
imp 5518 5522
all 5523
imp 189 5524
all 5525
imp 97 89
= 8 0
imp 5528 89
all 5529
imp 5530 89
imp 5527 5531
all 5532
ind 189
mp 97 770 4447
intro 5535
dne 5536
intro 5537
gen 5538
mp 5533 5534 5539
= 25 234
imp 5541 89
all 5542
imp 5543 89
= 8 211
imp 5545 89
all 5546
imp 5547 89
spec 166 1 770
spec 165 17 5549
imp 766 89
= 8 127
imp 5552 89
all 5553
imp 5554 89
imp 5551 5555
spec 5556 1 770
= 212 6
imp 5558 89
all 5559
imp 5560 89
imp 766 5561
spec 166 17 770
spec 5562 1 5563
mp 121 5564 770
subst 1409 176 5 5409 5565
mp 5371 770 5566
intro 5567
mp 5351 5557 5568
mp 4830 5550 5569
subst 5548 176 5 5409 5570
mp 5544 770 5571
intro 5572
gen 5573
mp 179 5395 5574
intro 5575
dne 5576
mp 5522 770 5577
intro 5578
= 8 234
imp 5580 89
all 5581
imp 5582 89
spec 97 6 770
subst 5583 0 1 5488 5584
mp 5522 770 5585
intro 5586
mp 175 5579 5587
intro 5588
dne 5589
intro 5590
gen 5591
intro 5592
gen 5593
mp 5526 5540 5594
mp 190 5517 5595
intro 5596
= 176 0
imp 5598 89
= 6 176
imp 5600 89
all 5601
imp 5602 89
imp 5599 5603
imp 181 5604
all 5605
= 0 0
imp 5607 89
= 0 176
imp 5609 89
all 5610
imp 5611 89
imp 5608 5612
ind 181
refl 0
law 5615
mp 5607 770 5616
intro 5617
dne 5618
intro 5619
mp 5613 5614 5620
= 176 176
spec 5601 1 770
refl 176
law 5624
mp 5622 5623 5625
intro 5626
intro 5627
intro 5628
gen 5629
mp 5606 5621 5630
mp 182 5597 5631
intro 5632
nz 1
law 5634
+ 5 176
= 5636 5436
+ 1 6
= 5638 1345
= 6 0
imp 5639 5640
+ 1 159
= 5642 13
= 159 5
imp 5643 5644
all 5645
spec 46 176 770
spec 5646 0 5647
spec 5641 5 5648
+ 17 6
= 5650 1
+ 159 5
= 5652 1
= 1 5490
add0 5
law 5655
refl 5436
law 5657
subst 5654 5436 5 5656 5658
subst 5653 5 5436 5659 770
+ 51 13
= 1 5652
+ 51 17
+ 5663 5
= 5664 1
+ 51 18
= 5666 435
= 25 42
spec 15 5 770
spec 5668 1 5669
refl 5462
law 5671
subst 5667 8 13 5670 5672
+ 5663 1
+ 51 25
= 5674 5675
spec 5464 5 5465
spec 5676 1 5677
subst 5665 5462 5661 5673 5678
= 5652 13
spec 5668 51 5669
+ 17 51
= 1 5682
= 5682 1
s 5490
= 5685 176
refl 5437
law 5687
subst 5686 5436 5 5656 5688
addS 5 0
law 5690
subst 5684 5437 6 5689 5691
refl 5432
law 5693
subst 5683 5432 6 5692 5694
subst 4323 5432 2530 5681 5695
refl 7
law 5697
subst 5680 6 2530 5696 5698
subst 5653 5461 5661 5679 5699
subst 5662 7 5661 5700 5698
+ 5 435
+ 17 2530
= 5703 1
+ 17 435
= 5705 5675
+ 112 8
+ 5 113
= 5707 5708
all 5709
spec 34 5 770
spec 5710 51 5711
spec 5706 1 5712
subst 5704 5462 5661 5673 5713
= 5650 25
refl 5636
law 5716
subst 5715 176 435 5450 5717
subst 5651 5702 5661 5714 5718
subst 5651 5661 7 5701 5719
subst 5651 7 5436 5660 5720
mp 5637 5649 5721
mp 5598 5635 5722
mp 89 770 5723
intro 5724
gen 5725
mp 170 770 5726
intro 5727
dne 5728
intro 5729
gen 5730
mp 173 5633 5731
intro 5732
= 374 159
imp 5734 89
all 5735
imp 5736 89
spec 5735 1 770
+ 234 5
= 5739 176
= 1 135
refl 25
law 5742
subst 5741 25 5 770 5743
subst 4826 5 25 5744 780
= 5739 1
+ 51 42
s 25
s 135
= 1 5749
= 5749 1
+ 42 51
+ 5 112
+ 5753 51
= 5754 1
+ 1 5663
= 5702 5462
spec 34 1 770
spec 33 51 5758
spec 5757 17 5759
+ 1 5682
+ 5 2277
= 5762 8
= 113 4809
spec 15 17 770
spec 5764 51 5765
refl 5761
law 5767
subst 5763 5682 5663 5766 5768
+ 5753 1
= 5770 5708
spec 23 1 770
spec 22 17 5772
spec 5771 51 5773
subst 5755 5761 5756 5769 5774
subst 5755 5756 5747 5760 5775
s 42
= 1 5754
+ 42 0
s 5779
+ 5753 0
s 5781
= 5782 176
add0 42
law 5784
refl 5780
law 5786
subst 5783 5779 42 5785 5787
addS 42 0
law 5789
subst 5755 5780 5777 5788 5790
refl 5752
law 5792
subst 5778 5752 5777 5791 5793
= 5749 176
spec 5764 1 5765
refl 5748
law 5797
subst 5795 25 42 5796 5798
subst 5751 5777 5752 5794 5799
subst 5751 5752 5747 5776 5800
subst 5750 5748 5747 5801 5798
+ 2252 5
= 5803 1
+ 51 135
= 5805 435
refl 5675
law 5807
subst 5806 25 42 5796 5808
= 5456 5418
spec 5464 17 5465
spec 5810 1 5811
subst 5804 5675 5747 5809 5812
= 5739 13
= 234 1
= 1 2277
= 2277 1
= 2286 176
refl 5685
law 5819
subst 5818 5490 17 5492 5820
addS 17 0
law 5822
subst 5817 5685 159 5821 5823
refl 5682
law 5825
subst 5816 5682 159 5824 5826
subst 5815 5682 5663 5766 5827
refl 160
law 5829
subst 5814 159 5663 5828 5830
subst 5746 5674 5747 5813 5831
subst 5746 5747 5748 5802 5832
subst 5740 25 5 5745 5833
mp 161 5738 5834
intro 5835
mp 5737 770 5836
intro 5837
gen 5838
mp 107 770 5839
intro 5840
dne 5841
intro 5842
gen 5843
gen 5844
mp 167 5733 5845
intro 5846
+ 2005 1
= 5848 146
imp 5849 89
all 5850
imp 5851 89
+ 2308 1
= 5853 2005
imp 5854 89
all 5855
imp 5856 89
* 5 112
+ 5858 2477
+ 2005 5859
= 5860 146
spec 5855 5859 770
* 17 127
+ 5863 64
+ 2308 5864
= 5865 636
+ 350 17
= 1 5867
refl 2217
law 5869
subst 5868 2217 127 770 5870
subst 4784 127 2217 5871 4786
* 5867 5
+ 5863 5873
+ 2308 5874
* 5867 1
= 5875 5876
= 1 5419
refl 113
law 5879
subst 5878 113 17 770 5880
subst 3791 17 113 5881 3799
= 5875 1
* 112 213
+ 5858 5884
+ 1881 5885
+ 64 5886
* 2217 113
* 5867 5419
= 1 5889
= 5889 1
+ 5 213
* 5892 4809
+ 17 350
+ 5 127
* 5894 5895
= 5896 1
+ 64 5858
+ 1881 5884
+ 5898 5899
* 5 17
+ 5901 5863
* 127 350
+ 351 5903
+ 5902 5904
= 5905 1
+ 5858 5899
+ 64 5907
+ 5863 5904
+ 5901 5909
+ 5901 1
= 5910 5911
+ 351 1
+ 5863 5913
+ 5863 1
+ 351 5915
= 5914 5916
+ 5884 8
+ 5884 1
+ 5 5919
= 5918 5920
all 5921
spec 34 5858 770
spec 5922 1881 5923
spec 5917 5884 5924
refl 5908
law 5926
subst 5912 5907 5886 5925 5927
+ 5902 1
+ 5901 5915
= 5929 5930
* 17 112
+ 5932 5
+ 5933 1
+ 5932 8
= 5934 5935
all 5936
spec 23 64 770
spec 5937 5858 5938
spec 5931 5899 5939
subst 5906 5908 5887 5928 5940
* 5 4809
* 213 4809
+ 5942 5943
* 17 5895
* 350 5895
+ 5945 5946
= 5947 1
+ 5898 5943
+ 5902 5946
= 5950 5929
= 5946 1
+ 2498 2005
* 350 5
+ 5954 2308
= 5955 1
+ 1881 2005
+ 351 2308
= 5958 5913
spec 2964 112 2965
refl 5957
law 5961
subst 5959 2005 5884 5960 5962
+ 1 2308
= 5955 5964
spec 2964 1 2965
refl 5953
law 5967
subst 5965 2498 1881 5966 5968
subst 5956 5957 5899 5963 5969
* 350 8
+ 5954 2510
= 5971 5972
* 500 8
+ 2975 2478
= 5974 5975
all 5976
spec 74 213 770
spec 5977 1 5978
spec 5973 112 5979
subst 5952 5953 5899 5970 5980
refl 5949
law 5982
subst 5951 5943 5899 5981 5983
+ 1 5946
= 5947 5985
= 5945 1
+ 59 5858
+ 69 5863
+ 1 5863
= 5989 5990
* 1 17
= 70 5992
spec 66 5 770
spec 5993 1 5994
refl 5988
law 5996
subst 5991 59 64 5995 5997
* 112 8
+ 148 1822
= 5999 6000
all 6001
spec 74 5 770
spec 6002 1 6003
spec 72 112 6004
subst 5987 5988 5898 5998 6005
refl 5944
law 6007
subst 5986 5942 5898 6006 6008
subst 5948 5949 5900 5984 6009
* 5894 1
+ 70 2510
= 6011 6012
* 135 1
+ 1822 59
= 6014 6015
all 6016
spec 80 5 770
spec 6017 213 6018
spec 6013 4809 6019
subst 5897 5944 5900 6010 6020
subst 5897 5900 5887 5941 6021
* 5892 113
* 5894 5419
= 6024 6011
refl 6023
law 6026
subst 6025 113 4809 5422 6027
* 1 5419
= 5889 6029
+ 1 350
= 2408 6031
spec 15 213 770
spec 6032 5 6033
refl 5888
law 6035
subst 6030 2217 5892 6034 6036
subst 5891 6023 5893 6028 6037
subst 5891 5893 5887 6022 6038
subst 5890 5888 5887 6039 6036
+ 1881 5858
+ 64 6041
+ 5884 6042
+ 351 5863
+ 5901 6044
+ 5903 6045
= 6046 1
+ 5884 6041
+ 64 6048
+ 5903 6044
+ 5901 6050
= 6051 5911
= 6050 1
+ 5884 5858
+ 1881 6054
+ 5903 5863
+ 351 6056
= 6057 5913
+ 5903 1
+ 1 5903
= 6059 6060
spec 15 5884 770
spec 6061 5858 6062
refl 6055
law 6064
subst 6058 6054 5885 6063 6065
+ 5903 5913
+ 351 6059
= 6067 6068
* 213 500
+ 6070 8
+ 6070 1
+ 5 6072
= 6071 6073
all 6074
spec 34 5884 770
spec 6075 1881 6076
spec 6069 5858 6077
subst 6053 6055 5886 6066 6078
refl 6049
law 6080
subst 6052 6048 5886 6079 6081
+ 5903 5911
+ 5901 6059
= 6083 6084
spec 6075 64 6076
spec 6085 6041 6086
subst 6047 6049 5887 6082 6087
* 2217 1
+ 5858 6089
+ 5884 6090
+ 5903 5874
= 6092 6059
= 5874 1
+ 64 1881
+ 5858 6095
+ 5901 351
+ 5863 6097
= 6098 1
+ 5858 1881
+ 64 6100
+ 5863 351
+ 5901 6102
= 6103 5911
= 5915 5990
spec 15 5858 770
spec 6105 1881 6106
refl 6101
law 6108
subst 6104 6100 6041 6107 6109
+ 5863 5911
= 6111 5930
spec 5922 64 5923
spec 6112 1881 6113
subst 6099 6101 6042 6110 6114
= 5874 5915
= 5873 1
* 5892 1
* 5894 5
= 6119 1
+ 59 2498
+ 69 5954
= 6122 1
+ 64 2498
+ 5901 5954
= 6125 5911
refl 6124
law 6127
subst 6126 2498 1881 5966 6128
+ 1 5954
= 6122 6130
refl 6121
law 6132
subst 6131 59 64 5995 6133
subst 6123 6124 6095 6129 6134
spec 6013 1 6019
subst 6120 6121 6095 6135 6136
= 5873 64
refl 6089
law 6139
subst 6138 2217 5892 6034 6140
subst 6117 6118 6095 6137 6141
refl 6090
law 6143
subst 6116 6089 6095 6142 6144
subst 6094 6096 6042 6115 6145
refl 6091
law 6147
subst 6093 6090 6042 6146 6148
+ 1 5874
= 5875 6150
+ 2005 6090
refl 6152
law 6153
subst 6151 2005 5884 5960 6154
subst 5883 6091 6043 6149 6155
subst 5883 6043 5887 6088 6156
subst 5883 5887 5888 6040 6157
subst 5877 113 17 5882 6158
subst 5866 2217 127 5872 6159
mp 5861 5862 6160
intro 6161
mp 5857 770 6162
intro 6163
gen 6164
mp 116 770 6165
intro 6166
dne 6167
mp 5852 770 6168
intro 6169
gen 6170
mp 131 770 6171
intro 6172
dne 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
gen 6179
mp 158 5847 6180
intro 6181
+ 213 112
+ 6183 1
= 6184 133
imp 6185 89
all 6186
imp 6187 89
+ 350 127
+ 6189 1
= 6190 6183
imp 6191 89
all 6192
imp 6193 89
+ 6183 8
= 6195 133
spec 6192 8 770
+ 6189 18
= 6198 4809
+ 5867 1
= 6198 6200
= 6198 1
+ 112 213
+ 5 6203
+ 1 6204
+ 2217 113
+ 5867 5419
= 1 6207
= 6207 1
+ 5892 4809
+ 5894 5895
= 6211 1
+ 1 6203
+ 5 6213
spec 5710 1 5711
spec 32 6203 6215
+ 213 4809
+ 5 6217
+ 350 5895
+ 17 6219
= 6220 25
= 6219 1
+ 1 6183
+ 5 6189
= 6224 8
spec 6032 112 6033
refl 6223
law 6227
subst 6225 6183 6203 6226 6228
+ 500 8
+ 5 2206
= 6230 6231
all 6232
spec 34 213 770
spec 6233 1 6234
spec 2410 112 6235
subst 6222 6223 6213 6229 6236
refl 6218
law 6238
subst 6221 6217 6213 6237 6239
+ 5894 1
+ 17 2408
= 6241 6242
+ 135 1
= 6244 5707
all 6245
spec 23 5 770
spec 6246 213 6247
spec 6243 4809 6248
subst 6212 6218 6214 6240 6249
subst 6212 6214 6205 6216 6250
+ 5892 113
+ 5894 5419
= 6253 6241
refl 6252
law 6255
subst 6254 113 4809 5422 6256
+ 1 5419
= 6207 6258
refl 6206
law 6260
subst 6259 2217 5892 6034 6261
subst 6209 6252 6210 6257 6262
subst 6209 6210 6205 6251 6263
subst 6208 6206 6205 6264 6261
+ 6203 13
+ 127 350
+ 5 17
+ 6267 6268
= 6269 1
+ 1 5892
+ 112 6271
+ 5 5894
+ 127 6273
= 6274 1
+ 112 5892
+ 1 6276
+ 127 5894
+ 5 6278
= 6279 8
+ 127 25
+ 17 128
= 6281 6282
spec 2197 5 2198
spec 6283 213 6284
refl 6277
law 6286
subst 6280 6276 6204 6285 6287
+ 127 8
+ 5 128
= 6289 6290
spec 2197 1 2198
spec 6291 5892 6292
subst 6275 6277 6205 6288 6293
+ 213 13
+ 112 6295
+ 350 6268
+ 127 6297
= 6298 128
= 6297 1
+ 1 2217
+ 5 5867
= 6302 8
refl 6301
law 6304
subst 6303 2217 5892 6034 6305
spec 2410 5 6235
subst 6300 6301 6271 6306 6307
refl 6296
law 6309
subst 6299 6295 6271 6308 6310
+ 6267 1
+ 127 2408
= 6312 6313
spec 2220 213 2221
spec 6314 13 6315
subst 6270 6296 6272 6311 6316
subst 6270 6272 6205 6294 6317
+ 6203 8
+ 6267 18
= 6320 6312
refl 6319
law 6322
subst 6321 8 13 5670 6323
+ 1 18
= 6198 6325
refl 6195
law 6327
subst 6326 6183 6203 6226 6328
subst 6202 6319 6266 6324 6329
subst 6202 6266 6205 6318 6330
subst 6202 6205 6206 6265 6331
subst 6201 113 17 5882 6332
subst 6199 2217 127 5872 6333
mp 6196 6197 6334
intro 6335
mp 6194 770 6336
intro 6337
gen 6338
mp 116 770 6339
intro 6340
dne 6341
mp 6188 770 6342
intro 6343
gen 6344
mp 131 770 6345
intro 6346
dne 6347
intro 6348
intro 6349
gen 6350
gen 6351
gen 6352
gen 6353
mp 145 6182 6354
intro 6355
= 2194 112
imp 6357 89
all 6358
imp 6359 89
= 6289 17
spec 6358 8 770
+ 213 18
= 6363 1
= 6363 13
= 1 127
+ 213 17
= 1 6367
refl 5419
law 6369
subst 6368 5419 112 770 6370
refl 112
law 6372
subst 6366 112 5419 6371 6373
+ 1 5895
+ 5419 1
+ 6367 5
= 1 6377
= 6377 1
+ 5895 1
+ 17 213
+ 6381 5
= 6382 1
+ 5 2278
spec 32 127 6215
+ 17 2217
= 6386 25
spec 2866 1 2867
refl 6290
law 6389
subst 6387 128 2278 6388 6390
+ 6381 1
+ 17 2194
= 6392 6393
spec 6246 127 6247
spec 6394 1 6395
subst 6383 6290 6384 6391 6396
subst 6383 6384 6375 6385 6397
= 6377 13
spec 2866 5 2867
refl 6376
law 6401
subst 6399 5419 5895 6400 6402
subst 6379 6380 6375 6398 6403
subst 6378 6376 6375 6404 6402
+ 127 13
+ 213 6268
= 6407 1
+ 5 6367
= 6409 8
refl 6258
law 6411
subst 6410 5419 5895 6400 6412
spec 2411 1 2412
spec 2196 5 6414
subst 6408 6258 6375 6413 6415
= 6363 2194
refl 6289
law 6418
subst 6417 8 13 5670 6419
subst 6364 6406 6375 6416 6420
subst 6364 6375 6376 6405 6421
subst 6365 5419 112 6374 6422
subst 6364 113 17 5882 6423
mp 6361 6362 6424
intro 6425
mp 6360 770 6426
intro 6427
gen 6428
mp 116 770 6429
intro 6430
dne 6431
mp 762 770 6432
intro 6433
gen 6434
mp 116 770 6435
intro 6436
dne 6437
intro 6438
intro 6439
gen 6440
gen 6441
gen 6442
mp 126 6356 6443
intro 6444
= 5436 1
spec 106 0 770
= 5490 1
subst 6448 5 1 770 5656
mp 6446 6447 6449
intro 6450
intro 6451
gen 6452
gen 6453
mp 111 6445 6454
intro 6455
= 1363 176
spec 100 51 770
= 1 6
subst 6459 176 435 5450 5625
subst 5434 435 176 6460 5431
mp 6457 6458 6461
intro 6462
gen 6463
mp 103 6456 6464
intro 6465
spec 95 1 770
spec 3 1 770
mp 3 6467 6468
intro 6469
gen 6470
mp 98 6466 6471
intro 6472
= 1345 1
spec 90 0 770
mp 6474 6475 5440
intro 6476
gen 6477
mp 93 6473 6478
intro 6479
* 69 176
* 5 176
* 17 6482
= 6481 6483
imp 84 6484
all 6485
* 59 0
* 1 0
* 5 6488
= 6487 6489
ind 84
* 69 0
= 6492 1
= 0 1
* 5 0
* 17 0
= 6496 70
= 1 6495
mul0 1
law 6499
refl 6488
law 6501
subst 6498 6488 0 6500 6502
refl 6495
law 6504
subst 6497 0 6488 6503 6505
= 1 6496
mul0 5
law 6508
subst 6507 6495 0 6509 6505
subst 6494 6495 6489 6506 6510
mul0 59
law 6512
subst 6493 0 6489 6511 6513
mp 6490 6491 6514
* 1592 6
= 6516 1
+ 82 69
* 1592 5
+ 6519 1592
= 6520 1
+ 83 69
* 112 69
+ 6523 1592
= 6524 1
+ 59 5
* 17 6526
+ 69 17
* 112 6528
= 6529 1822
* 17 6
= 1 6531
mulS 5 1
law 6533
refl 6482
law 6535
subst 6532 6482 6526 6534 6536
refl 6527
law 6538
subst 6530 6526 6482 6537 6539
= 1 6529
+ 69 1
* 112 6542
+ 6523 1822
= 6543 6544
* 127 8
* 127 5
+ 6547 2477
= 6546 6548
all 6549
spec 74 17 770
spec 6550 59 6551
spec 6545 5 6552
subst 6541 6527 6522 6553 6539
subst 6525 6527 6483 6540 6554
+ 1 1592
= 6520 6556
refl 6518
law 6558
subst 6557 82 83 770 6559
subst 6521 6522 6483 6555 6560
mulS 69 1
law 6562
subst 6517 6518 6483 6561 6563
intro 6564
gen 6565
mp 6486 6515 6566
gen 6567
gen 6568
mp 87 6480 6569
intro 6570
+ 112 17
* 6572 5
= 6573 1
* 1 18
* 5 6572
= 6576 1
+ 5992 64
+ 5858 5901
= 6579 1
+ 70 64
+ 148 5901
+ 148 1
= 6582 6583
spec 66 1 770
spec 65 5 6585
refl 6581
law 6587
subst 6584 64 59 6586 6588
+ 1 5901
= 6579 6590
spec 65 17 6585
refl 6578
law 6593
subst 6591 5992 70 6592 6594
subst 6580 6581 77 6589 6595
* 5 113
+ 5858 59
= 6597 6598
spec 73 17 2379
spec 6599 5 6600
subst 6577 6578 77 6596 6601
* 6572 1
* 1 6572
= 6603 6604
spec 66 18 770
spec 6605 1 6606
subst 6574 6575 77 6602 6607
gen 6608
gen 6609
gen 6610
mp 81 6571 6611
intro 6612
* 17 5636
* 17 176
+ 69 6615
= 6614 6616
imp 72 6617
all 6618
* 5 1345
+ 59 6495
= 6620 6621
ind 72
* 17 5436
= 6624 1
= 69 1
+ 59 0
+ 69 0
= 6628 6542
refl 6627
law 6630
subst 6629 0 6495 6510 6631
= 1 6628
add0 59
law 6634
subst 6633 6627 59 6635 6631
subst 6626 6627 6621 6632 6636
= 6624 70
refl 6620
law 6639
subst 6638 1345 1 5440 6640
subst 6625 59 6621 6637 6641
mp 6622 6623 6642
* 112 5650
= 6644 1
* 17 9
s 18
* 112 6647
= 6648 1
+ 68 17
* 112 18
+ 6651 112
= 6652 1
+ 71 17
+ 1592 148
+ 6655 112
= 6656 1
+ 70 17
+ 69 6658
+ 148 112
+ 1592 6660
= 6661 2619
* 112 6
= 1 6663
mulS 17 1
law 6665
refl 6615
law 6667
subst 6664 6615 6658 6666 6668
refl 6659
law 6670
subst 6662 6658 6615 6669 6671
+ 6655 1
+ 1592 6583
= 6673 6674
* 127 112
+ 6676 5
+ 6677 1
+ 6676 8
= 6678 6679
all 6680
spec 23 69 770
spec 6681 70 6682
spec 6675 17 6683
subst 6657 6659 6616 6672 6684
= 6652 4809
refl 6650
law 6687
subst 6686 68 71 770 6688
subst 6653 6654 6616 6685 6689
mulS 17 8
law 6691
subst 6649 6650 6616 6690 6692
= 6644 1822
addS 5 1
law 6695
refl 6614
law 6697
subst 6694 5636 9 6696 6698
subst 6645 6646 6616 6693 6699
intro 6700
gen 6701
mp 6619 6643 6702
gen 6703
gen 6704
mp 75 6613 6705
intro 6706
= 6482 4089
imp 65 6708
all 6709
= 6488 48
ind 65
= 6495 1
* 0 5
= 1 6714
spec 49 1 770
refl 48
law 6717
subst 6715 48 0 6716 6718
subst 6713 0 48 6719 6500
mp 6711 6712 6720
= 6531 1
= 6528 1
+ 64 5
* 6 17
= 1 6725
spec 62 1 770
spec 61 5 6727
refl 4089
law 6729
subst 6726 4089 6724 6728 6730
= 6528 42
refl 6526
law 6733
subst 6732 59 64 770 6734
subst 6723 6724 4089 6731 6735
subst 6722 6526 4089 6736 6534
intro 6737
gen 6738
mp 6710 6721 6739
gen 6740
mp 67 6707 6741
intro 6742
* 6 176
+ 6482 176
= 6744 6745
imp 61 6746
all 6747
+ 6488 0
= 4248 6749
ind 61
= 4252 1
+ 6495 0
= 1 6753
add0 6488
law 6755
refl 6749
law 6757
subst 6754 6749 6488 6756 6758
subst 6494 6488 6749 6759 6503
subst 6752 0 6749 6760 4256
mp 6750 6751 6761
* 159 6
= 6763 1
+ 403 159
= 6765 1
+ 60 6
+ 69 5
+ 6768 159
= 6769 1
+ 60 5
s 6771
+ 6768 17
s 6773
= 6774 1
+ 6526 1
s 6776
+ 6528 5
s 6778
= 6779 1
+ 6526 176
+ 6528 6
= 6782 5638
refl 6781
law 6784
subst 6783 6526 6482 6537 6785
= 1 6782
addS 6526 1
law 6788
subst 6787 6781 6777 6789 6785
subst 6780 6781 6745 6786 6790
= 6774 176
+ 6768 1
+ 6542 5
= 6793 6794
+ 1592 5
+ 6796 1
+ 2619 5
= 6797 6798
all 6799
spec 29 59 770
spec 6800 1 6801
spec 6795 5 6802
refl 6772
law 6804
subst 6792 6771 6776 6803 6805
subst 6775 6777 6745 6791 6806
addS 60 5
law 6808
subst 6770 6772 6745 6807 6809
= 6765 5642
subst 6811 58 60 770 4398
subst 6766 6767 6745 6810 6812
mulS 6 1
law 6814
subst 6764 4396 6745 6813 6815
intro 6816
gen 6817
mp 6748 6762 6818
gen 6819
mp 63 6743 6820
intro 6821
* 51 176
= 6823 176
imp 56 6824
all 6825
* 51 0
= 6827 0
ind 56
mul0 51
law 6830
mp 6828 6829 6831
* 51 6
= 6833 1
+ 55 51
+ 331 51
= 6836 1
+ 55 0
s 6838
+ 331 0
s 6840
= 6841 1
s 55
= 332 176
refl 6843
law 6845
subst 6844 55 1 770 6846
= 6841 176
add0 55
law 6849
refl 6839
law 6851
subst 6848 6838 55 6850 6852
subst 6842 6843 176 6847 6853
addS 55 0
law 6855
subst 6837 6839 176 6854 6856
mulS 51 1
law 6858
subst 6834 6835 176 6857 6859
intro 6860
gen 6861
mp 6826 6832 6862
mp 57 6822 6863
intro 6864
= 2368 1
+ 6488 1
+ 6495 5
= 6868 1
= 6868 13
refl 6867
law 6871
subst 6870 6488 0 6500 6872
subst 6869 2 1 6468 6873
mulS 1 0
law 6875
subst 6866 6867 1 6874 6876
gen 6877
mp 54 6865 6878
intro 6879
* 0 176
= 6881 0
imp 49 6882
all 6883
* 0 0
= 6885 0
ind 49
mul0 0
law 6888
mp 6886 6887 6889
* 0 6
= 6891 1
+ 48 0
+ 6714 0
= 6894 1
add0 48
law 6896
subst 6895 48 0 770 6897
mulS 0 1
law 6899
subst 6892 6893 0 6898 6900
intro 6901
gen 6902
mp 6884 6890 6903
mp 50 6880 6904
intro 6905
= 113 25
imp 6907 3789
= 128 8
= 127 5
imp 6909 6910
all 6911
spec 40 17 770
spec 6912 5 6913
spec 6908 1 6914
= 135 1
= 5753 1
spec 14 5 5430
subst 6917 13 8 6918 770
subst 6916 42 8 6919 5796
mp 36 6915 6920
intro 6921
gen 6922
gen 6923
gen 6924
mp 47 6906 6925
intro 6926
+ 17 176
= 6928 5636
imp 6929 37
imp 38 6930
all 6931
= 5436 1345
imp 6933 104
ind 38
subst 6448 1345 1 5440 770
subst 775 5436 1 6936 5659
intro 6937
mp 6934 6935 6938
= 5748 9
inj 25 8
law 6941
+ 112 6
= 6943 1
subst 6944 5636 9 6696 770
= 1 6943
addS 17 1
law 6947
refl 6928
law 6949
subst 6946 6928 5748 6948 6950
subst 5751 6928 9 6945 6951
mp 6940 6942 6952
mp 36 770 6953
intro 6954
intro 6955
gen 6956
mp 6932 6939 6957
gen 6958
gen 6959
mp 41 6927 6960
intro 6961
+ 112 18
= 6963 1
+ 6572 5
= 6965 1
+ 6268 1
+ 17 112
+ 6968 1
+ 17 113
= 6969 6970
spec 6246 17 6247
spec 6971 1 6972
= 6965 13
spec 5764 5 5765
refl 19
law 6976
subst 6974 18 6268 6975 6977
subst 6966 6967 31 6973 6978
= 1 6965
+ 6572 1
+ 112 25
= 6981 6982
= 6376 6289
all 6984
spec 23 17 770
spec 6985 5 6986
spec 6983 1 6987
subst 6980 19 20 6988 6977
subst 6964 19 31 6979 6989
gen 6990
gen 6991
gen 6992
mp 35 6962 6993
intro 6994
+ 17 13
+ 135 17
= 1 6997
spec 6985 1 6986
spec 6245 5 6999
refl 26
law 7001
subst 6998 26 6996 7000 7002
= 6963 113
refl 20
law 7005
subst 7004 8 13 5670 7006
subst 6964 6996 26 7003 7007
subst 6966 20 26 7008 6988
gen 7009
gen 7010
gen 7011
mp 30 6995 7012
intro 7013
+ 18 176
+ 17 5636
= 7015 7016
imp 21 7017
all 7018
+ 8 0
+ 5 1345
= 7020 7021
ind 21
+ 18 0
= 7024 1
= 18 25
= 1 5436
refl 1345
law 7028
subst 7027 1345 1 5440 7029
refl 8
law 7031
subst 7026 1 1345 7030 7032
add0 8
law 7034
subst 7025 8 7021 7033 7035
mp 7022 7023 7036
+ 6572 6
= 7038 1
s 19
s 6965
= 7041 1
s 20
s 6963
= 7044 1
+ 17 9
+ 112 6647
= 7047 113
= 1 5650
subst 7049 5636 9 6696 5717
refl 7046
law 7051
subst 7048 9 5636 7050 7052
= 1 7047
addS 17 8
law 7055
subst 7054 7046 7043 7056 7052
subst 7045 7046 7016 7053 7057
= 7041 176
refl 7040
law 7060
subst 7059 19 20 770 7061
subst 7042 7043 7016 7058 7062
addS 18 1
law 7064
subst 7039 7040 7016 7063 7065
intro 7066
gen 7067
mp 7019 7037 7068
gen 7069
gen 7070
mp 24 7014 7071
intro 7072
+ 176 5
= 5636 7074
imp 14 7075
all 7076
= 1345 2
ind 14
+ 0 5
= 1 7080
refl 2
law 7082
subst 7081 2 1 6468 7083
subst 6446 1 2 7084 5440
mp 7078 7079 7085
= 6647 1
s 13
+ 6 17
= 1 7089
spec 11 1 770
spec 10 5 7091
refl 7074
law 7093
subst 7090 7074 7088 7092 7094
= 6647 176
refl 9
law 7097
subst 7096 8 13 770 7098
subst 7087 7088 7074 7095 7099
subst 5651 9 7074 7100 6696
intro 7101
gen 7102
mp 7077 7086 7103
gen 7104
mp 16 7073 7105
intro 7106
+ 6 176
s 5636
= 7108 7109
imp 10 7110
all 7111
+ 176 0
= 7113 5435
ind 10
+ 6 0
= 7116 1
subst 5600 1 1345 7030 5625
add0 176
law 7119
subst 7117 176 5435 7118 7120
mp 7114 7115 7121
+ 159 6
= 7123 1
s 7
s 5652
= 7126 1
s 9
s 6647
= 7129 176
refl 7128
law 7131
subst 7130 9 5636 7050 7132
= 7126 176
refl 7125
law 7135
subst 7134 7 9 770 7136
subst 7127 7128 7109 7133 7137
addS 6 1
law 7139
subst 7124 7125 7109 7138 7140
intro 7141
gen 7142
mp 7112 7122 7143
gen 7144
mp 12 7107 7145
intro 7146
+ 0 176
= 7148 176
imp 3 7149
all 7150
+ 0 0
= 7152 0
ind 3
add0 0
law 7155
mp 7153 7154 7156
+ 0 6
= 7158 1
s 2
s 7080
= 7161 176
refl 7160
law 7163
subst 7162 2 1 770 7164
addS 0 1
law 7166
subst 7159 7160 176 7165 7167
intro 7168
gen 7169
mp 7151 7157 7170
mp 4 7147 7171"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
