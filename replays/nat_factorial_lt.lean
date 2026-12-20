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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
* 1 4
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n2
* 2 13
+ 19 1
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 17 25
imp 26 6
s 18
+ 28 2
v n7
= 29 30
imp 31 6
all 32
imp 33 6
s 4
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 4
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 28 4
s 54
+ 55 2
s 28
* 57 37
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 2
v n5
s 79
* 80 4
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 44
= 18 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 27 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n8
= 29 108
imp 109 6
all 110
imp 111 6
imp 112 73
all 113
all 114
s 37
+ 116 2
v n6
s 118
* 119 4
s 120
= 117 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 37
= 18 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 115 135
imp 136 6
imp 137 6
imp 27 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
= 29 4
imp 147 6
all 148
imp 149 6
imp 146 150
imp 107 151
all 152
all 153
= 36 18
imp 155 6
all 156
imp 157 6
imp 154 158
imp 158 154
imp 160 6
imp 159 161
imp 162 6
imp 9 163
all 164
all 165"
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
= 70 5
imp 880 89
all 881
imp 882 89
imp 197 113
imp 883 884
all 885
all 886
imp 109 883
all 888
all 889
= 726 224
imp 891 89
all 892
imp 893 89
+ 229 117
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
imp 902 89
imp 279 903
imp 904 89
imp 905 89
imp 237 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
= 1 51
imp 914 915
all 916
= 726 847
imp 918 89
all 919
imp 920 89
+ 852 117
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 89
imp 841 930
imp 931 89
imp 932 89
imp 237 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 174 580
imp 942 89
all 943
imp 944 89
imp 945 276
all 946
all 947
* 624 5
s 949
= 726 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 117
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 948 964
imp 965 89
imp 966 89
imp 237 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
* 173 1
= 5 976
imp 977 89
imp 975 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 941 983
all 984
all 985
= 623 950
imp 987 89
all 988
imp 989 89
+ 955 132
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 998 89
imp 948 999
imp 1000 89
imp 1001 89
imp 237 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 975 109
imp 1010 1011
all 1012
all 1013
all 1014
+ 751 573
= 174 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 276
all 1021
all 1022
+ 573 132
s 1024
* 1025 5
s 1026
= 726 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 117
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 237 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
= 314 5
imp 1053 89
all 1054
imp 1055 89
imp 1052 1056
all 1057
all 1058
imp 833 1059
all 1060
all 1061
= 174 751
imp 1063 89
all 1064
imp 1065 89
imp 1066 276
all 1067
all 1068
* 834 5
s 1070
= 623 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 132
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
imp 1084 89
imp 1069 1085
imp 1086 89
imp 1087 89
imp 237 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 975 883
imp 1096 1097
all 1098
all 1099
imp 113 1100
all 1101
all 1102
imp 833 305
all 1104
all 1105
imp 975 113
imp 1096 1107
all 1108
all 1109
imp 113 1110
all 1111
all 1112
imp 191 89
imp 1114 209
all 1115
all 1116
= 623 117
imp 1118 89
all 1119
imp 1120 89
s 151
+ 1122 1
= 1123 153
imp 1124 89
all 1125
imp 1126 89
imp 113 1127
imp 301 1128
imp 1121 1129
all 1130
all 1131
all 1132
all 1133
= 726 1071
imp 1135 89
all 1136
imp 1137 89
+ 1076 117
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1069 1147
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
imp 1010 1159
all 1160
all 1161
imp 440 1162
imp 305 1163
all 1164
all 1165
imp 1162 440
hyp
spec 878 1 1168
imp 1158 89
all 1170
spec 878 17 1168
= 174 17
imp 1173 89
all 1174
imp 1175 89
spec 186 5 1168
= 726 17
imp 1178 89
all 1179
imp 1180 89
= 726 5
imp 1182 89
all 1183
imp 1184 89
imp 113 1185
imp 1181 1186
= 623 17
imp 1188 89
all 1189
imp 1190 89
= 623 5
imp 1192 89
all 1193
imp 1194 89
imp 113 1195
imp 1191 1196
all 1197
spec 130 6 1168
spec 1198 1 1199
spec 1187 5 1200
+ 624 1
= 1202 1071
imp 1203 89
all 1204
imp 1205 89
+ 1076 425
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 89
imp 1069 1215
imp 1216 89
imp 1217 89
imp 237 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
= 174 784
imp 1227 89
all 1228
imp 1229 89
imp 1230 276
all 1231
all 1232
s 580
* 1234 5
s 1235
= 726 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 117
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1233 1250
imp 1251 89
imp 1252 89
imp 237 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 1185
imp 1226 1262
= 623 1236
imp 1264 89
all 1265
imp 1266 89
+ 1241 132
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 1233 1276
imp 1277 89
imp 1278 89
imp 237 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
v n10
= 174 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 276
all 1293
all 1294
s 751
* 1296 5
s 1297
= 726 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 117
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 237 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 191
imp 1287 1324
all 1325
spec 1326 5 1168
spec 1263 1 1327
mp 1010 1328 1168
mp 1158 1329 1168
mp 191 1201 1330
imp 1158 113
imp 1287 1332
= 623 1298
imp 1334 89
all 1335
imp 1336 89
+ 1303 132
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1295 1346
imp 1347 89
imp 1348 89
imp 237 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1261 113
imp 1357 1358
all 1359
+ 425 1
= 1361 5
imp 1362 89
all 1363
imp 1364 89
v n11
= 174 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 276
all 1371
all 1372
s 784
* 1374 5
s 1375
= 623 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 132
= 17 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1389 89
imp 1373 1390
imp 1391 89
imp 1392 89
imp 237 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 1107
all 1402
all 1403
imp 1365 1404
spec 1112 117 1168
spec 1405 17 1406
= 726 132
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1195 89
imp 1413 424
spec 1116 17 1168
spec 1414 117 1415
mp 1412 1416 1168
mp 137 1407 1417
spec 1360 1 1418
spec 1333 5 1419
mp 1158 1420 1168
mp 1010 1421 1168
mp 209 1331 1422
mp 1176 1177 1423
mp 89 1168 1424
intro 1425
gen 1426
mp 1171 1172 1427
intro 1428
dne 1429
mp 89 1168 1430
intro 1431
gen 1432
mp 877 1169 1433
intro 1434
dne 1435
intro 1436
dne 1437
intro 1438
mp 1167 1168 1439
imp 1261 191
imp 1010 1441
all 1442
all 1443
imp 484 1444
imp 305 1445
spec 1165 5 1168
spec 1446 1 1447
mp 305 1448 1168
mp 440 1449 1168
intro 1450
mp 1163 1440 1451
intro 1452
intro 1453
gen 1454
gen 1455
intro 1456
* 359 17
+ 1458 1
= 1459 5
imp 1460 89
all 1461
imp 1462 89
= 174 1458
imp 1464 89
all 1465
imp 1466 89
= 726 842
imp 1468 89
all 1469
imp 1470 89
+ 842 1
= 1472 5
imp 1473 89
all 1474
imp 1475 89
imp 1476 1185
imp 1471 1477
spec 1198 257 1199
spec 1478 1 1479
= 7 842
imp 1481 89
all 1482
imp 1483 89
spec 56 5 1168
= 25 17
imp 1486 89
all 1487
imp 1488 89
= 222 359
imp 1490 89
all 1491
imp 1492 89
= 222 622
imp 1494 89
all 1495
imp 1496 89
* 51 117
s 1498
+ 1499 1
= 1500 629
imp 1501 89
all 1502
imp 1503 89
imp 126 1504
imp 554 1505
imp 1497 1506
= 222 624
imp 1508 89
all 1509
imp 1510 89
* 51 17
s 1512
+ 1513 1
= 1514 949
imp 1515 89
all 1516
imp 1517 89
imp 113 1518
imp 301 1519
imp 1511 1520
all 1521
= 222 117
imp 1523 89
all 1524
imp 1525 89
= 1514 153
imp 1527 89
all 1528
imp 1529 89
imp 113 1530
imp 301 1531
imp 1526 1532
all 1533
all 1534
spec 1133 51 1168
spec 1535 173 1536
spec 1522 5 1537
spec 1507 5 1538
= 222 6
imp 1540 89
all 1541
imp 1542 89
imp 305 1543
spec 180 51 1168
spec 1544 17 1545
mp 554 1546 1168
mp 1493 1539 1547
imp 1158 305
spec 1105 17 1168
spec 1549 5 1550
mp 1010 1551 1168
mp 301 1548 1552
spec 97 5 1168
mp 1489 1553 1554
subst 1484 223 5 1485 1555
mp 1467 1480 1556
= 174 1234
imp 1558 89
all 1559
imp 1560 89
imp 1561 276
all 1562
all 1563
* 624 132
s 1565
+ 1566 1
s 624
* 1568 5
s 1569
= 1567 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 1565
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 89
imp 1564 1584
imp 1585 89
imp 1586 89
imp 237 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 174 1296
imp 1596 89
all 1597
imp 1598 89
imp 1599 276
all 1600
all 1601
* 834 425
s 1603
+ 1604 1
s 834
* 1606 5
s 1607
= 1605 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 1603
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1602 1622
imp 1623 89
imp 1624 89
imp 237 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1261 1476
imp 1633 1634
= 174 1374
imp 1636 89
all 1637
imp 1638 89
imp 1639 276
all 1640
all 1641
s 1234
* 1643 5
s 1644
= 623 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 132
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
imp 237 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1323 113
imp 1670 1671
all 1672
s 1288
= 174 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 276
all 1679
all 1680
s 1296
* 1682 5
s 1683
= 623 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 132
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
imp 1697 89
imp 1681 1698
imp 1699 89
imp 1700 89
imp 237 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 1107
all 1710
all 1711
imp 1195 1712
spec 1112 173 1168
spec 1713 117 1714
mp 1411 1715 1168
spec 1673 257 1716
spec 1635 1 1717
* 834 117
s 1719
+ 1720 1
= 1721 1608
imp 1722 89
all 1723
imp 1724 89
+ 1613 1719
= 17 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
imp 1733 89
imp 1602 1734
imp 1735 89
imp 1736 89
imp 237 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1158 1745
spec 874 17 1168
spec 1746 5 1747
mp 1010 1748 1168
mp 1595 1718 1749
mp 1158 1750 1168
mp 1463 1557 1751
intro 1752
intro 1753
gen 1754
gen 1755
intro 1756
intro 1757
gen 1758
gen 1759
mp 1166 1457 1760
intro 1761
* 622 17
+ 1763 1
= 1764 153
imp 1765 89
all 1766
imp 1767 89
= 1123 1763
imp 1769 89
all 1770
imp 1771 89
* 425 117
s 1773
+ 1774 1
* 624 117
= 1775 1776
imp 1777 89
all 1778
imp 1779 89
+ 1776 1
= 1781 5
imp 1782 89
all 1783
imp 1784 89
= 1775 5
imp 1786 89
all 1787
imp 1788 89
imp 1785 1789
imp 1780 1790
* 573 132
s 1792
+ 1793 1
= 1794 17
imp 1795 89
all 1796
imp 1797 89
= 1794 5
imp 1799 89
all 1800
imp 1801 89
imp 113 1802
imp 1798 1803
all 1804
* 359 5
s 153
spec 130 1807 1168
spec 1805 1806 1808
spec 1791 70 1809
+ 151 51
+ 1811 1
= 1812 1763
imp 1813 89
all 1814
imp 1815 89
= 1123 1811
imp 1817 89
all 1818
imp 1819 89
+ 1773 51
= 1775 1821
imp 1822 89
all 1823
imp 1824 89
+ 1821 1
= 1826 5
imp 1827 89
all 1828
imp 1829 89
imp 1830 1789
imp 1825 1831
+ 153 51
spec 1805 1833 1808
spec 1832 1806 1834
= 1807 1833
= 1122 1
imp 1837 1789
spec 115 1807 1168
spec 1838 1833 1839
* 5 117
+ 51 1841
= 1 1811
= 1811 1
+ 1841 51
* 17 132
+ 1846 1
+ 1 1846
= 1847 1848
spec 15 1841 1168
spec 1849 51 1850
+ 1 51
= 1811 1852
* 132 1
* 1 132
= 1854 1855
spec 66 117 1168
spec 1856 5 1857
refl 1833
law 1859
subst 1853 153 1841 1858 1860
subst 1844 1845 1842 1851 1861
subst 1843 1833 1842 1862 1860
s 1841
+ 1846 51
= 1 1865
= 1865 1
+ 1841 0
s 1868
+ 1846 0
s 1870
= 1871 198
add0 1841
law 1873
refl 1869
law 1875
subst 1872 1868 1841 1874 1876
addS 1841 0
law 1878
subst 1867 1869 1864 1877 1879
refl 1845
law 1881
subst 1866 1845 1864 1880 1882
= 1122 198
refl 1807
law 1885
subst 1884 153 1841 1858 1886
subst 1837 1864 1845 1883 1887
subst 1837 1845 1842 1851 1888
subst 1837 1842 1833 1863 1889
mp 1836 1840 1890
mp 1820 1835 1891
+ 151 17
+ 1893 1
= 1894 1763
imp 1895 89
all 1896
imp 1897 89
= 1812 1893
imp 1899 89
all 1900
imp 1901 89
+ 1773 117
= 1826 1903
imp 1904 89
all 1905
imp 1906 89
+ 1903 1
= 1908 5
imp 1909 89
all 1910
imp 1911 89
imp 1912 1830
imp 1907 1913
+ 1792 51
+ 1915 1
= 1916 17
imp 1917 89
all 1918
imp 1919 89
= 1916 5
imp 1921 89
all 1922
imp 1923 89
imp 113 1924
imp 1920 1925
all 1926
+ 153 5
spec 130 1833 1168
spec 1927 1928 1929
spec 1914 1806 1930
= 152 151
imp 1932 89
all 1933
imp 1934 89
+ 1773 1
= 1936 1773
imp 1937 89
all 1938
imp 1939 89
+ 1773 5
= 1826 1941
imp 1942 89
all 1943
imp 1944 89
imp 305 1945
imp 1940 1946
+ 1792 1
= 1948 1792
imp 1949 89
all 1950
imp 1951 89
+ 1792 17
+ 1953 1
+ 1792 5
= 1954 1955
imp 1956 89
all 1957
imp 1958 89
imp 113 1959
imp 1952 1960
all 1961
* 580 425
+ 1963 1
= 1964 117
imp 1965 89
all 1966
imp 1967 89
+ 1963 17
+ 1969 1
= 1970 140
imp 1971 89
all 1972
imp 1973 89
imp 113 1974
imp 1968 1975
all 1976
all 1977
spec 149 153 1168
spec 1978 153 1979
spec 1962 51 1980
spec 1947 5 1981
spec 97 153 1168
mp 1935 1982 1983
mp 301 1984 1168
mp 1902 1931 1985
= 1928 1806
= 1893 1
imp 1988 1912
spec 115 1928 1168
spec 1989 1806 1990
+ 5 1841
= 1 1763
= 1763 1
+ 51 117
* 1995 5
+ 51 132
* 1997 17
= 1998 1
+ 223 153
+ 1512 151
= 2001 1
+ 5 153
+ 17 151
= 2004 25
refl 2003
law 2006
subst 2005 153 1841 1858 2007
+ 1 151
= 2001 2009
refl 2000
law 2011
subst 2010 223 5 1485 2012
subst 2002 2003 1992 2008 2013
* 1997 1
+ 55 1854
= 2015 2016
+ 51 5
* 2018 1
+ 55 59
= 2019 2020
all 2021
spec 80 51 1168
spec 2022 117 2023
spec 2017 5 2024
subst 1999 2000 1992 2014 2025
* 1 17
= 1763 2027
= 622 1
+ 117 51
+ 1 132
= 133 2031
spec 15 117 1168
spec 2032 51 2033
+ 132 51
= 1 2035
= 2035 1
+ 117 0
s 2038
+ 132 0
s 2040
= 2041 198
add0 117
law 2043
refl 2039
law 2045
subst 2042 2038 117 2044 2046
addS 117 0
law 2048
subst 2037 2039 359 2047 2049
refl 2030
law 2051
subst 2036 2030 359 2050 2052
subst 2029 2030 1995 2034 2053
refl 1806
law 2055
subst 2028 359 1995 2054 2056
subst 1994 1996 1992 2026 2057
subst 1993 1806 1992 2058 2056
+ 1841 5
spec 1849 5 1850
= 1893 42
refl 1928
law 2063
subst 2062 153 1841 1858 2064
subst 1988 2060 1992 2061 2065
subst 1988 1992 1806 2059 2066
mp 1987 1991 2067
mp 1898 1986 2068
mp 1816 1892 2069
mp 1772 1810 2070
= 1202 132
imp 2072 89
all 2073
imp 2074 89
* 132 5
= 1781 2076
imp 2077 89
all 2078
imp 2079 89
imp 126 2080
imp 2075 2081
+ 834 1
= 2083 425
imp 2084 89
all 2085
imp 2086 89
* 834 17
+ 2088 1
* 425 5
= 2089 2090
imp 2091 89
all 2092
imp 2093 89
imp 113 2094
imp 2087 2095
all 2096
+ 1234 1
= 2098 117
imp 2099 89
all 2100
imp 2101 89
* 1234 17
+ 2103 1
= 2104 153
imp 2105 89
all 2106
imp 2107 89
imp 113 2108
imp 2102 2109
all 2110
all 2111
spec 162 359 1168
spec 2112 17 2113
spec 2097 5 2114
spec 2082 1 2115
mp 1121 2116 1168
mp 113 2117 1168
mp 1768 2071 2118
intro 2119
intro 2120
intro 2121
gen 2122
gen 2123
gen 2124
gen 2125
mp 1134 1762 2126
intro 2127
imp 209 89
spec 620 1 1168
spec 619 5 2130
mp 2129 2131 1168
mp 191 1168 2132
intro 2133
dne 2134
intro 2135
gen 2136
gen 2137
mp 1117 2128 2138
intro 2139
imp 197 126
imp 1056 2141
spec 886 5 1168
spec 2142 1 2143
= 1202 1236
imp 2145 89
all 2146
imp 2147 89
+ 1241 425
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 1233 2157
imp 2158 89
imp 2159 89
imp 237 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 1158 1056
imp 2168 2169
imp 1261 883
imp 1357 2171
all 2172
imp 1401 1097
all 2174
all 2175
imp 1365 2176
spec 1102 117 1168
spec 2177 17 2178
mp 137 2179 1168
spec 2173 5 2180
spec 2170 1 2181
mp 1096 2182 1168
mp 975 2183 1168
mp 883 2144 2184
= 0 1
imp 2186 89
imp 305 2187
spec 194 0 1168
spec 2188 1 2189
spec 1549 1 1550
mp 975 2191 1168
mp 305 2190 2192
= 1 5
refl 1
law 2195
subst 2194 1 0 1168 2196
mp 2186 2193 2197
intro 2198
mp 197 2185 2199
intro 2200
intro 2201
gen 2202
gen 2203
intro 2204
gen 2205
gen 2206
mp 1113 2140 2207
intro 2208
imp 941 305
all 2210
imp 1105 2211
all 2212
imp 914 305
all 2214
ind 1105
spec 916 1 1168
mp 914 2217 1168
subst 2194 1 51 2218 2196
spec 296 0 1168
subst 305 51 1 2219 2220
intro 2221
gen 2222
mp 2215 2216 2223
= 726 1570
imp 2225 89
all 2226
imp 2227 89
+ 1575 117
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 1564 2237
imp 2238 89
imp 2239 89
imp 237 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
= 5 364
imp 2249 89
imp 1158 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2248 2255
spec 985 5 1168
spec 2256 1 2257
mp 941 2258 1168
= 1 17
refl 5
law 2261
subst 2260 5 976 1168 2262
= 292 359
imp 2264 89
all 2265
imp 2266 89
= 292 622
imp 2268 89
all 2269
imp 2270 89
= 292 629
imp 2272 89
all 2273
imp 2274 89
imp 305 2275
imp 2271 2276
spec 312 173 1168
spec 2277 1 2278
spec 296 17 1168
mp 2267 2279 2280
spec 1549 1 1168
mp 975 2282 1168
mp 305 2281 2283
subst 305 976 5 2263 2284
intro 2285
mp 977 1168 1168
intro 2287
intro 2288
mp 979 1168 2289
intro 2290
dne 2291
mp 977 2286 2292
intro 2293
mp 975 1168 1168
intro 2295
intro 2296
mp 979 1168 2297
intro 2298
dne 2299
mp 975 2294 2300
intro 2301
mp 980 2302 1168
mp 301 1168 2303
intro 2304
gen 2305
mp 982 2259 2306
intro 2307
dne 2308
intro 2309
gen 2310
intro 2311
gen 2312
mp 2213 2224 2313
mp 1106 2209 2314
intro 2315
+ 784 425
= 174 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 276
all 2322
all 2323
+ 580 117
s 2325
* 2326 5
s 2327
= 623 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 132
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2324 2342
imp 2343 89
imp 2344 89
imp 237 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
+ 1288 573
= 174 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 276
all 2359
all 2360
+ 751 132
s 2362
* 2363 5
s 2364
= 726 2365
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
imp 2361 2379
imp 2380 89
imp 2381 89
imp 237 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1854 5
imp 2391 89
all 2392
imp 2393 89
imp 2390 2394
+ 1366 573
= 174 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 276
all 2401
all 2402
+ 784 132
s 2404
* 2405 5
s 2406
= 726 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 117
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2403 2421
imp 2422 89
imp 2423 89
imp 237 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 425 1
= 2433 5
imp 2434 89
all 2435
imp 2436 89
imp 2432 2437
all 2438
v n12
+ 2440 573
= 174 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 276
all 2446
all 2447
+ 1288 132
s 2449
* 2450 5
s 2451
= 726 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 117
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
imp 2465 89
imp 2448 2466
imp 2467 89
imp 2468 89
imp 237 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1056
all 2478
all 2479
imp 1323 2480
spec 1061 132 1168
spec 2481 17 2482
mp 2168 2483 1168
spec 2439 1 2484
spec 2395 5 2485
imp 572 276
all 2487
all 2488
s 1806
= 1202 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 425
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2489 2504
imp 2505 89
imp 2506 89
imp 237 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 1 536
refl 133
law 2517
subst 2516 133 117 1168 2518
subst 2515 117 133 2519 1168
mp 2353 2486 2520
mp 318 1168 2521
intro 2522
gen 2523
mp 136 1168 2524
intro 2525
dne 2526
intro 2527
intro 2528
gen 2529
gen 2530
intro 2531
gen 2532
gen 2533
mp 1103 2316 2534
intro 2535
+ 751 834
= 174 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 276
all 2542
all 2543
+ 573 622
s 2545
* 2546 5
s 2547
= 726 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 117
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
imp 2544 2562
imp 2563 89
imp 2564 89
imp 237 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 1056
all 2574
imp 1058 2575
all 2576
+ 580 0
= 174 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 276
all 2583
all 2584
+ 425 0
s 2586
* 2587 5
s 2588
= 726 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 117
= 17 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
imp 2602 89
imp 2585 2603
imp 2604 89
imp 2605 89
imp 237 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 883
all 2615
ind 1058
= 17 1
imp 2618 1056
spec 889 5 1168
spec 2619 1 2620
imp 1158 2618
imp 1226 2622
imp 1261 109
imp 1287 2624
all 2625
spec 1014 17 1168
spec 2626 5 2627
spec 2623 1 2628
mp 1010 2629 1168
= 623 2490
imp 2631 89
all 2632
imp 2633 89
+ 2495 132
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 2642 89
imp 2489 2643
imp 2644 89
imp 2645 89
imp 237 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
+ 17 0
add0 17
law 2656
subst 2654 2655 17 2657 1168
mp 975 2630 2658
mp 109 2621 2659
intro 2660
gen 2661
mp 2616 2617 2662
+ 784 580
= 174 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 276
all 2669
all 2670
+ 580 425
s 2672
* 2673 5
s 2674
= 726 2675
imp 2676 89
all 2677
imp 2678 89
* 1 2675
+ 2680 117
= 17 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2679 2686
imp 2687 89
imp 2688 89
imp 2671 2689
imp 2690 89
imp 2691 89
imp 237 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
s 138
* 2701 1
= 5 2702
imp 2703 89
imp 2700 2704
imp 2705 89
imp 2706 89
all 2707
s 1016
= 174 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 276
all 2714
all 2715
s 1025
* 2717 5
s 2718
= 726 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 117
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
imp 237 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
s 2664
= 174 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 276
all 2750
all 2751
s 2673
* 2753 5
s 2754
= 726 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 117
= 17 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
imp 2768 89
imp 2752 2769
imp 2770 89
imp 2771 89
imp 237 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
+ 1288 751
= 174 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 276
all 2786
all 2787
* 2709 5
s 2789
= 726 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 117
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2788 2804
imp 2805 89
imp 2806 89
imp 237 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
+ 425 117
s 2816
* 2817 1
= 5 2818
imp 2819 89
imp 2815 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2780 2825
spec 985 140 1168
spec 2826 1 2827
+ 117 6
s 140
+ 132 173
= 2831 1
+ 5 117
+ 51 2833
= 1 2701
= 2701 1
+ 2833 51
+ 17 132
+ 2838 51
= 2839 1
+ 5 1995
+ 17 292
+ 51 25
= 2842 2843
+ 117 8
+ 5 118
= 2845 2846
all 2847
spec 34 5 1168
spec 2848 51 2849
spec 2844 117 2850
+ 5 2030
+ 17 2035
= 2853 25
refl 2852
law 2855
subst 2854 2030 1995 2034 2856
+ 2838 1
+ 17 133
= 2858 2859
= 164 2845
all 2861
spec 23 5 1168
spec 2862 117 2863
spec 2860 51 2864
subst 2840 2852 2841 2857 2865
subst 2840 2841 2834 2851 2866
s 2833
= 1 2839
+ 2833 0
s 2870
+ 2838 0
s 2872
= 2873 198
add0 2833
law 2875
refl 2871
law 2877
subst 2874 2870 2833 2876 2878
addS 2833 0
law 2880
subst 2840 2871 2868 2879 2881
refl 2837
law 2883
subst 2869 2837 2868 2882 2884
= 2701 198
spec 2032 5 2033
refl 2830
law 2888
subst 2886 140 2833 2887 2889
subst 2836 2868 2837 2885 2890
subst 2836 2837 2834 2867 2891
subst 2835 2830 2834 2892 2889
+ 117 2018
+ 51 17
+ 132 2895
= 2896 1
+ 51 140
+ 51 138
= 2899 292
refl 2898
law 2901
subst 2900 140 2833 2887 2902
+ 132 292
+ 51 133
= 2904 2905
+ 425 8
+ 5 1361
= 2907 2908
all 2909
spec 34 117 1168
spec 2910 51 2911
spec 2906 5 2912
subst 2897 2898 2834 2903 2913
= 2831 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1168
spec 2918 51 2919
+ 17 51
= 1 2921
= 2921 1
+ 5 0
s 2924
s 2655
= 2926 198
add0 5
law 2928
refl 2925
law 2930
subst 2927 2924 5 2929 2931
addS 5 0
law 2933
subst 2923 2925 6 2932 2934
refl 2917
law 2936
subst 2922 2917 6 2935 2937
subst 2916 2917 2018 2920 2938
refl 2829
law 2940
subst 2915 6 2018 2939 2941
subst 2832 2894 2834 2914 2942
subst 2832 2834 2830 2893 2943
subst 2654 2829 2830 2944 1168
mp 2744 2828 2945
= 1854 17
imp 2947 89
all 2948
imp 2949 89
subst 2260 5 2702 1168 2262
* 1 2701
* 5 2817
= 2953 1
+ 2027 1855
+ 1 2955
* 2817 5
= 1 2957
= 2957 1
+ 51 2838
* 2960 1
+ 117 425
+ 51 2962
* 2963 5
= 2964 1
* 2838 1
+ 55 2966
* 2962 5
+ 223 2968
= 2969 1
+ 1 2966
+ 5 2968
= 2972 8
= 2968 1
+ 70 1854
+ 153 2090
= 2976 1
+ 2027 1854
+ 1841 2090
+ 1841 1
= 2979 2980
* 1 425
= 2433 2982
spec 66 132 1168
spec 2983 1 2984
refl 2978
law 2986
subst 2981 1854 1855 2985 2987
+ 1 2090
= 2976 2989
* 1 117
= 314 2991
spec 66 17 1168
spec 2992 1 2993
refl 2975
law 2995
subst 2990 70 2027 2994 2996
subst 2977 2978 2955 2988 2997
* 2962 1
+ 314 2433
= 2999 3000
+ 132 5
* 3002 1
+ 1854 59
= 3003 3004
all 3005
spec 80 17 1168
spec 3006 132 3007
spec 3001 1 3008
subst 2974 2975 2955 2998 3009
refl 2971
law 3011
subst 2973 2966 2955 3010 3012
+ 1 2968
= 2969 3014
spec 56 1 1168
refl 2967
law 3017
subst 3015 55 1 3016 3018
subst 2970 2971 2956 3013 3019
* 2963 1
+ 55 2999
= 3021 3022
spec 2022 2838 2023
spec 3023 1 3024
subst 2965 2967 2956 3020 3025
= 2957 64
= 2817 1
+ 2962 51
= 3029 1
+ 17 1997
+ 117 292
+ 51 118
= 3032 3033
+ 132 8
+ 5 133
= 3035 3036
all 3037
spec 34 17 1168
spec 3038 51 3039
spec 3034 132 3040
+ 425 51
+ 117 3042
= 3043 118
+ 1 425
= 1361 3045
spec 15 132 1168
spec 3046 51 3047
refl 2853
law 3049
subst 3044 2035 1997 3048 3050
+ 2962 1
+ 117 1361
= 3052 3053
+ 3002 1
= 3055 3035
all 3056
spec 23 17 1168
spec 3057 132 3058
spec 3054 51 3059
subst 3030 2853 3031 3051 3060
subst 3030 3031 2960 3041 3061
s 2838
= 1 3029
+ 2962 0
s 3065
= 3066 198
add0 2838
law 3068
refl 2873
law 3070
subst 3067 2872 2838 3069 3071
addS 2838 0
law 3073
subst 3030 2873 3063 3072 3074
refl 2839
law 3076
subst 3064 2839 3063 3075 3077
= 2817 198
spec 3046 17 3047
refl 2701
law 3081
subst 3079 138 2838 3080 3082
subst 3028 3063 2839 3078 3083
subst 3028 2839 2960 3062 3084
refl 2702
law 3086
subst 3027 2701 2960 3085 3087
subst 2959 2961 2956 3026 3088
subst 2958 2702 2956 3089 3087
* 1 2960
* 5 2963
= 3092 1
* 1 2838
+ 52 3094
* 5 51
* 5 2962
+ 3096 3097
= 3098 1
+ 1 3094
+ 5 3097
= 3101 8
* 5 118
+ 1841 59
= 3103 3104
spec 74 1 1168
spec 73 17 3106
spec 3105 132 3107
refl 3100
law 3109
subst 3102 3094 2955 3108 3110
+ 1 3097
= 3098 3112
spec 53 1 1168
refl 3095
law 3115
subst 3113 52 1 3114 3116
subst 3099 3100 2956 3111 3117
* 5 292
+ 3096 59
= 3119 3120
spec 73 51 3106
spec 3121 2838 3122
subst 3093 3095 2956 3118 3123
= 2953 59
refl 2952
law 3126
subst 3125 2701 2960 3085 3127
subst 2954 3091 2956 3124 3128
subst 2954 2956 2702 3090 3129
= 2433 17
imp 3131 89
all 3132
imp 3133 89
= 2433 69
imp 3135 89
all 3136
imp 3137 89
imp 3134 3138
* 573 1
= 3140 17
imp 3141 89
all 3142
imp 3143 89
= 3140 69
imp 3145 89
all 3146
imp 3147 89
imp 3144 3148
all 3149
spec 325 117 1168
spec 3150 1 3151
spec 3139 2701 3152
imp 2815 2437
spec 3154 1 1168
mp 2700 3155 1168
mp 2394 3153 3156
subst 2437 2952 2702 3130 3157
subst 2437 2702 5 2951 3158
intro 3159
mp 2703 1168 1168
intro 3161
intro 3162
mp 2705 1168 3163
intro 3164
dne 3165
mp 2703 3160 3166
intro 3167
mp 2700 1168 1168
intro 3169
intro 3170
mp 2705 1168 3171
intro 3172
dne 3173
mp 2700 3168 3174
intro 3175
mp 2706 3176 1168
mp 2950 1168 3177
intro 3178
gen 3179
mp 2708 2946 3180
intro 3181
dne 3182
intro 3183
gen 3184
intro 3185
gen 3186
mp 2577 2663 3187
intro 3188
gen 3189
gen 3190
mp 1062 2536 3191
intro 3192
= 623 1570
imp 3194 89
all 3195
imp 3196 89
+ 1575 132
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
imp 3205 89
imp 1564 3206
imp 3207 89
imp 3208 89
imp 237 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 2248 109
imp 3217 3218
all 3219
all 3220
imp 1014 3221
all 3222
= 623 224
imp 3224 89
all 3225
imp 3226 89
+ 229 132
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 89
imp 279 3236
imp 3237 89
imp 3238 89
imp 237 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 914 109
imp 3247 3248
all 3249
all 3250
ind 1014
spec 916 5 1168
mp 3247 3253 1168
subst 2618 51 1 2219 3254
intro 3255
intro 3256
gen 3257
gen 3258
mp 3251 3252 3259
= 17 364
imp 3261 89
imp 1158 3262
imp 3263 89
imp 3264 89
all 3265
= 726 1608
imp 3267 89
all 3268
imp 3269 89
+ 1613 117
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 3278 89
imp 1602 3279
imp 3280 89
imp 3281 89
imp 237 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
= 5 632
imp 3291 89
imp 1261 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3290 3297
spec 985 17 1168
spec 3298 5 3299
mp 3217 3300 1168
= 17 632
imp 3302 89
imp 1261 3303
imp 3304 89
imp 3305 89
all 3306
= 623 1608
imp 3308 89
all 3309
imp 3310 89
+ 1613 132
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3311 3317
imp 3318 89
imp 3319 89
imp 1602 3320
imp 3321 89
imp 3322 89
imp 237 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
= 726 1645
imp 3332 89
all 3333
imp 3334 89
+ 1650 117
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 1642 3344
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
* 624 1
= 5 3356
imp 3357 89
imp 1323 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3355 3363
spec 985 117 1168
spec 3364 5 3365
mp 3331 3366 1168
= 117 17
= 132 1
* 624 17
= 3370 1
= 1 117
mp 3302 1168 1168
intro 3373
intro 3374
mp 3304 1168 3375
intro 3376
dne 3377
refl 17
law 3379
subst 3372 17 632 3378 3380
= 3370 3356
= 1202 1298
imp 3383 89
all 3384
imp 3385 89
+ 1303 425
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 1295 3395
imp 3396 89
imp 3397 89
imp 237 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 1323 2618
imp 3406 3407
= 726 1376
imp 3409 89
all 3410
imp 3411 89
+ 1381 117
= 17 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
imp 3420 89
imp 1373 3421
imp 3422 89
imp 3423 89
imp 237 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 109
imp 1401 3433
all 3434
spec 3435 5 1168
spec 3408 1 3436
= 117 629
imp 3438 89
imp 1287 3439
mp 1287 1168 1168
intro 3441
intro 3442
mp 3440 1168 3443
intro 3444
dne 3445
mp 1287 3437 3446
mp 1261 1168 1168
intro 3448
intro 3449
mp 3304 1168 3450
intro 3451
dne 3452
mp 1261 3447 3453
refl 629
law 3455
subst 3382 5 1 3454 3456
subst 3371 632 17 3381 3457
mp 3438 1168 1168
intro 3459
intro 3460
mp 3440 1168 3461
intro 3462
dne 3463
subst 3369 629 17 3458 3464
mp 3368 1168 3465
intro 3466
gen 3467
mp 3307 3367 3468
intro 3469
dne 3470
mp 37 1168 3471
intro 3472
gen 3473
mp 3266 3301 3474
intro 3475
dne 3476
intro 3477
intro 3478
gen 3479
gen 3480
intro 3481
gen 3482
mp 3223 3260 3483
mp 1015 3193 3484
intro 3485
imp 3266 89
= 117 632
imp 3488 89
imp 1261 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
s 3370
= 7 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 5
= 117 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
all 3509
= 425 249
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 247 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
all 3520
spec 396 5 1168
spec 3521 1 3522
spec 394 117 3523
= 132 3356
imp 3525 89
imp 1323 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
spec 3529 1 1168
= 132 230
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 228 3537
imp 3538 89
= 573 249
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 247 3544
imp 3545 89
= 573 268
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 266 3551
imp 3552 89
imp 3546 3553
imp 1066 3554
all 3555
all 3556
= 174 1071
imp 3558 89
all 3559
imp 3560 89
+ 1076 17
= 132 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3561 3567
imp 3568 89
imp 3569 89
imp 3557 3570
imp 3571 89
imp 3572 89
imp 3539 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
spec 1259 17 1168
= 222 1513
imp 3580 89
all 3581
imp 3582 89
* 1 1513
+ 3584 51
= 117 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
* 260 132
s 3593
= 259 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 257
= 425 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 808 3607
imp 945 3608
all 3609
all 3610
imp 3611 3509
imp 3612 89
imp 3613 89
imp 3592 3614
imp 3615 89
spec 3576 5 1168
mp 3592 1168 1168
= 726 1296
imp 3619 89
all 3620
imp 3621 89
= 7 445
imp 3623 89
all 3624
imp 3625 89
* 1 445
+ 3627 5
= 573 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
+ 2490 1
s 359
* 3637 425
s 3638
= 3636 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 1806
= 573 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3635 3652
imp 3622 3653
* 260 573
s 3655
= 259 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 257
= 580 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
imp 589 3669
imp 1639 3670
all 3671
spec 3672 5 1168
spec 3654 1 3673
+ 580 1
= 3675 1234
imp 3676 89
all 3677
imp 3678 89
= 726 751
imp 3680 89
all 3681
imp 3682 89
+ 751 1
= 3684 5
imp 3685 89
all 3686
imp 3687 89
imp 3688 1185
imp 3683 3689
spec 1198 573 1199
spec 3690 834 3691
mp 945 3692 1168
spec 107 573 1168
mp 3679 3693 3694
mp 1561 3674 3695
mp 808 3696 1168
intro 3697
intro 3698
gen 3699
gen 3700
mp 3611 1168 3701
mp 3508 3702 1168
intro 3703
mp 3613 3618 3704
intro 3705
mp 3616 3617 3706
intro 3707
mp 3578 3579 3708
intro 3709
mp 1261 1168 3710
+ 950 1
* 1568 17
s 3713
= 3712 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 949
= 117 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
= 623 3714
imp 3728 89
all 3729
imp 3730 89
+ 3719 132
= 117 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
* 1606 117
s 3740
= 1202 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 425
= 132 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
= 7 3741
imp 3755 89
all 3756
imp 3757 89
+ 3746 5
= 132 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 3369
imp 3754 3767
* 1643 132
s 3769
= 174 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 17
= 425 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
= 7 3770
imp 3784 89
all 3785
imp 3786 89
+ 3775 5
= 425 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
imp 3795 109
imp 3783 3796
all 3797
= 174 445
imp 3799 89
all 3800
imp 3801 89
+ 3627 17
= 573 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3802 3808
imp 3809 89
imp 3635 109
imp 3810 3811
all 3812
all 3813
= 580 523
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 521 3819
imp 3820 89
= 580 678
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 677 3826
imp 3827 89
imp 3828 109
imp 3821 3829
all 3830
all 3831
all 3832
spec 691 17 1168
spec 3833 5 3834
spec 3814 622 3835
spec 3798 117 3836
spec 3768 632 3837
mp 3739 3838 1168
= 1202 624
imp 3840 89
all 3841
imp 3842 89
= 2083 834
imp 3844 89
all 3845
imp 3846 89
= 7 1720
imp 3848 89
all 3849
imp 3850 89
* 1 1720
+ 3852 5
= 132 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
+ 1071 1
= 3861 3741
imp 3862 89
all 3863
imp 3864 89
+ 3746 1070
= 132 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 3860 3873
imp 3847 3874
imp 1561 3608
all 3876
spec 3877 132 1168
spec 3875 1 3878
spec 97 622 1168
mp 3843 3879 3880
mp 3508 3881 1168
mp 3727 3839 3882
mp 3488 3711 3883
intro 3884
mp 3491 3532 3885
intro 3886
mp 3531 1168 3887
intro 3888
gen 3889
mp 3510 3524 3890
intro 3891
dne 3892
intro 3893
mp 929 1168 1168
intro 3895
intro 3896
mp 931 1168 3897
intro 3898
dne 3899
mp 929 3894 3900
intro 3901
mp 841 1168 1168
intro 3903
intro 3904
mp 931 1168 3905
intro 3906
dne 3907
mp 841 3902 3908
intro 3909
mp 932 1168 1168
intro 3911
intro 3912
mp 934 1168 3913
intro 3914
dne 3915
mp 932 3910 3916
intro 3917
mp 237 1168 1168
intro 3919
intro 3920
mp 934 1168 3921
intro 3922
dne 3923
mp 237 3918 3924
intro 3925
mp 935 3926 1168
mp 3494 1168 3927
intro 3928
gen 3929
mp 937 1168 3930
intro 3931
dne 3932
mp 3487 1168 3933
intro 3934
gen 3935
mp 940 1168 3936
intro 3937
dne 3938
intro 3939
gen 3940
gen 3941
mp 986 3486 3942
intro 3943
= 5 51
= 17 51
= 623 1513
imp 3947 89
all 3948
imp 3949 89
+ 3584 132
= 117 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
= 7 1513
imp 3959 89
all 3960
imp 3961 89
+ 3584 5
= 117 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
= 117 1
imp 3970 3971
imp 3958 3972
= 174 1499
imp 3974 89
all 3975
imp 3976 89
* 1 1499
+ 3978 17
= 132 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
= 7 1499
imp 3987 89
all 3988
imp 3989 89
+ 3978 5
= 132 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 109
imp 3986 3999
all 4000
= 573 523
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 521 4006
imp 4007 89
= 573 678
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 677 4013
imp 4014 89
imp 4015 109
imp 4008 4016
all 4017
all 4018
all 4019
spec 691 5 1168
spec 4020 1 4021
spec 689 0 4022
spec 4001 17 4023
spec 3973 51 4024
mp 902 4025 1168
mp 237 4026 1168
intro 4027
mp 902 1168 1168
intro 4029
intro 4030
mp 904 1168 4031
intro 4032
dne 4033
mp 902 4028 4034
intro 4035
mp 279 1168 1168
intro 4037
intro 4038
mp 904 1168 4039
intro 4040
dne 4041
mp 279 4036 4042
intro 4043
mp 905 1168 1168
intro 4045
intro 4046
mp 907 1168 4047
intro 4048
dne 4049
mp 905 4044 4050
intro 4051
mp 907 1168 3921
intro 4053
dne 4054
mp 237 4052 4055
intro 4056
mp 908 4057 1168
mp 3946 1168 4058
intro 4059
gen 4060
mp 910 1168 4061
intro 4062
dne 4063
mp 3945 1168 4064
intro 4065
gen 4066
mp 913 1168 4067
intro 4068
dne 4069
intro 4070
gen 4071
mp 917 3944 4072
intro 4073
spec 92 5 1168
subst 1056 5 1 1168 4075
intro 4076
gen 4077
gen 4078
mp 890 4074 4079
intro 4080
+ 153 1
= 4082 17
imp 4083 89
all 4084
imp 4085 89
= 118 153
imp 4087 89
all 4088
imp 4089 89
= 133 151
imp 4091 89
all 4092
imp 4093 89
= 152 5
imp 4095 89
all 4096
imp 4097 89
imp 4098 696
imp 4094 4099
= 1361 17
imp 4101 89
all 4102
imp 4103 89
imp 113 1365
imp 4104 4105
all 4106
spec 130 17 1168
spec 4107 70 4108
spec 4100 5 4109
= 133 2076
imp 4111 89
all 4112
imp 4113 89
imp 305 4114
spec 335 17 1168
spec 4115 1 4116
imp 2187 305
imp 102 4118
spec 215 0 1168
spec 4119 1 4120
spec 102 1 1168
mp 102 4121 4122
refl 0
law 4124
subst 196 0 1 1168 4125
mp 196 1168 4126
intro 4127
mp 2187 4123 4128
mp 305 4117 4129
mp 4090 4110 4130
= 153 1
imp 4132 4098
spec 115 70 1168
spec 4133 5 4134
mp 880 4135 1168
mp 4086 4131 4136
intro 4137
= 5 0
* 17 0
mul0 17
law 4141
= 153 314
refl 70
law 4144
subst 4143 1 0 1168 4145
subst 4132 4140 0 4142 4146
= 1 153
subst 4148 70 5 1168 4145
subst 2618 70 0 4147 4149
mp 4139 1168 4150
intro 4151
mp 197 4138 4152
mp 122 1168 4153
intro 4154
gen 4155
mp 882 1168 4156
intro 4157
dne 4158
intro 4159
intro 4160
gen 4161
gen 4162
mp 887 4081 4163
intro 4164
imp 941 89
all 4166
imp 4167 89
imp 878 4168
all 4169
imp 914 89
all 4171
imp 4172 89
ind 878
spec 4171 51 1168
mp 291 4175 1168
intro 4176
mp 4173 4174 4177
imp 2248 89
all 4179
imp 4180 89
spec 4179 58 1168
s 1776
+ 4183 1
= 4184 1570
imp 4185 89
all 4186
imp 4187 89
+ 1575 1776
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 89
imp 1564 4197
imp 4198 89
imp 4199 89
imp 237 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 975 4208
spec 874 5 1168
spec 4209 1 4210
mp 833 4211 1168
mp 872 4182 4212
intro 4213
mp 4181 1168 4214
intro 4215
gen 4216
mp 877 1168 4217
intro 4218
dne 4219
intro 4220
gen 4221
mp 4170 4178 4222
mp 879 4165 4223
intro 4224
= 7 442
imp 4226 89
all 4227
imp 4228 89
* 1 442
+ 4230 5
= 573 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
imp 4238 256
imp 1599 4239
all 4240
all 4241
imp 4242 89
imp 1621 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 589 256
imp 1639 4251
all 4252
all 4253
imp 4254 89
imp 3343 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 784 753
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 750 4268
imp 4269 89
imp 4270 256
imp 744 4271
all 4272
all 4273
imp 4274 89
imp 740 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
all 4283
all 4284
spec 776 5 1168
spec 4285 1 4286
spec 774 359 4287
spec 4263 1458 4288
* 1234 573
s 4290
+ 4291 1
= 4292 1645
imp 4293 89
all 4294
imp 4295 89
+ 1650 4290
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 89
imp 1642 4305
imp 4306 89
imp 4307 89
imp 237 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
* 1296 580
s 4317
+ 4318 1
= 4319 1684
imp 4320 89
all 4321
imp 4322 89
+ 1689 4317
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 4331 89
imp 1681 4332
imp 4333 89
imp 4334 89
imp 237 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
= 117 230
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 228 4348
imp 4349 89
= 425 268
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 266 4355
imp 4356 89
imp 3517 4357
imp 1639 4358
all 4359
all 4360
= 117 4297
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4296 4366
imp 4367 89
imp 4368 89
imp 4361 4369
imp 4370 89
imp 4371 89
imp 4350 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
spec 4341 5 1168
spec 4375 1 1168
= 222 1499
imp 4380 89
all 4381
imp 4382 89
+ 3978 51
= 132 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
= 292 834
imp 4392 89
all 4393
imp 4394 89
= 292 1234
imp 4396 89
all 4397
imp 4398 89
* 51 132
s 4400
= 7 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 5
= 425 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 3970
imp 4399 4415
spec 4241 0 1168
spec 4416 51 4417
spec 296 425 1168
mp 4395 4418 4419
mp 4391 4420 1168
mp 237 1168 4421
= 5 580
imp 4423 89
* 260 425
s 4425
= 259 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 257
= 573 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
+ 260 1
= 4440 1296
imp 4441 89
all 4442
imp 4443 89
+ 3637 1
= 4445 1374
imp 4446 89
all 4447
imp 4448 89
* 3637 573
s 4450
= 7 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 5
= 580 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
* 3637 132
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 425 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4464 4479
imp 4449 4480
imp 760 4238
imp 1678 4482
all 4483
spec 4484 6 1168
spec 4481 58 4485
= 4445 6
imp 4487 89
all 4488
imp 4489 89
imp 1185 4490
spec 180 6 1168
spec 4491 580 4492
mp 1066 4493 1168
mp 4444 4486 4494
= 726 784
imp 4496 89
all 4497
imp 4498 89
* 359 573
s 4500
= 7 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 5
= 580 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
= 3636 4451
imp 4515 89
all 4516
imp 4517 89
+ 4456 1806
= 580 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 4514 4526
imp 4499 4527
* 260 580
s 4529
= 259 4530
imp 4531 89
all 4532
imp 4533 89
* 1 4530
+ 4535 257
= 751 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4534 4541
imp 4542 89
imp 760 4543
imp 1292 4544
all 4545
spec 4546 5 1168
spec 4528 1 4547
mp 1066 4548 1168
all 4484
s 1366
= 174 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 794
all 4556
all 4557
= 726 1374
imp 4559 89
all 4560
imp 4561 89
imp 685 4514
imp 4562 4563
imp 4558 4564
s 2440
= 174 4566
imp 4567 89
all 4568
imp 4569 89
* 173 784
s 4571
= 7 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 5
= 1288 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 760
imp 4570 4586
all 4587
all 4588
imp 4238 760
imp 1678 4590
imp 4589 4591
all 4592
* 173 1288
s 4594
= 7 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 5
= 1366 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
imp 4608 793
imp 572 4609
all 4610
all 4611
imp 589 793
imp 801 4613
imp 4612 4614
all 4615
all 4616
* 173 1366
s 4618
= 7 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 5
= 2440 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
= 1288 582
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 579 4637
imp 4638 89
imp 4632 4639
imp 572 4640
all 4641
all 4642
= 751 704
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 702 4648
imp 4649 89
imp 4650 4585
imp 801 4651
imp 4643 4652
all 4653
all 4654
all 4655
* 173 2440
s 4657
= 7 4658
imp 4659 89
all 4660
imp 4661 89
v n13
* 1 4658
+ 4664 5
= 4663 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4662 4670
imp 4671 89
imp 4672 589
imp 572 4673
all 4674
all 4675
imp 808 4608
imp 801 4677
imp 4676 4678
all 4679
all 4680
all 4681
all 4682
v n14
= 4684 786
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 783 4689
imp 4690 89
imp 4691 589
imp 572 4692
all 4693
all 4694
= 2440 582
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 579 4700
imp 4701 89
imp 808 4702
imp 801 4703
imp 4695 4704
all 4705
all 4706
all 4707
all 4708
all 4709
spec 817 425 1168
spec 4710 132 4711
spec 4683 117 4712
spec 4656 17 4713
spec 4617 1234 4714
spec 4593 5 4715
spec 4565 1 4716
mp 4550 4717 1168
mp 1599 4718 1168
mp 256 4719 1168
mp 4238 4549 4720
mp 4439 4495 4721
intro 4722
= 25 751
imp 4724 89
all 4725
imp 4726 89
imp 2618 89
imp 4728 1185
imp 126 4729
spec 215 5 1168
spec 4730 580 4731
= 726 6
imp 4733 89
all 4734
imp 4735 89
imp 4736 126
spec 328 5 1168
spec 4737 580 4738
mp 1599 4739 1168
mp 4727 4732 4740
mp 4424 4741 1168
mp 1066 4723 4742
mp 275 1168 4743
intro 4744
* 6 17
s 4746
+ 4747 1
s 6
* 4749 132
s 4750
= 4748 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 4746
= 425 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
subst 2260 5 580 1168 2262
+ 1376 1
s 1374
* 4767 132
s 4768
= 4766 4769
imp 4770 89
all 4771
imp 4772 89
* 1 4769
+ 4774 1375
= 425 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4773 4780
imp 4781 89
* 1296 117
s 4783
= 7 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 5
= 132 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
= 2098 4784
imp 4798 89
all 4799
imp 4800 89
+ 4789 580
= 132 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
+ 1296 1
* 1374 132
s 4811
= 4810 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 751
= 425 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
= 7 4812
imp 4826 89
all 4827
imp 4828 89
+ 4817 5
= 425 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
= 580 1
imp 4837 4838
imp 4825 4839
* 1674 425
s 4841
= 174 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 573 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 7 4842
imp 4856 89
all 4857
imp 4858 89
+ 4847 5
= 573 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 109
imp 4855 4868
all 4869
= 174 4501
imp 4871 89
all 4872
imp 4873 89
+ 4506 17
= 580 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4874 4880
imp 4881 89
imp 4514 109
imp 4882 4883
all 4884
all 4885
= 751 523
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 521 4891
imp 4892 89
= 751 678
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 677 4898
imp 4899 89
imp 4900 109
imp 4893 4901
all 4902
all 4903
all 4904
spec 691 117 1168
spec 4905 17 4906
spec 4886 580 4907
spec 4870 573 4908
spec 4840 1 4909
* 1296 425
s 4911
= 2098 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 580
= 573 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
= 4810 1296
imp 4926 89
all 4927
imp 4928 89
+ 1374 1
= 4930 1374
imp 4931 89
all 4932
imp 4933 89
* 1374 573
s 4935
= 7 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 5
= 580 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 4949 4837
imp 4934 4950
spec 4484 580 1168
spec 4951 573 4952
spec 97 1234 1168
mp 4929 4953 4954
mp 4925 4955 1168
mp 4809 4910 4956
= 174 486
imp 4958 89
all 4959
imp 4960 89
* 1 486
+ 4962 17
= 425 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
subst 4970 5 580 1168 1168
mp 4797 4957 4971
subst 4782 573 1 4972 1168
subst 4764 580 5 4765 4973
mp 275 1168 4974
intro 4975
mp 4424 4745 4976
intro 4977
dne 4978
intro 4979
intro 4980
gen 4981
gen 4982
mp 1602 1168 4983
mp 1621 4984 1168
intro 4985
mp 1624 4422 4986
intro 4987
mp 1627 4379 4988
intro 4989
mp 4377 4378 4990
intro 4991
intro 4992
mp 4242 1168 1168
intro 4994
intro 4995
mp 4244 1168 4996
intro 4997
dne 4998
mp 4242 4993 4999
intro 5000
mp 1621 1168 1168
intro 5002
intro 5003
mp 4244 1168 5004
intro 5005
dne 5006
mp 1621 5001 5007
intro 5008
mp 4245 5009 1168
mp 4343 1168 5010
intro 5011
gen 5012
mp 4247 1168 5013
intro 5014
dne 5015
mp 4316 1168 5016
intro 5017
gen 5018
mp 4250 4289 5019
intro 5020
dne 5021
intro 5022
mp 740 1168 1168
intro 5024
intro 5025
mp 823 1168 5026
intro 5027
dne 5028
mp 740 5023 5029
intro 5030
mp 821 1168 1168
intro 5032
intro 5033
mp 823 1168 5034
intro 5035
dne 5036
mp 821 5031 5037
intro 5038
mp 824 1168 1168
intro 5040
intro 5041
mp 826 1168 5042
intro 5043
dne 5044
mp 824 5039 5045
intro 5046
mp 826 1168 3921
intro 5048
dne 5049
mp 237 5047 5050
intro 5051
mp 827 5052 1168
mp 1633 1168 5053
intro 5054
gen 5055
mp 829 1168 5056
intro 5057
dne 5058
mp 1595 1168 5059
intro 5060
gen 5061
mp 832 1168 5062
intro 5063
dne 5064
intro 5065
gen 5066
gen 5067
mp 875 4225 5068
intro 5069
* 359 580
s 5071
= 7 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 5
= 751 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
imp 5085 89
all 5086
imp 793 89
all 5088
imp 5089 89
= 1288 249
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 247 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
all 5100
spec 396 573 1168
spec 5101 425 5102
spec 5090 5 5103
= 174 5072
imp 5105 89
all 5106
imp 5107 89
+ 5077 17
= 751 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
* 622 751
s 5117
= 7 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 5
= 784 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
* 622 573
s 5132
= 174 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 17
= 580 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
= 7 5133
imp 5147 89
all 5148
imp 5149 89
+ 5138 5
= 580 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 109
imp 5146 5159
* 624 580
s 5161
= 174 5162
imp 5163 89
all 5164
imp 5165 89
* 1 5162
+ 5167 17
= 751 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5166 5173
imp 5174 89
= 7 5162
imp 5176 89
all 5177
imp 5178 89
+ 5167 5
= 751 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 109
imp 5175 5188
all 5189
* 359 751
s 5191
= 174 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 17
= 784 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 7 5192
imp 5206 89
all 5207
imp 5208 89
+ 5197 5
= 784 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 109
imp 5205 5218
all 5219
all 5220
= 1288 523
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 521 5226
imp 5227 89
= 1288 678
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 677 5233
imp 5234 89
imp 5235 109
imp 5228 5236
all 5237
all 5238
all 5239
spec 691 425 1168
spec 5240 132 5241
spec 5221 17 5242
spec 5190 1 5243
spec 5160 5 5244
= 623 425
imp 5246 89
all 5247
imp 5248 89
imp 5131 5158
imp 5249 5250
imp 744 4586
all 5252
spec 5253 17 1168
spec 5251 1 5254
mp 1411 5255 1168
mp 5085 5256 1168
mp 3635 5245 5257
mp 3810 5258 1168
subst 5131 1 5 5259 1168
mp 5116 1168 5260
intro 5261
gen 5262
mp 5087 5104 5263
intro 5264
dne 5265
intro 5266
intro 5267
intro 5268
gen 5269
gen 5270
gen 5271
gen 5272
gen 5273
gen 5274
gen 5275
mp 818 5070 5276
intro 5277
imp 424 344
imp 305 5279
all 5280
+ 425 17
+ 5282 1
= 5283 5
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
imp 5290 89
imp 305 5291
imp 5292 89
imp 5293 89
all 5294
+ 573 117
+ 5296 1
= 5297 5
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 347 5302
imp 5303 89
imp 5304 89
imp 305 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
spec 357 118 1168
spec 5310 5 5311
imp 793 256
imp 945 5313
all 5314
all 5315
imp 5316 89
imp 998 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 760 711
imp 744 5326
all 5327
all 5328
imp 5329 89
all 5330
= 8 425
imp 5332 89
all 5333
imp 5334 89
imp 5335 344
imp 305 5336
all 5337
+ 573 1
= 5339 5
imp 5340 89
all 5341
imp 5342 89
imp 793 711
imp 945 5344
all 5345
all 5346
imp 5347 89
all 5348
imp 5349 89
imp 5343 5350
imp 5338 5351
imp 305 5352
= 3675 5
imp 5354 89
all 5355
imp 5356 89
imp 4585 711
imp 572 5358
all 5359
all 5360
imp 5361 89
all 5362
imp 5363 89
imp 5357 5364
imp 347 5365
imp 305 5366
all 5367
= 1366 582
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 579 5373
imp 5374 89
imp 5375 711
imp 572 5376
all 5377
all 5378
imp 5379 89
all 5380
imp 5381 89
imp 3688 5382
imp 347 5383
imp 305 5384
all 5385
all 5386
spec 724 132 1168
spec 5387 117 5388
spec 5368 17 5389
spec 5353 1 5390
mp 305 5391 1168
mp 5281 5392 1168
= 1361 5282
imp 5394 89
all 5395
imp 5396 89
= 5339 5296
imp 5398 89
all 5399
imp 5400 89
imp 5301 5343
imp 5401 5402
= 3675 17
imp 5404 89
all 5405
imp 5406 89
imp 113 5357
imp 5407 5408
all 5409
spec 130 132 1168
spec 5410 3002 5411
spec 5403 1 5412
= 3002 3002
spec 5395 5 1168
refl 3002
law 5416
mp 5414 5415 5417
intro 5418
mp 5397 5413 5419
mp 5287 5420 1168
mp 1365 5393 5421
imp 4585 256
imp 1066 5423
all 5424
all 5425
imp 5426 89
imp 1214 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 623 4183
imp 5436 89
all 5437
imp 5438 89
* 1 4183
+ 5440 132
= 5 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
= 132 4231
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 4229 5453
imp 5454 89
= 117 4231
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 4229 5460
imp 5461 89
imp 5455 5462
imp 945 5463
all 5464
all 5465
imp 5466 89
imp 5448 5467
imp 5468 89
imp 5469 89
all 5470
imp 5335 477
imp 305 5472
all 5473
= 8 573
imp 5475 89
all 5476
imp 5477 89
imp 5478 558
imp 305 5479
all 5480
* 834 132
s 5482
= 174 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 17
= 5 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
= 425 582
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 579 5501
imp 5502 89
imp 5503 596
imp 1066 5504
all 5505
all 5506
imp 5507 89
imp 5496 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 340 5513
imp 5481 5514
imp 554 5515
imp 340 429
imp 305 5517
all 5518
= 5 3803
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 3802 5524
imp 5525 89
= 573 753
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 750 5531
imp 5532 89
= 117 753
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 750 5538
imp 5539 89
imp 5533 5540
imp 572 5541
all 5542
all 5543
imp 5544 89
imp 5526 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 424 5550
imp 5519 5551
imp 420 5552
all 5553
spec 612 1 1168
spec 611 5 5555
spec 5554 117 5556
spec 5516 17 5557
mp 301 5558 1168
mp 5474 5559 1168
= 5297 17
imp 5561 89
all 5562
imp 5563 89
= 118 5296
imp 5565 89
all 5566
imp 5567 89
+ 580 132
= 133 5569
imp 5570 89
all 5571
imp 5572 89
+ 5569 1
= 5574 5
imp 5575 89
all 5576
imp 5577 89
imp 5578 696
imp 5573 5579
spec 4107 5282 4108
spec 5580 5 5581
+ 17 425
= 5583 5282
spec 5566 425 1168
+ 1 117
= 118 5586
spec 15 17 1168
spec 5587 425 5588
mp 5584 5585 5589
intro 5590
mp 5568 5582 5591
mp 5564 5592 1168
mp 122 5560 5593
= 2083 1236
imp 5595 89
all 5596
imp 5597 89
+ 1241 573
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 4608 256
imp 1230 5607
all 5608
all 5609
imp 5610 89
imp 5606 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
spec 5617 1 1168
imp 793 5462
imp 945 5621
all 5622
all 5623
imp 5624 89
imp 5448 5625
imp 5626 89
spec 5430 17 1168
mp 5448 1168 1168
= 425 4507
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 4505 5634
imp 5635 89
= 132 4507
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 4505 5641
imp 5642 89
imp 5636 5643
imp 3683 5644
= 425 753
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 750 5650
imp 5651 89
imp 5533 5652
imp 1230 5653
all 5654
spec 5655 5 1168
spec 5645 1 5656
mp 945 5657 1168
* 359 784
s 5659
= 7 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 5
= 1288 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
imp 5673 5636
imp 3683 5674
imp 4608 5533
imp 1230 5676
all 5677
spec 5678 5 1168
spec 5675 1 5679
mp 945 5680 1168
mp 793 5681 1168
mp 5455 5658 5682
intro 5683
intro 5684
gen 5685
gen 5686
mp 5624 5629 5687
intro 5688
mp 5627 5628 5689
intro 5690
mp 5432 5620 5691
intro 5692
intro 5693
mp 5466 1168 1168
intro 5695
intro 5696
mp 5468 1168 5697
intro 5698
dne 5699
mp 5466 5694 5700
intro 5701
intro 5629
intro 5703
mp 5468 1168 5704
intro 5705
dne 5706
mp 5448 5702 5707
intro 5708
mp 5469 5709 1168
mp 5619 1168 5710
intro 5711
gen 5712
mp 5471 5594 5713
intro 5714
dne 5715
mp 5435 1168 5716
intro 5717
gen 5718
mp 5331 5422 5719
intro 5720
dne 5721
intro 5722
mp 5287 1168 1168
intro 5724
intro 5725
mp 5289 1168 5726
intro 5727
dne 5728
mp 5287 5723 5729
intro 5730
mp 5281 1168 1168
intro 5732
intro 5733
mp 5289 1168 5734
intro 5735
dne 5736
mp 5281 5731 5737
intro 5738
mp 5290 1168 1168
intro 5740
intro 5741
mp 5292 1168 5742
intro 5743
dne 5744
mp 5290 5739 5745
intro 5746
mp 305 1168 1168
intro 5748
intro 5749
mp 5292 1168 5750
intro 5751
dne 5752
mp 305 5747 5753
intro 5754
mp 5293 5755 1168
mp 5325 1168 5756
intro 5757
gen 5758
mp 5295 5312 5759
intro 5760
dne 5761
gen 5762
gen 5763
gen 5764
gen 5765
mp 777 5278 5766
intro 5767
= 174 132
imp 5769 89
all 5770
imp 5771 89
imp 760 5462
imp 5772 5773
all 5774
all 5775
imp 5776 89
all 5777
imp 5778 89
imp 340 5779
all 5780
spec 5780 5 1168
mp 1489 5782 1554
intro 5783
= 174 622
imp 5785 89
all 5786
imp 5787 89
imp 5788 5773
all 5789
all 5790
imp 5791 89
all 5792
imp 5793 89
imp 484 5794
imp 5780 5795
all 5796
= 2 17
imp 5798 89
all 5799
imp 5800 89
imp 241 712
all 5802
all 5803
imp 5804 89
all 5805
imp 5806 89
imp 5801 5807
ind 5780
= 0 249
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 247 5814
imp 5815 89
imp 4238 5816
imp 241 5817
all 5818
all 5819
spec 5805 0 1168
= 726 0
imp 5822 89
all 5823
imp 5824 89
imp 102 1185
imp 5825 5826
spec 1198 0 1199
spec 5827 5 5828
mp 241 5829 1168
spec 102 5 1168
mp 5801 5830 5831
mp 1176 1177 5832
intro 5833
dne 5834
intro 5835
intro 5836
gen 5837
gen 5838
mp 5820 5821 5839
intro 5840
intro 5841
mp 5808 5809 5842
mp 340 1168 1168
= 174 624
imp 5845 89
all 5846
imp 5847 89
imp 793 596
imp 5848 5849
all 5850
all 5851
imp 5852 89
all 5853
imp 5854 89
imp 4514 89
all 5856
imp 760 89
all 5858
imp 5859 89
= 784 249
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 247 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
all 5870
spec 396 425 1168
spec 5871 132 5872
spec 5860 5 5873
imp 4585 5540
imp 838 5875
all 5876
all 5877
imp 5878 89
all 5879
imp 5880 89
* 622 425
s 5882
= 174 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 17
= 5 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
imp 5652 5540
imp 744 5897
all 5898
all 5899
imp 5900 89
imp 5896 5901
imp 5902 89
imp 5903 89
all 5904
= 292 425
imp 5906 89
all 5907
imp 5908 89
= 59 573
imp 5910 89
all 5911
imp 5912 89
imp 5335 5913
imp 305 5914
all 5915
* 624 573
s 5917
= 174 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 17
= 5 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
= 573 786
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 783 5936
imp 5937 89
= 117 786
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 783 5943
imp 5944 89
imp 5938 5945
imp 945 5946
all 5947
all 5948
imp 5949 89
imp 5931 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5335 5955
imp 5916 5956
imp 5909 5957
= 292 573
imp 5959 89
all 5960
imp 5961 89
= 59 580
imp 5963 89
all 5964
imp 5965 89
imp 340 5966
imp 305 5967
all 5968
= 5 5109
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5108 5974
imp 5975 89
= 580 4578
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 4576 5981
imp 5982 89
= 117 4578
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 4576 5988
imp 5989 89
imp 5983 5990
imp 572 5991
all 5992
all 5993
imp 5994 89
imp 5976 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5478 6000
imp 5969 6001
imp 5962 6002
all 6003
= 751 582
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 579 6009
imp 6010 89
imp 6011 596
imp 572 6012
all 6013
all 6014
imp 6015 89
imp 568 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 340 6021
imp 561 6022
imp 554 6023
all 6024
all 6025
spec 612 5 1168
spec 6026 117 6027
spec 6004 17 6028
spec 5958 1 6029
mp 420 6030 1168
= 8 580
imp 6032 89
all 6033
imp 6034 89
imp 6035 5913
imp 305 6036
spec 6037 1 1168
mp 305 6038 1168
= 133 573
imp 6040 89
all 6041
imp 6042 89
= 25 425
imp 6044 89
all 6045
imp 6046 89
imp 1365 113
imp 6047 6048
spec 130 1 1168
spec 129 117 6050
spec 6049 425 6051
mp 424 6052 1168
mp 6043 6053 1168
mp 5478 6039 6054
intro 6055
intro 6056
gen 6057
mp 432 6031 6058
= 3675 132
imp 6060 89
all 6061
imp 6062 89
imp 3688 113
imp 4727 6064
spec 129 573 6050
spec 6065 117 6066
* 622 580
s 6068
= 7 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 5
= 751 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
= 8 751
imp 6083 89
all 6084
imp 6085 89
imp 6082 6086
= 8 784
imp 6088 89
all 6089
imp 6090 89
imp 793 6091
all 6092
= 8 1288
imp 6094 89
all 6095
imp 6096 89
imp 5097 6097
all 6098
all 6099
spec 617 573 1168
spec 6100 425 6101
spec 6093 17 6102
spec 6087 1 6103
mp 4514 6104 1168
mp 6035 6067 6105
mp 6063 6106 1168
mp 424 6059 6107
imp 4608 5945
imp 1561 6109
all 6110
all 6111
imp 6112 89
all 6113
imp 6114 89
spec 6113 1 1168
= 5 425
imp 6117 89
= 726 580
imp 6119 89
all 6120
imp 6121 89
= 573 5210
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 5209 6127
imp 6128 89
= 132 5210
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 5209 6134
imp 6135 89
imp 6129 6136
imp 6122 6137
= 425 4578
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 4576 6143
imp 6144 89
imp 5983 6145
imp 1066 6146
all 6147
spec 6148 5 1168
spec 6138 1 6149
mp 744 6150 1168
* 359 1288
s 6152
= 7 6153
imp 6154 89
all 6155
imp 6156 89
* 1 6153
+ 6158 5
= 1366 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6157 6164
imp 6165 89
imp 6166 6129
imp 6122 6167
imp 4632 5983
imp 1066 6169
all 6170
spec 6171 5 1168
spec 6168 1 6172
mp 744 6173 1168
mp 4585 6174 1168
mp 5652 6151 6175
intro 6176
= 25 573
imp 6178 89
all 6179
imp 6180 89
spec 4730 425 4731
spec 4737 425 4738
mp 838 6183 1168
mp 6181 6182 6184
mp 6118 6185 1168
mp 744 6177 6186
mp 5540 1168 6187
intro 6188
* 6 751
s 6190
= 174 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 17
= 132 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
subst 2260 5 425 1168 2262
* 834 784
s 6206
= 7 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 5
= 1288 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
* 1234 751
s 6221
= 7 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 5
= 132 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
= 623 6207
imp 6236 89
all 6237
imp 6238 89
+ 6212 132
= 1288 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6239 6245
imp 6246 89
* 1234 1288
s 6248
= 1202 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 425
= 1366 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
= 7 6249
imp 6263 89
all 6264
imp 6265 89
+ 6254 5
= 1366 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6274 3369
imp 6262 6275
* 1296 1366
s 6277
= 174 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 17
= 2440 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
= 7 6278
imp 6292 89
all 6293
imp 6294 89
+ 6283 5
= 2440 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 109
imp 6291 6304
all 6305
* 359 2440
s 6307
= 174 6308
imp 6309 89
all 6310
imp 6311 89
* 1 6308
+ 6313 17
= 4663 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6312 6319
imp 6320 89
= 7 6308
imp 6322 89
all 6323
imp 6324 89
+ 6313 5
= 4663 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
imp 6333 109
imp 6321 6334
all 6335
all 6336
= 4684 523
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 521 6342
imp 6343 89
= 4684 678
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 677 6349
imp 6350 89
imp 6351 109
imp 6344 6352
all 6353
all 6354
all 6355
spec 691 784 1168
spec 6356 751 6357
spec 6337 425 6358
spec 6306 117 6359
spec 6276 1 6360
mp 6247 6361 1168
mp 6220 6362 1168
subst 6235 117 1 6363 1168
intro 6364
* 6 1288
s 6366
= 174 6367
imp 6368 89
all 6369
imp 6370 89
* 1 6367
+ 6372 17
= 1366 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6371 6378
imp 6379 89
= 1 573
refl 425
law 6382
subst 6381 425 5 6205 6383
subst 6380 5 425 6384 1168
mp 6220 6365 6385
subst 6204 425 5 6205 6386
mp 5540 1168 6387
intro 6388
mp 6118 6189 6389
intro 6390
dne 6391
intro 6392
intro 6393
gen 6394
gen 6395
mp 5878 6116 6396
intro 6397
intro 6398
mp 5900 1168 1168
intro 6400
intro 6401
mp 5902 1168 6402
intro 6403
dne 6404
mp 5900 6399 6405
intro 6406
mp 5896 1168 1168
intro 6408
intro 6409
mp 5902 1168 6410
intro 6411
dne 6412
mp 5896 6407 6413
intro 6414
mp 5903 6415 1168
mp 6115 1168 6416
intro 6417
gen 6418
mp 5905 6108 6419
intro 6420
dne 6421
mp 5881 1168 6422
intro 6423
gen 6424
mp 5857 5874 6425
intro 6426
dne 6427
mp 5855 1168 6428
intro 6429
gen 6430
mp 5778 5844 6431
intro 6432
dne 6433
intro 6434
= 25 173
imp 6436 89
all 6437
imp 6438 89
imp 191 113
imp 6439 6440
spec 129 198 6050
spec 6441 17 6442
spec 107 1 1168
mp 107 6443 6444
mp 484 6445 1168
mp 340 6435 6446
intro 6447
intro 6448
gen 6449
mp 5797 5843 6450
mp 5781 5784 6451
intro 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 725 5768 6459
intro 6460
+ 531 5
= 6462 425
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 677 6467
imp 6468 89
+ 531 17
= 6470 425
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 521 6475
imp 6476 89
= 726 5883
imp 6478 89
all 6479
imp 6480 89
* 5883 1
+ 6482 117
= 6483 573
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
= 7 5883
imp 6491 89
all 6492
imp 6493 89
+ 6482 5
= 6495 573
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6494 6500
imp 6501 89
imp 6502 2618
imp 6490 6503
* 5918 1
+ 6505 17
= 6506 580
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 5922 6511
imp 6512 89
= 7 5918
imp 6514 89
all 6515
imp 6516 89
+ 6505 5
= 6518 580
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6517 6523
imp 6524 89
imp 6525 109
imp 6513 6526
all 6527
= 648 751
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 647 6533
imp 6534 89
= 365 751
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 363 6540
imp 6541 89
imp 6542 109
imp 6535 6543
all 6544
all 6545
spec 667 132 1168
spec 6546 242 6547
spec 6528 5 6548
spec 6504 1 6549
+ 5888 5
= 573 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6494 6556
imp 6557 89
imp 6558 6502
* 575 1
+ 6560 5
= 6561 580
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 579 6566
imp 6567 89
imp 589 6568
all 6569
= 751 249
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 247 6575
imp 6576 89
= 379 751
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 247 6582
imp 6583 89
imp 6577 6584
all 6585
all 6586
spec 672 132 1168
spec 6587 117 6588
spec 6570 17 6589
spec 6559 5 6590
mp 530 6591 1168
mp 6477 6550 6592
spec 6559 1 6590
mp 685 6594 1168
mp 6469 6593 6595
intro 6596
intro 6597
gen 6598
gen 6599
gen 6600
gen 6601
gen 6602
mp 692 6461 6603
intro 6604
mp 247 1168 1168
intro 6606
intro 6607
mp 255 1168 6608
intro 6609
dne 6610
mp 247 1168 6611
mp 253 1168 1168
intro 6613
intro 6614
mp 255 1168 6615
intro 6616
dne 6617
spec 6472 1 1168
* 489 5
+ 6620 17
= 6621 1
= 1 425
refl 132
law 6624
subst 6623 132 249 1168 6625
= 6621 42
= 531 522
spec 66 243 1168
spec 6628 1 6629
refl 379
law 6631
subst 6627 378 248 6630 6632
subst 6622 249 132 6626 6633
mp 380 6619 6634
intro 6635
mp 6474 1168 6636
intro 6637
gen 6638
mp 252 6618 6639
intro 6640
dne 6641
mp 383 6612 6642
intro 6643
intro 6644
gen 6645
gen 6646
gen 6647
gen 6648
mp 673 6605 6649
intro 6650
imp 634 89
all 6652
+ 629 17
= 630 6654
= 2031 5586
= 132 117
imp 6656 6657
= 3045 13
= 425 5
imp 6659 6660
all 6661
spec 46 117 1168
spec 6662 17 6663
spec 6658 629 6664
+ 3370 132
= 6666 1
= 573 1
+ 3356 117
+ 3370 117
= 6669 6670
imp 340 2618
imp 126 6672
spec 219 5 1168
spec 6673 1 6674
= 726 624
imp 6676 89
all 6677
imp 6678 89
= 623 834
imp 6680 89
all 6681
imp 6682 89
+ 949 117
= 6684 573
+ 3356 132
= 6686 573
imp 6687 209
imp 6685 6688
imp 6683 6689
= 1202 1234
imp 6691 89
all 6692
imp 6693 89
+ 1070 132
= 6695 580
* 834 1
+ 6697 425
= 6698 580
imp 6699 209
imp 6696 6700
imp 6694 6701
all 6702
= 2083 1296
imp 6704 89
all 6705
imp 6706 89
+ 1235 425
= 6708 751
* 1234 1
+ 6710 17
= 6711 751
imp 6712 209
imp 6709 6713
imp 6707 6714
all 6715
all 6716
= 623 1374
imp 6718 89
all 6719
imp 6720 89
+ 1297 117
= 6722 784
* 1296 1
+ 6724 17
= 6725 784
imp 6726 209
imp 6723 6727
imp 6721 6728
all 6729
all 6730
all 6731
= 630 1288
= 633 1288
imp 6734 209
imp 6733 6735
imp 628 6736
all 6737
all 6738
all 6739
all 6740
spec 642 425 1168
spec 6741 132 6742
spec 6732 17 6743
spec 6717 117 6744
spec 6703 1 6745
spec 6690 5 6746
mp 6679 6747 1168
mp 634 6748 1168
mp 631 6749 1168
mp 113 6675 6750
= 1202 834
imp 6752 89
all 6753
imp 6754 89
= 6666 573
= 6669 573
imp 6757 340
imp 6756 6758
imp 6755 6759
= 2083 1234
imp 6761 89
all 6762
imp 6763 89
+ 1070 425
= 6765 580
+ 6697 132
= 6767 580
imp 6768 209
imp 6766 6769
imp 6764 6770
all 6771
= 2098 1296
imp 6773 89
all 6774
imp 6775 89
+ 1235 573
= 6777 751
imp 6778 6713
imp 6776 6779
all 6780
all 6781
spec 6732 117 6743
spec 6782 17 6783
spec 6772 5 6784
spec 6760 1 6785
mp 628 6786 1168
mp 631 6787 1168
mp 634 6788 1168
mp 209 6751 6789
subst 2260 5 1 6790 2262
subst 2194 1 5 6791 2196
refl 6654
law 6793
subst 6671 5 1 6792 6794
= 1 6684
refl 633
law 6797
subst 6796 633 425 1168 6798
subst 6668 633 6654 6795 6799
subst 6667 425 6654 6800 1168
mp 6655 6665 6801
mp 3368 1168 6802
intro 6803
gen 6804
mp 6653 1168 6805
intro 6806
dne 6807
mp 37 1168 6808
intro 6809
gen 6810
mp 651 1168 6811
intro 6812
dne 6813
intro 6814
mp 659 1168 1168
intro 6816
intro 6817
mp 661 1168 6818
intro 6819
dne 6820
mp 659 6815 6821
intro 6822
mp 363 1168 1168
intro 6824
intro 6825
mp 661 1168 6826
intro 6827
dne 6828
mp 363 6823 6829
intro 6830
mp 662 6831 1168
intro 6832
mp 652 1168 1168
intro 6834
intro 6835
mp 654 1168 6836
intro 6837
dne 6838
mp 652 6833 6839
intro 6840
mp 647 1168 1168
intro 6842
intro 6843
mp 654 1168 6844
intro 6845
dne 6846
mp 647 6841 6847
intro 6848
mp 655 6849 1168
intro 6850
intro 6851
gen 6852
gen 6853
gen 6854
gen 6855
mp 668 6651 6856
intro 6857
s 6666
+ 6859 1
= 6860 6666
imp 6861 89
all 6862
imp 6863 89
spec 186 630 1168
+ 6684 1
= 6866 6666
imp 6867 89
all 6868
imp 6869 89
= 6860 6684
imp 6871 89
all 6872
imp 6873 89
+ 1719 425
s 6875
+ 6876 1
+ 2088 132
= 6877 6878
imp 6879 89
all 6880
imp 6881 89
+ 6878 1
= 6883 5
imp 6884 89
all 6885
imp 6886 89
= 6877 5
imp 6888 89
all 6889
imp 6890 89
imp 6887 6891
imp 6882 6892
* 1234 132
+ 6894 573
s 6895
+ 6896 1
= 6897 17
imp 6898 89
all 6899
imp 6900 89
= 6897 5
imp 6902 89
all 6903
imp 6904 89
imp 113 6905
imp 6901 6906
all 6907
s 630
spec 130 6909 1168
spec 6908 633 6910
spec 6893 630 6911
+ 3370 624
+ 6913 1
= 6914 6684
imp 6915 89
all 6916
imp 6917 89
= 6860 6913
imp 6919 89
all 6920
imp 6921 89
+ 1719 834
= 6877 6923
imp 6924 89
all 6925
imp 6926 89
+ 6923 1
= 6928 5
imp 6929 89
all 6930
imp 6931 89
imp 6932 6891
imp 6927 6933
+ 629 622
spec 6908 6935 6910
spec 6934 633 6936
+ 3370 622
+ 6938 1
= 6939 6913
imp 6940 89
all 6941
imp 6942 89
= 6860 6938
imp 6944 89
all 6945
imp 6946 89
+ 1719 624
= 6877 6948
imp 6949 89
all 6950
imp 6951 89
+ 6948 1
= 6953 5
imp 6954 89
all 6955
imp 6956 89
imp 6957 6891
imp 6952 6958
+ 629 359
spec 6908 6960 6910
spec 6959 6935 6961
= 6909 6960
= 6859 1
imp 6964 6891
spec 115 6909 1168
spec 6965 6960 6966
= 1 6938
addS 629 117
law 6969
refl 6960
law 6971
subst 6968 6960 6909 6970 6972
mp 6963 6967 6973
mp 6947 6962 6974
+ 3370 1
= 6976 3370
imp 6977 89
all 6978
imp 6979 89
+ 1719 1
= 6981 1719
imp 6982 89
all 6983
imp 6984 89
= 1202 5
imp 6986 89
all 6987
imp 6988 89
+ 1719 5
= 6953 6990
imp 6991 89
all 6992
imp 6993 89
imp 6989 6994
imp 6985 6995
+ 6894 1
= 6997 6894
imp 6998 89
all 6999
imp 7000 89
+ 6894 17
+ 7002 1
+ 6894 5
= 7003 7004
imp 7005 89
all 7006
imp 7007 89
imp 113 7008
imp 7001 7009
all 7010
+ 4911 1
= 7012 117
imp 7013 89
all 7014
imp 7015 89
+ 4911 17
+ 7017 1
= 7018 140
imp 7019 89
all 7020
imp 7021 89
imp 113 7022
imp 7016 7023
all 7024
all 7025
spec 149 629 1168
spec 7026 629 7027
spec 7011 359 7028
spec 6996 622 7029
spec 97 629 1168
mp 6980 7030 7031
mp 628 7032 1168
mp 6943 6975 7033
mp 6922 6937 7034
+ 949 1
= 7036 6684
imp 7037 89
all 7038
imp 7039 89
= 6914 949
imp 7041 89
all 7042
imp 7043 89
= 6928 2088
imp 7045 89
all 7046
imp 7047 89
= 2089 5
imp 7049 89
all 7050
imp 7051 89
imp 7052 6932
imp 7048 7053
+ 6894 1234
+ 7055 1
= 7056 17
imp 7057 89
all 7058
imp 7059 89
= 7056 5
imp 7061 89
all 7062
imp 7063 89
imp 113 7064
imp 7060 7065
all 7066
spec 130 6935 1168
spec 7067 632 7068
spec 7054 633 7069
* 624 173
+ 7071 1
= 7072 949
imp 7073 89
all 7074
imp 7075 89
= 6914 7071
imp 7077 89
all 7078
imp 7079 89
* 834 359
= 6928 7081
imp 7082 89
all 7083
imp 7084 89
+ 7081 1
= 7086 5
imp 7087 89
all 7088
imp 7089 89
imp 7090 6932
imp 7085 7091
* 622 6
spec 7067 7093 7068
spec 7092 632 7094
= 6935 7093
= 6913 1
imp 7097 6932
spec 115 6935 1168
spec 7098 7093 7099
= 1 7071
mulS 622 5
law 7102
refl 7093
law 7104
subst 7101 7093 6935 7103 7105
mp 7096 7100 7106
mp 7080 7095 7107
= 7086 1070
imp 7109 89
all 7110
imp 7111 89
imp 1185 7112
imp 3847 7113
= 2098 1234
imp 7115 89
all 7116
imp 7117 89
= 2104 1235
imp 7119 89
all 7120
imp 7121 89
imp 113 7122
imp 7118 7123
all 7124
= 4810 117
imp 7126 89
all 7127
imp 7128 89
* 1296 17
+ 7130 1
= 7131 153
imp 7132 89
all 7133
imp 7134 89
imp 113 7135
imp 7129 7136
all 7137
all 7138
spec 162 622 1168
spec 7139 622 7140
spec 7125 6 7141
spec 7114 1 7142
mp 3843 7143 3880
mp 191 7144 1168
mp 7076 7108 7145
mp 7044 7070 7146
= 633 633
spec 7038 17 1168
mp 7148 7149 6798
intro 7150
mp 7040 7147 7151
mp 6918 7035 7152
mp 6874 6912 7153
= 633 630
= 6684 1
imp 7156 6887
spec 115 633 1168
spec 7157 630 7158
= 1 6666
refl 630
law 7161
subst 7160 630 425 1168 7162
subst 7156 425 630 7163 1168
mp 7155 7159 7164
mp 6870 7154 7165
mp 6864 6865 7166
intro 7167
mp 191 7168 2132
intro 7169
dne 7170
intro 7171
intro 7172
intro 7173
gen 7174
gen 7175
gen 7176
gen 7177
gen 7178
gen 7179
mp 643 6858 7180
intro 7181
imp 2194 89
spec 215 1 1168
spec 214 5 7184
imp 348 340
spec 211 5 1168
spec 7186 1 7187
mp 205 7188 1168
mp 209 7185 7189
imp 2618 126
spec 115 5 1168
spec 7191 1 7192
subst 2194 1 5 1168 2196
mp 109 7193 7194
mp 113 1168 7195
intro 7196
mp 7183 7190 7197
intro 7198
gen 7199
gen 7200
mp 621 7182 7201
intro 7202
+ 5 248
= 7204 132
spec 6045 248 1168
* 5 489
+ 17 7207
= 7208 1
spec 2918 248 2919
subst 7209 249 132 6626 7210
mp 7205 7206 7211
intro 7212
mp 6047 1168 7213
intro 7214
gen 7215
mp 252 6618 7216
intro 7217
dne 7218
intro 7219
gen 7220
gen 7221
gen 7222
gen 7223
mp 618 7203 7224
intro 7225
= 7 132
imp 7227 89
all 7228
imp 7229 89
* 6 425
s 7231
* 7232 1
* 5883 17
s 7234
= 7233 7235
imp 7236 89
all 7237
imp 7238 89
imp 7230 7239
all 7240
imp 7241 89
all 7242
imp 209 429
imp 305 7244
all 7245
* 6 573
s 7247
* 7248 1
* 4501 17
s 7250
= 7249 7251
imp 7252 89
all 7253
imp 7254 89
imp 484 7255
all 7256
imp 7257 89
all 7258
imp 7259 89
imp 7246 7260
imp 420 7261
spec 503 17 1168
spec 7262 5 7263
mp 554 7264 1168
mp 561 7265 1168
+ 5888 117
= 5 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 6481 7272
imp 7273 89
imp 760 5540
imp 744 7275
all 7276
all 7277
imp 7278 89
imp 7274 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
s 6620
* 488 425
+ 7286 17
* 7285 7287
+ 425 7288
= 7289 523
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 521 7294
imp 7295 89
* 5918 117
s 7297
* 5917 580
+ 7299 132
* 7298 7300
+ 580 7301
= 7302 582
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 579 7307
imp 7308 89
imp 589 7309
imp 572 7310
all 7311
all 7312
imp 7313 89
imp 7296 7314
imp 7315 89
s 378
* 242 132
+ 7318 5
* 7317 7319
+ 132 7320
spec 7282 7321 1168
= 25 488
imp 7323 89
all 7324
imp 7325 89
imp 126 4736
spec 180 5 1168
spec 7327 242 7328
= 133 488
imp 7330 89
all 7331
imp 7332 89
= 25 132
imp 7334 89
all 7335
imp 7336 89
= 118 425
imp 7338 89
all 7339
imp 7340 89
imp 1365 126
imp 7341 7342
= 133 17
imp 7344 89
all 7345
imp 7346 89
imp 113 696
imp 7347 7348
all 7349
spec 130 5 1168
spec 7350 117 7351
spec 7343 242 7352
mp 7337 7353 1168
+ 4400 1
= 7355 488
imp 7356 89
all 7357
imp 7358 89
= 133 4400
imp 7360 89
all 7361
imp 7362 89
* 51 425
= 1361 7364
imp 7365 89
all 7366
imp 7367 89
+ 7364 1
= 7369 5
imp 7370 89
all 7371
imp 7372 89
imp 7373 1365
imp 7368 7374
= 5339 17
imp 7376 89
all 7377
imp 7378 89
imp 113 5343
imp 7379 7380
all 7381
spec 130 117 1168
spec 7382 1498 7383
spec 7375 242 7384
= 117 1498
imp 3369 1365
spec 115 117 1168
spec 7387 1498 7388
= 1 4400
spec 56 117 1168
refl 1498
law 7392
subst 7390 1498 117 7391 7393
mp 7386 7389 7394
mp 7363 7385 7395
= 133 132
imp 7397 89
all 7398
imp 7399 89
= 7369 629
imp 7401 89
all 7402
imp 7403 89
imp 1365 7404
imp 2271 7405
= 292 624
imp 7407 89
all 7408
imp 7409 89
+ 1512 1
= 7411 949
imp 7412 89
all 7413
imp 7414 89
imp 113 7415
imp 7410 7416
all 7417
= 7411 153
imp 7419 89
all 7420
imp 7421 89
imp 113 7422
imp 554 7423
all 7424
all 7425
spec 162 51 1168
spec 7426 173 7427
spec 7418 117 7428
spec 7406 117 7429
mp 2267 7430 2280
spec 97 117 1168
mp 7400 7431 7432
mp 7359 7396 7433
mp 7333 7354 7434
mp 7326 7329 7435
mp 521 1168 7436
* 1 7319
+ 7438 132
* 7439 243
+ 7440 5
= 7321 7441
spec 7291 7439 1168
s 531
* 7444 7287
+ 425 7445
* 1 7287
+ 7447 425
* 7448 489
+ 7449 17
= 7446 7450
s 6482
* 5882 573
+ 7453 5
* 7452 7454
+ 573 7455
* 1 7454
+ 7457 573
* 7458 5883
+ 7459 5
= 7456 7460
all 7461
s 6505
* 5917 17
+ 7464 5
* 7463 7465
+ 17 7466
* 1 7465
+ 7468 17
* 7469 5918
+ 7470 5
= 7467 7471
all 7472
all 7473
spec 516 242 1168
spec 7474 132 7475
spec 7462 5 7476
spec 7451 1 7477
mp 7442 7443 7478
intro 7479
mp 7293 7437 7480
intro 7481
mp 7296 1168 7482
= 6560 7301
imp 7484 89
all 7485
imp 7486 89
* 5072 1
= 7488 5
imp 7489 89
all 7490
imp 7491 89
+ 751 5
= 7493 5109
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 5108 7498
imp 7499 89
imp 7492 7500
imp 5116 7501
+ 7453 117
* 7235 7503
= 174 5118
imp 7505 89
all 7506
imp 7507 89
+ 5123 17
= 784 7509
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 7508 7514
imp 7515 89
* 5118 1
= 7517 5
imp 7518 89
all 7519
imp 7520 89
+ 784 5
= 7522 7509
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7508 7527
imp 7528 89
imp 7521 7529
imp 7516 7530
all 7531
= 174 5660
imp 7533 89
all 7534
imp 7535 89
+ 5665 17
= 1288 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
* 5660 1
= 7545 5
imp 7546 89
all 7547
imp 7548 89
+ 1288 5
= 7550 7537
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7536 7555
imp 7556 89
imp 7549 7557
imp 7544 7558
all 7559
all 7560
= 1366 523
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 521 7566
imp 7567 89
+ 1366 5
= 7569 523
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 521 7574
imp 7575 89
imp 535 7576
imp 7568 7577
all 7578
all 7579
all 7580
spec 549 573 1168
spec 7581 425 7582
spec 7561 5 7583
spec 7532 1 7584
spec 7502 7504 7585
mp 589 7586 1168
= 6560 7298
imp 7588 89
all 7589
imp 7590 89
* 834 580
s 7592
* 7593 132
s 7594
= 7488 7595
imp 7596 89
all 7597
imp 7598 89
* 7595 5
= 7488 7600
imp 7601 89
all 7602
imp 7603 89
imp 7599 7604
= 7517 17
imp 7606 89
all 7607
imp 7608 89
= 7517 69
imp 7610 89
all 7611
imp 7612 89
imp 7609 7613
all 7614
spec 325 7232 1168
spec 7615 7235 7616
spec 7605 7503 7617
= 7 573
imp 7619 89
all 7620
imp 7621 89
* 6 580
s 7623
* 7624 1
= 7625 7595
imp 7626 89
all 7627
imp 7628 89
imp 7622 7629
spec 7630 5 1168
mp 572 7631 1168
mp 7591 7618 7632
mp 7487 7587 7633
intro 7634
intro 7635
gen 7636
gen 7637
mp 7313 7483 7638
intro 7639
mp 7316 7322 7640
intro 7641
mp 7284 1168 7642
intro 7643
gen 7644
mp 7243 7266 7645
intro 7646
dne 7647
intro 7648
intro 7649
intro 7650
gen 7651
gen 7652
gen 7653
gen 7654
mp 613 7226 7655
intro 7656
mp 521 1168 1168
intro 7658
intro 7659
mp 529 1168 7660
intro 7661
dne 7662
mp 521 1168 7663
mp 527 1168 1168
intro 7665
intro 7666
mp 529 1168 7667
intro 7668
dne 7669
+ 573 17
= 7671 7267
imp 7672 89
all 7673
imp 7674 89
= 6482 17
imp 7676 89
all 7677
+ 5923 132
= 2325 7679
imp 7680 89
all 7681
imp 7682 89
* 8 5883
+ 7684 117
= 7671 7685
spec 7681 8 1168
* 18 5918
+ 7688 132
= 5586 7689
* 5 5883
+ 7691 117
= 1 580
refl 573
law 7694
subst 7693 573 7692 1168 7695
* 17 5918
+ 7697 132
+ 7698 1
= 7699 7689
* 5918 5
= 1 7701
refl 6482
law 7703
subst 7702 6482 17 1168 7704
subst 3372 17 6482 7705 3380
+ 7698 7701
= 7707 1
* 132 425
* 1 7709
* 5 7709
* 5 425
+ 7712 117
+ 7711 7713
+ 5 7714
+ 2982 7715
+ 7710 7716
+ 1 7717
= 1 7689
= 7689 1
+ 7711 7712
+ 5 7721
+ 2982 7722
+ 7710 7723
+ 1 7724
+ 7725 117
* 425 573
* 5 7727
* 5 573
* 17 7727
* 17 573
+ 7730 7731
+ 17 7732
+ 7729 7733
+ 7728 7734
+ 5 7735
+ 7736 132
= 7737 1
+ 7724 117
+ 1 7739
+ 7735 132
+ 5 7741
= 7742 8
= 7741 1
+ 7723 117
+ 7710 7745
+ 7734 132
+ 7728 7747
+ 7728 1
= 7748 7749
= 7747 1
+ 7722 117
+ 2982 7752
+ 7733 132
+ 7729 7754
+ 7729 1
= 7755 7756
= 7754 1
+ 7721 117
+ 5 7759
+ 7732 132
+ 17 7761
= 7762 25
+ 7732 1
+ 7731 1
+ 7730 7765
= 7764 7766
* 573 580
* 117 7768
+ 7769 5
+ 7770 1
+ 7769 8
= 7771 7772
all 7773
spec 23 7711 1168
spec 7774 7712 7775
spec 7767 117 7776
refl 7760
law 7778
subst 7763 7759 7714 7777 7779
+ 7733 1
+ 17 7764
= 7781 7782
spec 2862 7721 2863
spec 7783 117 7784
subst 7758 7760 7715 7780 7785
refl 7753
law 7787
subst 7757 7752 7715 7786 7788
+ 7734 1
+ 7729 7781
= 7790 7791
* 17 580
+ 7793 5
+ 7794 1
+ 7793 8
= 7795 7796
all 7797
spec 23 2982 1168
spec 7798 7722 7799
spec 7792 117 7800
subst 7751 7753 7716 7789 7801
refl 7746
law 7803
subst 7750 7745 7716 7802 7804
+ 7735 1
+ 7728 7790
= 7806 7807
* 17 7768
+ 7809 5
+ 7810 1
+ 7809 8
= 7811 7812
all 7813
spec 23 7710 1168
spec 7814 7723 7815
spec 7808 117 7816
subst 7744 7746 7717 7805 7817
refl 7740
law 7819
subst 7743 7739 7717 7818 7820
+ 7736 1
+ 5 7806
= 7822 7823
spec 23 1 1168
spec 22 7724 7825
spec 7824 117 7826
subst 7738 7740 7718 7821 7827
= 7689 2031
= 7688 1
+ 7709 425
+ 51 7831
* 13 7832
+ 5 17
+ 7727 573
+ 51 7835
* 7834 7836
= 7837 1
+ 7710 2982
+ 1 7839
+ 7840 7722
+ 7728 7729
+ 5 7842
+ 7843 7733
= 7844 1
+ 7839 7722
+ 1 7846
+ 7842 7733
+ 5 7848
= 7849 8
+ 7842 1
+ 7728 7756
= 7851 7852
spec 7814 2982 7815
spec 7853 7722 7854
refl 7847
law 7856
subst 7850 7846 7724 7855 7857
+ 7843 1
+ 5 7851
= 7859 7860
spec 22 7839 7825
spec 7861 7722 7862
subst 7845 7847 7725 7858 7863
* 1 7832
* 5 7832
+ 7865 7866
* 5 7836
* 17 7836
+ 7868 7869
= 7870 1
+ 7840 7866
+ 7843 7869
= 7873 7859
= 7869 1
* 5 7831
+ 3096 7876
* 17 51
* 17 7835
+ 7878 7879
= 7880 1
+ 5 7876
+ 17 7879
= 7883 25
+ 7727 1
* 17 7885
+ 7730 70
= 7886 7887
* 117 8
+ 153 314
= 7889 7890
all 7891
spec 74 5 1168
spec 7892 7709 7893
spec 7888 425 7894
refl 7882
law 7896
subst 7884 7876 7721 7895 7897
+ 1 7879
= 7880 7899
spec 53 5 1168
refl 7877
law 7902
subst 7900 3096 5 7901 7903
subst 7881 7882 7722 7898 7904
* 17 292
+ 7878 70
= 7906 7907
spec 7892 51 7893
spec 7908 7831 7909
subst 7875 7877 7722 7905 7910
refl 7872
law 7912
subst 7874 7866 7722 7911 7913
+ 1 7869
= 7870 7915
= 7868 1
* 1 7831
+ 52 7918
* 5 7835
+ 3096 7920
= 7921 1
+ 1 7918
+ 5 7920
= 7924 8
* 5 7885
+ 7728 59
= 7926 7927
spec 73 7709 3106
spec 7928 425 7929
refl 7923
law 7931
subst 7925 7918 7839 7930 7932
+ 1 7920
= 7921 7934
refl 7919
law 7936
subst 7935 52 1 3114 7937
subst 7922 7923 7840 7933 7938
spec 3121 7831 3122
subst 7917 7919 7840 7939 7940
refl 7867
law 7942
subst 7916 7865 7840 7941 7943
subst 7871 7872 7841 7914 7944
* 7834 1
+ 59 70
= 7946 7947
spec 80 1 1168
spec 79 5 7949
spec 7948 7832 7950
subst 7838 7867 7841 7945 7951
subst 7838 7841 7725 7864 7952
* 13 5883
* 7834 5918
= 7955 7946
= 5918 1
+ 7831 51
+ 7835 51
= 7959 1
+ 51 425
+ 7709 7961
+ 7727 292
+ 51 7885
= 7963 7964
+ 7768 8
+ 7768 1
+ 5 7967
= 7966 7968
all 7969
spec 34 7709 1168
spec 7970 51 7971
spec 7965 425 7972
+ 7709 3042
+ 573 51
+ 7727 7975
= 7976 7885
+ 1 573
= 5339 7978
spec 15 425 1168
spec 7979 51 7980
refl 7974
law 7982
subst 7977 3042 7961 7981 7983
+ 7835 1
+ 7727 5339
= 7985 7986
+ 7768 5
+ 7988 1
= 7989 7966
all 7990
spec 23 7709 1168
spec 7991 425 7992
spec 7987 51 7993
subst 7960 7974 7962 7984 7994
subst 7960 7962 7832 7973 7995
s 7831
= 1 7959
+ 7831 0
s 7999
+ 7835 0
s 8001
= 8002 198
add0 7831
law 8004
refl 8000
law 8006
subst 8003 7999 7831 8005 8007
addS 7831 0
law 8009
subst 7960 8000 7997 8008 8010
refl 7958
law 8012
subst 7998 7958 7997 8011 8013
= 5918 198
= 5917 1
* 1997 425
* 7961 573
= 8018 1
+ 425 7709
spec 7979 7709 7980
+ 7364 7709
* 51 573
+ 8023 7727
+ 1 7727
= 8024 8025
spec 56 425 1168
refl 8022
law 8028
subst 8026 7364 425 8027 8029
* 7961 1
+ 55 2433
= 8031 8032
spec 2022 132 2023
spec 8033 425 8034
subst 8019 8022 8020 8030 8035
subst 8019 8020 7831 8021 8036
* 1 573
= 5917 8038
= 624 1
= 1 3042
= 3042 1
= 2587 198
add0 132
law 8044
refl 2041
law 8046
subst 8043 2040 132 8045 8047
addS 132 0
law 8049
subst 8042 2041 622 8048 8050
refl 2035
law 8052
subst 8041 2035 622 8051 8053
subst 8040 2035 1997 3048 8054
refl 5882
law 8056
subst 8039 622 1997 8055 8057
subst 8016 8017 7831 8037 8058
refl 5883
law 8060
subst 8015 5882 7831 8059 8061
subst 7957 7997 7958 8014 8062
subst 7957 7958 7832 7996 8063
refl 7954
law 8065
subst 7956 5883 7832 8064 8066
= 7688 5923
spec 2918 1 2919
refl 7684
law 8070
subst 8068 8 13 8069 8071
subst 7830 7954 7833 8067 8072
subst 7830 7833 7725 7953 8073
refl 7685
law 8075
subst 7829 7684 7725 8074 8076
subst 7720 7726 7718 7828 8077
subst 7719 7685 7718 8078 8076
+ 7715 7840
+ 7731 132
+ 7730 8081
+ 17 8082
+ 8083 7843
= 8084 1
+ 2982 7714
+ 7710 8086
+ 1 8087
+ 5 8088
+ 7729 8082
+ 7728 8090
+ 5 8091
+ 17 8092
= 8093 1
+ 5 8087
+ 1 8095
+ 17 8091
+ 5 8097
= 8098 8
= 8097 1
+ 5 8086
+ 7710 8101
+ 17 8090
+ 7728 8103
= 8104 7749
+ 17 7756
+ 7729 25
= 8106 8107
spec 2848 2982 2849
spec 8108 7714 8109
refl 8102
law 8111
subst 8105 8101 7716 8110 8112
+ 17 7749
+ 7728 25
= 8114 8115
spec 2848 7710 2849
spec 8116 8086 8117
subst 8100 8102 7717 8113 8118
refl 8096
law 8120
subst 8099 8095 7717 8119 8121
spec 2848 1 2849
spec 32 8087 8123
subst 8094 8096 7718 8122 8124
+ 7714 7840
+ 5 8126
+ 8082 7843
+ 17 8128
= 8129 25
= 8128 1
+ 2982 7713
+ 7710 8132
+ 1 8133
+ 7711 8134
+ 7729 8081
+ 7728 8136
+ 5 8137
+ 7730 8138
= 8139 1
+ 7711 8133
+ 1 8141
+ 7730 8137
+ 5 8143
= 8144 8
= 8143 1
+ 7711 8132
+ 7710 8147
+ 7730 8136
+ 7728 8149
= 8150 7749
+ 7730 7756
+ 7730 1
+ 7729 8153
= 8152 8154
+ 7769 1
+ 5 8156
= 7772 8157
all 8158
spec 34 7711 1168
spec 8159 2982 8160
spec 8155 7713 8161
refl 8148
law 8163
subst 8151 8147 8086 8162 8164
+ 7730 7749
+ 7728 8153
= 8166 8167
spec 8159 7710 8160
spec 8168 8132 8169
subst 8146 8148 8087 8165 8170
refl 8142
law 8172
subst 8145 8141 8087 8171 8173
+ 7730 8
+ 5 8153
= 8175 8176
spec 8159 1 8160
spec 8177 8133 8178
subst 8140 8142 8088 8174 8179
+ 7713 7840
+ 7711 8181
+ 8081 7843
+ 7730 8183
= 8184 8153
= 8183 1
+ 2982 117
+ 7710 8187
+ 1 8188
+ 7712 8189
+ 7729 132
+ 7728 8191
+ 5 8192
+ 7731 8193
= 8194 1
+ 7712 8188
+ 1 8196
+ 7731 8192
+ 5 8198
= 8199 8
= 8198 1
+ 7712 8187
+ 7710 8202
+ 7731 8191
+ 7728 8204
= 8205 7749
+ 7731 7756
+ 7729 7765
= 8207 8208
* 117 580
+ 8210 8
+ 8210 1
+ 5 8212
= 8211 8213
all 8214
spec 34 7712 1168
spec 8215 2982 8216
spec 8209 117 8217
refl 8203
law 8219
subst 8206 8202 8132 8218 8220
+ 7731 7749
+ 7728 7765
= 8222 8223
spec 8215 7710 8216
spec 8224 8187 8225
subst 8201 8203 8133 8221 8226
refl 8197
law 8228
subst 8200 8196 8133 8227 8229
+ 7731 8
+ 5 7765
= 8231 8232
spec 8215 1 8216
spec 8233 8188 8234
subst 8195 8197 8134 8230 8235
+ 117 7840
+ 7712 8237
+ 132 7843
+ 7731 8239
= 8240 7765
= 8239 1
+ 117 7839
+ 1 8243
+ 132 7842
+ 5 8245
= 8246 8
= 8245 1
+ 117 2982
+ 7710 8249
+ 132 7729
+ 7728 8251
= 8252 7749
spec 2032 2982 2033
refl 8250
law 8255
subst 8253 8249 8187 8254 8256
+ 132 7749
+ 7728 133
= 8258 8259
spec 2910 7710 2911
spec 8260 2982 8261
subst 8248 8250 8188 8257 8262
refl 8244
law 8264
subst 8247 8243 8188 8263 8265
spec 2910 1 2911
spec 3037 7839 8267
subst 8242 8244 8189 8266 8268
refl 8238
law 8270
subst 8241 8237 8189 8269 8271
+ 8081 1
+ 7731 133
= 8273 8274
+ 8210 5
+ 8276 1
= 8277 8211
all 8278
spec 23 7712 1168
spec 8279 117 8280
spec 8275 7840 8281
subst 8186 8238 8190 8272 8282
subst 8186 8190 8134 8236 8283
refl 8182
law 8285
subst 8185 8181 8134 8284 8286
+ 8082 1
+ 7730 8273
= 8288 8289
spec 7774 7713 7775
spec 8290 7840 8291
subst 8131 8182 8135 8287 8292
subst 8131 8135 8088 8180 8293
refl 8127
law 8295
subst 8130 8126 8088 8294 8296
+ 8083 1
+ 17 8288
= 8298 8299
spec 2862 7714 2863
spec 8300 7840 8301
subst 8085 8127 8089 8297 8302
subst 8085 8089 7718 8125 8303
+ 7715 6482
+ 8083 7701
= 8306 8298
= 7701 1
* 7832 1
* 7836 5
= 8310 1
* 7831 1
+ 55 8312
* 7835 5
+ 223 8314
= 8315 1
+ 1 8312
+ 5 8314
= 8318 8
= 8314 1
* 7709 1
+ 8321 2433
* 7727 5
* 573 5
+ 8323 8324
= 8325 1
+ 7710 2433
+ 7728 8324
= 8328 7749
= 3140 8038
spec 66 425 1168
spec 8330 1 8331
refl 8327
law 8333
subst 8329 2433 2982 8332 8334
+ 1 8324
= 8325 8336
= 8323 1
* 132 2982
* 425 7729
= 8340 1
* 1855 425
* 7712 1
* 5 2433
= 8343 8344
spec 86 1 1168
spec 85 132 8346
spec 8345 425 8347
* 1854 425
* 2090 573
= 8350 8038
refl 8349
law 8352
subst 8351 1854 1855 2985 8353
= 1 8350
* 2090 1
* 425 59
= 8356 8357
* 8324 1
* 573 59
= 8359 8360
all 8361
spec 86 132 1168
spec 8362 1 8363
spec 8358 425 8364
subst 8355 8349 8339 8365 8353
subst 8341 8349 8342 8354 8366
subst 8341 8342 7710 8348 8367
* 132 2433
* 425 8324
= 8370 2433
refl 8369
law 8372
subst 8371 2433 2982 8332 8373
* 7727 1
* 425 3140
= 8375 8376
spec 8362 425 8363
spec 8377 1 8378
subst 8338 8369 8339 8374 8379
subst 8338 8339 7710 8368 8380
refl 8322
law 8382
subst 8337 8321 7710 8381 8383
subst 8326 8327 7839 8335 8384
* 7835 1
+ 8375 3140
= 8386 8387
* 7988 1
* 7768 1
+ 8390 59
= 8389 8391
all 8392
spec 80 7709 1168
spec 8393 425 8394
spec 8388 1 8395
subst 8320 8322 7839 8385 8396
refl 8317
law 8398
subst 8319 8312 7839 8397 8399
+ 1 8314
= 8315 8401
refl 8313
law 8403
subst 8402 55 1 3016 8404
subst 8316 8317 7840 8400 8405
* 7836 1
+ 55 8386
= 8407 8408
spec 2022 7831 2023
spec 8409 1 8410
subst 8311 8313 7840 8406 8411
= 7701 64
subst 8413 5883 7832 8064 7704
subst 8308 8309 7840 8412 8414
refl 8305
law 8416
subst 8307 6482 7840 8415 8417
+ 1 7701
= 7707 8419
= 7698 1
= 7698 2031
= 7697 1
= 7697 70
refl 7691
law 8425
subst 8424 5883 7832 8064 8426
subst 8423 7866 7722 7911 8427
refl 7692
law 8429
subst 8422 7691 7722 8428 8430
subst 8421 7752 7715 7786 8431
+ 7692 6482
refl 8433
law 8434
subst 8420 7692 7715 8432 8435
subst 7708 8305 8080 8418 8436
subst 7708 8080 7718 8304 8437
subst 7708 7718 7685 8079 8438
subst 7700 6482 17 7706 8439
subst 7690 7692 573 7696 8440
mp 7686 7687 8441
intro 8442
mp 7683 1168 8443
intro 8444
gen 8445
mp 7678 1168 8446
intro 8447
dne 8448
mp 7675 1168 8449
intro 8450
gen 8451
mp 526 7670 8452
intro 8453
dne 8454
mp 540 7664 8455
intro 8456
intro 8457
intro 8458
gen 8459
gen 8460
gen 8461
gen 8462
gen 8463
mp 550 7657 8464
intro 8465
* 132 117
+ 8467 17
* 727 8468
+ 117 8469
= 8470 1
* 1 1841
* 17 117
* 1 8473
* 117 117
* 17 8475
* 1 8476
+ 17 8473
+ 5 8478
+ 8477 8479
+ 8474 8480
+ 8472 8481
+ 64 8482
* 5 8468
+ 8484 117
* 8485 622
+ 8486 17
= 1 8487
= 8487 1
+ 8477 8478
+ 8474 8490
+ 8472 8491
+ 64 8492
+ 8493 5
* 5 17
* 5 1846
* 117 132
* 5 8497
* 132 132
* 117 8499
* 5 8500
+ 117 8497
+ 8501 8502
+ 8498 8503
+ 8496 8504
+ 8495 8505
+ 8506 17
= 8507 1
+ 8492 5
+ 64 8509
+ 8505 17
+ 8495 8511
+ 8495 1
= 8512 8513
= 8511 1
+ 8491 5
+ 8472 8516
+ 8504 17
+ 8496 8518
+ 8496 1
= 8519 8520
= 8518 1
+ 8490 5
+ 8474 8523
+ 8503 17
+ 8498 8525
+ 8498 1
= 8526 8527
= 8525 1
+ 8478 5
+ 8477 8530
+ 8502 17
+ 8501 8532
+ 8501 1
= 8533 8534
= 8532 1
+ 5 8473
+ 17 8537
+ 117 25
+ 17 118
= 8539 8540
spec 3038 5 3039
spec 8541 8473 8542
+ 8473 5
+ 17 8544
+ 8497 17
+ 117 8546
= 8547 118
+ 8497 1
+ 1 8497
= 8549 8550
spec 15 8473 1168
spec 8551 5 8552
refl 8545
law 8554
subst 8548 8544 8537 8553 8555
+ 8502 1
+ 117 8549
= 8557 8558
spec 3057 8473 3058
spec 8559 5 8560
subst 8536 8545 8538 8556 8561
subst 8536 8538 8479 8543 8562
refl 8531
law 8564
subst 8535 8530 8479 8563 8565
+ 8503 1
+ 8501 8557
= 8567 8568
* 425 425
* 132 8570
* 17 8571
+ 8572 5
+ 8573 1
+ 8572 8
= 8574 8575
all 8576
spec 23 8477 1168
spec 8577 8478 8578
spec 8569 5 8579
subst 8529 8531 8480 8566 8580
refl 8524
law 8582
subst 8528 8523 8480 8581 8583
+ 8504 1
+ 8498 8567
= 8585 8586
* 17 7709
+ 8588 5
+ 8589 1
+ 8588 8
= 8590 8591
all 8592
spec 23 8474 1168
spec 8593 8490 8594
spec 8587 5 8595
subst 8522 8524 8481 8584 8596
refl 8517
law 8598
subst 8521 8516 8481 8597 8599
+ 8505 1
+ 8496 8585
= 8601 8602
* 117 425
* 17 8604
+ 8605 5
+ 8606 1
+ 8605 8
= 8607 8608
all 8609
spec 23 8472 1168
spec 8610 8491 8611
spec 8603 5 8612
subst 8515 8517 8482 8600 8613
refl 8510
law 8615
subst 8514 8509 8482 8614 8616
+ 8506 1
+ 8495 8601
= 8618 8619
+ 8544 1
+ 8473 8
= 8621 8622
all 8623
spec 23 64 1168
spec 8624 8492 8625
spec 8620 5 8626
subst 8508 8510 8483 8617 8627
= 8487 42
= 8486 1
+ 8474 17
+ 64 8631
* 8632 1995
+ 8498 117
+ 8495 8634
* 8635 1997
= 8636 1
+ 64 8472
+ 8638 8491
+ 8495 8496
+ 8640 1
+ 8495 8520
= 8641 8642
spec 8624 8472 8625
spec 8643 8491 8644
* 64 1995
* 8631 1995
+ 8646 8647
* 8495 1997
* 8634 1997
+ 8649 8650
= 8651 1
+ 8638 8647
+ 8640 8650
= 8654 8641
= 8650 1
+ 8474 8477
+ 8657 8478
+ 8498 8501
+ 8659 1
+ 8498 8534
= 8660 8661
spec 8593 8477 8594
spec 8662 8478 8663
* 8474 1995
* 17 1995
+ 8665 8666
* 8498 1997
* 117 1997
+ 8668 8669
= 8670 1
+ 8657 8666
+ 8659 8669
= 8673 8660
= 8669 1
+ 7878 8473
* 117 51
+ 8677 8497
= 8678 8550
spec 53 17 1168
refl 8676
law 8681
subst 8679 7878 17 8680 8682
* 117 292
+ 8677 314
= 8684 8685
* 132 8
+ 2076 1854
= 8687 8688
all 8689
spec 74 17 1168
spec 8690 51 8691
spec 8686 117 8692
subst 8675 8676 8478 8683 8693
refl 8672
law 8695
subst 8674 8666 8478 8694 8696
+ 1 8669
= 8670 8698
= 8668 1
* 8474 51
* 8474 117
+ 8701 8702
* 8498 51
* 8498 132
+ 8704 8705
= 8706 1
+ 8474 8702
+ 8498 8705
= 8709 8527
= 8705 1
* 8473 117
* 1 8712
* 8497 132
* 5 8714
= 8715 59
* 8497 1
* 117 1854
= 8717 8718
* 2076 1
* 132 59
= 8720 8721
all 8722
spec 86 17 1168
spec 8723 117 8724
spec 8719 117 8725
refl 8713
law 8727
subst 8716 8712 8476 8726 8728
* 8498 1
* 5 8717
= 8730 8731
spec 85 8473 8346
spec 8732 117 8733
subst 8711 8713 8477 8729 8734
refl 8708
law 8736
subst 8710 8702 8477 8735 8737
+ 1 8705
= 8706 8739
spec 53 8474 1168
refl 8703
law 8742
subst 8740 8701 8474 8741 8743
subst 8707 8708 8657 8738 8744
* 8498 292
+ 8704 8730
= 8746 8747
* 8588 8
* 8588 5
* 8588 1
+ 8750 8751
= 8749 8752
all 8753
spec 74 8474 1168
spec 8754 51 8755
spec 8748 117 8756
subst 8700 8703 8657 8745 8757
refl 8667
law 8759
subst 8699 8665 8657 8758 8760
subst 8671 8672 8658 8697 8761
* 8634 1
+ 8730 314
= 8763 8764
* 8589 1
+ 8751 59
= 8766 8767
all 8768
spec 80 8474 1168
spec 8769 17 8770
spec 8765 1995 8771
subst 8656 8667 8658 8762 8772
subst 8656 8658 8491 8664 8773
refl 8653
law 8775
subst 8655 8647 8491 8774 8776
+ 1 8650
= 8651 8778
= 8649 1
* 64 51
* 64 117
+ 8781 8782
* 8495 51
* 8495 132
+ 8784 8785
= 8786 1
+ 64 8782
+ 8495 8785
= 8789 8513
* 8495 1
* 5 70
= 8791 8792
spec 85 5 8346
spec 8793 117 8794
refl 8788
law 8796
subst 8790 8782 8472 8795 8797
+ 1 8785
= 8786 8799
spec 53 64 1168
refl 8783
law 8802
subst 8800 8781 64 8801 8803
subst 8787 8788 8638 8798 8804
* 8495 292
+ 8784 8791
= 8806 8807
* 8473 8
* 8473 5
* 8473 1
+ 8810 8811
= 8809 8812
all 8813
spec 74 64 1168
spec 8814 51 8815
spec 8808 117 8816
subst 8780 8783 8638 8805 8817
refl 8648
law 8819
subst 8779 8646 8638 8818 8820
subst 8652 8653 8639 8777 8821
* 8635 1
+ 8791 8763
= 8823 8824
* 8544 1
+ 8811 59
= 8826 8827
all 8828
spec 80 64 1168
spec 8829 8631 8830
spec 8825 1995 8831
subst 8637 8648 8639 8822 8832
subst 8637 8639 8493 8645 8833
* 8632 359
* 8635 622
= 8836 8823
refl 8835
law 8838
subst 8837 359 1995 2054 8839
* 1 622
= 8486 8841
= 8485 1
+ 64 8474
+ 8844 17
+ 8495 8498
+ 8846 1
+ 8495 8527
= 8847 8848
spec 8624 8474 8625
spec 8849 17 8850
= 8485 5586
= 8484 1
* 1 8537
* 5 25
+ 8495 59
= 8855 8856
spec 73 5 3106
spec 8857 8473 8858
= 8484 59
= 8468 1
= 8468 42
spec 1856 17 1857
refl 506
law 8864
subst 8862 409 8473 8863 8865
subst 8861 8544 8537 8553 8866
refl 509
law 8868
subst 8860 506 8537 8867 8869
subst 8853 8854 8844 8859 8870
refl 510
law 8872
subst 8852 509 8844 8871 8873
subst 8843 8845 8632 8851 8874
refl 511
law 8876
subst 8842 510 8632 8875 8877
subst 8630 8835 8633 8840 8878
subst 8630 8633 8493 8834 8879
refl 512
law 8881
subst 8629 511 8493 8880 8882
subst 8489 8494 8483 8628 8883
subst 8488 512 8483 8884 8882
+ 8477 8537
+ 8474 8886
+ 8472 8887
+ 64 8888
+ 17 8889
+ 17 8497
+ 8501 8891
+ 8498 8892
+ 8496 8893
+ 8495 8894
+ 117 8895
= 8896 1
+ 17 8888
+ 64 8898
+ 117 8894
+ 8495 8900
= 8901 8513
= 8900 1
+ 17 8887
+ 8472 8904
+ 117 8893
+ 8496 8906
= 8907 8520
= 8906 1
+ 17 8886
+ 8474 8910
+ 117 8892
+ 8498 8912
= 8913 8527
= 8912 1
+ 8477 8538
+ 117 8891
+ 8501 8917
= 8918 8534
refl 8916
law 8920
subst 8919 8538 8479 8543 8921
+ 117 8534
+ 8501 118
= 8923 8924
spec 3038 8477 3039
spec 8925 8537 8926
subst 8915 8916 8480 8922 8927
refl 8911
law 8929
subst 8914 8910 8480 8928 8930
+ 117 8527
+ 8498 118
= 8932 8933
spec 3038 8474 3039
spec 8934 8886 8935
subst 8909 8911 8481 8931 8936
refl 8905
law 8938
subst 8908 8904 8481 8937 8939
+ 117 8520
+ 8496 118
= 8941 8942
spec 3038 8472 3039
spec 8943 8887 8944
subst 8903 8905 8482 8940 8945
refl 8899
law 8947
subst 8902 8898 8482 8946 8948
+ 117 8513
+ 8495 118
= 8950 8951
spec 3038 64 3039
spec 8952 8888 8953
subst 8897 8899 8483 8949 8954
= 8470 118
= 8469 1
+ 1 2991
+ 51 8958
* 8959 8537
* 5 132
+ 5 8961
+ 51 8962
* 8963 8891
= 8964 1
+ 8472 8657
+ 64 8966
+ 8537 8967
+ 8496 8659
+ 8495 8969
+ 8891 8970
= 8971 1
+ 8477 8473
+ 8474 8973
+ 8472 8974
+ 64 8975
+ 5 8976
+ 8501 8497
+ 8498 8978
+ 8496 8979
+ 8495 8980
+ 17 8981
= 8982 1
+ 5 8975
+ 64 8984
+ 17 8980
+ 8495 8986
= 8987 8513
= 8986 1
+ 5 8974
+ 8472 8990
+ 17 8979
+ 8496 8992
= 8993 8520
= 8992 1
+ 5 8973
+ 8474 8996
+ 17 8978
+ 8498 8998
= 8999 8527
+ 17 8534
+ 8501 25
= 9001 9002
spec 2848 8477 2849
spec 9003 8473 9004
refl 8997
law 9006
subst 9000 8996 8886 9005 9007
+ 17 8527
+ 8498 25
= 9009 9010
spec 2848 8474 2849
spec 9011 8973 9012
subst 8995 8997 8887 9008 9013
refl 8991
law 9015
subst 8994 8990 8887 9014 9016
+ 17 8520
+ 8496 25
= 9018 9019
spec 2848 8472 2849
spec 9020 8974 9021
subst 8989 8991 8888 9017 9022
refl 8985
law 9024
subst 8988 8984 8888 9023 9025
+ 17 8513
+ 8495 25
= 9027 9028
spec 2848 64 2849
spec 9029 8975 9030
subst 8983 8985 8889 9026 9031
+ 8473 8967
+ 5 9033
+ 8497 8970
+ 17 9035
= 9036 25
= 9035 1
+ 8473 8966
+ 64 9039
+ 8497 8969
+ 8495 9041
= 9042 8513
= 9041 1
+ 8473 8657
+ 8472 9045
+ 8497 8659
+ 8496 9047
= 9048 8520
= 9047 1
+ 8473 8477
+ 8474 9051
+ 8497 8501
+ 8498 9053
= 9054 8527
spec 8551 8477 8552
refl 9052
law 9057
subst 9055 9051 8973 9056 9058
+ 8497 8527
+ 8498 8549
= 9060 9061
+ 7709 8
+ 7709 1
+ 5 9064
= 9063 9065
all 9066
spec 34 8473 1168
spec 9067 8474 9068
spec 9062 8477 9069
subst 9050 9052 8974 9059 9070
refl 9046
law 9072
subst 9049 9045 8974 9071 9073
+ 8497 8520
+ 8496 8549
= 9075 9076
spec 9067 8472 9068
spec 9077 8657 9078
subst 9044 9046 8975 9074 9079
refl 9040
law 9081
subst 9043 9039 8975 9080 9082
+ 8497 8513
+ 8495 8549
= 9084 9085
spec 9067 64 9068
spec 9086 8966 9087
subst 9038 9040 8976 9083 9088
refl 9034
law 9090
subst 9037 9033 8976 9089 9091
+ 8891 1
+ 17 8549
= 9093 9094
spec 2862 8473 2863
spec 9095 8967 9096
subst 8972 9034 8977 9092 9097
subst 8972 8977 8889 9032 9098
* 51 8537
* 8958 8537
+ 9100 9101
* 51 8891
* 8962 8891
+ 9103 9104
= 9105 1
+ 8537 9101
+ 8891 9104
= 9108 9093
= 9104 1
+ 8472 8477
+ 8844 9111
+ 8496 8501
+ 8846 9113
= 9114 1
+ 8474 9111
+ 64 9116
+ 8498 9113
+ 8495 9118
= 9119 8513
+ 8498 8520
+ 8496 8527
= 9121 9122
+ 8588 1
+ 5 9124
= 8591 9125
all 9126
spec 34 8474 1168
spec 9127 8472 9128
spec 9123 8477 9129
refl 9117
law 9131
subst 9120 9116 8966 9130 9132
spec 8849 9111 8850
subst 9115 9117 8967 9133 9134
* 2991 8537
+ 8854 9136
* 5 8891
* 8961 8891
+ 9138 9139
= 9140 1
+ 8844 9136
+ 8846 9139
= 9143 8847
= 9139 1
* 2991 5
* 2991 8473
+ 9146 9147
* 8961 17
* 8961 8497
+ 9149 9150
= 9151 1
+ 8472 9147
+ 8496 9150
= 9154 8520
= 9150 1
* 117 8473
* 1 9157
* 132 8497
* 5 9159
= 9160 59
= 9159 1
* 409 117
* 8467 132
= 9164 1855
refl 9163
law 9166
subst 9165 409 8473 8863 9167
= 1 9164
* 8467 1
* 132 314
= 9170 9171
all 8358
spec 86 117 1168
spec 9173 17 9174
spec 9172 117 9175
subst 9169 9163 9157 9176 9167
subst 9162 9163 8712 9168 9177
subst 9162 8712 8476 8726 9178
refl 9158
law 9180
subst 9161 9157 8476 9179 9181
* 8961 1
* 5 1854
= 9183 9184
spec 85 117 8346
spec 9185 8473 9186
subst 9156 9158 8477 9182 9187
refl 9153
law 9189
subst 9155 9147 8477 9188 9190
+ 1 9150
= 9151 9192
= 9149 1
* 1 153
* 5 151
= 9196 59
refl 9195
law 9198
subst 9197 153 1841 1858 9199
spec 9185 5 9186
subst 9194 9195 8472 9200 9201
refl 9148
law 9203
subst 9193 9146 8472 9202 9204
subst 9152 9153 9111 9191 9205
* 8961 25
+ 9149 9183
= 9207 9208
* 17 425
* 9210 8
* 9210 5
* 9210 1
+ 9212 9213
= 9211 9214
all 9215
spec 74 2991 1168
spec 9216 5 9217
spec 9209 8473 9218
subst 9145 9148 9111 9206 9219
refl 9142
law 9221
subst 9144 9136 9111 9220 9222
+ 1 9139
= 9140 9224
refl 9137
law 9226
subst 9225 8854 8844 8859 9227
subst 9141 9142 9112 9223 9228
* 8962 1
+ 59 9183
= 9230 9231
spec 79 2991 7949
spec 9232 8537 9233
subst 9110 9137 9112 9229 9234
subst 9110 9112 8967 9135 9235
refl 9107
law 9237
subst 9109 9101 8967 9236 9238
+ 1 9104
= 9105 9240
= 9103 1
* 51 8473
+ 223 9243
* 51 8497
+ 1512 9245
= 9246 1
+ 5 9243
+ 17 9245
= 9249 25
spec 56 8473 1168
refl 9248
law 9252
subst 9250 9243 8473 9251 9253
+ 1 9245
= 9246 9255
refl 9244
law 9257
subst 9256 223 5 1485 9258
subst 9247 9248 8537 9254 9259
* 51 25
+ 1512 55
= 9261 9262
* 51 8
+ 223 55
= 9264 9265
all 9266
spec 74 51 1168
spec 9267 5 9268
spec 9263 8473 9269
subst 9242 9244 8537 9260 9270
refl 9102
law 9272
subst 9241 9100 8537 9271 9273
subst 9106 9107 8968 9239 9274
* 8963 1
+ 55 9230
= 9276 9277
spec 2022 8958 2023
spec 9278 8537 9279
subst 8965 9102 8968 9275 9280
subst 8965 8968 8889 9099 9281
* 8959 506
* 8963 8468
= 9284 9276
refl 9283
law 9286
subst 9285 506 8537 8867 9287
* 1 8468
= 8469 9289
= 727 1
+ 8958 51
+ 8962 51
= 9293 1
+ 51 2991
+ 1 9295
+ 5 292
+ 51 8
= 9297 9298
spec 34 1 1168
spec 33 51 9300
spec 9299 2991 9301
+ 2991 51
+ 1 9303
+ 8961 51
+ 5 9305
= 9306 8
+ 8961 1
+ 1 8961
= 9308 9309
spec 15 2991 1168
spec 9310 51 9311
refl 9304
law 9313
subst 9307 9303 9295 9312 9314
+ 8962 1
+ 5 9308
= 9316 9317
spec 22 2991 7825
spec 9318 51 9319
subst 9294 9304 9296 9315 9320
subst 9294 9296 8959 9302 9321
s 8958
= 1 9293
+ 8958 0
s 9325
+ 8962 0
s 9327
= 9328 198
add0 8958
law 9330
refl 9326
law 9332
subst 9329 9325 8958 9331 9333
addS 8958 0
law 9335
subst 9294 9326 9323 9334 9336
refl 9292
law 9338
subst 9324 9292 9323 9337 9339
= 727 198
= 629 1
* 1995 1
* 1997 5
= 9344 1
+ 55 314
+ 223 2076
= 9347 1
+ 1 314
+ 5 2076
= 9350 8
spec 1856 1 1857
refl 9349
law 9353
subst 9351 314 2991 9352 9354
+ 1 2076
= 9347 9356
refl 9346
law 9358
subst 9357 55 1 3016 9359
subst 9348 9349 8958 9355 9360
spec 2017 1 2024
subst 9345 9346 8958 9361 9362
= 629 64
refl 364
law 9365
subst 9364 359 1995 2054 9366
subst 9342 9343 8958 9363 9367
refl 505
law 9369
subst 9341 364 8958 9368 9370
subst 9291 9323 9292 9340 9371
subst 9291 9292 8959 9322 9372
refl 507
law 9374
subst 9290 505 8959 9373 9375
subst 8957 9283 8960 9288 9376
subst 8957 8960 8889 9282 9377
refl 508
law 9379
subst 8956 507 8889 9378 9380
subst 8471 8890 8483 8955 9381
subst 8471 8483 512 8885 9382
gen 9383
gen 9384
gen 9385
gen 9386
mp 517 8466 9387
intro 9388
imp 484 7239
all 9390
imp 9391 89
all 9392
imp 9393 89
imp 209 9394
all 9395
spec 9395 1 1168
spec 97 1 1168
mp 97 9397 9398
intro 9399
imp 363 7239
all 9401
imp 9402 89
all 9403
imp 9404 89
imp 440 9405
imp 9395 9406
all 9407
= 7 0
imp 9409 89
all 9410
imp 9411 89
imp 9412 495
all 9413
imp 9414 89
all 9415
imp 9416 89
imp 102 9417
ind 9395
* 6 117
s 9420
* 9421 1
* 243 0
s 9423
= 9422 9424
imp 9425 89
all 9426
imp 9427 89
imp 9412 9428
all 9429
spec 9415 0 1168
spec 186 1 1168
imp 102 191
imp 241 9433
all 1187
spec 130 198 1168
spec 9435 0 9436
spec 9434 1 9437
mp 9412 9438 1168
mp 102 9439 4122
mp 185 9432 9440
intro 9441
dne 9442
intro 9443
gen 9444
mp 9430 9431 9445
intro 9446
intro 9447
mp 9418 9419 9448
spec 6441 5 6442
mp 107 9450 6444
mp 440 9451 1168
mp 209 1168 9452
= 7 622
imp 9454 89
all 9455
imp 9456 89
* 5918 17
s 9458
= 7249 9459
imp 9460 89
all 9461
imp 9462 89
imp 9457 9463
all 9464
imp 9465 89
all 9466
imp 9467 89
* 445 5
= 9469 7452
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
= 118 117
imp 9476 89
all 9477
imp 9478 89
* 575 5
= 9480 7463
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 7230 9487
imp 7400 9488
imp 5916 9489
imp 5909 9490
imp 5478 5966
imp 305 9492
all 9493
* 746 5
s 7488
= 9495 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 440 9503
imp 6047 9504
imp 9494 9505
imp 5962 9506
all 9507
= 292 580
imp 9509 89
all 9510
imp 9511 89
= 59 751
imp 9513 89
all 9514
imp 9515 89
imp 424 9516
imp 305 9517
all 9518
* 779 5
* 5192 1
s 9521
= 9520 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 440 9529
imp 436 9530
imp 9519 9531
imp 9512 9532
all 9533
all 9534
spec 461 117 1168
spec 9535 17 9536
spec 9508 17 9537
spec 9491 5 9538
mp 420 9539 1168
mp 432 9540 1168
spec 97 17 1168
mp 9479 9541 9542
mp 801 9543 1168
= 7 624
imp 9545 89
all 9546
imp 9547 89
* 7593 17
s 9549
= 7625 9550
imp 9551 89
all 9552
imp 9553 89
imp 9548 9554
all 9555
imp 9556 89
all 9557
imp 9558 89
= 7 834
imp 9560 89
all 9561
imp 9562 89
* 6191 1
* 6222 17
s 9565
= 9564 9566
imp 9567 89
all 9568
imp 9569 89
imp 9563 9570
all 9571
imp 9572 89
all 9573
imp 9574 89
* 132 9550
+ 9576 17
* 7593 9577
s 9578
= 7625 9579
imp 9580 89
all 9581
imp 9582 89
imp 9548 9583
all 9584
* 17 7452
+ 9586 1
spec 9573 9587 1168
* 779 1
= 9589 5
imp 9590 89
all 9591
imp 9592 89
s 7701
* 7298 9594
* 117 9594
+ 9596 5
* 5918 9597
s 9598
= 1 9579
* 7593 1
s 9601
* 132 9602
+ 9603 1
* 7593 9604
s 9605
* 7595 9602
= 9606 9607
* 6222 1
s 9609
* 5 9610
+ 9611 1
* 6222 9612
s 9613
* 6222 5
s 9615
* 9616 9610
= 9614 9617
all 9618
spec 472 5918 1168
spec 9619 117 9620
spec 9608 5 9621
refl 9599
law 9623
subst 9600 9599 9595 9622 9624
= 1 132
imp 9626 89
* 7595 9550
= 7625 9628
imp 9629 89
all 9630
imp 9631 89
* 6222 425
s 9633
= 9589 9634
imp 9635 89
all 9636
imp 9637 89
* 9634 5
= 9589 9639
imp 9640 89
all 9641
imp 9642 89
imp 9638 9643
= 7545 17
imp 9645 89
all 9646
imp 9647 89
= 7545 69
imp 9649 89
all 9650
imp 9651 89
imp 9648 9652
all 9653
* 198 573
s 9655
spec 325 9656 1168
spec 9654 7298 9657
spec 9644 9594 9658
= 7 425
imp 9660 89
all 9661
imp 9662 89
= 9564 9634
imp 9664 89
all 9665
imp 9666 89
imp 7622 9667
spec 9668 1 1168
spec 214 132 7184
spec 328 1 1168
spec 327 132 9671
mp 9548 9672 1168
mp 5335 9670 9673
mp 9627 9674 1168
mp 9663 9669 9675
mp 7629 9659 9676
mp 9632 1168 9677
intro 9678
* 6222 117
s 9680
* 9634 9681
= 9564 9682
imp 9683 89
all 9684
imp 9685 89
subst 2194 1 132 1168 2196
* 834 751
s 9688
* 9689 1
= 9690 5
imp 9691 89
all 9692
imp 9693 89
* 9594 7298
= 1 9628
* 7595 1
* 1 7595
= 9697 9698
spec 66 7298 1168
spec 9699 9594 9700
refl 9595
law 9702
subst 9696 9595 9695 9701 9703
* 5162 1
= 9705 9550
imp 9706 89
all 9707
imp 9708 89
= 9690 9681
imp 9710 89
all 9711
imp 9712 89
* 9681 5
= 9690 9714
imp 9715 89
all 9716
imp 9717 89
imp 9713 9718
* 1234 784
s 9720
* 9721 1
= 9722 17
imp 9723 89
all 9724
imp 9725 89
= 9722 69
imp 9727 89
all 9728
imp 9729 89
imp 9726 9730
all 9731
spec 325 5133 1168
spec 9732 9594 9733
spec 9719 7298 9734
* 5133 17
= 9736 9594
spec 9707 17 1168
mp 9737 9738 1168
intro 9739
mp 9709 9735 9740
subst 9694 9695 9595 9704 9741
subst 9686 132 1 9687 9742
mp 9632 1168 9743
intro 9744
mp 9627 9679 9745
intro 9746
dne 9747
subst 9593 9595 9599 9625 9748
intro 9749
gen 9750
mp 9585 9588 9751
intro 9752
mp 9575 1168 9753
intro 9754
gen 9755
mp 9472 1168 9756
intro 9757
dne 9758
mp 9559 1168 9759
intro 9760
gen 9761
mp 9475 9544 9762
intro 9763
dne 9764
mp 9468 1168 9765
intro 9766
gen 9767
mp 9393 9453 9768
intro 9769
dne 9770
intro 9771
intro 9772
gen 9773
mp 9408 9449 9774
mp 9396 9400 9775
intro 9776
intro 9777
gen 9778
gen 9779
mp 504 9389 9780
intro 9781
* 17 1807
+ 9783 5
* 117 9784
s 9785
= 9786 1
* 17 17
* 5 9788
* 1 9789
+ 2027 8495
+ 9790 9791
+ 51 9792
s 409
* 9794 1807
= 1 9795
= 9795 1
+ 51 8495
+ 51 2027
* 9798 9799
+ 51 8473
* 9801 1842
= 9802 1
+ 9790 8495
+ 9799 9804
* 5 8476
+ 9806 8473
+ 1842 9807
= 9808 1
+ 2027 9804
+ 51 9810
+ 1841 9807
+ 51 9812
= 9813 292
+ 9806 1
+ 1841 9815
+ 9806 2980
= 9816 9817
+ 1846 8
+ 5 1847
= 9819 9820
all 9821
spec 34 2027 1168
spec 9822 9790 9823
spec 9818 8495 9824
refl 9811
law 9826
subst 9814 9810 9792 9825 9827
+ 1842 1
+ 51 2980
= 9829 9830
+ 2018 1
= 9832 9298
all 9833
spec 23 51 1168
spec 9834 2027 9835
spec 9831 9804 9836
subst 9809 9811 9793 9828 9837
* 51 9799
* 8495 9799
+ 9839 9840
* 51 1842
* 8473 1842
+ 9842 9843
= 9844 1
+ 9799 9840
+ 1842 9843
= 9847 9829
= 9843 1
+ 8495 9790
+ 8473 1
+ 1 8473
= 9851 9852
spec 15 8495 1168
spec 9853 9790 9854
* 8495 2027
+ 8784 9856
* 8473 51
* 8473 1841
+ 9858 9859
= 9860 1
+ 8495 9856
+ 8473 9859
= 9863 9851
= 9859 1
* 1 9788
* 5 9866
* 5 8475
* 17 9868
= 9869 1
* 64 9788
spec 8793 9788 8794
* 59 9788
* 69 8475
* 1 8475
= 9874 9875
= 70 2027
spec 66 5 1168
spec 9877 1 9878
refl 9873
law 9880
subst 9876 59 64 9879 9881
= 1 9874
* 153 1
* 117 59
= 9884 9885
all 9886
spec 86 5 1168
spec 9887 1 9888
spec 84 9788 9889
subst 9883 9873 9867 9890 9881
subst 9870 9873 9871 9882 9891
subst 9870 9871 9790 9872 9892
* 17 2027
* 5 9894
* 117 1841
* 17 9896
= 9897 70
= 9896 1
* 2027 17
* 1841 1
* 5 314
= 9901 9902
spec 85 17 8346
spec 9903 17 9904
* 70 17
* 153 117
= 9907 2991
refl 9906
law 9909
subst 9908 70 2027 2994 9910
= 1 9907
spec 8723 1 8724
spec 9886 17 9913
subst 9912 9906 9894 9914 9910
subst 9899 9906 9900 9911 9915
subst 9899 9900 9866 9905 9916
refl 9895
law 9918
subst 9898 9894 9866 9917 9919
* 17 314
= 8811 9921
spec 9887 17 9888
spec 9922 2027 9923
subst 9865 9895 9867 9920 9924
subst 9865 9867 9790 9893 9925
refl 9862
law 9927
subst 9864 9856 9790 9926 9928
+ 1 9859
= 9860 9930
spec 53 8495 1168
refl 9857
law 9933
subst 9931 8784 8495 9932 9934
subst 9861 9862 9850 9929 9935
* 8473 292
+ 9858 8811
= 9937 9938
* 8497 8
* 8497 5
+ 9941 8717
= 9940 9942
all 9943
spec 74 8495 1168
spec 9944 51 9945
spec 9939 2027 9946
subst 9849 9857 9850 9936 9947
subst 9849 9850 9804 9855 9948
refl 9846
law 9950
subst 9848 9840 9804 9949 9951
+ 1 9843
= 9844 9953
= 9842 1
* 51 51
* 51 2027
+ 9956 9957
* 51 1841
+ 9956 9959
= 9960 1
+ 51 9957
+ 51 9959
= 9963 292
spec 56 2027 1168
refl 9962
law 9966
subst 9964 9957 2027 9965 9967
+ 1 9959
= 9960 9969
spec 56 51 1168
refl 9958
law 9972
subst 9970 9956 51 9971 9973
subst 9961 9962 9799 9968 9974
* 51 292
+ 9956 55
= 9976 9977
spec 9267 51 9268
spec 9978 2027 9979
subst 9955 9958 9799 9975 9980
refl 9841
law 9982
subst 9954 9839 9799 9981 9983
subst 9845 9846 9805 9952 9984
* 9801 1
+ 55 8811
= 9986 9987
spec 2022 8495 2023
spec 9988 9799 9989
subst 9803 9841 9805 9985 9990
subst 9803 9805 9793 9838 9991
* 9798 463
* 9801 1807
= 9994 9986
= 1807 1
+ 2027 51
+ 1 1841
= 2980 9998
spec 15 2027 1168
spec 9999 51 10000
s 2027
= 1 1845
= 1845 1
+ 2027 0
s 10005
= 1869 198
add0 2027
law 10008
refl 10006
law 10010
subst 10007 10005 2027 10009 10011
addS 2027 0
law 10013
subst 10004 10006 10002 10012 10014
refl 9997
law 10016
subst 10003 9997 10002 10015 10017
= 1807 198
refl 463
law 10020
subst 10019 70 2027 2994 10021
subst 9996 10002 9997 10018 10022
subst 9996 9997 9799 10001 10023
refl 9993
law 10025
subst 9995 463 9799 10024 10026
* 1 1807
= 9795 10028
= 9794 1
+ 8495 51
spec 9853 51 9854
s 8495
+ 8473 51
= 1 10034
= 10034 1
+ 8495 0
s 10037
+ 8473 0
s 10039
= 10040 198
add0 8495
law 10042
refl 10038
law 10044
subst 10041 10037 8495 10043 10045
addS 8495 0
law 10047
subst 10036 10038 10033 10046 10048
refl 10031
law 10050
subst 10035 10031 10033 10049 10051
= 9794 198
spec 2992 5 2993
refl 468
law 10055
subst 10053 69 8495 10054 10056
subst 10030 10033 10031 10052 10057
subst 10030 10031 9798 10032 10058
refl 469
law 10060
subst 10029 468 9798 10059 10061
subst 9797 9993 9800 10027 10062
subst 9797 9800 9793 9992 10063
subst 9796 469 9793 10064 10061
+ 9792 51
+ 1841 8473
+ 9806 10067
+ 10068 51
= 10069 1
+ 51 9791
+ 9790 10071
+ 9806 292
+ 51 9815
= 10073 10074
* 17 8500
+ 10076 8
+ 10076 1
+ 5 10078
= 10077 10079
all 10080
spec 34 9790 1168
spec 10081 51 10082
spec 10075 9791 10083
+ 9791 51
+ 9790 10085
+ 10067 51
+ 9806 10087
= 10088 9815
= 10087 1
+ 2027 9798
+ 1841 292
= 10092 9830
spec 9822 51 9823
spec 10093 8495 10094
+ 2027 10031
+ 1841 10034
= 10097 2980
refl 10096
law 10099
subst 10098 10031 9798 10032 10100
+ 10067 1
+ 1841 9851
= 10102 10103
+ 1846 5
+ 10105 1
= 10106 9819
all 10107
spec 23 2027 1168
spec 10108 8495 10109
spec 10104 51 10110
subst 10090 10096 10091 10101 10111
subst 10090 10091 10071 10095 10112
refl 10086
law 10114
subst 10089 10085 10071 10113 10115
+ 10068 1
+ 9806 10102
= 10117 10118
+ 10076 5
+ 10120 1
= 10121 10077
all 10122
spec 23 9790 1168
spec 10123 9791 10124
spec 10119 51 10125
subst 10070 10086 10072 10116 10126
subst 10070 10072 9793 10084 10127
s 9792
= 1 10069
+ 9792 0
s 10131
+ 10068 0
s 10133
= 10134 198
add0 9792
law 10136
refl 10132
law 10138
subst 10135 10131 9792 10137 10139
addS 9792 0
law 10141
subst 10070 10132 10129 10140 10142
refl 10066
law 10144
subst 10130 10066 10129 10143 10145
= 9786 198
= 9785 1
* 1 8495
+ 10149 5
+ 1 10150
* 17 10151
* 5 8473
+ 10153 17
+ 5 10154
* 117 10155
= 10156 1
* 17 10150
+ 70 10158
* 117 10154
+ 153 10160
= 10161 1
+ 2027 10158
+ 1841 10160
= 10164 2980
= 10160 1
* 17 10149
+ 10167 69
* 117 10153
+ 10169 409
= 10170 1
+ 9790 69
+ 9806 409
= 10173 9815
refl 10172
law 10175
subst 10174 69 8495 10054 10176
+ 1 409
= 10170 10178
= 10169 1
* 17 8495
* 1 10181
* 5 9157
= 10183 59
= 9157 1
* 8495 17
spec 9922 17 9923
* 69 17
= 9163 2991
refl 10188
law 10190
subst 10189 69 8495 10054 10191
= 1 9163
* 409 1
* 117 70
= 10194 10195
spec 8723 5 8724
spec 10196 17 10197
subst 10193 10188 10181 10198 10191
subst 10185 10188 10186 10192 10199
subst 10185 10186 9789 10187 10200
refl 10182
law 10202
subst 10184 10181 9789 10201 10203
* 2027 8495
spec 9903 8495 9904
* 70 8495
* 153 8473
= 10208 8474
refl 10207
law 10210
subst 10209 70 2027 2994 10211
= 1 10208
spec 9886 8495 9913
subst 10213 10207 10167 10214 10211
subst 10180 10207 10205 10212 10215
subst 10180 10205 10182 10206 10216
subst 10180 10182 9790 10204 10217
refl 10168
law 10219
subst 10179 10167 9790 10218 10220
subst 10171 10172 9804 10177 10221
+ 10153 1
* 117 10223
+ 10169 314
= 10224 10225
spec 8690 10149 8691
spec 10226 5 10227
subst 10166 10168 9804 10222 10228
refl 10163
law 10230
subst 10165 10158 9804 10229 10231
+ 1 10160
= 10161 10233
refl 10159
law 10235
subst 10234 70 2027 2994 10236
subst 10162 10163 9810 10232 10237
spec 8690 1 8691
spec 7891 10150 10239
subst 10157 10159 9810 10238 10240
subst 10157 9810 9792 9825 10241
= 9785 314
= 9784 1
+ 10150 1
+ 10154 5
= 10246 1
+ 10149 13
+ 10153 8
+ 5 10223
= 10249 10250
* 17 8497
+ 10252 8
+ 10252 1
+ 5 10254
= 10253 10255
all 10256
spec 34 10149 1168
spec 10257 1 10258
spec 10251 5 10259
+ 10149 8
+ 10153 18
= 10262 10223
refl 10261
law 10264
subst 10263 8 13 8069 10265
+ 10154 1
+ 10153 25
= 10267 10268
+ 10252 5
+ 10270 1
= 10271 10253
all 10272
spec 23 10149 1168
spec 10273 5 10274
spec 10269 1 10275
subst 10247 10261 10248 10266 10276
subst 10247 10248 10151 10260 10277
= 9784 13
= 9783 1
* 5 9799
* 17 1842
= 10282 1
+ 5 10149
spec 2918 10149 2919
* 5 2027
+ 3096 10286
* 17 1841
+ 7878 10288
= 10289 1
+ 5 10286
+ 17 10288
= 10292 25
= 10288 1
* 64 17
spec 8793 17 8794
* 59 17
* 69 117
= 10298 2991
refl 10297
law 10300
subst 10299 59 64 9879 10301
= 1 10298
spec 84 17 9889
subst 10303 10297 10286 10304 10301
subst 10294 10297 10295 10302 10305
subst 10294 10295 10149 10296 10306
refl 10291
law 10308
subst 10293 10286 10149 10307 10309
+ 1 10288
= 10289 10311
refl 10287
law 10313
subst 10312 3096 5 7901 10314
subst 10290 10291 10284 10310 10315
spec 7908 2027 7909
subst 10283 10287 10284 10316 10317
subst 10283 10284 10150 10285 10318
= 9783 70
refl 464
law 10321
subst 10320 463 9799 10024 10322
subst 10280 10281 10150 10319 10323
refl 465
law 10325
subst 10279 464 10150 10324 10326
subst 10244 10245 10151 10278 10327
refl 466
law 10329
subst 10243 465 10151 10328 10330
subst 10148 10152 9792 10242 10331
refl 467
law 10333
subst 10147 466 9792 10332 10334
subst 9787 10129 10066 10146 10335
subst 9787 10066 9793 10128 10336
subst 9787 9793 469 10065 10337
gen 10338
gen 10339
gen 10340
mp 473 9782 10341
intro 10342
* 4501 5
* 5133 1
s 10345
= 10344 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 58 425
imp 10354 89
all 10355
spec 5915 198 1168
spec 296 1 1168
mp 296 10357 10358
= 118 132
imp 10360 89
all 10361
imp 10362 89
imp 696 191
imp 5772 10364
spec 9435 17 9436
spec 10365 117 10366
+ 198 5
= 10368 17
spec 482 5 1168
+ 6 17
= 10371 1
+ 51 13
+ 173 5
= 1 10374
= 10374 1
+ 2895 5
= 10377 1
+ 51 18
= 10379 292
refl 9298
law 10381
subst 10380 8 13 8069 10382
+ 2895 1
= 10384 2843
spec 9834 5 9835
spec 10385 1 10386
subst 10378 9298 10373 10383 10387
= 10374 13
refl 7
law 10390
subst 10389 6 2018 2939 10391
subst 10376 9832 10373 10388 10392
subst 10375 7 10373 10393 10391
+ 292 5
spec 9834 1 9835
spec 9833 5 10396
= 10371 42
= 6 1
spec 15 1 1168
spec 14 51 10400
= 1 2917
= 2917 1
+ 1 0
s 10404
= 2925 198
add0 1
law 10407
refl 10405
law 10409
subst 10406 10404 1 10408 10410
addS 1 0
law 10412
subst 10403 10405 198 10411 10413
refl 1852
law 10415
subst 10402 1852 198 10414 10416
subst 10399 1852 292 10401 10417
refl 10368
law 10419
subst 10398 198 292 10418 10420
subst 10372 10395 10373 10397 10421
subst 10372 10373 7 10394 10422
subst 10372 7 17 1168 10423
mp 10369 10370 10424
intro 10425
mp 484 10367 10426
mp 10363 10427 1168
mp 7230 10359 10428
* 6069 5
s 9705
= 10430 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
* 4501 1
* 4500 4500
* 4500 10440
s 10441
= 10439 10442
imp 10443 89
all 10444
= 292 4500
imp 10446 89
all 10447
imp 10448 89
spec 407 441 1168
spec 2277 425 2278
mp 2267 10451 2280
mp 5962 10452 1168
mp 10449 10450 10453
* 624 751
s 10455
* 10456 5
s 9690
= 10457 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
* 622 6068
* 1763 10466
+ 10467 5
* 6069 10468
= 10469 10431
imp 10470 89
all 10471
imp 10472 89
* 359 4500
* 1806 10474
+ 10475 1
spec 10463 10476 1168
* 4501 10476
* 5133 10475
s 10479
= 10478 10480
spec 10471 10475 1168
= 10469 1
* 4501 10475
+ 10484 10439
* 6069 10467
+ 10486 10430
= 10487 1
+ 10484 10442
* 6068 6068
* 6068 10490
s 10491
+ 10486 10492
= 10493 1
* 574 10475
s 10495
+ 10484 10496
* 5071 10467
s 10498
+ 10486 10499
= 10500 1
+ 4501 574
* 10502 10475
s 10503
+ 6069 5071
* 10505 10467
s 10506
* 1 10467
s 10508
= 10507 10509
= 1 5162
= 5162 1
+ 359 173
* 10513 573
s 10514
+ 622 359
* 10516 580
s 10517
= 10518 1
+ 4500 574
s 10520
= 1 10505
+ 6069 1
+ 6068 1
s 10524
= 10523 10525
spec 11 4500 1168
spec 10526 574 10527
refl 10502
law 10529
subst 10522 10502 10521 10528 10530
= 10518 198
* 10516 1
+ 632 364
= 10533 10534
+ 624 5
* 10536 1
+ 3356 59
= 10537 10538
all 10539
spec 80 359 1168
spec 10540 173 10541
spec 10535 573 10542
refl 10515
law 10544
subst 10532 10514 10520 10543 10545
subst 10519 10521 10502 10531 10546
* 1 580
s 10548
= 5162 10549
+ 359 17
s 10551
= 1 10516
addS 359 17
law 10554
refl 10513
law 10556
subst 10553 10513 10552 10555 10557
= 624 198
+ 622 117
= 1 10560
refl 10551
law 10562
subst 10561 10551 132 1168 10563
refl 622
law 10565
subst 10559 132 10551 10564 10566
subst 8040 10552 10513 10558 10567
refl 5133
law 10569
subst 10550 622 10513 10568 10570
subst 10512 10515 10502 10547 10571
subst 10511 5133 10502 10572 10570
refl 10504
law 10574
subst 10510 10502 5133 10573 10575
+ 10484 10495
s 10577
+ 10486 10498
s 10579
= 10580 198
= 1 10506
* 10505 1
* 6069 1
* 5071 1
+ 10584 10585
= 10583 10586
+ 10456 5
* 10588 1
* 10456 1
+ 10590 59
= 10589 10591
all 10592
spec 80 4501 1168
spec 10593 574 10594
spec 10587 10475 10595
refl 10503
law 10597
subst 10582 10503 10577 10596 10598
refl 10578
law 10600
subst 10581 10577 10503 10599 10601
addS 10484 10495
law 10603
subst 10501 10578 10504 10602 10604
subst 10501 10504 10480 10576 10605
+ 10486 198
= 10493 10607
= 1 10498
= 10498 1
* 173 1806
* 573 10474
* 10611 10612
* 580 10466
* 1 10614
= 10615 10491
* 359 1763
= 1 10617
= 10617 1
* 359 257
* 622 1458
= 10621 632
refl 10620
law 10623
subst 10622 257 573 1168 10624
+ 10153 1841
+ 8495 10626
+ 5 10627
= 1 10621
= 10621 1
+ 5 8495
* 1995 10631
* 1997 8478
= 10633 1
+ 10631 10626
+ 8478 1
+ 17 9851
= 10636 10637
spec 2862 8495 2863
spec 10638 10626 10639
* 51 10631
* 117 10631
+ 10641 10642
* 51 8478
* 132 8478
+ 10644 10645
= 10646 1
+ 10631 10642
+ 8478 10645
= 10649 10636
= 10645 1
+ 1841 10153
spec 1849 10153 1850
* 117 8495
+ 153 10654
* 132 8473
+ 151 10656
= 10657 1
+ 1841 10654
+ 1846 10656
= 10660 1847
= 10656 1
* 5 409
* 17 8467
= 10664 70
refl 10663
law 10666
subst 10665 409 8473 8863 10667
* 1841 17
* 1846 1
* 17 1854
= 10670 10671
spec 9887 117 9888
spec 10672 17 10673
* 153 17
* 151 117
= 10676 2991
refl 10675
law 10678
subst 10677 153 1841 1858 10679
= 1 10676
* 151 1
* 132 70
= 10682 10683
spec 9173 5 9174
spec 10684 17 10685
subst 10681 10675 10654 10686 10679
subst 10662 10675 10669 10680 10687
subst 10662 10669 10663 10674 10688
subst 10662 10663 10153 10668 10689
refl 10659
law 10691
subst 10661 10654 10153 10690 10692
+ 1 10656
= 10657 10694
refl 10655
law 10696
subst 10695 153 1841 1858 10697
subst 10658 10659 10652 10693 10698
* 132 25
+ 151 1854
= 10700 10701
* 425 8
+ 2090 2433
= 10703 10704
all 10705
spec 74 117 1168
spec 10706 5 10707
spec 10702 8495 10708
subst 10651 10655 10652 10699 10709
subst 10651 10652 10626 10653 10710
refl 10648
law 10712
subst 10650 10642 10626 10711 10713
+ 1 10645
= 10646 10715
= 10644 1
* 51 8495
+ 223 10718
+ 1512 9243
= 10720 1
+ 5 10718
+ 17 9243
= 10723 25
spec 56 8495 1168
refl 10722
law 10726
subst 10724 10718 8495 10725 10727
+ 1 9243
= 10720 10729
refl 10719
law 10731
subst 10730 223 5 1485 10732
subst 10721 10722 10631 10728 10733
spec 9263 8495 9269
subst 10717 10719 10631 10734 10735
refl 10643
law 10737
subst 10716 10641 10631 10736 10738
subst 10647 10648 10635 10714 10739
spec 2017 10631 2024
subst 10634 10643 10635 10740 10741
subst 10634 10635 10628 10640 10742
* 1995 257
* 1997 1458
= 10745 2015
= 1458 1
* 2895 5
* 1995 17
= 10749 1
+ 223 69
+ 1512 409
= 10752 1
+ 5 69
+ 17 409
= 10755 25
refl 10754
law 10757
subst 10756 69 8495 10054 10758
= 10752 10178
refl 10751
law 10761
subst 10760 223 5 1485 10762
subst 10753 10754 10631 10759 10763
= 9343 9346
spec 2022 17 2023
spec 10765 5 10766
subst 10750 10751 10631 10764 10767
= 1458 2027
= 359 1
spec 5587 51 5588
= 1 2030
= 2030 1
= 2039 198
refl 2926
law 10775
subst 10774 2655 17 2657 10776
addS 17 0
law 10778
subst 10773 2926 173 10777 10779
refl 2921
law 10781
subst 10772 2921 173 10780 10782
subst 10770 2921 2895 10771 10783
refl 257
law 10785
subst 10769 173 2895 10784 10786
subst 10747 10748 10631 10768 10787
refl 10744
law 10789
subst 10746 257 10631 10788 10790
* 1 1458
= 10621 10792
subst 10793 359 1995 2054 10624
subst 10630 10744 10632 10791 10794
subst 10630 10632 10628 10743 10795
subst 10629 10620 10628 10796 10624
* 2895 1992
+ 17 1846
* 1995 10799
= 10800 1
+ 8495 10153
+ 1992 10802
+ 8473 10252
+ 10799 10804
= 10805 1
+ 1841 10802
+ 5 10807
+ 1846 10804
+ 17 10809
= 10810 25
= 10809 1
+ 8495 10652
+ 1846 10252
+ 8473 10814
= 10815 9851
refl 10813
law 10817
subst 10816 10652 10626 10653 10818
+ 1846 9851
+ 8473 1847
= 10820 10821
+ 8604 8
+ 8604 1
+ 5 10824
= 10823 10825
all 10826
spec 34 1841 1168
spec 10827 8495 10828
spec 10822 10153 10829
subst 10812 10813 10627 10819 10830
refl 10808
law 10832
subst 10811 10807 10627 10831 10833
+ 10799 1
+ 17 1847
= 10835 10836
spec 2862 1841 2863
spec 10837 10802 10838
subst 10806 10808 10628 10834 10839
* 51 1992
* 17 1992
+ 10841 10842
* 51 10799
* 117 10799
+ 10844 10845
= 10846 1
+ 1992 10842
+ 10799 10845
= 10849 10835
= 10845 1
+ 69 10288
* 117 1846
+ 409 10853
= 10854 1
+ 8495 10288
+ 8473 10853
= 10857 9851
= 10853 1
* 8495 117
spec 9922 117 9923
* 409 132
= 10862 1855
refl 10298
law 10864
subst 10863 69 8495 10054 10865
= 1 10862
spec 10196 117 10197
subst 10867 10298 10288 10868 10865
subst 10859 10298 10860 10866 10869
subst 10859 10860 10153 10861 10870
refl 10856
law 10872
subst 10858 10288 10153 10871 10873
+ 1 10853
= 10854 10875
refl 10852
law 10877
subst 10876 69 8495 10054 10878
subst 10855 10856 10802 10874 10879
* 117 25
+ 409 314
= 10881 10882
spec 8690 5 8691
spec 10883 1841 10884
subst 10851 10852 10802 10880 10885
refl 10848
law 10887
subst 10850 10842 10802 10886 10888
+ 1 10845
= 10846 10890
= 10844 1
+ 223 9959
* 51 1846
+ 1512 10894
= 10895 1
+ 5 9959
+ 17 10894
= 10898 25
spec 56 1841 1168
refl 10897
law 10901
subst 10899 9959 1841 10900 10902
+ 1 10894
= 10895 10904
refl 10893
law 10906
subst 10905 223 5 1485 10907
subst 10896 10897 1992 10903 10908
spec 9263 1841 9269
subst 10892 10893 1992 10909 10910
refl 10843
law 10912
subst 10891 10841 1992 10911 10913
subst 10847 10848 10803 10889 10914
spec 10765 1992 10766
subst 10801 10843 10803 10915 10916
subst 10801 10803 10628 10840 10917
* 2895 1806
* 1995 1763
= 10920 9343
refl 10919
law 10922
subst 10921 1806 1992 2058 10923
* 1 1763
= 10617 10925
refl 10611
law 10927
subst 10926 173 2895 10784 10928
subst 10619 10919 10798 10924 10929
subst 10619 10798 10628 10918 10930
subst 10619 10628 10620 10797 10931
subst 10619 10620 4500 10625 10932
subst 10618 10611 4500 10933 10928
* 6068 1
= 10935 10491
= 1 10614
= 10614 1
* 573 359
* 10939 4500
* 580 622
* 10941 6068
* 1 6068
= 10942 10943
* 580 1
= 10945 10548
spec 66 573 1168
spec 10946 359 10947
refl 10940
law 10949
subst 10944 10939 4500 10948 10950
= 1 10942
* 10941 1
* 580 632
= 10953 10954
* 751 5
* 10956 1
* 751 59
= 10957 10958
all 10959
spec 86 573 1168
spec 10960 359 10961
spec 10955 4500 10962
subst 10952 10940 10612 10963 10950
subst 10938 10940 10440 10951 10964
refl 10612
law 10966
subst 10937 10612 10440 10965 10967
refl 10441
law 10969
subst 10936 10440 10612 10968 10970
subst 10616 4500 10611 10934 10971
* 1763 1
* 5071 10973
* 10617 10945
= 10974 10975
* 5117 59
* 751 1
* 629 10978
= 10977 10979
all 10980
* 3370 59
* 949 70
= 10982 10983
all 10984
all 10985
spec 415 173 1168
spec 10986 573 10987
spec 10981 1806 10988
spec 10976 10474 10989
subst 10610 10613 10441 10972 10990
refl 10495
law 10992
subst 10609 10495 10441 10991 10993
refl 10489
law 10995
subst 10608 10441 10495 10994 10996
subst 10494 10497 10480 10606 10997
+ 10486 1
= 10487 10999
refl 10485
law 11001
subst 11000 10439 10442 1168 11002
subst 10488 10489 10480 10998 11003
+ 10467 1
* 6069 11005
+ 10486 10584
= 11006 11007
* 10456 8
+ 10457 10590
= 11009 11010
all 11011
spec 74 4501 1168
spec 11012 10475 11013
spec 11008 1 11014
subst 10483 10485 10480 11004 11015
mp 10481 10482 11016
intro 11017
mp 10473 10477 11018
intro 11019
mp 10465 1168 11020
intro 11021
gen 11022
mp 10445 10454 11023
intro 11024
dne 11025
mp 10438 1168 11026
intro 11027
gen 11028
mp 10356 10429 11029
intro 11030
dne 11031
mp 10353 1168 11032
intro 11033
gen 11034
mp 439 1168 11035
intro 11036
dne 11037
intro 11038
intro 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
gen 11045
mp 462 10343 11046
intro 11047
* 8467 69
= 11049 1
* 117 83
* 117 69
* 132 11052
= 11053 1
* 117 8792
* 151 153
= 1 11056
spec 10684 70 10685
refl 411
law 11059
subst 11057 411 11055 11058 11060
= 11053 1854
= 11052 1
* 17 153
= 1 11064
= 11064 1
= 11064 70
refl 8792
law 11068
subst 11067 70 2027 2994 11069
subst 11066 10286 10149 10307 11070
subst 11065 8792 10149 11071 11069
* 17 64
= 10654 1
* 1 69
= 10663 59
refl 11075
law 11077
subst 11076 69 8495 10054 11078
* 2027 5
spec 9903 5 9904
* 70 5
= 10675 2027
refl 11082
law 11084
subst 11083 70 2027 2994 11085
= 1 10675
spec 9886 5 9913
subst 11087 11082 11073 11088 11085
subst 11074 11082 11080 11086 11089
subst 11074 11080 11075 11081 11090
subst 11074 11075 10149 11079 11091
= 11052 314
refl 83
law 11094
subst 11093 59 64 9879 11095
subst 11063 11073 10149 11092 11096
subst 11063 10149 8792 11072 11097
refl 11051
law 11099
subst 11062 83 8792 11098 11100
subst 11054 11055 411 11061 11101
spec 9172 59 9175
subst 11050 11051 411 11102 11103
gen 11104
gen 11105
gen 11106
gen 11107
mp 416 11048 11108
intro 11109
spec 398 1 1168
mp 305 11111 1168
* 17 9788
s 11113
= 976 11114
imp 11115 89
all 11116
imp 11117 89
s 59
* 6 11119
= 11120 402
spec 11116 11119 1168
s 64
* 198 11123
* 1 1
* 1 11125
s 11126
= 11124 11127
subst 2260 5 198 1168 2262
* 6 5
s 11130
* 4749 11131
= 11132 1
+ 11125 11126
+ 11125 11134
+ 11125 11135
+ 1 11136
+ 1 11137
+ 1 11138
+ 51 11139
+ 51 11140
* 198 198
* 198 11142
s 11143
* 6 6
* 6 11145
s 11146
= 1 11147
= 11147 1
+ 11140 51
+ 400 401
+ 400 11151
+ 400 11152
+ 5 11153
+ 5 11154
+ 5 11155
+ 51 11156
+ 11157 51
= 11158 1
+ 11139 51
+ 51 11160
+ 11156 51
+ 51 11162
= 11163 292
= 11162 1
+ 51 11138
+ 1 11166
spec 9299 11138 9301
+ 11138 51
+ 1 11169
+ 11155 51
+ 5 11171
= 11172 8
= 11171 1
+ 51 11137
+ 1 11175
spec 9299 11137 9301
+ 11137 51
+ 1 11178
+ 11154 51
+ 5 11180
= 11181 8
= 11180 1
+ 51 11136
+ 1 11184
spec 9299 11136 9301
+ 11136 51
+ 1 11187
+ 11153 51
+ 5 11189
= 11190 8
= 11189 1
+ 51 11135
+ 11125 11193
+ 400 292
+ 400 1
+ 51 11196
= 11195 11197
+ 9788 8
+ 9788 1
+ 5 11200
= 11199 11201
all 11202
spec 34 11125 1168
spec 11203 51 11204
spec 11198 11135 11205
+ 11135 51
+ 11125 11207
+ 11152 51
+ 400 11209
= 11210 11196
= 11209 1
+ 51 11134
+ 11125 11213
spec 11198 11134 11205
+ 11134 51
+ 11125 11216
+ 11151 51
+ 400 11218
= 11219 11196
= 11218 1
+ 51 11126
+ 11125 11222
spec 11198 11126 11205
+ 11126 51
+ 11125 11225
+ 401 51
+ 400 11227
= 11228 11196
+ 401 1
+ 1 401
= 11230 11231
spec 15 11126 1168
spec 11232 51 11233
refl 11226
law 11235
subst 11229 11225 11222 11234 11236
+ 11151 1
+ 400 11230
= 11238 11239
+ 9788 5
+ 11241 1
= 11242 11199
all 11243
spec 23 11125 1168
spec 11244 11126 11245
spec 11240 51 11246
subst 11221 11226 11223 11237 11247
subst 11221 11223 11213 11224 11248
refl 11217
law 11250
subst 11220 11216 11213 11249 11251
+ 11152 1
+ 400 11238
= 11253 11254
spec 11244 11134 11245
spec 11255 51 11256
subst 11212 11217 11214 11252 11257
subst 11212 11214 11193 11215 11258
refl 11208
law 11260
subst 11211 11207 11193 11259 11261
+ 11153 1
+ 400 11253
= 11263 11264
spec 11244 11135 11245
spec 11265 51 11266
subst 11192 11208 11194 11262 11267
subst 11192 11194 11184 11206 11268
refl 11188
law 11270
subst 11191 11187 11184 11269 11271
+ 11154 1
+ 5 11263
= 11273 11274
spec 22 11136 7825
spec 11275 51 11276
subst 11183 11188 11185 11272 11277
subst 11183 11185 11175 11186 11278
refl 11179
law 11280
subst 11182 11178 11175 11279 11281
+ 11155 1
+ 5 11273
= 11283 11284
spec 22 11137 7825
spec 11285 51 11286
subst 11174 11179 11176 11282 11287
subst 11174 11176 11166 11177 11288
refl 11170
law 11290
subst 11173 11169 11166 11289 11291
+ 11156 1
+ 5 11283
= 11293 11294
spec 22 11138 7825
spec 11295 51 11296
subst 11165 11170 11167 11292 11297
subst 11165 11167 11140 11168 11298
refl 11161
law 11300
subst 11164 11160 11140 11299 11301
+ 11157 1
+ 51 11293
= 11303 11304
spec 9834 11139 9835
spec 11305 51 11306
subst 11159 11161 11141 11302 11307
s 11140
= 1 11158
+ 11140 0
s 11311
+ 11157 0
s 11313
= 11314 198
add0 11140
law 11316
refl 11312
law 11318
subst 11315 11311 11140 11317 11319
addS 11140 0
law 11321
subst 11159 11312 11309 11320 11322
refl 11150
law 11324
subst 11310 11150 11309 11323 11325
= 11147 198
= 11146 1
+ 1 11125
+ 1 11329
+ 51 11330
* 292 11331
+ 5 400
+ 5 11333
+ 51 11334
* 2018 11335
= 11336 1
+ 1 11135
+ 11331 11338
+ 5 11152
+ 11335 11340
= 11341 1
+ 11330 11338
+ 51 11343
+ 11334 11340
+ 51 11345
= 11346 292
= 11345 1
+ 11329 11338
+ 1 11349
+ 11333 11340
+ 5 11351
= 11352 8
= 11351 1
+ 11125 11338
+ 1 11355
+ 400 11340
+ 5 11357
= 11358 8
+ 400 8
+ 5 11196
= 11360 11361
spec 11203 1 11204
spec 11362 11135 11363
refl 11356
law 11365
subst 11359 11355 11137 11364 11366
+ 11333 1
= 11368 11361
spec 22 11125 7825
spec 11369 11338 11370
subst 11354 11356 11138 11367 11371
refl 11350
law 11373
subst 11353 11349 11138 11372 11374
+ 11334 1
+ 5 11368
= 11376 11377
spec 22 11329 7825
spec 11378 11338 11379
subst 11348 11350 11139 11375 11380
refl 11344
law 11382
subst 11347 11343 11139 11381 11383
+ 11335 1
+ 51 11376
= 11385 11386
spec 9834 11330 9835
spec 11387 11338 11388
subst 11342 11344 11140 11384 11389
* 51 11331
* 1 11331
+ 11391 11392
* 51 11335
* 5 11335
+ 11394 11395
= 11396 1
+ 11331 11392
+ 11335 11395
= 11399 11385
= 11395 1
* 1 11330
+ 52 11402
* 5 11334
+ 3096 11404
= 11405 1
+ 1 11402
+ 5 11404
= 11408 8
= 11404 1
* 1 11329
+ 11125 11411
* 5 11333
+ 400 11413
= 11414 11196
* 5 8
+ 400 59
= 11416 11417
spec 73 1 3106
spec 11418 11125 11419
refl 11412
law 11421
subst 11415 11411 11134 11420 11422
spec 11418 11329 11419
subst 11410 11412 11135 11423 11424
refl 11407
law 11426
subst 11409 11402 11135 11425 11427
+ 1 11404
= 11405 11429
refl 11403
law 11431
subst 11430 52 1 3114 11432
subst 11406 11407 11338 11428 11433
spec 3121 11330 3122
subst 11401 11403 11338 11434 11435
refl 11398
law 11437
subst 11400 11392 11338 11436 11438
+ 1 11395
= 11396 11440
= 11394 1
* 51 11330
+ 9956 11443
* 51 11334
+ 9956 11445
= 11446 1
+ 51 11443
+ 51 11445
= 11449 292
= 11445 1
* 51 11329
+ 55 11452
* 51 11333
+ 223 11454
= 11455 1
+ 1 11452
+ 5 11454
= 11458 8
= 11454 1
* 51 11125
+ 55 11461
* 51 400
+ 223 11463
= 11464 1
+ 1 11461
+ 5 11463
= 11467 8
spec 56 11125 1168
refl 11466
law 11470
subst 11468 11461 11125 11469 11471
+ 1 11463
= 11464 11473
refl 11462
law 11475
subst 11474 55 1 3016 11476
subst 11465 11466 11329 11472 11477
spec 9267 1 9268
spec 9266 11125 11479
subst 11460 11462 11329 11478 11480
refl 11457
law 11482
subst 11459 11452 11329 11481 11483
+ 1 11454
= 11455 11485
refl 11453
law 11487
subst 11486 55 1 3016 11488
subst 11456 11457 11330 11484 11489
spec 9266 11329 11479
subst 11451 11453 11330 11490 11491
refl 11448
law 11493
subst 11450 11443 11330 11492 11494
+ 1 11445
= 11446 11496
refl 11444
law 11498
subst 11497 9956 51 9971 11499
subst 11447 11448 11331 11495 11500
spec 9978 11330 9979
subst 11442 11444 11331 11501 11502
refl 11393
law 11504
subst 11441 11391 11331 11503 11505
subst 11397 11398 11339 11439 11506
spec 2022 1 2023
spec 2021 11331 11508
subst 11337 11393 11339 11507 11509
subst 11337 11339 11140 11390 11510
* 292 11142
* 2018 11145
= 11513 2019
= 11145 1
* 292 292
* 2018 2018
= 11517 1
+ 292 11329
spec 9833 11329 10396
* 1 292
+ 9976 11521
* 51 2018
* 5 2018
+ 11523 11524
= 11525 1
+ 292 11521
+ 2018 11524
= 11528 9832
= 11524 1
+ 52 11125
+ 3096 400
+ 1 400
= 11532 11533
refl 11531
law 11535
subst 11534 52 1 3114 11536
spec 3121 1 3122
subst 11530 11531 11329 11537 11538
refl 11527
law 11540
subst 11529 11521 11329 11539 11541
+ 1 11524
= 11525 11543
= 11523 1
+ 9956 223
= 11546 1
+ 51 55
+ 51 223
= 11549 292
refl 11548
law 11551
subst 11550 55 1 3016 11552
+ 1 223
= 11546 11554
refl 9977
law 11556
subst 11555 9956 51 9971 11557
subst 11547 11548 292 11553 11558
spec 9978 1 9979
subst 11545 9977 292 11559 11560
refl 11522
law 11562
subst 11544 9976 292 11561 11563
subst 11526 11527 11519 11542 11564
spec 2021 292 11508
subst 11518 11522 11519 11565 11566
subst 11518 11519 11331 11520 11567
* 292 198
* 2018 6
= 11570 2019
refl 11569
law 11572
subst 11571 198 292 10418 11573
* 1 6
= 11145 11575
refl 11142
law 11577
subst 11576 198 292 10418 11578
subst 11515 11569 11516 11574 11579
subst 11515 11516 11331 11568 11580
refl 11512
law 11582
subst 11514 11142 11331 11581 11583
* 1 11145
= 11146 11585
refl 11143
law 11587
subst 11586 198 292 10418 11588
subst 11328 11512 11332 11584 11589
subst 11328 11332 11140 11511 11590
refl 11144
law 11592
subst 11327 11143 11140 11591 11593
subst 11149 11309 11150 11326 11594
subst 11149 11150 11141 11308 11595
subst 11148 11144 11141 11596 11593
+ 51 292
+ 51 11329
* 11598 11599
+ 51 2018
+ 51 11333
* 11601 11602
= 11603 1
+ 1 11338
+ 51 11605
+ 11599 11606
+ 5 11340
+ 51 11608
+ 11602 11609
= 11610 1
+ 11329 11606
+ 51 11612
+ 11333 11609
+ 51 11614
= 11615 292
= 11614 1
+ 11125 11606
+ 1 11618
+ 400 11609
+ 5 11620
= 11621 8
= 11620 1
+ 11125 11605
+ 51 11624
+ 400 11608
+ 51 11626
= 11627 292
= 11626 1
spec 11362 11338 11363
subst 11629 11356 11138 11367 11630
refl 11625
law 11632
subst 11628 11624 11138 11631 11633
spec 11198 11605 11205
subst 11623 11625 11166 11634 11635
refl 11619
law 11637
subst 11622 11618 11166 11636 11638
spec 11369 11606 11370
subst 11617 11619 11167 11639 11640
subst 11617 11167 11140 11168 11641
refl 11613
law 11643
subst 11616 11612 11140 11642 11644
+ 11602 1
+ 51 11368
= 11646 11647
spec 9834 11329 9835
spec 11648 11606 11649
subst 11611 11613 11141 11645 11650
* 51 11599
* 292 11599
+ 11652 11653
* 51 11602
* 2018 11602
+ 11655 11656
= 11657 1
+ 11599 11653
+ 11602 11656
= 11660 11646
= 11656 1
+ 1 11134
+ 11599 11663
+ 5 11151
+ 11602 11665
= 11666 1
+ 11329 11663
+ 51 11668
+ 11333 11665
+ 51 11670
= 11671 292
= 11670 1
+ 11125 11663
+ 1 11674
+ 400 11665
+ 5 11676
= 11677 8
spec 11362 11134 11363
refl 11675
law 11680
subst 11678 11674 11338 11679 11681
spec 11369 11663 11370
subst 11673 11675 11605 11682 11683
refl 11669
law 11685
subst 11672 11668 11605 11684 11686
spec 11648 11663 11649
subst 11667 11669 11606 11687 11688
* 1 11599
+ 11652 11690
* 5 11602
+ 11655 11692
= 11693 1
+ 11599 11690
+ 11602 11692
= 11696 11646
= 11692 1
+ 52 11411
+ 3096 11413
= 11700 1
+ 1 11411
+ 5 11413
= 11703 8
refl 11702
law 11705
subst 11704 11411 11134 11420 11706
+ 1 11413
= 11700 11708
refl 11699
law 11710
subst 11709 52 1 3114 11711
subst 11701 11702 11663 11707 11712
spec 3121 11329 3122
subst 11698 11699 11663 11713 11714
refl 11695
law 11716
subst 11697 11690 11663 11715 11717
+ 1 11692
= 11693 11719
= 11655 1
+ 9956 11452
+ 9956 11454
= 11723 1
+ 51 11452
+ 51 11454
= 11726 292
refl 11725
law 11728
subst 11727 11452 11329 11481 11729
= 11723 11485
refl 11722
law 11732
subst 11731 9956 51 9971 11733
subst 11724 11725 11599 11730 11734
spec 9978 11329 9979
subst 11721 11722 11599 11735 11736
refl 11691
law 11738
subst 11720 11652 11599 11737 11739
subst 11694 11695 11664 11718 11740
spec 2021 11599 11508
subst 11662 11691 11664 11741 11742
subst 11662 11664 11606 11689 11743
refl 11659
law 11745
subst 11661 11653 11606 11744 11746
+ 1 11656
= 11657 11748
refl 11654
law 11750
subst 11749 11652 11599 11737 11751
subst 11658 11659 11607 11747 11752
* 11601 1
+ 55 2019
= 11754 11755
spec 2022 292 2023
spec 11756 11599 11757
subst 11604 11654 11607 11753 11758
subst 11604 11607 11141 11651 11759
* 198 1
s 11761
* 11598 11762
* 11601 11131
= 11764 11754
= 11131 1
+ 11329 51
+ 11333 51
= 11768 1
+ 51 11125
+ 1 11770
spec 9299 11125 9301
+ 11125 51
+ 1 11773
+ 400 51
+ 5 11775
= 11776 8
= 11196 11533
spec 15 11125 1168
spec 11778 51 11779
refl 11774
law 11781
subst 11777 11773 11770 11780 11782
spec 11369 51 11370
subst 11769 11774 11771 11783 11784
subst 11769 11771 11599 11772 11785
s 11329
= 1 11768
+ 11329 0
s 11789
+ 11333 0
s 11791
= 11792 198
add0 11329
law 11794
refl 11790
law 11796
subst 11793 11789 11329 11795 11797
addS 11329 0
law 11799
subst 11769 11790 11787 11798 11800
refl 11767
law 11802
subst 11788 11767 11787 11801 11803
= 11131 198
= 11130 1
* 292 1
* 2018 5
= 11808 1
+ 55 11125
+ 223 400
= 11811 11533
refl 11810
law 11813
subst 11812 55 1 3016 11814
spec 2021 1 11508
subst 11809 11810 11329 11815 11816
= 11130 64
refl 11761
law 11819
subst 11818 198 292 10418 11820
subst 11806 11807 11329 11817 11821
refl 11762
law 11823
subst 11805 11761 11329 11822 11824
subst 11766 11787 11767 11804 11825
subst 11766 11767 11599 11786 11826
refl 11763
law 11828
subst 11765 11762 11599 11827 11829
* 1 11131
= 11132 11831
s 198
= 4749 1
+ 292 51
+ 2018 51
= 11836 1
+ 51 1852
+ 51 2917
= 11839 292
refl 11838
law 11841
subst 11840 1852 292 10401 11842
spec 9833 51 10396
subst 11837 11838 11598 11843 11844
s 292
= 1 11836
+ 292 0
s 11848
+ 2018 0
s 11850
= 11851 198
add0 292
law 11853
refl 11849
law 11855
subst 11852 11848 292 11854 11856
addS 292 0
law 11858
subst 11837 11849 11846 11857 11859
refl 11835
law 11861
subst 11847 11835 11846 11860 11862
= 4749 198
refl 11833
law 11865
subst 11864 198 292 10418 11866
subst 11834 11846 11835 11863 11867
subst 11834 11835 11598 11845 11868
* 11833 11762
refl 11870
law 11871
subst 11832 11833 11598 11869 11872
subst 11133 11763 11600 11830 11873
subst 11133 11600 11141 11760 11874
subst 11133 11141 11144 11597 11875
subst 11128 198 5 11129 11876
mp 11121 11122 11877
intro 11878
mp 11118 1168 11879
intro 11880
gen 11881
mp 201 11112 11882
intro 11883
dne 11884
intro 11885
gen 11886
mp 408 11110 11887
intro 11888
spec 203 1 1168
mp 305 2190 1168
mp 2186 11891 2197
intro 11892
mp 197 11890 11893
intro 11894
gen 11895
mp 399 11889 11896
intro 11897
imp 386 89
all 11899
= 6462 17
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 677 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
* 198 5
spec 376 11911 1168
spec 11910 17 11912
imp 685 89
all 11914
imp 11915 89
spec 11914 1 1168
imp 6469 685
* 442 1
+ 11919 5
= 11920 573
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 4229 11925
imp 11926 89
imp 11927 4238
all 11928
= 379 580
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 247 11934
imp 11935 89
= 580 249
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 247 11941
imp 11942 89
imp 11936 11943
all 11944
all 11945
spec 390 117 1168
spec 11946 17 11947
spec 11929 5 11948
spec 11918 1 11949
mp 386 11950 1168
mp 256 11917 11951
intro 11952
mp 11916 1168 11953
intro 11954
gen 11955
mp 11900 11913 11956
intro 11957
dne 11958
gen 11959
gen 11960
gen 11961
mp 397 11898 11962
intro 11963
mp 385 1168 6608
intro 11965
dne 11966
mp 247 1168 11967
mp 383 1168 1168
intro 11969
intro 11970
mp 385 1168 11971
intro 11972
dne 11973
spec 525 1 1168
= 425 1
= 1 6621
subst 11977 379 132 1168 6632
subst 11976 379 249 6633 11978
mp 250 11975 11979
intro 11980
mp 527 1168 11981
intro 11982
gen 11983
mp 382 11974 11984
intro 11985
dne 11986
mp 253 11968 11987
intro 11988
intro 11989
gen 11990
gen 11991
gen 11992
gen 11993
mp 391 11964 11994
intro 11995
= 365 173
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 363 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 375 12006
all 12007
= 7 173
imp 12009 89
all 12010
imp 12011 89
+ 976 5
= 12013 0
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12012 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
ind 375
+ 58 0
= 12025 0
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 296 12030
imp 12031 89
spec 12021 0 1168
mp 296 1168 10358
* 198 0
+ 12035 0
= 12036 0
spec 12027 0 1168
* 6 0
+ 12039 0
= 12040 1
mul0 198
law 12042
add0 12035
law 12044
subst 12041 12035 0 12043 12045
mp 12037 12038 12046
intro 12047
mp 12029 12034 12048
intro 12049
mp 12032 12033 12050
intro 12051
mp 12023 12024 12052
+ 632 5
= 12054 359
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 9457 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
mp 369 1168 1168
intro 12065
intro 12066
mp 371 1168 12067
intro 12068
dne 12069
+ 3356 5
= 12071 622
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 9548 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
= 6 359
imp 12082 89
= 4440 622
imp 12084 89
all 12085
imp 12086 89
+ 632 173
= 12088 359
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
spec 12079 6 1168
imp 2916 89
= 4445 5
imp 12098 89
all 12099
imp 12100 89
imp 12097 12101
imp 1185 12102
spec 215 6 1168
spec 12103 359 12104
mp 5788 12105 1168
mp 12083 12106 1168
mp 12087 1168 12107
+ 364 6
= 12109 173
spec 12090 1 1168
+ 629 173
= 12112 1
s 365
s 6654
= 12115 198
refl 12114
law 12117
subst 12116 365 17 1168 12118
addS 364 5
law 12120
subst 12113 12114 173 12119 12121
mp 12110 12111 12122
intro 12123
mp 12092 12108 12124
intro 12125
mp 12095 12096 12126
intro 12127
mp 12081 1168 12128
intro 12129
+ 632 0
= 12131 359
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 2271 12136
imp 12137 89
spec 12079 0 1168
spec 296 117 1168
mp 2271 1168 12140
* 359 198
+ 12142 0
= 12143 173
spec 12133 198 1168
+ 7093 0
= 12146 1
+ 364 359
= 6935 1
+ 64 1
+ 64 173
= 12150 12151
= 1 622
= 1 173
refl 6
law 12155
subst 12154 6 359 1168 12156
refl 359
law 12158
subst 12153 359 6 12157 12159
+ 58 6
refl 12161
law 12162
subst 12152 6 359 12160 12163
subst 12149 12109 173 12122 12164
mulS 359 1
law 12166
add0 12142
law 12168
subst 12147 12142 12148 12167 12169
subst 12147 12148 173 12165 12170
mp 12144 12145 12171
intro 12172
mp 12135 12141 12173
intro 12174
mp 12138 12139 12175
intro 12176
mp 12081 1168 12177
intro 12178
mp 12083 12130 12179
intro 12180
dne 12181
mp 12081 1168 12182
intro 12183
gen 12184
mp 368 12070 12185
intro 12186
dne 12187
intro 12188
mp 371 1168 6826
intro 12190
dne 12191
mp 363 12189 12192
mp 12064 1168 12193
intro 12194
gen 12195
mp 374 1168 12196
intro 12197
dne 12198
intro 12199
gen 12200
mp 12008 12053 12201
gen 12202
mp 377 11996 12203
intro 12204
= 8 359
imp 12206 89
all 12207
imp 12208 89
imp 12209 344
imp 305 12210
all 12211
imp 12212 348
imp 12213 89
imp 12214 89
imp 305 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 356 12220
all 12221
= 8 0
imp 12223 89
all 12224
imp 12225 89
imp 12226 344
imp 305 12227
all 12228
imp 12229 205
imp 12230 89
imp 12231 89
imp 305 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
ind 356
= 59 173
imp 12239 89
all 12240
imp 12241 89
imp 12226 12242
imp 305 12243
all 12244
imp 107 89
imp 12245 12246
imp 12247 89
imp 12248 89
imp 296 12249
imp 12250 89
spec 12235 198 1168
= 292 0
imp 12253 89
all 12254
imp 12255 89
spec 186 0 1168
imp 113 305
imp 301 12258
all 12259
spec 130 51 1168
spec 12260 1 12261
spec 12259 0 12262
mp 305 12263 1168
mp 12226 12264 1168
mp 12256 12257 12265
intro 12266
dne 12267
intro 12268
intro 12269
gen 12270
mp 12245 1168 12271
mp 107 12272 6444
intro 12273
mp 12248 12034 12274
intro 12275
mp 12251 12252 12276
intro 12277
mp 12237 12238 12278
= 8 622
imp 12280 89
all 12281
imp 12282 89
imp 12283 344
imp 305 12284
all 12285
imp 696 89
imp 12286 12287
imp 12288 89
imp 12289 89
imp 305 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
* 5 173
= 292 12296
imp 12297 89
all 12298
imp 12299 89
* 17 359
= 59 12301
imp 12302 89
all 12303
imp 12304 89
imp 12209 12305
imp 305 12306
all 12307
= 118 12296
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12308 12313
imp 12314 89
imp 12315 89
imp 12300 12316
imp 12317 89
spec 12293 11575 1168
= 292 173
imp 12320 89
all 12321
imp 12322 89
spec 312 1 1168
spec 311 6 12324
mp 305 12325 1168
spec 296 5 1168
mp 12323 12326 12327
mp 12300 1168 12328
imp 12154 89
= 70 117
imp 12331 89
all 12332
imp 12333 89
= 70 153
imp 12335 89
all 12336
imp 12337 89
imp 12334 12338
spec 325 1 1168
spec 324 5 12340
spec 12339 173 12341
imp 424 477
imp 305 12343
spec 12344 1 1168
mp 305 12345 1168
spec 327 17 9671
spec 214 173 7184
mp 12209 12348 1168
mp 12330 12349 1168
mp 363 12347 12350
mp 340 12346 12351
mp 344 12342 12352
mp 12305 1168 12353
intro 12354
= 64 12296
spec 12303 5 1168
= 2027 12301
subst 2194 1 173 1168 2196
* 1 359
= 364 12360
spec 66 173 1168
spec 12361 5 12362
subst 12358 173 1 12359 12363
mp 12356 12357 12364
intro 12365
mp 12305 1168 12366
intro 12367
mp 12330 12355 12368
intro 12369
dne 12370
intro 12371
intro 12372
gen 12373
mp 12308 1168 12374
= 8 12296
imp 12376 89
all 12377
imp 12378 89
spec 4107 1 4108
spec 7349 11575 12380
mp 126 12381 1168
spec 335 1 1168
spec 334 6 12383
mp 12323 12384 12327
mp 12379 12382 12385
mp 12312 12375 12386
intro 12387
mp 12315 12329 12388
intro 12389
mp 12318 12319 12390
intro 12391
intro 12392
mp 126 1168 1168
intro 12394
intro 12395
mp 349 1168 12396
intro 12397
dne 12398
mp 126 12393 12399
intro 12400
mp 347 1168 1168
intro 12402
intro 12403
mp 349 1168 12404
intro 12405
dne 12406
mp 347 12401 12407
intro 12408
mp 350 1168 1168
intro 12410
intro 12411
mp 352 1168 12412
intro 12413
dne 12414
mp 350 12409 12415
intro 12416
mp 352 1168 5750
intro 12418
dne 12419
mp 305 12417 12420
intro 12421
mp 353 12422 1168
mp 12295 1168 12423
intro 12424
gen 12425
mp 355 1168 12426
intro 12427
dne 12428
intro 12429
gen 12430
mp 12222 12279 12431
gen 12432
mp 358 12205 12433
intro 12434
+ 7878 1
= 12436 69
imp 12437 89
all 12438
imp 12439 89
= 25 7878
imp 12441 89
all 12442
imp 12443 89
= 118 8677
imp 12445 89
all 12446
imp 12447 89
+ 8677 1
= 12449 5
imp 12450 89
all 12451
imp 12452 89
imp 12453 126
imp 12448 12454
spec 7350 3096 7351
spec 12455 59 12456
= 5 3096
spec 7191 3096 7192
= 1 7878
refl 3096
law 12461
subst 12460 3096 5 7901 12462
mp 12458 12459 12463
mp 12444 12457 12464
= 12449 153
imp 12466 89
all 12467
imp 12468 89
imp 305 12469
imp 9479 12470
= 152 2076
imp 12472 89
all 12473
imp 12474 89
imp 113 12475
imp 7400 12476
all 12477
= 1361 117
imp 12479 89
all 12480
imp 12481 89
* 425 17
+ 12483 1
= 12484 153
imp 12485 89
all 12486
imp 12487 89
imp 113 12488
imp 12482 12489
all 12490
all 12491
spec 162 5 1168
spec 12492 5 12493
spec 12478 51 12494
spec 12471 1 12495
mp 1489 12496 1554
mp 305 12497 1168
mp 12440 12465 12498
intro 12499
gen 12500
gen 12501
mp 336 12435 12502
intro 12503
+ 2921 1
= 12505 2917
imp 12506 89
all 12507
imp 12508 89
= 3055 18
imp 12510 89
all 12511
imp 12512 89
imp 12513 7347
all 12514
spec 171 5 1168
spec 12515 1 12516
spec 169 51 12517
= 174 2917
imp 12519 89
all 12520
imp 12521 89
= 12505 173
imp 12523 89
all 12524
imp 12525 89
+ 2030 1
= 12527 359
imp 12528 89
all 12529
imp 12530 89
= 12527 5
imp 12532 89
all 12533
imp 12534 89
imp 1185 12535
imp 12531 12536
+ 2035 1
= 12538 17
imp 12539 89
all 12540
imp 12541 89
= 12538 5
imp 12543 89
all 12544
imp 12545 89
imp 113 12546
imp 12542 12547
all 12548
spec 130 2917 1168
spec 12549 6 12550
spec 12537 1852 12551
= 2917 6
imp 2923 12535
spec 115 2917 1168
spec 12554 6 12555
subst 12154 6 2018 2939 12156
subst 2923 2018 6 12557 2920
mp 12553 12556 12558
mp 12526 12552 12559
= 7 2917
imp 12561 89
all 12562
imp 12563 89
= 726 173
imp 12565 89
all 12566
imp 12567 89
imp 191 1185
imp 12568 12569
spec 1198 198 1199
spec 12570 1852 12571
mp 178 12572 1168
= 198 1852
imp 10399 191
spec 115 198 1168
spec 12575 1852 12576
subst 10402 1852 292 10401 10416
subst 10399 292 1852 12578 10418
mp 12574 12577 12579
mp 12564 12573 12580
mp 12522 12560 12581
mp 12509 12518 12582
intro 12583
gen 12584
gen 12585
mp 329 12504 12586
intro 12587
= 1854 409
imp 12589 89
all 12590
imp 12591 89
* 117 64
= 12593 69
spec 12590 64 1168
* 132 8495
= 12596 1
* 314 5
* 2076 17
= 12599 2027
refl 12598
law 12601
subst 12600 314 17 1168 12602
= 1 12599
spec 9173 1 9174
spec 8722 5 12605
subst 12604 12598 12593 12606 12602
subst 12597 12598 69 12603 12607
mp 12594 12595 12608
intro 12609
mp 12592 1168 12610
intro 12611
gen 12612
mp 317 1168 12613
intro 12614
dne 12615
intro 12616
gen 12617
gen 12618
gen 12619
mp 326 12588 12620
intro 12621
+ 9956 1
= 12623 69
imp 12624 89
all 12625
imp 12626 89
= 292 9956
imp 12628 89
all 12629
imp 12630 89
= 12623 5
imp 12632 89
all 12633
imp 12634 89
imp 12635 305
imp 12631 12636
spec 12260 9956 12261
spec 12637 59 12638
= 51 9956
= 51 1
imp 12641 305
spec 115 51 1168
spec 12642 9956 12643
= 1 9956
refl 9956
law 12646
subst 12645 9956 51 9971 12647
mp 12640 12644 12648
mp 12631 12639 12649
= 12623 153
imp 12651 89
all 12652
imp 12653 89
imp 305 12654
imp 554 12655
= 7411 2076
imp 12657 89
all 12658
imp 12659 89
imp 113 12660
imp 420 12661
all 12662
spec 7426 5 7427
spec 12663 51 12664
spec 12656 1 12665
mp 301 12666 1168
mp 305 12667 1168
mp 12627 12650 12668
intro 12669
intro 12670
gen 12671
gen 12672
mp 313 12622 12673
intro 12674
imp 102 296
spec 180 0 1168
spec 12676 1 12677
mp 102 12678 4122
gen 12679
mp 297 12675 12680
intro 12681
= 51 230
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 228 12687
imp 12688 89
= 51 249
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 247 12694
imp 12695 89
= 51 268
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 266 12701
imp 12702 89
imp 12696 12703
imp 241 12704
all 12705
all 12706
imp 12689 89
imp 12707 12708
imp 12709 89
imp 12710 89
imp 12689 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
spec 289 51 1168
s 9956
= 222 12718
imp 12719 89
all 12720
imp 12721 89
* 1 12718
+ 12723 51
= 51 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 12722 12729
imp 12730 89
* 173 51
s 12732
= 7 12733
imp 12734 89
all 12735
imp 12736 89
* 1 12733
+ 12738 5
= 51 12739
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 12737 12744
imp 12745 89
* 260 51
s 12747
= 259 12748
imp 12749 89
all 12750
imp 12751 89
* 1 12748
+ 12753 257
= 51 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 12752 12759
imp 12760 89
imp 12746 12761
imp 241 12762
all 12763
all 12764
imp 12731 89
imp 12765 12766
imp 12767 89
imp 12768 89
imp 12731 12769
imp 12770 89
spec 12714 51 1168
+ 221 0
= 12773 12718
spec 12720 0 1168
= 12773 1
+ 51 51
= 1 12718
= 12718 1
= 1 12777
= 12777 1
+ 51 0
s 12782
= 12783 198
add0 51
law 12785
refl 12783
law 12787
subst 12784 12782 51 12786 12788
addS 51 0
law 12790
subst 12781 12783 221 12789 12791
refl 12777
law 12793
subst 12780 12777 221 12792 12794
= 12718 198
refl 12718
law 12797
subst 12796 9956 51 9971 12798
subst 12779 221 12777 12795 12799
subst 12778 12718 12777 12800 12798
+ 12777 0
add0 12777
law 12803
= 12773 10404
refl 12773
law 12806
subst 12805 221 12777 12795 12807
subst 12776 12802 12777 12804 12808
subst 12776 12777 12718 12801 12809
mp 12774 12775 12810
intro 12811
mp 12722 1168 12812
* 0 12718
+ 12814 51
= 51 12815
spec 12726 0 1168
= 1 12815
= 12815 1
+ 0 51
spec 3 51 1168
= 12815 1852
= 12814 1
* 0 12777
spec 49 12777 1168
= 12814 48
refl 12814
law 12827
subst 12826 12718 12777 12800 12828
subst 12823 12824 0 12825 12829
refl 12815
law 12831
subst 12822 12814 0 12830 12832
subst 12819 12820 51 12821 12833
subst 12818 12815 51 12834 12832
mp 12816 12817 12835
intro 12836
mp 12728 12813 12837
intro 12838
mp 12731 1168 12839
mp 12765 1168 5839
mp 12731 12841 12839
intro 12842
mp 12768 12840 12843
intro 12844
mp 12771 12772 12845
intro 12846
mp 12716 12717 12847
intro 12848
mp 291 12682 12849
intro 12850
spec 4730 1 4731
mp 113 12852 1168
mp 192 12853 1168
mp 191 1201 12854
mp 209 12855 1168
mp 1176 1177 12856
intro 12857
dne 12858
intro 12859
intro 12860
gen 12861
gen 12862
mp 220 12851 12863
intro 12864
mp 197 11890 1168
spec 1119 1 1168
+ 622 5
= 12868 1
= 1 138
refl 140
law 12871
subst 12870 140 17 1168 12872
subst 3372 17 140 12873 3380
= 12868 133
+ 51 5586
+ 117 198
+ 132 6
= 1 12878
= 12878 1
+ 132 2018
= 12881 1
+ 51 3002
= 12883 292
spec 2032 1 2033
refl 3033
law 12886
subst 12884 118 5586 12885 12887
spec 2906 1 2912
subst 12882 3033 12876 12888 12889
= 12878 133
refl 12877
law 12892
subst 12891 198 292 10418 12893
subst 12880 3032 12876 12890 12894
subst 12879 12877 12876 12895 12893
+ 1995 1
+ 1997 5
= 12898 1
+ 1997 1
= 12900 2905
spec 9834 117 9835
spec 12901 1 12902
subst 12899 3033 12876 12888 12903
= 12868 13
refl 726
law 12906
subst 12905 359 1995 2054 12907
subst 12869 12897 12876 12904 12908
subst 12869 12876 12877 12896 12909
subst 12875 198 5 11129 12910
subst 12869 140 17 12874 12911
mp 1178 12867 12912
intro 12913
mp 1121 1168 12914
intro 12915
gen 12916
mp 201 12866 12917
intro 12918
dne 12919
mp 1181 1168 12920
intro 12921
= 117 118
= 1 2038
refl 2655
law 12925
subst 12924 2655 17 2657 12926
subst 12923 0 1 2197 12927
subst 3971 25 5 1168 12928
mp 37 1168 12929
intro 12930
dne 12931
mp 1181 1168 12932
intro 12933
mp 197 12922 12934
intro 12935
dne 12936
mp 1181 1168 12937
intro 12938
gen 12939
mp 112 1168 12940
intro 12941
dne 12942
intro 12943
intro 12944
gen 12945
gen 12946
mp 216 12865 12947
intro 12948
= 8 173
imp 12950 89
all 12951
imp 12952 89
imp 1114 12953
all 12954
imp 211 12955
all 12956
imp 102 89
imp 12958 12226
all 12959
ind 211
mp 102 1168 4122
intro 12962
dne 12963
intro 12964
gen 12965
mp 12960 12961 12966
= 25 359
imp 12968 89
all 12969
imp 12970 89
spec 180 1 1168
spec 179 17 12972
imp 12287 424
spec 12974 1 1168
= 623 6
imp 12976 89
all 12977
imp 12978 89
imp 696 12979
spec 180 17 1168
spec 12980 1 12981
mp 126 12982 1168
subst 1195 198 5 11129 12983
mp 1181 1168 12984
intro 12985
mp 348 12975 12986
mp 340 12973 12987
subst 12283 198 5 11129 12988
mp 12971 1168 12989
intro 12990
gen 12991
mp 201 12866 12992
intro 12993
dne 12994
mp 12953 1168 12995
intro 12996
spec 102 6 1168
subst 12209 0 1 2197 12998
mp 12953 1168 12999
intro 13000
mp 197 12997 13001
intro 13002
dne 13003
intro 13004
gen 13005
intro 13006
gen 13007
mp 12957 12967 13008
mp 212 12949 13009
intro 13010
= 198 0
imp 13012 89
= 6 198
imp 13014 89
all 13015
imp 13016 89
imp 13013 13017
imp 203 13018
all 13019
= 0 0
imp 13021 89
= 0 198
imp 13023 89
all 13024
imp 13025 89
imp 13022 13026
ind 203
mp 13021 1168 4125
intro 13029
dne 13030
intro 13031
mp 13027 13028 13032
= 198 198
spec 13015 1 1168
refl 198
law 13036
mp 13034 13035 13037
intro 13038
intro 13039
intro 13040
gen 13041
mp 13020 13033 13042
mp 204 13011 13043
intro 13044
mp 191 1201 1168
spec 115 1 1168
spec 114 5 13047
subst 2260 5 1 1168 2262
mp 2194 13048 13049
mp 209 13046 13050
mp 1176 1177 13051
intro 13052
intro 13053
gen 13054
gen 13055
mp 195 13045 13056
intro 13057
nz 1
law 13059
+ 5 198
= 13061 2924
+ 1 6
= 13063 10404
= 6 0
imp 13064 13065
+ 1 173
= 13067 13
= 173 5
imp 13068 13069
all 13070
spec 46 198 1168
spec 13071 0 13072
spec 13066 5 13073
+ 17 6
= 13075 1
= 1 2655
refl 2924
law 13078
subst 13077 2924 5 2929 13079
subst 10376 5 2924 13080 1168
+ 17 2018
= 13082 1
spec 2844 1 2850
subst 13083 9298 10373 10383 13084
= 13075 25
refl 13061
law 13087
subst 13086 198 292 10418 13088
subst 13076 9297 10373 13085 13089
subst 13076 10373 7 10394 13090
subst 13076 7 2924 13081 13091
mp 13062 13074 13092
mp 13012 13060 13093
mp 89 1168 13094
intro 13095
gen 13096
mp 184 1168 13097
intro 13098
dne 13099
intro 13100
gen 13101
mp 187 13058 13102
intro 13103
spec 12566 1 1168
+ 359 5
= 13106 198
= 1 140
refl 25
law 13109
subst 13108 25 5 1168 13110
subst 2260 5 25 13111 2262
= 13106 1
+ 51 42
s 25
= 1 2830
= 2830 1
+ 42 51
= 2837 1
+ 1 2895
spec 9299 17 9301
+ 1 2921
= 2852 8
refl 13122
law 13124
subst 13123 2921 2895 10771 13125
+ 2833 1
= 13127 2846
spec 22 17 7825
spec 13128 51 13129
subst 13119 13122 13120 13126 13130
subst 13119 13120 13114 13121 13131
s 42
= 1 2837
+ 42 0
s 13135
= 2871 198
add0 42
law 13138
refl 13136
law 13140
subst 13137 13135 42 13139 13141
addS 42 0
law 13143
subst 13119 13136 13133 13142 13144
refl 13118
law 13146
subst 13134 13118 13133 13145 13147
= 2830 198
spec 5587 1 5588
refl 13115
law 13151
subst 13149 25 42 13150 13152
subst 13117 13133 13118 13148 13153
subst 13117 13118 13114 13132 13154
subst 13116 13115 13114 13155 13152
+ 1995 5
= 13157 1
= 2898 292
refl 2843
law 13160
subst 13159 25 42 13150 13161
= 12897 3033
spec 9834 17 9835
spec 13163 1 13164
subst 13158 2843 13114 13162 13165
= 13106 13
refl 174
law 13168
subst 13167 173 2895 10784 13169
subst 13113 10384 13114 13166 13170
subst 13113 13114 13115 13156 13171
subst 13107 25 5 13112 13172
mp 175 13105 13173
intro 13174
mp 12568 1168 13175
intro 13176
gen 13177
mp 112 1168 13178
intro 13179
dne 13180
intro 13181
gen 13182
gen 13183
mp 181 13104 13184
intro 13185
spec 135 1 1168
+ 118 5
= 13188 18
= 3055 118
= 3002 117
imp 13190 13191
= 5283 8
= 5282 5
imp 13193 13194
all 13195
spec 40 118 1168
spec 13196 17 13197
spec 13192 5 13198
+ 3002 17
= 13200 1
+ 1 2833
+ 138 5
= 1 13203
= 13203 1
+ 2838 5
= 13206 1
+ 5 5586
spec 32 117 8123
+ 17 3002
= 13210 25
refl 2846
law 13212
subst 13211 118 5586 12885 13213
spec 2860 1 2864
subst 13207 2846 13208 13214 13215
subst 13207 13208 13202 13209 13216
= 13203 13
refl 164
law 13219
subst 13218 140 2833 2887 13220
subst 13205 13127 13202 13217 13221
subst 13204 164 13202 13222 13220
+ 5586 5
+ 5 132
+ 13225 17
= 13226 1
+ 1 140
+ 5 138
= 13229 8
refl 13228
law 13231
subst 13230 140 2833 2887 13232
+ 13225 1
= 13234 3036
spec 22 117 7825
spec 13235 5 13236
subst 13227 13228 13202 13233 13237
= 13200 42
refl 13188
law 13240
subst 13239 118 5586 12885 13241
subst 13201 13224 13202 13238 13242
subst 13201 13202 164 13223 13243
subst 13201 164 18 1168 13244
mp 13189 13199 13245
mp 119 13187 13246
intro 13247
mp 137 1168 13248
intro 13249
gen 13250
mp 167 1168 13251
intro 13252
dne 13253
intro 13254
gen 13255
gen 13256
gen 13257
mp 172 13186 13258
intro 13259
= 1936 151
imp 13261 89
all 13262
imp 13263 89
= 1948 1773
imp 13265 89
all 13266
imp 13267 89
+ 1841 1854
+ 1773 13269
= 13270 151
spec 13266 13269 1168
+ 1846 64
+ 1792 13273
= 13274 2991
= 1 7671
refl 536
law 13277
subst 13276 536 132 1168 13278
subst 6623 132 536 13279 6625
* 7671 5
+ 1846 13281
+ 1792 13282
* 7671 1
= 13283 13284
= 1 3002
refl 118
law 13287
subst 13286 118 17 1168 13288
subst 3372 17 118 13289 3380
= 13283 1
+ 1841 8604
+ 2982 13292
+ 64 13293
* 536 118
* 7671 3002
= 1 13296
= 13296 1
+ 5 425
* 13299 5586
+ 17 573
* 13301 13225
= 13302 1
+ 64 1841
+ 2982 8604
+ 13304 13305
+ 8495 1846
* 132 573
+ 7729 13308
+ 13307 13309
= 13310 1
+ 1841 13305
+ 64 13312
+ 1846 13309
+ 8495 13314
= 13315 8513
+ 1846 7756
+ 7729 1847
= 13317 13318
spec 10827 2982 10828
spec 13319 8604 13320
refl 13313
law 13322
subst 13316 13312 13293 13321 13323
+ 13307 1
+ 8495 1847
= 13325 13326
spec 8624 1841 8625
spec 13327 13305 13328
subst 13311 13313 13294 13324 13329
* 5 5586
* 425 5586
+ 13331 13332
* 17 13225
* 573 13225
+ 13334 13335
= 13336 1
+ 13304 13332
+ 13307 13335
= 13339 13325
= 13335 1
+ 2433 1773
+ 8324 1792
= 13343 1
+ 2982 1773
+ 7729 1792
= 13346 7756
spec 8330 117 8331
refl 13345
law 13349
subst 13347 1773 8604 13348 13350
+ 1 1792
= 13343 13352
refl 13342
law 13354
subst 13353 2433 2982 8332 13355
subst 13344 13345 13305 13351 13356
* 573 8
+ 8324 3140
= 13358 13359
* 580 8
* 580 5
+ 13362 10945
= 13361 13363
all 13364
spec 74 425 1168
spec 13365 1 13366
spec 13360 117 13367
subst 13341 13342 13305 13357 13368
refl 13338
law 13370
subst 13340 13332 13305 13369 13371
+ 1 13335
= 13336 13373
= 13334 1
+ 59 1841
+ 69 1846
= 13377 1848
refl 13376
law 13379
subst 13378 59 64 9879 13380
spec 7892 1 7893
spec 72 117 13382
subst 13375 13376 13304 13381 13383
refl 13333
law 13385
subst 13374 13331 13304 13384 13386
subst 13337 13338 13306 13372 13387
* 13301 1
+ 70 3140
= 13389 13390
* 140 1
+ 314 59
= 13392 13393
all 13394
spec 80 5 1168
spec 13395 425 13396
spec 13391 5586 13397
subst 13303 13333 13306 13388 13398
subst 13303 13306 13294 13330 13399
* 13299 118
* 13301 3002
= 13402 13389
refl 13401
law 13404
subst 13403 118 5586 12885 13405
* 1 3002
= 13296 13407
spec 7979 5 7980
refl 13295
law 13410
subst 13408 536 13299 13409 13411
subst 13298 13401 13300 13406 13412
subst 13298 13300 13294 13400 13413
subst 13297 13295 13294 13414 13411
+ 2982 1841
+ 64 13416
+ 8604 13417
+ 7729 1846
+ 8495 13419
+ 13308 13420
= 13421 1
+ 8604 13416
+ 64 13423
+ 13308 13419
+ 8495 13425
= 13426 8513
= 13425 1
+ 8604 1841
+ 2982 13429
+ 13308 1846
+ 7729 13431
= 13432 7756
+ 13308 1
+ 1 13308
= 13434 13435
spec 15 8604 1168
spec 13436 1841 13437
refl 13430
law 13439
subst 13433 13429 13292 13438 13440
+ 13308 7756
+ 7729 13434
= 13442 13443
* 425 580
+ 13445 8
+ 13445 1
+ 5 13447
= 13446 13448
all 13449
spec 34 8604 1168
spec 13450 2982 13451
spec 13444 1841 13452
subst 13428 13430 13293 13441 13453
refl 13424
law 13455
subst 13427 13423 13293 13454 13456
+ 13308 8513
+ 8495 13434
= 13458 13459
spec 13450 64 13451
spec 13460 13416 13461
subst 13422 13424 13294 13457 13462
* 536 1
+ 1841 13464
+ 8604 13465
+ 13308 13282
= 13467 13434
= 13282 1
+ 64 2982
+ 1841 13470
+ 8495 7729
+ 1846 13472
= 13473 1
+ 1841 2982
+ 64 13475
+ 1846 7729
+ 8495 13477
= 13478 8513
spec 1849 2982 1850
refl 13476
law 13481
subst 13479 13475 13416 13480 13482
+ 1846 8513
= 13484 13326
spec 10827 64 10828
spec 13485 2982 13486
subst 13474 13476 13417 13483 13487
= 13282 1847
= 13281 1
* 13299 1
* 13301 5
= 13492 1
+ 59 2433
+ 69 8324
= 13495 1
+ 64 2433
+ 8495 8324
= 13498 8513
refl 13497
law 13500
subst 13499 2433 2982 8332 13501
= 13495 8336
refl 13494
law 13504
subst 13503 59 64 9879 13505
subst 13496 13497 13470 13502 13506
spec 13391 1 13397
subst 13493 13494 13470 13507 13508
= 13281 64
refl 13464
law 13511
subst 13510 536 13299 13409 13512
subst 13490 13491 13470 13509 13513
refl 13465
law 13515
subst 13489 13464 13470 13514 13516
subst 13469 13471 13417 13488 13517
refl 13466
law 13519
subst 13468 13465 13417 13518 13520
+ 1 13282
= 13283 13522
+ 1773 13465
refl 13524
law 13525
subst 13523 1773 8604 13348 13526
subst 13291 13466 13418 13521 13527
subst 13291 13418 13294 13463 13528
subst 13291 13294 13295 13415 13529
subst 13285 118 17 13290 13530
subst 13275 536 132 13280 13531
mp 13271 13272 13532
intro 13533
mp 13268 1168 13534
intro 13535
gen 13536
mp 121 1168 13537
intro 13538
dne 13539
mp 13264 1168 13540
intro 13541
gen 13542
mp 136 1168 13543
intro 13544
dne 13545
intro 13546
intro 13547
gen 13548
gen 13549
gen 13550
gen 13551
mp 163 13260 13552
intro 13553
+ 2816 1
= 13555 138
imp 13556 89
all 13557
imp 13558 89
+ 1024 1
= 13560 2816
imp 13561 89
all 13562
imp 13563 89
+ 2816 8
= 13565 138
spec 13562 8 1168
+ 1024 18
= 13568 5586
+ 7671 1
= 13568 13570
= 13568 1
+ 5 2962
+ 1 13573
+ 536 118
+ 7671 3002
= 1 13576
= 13576 1
+ 13299 5586
+ 13301 13225
= 13580 1
+ 1 2962
+ 5 13582
spec 32 2962 8123
+ 425 5586
+ 5 13585
+ 573 13225
+ 17 13587
= 13588 25
= 13587 1
+ 1 2816
+ 5 1024
= 13592 8
spec 7979 117 7980
refl 13591
law 13595
subst 13593 2816 2962 13594 13596
+ 573 8
+ 5 5339
= 13598 13599
+ 580 8
+ 5 3675
= 13601 13602
all 13603
spec 34 425 1168
spec 13604 1 13605
spec 13600 117 13606
subst 13590 13591 13582 13597 13607
refl 13586
law 13609
subst 13589 13585 13582 13608 13610
+ 13301 1
+ 17 5339
= 13612 13613
spec 2862 425 2863
spec 13614 5586 13615
subst 13581 13586 13583 13611 13616
subst 13581 13583 13574 13584 13617
+ 13299 118
+ 13301 3002
= 13620 13612
refl 13619
law 13622
subst 13621 118 5586 12885 13623
+ 1 3002
= 13576 13625
refl 13575
law 13627
subst 13626 536 13299 13409 13628
subst 13578 13619 13579 13624 13629
subst 13578 13579 13574 13618 13630
subst 13577 13575 13574 13631 13628
+ 2962 13
+ 132 573
+ 13634 7834
= 13635 1
+ 1 13299
+ 117 13637
+ 5 13301
+ 132 13639
= 13640 1
+ 117 13299
+ 1 13642
+ 132 13301
+ 5 13644
= 13645 8
+ 132 25
= 13647 2859
spec 2910 5 2911
spec 13648 425 13649
refl 13643
law 13651
subst 13646 13642 13573 13650 13652
spec 3037 13299 8267
subst 13641 13643 13574 13653 13654
+ 425 13
+ 117 13656
+ 573 7834
+ 132 13658
= 13659 133
= 13658 1
+ 1 536
+ 5 7671
= 13663 8
refl 13662
law 13665
subst 13664 536 13299 13409 13666
spec 13600 5 13606
subst 13661 13662 13637 13667 13668
refl 13657
law 13670
subst 13660 13656 13637 13669 13671
+ 13634 1
+ 132 5339
= 13673 13674
+ 536 1
= 13676 2907
all 13677
spec 23 117 1168
spec 13678 425 13679
spec 13675 13 13680
subst 13636 13657 13638 13672 13681
subst 13636 13638 13574 13655 13682
+ 2962 8
+ 13634 18
= 13685 13673
refl 13684
law 13687
subst 13686 8 13 8069 13688
+ 1 18
= 13568 13690
refl 13565
law 13692
subst 13691 2816 2962 13594 13693
subst 13572 13684 13633 13689 13694
subst 13572 13633 13574 13683 13695
subst 13572 13574 13575 13632 13696
subst 13571 118 17 13290 13697
subst 13569 536 132 13280 13698
mp 13566 13567 13699
intro 13700
mp 13564 1168 13701
intro 13702
gen 13703
mp 121 1168 13704
intro 13705
dne 13706
mp 13559 1168 13707
intro 13708
gen 13709
mp 136 1168 13710
intro 13711
dne 13712
intro 13713
intro 13714
gen 13715
gen 13716
gen 13717
gen 13718
mp 150 13554 13719
intro 13720
= 3035 17
spec 12480 8 1168
+ 425 18
= 13724 1
= 13724 13
= 1 5282
subst 13727 3002 117 1168 5417
refl 117
law 13729
subst 9626 117 3002 13728 13730
+ 1 13225
+ 5282 5
= 1 13733
= 13733 1
+ 5583 5
= 13736 1
+ 5 2031
spec 32 132 8123
+ 17 536
= 13740 25
spec 3046 1 3047
refl 3036
law 13743
subst 13741 133 2031 13742 13744
+ 5583 1
+ 17 1361
= 13746 13747
spec 2862 132 2863
spec 13748 1 13749
subst 13737 3036 13738 13745 13750
subst 13737 13738 13732 13739 13751
= 13733 13
spec 3046 5 3047
refl 3055
law 13755
subst 13753 3002 13225 13754 13756
subst 13735 13234 13732 13752 13757
subst 13734 3055 13732 13758 13756
+ 132 13
+ 425 7834
= 13761 1
+ 5 5282
= 13763 8
refl 13625
law 13765
subst 13764 3002 13225 13754 13766
all 13600
spec 34 132 1168
spec 13768 1 13769
spec 2909 5 13770
subst 13762 13625 13732 13767 13771
= 13724 1361
refl 3035
law 13774
subst 13773 8 13 8069 13775
subst 13725 13760 13732 13772 13776
subst 13725 13732 3055 13759 13777
subst 13726 3002 117 13731 13778
subst 13725 118 17 13290 13779
mp 13722 13723 13780
intro 13781
mp 12482 1168 13782
intro 13783
gen 13784
mp 121 1168 13785
intro 13786
dne 13787
mp 7347 1168 13788
intro 13789
gen 13790
mp 121 1168 13791
intro 13792
dne 13793
intro 13794
intro 13795
gen 13796
gen 13797
gen 13798
mp 131 13721 13799
intro 13800
= 2924 1
spec 111 0 1168
= 2655 1
subst 13804 5 1 1168 2929
mp 13802 13803 13805
intro 13806
intro 13807
gen 13808
gen 13809
mp 116 13801 13810
intro 13811
= 1852 198
spec 105 51 1168
= 1 6
subst 13815 198 292 10418 13037
subst 10403 292 198 13816 10401
mp 13813 13814 13817
intro 13818
gen 13819
mp 108 13812 13820
intro 13821
spec 100 1 1168
spec 3 1 1168
mp 3 13823 13824
intro 13825
gen 13826
mp 103 13822 13827
intro 13828
= 10404 1
spec 95 0 1168
mp 13830 13831 10408
intro 13832
gen 13833
mp 98 13829 13834
intro 13835
spec 90 51 1168
mp 53 13837 3114
intro 13838
gen 13839
mp 93 13836 13840
intro 13841
* 69 198
* 5 198
* 17 13844
= 13843 13845
imp 84 13846
all 13847
* 59 0
* 1 0
* 5 13850
= 13849 13851
ind 84
* 69 0
= 13854 1
* 5 0
= 4140 70
= 1 13856
mul0 1
law 13859
refl 13850
law 13861
subst 13858 13850 0 13860 13862
refl 13856
law 13864
subst 13857 0 13850 13863 13865
= 1 4140
mul0 5
law 13868
subst 13867 13856 0 13869 13865
subst 2186 13856 13851 13866 13870
mul0 59
law 13872
subst 13855 0 13851 13871 13873
mp 13852 13853 13874
* 409 6
= 13876 1
+ 82 69
* 409 5
+ 13879 409
= 13880 1
+ 83 69
+ 11052 409
= 13883 1
+ 59 5
* 17 13885
+ 69 17
* 117 13887
= 13888 314
* 17 6
= 1 13890
mulS 5 1
law 13892
refl 13844
law 13894
subst 13891 13844 13885 13893 13895
refl 13886
law 13897
subst 13889 13885 13844 13896 13898
= 1 13888
+ 69 1
* 117 13901
+ 11052 314
= 13902 13903
spec 8690 59 8691
spec 13904 5 13905
subst 13900 13886 13882 13906 13898
subst 13884 13886 13845 13899 13907
= 13880 10178
refl 13878
law 13910
subst 13909 82 83 1168 13911
subst 13881 13882 13845 13908 13912
mulS 69 1
law 13914
subst 13877 13878 13845 13913 13915
intro 13916
gen 13917
mp 13848 13875 13918
gen 13919
gen 13920
mp 87 13842 13921
intro 13922
+ 117 17
* 13924 5
= 13925 1
* 1 18
* 5 13924
= 13928 1
+ 2027 64
+ 1841 8495
= 13931 1
+ 70 64
+ 153 8495
= 13934 4082
spec 66 1 1168
spec 65 5 13936
refl 13933
law 13938
subst 13935 64 59 13937 13939
+ 1 8495
= 13931 13941
spec 65 17 13936
refl 13930
law 13944
subst 13942 2027 70 13943 13945
subst 13932 13933 77 13940 13946
spec 3105 5 3107
subst 13929 13930 77 13947 13948
* 13924 1
* 1 13924
= 13950 13951
spec 66 18 1168
spec 13952 1 13953
subst 13926 13927 77 13949 13954
gen 13955
gen 13956
gen 13957
mp 81 13923 13958
intro 13959
* 17 13061
* 17 198
+ 69 13962
= 13961 13963
imp 72 13964
all 13965
* 5 10404
+ 59 13856
= 13967 13968
ind 72
* 17 2924
= 13971 1
= 69 1
+ 59 0
+ 69 0
= 13975 13901
refl 13974
law 13977
subst 13976 0 13856 13870 13978
= 1 13975
add0 59
law 13981
subst 13980 13974 59 13982 13978
subst 13973 13974 13968 13979 13983
= 13971 70
refl 13967
law 13986
subst 13985 10404 1 10408 13987
subst 13972 59 13968 13984 13988
mp 13969 13970 13989
* 117 13075
= 13991 1
* 17 9
s 18
* 117 13994
= 13995 1
+ 68 17
* 117 18
+ 13998 117
= 13999 1
+ 71 17
+ 409 153
+ 14002 117
= 14003 1
+ 70 17
+ 69 14005
+ 153 117
+ 409 14007
+ 409 1
= 14008 14009
* 117 6
= 1 14011
mulS 17 1
law 14013
refl 13962
law 14015
subst 14012 13962 14005 14014 14016
refl 14006
law 14018
subst 14010 14005 13962 14017 14019
+ 14002 1
+ 409 4082
= 14021 14022
+ 8467 5
+ 14024 1
+ 8467 8
= 14025 14026
all 14027
spec 23 69 1168
spec 14028 70 14029
spec 14023 17 14030
subst 14004 14006 13963 14020 14031
= 13999 5586
refl 13997
law 14034
subst 14033 68 71 1168 14035
subst 14000 14001 13963 14032 14036
mulS 17 8
law 14038
subst 13996 13997 13963 14037 14039
= 13991 314
addS 5 1
law 14042
refl 13961
law 14044
subst 14041 13061 9 14043 14045
subst 13992 13993 13963 14040 14046
intro 14047
gen 14048
mp 13966 13990 14049
gen 14050
gen 14051
mp 75 13960 14052
intro 14053
= 13844 11911
imp 65 14055
all 14056
= 13850 48
ind 65
= 13856 1
* 0 5
= 1 14061
spec 49 1 1168
refl 48
law 14064
subst 14062 48 0 14063 14065
subst 14060 0 48 14066 13860
mp 14058 14059 14067
= 13890 1
= 13887 1
+ 64 5
= 1 4746
spec 62 1 1168
spec 61 5 14073
refl 11911
law 14075
subst 14072 11911 14071 14074 14076
= 13887 42
refl 13885
law 14079
subst 14078 59 64 1168 14080
subst 14070 14071 11911 14077 14081
subst 14069 13885 11911 14082 13893
intro 14083
gen 14084
mp 14057 14068 14085
gen 14086
mp 67 14054 14087
intro 14088
* 6 198
+ 13844 198
= 14090 14091
imp 61 14092
all 14093
+ 13850 0
= 12035 14095
ind 61
= 12039 1
+ 13856 0
= 1 14099
add0 13850
law 14101
refl 14095
law 14103
subst 14100 14095 13850 14102 14104
subst 2186 13850 14095 14105 13863
subst 14098 0 14095 14106 12043
mp 14096 14097 14107
* 173 6
= 14109 1
+ 257 173
= 14111 1
+ 60 6
+ 69 5
+ 14114 173
= 14115 1
+ 60 5
s 14117
+ 14114 17
s 14119
= 14120 1
+ 13885 1
s 14122
+ 13887 5
s 14124
= 14125 1
+ 13885 198
+ 13887 6
= 14128 13063
refl 14127
law 14130
subst 14129 13885 13844 13896 14131
= 1 14128
addS 13885 1
law 14134
subst 14133 14127 14123 14135 14131
subst 14126 14127 14091 14132 14136
= 14120 198
+ 14114 1
+ 13901 5
= 14139 14140
+ 506 1
+ 14009 5
= 14142 14143
all 14144
spec 29 59 1168
spec 14145 1 14146
spec 14141 5 14147
refl 14118
law 14149
subst 14138 14117 14122 14148 14150
subst 14121 14123 14091 14137 14151
addS 60 5
law 14153
subst 14116 14118 14091 14152 14154
= 14111 13067
subst 14156 58 60 1168 12163
subst 14112 14113 14091 14155 14157
mulS 6 1
law 14159
subst 14110 12161 14091 14158 14160
intro 14161
gen 14162
mp 14094 14108 14163
gen 14164
mp 63 14089 14165
intro 14166
* 51 198
= 14168 198
imp 56 14169
all 14170
* 51 0
= 14172 0
ind 56
mul0 51
law 14175
mp 14173 14174 14176
* 51 6
= 14178 1
+ 55 51
+ 223 51
= 14181 1
+ 55 0
s 14183
+ 223 0
s 14185
= 14186 1
s 55
= 224 198
refl 14188
law 14190
subst 14189 55 1 1168 14191
= 14186 198
add0 55
law 14194
refl 14184
law 14196
subst 14193 14183 55 14195 14197
subst 14187 14188 198 14192 14198
addS 55 0
law 14200
subst 14182 14184 198 14199 14201
mulS 51 1
law 14203
subst 14179 14180 198 14202 14204
intro 14205
gen 14206
mp 14171 14177 14207
mp 57 14167 14208
intro 14209
= 3096 1
+ 13850 1
+ 13856 5
= 14213 1
= 14213 13
refl 14212
law 14216
subst 14215 13850 0 13860 14217
subst 14214 2 1 13824 14218
mulS 1 0
law 14220
subst 14211 14212 1 14219 14221
gen 14222
mp 54 14210 14223
intro 14224
* 0 198
= 14226 0
imp 49 14227
all 14228
* 0 0
= 14230 0
ind 49
mul0 0
law 14233
mp 14231 14232 14234
* 0 6
= 14236 1
+ 48 0
+ 14061 0
= 14239 1
add0 48
law 14241
subst 14240 48 0 1168 14242
mulS 0 1
law 14244
subst 14237 14238 0 14243 14245
intro 14246
gen 14247
mp 14229 14235 14248
mp 50 14225 14249
intro 14250
= 118 25
imp 14252 3368
= 133 8
= 132 5
imp 14254 14255
all 14256
spec 40 17 1168
spec 14257 5 14258
spec 14253 1 14259
= 140 1
= 2833 1
spec 14 5 10400
subst 14262 13 8 14263 1168
subst 14261 42 8 14264 13150
mp 36 14260 14265
intro 14266
gen 14267
gen 14268
gen 14269
mp 47 14251 14270
intro 14271
+ 17 198
= 14273 13061
imp 14274 37
imp 38 14275
all 14276
= 2924 10404
imp 14278 109
ind 38
subst 13804 10404 1 10408 1168
subst 2618 2924 1 14281 13080
intro 14282
mp 14279 14280 14283
= 13115 9
inj 25 8
law 14286
= 2829 1
subst 14288 13061 9 14043 1168
= 1 2829
addS 17 1
law 14291
refl 14273
law 14293
subst 14290 14273 13115 14292 14294
subst 13117 14273 9 14289 14295
mp 14285 14287 14296
mp 36 1168 14297
intro 14298
intro 14299
gen 14300
mp 14277 14284 14301
gen 14302
gen 14303
mp 41 14272 14304
intro 14305
+ 117 18
= 14307 1
+ 13924 5
= 14309 1
+ 7834 1
+ 17 117
+ 14312 1
= 14313 8540
spec 2862 17 2863
spec 14314 1 14315
= 14309 13
spec 5587 5 5588
refl 19
law 14319
subst 14317 18 7834 14318 14320
subst 14310 14311 31 14316 14321
= 1 14309
+ 13924 1
= 14324 8539
spec 3057 5 3058
spec 14325 1 14326
subst 14323 19 20 14327 14320
subst 14308 19 31 14322 14328
gen 14329
gen 14330
gen 14331
mp 35 14306 14332
intro 14333
+ 17 13
+ 140 17
= 1 14336
spec 3057 1 3058
spec 2861 5 14338
refl 26
law 14340
subst 14337 26 14335 14339 14341
= 14307 118
refl 20
law 14344
subst 14343 8 13 8069 14345
subst 14308 14335 26 14342 14346
subst 14310 20 26 14347 14327
gen 14348
gen 14349
gen 14350
mp 30 14334 14351
intro 14352
+ 18 198
+ 17 13061
= 14354 14355
imp 21 14356
all 14357
+ 8 0
+ 5 10404
= 14359 14360
ind 21
+ 18 0
= 14363 1
= 18 25
= 1 2924
refl 10404
law 14367
subst 14366 10404 1 10408 14368
refl 8
law 14370
subst 14365 1 10404 14369 14371
add0 8
law 14373
subst 14364 8 14360 14372 14374
mp 14361 14362 14375
+ 13924 6
= 14377 1
s 19
s 14309
= 14380 1
s 20
s 14307
= 14383 1
+ 17 9
+ 117 13994
= 14386 118
= 1 13075
subst 14388 13061 9 14043 13088
refl 14385
law 14390
subst 14387 9 13061 14389 14391
= 1 14386
addS 17 8
law 14394
subst 14393 14385 14382 14395 14391
subst 14384 14385 14355 14392 14396
= 14380 198
refl 14379
law 14399
subst 14398 19 20 1168 14400
subst 14381 14382 14355 14397 14401
addS 18 1
law 14403
subst 14378 14379 14355 14402 14404
intro 14405
gen 14406
mp 14358 14376 14407
gen 14408
gen 14409
mp 24 14353 14410
intro 14411
= 13061 10368
imp 14 14413
all 14414
= 10404 2
ind 14
+ 0 5
= 1 14418
refl 2
law 14420
subst 14419 2 1 13824 14421
subst 13802 1 2 14422 10408
mp 14416 14417 14423
= 13994 1
s 13
= 1 10371
spec 11 1 1168
spec 10 5 14428
subst 14427 10368 14426 14429 10420
= 13994 198
refl 9
law 14432
subst 14431 8 13 1168 14433
subst 14425 14426 10368 14430 14434
subst 13076 9 10368 14435 14043
intro 14436
gen 14437
mp 14415 14424 14438
gen 14439
mp 16 14412 14440
intro 14441
+ 6 198
s 13061
= 14443 14444
imp 10 14445
all 14446
+ 198 0
= 14448 10405
ind 10
+ 6 0
= 14451 1
subst 13014 1 10404 14369 13037
add0 198
law 14454
subst 14452 198 10405 14453 14455
mp 14449 14450 14456
+ 173 6
= 14458 1
s 7
s 10374
= 14461 1
s 9
s 13994
= 14464 198
refl 14463
law 14466
subst 14465 9 13061 14389 14467
= 14461 198
refl 14460
law 14470
subst 14469 7 9 1168 14471
subst 14462 14463 14444 14468 14472
addS 6 1
law 14474
subst 14459 14460 14444 14473 14475
intro 14476
gen 14477
mp 14447 14457 14478
gen 14479
mp 12 14442 14480
intro 14481
+ 0 198
= 14483 198
imp 3 14484
all 14485
+ 0 0
= 14487 0
ind 3
add0 0
law 14490
mp 14488 14489 14491
+ 0 6
= 14493 1
s 2
s 14418
= 14496 198
refl 14495
law 14498
subst 14497 2 1 1168 14499
addS 0 1
law 14501
subst 14494 14495 198 14500 14502
intro 14503
gen 14504
mp 14486 14492 14505
mp 4 14482 14506"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))) :=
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
