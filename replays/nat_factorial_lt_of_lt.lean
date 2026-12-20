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
s 4
+ 10 2
v n2
= 11 12
imp 13 6
all 14
imp 15 6
s 1
+ 17 2
* 1 4
s 19
= 18 20
imp 21 6
all 22
imp 23 6
* 2 20
+ 25 1
= 12 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 24 31
imp 32 6
s 12
+ 34 2
v n7
= 35 36
imp 37 6
all 38
imp 39 6
v n3
* 34 41
s 42
= 11 43
imp 44 6
all 45
imp 46 6
v n4
* 2 43
+ 49 4
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
* 34 4
s 58
+ 59 2
s 34
* 61 41
s 62
= 60 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 58
= 48 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
imp 57 76
imp 40 77
all 78
all 79
s 48
+ 81 2
v n5
s 83
* 84 4
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 48
= 12 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 80 100
imp 101 6
imp 102 6
imp 33 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
v n8
= 35 112
imp 113 6
all 114
imp 115 6
imp 116 77
all 117
all 118
s 41
+ 120 2
v n6
s 122
* 123 4
s 124
= 121 125
imp 126 6
all 127
imp 128 6
* 2 125
+ 130 41
= 12 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
imp 138 6
imp 119 139
imp 140 6
imp 141 6
imp 33 142
imp 143 6
imp 144 6
all 145
imp 146 6
imp 147 6
all 148
imp 149 6
= 35 4
imp 151 6
all 152
imp 153 6
imp 150 154
imp 111 155
all 156
all 157
imp 16 158
imp 9 159
all 160
all 161"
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
s 132
+ 221 1
= 222 117
imp 223 89
all 224
imp 225 89
+ 51 1
= 227 17
imp 228 89
all 229
imp 230 89
s 151
+ 232 1
= 233 153
imp 234 89
all 235
imp 236 89
imp 113 237
imp 231 238
imp 226 239
all 240
all 241
all 242
all 243
= 7 17
imp 245 89
all 246
imp 247 89
imp 205 248
all 249
all 250
v n5
s 252
= 222 253
imp 254 89
all 255
imp 256 89
* 221 5
+ 258 117
= 259 252
* 221 1
+ 261 17
= 262 252
imp 263 209
imp 260 264
imp 257 265
all 266
all 267
all 268
all 269
all 270
all 271
s 117
= 174 273
imp 274 89
all 275
imp 276 89
* 273 1
+ 278 17
= 279 132
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
= 7 273
imp 287 89
all 288
imp 289 89
+ 278 5
= 291 132
imp 292 89
all 293
imp 294 89
imp 295 89
imp 290 296
imp 297 89
imp 298 109
imp 286 299
all 300
all 301
all 302
all 303
* 173 117
s 305
= 7 306
imp 307 89
all 308
imp 309 89
* 1 306
+ 311 5
= 132 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
* 306 1
+ 320 5
= 321 132
imp 322 89
all 323
imp 324 89
imp 325 89
imp 310 326
imp 327 89
imp 319 328
all 329
all 330
all 331
all 332
* 273 132
s 334
= 174 335
imp 336 89
all 337
imp 338 89
* 1 335
+ 340 17
= 252 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
= 7 335
imp 349 89
all 350
imp 351 89
+ 340 5
= 252 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 352 358
imp 359 89
imp 360 109
imp 348 361
all 362
all 363
all 364
all 365
all 366
s 51
+ 368 1
* 51 5
s 370
= 369 371
imp 372 89
all 373
imp 374 89
* 1 371
+ 376 51
= 17 377
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
= 174 0
imp 385 89
all 386
imp 387 89
* 173 5
s 389
+ 390 1
s 173
* 392 117
s 393
= 391 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 389
= 132 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 319 407
imp 388 408
all 409
all 410
+ 273 1
= 412 371
imp 413 89
all 414
imp 415 89
+ 376 117
= 17 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
imp 424 89
imp 411 425
imp 426 89
imp 427 89
imp 384 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
= 1 51
imp 436 437
all 438
= 227 6
imp 440 89
all 441
imp 442 89
all 443
= 291 17
imp 445 89
all 446
imp 447 89
imp 448 89
imp 290 449
imp 450 89
imp 451 89
all 452
imp 453 89
all 454
all 455
imp 328 319
all 457
all 458
all 459
all 460
imp 319 89
all 462
imp 463 89
all 464
all 465
all 466
v n6
s 468
= 174 469
imp 470 89
all 471
imp 472 89
imp 473 408
all 474
all 475
s 221
* 477 5
s 478
= 412 479
imp 480 89
all 481
imp 482 89
* 1 479
+ 484 117
= 17 485
imp 486 89
all 487
imp 488 89
imp 489 89
imp 483 490
imp 491 89
imp 492 89
imp 476 493
imp 494 89
imp 495 89
imp 384 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
v n7
= 174 505
imp 506 89
all 507
imp 508 89
imp 509 408
all 510
all 511
* 253 5
s 513
= 412 514
imp 515 89
all 516
imp 517 89
* 1 514
+ 519 117
= 17 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 518 525
imp 526 89
imp 527 89
imp 512 528
imp 529 89
imp 530 89
imp 384 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
* 173 1
= 5 540
imp 541 89
imp 539 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 504 547
all 548
all 549
= 227 5
imp 551 89
all 552
imp 553 89
= 227 69
imp 555 89
all 556
imp 557 89
imp 554 558
imp 231 559
all 560
all 561
= 174 468
imp 563 89
all 564
imp 565 89
imp 566 408
all 567
all 568
s 258
= 412 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 117
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 569 584
imp 585 89
imp 586 89
imp 384 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 554
all 596
all 597
= 25 69
imp 599 89
all 600
imp 601 89
imp 554 602
all 603
all 604
= 70 5
imp 606 89
all 607
imp 608 89
imp 197 113
imp 609 610
all 611
all 612
imp 109 609
all 614
all 615
= 222 514
imp 617 89
all 618
imp 619 89
+ 519 132
= 17 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 620 626
imp 627 89
imp 628 89
imp 512 629
imp 630 89
imp 631 89
imp 384 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 539 109
imp 640 641
all 642
all 643
all 644
* 117 1
= 646 17
imp 647 89
all 648
imp 649 89
= 646 69
imp 651 89
all 652
imp 653 89
imp 650 654
all 655
all 656
all 657
v n8
+ 659 468
= 174 660
imp 661 89
all 662
imp 663 89
imp 664 408
all 665
all 666
+ 468 132
s 668
* 669 5
s 670
= 412 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
imp 684 89
imp 667 685
imp 686 89
imp 687 89
imp 384 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
= 646 5
imp 697 89
all 698
imp 699 89
imp 696 700
all 701
all 702
imp 595 703
all 704
all 705
= 174 659
imp 707 89
all 708
imp 709 89
imp 710 408
all 711
all 712
* 469 5
s 714
= 222 715
imp 716 89
all 717
imp 718 89
* 1 715
+ 720 132
= 17 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 719 726
imp 727 89
imp 728 89
imp 713 729
imp 730 89
imp 731 89
imp 384 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 539 609
imp 740 741
all 742
all 743
imp 113 744
all 745
all 746
imp 539 113
imp 740 748
all 749
all 750
imp 113 751
all 752
all 753
imp 178 113
all 755
all 756
= 8 117
imp 758 89
all 759
imp 760 89
= 59 17
imp 762 89
all 763
imp 764 89
imp 761 765
imp 554 766
all 767
imp 126 89
imp 768 769
imp 770 89
imp 771 89
imp 554 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
imp 554 202
all 780
* 5 5
* 5 782
s 783
= 58 784
imp 785 89
all 786
imp 787 89
imp 554 788
all 789
* 117 17
* 791 59
* 153 70
= 792 793
all 794
all 795
all 796
all 797
= 227 132
imp 799 89
all 800
imp 801 89
= 8 132
imp 803 89
all 804
imp 805 89
= 59 252
imp 807 89
all 808
imp 809 89
imp 806 810
imp 554 811
all 812
= 25 117
imp 814 89
all 815
imp 816 89
* 173 252
s 818
* 819 5
* 273 252
s 821
* 822 1
s 823
= 820 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 248 831
imp 817 832
imp 813 833
imp 802 834
all 835
all 836
all 837
all 838
s 70
* 5 840
+ 841 1
* 17 842
s 843
s 69
* 845 840
= 844 846
all 847
all 848
all 849
= 59 117
imp 851 89
all 852
imp 853 89
imp 209 854
imp 554 855
all 856
= 7 117
imp 858 89
all 859
imp 860 89
* 6 132
s 862
* 863 1
* 335 17
s 865
= 864 866
imp 867 89
all 868
imp 869 89
imp 861 870
all 871
imp 872 89
all 873
imp 874 89
imp 857 875
imp 231 876
all 877
all 878
s 278
+ 791 5
* 880 881
+ 17 882
* 1 881
+ 884 17
* 885 273
+ 886 5
= 883 887
all 888
all 889
all 890
all 891
* 335 1
= 893 5
imp 894 89
all 895
imp 896 89
+ 252 5
= 898 341
imp 899 89
all 900
imp 901 89
imp 902 89
imp 339 903
imp 904 89
imp 897 905
imp 348 906
all 907
all 908
all 909
all 910
all 911
= 227 117
imp 913 89
all 914
imp 915 89
= 59 132
imp 917 89
all 918
imp 919 89
imp 761 920
imp 554 921
all 922
= 5 341
imp 924 89
all 925
imp 926 89
imp 927 89
imp 339 928
imp 929 89
= 174 252
imp 931 89
all 932
imp 933 89
* 173 468
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 505 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 117 942
imp 950 89
all 951
imp 952 89
imp 953 89
imp 940 954
imp 955 89
imp 949 956
imp 934 957
all 958
all 959
imp 960 89
imp 930 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 761 966
imp 923 967
imp 916 968
all 969
all 970
all 971
all 972
imp 319 806
all 974
all 975
all 976
all 977
= 133 5
imp 979 89
all 980
imp 981 89
* 173 132
s 983
= 7 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 5
= 117 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 949 997
imp 934 998
all 999
all 1000
imp 1001 89
all 1002
imp 1003 89
imp 982 1004
imp 768 1005
imp 554 1006
all 1007
all 1008
all 1009
all 1010
* 173 505
s 1012
= 7 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 5
= 659 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1026 319
imp 566 1027
all 1028
all 1029
imp 1030 89
imp 583 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
all 1039
all 1040
all 1041
all 1042
* 173 659
s 1044
= 7 1045
imp 1046 89
all 1047
imp 1048 89
v n9
* 1 1045
+ 1051 5
= 1050 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1049 1057
imp 1058 89
imp 1059 949
imp 934 1060
all 1061
all 1062
= 174 117
imp 1064 89
all 1065
imp 1066 89
= 252 990
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 988 1072
imp 1073 89
imp 1074 949
imp 1067 1075
imp 1063 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
* 221 117
s 1085
+ 1086 1
= 1087 479
imp 1088 89
all 1089
imp 1090 89
+ 484 1085
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 476 1100
imp 1101 89
imp 1102 89
imp 384 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 595 1111
all 1112
all 1113
* 273 17
+ 1115 1
= 1116 5
imp 1117 89
all 1118
imp 1119 89
= 174 1115
imp 1121 89
all 1122
imp 1123 89
= 412 1085
imp 1125 89
all 1126
imp 1127 89
+ 1085 1
= 1129 5
imp 1130 89
all 1131
imp 1132 89
= 412 5
imp 1134 89
all 1135
imp 1136 89
imp 1133 1137
imp 1128 1138
= 222 17
imp 1140 89
all 1141
imp 1142 89
= 222 5
imp 1144 89
all 1145
imp 1146 89
imp 113 1147
imp 1143 1148
all 1149
hyp
spec 130 6 1151
spec 1150 389 1152
spec 1139 1 1153
= 7 1085
imp 1155 89
all 1156
imp 1157 89
spec 56 5 1151
= 25 17
imp 1160 89
all 1161
imp 1162 89
= 369 273
imp 1164 89
all 1165
imp 1166 89
= 369 221
imp 1168 89
all 1169
imp 1170 89
* 51 117
s 1172
+ 1173 1
= 1174 258
imp 1175 89
all 1176
imp 1177 89
imp 126 1178
imp 916 1179
imp 1171 1180
= 369 253
imp 1182 89
all 1183
imp 1184 89
* 51 17
s 1186
+ 1187 1
= 1188 513
imp 1189 89
all 1190
imp 1191 89
imp 113 1192
imp 231 1193
imp 1185 1194
all 1195
= 369 117
imp 1197 89
all 1198
imp 1199 89
= 1188 153
imp 1201 89
all 1202
imp 1203 89
imp 113 1204
imp 231 1205
imp 1200 1206
all 1207
all 1208
spec 243 51 1151
spec 1209 173 1210
spec 1196 5 1211
spec 1181 5 1212
= 369 6
imp 1214 89
all 1215
imp 1216 89
imp 554 1217
spec 180 51 1151
spec 1218 17 1219
mp 916 1220 1151
mp 1167 1213 1221
= 412 715
imp 1223 89
all 1224
imp 1225 89
+ 720 117
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1226 1232
imp 1233 89
imp 1234 89
imp 713 1235
imp 1236 89
imp 1237 89
imp 384 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 554
spec 597 17 1151
spec 1247 5 1248
mp 640 1249 1151
mp 231 1222 1250
spec 97 5 1151
mp 1163 1251 1252
subst 1158 370 5 1159 1253
mp 1124 1154 1254
s 505
= 174 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 408
all 1261
all 1262
* 253 132
s 1264
+ 1265 1
s 253
* 1267 5
s 1268
= 1266 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 1264
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1263 1283
imp 1284 89
imp 1285 89
imp 384 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
s 659
= 174 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 408
all 1300
all 1301
* 469 252
s 1303
+ 1304 1
s 469
* 1306 5
s 1307
= 1305 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 1303
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1302 1322
imp 1323 89
imp 1324 89
imp 384 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
= 174 1050
imp 1334 89
all 1335
imp 1336 89
imp 1337 408
all 1338
all 1339
* 1256 5
s 1341
= 412 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 117
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1340 1356
imp 1357 89
imp 1358 89
imp 384 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 1133
imp 1333 1368
s 1050
= 174 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 408
all 1375
all 1376
s 1256
* 1378 5
s 1379
= 222 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 132
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 89
imp 1377 1394
imp 1395 89
imp 1396 89
imp 384 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
v n10
= 174 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 408
all 1411
all 1412
* 1295 5
s 1414
= 412 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 117
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 1428 89
imp 1413 1429
imp 1430 89
imp 1431 89
imp 384 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 113
imp 1405 1441
all 1442
= 412 132
imp 1444 89
all 1445
imp 1446 89
s 1406
= 174 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 408
all 1453
all 1454
s 1295
* 1456 5
s 1457
= 222 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 132
= 17 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 89
imp 1455 1472
imp 1473 89
imp 1474 89
imp 384 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 748
all 1484
all 1485
imp 1147 1486
spec 753 173 1151
spec 1487 117 1488
mp 1447 1489 1151
spec 1443 389 1490
spec 1369 1 1491
* 469 117
s 1493
+ 1494 1
= 1495 1308
imp 1496 89
all 1497
imp 1498 89
+ 1313 1493
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 89
imp 1302 1508
imp 1509 89
imp 1510 89
imp 384 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1246 1519
spec 1113 17 1151
spec 1520 5 1521
mp 640 1522 1151
mp 1294 1492 1523
mp 1246 1524 1151
mp 1120 1255 1525
intro 1526
intro 1527
gen 1528
gen 1529
intro 1530
intro 1531
gen 1532
gen 1533
intro 1534
= 7 819
imp 1536 89
all 1537
imp 1538 89
* 1 819
+ 1540 5
= 468 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 319
imp 1299 1549
all 1550
all 1551
imp 1552 89
imp 1321 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
= 412 1380
imp 1561 89
all 1562
imp 1563 89
+ 1385 117
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1564 1570
imp 1571 89
imp 949 319
imp 1374 1573
all 1574
all 1575
imp 1576 89
imp 1572 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 1050 1019
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1017 1590
imp 1591 89
imp 1592 319
imp 566 1593
all 1594
all 1595
imp 1596 89
imp 583 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
all 1605
all 1606
spec 1042 5 1151
spec 1607 1 1608
spec 1040 273 1609
spec 1585 1115 1610
* 1256 468
s 1612
+ 1613 1
= 1614 1380
imp 1615 89
all 1616
imp 1617 89
+ 1385 1612
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 89
imp 1377 1627
imp 1628 89
imp 1629 89
imp 384 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 1295 505
s 1639
+ 1640 1
= 1641 1458
imp 1642 89
all 1643
imp 1644 89
+ 1463 1639
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1455 1654
imp 1655 89
imp 1656 89
imp 384 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
= 117 377
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 375 1670
imp 1671 89
= 252 312
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 310 1677
imp 1678 89
= 252 400
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 398 1684
imp 1685 89
imp 1679 1686
imp 1374 1687
all 1688
all 1689
= 117 1619
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1618 1695
imp 1696 89
imp 1697 89
imp 1690 1698
imp 1699 89
imp 1700 89
imp 1672 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
spec 1663 5 1151
spec 1704 1 1151
= 369 1173
imp 1709 89
all 1710
imp 1711 89
* 1 1173
+ 1713 51
= 132 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
= 227 469
imp 1722 89
all 1723
imp 1724 89
= 227 1256
imp 1726 89
all 1727
imp 1728 89
* 51 132
s 1730
= 7 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 5
= 252 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
= 7 1187
imp 1745 89
all 1746
imp 1747 89
* 1 1187
+ 1749 5
= 117 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1744 1757
imp 1729 1758
spec 1551 0 1151
spec 1759 51 1760
spec 443 252 1151
mp 1725 1761 1762
mp 1721 1763 1151
mp 384 1151 1764
= 5 505
imp 1766 89
* 392 252
s 1768
= 391 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 389
= 468 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
+ 392 1
= 1783 1295
imp 1784 89
all 1785
imp 1786 89
s 273
+ 1788 1
= 1789 1370
imp 1790 89
all 1791
imp 1792 89
* 1788 468
s 1794
= 7 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 5
= 505 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
* 1788 132
s 1809
= 7 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 5
= 252 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1808 1823
imp 1793 1824
imp 1026 1548
imp 1452 1826
all 1827
spec 1828 6 1151
spec 1825 58 1829
= 1789 6
imp 1831 89
all 1832
imp 1833 89
imp 1137 1834
spec 180 6 1151
spec 1835 505 1836
mp 710 1837 1151
mp 1787 1830 1838
= 412 1050
imp 1840 89
all 1841
imp 1842 89
* 273 468
s 1844
= 7 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 5
= 505 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
* 273 5
s 1859
+ 1860 1
= 1861 1795
imp 1862 89
all 1863
imp 1864 89
+ 1800 1859
= 505 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1858 1873
imp 1843 1874
* 392 505
s 1876
= 391 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 389
= 659 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1026 1890
imp 1410 1891
all 1892
spec 1893 5 1151
spec 1875 1 1894
mp 710 1895 1151
all 1828
v n11
s 1898
= 174 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 1060
all 1904
all 1905
= 412 1370
imp 1907 89
all 1908
imp 1909 89
imp 360 1858
imp 1910 1911
imp 1906 1912
v n12
s 1914
= 174 1915
imp 1916 89
all 1917
imp 1918 89
* 173 1050
s 1920
= 7 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 5
= 1406 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
imp 1934 1026
imp 1919 1935
all 1936
all 1937
imp 1548 1026
imp 1452 1939
imp 1938 1940
all 1941
* 173 1406
s 1943
= 7 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 5
= 1898 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 1059
imp 934 1958
all 1959
all 1960
imp 949 1059
imp 1067 1962
imp 1961 1963
all 1964
all 1965
* 173 1898
s 1967
= 7 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 5
= 1914 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
= 1406 942
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 940 1986
imp 1987 89
imp 1981 1988
imp 934 1989
all 1990
all 1991
= 659 990
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 988 1997
imp 1998 89
imp 1999 1934
imp 1067 2000
imp 1992 2001
all 2002
all 2003
all 2004
* 173 1914
s 2006
= 7 2007
imp 2008 89
all 2009
imp 2010 89
v n13
* 1 2007
+ 2013 5
= 2012 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2011 2019
imp 2020 89
imp 2021 949
imp 934 2022
all 2023
all 2024
imp 1074 1957
imp 1067 2026
imp 2025 2027
all 2028
all 2029
all 2030
all 2031
v n14
= 2033 1052
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 1049 2038
imp 2039 89
imp 2040 949
imp 934 2041
all 2042
all 2043
= 1914 942
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 940 2049
imp 2050 89
imp 1074 2051
imp 1067 2052
imp 2044 2053
all 2054
all 2055
all 2056
all 2057
all 2058
spec 1083 252 1151
spec 2059 132 2060
spec 2032 117 2061
spec 2005 17 2062
spec 1966 1256 2063
spec 1942 5 2064
spec 1913 1 2065
mp 1897 2066 1151
mp 1299 2067 1151
mp 319 2068 1151
mp 1548 1896 2069
mp 1782 1839 2070
intro 2071
= 25 659
imp 2073 89
all 2074
imp 2075 89
= 17 1
imp 2077 89
imp 2078 1137
imp 126 2079
spec 215 5 1151
spec 2080 505 2081
= 412 6
imp 2083 89
all 2084
imp 2085 89
imp 2086 126
spec 756 5 1151
spec 2087 505 2088
mp 1299 2089 1151
mp 2076 2082 2090
mp 1767 2091 1151
mp 710 2072 2092
mp 407 1151 2093
intro 2094
* 6 17
s 2096
+ 2097 1
s 6
* 2099 132
s 2100
= 2098 2101
imp 2102 89
all 2103
imp 2104 89
* 1 2101
+ 2106 2096
= 252 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2105 2112
imp 2113 89
= 1 17
refl 5
law 2116
subst 2115 5 505 1151 2117
* 1370 5
s 2119
+ 2120 1
s 1370
* 2122 132
s 2123
= 2121 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 2119
= 252 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
* 1295 117
s 2138
= 7 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 5
= 132 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
+ 1256 1
= 2153 2139
imp 2154 89
all 2155
imp 2156 89
+ 2144 505
= 132 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
+ 1295 1
* 1370 132
s 2167
= 2166 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 659
= 252 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
= 7 2168
imp 2182 89
all 2183
imp 2184 89
+ 2173 5
= 252 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
= 505 1
imp 2193 2194
imp 2181 2195
* 1448 252
s 2197
= 174 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 17
= 468 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
= 7 2198
imp 2212 89
all 2213
imp 2214 89
+ 2203 5
= 468 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 109
imp 2211 2224
all 2225
= 174 1845
imp 2227 89
all 2228
imp 2229 89
+ 1850 17
= 505 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 1858 109
imp 2238 2239
all 2240
all 2241
= 659 341
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 339 2247
imp 2248 89
= 659 353
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 352 2254
imp 2255 89
imp 2256 109
imp 2249 2257
all 2258
all 2259
all 2260
spec 366 117 1151
spec 2261 17 2262
spec 2242 505 2263
spec 2226 468 2264
spec 2196 1 2265
* 1295 252
s 2267
= 2153 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 505
= 468 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 2166 1295
imp 2282 89
all 2283
imp 2284 89
+ 1370 1
= 2286 1370
imp 2287 89
all 2288
imp 2289 89
* 1370 468
s 2291
= 7 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 5
= 505 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 2193
imp 2290 2306
spec 1828 505 1151
spec 2307 468 2308
spec 97 1256 1151
mp 2285 2309 2310
mp 2281 2311 1151
mp 2165 2266 2312
= 174 863
imp 2314 89
all 2315
imp 2316 89
* 1 863
+ 2318 17
= 252 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
subst 2326 5 505 1151 1151
mp 2152 2313 2327
subst 2137 468 1 2328 1151
subst 2114 505 5 2118 2329
mp 407 1151 2330
intro 2331
mp 1767 2095 2332
intro 2333
dne 2334
intro 2335
intro 2336
gen 2337
gen 2338
mp 1302 1151 2339
mp 1321 2340 1151
intro 2341
mp 1324 1765 2342
intro 2343
mp 1327 1708 2344
intro 2345
mp 1706 1707 2346
intro 2347
intro 2348
mp 1552 1151 1151
intro 2350
intro 2351
mp 1554 1151 2352
intro 2353
dne 2354
mp 1552 2349 2355
intro 2356
mp 1321 1151 1151
intro 2358
intro 2359
mp 1554 1151 2360
intro 2361
dne 2362
mp 1321 2357 2363
intro 2364
mp 1555 2365 1151
mp 1665 1151 2366
intro 2367
gen 2368
mp 1557 1151 2369
intro 2370
dne 2371
mp 1638 1151 2372
intro 2373
gen 2374
mp 1560 1611 2375
intro 2376
dne 2377
intro 2378
mp 583 1151 1151
intro 2380
intro 2381
mp 585 1151 2382
intro 2383
dne 2384
mp 583 2379 2385
intro 2386
mp 569 1151 1151
intro 2388
intro 2389
mp 585 1151 2390
intro 2391
dne 2392
mp 569 2387 2393
intro 2394
mp 586 1151 1151
intro 2396
intro 2397
mp 588 1151 2398
intro 2399
dne 2400
mp 586 2395 2401
intro 2402
mp 384 1151 1151
intro 2404
intro 2405
mp 588 1151 2406
intro 2407
dne 2408
mp 384 2403 2409
intro 2410
mp 589 2411 1151
mp 1333 1151 2412
intro 2413
gen 2414
mp 591 1151 2415
intro 2416
dne 2417
mp 1294 1151 2418
intro 2419
gen 2420
mp 594 1151 2421
intro 2422
dne 2423
intro 2424
gen 2425
gen 2426
mp 1114 1535 2427
intro 2428
* 273 505
s 2430
= 7 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 5
= 659 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
all 2445
imp 1059 89
all 2447
imp 2448 89
= 1406 312
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 310 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
all 2459
spec 466 468 1151
spec 2460 252 2461
spec 2449 5 2462
= 174 2431
imp 2464 89
all 2465
imp 2466 89
+ 2436 17
= 659 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
* 221 659
s 2476
= 7 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 5
= 1050 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
= 174 822
imp 2491 89
all 2492
imp 2493 89
* 1 822
+ 2495 17
= 468 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
= 7 822
imp 2504 89
all 2505
imp 2506 89
+ 2495 5
= 468 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
* 221 468
s 2516
= 174 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 17
= 505 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
= 7 2517
imp 2531 89
all 2532
imp 2533 89
+ 2522 5
= 505 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 109
imp 2530 2543
* 253 505
s 2545
= 174 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 17
= 659 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
= 7 2546
imp 2560 89
all 2561
imp 2562 89
+ 2551 5
= 659 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 109
imp 2559 2572
all 2573
* 273 659
s 2575
= 174 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 17
= 1050 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
= 7 2576
imp 2590 89
all 2591
imp 2592 89
+ 2581 5
= 1050 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 109
imp 2589 2602
all 2603
all 2604
= 1406 341
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 339 2610
imp 2611 89
= 1406 353
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 352 2617
imp 2618 89
imp 2619 109
imp 2612 2620
all 2621
all 2622
all 2623
spec 366 252 1151
spec 2624 132 2625
spec 2605 17 2626
spec 2574 1 2627
spec 2544 5 2628
= 222 252
imp 2630 89
all 2631
imp 2632 89
imp 2490 2542
imp 2633 2634
imp 566 1935
all 2636
spec 2637 17 1151
spec 2635 1 2638
mp 1447 2639 1151
mp 2444 2640 1151
mp 2515 2629 2641
mp 2503 2642 1151
subst 2490 1 5 2643 1151
mp 2475 1151 2644
intro 2645
gen 2646
mp 2446 2463 2647
intro 2648
dne 2649
intro 2650
intro 2651
intro 2652
gen 2653
gen 2654
gen 2655
gen 2656
gen 2657
gen 2658
gen 2659
mp 1084 2429 2660
intro 2661
imp 806 765
imp 554 2663
all 2664
+ 252 17
+ 2666 1
= 2667 5
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 554 2675
imp 2676 89
imp 2677 89
all 2678
+ 468 117
+ 2680 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 768 2686
imp 2687 89
imp 2688 89
imp 554 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
spec 778 118 1151
spec 2694 5 2695
imp 1059 319
imp 509 2697
all 2698
all 2699
imp 2700 89
imp 628 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 1026 997
imp 566 2710
all 2711
all 2712
imp 2713 89
all 2714
+ 252 1
= 2716 5
imp 2717 89
all 2718
imp 2719 89
= 8 252
imp 2721 89
all 2722
imp 2723 89
imp 2724 765
imp 554 2725
all 2726
+ 468 1
= 2728 5
imp 2729 89
all 2730
imp 2731 89
imp 1059 997
imp 509 2733
all 2734
all 2735
imp 2736 89
all 2737
imp 2738 89
imp 2732 2739
imp 2727 2740
imp 554 2741
+ 505 1
= 2743 5
imp 2744 89
all 2745
imp 2746 89
imp 1934 997
imp 934 2748
all 2749
all 2750
imp 2751 89
all 2752
imp 2753 89
imp 2747 2754
imp 768 2755
imp 554 2756
all 2757
+ 659 1
= 2759 5
imp 2760 89
all 2761
imp 2762 89
= 1898 942
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 940 2768
imp 2769 89
imp 2770 997
imp 934 2771
all 2772
all 2773
imp 2774 89
all 2775
imp 2776 89
imp 2763 2777
imp 768 2778
imp 554 2779
all 2780
all 2781
spec 1010 132 1151
spec 2782 117 2783
spec 2758 17 2784
spec 2742 1 2785
mp 554 2786 1151
mp 2665 2787 1151
= 2716 2666
imp 2789 89
all 2790
imp 2791 89
= 2728 2680
imp 2793 89
all 2794
imp 2795 89
imp 2685 2732
imp 2796 2797
= 2743 17
imp 2799 89
all 2800
imp 2801 89
imp 113 2747
imp 2802 2803
all 2804
+ 132 5
spec 130 132 1151
spec 2805 2806 2807
spec 2798 1 2808
= 2806 2806
spec 2790 5 1151
refl 2806
law 2812
mp 2810 2811 2813
intro 2814
mp 2792 2809 2815
mp 2671 2816 1151
mp 2720 2788 2817
+ 253 1
= 2819 715
imp 2820 89
all 2821
imp 2822 89
+ 720 252
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 1934 319
imp 710 2832
all 2833
all 2834
imp 2835 89
imp 2831 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
* 253 117
s 2845
= 222 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 132
= 5 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
= 132 1541
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 1539 2864
imp 2865 89
= 117 1541
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 1539 2871
imp 2872 89
imp 2866 2873
imp 509 2874
all 2875
all 2876
imp 2877 89
imp 2859 2878
imp 2879 89
imp 2880 89
all 2881
imp 2724 854
imp 554 2883
all 2884
= 8 468
imp 2886 89
all 2887
imp 2888 89
imp 2889 920
imp 554 2890
all 2891
* 469 132
s 2893
= 174 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 17
= 5 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
= 252 942
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 940 2912
imp 2913 89
imp 2914 956
imp 710 2915
all 2916
all 2917
imp 2918 89
imp 2907 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 761 2924
imp 2892 2925
imp 916 2926
imp 761 810
imp 554 2928
all 2929
= 5 2496
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2494 2935
imp 2936 89
= 468 1019
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 1017 2942
imp 2943 89
= 117 1019
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 1017 2949
imp 2950 89
imp 2944 2951
imp 934 2952
all 2953
all 2954
imp 2955 89
imp 2937 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 806 2961
imp 2930 2962
imp 802 2963
all 2964
spec 972 1 1151
spec 971 5 2966
spec 2965 117 2967
spec 2927 17 2968
mp 231 2969 1151
mp 2885 2970 1151
= 2681 17
imp 2972 89
all 2973
imp 2974 89
= 118 2680
imp 2976 89
all 2977
imp 2978 89
+ 505 132
= 133 2980
imp 2981 89
all 2982
imp 2983 89
+ 2980 1
= 2985 5
imp 2986 89
all 2987
imp 2988 89
imp 2989 982
imp 2984 2990
= 2716 17
imp 2992 89
all 2993
imp 2994 89
imp 113 2720
imp 2995 2996
all 2997
spec 130 17 1151
spec 2998 2666 2999
spec 2991 5 3000
+ 17 252
= 3002 2666
spec 2977 252 1151
+ 1 117
= 118 3005
spec 15 17 1151
spec 3006 252 3007
mp 3003 3004 3008
intro 3009
mp 2979 3001 3010
mp 2975 3011 1151
mp 122 2971 3012
+ 469 1
= 3014 1342
imp 3015 89
all 3016
imp 3017 89
+ 1347 468
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 1957 319
imp 1337 3027
all 3028
all 3029
imp 3030 89
imp 3026 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
spec 3037 1 1151
imp 1059 2873
imp 509 3041
all 3042
all 3043
imp 3044 89
imp 2859 3045
imp 3046 89
spec 2839 17 1151
mp 2859 1151 1151
= 412 659
imp 3050 89
all 3051
imp 3052 89
= 252 1851
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 1849 3058
imp 3059 89
= 132 1851
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 1849 3065
imp 3066 89
imp 3060 3067
imp 3053 3068
= 252 1019
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 1017 3074
imp 3075 89
imp 2944 3076
imp 1337 3077
all 3078
spec 3079 5 1151
spec 3069 1 3080
mp 509 3081 1151
* 273 1050
s 3083
= 7 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 5
= 1406 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 3060
imp 3053 3098
imp 1957 2944
imp 1337 3100
all 3101
spec 3102 5 1151
spec 3099 1 3103
mp 509 3104 1151
mp 1059 3105 1151
mp 2866 3082 3106
intro 3107
intro 3108
gen 3109
gen 3110
mp 3044 3049 3111
intro 3112
mp 3047 3048 3113
intro 3114
mp 2841 3040 3115
intro 3116
intro 3117
mp 2877 1151 1151
intro 3119
intro 3120
mp 2879 1151 3121
intro 3122
dne 3123
mp 2877 3118 3124
intro 3125
intro 3049
intro 3127
mp 2879 1151 3128
intro 3129
dne 3130
mp 2859 3126 3131
intro 3132
mp 2880 3133 1151
mp 3039 1151 3134
intro 3135
gen 3136
mp 2882 3013 3137
intro 3138
dne 3139
mp 2844 1151 3140
intro 3141
gen 3142
mp 2715 2818 3143
intro 3144
dne 3145
intro 3146
mp 2671 1151 1151
intro 3148
intro 3149
mp 2673 1151 3150
intro 3151
dne 3152
mp 2671 3147 3153
intro 3154
mp 2665 1151 1151
intro 3156
intro 3157
mp 2673 1151 3158
intro 3159
dne 3160
mp 2665 3155 3161
intro 3162
mp 2674 1151 1151
intro 3164
intro 3165
mp 2676 1151 3166
intro 3167
dne 3168
mp 2674 3163 3169
intro 3170
mp 554 1151 1151
intro 3172
intro 3173
mp 2676 1151 3174
intro 3175
dne 3176
mp 554 3171 3177
intro 3178
mp 2677 3179 1151
mp 2709 1151 3180
intro 3181
gen 3182
mp 2679 2696 3183
intro 3184
dne 3185
gen 3186
gen 3187
gen 3188
gen 3189
mp 1043 2662 3190
intro 3191
= 174 132
imp 3193 89
all 3194
imp 3195 89
imp 1026 2873
imp 3196 3197
all 3198
all 3199
imp 3200 89
all 3201
imp 3202 89
imp 761 3203
all 3204
spec 3204 5 1151
mp 1163 3206 1252
intro 3207
= 174 221
imp 3209 89
all 3210
imp 3211 89
imp 3212 3197
all 3213
all 3214
imp 3215 89
all 3216
imp 3217 89
imp 861 3218
imp 3204 3219
all 3220
= 2 17
imp 3222 89
all 3223
imp 3224 89
imp 388 998
all 3226
all 3227
imp 3228 89
all 3229
imp 3230 89
imp 3225 3231
ind 3204
= 0 312
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 310 3238
imp 3239 89
imp 1548 3240
imp 388 3241
all 3242
all 3243
spec 3229 0 1151
= 174 17
imp 3246 89
all 3247
imp 3248 89
spec 186 5 1151
= 412 0
imp 3251 89
all 3252
imp 3253 89
imp 102 1137
imp 3254 3255
spec 1150 0 1152
spec 3256 5 3257
mp 388 3258 1151
spec 102 5 1151
mp 3225 3259 3260
mp 3249 3250 3261
intro 3262
dne 3263
intro 3264
intro 3265
gen 3266
gen 3267
mp 3244 3245 3268
intro 3269
intro 3270
mp 3232 3233 3271
mp 761 1151 1151
= 174 253
imp 3274 89
all 3275
imp 3276 89
imp 1059 956
imp 3277 3278
all 3279
all 3280
imp 3281 89
all 3282
imp 3283 89
imp 1858 89
all 3285
imp 1026 89
all 3287
imp 3288 89
= 1050 312
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 310 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
all 3299
spec 466 252 1151
spec 3300 132 3301
spec 3289 5 3302
imp 1934 2951
imp 473 3304
all 3305
all 3306
imp 3307 89
all 3308
imp 3309 89
* 221 252
s 3311
= 174 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 17
= 5 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3076 2951
imp 566 3326
all 3327
all 3328
imp 3329 89
imp 3325 3330
imp 3331 89
imp 3332 89
all 3333
= 227 252
imp 3335 89
all 3336
imp 3337 89
= 59 468
imp 3339 89
all 3340
imp 3341 89
imp 2724 3342
imp 554 3343
all 3344
* 253 468
s 3346
= 174 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 17
= 5 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
= 468 1052
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 1049 3365
imp 3366 89
= 117 1052
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 1049 3372
imp 3373 89
imp 3367 3374
imp 509 3375
all 3376
all 3377
imp 3378 89
imp 3360 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 2724 3384
imp 3345 3385
imp 3338 3386
= 227 468
imp 3388 89
all 3389
imp 3390 89
= 59 505
imp 3392 89
all 3393
imp 3394 89
imp 761 3395
imp 554 3396
all 3397
= 5 2468
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 2467 3403
imp 3404 89
= 505 1927
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 1925 3410
imp 3411 89
= 117 1927
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 1925 3417
imp 3418 89
imp 3412 3419
imp 934 3420
all 3421
all 3422
imp 3423 89
imp 3405 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 2889 3429
imp 3398 3430
imp 3391 3431
all 3432
= 659 942
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 940 3438
imp 3439 89
imp 3440 956
imp 934 3441
all 3442
all 3443
imp 3444 89
imp 930 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 761 3450
imp 923 3451
imp 916 3452
all 3453
all 3454
spec 972 5 1151
spec 3455 117 3456
spec 3433 17 3457
spec 3387 1 3458
mp 802 3459 1151
= 8 505
imp 3461 89
all 3462
imp 3463 89
imp 3464 3342
imp 554 3465
spec 3466 1 1151
mp 554 3467 1151
= 133 468
imp 3469 89
all 3470
imp 3471 89
= 25 252
imp 3473 89
all 3474
imp 3475 89
imp 2720 113
imp 3476 3477
spec 130 1 1151
spec 129 117 3479
spec 3478 252 3480
mp 806 3481 1151
mp 3472 3482 1151
mp 2889 3468 3483
intro 3484
intro 3485
gen 3486
mp 813 3460 3487
= 2743 132
imp 3489 89
all 3490
imp 3491 89
imp 2763 113
imp 2076 3493
spec 129 468 3479
spec 3494 117 3495
* 221 505
s 3497
= 7 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 5
= 659 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
= 8 659
imp 3512 89
all 3513
imp 3514 89
imp 3511 3515
= 8 1050
imp 3517 89
all 3518
imp 3519 89
imp 1059 3520
all 3521
= 8 1406
imp 3523 89
all 3524
imp 3525 89
imp 2456 3526
all 3527
all 3528
spec 977 468 1151
spec 3529 252 3530
spec 3522 17 3531
spec 3516 1 3532
mp 1858 3533 1151
mp 3464 3496 3534
mp 3492 3535 1151
mp 806 3488 3536
imp 1957 3374
imp 1260 3538
all 3539
all 3540
imp 3541 89
all 3542
imp 3543 89
spec 3542 1 1151
= 5 252
imp 3546 89
= 412 505
imp 3548 89
all 3549
imp 3550 89
= 468 2594
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 2593 3556
imp 3557 89
= 132 2594
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 2593 3563
imp 3564 89
imp 3558 3565
imp 3551 3566
= 252 1927
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 1925 3572
imp 3573 89
imp 3412 3574
imp 710 3575
all 3576
spec 3577 5 1151
spec 3567 1 3578
mp 566 3579 1151
* 273 1406
s 3581
= 7 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 5
= 1898 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 3558
imp 3551 3596
imp 1981 3412
imp 710 3598
all 3599
spec 3600 5 1151
spec 3597 1 3601
mp 566 3602 1151
mp 1934 3603 1151
mp 3076 3580 3604
intro 3605
= 25 468
imp 3607 89
all 3608
imp 3609 89
spec 2080 252 2081
spec 2087 252 2088
mp 473 3612 1151
mp 3610 3611 3613
mp 3547 3614 1151
mp 566 3606 3615
mp 2951 1151 3616
intro 3617
* 6 659
s 3619
= 174 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 17
= 132 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
subst 2115 5 252 1151 2117
* 469 1050
s 3635
= 7 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 5
= 1406 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
* 1256 659
s 3650
= 7 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 5
= 132 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
= 222 3636
imp 3665 89
all 3666
imp 3667 89
+ 3641 132
= 1406 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3668 3674
imp 3675 89
* 1256 1406
s 3677
= 2819 3678
imp 3679 89
all 3680
imp 3681 89
* 1 3678
+ 3683 252
= 1898 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3682 3689
imp 3690 89
= 7 3678
imp 3692 89
all 3693
imp 3694 89
+ 3683 5
= 1898 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
= 132 1
imp 3703 3704
imp 3691 3705
* 1295 1898
s 3707
= 174 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 17
= 1914 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
= 7 3708
imp 3722 89
all 3723
imp 3724 89
+ 3713 5
= 1914 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 109
imp 3721 3734
all 3735
* 273 1914
s 3737
= 174 3738
imp 3739 89
all 3740
imp 3741 89
* 1 3738
+ 3743 17
= 2012 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3742 3749
imp 3750 89
= 7 3738
imp 3752 89
all 3753
imp 3754 89
+ 3743 5
= 2012 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 109
imp 3751 3764
all 3765
all 3766
= 2033 341
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 339 3772
imp 3773 89
= 2033 353
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 352 3779
imp 3780 89
imp 3781 109
imp 3774 3782
all 3783
all 3784
all 3785
spec 366 1050 1151
spec 3786 659 3787
spec 3767 252 3788
spec 3736 117 3789
spec 3706 1 3790
mp 3676 3791 1151
mp 3649 3792 1151
subst 3664 117 1 3793 1151
intro 3794
* 6 1406
s 3796
= 174 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 17
= 1898 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 1 468
refl 252
law 3812
subst 3811 252 5 3634 3813
subst 3810 5 252 3814 1151
mp 3649 3795 3815
subst 3633 252 5 3634 3816
mp 2951 1151 3817
intro 3818
mp 3547 3618 3819
intro 3820
dne 3821
intro 3822
intro 3823
gen 3824
gen 3825
mp 3307 3545 3826
intro 3827
intro 3828
mp 3329 1151 1151
intro 3830
intro 3831
mp 3331 1151 3832
intro 3833
dne 3834
mp 3329 3829 3835
intro 3836
mp 3325 1151 1151
intro 3838
intro 3839
mp 3331 1151 3840
intro 3841
dne 3842
mp 3325 3837 3843
intro 3844
mp 3332 3845 1151
mp 3544 1151 3846
intro 3847
gen 3848
mp 3334 3537 3849
intro 3850
dne 3851
mp 3310 1151 3852
intro 3853
gen 3854
mp 3286 3303 3855
intro 3856
dne 3857
mp 3284 1151 3858
intro 3859
gen 3860
mp 3202 3273 3861
intro 3862
dne 3863
intro 3864
= 25 173
imp 3866 89
all 3867
imp 3868 89
imp 191 113
imp 3869 3870
spec 129 198 3479
spec 3871 17 3872
spec 107 1 1151
mp 107 3873 3874
mp 861 3875 1151
mp 761 3865 3876
intro 3877
intro 3878
gen 3879
mp 3221 3272 3880
mp 3205 3208 3881
intro 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
gen 3888
mp 1011 3192 3889
intro 3890
mp 316 1151 1151
intro 3892
intro 3893
mp 318 1151 3894
intro 3895
dne 3896
+ 5 311
= 3898 132
spec 3474 311 1151
* 5 335
+ 17 3901
= 3902 1
= 1 252
refl 132
law 3905
subst 3904 132 312 1151 3906
= 25 42
spec 15 5 1151
spec 3908 311 3909
subst 3903 312 132 3907 3910
mp 3899 3900 3911
intro 3912
mp 3476 1151 3913
intro 3914
gen 3915
mp 315 3897 3916
intro 3917
dne 3918
intro 3919
gen 3920
gen 3921
gen 3922
gen 3923
mp 978 3891 3924
intro 3925
= 7 132
imp 3927 89
all 3928
imp 3929 89
* 6 252
s 3931
* 3932 1
* 3312 17
s 3934
= 3933 3935
imp 3936 89
all 3937
imp 3938 89
imp 3930 3939
all 3940
imp 3941 89
all 3942
imp 209 810
imp 554 3944
all 3945
* 6 468
s 3947
* 3948 1
* 1845 17
s 3950
= 3949 3951
imp 3952 89
all 3953
imp 3954 89
imp 861 3955
all 3956
imp 3957 89
all 3958
imp 3959 89
imp 3946 3960
imp 802 3961
spec 878 17 1151
spec 3962 5 3963
mp 916 3964 1151
mp 923 3965 1151
= 412 3312
imp 3967 89
all 3968
imp 3969 89
+ 3317 117
= 5 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 1026 2951
imp 566 3979
all 3980
all 3981
imp 3982 89
imp 3978 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
* 335 5
s 3989
* 334 252
+ 3991 17
* 3990 3992
+ 252 3993
= 3994 341
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 339 3999
imp 4000 89
* 3347 117
s 4002
* 3346 505
+ 4004 132
* 4003 4005
+ 505 4006
= 4007 942
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 940 4012
imp 4013 89
imp 949 4014
imp 934 4015
all 4016
all 4017
imp 4018 89
imp 4001 4019
imp 4020 89
s 320
* 305 132
+ 4023 5
* 4022 4024
+ 132 4025
spec 3986 4026 1151
= 25 334
imp 4028 89
all 4029
imp 4030 89
imp 126 2086
spec 180 5 1151
spec 4032 305 4033
= 133 334
imp 4035 89
all 4036
imp 4037 89
= 25 132
imp 4039 89
all 4040
imp 4041 89
= 118 252
imp 4043 89
all 4044
imp 4045 89
imp 2720 126
imp 4046 4047
= 133 17
imp 4049 89
all 4050
imp 4051 89
imp 113 982
imp 4052 4053
all 4054
spec 130 5 1151
spec 4055 117 4056
spec 4048 305 4057
mp 4042 4058 1151
+ 1730 1
= 4060 334
imp 4061 89
all 4062
imp 4063 89
= 133 1730
imp 4065 89
all 4066
imp 4067 89
* 51 252
= 2716 4069
imp 4070 89
all 4071
imp 4072 89
+ 4069 1
= 4074 5
imp 4075 89
all 4076
imp 4077 89
imp 4078 2720
imp 4073 4079
= 2728 17
imp 4081 89
all 4082
imp 4083 89
imp 113 2732
imp 4084 4085
all 4086
spec 130 117 1151
spec 4087 1172 4088
spec 4080 305 4089
= 117 1172
imp 3704 2720
spec 115 117 1151
spec 4092 1172 4093
= 1 1730
spec 56 117 1151
refl 1172
law 4097
subst 4095 1172 117 4096 4098
mp 4091 4094 4099
mp 4068 4090 4100
= 133 132
imp 4102 89
all 4103
imp 4104 89
= 227 273
imp 4106 89
all 4107
imp 4108 89
= 227 221
imp 4110 89
all 4111
imp 4112 89
= 4074 258
imp 4114 89
all 4115
imp 4116 89
imp 2720 4117
imp 4113 4118
= 227 253
imp 4120 89
all 4121
imp 4122 89
+ 1186 1
= 4124 513
imp 4125 89
all 4126
imp 4127 89
imp 113 4128
imp 4123 4129
all 4130
= 4124 153
imp 4132 89
all 4133
imp 4134 89
imp 113 4135
imp 916 4136
all 4137
all 4138
spec 162 51 1151
spec 4139 173 4140
spec 4131 117 4141
spec 4119 117 4142
spec 443 17 1151
mp 4109 4143 4144
spec 97 117 1151
mp 4105 4145 4146
mp 4064 4101 4147
mp 4038 4059 4148
mp 4031 4034 4149
mp 339 1151 4150
* 1 4024
+ 4152 132
* 4153 306
+ 4154 5
= 4026 4155
spec 3996 4153 1151
s 893
* 4158 3992
+ 252 4159
* 1 3992
+ 4161 252
* 4162 335
+ 4163 17
= 4160 4164
* 3312 1
s 4166
* 3311 468
+ 4168 5
* 4167 4169
+ 468 4170
* 1 4169
+ 4172 468
* 4173 3312
+ 4174 5
= 4171 4175
all 4176
* 3347 1
s 4178
* 3346 17
+ 4180 5
* 4179 4181
+ 17 4182
* 1 4181
+ 4184 17
* 4185 3347
+ 4186 5
= 4183 4187
all 4188
all 4189
spec 891 305 1151
spec 4190 132 4191
spec 4177 5 4192
spec 4165 1 4193
mp 4156 4157 4194
intro 4195
mp 3998 4151 4196
intro 4197
mp 4001 1151 4198
* 936 1
= 4200 4006
imp 4201 89
all 4202
imp 4203 89
* 2431 1
= 4205 5
imp 4206 89
all 4207
imp 4208 89
+ 659 5
= 4210 2468
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 2467 4215
imp 4216 89
imp 4209 4217
imp 2475 4218
+ 4168 117
* 3935 4220
= 174 2477
imp 4222 89
all 4223
imp 4224 89
+ 2482 17
= 1050 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4225 4231
imp 4232 89
* 2477 1
= 4234 5
imp 4235 89
all 4236
imp 4237 89
+ 1050 5
= 4239 4226
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4225 4244
imp 4245 89
imp 4238 4246
imp 4233 4247
all 4248
= 174 3084
imp 4250 89
all 4251
imp 4252 89
+ 3089 17
= 1406 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
* 3084 1
= 4262 5
imp 4263 89
all 4264
imp 4265 89
+ 1406 5
= 4267 4254
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4253 4272
imp 4273 89
imp 4266 4274
imp 4261 4275
all 4276
all 4277
= 1898 341
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 339 4283
imp 4284 89
+ 1898 5
= 4286 341
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 339 4291
imp 4292 89
imp 897 4293
imp 4285 4294
all 4295
all 4296
all 4297
spec 911 468 1151
spec 4298 252 4299
spec 4278 5 4300
spec 4249 1 4301
spec 4219 4221 4302
mp 949 4303 1151
= 4200 4003
imp 4305 89
all 4306
imp 4307 89
* 469 505
s 4309
* 4310 132
s 4311
= 4205 4312
imp 4313 89
all 4314
imp 4315 89
* 4312 5
= 4205 4317
imp 4318 89
all 4319
imp 4320 89
imp 4316 4321
= 4234 17
imp 4323 89
all 4324
imp 4325 89
= 4234 69
imp 4327 89
all 4328
imp 4329 89
imp 4326 4330
all 4331
spec 657 3932 1151
spec 4332 3935 4333
spec 4322 4220 4334
= 7 468
imp 4336 89
all 4337
imp 4338 89
* 6 505
s 4340
* 4341 1
= 4342 4312
imp 4343 89
all 4344
imp 4345 89
imp 4339 4346
spec 4347 5 1151
mp 934 4348 1151
mp 4308 4335 4349
mp 4204 4304 4350
intro 4351
intro 4352
gen 4353
gen 4354
mp 4018 4199 4355
intro 4356
mp 4021 4027 4357
intro 4358
mp 3988 1151 4359
intro 4360
gen 4361
mp 3943 3966 4362
intro 4363
dne 4364
intro 4365
intro 4366
intro 4367
gen 4368
gen 4369
gen 4370
gen 4371
mp 973 3926 4372
intro 4373
mp 339 1151 1151
intro 4375
intro 4376
mp 347 1151 4377
intro 4378
dne 4379
mp 339 1151 4380
mp 345 1151 1151
intro 4382
intro 4383
mp 347 1151 4384
intro 4385
dne 4386
+ 468 17
= 4388 3971
imp 4389 89
all 4390
imp 4391 89
= 4166 17
imp 4393 89
all 4394
+ 505 117
+ 3352 132
= 4396 4397
imp 4398 89
all 4399
imp 4400 89
* 8 3312
+ 4402 117
= 4388 4403
spec 4399 8 1151
* 18 3347
+ 4406 132
= 3005 4407
* 5 3312
+ 4409 117
= 1 505
refl 468
law 4412
subst 4411 468 4410 1151 4413
* 17 3347
+ 4415 132
+ 4416 1
= 4417 4407
= 1 117
* 3347 5
= 1 4420
refl 4166
law 4422
subst 4421 4166 17 1151 4423
refl 17
law 4425
subst 4419 17 4166 4424 4426
+ 4416 4420
= 4428 1
* 132 252
* 1 4430
* 1 252
* 5 4430
* 5 252
+ 4434 117
+ 4433 4435
+ 5 4436
+ 4432 4437
+ 4431 4438
+ 1 4439
= 1 4407
= 4407 1
+ 4433 4434
+ 5 4443
+ 4432 4444
+ 4431 4445
+ 1 4446
+ 4447 117
* 252 468
* 5 4449
* 5 468
* 17 4449
* 17 468
+ 4452 4453
+ 17 4454
+ 4451 4455
+ 4450 4456
+ 5 4457
+ 4458 132
= 4459 1
+ 4446 117
+ 1 4461
+ 4457 132
+ 5 4463
= 4464 8
= 4463 1
+ 4445 117
+ 4431 4467
+ 4456 132
+ 4450 4469
+ 4450 1
= 4470 4471
= 4469 1
+ 4444 117
+ 4432 4474
+ 4455 132
+ 4451 4476
+ 4451 1
= 4477 4478
= 4476 1
+ 4443 117
+ 5 4481
+ 4454 132
+ 17 4483
= 4484 25
+ 4454 1
+ 4453 1
+ 4452 4487
= 4486 4488
* 468 505
* 117 4490
+ 4491 5
+ 4492 1
+ 4491 8
= 4493 4494
all 4495
spec 23 4433 1151
spec 4496 4434 4497
spec 4489 117 4498
refl 4482
law 4500
subst 4485 4481 4436 4499 4501
+ 4455 1
+ 17 4486
= 4503 4504
+ 117 8
= 164 4506
all 4507
spec 23 5 1151
spec 4508 4443 4509
spec 4505 117 4510
subst 4480 4482 4437 4502 4511
refl 4475
law 4513
subst 4479 4474 4437 4512 4514
+ 4456 1
+ 4451 4503
= 4516 4517
* 17 505
+ 4519 5
+ 4520 1
+ 4519 8
= 4521 4522
all 4523
spec 23 4432 1151
spec 4524 4444 4525
spec 4518 117 4526
subst 4473 4475 4438 4515 4527
refl 4468
law 4529
subst 4472 4467 4438 4528 4530
+ 4457 1
+ 4450 4516
= 4532 4533
* 17 4490
+ 4535 5
+ 4536 1
+ 4535 8
= 4537 4538
all 4539
spec 23 4431 1151
spec 4540 4445 4541
spec 4534 117 4542
subst 4466 4468 4439 4531 4543
refl 4462
law 4545
subst 4465 4461 4439 4544 4546
+ 4458 1
+ 5 4532
= 4548 4549
spec 23 1 1151
spec 22 4446 4551
spec 4550 117 4552
subst 4460 4462 4440 4547 4553
+ 1 132
= 4407 4555
= 4406 1
+ 4430 252
+ 51 4558
* 13 4559
+ 5 17
+ 4449 468
+ 51 4562
* 4561 4563
= 4564 1
+ 4431 4432
+ 1 4566
+ 4567 4444
+ 4450 4451
+ 5 4569
+ 4570 4455
= 4571 1
+ 4566 4444
+ 1 4573
+ 4569 4455
+ 5 4575
= 4576 8
+ 4569 1
+ 4450 4478
= 4578 4579
spec 4540 4432 4541
spec 4580 4444 4581
refl 4574
law 4583
subst 4577 4573 4446 4582 4584
+ 4570 1
+ 5 4578
= 4586 4587
spec 22 4566 4551
spec 4588 4444 4589
subst 4572 4574 4447 4585 4590
* 1 4559
* 5 4559
+ 4592 4593
* 5 4563
* 17 4563
+ 4595 4596
= 4597 1
+ 4567 4593
+ 4570 4596
= 4600 4586
= 4596 1
* 5 51
* 5 4558
+ 4603 4604
* 17 51
* 17 4562
+ 4606 4607
= 4608 1
+ 5 4604
+ 17 4607
= 4611 25
+ 4449 1
* 17 4613
+ 4452 70
= 4614 4615
* 117 8
+ 153 646
= 4617 4618
all 4619
spec 74 5 1151
spec 4620 4430 4621
spec 4616 252 4622
refl 4610
law 4624
subst 4612 4604 4443 4623 4625
+ 1 4607
= 4608 4627
spec 53 5 1151
refl 4605
law 4630
subst 4628 4603 5 4629 4631
subst 4609 4610 4444 4626 4632
* 17 227
+ 4606 70
= 4634 4635
spec 4620 51 4621
spec 4636 4558 4637
subst 4602 4605 4444 4633 4638
refl 4599
law 4640
subst 4601 4593 4444 4639 4641
+ 1 4596
= 4597 4643
= 4595 1
* 1 4558
+ 52 4646
* 5 4562
+ 4603 4648
= 4649 1
+ 1 4646
+ 5 4648
= 4652 8
* 5 4613
+ 4450 59
= 4654 4655
spec 74 1 1151
spec 73 4430 4657
spec 4656 252 4658
refl 4651
law 4660
subst 4653 4646 4566 4659 4661
+ 1 4648
= 4649 4663
spec 53 1 1151
refl 4647
law 4666
subst 4664 52 1 4665 4667
subst 4650 4651 4567 4662 4668
* 5 227
+ 4603 59
= 4670 4671
spec 73 51 4657
spec 4672 4558 4673
subst 4645 4647 4567 4669 4674
refl 4594
law 4676
subst 4644 4592 4567 4675 4677
subst 4598 4599 4568 4642 4678
* 4561 1
+ 59 70
= 4680 4681
spec 80 1 1151
spec 79 5 4683
spec 4682 4559 4684
subst 4565 4594 4568 4679 4685
subst 4565 4568 4447 4591 4686
* 13 3312
* 4561 3347
= 4689 4680
= 3347 1
+ 4558 51
+ 4562 51
= 4693 1
+ 51 252
+ 4430 4695
+ 4449 227
+ 51 4613
= 4697 4698
+ 4490 8
+ 4490 1
+ 5 4701
= 4700 4702
all 4703
spec 34 4430 1151
spec 4704 51 4705
spec 4699 252 4706
+ 252 51
+ 4430 4708
+ 468 51
+ 4449 4710
= 4711 4613
+ 1 468
= 2728 4713
spec 15 252 1151
spec 4714 51 4715
refl 4709
law 4717
subst 4712 4708 4695 4716 4718
+ 4562 1
+ 4449 2728
= 4720 4721
+ 4490 5
+ 4723 1
= 4724 4700
all 4725
spec 23 4430 1151
spec 4726 252 4727
spec 4722 51 4728
subst 4694 4709 4696 4719 4729
subst 4694 4696 4559 4707 4730
s 4558
= 1 4693
+ 4558 0
s 4734
+ 4562 0
s 4736
= 4737 198
add0 4558
law 4739
refl 4735
law 4741
subst 4738 4734 4558 4740 4742
addS 4558 0
law 4744
subst 4694 4735 4732 4743 4745
refl 4692
law 4747
subst 4733 4692 4732 4746 4748
= 3347 198
= 3346 1
+ 51 132
* 4752 252
* 4695 468
= 4754 1
+ 252 4430
spec 4714 4430 4715
+ 4069 4430
* 51 468
+ 4759 4449
+ 1 4449
= 4760 4761
spec 56 252 1151
refl 4758
law 4764
subst 4762 4069 252 4763 4765
* 4695 1
* 252 1
+ 55 4768
= 4767 4769
+ 51 5
* 4771 1
+ 55 59
= 4772 4773
all 4774
spec 80 51 1151
spec 4775 132 4776
spec 4770 252 4777
subst 4755 4758 4756 4766 4778
subst 4755 4756 4558 4757 4779
* 1 468
= 3346 4781
= 253 1
+ 132 51
+ 1 252
= 2716 4785
spec 15 132 1151
spec 4786 51 4787
= 1 4708
= 4708 1
+ 132 0
s 4791
+ 252 0
s 4793
= 4794 198
add0 132
law 4796
refl 4792
law 4798
subst 4795 4791 132 4797 4799
addS 132 0
law 4801
subst 4790 4792 221 4800 4802
refl 4784
law 4804
subst 4789 4784 221 4803 4805
subst 4783 4784 4752 4788 4806
refl 3311
law 4808
subst 4782 221 4752 4807 4809
subst 4751 4753 4558 4780 4810
refl 3312
law 4812
subst 4750 3311 4558 4811 4813
subst 4691 4732 4692 4749 4814
subst 4691 4692 4559 4731 4815
refl 4688
law 4817
subst 4690 3312 4559 4816 4818
= 4406 3352
spec 3908 1 3909
refl 4402
law 4822
subst 4820 8 13 4821 4823
subst 4557 4688 4560 4819 4824
subst 4557 4560 4447 4687 4825
refl 4403
law 4827
subst 4556 4402 4447 4826 4828
subst 4442 4448 4440 4554 4829
subst 4441 4403 4440 4830 4828
+ 4437 4567
+ 4453 132
+ 4452 4833
+ 17 4834
+ 4835 4570
= 4836 1
+ 4432 4436
+ 4431 4838
+ 1 4839
+ 5 4840
+ 4451 4834
+ 4450 4842
+ 5 4843
+ 17 4844
= 4845 1
+ 5 4839
+ 1 4847
+ 17 4843
+ 5 4849
= 4850 8
= 4849 1
+ 5 4838
+ 4431 4853
+ 17 4842
+ 4450 4855
= 4856 4471
+ 17 4478
+ 4451 25
= 4858 4859
+ 5 118
= 4506 4861
all 4862
spec 34 5 1151
spec 4863 4432 4864
spec 4860 4436 4865
refl 4854
law 4867
subst 4857 4853 4438 4866 4868
+ 17 4471
+ 4450 25
= 4870 4871
spec 4863 4431 4864
spec 4872 4838 4873
subst 4852 4854 4439 4869 4874
refl 4848
law 4876
subst 4851 4847 4439 4875 4877
spec 4863 1 4864
spec 32 4839 4879
subst 4846 4848 4440 4878 4880
+ 4436 4567
+ 5 4882
+ 4834 4570
+ 17 4884
= 4885 25
= 4884 1
+ 4432 4435
+ 4431 4888
+ 1 4889
+ 4433 4890
+ 4451 4833
+ 4450 4892
+ 5 4893
+ 4452 4894
= 4895 1
+ 4433 4889
+ 1 4897
+ 4452 4893
+ 5 4899
= 4900 8
= 4899 1
+ 4433 4888
+ 4431 4903
+ 4452 4892
+ 4450 4905
= 4906 4471
+ 4452 4478
+ 4452 1
+ 4451 4909
= 4908 4910
+ 4491 1
+ 5 4912
= 4494 4913
all 4914
spec 34 4433 1151
spec 4915 4432 4916
spec 4911 4435 4917
refl 4904
law 4919
subst 4907 4903 4838 4918 4920
+ 4452 4471
+ 4450 4909
= 4922 4923
spec 4915 4431 4916
spec 4924 4888 4925
subst 4902 4904 4839 4921 4926
refl 4898
law 4928
subst 4901 4897 4839 4927 4929
+ 4452 8
+ 5 4909
= 4931 4932
spec 4915 1 4916
spec 4933 4889 4934
subst 4896 4898 4840 4930 4935
+ 4435 4567
+ 4433 4937
+ 4833 4570
+ 4452 4939
= 4940 4909
= 4939 1
+ 4432 117
+ 4431 4943
+ 1 4944
+ 4434 4945
+ 4451 132
+ 4450 4947
+ 5 4948
+ 4453 4949
= 4950 1
+ 4434 4944
+ 1 4952
+ 4453 4948
+ 5 4954
= 4955 8
= 4954 1
+ 4434 4943
+ 4431 4958
+ 4453 4947
+ 4450 4960
= 4961 4471
+ 4453 4478
+ 4451 4487
= 4963 4964
* 117 505
+ 4966 8
+ 4966 1
+ 5 4968
= 4967 4969
all 4970
spec 34 4434 1151
spec 4971 4432 4972
spec 4965 117 4973
refl 4959
law 4975
subst 4962 4958 4888 4974 4976
+ 4453 4471
+ 4450 4487
= 4978 4979
spec 4971 4431 4972
spec 4980 4943 4981
subst 4957 4959 4889 4977 4982
refl 4953
law 4984
subst 4956 4952 4889 4983 4985
+ 4453 8
+ 5 4487
= 4987 4988
spec 4971 1 4972
spec 4989 4944 4990
subst 4951 4953 4890 4986 4991
+ 117 4567
+ 4434 4993
+ 132 4570
+ 4453 4995
= 4996 4487
= 4995 1
+ 117 4566
+ 1 4999
+ 132 4569
+ 5 5001
= 5002 8
= 5001 1
+ 117 4432
+ 4431 5005
+ 132 4451
+ 4450 5007
= 5008 4471
= 133 4555
spec 15 117 1151
spec 5010 4432 5011
refl 5006
law 5013
subst 5009 5005 4943 5012 5014
+ 132 4471
+ 4450 133
= 5016 5017
+ 252 8
+ 5 2716
= 5019 5020
all 5021
spec 34 117 1151
spec 5022 4431 5023
spec 5018 4432 5024
subst 5004 5006 4944 5015 5025
refl 5000
law 5027
subst 5003 4999 4944 5026 5028
+ 132 8
+ 5 133
= 5030 5031
spec 5022 1 5023
spec 5032 4566 5033
subst 4998 5000 4945 5029 5034
refl 4994
law 5036
subst 4997 4993 4945 5035 5037
+ 4833 1
+ 4453 133
= 5039 5040
+ 4966 5
+ 5042 1
= 5043 4967
all 5044
spec 23 4434 1151
spec 5045 117 5046
spec 5041 4567 5047
subst 4942 4994 4946 5038 5048
subst 4942 4946 4890 4992 5049
refl 4938
law 5051
subst 4941 4937 4890 5050 5052
+ 4834 1
+ 4452 5039
= 5054 5055
spec 4496 4435 4497
spec 5056 4567 5057
subst 4887 4938 4891 5053 5058
subst 4887 4891 4840 4936 5059
refl 4883
law 5061
subst 4886 4882 4840 5060 5062
+ 4835 1
+ 17 5054
= 5064 5065
spec 4508 4436 4509
spec 5066 4567 5067
subst 4837 4883 4841 5063 5068
subst 4837 4841 4440 4881 5069
+ 4437 4166
+ 4835 4420
= 5072 5064
= 4420 1
* 4559 1
* 4563 5
= 5076 1
* 4558 1
+ 55 5078
* 4562 5
+ 370 5080
= 5081 1
+ 1 5078
+ 5 5080
= 5084 8
= 5080 1
* 4430 1
+ 5087 4768
* 4449 5
* 468 5
+ 5089 5090
= 5091 1
+ 4431 4768
+ 4450 5090
= 5094 4471
* 468 1
= 5096 4781
spec 66 252 1151
spec 5097 1 5098
refl 5093
law 5100
subst 5095 4768 4432 5099 5101
+ 1 5090
= 5091 5103
= 5089 1
* 132 4432
* 252 4451
= 5107 1
* 1 132
* 5109 252
* 4434 1
* 5 4768
= 5111 5112
spec 86 1 1151
spec 85 132 5114
spec 5113 252 5115
* 132 1
* 5117 252
* 252 5
* 5119 468
= 5120 4781
= 4768 4432
spec 66 132 1151
spec 5122 1 5123
refl 5118
law 5125
subst 5121 5117 5109 5124 5126
= 1 5120
* 5119 1
* 252 59
= 5129 5130
* 5090 1
* 468 59
= 5132 5133
all 5134
spec 86 132 1151
spec 5135 1 5136
spec 5131 252 5137
subst 5128 5118 5106 5138 5126
subst 5108 5118 5110 5127 5139
subst 5108 5110 4431 5116 5140
* 132 4768
* 252 5090
= 5143 4768
refl 5142
law 5145
subst 5144 4768 4432 5099 5146
* 4449 1
* 252 5096
= 5148 5149
spec 5135 252 5136
spec 5150 1 5151
subst 5105 5142 5106 5147 5152
subst 5105 5106 4431 5141 5153
refl 5088
law 5155
subst 5104 5087 4431 5154 5156
subst 5092 5093 4566 5102 5157
* 4562 1
+ 5148 5096
= 5159 5160
* 4723 1
* 4490 1
+ 5163 59
= 5162 5164
all 5165
spec 80 4430 1151
spec 5166 252 5167
spec 5161 1 5168
subst 5086 5088 4566 5158 5169
refl 5083
law 5171
subst 5085 5078 4566 5170 5172
+ 1 5080
= 5081 5174
spec 56 1 1151
refl 5079
law 5177
subst 5175 55 1 5176 5178
subst 5082 5083 4567 5173 5179
* 4563 1
+ 55 5159
= 5181 5182
spec 4775 4558 4776
spec 5183 1 5184
subst 5077 5079 4567 5180 5185
= 4420 64
subst 5187 3312 4559 4816 4423
subst 5074 5075 4567 5186 5188
refl 5071
law 5190
subst 5073 4166 4567 5189 5191
+ 1 4420
= 4428 5193
= 4416 1
= 4416 4555
= 4415 1
= 4415 70
refl 4409
law 5199
subst 5198 3312 4559 4816 5200
subst 5197 4593 4444 4639 5201
refl 4410
law 5203
subst 5196 4409 4444 5202 5204
subst 5195 4474 4437 4512 5205
+ 4410 4166
refl 5207
law 5208
subst 5194 4410 4437 5206 5209
subst 4429 5071 4832 5192 5210
subst 4429 4832 4440 5070 5211
subst 4429 4440 4403 4831 5212
subst 4418 4166 17 4427 5213
subst 4408 4410 468 4414 5214
mp 4404 4405 5215
intro 5216
mp 4401 1151 5217
intro 5218
gen 5219
mp 4395 1151 5220
intro 5221
dne 5222
mp 4392 1151 5223
intro 5224
gen 5225
mp 344 4387 5226
intro 5227
dne 5228
mp 902 4381 5229
intro 5230
intro 5231
intro 5232
gen 5233
gen 5234
gen 5235
gen 5236
gen 5237
mp 912 4374 5238
intro 5239
* 132 117
+ 5241 17
* 570 5242
+ 117 5243
= 5244 1
* 5 117
* 1 5246
* 17 117
* 1 5248
* 117 117
* 17 5250
* 1 5251
+ 17 5248
+ 5 5253
+ 5252 5254
+ 5249 5255
+ 5247 5256
+ 64 5257
* 5 5242
+ 5259 117
* 5260 221
+ 5261 17
= 1 5262
= 5262 1
+ 5252 5253
+ 5249 5265
+ 5247 5266
+ 64 5267
+ 5268 5
* 5 17
* 17 132
* 5 5271
* 117 132
* 5 5273
* 132 132
* 117 5275
* 5 5276
+ 117 5273
+ 5277 5278
+ 5274 5279
+ 5272 5280
+ 5270 5281
+ 5282 17
= 5283 1
+ 5267 5
+ 64 5285
+ 5281 17
+ 5270 5287
+ 5270 1
= 5288 5289
= 5287 1
+ 5266 5
+ 5247 5292
+ 5280 17
+ 5272 5294
+ 5272 1
= 5295 5296
= 5294 1
+ 5265 5
+ 5249 5299
+ 5279 17
+ 5274 5301
+ 5274 1
= 5302 5303
= 5301 1
+ 5253 5
+ 5252 5306
+ 5278 17
+ 5277 5308
+ 5277 1
= 5309 5310
= 5308 1
+ 5 5248
+ 17 5313
+ 117 25
+ 17 118
= 5315 5316
all 5032
spec 34 17 1151
spec 5318 5 5319
spec 5317 5248 5320
+ 5248 5
+ 17 5322
+ 5273 17
+ 117 5324
= 5325 118
+ 5273 1
+ 1 5273
= 5327 5328
spec 15 5248 1151
spec 5329 5 5330
refl 5323
law 5332
subst 5326 5322 5313 5331 5333
+ 5278 1
+ 117 5327
= 5335 5336
+ 2806 1
= 5338 5030
all 5339
spec 23 17 1151
spec 5340 5248 5341
spec 5337 5 5342
subst 5312 5323 5314 5334 5343
subst 5312 5314 5254 5321 5344
refl 5307
law 5346
subst 5311 5306 5254 5345 5347
+ 5279 1
+ 5277 5335
= 5349 5350
* 252 252
* 132 5352
* 17 5353
+ 5354 5
+ 5355 1
+ 5354 8
= 5356 5357
all 5358
spec 23 5252 1151
spec 5359 5253 5360
spec 5351 5 5361
subst 5305 5307 5255 5348 5362
refl 5300
law 5364
subst 5304 5299 5255 5363 5365
+ 5280 1
+ 5274 5349
= 5367 5368
* 17 4430
+ 5370 5
+ 5371 1
+ 5370 8
= 5372 5373
all 5374
spec 23 5249 1151
spec 5375 5265 5376
spec 5369 5 5377
subst 5298 5300 5256 5366 5378
refl 5293
law 5380
subst 5297 5292 5256 5379 5381
+ 5281 1
+ 5272 5367
= 5383 5384
* 117 252
* 17 5386
+ 5387 5
+ 5388 1
+ 5387 8
= 5389 5390
all 5391
spec 23 5247 1151
spec 5392 5266 5393
spec 5385 5 5394
subst 5291 5293 5257 5382 5395
refl 5286
law 5397
subst 5290 5285 5257 5396 5398
+ 5282 1
+ 5270 5383
= 5400 5401
+ 5322 1
+ 5248 8
= 5403 5404
all 5405
spec 23 64 1151
spec 5406 5267 5407
spec 5402 5 5408
subst 5284 5286 5258 5399 5409
= 5262 42
= 5261 1
+ 5249 17
+ 64 5413
+ 51 117
* 5414 5415
+ 5274 117
+ 5270 5417
* 5418 4752
= 5419 1
+ 64 5247
+ 5421 5266
+ 5270 5272
+ 5423 1
+ 5270 5296
= 5424 5425
spec 5406 5247 5407
spec 5426 5266 5427
* 64 5415
* 5413 5415
+ 5429 5430
* 5270 4752
* 5417 4752
+ 5432 5433
= 5434 1
+ 5421 5430
+ 5423 5433
= 5437 5424
= 5433 1
+ 5249 5252
+ 5440 5253
+ 5274 5277
+ 5442 1
+ 5274 5310
= 5443 5444
spec 5375 5252 5376
spec 5445 5253 5446
* 5249 5415
* 17 5415
+ 5448 5449
* 5274 4752
* 117 4752
+ 5451 5452
= 5453 1
+ 5440 5449
+ 5442 5452
= 5456 5443
= 5452 1
+ 4606 5248
* 117 51
+ 5460 5273
= 5461 5328
spec 53 17 1151
refl 5459
law 5464
subst 5462 4606 17 5463 5465
* 117 227
+ 5460 646
= 5467 5468
* 132 8
* 132 5
+ 5471 5117
= 5470 5472
all 5473
spec 74 17 1151
spec 5474 51 5475
spec 5469 117 5476
subst 5458 5459 5253 5466 5477
refl 5455
law 5479
subst 5457 5449 5253 5478 5480
+ 1 5452
= 5453 5482
= 5451 1
* 5249 51
* 5249 117
+ 5485 5486
* 5274 51
* 5274 132
+ 5488 5489
= 5490 1
+ 5249 5486
+ 5274 5489
= 5493 5303
= 5489 1
* 5248 117
* 1 5496
* 5273 132
* 5 5498
= 5499 59
* 5273 1
* 117 5117
= 5501 5502
* 5471 1
* 132 59
= 5504 5505
all 5506
spec 86 17 1151
spec 5507 117 5508
spec 5503 117 5509
refl 5497
law 5511
subst 5500 5496 5251 5510 5512
* 5274 1
* 5 5501
= 5514 5515
spec 85 5248 5114
spec 5516 117 5517
subst 5495 5497 5252 5513 5518
refl 5492
law 5520
subst 5494 5486 5252 5519 5521
+ 1 5489
= 5490 5523
spec 53 5249 1151
refl 5487
law 5526
subst 5524 5485 5249 5525 5527
subst 5491 5492 5440 5522 5528
* 5274 227
+ 5488 5514
= 5530 5531
* 5370 8
* 5370 5
* 5370 1
+ 5534 5535
= 5533 5536
all 5537
spec 74 5249 1151
spec 5538 51 5539
spec 5532 117 5540
subst 5484 5487 5440 5529 5541
refl 5450
law 5543
subst 5483 5448 5440 5542 5544
subst 5454 5455 5441 5481 5545
* 5417 1
+ 5514 646
= 5547 5548
* 5371 1
+ 5535 59
= 5550 5551
all 5552
spec 80 5249 1151
spec 5553 17 5554
spec 5549 5415 5555
subst 5439 5450 5441 5546 5556
subst 5439 5441 5266 5447 5557
refl 5436
law 5559
subst 5438 5430 5266 5558 5560
+ 1 5433
= 5434 5562
= 5432 1
* 64 51
* 64 117
+ 5565 5566
* 5270 51
* 5270 132
+ 5568 5569
= 5570 1
+ 64 5566
+ 5270 5569
= 5573 5289
* 5270 1
* 5 70
= 5575 5576
spec 85 5 5114
spec 5577 117 5578
refl 5572
law 5580
subst 5574 5566 5247 5579 5581
+ 1 5569
= 5570 5583
spec 53 64 1151
refl 5567
law 5586
subst 5584 5565 64 5585 5587
subst 5571 5572 5421 5582 5588
* 5270 227
+ 5568 5575
= 5590 5591
* 5248 8
* 5248 5
* 5248 1
+ 5594 5595
= 5593 5596
all 5597
spec 74 64 1151
spec 5598 51 5599
spec 5592 117 5600
subst 5564 5567 5421 5589 5601
refl 5431
law 5603
subst 5563 5429 5421 5602 5604
subst 5435 5436 5422 5561 5605
* 5418 1
+ 5575 5547
= 5607 5608
* 5322 1
+ 5595 59
= 5610 5611
all 5612
spec 80 64 1151
spec 5613 5413 5614
spec 5609 5415 5615
subst 5420 5431 5422 5606 5616
subst 5420 5422 5268 5428 5617
* 5414 273
* 5418 221
= 5620 5607
= 221 1
+ 117 51
spec 5010 51 5011
= 1 4784
= 4784 1
+ 117 0
s 5627
= 4792 198
add0 117
law 5630
refl 5628
law 5632
subst 5629 5627 117 5631 5633
addS 117 0
law 5635
subst 5626 5628 273 5634 5636
refl 5623
law 5638
subst 5625 5623 273 5637 5639
subst 5622 5623 5415 5624 5640
refl 5619
law 5642
subst 5621 273 5415 5641 5643
* 1 221
= 5261 5645
= 5260 1
+ 64 5249
+ 5648 17
+ 5270 5274
+ 5650 1
+ 5270 5303
= 5651 5652
spec 5406 5249 5407
spec 5653 17 5654
= 5260 3005
= 5259 1
* 1 5313
* 5 25
+ 5270 59
= 5659 5660
spec 73 5 4657
spec 5661 5248 5662
= 5259 59
= 5242 1
= 5242 42
= 5117 5109
spec 66 117 1151
spec 5667 17 5668
refl 881
law 5670
subst 5666 791 5248 5669 5671
subst 5665 5322 5313 5331 5672
refl 884
law 5674
subst 5664 881 5313 5673 5675
subst 5657 5658 5648 5663 5676
refl 885
law 5678
subst 5656 884 5648 5677 5679
subst 5647 5649 5414 5655 5680
refl 886
law 5682
subst 5646 885 5414 5681 5683
subst 5412 5619 5416 5644 5684
subst 5412 5416 5268 5618 5685
refl 887
law 5687
subst 5411 886 5268 5686 5688
subst 5264 5269 5258 5410 5689
subst 5263 887 5258 5690 5688
+ 5252 5313
+ 5249 5692
+ 5247 5693
+ 64 5694
+ 17 5695
+ 17 5273
+ 5277 5697
+ 5274 5698
+ 5272 5699
+ 5270 5700
+ 117 5701
= 5702 1
+ 17 5694
+ 64 5704
+ 117 5700
+ 5270 5706
= 5707 5289
= 5706 1
+ 17 5693
+ 5247 5710
+ 117 5699
+ 5272 5712
= 5713 5296
= 5712 1
+ 17 5692
+ 5249 5716
+ 117 5698
+ 5274 5718
= 5719 5303
= 5718 1
+ 5252 5314
+ 117 5697
+ 5277 5723
= 5724 5310
refl 5722
law 5726
subst 5725 5314 5254 5321 5727
+ 117 5310
+ 5277 118
= 5729 5730
spec 5318 5252 5319
spec 5731 5313 5732
subst 5721 5722 5255 5728 5733
refl 5717
law 5735
subst 5720 5716 5255 5734 5736
+ 117 5303
+ 5274 118
= 5738 5739
spec 5318 5249 5319
spec 5740 5692 5741
subst 5715 5717 5256 5737 5742
refl 5711
law 5744
subst 5714 5710 5256 5743 5745
+ 117 5296
+ 5272 118
= 5747 5748
spec 5318 5247 5319
spec 5749 5693 5750
subst 5709 5711 5257 5746 5751
refl 5705
law 5753
subst 5708 5704 5257 5752 5754
+ 117 5289
+ 5270 118
= 5756 5757
spec 5318 64 5319
spec 5758 5694 5759
subst 5703 5705 5258 5755 5760
= 5244 118
= 5243 1
* 1 117
+ 1 5764
+ 51 5765
* 5766 5313
* 5 132
+ 5 5768
+ 51 5769
* 5770 5697
= 5771 1
+ 5247 5440
+ 64 5773
+ 5313 5774
+ 5272 5442
+ 5270 5776
+ 5697 5777
= 5778 1
+ 5252 5248
+ 5249 5780
+ 5247 5781
+ 64 5782
+ 5 5783
+ 5277 5273
+ 5274 5785
+ 5272 5786
+ 5270 5787
+ 17 5788
= 5789 1
+ 5 5782
+ 64 5791
+ 17 5787
+ 5270 5793
= 5794 5289
= 5793 1
+ 5 5781
+ 5247 5797
+ 17 5786
+ 5272 5799
= 5800 5296
= 5799 1
+ 5 5780
+ 5249 5803
+ 17 5785
+ 5274 5805
= 5806 5303
+ 17 5310
+ 5277 25
= 5808 5809
spec 4863 5252 4864
spec 5810 5248 5811
refl 5804
law 5813
subst 5807 5803 5692 5812 5814
+ 17 5303
+ 5274 25
= 5816 5817
spec 4863 5249 4864
spec 5818 5780 5819
subst 5802 5804 5693 5815 5820
refl 5798
law 5822
subst 5801 5797 5693 5821 5823
+ 17 5296
+ 5272 25
= 5825 5826
spec 4863 5247 4864
spec 5827 5781 5828
subst 5796 5798 5694 5824 5829
refl 5792
law 5831
subst 5795 5791 5694 5830 5832
+ 17 5289
+ 5270 25
= 5834 5835
spec 4863 64 4864
spec 5836 5782 5837
subst 5790 5792 5695 5833 5838
+ 5248 5774
+ 5 5840
+ 5273 5777
+ 17 5842
= 5843 25
= 5842 1
+ 5248 5773
+ 64 5846
+ 5273 5776
+ 5270 5848
= 5849 5289
= 5848 1
+ 5248 5440
+ 5247 5852
+ 5273 5442
+ 5272 5854
= 5855 5296
= 5854 1
+ 5248 5252
+ 5249 5858
+ 5273 5277
+ 5274 5860
= 5861 5303
spec 5329 5252 5330
refl 5859
law 5864
subst 5862 5858 5780 5863 5865
+ 5273 5303
+ 5274 5327
= 5867 5868
+ 4430 8
+ 4430 1
+ 5 5871
= 5870 5872
all 5873
spec 34 5248 1151
spec 5874 5249 5875
spec 5869 5252 5876
subst 5857 5859 5781 5866 5877
refl 5853
law 5879
subst 5856 5852 5781 5878 5880
+ 5273 5296
+ 5272 5327
= 5882 5883
spec 5874 5247 5875
spec 5884 5440 5885
subst 5851 5853 5782 5881 5886
refl 5847
law 5888
subst 5850 5846 5782 5887 5889
+ 5273 5289
+ 5270 5327
= 5891 5892
spec 5874 64 5875
spec 5893 5773 5894
subst 5845 5847 5783 5890 5895
refl 5841
law 5897
subst 5844 5840 5783 5896 5898
+ 5697 1
+ 17 5327
= 5900 5901
spec 4508 5248 4509
spec 5902 5774 5903
subst 5779 5841 5784 5899 5904
subst 5779 5784 5695 5839 5905
* 51 5313
* 5765 5313
+ 5907 5908
* 51 5697
* 5769 5697
+ 5910 5911
= 5912 1
+ 5313 5908
+ 5697 5911
= 5915 5900
= 5911 1
+ 5247 5252
+ 5648 5918
+ 5272 5277
+ 5650 5920
= 5921 1
+ 5249 5918
+ 64 5923
+ 5274 5920
+ 5270 5925
= 5926 5289
+ 5274 5296
+ 5272 5303
= 5928 5929
+ 5370 1
+ 5 5931
= 5373 5932
all 5933
spec 34 5249 1151
spec 5934 5247 5935
spec 5930 5252 5936
refl 5924
law 5938
subst 5927 5923 5773 5937 5939
spec 5653 5918 5654
subst 5922 5924 5774 5940 5941
* 5764 5313
+ 5658 5943
* 5 5697
* 5768 5697
+ 5945 5946
= 5947 1
+ 5648 5943
+ 5650 5946
= 5950 5651
= 5946 1
* 5764 5
* 5764 5248
+ 5953 5954
* 5768 17
* 5768 5273
+ 5956 5957
= 5958 1
+ 5247 5954
+ 5272 5957
= 5961 5296
= 5957 1
* 117 5248
* 1 5964
* 132 5273
* 5 5966
= 5967 59
= 5966 1
* 791 117
* 5241 132
= 5971 5109
refl 5970
law 5973
subst 5972 791 5248 5669 5974
= 1 5971
* 5241 1
* 132 646
= 5977 5978
all 5131
spec 86 117 1151
spec 5980 17 5981
spec 5979 117 5982
subst 5976 5970 5964 5983 5974
subst 5969 5970 5496 5975 5984
subst 5969 5496 5251 5510 5985
refl 5965
law 5987
subst 5968 5964 5251 5986 5988
* 5768 1
* 5 5117
= 5990 5991
spec 85 117 5114
spec 5992 5248 5993
subst 5963 5965 5252 5989 5994
refl 5960
law 5996
subst 5962 5954 5252 5995 5997
+ 1 5957
= 5958 5999
= 5956 1
* 1 153
* 5 151
= 6003 59
spec 5667 5 5668
refl 6002
law 6006
subst 6004 153 5246 6005 6007
spec 5992 5 5993
subst 6001 6002 5247 6008 6009
refl 5955
law 6011
subst 6000 5953 5247 6010 6012
subst 5959 5960 5918 5998 6013
* 5768 25
+ 5956 5990
= 6015 6016
* 17 252
* 6018 8
* 6018 5
* 6018 1
+ 6020 6021
= 6019 6022
all 6023
spec 74 5764 1151
spec 6024 5 6025
spec 6017 5248 6026
subst 5952 5955 5918 6014 6027
refl 5949
law 6029
subst 5951 5943 5918 6028 6030
+ 1 5946
= 5947 6032
refl 5944
law 6034
subst 6033 5658 5648 5663 6035
subst 5948 5949 5919 6031 6036
* 5769 1
+ 59 5990
= 6038 6039
spec 79 5764 4683
spec 6040 5313 6041
subst 5917 5944 5919 6037 6042
subst 5917 5919 5774 5942 6043
refl 5914
law 6045
subst 5916 5908 5774 6044 6046
+ 1 5911
= 5912 6048
= 5910 1
* 51 5248
+ 370 6051
* 51 5273
+ 1186 6053
= 6054 1
+ 5 6051
+ 17 6053
= 6057 25
spec 56 5248 1151
refl 6056
law 6060
subst 6058 6051 5248 6059 6061
+ 1 6053
= 6054 6063
refl 6052
law 6065
subst 6064 370 5 1159 6066
subst 6055 6056 5313 6062 6067
* 51 25
+ 1186 55
= 6069 6070
* 51 8
+ 370 55
= 6072 6073
all 6074
spec 74 51 1151
spec 6075 5 6076
spec 6071 5248 6077
subst 6050 6052 5313 6068 6078
refl 5909
law 6080
subst 6049 5907 5313 6079 6081
subst 5913 5914 5775 6047 6082
* 5770 1
+ 55 6038
= 6084 6085
spec 4775 5765 4776
spec 6086 5313 6087
subst 5772 5909 5775 6083 6088
subst 5772 5775 5695 5906 6089
* 5766 881
* 5770 5242
= 6092 6084
refl 6091
law 6094
subst 6093 881 5313 5673 6095
* 1 5242
= 5243 6097
= 570 1
+ 5765 51
+ 5769 51
= 6101 1
+ 51 5764
+ 1 6103
+ 5 227
+ 51 8
= 6105 6106
spec 34 1 1151
spec 33 51 6108
spec 6107 5764 6109
+ 5764 51
+ 1 6111
+ 5768 51
+ 5 6113
= 6114 8
+ 5768 1
+ 1 5768
= 6116 6117
spec 15 5764 1151
spec 6118 51 6119
refl 6112
law 6121
subst 6115 6111 6103 6120 6122
+ 5769 1
+ 5 6116
= 6124 6125
spec 22 5764 4551
spec 6126 51 6127
subst 6102 6112 6104 6123 6128
subst 6102 6104 5766 6110 6129
s 5765
= 1 6101
+ 5765 0
s 6133
+ 5769 0
s 6135
= 6136 198
add0 5765
law 6138
refl 6134
law 6140
subst 6137 6133 5765 6139 6141
addS 5765 0
law 6143
subst 6102 6134 6131 6142 6144
refl 6100
law 6146
subst 6132 6100 6131 6145 6147
= 570 198
= 258 1
* 5415 1
* 4752 5
= 6152 1
+ 55 646
+ 370 5471
= 6155 1
+ 1 646
+ 5 5471
= 6158 8
spec 5667 1 5668
refl 6157
law 6161
subst 6159 646 5764 6160 6162
+ 1 5471
= 6155 6164
refl 6154
law 6166
subst 6165 55 1 5176 6167
subst 6156 6157 5765 6163 6168
* 4752 1
+ 55 5117
= 6170 6171
spec 4775 117 4776
spec 6172 1 6173
subst 6153 6154 5765 6169 6174
= 258 64
refl 278
law 6177
subst 6176 273 5415 5641 6178
subst 6150 6151 5765 6175 6179
refl 880
law 6181
subst 6149 278 5765 6180 6182
subst 6099 6131 6100 6148 6183
subst 6099 6100 5766 6130 6184
refl 882
law 6186
subst 6098 880 5766 6185 6187
subst 5763 6091 5767 6096 6188
subst 5763 5767 5695 6090 6189
refl 883
law 6191
subst 5762 882 5695 6190 6192
subst 5245 5696 5258 5761 6193
subst 5245 5258 887 5691 6194
gen 6195
gen 6196
gen 6197
gen 6198
mp 892 5240 6199
intro 6200
imp 861 3939
all 6202
imp 6203 89
all 6204
imp 6205 89
imp 209 6206
all 6207
spec 6207 1 1151
spec 97 1 1151
mp 97 6209 6210
intro 6211
imp 290 3939
all 6213
imp 6214 89
all 6215
imp 6216 89
imp 248 6217
imp 6207 6218
all 6219
= 7 0
imp 6221 89
all 6222
imp 6223 89
imp 6224 870
all 6225
imp 6226 89
all 6227
imp 6228 89
imp 102 6229
ind 6207
* 6 117
s 6232
* 6233 1
* 306 0
s 6235
= 6234 6236
imp 6237 89
all 6238
imp 6239 89
imp 6224 6240
all 6241
spec 6227 0 1151
spec 186 1 1151
imp 102 191
imp 388 6245
= 412 17
imp 6247 89
all 6248
imp 6249 89
imp 113 1137
imp 6250 6251
all 6252
spec 130 198 1151
spec 6253 0 6254
spec 6246 1 6255
mp 6224 6256 1151
spec 102 1 1151
mp 102 6257 6258
mp 185 6244 6259
intro 6260
dne 6261
intro 6262
gen 6263
mp 6242 6243 6264
intro 6265
intro 6266
mp 6230 6231 6267
spec 3871 5 3872
mp 107 6269 3874
mp 248 6270 1151
mp 209 1151 6271
= 7 221
imp 6273 89
all 6274
imp 6275 89
* 3347 17
s 6277
= 3949 6278
imp 6279 89
all 6280
imp 6281 89
imp 6276 6282
all 6283
imp 6284 89
all 6285
imp 6286 89
* 822 5
= 6288 4167
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
= 118 117
imp 6295 89
all 6296
imp 6297 89
* 936 5
= 6299 4179
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 3930 6306
imp 4105 6307
imp 3345 6308
imp 3338 6309
imp 2889 3395
imp 554 6311
all 6312
* 1013 5
s 4205
= 6314 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 248 6322
imp 3476 6323
imp 6313 6324
imp 3391 6325
all 6326
= 227 505
imp 6328 89
all 6329
imp 6330 89
= 59 659
imp 6332 89
all 6333
imp 6334 89
imp 806 6335
imp 554 6336
all 6337
* 1045 5
* 2576 1
s 6340
= 6339 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 248 6348
imp 817 6349
imp 6338 6350
imp 6331 6351
all 6352
all 6353
spec 838 117 1151
spec 6354 17 6355
spec 6327 17 6356
spec 6310 5 6357
mp 802 6358 1151
mp 813 6359 1151
spec 97 17 1151
mp 6298 6360 6361
mp 1067 6362 1151
= 7 253
imp 6364 89
all 6365
imp 6366 89
* 4310 17
s 6368
= 4342 6369
imp 6370 89
all 6371
imp 6372 89
imp 6367 6373
all 6374
imp 6375 89
all 6376
imp 6377 89
= 7 469
imp 6379 89
all 6380
imp 6381 89
* 3620 1
* 3651 17
s 6384
= 6383 6385
imp 6386 89
all 6387
imp 6388 89
imp 6382 6389
all 6390
imp 6391 89
all 6392
imp 6393 89
* 132 6369
+ 6395 17
* 4310 6396
s 6397
= 4342 6398
imp 6399 89
all 6400
imp 6401 89
imp 6367 6402
all 6403
* 17 4167
+ 6405 1
spec 6392 6406 1151
* 1045 1
= 6408 5
imp 6409 89
all 6410
imp 6411 89
s 4420
* 4003 6413
* 117 6413
+ 6415 5
* 3347 6416
s 6417
= 1 6398
* 4310 1
s 6420
* 132 6421
+ 6422 1
* 4310 6423
s 6424
* 4312 6421
= 6425 6426
* 3651 1
s 6428
* 5 6429
+ 6430 1
* 3651 6431
s 6432
* 3651 5
s 6434
* 6435 6429
= 6433 6436
all 6437
spec 849 3347 1151
spec 6438 117 6439
spec 6427 5 6440
refl 6418
law 6442
subst 6419 6418 6414 6441 6443
= 1 132
imp 6445 89
* 4312 6369
= 4342 6447
imp 6448 89
all 6449
imp 6450 89
* 3651 252
s 6452
= 6408 6453
imp 6454 89
all 6455
imp 6456 89
* 6453 5
= 6408 6458
imp 6459 89
all 6460
imp 6461 89
imp 6457 6462
= 4262 17
imp 6464 89
all 6465
imp 6466 89
= 4262 69
imp 6468 89
all 6469
imp 6470 89
imp 6467 6471
all 6472
* 198 468
s 6474
spec 657 6475 1151
spec 6473 4003 6476
spec 6463 6413 6477
= 7 252
imp 6479 89
all 6480
imp 6481 89
= 6383 6453
imp 6483 89
all 6484
imp 6485 89
imp 4339 6486
spec 6487 1 1151
spec 215 1 1151
spec 214 132 6489
spec 756 1 1151
spec 755 132 6491
mp 6367 6492 1151
mp 2724 6490 6493
mp 6446 6494 1151
mp 6482 6488 6495
mp 4346 6478 6496
mp 6451 1151 6497
intro 6498
* 3651 117
s 6500
* 6453 6501
= 6383 6502
imp 6503 89
all 6504
imp 6505 89
= 1 5
refl 1
law 6508
subst 6507 1 132 1151 6509
* 469 659
s 6511
* 6512 1
= 6513 5
imp 6514 89
all 6515
imp 6516 89
* 6413 4003
= 1 6447
* 4312 1
* 1 4312
= 6520 6521
spec 66 4003 1151
spec 6522 6413 6523
refl 6414
law 6525
subst 6519 6414 6518 6524 6526
* 2546 1
= 6528 6369
imp 6529 89
all 6530
imp 6531 89
= 6513 6501
imp 6533 89
all 6534
imp 6535 89
* 6501 5
= 6513 6537
imp 6538 89
all 6539
imp 6540 89
imp 6536 6541
* 1256 1050
s 6543
* 6544 1
= 6545 17
imp 6546 89
all 6547
imp 6548 89
= 6545 69
imp 6550 89
all 6551
imp 6552 89
imp 6549 6553
all 6554
spec 657 2517 1151
spec 6555 6413 6556
spec 6542 4003 6557
* 2517 17
= 6559 6413
spec 6530 17 1151
mp 6560 6561 1151
intro 6562
mp 6532 6558 6563
subst 6517 6518 6414 6527 6564
subst 6506 132 1 6510 6565
mp 6451 1151 6566
intro 6567
mp 6446 6499 6568
intro 6569
dne 6570
subst 6412 6414 6418 6444 6571
intro 6572
gen 6573
mp 6404 6407 6574
intro 6575
mp 6394 1151 6576
intro 6577
gen 6578
mp 6291 1151 6579
intro 6580
dne 6581
mp 6378 1151 6582
intro 6583
gen 6584
mp 6294 6363 6585
intro 6586
dne 6587
mp 6287 1151 6588
intro 6589
gen 6590
mp 6205 6272 6591
intro 6592
dne 6593
intro 6594
intro 6595
gen 6596
mp 6220 6268 6597
mp 6208 6212 6598
intro 6599
intro 6600
gen 6601
gen 6602
mp 879 6201 6603
intro 6604
s 153
* 17 6606
+ 6607 5
* 117 6608
s 6609
= 6610 1
* 17 17
* 5 6612
* 1 6613
* 1 17
+ 6615 5270
+ 6614 6616
+ 51 6617
s 791
* 6619 6606
= 1 6620
= 6620 1
+ 51 5270
+ 51 6615
* 6623 6624
+ 51 5248
+ 51 5246
* 6626 6627
= 6628 1
+ 6614 5270
+ 6624 6630
* 5 5251
+ 6632 5248
+ 6627 6633
= 6634 1
+ 6615 6630
+ 51 6636
+ 5246 6633
+ 51 6638
= 6639 227
+ 6632 1
+ 5246 6641
+ 5246 1
+ 6632 6643
= 6642 6644
+ 5271 8
+ 5271 1
+ 5 6647
= 6646 6648
all 6649
spec 34 6615 1151
spec 6650 6614 6651
spec 6645 5270 6652
refl 6637
law 6654
subst 6640 6636 6617 6653 6655
+ 6627 1
+ 51 6643
= 6657 6658
+ 4771 1
= 6660 6106
all 6661
spec 23 51 1151
spec 6662 6615 6663
spec 6659 6630 6664
subst 6635 6637 6618 6656 6665
* 51 6624
* 5270 6624
+ 6667 6668
* 51 6627
* 5248 6627
+ 6670 6671
= 6672 1
+ 6624 6668
+ 6627 6671
= 6675 6657
= 6671 1
+ 5270 6614
+ 5248 1
+ 1 5248
= 6679 6680
spec 15 5270 1151
spec 6681 6614 6682
* 5270 6615
+ 5568 6684
* 5248 51
* 5248 5246
+ 6686 6687
= 6688 1
+ 5270 6684
+ 5248 6687
= 6691 6679
= 6687 1
* 1 6612
* 5 6694
* 5 5250
* 17 6696
= 6697 1
* 64 6612
spec 5577 6612 5578
* 59 6612
* 69 5250
* 1 5250
= 6702 6703
= 70 6615
spec 66 5 1151
spec 6705 1 6706
refl 6701
law 6708
subst 6704 59 64 6707 6709
= 1 6702
* 153 1
* 117 59
= 6712 6713
all 6714
spec 86 5 1151
spec 6715 1 6716
spec 84 6612 6717
subst 6711 6701 6695 6718 6709
subst 6698 6701 6699 6710 6719
subst 6698 6699 6614 6700 6720
* 17 6615
* 5 6722
* 117 5246
* 17 6724
= 6725 70
= 6724 1
* 6615 17
* 5246 1
* 5 646
= 6729 6730
spec 85 17 5114
spec 6731 17 6732
* 70 17
* 153 117
= 6735 5764
= 646 5764
spec 66 17 1151
spec 6737 1 6738
refl 6734
law 6740
subst 6736 70 6615 6739 6741
= 1 6735
spec 5507 1 5508
spec 6714 17 6744
subst 6743 6734 6722 6745 6741
subst 6727 6734 6728 6742 6746
subst 6727 6728 6694 6733 6747
refl 6723
law 6749
subst 6726 6722 6694 6748 6750
* 17 646
= 5595 6752
spec 6715 17 6716
spec 6753 6615 6754
subst 6693 6723 6695 6751 6755
subst 6693 6695 6614 6721 6756
refl 6690
law 6758
subst 6692 6684 6614 6757 6759
+ 1 6687
= 6688 6761
spec 53 5270 1151
refl 6685
law 6764
subst 6762 5568 5270 6763 6765
subst 6689 6690 6678 6760 6766
* 5248 227
+ 6686 5595
= 6768 6769
* 5273 8
* 5273 5
+ 6772 5501
= 6771 6773
all 6774
spec 74 5270 1151
spec 6775 51 6776
spec 6770 6615 6777
subst 6677 6685 6678 6767 6778
subst 6677 6678 6630 6683 6779
refl 6674
law 6781
subst 6676 6668 6630 6780 6782
+ 1 6671
= 6672 6784
= 6670 1
* 51 51
* 51 6615
+ 6787 6788
* 51 5246
+ 6787 6790
= 6791 1
+ 51 6788
+ 51 6790
= 6794 227
spec 56 6615 1151
refl 6793
law 6797
subst 6795 6788 6615 6796 6798
+ 1 6790
= 6791 6800
spec 56 51 1151
refl 6789
law 6803
subst 6801 6787 51 6802 6804
subst 6792 6793 6624 6799 6805
* 51 227
+ 6787 55
= 6807 6808
spec 6075 51 6076
spec 6809 6615 6810
subst 6786 6789 6624 6806 6811
refl 6669
law 6813
subst 6785 6667 6624 6812 6814
subst 6673 6674 6631 6783 6815
* 6626 1
+ 55 5595
= 6817 6818
spec 4775 5270 4776
spec 6819 6624 6820
subst 6629 6669 6631 6816 6821
subst 6629 6631 6618 6666 6822
* 6623 840
* 6626 6606
= 6825 6817
= 6606 1
+ 6615 51
+ 1 5246
= 6643 6829
spec 15 6615 1151
spec 6830 51 6831
s 6615
+ 5246 51
= 1 6834
= 6834 1
+ 6615 0
s 6837
+ 5246 0
s 6839
= 6840 198
add0 6615
law 6842
refl 6838
law 6844
subst 6841 6837 6615 6843 6845
addS 6615 0
law 6847
subst 6836 6838 6833 6846 6848
refl 6828
law 6850
subst 6835 6828 6833 6849 6851
= 6606 198
refl 840
law 6854
subst 6853 70 6615 6739 6855
subst 6827 6833 6828 6852 6856
subst 6827 6828 6624 6832 6857
refl 6824
law 6859
subst 6826 840 6624 6858 6860
* 1 6606
= 6620 6862
= 6619 1
+ 5270 51
spec 6681 51 6682
s 5270
+ 5248 51
= 1 6868
= 6868 1
+ 5270 0
s 6871
+ 5248 0
s 6873
= 6874 198
add0 5270
law 6876
refl 6872
law 6878
subst 6875 6871 5270 6877 6879
addS 5270 0
law 6881
subst 6870 6872 6867 6880 6882
refl 6865
law 6884
subst 6869 6865 6867 6883 6885
= 6619 198
spec 6737 5 6738
refl 845
law 6889
subst 6887 69 5270 6888 6890
subst 6864 6867 6865 6886 6891
subst 6864 6865 6623 6866 6892
refl 846
law 6894
subst 6863 845 6623 6893 6895
subst 6622 6824 6625 6861 6896
subst 6622 6625 6618 6823 6897
subst 6621 846 6618 6898 6895
+ 6617 51
+ 5246 5248
+ 6632 6901
+ 6902 51
= 6903 1
+ 51 6616
+ 6614 6905
+ 6632 227
+ 51 6641
= 6907 6908
* 17 5276
+ 6910 8
+ 6910 1
+ 5 6912
= 6911 6913
all 6914
spec 34 6614 1151
spec 6915 51 6916
spec 6909 6616 6917
+ 6616 51
+ 6614 6919
+ 6901 51
+ 6632 6921
= 6922 6641
= 6921 1
+ 6615 6623
+ 5246 227
= 6926 6658
spec 6650 51 6651
spec 6927 5270 6928
+ 6615 6865
+ 5246 6868
= 6931 6643
refl 6930
law 6933
subst 6932 6865 6623 6866 6934
+ 6901 1
+ 5246 6679
= 6936 6937
+ 5271 5
+ 6939 1
= 6940 6646
all 6941
spec 23 6615 1151
spec 6942 5270 6943
spec 6938 51 6944
subst 6924 6930 6925 6935 6945
subst 6924 6925 6905 6929 6946
refl 6920
law 6948
subst 6923 6919 6905 6947 6949
+ 6902 1
+ 6632 6936
= 6951 6952
+ 6910 5
+ 6954 1
= 6955 6911
all 6956
spec 23 6614 1151
spec 6957 6616 6958
spec 6953 51 6959
subst 6904 6920 6906 6950 6960
subst 6904 6906 6618 6918 6961
s 6617
= 1 6903
+ 6617 0
s 6965
+ 6902 0
s 6967
= 6968 198
add0 6617
law 6970
refl 6966
law 6972
subst 6969 6965 6617 6971 6973
addS 6617 0
law 6975
subst 6904 6966 6963 6974 6976
refl 6900
law 6978
subst 6964 6900 6963 6977 6979
= 6610 198
= 6609 1
* 1 5270
+ 6983 5
+ 1 6984
* 17 6985
* 5 5248
+ 6987 17
+ 5 6988
* 117 6989
= 6990 1
* 17 6984
+ 70 6992
* 117 6988
+ 153 6994
= 6995 1
+ 6615 6992
+ 5246 6994
= 6998 6643
= 6994 1
* 17 6983
+ 7001 69
* 117 6987
+ 7003 791
= 7004 1
+ 6614 69
+ 6632 791
= 7007 6641
refl 7006
law 7009
subst 7008 69 5270 6888 7010
+ 1 791
= 7004 7012
= 7003 1
* 17 5270
* 1 7015
* 5 5964
= 7017 59
= 5964 1
* 5270 17
spec 6753 17 6754
* 69 17
= 5970 5764
refl 7022
law 7024
subst 7023 69 5270 6888 7025
= 1 5970
* 791 1
* 117 70
= 7028 7029
spec 5507 5 5508
spec 7030 17 7031
subst 7027 7022 7015 7032 7025
subst 7019 7022 7020 7026 7033
subst 7019 7020 6613 7021 7034
refl 7016
law 7036
subst 7018 7015 6613 7035 7037
* 6615 5270
spec 6731 5270 6732
* 70 5270
* 153 5248
= 7042 5249
refl 7041
law 7044
subst 7043 70 6615 6739 7045
= 1 7042
spec 6714 5270 6744
subst 7047 7041 7001 7048 7045
subst 7014 7041 7039 7046 7049
subst 7014 7039 7016 7040 7050
subst 7014 7016 6614 7038 7051
refl 7002
law 7053
subst 7013 7001 6614 7052 7054
subst 7005 7006 6630 7011 7055
+ 6987 1
* 117 7057
+ 7003 646
= 7058 7059
spec 5474 6983 5475
spec 7060 5 7061
subst 7000 7002 6630 7056 7062
refl 6997
law 7064
subst 6999 6992 6630 7063 7065
+ 1 6994
= 6995 7067
refl 6993
law 7069
subst 7068 70 6615 6739 7070
subst 6996 6997 6636 7066 7071
spec 5474 1 5475
spec 4619 6984 7073
subst 6991 6993 6636 7072 7074
subst 6991 6636 6617 6653 7075
= 6609 646
= 6608 1
+ 6984 1
+ 6988 5
= 7080 1
+ 6983 13
+ 6987 8
+ 5 7057
= 7083 7084
* 17 5273
+ 7086 8
+ 7086 1
+ 5 7088
= 7087 7089
all 7090
spec 34 6983 1151
spec 7091 1 7092
spec 7085 5 7093
+ 6983 8
+ 6987 18
= 7096 7057
refl 7095
law 7098
subst 7097 8 13 4821 7099
+ 6988 1
+ 6987 25
= 7101 7102
+ 7086 5
+ 7104 1
= 7105 7087
all 7106
spec 23 6983 1151
spec 7107 5 7108
spec 7103 1 7109
subst 7081 7095 7082 7100 7110
subst 7081 7082 6985 7094 7111
= 6608 13
= 6607 1
* 5 6624
* 17 6627
= 7116 1
+ 5 6983
spec 3908 6983 3909
* 5 6615
+ 4603 7120
* 17 5246
+ 4606 7122
= 7123 1
+ 5 7120
+ 17 7122
= 7126 25
= 7122 1
* 64 17
spec 5577 17 5578
* 59 17
* 69 117
= 7132 5764
refl 7131
law 7134
subst 7133 59 64 6707 7135
= 1 7132
spec 84 17 6717
subst 7137 7131 7120 7138 7135
subst 7128 7131 7129 7136 7139
subst 7128 7129 6983 7130 7140
refl 7125
law 7142
subst 7127 7120 6983 7141 7143
+ 1 7122
= 7123 7145
refl 7121
law 7147
subst 7146 4603 5 4629 7148
subst 7124 7125 7118 7144 7149
spec 4636 6615 4637
subst 7117 7121 7118 7150 7151
subst 7117 7118 6984 7119 7152
= 6607 70
refl 841
law 7155
subst 7154 840 6624 6858 7156
subst 7114 7115 6984 7153 7157
refl 842
law 7159
subst 7113 841 6984 7158 7160
subst 7078 7079 6985 7112 7161
refl 843
law 7163
subst 7077 842 6985 7162 7164
subst 6982 6986 6617 7076 7165
refl 844
law 7167
subst 6981 843 6617 7166 7168
subst 6611 6963 6900 6980 7169
subst 6611 6900 6618 6962 7170
subst 6611 6618 846 6899 7171
gen 7172
gen 7173
gen 7174
mp 850 6605 7175
intro 7176
* 1845 5
* 2517 1
s 7179
= 7178 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
= 58 252
imp 7188 89
all 7189
spec 3344 198 1151
spec 443 1 1151
mp 443 7191 7192
= 118 132
imp 7194 89
all 7195
imp 7196 89
imp 982 191
imp 3196 7198
spec 6253 17 6254
spec 7199 117 7200
+ 198 5
= 7202 17
spec 859 5 1151
+ 6 17
= 7205 1
+ 51 13
+ 173 5
= 1 7208
= 7208 1
+ 51 17
+ 7211 5
= 7212 1
+ 51 18
= 7214 227
refl 6106
law 7216
subst 7215 8 13 4821 7217
+ 7211 1
+ 51 25
= 7219 7220
spec 6662 5 6663
spec 7221 1 7222
subst 7213 6106 7207 7218 7223
= 7208 13
= 173 1
+ 5 51
spec 3908 51 3909
+ 17 51
= 1 7229
= 7229 1
+ 5 0
s 7232
+ 17 0
s 7234
= 7235 198
add0 5
law 7237
refl 7233
law 7239
subst 7236 7232 5 7238 7240
addS 5 0
law 7242
subst 7231 7233 6 7241 7243
refl 7227
law 7245
subst 7230 7227 6 7244 7246
subst 7226 7227 4771 7228 7247
refl 7
law 7249
subst 7225 6 4771 7248 7250
subst 7210 6660 7207 7224 7251
subst 7209 7 7207 7252 7250
+ 227 5
spec 6662 1 6663
spec 6661 5 7255
= 7205 42
= 6 1
+ 1 51
spec 15 1 1151
spec 14 51 7260
= 1 7227
= 7227 1
+ 1 0
s 7264
= 7233 198
add0 1
law 7267
refl 7265
law 7269
subst 7266 7264 1 7268 7270
addS 1 0
law 7272
subst 7263 7265 198 7271 7273
refl 7259
law 7275
subst 7262 7259 198 7274 7276
subst 7258 7259 227 7261 7277
refl 7202
law 7279
subst 7257 198 227 7278 7280
subst 7206 7254 7207 7256 7281
subst 7206 7207 7 7253 7282
subst 7206 7 17 1151 7283
mp 7203 7204 7284
intro 7285
mp 861 7201 7286
mp 7197 7287 1151
mp 3930 7193 7288
* 3498 5
s 6528
= 7290 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
* 1845 1
* 1844 1844
* 1844 7300
s 7301
= 7299 7302
imp 7303 89
all 7304
= 227 1844
imp 7306 89
all 7307
imp 7308 89
spec 789 818 1151
= 227 258
imp 7311 89
all 7312
imp 7313 89
imp 554 7314
imp 4113 7315
spec 561 173 1151
spec 7316 252 7317
mp 4109 7318 4144
mp 3391 7319 1151
mp 7309 7310 7320
* 253 659
s 7322
* 7323 5
s 6513
= 7324 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
* 221 17
* 221 3497
* 7333 7334
+ 7335 5
* 3498 7336
= 7337 7291
imp 7338 89
all 7339
imp 7340 89
* 273 1844
* 1859 7342
+ 7343 1
spec 7330 7344 1151
* 1845 7344
* 2517 7343
s 7347
= 7346 7348
spec 7339 7343 1151
= 7337 1
* 1845 7343
+ 7352 7299
* 3498 7335
+ 7354 7290
= 7355 1
+ 7352 7302
* 3497 3497
* 3497 7358
s 7359
+ 7354 7360
= 7361 1
* 935 7343
s 7363
+ 7352 7364
* 2430 7335
s 7366
+ 7354 7367
= 7368 1
+ 1845 935
* 7370 7343
s 7371
+ 3498 2430
* 7373 7335
s 7374
* 1 7335
s 7376
= 7375 7377
= 1 2546
= 2546 1
+ 273 173
* 7381 468
s 7382
+ 221 273
* 7384 505
s 7385
= 7386 1
+ 1844 935
s 7388
= 1 7373
+ 3498 1
+ 3497 1
s 7392
= 7391 7393
spec 11 1844 1151
spec 7394 935 7395
refl 7370
law 7397
subst 7390 7370 7389 7396 7398
= 7386 198
* 7384 1
+ 261 278
= 7401 7402
+ 253 5
* 7404 1
* 253 1
+ 7406 59
= 7405 7407
all 7408
spec 80 273 1151
spec 7409 173 7410
spec 7403 468 7411
refl 7383
law 7413
subst 7400 7382 7388 7412 7414
subst 7387 7389 7370 7399 7415
* 1 505
s 7417
= 2546 7418
+ 273 17
s 7420
= 1 7384
addS 273 17
law 7423
refl 7381
law 7425
subst 7422 7381 7421 7424 7426
= 253 198
+ 221 117
= 1 7429
refl 7420
law 7431
subst 7430 7420 132 1151 7432
refl 221
law 7434
subst 7428 132 7420 7433 7435
subst 4783 7421 7381 7427 7436
refl 2517
law 7438
subst 7419 221 7381 7437 7439
subst 7380 7383 7370 7416 7440
subst 7379 2517 7370 7441 7439
refl 7372
law 7443
subst 7378 7370 2517 7442 7444
+ 7352 7363
s 7446
+ 7354 7366
s 7448
= 7449 198
= 1 7374
* 7373 1
* 3498 1
* 2430 1
+ 7453 7454
= 7452 7455
+ 7323 5
* 7457 1
* 7323 1
+ 7459 59
= 7458 7460
all 7461
spec 80 1845 1151
spec 7462 935 7463
spec 7456 7343 7464
refl 7371
law 7466
subst 7451 7371 7446 7465 7467
refl 7447
law 7469
subst 7450 7446 7371 7468 7470
addS 7352 7363
law 7472
subst 7369 7447 7372 7471 7473
subst 7369 7372 7348 7445 7474
+ 7354 198
= 7361 7476
= 1 7366
= 7366 1
* 173 1859
* 468 7342
* 7480 7481
* 505 7334
* 1 7483
= 7484 7359
* 273 7333
= 1 7486
= 7486 1
* 273 389
* 221 1115
= 7490 261
refl 7489
law 7492
subst 7491 389 468 1151 7493
+ 6987 5246
+ 5270 7495
+ 5 7496
= 1 7490
= 7490 1
+ 5 5270
* 5415 7500
* 4752 5253
= 7502 1
+ 7500 7495
+ 5253 1
+ 17 6679
= 7505 7506
spec 4508 5270 4509
spec 7507 7495 7508
* 51 7500
* 117 7500
+ 7510 7511
* 51 5253
* 132 5253
+ 7513 7514
= 7515 1
+ 7500 7511
+ 5253 7514
= 7518 7505
= 7514 1
+ 5246 6987
+ 1 5271
= 6647 7522
spec 15 5246 1151
spec 7523 6987 7524
* 117 5270
+ 153 7526
* 132 5248
+ 151 7528
= 7529 1
+ 5246 7526
+ 5271 7528
= 7532 6647
= 7528 1
* 5 791
* 17 5241
= 7536 70
refl 7535
law 7538
subst 7537 791 5248 5669 7539
* 5246 17
* 5271 1
* 17 5117
= 7542 7543
spec 6715 117 6716
spec 7544 17 7545
* 153 17
* 151 117
= 7548 5764
refl 7547
law 7550
subst 7549 153 5246 6005 7551
= 1 7548
* 151 1
* 132 70
= 7554 7555
spec 5980 5 5981
spec 7556 17 7557
subst 7553 7547 7526 7558 7551
subst 7534 7547 7541 7552 7559
subst 7534 7541 7535 7546 7560
subst 7534 7535 6987 7540 7561
refl 7531
law 7563
subst 7533 7526 6987 7562 7564
+ 1 7528
= 7529 7566
refl 7527
law 7568
subst 7567 153 5246 6005 7569
subst 7530 7531 7521 7565 7570
* 132 25
+ 151 5117
= 7572 7573
* 252 8
+ 5119 4768
= 7575 7576
all 7577
spec 74 117 1151
spec 7578 5 7579
spec 7574 5270 7580
subst 7520 7527 7521 7571 7581
subst 7520 7521 7495 7525 7582
refl 7517
law 7584
subst 7519 7511 7495 7583 7585
+ 1 7514
= 7515 7587
= 7513 1
* 51 5270
+ 370 7590
+ 1186 6051
= 7592 1
+ 5 7590
+ 17 6051
= 7595 25
spec 56 5270 1151
refl 7594
law 7598
subst 7596 7590 5270 7597 7599
+ 1 6051
= 7592 7601
refl 7591
law 7603
subst 7602 370 5 1159 7604
subst 7593 7594 7500 7600 7605
spec 6071 5270 6077
subst 7589 7591 7500 7606 7607
refl 7512
law 7609
subst 7588 7510 7500 7608 7610
subst 7516 7517 7504 7586 7611
spec 6172 7500 6173
subst 7503 7512 7504 7612 7613
subst 7503 7504 7497 7509 7614
* 5415 389
* 4752 1115
= 7617 6170
= 1115 1
* 7211 5
* 5415 17
= 7621 1
+ 370 69
+ 1186 791
= 7624 1
+ 5 69
+ 17 791
= 7627 25
refl 7626
law 7629
subst 7628 69 5270 6888 7630
= 7624 7012
refl 7623
law 7633
subst 7632 370 5 1159 7634
subst 7625 7626 7500 7631 7635
= 6151 6154
spec 4775 17 4776
spec 7637 5 7638
subst 7622 7623 7500 7636 7639
= 1115 6615
= 273 1
spec 3006 51 3007
= 1 5623
= 5623 1
= 5628 198
add0 17
law 7647
refl 7235
law 7649
subst 7646 7234 17 7648 7650
addS 17 0
law 7652
subst 7645 7235 173 7651 7653
refl 7229
law 7655
subst 7644 7229 173 7654 7656
subst 7642 7229 7211 7643 7657
refl 389
law 7659
subst 7641 173 7211 7658 7660
subst 7619 7620 7500 7640 7661
refl 7616
law 7663
subst 7618 389 7500 7662 7664
* 1 1115
= 7490 7666
subst 7667 273 5415 5641 7493
subst 7499 7616 7501 7665 7668
subst 7499 7501 7497 7615 7669
subst 7498 7489 7497 7670 7493
+ 5 5246
* 7211 7672
+ 17 5271
* 5415 7674
= 7675 1
+ 5270 6987
+ 7672 7677
+ 5248 7086
+ 7674 7679
= 7680 1
+ 5246 7677
+ 5 7682
+ 5271 7679
+ 17 7684
= 7685 25
= 7684 1
+ 5270 7521
+ 5271 7086
+ 5248 7689
= 7690 6679
refl 7688
law 7692
subst 7691 7521 7495 7525 7693
+ 5271 6679
+ 5248 6647
= 7695 7696
+ 5386 8
+ 5386 1
+ 5 7699
= 7698 7700
all 7701
spec 34 5246 1151
spec 7702 5270 7703
spec 7697 6987 7704
subst 7687 7688 7496 7694 7705
refl 7683
law 7707
subst 7686 7682 7496 7706 7708
+ 7674 1
+ 17 6647
= 7710 7711
spec 4508 5246 4509
spec 7712 7677 7713
subst 7681 7683 7497 7709 7714
* 51 7672
* 17 7672
+ 7716 7717
* 51 7674
* 117 7674
+ 7719 7720
= 7721 1
+ 7672 7717
+ 7674 7720
= 7724 7710
= 7720 1
+ 69 7122
* 117 5271
+ 791 7728
= 7729 1
+ 5270 7122
+ 5248 7728
= 7732 6679
= 7728 1
* 5270 117
spec 6753 117 6754
* 791 132
= 7737 5109
refl 7132
law 7739
subst 7738 69 5270 6888 7740
= 1 7737
spec 7030 117 7031
subst 7742 7132 7122 7743 7740
subst 7734 7132 7735 7741 7744
subst 7734 7735 6987 7736 7745
refl 7731
law 7747
subst 7733 7122 6987 7746 7748
+ 1 7728
= 7729 7750
refl 7727
law 7752
subst 7751 69 5270 6888 7753
subst 7730 7731 7677 7749 7754
* 117 25
+ 791 646
= 7756 7757
spec 5474 5 5475
spec 7758 5246 7759
subst 7726 7727 7677 7755 7760
refl 7723
law 7762
subst 7725 7717 7677 7761 7763
+ 1 7720
= 7721 7765
= 7719 1
+ 370 6790
* 51 5271
+ 1186 7769
= 7770 1
+ 5 6790
+ 17 7769
= 7773 25
spec 56 5246 1151
refl 7772
law 7776
subst 7774 6790 5246 7775 7777
+ 1 7769
= 7770 7779
refl 7768
law 7781
subst 7780 370 5 1159 7782
subst 7771 7772 7672 7778 7783
spec 6071 5246 6077
subst 7767 7768 7672 7784 7785
refl 7718
law 7787
subst 7766 7716 7672 7786 7788
subst 7722 7723 7678 7764 7789
spec 7637 7672 7638
subst 7676 7718 7678 7790 7791
subst 7676 7678 7497 7715 7792
* 7211 1859
* 5415 7333
= 7795 6151
= 7333 1
* 5415 5
* 4752 17
= 7799 1
+ 370 153
+ 1186 151
= 7802 1
+ 5 153
+ 17 151
= 7805 25
refl 7804
law 7807
subst 7806 153 5246 6005 7808
+ 1 151
= 7802 7810
refl 7801
law 7812
subst 7811 370 5 1159 7813
subst 7803 7804 7672 7809 7814
spec 6172 5 6173
subst 7800 7801 7672 7815 7816
= 7333 6615
refl 1859
law 7819
subst 7818 273 5415 5641 7820
subst 7797 7798 7672 7817 7821
refl 7794
law 7823
subst 7796 1859 7672 7822 7824
* 1 7333
= 7486 7826
refl 7480
law 7828
subst 7827 173 7211 7658 7829
subst 7488 7794 7673 7825 7830
subst 7488 7673 7497 7793 7831
subst 7488 7497 7489 7671 7832
subst 7488 7489 1844 7494 7833
subst 7487 7480 1844 7834 7829
* 3497 1
= 7836 7359
= 1 7483
= 7483 1
* 468 273
* 7840 1844
* 505 221
* 7842 3497
* 1 3497
= 7843 7844
* 505 1
= 7846 7417
spec 66 468 1151
spec 7847 273 7848
refl 7841
law 7850
subst 7845 7840 1844 7849 7851
= 1 7843
* 7842 1
* 505 261
= 7854 7855
* 659 5
* 7857 1
* 659 59
= 7858 7859
all 7860
spec 86 468 1151
spec 7861 273 7862
spec 7856 1844 7863
subst 7853 7841 7481 7864 7851
subst 7839 7841 7300 7852 7865
refl 7481
law 7867
subst 7838 7481 7300 7866 7868
refl 7301
law 7870
subst 7837 7300 7481 7869 7871
subst 7485 1844 7480 7835 7872
* 7333 1
* 2430 7874
* 7486 7846
= 7875 7876
* 2476 59
* 659 1
* 258 7879
= 7878 7880
all 7881
* 253 17
* 7883 59
* 513 70
= 7884 7885
all 7886
all 7887
spec 797 173 1151
spec 7888 468 7889
spec 7882 1859 7890
spec 7877 7342 7891
subst 7479 7482 7301 7873 7892
refl 7363
law 7894
subst 7478 7363 7301 7893 7895
refl 7357
law 7897
subst 7477 7301 7363 7896 7898
subst 7362 7365 7348 7475 7899
+ 7354 1
= 7355 7901
refl 7353
law 7903
subst 7902 7299 7302 1151 7904
subst 7356 7357 7348 7900 7905
+ 7335 1
* 3498 7907
+ 7354 7453
= 7908 7909
* 7323 8
+ 7324 7459
= 7911 7912
all 7913
spec 74 1845 1151
spec 7914 7343 7915
spec 7910 1 7916
subst 7351 7353 7348 7906 7917
mp 7349 7350 7918
intro 7919
mp 7341 7345 7920
intro 7921
mp 7332 1151 7922
intro 7923
gen 7924
mp 7305 7321 7925
intro 7926
dne 7927
mp 7298 1151 7928
intro 7929
gen 7930
mp 7190 7289 7931
intro 7932
dne 7933
mp 7187 1151 7934
intro 7935
gen 7936
mp 247 1151 7937
intro 7938
dne 7939
intro 7940
intro 7941
intro 7942
intro 7943
gen 7944
gen 7945
gen 7946
gen 7947
mp 839 7177 7948
intro 7949
* 5241 69
= 7951 1
* 117 83
* 117 69
* 132 7954
= 7955 1
* 117 5576
* 151 153
= 1 7958
spec 7556 70 7557
refl 793
law 7961
subst 7959 793 7957 7960 7962
= 7955 5117
= 7954 1
* 17 153
= 1 7966
= 7966 1
= 7966 70
refl 5576
law 7970
subst 7969 70 6615 6739 7971
subst 7968 7120 6983 7141 7972
subst 7967 5576 6983 7973 7971
* 17 64
= 7526 1
* 1 69
= 7535 59
refl 7977
law 7979
subst 7978 69 5270 6888 7980
* 6615 5
spec 6731 5 6732
* 70 5
= 7547 6615
refl 7984
law 7986
subst 7985 70 6615 6739 7987
= 1 7547
spec 6714 5 6744
subst 7989 7984 7975 7990 7987
subst 7976 7984 7982 7988 7991
subst 7976 7982 7977 7983 7992
subst 7976 7977 6983 7981 7993
= 7954 646
refl 83
law 7996
subst 7995 59 64 6707 7997
subst 7965 7975 6983 7994 7998
subst 7965 6983 5576 7974 7999
refl 7953
law 8001
subst 7964 83 5576 8000 8002
subst 7956 7957 793 7963 8003
spec 5979 59 5982
subst 7952 7953 793 8004 8005
gen 8006
gen 8007
gen 8008
gen 8009
mp 798 7950 8010
intro 8011
spec 780 1 1151
mp 554 8013 1151
* 17 6612
s 8015
= 540 8016
imp 8017 89
all 8018
imp 8019 89
s 59
* 6 8021
= 8022 784
spec 8018 8021 1151
s 64
* 198 8025
* 1 1
* 1 8027
s 8028
= 8026 8029
subst 2115 5 198 1151 2117
* 6 5
s 8032
* 2099 8033
= 8034 1
+ 8027 8028
+ 8027 8036
+ 8027 8037
+ 1 8038
+ 1 8039
+ 1 8040
+ 51 8041
+ 51 8042
* 198 198
* 198 8044
s 8045
* 6 6
* 6 8047
s 8048
= 1 8049
= 8049 1
+ 8042 51
+ 782 783
+ 782 8053
+ 782 8054
+ 5 8055
+ 5 8056
+ 5 8057
+ 51 8058
+ 8059 51
= 8060 1
+ 8041 51
+ 51 8062
+ 8058 51
+ 51 8064
= 8065 227
= 8064 1
+ 51 8040
+ 1 8068
spec 6107 8040 6109
+ 8040 51
+ 1 8071
+ 8057 51
+ 5 8073
= 8074 8
= 8073 1
+ 51 8039
+ 1 8077
spec 6107 8039 6109
+ 8039 51
+ 1 8080
+ 8056 51
+ 5 8082
= 8083 8
= 8082 1
+ 51 8038
+ 1 8086
spec 6107 8038 6109
+ 8038 51
+ 1 8089
+ 8055 51
+ 5 8091
= 8092 8
= 8091 1
+ 51 8037
+ 8027 8095
+ 782 227
+ 782 1
+ 51 8098
= 8097 8099
+ 6612 8
+ 6612 1
+ 5 8102
= 8101 8103
all 8104
spec 34 8027 1151
spec 8105 51 8106
spec 8100 8037 8107
+ 8037 51
+ 8027 8109
+ 8054 51
+ 782 8111
= 8112 8098
= 8111 1
+ 51 8036
+ 8027 8115
spec 8100 8036 8107
+ 8036 51
+ 8027 8118
+ 8053 51
+ 782 8120
= 8121 8098
= 8120 1
+ 51 8028
+ 8027 8124
spec 8100 8028 8107
+ 8028 51
+ 8027 8127
+ 783 51
+ 782 8129
= 8130 8098
+ 783 1
+ 1 783
= 8132 8133
spec 15 8028 1151
spec 8134 51 8135
refl 8128
law 8137
subst 8131 8127 8124 8136 8138
+ 8053 1
+ 782 8132
= 8140 8141
+ 6612 5
+ 8143 1
= 8144 8101
all 8145
spec 23 8027 1151
spec 8146 8028 8147
spec 8142 51 8148
subst 8123 8128 8125 8139 8149
subst 8123 8125 8115 8126 8150
refl 8119
law 8152
subst 8122 8118 8115 8151 8153
+ 8054 1
+ 782 8140
= 8155 8156
spec 8146 8036 8147
spec 8157 51 8158
subst 8114 8119 8116 8154 8159
subst 8114 8116 8095 8117 8160
refl 8110
law 8162
subst 8113 8109 8095 8161 8163
+ 8055 1
+ 782 8155
= 8165 8166
spec 8146 8037 8147
spec 8167 51 8168
subst 8094 8110 8096 8164 8169
subst 8094 8096 8086 8108 8170
refl 8090
law 8172
subst 8093 8089 8086 8171 8173
+ 8056 1
+ 5 8165
= 8175 8176
spec 22 8038 4551
spec 8177 51 8178
subst 8085 8090 8087 8174 8179
subst 8085 8087 8077 8088 8180
refl 8081
law 8182
subst 8084 8080 8077 8181 8183
+ 8057 1
+ 5 8175
= 8185 8186
spec 22 8039 4551
spec 8187 51 8188
subst 8076 8081 8078 8184 8189
subst 8076 8078 8068 8079 8190
refl 8072
law 8192
subst 8075 8071 8068 8191 8193
+ 8058 1
+ 5 8185
= 8195 8196
spec 22 8040 4551
spec 8197 51 8198
subst 8067 8072 8069 8194 8199
subst 8067 8069 8042 8070 8200
refl 8063
law 8202
subst 8066 8062 8042 8201 8203
+ 8059 1
+ 51 8195
= 8205 8206
spec 6662 8041 6663
spec 8207 51 8208
subst 8061 8063 8043 8204 8209
s 8042
= 1 8060
+ 8042 0
s 8213
+ 8059 0
s 8215
= 8216 198
add0 8042
law 8218
refl 8214
law 8220
subst 8217 8213 8042 8219 8221
addS 8042 0
law 8223
subst 8061 8214 8211 8222 8224
refl 8052
law 8226
subst 8212 8052 8211 8225 8227
= 8049 198
= 8048 1
+ 1 8027
+ 1 8231
+ 51 8232
* 227 8233
+ 5 782
+ 5 8235
+ 51 8236
* 4771 8237
= 8238 1
+ 1 8037
+ 8233 8240
+ 5 8054
+ 8237 8242
= 8243 1
+ 8232 8240
+ 51 8245
+ 8236 8242
+ 51 8247
= 8248 227
= 8247 1
+ 8231 8240
+ 1 8251
+ 8235 8242
+ 5 8253
= 8254 8
= 8253 1
+ 8027 8240
+ 1 8257
+ 782 8242
+ 5 8259
= 8260 8
+ 782 8
+ 5 8098
= 8262 8263
spec 8105 1 8106
spec 8264 8037 8265
refl 8258
law 8267
subst 8261 8257 8039 8266 8268
+ 8235 1
= 8270 8263
spec 22 8027 4551
spec 8271 8240 8272
subst 8256 8258 8040 8269 8273
refl 8252
law 8275
subst 8255 8251 8040 8274 8276
+ 8236 1
+ 5 8270
= 8278 8279
spec 22 8231 4551
spec 8280 8240 8281
subst 8250 8252 8041 8277 8282
refl 8246
law 8284
subst 8249 8245 8041 8283 8285
+ 8237 1
+ 51 8278
= 8287 8288
spec 6662 8232 6663
spec 8289 8240 8290
subst 8244 8246 8042 8286 8291
* 51 8233
* 1 8233
+ 8293 8294
* 51 8237
* 5 8237
+ 8296 8297
= 8298 1
+ 8233 8294
+ 8237 8297
= 8301 8287
= 8297 1
* 1 8232
+ 52 8304
* 5 8236
+ 4603 8306
= 8307 1
+ 1 8304
+ 5 8306
= 8310 8
= 8306 1
* 1 8231
+ 8027 8313
* 5 8235
+ 782 8315
= 8316 8098
* 5 8
+ 782 59
= 8318 8319
spec 73 1 4657
spec 8320 8027 8321
refl 8314
law 8323
subst 8317 8313 8036 8322 8324
spec 8320 8231 8321
subst 8312 8314 8037 8325 8326
refl 8309
law 8328
subst 8311 8304 8037 8327 8329
+ 1 8306
= 8307 8331
refl 8305
law 8333
subst 8332 52 1 4665 8334
subst 8308 8309 8240 8330 8335
spec 4672 8232 4673
subst 8303 8305 8240 8336 8337
refl 8300
law 8339
subst 8302 8294 8240 8338 8340
+ 1 8297
= 8298 8342
= 8296 1
* 51 8232
+ 6787 8345
* 51 8236
+ 6787 8347
= 8348 1
+ 51 8345
+ 51 8347
= 8351 227
= 8347 1
* 51 8231
+ 55 8354
* 51 8235
+ 370 8356
= 8357 1
+ 1 8354
+ 5 8356
= 8360 8
= 8356 1
* 51 8027
+ 55 8363
* 51 782
+ 370 8365
= 8366 1
+ 1 8363
+ 5 8365
= 8369 8
spec 56 8027 1151
refl 8368
law 8372
subst 8370 8363 8027 8371 8373
+ 1 8365
= 8366 8375
refl 8364
law 8377
subst 8376 55 1 5176 8378
subst 8367 8368 8231 8374 8379
spec 6075 1 6076
spec 6074 8027 8381
subst 8362 8364 8231 8380 8382
refl 8359
law 8384
subst 8361 8354 8231 8383 8385
+ 1 8356
= 8357 8387
refl 8355
law 8389
subst 8388 55 1 5176 8390
subst 8358 8359 8232 8386 8391
spec 6074 8231 8381
subst 8353 8355 8232 8392 8393
refl 8350
law 8395
subst 8352 8345 8232 8394 8396
+ 1 8347
= 8348 8398
refl 8346
law 8400
subst 8399 6787 51 6802 8401
subst 8349 8350 8233 8397 8402
spec 6809 8232 6810
subst 8344 8346 8233 8403 8404
refl 8295
law 8406
subst 8343 8293 8233 8405 8407
subst 8299 8300 8241 8341 8408
spec 4775 1 4776
spec 4774 8233 8410
subst 8239 8295 8241 8409 8411
subst 8239 8241 8042 8292 8412
* 227 8044
* 4771 8047
= 8415 4772
= 8047 1
* 227 227
* 4771 4771
= 8419 1
+ 227 8231
spec 6661 8231 7255
* 1 227
+ 6807 8423
* 51 4771
* 5 4771
+ 8425 8426
= 8427 1
+ 227 8423
+ 4771 8426
= 8430 6660
= 8426 1
+ 52 8027
+ 4603 782
+ 1 782
= 8434 8435
refl 8433
law 8437
subst 8436 52 1 4665 8438
spec 4672 1 4673
subst 8432 8433 8231 8439 8440
refl 8429
law 8442
subst 8431 8423 8231 8441 8443
+ 1 8426
= 8427 8445
= 8425 1
+ 6787 370
= 8448 1
+ 51 55
+ 51 370
= 8451 227
refl 8450
law 8453
subst 8452 55 1 5176 8454
+ 1 370
= 8448 8456
refl 6808
law 8458
subst 8457 6787 51 6802 8459
subst 8449 8450 227 8455 8460
spec 6809 1 6810
subst 8447 6808 227 8461 8462
refl 8424
law 8464
subst 8446 6807 227 8463 8465
subst 8428 8429 8421 8444 8466
spec 4774 227 8410
subst 8420 8424 8421 8467 8468
subst 8420 8421 8233 8422 8469
* 227 198
* 4771 6
= 8472 4772
refl 8471
law 8474
subst 8473 198 227 7278 8475
* 1 6
= 8047 8477
refl 8044
law 8479
subst 8478 198 227 7278 8480
subst 8417 8471 8418 8476 8481
subst 8417 8418 8233 8470 8482
refl 8414
law 8484
subst 8416 8044 8233 8483 8485
* 1 8047
= 8048 8487
refl 8045
law 8489
subst 8488 198 227 7278 8490
subst 8230 8414 8234 8486 8491
subst 8230 8234 8042 8413 8492
refl 8046
law 8494
subst 8229 8045 8042 8493 8495
subst 8051 8211 8052 8228 8496
subst 8051 8052 8043 8210 8497
subst 8050 8046 8043 8498 8495
+ 51 227
+ 51 8231
* 8500 8501
+ 51 4771
+ 51 8235
* 8503 8504
= 8505 1
+ 1 8240
+ 51 8507
+ 8501 8508
+ 5 8242
+ 51 8510
+ 8504 8511
= 8512 1
+ 8231 8508
+ 51 8514
+ 8235 8511
+ 51 8516
= 8517 227
= 8516 1
+ 8027 8508
+ 1 8520
+ 782 8511
+ 5 8522
= 8523 8
= 8522 1
+ 8027 8507
+ 51 8526
+ 782 8510
+ 51 8528
= 8529 227
= 8528 1
spec 8264 8240 8265
subst 8531 8258 8040 8269 8532
refl 8527
law 8534
subst 8530 8526 8040 8533 8535
spec 8100 8507 8107
subst 8525 8527 8068 8536 8537
refl 8521
law 8539
subst 8524 8520 8068 8538 8540
spec 8271 8508 8272
subst 8519 8521 8069 8541 8542
subst 8519 8069 8042 8070 8543
refl 8515
law 8545
subst 8518 8514 8042 8544 8546
+ 8504 1
+ 51 8270
= 8548 8549
spec 6662 8231 6663
spec 8550 8508 8551
subst 8513 8515 8043 8547 8552
* 51 8501
* 227 8501
+ 8554 8555
* 51 8504
* 4771 8504
+ 8557 8558
= 8559 1
+ 8501 8555
+ 8504 8558
= 8562 8548
= 8558 1
+ 1 8036
+ 8501 8565
+ 5 8053
+ 8504 8567
= 8568 1
+ 8231 8565
+ 51 8570
+ 8235 8567
+ 51 8572
= 8573 227
= 8572 1
+ 8027 8565
+ 1 8576
+ 782 8567
+ 5 8578
= 8579 8
spec 8264 8036 8265
refl 8577
law 8582
subst 8580 8576 8240 8581 8583
spec 8271 8565 8272
subst 8575 8577 8507 8584 8585
refl 8571
law 8587
subst 8574 8570 8507 8586 8588
spec 8550 8565 8551
subst 8569 8571 8508 8589 8590
* 1 8501
+ 8554 8592
* 5 8504
+ 8557 8594
= 8595 1
+ 8501 8592
+ 8504 8594
= 8598 8548
= 8594 1
+ 52 8313
+ 4603 8315
= 8602 1
+ 1 8313
+ 5 8315
= 8605 8
refl 8604
law 8607
subst 8606 8313 8036 8322 8608
+ 1 8315
= 8602 8610
refl 8601
law 8612
subst 8611 52 1 4665 8613
subst 8603 8604 8565 8609 8614
spec 4672 8231 4673
subst 8600 8601 8565 8615 8616
refl 8597
law 8618
subst 8599 8592 8565 8617 8619
+ 1 8594
= 8595 8621
= 8557 1
+ 6787 8354
+ 6787 8356
= 8625 1
+ 51 8354
+ 51 8356
= 8628 227
refl 8627
law 8630
subst 8629 8354 8231 8383 8631
= 8625 8387
refl 8624
law 8634
subst 8633 6787 51 6802 8635
subst 8626 8627 8501 8632 8636
spec 6809 8231 6810
subst 8623 8624 8501 8637 8638
refl 8593
law 8640
subst 8622 8554 8501 8639 8641
subst 8596 8597 8566 8620 8642
spec 4774 8501 8410
subst 8564 8593 8566 8643 8644
subst 8564 8566 8508 8591 8645
refl 8561
law 8647
subst 8563 8555 8508 8646 8648
+ 1 8558
= 8559 8650
refl 8556
law 8652
subst 8651 8554 8501 8639 8653
subst 8560 8561 8509 8649 8654
* 8503 1
+ 55 4772
= 8656 8657
spec 4775 227 4776
spec 8658 8501 8659
subst 8506 8556 8509 8655 8660
subst 8506 8509 8043 8553 8661
* 198 1
s 8663
* 8500 8664
* 8503 8033
= 8666 8656
= 8033 1
+ 8231 51
+ 8235 51
= 8670 1
+ 51 8027
+ 1 8672
spec 6107 8027 6109
+ 8027 51
+ 1 8675
+ 782 51
+ 5 8677
= 8678 8
= 8098 8435
spec 15 8027 1151
spec 8680 51 8681
refl 8676
law 8683
subst 8679 8675 8672 8682 8684
spec 8271 51 8272
subst 8671 8676 8673 8685 8686
subst 8671 8673 8501 8674 8687
s 8231
= 1 8670
+ 8231 0
s 8691
+ 8235 0
s 8693
= 8694 198
add0 8231
law 8696
refl 8692
law 8698
subst 8695 8691 8231 8697 8699
addS 8231 0
law 8701
subst 8671 8692 8689 8700 8702
refl 8669
law 8704
subst 8690 8669 8689 8703 8705
= 8033 198
= 8032 1
* 227 1
* 4771 5
= 8710 1
+ 55 8027
+ 370 782
= 8713 8435
refl 8712
law 8715
subst 8714 55 1 5176 8716
spec 4774 1 8410
subst 8711 8712 8231 8717 8718
= 8032 64
refl 8663
law 8721
subst 8720 198 227 7278 8722
subst 8708 8709 8231 8719 8723
refl 8664
law 8725
subst 8707 8663 8231 8724 8726
subst 8668 8689 8669 8706 8727
subst 8668 8669 8501 8688 8728
refl 8665
law 8730
subst 8667 8664 8501 8729 8731
* 1 8033
= 8034 8733
s 198
= 2099 1
+ 227 51
+ 4771 51
= 8738 1
+ 51 7259
+ 51 7227
= 8741 227
refl 8740
law 8743
subst 8742 7259 227 7261 8744
spec 6661 51 7255
subst 8739 8740 8500 8745 8746
s 227
= 1 8738
+ 227 0
s 8750
+ 4771 0
s 8752
= 8753 198
add0 227
law 8755
refl 8751
law 8757
subst 8754 8750 227 8756 8758
addS 227 0
law 8760
subst 8739 8751 8748 8759 8761
refl 8737
law 8763
subst 8749 8737 8748 8762 8764
= 2099 198
refl 8735
law 8767
subst 8766 198 227 7278 8768
subst 8736 8748 8737 8765 8769
subst 8736 8737 8500 8747 8770
* 8735 8664
refl 8772
law 8773
subst 8734 8735 8500 8771 8774
subst 8035 8665 8502 8732 8775
subst 8035 8502 8043 8662 8776
subst 8035 8043 8046 8499 8777
subst 8030 198 5 8031 8778
mp 8023 8024 8779
intro 8780
mp 8020 1151 8781
intro 8782
gen 8783
mp 201 8014 8784
intro 8785
dne 8786
intro 8787
gen 8788
mp 790 8012 8789
intro 8790
spec 203 1 1151
= 0 1
imp 8793 89
imp 554 8794
spec 194 0 1151
spec 8795 1 8796
mp 554 8797 1151
subst 6507 1 0 1151 6509
mp 8793 8798 8799
intro 8800
mp 197 8792 8801
intro 8802
gen 8803
mp 781 8791 8804
intro 8805
= 8 273
imp 8807 89
all 8808
imp 8809 89
imp 8810 765
imp 554 8811
all 8812
imp 8813 769
imp 8814 89
imp 8815 89
imp 554 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 777 8821
all 8822
= 8 0
imp 8824 89
all 8825
imp 8826 89
imp 8827 765
imp 554 8828
all 8829
imp 8830 205
imp 8831 89
imp 8832 89
imp 554 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
ind 777
= 59 173
imp 8840 89
all 8841
imp 8842 89
imp 8827 8843
imp 554 8844
all 8845
imp 107 89
imp 8846 8847
imp 8848 89
imp 8849 89
imp 443 8850
imp 8851 89
spec 8836 198 1151
mp 443 1151 7192
= 227 0
imp 8855 89
all 8856
imp 8857 89
spec 186 0 1151
imp 113 554
imp 231 8860
all 8861
spec 130 51 1151
spec 8862 1 8863
spec 8861 0 8864
mp 554 8865 1151
mp 8827 8866 1151
mp 8858 8859 8867
intro 8868
dne 8869
intro 8870
intro 8871
gen 8872
mp 8846 1151 8873
mp 107 8874 3874
intro 8875
mp 8849 8854 8876
intro 8877
mp 8852 8853 8878
intro 8879
mp 8838 8839 8880
= 8 221
imp 8882 89
all 8883
imp 8884 89
imp 8885 765
imp 554 8886
all 8887
imp 982 89
imp 8888 8889
imp 8890 89
imp 8891 89
imp 554 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
* 5 173
= 227 8898
imp 8899 89
all 8900
imp 8901 89
* 17 273
= 59 8903
imp 8904 89
all 8905
imp 8906 89
imp 8810 8907
imp 554 8908
all 8909
= 118 8898
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8910 8915
imp 8916 89
imp 8917 89
imp 8902 8918
imp 8919 89
spec 8895 8477 1151
= 227 173
imp 8922 89
all 8923
imp 8924 89
spec 561 1 1151
spec 560 6 8926
mp 554 8927 1151
spec 443 5 1151
mp 8925 8928 8929
mp 8902 1151 8930
= 1 173
imp 8932 89
= 70 117
imp 8934 89
all 8935
imp 8936 89
= 70 153
imp 8938 89
all 8939
imp 8940 89
imp 8937 8941
spec 657 1 1151
spec 656 5 8943
spec 8942 173 8944
imp 806 854
imp 554 8946
spec 8947 1 1151
mp 554 8948 1151
spec 755 17 6491
spec 214 173 6489
mp 8810 8951 1151
mp 8933 8952 1151
mp 290 8950 8953
mp 761 8949 8954
mp 765 8945 8955
mp 8907 1151 8956
intro 8957
= 64 8898
spec 8905 5 1151
= 6615 8903
subst 6507 1 173 1151 6509
* 1 273
= 278 8963
spec 66 173 1151
spec 8964 5 8965
subst 8961 173 1 8962 8966
mp 8959 8960 8967
intro 8968
mp 8907 1151 8969
intro 8970
mp 8933 8958 8971
intro 8972
dne 8973
intro 8974
intro 8975
gen 8976
mp 8910 1151 8977
= 8 8898
imp 8979 89
all 8980
imp 8981 89
spec 2998 1 2999
spec 4054 8477 8983
mp 126 8984 1151
spec 604 1 1151
spec 603 6 8986
mp 8925 8987 8929
mp 8982 8985 8988
mp 8914 8978 8989
intro 8990
mp 8917 8931 8991
intro 8992
mp 8920 8921 8993
intro 8994
intro 8995
mp 126 1151 1151
intro 8997
intro 8998
mp 770 1151 8999
intro 9000
dne 9001
mp 126 8996 9002
intro 9003
mp 768 1151 1151
intro 9005
intro 9006
mp 770 1151 9007
intro 9008
dne 9009
mp 768 9004 9010
intro 9011
mp 771 1151 1151
intro 9013
intro 9014
mp 773 1151 9015
intro 9016
dne 9017
mp 771 9012 9018
intro 9019
mp 773 1151 3174
intro 9021
dne 9022
mp 554 9020 9023
intro 9024
mp 774 9025 1151
mp 8897 1151 9026
intro 9027
gen 9028
mp 776 1151 9029
intro 9030
dne 9031
intro 9032
gen 9033
mp 8823 8881 9034
gen 9035
mp 779 8806 9036
intro 9037
+ 7229 1
= 9039 7227
imp 9040 89
all 9041
imp 9042 89
= 5338 18
imp 9044 89
all 9045
imp 9046 89
imp 9047 4052
all 9048
spec 171 5 1151
spec 9049 1 9050
spec 169 51 9051
= 174 7227
imp 9053 89
all 9054
imp 9055 89
= 9039 173
imp 9057 89
all 9058
imp 9059 89
+ 5623 1
= 9061 273
imp 9062 89
all 9063
imp 9064 89
= 9061 5
imp 9066 89
all 9067
imp 9068 89
imp 1137 9069
imp 9065 9070
+ 4784 1
= 9072 17
imp 9073 89
all 9074
imp 9075 89
= 9072 5
imp 9077 89
all 9078
imp 9079 89
imp 113 9080
imp 9076 9081
all 9082
spec 130 7227 1151
spec 9083 6 9084
spec 9071 7259 9085
= 7227 6
imp 7231 9069
spec 115 7227 1151
spec 9088 6 9089
refl 6
law 9091
subst 8932 6 4771 7248 9092
subst 7231 4771 6 9093 7228
mp 9087 9090 9094
mp 9060 9086 9095
= 7 7227
imp 9097 89
all 9098
imp 9099 89
= 412 173
imp 9101 89
all 9102
imp 9103 89
imp 191 1137
imp 9104 9105
spec 1150 198 1152
spec 9106 7259 9107
mp 178 9108 1151
= 198 7259
imp 7258 191
spec 115 198 1151
spec 9111 7259 9112
subst 7262 7259 227 7261 7276
subst 7258 227 7259 9114 7278
mp 9110 9113 9115
mp 9100 9109 9116
mp 9056 9096 9117
mp 9043 9052 9118
intro 9119
gen 9120
gen 9121
mp 757 9038 9122
intro 9123
imp 197 126
imp 700 9125
spec 612 5 1151
spec 9126 1 9127
= 2819 1342
imp 9129 89
all 9130
imp 9131 89
+ 1347 252
= 17 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9132 9138
imp 9139 89
imp 9140 89
imp 1340 9141
imp 9142 89
imp 9143 89
imp 384 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 1246 700
imp 9152 9153
= 222 1415
imp 9155 89
all 9156
imp 9157 89
+ 1420 132
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9158 9164
imp 9165 89
imp 9166 89
imp 1413 9167
imp 9168 89
imp 9169 89
imp 384 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 1367 609
imp 9178 9179
all 9180
= 174 1898
imp 9182 89
all 9183
imp 9184 89
imp 9185 408
all 9186
all 9187
= 222 2120
imp 9189 89
all 9190
imp 9191 89
* 1 2120
+ 9193 132
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9192 9199
imp 9200 89
imp 9201 89
imp 9188 9202
imp 9203 89
imp 9204 89
imp 384 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 741
all 9214
all 9215
imp 2720 9216
spec 746 117 1151
spec 9217 17 9218
mp 137 9219 1151
spec 9181 5 9220
spec 9154 1 9221
mp 740 9222 1151
mp 539 9223 1151
mp 609 9128 9224
spec 1247 1 1248
mp 539 9226 1151
mp 554 8797 9227
mp 8793 9228 8799
intro 9229
mp 197 9225 9230
intro 9231
intro 9232
gen 9233
gen 9234
intro 9235
gen 9236
gen 9237
mp 754 9124 9238
intro 9239
+ 1050 252
= 174 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 408
all 9246
all 9247
s 4396
* 9249 5
s 9250
= 222 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 132
= 17 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
imp 9264 89
imp 9248 9265
imp 9266 89
imp 9267 89
imp 384 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
+ 1406 468
= 174 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 408
all 9282
all 9283
+ 659 132
s 9285
* 9286 5
s 9287
= 412 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 117
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
imp 9301 89
imp 9284 9302
imp 9303 89
imp 9304 89
imp 384 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
= 5117 5
imp 9314 89
all 9315
imp 9316 89
imp 9313 9317
+ 1898 468
= 174 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 408
all 9324
all 9325
+ 1050 132
s 9327
* 9328 5
s 9329
= 412 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 117
= 17 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
imp 9343 89
imp 9326 9344
imp 9345 89
imp 9346 89
imp 384 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
= 4768 5
imp 9356 89
all 9357
imp 9358 89
imp 9355 9359
all 9360
+ 1914 468
= 174 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 408
all 9367
all 9368
+ 1406 132
s 9370
* 9371 5
s 9372
= 412 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 117
= 17 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 89
imp 9369 9387
imp 9388 89
imp 9389 89
imp 384 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 700
all 9399
all 9400
imp 1440 9401
spec 705 132 1151
spec 9402 17 9403
mp 9152 9404 1151
spec 9361 1 9405
spec 9318 5 9406
imp 934 408
all 9408
all 9409
= 2819 1860
imp 9411 89
all 9412
imp 9413 89
* 1 1860
+ 9415 252
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
imp 9423 89
imp 9410 9424
imp 9425 89
imp 9426 89
imp 384 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
= 1 898
refl 133
law 9437
subst 9436 133 117 1151 9438
subst 9435 117 133 9439 1151
mp 9276 9407 9440
mp 650 1151 9441
intro 9442
gen 9443
mp 136 1151 9444
intro 9445
dne 9446
intro 9447
intro 9448
gen 9449
gen 9450
intro 9451
gen 9452
gen 9453
mp 747 9240 9454
intro 9455
+ 659 469
= 174 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 408
all 9462
all 9463
+ 468 221
s 9465
* 9466 5
s 9467
= 412 9468
imp 9469 89
all 9470
imp 9471 89
* 1 9468
+ 9473 117
= 17 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 9472 9479
imp 9480 89
imp 9481 89
imp 9464 9482
imp 9483 89
imp 9484 89
imp 384 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 700
all 9494
imp 702 9495
all 9496
+ 505 0
= 174 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 408
all 9503
all 9504
* 4794 5
s 9506
= 412 9507
imp 9508 89
all 9509
imp 9510 89
* 1 9507
+ 9512 117
= 17 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9511 9518
imp 9519 89
imp 9520 89
imp 9505 9521
imp 9522 89
imp 9523 89
imp 384 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 609
all 9533
ind 702
imp 2077 700
spec 615 5 1151
spec 9536 1 9537
imp 2831 89
imp 713 9539
imp 9540 89
imp 9541 89
imp 384 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 1246 2077
imp 9550 9551
= 222 1342
imp 9553 89
all 9554
imp 9555 89
+ 1347 132
= 17 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9556 9562
imp 9563 89
imp 9564 89
imp 1340 9565
imp 9566 89
imp 9567 89
imp 384 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 1367 109
imp 9576 9577
all 9578
spec 644 17 1151
spec 9579 5 9580
spec 9552 1 9581
mp 640 9582 1151
= 222 1860
imp 9584 89
all 9585
imp 9586 89
+ 9415 132
= 17 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 9595 89
imp 9410 9596
imp 9597 89
imp 9598 89
imp 384 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
subst 9607 7234 17 7648 1151
mp 539 9583 9608
mp 109 9538 9609
intro 9610
gen 9611
mp 9534 9535 9612
+ 1050 505
= 174 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 408
all 9619
all 9620
+ 505 252
s 9622
* 9623 5
s 9624
= 412 9625
imp 9626 89
all 9627
imp 9628 89
* 1 9625
+ 9630 117
= 17 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9629 9636
imp 9637 89
imp 9638 89
imp 9621 9639
imp 9640 89
imp 9641 89
imp 384 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
s 138
* 9651 1
= 5 9652
imp 9653 89
imp 9650 9654
imp 9655 89
imp 9656 89
all 9657
s 660
= 174 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 408
all 9664
all 9665
s 669
* 9667 5
s 9668
= 412 9669
imp 9670 89
all 9671
imp 9672 89
* 1 9669
+ 9674 117
= 17 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9673 9680
imp 9681 89
imp 9682 89
imp 9666 9683
imp 9684 89
imp 9685 89
imp 384 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
s 9614
= 174 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 408
all 9700
all 9701
s 9623
* 9703 5
s 9704
= 412 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 117
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9709 9716
imp 9717 89
imp 9718 89
imp 9702 9719
imp 9720 89
imp 9721 89
imp 384 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
+ 1406 659
= 174 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 408
all 9736
all 9737
* 9659 5
s 9739
= 412 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 117
= 17 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
imp 9753 89
imp 9738 9754
imp 9755 89
imp 9756 89
imp 384 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
+ 252 117
s 9766
* 9767 1
= 5 9768
imp 9769 89
imp 9765 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9730 9775
spec 549 140 1151
spec 9776 1 9777
+ 117 6
s 140
+ 132 173
= 9781 1
+ 5 117
+ 51 9783
= 1 9651
= 9651 1
+ 9783 51
+ 17 132
+ 9788 51
= 9789 1
+ 5 5415
+ 17 227
= 9792 7220
spec 4863 51 4864
spec 9793 117 9794
+ 5 5623
+ 17 4784
= 9797 25
refl 9796
law 9799
subst 9798 5623 5415 5624 9800
+ 9788 1
+ 17 133
= 9802 9803
spec 4508 117 4509
spec 9804 51 9805
subst 9790 9796 9791 9801 9806
subst 9790 9791 9784 9795 9807
s 9783
= 1 9789
+ 9783 0
s 9811
+ 9788 0
s 9813
= 9814 198
add0 9783
law 9816
refl 9812
law 9818
subst 9815 9811 9783 9817 9819
addS 9783 0
law 9821
subst 9790 9812 9809 9820 9822
refl 9787
law 9824
subst 9810 9787 9809 9823 9825
= 9651 198
spec 5010 5 5011
refl 9780
law 9829
subst 9827 140 9783 9828 9830
subst 9786 9809 9787 9826 9831
subst 9786 9787 9784 9808 9832
subst 9785 9780 9784 9833 9830
+ 117 4771
+ 132 7211
= 9836 1
+ 51 140
+ 51 138
= 9839 227
refl 9838
law 9841
subst 9840 140 9783 9828 9842
+ 132 227
+ 51 133
= 9844 9845
spec 5022 51 5023
spec 9846 5 9847
subst 9837 9838 9784 9843 9848
= 9781 133
refl 9779
law 9851
subst 9850 6 4771 7248 9852
subst 9782 9835 9784 9849 9853
subst 9782 9784 9780 9834 9854
subst 9607 9779 9780 9855 1151
mp 9694 9778 9856
= 5117 17
imp 9858 89
all 9859
imp 9860 89
subst 2115 5 9652 1151 2117
* 1 9651
* 5 9767
= 9864 1
+ 6615 5109
+ 1 9866
* 9767 5
= 1 9868
= 9868 1
+ 51 9788
* 9871 1
+ 117 252
+ 51 9873
* 9874 5
= 9875 1
* 9788 1
+ 55 9877
* 9873 5
+ 370 9879
= 9880 1
+ 1 9877
+ 5 9879
= 9883 8
= 9879 1
+ 70 5117
+ 153 5119
= 9887 1
+ 6615 5117
+ 5246 5119
= 9890 6643
refl 9889
law 9892
subst 9891 5117 5109 5124 9893
+ 1 5119
= 9887 9895
refl 9886
law 9897
subst 9896 70 6615 6739 9898
subst 9888 9889 9866 9894 9899
* 9873 1
+ 646 4768
= 9901 9902
* 2806 1
+ 5117 59
= 9904 9905
all 9906
spec 80 17 1151
spec 9907 132 9908
spec 9903 1 9909
subst 9885 9886 9866 9900 9910
refl 9882
law 9912
subst 9884 9877 9866 9911 9913
+ 1 9879
= 9880 9915
refl 9878
law 9917
subst 9916 55 1 5176 9918
subst 9881 9882 9867 9914 9919
* 9874 1
+ 55 9901
= 9921 9922
spec 4775 9788 4776
spec 9923 1 9924
subst 9876 9878 9867 9920 9925
= 9868 64
= 9767 1
+ 9873 51
= 9929 1
+ 17 4752
+ 117 227
+ 51 118
= 9932 9933
spec 5318 51 5319
spec 9934 132 9935
+ 117 4708
= 9937 118
refl 9797
law 9939
subst 9938 4784 4752 4788 9940
+ 9873 1
+ 117 2716
= 9942 9943
spec 5340 132 5341
spec 9944 51 9945
subst 9930 9797 9931 9941 9946
subst 9930 9931 9871 9936 9947
s 9788
= 1 9929
+ 9873 0
s 9951
= 9952 198
add0 9788
law 9954
refl 9814
law 9956
subst 9953 9813 9788 9955 9957
addS 9788 0
law 9959
subst 9930 9814 9949 9958 9960
refl 9789
law 9962
subst 9950 9789 9949 9961 9963
= 9767 198
spec 4786 17 4787
refl 9651
law 9967
subst 9965 138 9788 9966 9968
subst 9928 9949 9789 9964 9969
subst 9928 9789 9871 9948 9970
refl 9652
law 9972
subst 9927 9651 9871 9971 9973
subst 9870 9872 9867 9926 9974
subst 9869 9652 9867 9975 9973
* 1 9871
* 5 9874
= 9978 1
* 1 9788
+ 52 9980
* 5 9873
+ 4603 9982
= 9983 1
+ 1 9980
+ 5 9982
= 9986 8
* 5 118
+ 5246 59
= 9988 9989
spec 73 17 4657
spec 9990 132 9991
refl 9985
law 9993
subst 9987 9980 9866 9992 9994
+ 1 9982
= 9983 9996
refl 9981
law 9998
subst 9997 52 1 4665 9999
subst 9984 9985 9867 9995 10000
spec 4672 9788 4673
subst 9979 9981 9867 10001 10002
= 9864 59
refl 9863
law 10005
subst 10004 9651 9871 9971 10006
subst 9865 9977 9867 10003 10007
subst 9865 9867 9652 9976 10008
= 4768 17
imp 10010 89
all 10011
imp 10012 89
= 4768 69
imp 10014 89
all 10015
imp 10016 89
imp 10013 10017
= 5096 17
imp 10019 89
all 10020
imp 10021 89
= 5096 69
imp 10023 89
all 10024
imp 10025 89
imp 10022 10026
all 10027
spec 657 117 1151
spec 10028 1 10029
spec 10018 9651 10030
imp 9765 9359
spec 10032 1 1151
mp 9650 10033 1151
mp 9317 10031 10034
subst 9359 9863 9652 10009 10035
subst 9359 9652 5 9862 10036
intro 10037
mp 9653 1151 1151
intro 10039
intro 10040
mp 9655 1151 10041
intro 10042
dne 10043
mp 9653 10038 10044
intro 10045
mp 9650 1151 1151
intro 10047
intro 10048
mp 9655 1151 10049
intro 10050
dne 10051
mp 9650 10046 10052
intro 10053
mp 9656 10054 1151
mp 9861 1151 10055
intro 10056
gen 10057
mp 9658 9857 10058
intro 10059
dne 10060
intro 10061
gen 10062
intro 10063
gen 10064
mp 9497 9613 10065
intro 10066
gen 10067
gen 10068
mp 706 9456 10069
intro 10070
= 5117 791
imp 10072 89
all 10073
imp 10074 89
* 117 64
= 10076 69
spec 10073 64 1151
* 132 5270
= 10079 1
* 646 5
* 5471 17
= 10082 6615
refl 10081
law 10084
subst 10083 646 17 1151 10085
= 1 10082
spec 5980 1 5981
spec 5506 5 10088
subst 10087 10081 10076 10089 10085
subst 10080 10081 69 10086 10090
mp 10077 10078 10091
intro 10092
mp 10075 1151 10093
intro 10094
gen 10095
mp 649 1151 10096
intro 10097
dne 10098
intro 10099
gen 10100
gen 10101
gen 10102
mp 658 10071 10103
intro 10104
= 222 1269
imp 10106 89
all 10107
imp 10108 89
+ 1274 132
= 17 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10109 10115
imp 10116 89
imp 10117 89
imp 1263 10118
imp 10119 89
imp 10120 89
imp 384 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
= 412 1269
imp 10130 89
all 10131
imp 10132 89
+ 1274 117
= 17 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
imp 10141 89
imp 1263 10142
imp 10143 89
imp 10144 89
imp 384 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 109
imp 10129 10154
all 10155
all 10156
imp 644 10157
all 10158
= 222 371
imp 10160 89
all 10161
imp 10162 89
+ 376 132
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
imp 411 10172
imp 10173 89
imp 10174 89
imp 384 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 436 109
imp 10183 10184
all 10185
all 10186
ind 644
spec 438 1 1151
mp 436 10189 1151
subst 6507 1 51 10190 6509
spec 438 5 1151
mp 10183 10192 1151
subst 2077 51 1 10191 10193
intro 10194
intro 10195
gen 10196
gen 10197
mp 10187 10188 10198
= 17 278
imp 10200 89
imp 1246 10201
imp 10202 89
imp 10203 89
all 10204
= 412 1308
imp 10206 89
all 10207
imp 10208 89
+ 1313 117
= 17 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 89
imp 1302 10218
imp 10219 89
imp 10220 89
imp 384 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
= 5 261
imp 10230 89
imp 1367 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10229 10236
spec 549 17 1151
spec 10237 5 10238
mp 10129 10239 1151
= 17 261
imp 10241 89
imp 1367 10242
imp 10243 89
imp 10244 89
all 10245
= 222 1308
imp 10247 89
all 10248
imp 10249 89
+ 1313 132
= 17 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
imp 10258 89
imp 1302 10259
imp 10260 89
imp 10261 89
imp 384 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 1572 89
imp 1377 10271
imp 10272 89
imp 10273 89
imp 384 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
= 5 7406
imp 10283 89
imp 1440 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10282 10289
spec 549 117 1151
spec 10290 5 10291
mp 10270 10292 1151
= 117 17
= 7883 1
mp 10241 1151 1151
intro 10296
intro 10297
mp 10243 1151 10298
intro 10299
dne 10300
subst 4419 17 261 10301 4426
= 7883 7406
= 2819 1415
imp 10304 89
all 10305
imp 10306 89
+ 1420 252
= 17 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10307 10313
imp 10314 89
imp 10315 89
imp 1413 10316
imp 10317 89
imp 10318 89
imp 384 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 1440 2077
imp 10327 10328
= 412 2120
imp 10330 89
all 10331
imp 10332 89
+ 9193 117
= 17 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10333 10339
imp 10340 89
imp 10341 89
imp 9188 10342
imp 10343 89
imp 10344 89
imp 384 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 109
imp 9213 10354
all 10355
spec 10356 5 1151
spec 10329 1 10357
= 117 258
imp 10359 89
imp 9576 10360
mp 9576 1151 1151
intro 10362
intro 10363
mp 10361 1151 10364
intro 10365
dne 10366
mp 9576 10358 10367
mp 1367 1151 1151
intro 10369
intro 10370
mp 10243 1151 10371
intro 10372
dne 10373
mp 1367 10368 10374
refl 258
law 10376
subst 10303 5 1 10375 10377
subst 10295 261 17 10302 10378
mp 10359 1151 1151
intro 10380
intro 10381
mp 10361 1151 10382
intro 10383
dne 10384
subst 3704 258 17 10379 10385
mp 10294 1151 10386
intro 10387
gen 10388
mp 10246 10293 10389
intro 10390
dne 10391
mp 37 1151 10392
intro 10393
gen 10394
mp 10205 10240 10395
intro 10396
dne 10397
intro 10398
intro 10399
gen 10400
gen 10401
intro 10402
gen 10403
mp 10159 10199 10404
mp 645 10105 10405
intro 10406
spec 92 5 1151
subst 700 5 1 1151 10408
intro 10409
gen 10410
gen 10411
mp 616 10407 10412
intro 10413
+ 153 1
= 10415 17
imp 10416 89
all 10417
imp 10418 89
= 118 153
imp 10420 89
all 10421
imp 10422 89
= 133 151
imp 10424 89
all 10425
imp 10426 89
= 152 5
imp 10428 89
all 10429
imp 10430 89
imp 10431 982
imp 10427 10432
spec 2998 70 2999
spec 10433 5 10434
= 133 5471
imp 10436 89
all 10437
imp 10438 89
imp 554 10439
spec 604 17 1151
spec 10440 1 10441
imp 8794 554
imp 102 10443
spec 215 0 1151
spec 10444 1 10445
mp 102 10446 6258
refl 0
law 10448
subst 196 0 1 1151 10449
mp 196 1151 10450
intro 10451
mp 8794 10447 10452
mp 554 10442 10453
mp 10423 10435 10454
= 153 1
imp 10456 10431
spec 115 70 1151
spec 10457 5 10458
mp 606 10459 1151
mp 10419 10455 10460
intro 10461
= 5 0
* 17 0
mul0 17
law 10465
= 153 646
refl 70
law 10468
subst 10467 1 0 1151 10469
subst 10456 10464 0 10466 10470
= 1 153
subst 10472 70 5 1151 10469
subst 2077 70 0 10471 10473
mp 10463 1151 10474
intro 10475
mp 197 10462 10476
mp 122 1151 10477
intro 10478
gen 10479
mp 608 1151 10480
intro 10481
dne 10482
intro 10483
intro 10484
gen 10485
gen 10486
mp 613 10414 10487
intro 10488
+ 4606 1
= 10490 69
imp 10491 89
all 10492
imp 10493 89
= 25 4606
imp 10495 89
all 10496
imp 10497 89
= 118 5460
imp 10499 89
all 10500
imp 10501 89
+ 5460 1
= 10503 5
imp 10504 89
all 10505
imp 10506 89
imp 10507 126
imp 10502 10508
spec 4055 4603 4056
spec 10509 59 10510
= 5 4603
imp 2077 126
spec 115 5 1151
spec 10513 4603 10514
= 1 4606
refl 4603
law 10517
subst 10516 4603 5 4629 10518
mp 10512 10515 10519
mp 10498 10511 10520
= 10503 153
imp 10522 89
all 10523
imp 10524 89
imp 554 10525
imp 6298 10526
= 152 5471
imp 10528 89
all 10529
imp 10530 89
imp 113 10531
imp 4105 10532
all 10533
= 2716 117
imp 10535 89
all 10536
imp 10537 89
* 252 17
+ 10539 1
= 10540 153
imp 10541 89
all 10542
imp 10543 89
imp 113 10544
imp 10538 10545
all 10546
all 10547
spec 162 5 1151
spec 10548 5 10549
spec 10534 51 10550
spec 10527 1 10551
mp 1163 10552 1252
mp 554 10553 1151
mp 10494 10521 10554
intro 10555
gen 10556
gen 10557
mp 605 10489 10558
intro 10559
imp 504 554
all 10561
imp 597 10562
all 10563
imp 436 554
all 10565
ind 597
spec 443 0 1151
subst 554 51 1 10191 10568
intro 10569
gen 10570
mp 10566 10567 10571
= 5 278
imp 10573 89
imp 1246 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10153 10579
spec 549 5 1151
spec 10580 1 10581
mp 504 10582 1151
subst 2115 5 540 1151 2117
spec 7316 1 7317
mp 4109 10585 4144
spec 1247 1 1151
mp 539 10587 1151
mp 554 10586 10588
subst 554 540 5 10584 10589
intro 10590
mp 541 1151 1151
intro 10592
intro 10593
mp 543 1151 10594
intro 10595
dne 10596
mp 541 10591 10597
intro 10598
mp 539 1151 1151
intro 10600
intro 10601
mp 543 1151 10602
intro 10603
dne 10604
mp 539 10599 10605
intro 10606
mp 544 10607 1151
mp 231 1151 10608
intro 10609
gen 10610
mp 546 10583 10611
intro 10612
dne 10613
intro 10614
gen 10615
intro 10616
gen 10617
mp 10564 10572 10618
mp 598 10560 10619
intro 10620
+ 6787 1
= 10622 69
imp 10623 89
all 10624
imp 10625 89
= 227 6787
imp 10627 89
all 10628
imp 10629 89
= 10622 5
imp 10631 89
all 10632
imp 10633 89
imp 10634 554
imp 10630 10635
spec 8862 6787 8863
spec 10636 59 10637
= 51 6787
= 51 1
imp 10640 554
spec 115 51 1151
spec 10641 6787 10642
= 1 6787
refl 6787
law 10645
subst 10644 6787 51 6802 10646
mp 10639 10643 10647
mp 10630 10638 10648
= 10622 153
imp 10650 89
all 10651
imp 10652 89
imp 554 10653
imp 916 10654
= 4124 5471
imp 10656 89
all 10657
imp 10658 89
imp 113 10659
imp 802 10660
all 10661
spec 4139 5 4140
spec 10662 51 10663
spec 10655 1 10664
mp 231 10665 1151
mp 554 10666 1151
mp 10626 10649 10667
intro 10668
intro 10669
gen 10670
gen 10671
mp 562 10621 10672
intro 10673
imp 10205 89
= 117 261
imp 10676 89
imp 1367 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
s 7883
= 7 10683
imp 10684 89
all 10685
imp 10686 89
* 1 10683
+ 10688 5
= 117 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10687 10694
imp 10695 89
imp 10696 89
all 10697
imp 1679 89
all 10699
imp 10700 89
all 10701
spec 466 5 1151
spec 10702 1 10703
spec 464 117 10704
= 132 7406
imp 10706 89
imp 1440 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
spec 10710 1 1151
= 132 377
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 375 10718
imp 10719 89
= 468 312
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 310 10725
imp 10726 89
= 468 400
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 398 10732
imp 10733 89
imp 10727 10734
imp 710 10735
all 10736
all 10737
= 174 715
imp 10739 89
all 10740
imp 10741 89
+ 720 17
= 132 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10742 10748
imp 10749 89
imp 10750 89
imp 10738 10751
imp 10752 89
imp 10753 89
imp 10720 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
spec 1365 17 1151
= 369 1187
imp 10761 89
all 10762
imp 10763 89
+ 1749 51
= 117 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10764 10770
imp 10771 89
* 392 132
s 10773
= 391 10774
imp 10775 89
all 10776
imp 10777 89
* 1 10774
+ 10779 389
= 252 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10778 10785
imp 10786 89
imp 1074 10787
imp 509 10788
all 10789
all 10790
imp 10791 10697
imp 10792 89
imp 10793 89
imp 10772 10794
imp 10795 89
spec 10757 5 1151
mp 10772 1151 1151
= 412 1295
imp 10799 89
all 10800
imp 10801 89
* 1788 252
s 10803
= 1861 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 1859
= 468 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
imp 2515 10817
imp 10802 10818
* 392 468
s 10820
= 391 10821
imp 10822 89
all 10823
imp 10824 89
* 1 10821
+ 10826 389
= 505 10827
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 10825 10832
imp 10833 89
imp 949 10834
imp 1374 10835
all 10836
spec 10837 5 1151
spec 10819 1 10838
= 2743 1256
imp 10840 89
all 10841
imp 10842 89
imp 2763 1137
imp 3053 10844
spec 1150 468 1152
spec 10845 469 10846
mp 509 10847 1151
spec 107 468 1151
mp 10843 10848 10849
mp 1260 10839 10850
mp 1074 10851 1151
intro 10852
intro 10853
gen 10854
gen 10855
mp 10791 1151 10856
mp 10696 10857 1151
intro 10858
mp 10793 10798 10859
intro 10860
mp 10796 10797 10861
intro 10862
mp 10759 10760 10863
intro 10864
mp 1367 1151 10865
+ 514 1
* 1267 17
s 10868
= 10867 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 513
= 117 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
= 222 10869
imp 10883 89
all 10884
imp 10885 89
+ 10874 132
= 117 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10886 10892
imp 10893 89
* 1306 117
s 10895
= 2819 10896
imp 10897 89
all 10898
imp 10899 89
* 1 10896
+ 10901 252
= 132 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
= 7 10896
imp 10910 89
all 10911
imp 10912 89
+ 10901 5
= 132 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 3704
imp 10909 10922
* 1378 132
s 10924
= 174 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 17
= 252 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
= 7 10925
imp 10939 89
all 10940
imp 10941 89
+ 10930 5
= 252 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10950 109
imp 10938 10951
all 10952
imp 2515 109
imp 2503 10954
all 10955
all 10956
= 505 341
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 339 10962
imp 10963 89
= 505 353
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 352 10969
imp 10970 89
imp 10971 109
imp 10964 10972
all 10973
all 10974
all 10975
spec 366 17 1151
spec 10976 5 10977
spec 10957 221 10978
spec 10953 117 10979
spec 10923 261 10980
mp 10894 10981 1151
= 2819 253
imp 10983 89
all 10984
imp 10985 89
= 3014 469
imp 10987 89
all 10988
imp 10989 89
= 7 1494
imp 10991 89
all 10992
imp 10993 89
* 1 1494
+ 10995 5
= 132 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
+ 715 1
= 11004 10896
imp 11005 89
all 11006
imp 11007 89
+ 10901 714
= 132 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11008 11014
imp 11015 89
imp 11003 11016
imp 10990 11017
imp 1260 10788
all 11019
spec 11020 132 1151
spec 11018 1 11021
spec 97 221 1151
mp 10986 11022 11023
mp 10696 11024 1151
mp 10882 10982 11025
mp 10676 10866 11026
intro 11027
mp 10679 10713 11028
intro 11029
mp 10712 1151 11030
intro 11031
gen 11032
mp 10698 10705 11033
intro 11034
dne 11035
intro 11036
mp 492 1151 1151
intro 11038
intro 11039
mp 494 1151 11040
intro 11041
dne 11042
mp 492 11037 11043
intro 11044
mp 476 1151 1151
intro 11046
intro 11047
mp 494 1151 11048
intro 11049
dne 11050
mp 476 11045 11051
intro 11052
mp 495 1151 1151
intro 11054
intro 11055
mp 497 1151 11056
intro 11057
dne 11058
mp 495 11053 11059
intro 11060
mp 497 1151 2406
intro 11062
dne 11063
mp 384 11061 11064
intro 11065
mp 498 11066 1151
mp 10682 1151 11067
intro 11068
gen 11069
mp 500 1151 11070
intro 11071
dne 11072
mp 10675 1151 11073
intro 11074
gen 11075
mp 503 1151 11076
intro 11077
dne 11078
intro 11079
gen 11080
gen 11081
mp 550 10674 11082
intro 11083
imp 328 89
all 11085
+ 893 5
= 11087 17
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 352 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
* 198 5
spec 455 11098 1151
spec 11097 17 11099
imp 360 89
all 11101
imp 11102 89
spec 11101 1 1151
= 11087 252
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 352 11109
imp 11110 89
imp 11111 360
* 819 1
+ 11113 5
= 11114 468
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 1539 11119
imp 11120 89
imp 11121 1548
all 11122
= 321 505
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 310 11128
imp 11129 89
= 505 312
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 310 11135
imp 11136 89
imp 11130 11137
all 11138
all 11139
spec 460 117 1151
spec 11140 17 11141
spec 11123 5 11142
spec 11112 1 11143
mp 328 11144 1151
mp 319 11104 11145
intro 11146
mp 11103 1151 11147
intro 11148
gen 11149
mp 11086 11100 11150
intro 11151
dne 11152
gen 11153
gen 11154
gen 11155
mp 467 11084 11156
intro 11157
mp 310 1151 1151
intro 11159
intro 11160
mp 327 1151 11161
intro 11162
dne 11163
mp 310 1151 11164
mp 325 1151 1151
intro 11166
intro 11167
mp 327 1151 11168
intro 11169
dne 11170
spec 343 1 1151
= 252 1
+ 3989 17
= 11174 42
= 893 340
spec 66 306 1151
spec 11176 1 11177
refl 321
law 11179
subst 11175 320 311 11178 11180
= 1 11174
subst 11182 321 132 1151 11180
subst 11173 321 312 11181 11183
mp 313 11172 11184
intro 11185
mp 345 1151 11186
intro 11187
gen 11188
mp 324 11171 11189
intro 11190
dne 11191
mp 316 11165 11192
intro 11193
intro 11194
gen 11195
gen 11196
gen 11197
gen 11198
mp 461 11158 11199
intro 11200
= 291 173
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 290 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 454 11211
all 11212
= 7 173
imp 11214 89
all 11215
imp 11216 89
+ 540 5
= 11218 0
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11217 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
ind 454
+ 58 0
= 11230 0
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 443 11235
imp 11236 89
spec 11226 0 1151
* 198 0
+ 11239 0
= 11240 0
spec 11232 0 1151
* 6 0
+ 11243 0
= 11244 1
mul0 198
law 11246
add0 11239
law 11248
subst 11245 11239 0 11247 11249
mp 11241 11242 11250
intro 11251
mp 11234 8854 11252
intro 11253
mp 11237 11238 11254
intro 11255
mp 11228 11229 11256
+ 261 5
= 11258 273
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 6276 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
mp 448 1151 1151
intro 11269
intro 11270
mp 450 1151 11271
intro 11272
dne 11273
+ 7406 5
= 11275 221
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 6367 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
= 6 273
imp 11286 89
= 1783 221
imp 11288 89
all 11289
imp 11290 89
+ 261 173
= 11292 273
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
spec 11283 6 1151
imp 7226 89
= 1789 5
imp 11302 89
all 11303
imp 11304 89
imp 11301 11305
imp 1137 11306
spec 215 6 1151
spec 11307 273 11308
mp 3212 11309 1151
mp 11287 11310 1151
mp 11291 1151 11311
+ 278 6
= 11313 173
spec 11294 1 1151
+ 258 173
= 11316 1
s 291
+ 258 17
s 11319
= 11320 198
refl 11318
law 11322
subst 11321 291 17 1151 11323
addS 278 5
law 11325
subst 11317 11318 173 11324 11326
mp 11314 11315 11327
intro 11328
mp 11296 11312 11329
intro 11330
mp 11299 11300 11331
intro 11332
mp 11285 1151 11333
intro 11334
+ 261 0
= 11336 273
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 4113 11341
imp 11342 89
spec 11283 0 1151
spec 443 117 1151
mp 4113 1151 11345
* 273 198
+ 11347 0
= 11348 173
spec 11338 198 1151
* 221 6
+ 11351 0
= 11352 1
+ 278 273
+ 258 221
= 11355 1
+ 64 1
+ 64 173
= 11357 11358
= 1 221
subst 8932 6 273 1151 9092
refl 273
law 11362
subst 11360 273 6 11361 11363
+ 58 6
refl 11365
law 11366
subst 11359 6 273 11364 11367
subst 11356 11313 173 11327 11368
mulS 273 1
law 11370
add0 11347
law 11372
subst 11353 11347 11354 11371 11373
subst 11353 11354 173 11369 11374
mp 11349 11350 11375
intro 11376
mp 11340 11346 11377
intro 11378
mp 11343 11344 11379
intro 11380
mp 11285 1151 11381
intro 11382
mp 11287 11335 11383
intro 11384
dne 11385
mp 11285 1151 11386
intro 11387
gen 11388
mp 447 11274 11389
intro 11390
dne 11391
intro 11392
mp 290 1151 1151
intro 11394
intro 11395
mp 450 1151 11396
intro 11397
dne 11398
mp 290 11393 11399
mp 11268 1151 11400
intro 11401
gen 11402
mp 453 1151 11403
intro 11404
dne 11405
intro 11406
gen 11407
mp 11213 11257 11408
gen 11409
mp 456 11201 11410
intro 11411
imp 102 443
spec 180 0 1151
spec 11413 1 11414
mp 102 11415 6258
gen 11416
mp 444 11412 11417
intro 11418
= 5 51
= 17 51
= 222 1187
imp 11422 89
all 11423
imp 11424 89
+ 1749 132
= 117 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11425 11431
imp 11432 89
= 117 1
imp 1757 11434
imp 11433 11435
= 174 1173
imp 11437 89
all 11438
imp 11439 89
+ 1713 17
= 132 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
= 7 1173
imp 11449 89
all 11450
imp 11451 89
+ 1713 5
= 132 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11452 11458
imp 11459 89
imp 11460 109
imp 11448 11461
all 11462
= 468 341
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 339 11468
imp 11469 89
= 468 353
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 352 11475
imp 11476 89
imp 11477 109
imp 11470 11478
all 11479
all 11480
all 11481
spec 366 5 1151
spec 11482 1 11483
spec 364 0 11484
spec 11463 17 11485
spec 11436 51 11486
mp 424 11487 1151
mp 384 11488 1151
intro 11489
mp 424 1151 1151
intro 11491
intro 11492
mp 426 1151 11493
intro 11494
dne 11495
mp 424 11490 11496
intro 11497
mp 411 1151 1151
intro 11499
intro 11500
mp 426 1151 11501
intro 11502
dne 11503
mp 411 11498 11504
intro 11505
mp 427 1151 1151
intro 11507
intro 11508
mp 429 1151 11509
intro 11510
dne 11511
mp 427 11506 11512
intro 11513
mp 429 1151 2406
intro 11515
dne 11516
mp 384 11514 11517
intro 11518
mp 430 11519 1151
mp 11421 1151 11520
intro 11521
gen 11522
mp 432 1151 11523
intro 11524
dne 11525
mp 11420 1151 11526
intro 11527
gen 11528
mp 435 1151 11529
intro 11530
dne 11531
intro 11532
gen 11533
mp 439 11419 11534
intro 11535
+ 893 17
= 11537 252
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 339 11542
imp 11543 89
+ 4166 117
= 11545 468
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 3970 11550
imp 11551 89
= 7 3312
imp 11553 89
all 11554
imp 11555 89
+ 4166 5
= 11557 468
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11564 2077
imp 11552 11565
+ 4178 17
= 11567 505
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 3351 11572
imp 11573 89
= 7 3347
imp 11575 89
all 11576
imp 11577 89
+ 4178 5
= 11579 505
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11578 11584
imp 11585 89
imp 11586 109
imp 11574 11587
all 11588
= 279 659
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 277 11594
imp 11595 89
= 291 659
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 290 11601
imp 11602 89
imp 11603 109
imp 11596 11604
all 11605
all 11606
spec 303 132 1151
spec 11607 305 11608
spec 11589 5 11609
spec 11566 1 11610
+ 3317 5
= 468 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11556 11617
imp 11618 89
imp 11619 11564
+ 4200 5
= 11621 505
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 940 11626
imp 11627 89
imp 949 11628
all 11629
= 659 312
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 310 11635
imp 11636 89
= 321 659
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 310 11642
imp 11643 89
imp 11637 11644
all 11645
all 11646
spec 332 132 1151
spec 11647 117 11648
spec 11630 17 11649
spec 11620 5 11650
mp 348 11651 1151
mp 11544 11611 11652
spec 11620 1 11650
mp 360 11654 1151
mp 11111 11653 11655
intro 11656
intro 11657
gen 11658
gen 11659
gen 11660
gen 11661
gen 11662
mp 367 11536 11663
intro 11664
mp 318 1151 11161
intro 11666
dne 11667
mp 310 1151 11668
spec 11539 1 1151
= 11174 1
subst 11671 312 132 3907 11181
mp 322 11670 11672
intro 11673
mp 11541 1151 11674
intro 11675
gen 11676
mp 315 3897 11677
intro 11678
dne 11679
mp 325 11669 11680
intro 11681
intro 11682
gen 11683
gen 11684
gen 11685
gen 11686
mp 333 11665 11687
intro 11688
imp 263 89
all 11690
= 259 11319
= 4555 3005
= 132 117
imp 11693 11694
= 4785 13
= 252 5
imp 11696 11697
all 11698
spec 46 117 1151
spec 11699 17 11700
spec 11695 258 11701
+ 7883 132
= 11703 1
= 468 1
+ 7406 117
+ 7883 117
= 11706 11707
imp 761 2077
imp 126 11709
spec 219 5 1151
spec 11710 1 11711
= 412 253
imp 11713 89
all 11714
imp 11715 89
= 222 469
imp 11717 89
all 11718
imp 11719 89
+ 513 117
= 11721 468
+ 7406 132
= 11723 468
imp 11724 209
imp 11722 11725
imp 11720 11726
= 2819 1256
imp 11728 89
all 11729
imp 11730 89
+ 714 132
= 11732 505
* 469 1
+ 11734 252
= 11735 505
imp 11736 209
imp 11733 11737
imp 11731 11738
all 11739
= 3014 1295
imp 11741 89
all 11742
imp 11743 89
+ 1341 252
= 11745 659
* 1256 1
+ 11747 17
= 11748 659
imp 11749 209
imp 11746 11750
imp 11744 11751
all 11752
all 11753
= 222 1370
imp 11755 89
all 11756
imp 11757 89
+ 1414 117
= 11759 1050
* 1295 1
+ 11761 17
= 11762 1050
imp 11763 209
imp 11760 11764
imp 11758 11765
all 11766
all 11767
all 11768
= 259 1406
= 262 1406
imp 11771 209
imp 11770 11772
imp 257 11773
all 11774
all 11775
all 11776
all 11777
spec 271 252 1151
spec 11778 132 11779
spec 11769 17 11780
spec 11754 117 11781
spec 11740 1 11782
spec 11727 5 11783
mp 11716 11784 1151
mp 263 11785 1151
mp 260 11786 1151
mp 113 11712 11787
= 2819 469
imp 11789 89
all 11790
imp 11791 89
= 11703 468
= 11706 468
imp 11794 761
imp 11793 11795
imp 11792 11796
= 3014 1256
imp 11798 89
all 11799
imp 11800 89
+ 714 252
= 11802 505
+ 11734 132
= 11804 505
imp 11805 209
imp 11803 11806
imp 11801 11807
all 11808
= 2153 1295
imp 11810 89
all 11811
imp 11812 89
+ 1341 468
= 11814 659
imp 11815 11750
imp 11813 11816
all 11817
all 11818
spec 11769 117 11780
spec 11819 17 11820
spec 11809 5 11821
spec 11797 1 11822
mp 257 11823 1151
mp 260 11824 1151
mp 263 11825 1151
mp 209 11788 11826
subst 2115 5 1 11827 2117
subst 6507 1 5 11828 6509
refl 11319
law 11830
subst 11708 5 1 11829 11831
= 1 11721
refl 262
law 11834
subst 11833 262 252 1151 11835
subst 11705 262 11319 11832 11836
subst 11704 252 11319 11837 1151
mp 11692 11702 11838
mp 10294 1151 11839
intro 11840
gen 11841
mp 11691 1151 11842
intro 11843
dne 11844
mp 37 1151 11845
intro 11846
gen 11847
mp 282 1151 11848
intro 11849
dne 11850
intro 11851
mp 295 1151 1151
intro 11853
intro 11854
mp 297 1151 11855
intro 11856
dne 11857
mp 295 11852 11858
intro 11859
mp 297 1151 11396
intro 11861
dne 11862
mp 290 11860 11863
intro 11864
mp 298 11865 1151
intro 11866
mp 283 1151 1151
intro 11868
intro 11869
mp 285 1151 11870
intro 11871
dne 11872
mp 283 11867 11873
intro 11874
mp 277 1151 1151
intro 11876
intro 11877
mp 285 1151 11878
intro 11879
dne 11880
mp 277 11875 11881
intro 11882
mp 286 11883 1151
intro 11884
intro 11885
gen 11886
gen 11887
gen 11888
gen 11889
mp 304 11689 11890
intro 11891
s 11703
+ 11893 1
= 11894 11703
imp 11895 89
all 11896
imp 11897 89
spec 186 259 1151
+ 11721 1
= 11900 11703
imp 11901 89
all 11902
imp 11903 89
= 11894 11721
imp 11905 89
all 11906
imp 11907 89
+ 1493 252
s 11909
+ 11910 1
* 469 17
+ 11912 132
= 11911 11913
imp 11914 89
all 11915
imp 11916 89
+ 11913 1
= 11918 5
imp 11919 89
all 11920
imp 11921 89
= 11911 5
imp 11923 89
all 11924
imp 11925 89
imp 11922 11926
imp 11917 11927
* 1256 132
+ 11929 468
s 11930
+ 11931 1
= 11932 17
imp 11933 89
all 11934
imp 11935 89
= 11932 5
imp 11937 89
all 11938
imp 11939 89
imp 113 11940
imp 11936 11941
all 11942
s 259
spec 130 11944 1151
spec 11943 262 11945
spec 11928 259 11946
+ 7883 253
+ 11948 1
= 11949 11721
imp 11950 89
all 11951
imp 11952 89
= 11894 11948
imp 11954 89
all 11955
imp 11956 89
+ 1493 469
= 11911 11958
imp 11959 89
all 11960
imp 11961 89
+ 11958 1
= 11963 5
imp 11964 89
all 11965
imp 11966 89
imp 11967 11926
imp 11962 11968
spec 11943 11355 11945
spec 11969 262 11970
+ 7883 221
+ 11972 1
= 11973 11948
imp 11974 89
all 11975
imp 11976 89
= 11894 11972
imp 11978 89
all 11979
imp 11980 89
+ 1493 253
= 11911 11982
imp 11983 89
all 11984
imp 11985 89
+ 11982 1
= 11987 5
imp 11988 89
all 11989
imp 11990 89
imp 11991 11926
imp 11986 11992
+ 258 273
spec 11943 11994 11945
spec 11993 11355 11995
= 11944 11994
= 11893 1
imp 11998 11926
spec 115 11944 1151
spec 11999 11994 12000
= 1 11972
addS 258 117
law 12003
refl 11994
law 12005
subst 12002 11994 11944 12004 12006
mp 11997 12001 12007
mp 11981 11996 12008
+ 7883 1
= 12010 7883
imp 12011 89
all 12012
imp 12013 89
+ 1493 1
= 12015 1493
imp 12016 89
all 12017
imp 12018 89
= 2819 5
imp 12020 89
all 12021
imp 12022 89
+ 1493 5
= 11987 12024
imp 12025 89
all 12026
imp 12027 89
imp 12023 12028
imp 12019 12029
+ 11929 1
= 12031 11929
imp 12032 89
all 12033
imp 12034 89
+ 11929 17
+ 12036 1
+ 11929 5
= 12037 12038
imp 12039 89
all 12040
imp 12041 89
imp 113 12042
imp 12035 12043
all 12044
+ 2267 1
= 12046 117
imp 12047 89
all 12048
imp 12049 89
+ 2267 17
+ 12051 1
= 12052 140
imp 12053 89
all 12054
imp 12055 89
imp 113 12056
imp 12050 12057
all 12058
all 12059
spec 149 258 1151
spec 12060 258 12061
spec 12045 273 12062
spec 12030 221 12063
spec 97 258 1151
mp 12014 12064 12065
mp 257 12066 1151
mp 11977 12009 12067
mp 11957 11971 12068
+ 513 1
= 12070 11721
imp 12071 89
all 12072
imp 12073 89
= 11949 513
imp 12075 89
all 12076
imp 12077 89
= 11963 11912
imp 12079 89
all 12080
imp 12081 89
+ 11912 1
= 12083 5
imp 12084 89
all 12085
imp 12086 89
imp 12087 11967
imp 12082 12088
+ 11929 1256
+ 12090 1
= 12091 17
imp 12092 89
all 12093
imp 12094 89
= 12091 5
imp 12096 89
all 12097
imp 12098 89
imp 113 12099
imp 12095 12100
all 12101
spec 130 11355 1151
spec 12102 261 12103
spec 12089 262 12104
* 253 173
+ 12106 1
= 12107 513
imp 12108 89
all 12109
imp 12110 89
= 11949 12106
imp 12112 89
all 12113
imp 12114 89
* 469 273
= 11963 12116
imp 12117 89
all 12118
imp 12119 89
+ 12116 1
= 12121 5
imp 12122 89
all 12123
imp 12124 89
imp 12125 11967
imp 12120 12126
spec 12102 11351 12103
spec 12127 261 12128
= 11355 11351
= 11948 1
imp 12131 11967
spec 115 11355 1151
spec 12132 11351 12133
= 1 12106
mulS 221 5
law 12136
refl 11351
law 12138
subst 12135 11351 11355 12137 12139
mp 12130 12134 12140
mp 12115 12129 12141
= 12121 714
imp 12143 89
all 12144
imp 12145 89
imp 1137 12146
imp 10990 12147
= 2153 1256
imp 12149 89
all 12150
imp 12151 89
* 1256 17
+ 12153 1
= 12154 1341
imp 12155 89
all 12156
imp 12157 89
imp 113 12158
imp 12152 12159
all 12160
= 2166 117
imp 12162 89
all 12163
imp 12164 89
* 1295 17
+ 12166 1
= 12167 153
imp 12168 89
all 12169
imp 12170 89
imp 113 12171
imp 12165 12172
all 12173
all 12174
spec 162 221 1151
spec 12175 221 12176
spec 12161 6 12177
spec 12148 1 12178
mp 10986 12179 11023
mp 191 12180 1151
mp 12111 12142 12181
mp 12078 12105 12182
= 262 262
spec 12072 17 1151
mp 12184 12185 11835
intro 12186
mp 12074 12183 12187
mp 11953 12069 12188
mp 11908 11947 12189
= 262 259
= 11721 1
imp 12192 11922
spec 115 262 1151
spec 12193 259 12194
= 1 11703
refl 259
law 12197
subst 12196 259 252 1151 12198
subst 12192 252 259 12199 1151
mp 12191 12195 12200
mp 11904 12190 12201
mp 11898 11899 12202
intro 12203
imp 209 89
spec 250 1 1151
spec 249 5 12206
mp 12205 12207 1151
mp 191 12204 12208
intro 12209
dne 12210
intro 12211
intro 12212
intro 12213
gen 12214
gen 12215
gen 12216
gen 12217
gen 12218
gen 12219
mp 272 11892 12220
intro 12221
imp 6507 89
spec 214 5 6489
imp 769 761
spec 211 5 1151
spec 12225 1 12226
mp 205 12227 1151
mp 209 12224 12228
spec 10513 1 10514
subst 6507 1 5 1151 6509
mp 109 12230 12231
mp 113 1151 12232
intro 12233
mp 12223 12229 12234
intro 12235
gen 12236
gen 12237
mp 251 12222 12238
intro 12239
+ 7333 1
= 12241 153
imp 12242 89
all 12243
imp 12244 89
= 233 7333
imp 12246 89
all 12247
imp 12248 89
* 252 117
s 12250
+ 12251 1
= 12252 2845
imp 12253 89
all 12254
imp 12255 89
+ 2845 1
= 12257 5
imp 12258 89
all 12259
imp 12260 89
= 12252 5
imp 12262 89
all 12263
imp 12264 89
imp 12261 12265
imp 12256 12266
* 468 132
s 12268
+ 12269 1
= 12270 17
imp 12271 89
all 12272
imp 12273 89
= 12270 5
imp 12275 89
all 12276
imp 12277 89
imp 113 12278
imp 12274 12279
all 12280
spec 130 6606 1151
spec 12281 1859 12282
spec 12267 70 12283
+ 151 51
+ 12285 1
= 12286 7333
imp 12287 89
all 12288
imp 12289 89
= 233 12285
imp 12291 89
all 12292
imp 12293 89
+ 12250 51
= 12252 12295
imp 12296 89
all 12297
imp 12298 89
+ 12295 1
= 12300 5
imp 12301 89
all 12302
imp 12303 89
imp 12304 12265
imp 12299 12305
+ 153 51
spec 12281 12307 12282
spec 12306 1859 12308
= 6606 12307
= 232 1
imp 12311 12265
spec 115 6606 1151
spec 12312 12307 12313
= 1 12285
= 12285 1
spec 7523 51 7524
= 12285 7259
refl 12307
law 12319
subst 12318 153 5246 6005 12320
subst 12316 6834 6627 12317 12321
subst 12315 12307 6627 12322 12320
s 5246
+ 5271 51
= 1 12325
= 12325 1
+ 5271 0
s 12328
= 12329 198
add0 5246
law 12331
refl 6840
law 12333
subst 12330 6839 5246 12332 12334
addS 5246 0
law 12336
subst 12327 6840 12324 12335 12337
refl 6834
law 12339
subst 12326 6834 12324 12338 12340
= 232 198
refl 6606
law 12343
subst 12342 153 5246 6005 12344
subst 12311 12324 6834 12341 12345
subst 12311 6834 6627 12317 12346
subst 12311 6627 12307 12323 12347
mp 12310 12314 12348
mp 12294 12309 12349
+ 151 17
+ 12351 1
= 12352 7333
imp 12353 89
all 12354
imp 12355 89
= 12286 12351
imp 12357 89
all 12358
imp 12359 89
+ 12250 117
= 12300 12361
imp 12362 89
all 12363
imp 12364 89
+ 12361 1
= 12366 5
imp 12367 89
all 12368
imp 12369 89
imp 12370 12304
imp 12365 12371
+ 12268 51
+ 12373 1
= 12374 17
imp 12375 89
all 12376
imp 12377 89
= 12374 5
imp 12379 89
all 12380
imp 12381 89
imp 113 12382
imp 12378 12383
all 12384
+ 153 5
spec 130 12307 1151
spec 12385 12386 12387
spec 12372 1859 12388
= 152 151
imp 12390 89
all 12391
imp 12392 89
+ 12250 1
= 12394 12250
imp 12395 89
all 12396
imp 12397 89
+ 12250 5
= 12300 12399
imp 12400 89
all 12401
imp 12402 89
imp 554 12403
imp 12398 12404
+ 12268 1
= 12406 12268
imp 12407 89
all 12408
imp 12409 89
+ 12268 17
+ 12411 1
+ 12268 5
= 12412 12413
imp 12414 89
all 12415
imp 12416 89
imp 113 12417
imp 12410 12418
all 12419
* 505 252
+ 12421 1
= 12422 117
imp 12423 89
all 12424
imp 12425 89
+ 12421 17
+ 12427 1
= 12428 140
imp 12429 89
all 12430
imp 12431 89
imp 113 12432
imp 12426 12433
all 12434
all 12435
spec 149 153 1151
spec 12436 153 12437
spec 12420 51 12438
spec 12405 5 12439
spec 97 153 1151
mp 12393 12440 12441
mp 231 12442 1151
mp 12360 12389 12443
= 12386 1859
= 12351 1
imp 12446 12370
spec 115 12386 1151
spec 12447 1859 12448
= 1 7333
subst 12450 1859 7672 7822 7820
+ 5246 5
spec 7523 5 7524
= 12351 42
refl 12386
law 12455
subst 12454 153 5246 6005 12456
subst 12446 12452 7672 12453 12457
subst 12446 7672 1859 12451 12458
mp 12445 12449 12459
mp 12356 12444 12460
mp 12290 12350 12461
mp 12249 12284 12462
= 2819 132
imp 12464 89
all 12465
imp 12466 89
= 12257 5471
imp 12468 89
all 12469
imp 12470 89
imp 126 12471
imp 12467 12472
= 3014 252
imp 12474 89
all 12475
imp 12476 89
= 12083 5119
imp 12478 89
all 12479
imp 12480 89
imp 113 12481
imp 12477 12482
all 12483
= 2153 117
imp 12485 89
all 12486
imp 12487 89
= 12154 153
imp 12489 89
all 12490
imp 12491 89
imp 113 12492
imp 12488 12493
all 12494
all 12495
spec 162 273 1151
spec 12496 17 12497
spec 12484 5 12498
spec 12473 1 12499
mp 226 12500 1151
mp 113 12501 1151
mp 12245 12463 12502
intro 12503
intro 12504
intro 12505
gen 12506
gen 12507
gen 12508
gen 12509
mp 244 12240 12510
intro 12511
spec 1150 1 1152
spec 6252 5 12513
spec 2080 1 2081
mp 113 12515 1151
mp 192 12516 1151
mp 191 12514 12517
mp 209 12518 1151
mp 3249 3250 12519
intro 12520
dne 12521
intro 12522
intro 12523
gen 12524
gen 12525
mp 220 12512 12526
intro 12527
mp 197 8792 1151
spec 224 1 1151
+ 221 5
= 12531 1
= 1 138
refl 140
law 12534
subst 12533 140 17 1151 12535
subst 4419 17 140 12536 4426
= 12531 133
+ 51 3005
+ 117 198
+ 132 6
= 1 12541
= 12541 1
+ 132 4771
= 12544 1
+ 51 2806
= 12546 227
spec 5010 1 5011
refl 9933
law 12549
subst 12547 118 3005 12548 12550
spec 9846 1 9847
subst 12545 9933 12539 12551 12552
= 12541 133
refl 12540
law 12555
subst 12554 198 227 7278 12556
subst 12543 9932 12539 12553 12557
subst 12542 12540 12539 12558 12556
+ 5415 1
+ 4752 5
= 12561 1
+ 4752 1
= 12563 9845
spec 6662 117 6663
spec 12564 1 12565
subst 12562 9933 12539 12551 12566
= 12531 13
refl 412
law 12569
subst 12568 273 5415 5641 12570
subst 12532 12560 12539 12567 12571
subst 12532 12539 12540 12559 12572
subst 12538 198 5 8031 12573
subst 12532 140 17 12537 12574
mp 6247 12530 12575
intro 12576
mp 226 1151 12577
intro 12578
gen 12579
mp 201 12529 12580
intro 12581
dne 12582
mp 6250 1151 12583
intro 12584
= 117 118
= 1 5627
refl 7234
law 12588
subst 12587 7234 17 7648 12589
subst 12586 0 1 8799 12590
subst 11434 25 5 1151 12591
mp 37 1151 12592
intro 12593
dne 12594
mp 6250 1151 12595
intro 12596
mp 197 12585 12597
intro 12598
dne 12599
mp 6250 1151 12600
intro 12601
gen 12602
mp 112 1151 12603
intro 12604
dne 12605
intro 12606
intro 12607
gen 12608
gen 12609
mp 216 12528 12610
intro 12611
imp 191 89
= 8 173
imp 12614 89
all 12615
imp 12616 89
imp 12613 12617
all 12618
imp 211 12619
all 12620
imp 102 89
imp 12622 8827
all 12623
ind 211
mp 102 1151 6258
intro 12626
dne 12627
intro 12628
gen 12629
mp 12624 12625 12630
= 25 273
imp 12632 89
all 12633
imp 12634 89
spec 180 1 1151
spec 179 17 12636
imp 8889 806
spec 12638 1 1151
= 222 6
imp 12640 89
all 12641
imp 12642 89
imp 982 12643
spec 180 17 1151
spec 12644 1 12645
mp 126 12646 1151
subst 1147 198 5 8031 12647
mp 6250 1151 12648
intro 12649
mp 769 12639 12650
mp 761 12637 12651
subst 8885 198 5 8031 12652
mp 12635 1151 12653
intro 12654
gen 12655
mp 201 12529 12656
intro 12657
dne 12658
mp 12617 1151 12659
intro 12660
spec 102 6 1151
subst 8810 0 1 8799 12662
mp 12617 1151 12663
intro 12664
mp 197 12661 12665
intro 12666
dne 12667
intro 12668
gen 12669
intro 12670
gen 12671
mp 12621 12631 12672
mp 212 12612 12673
intro 12674
= 198 0
imp 12676 89
= 6 198
imp 12678 89
all 12679
imp 12680 89
imp 12677 12681
imp 203 12682
all 12683
= 0 0
imp 12685 89
= 0 198
imp 12687 89
all 12688
imp 12689 89
imp 12686 12690
ind 203
mp 12685 1151 10449
intro 12693
dne 12694
intro 12695
mp 12691 12692 12696
= 198 198
spec 12679 1 1151
refl 198
law 12700
mp 12698 12699 12701
intro 12702
intro 12703
intro 12704
gen 12705
mp 12684 12697 12706
mp 204 12675 12707
intro 12708
mp 191 12514 1151
spec 115 1 1151
spec 114 5 12711
subst 2115 5 1 1151 2117
mp 6507 12712 12713
mp 209 12710 12714
mp 3249 3250 12715
intro 12716
intro 12717
gen 12718
gen 12719
mp 195 12709 12720
intro 12721
nz 1
law 12723
+ 5 198
= 12725 7232
+ 1 6
= 12727 7264
= 6 0
imp 12728 12729
+ 1 173
= 12731 13
= 173 5
imp 12732 12733
all 12734
spec 46 198 1151
spec 12735 0 12736
spec 12730 5 12737
+ 17 6
= 12739 1
= 1 7234
refl 7232
law 12742
subst 12741 7232 5 7238 12743
subst 7210 5 7232 12744 1151
+ 17 4771
= 12746 1
spec 9793 1 9794
subst 12747 6106 7207 7218 12748
= 12739 25
refl 12725
law 12751
subst 12750 198 227 7278 12752
subst 12740 6105 7207 12749 12753
subst 12740 7207 7 7253 12754
subst 12740 7 7232 12745 12755
mp 12726 12738 12756
mp 12676 12724 12757
mp 89 1151 12758
intro 12759
gen 12760
mp 184 1151 12761
intro 12762
dne 12763
intro 12764
gen 12765
mp 187 12722 12766
intro 12767
spec 9102 1 1151
+ 273 5
= 12770 198
= 1 140
refl 25
law 12773
subst 12772 25 5 1151 12774
subst 2115 5 25 12775 2117
= 12770 1
+ 51 42
s 25
= 1 9780
= 9780 1
+ 42 51
= 9787 1
+ 1 7211
spec 6107 17 6109
+ 1 7229
= 9796 8
refl 12786
law 12788
subst 12787 7229 7211 7643 12789
+ 9783 1
= 12791 4861
spec 22 17 4551
spec 12792 51 12793
subst 12783 12786 12784 12790 12794
subst 12783 12784 12778 12785 12795
s 42
= 1 9787
+ 42 0
s 12799
= 9812 198
add0 42
law 12802
refl 12800
law 12804
subst 12801 12799 42 12803 12805
addS 42 0
law 12807
subst 12783 12800 12797 12806 12808
refl 12782
law 12810
subst 12798 12782 12797 12809 12811
= 9780 198
spec 3006 1 3007
refl 12779
law 12815
subst 12813 25 42 12814 12816
subst 12781 12797 12782 12812 12817
subst 12781 12782 12778 12796 12818
subst 12780 12779 12778 12819 12816
+ 5415 5
= 12821 1
= 9838 227
refl 7220
law 12824
subst 12823 25 42 12814 12825
= 12560 9933
spec 6662 17 6663
spec 12827 1 12828
subst 12822 7220 12778 12826 12829
= 12770 13
refl 174
law 12832
subst 12831 173 7211 7658 12833
subst 12777 7219 12778 12830 12834
subst 12777 12778 12779 12820 12835
subst 12771 25 5 12776 12836
mp 175 12769 12837
intro 12838
mp 9104 1151 12839
intro 12840
gen 12841
mp 112 1151 12842
intro 12843
dne 12844
intro 12845
gen 12846
gen 12847
mp 181 12768 12848
intro 12849
spec 135 1 1151
+ 118 5
= 12852 18
= 5338 118
= 2806 117
imp 12854 12855
= 2667 8
= 2666 5
imp 12857 12858
all 12859
spec 40 118 1151
spec 12860 17 12861
spec 12856 5 12862
+ 2806 17
= 12864 1
+ 1 9783
+ 138 5
= 1 12867
= 12867 1
+ 9788 5
= 12870 1
+ 5 3005
spec 32 117 4879
+ 17 2806
= 12874 25
refl 4861
law 12876
subst 12875 118 3005 12548 12877
spec 9804 1 9805
subst 12871 4861 12872 12878 12879
subst 12871 12872 12866 12873 12880
= 12867 13
refl 164
law 12883
subst 12882 140 9783 9828 12884
subst 12869 12791 12866 12881 12885
subst 12868 164 12866 12886 12884
+ 3005 5
+ 5 132
+ 12889 17
= 12890 1
+ 1 140
+ 5 138
= 12893 8
refl 12892
law 12895
subst 12894 140 9783 9828 12896
+ 12889 1
= 12898 5031
spec 22 117 4551
spec 12899 5 12900
subst 12891 12892 12866 12897 12901
= 12864 42
refl 12852
law 12904
subst 12903 118 3005 12548 12905
subst 12865 12888 12866 12902 12906
subst 12865 12866 164 12887 12907
subst 12865 164 18 1151 12908
mp 12853 12863 12909
mp 119 12851 12910
intro 12911
mp 137 1151 12912
intro 12913
gen 12914
mp 167 1151 12915
intro 12916
dne 12917
intro 12918
gen 12919
gen 12920
gen 12921
mp 172 12850 12922
intro 12923
= 12394 151
imp 12925 89
all 12926
imp 12927 89
= 12406 12250
imp 12929 89
all 12930
imp 12931 89
+ 5246 5117
+ 12250 12933
= 12934 151
spec 12930 12933 1151
+ 5271 64
+ 12268 12937
= 12938 5764
= 1 4388
refl 898
law 12941
subst 12940 898 132 1151 12942
subst 3904 132 898 12943 3906
* 4388 5
+ 5271 12945
+ 12268 12946
* 4388 1
= 12947 12948
= 1 2806
refl 118
law 12951
subst 12950 118 17 1151 12952
subst 4419 17 118 12953 4426
= 12947 1
+ 5246 5386
+ 4432 12956
+ 64 12957
* 898 118
* 4388 2806
= 1 12960
= 12960 1
+ 5 252
* 12963 3005
+ 17 468
* 12965 12889
= 12966 1
+ 64 5246
+ 4432 5386
+ 12968 12969
+ 5270 5271
* 132 468
+ 4451 12972
+ 12971 12973
= 12974 1
+ 5246 12969
+ 64 12976
+ 5271 12973
+ 5270 12978
= 12979 5289
+ 5271 4478
+ 4451 6647
= 12981 12982
spec 7702 4432 7703
spec 12983 5386 12984
refl 12977
law 12986
subst 12980 12976 12957 12985 12987
+ 12971 1
+ 5270 6647
= 12989 12990
spec 5406 5246 5407
spec 12991 12969 12992
subst 12975 12977 12958 12988 12993
* 5 3005
* 252 3005
+ 12995 12996
* 17 12889
* 468 12889
+ 12998 12999
= 13000 1
+ 12968 12996
+ 12971 12999
= 13003 12989
= 12999 1
+ 4768 12250
+ 5090 12268
= 13007 1
+ 4432 12250
+ 4451 12268
= 13010 4478
spec 5097 117 5098
refl 13009
law 13013
subst 13011 12250 5386 13012 13014
+ 1 12268
= 13007 13016
refl 13006
law 13018
subst 13017 4768 4432 5099 13019
subst 13008 13009 12969 13015 13020
* 468 8
+ 5090 5096
= 13022 13023
* 505 8
* 505 5
+ 13026 7846
= 13025 13027
all 13028
spec 74 252 1151
spec 13029 1 13030
spec 13024 117 13031
subst 13005 13006 12969 13021 13032
refl 13002
law 13034
subst 13004 12996 12969 13033 13035
+ 1 12999
= 13000 13037
= 12998 1
+ 59 5246
+ 69 5271
= 13041 7522
refl 13040
law 13043
subst 13042 59 64 6707 13044
spec 4620 1 4621
spec 72 117 13046
subst 13039 13040 12968 13045 13047
refl 12997
law 13049
subst 13038 12995 12968 13048 13050
subst 13001 13002 12970 13036 13051
* 12965 1
+ 70 5096
= 13053 13054
* 140 1
+ 646 59
= 13056 13057
all 13058
spec 80 5 1151
spec 13059 252 13060
spec 13055 3005 13061
subst 12967 12997 12970 13052 13062
subst 12967 12970 12958 12994 13063
* 12963 118
* 12965 2806
= 13066 13053
refl 13065
law 13068
subst 13067 118 3005 12548 13069
* 1 2806
= 12960 13071
spec 4714 5 4715
refl 12959
law 13074
subst 13072 898 12963 13073 13075
subst 12962 13065 12964 13070 13076
subst 12962 12964 12958 13064 13077
subst 12961 12959 12958 13078 13075
+ 4432 5246
+ 64 13080
+ 5386 13081
+ 4451 5271
+ 5270 13083
+ 12972 13084
= 13085 1
+ 5386 13080
+ 64 13087
+ 12972 13083
+ 5270 13089
= 13090 5289
= 13089 1
+ 5386 5246
+ 4432 13093
+ 12972 5271
+ 4451 13095
= 13096 4478
+ 12972 1
+ 1 12972
= 13098 13099
spec 15 5386 1151
spec 13100 5246 13101
refl 13094
law 13103
subst 13097 13093 12956 13102 13104
+ 12972 4478
+ 4451 13098
= 13106 13107
* 252 505
+ 13109 8
+ 13109 1
+ 5 13111
= 13110 13112
all 13113
spec 34 5386 1151
spec 13114 4432 13115
spec 13108 5246 13116
subst 13092 13094 12957 13105 13117
refl 13088
law 13119
subst 13091 13087 12957 13118 13120
+ 12972 5289
+ 5270 13098
= 13122 13123
spec 13114 64 13115
spec 13124 13080 13125
subst 13086 13088 12958 13121 13126
* 898 1
+ 5246 13128
+ 5386 13129
+ 12972 12946
= 13131 13098
= 12946 1
+ 64 4432
+ 5246 13134
+ 5270 4451
+ 5271 13136
= 13137 1
+ 5246 4432
+ 64 13139
+ 5271 4451
+ 5270 13141
= 13142 5289
spec 7523 4432 7524
refl 13140
law 13145
subst 13143 13139 13080 13144 13146
+ 5271 5289
= 13148 12990
spec 7702 64 7703
spec 13149 4432 13150
subst 13138 13140 13081 13147 13151
= 12946 6647
= 12945 1
* 12963 1
* 12965 5
= 13156 1
+ 59 4768
+ 69 5090
= 13159 1
+ 64 4768
+ 5270 5090
= 13162 5289
refl 13161
law 13164
subst 13163 4768 4432 5099 13165
= 13159 5103
refl 13158
law 13168
subst 13167 59 64 6707 13169
subst 13160 13161 13134 13166 13170
spec 13055 1 13061
subst 13157 13158 13134 13171 13172
= 12945 64
refl 13128
law 13175
subst 13174 898 12963 13073 13176
subst 13154 13155 13134 13173 13177
refl 13129
law 13179
subst 13153 13128 13134 13178 13180
subst 13133 13135 13081 13152 13181
refl 13130
law 13183
subst 13132 13129 13081 13182 13184
+ 1 12946
= 12947 13186
+ 12250 13129
refl 13188
law 13189
subst 13187 12250 5386 13012 13190
subst 12955 13130 13082 13185 13191
subst 12955 13082 12958 13127 13192
subst 12955 12958 12959 13079 13193
subst 12949 118 17 12954 13194
subst 12939 898 132 12944 13195
mp 12935 12936 13196
intro 13197
mp 12932 1151 13198
intro 13199
gen 13200
mp 121 1151 13201
intro 13202
dne 13203
mp 12928 1151 13204
intro 13205
gen 13206
mp 136 1151 13207
intro 13208
dne 13209
intro 13210
intro 13211
gen 13212
gen 13213
gen 13214
gen 13215
mp 163 12924 13216
intro 13217
+ 9766 1
= 13219 138
imp 13220 89
all 13221
imp 13222 89
+ 668 1
= 13224 9766
imp 13225 89
all 13226
imp 13227 89
+ 9766 8
= 13229 138
spec 13226 8 1151
+ 668 18
= 13232 3005
+ 4388 1
= 13232 13234
= 13232 1
+ 5 9873
+ 1 13237
+ 898 118
+ 4388 2806
= 1 13240
= 13240 1
+ 12963 3005
+ 12965 12889
= 13244 1
+ 1 9873
+ 5 13246
spec 32 9873 4879
+ 252 3005
+ 5 13249
+ 468 12889
+ 17 13251
= 13252 25
= 13251 1
+ 1 9766
+ 5 668
= 13256 8
spec 4714 117 4715
refl 13255
law 13259
subst 13257 9766 9873 13258 13260
+ 468 8
+ 5 2728
= 13262 13263
+ 505 8
+ 5 2743
= 13265 13266
all 13267
spec 34 252 1151
spec 13268 1 13269
spec 13264 117 13270
subst 13254 13255 13246 13261 13271
refl 13250
law 13273
subst 13253 13249 13246 13272 13274
+ 12965 1
+ 17 2728
= 13276 13277
spec 4508 252 4509
spec 13278 3005 13279
subst 13245 13250 13247 13275 13280
subst 13245 13247 13238 13248 13281
+ 12963 118
+ 12965 2806
= 13284 13276
refl 13283
law 13286
subst 13285 118 3005 12548 13287
+ 1 2806
= 13240 13289
refl 13239
law 13291
subst 13290 898 12963 13073 13292
subst 13242 13283 13243 13288 13293
subst 13242 13243 13238 13282 13294
subst 13241 13239 13238 13295 13292
+ 9873 13
+ 132 468
+ 13298 4561
= 13299 1
+ 1 12963
+ 117 13301
+ 5 12965
+ 132 13303
= 13304 1
+ 117 12963
+ 1 13306
+ 132 12965
+ 5 13308
= 13309 8
+ 132 25
= 13311 9803
spec 5022 5 5023
spec 13312 252 13313
refl 13307
law 13315
subst 13310 13306 13237 13314 13316
spec 5032 12963 5033
subst 13305 13307 13238 13317 13318
+ 252 13
+ 117 13320
+ 468 4561
+ 132 13322
= 13323 133
= 13322 1
+ 1 898
+ 5 4388
= 13327 8
refl 13326
law 13329
subst 13328 898 12963 13073 13330
spec 13264 5 13270
subst 13325 13326 13301 13331 13332
refl 13321
law 13334
subst 13324 13320 13301 13333 13335
+ 13298 1
+ 132 2728
= 13337 13338
+ 898 1
= 13340 5019
all 13341
spec 23 117 1151
spec 13342 252 13343
spec 13339 13 13344
subst 13300 13321 13302 13336 13345
subst 13300 13302 13238 13319 13346
+ 9873 8
+ 13298 18
= 13349 13337
refl 13348
law 13351
subst 13350 8 13 4821 13352
+ 1 18
= 13232 13354
refl 13229
law 13356
subst 13355 9766 9873 13258 13357
subst 13236 13348 13297 13353 13358
subst 13236 13297 13238 13347 13359
subst 13236 13238 13239 13296 13360
subst 13235 118 17 12954 13361
subst 13233 898 132 12944 13362
mp 13230 13231 13363
intro 13364
mp 13228 1151 13365
intro 13366
gen 13367
mp 121 1151 13368
intro 13369
dne 13370
mp 13223 1151 13371
intro 13372
gen 13373
mp 136 1151 13374
intro 13375
dne 13376
intro 13377
intro 13378
gen 13379
gen 13380
gen 13381
gen 13382
mp 150 13218 13383
intro 13384
= 5030 17
spec 10536 8 1151
+ 252 18
= 13388 1
= 13388 13
= 1 2666
subst 13391 2806 117 1151 2813
refl 117
law 13393
subst 6445 117 2806 13392 13394
+ 1 12889
+ 2666 5
= 1 13397
= 13397 1
+ 3002 5
= 13400 1
+ 5 4555
spec 32 132 4879
+ 17 898
= 13404 25
spec 4786 1 4787
refl 5031
law 13407
subst 13405 133 4555 13406 13408
+ 3002 1
+ 17 2716
= 13410 13411
spec 4508 132 4509
spec 13412 1 13413
subst 13401 5031 13402 13409 13414
subst 13401 13402 13396 13403 13415
= 13397 13
spec 4786 5 4787
refl 5338
law 13419
subst 13417 2806 12889 13418 13420
subst 13399 12898 13396 13416 13421
subst 13398 5338 13396 13422 13420
+ 132 13
+ 252 4561
= 13425 1
+ 5 2666
= 13427 8
refl 13289
law 13429
subst 13428 2806 12889 13418 13430
all 13264
spec 34 132 1151
spec 13432 1 13433
spec 5021 5 13434
subst 13426 13289 13396 13431 13435
= 13388 2716
refl 5030
law 13438
subst 13437 8 13 4821 13439
subst 13389 13424 13396 13436 13440
subst 13389 13396 5338 13423 13441
subst 13390 2806 117 13395 13442
subst 13389 118 17 12954 13443
mp 13386 13387 13444
intro 13445
mp 10538 1151 13446
intro 13447
gen 13448
mp 121 1151 13449
intro 13450
dne 13451
mp 4052 1151 13452
intro 13453
gen 13454
mp 121 1151 13455
intro 13456
dne 13457
intro 13458
intro 13459
gen 13460
gen 13461
gen 13462
mp 131 13385 13463
intro 13464
= 7232 1
spec 111 0 1151
= 7234 1
subst 13468 5 1 1151 7238
mp 13466 13467 13469
intro 13470
intro 13471
gen 13472
gen 13473
mp 116 13465 13474
intro 13475
= 7259 198
spec 105 51 1151
= 1 6
subst 13479 198 227 7278 12701
subst 7263 227 198 13480 7261
mp 13477 13478 13481
intro 13482
gen 13483
mp 108 13476 13484
intro 13485
spec 100 1 1151
spec 3 1 1151
mp 3 13487 13488
intro 13489
gen 13490
mp 103 13486 13491
intro 13492
= 7264 1
spec 95 0 1151
mp 13494 13495 7268
intro 13496
gen 13497
mp 98 13493 13498
intro 13499
spec 90 51 1151
mp 53 13501 4665
intro 13502
gen 13503
mp 93 13500 13504
intro 13505
* 69 198
* 5 198
* 17 13508
= 13507 13509
imp 84 13510
all 13511
* 59 0
* 1 0
* 5 13514
= 13513 13515
ind 84
* 69 0
= 13518 1
* 5 0
= 10464 70
= 1 13520
mul0 1
law 13523
refl 13514
law 13525
subst 13522 13514 0 13524 13526
refl 13520
law 13528
subst 13521 0 13514 13527 13529
= 1 10464
mul0 5
law 13532
subst 13531 13520 0 13533 13529
subst 8793 13520 13515 13530 13534
mul0 59
law 13536
subst 13519 0 13515 13535 13537
mp 13516 13517 13538
* 791 6
= 13540 1
+ 82 69
* 791 5
+ 13543 791
= 13544 1
+ 83 69
+ 7954 791
= 13547 1
+ 59 5
* 17 13549
+ 69 17
* 117 13551
= 13552 646
* 17 6
= 1 13554
mulS 5 1
law 13556
refl 13508
law 13558
subst 13555 13508 13549 13557 13559
refl 13550
law 13561
subst 13553 13549 13508 13560 13562
= 1 13552
+ 69 1
* 117 13565
+ 7954 646
= 13566 13567
spec 5474 59 5475
spec 13568 5 13569
subst 13564 13550 13546 13570 13562
subst 13548 13550 13509 13563 13571
= 13544 7012
refl 13542
law 13574
subst 13573 82 83 1151 13575
subst 13545 13546 13509 13572 13576
mulS 69 1
law 13578
subst 13541 13542 13509 13577 13579
intro 13580
gen 13581
mp 13512 13539 13582
gen 13583
gen 13584
mp 87 13506 13585
intro 13586
+ 117 17
* 13588 5
= 13589 1
* 1 18
* 5 13588
= 13592 1
+ 6615 64
+ 5246 5270
= 13595 1
+ 70 64
+ 153 5270
= 13598 10415
spec 66 1 1151
spec 65 5 13600
refl 13597
law 13602
subst 13599 64 59 13601 13603
+ 1 5270
= 13595 13605
spec 65 17 13600
refl 13594
law 13608
subst 13606 6615 70 13607 13609
subst 13596 13597 77 13604 13610
spec 9990 5 9991
subst 13593 13594 77 13611 13612
* 13588 1
* 1 13588
= 13614 13615
spec 66 18 1151
spec 13616 1 13617
subst 13590 13591 77 13613 13618
gen 13619
gen 13620
gen 13621
mp 81 13587 13622
intro 13623
* 17 12725
* 17 198
+ 69 13626
= 13625 13627
imp 72 13628
all 13629
* 5 7264
+ 59 13520
= 13631 13632
ind 72
* 17 7232
= 13635 1
= 69 1
+ 59 0
+ 69 0
= 13639 13565
refl 13638
law 13641
subst 13640 0 13520 13534 13642
= 1 13639
add0 59
law 13645
subst 13644 13638 59 13646 13642
subst 13637 13638 13632 13643 13647
= 13635 70
refl 13631
law 13650
subst 13649 7264 1 7268 13651
subst 13636 59 13632 13648 13652
mp 13633 13634 13653
* 117 12739
= 13655 1
* 17 9
s 18
* 117 13658
= 13659 1
+ 68 17
* 117 18
+ 13662 117
= 13663 1
+ 71 17
+ 791 153
+ 13666 117
= 13667 1
+ 70 17
+ 69 13669
+ 153 117
+ 791 13671
+ 791 1
= 13672 13673
* 117 6
= 1 13675
mulS 17 1
law 13677
refl 13626
law 13679
subst 13676 13626 13669 13678 13680
refl 13670
law 13682
subst 13674 13669 13626 13681 13683
+ 13666 1
+ 791 10415
= 13685 13686
+ 5241 5
+ 13688 1
+ 5241 8
= 13689 13690
all 13691
spec 23 69 1151
spec 13692 70 13693
spec 13687 17 13694
subst 13668 13670 13627 13684 13695
= 13663 3005
refl 13661
law 13698
subst 13697 68 71 1151 13699
subst 13664 13665 13627 13696 13700
mulS 17 8
law 13702
subst 13660 13661 13627 13701 13703
= 13655 646
addS 5 1
law 13706
refl 13625
law 13708
subst 13705 12725 9 13707 13709
subst 13656 13657 13627 13704 13710
intro 13711
gen 13712
mp 13630 13654 13713
gen 13714
gen 13715
mp 75 13624 13716
intro 13717
= 13508 11098
imp 65 13719
all 13720
= 13514 48
ind 65
= 13520 1
* 0 5
= 1 13725
spec 49 1 1151
refl 48
law 13728
subst 13726 48 0 13727 13729
subst 13724 0 48 13730 13524
mp 13722 13723 13731
= 13554 1
= 13551 1
+ 64 5
= 1 2096
spec 62 1 1151
spec 61 5 13737
refl 11098
law 13739
subst 13736 11098 13735 13738 13740
= 13551 42
refl 13549
law 13743
subst 13742 59 64 1151 13744
subst 13734 13735 11098 13741 13745
subst 13733 13549 11098 13746 13557
intro 13747
gen 13748
mp 13721 13732 13749
gen 13750
mp 67 13718 13751
intro 13752
* 6 198
+ 13508 198
= 13754 13755
imp 61 13756
all 13757
+ 13514 0
= 11239 13759
ind 61
= 11243 1
+ 13520 0
= 1 13763
add0 13514
law 13765
refl 13759
law 13767
subst 13764 13759 13514 13766 13768
subst 8793 13514 13759 13769 13527
subst 13762 0 13759 13770 11247
mp 13760 13761 13771
* 173 6
= 13773 1
+ 389 173
= 13775 1
+ 60 6
+ 69 5
+ 13778 173
= 13779 1
+ 60 5
s 13781
+ 13778 17
s 13783
= 13784 1
+ 13549 1
s 13786
+ 13551 5
s 13788
= 13789 1
+ 13549 198
+ 13551 6
= 13792 12727
refl 13791
law 13794
subst 13793 13549 13508 13560 13795
= 1 13792
addS 13549 1
law 13798
subst 13797 13791 13787 13799 13795
subst 13790 13791 13755 13796 13800
= 13784 198
+ 13778 1
+ 13565 5
= 13803 13804
+ 881 1
+ 13673 5
= 13806 13807
all 13808
spec 29 59 1151
spec 13809 1 13810
spec 13805 5 13811
refl 13782
law 13813
subst 13802 13781 13786 13812 13814
subst 13785 13787 13755 13801 13815
addS 60 5
law 13817
subst 13780 13782 13755 13816 13818
= 13775 12731
subst 13820 58 60 1151 11367
subst 13776 13777 13755 13819 13821
mulS 6 1
law 13823
subst 13774 11365 13755 13822 13824
intro 13825
gen 13826
mp 13758 13772 13827
gen 13828
mp 63 13753 13829
intro 13830
* 51 198
= 13832 198
imp 56 13833
all 13834
* 51 0
= 13836 0
ind 56
mul0 51
law 13839
mp 13837 13838 13840
* 51 6
= 13842 1
+ 55 51
+ 370 51
= 13845 1
+ 55 0
s 13847
+ 370 0
s 13849
= 13850 1
s 55
= 371 198
refl 13852
law 13854
subst 13853 55 1 1151 13855
= 13850 198
add0 55
law 13858
refl 13848
law 13860
subst 13857 13847 55 13859 13861
subst 13851 13852 198 13856 13862
addS 55 0
law 13864
subst 13846 13848 198 13863 13865
mulS 51 1
law 13867
subst 13843 13844 198 13866 13868
intro 13869
gen 13870
mp 13835 13841 13871
mp 57 13831 13872
intro 13873
= 4603 1
+ 13514 1
+ 13520 5
= 13877 1
= 13877 13
refl 13876
law 13880
subst 13879 13514 0 13524 13881
subst 13878 2 1 13488 13882
mulS 1 0
law 13884
subst 13875 13876 1 13883 13885
gen 13886
mp 54 13874 13887
intro 13888
* 0 198
= 13890 0
imp 49 13891
all 13892
* 0 0
= 13894 0
ind 49
mul0 0
law 13897
mp 13895 13896 13898
* 0 6
= 13900 1
+ 48 0
+ 13725 0
= 13903 1
add0 48
law 13905
subst 13904 48 0 1151 13906
mulS 0 1
law 13908
subst 13901 13902 0 13907 13909
intro 13910
gen 13911
mp 13893 13899 13912
mp 50 13889 13913
intro 13914
= 118 25
imp 13916 10294
= 133 8
= 132 5
imp 13918 13919
all 13920
spec 40 17 1151
spec 13921 5 13922
spec 13917 1 13923
= 140 1
= 9783 1
spec 14 5 7260
subst 13926 13 8 13927 1151
subst 13925 42 8 13928 12814
mp 36 13924 13929
intro 13930
gen 13931
gen 13932
gen 13933
mp 47 13915 13934
intro 13935
+ 17 198
= 13937 12725
imp 13938 37
imp 38 13939
all 13940
= 7232 7264
imp 13942 109
ind 38
subst 13468 7264 1 7268 1151
subst 2077 7232 1 13945 12744
intro 13946
mp 13943 13944 13947
= 12779 9
inj 25 8
law 13950
= 9779 1
subst 13952 12725 9 13707 1151
= 1 9779
addS 17 1
law 13955
refl 13937
law 13957
subst 13954 13937 12779 13956 13958
subst 12781 13937 9 13953 13959
mp 13949 13951 13960
mp 36 1151 13961
intro 13962
intro 13963
gen 13964
mp 13941 13948 13965
gen 13966
gen 13967
mp 41 13936 13968
intro 13969
+ 117 18
= 13971 1
+ 13588 5
= 13973 1
+ 4561 1
+ 17 117
+ 13976 1
= 13977 5316
spec 4508 17 4509
spec 13978 1 13979
= 13973 13
spec 3006 5 3007
refl 19
law 13983
subst 13981 18 4561 13982 13984
subst 13974 13975 31 13980 13985
= 1 13973
+ 13588 1
= 13988 5315
spec 5340 5 5341
spec 13989 1 13990
subst 13987 19 20 13991 13984
subst 13972 19 31 13986 13992
gen 13993
gen 13994
gen 13995
mp 35 13970 13996
intro 13997
+ 17 13
+ 140 17
= 1 14000
spec 5340 1 5341
spec 4507 5 14002
refl 26
law 14004
subst 14001 26 13999 14003 14005
= 13971 118
refl 20
law 14008
subst 14007 8 13 4821 14009
subst 13972 13999 26 14006 14010
subst 13974 20 26 14011 13991
gen 14012
gen 14013
gen 14014
mp 30 13998 14015
intro 14016
+ 18 198
+ 17 12725
= 14018 14019
imp 21 14020
all 14021
+ 8 0
+ 5 7264
= 14023 14024
ind 21
+ 18 0
= 14027 1
= 18 25
= 1 7232
refl 7264
law 14031
subst 14030 7264 1 7268 14032
refl 8
law 14034
subst 14029 1 7264 14033 14035
add0 8
law 14037
subst 14028 8 14024 14036 14038
mp 14025 14026 14039
+ 13588 6
= 14041 1
s 19
s 13973
= 14044 1
s 20
s 13971
= 14047 1
+ 17 9
+ 117 13658
= 14050 118
= 1 12739
subst 14052 12725 9 13707 12752
refl 14049
law 14054
subst 14051 9 12725 14053 14055
= 1 14050
addS 17 8
law 14058
subst 14057 14049 14046 14059 14055
subst 14048 14049 14019 14056 14060
= 14044 198
refl 14043
law 14063
subst 14062 19 20 1151 14064
subst 14045 14046 14019 14061 14065
addS 18 1
law 14067
subst 14042 14043 14019 14066 14068
intro 14069
gen 14070
mp 14022 14040 14071
gen 14072
gen 14073
mp 24 14017 14074
intro 14075
= 12725 7202
imp 14 14077
all 14078
= 7264 2
ind 14
+ 0 5
= 1 14082
refl 2
law 14084
subst 14083 2 1 13488 14085
subst 13466 1 2 14086 7268
mp 14080 14081 14087
= 13658 1
s 13
= 1 7205
spec 11 1 1151
spec 10 5 14092
subst 14091 7202 14090 14093 7280
= 13658 198
refl 9
law 14096
subst 14095 8 13 1151 14097
subst 14089 14090 7202 14094 14098
subst 12740 9 7202 14099 13707
intro 14100
gen 14101
mp 14079 14088 14102
gen 14103
mp 16 14076 14104
intro 14105
+ 6 198
s 12725
= 14107 14108
imp 10 14109
all 14110
+ 198 0
= 14112 7265
ind 10
+ 6 0
= 14115 1
subst 12678 1 7264 14033 12701
add0 198
law 14118
subst 14116 198 7265 14117 14119
mp 14113 14114 14120
+ 173 6
= 14122 1
s 7
s 7208
= 14125 1
s 9
s 13658
= 14128 198
refl 14127
law 14130
subst 14129 9 12725 14053 14131
= 14125 198
refl 14124
law 14134
subst 14133 7 9 1151 14135
subst 14126 14127 14108 14132 14136
addS 6 1
law 14138
subst 14123 14124 14108 14137 14139
intro 14140
gen 14141
mp 14111 14121 14142
gen 14143
mp 12 14106 14144
intro 14145
+ 0 198
= 14147 198
imp 3 14148
all 14149
+ 0 0
= 14151 0
ind 3
add0 0
law 14154
mp 14152 14153 14155
+ 0 6
= 14157 1
s 2
s 14082
= 14160 198
refl 14159
law 14162
subst 14161 2 1 1151 14163
addS 0 1
law 14165
subst 14158 14159 198 14164 14166
intro 14167
gen 14168
mp 14150 14156 14169
mp 4 14146 14170"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
