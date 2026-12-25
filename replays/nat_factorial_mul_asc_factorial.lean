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
v n9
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
v n5
s 72
+ 73 3
v n7
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n10
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 68
all 109
all 110
s 39
+ 112 3
v n8
s 114
* 115 5
s 116
= 113 117
imp 118 9
all 119
imp 120 9
* 3 117
+ 122 39
= 13 123
imp 124 9
all 125
imp 126 9
imp 127 9
imp 121 128
imp 129 9
imp 130 9
imp 111 131
imp 132 9
imp 133 9
imp 22 134
imp 135 9
imp 136 9
all 137
imp 138 9
imp 139 9
all 140
imp 141 9
+ 1 3
+ 114 1
+ 144 75
= 143 145
imp 146 9
all 147
imp 148 9
+ 75 1
v n6
+ 150 151
= 143 152
imp 149 153
+ 145 3
= 155 1
imp 156 9
all 157
imp 158 9
= 3 0
imp 159 160
imp 161 9
imp 154 162
imp 163 9
= 31 75
imp 165 9
all 166
imp 167 9
= 5 0
imp 168 169
+ 75 3
= 171 5
imp 172 9
all 173
imp 174 9
+ 104 32
= 176 39
v n15
= 24 178
imp 179 9
all 180
imp 181 9
imp 182 68
all 183
all 184
v n13
s 186
* 187 5
s 188
= 113 189
imp 190 9
all 191
imp 192 9
* 3 189
+ 194 39
= 13 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 193 200
imp 201 9
imp 202 9
imp 185 203
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 24 114
imp 215 9
all 216
imp 217 9
imp 218 68
all 219
all 220
s 32
+ 222 3
s 151
* 224 5
s 225
= 223 226
imp 227 9
all 228
imp 229 9
* 3 226
+ 231 32
= 13 232
imp 233 9
all 234
imp 235 9
imp 236 9
imp 230 237
imp 238 9
imp 239 9
imp 221 240
imp 241 9
imp 242 9
imp 22 243
imp 244 9
imp 245 9
all 246
imp 247 9
imp 248 9
all 249
imp 250 9
* 5 3
* 252 72
= 253 13
imp 254 9
imp 251 255
imp 256 9
imp 257 9
imp 214 258
imp 259 9
imp 260 9
imp 103 261
imp 262 9
imp 263 9
imp 177 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 175 278
imp 279 9
imp 170 280
imp 281 9
imp 282 9
imp 164 283
imp 284 9
imp 285 9
all 286
imp 287 9
= 32 252
imp 289 9
imp 288 290
imp 291 9
imp 292 9
imp 142 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
+ 25 114
= 24 302
imp 303 9
all 304
imp 305 9
imp 306 68
all 307
all 308
+ 75 151
s 310
* 311 5
s 312
= 223 313
imp 314 9
all 315
imp 316 9
* 3 313
+ 318 32
= 13 319
imp 320 9
all 321
imp 322 9
imp 323 9
imp 317 324
imp 325 9
imp 326 9
imp 309 327
imp 328 9
imp 329 9
imp 22 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 335 9
all 336
imp 337 9
* 13 5
= 339 3
imp 338 340
imp 301 341
imp 103 342
all 343
all 344
all 345
all 346
all 347"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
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
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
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
imp 247 1139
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
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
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
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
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
imp 999 1215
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
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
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
imp 999 1285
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
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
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
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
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
imp 247 1394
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
= 633 1377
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
imp 247 1429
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
imp 999 1096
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
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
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
imp 247 1495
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
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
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
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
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
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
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
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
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
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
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
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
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
imp 638 1712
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
imp 843 315
all 1725
all 1726
= 736 17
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
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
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
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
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
imp 247 1812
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
= 892 127
imp 965 1288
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
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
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
imp 247 1940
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
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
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
imp 247 1999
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
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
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
+ 435 1
= 2139 583
imp 2140 89
all 2141
imp 2142 89
imp 2143 893
= 1104 435
imp 2145 89
all 2146
imp 2147 89
= 112 0
imp 2148 2149
imp 2150 89
imp 2144 2151
imp 2152 89
= 902 974
imp 2154 89
all 2155
imp 2156 89
+ 979 435
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 2165 89
imp 972 2166
imp 2167 89
imp 2168 89
imp 247 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
+ 903 1
= 2178 590
imp 2179 89
all 2180
imp 2181 89
imp 2182 191
+ 590 1
= 2184 761
imp 2185 89
all 2186
imp 2187 89
+ 894 112
= 2189 1035
v n16
= 169 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 286
all 2196
all 2197
s 1148
* 2199 5
s 2200
= 902 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 435
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 247 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 633 1122
imp 2227 89
all 2228
imp 2229 89
+ 1127 127
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 1118 2239
imp 2240 89
imp 2241 89
imp 247 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1618
imp 2251 89
imp 2252 89
imp 2226 2253
imp 2254 89
imp 2255 89
imp 2190 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2188 2270
imp 2271 89
imp 2183 2272
imp 2273 89
= 112 59
imp 2275 89
imp 2274 2276
imp 2277 89
imp 2278 89
imp 1820 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 736 905
imp 2288 89
all 2289
imp 2290 89
+ 910 112
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 901 2300
imp 2301 89
imp 2302 89
imp 247 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 69 1
imp 2311 2312
imp 2287 2313
imp 2177 2314
imp 2153 2315
imp 2143 2316
all 2317
all 2318
all 2319
all 2320
all 2321
all 2322
imp 446 201
imp 117 191
imp 2325 89
imp 2324 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
all 2331
all 2332
imp 201 2328
all 2334
all 2335
all 2336
= 302 892
imp 2338 89
all 2339
imp 2340 89
+ 112 17
= 302 2342
imp 2341 2343
+ 892 1
= 2345 51
imp 2346 89
all 2347
imp 2348 89
imp 2349 191
imp 2350 89
imp 2344 2351
imp 2352 89
imp 494 1461
= 1771 127
imp 1258 1823
imp 2356 89
imp 2357 89
imp 2355 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 121 2372
imp 2373 89
imp 2354 2374
imp 2375 89
imp 2376 89
imp 2353 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
all 2385
all 2386
= 18 112
imp 1770 2388
imp 132 1461
imp 2390 89
imp 2389 2391
imp 2392 89
imp 1770 443
imp 132 191
imp 2395 89
imp 2394 2396
imp 2397 89
imp 2398 104
imp 2393 2399
all 2400
all 2401
all 2402
all 2403
= 302 1686
imp 2405 89
all 2406
imp 2407 89
imp 2408 2338
+ 1686 1
= 2410 51
imp 2411 89
all 2412
imp 2413 89
imp 2414 191
imp 2415 89
imp 2409 2416
imp 2417 89
= 7 127
imp 2419 89
all 2420
imp 2421 89
= 17 0
imp 2422 2423
= 1467 127
* 59 583
= 2426 17
imp 2427 89
imp 999 2428
imp 2429 89
imp 2430 89
imp 1538 2431
imp 2432 89
imp 2433 89
imp 1258 2434
imp 2435 89
imp 2436 89
imp 2425 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 706 2451
imp 2452 89
imp 2424 2453
imp 2454 89
imp 2455 89
imp 2418 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2353 2376
imp 2461 2462
all 2463
all 2464
all 2465
all 2466
imp 2422 1461
imp 1258 1547
imp 2469 89
imp 2470 89
imp 2425 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 706 2485
imp 2486 89
imp 2468 2487
imp 2488 89
imp 2489 89
imp 2418 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 104
imp 2461 2496
all 2497
all 2498
all 2499
all 2500
+ 761 590
= 302 2502
imp 2503 89
all 2504
imp 2505 89
+ 590 583
= 302 2507
imp 2506 2508
+ 2502 1
= 2510 51
imp 2511 89
all 2512
imp 2513 89
imp 2514 191
imp 2515 89
imp 2509 2516
imp 2517 89
= 7 590
imp 2519 89
all 2520
imp 2521 89
imp 2522 1461
= 2184 5
imp 2524 89
all 2525
imp 2526 89
= 2189 127
imp 2250 1544
imp 2529 89
imp 2530 89
imp 1258 2531
imp 2532 89
imp 2533 89
imp 2528 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2527 2548
imp 2549 89
imp 2523 2550
imp 2551 89
imp 2552 89
imp 2518 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 2069
imp 2559 89
imp 2560 89
imp 1094 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
+ 583 435
= 302 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 2405
+ 2570 1
= 2576 51
imp 2577 89
all 2578
imp 2579 89
imp 2580 191
imp 2581 89
imp 2575 2582
imp 2583 89
= 7 435
imp 2585 89
all 2586
imp 2587 89
imp 2588 1461
= 2139 5
imp 2590 89
all 2591
imp 2592 89
+ 761 112
= 2594 127
= 633 1478
imp 2596 89
all 2597
imp 2598 89
+ 1483 127
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 1475 2608
imp 2609 89
imp 2610 89
imp 247 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 1544
imp 2620 89
imp 2621 89
imp 1258 2622
imp 2623 89
imp 2624 89
imp 2595 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2593 2639
imp 2640 89
imp 2589 2641
imp 2642 89
imp 2643 89
imp 2584 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 2130
imp 2104 2650
imp 2569 2651
all 2652
all 2653
all 2654
all 2655
all 2656
imp 2508 89
all 2658
imp 2659 89
imp 2660 2571
+ 2507 1
= 2662 51
imp 2663 89
all 2664
imp 2665 89
imp 2666 191
imp 2667 89
imp 2661 2668
imp 2669 89
= 7 583
imp 2671 89
all 2672
imp 2673 89
imp 2674 1461
= 1104 5
imp 2676 89
all 2677
imp 2678 89
= 1109 127
imp 1184 1544
imp 2681 89
imp 2682 89
imp 1258 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2679 2700
imp 2701 89
imp 2675 2702
imp 2703 89
imp 2704 89
imp 2670 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 2276
imp 2711 89
imp 2712 89
imp 965 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 736 435
imp 2722 89
all 2723
imp 2724 89
imp 2725 191
= 2139 112
imp 2727 89
all 2728
imp 2729 89
= 2594 583
imp 2619 1618
imp 2732 89
imp 2733 89
imp 1070 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2730 2751
imp 2752 89
imp 2726 2753
imp 2754 89
imp 2755 2276
imp 2756 89
imp 2757 89
imp 965 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2353 2766
imp 2721 2767
all 2768
all 2769
all 2770
all 2771
+ 794 761
= 169 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 286
all 2778
all 2779
s 2507
* 2781 5
s 2782
= 736 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 112
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2780 2797
imp 2798 89
imp 2799 89
imp 247 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
+ 2781 1
= 2809 583
imp 2810 89
all 2811
imp 2812 89
imp 2813 191
= 1104 2507
imp 2815 89
all 2816
imp 2817 89
+ 894 794
= 1109 2819
+ 1111 1148
= 169 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 286
all 2826
all 2827
+ 1119 1156
s 2829
* 2830 5
s 2831
= 902 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 435
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
imp 2845 89
imp 2828 2846
imp 2847 89
imp 2848 89
imp 247 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 2046
imp 2858 89
imp 2859 89
imp 2820 2860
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
imp 2818 2874
imp 2875 89
imp 2814 2876
imp 2877 89
imp 2878 2276
imp 2879 89
imp 2880 89
imp 1094 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 128 1686
imp 2890 89
all 2891
imp 2892 89
+ 112 127
= 2894 892
imp 2893 2895
= 2410 127
imp 2897 89
all 2898
imp 2899 89
imp 2900 1102
imp 2901 89
imp 2896 2902
imp 2903 89
= 2139 2570
imp 2905 89
all 2906
imp 2907 89
+ 127 435
= 2909 1686
imp 2908 2910
= 2576 435
imp 2912 89
all 2913
imp 2914 89
= 435 0
imp 2915 2916
imp 2917 89
imp 2911 2918
imp 2919 89
+ 844 1
= 2921 905
imp 2922 89
all 2923
imp 2924 89
+ 910 583
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 901 2934
imp 2935 89
imp 2936 89
imp 247 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
s 2502
+ 2946 1
= 2947 590
imp 2948 89
all 2949
imp 2950 89
imp 2951 191
= 2184 2502
imp 2953 89
all 2954
imp 2955 89
+ 1035 894
= 2189 2957
+ 2191 1111
= 169 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 286
all 2964
all 2965
+ 1148 1119
s 2967
* 2968 5
s 2969
= 902 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 435
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 89
imp 2966 2984
imp 2985 89
imp 2986 89
imp 247 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 2253
imp 2996 89
imp 2997 89
imp 2958 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 2956 3012
imp 3013 89
imp 2952 3014
imp 3015 89
imp 3016 2069
imp 3017 89
imp 3018 89
imp 1820 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
= 169 2819
imp 3028 89
all 3029
imp 3030 89
imp 3031 286
all 3032
all 3033
* 2946 5
s 3035
= 736 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 112
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3034 3050
imp 3051 89
imp 3052 89
imp 247 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 419 1
imp 3061 3062
imp 3027 3063
imp 2945 3064
imp 2920 3065
imp 2908 3066
+ 435 583
= 3068 2570
imp 2818 3069
= 2662 583
imp 3071 89
all 3072
imp 3073 89
= 583 0
imp 3074 3075
imp 3076 89
imp 3070 3077
imp 3078 89
= 1097 1045
imp 3080 89
all 3081
imp 3082 89
+ 1050 590
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 1042 3092
imp 3093 89
imp 3094 89
imp 247 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
s 2773
+ 3104 1
= 3105 761
imp 3106 89
all 3107
imp 3108 89
imp 3109 191
+ 761 1
= 3111 2773
imp 3112 89
all 3113
imp 3114 89
+ 1035 112
+ 1156 1035
= 3116 3117
v n17
+ 3119 2191
= 169 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 286
all 3125
all 3126
s 2821
* 3128 5
s 3129
= 902 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 435
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 89
imp 3127 3144
imp 3145 89
imp 3146 89
imp 247 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
= 633 2201
imp 3156 89
all 3157
imp 3158 89
+ 2206 127
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 2198 3168
imp 3169 89
imp 3170 89
imp 247 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 1618
imp 3180 89
imp 3181 89
imp 3155 3182
imp 3183 89
imp 3184 89
imp 3118 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3115 3199
imp 3200 89
imp 3110 3201
imp 3202 89
imp 3203 2276
imp 3204 89
imp 3205 89
imp 1538 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 169 2957
imp 3215 89
all 3216
imp 3217 89
imp 3218 286
all 3219
all 3220
* 3104 5
s 3222
= 736 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 112
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3221 3237
imp 3238 89
imp 3239 89
imp 247 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
* 127 5
= 3249 1
imp 3248 3250
imp 3214 3251
imp 3103 3252
imp 3079 3253
imp 2818 3254
all 3255
+ 583 590
= 3257 2507
imp 2956 3258
= 2510 590
imp 3260 89
all 3261
imp 3262 89
= 590 0
imp 3263 3264
imp 3265 89
imp 3259 3266
imp 3267 89
s 2819
+ 3269 1
= 3270 794
imp 3271 89
all 3272
imp 3273 89
imp 3274 191
+ 794 1
= 3276 2819
imp 3277 89
all 3278
imp 3279 89
+ 1156 112
= 3281 2829
v n18
+ 3283 3119
= 169 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 286
all 3289
all 3290
s 2959
* 3292 5
s 3293
= 902 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 435
= 17 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
imp 3307 89
imp 3291 3308
imp 3309 89
imp 3310 89
imp 247 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
= 169 3119
imp 3320 89
all 3321
imp 3322 89
imp 3323 286
all 3324
all 3325
s 1111
* 3327 5
s 3328
= 633 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 127
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
imp 3326 3343
imp 3344 89
imp 3345 89
imp 247 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 1618
imp 3355 89
imp 3356 89
imp 3319 3357
imp 3358 89
imp 3359 89
imp 3282 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3280 3374
imp 3375 89
imp 3275 3376
imp 3377 89
imp 3378 2276
imp 3379 89
imp 3380 89
imp 2619 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
= 169 3117
imp 3390 89
all 3391
imp 3392 89
imp 3393 286
all 3394
all 3395
* 3269 5
s 3397
= 736 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 112
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 3396 3412
imp 3413 89
imp 3414 89
imp 247 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 2312
imp 3389 3424
imp 1796 3425
imp 3268 3426
imp 2956 3427
all 3428
all 3429
= 1467 2502
imp 3115 3431
+ 2773 1
= 3433 761
imp 3434 89
all 3435
imp 3436 89
imp 3437 2149
imp 3438 89
imp 3432 3439
imp 3440 89
s 2957
+ 3442 1
= 3443 894
imp 3444 89
all 3445
imp 3446 89
imp 3447 191
+ 894 1
= 3449 2957
imp 3450 89
all 3451
imp 3452 89
+ 1119 112
= 3454 2967
v n19
+ 3456 3283
= 169 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 286
all 3462
all 3463
s 3120
* 3465 5
s 3466
= 902 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 435
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3464 3481
imp 3482 89
imp 3483 89
imp 247 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
= 169 3283
imp 3493 89
all 3494
imp 3495 89
imp 3496 286
all 3497
all 3498
s 2191
* 3500 5
s 3501
= 633 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 127
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3515 89
imp 3499 3516
imp 3517 89
imp 3518 89
imp 247 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 1618
imp 3528 89
imp 3529 89
imp 3492 3530
imp 3531 89
imp 3532 89
imp 3455 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3453 3547
imp 3548 89
imp 3448 3549
imp 3550 89
imp 3551 2276
imp 3552 89
imp 3553 89
imp 1184 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 169 2829
imp 3563 89
all 3564
imp 3565 89
imp 3566 286
all 3567
all 3568
* 3442 5
s 3570
= 736 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 112
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 89
imp 3569 3585
imp 3586 89
imp 3587 89
imp 247 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 2312
imp 3562 3597
imp 2177 3598
imp 3441 3599
imp 3115 3600
all 3601
all 3602
all 3603
= 2139 2819
imp 3605 89
all 3606
imp 3607 89
= 892 2773
imp 3608 3609
+ 2819 1
= 3611 435
imp 3612 89
all 3613
imp 3614 89
imp 3615 2149
imp 3616 89
imp 3610 3617
imp 3618 89
s 3117
+ 3620 1
= 3621 590
imp 3622 89
all 3623
imp 3624 89
imp 3625 191
= 2184 3117
imp 3627 89
all 3628
imp 3629 89
= 2189 2821
v n20
+ 3632 3456
= 169 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 286
all 3638
all 3639
s 3284
* 3641 5
s 3642
= 902 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 435
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3656 89
imp 3640 3657
imp 3658 89
imp 3659 89
imp 247 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 2253
imp 3669 89
imp 3670 89
imp 3631 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3630 3685
imp 3686 89
imp 3626 3687
imp 3688 89
imp 3689 2276
imp 3690 89
imp 3691 89
imp 1820 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
= 169 2967
imp 3701 89
all 3702
imp 3703 89
imp 3704 286
all 3705
all 3706
* 3620 5
s 3708
= 736 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 112
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3707 3723
imp 3724 89
imp 3725 89
imp 247 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 2312
imp 3700 3735
imp 2177 3736
imp 3619 3737
imp 3608 3738
all 3739
all 3740
all 3741
all 3742
hyp
spec 2322 892 3744
spec 3743 112 3745
spec 3604 127 3746
spec 3430 17 3747
spec 3256 5 3748
spec 3067 1 3749
spec 2891 127 3744
= 1 1686
+ 1 435
= 2139 3753
spec 15 127 3744
spec 3754 112 3755
refl 892
law 3757
subst 3752 892 2894 3756 3758
mp 2895 3751 3759
intro 3760
mp 2893 3750 3761
imp 2908 2890
imp 2915 191
imp 3764 89
imp 3763 3765
imp 3766 89
imp 2890 3767
= 8 2570
= 25 2507
imp 3770 89
all 3771
imp 3772 89
imp 3773 3769
= 2662 17
imp 3775 89
all 3776
imp 3777 89
imp 3778 191
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3769 3782
all 3783
spec 2336 892 3744
spec 3784 112 3785
spec 3768 127 3786
mp 2895 3787 3759
mp 2904 3762 3788
mp 1258 3789 3744
+ 435 51
+ 3791 127
= 302 3792
imp 3793 89
all 3794
imp 3795 89
+ 51 892
+ 127 51
+ 3798 112
= 3797 3799
imp 3796 3800
+ 3792 1
= 3802 51
imp 3803 89
all 3804
imp 3805 89
= 892 0
imp 3806 3807
imp 3808 89
imp 3801 3809
imp 3810 89
+ 761 51
+ 3812 590
= 302 3813
imp 3814 89
all 3815
imp 3816 89
+ 590 51
+ 3818 583
= 302 3819
imp 3817 3820
+ 3813 1
= 3822 51
imp 3823 89
all 3824
imp 3825 89
imp 3826 191
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 2553
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 2276
imp 3836 89
imp 3837 89
imp 1094 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
+ 794 51
+ 3847 761
= 302 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 3814
+ 3848 1
= 3854 51
imp 3855 89
all 3856
imp 3857 89
imp 3858 191
imp 3859 89
imp 3853 3860
imp 3861 89
= 7 761
imp 3863 89
all 3864
imp 3865 89
imp 3866 1461
= 3111 5
imp 3868 89
all 3869
imp 3870 89
= 3116 127
imp 3179 1544
imp 3873 89
imp 3874 89
imp 1258 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3871 3892
imp 3893 89
imp 3867 3894
imp 3895 89
imp 3896 89
imp 3862 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 2069
imp 3903 89
imp 3904 89
imp 1820 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 583 51
+ 3914 435
= 302 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 3793
+ 3915 1
= 3921 51
imp 3922 89
all 3923
imp 3924 89
imp 3925 191
imp 3926 89
imp 3920 3927
imp 3928 89
= 736 590
imp 3930 89
all 3931
imp 3932 89
imp 3933 191
= 2184 112
imp 3935 89
all 3936
imp 3937 89
= 2189 583
imp 1070 2253
imp 3940 89
imp 3941 89
imp 3939 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3934 3958
imp 3959 89
imp 3960 2069
imp 3961 89
imp 3962 89
imp 1820 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3929 3971
imp 3913 3972
+ 894 51
+ 3974 794
= 302 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 3849
+ 3975 1
= 3981 51
imp 3982 89
all 3983
imp 3984 89
imp 3985 191
imp 3986 89
imp 3980 3987
imp 3988 89
= 7 794
imp 3990 89
all 3991
imp 3992 89
imp 3993 1461
= 3276 5
imp 3995 89
all 3996
imp 3997 89
= 3281 127
imp 3354 1544
imp 4000 89
imp 4001 89
imp 1258 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3998 4019
imp 4020 89
imp 3994 4021
imp 4022 89
imp 4023 89
imp 3989 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 2276
imp 4030 89
imp 4031 89
imp 1538 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 3820 89
all 4041
imp 4042 89
imp 4043 3916
+ 3819 1
= 4045 51
imp 4046 89
all 4047
imp 4048 89
imp 4049 191
imp 4050 89
imp 4044 4051
imp 4052 89
= 736 761
imp 4054 89
all 4055
imp 4056 89
imp 4057 191
= 3111 112
imp 4059 89
all 4060
imp 4061 89
= 3116 583
imp 1070 3182
imp 4064 89
imp 4065 89
imp 4063 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4062 4080
imp 4081 89
imp 4058 4082
imp 4083 89
imp 4084 2276
imp 4085 89
imp 4086 89
imp 1538 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4053 4095
imp 4040 4096
all 4097
+ 1035 51
+ 4099 583
= 302 4100
imp 4101 89
all 4102
imp 4103 89
+ 3974 435
= 302 4105
imp 4104 4106
+ 4100 1
= 4108 51
imp 4109 89
all 4110
imp 4111 89
imp 4112 191
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 2705
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 2276
imp 4122 89
imp 4123 89
imp 965 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
+ 3812 112
= 302 4133
imp 4134 89
all 4135
imp 4136 89
+ 3818 17
= 302 4138
imp 4137 4139
+ 4133 1
= 4141 51
imp 4142 89
all 4143
imp 4144 89
imp 4145 191
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 2766
imp 4132 4150
all 4151
all 4152
spec 2771 3798 3744
spec 4153 112 4154
spec 4098 5 4155
spec 3973 892 4156
mp 3846 4157 3744
imp 3793 3929
= 8 3915
= 25 3819
imp 4161 89
all 4162
imp 4163 89
imp 4164 4160
= 4045 17
imp 4166 89
all 4167
imp 4168 89
imp 4169 191
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4160 4173
all 4174
spec 2336 3799 3744
spec 4175 51 4176
spec 4159 892 4177
+ 51 1686
= 4179 1
+ 51 2894
= 1 3792
= 3792 1
+ 51 127
+ 4184 112
+ 51 435
+ 4186 127
= 4187 1
= 4179 302
refl 3797
law 4190
subst 4189 892 2894 3756 4191
+ 4186 1
+ 51 2139
= 4193 4194
+ 51 5
+ 4196 1
+ 51 8
= 4197 4198
all 4199
spec 23 51 3744
spec 4200 127 4201
spec 4195 112 4202
subst 4188 3797 4181 4192 4203
+ 1 127
= 3792 4205
spec 3754 51 3755
refl 3799
law 4208
subst 4206 3798 4184 4207 4209
subst 4183 4185 4181 4204 4210
subst 4182 3799 4181 4211 4209
subst 4180 4181 3799 4212 4192
mp 3800 4178 4213
mp 3811 4158 4214
mp 2889 3790 4215
mp 2808 4216 3744
intro 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
intro 4225
imp 999 89
all 4227
spec 888 17 3744
= 633 583
imp 4230 89
all 4231
imp 4232 89
imp 4233 191
= 1104 127
imp 4235 89
all 4236
imp 4237 89
= 1109 590
imp 1796 2046
imp 4240 89
imp 4241 89
imp 4239 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4238 4256
imp 4257 89
imp 4234 4258
imp 4259 89
imp 4260 2069
imp 4261 89
imp 4262 89
imp 1094 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 2710 89
all 4272
= 302 2594
imp 4274 89
all 4275
imp 4276 89
+ 590 17
= 302 4278
imp 4277 4279
+ 2594 1
= 4281 51
imp 4282 89
all 4283
imp 4284 89
imp 4285 191
imp 4286 89
imp 4280 4287
imp 4288 89
imp 4289 2377
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
spec 2386 127 3744
spec 4297 112 4298
= 902 590
imp 4300 89
all 4301
imp 4302 89
imp 4303 191
= 2184 435
imp 4305 89
all 4306
imp 4307 89
= 2189 761
imp 1503 2253
imp 4310 89
imp 4311 89
imp 4309 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4308 4326
imp 4327 89
imp 4304 4328
imp 4329 89
= 435 59
imp 4331 89
imp 4330 4332
imp 4333 89
imp 4334 89
imp 1820 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
= 127 70
imp 4344 89
imp 4260 4345
imp 4346 89
imp 4347 89
imp 930 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
spec 4341 5 3744
spec 4351 1 3744
mp 965 3744 3744
+ 51 17
= 4357 1686
imp 2574 4358
imp 2580 2423
imp 4360 89
imp 4359 4361
imp 4362 89
imp 2522 2423
imp 2250 2431
imp 4365 89
imp 4366 89
imp 1258 4367
imp 4368 89
imp 4369 89
imp 2528 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 2527 4384
imp 4385 89
imp 4364 4386
imp 4387 89
imp 4388 89
imp 2518 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 2670 2704
imp 4394 4395
= 302 2773
imp 4397 89
all 4398
imp 4399 89
imp 4400 2503
= 3433 51
imp 4402 89
all 4403
imp 4404 89
imp 4405 191
imp 4406 89
imp 4401 4407
imp 4408 89
imp 3866 2423
imp 3179 2431
imp 4411 89
imp 4412 89
imp 1258 4413
imp 4414 89
imp 4415 89
imp 3872 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 3871 4430
imp 4431 89
imp 4410 4432
imp 4433 89
imp 4434 89
imp 4409 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 2518 2552
imp 4440 4441
all 4442
+ 894 127
= 302 4444
imp 4445 89
all 4446
imp 4447 89
= 302 1109
imp 4448 4449
+ 4444 1
= 4451 51
imp 4452 89
all 4453
imp 4454 89
imp 4455 191
imp 4456 89
imp 4450 4457
imp 4458 89
imp 4459 2456
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4449 89
all 4465
imp 4466 89
+ 761 17
= 302 4468
imp 4467 4469
+ 1109 1
= 4471 51
imp 4472 89
all 4473
imp 4474 89
imp 4475 191
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 2376
imp 4464 4480
all 4481
all 4482
spec 2466 435 3744
spec 4483 127 4484
spec 4443 1 4485
spec 4396 17 4486
mp 2710 4487 3744
mp 4363 4488 3744
mp 2755 3744 4489
imp 4409 3897
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 4332
imp 4496 89
imp 4497 89
imp 1820 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
= 302 2819
imp 4507 89
all 4508
imp 4509 89
imp 4510 4397
= 3611 51
imp 4512 89
all 4513
imp 4514 89
imp 4515 191
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 4024
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
= 583 59
imp 4525 89
imp 4524 4526
imp 4527 89
imp 4528 89
imp 1538 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 2558 4344
imp 930 4538
imp 4537 4539
= 302 2957
imp 4541 89
all 4542
imp 4543 89
imp 4544 4507
+ 2957 1
= 4546 51
imp 4547 89
all 4548
imp 4549 89
imp 4550 191
imp 4551 89
imp 4545 4552
imp 4553 89
= 7 894
imp 4555 89
all 4556
imp 4557 89
imp 4558 1461
= 3449 5
imp 4560 89
all 4561
imp 4562 89
= 3454 127
imp 3527 1544
imp 4565 89
imp 4566 89
imp 1258 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4572 89
all 4573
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
imp 4563 4584
imp 4585 89
imp 4559 4586
imp 4587 89
imp 4588 89
imp 4554 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 590 59
imp 4595 89
imp 4594 4596
imp 4597 89
imp 4598 89
imp 2619 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4495 4331
imp 1820 4608
imp 4607 4609
all 4610
= 302 3117
imp 4612 89
all 4613
imp 4614 89
imp 4615 4541
+ 3117 1
= 4617 51
imp 4618 89
all 4619
imp 4620 89
imp 4621 191
imp 4622 89
imp 4616 4623
imp 4624 89
= 7 1035
imp 4626 89
all 4627
imp 4628 89
imp 4629 1461
+ 1035 1
= 4631 5
imp 4632 89
all 4633
imp 4634 89
+ 1148 112
= 4636 127
= 169 3456
imp 4638 89
all 4639
imp 4640 89
imp 4641 286
all 4642
all 4643
s 3119
* 4645 5
s 4646
= 633 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 127
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
imp 4660 89
imp 4644 4661
imp 4662 89
imp 4663 89
imp 247 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 1544
imp 4673 89
imp 4674 89
imp 1258 4675
imp 4676 89
imp 4677 89
imp 4637 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4635 4692
imp 4693 89
imp 4630 4694
imp 4695 89
imp 4696 89
imp 4625 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 2069
imp 4703 89
imp 4704 89
imp 1184 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4524 2130
imp 1538 4714
imp 4713 4715
all 4716
all 4717
+ 1119 590
= 302 4719
imp 4720 89
all 4721
imp 4722 89
+ 1156 583
= 302 4724
imp 4723 4725
+ 4719 1
= 4727 51
imp 4728 89
all 4729
imp 4730 89
imp 4731 191
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 2553
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 2069
imp 4741 89
imp 4742 89
imp 1094 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
+ 1035 435
= 302 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 4445
+ 4752 1
= 4758 51
imp 4759 89
all 4760
imp 4761 89
imp 4762 191
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 2644
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 2130
imp 2104 4772
imp 4751 4773
all 4774
all 4775
all 4776
spec 2656 435 3744
spec 4777 127 4778
spec 4718 112 4779
spec 4611 5 4780
spec 4540 1 4781
mp 4506 4782 3744
mp 965 4783 3744
mp 2710 4784 3744
mp 2275 4490 4785
intro 4786
mp 2757 4356 4787
intro 4788
mp 2760 4355 4789
intro 4790
mp 4353 4354 4791
intro 4792
mp 4343 3744 4793
intro 4794
gen 4795
mp 4273 4299 4796
intro 4797
dne 4798
mp 4271 3744 4799
intro 4800
gen 4801
mp 4228 4229 4802
intro 4803
dne 4804
intro 4805
intro 4806
gen 4807
gen 4808
gen 4809
gen 4810
mp 2772 4226 4811
intro 4812
= 112 69
= 127 419
= 435 1
* 127 112
= 64 4817
= 1 17
= 736 1045
imp 4820 89
all 4821
imp 4822 89
+ 1050 112
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
imp 1042 4832
imp 4833 89
imp 4834 89
imp 247 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
= 17 1
imp 4843 4844
imp 1070 4845
= 736 1513
imp 4847 89
all 4848
imp 4849 89
+ 1518 112
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 1510 4859
imp 4860 89
imp 4861 89
imp 247 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 104
imp 1538 4871
all 4872
spec 1441 435 3744
spec 4873 5 4874
spec 4846 112 4875
mp 1094 4876 3744
mp 2945 4877 3744
refl 5
law 4879
subst 4819 5 112 4878 4880
* 127 1
= 4882 4817
= 1 5
imp 2522 2149
* 59 590
= 4886 17
imp 4887 89
imp 999 4888
imp 4889 89
imp 4890 89
imp 2250 4891
imp 4892 89
imp 4893 89
imp 1258 4894
imp 4895 89
imp 4896 89
imp 2528 4897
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
imp 4908 89
all 4909
imp 4910 89
imp 2527 4911
imp 4912 89
imp 4885 4913
imp 4914 89
imp 4915 89
imp 2518 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4495 104
imp 4440 4922
imp 3993 2423
imp 3354 2431
imp 4925 89
imp 4926 89
imp 1258 4927
imp 4928 89
imp 4929 89
imp 3999 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 3998 4944
imp 4945 89
imp 4924 4946
imp 4947 89
imp 4948 89
imp 4519 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4524 104
imp 4954 4955
all 4956
+ 1035 127
= 302 4958
imp 4959 89
all 4960
imp 4961 89
= 302 2189
imp 4962 4963
+ 4958 1
= 4965 51
imp 4966 89
all 4967
imp 4968 89
imp 4969 191
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 2456
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4973 2490
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 104
imp 4978 4984
all 4985
all 4986
spec 2500 583 3744
spec 4987 435 4988
spec 4957 1 4989
spec 4923 17 4990
mp 2558 4991 3744
mp 4921 4992 3744
refl 1
law 4994
subst 4884 1 17 4993 4995
refl 419
law 4997
subst 4883 17 1 4996 4998
subst 4818 112 5 4881 4999
subst 4816 59 419 5000 3744
intro 5001
mp 2068 3744 3744
intro 5003
intro 5004
mp 2559 3744 5005
intro 5006
dne 5007
mp 2068 5002 5008
intro 5009
mp 2558 3744 3744
intro 5011
intro 5012
mp 2559 3744 5013
intro 5014
dne 5015
mp 2558 5010 5016
intro 5017
mp 2560 3744 3744
intro 5019
intro 5020
mp 2562 3744 5021
intro 5022
dne 5023
mp 2560 5018 5024
intro 5025
mp 1094 3744 3744
intro 5027
intro 5028
mp 2562 3744 5029
intro 5030
dne 5031
mp 1094 5026 5032
intro 5033
mp 2563 5034 3744
mp 4815 3744 5035
intro 5036
gen 5037
mp 2565 3744 5038
intro 5039
dne 5040
mp 4814 3744 5041
intro 5042
gen 5043
mp 2568 3744 5044
intro 5045
dne 5046
intro 5047
intro 5048
intro 5049
gen 5050
gen 5051
gen 5052
gen 5053
gen 5054
mp 2657 4813 5055
intro 5056
imp 582 2149
= 2139 17
imp 5059 89
all 5060
imp 5061 89
= 2594 435
imp 2619 4891
imp 5064 89
imp 5065 89
imp 930 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5062 5083
imp 5084 89
imp 5058 5085
imp 5086 89
imp 582 191
imp 930 2734
imp 5089 89
imp 5090 89
imp 5063 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5062 5105
imp 5106 89
imp 5088 5107
imp 5108 89
= 112 1
imp 5109 5110
imp 5087 5111
= 736 583
imp 5113 89
all 5114
imp 5115 89
imp 5116 1461
= 1104 112
imp 5118 89
all 5119
imp 5120 89
= 1109 583
imp 1070 2683
imp 5123 89
imp 5124 89
imp 5122 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5121 5139
imp 5140 89
imp 5117 5141
imp 5142 89
imp 5116 191
imp 1070 2046
imp 5145 89
imp 5146 89
imp 5122 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5121 5161
imp 5162 89
imp 5144 5163
imp 5164 89
imp 5165 104
imp 5143 5166
all 5167
spec 1874 1 3744
spec 1873 112 5169
spec 5168 17 5170
spec 5112 5 5171
mp 2455 5172 3744
imp 2588 2423
imp 2619 2431
imp 5175 89
imp 5176 89
imp 1258 5177
imp 5178 89
imp 5179 89
imp 2595 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 2593 5194
imp 5195 89
imp 5174 5196
imp 5197 89
imp 5198 89
imp 2584 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 2674 2149
imp 1184 4891
imp 5206 89
imp 5207 89
imp 1258 5208
imp 5209 89
imp 5210 89
imp 2680 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 2679 5225
imp 5226 89
imp 5205 5227
imp 5228 89
imp 5229 89
imp 2670 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 2584 5198
imp 5235 5236
all 4396
+ 794 127
= 302 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 4274
+ 5239 1
= 5245 51
imp 5246 89
all 5247
imp 5248 89
imp 5249 191
imp 5250 89
imp 5244 5251
imp 5252 89
imp 5253 2456
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 4289 2376
imp 5258 5259
all 5260
all 5261
spec 2466 127 3744
spec 5262 112 5263
spec 5238 5 5264
spec 5237 1 5265
mp 5204 5266 3744
mp 2418 5267 3744
mp 2489 5173 5268
intro 5269
mp 2455 3744 3744
intro 5271
intro 5272
mp 2457 3744 5273
intro 5274
dne 5275
mp 2455 5270 5276
intro 5277
mp 2418 3744 3744
intro 5279
intro 5280
mp 2457 3744 5281
intro 5282
dne 5283
mp 2418 5278 5284
intro 5285
mp 2458 5286 3744
mp 37 3744 5287
intro 5288
gen 5289
mp 2460 3744 5290
intro 5291
dne 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 2501 5057 5299
intro 5300
= 169 127
imp 5302 89
all 5303
imp 5304 89
imp 5305 2423
= 128 17
imp 5307 89
all 5308
imp 5309 89
= 1467 435
imp 930 2434
imp 5312 89
imp 5313 89
imp 5311 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5310 5328
imp 5329 89
imp 5306 5330
imp 5331 89
imp 2588 2149
imp 1258 5066
imp 5334 89
imp 5335 89
imp 2595 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 2593 5350
imp 5351 89
imp 5333 5352
imp 5353 89
= 4196 892
imp 2408 5355
imp 2414 1461
imp 5357 89
imp 5356 5358
imp 5359 89
= 4196 1686
imp 2574 5361
imp 2580 1461
imp 5363 89
imp 5362 5364
imp 5365 89
imp 2584 104
imp 5366 5367
= 4196 2570
imp 2660 5369
imp 2666 1461
imp 5371 89
imp 5370 5372
imp 5373 89
imp 2670 104
imp 5374 5375
all 5376
= 113 2502
imp 5378 89
all 5379
imp 5380 89
= 18 2507
imp 5381 5382
= 2510 112
imp 5384 89
all 5385
imp 5386 89
imp 5387 1461
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5381 3770
imp 5387 191
imp 5393 89
imp 5392 5394
imp 5395 89
imp 5396 104
imp 5391 5397
all 5398
all 5399
spec 2403 892 3744
spec 5400 51 5401
spec 5377 1 5402
spec 5368 5 5403
mp 2418 5404 3744
mp 5360 5405 3744
subst 5354 1 5 5406 3744
intro 5407
mp 2455 5408 5276
intro 5409
mp 2418 5410 5284
intro 5411
mp 2458 5412 3744
mp 5332 3744 5413
intro 5414
gen 5415
mp 2460 3744 5416
intro 5417
dne 5418
intro 5419
intro 5420
gen 5421
gen 5422
gen 5423
gen 5424
mp 2467 5301 5425
intro 5426
imp 132 89
= 18 25
+ 1 112
= 5430 13
= 112 5
imp 5431 5432
all 5433
spec 46 5 3744
spec 5434 1 5435
spec 44 17 5436
= 2342 1
= 1 135
mp 2394 3744 3744
intro 5440
intro 5441
mp 2397 3744 5442
intro 5443
dne 5444
imp 2593 89
= 8 435
imp 5447 89
all 5448
imp 5449 89
imp 5446 5450
spec 206 112 3744
spec 5451 17 5452
mp 5428 5453 3744
mp 1770 5445 5454
refl 25
law 5456
subst 5439 25 112 5455 5457
mp 2389 3744 3744
intro 5459
intro 5460
mp 2392 3744 5461
intro 5462
dne 5463
mp 1770 5464 5454
subst 5438 112 25 5458 5465
mp 5429 5437 5466
mp 104 3744 5467
intro 5468
mp 2395 3744 3744
intro 5470
intro 5471
mp 2397 3744 5472
intro 5473
dne 5474
mp 132 5475 3744
subst 4884 1 0 5476 4995
mp 2390 3744 3744
intro 5478
intro 5479
mp 2392 3744 5480
intro 5481
dne 5482
mp 132 5483 3744
subst 4844 0 1 5477 5484
mp 104 3744 5485
intro 5486
mp 5428 5469 5487
intro 5488
dne 5489
intro 5490
intro 5491
gen 5492
gen 5493
gen 5494
gen 5495
mp 2404 5427 5496
intro 5497
imp 2343 89
all 5499
imp 5500 89
= 302 18
imp 5501 5502
+ 2342 1
= 5504 51
imp 5505 89
all 5506
imp 5507 89
imp 5508 191
imp 5509 89
imp 5503 5510
imp 5511 89
imp 5512 89
all 5513
= 25 892
imp 5515 89
all 5516
imp 5517 89
= 8 2342
imp 5518 5519
= 2345 17
imp 5521 89
all 5522
imp 5523 89
imp 5524 191
imp 5525 89
imp 5520 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
spec 2332 8 3744
spec 5531 51 5532
imp 2495 89
all 5534
imp 5535 89
imp 811 191
= 1771 435
imp 930 1848
imp 5539 89
imp 5540 89
imp 5538 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 117 5555
imp 5556 89
imp 5537 5557
imp 5558 89
imp 5559 89
all 5560
spec 2041 1 3744
spec 2040 5 5562
imp 2649 89
all 5564
imp 5565 89
spec 5564 1 3744
= 4196 2342
imp 2341 5568
imp 2349 1461
imp 5570 89
imp 5569 5571
imp 5572 89
imp 5573 5560
imp 5574 89
spec 2493 5 3744
mp 5573 3744 3744
mp 5559 5577 3744
intro 5578
mp 5575 5576 5579
intro 5580
mp 2495 5567 5581
intro 5582
mp 5566 3744 5583
intro 5584
gen 5585
mp 5561 5563 5586
intro 5587
dne 5588
mp 5536 3744 5589
intro 5590
gen 5591
mp 5514 5533 5592
intro 5593
dne 5594
gen 5595
gen 5596
mp 2387 5498 5597
intro 5598
imp 2398 89
all 5600
= 25 435
imp 5602 89
all 5603
imp 5604 89
imp 5605 431
imp 5062 191
imp 5607 89
imp 5606 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
spec 2332 17 3744
spec 5613 5 5614
imp 1466 1767
= 2139 127
imp 5617 89
all 5618
imp 5619 89
imp 5620 191
imp 5621 89
imp 5616 5622
imp 5623 89
= 25 18
= 13 42
= 5 17
imp 5626 5627
spec 46 1 3744
spec 45 5 5629
spec 5628 17 5630
= 135 1
= 1 2342
refl 18
law 5634
subst 5633 18 112 3744 5635
spec 1768 5 3744
mp 2388 5637 3744
intro 5638
mp 1770 5445 5639
subst 5632 112 18 5636 5640
mp 5625 5631 5641
subst 5624 1 5 5642 3744
mp 2393 3744 5643
intro 5644
gen 5645
mp 5601 5615 5646
intro 5647
dne 5648
intro 5649
gen 5650
gen 5651
gen 5652
mp 2337 5599 5653
intro 5654
imp 358 350
spec 206 5 3744
spec 5656 1 5657
mp 200 5658 3744
imp 5601 89
spec 5600 1 3744
intro 3744
mp 2324 3744 5662
mp 117 3744 3744
intro 5664
dne 5665
intro 5666
mp 2325 5663 5667
intro 5668
mp 2328 5661 5669
intro 5670
mp 5660 3744 5671
intro 5672
gen 5673
mp 203 5659 5674
intro 5675
dne 5676
mp 2331 3744 5677
intro 5678
+ 1 0
= 5680 5
imp 204 5681
imp 108 890
imp 5683 89
imp 5682 5684
imp 5685 89
spec 2329 0 3744
+ 5 0
= 5688 1
spec 214 1 3744
spec 213 5 5690
mp 204 5691 3744
mp 108 5692 3744
add0 1
law 5694
subst 5689 1 5 5693 5695
intro 5696
mp 5682 3744 5697
refl 0
law 5699
intro 5700
mp 5683 5698 5701
intro 5702
mp 5686 5687 5703
intro 5704
mp 2331 3744 5705
intro 5706
mp 200 5679 5707
intro 5708
dne 5709
gen 5710
gen 5711
mp 2333 5655 5712
intro 5713
imp 2311 89
all 5715
spec 888 127 3744
= 419 5
imp 2274 89
all 5719
+ 1043 1
= 5721 17
imp 5722 89
all 5723
imp 5724 89
imp 5725 191
= 25 794
imp 5727 89
all 5728
imp 5729 89
= 1033 1156
= 902 3329
imp 5732 89
all 5733
imp 5734 89
+ 3334 435
= 17 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5735 5741
imp 5742 89
imp 5743 89
imp 3326 5744
imp 5745 89
imp 5746 89
imp 247 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 1735
imp 5756 89
imp 5757 89
imp 5731 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5730 5772
imp 5773 89
imp 5726 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
spec 2041 583 3744
spec 5779 435 5780
= 4817 17
* 435 127
= 5783 1
* 5 127
* 5785 1
= 1097 905
imp 5787 89
all 5788
imp 5789 89
+ 910 590
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 901 5799
imp 5800 89
imp 5801 89
imp 247 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
= 2570 590
= 5721 761
imp 5812 89
all 5813
imp 5814 89
imp 5815 1461
= 3111 794
imp 5817 89
all 5818
imp 5819 89
= 3116 1156
imp 5755 3875
imp 5822 89
imp 5823 89
imp 5821 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5820 5838
imp 5839 89
imp 5816 5840
imp 5841 89
= 2507 761
= 2921 1478
imp 5844 89
all 5845
imp 5846 89
+ 1483 583
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5847 5853
imp 5854 89
imp 5855 89
imp 1475 5856
imp 5857 89
imp 5858 89
imp 247 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
* 70 5
= 5868 112
imp 4843 5869
imp 1796 5870
imp 5867 5871
imp 5843 5872
imp 5842 5873
+ 1511 1
= 5875 794
imp 5876 89
all 5877
imp 5878 89
imp 5879 2423
= 3276 894
imp 5881 89
all 5882
imp 5883 89
= 3281 1119
= 902 3502
imp 5886 89
all 5887
imp 5888 89
+ 3507 435
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 89
imp 3499 5898
imp 5899 89
imp 5900 89
imp 247 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 4927
imp 5910 89
imp 5911 89
imp 5885 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5884 5926
imp 5927 89
imp 5880 5928
imp 5929 89
= 2502 794
= 1097 1159
imp 5932 89
all 5933
imp 5934 89
+ 1164 590
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 89
imp 1155 5944
imp 5945 89
imp 5946 89
imp 247 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
* 59 17
= 5956 127
imp 4870 5957
imp 2619 5958
imp 5955 5959
imp 5931 5960
imp 5930 5961
all 5962
+ 1476 1
= 5964 894
imp 5965 89
all 5966
imp 5967 89
imp 5968 2149
= 3449 1035
imp 5970 89
all 5971
imp 5972 89
= 3454 1148
= 902 4647
imp 5975 89
all 5976
imp 5977 89
+ 4652 435
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
imp 5986 89
imp 4644 5987
imp 5988 89
imp 5989 89
imp 247 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 3527 4891
imp 5999 89
imp 6000 89
imp 5998 6001
imp 6002 89
imp 6003 89
imp 5974 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 5973 6018
imp 6019 89
imp 5969 6020
imp 6021 89
= 2773 894
= 736 1478
imp 6024 89
all 6025
imp 6026 89
+ 1483 112
= 17 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
imp 6035 89
imp 1475 6036
imp 6037 89
imp 6038 89
imp 247 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
* 59 112
= 6048 17
imp 6047 6049
imp 1184 6050
imp 1147 6051
imp 6023 6052
imp 6022 6053
all 6054
all 6055
+ 1157 1
= 6057 1035
imp 6058 89
all 6059
imp 6060 89
imp 6061 1102
= 4631 1156
imp 6063 89
all 6064
imp 6065 89
= 4636 1111
= 169 3632
imp 6068 89
all 6069
imp 6070 89
imp 6071 286
all 6072
all 6073
s 3283
* 6075 5
s 6076
= 902 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 435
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
imp 247 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 4672 1190
imp 6103 89
imp 6104 89
imp 6102 6105
imp 6106 89
imp 6107 89
imp 6067 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6066 6122
imp 6123 89
imp 6062 6124
imp 6125 89
imp 2250 1443
imp 2226 6127
imp 2190 6128
imp 6126 6129
all 6130
all 6131
all 6132
+ 1120 1
= 6134 1156
imp 6135 89
all 6136
imp 6137 89
imp 6138 1102
+ 1156 1
= 6140 1119
imp 6141 89
all 6142
imp 6143 89
+ 1111 112
= 6145 2191
v n21
= 169 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 286
all 6152
all 6153
s 3456
* 6155 5
s 6156
= 902 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 435
= 17 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
imp 6170 89
imp 6154 6171
imp 6172 89
imp 6173 89
imp 247 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
= 633 6077
imp 6183 89
all 6184
imp 6185 89
+ 6082 127
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 6074 6195
imp 6196 89
imp 6197 89
imp 247 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 1190
imp 6207 89
imp 6208 89
imp 6182 6209
imp 6210 89
imp 6211 89
imp 6146 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6144 6226
imp 6227 89
imp 6139 6228
imp 6229 89
imp 3179 1443
imp 5755 6231
imp 5821 6232
imp 6230 6233
all 6234
all 6235
all 6236
all 6237
+ 2199 1
= 6239 583
imp 6240 89
all 6241
imp 6242 89
imp 6243 1102
= 1104 1148
imp 6245 89
all 6246
imp 6247 89
= 1109 3119
v n22
= 169 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 286
all 6255
all 6256
s 3632
* 6258 5
s 6259
= 902 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 435
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
imp 6273 89
imp 6257 6274
imp 6275 89
imp 6276 89
imp 247 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 1193
imp 6286 89
imp 6287 89
imp 6249 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6248 6302
imp 6303 89
imp 6244 6304
imp 6305 89
= 1033 1119
imp 5909 1444
imp 6307 6308
imp 6306 6309
all 6310
all 6311
all 6312
all 6313
all 6314
spec 1453 590 3744
spec 6315 583 6316
spec 6238 1 6317
spec 6133 435 6318
spec 6056 17 6319
spec 5963 5 6320
spec 5874 127 6321
mp 2274 6322 3744
imp 2188 5811
= 3111 590
imp 6325 89
all 6326
imp 6327 89
imp 6328 2916
imp 6329 89
imp 6324 6330
mp 6324 3744 3744
intro 6332
intro 6333
mp 6331 3744 6334
intro 6335
dne 6336
mp 2188 6337 3744
mp 5811 6323 6338
mp 1796 6339 3744
mp 1820 6340 3744
mp 5810 6341 3744
* 435 1
* 17 435
* 6344 5
= 6343 6345
= 1 127
imp 5879 191
imp 5909 3357
imp 6349 89
imp 6350 89
imp 5885 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 5884 6365
imp 6366 89
imp 6348 6367
imp 6368 89
imp 6369 4332
imp 6370 89
imp 6371 89
imp 2619 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 5968 191
imp 5998 3530
imp 6382 89
imp 6383 89
imp 5974 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 5973 6398
imp 6399 89
imp 6381 6400
imp 6401 89
imp 6402 4526
imp 6403 89
imp 6404 89
imp 1184 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 5815 191
imp 5755 3182
imp 6415 89
imp 6416 89
imp 5821 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 5820 6431
imp 6432 89
imp 6414 6433
imp 6434 89
imp 6435 4344
imp 1796 6436
imp 6413 6437
imp 6061 191
imp 4672 1618
imp 6440 89
imp 6441 89
imp 6102 6442
imp 6443 89
imp 6444 89
imp 6067 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6066 6459
imp 6460 89
imp 6439 6461
imp 6462 89
imp 6463 4596
imp 6464 89
imp 6465 89
imp 2250 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6369 4331
imp 2619 6475
imp 6474 6476
all 6477
imp 6138 191
imp 6206 1618
imp 6480 89
imp 6481 89
imp 6182 6482
imp 6483 89
imp 6484 89
imp 6146 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6144 6499
imp 6500 89
imp 6479 6501
imp 6502 89
imp 6503 2069
imp 6504 89
imp 6505 89
imp 3179 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6402 2130
imp 1184 6515
imp 6514 6516
all 6517
all 6518
imp 6243 191
imp 6285 2046
imp 6521 89
imp 6522 89
imp 6249 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6248 6537
imp 6538 89
imp 6520 6539
imp 6540 89
imp 6541 2069
imp 6542 89
imp 6543 89
imp 1094 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 6057 127
imp 6553 89
all 6554
imp 6555 89
imp 6556 191
= 128 1156
imp 6558 89
all 6559
imp 6560 89
= 1467 1111
imp 6102 2108
imp 6563 89
imp 6564 89
imp 6562 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6561 6579
imp 6580 89
imp 6557 6581
imp 6582 89
imp 6583 2130
imp 2104 6584
imp 6552 6585
all 6586
all 6587
all 6588
spec 2137 590 3744
spec 6589 583 6590
spec 6519 112 6591
spec 6478 5 6592
spec 6438 1 6593
mp 6380 6594 3744
mp 1820 6595 3744
mp 2274 6596 3744
refl 112
law 6598
subst 6347 112 59 6597 6599
* 435 69
= 6601 1
* 1 5785
= 1 6345
= 6345 1
* 1 127
* 5 6606
* 5 435
* 17 6608
= 6609 1
* 64 127
* 5 17
* 6612 1
* 5 70
= 6613 6614
spec 86 1 3744
spec 85 5 6616
spec 6615 127 6617
* 69 435
* 1 435
= 6619 6620
* 1 17
= 70 6622
spec 66 5 3744
spec 6623 1 6624
refl 1095
law 6626
subst 6621 59 64 6625 6627
= 1 6619
* 148 1
* 112 59
= 6630 6631
all 6632
spec 86 5 3744
spec 6633 1 6634
spec 84 127 6635
subst 6629 1095 6607 6636 6627
subst 6610 1095 6611 6628 6637
subst 6610 6611 6603 6618 6638
* 5 4882
* 435 5
* 17 6641
= 6642 70
= 6343 6620
spec 66 127 3744
spec 6644 1 6645
refl 6640
law 6647
subst 6643 4882 6606 6646 6648
* 6344 1
* 17 6343
= 6650 6651
spec 6633 127 6634
spec 6652 1 6653
subst 6605 6640 6607 6649 6654
subst 6605 6607 6603 6639 6655
refl 5786
law 6657
subst 6604 5786 6603 6656 6658
* 127 64
* 435 6612
= 6661 1
* 1 3249
* 435 17
* 5 6664
= 6665 59
spec 6644 5 6645
refl 6663
law 6668
subst 6666 3249 5785 6667 6669
* 6606 5
* 6608 1
* 5 6343
= 6672 6673
spec 85 127 6616
spec 6674 5 6675
* 4882 5
* 6641 17
= 6678 6622
refl 6677
law 6680
subst 6679 4882 6606 6646 6681
= 1 6678
* 6641 1
* 435 59
= 6684 6685
* 583 5
* 6687 1
* 583 59
= 6688 6689
all 6690
spec 86 127 3744
spec 6691 1 6692
spec 6686 5 6693
subst 6683 6677 6660 6694 6681
subst 6662 6677 6671 6682 6695
subst 6662 6671 6663 6676 6696
subst 6662 6663 6603 6670 6697
= 6601 6343
* 127 59
refl 6700
law 6701
subst 6699 59 64 6625 6702
subst 6602 6660 6603 6698 6703
subst 6602 6603 5786 6659 6704
subst 6346 59 112 6600 6705
subst 5784 5786 17 6342 6706
mp 5782 3744 6707
intro 6708
gen 6709
mp 5720 5781 6710
intro 6711
dne 6712
mp 5718 3744 6713
intro 6714
gen 6715
mp 5716 5717 6716
intro 6717
dne 6718
intro 6719
intro 6720
intro 6721
intro 6722
intro 6723
gen 6724
gen 6725
gen 6726
gen 6727
gen 6728
gen 6729
mp 2323 5714 6730
intro 6731
imp 1101 2423
imp 1184 2431
imp 6734 89
imp 6735 89
imp 1147 6736
imp 6737 89
imp 6738 89
imp 1110 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 1108 6753
imp 6754 89
imp 6733 6755
imp 6756 89
imp 2182 1461
imp 2226 2531
imp 6759 89
imp 6760 89
imp 2190 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 2188 6775
imp 6776 89
imp 6758 6777
imp 6778 89
imp 2274 104
imp 6779 6780
imp 6435 104
imp 5842 6782
all 6783
= 5875 112
imp 6785 89
all 6786
imp 6787 89
imp 6788 1461
= 113 894
imp 6790 89
all 6791
imp 6792 89
= 1771 1119
imp 5909 1823
imp 6795 89
imp 6796 89
imp 6794 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6793 6811
imp 6812 89
imp 6789 6813
imp 6814 89
imp 6788 191
imp 5909 1848
imp 6817 89
imp 6818 89
imp 6794 6819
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
imp 6793 6833
imp 6834 89
imp 6816 6835
imp 6836 89
imp 6837 104
imp 6815 6838
all 6839
all 6840
spec 1874 583 3744
spec 6841 435 6842
spec 6784 1 6843
spec 6781 17 6844
mp 2067 6845 3744
mp 6757 6846 3744
subst 4884 1 17 6847 4995
subst 4883 17 1 6848 4998
subst 4818 112 5 4881 6849
subst 4816 59 419 6850 3744
intro 6851
mp 2070 3744 5005
intro 6853
dne 6854
mp 2068 6852 6855
intro 6856
mp 2067 3744 3744
intro 6858
intro 6859
mp 2070 3744 6860
intro 6861
dne 6862
mp 2067 6857 6863
intro 6864
mp 2071 3744 3744
intro 6866
intro 6867
mp 2073 3744 6868
intro 6869
dne 6870
mp 2071 6865 6871
intro 6872
mp 2073 3744 5029
intro 6874
dne 6875
mp 1094 6873 6876
intro 6877
mp 2074 6878 3744
mp 4815 3744 6879
intro 6880
gen 6881
mp 2076 3744 6882
intro 6883
dne 6884
mp 4814 3744 6885
intro 6886
gen 6887
mp 2079 3744 6888
intro 6889
dne 6890
intro 6891
intro 6892
intro 6893
gen 6894
gen 6895
gen 6896
gen 6897
gen 6898
mp 2138 6732 6899
intro 6900
s 369
+ 6902 1
= 6903 17
imp 6904 89
all 6905
imp 6906 89
imp 6907 191
= 25 369
imp 6909 89
all 6910
imp 6911 89
= 1033 844
= 902 1923
imp 6914 89
all 6915
imp 6916 89
+ 1928 435
= 17 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 89
imp 1920 6926
imp 6927 89
imp 6928 89
imp 247 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 1735
imp 6938 89
imp 6939 89
imp 6913 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6912 6954
imp 6955 89
imp 6908 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
all 6961
imp 2041 6962
all 6963
imp 311 191
= 25 0
imp 6966 89
all 6967
imp 6968 89
= 1033 0
= 902 234
imp 6971 89
all 6972
imp 6973 89
+ 239 435
= 17 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
imp 6982 89
imp 289 6983
imp 6984 89
imp 6985 89
imp 247 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 1735
imp 6995 89
imp 6996 89
imp 6970 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 6969 7011
imp 7012 89
imp 6965 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
all 7018
ind 2041
imp 315 890
imp 216 89
all 7022
imp 7023 89
imp 6994 1008
imp 7025 89
imp 7026 89
imp 3807 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7024 7041
imp 7042 89
imp 7021 7043
imp 7044 89
spec 7016 0 3744
imp 315 7045
spec 1031 0 3744
spec 7047 1 7048
= 0 1
imp 7050 89
imp 7051 315
imp 97 7052
spec 210 0 3744
spec 7053 1 7054
spec 97 1 3744
mp 97 7055 7056
subst 191 0 1 3744 5700
mp 191 3744 7058
intro 7059
mp 7051 7057 7060
mp 315 7049 7061
mp 7045 7046 7062
intro 7063
mp 7018 3744 7064
intro 7065
imp 315 1231
imp 6994 1880
imp 7068 89
imp 7069 89
imp 3807 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7024 7084
imp 7085 89
imp 7067 7086
imp 7087 89
spec 7016 51 3744
subst 4884 1 0 3744 4995
spec 1312 0 3744
subst 7088 0 1 7090 7091
mp 7088 7089 7092
intro 7093
mp 7018 3744 7094
intro 7095
mp 192 7066 7096
intro 7097
dne 7098
gen 7099
mp 7019 7020 7100
spec 198 1 3744
mp 192 7102 3744
= 1973 112
imp 7104 89
all 7105
imp 7106 89
imp 7107 191
= 113 632
imp 7109 89
all 7110
imp 7111 89
= 1771 938
imp 2007 1848
imp 7114 89
imp 7115 89
imp 7113 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7112 7130
imp 7131 89
imp 7108 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
= 633 17
imp 7138 89
all 7139
imp 7140 89
imp 7141 191
= 25 127
imp 7143 89
all 7144
imp 7145 89
= 1033 590
imp 1796 1735
imp 7148 89
imp 7149 89
imp 7147 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7146 7164
imp 7165 89
imp 7142 7166
imp 7167 89
imp 7168 89
all 7169
= 902 17
imp 7171 89
all 7172
imp 7173 89
imp 7174 191
= 1033 761
imp 1503 1735
imp 7177 89
imp 7178 89
imp 7176 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 5605 7193
imp 7194 89
imp 7175 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
spec 7200 1 3744
= 1644 127
imp 7202 89
all 7203
imp 7204 89
imp 7205 191
= 128 634
imp 7207 89
all 7208
imp 7209 89
= 1467 903
imp 1685 2108
imp 7212 89
imp 7213 89
imp 7211 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7210 7228
imp 7229 89
imp 7206 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
= 902 369
imp 7236 89
all 7237
imp 7238 89
imp 7239 191
= 1912 761
imp 1503 1951
imp 7242 89
imp 7243 89
imp 7241 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 2725 7258
imp 7259 89
imp 7240 7260
imp 7261 89
imp 7262 89
all 7263
= 2921 17
imp 7265 89
all 7266
imp 7267 89
imp 7268 191
= 25 583
imp 7270 89
all 7271
imp 7272 89
= 1033 794
= 902 1159
imp 7275 89
all 7276
imp 7277 89
+ 1164 435
= 17 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 89
imp 1155 7287
imp 7288 89
imp 7289 89
imp 247 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 1735
imp 7299 89
imp 7300 89
imp 7274 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7273 7315
imp 7316 89
imp 7269 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
spec 7322 6 3744
s 844
+ 7324 1
= 7325 435
imp 7326 89
all 7327
imp 7328 89
imp 7329 191
= 2139 844
imp 7331 89
all 7332
imp 7333 89
= 2594 1043
= 169 2199
imp 7336 89
all 7337
imp 7338 89
imp 7339 286
all 7340
all 7341
s 1157
* 7343 5
s 7344
= 902 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 435
= 17 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7358 89
imp 7342 7359
imp 7360 89
imp 7361 89
imp 247 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 2734
imp 7371 89
imp 7372 89
imp 7335 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7334 7387
imp 7388 89
imp 7330 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7205 216
imp 1538 1692
imp 7396 89
imp 7397 89
imp 1685 7398
imp 7399 89
imp 7400 89
imp 7211 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7210 7415
imp 7416 89
imp 7395 7417
imp 7418 89
spec 7392 8 3744
= 7325 5
imp 7421 89
all 7422
imp 7423 89
= 18 0
imp 7424 7425
= 8 844
imp 7427 89
all 7428
imp 7429 89
= 892 1043
* 59 2570
= 7432 17
imp 7433 89
imp 999 7434
imp 7435 89
imp 7436 89
imp 965 7437
imp 7438 89
imp 7439 89
imp 7370 7440
imp 7441 89
imp 7442 89
imp 7431 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7430 7457
imp 7458 89
imp 7426 7459
imp 7460 89
subst 6347 112 168 3744 6599
= 902 112
imp 7463 89
all 7464
imp 7465 89
imp 7466 1461
= 113 435
imp 7468 89
all 7469
imp 7470 89
= 1771 761
imp 1503 1823
imp 7473 89
imp 7474 89
imp 7472 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7471 7489
imp 7490 89
imp 7467 7491
imp 7492 89
= 2921 127
imp 7494 89
all 7495
imp 7496 89
imp 7497 2423
= 128 583
imp 7499 89
all 7500
imp 7501 89
= 1467 794
imp 7298 2434
imp 7504 89
imp 7505 89
imp 7503 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7502 7520
imp 7521 89
imp 7498 7522
imp 7523 89
= 2921 632
imp 7525 89
all 7526
imp 7527 89
imp 7528 191
= 1578 794
imp 7298 1621
imp 7531 89
imp 7532 89
imp 7530 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 4233 7547
imp 7548 89
imp 7529 7549
imp 7550 89
= 7325 632
imp 7552 89
all 7553
imp 7554 89
imp 7555 6966
= 633 844
imp 7557 89
all 7558
imp 7559 89
= 1578 1043
+ 583 127
* 59 7562
= 7563 17
imp 7564 89
imp 999 7565
imp 7566 89
imp 7567 89
imp 1614 7568
imp 7569 89
imp 7570 89
imp 7370 7571
imp 7572 89
imp 7573 89
imp 7561 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7560 7588
imp 7589 89
imp 7556 7590
imp 7591 89
imp 7551 7592
imp 7524 7593
= 1097 435
imp 7595 89
all 7596
imp 7597 89
imp 7598 1461
= 2139 590
imp 7600 89
all 7601
imp 7602 89
= 2594 894
imp 1147 2622
imp 7605 89
imp 7606 89
imp 7604 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7603 7621
imp 7622 89
imp 7599 7623
imp 7624 89
= 1097 634
imp 7626 89
all 7627
imp 7628 89
imp 7629 191
+ 903 112
= 7631 894
= 633 1660
imp 7633 89
all 7634
imp 7635 89
+ 1665 127
= 17 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
imp 7644 89
imp 1657 7645
imp 7646 89
imp 7647 89
imp 247 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 1618
imp 7657 89
imp 7658 89
imp 1147 7659
imp 7660 89
imp 7661 89
imp 7632 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 4303 7676
imp 7677 89
imp 7630 7678
imp 7679 89
s 938
+ 7681 1
= 7682 634
imp 7683 89
all 7684
imp 7685 89
imp 7686 216
= 902 938
imp 7688 89
all 7689
imp 7690 89
= 7631 1511
= 169 3327
imp 7693 89
all 7694
imp 7695 89
imp 7696 286
all 7697
all 7698
s 1120
* 7700 5
s 7701
= 902 7702
imp 7703 89
all 7704
imp 7705 89
* 1 7702
+ 7707 435
= 17 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7706 7713
imp 7714 89
imp 7715 89
imp 7699 7716
imp 7717 89
imp 7718 89
imp 247 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7656 1692
imp 7728 89
imp 7729 89
imp 7727 7730
imp 7731 89
imp 7732 89
imp 7692 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7691 7747
imp 7748 89
imp 7687 7749
imp 7750 89
imp 7680 7751
imp 7625 7752
all 7753
= 2178 112
imp 7755 89
all 7756
imp 7757 89
imp 7758 1461
= 113 761
imp 7760 89
all 7761
imp 7762 89
= 1771 1035
imp 2226 1823
imp 7765 89
imp 7766 89
imp 7764 7767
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
imp 7763 7781
imp 7782 89
imp 7759 7783
imp 7784 89
= 2178 369
imp 7786 89
all 7787
imp 7788 89
imp 7789 191
= 1912 1035
imp 2226 1951
imp 7792 89
imp 7793 89
imp 7791 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 4057 7808
imp 7809 89
imp 7790 7810
imp 7811 89
s 903
+ 7813 1
= 7814 369
imp 7815 89
all 7816
imp 7817 89
imp 7818 216
= 736 903
imp 7820 89
all 7821
imp 7822 89
= 1912 1476
= 169 3500
imp 7825 89
all 7826
imp 7827 89
imp 7828 286
all 7829
all 7830
s 2199
* 7832 5
s 7833
= 902 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 435
= 17 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7847 89
imp 7831 7848
imp 7849 89
imp 7850 89
imp 247 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 2010
imp 7860 89
imp 7861 89
imp 7824 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7823 7876
imp 7877 89
imp 7819 7878
imp 7879 89
imp 7812 7880
imp 7785 7881
all 7882
all 7883
spec 2036 127 3744
spec 7884 17 7885
spec 7754 5 7886
spec 7594 1 7887
mp 7493 7888 3744
mp 7262 7889 3744
subst 7461 168 112 7462 7890
mp 7419 7420 7891
intro 7892
mp 7394 3744 7893
intro 7894
gen 7895
mp 7264 7323 7896
intro 7897
dne 7898
mp 7235 3744 7899
intro 7900
gen 7901
mp 7170 7201 7902
intro 7903
dne 7904
mp 7137 3744 7905
intro 7906
gen 7907
mp 196 7103 7908
intro 7909
dne 7910
mp 6961 3744 7911
intro 7912
+ 270 1
= 7914 5
imp 7915 89
all 7916
imp 7917 89
imp 7918 1231
= 8 168
imp 7920 89
all 7921
imp 7922 89
= 892 634
= 169 1511
imp 7925 89
all 7926
imp 7927 89
imp 7928 286
all 7929
all 7930
* 7813 5
s 7932
= 902 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 435
= 17 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
imp 7946 89
imp 7931 7947
imp 7948 89
imp 7949 89
imp 247 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 1880
imp 7959 89
imp 7960 89
imp 7924 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7923 7975
imp 7976 89
imp 7919 7977
imp 7978 89
spec 6959 51 3744
= 6903 5
imp 7981 89
all 7982
imp 7983 89
imp 7984 1231
= 8 369
imp 7986 89
all 7987
imp 7988 89
= 892 844
imp 6937 1880
imp 7991 89
imp 7992 89
imp 7990 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7989 8007
imp 8008 89
imp 7985 8009
imp 8010 89
spec 1312 6 3744
subst 8011 0 1 7090 8012
mp 7979 7980 8013
intro 8014
mp 6961 3744 8015
intro 8016
mp 192 7913 8017
intro 8018
dne 8019
gen 8020
intro 8021
gen 8022
mp 6964 7101 8023
mp 2042 6901 8024
intro 8025
imp 1765 89
= 112 17
imp 8028 89
= 17 112
imp 8030 89
imp 5110 89
= 633 5
imp 8033 89
all 8034
imp 8035 89
imp 8032 8036
imp 706 8037
spec 210 17 3744
spec 8038 112 8039
= 902 5
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8045 5450
spec 1316 112 3744
spec 8046 17 8047
mp 8027 8048 3744
mp 1770 8040 8049
= 1 112
refl 17
law 8052
subst 8051 17 112 3744 8053
mp 8028 3744 8054
intro 8055
mp 8031 8050 8056
imp 1648 7425
imp 1614 7437
imp 8059 89
imp 8060 89
imp 1685 8061
imp 8062 89
imp 8063 89
imp 1650 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 638 8078
imp 8079 89
imp 8058 8080
imp 8081 89
imp 1572 1461
imp 1614 1544
imp 8084 89
imp 8085 89
imp 1503 8086
imp 8087 89
imp 8088 89
imp 1579 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 1577 8103
imp 8104 89
imp 8083 8105
imp 8106 89
imp 1460 2423
imp 1503 2434
imp 8109 89
imp 8110 89
imp 1468 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 1466 8125
imp 8126 89
imp 8108 8127
imp 8128 89
+ 632 5
= 8130 435
= 2921 435
imp 8132 89
all 8133
imp 8134 89
imp 8135 2149
= 2594 794
imp 7298 5066
imp 8138 89
imp 8139 89
imp 8137 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 2143 8154
imp 8155 89
imp 8136 8156
imp 8157 89
= 2921 634
imp 8159 89
all 8160
imp 8161 89
imp 8162 191
= 902 583
imp 8164 89
all 8165
imp 8166 89
= 7631 794
imp 7298 7659
imp 8169 89
imp 8170 89
imp 8168 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8167 8185
imp 8186 89
imp 8163 8187
imp 8188 89
= 7325 634
imp 8190 89
all 8191
imp 8192 89
= 113 0
imp 8193 8194
= 902 844
imp 8196 89
all 8197
imp 8198 89
= 7631 1043
+ 590 127
* 59 8201
= 8202 17
imp 8203 89
imp 999 8204
imp 8205 89
imp 8206 89
imp 7656 8207
imp 8208 89
imp 8209 89
imp 7370 8210
imp 8211 89
imp 8212 89
imp 8200 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8199 8227
imp 8228 89
imp 8195 8229
imp 8230 89
imp 8189 8231
imp 8158 8232
imp 8131 8233
+ 634 17
= 8235 583
imp 1101 1461
imp 1147 2683
imp 8238 89
imp 8239 89
imp 1110 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 1108 8254
imp 8255 89
imp 8237 8256
imp 8257 89
= 1097 844
imp 8259 89
all 8260
imp 8261 89
imp 8262 191
= 2921 590
imp 8264 89
all 8265
imp 8266 89
+ 1043 112
= 8268 894
= 633 7345
imp 8270 89
all 8271
imp 8272 89
+ 7350 127
= 17 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
imp 8281 89
imp 7342 8282
imp 8283 89
imp 8284 89
imp 247 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 1618
imp 8294 89
imp 8295 89
imp 1147 8296
imp 8297 89
imp 8298 89
imp 8269 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8267 8313
imp 8314 89
imp 8263 8315
imp 8316 89
= 7682 844
imp 8318 89
all 8319
imp 8320 89
imp 8321 216
= 2921 938
imp 8323 89
all 8324
imp 8325 89
= 8268 1511
imp 8293 1692
imp 8328 89
imp 8329 89
imp 7727 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8326 8347
imp 8348 89
imp 8322 8349
imp 8350 89
imp 8317 8351
imp 8258 8352
imp 8236 8353
all 8354
+ 844 17
= 8356 590
= 2178 938
imp 8358 89
all 8359
imp 8360 89
imp 8361 191
= 1097 761
imp 8363 89
all 8364
imp 8365 89
+ 1511 112
= 8367 1035
= 633 7702
imp 8369 89
all 8370
imp 8371 89
+ 7707 127
= 17 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 8380 89
imp 7699 8381
imp 8382 89
imp 8383 89
imp 247 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 1618
imp 8393 89
imp 8394 89
imp 2226 8395
imp 8396 89
imp 8397 89
imp 8368 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8366 8412
imp 8413 89
imp 8362 8414
imp 8415 89
= 7814 938
imp 8417 89
all 8418
imp 8419 89
imp 8420 216
= 1097 903
imp 8422 89
all 8423
imp 8424 89
= 8367 1476
imp 8392 1692
imp 8427 89
imp 8428 89
imp 7859 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8425 8446
imp 8447 89
imp 8421 8448
imp 8449 89
imp 8416 8450
imp 6779 8451
imp 8357 8452
all 8453
all 8454
= 1455 761
= 5721 127
imp 8457 89
all 8458
imp 8459 89
imp 8460 1461
= 128 794
imp 8462 89
all 8463
imp 8464 89
= 1467 1156
imp 5755 1547
imp 8467 89
imp 8468 89
imp 8466 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8465 8483
imp 8484 89
imp 8461 8485
imp 8486 89
= 5721 632
imp 8488 89
all 8489
imp 8490 89
imp 8491 191
= 633 794
imp 8493 89
all 8494
imp 8495 89
= 1578 1156
imp 5755 1621
imp 8498 89
imp 8499 89
imp 8497 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8496 8514
imp 8515 89
imp 8492 8516
imp 8517 89
+ 1921 1
= 8519 632
imp 8520 89
all 8521
imp 8522 89
imp 8523 216
= 633 1043
imp 8525 89
all 8526
imp 8527 89
= 1578 1157
= 169 4645
imp 8530 89
all 8531
imp 8532 89
imp 8533 286
all 8534
all 8535
s 3327
* 8537 5
s 8538
= 902 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 435
= 17 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
imp 8552 89
imp 8536 8553
imp 8554 89
imp 8555 89
imp 247 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 1695
imp 8565 89
imp 8566 89
imp 8529 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8528 8581
imp 8582 89
imp 8524 8583
imp 8584 89
imp 8518 8585
imp 8487 8586
imp 8456 8587
all 8588
all 8589
all 8590
spec 1723 127 3744
spec 8591 112 8592
spec 8455 1 8593
spec 8355 17 8594
spec 8234 5 8595
mp 1908 8596 3744
mp 8129 8597 3744
mp 8107 8598 3744
mp 8082 3744 8599
intro 8600
gen 8601
mp 1910 8057 8602
intro 8603
dne 8604
mp 2031 3744 8605
intro 8606
imp 1648 191
imp 1685 1621
imp 8609 89
imp 8610 89
imp 1650 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 638 8625
imp 8626 89
imp 8608 8627
imp 8628 89
= 1 18
= 13 51
= 736 112
imp 8632 89
all 8633
imp 8634 89
imp 8635 1231
= 113 112
imp 8637 89
all 8638
imp 8639 89
= 1771 583
imp 1820 1288
imp 8642 89
imp 8643 89
imp 1070 8644
imp 8645 89
imp 8646 89
imp 8641 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8640 8661
imp 8662 89
imp 8636 8663
imp 8664 89
imp 8635 1461
imp 1070 1823
imp 8667 89
imp 8668 89
imp 8641 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8640 8683
imp 8684 89
imp 8666 8685
imp 8686 89
= 633 127
imp 8688 89
all 8689
imp 8690 89
imp 8691 2423
= 128 127
imp 8693 89
all 8694
imp 8695 89
= 1467 590
imp 1796 2434
imp 8698 89
imp 8699 89
imp 8697 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8696 8714
imp 8715 89
imp 8692 8716
imp 8717 89
imp 8691 191
imp 1796 2108
imp 8720 89
imp 8721 89
imp 8697 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8696 8736
imp 8737 89
imp 8719 8738
imp 8739 89
imp 8740 4844
imp 8718 8741
= 902 435
imp 8743 89
all 8744
imp 8745 89
imp 8746 1461
= 2139 435
imp 8748 89
all 8749
imp 8750 89
= 2594 761
imp 1503 2622
imp 8753 89
imp 8754 89
imp 8752 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8751 8769
imp 8770 89
imp 8747 8771
imp 8772 89
imp 8746 191
imp 1503 2734
imp 8775 89
imp 8776 89
imp 8752 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8751 8791
imp 8792 89
imp 8774 8793
imp 8794 89
imp 8795 104
imp 8773 8796
all 8797
= 2921 112
imp 8799 89
all 8800
imp 8801 89
imp 8802 1461
= 113 583
imp 8804 89
all 8805
imp 8806 89
= 1771 794
imp 7298 1823
imp 8809 89
imp 8810 89
imp 8808 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8807 8825
imp 8826 89
imp 8803 8827
imp 8828 89
imp 8802 191
imp 7298 1848
imp 8831 89
imp 8832 89
imp 8808 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8807 8847
imp 8848 89
imp 8830 8849
imp 8850 89
imp 8851 104
imp 8829 8852
all 8853
all 8854
spec 1874 17 3744
spec 8855 17 8856
spec 8798 5 8857
spec 8742 51 8858
subst 2455 112 17 3744 3744
mp 8687 8859 8860
spec 1901 17 3744
mp 8665 8861 8862
subst 4819 5 51 8863 4880
= 302 51
imp 1642 191
imp 1572 8866
imp 7319 191
imp 7268 8868
all 8869
spec 1760 112 3744
spec 8870 168 8871
spec 8867 1 8872
= 7 632
imp 8874 89
all 8875
imp 8876 89
subst 6347 112 17 3744 6599
spec 92 168 3744
subst 8877 17 112 8878 8879
mp 1906 8873 8880
mp 1972 8881 3744
subst 4884 1 0 8882 4995
add0 51
law 8884
subst 8865 0 1 8883 8885
subst 8631 51 5 8864 8886
refl 8
law 8888
subst 8630 8 51 8887 8889
imp 8877 1231
= 1578 127
imp 1614 1288
imp 8893 89
imp 8894 89
imp 1258 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8036 8912
imp 8913 89
imp 8891 8914
imp 8915 89
= 369 193
refl 168
law 8918
subst 8917 17 112 8878 8919
spec 1901 168 3744
subst 8916 168 369 8920 8921
subst 8629 51 8 8890 8922
mp 2031 3744 8923
intro 8924
mp 8029 8607 8925
intro 8926
dne 8927
mp 2031 3744 8928
intro 8929
= 13 0
imp 2129 191
imp 1460 8932
spec 8870 17 8871
spec 8933 5 8934
mp 1765 8935 3744
mp 1844 8936 3744
subst 4819 5 0 8937 4880
= 2 0
= 113 369
imp 8940 89
all 8941
imp 8942 89
imp 706 8044
imp 1460 8944
= 2921 5
imp 8946 89
all 8947
imp 8948 89
imp 108 8949
imp 7268 8950
all 8951
spec 125 369 3744
spec 8952 17 8953
spec 8945 168 8954
mp 1765 8955 3744
spec 102 17 3744
mp 8943 8956 8957
mp 1906 8873 8958
mp 1972 8959 3744
subst 4884 1 0 8960 4995
add0 0
law 8962
subst 8939 0 1 8961 8963
subst 8931 0 5 8938 8964
subst 8630 8 0 8965 8889
= 1644 5
imp 8967 89
all 8968
imp 8969 89
imp 8970 890
= 8 634
imp 8972 89
all 8973
imp 8974 89
= 892 903
imp 1685 1008
imp 8977 89
imp 8978 89
imp 8976 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8975 8993
imp 8994 89
imp 8971 8995
imp 8996 89
imp 8970 8997
spec 1031 369 3744
spec 8998 168 8999
= 1644 6
imp 9001 89
all 9002
imp 9003 89
imp 8044 9004
spec 175 369 3744
spec 9005 17 9006
mp 1765 9007 3744
mp 1977 9000 9008
subst 8629 0 8 8966 9009
mp 2031 3744 9010
intro 9011
mp 8027 8930 9012
intro 9013
dne 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
mp 2037 8026 9021
intro 9022
spec 888 1 3744
= 169 17
imp 9025 89
all 9026
imp 9027 89
imp 9028 1231
= 25 17
imp 9030 89
all 9031
imp 9032 89
= 1033 435
imp 1094 1288
imp 9035 89
imp 9036 89
imp 930 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9033 9054
imp 9055 89
imp 9029 9056
imp 9057 89
* 52 51
= 9059 1
= 5688 5
+ 17 0
= 9062 17
= 1283 5
imp 9064 8665
imp 1341 9065
imp 1437 9066
imp 1437 9067
imp 9063 9068
+ 112 0
= 9070 112
imp 8691 1231
imp 1538 1288
imp 9073 89
imp 9074 89
imp 1796 9075
imp 9076 89
imp 9077 89
imp 8697 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 8696 9092
imp 9093 89
imp 9072 9094
imp 9095 89
imp 1284 9096
imp 1341 9097
imp 2104 9098
imp 2177 9099
imp 9071 9100
all 9101
+ 127 0
= 9103 127
imp 8746 1231
imp 2619 1288
imp 9106 89
imp 9107 89
imp 1503 9108
imp 9109 89
imp 9110 89
imp 8752 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 8751 9125
imp 9126 89
imp 9105 9127
imp 9128 89
imp 1284 9129
imp 1341 9130
imp 965 9131
imp 1258 9132
imp 9104 9133
all 9134
all 9135
= 2921 583
imp 9137 89
all 9138
imp 9139 89
imp 9140 1231
= 1104 583
imp 9142 89
all 9143
imp 9144 89
= 1109 794
imp 1184 1288
imp 9147 89
imp 9148 89
imp 7298 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9145 9166
imp 9167 89
imp 9141 9168
imp 9169 89
imp 1284 9170
imp 999 9171
imp 1094 9172
imp 930 9173
imp 9034 9174
all 9175
all 9176
all 9177
= 1097 590
imp 9179 89
all 9180
imp 9181 89
imp 9182 1102
= 2184 590
imp 9184 89
all 9185
imp 9186 89
= 2189 894
imp 2250 1190
imp 9189 89
imp 9190 89
imp 1147 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9187 9208
imp 9209 89
imp 9183 9210
imp 9211 89
imp 1096 9212
imp 999 9213
imp 1820 9214
imp 1070 9215
imp 8641 9216
all 9217
all 9218
all 9219
all 9220
= 2178 583
imp 9222 89
all 9223
imp 9224 89
imp 9225 1102
= 1104 761
imp 9227 89
all 9228
imp 9229 89
= 1109 1035
imp 2226 1193
imp 9232 89
imp 9233 89
imp 9231 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9230 9248
imp 9249 89
imp 9226 9250
imp 9251 89
imp 1096 9252
imp 999 9253
imp 1094 9254
imp 1796 9255
imp 7147 9256
all 9257
all 9258
all 9259
all 9260
all 9261
spec 1225 5 3744
spec 9262 5 9263
spec 9221 51 9264
spec 9178 0 9265
spec 9136 1 9266
spec 9102 1 9267
spec 9069 51 9268
add0 5
law 9270
mp 9061 9269 9271
mp 843 9272 3744
mp 843 9273 3744
mp 301 9274 3744
* 5 51
* 9276 51
= 9277 1
spec 53 1 3744
= 9277 52
refl 9059
law 9281
subst 9280 52 1 9279 9282
subst 9278 52 1 9279 9283
mp 9060 9275 9284
mp 9058 3744 9285
intro 9286
gen 9287
mp 887 9024 9288
intro 9289
dne 9290
gen 9291
mp 1902 9023 9292
intro 9293
= 127 112
= 435 127
= 69 193
imp 9297 89
all 9298
= 59 0
imp 9300 89
spec 198 59 3744
= 0 59
imp 315 7051
spec 189 0 3744
spec 9304 59 9305
= 302 148
imp 9307 89
all 9308
imp 9309 89
imp 315 9310
imp 564 9311
spec 322 5 3744
spec 9312 1 9313
imp 4870 315
spec 1726 583 3744
spec 9315 5 9316
mp 1820 9317 3744
mp 311 9314 9318
= 736 940
imp 9320 89
all 9321
imp 9322 89
+ 945 112
= 17 9324
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 9323 9329
imp 9330 89
imp 9331 89
imp 937 9332
imp 9333 89
imp 9334 89
imp 247 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 315
spec 1726 112 3744
spec 9344 1 9345
mp 999 9346 3744
mp 315 9319 9347
mp 319 9306 9348
= 1 69
refl 59
law 9351
subst 9350 59 0 3744 9352
mp 9303 9349 9353
intro 9354
mp 9301 9302 9355
= 583 435
* 583 193
* 435 193
= 9358 9359
* 590 193
= 9361 9358
= 590 583
imp 9362 9363
* 761 193
= 9365 221
= 761 5
imp 9366 9367
all 9368
spec 229 583 3744
spec 9369 435 9370
spec 9364 1 9371
* 590 1
* 583 1
= 9373 9374
* 590 419
= 9376 1
* 69 583
* 419 590
= 9379 1
= 127 1
* 419 583
= 9382 1
* 5 6344
* 583 419
= 1 9385
= 9385 1
* 17 112
* 583 9388
= 9389 1
* 583 112
* 17 9391
= 9392 70
* 1 583
= 9374 9394
spec 66 435 3744
spec 9395 17 9396
refl 6665
law 9398
subst 9393 6664 6344 9397 9399
* 6608 17
* 17 583
* 9402 1
* 17 9374
= 9403 9404
spec 6633 435 6634
spec 9405 17 9406
* 583 17
* 9408 112
* 1 112
= 9409 9410
spec 9395 5 9396
refl 6678
law 9413
subst 9411 6641 6608 9412 9414
= 1 9409
* 9408 1
* 583 70
= 9417 9418
* 590 5
* 9420 1
* 590 59
= 9421 9422
all 9423
spec 86 435 3744
spec 9424 5 9425
spec 9419 17 9426
subst 9416 6678 6661 9427 9414
subst 9390 6678 9401 9415 9428
subst 9390 9401 6665 9407 9429
subst 9390 6665 9384 9400 9430
= 9385 9374
= 324 9410
spec 66 17 3744
spec 9433 5 9434
refl 6601
law 9436
subst 9432 69 6612 9435 9437
subst 9387 6661 9384 9431 9438
subst 9386 6601 9384 9439 9437
* 6612 435
* 9388 1
* 17 324
= 9442 9443
spec 6633 17 6634
spec 9444 435 9445
= 9382 9394
refl 6619
law 9448
subst 9447 69 6612 9435 9449
subst 9383 9441 9384 9446 9450
subst 9383 9384 6601 9440 9451
= 1 9382
= 8201 761
imp 5815 2916
* 59 794
= 9456 17
imp 9457 89
imp 999 9458
imp 9459 89
imp 9460 89
imp 3179 9461
imp 9462 89
imp 9463 89
imp 5755 9464
imp 9465 89
imp 9466 89
imp 5821 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 5820 9481
imp 9482 89
imp 9455 9483
imp 9484 89
imp 5879 3075
* 59 894
= 9487 17
imp 9488 89
imp 999 9489
imp 9490 89
imp 9491 89
imp 3354 9492
imp 9493 89
imp 9494 89
imp 5909 9495
imp 9496 89
imp 9497 89
imp 5885 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 5884 9512
imp 9513 89
imp 9486 9514
imp 9515 89
+ 761 435
= 9517 794
* 324 583
= 9519 127
imp 2311 9520
imp 5867 9521
imp 5955 9522
imp 9518 9523
imp 9516 9524
imp 5968 3264
* 59 1035
= 9527 17
imp 9528 89
imp 999 9529
imp 9530 89
imp 9531 89
imp 3527 9532
imp 9533 89
imp 9534 89
imp 5998 9535
imp 9536 89
imp 9537 89
imp 5974 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 5973 9552
imp 9553 89
imp 9526 9554
imp 9555 89
+ 794 583
= 9557 894
= 2178 1122
imp 9559 89
all 9560
imp 9561 89
+ 1127 761
= 17 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9562 9568
imp 9569 89
imp 9570 89
imp 1118 9571
imp 9572 89
imp 9573 89
imp 247 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
= 4886 435
imp 4843 9583
imp 1184 9584
imp 9582 9585
imp 9558 9586
imp 9556 9587
all 9588
= 761 0
imp 6061 9590
* 59 1156
= 9592 17
imp 9593 89
imp 999 9594
imp 9595 89
imp 9596 89
imp 4672 9597
imp 9598 89
imp 9599 89
imp 6102 9600
imp 9601 89
imp 9602 89
imp 6067 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 6066 9617
imp 9618 89
imp 9591 9619
imp 9620 89
+ 894 590
= 9622 1035
imp 4870 1186
imp 2250 9624
imp 2226 9625
imp 9623 9626
imp 9621 9627
all 9628
all 9629
= 794 0
imp 6138 9631
* 59 1119
= 9633 17
imp 9634 89
imp 999 9635
imp 9636 89
imp 9637 89
imp 6206 9638
imp 9639 89
imp 9640 89
imp 6182 9641
imp 9642 89
imp 9643 89
imp 6146 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 6144 9658
imp 9659 89
imp 9632 9660
imp 9661 89
imp 999 9457
imp 3179 9663
imp 5755 9664
imp 5821 9665
imp 9662 9666
all 9667
all 9668
all 9669
= 6239 1119
imp 9671 89
all 9672
imp 9673 89
imp 9674 1102
+ 1119 1
= 9676 1148
imp 9677 89
all 9678
imp 9679 89
+ 2191 112
= 9681 3119
= 633 6157
imp 9683 89
all 9684
imp 9685 89
+ 6162 127
= 17 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9686 9692
imp 9693 89
imp 9694 89
imp 6154 9695
imp 9696 89
imp 9697 89
imp 247 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 1190
imp 9707 89
imp 9708 89
imp 6285 9709
imp 9710 89
imp 9711 89
imp 9682 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9680 9726
imp 9727 89
imp 9675 9728
imp 9729 89
imp 3354 1443
imp 5909 9731
imp 5885 9732
imp 9730 9733
all 9734
all 9735
all 9736
all 9737
+ 3327 1
= 9739 583
imp 9740 89
all 9741
imp 9742 89
imp 9743 1102
= 1104 1111
imp 9745 89
all 9746
imp 9747 89
= 1109 3283
v n23
= 169 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 286
all 9755
all 9756
s 6147
* 9758 5
s 9759
= 902 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 435
= 17 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
imp 9773 89
imp 9757 9774
imp 9775 89
imp 9776 89
imp 247 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 1193
imp 9786 89
imp 9787 89
imp 9749 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9748 9802
imp 9803 89
imp 9744 9804
imp 9805 89
= 1033 1148
imp 5998 1444
imp 9807 9808
imp 9806 9809
all 9810
all 9811
all 9812
all 9813
all 9814
spec 1453 761 3744
spec 9815 590 9816
spec 9738 435 9817
spec 9670 127 9818
spec 9630 112 9819
spec 9589 17 9820
spec 9525 5 9821
mp 9485 9822 3744
mp 9454 9823 3744
mp 5867 9824 3744
mp 1796 9825 3744
mp 965 9826 3744
subst 9453 6619 112 9827 9449
subst 9381 6619 6601 9452 9828
imp 5815 3075
imp 3179 9492
imp 9831 89
imp 9832 89
imp 5755 9833
imp 9834 89
imp 9835 89
imp 5821 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 5820 9850
imp 9851 89
imp 9830 9852
imp 9853 89
imp 5879 3264
imp 3354 9532
imp 9856 89
imp 9857 89
imp 5909 9858
imp 9859 89
imp 9860 89
imp 5885 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 5884 9875
imp 9876 89
imp 9855 9877
imp 9878 89
* 324 590
= 9880 127
imp 2311 9881
imp 5867 9882
imp 5955 9883
imp 9518 9884
imp 9879 9885
imp 5968 9590
imp 3527 9597
imp 9888 89
imp 9889 89
imp 5998 9890
imp 9891 89
imp 9892 89
imp 5974 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 5973 9907
imp 9908 89
imp 9887 9909
imp 9910 89
= 1185 435
imp 4843 9912
imp 1184 9913
imp 9582 9914
imp 9558 9915
imp 9911 9916
all 9917
imp 6061 9631
imp 4672 9638
imp 9920 89
imp 9921 89
imp 6102 9922
imp 9923 89
imp 9924 89
imp 6067 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 6066 9939
imp 9940 89
imp 9919 9941
imp 9942 89
imp 4870 9457
imp 2250 9944
imp 2226 9945
imp 9623 9946
imp 9943 9947
all 9948
all 9949
= 894 0
imp 6138 9951
* 59 1148
= 9953 17
imp 9954 89
imp 999 9955
imp 9956 89
imp 9957 89
imp 6206 9958
imp 9959 89
imp 9960 89
imp 6182 9961
imp 9962 89
imp 9963 89
imp 6146 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 6144 9978
imp 9979 89
imp 9952 9980
imp 9981 89
imp 999 9488
imp 3179 9983
imp 5755 9984
imp 5821 9985
imp 9982 9986
all 9987
all 9988
all 9989
spec 9738 583 9817
spec 9990 127 9991
spec 9950 112 9992
spec 9918 17 9993
spec 9886 5 9994
mp 9854 9995 3744
mp 9454 9996 3744
mp 5867 9997 3744
mp 1796 9998 3744
mp 965 9999 3744
subst 9380 112 6601 9829 10000
* 5 9402
= 1 9379
* 6612 583
spec 9444 583 9445
* 1 590
= 9379 10006
refl 9378
law 10008
subst 10007 69 6612 9435 10009
subst 9380 10004 10002 10005 10010
subst 10003 9378 10002 10011 10009
* 583 6612
* 590 9388
= 10014 1
* 5 9408
* 590 112
* 17 10017
= 10018 70
= 9373 10006
spec 66 583 3744
spec 10020 17 10021
refl 10016
law 10023
subst 10019 9408 9402 10022 10024
* 5 583
* 10026 17
* 17 590
* 10028 1
* 17 9373
= 10029 10030
spec 6633 583 6634
spec 10031 17 10032
* 6687 17
* 590 17
* 10035 112
= 10036 9410
spec 10020 5 10021
refl 10034
law 10039
subst 10037 6687 10026 10038 10040
= 1 10036
* 10035 1
* 590 70
= 10043 10044
* 761 5
* 10046 1
* 761 59
= 10047 10048
all 10049
spec 86 583 3744
spec 10050 5 10051
spec 10045 17 10052
subst 10042 10034 10013 10053 10040
subst 10015 10034 10027 10041 10054
subst 10015 10027 10016 10033 10055
subst 10015 10016 10002 10025 10056
= 9376 9373
* 583 69
refl 10059
law 10060
subst 10058 69 6612 9435 10061
subst 9377 10013 10002 10057 10062
subst 9377 10002 9378 10012 10063
subst 9377 9378 6601 10001 10064
subst 9375 69 193 3744 10065
mp 9360 9372 10066
mp 9357 3744 10067
intro 10068
gen 10069
mp 9299 9356 10070
intro 10071
dne 10072
mp 9296 3744 10073
intro 10074
gen 10075
mp 4228 4229 10076
intro 10077
dne 10078
mp 9295 3744 10079
intro 10080
gen 10081
mp 5716 5717 10082
intro 10083
dne 10084
mp 8028 3744 10085
intro 10086
gen 10087
mp 5716 5717 10088
intro 10089
dne 10090
mp 37 3744 10091
intro 10092
gen 10093
mp 1769 8049 10094
intro 10095
dne 10096
mp 104 3744 10097
intro 10098
spec 8933 1 8934
mp 1765 10100 3744
mp 1869 10101 3744
subst 4884 1 0 10102 4995
subst 4844 0 1 10103 8937
mp 104 3744 10104
intro 10105
mp 8027 10099 10106
intro 10107
dne 10108
intro 10109
intro 10110
gen 10111
gen 10112
gen 10113
gen 10114
mp 1875 9294 10115
intro 10116
mp 1732 3744 3744
intro 10118
intro 10119
mp 1755 3744 10120
intro 10121
dne 10122
mp 1731 10123 3744
intro 10124
intro 10125
gen 10126
gen 10127
gen 10128
mp 1761 10117 10129
intro 10130
imp 1368 315
all 10132
imp 1726 10133
all 10134
imp 1341 315
all 10136
ind 1726
spec 1343 1 3744
mp 1341 10139 3744
subst 4884 1 51 10140 4995
spec 306 0 3744
subst 315 51 1 10141 10142
intro 10143
gen 10144
mp 10137 10138 10145
= 169 938
imp 10147 89
all 10148
imp 10149 89
imp 10150 286
all 10151
all 10152
* 1643 5
s 10154
= 736 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 112
= 17 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
imp 10168 89
imp 10153 10169
imp 10170 89
imp 10171 89
imp 247 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
= 5 374
imp 10181 89
imp 999 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10180 10187
spec 1412 5 3744
spec 10188 1 10189
mp 1368 10190 3744
subst 4819 5 1403 3744 4880
= 302 369
imp 10193 89
all 10194
imp 10195 89
= 302 632
imp 10197 89
all 10198
imp 10199 89
= 302 639
imp 10201 89
all 10202
imp 10203 89
imp 315 10204
imp 10200 10205
spec 322 168 3744
spec 10206 1 10207
spec 306 17 3744
mp 10196 10208 10209
imp 999 315
spec 10211 1 3744
mp 1402 10212 3744
mp 315 10210 10213
subst 315 1403 5 10192 10214
intro 10215
mp 1404 3744 3744
intro 10217
intro 10218
mp 1406 3744 10219
intro 10220
dne 10221
mp 1404 10216 10222
intro 10223
mp 1402 3744 3744
intro 10225
intro 10226
mp 1406 3744 10227
intro 10228
dne 10229
mp 1402 10224 10230
intro 10231
mp 1407 10232 3744
mp 311 3744 10233
intro 10234
gen 10235
mp 1409 10191 10236
intro 10237
dne 10238
intro 10239
gen 10240
intro 10241
gen 10242
mp 10135 10146 10243
mp 1727 10131 10244
intro 10245
imp 8193 7425
imp 7656 7437
imp 10248 89
imp 10249 89
imp 7370 10250
imp 10251 89
imp 10252 89
imp 8200 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 8199 10267
imp 10268 89
imp 10247 10269
imp 10270 89
= 2342 0
imp 8321 10272
* 59 2507
= 10274 17
imp 10275 89
imp 999 10276
imp 10277 89
imp 10278 89
imp 8293 10279
imp 10280 89
imp 10281 89
imp 7727 10282
imp 10283 89
imp 10284 89
imp 8327 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 8326 10299
imp 10300 89
imp 10273 10301
imp 10302 89
imp 8420 3807
* 59 2502
= 10305 17
imp 10306 89
imp 999 10307
imp 10308 89
imp 10309 89
imp 8392 10310
imp 10311 89
imp 10312 89
imp 7859 10313
imp 10314 89
imp 10315 89
imp 8426 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 8425 10330
imp 10331 89
imp 10304 10332
imp 10333 89
* 634 1
* 973 10335
* 10336 892
* 938 17
= 10337 10338
* 903 112
s 10340
+ 10341 1
= 10342 7933
imp 10343 89
all 10344
imp 10345 89
+ 7938 10340
= 17 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 10354 89
imp 7931 10355
imp 10356 89
imp 10357 89
imp 247 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
* 1043 127
s 10367
+ 10368 1
= 10369 1923
imp 10370 89
all 10371
imp 10372 89
+ 1928 10367
= 17 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10373 10379
imp 10380 89
imp 10381 89
imp 1920 10382
imp 10383 89
imp 10384 89
imp 247 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
* 1511 435
s 10394
+ 10395 1
= 10396 1589
imp 10397 89
all 10398
imp 10399 89
+ 1594 10394
= 17 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10400 10406
imp 10407 89
imp 10408 89
imp 1586 10409
imp 10410 89
imp 10411 89
imp 247 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
+ 844 634
= 10421 938
+ 938 844
= 10423 903
* 1476 583
s 10425
+ 10426 1
= 10427 1660
imp 10428 89
all 10429
imp 10430 89
+ 1665 10425
= 17 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10431 10437
imp 10438 89
imp 10439 89
imp 1657 10440
imp 10441 89
imp 10442 89
imp 247 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
= 736 1923
imp 10452 89
all 10453
imp 10454 89
+ 1928 112
= 17 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
imp 10463 89
imp 1920 10464
imp 10465 89
imp 10466 89
imp 247 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
* 10338 1
* 10476 1686
= 10477 10340
= 8519 903
imp 10479 89
all 10480
imp 10481 89
= 1686 0
imp 10482 10483
= 2178 1043
imp 10485 89
all 10486
imp 10487 89
+ 1476 112
= 10489 1157
= 633 7834
imp 10491 89
all 10492
imp 10493 89
+ 7839 127
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 89
imp 7831 10503
imp 10504 89
imp 10505 89
imp 247 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
* 59 2773
= 10515 17
imp 10516 89
imp 999 10517
imp 10518 89
imp 10519 89
imp 10514 10520
imp 10521 89
imp 10522 89
imp 8564 10523
imp 10524 89
imp 10525 89
imp 10490 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10488 10540
imp 10541 89
imp 10484 10542
imp 10543 89
imp 10478 10544
imp 10475 10545
imp 10420 10546
imp 10451 10547
imp 10424 10548
+ 903 938
= 10550 1043
* 1157 590
s 10552
+ 10553 1
= 10554 7345
imp 10555 89
all 10556
imp 10557 89
+ 7350 10552
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 10566 89
imp 7342 10567
imp 10568 89
imp 10569 89
imp 247 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
= 736 1589
imp 10579 89
all 10580
imp 10581 89
+ 1594 112
= 17 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10582 10588
imp 10589 89
imp 10590 89
imp 1586 10591
imp 10592 89
imp 10593 89
imp 247 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
= 7432 10367
+ 1587 1
= 10604 1043
imp 10605 89
all 10606
imp 10607 89
= 2570 0
imp 10608 10609
= 5721 1511
imp 10611 89
all 10612
imp 10613 89
+ 1157 112
= 10615 1120
= 169 6075
imp 10617 89
all 10618
imp 10619 89
imp 10620 286
all 10621
all 10622
s 3500
* 10624 5
s 10625
= 902 10626
imp 10627 89
all 10628
imp 10629 89
* 1 10626
+ 10631 435
= 17 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10630 10637
imp 10638 89
imp 10639 89
imp 10623 10640
imp 10641 89
imp 10642 89
imp 247 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
= 633 8539
imp 10652 89
all 10653
imp 10654 89
+ 8544 127
= 17 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10655 10661
imp 10662 89
imp 10663 89
imp 8536 10664
imp 10665 89
imp 10666 89
imp 247 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
* 59 2819
= 10676 17
imp 10677 89
imp 999 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 10683 89
imp 10651 10684
imp 10685 89
imp 10686 89
imp 10616 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10614 10701
imp 10702 89
imp 10610 10703
imp 10704 89
imp 10603 10705
imp 10602 10706
imp 7656 10707
imp 10578 10708
imp 10551 10709
all 10710
+ 1043 903
= 10712 1511
= 736 1660
imp 10714 89
all 10715
imp 10716 89
+ 1665 112
= 17 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
imp 10725 89
imp 1657 10726
imp 10727 89
imp 10728 89
imp 247 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
+ 1658 1
= 10738 1511
imp 10739 89
all 10740
imp 10741 89
= 2507 0
imp 10742 10743
= 5875 1476
imp 10745 89
all 10746
imp 10747 89
+ 1120 112
= 10749 2199
= 169 6155
imp 10751 89
all 10752
imp 10753 89
imp 10754 286
all 10755
all 10756
s 4645
* 10758 5
s 10759
= 902 10760
imp 10761 89
all 10762
imp 10763 89
* 1 10760
+ 10765 435
= 17 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10764 10771
imp 10772 89
imp 10773 89
imp 10757 10774
imp 10775 89
imp 10776 89
imp 247 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
= 633 10626
imp 10786 89
all 10787
imp 10788 89
+ 10631 127
= 17 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10789 10795
imp 10796 89
imp 10797 89
imp 10623 10798
imp 10799 89
imp 10800 89
imp 247 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
* 59 2957
= 10810 17
imp 10811 89
imp 999 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
imp 10785 10818
imp 10819 89
imp 10820 89
imp 10750 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10748 10835
imp 10836 89
imp 10744 10837
imp 10838 89
imp 10275 10839
imp 10737 10840
imp 8293 10841
imp 7727 10842
imp 10713 10843
all 10844
all 10845
+ 7343 1
= 10847 1476
imp 10848 89
all 10849
imp 10850 89
= 2502 0
imp 10851 10852
= 5964 1157
imp 10854 89
all 10855
imp 10856 89
+ 2199 112
= 10858 3327
= 169 6258
imp 10860 89
all 10861
imp 10862 89
imp 10863 286
all 10864
all 10865
s 6075
* 10867 5
s 10868
= 902 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 435
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
imp 10882 89
imp 10866 10883
imp 10884 89
imp 10885 89
imp 247 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
= 633 10760
imp 10895 89
all 10896
imp 10897 89
+ 10765 127
= 17 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10898 10904
imp 10905 89
imp 10906 89
imp 10757 10907
imp 10908 89
imp 10909 89
imp 247 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
* 59 3117
= 10919 17
imp 10920 89
imp 999 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
imp 10926 89
imp 10894 10927
imp 10928 89
imp 10929 89
imp 10859 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10857 10944
imp 10945 89
imp 10853 10946
imp 10947 89
imp 10306 10948
imp 999 10949
imp 8392 10950
imp 7859 10951
imp 8426 10952
all 10953
all 10954
all 10955
+ 7700 1
= 10957 1157
imp 10958 89
all 10959
imp 10960 89
imp 10961 1102
= 6057 1120
imp 10963 89
all 10964
imp 10965 89
+ 3327 112
= 10967 3500
= 169 9758
imp 10969 89
all 10970
imp 10971 89
imp 10972 286
all 10973
all 10974
s 6155
* 10976 5
s 10977
= 902 10978
imp 10979 89
all 10980
imp 10981 89
* 1 10978
+ 10983 435
= 17 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10982 10989
imp 10990 89
imp 10991 89
imp 10975 10992
imp 10993 89
imp 10994 89
imp 247 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
= 633 10869
imp 11004 89
all 11005
imp 11006 89
+ 10874 127
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 89
imp 10866 11016
imp 11017 89
imp 11018 89
imp 247 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 1190
imp 11028 89
imp 11029 89
imp 11003 11030
imp 11031 89
imp 11032 89
imp 10968 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 10966 11047
imp 11048 89
imp 10962 11049
imp 11050 89
imp 1096 11051
imp 999 11052
imp 10514 11053
imp 8564 11054
imp 10490 11055
all 11056
all 11057
all 11058
all 11059
= 1033 1120
+ 7832 1
= 11062 583
imp 11063 89
all 11064
imp 11065 89
imp 11066 1102
= 1104 2199
imp 11068 89
all 11069
imp 11070 89
= 1109 4645
s 6250
= 169 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 286
all 11078
all 11079
s 6258
* 11081 5
s 11082
= 902 11083
imp 11084 89
all 11085
imp 11086 89
* 1 11083
+ 11088 435
= 17 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11087 11094
imp 11095 89
imp 11096 89
imp 11080 11097
imp 11098 89
imp 11099 89
imp 247 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 1193
imp 11109 89
imp 11110 89
imp 11072 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11071 11125
imp 11126 89
imp 11067 11127
imp 11128 89
imp 1096 11129
imp 999 11130
imp 1094 11131
imp 10651 11132
imp 11061 11133
all 11134
all 11135
all 11136
all 11137
all 11138
spec 1225 938 3744
spec 11139 844 11140
spec 11060 892 11141
spec 10956 634 11142
spec 10846 10338 11143
spec 10711 973 11144
spec 10549 10335 11145
= 10423 1
+ 844 435
s 11148
+ 938 583
s 11150
= 11151 193
refl 11149
law 11153
subst 11152 11148 590 3744 11154
+ 51 3068
+ 51 11156
= 1 11151
= 11151 1
+ 11156 51
+ 51 3257
+ 11161 51
= 11162 1
+ 3068 51
+ 51 11164
+ 3257 51
+ 51 11166
= 11167 302
= 11166 1
+ 51 583
+ 435 11170
+ 583 302
+ 51 1104
= 11172 11173
+ 590 8
+ 5 2184
= 11175 11176
all 11177
spec 34 435 3744
spec 11178 51 11179
spec 11174 583 11180
+ 435 3914
+ 583 3818
= 11183 1104
+ 1 590
= 2184 11185
spec 15 583 3744
spec 11186 51 11187
refl 11182
law 11189
subst 11184 3914 11170 11188 11190
+ 3257 1
+ 583 2184
= 11192 11193
+ 590 5
+ 11195 1
= 11196 11175
all 11197
spec 23 435 3744
spec 11198 583 11199
spec 11194 51 11200
subst 11169 11182 11171 11191 11201
subst 11169 11171 11156 11181 11202
refl 11165
law 11204
subst 11168 11164 11156 11203 11205
+ 11161 1
+ 51 11192
= 11207 11208
spec 4200 3068 4201
spec 11209 51 11210
subst 11163 11165 11157 11206 11211
s 11156
= 1 11162
+ 11156 0
s 11215
+ 11161 0
s 11217
= 11218 193
add0 11156
law 11220
refl 11216
law 11222
subst 11219 11215 11156 11221 11223
addS 11156 0
law 11225
subst 11163 11216 11213 11224 11226
refl 11160
law 11228
subst 11214 11160 11213 11227 11229
= 11150 1
+ 11170 435
+ 51 590
+ 11233 583
= 11234 1
+ 51 2570
+ 51 2507
= 11237 302
spec 11186 435 11187
refl 11236
law 11240
subst 11238 2570 3068 11239 11241
+ 11233 1
+ 51 2184
= 11243 11244
spec 4200 583 4201
spec 11245 435 11246
subst 11235 11236 11156 11242 11247
+ 1 583
= 11150 11249
= 938 1
= 1 3818
= 3818 1
+ 583 0
s 11254
+ 590 0
s 11256
= 11257 193
add0 583
law 11259
refl 11255
law 11261
subst 11258 11254 583 11260 11262
addS 583 0
law 11264
subst 11253 11255 844 11263 11265
refl 3914
law 11267
subst 11252 3914 844 11266 11268
subst 11251 3914 11170 11188 11269
refl 11148
law 11271
subst 11250 844 11170 11270 11272
subst 11231 11232 11156 11248 11273
subst 11152 11148 11156 11274 11154
subst 11159 11213 11160 11230 11275
subst 11159 11160 11157 11212 11276
subst 11158 11149 11157 11277 11154
+ 11170 4186
+ 11233 11170
= 11280 1
+ 583 4186
+ 51 11282
+ 590 11170
+ 51 11284
= 11285 302
= 11284 1
+ 590 302
= 11288 11244
+ 761 8
+ 5 3111
= 11290 11291
all 11292
spec 34 583 3744
spec 11293 51 11294
spec 11289 435 11295
subst 11287 11236 11156 11242 11296
refl 11283
law 11298
subst 11286 11282 11156 11297 11299
spec 11245 4186 11246
subst 11281 11283 11157 11300 11301
+ 11170 634
+ 11233 844
= 11304 11243
= 844 1
= 1104 11249
spec 15 435 3744
spec 11307 51 11308
= 1 3914
= 3914 1
+ 435 0
s 11312
= 11255 193
add0 435
law 11315
refl 11313
law 11317
subst 11314 11312 435 11316 11318
addS 435 0
law 11320
subst 11311 11313 634 11319 11321
refl 3791
law 11323
subst 11310 3791 634 11322 11324
subst 11306 3791 4186 11309 11325
refl 11303
law 11327
subst 11305 634 4186 11326 11328
+ 1 844
= 10423 11330
refl 10421
law 11332
subst 11331 844 11170 11270 11333
subst 11147 11303 11279 11329 11334
subst 11147 11279 11157 11302 11335
subst 11147 11157 11149 11278 11336
subst 11147 11149 938 11155 11337
mp 10422 11146 11338
* 1476 112
s 11340
+ 11341 1
= 11342 1660
imp 11343 89
all 11344
imp 11345 89
+ 1665 11340
= 17 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 89
imp 1657 11355
imp 11356 89
imp 11357 89
imp 247 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 6047 11366
spec 884 590 3744
spec 11367 17 11368
mp 1796 11369 3744
mp 10420 11339 11370
* 1511 112
s 11372
+ 11373 1
= 11374 1589
imp 11375 89
all 11376
imp 11377 89
+ 1594 11372
= 17 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 11386 89
imp 1586 11387
imp 11388 89
imp 11389 89
imp 247 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 4870 11398
spec 884 583 3744
spec 11399 5 11400
mp 1820 11401 3744
mp 10393 11371 11402
* 1043 112
s 11404
+ 11405 1
= 11406 1923
imp 11407 89
all 11408
imp 11409 89
+ 1928 11404
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11410 11416
imp 11417 89
imp 11418 89
imp 1920 11419
imp 11420 89
imp 11421 89
imp 247 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 4843 11430
spec 884 435 3744
spec 11431 1 11432
mp 2311 11433 3744
mp 10366 11403 11434
* 10338 973
* 11436 1686
= 11437 1
* 5 10335
* 11439 127
* 844 11440
* 973 1
* 11442 112
* 634 11443
+ 11441 11444
* 17 973
* 11446 435
* 938 11447
* 10338 5
* 11449 127
* 844 11450
+ 11448 11451
= 11452 1
* 844 17
* 634 17
+ 11454 11455
* 938 112
* 844 112
+ 11457 11458
* 193 112
= 11459 11460
= 1 761
= 1 11150
subst 11463 11148 590 3744 11272
refl 590
law 11465
subst 11462 590 11148 11464 11466
= 11459 1
+ 6344 9402
+ 17 11469
+ 17 11470
* 11149 17
* 11151 112
= 1 11473
= 11473 1
* 11157 17
+ 51 11161
* 11477 112
= 11478 1
* 51 17
* 11156 17
+ 11480 11481
* 51 112
* 11161 112
+ 11483 11484
= 11485 1
+ 17 11481
+ 112 11484
= 11488 113
= 11484 1
* 3068 17
+ 11480 11491
* 3257 112
+ 11483 11493
= 11494 1
+ 17 11491
+ 112 11493
= 11497 113
= 11493 1
+ 6664 9408
+ 9391 10017
= 11501 1
+ 6344 9408
* 112 583
+ 11504 10017
+ 11504 1
= 11505 11506
refl 11503
law 11508
subst 11507 9408 9402 10022 11509
+ 1 10017
= 11501 11511
refl 11500
law 11513
subst 11512 6664 6344 9397 11514
subst 11502 11503 11469 11510 11515
* 3257 1
+ 9374 9373
= 11517 11518
* 11195 1
+ 9373 59
= 11520 11521
all 11522
spec 80 435 3744
spec 11523 583 11524
spec 11519 17 11525
subst 11499 11500 11469 11516 11526
refl 11496
law 11528
subst 11498 11491 11469 11527 11529
+ 1 11493
= 11494 11531
spec 56 17 3744
refl 11492
law 11534
subst 11532 11480 17 11533 11535
subst 11495 11496 11470 11530 11536
* 11161 1
+ 55 11517
= 11538 11539
* 4196 1
+ 55 59
= 11541 11542
all 11543
spec 80 51 3744
spec 11544 3068 11545
spec 11540 17 11546
subst 11490 11492 11470 11537 11547
refl 11487
law 11549
subst 11489 11481 11470 11548 11550
+ 1 11484
= 11485 11552
refl 11482
law 11554
subst 11553 11480 17 11533 11555
subst 11486 11487 11471 11551 11556
* 11477 1
+ 55 11538
= 11558 11559
spec 11544 11156 11545
spec 11560 17 11561
subst 11479 11482 11471 11557 11562
= 11473 9410
refl 11472
law 11565
subst 11564 11149 11157 11277 11566
subst 11475 11476 11471 11563 11567
subst 11474 11472 11471 11568 11566
+ 17 9402
+ 17 6344
+ 11570 11571
* 112 590
+ 112 11573
+ 112 11504
+ 11574 11575
= 11576 1
+ 9402 11571
+ 17 11578
+ 11573 11575
+ 112 11580
= 11581 113
= 11580 1
+ 9402 6344
+ 17 11584
+ 11573 11504
+ 112 11586
= 11587 113
+ 11573 1
+ 1 11573
= 11589 11590
spec 15 9402 3744
spec 11591 6344 11592
refl 11585
law 11594
subst 11588 11584 11469 11593 11595
+ 11573 113
+ 112 11589
= 11597 11598
* 127 761
+ 11600 8
+ 11600 1
+ 5 11602
= 11601 11603
all 11604
spec 34 9402 3744
spec 11605 17 11606
spec 11599 6344 11607
subst 11583 11585 11470 11596 11608
refl 11579
law 11610
subst 11582 11578 11470 11609 11611
+ 11574 1
= 11613 11598
+ 127 5
+ 11615 1
+ 127 8
= 11616 11617
all 11618
spec 23 17 3744
spec 11619 9402 11620
spec 11614 11571 11621
subst 11577 11579 11471 11612 11622
+ 11570 11455
+ 11574 11458
= 11625 11613
= 11458 1
* 4186 17
* 11170 112
= 11629 1
+ 11480 6664
+ 11483 9391
= 11632 1
+ 17 6664
+ 112 9391
= 11635 113
refl 11634
law 11637
subst 11636 6664 6344 9397 11638
+ 1 9391
= 11632 11640
refl 11631
law 11642
subst 11641 11480 17 11533 11643
subst 11633 11634 11571 11639 11644
* 11170 1
+ 55 9374
= 11646 11647
spec 11544 435 11545
spec 11648 17 11649
subst 11630 11631 11571 11645 11650
= 11458 9410
refl 11455
law 11653
subst 11652 634 4186 11326 11654
subst 11627 11628 11571 11651 11655
refl 11624
law 11657
subst 11626 11455 11571 11656 11658
+ 1 11458
= 11459 11660
= 11457 1
* 11170 17
* 11233 112
= 11664 1
+ 11480 9408
+ 11483 10017
= 11667 1
+ 17 9408
+ 112 10017
= 11670 113
refl 11669
law 11672
subst 11671 9408 9402 10022 11673
= 11667 11511
refl 11666
law 11676
subst 11675 11480 17 11533 11677
subst 11668 11669 11570 11674 11678
* 11233 1
+ 55 9373
= 11680 11681
spec 11544 583 11545
spec 11682 17 11683
subst 11665 11666 11570 11679 11684
= 11457 9410
refl 11454
law 11687
subst 11686 844 11170 11270 11688
subst 11662 11663 11570 11685 11689
refl 11456
law 11691
subst 11661 11454 11570 11690 11692
subst 11468 11624 11572 11659 11693
subst 11468 11572 11471 11623 11694
subst 11468 11471 11472 11569 11695
subst 11461 11148 590 11467 11696
* 938 1
+ 11698 11451
= 11699 11459
= 1 11447
+ 583 634
= 11702 590
imp 2182 1102
imp 2226 9191
imp 11705 89
imp 11706 89
imp 2190 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 2188 11721
imp 11722 89
imp 11704 11723
imp 11724 89
+ 590 844
= 11726 761
* 70 435
= 11728 112
imp 10475 11729
imp 1796 11730
imp 5867 11731
imp 11727 11732
imp 9485 11733
+ 761 938
= 11735 794
= 2426 127
imp 10602 11737
imp 2619 11738
imp 5955 11739
imp 11736 11740
imp 9516 11741
all 11742
+ 794 903
= 11744 894
imp 10737 4887
imp 1184 11746
imp 1147 11747
imp 11745 11748
imp 9556 11749
all 11750
all 11751
imp 999 1186
imp 2250 11753
imp 2226 11754
imp 2190 11755
imp 9621 11756
all 11757
all 11758
all 11759
spec 6238 127 6317
spec 11760 634 11761
spec 11752 17 11762
spec 11743 5 11763
spec 11734 10335 11764
mp 11725 11765 3744
= 11726 1
subst 11463 11148 11156 11274 11272
= 11726 2184
refl 11702
law 11770
subst 11769 634 4186 11326 11771
subst 11767 11282 11156 11297 11772
subst 11767 11156 11148 11768 11773
subst 11767 11148 590 3744 11774
mp 11703 11766 11775
mp 1796 11776 3744
mp 1820 11777 3744
mp 10366 11778 11434
refl 11440
law 11780
subst 11701 11440 17 11779 11781
* 844 1
+ 11457 11783
= 11784 11459
= 1 11450
= 11148 590
imp 8361 2149
imp 8392 4891
imp 11789 89
imp 11790 89
imp 2226 11791
imp 11792 89
imp 11793 89
imp 8368 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 8366 11808
imp 11809 89
imp 11788 11810
imp 11811 89
= 5721 903
imp 11813 89
all 11814
imp 11815 89
imp 11816 1102
= 2178 794
imp 11818 89
all 11819
imp 11820 89
= 10489 1156
imp 10514 1190
imp 11823 89
imp 11824 89
imp 5755 11825
imp 11826 89
imp 11827 89
imp 11822 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11821 11842
imp 11843 89
imp 11817 11844
imp 11845 89
= 11150 761
* 10476 127
= 11848 112
imp 4843 11849
imp 10420 11850
imp 5867 11851
imp 11847 11852
imp 11846 11853
= 5875 1043
imp 11855 89
all 11856
imp 11857 89
imp 11858 2916
= 5721 894
imp 11860 89
all 11861
imp 11862 89
= 10615 1119
imp 10675 9461
imp 11865 89
imp 11866 89
imp 5909 11867
imp 11868 89
imp 11869 89
imp 11864 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11863 11884
imp 11885 89
imp 11859 11886
imp 11887 89
+ 903 590
= 11889 794
= 1539 127
imp 4870 11891
imp 7656 11892
imp 5955 11893
imp 11890 11894
imp 11888 11895
all 11896
= 5964 1511
imp 11898 89
all 11899
imp 11900 89
imp 11901 3075
= 5875 1035
imp 11903 89
all 11904
imp 11905 89
= 10749 1148
imp 10809 9492
imp 11908 89
imp 11909 89
imp 5998 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11906 11927
imp 11928 89
imp 11902 11929
imp 11930 89
+ 1043 761
= 11932 894
imp 6047 2427
imp 8293 11934
imp 1147 11935
imp 11933 11936
imp 11931 11937
all 11938
all 11939
= 6057 1476
imp 11941 89
all 11942
imp 11943 89
imp 11944 3264
= 5964 1156
imp 11946 89
all 11947
imp 11948 89
= 10858 1111
imp 10918 9532
imp 11951 89
imp 11952 89
imp 6102 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11949 11970
imp 11971 89
imp 11945 11972
imp 11973 89
imp 999 4887
imp 8392 11975
imp 2226 11976
imp 8368 11977
imp 11974 11978
all 11979
all 11980
all 11981
= 6134 1157
imp 11983 89
all 11984
imp 11985 89
imp 11986 1102
= 6057 1119
imp 11988 89
all 11989
imp 11990 89
= 10967 2191
imp 6182 11030
imp 11993 89
imp 11994 89
imp 11992 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 11991 12009
imp 12010 89
imp 11987 12011
imp 12012 89
imp 10514 1443
imp 5755 12014
imp 11822 12015
imp 12013 12016
all 12017
all 12018
all 12019
all 12020
spec 6315 844 6316
spec 12021 112 12022
spec 11982 435 12023
spec 11940 17 12024
spec 11897 973 12025
spec 11854 1 12026
mp 11812 12027 3744
mp 11787 12028 3744
mp 1796 12029 3744
mp 10393 12030 11402
mp 2311 12031 3744
refl 11443
law 12033
subst 11786 11443 17 12032 12034
subst 11785 17 11443 12035 11692
subst 11700 17 11440 11782 12036
subst 11453 11456 10338 11697 12037
* 5 112
* 1 12039
* 112 435
* 5 12041
* 1 12042
* 435 583
* 112 12044
* 5 12045
* 1 12046
* 5 11504
* 1 12048
* 127 435
* 5 12050
* 1 12051
* 127 12044
* 5 12053
* 1 12054
* 127 583
* 5 12056
* 1 12057
+ 12055 12058
+ 12052 12059
+ 6603 12060
+ 12049 12061
+ 12047 12062
+ 12043 12063
+ 12040 12064
= 1 11452
+ 12047 12049
+ 12043 12067
+ 12040 12068
+ 12061 12069
* 17 12044
* 5 12071
* 583 590
* 435 12073
* 17 12074
* 5 12075
* 435 590
* 17 12077
* 5 12078
+ 12076 12079
+ 12072 12080
+ 9384 12081
* 17 127
* 5 12083
* 17 12056
* 5 12085
* 127 12073
* 17 12087
* 5 12088
* 127 590
* 17 12090
* 5 12091
+ 12089 12092
+ 12086 12093
+ 12084 12094
+ 12082 12095
= 12096 1
+ 12049 12060
+ 12047 12098
+ 12043 12099
+ 12040 12100
+ 6603 12101
+ 12092 12081
+ 12089 12103
+ 12086 12104
+ 12084 12105
+ 9384 12106
= 12107 1
+ 6603 12100
+ 12040 12109
+ 9384 12105
+ 12084 12111
+ 12084 1
= 12112 12113
= 12111 1
+ 6603 12099
+ 12043 12116
+ 9384 12104
+ 12086 12118
+ 12086 1
= 12119 12120
= 12118 1
+ 6603 12098
+ 12047 12123
+ 9384 12103
+ 12089 12125
+ 12089 1
= 12126 12127
+ 12092 1
+ 9384 12129
+ 9384 1
+ 12092 12131
= 12130 12132
* 17 11504
+ 12134 8
+ 12134 1
+ 5 12136
= 12135 12137
all 12138
spec 34 6603 3744
spec 12139 12049 12140
spec 12133 12060 12141
refl 12124
law 12143
subst 12128 12123 12062 12142 12144
+ 9384 12127
+ 12089 12131
= 12146 12147
spec 12139 12047 12140
spec 12148 12098 12149
subst 12122 12124 12063 12145 12150
refl 12117
law 12152
subst 12121 12116 12063 12151 12153
+ 9384 12120
+ 12086 12131
= 12155 12156
spec 12139 12043 12140
spec 12157 12099 12158
subst 12115 12117 12064 12154 12159
refl 12110
law 12161
subst 12114 12109 12064 12160 12162
+ 9384 12113
+ 12084 12131
= 12164 12165
spec 12139 12040 12140
spec 12166 12100 12167
subst 12108 12110 12065 12163 12168
+ 12060 12069
+ 6603 12170
+ 12081 12095
+ 9384 12172
= 12173 12131
= 12172 1
+ 12049 12059
+ 12047 12176
+ 12043 12177
+ 12040 12178
+ 12052 12179
+ 12092 12080
+ 12089 12181
+ 12086 12182
+ 12084 12183
+ 12072 12184
= 12185 1
+ 12052 12178
+ 12040 12187
+ 12072 12183
+ 12084 12189
= 12190 12113
= 12189 1
+ 12052 12177
+ 12043 12193
+ 12072 12182
+ 12086 12195
= 12196 12120
= 12195 1
+ 12052 12176
+ 12047 12199
+ 12072 12181
+ 12089 12201
= 12202 12127
+ 12072 12129
+ 12072 1
+ 12092 12205
= 12204 12206
* 112 12073
* 17 12208
+ 12209 8
+ 12209 1
+ 5 12211
= 12210 12212
all 12213
spec 34 12052 3744
spec 12214 12049 12215
spec 12207 12059 12216
refl 12200
law 12218
subst 12203 12199 12098 12217 12219
+ 12072 12127
+ 12089 12205
= 12221 12222
spec 12214 12047 12215
spec 12223 12176 12224
subst 12198 12200 12099 12220 12225
refl 12194
law 12227
subst 12197 12193 12099 12226 12228
+ 12072 12120
+ 12086 12205
= 12230 12231
spec 12214 12043 12215
spec 12232 12177 12233
subst 12192 12194 12100 12229 12234
refl 12188
law 12236
subst 12191 12187 12100 12235 12237
+ 12072 12113
+ 12084 12205
= 12239 12240
spec 12214 12040 12215
spec 12241 12178 12242
subst 12186 12188 12101 12238 12243
+ 12059 12069
+ 12052 12245
+ 12080 12095
+ 12072 12247
= 12248 12205
= 12247 1
+ 12049 12058
+ 12047 12251
+ 12043 12252
+ 12040 12253
+ 12055 12254
+ 12092 12079
+ 12089 12256
+ 12086 12257
+ 12084 12258
+ 12076 12259
= 12260 1
+ 12055 12253
+ 12040 12262
+ 12076 12258
+ 12084 12264
= 12265 12113
= 12264 1
+ 12055 12252
+ 12043 12268
+ 12076 12257
+ 12086 12270
= 12271 12120
= 12270 1
+ 12055 12251
+ 12047 12274
+ 12076 12256
+ 12089 12276
= 12277 12127
+ 12076 12129
+ 12076 1
+ 12092 12280
= 12279 12281
* 590 761
* 583 12283
* 112 12284
* 17 12285
+ 12286 8
+ 12286 1
+ 5 12288
= 12287 12289
all 12290
spec 34 12055 3744
spec 12291 12049 12292
spec 12282 12058 12293
refl 12275
law 12295
subst 12278 12274 12176 12294 12296
+ 12076 12127
+ 12089 12280
= 12298 12299
spec 12291 12047 12292
spec 12300 12251 12301
subst 12273 12275 12177 12297 12302
refl 12269
law 12304
subst 12272 12268 12177 12303 12305
+ 12076 12120
+ 12086 12280
= 12307 12308
spec 12291 12043 12292
spec 12309 12252 12310
subst 12267 12269 12178 12306 12311
refl 12263
law 12313
subst 12266 12262 12178 12312 12314
+ 12076 12113
+ 12084 12280
= 12316 12317
spec 12291 12040 12292
spec 12318 12253 12319
subst 12261 12263 12179 12315 12320
+ 12058 12069
+ 12055 12322
+ 12079 12095
+ 12076 12324
= 12325 12280
= 12324 1
+ 12058 12068
+ 12040 12328
+ 12079 12094
+ 12084 12330
= 12331 12113
= 12330 1
+ 12058 12067
+ 12043 12334
+ 12079 12093
+ 12086 12336
= 12337 12120
= 12336 1
+ 12058 12049
+ 12047 12340
+ 12079 12092
+ 12089 12342
= 12343 12127
+ 12079 1
+ 1 12079
= 12345 12346
spec 15 12058 3744
spec 12347 12049 12348
refl 12341
law 12350
subst 12344 12340 12251 12349 12351
+ 12079 12127
+ 12089 12345
= 12353 12354
* 583 761
* 112 12356
* 17 12357
+ 12358 8
+ 12358 1
+ 5 12360
= 12359 12361
all 12362
spec 34 12058 3744
spec 12363 12047 12364
spec 12355 12049 12365
subst 12339 12341 12252 12352 12366
refl 12335
law 12368
subst 12338 12334 12252 12367 12369
+ 12079 12120
+ 12086 12345
= 12371 12372
spec 12363 12043 12364
spec 12373 12067 12374
subst 12333 12335 12253 12370 12375
refl 12329
law 12377
subst 12332 12328 12253 12376 12378
+ 12079 12113
+ 12084 12345
= 12380 12381
spec 12363 12040 12364
spec 12382 12068 12383
subst 12327 12329 12254 12379 12384
refl 12323
law 12386
subst 12326 12322 12254 12385 12387
+ 12080 1
+ 12076 12345
= 12389 12390
+ 12286 5
+ 12392 1
= 12393 12287
all 12394
spec 23 12055 3744
spec 12395 12058 12396
spec 12391 12069 12397
subst 12250 12323 12255 12388 12398
subst 12250 12255 12179 12321 12399
refl 12246
law 12401
subst 12249 12245 12179 12400 12402
+ 12081 1
+ 12072 12389
= 12404 12405
+ 12209 5
+ 12407 1
= 12408 12210
all 12409
spec 23 12052 3744
spec 12410 12059 12411
spec 12406 12069 12412
subst 12175 12246 12180 12403 12413
subst 12175 12180 12101 12244 12414
refl 12171
law 12416
subst 12174 12170 12101 12415 12417
+ 12082 1
+ 9384 12404
= 12419 12420
+ 12134 5
+ 12422 1
= 12423 12135
all 12424
spec 23 6603 3744
spec 12425 12060 12426
spec 12421 12069 12427
subst 12097 12171 12102 12418 12428
subst 12097 12102 12065 12169 12429
+ 12061 11444
+ 12082 11451
= 12432 12419
= 11451 1
+ 12040 12049
* 4186 12435
+ 12084 12092
* 11170 12437
= 12438 1
+ 12043 12047
+ 12435 12440
+ 12086 12089
+ 12437 12442
= 12443 1
+ 12049 12440
+ 12040 12445
+ 12092 12442
+ 12084 12447
= 12448 12113
= 12447 1
+ 12049 12047
+ 12043 12451
+ 12092 12089
+ 12086 12453
= 12454 12120
+ 1 12092
= 12129 12456
spec 15 12049 3744
spec 12457 12047 12458
refl 12452
law 12460
subst 12455 12451 12067 12459 12461
+ 12092 12120
+ 12086 12129
= 12463 12464
* 435 761
* 112 12466
* 17 12467
+ 12468 8
+ 12468 1
+ 5 12470
= 12469 12471
all 12472
spec 34 12049 3744
spec 12473 12043 12474
spec 12465 12047 12475
subst 12450 12452 12068 12462 12476
refl 12446
law 12478
subst 12449 12445 12068 12477 12479
+ 12437 1
+ 12084 12129
= 12481 12482
* 17 12041
+ 12484 5
+ 12485 1
+ 12484 8
= 12486 12487
all 12488
spec 23 12040 3744
spec 12489 12049 12490
spec 12483 12440 12491
subst 12444 12446 12069 12480 12492
* 51 12435
* 435 12435
+ 12494 12495
* 51 12437
* 583 12437
+ 12497 12498
= 12499 1
+ 12435 12495
+ 12437 12498
= 12502 12481
= 12498 1
* 435 12040
* 435 12049
+ 12505 12506
* 583 12084
* 583 12092
+ 12508 12509
= 12510 1
+ 12043 12506
+ 12086 12509
= 12513 12120
= 12509 1
* 435 12048
* 1 12516
* 583 12091
* 5 12518
= 12519 59
= 12518 1
* 435 11504
* 5 12522
* 583 12090
* 17 12524
= 12525 70
= 12524 1
* 12041 583
* 12056 1
* 127 9374
= 12529 12530
all 6686
spec 86 112 3744
spec 12532 435 12533
spec 12531 583 12534
* 435 112
* 12536 583
* 583 127
* 12538 590
= 12539 10006
spec 9395 112 9396
refl 12537
law 12542
subst 12540 12536 12041 12541 12543
= 1 12539
* 12538 1
* 583 4882
= 12546 12547
spec 9424 112 9425
spec 12548 583 12549
subst 12545 12537 12522 12550 12543
subst 12527 12537 12528 12544 12551
subst 12527 12528 12045 12535 12552
refl 12523
law 12554
subst 12526 12522 12045 12553 12555
* 6608 11504
spec 9405 11504 9406
* 6641 11504
* 9408 12090
* 1 12090
= 12560 12561
refl 12559
law 12563
subst 12562 6641 6608 9412 12564
= 1 12560
spec 9419 11504 9426
subst 12566 12559 12516 12567 12564
subst 12521 12559 12557 12565 12568
subst 12521 12557 12523 12558 12569
subst 12521 12523 12046 12556 12570
refl 12517
law 12572
subst 12520 12516 12046 12571 12573
* 6620 12048
* 10026 1
* 5 9374
= 12576 12577
spec 85 435 6616
spec 12578 12048 12579
* 6343 12048
* 6687 12091
* 1 12091
= 12582 12583
spec 9395 1 9396
refl 12581
law 12586
subst 12584 6343 6620 12585 12587
= 1 12582
spec 9424 1 9425
spec 6690 12048 12590
subst 12589 12581 12506 12591 12587
subst 12515 12581 12575 12588 12592
subst 12515 12575 12517 12580 12593
subst 12515 12517 12047 12574 12594
refl 12512
law 12596
subst 12514 12506 12047 12595 12597
+ 1 12509
= 12510 12599
= 12508 1
* 435 12039
* 1 12602
* 583 12083
* 5 12604
= 12605 59
= 12604 1
* 5 12536
* 17 12538
= 12609 70
refl 12608
law 12611
subst 12610 12536 12041 12541 12612
* 6608 112
spec 9405 112 9406
* 6641 112
* 9408 127
= 12617 6606
refl 12616
law 12619
subst 12618 6641 6608 9412 12620
= 1 12617
spec 9419 112 9426
subst 12622 12616 12602 12623 12620
subst 12607 12616 12614 12621 12624
subst 12607 12614 12608 12615 12625
subst 12607 12608 12042 12613 12626
refl 12603
law 12628
subst 12606 12602 12042 12627 12629
* 6620 12039
spec 12578 12039 12579
* 6343 12039
* 6687 12083
* 1 12083
= 12634 12635
refl 12633
law 12637
subst 12636 6343 6620 12585 12638
= 1 12634
spec 6690 12039 12590
subst 12640 12633 12505 12641 12638
subst 12601 12633 12631 12639 12642
subst 12601 12631 12603 12632 12643
subst 12601 12603 12043 12630 12644
refl 12507
law 12646
subst 12600 12505 12043 12645 12647
subst 12511 12512 12440 12598 12648
* 583 12113
+ 12508 9374
= 12650 12651
* 590 8
+ 9420 9373
= 12653 12654
all 12655
spec 74 435 3744
spec 12656 12040 12657
spec 12652 12049 12658
subst 12504 12507 12440 12649 12659
refl 12501
law 12661
subst 12503 12495 12440 12660 12662
+ 1 12498
= 12499 12664
= 12497 1
* 51 12040
* 51 12049
+ 12667 12668
* 51 12084
* 51 12092
+ 12670 12671
= 12672 1
+ 12040 12668
+ 12084 12671
= 12675 12113
spec 56 12049 3744
refl 12674
law 12678
subst 12676 12668 12049 12677 12679
+ 1 12671
= 12672 12681
spec 56 12040 3744
refl 12669
law 12684
subst 12682 12667 12040 12683 12685
subst 12673 12674 12435 12680 12686
* 51 12113
+ 12670 55
= 12688 12689
* 51 8
+ 233 55
= 12691 12692
all 12693
spec 74 51 3744
spec 12694 12040 12695
spec 12690 12049 12696
subst 12666 12669 12435 12687 12697
refl 12496
law 12699
subst 12665 12494 12435 12698 12700
subst 12500 12501 12441 12663 12701
spec 11648 12435 11649
subst 12439 12496 12441 12702 12703
subst 12439 12441 12069 12493 12704
* 4186 11443
* 11170 11450
= 12707 11646
= 11450 1
* 1 10026
+ 64 12710
* 12711 112
* 5 10028
+ 6612 12713
* 12714 127
= 12715 1
* 64 112
* 12710 112
+ 12717 12718
* 6612 127
* 12713 127
+ 12720 12721
= 12722 1
+ 12040 12718
+ 12084 12721
= 12725 12113
= 12721 1
* 10026 112
* 1 12728
* 10028 127
* 5 12730
= 12731 59
= 12730 1
* 5 9391
* 590 127
* 17 12735
= 12736 70
spec 10020 112 10021
refl 12734
law 12739
subst 12737 9391 11504 12738 12740
spec 10031 112 10032
subst 12733 12734 12048 12741 12742
refl 12729
law 12744
subst 12732 12728 12048 12743 12745
* 12713 1
* 5 10029
= 12747 12748
spec 85 10026 6616
spec 12749 112 12750
subst 12727 12729 12049 12746 12751
refl 12724
law 12753
subst 12726 12718 12049 12752 12754
+ 1 12721
= 12722 12756
spec 6615 112 6617
refl 12719
law 12759
subst 12757 12717 12040 12758 12760
subst 12723 12724 12435 12755 12761
* 12714 1
+ 6613 12747
= 12763 12764
+ 9388 5
* 12766 1
+ 9442 59
= 12767 12768
all 12769
spec 80 64 3744
spec 12770 12710 12771
spec 12765 112 12772
subst 12716 12719 12435 12762 12773
= 11450 6606
= 11449 1
+ 5 10026
* 12777 1
+ 17 10028
* 12779 5
= 12780 1
+ 59 12576
* 10028 5
+ 69 12783
= 12784 1
+ 64 12576
+ 6612 12783
+ 6612 1
= 12787 12788
= 12783 1
* 5 9394
* 5 590
* 17 12792
= 12793 1
* 64 583
spec 6615 583 6617
* 69 590
= 12797 10006
refl 2426
law 12799
subst 12798 59 64 6625 12800
= 1 12797
spec 84 583 6635
subst 12802 2426 12791 12803 12800
subst 12794 2426 12795 12801 12804
subst 12794 12795 12710 12796 12805
* 17 9420
= 12807 70
spec 10020 1 10021
refl 12577
law 12810
subst 12808 9374 9394 12809 12811
spec 10031 1 10032
subst 12790 12577 12791 12812 12813
subst 12790 12791 12710 12806 12814
refl 12786
law 12816
subst 12789 12576 12710 12815 12817
+ 1 12783
= 12784 12819
refl 12782
law 12821
subst 12820 59 64 6625 12822
subst 12785 12786 12711 12818 12823
* 12779 1
+ 70 10029
= 12825 12826
* 135 1
+ 324 59
= 12828 12829
all 12830
spec 80 5 3744
spec 12831 10026 12832
spec 12827 1 12833
subst 12781 12782 12711 12824 12834
= 11449 64
= 10338 1
* 11170 5
* 11233 17
= 12839 1
+ 233 6687
+ 11480 10035
= 12842 1
+ 5 6687
+ 17 10035
= 12845 25
refl 12844
law 12847
subst 12846 6687 10026 10038 12848
+ 1 10035
= 12842 12850
spec 56 5 3744
refl 12841
law 12853
subst 12851 233 5 12852 12854
subst 12843 12844 12777 12849 12855
spec 11682 5 11683
subst 12840 12841 12777 12856 12857
= 10338 6622
refl 973
law 12860
subst 12859 844 11170 11270 12861
subst 12837 12838 12777 12858 12862
refl 11442
law 12864
subst 12836 973 12777 12863 12865
subst 12776 12778 12711 12835 12866
subst 12775 11442 12711 12867 12034
subst 12709 12712 12435 12774 12868
refl 12706
law 12870
subst 12708 11443 12435 12869 12871
* 1 11450
= 11451 12873
refl 11444
law 12875
subst 12874 634 4186 11326 12876
subst 12434 12706 12436 12872 12877
subst 12434 12436 12069 12705 12878
refl 12431
law 12880
subst 12433 11444 12069 12879 12881
+ 1 11451
= 11452 12883
= 11448 1
+ 6603 12052
* 11170 12886
+ 9384 12072
* 11233 12888
= 12889 1
+ 12886 12059
+ 12888 1
+ 9384 12205
= 12892 12893
spec 12425 12052 12426
spec 12894 12059 12895
* 51 12886
* 583 12886
+ 12897 12898
* 51 12888
* 590 12888
+ 12900 12901
= 12902 1
+ 12886 12898
+ 12888 12901
= 12905 12892
= 12901 1
+ 12058 12055
spec 12347 12055 12348
* 583 6603
* 583 12052
+ 12910 12911
* 590 9384
* 590 12072
+ 12913 12914
= 12915 1
+ 12058 12911
+ 12079 12914
= 12918 12345
= 12914 1
* 583 12051
* 1 12921
* 590 12071
* 5 12923
= 12924 59
= 12923 1
* 583 12050
* 5 12927
* 590 12044
* 17 12929
= 12930 70
= 12929 1
* 583 435
* 127 12933
* 590 583
* 435 12935
= 12936 6343
spec 10020 435 10021
refl 12934
law 12939
subst 12937 12933 12044 12938 12940
* 12056 435
* 12077 1
* 435 9373
= 12943 12944
spec 6691 583 6692
spec 12945 435 12946
* 12538 435
* 590 435
* 12949 583
= 12950 9394
spec 10020 127 10021
refl 12948
law 12953
subst 12951 12538 12056 12952 12954
= 1 12950
* 12949 1
* 590 6343
= 12957 12958
spec 10050 127 10051
spec 12959 435 12960
subst 12956 12948 12927 12961 12954
subst 12932 12948 12942 12955 12962
subst 12932 12942 12934 12947 12963
subst 12932 12934 12053 12941 12964
refl 12928
law 12966
subst 12931 12927 12053 12965 12967
* 10026 12050
spec 10031 12050 10032
* 6687 12050
* 10035 12044
* 1 12044
= 12972 12973
refl 12971
law 12975
subst 12974 6687 10026 10038 12976
= 1 12972
spec 10045 12050 10052
subst 12978 12971 12921 12979 12976
subst 12926 12971 12969 12977 12980
subst 12926 12969 12928 12970 12981
subst 12926 12928 12054 12968 12982
refl 12922
law 12984
subst 12925 12921 12054 12983 12985
* 9394 12051
* 12792 1
* 5 9373
= 12988 12989
spec 85 583 6616
spec 12990 12051 12991
* 9374 12051
* 9420 12071
* 1 12071
= 12994 12995
refl 12993
law 12997
subst 12996 9374 9394 12809 12998
= 1 12994
spec 10050 1 10051
spec 9423 12051 13001
subst 13000 12993 12911 13002 12998
subst 12920 12993 12987 12999 13003
subst 12920 12987 12922 12992 13004
subst 12920 12922 12055 12986 13005
refl 12917
law 13007
subst 12919 12911 12055 13006 13008
+ 1 12914
= 12915 13010
= 12913 1
* 583 5785
* 1 13013
* 590 6344
* 5 13015
= 13016 59
= 13015 1
* 5 12538
* 17 12949
= 13020 70
refl 13019
law 13022
subst 13021 12538 12056 12952 13023
* 10026 127
spec 10031 127 10032
* 6687 127
* 10035 435
= 13028 6620
refl 13027
law 13030
subst 13029 6687 10026 10038 13031
= 1 13028
spec 10045 127 10052
subst 13033 13027 13013 13034 13031
subst 13018 13027 13025 13032 13035
subst 13018 13025 13019 13026 13036
subst 13018 13019 12057 13024 13037
refl 13014
law 13039
subst 13017 13013 12057 13038 13040
* 9394 5785
spec 12990 5785 12991
* 9374 5785
* 9420 6344
* 1 6344
= 13045 13046
refl 13044
law 13048
subst 13047 9374 9394 12809 13049
= 1 13045
spec 9423 5785 13001
subst 13051 13044 12910 13052 13049
subst 13012 13044 13042 13050 13053
subst 13012 13042 13014 13043 13054
subst 13012 13014 12058 13041 13055
refl 12912
law 13057
subst 13011 12910 12058 13056 13058
subst 12916 12917 12908 13009 13059
* 590 12131
+ 12913 9373
= 13061 13062
* 761 8
* 761 1
+ 10046 13065
= 13064 13066
all 13067
spec 74 583 3744
spec 13068 6603 13069
spec 13063 12052 13070
subst 12907 12912 12908 13060 13071
subst 12907 12908 12059 12909 13072
refl 12904
law 13074
subst 12906 12898 12059 13073 13075
+ 1 12901
= 12902 13077
= 12900 1
* 51 6603
* 51 12052
+ 13080 13081
* 51 9384
* 51 12072
+ 13083 13084
= 13085 1
+ 6603 13081
+ 9384 13084
= 13088 12131
spec 56 12052 3744
refl 13087
law 13091
subst 13089 13081 12052 13090 13092
+ 1 13084
= 13085 13094
spec 56 6603 3744
refl 13082
law 13097
subst 13095 13080 6603 13096 13098
subst 13086 13087 12886 13093 13099
* 51 12131
+ 13083 55
= 13101 13102
spec 12694 6603 12695
spec 13103 12052 13104
subst 13079 13082 12886 13100 13105
refl 12899
law 13107
subst 13078 12897 12886 13106 13108
subst 12903 12904 12891 13076 13109
spec 11682 12886 11683
subst 12890 12899 12891 13110 13111
subst 12890 12891 12061 12896 13112
* 11170 11440
* 11233 11447
= 13115 11680
= 11447 1
* 1 6608
+ 64 13118
* 13119 127
+ 6612 10002
* 13121 435
= 13122 1
* 13118 127
+ 6611 13124
* 10002 435
+ 9441 13126
= 13127 1
+ 6603 13124
+ 9384 13126
= 13130 12131
= 13126 1
* 6608 127
* 1 13133
* 9402 435
* 5 13135
= 13136 59
= 13135 1
* 5 5783
* 17 12933
= 13140 70
spec 9395 127 9396
refl 13139
law 13143
subst 13141 5783 12050 13142 13144
spec 9405 127 9406
subst 13138 13139 12051 13145 13146
refl 13134
law 13148
subst 13137 13133 12051 13147 13149
* 10002 1
* 5 9403
= 13151 13152
spec 85 6608 6616
spec 13153 127 13154
subst 13132 13134 12052 13150 13155
refl 13129
law 13157
subst 13131 13124 12052 13156 13158
+ 1 13126
= 13127 13160
refl 13125
law 13162
subst 13161 6611 6603 6618 13163
subst 13128 13129 12886 13159 13164
* 13121 1
+ 6613 13151
= 13166 13167
spec 12770 13118 12771
spec 13168 127 13169
subst 13123 13125 12886 13165 13170
= 11447 6620
= 11446 1
+ 1 6620
* 5 13174
* 17 12777
= 13176 1
* 5 6620
+ 59 13178
* 17 10026
+ 69 13180
= 13181 1
+ 64 13178
+ 6612 13180
= 13184 12788
= 13180 1
* 64 435
spec 6615 435 6617
= 9378 9394
refl 1539
law 13190
subst 13189 59 64 6625 13191
= 1 9378
spec 84 435 6635
subst 13193 1539 13178 13194 13191
subst 13186 1539 13187 13192 13195
subst 13186 13187 13118 13188 13196
refl 13183
law 13198
subst 13185 13178 13118 13197 13199
+ 1 13180
= 13181 13201
refl 13179
law 13203
subst 13202 59 64 6625 13204
subst 13182 13183 13119 13200 13205
* 112 8
+ 148 324
= 13207 13208
all 13209
spec 74 5 3744
spec 13210 1 13211
spec 72 6620 13212
subst 13177 13179 13119 13206 13213
= 11446 70
= 973 1
* 4186 1
= 12838 1
+ 55 6343
= 12841 1
+ 1 6343
= 12844 8
refl 13221
law 13223
subst 13222 6343 6620 12585 13224
+ 1 6687
= 12841 13226
spec 56 1 3744
refl 13219
law 13229
subst 13227 55 1 13228 13230
subst 13220 13221 13174 13225 13231
spec 11648 1 11649
subst 13218 13219 13174 13232 13233
= 973 64
refl 10335
law 13236
subst 13235 634 4186 11326 13237
subst 13216 13217 13174 13234 13238
refl 11439
law 13240
subst 13215 10335 13174 13239 13241
subst 13173 13175 13119 13214 13242
subst 13172 11439 13119 13243 11781
subst 13117 13120 12886 13171 13244
refl 13114
law 13246
subst 13116 11440 12886 13245 13247
* 1 11447
= 11448 13249
refl 11441
law 13251
subst 13250 844 11170 11270 13252
subst 12885 13114 12887 13248 13253
subst 12885 12887 12061 13113 13254
refl 11445
law 13256
subst 12884 11441 12061 13255 13257
subst 11453 12431 12070 12882 13258
subst 11453 12070 12065 12430 13259
subst 12066 11445 12065 13260 13257
* 5 12044
* 1 13262
+ 13263 12710
+ 13118 13264
+ 64 13265
* 13266 2894
* 17 12073
* 5 13268
+ 13269 12713
+ 10002 13270
+ 6612 13271
* 13272 2909
= 13273 1
+ 12040 6603
+ 13275 12100
+ 12084 9384
+ 13277 12105
= 13278 1
+ 13277 1
= 13280 12165
spec 12489 6603 12490
spec 13281 12100 13282
subst 13279 12110 12065 12163 13283
* 64 2894
* 13265 2894
+ 13285 13286
* 6612 2909
* 13271 2909
+ 13288 13289
= 13290 1
+ 13275 13286
+ 13277 13289
= 13293 13280
= 13289 1
+ 12043 12052
+ 13296 12177
+ 12086 12072
+ 13298 12182
= 13299 1
+ 13298 1
= 13301 12231
* 112 12077
* 17 13303
+ 13304 5
+ 13305 1
+ 13304 8
= 13306 13307
all 13308
spec 23 12043 3744
spec 13309 12052 13310
spec 13302 12177 13311
subst 13300 12194 12100 12229 13312
* 13118 2894
* 13264 2894
+ 13314 13315
* 10002 2909
* 13270 2909
+ 13317 13318
= 13319 1
+ 13296 13315
+ 13298 13318
= 13322 13301
= 13318 1
+ 12047 12055
+ 13325 12251
+ 12089 12076
+ 13327 12256
= 13328 1
+ 13327 1
= 13330 12299
* 435 12283
* 112 13332
* 17 13333
+ 13334 5
+ 13335 1
+ 13334 8
= 13336 13337
all 13338
spec 23 12047 3744
spec 13339 12055 13340
spec 13331 12251 13341
subst 13329 12275 12177 12297 13342
* 13263 2894
* 12710 2894
+ 13344 13345
* 13269 2909
* 12713 2909
+ 13347 13348
= 13349 1
+ 13325 13345
+ 13327 13348
= 13352 13330
= 13348 1
* 12710 127
+ 12718 13355
* 12713 435
+ 12721 13357
= 13358 1
+ 12049 13355
+ 12092 13357
= 13361 12129
= 13357 1
* 1 13025
* 10028 435
* 5 13365
= 13366 59
= 13365 1
subst 13368 13019 12057 13024 13026
refl 13364
law 13370
subst 13367 13025 12057 13369 13371
spec 12749 127 12750
subst 13363 13364 12058 13372 13373
refl 13360
law 13375
subst 13362 13355 12058 13374 13376
+ 1 13357
= 13358 13378
refl 13356
law 13380
subst 13379 12718 12049 12752 13381
subst 13359 13360 12251 13377 13382
* 12713 128
+ 12721 12747
= 13384 13385
* 112 761
* 17 13387
* 13388 8
* 13388 5
* 13388 1
+ 13390 13391
= 13389 13392
all 13393
spec 74 12710 3744
spec 13394 112 13395
spec 13386 127 13396
subst 13354 13356 12251 13383 13397
refl 13351
law 13399
subst 13353 13345 12251 13398 13400
+ 1 13348
= 13349 13402
= 13347 1
* 13263 112
* 13263 127
+ 13405 13406
* 13269 127
* 13269 435
+ 13408 13409
= 13410 1
+ 12047 13406
+ 12089 13409
= 13413 12127
= 13409 1
* 13262 127
* 1 13416
* 13268 435
* 5 13418
= 13419 59
= 13418 1
* 12044 127
* 5 13422
* 12073 435
* 17 13424
= 13425 70
= 13424 1
* 435 12056
* 583 12077
= 13429 1
* 12050 583
* 12044 1
* 435 9374
= 13432 13433
spec 6691 435 6692
spec 13434 583 13435
* 5783 583
* 12933 590
= 13438 10006
refl 13437
law 13440
subst 13439 5783 12050 13142 13441
= 1 13438
* 12933 1
* 583 6343
= 13444 13445
spec 9424 127 9425
spec 13446 583 13447
subst 13443 13437 13428 13448 13441
subst 13430 13437 13431 13442 13449
subst 13430 13431 12053 13436 13450
* 435 12538
* 583 12949
= 13453 9374
refl 13452
law 13455
subst 13454 12538 12056 12952 13456
* 12073 1
* 583 9373
= 13458 13459
spec 9424 583 9425
spec 13460 127 13461
subst 13427 13452 13428 13457 13462
subst 13427 13428 12053 13451 13463
refl 13423
law 13465
subst 13426 13422 12053 13464 13466
* 13268 1
* 17 13458
= 13468 13469
spec 6633 12044 6634
spec 13470 127 13471
subst 13421 13423 12054 13467 13472
refl 13417
law 13474
subst 13420 13416 12054 13473 13475
* 13269 1
* 5 13468
= 13477 13478
spec 85 13262 6616
spec 13479 127 13480
subst 13415 13417 12055 13476 13481
refl 13412
law 13483
subst 13414 13406 12055 13482 13484
+ 1 13409
= 13410 13486
= 13408 1
* 13262 112
* 1 13489
* 13268 127
* 5 13491
= 13492 59
= 13491 1
* 12044 112
* 5 13495
* 12073 127
* 17 13497
= 13498 70
= 13497 1
* 435 9391
* 583 12735
= 13502 9374
refl 13501
law 13504
subst 13503 9391 11504 12738 13505
spec 13460 112 13461
subst 13500 13501 12522 13506 13507
subst 13500 12522 12045 12553 13508
refl 13496
law 13510
subst 13499 13495 12045 13509 13511
spec 13470 112 13471
subst 13494 13496 12046 13512 13513
refl 13490
law 13515
subst 13493 13489 12046 13514 13516
spec 13479 112 13480
subst 13488 13490 12047 13517 13518
refl 13407
law 13520
subst 13487 13405 12047 13519 13521
subst 13411 13412 13325 13485 13522
* 13269 128
+ 13408 13477
= 13524 13525
* 112 12283
* 17 13527
* 13528 8
* 13528 5
* 13528 1
+ 13530 13531
= 13529 13532
all 13533
spec 74 13263 3744
spec 13534 112 13535
spec 13526 127 13536
subst 13404 13407 13325 13523 13537
refl 13346
law 13539
subst 13403 13344 13325 13538 13540
subst 13350 13351 13326 13401 13541
* 13270 1
+ 13477 12747
= 13543 13544
+ 13528 5
* 13546 1
+ 13531 59
= 13547 13548
all 13549
spec 80 13263 3744
spec 13550 12710 13551
spec 13545 2894 13552
subst 13324 13346 13326 13542 13553
subst 13324 13326 12177 13343 13554
refl 13321
law 13556
subst 13323 13315 12177 13555 13557
+ 1 13318
= 13319 13559
= 13317 1
* 13118 112
+ 13562 13124
* 10002 127
+ 13564 13126
= 13565 1
+ 12043 13124
+ 12086 13126
= 13568 12120
refl 13567
law 13570
subst 13569 13124 12052 13156 13571
= 13565 13160
= 13564 1
* 1 12614
* 9402 127
* 5 13576
= 13577 59
= 13576 1
subst 13579 12608 12042 12613 12615
refl 13575
law 13581
subst 13578 12614 12042 13580 13582
spec 13153 112 13154
subst 13574 13575 12043 13583 13584
refl 13563
law 13586
subst 13573 13562 12043 13585 13587
subst 13566 13567 13296 13572 13588
* 10002 128
+ 13564 13151
= 13590 13591
* 17 11573
* 13593 8
* 13593 5
* 13593 1
+ 13595 13596
= 13594 13597
all 13598
spec 74 13118 3744
spec 13599 112 13600
spec 13592 127 13601
subst 13561 13563 13296 13589 13602
refl 13316
law 13604
subst 13560 13314 13296 13603 13605
subst 13320 13321 13297 13558 13606
* 13271 1
+ 13151 13543
= 13608 13609
+ 13593 5
* 13611 1
+ 13596 59
= 13612 13613
all 13614
spec 80 13118 3744
spec 13615 13264 13616
spec 13610 2894 13617
subst 13295 13316 13297 13607 13618
subst 13295 13297 12100 13313 13619
refl 13292
law 13621
subst 13294 13286 12100 13620 13622
+ 1 13289
= 13290 13624
= 13288 1
+ 12717 6611
+ 12720 9441
= 13628 1
+ 12040 6611
+ 12084 9441
= 13631 12113
refl 13630
law 13633
subst 13632 6611 6603 6618 13634
+ 1 9441
= 13628 13636
refl 13627
law 13638
subst 13637 12717 12040 12758 13639
subst 13629 13630 13275 13635 13640
* 6612 128
+ 12720 6613
= 13642 13643
* 9388 8
* 9388 5
+ 13646 9442
= 13645 13647
all 13648
spec 74 64 3744
spec 13649 112 13650
spec 13644 127 13651
subst 13626 13627 13275 13641 13652
refl 13287
law 13654
subst 13625 13285 13275 13653 13655
subst 13291 13292 13276 13623 13656
* 13272 1
+ 6613 13608
= 13658 13659
spec 12770 13265 12771
spec 13660 2894 13661
subst 13274 13287 13276 13657 13662
subst 13274 13276 12065 13284 13663
* 13266 892
* 13272 1686
= 13666 13658
refl 13665
law 13668
subst 13667 892 2894 3756 13669
* 1 1686
= 11437 13671
= 11436 1
* 12777 13174
* 12779 12777
= 13675 1
+ 13119 13264
+ 13121 1
+ 10002 1
+ 6612 13679
= 13678 13680
+ 12766 1
+ 9388 8
= 13682 13683
all 13684
spec 23 64 3744
spec 13685 13118 13686
spec 13681 13264 13687
* 10026 13174
+ 13175 13689
* 10028 12777
+ 13176 13691
= 13692 1
+ 13119 13689
+ 13121 13691
= 13695 13678
= 13691 1
+ 12710 13263
+ 12713 1
+ 1 12713
= 13699 13700
spec 15 12710 3744
spec 13701 13263 13702
* 10026 6620
+ 12576 13704
* 10028 10026
+ 12783 13706
= 13707 1
+ 12710 13704
+ 12713 13706
= 13710 13699
= 13706 1
* 5 12973
* 5 12073
* 17 13714
= 13715 1
* 64 12044
spec 6615 12044 6617
* 59 12044
* 69 12073
* 1 12073
= 13720 13721
refl 13719
law 13723
subst 13722 59 64 6625 13724
= 1 13720
spec 84 12044 6635
subst 13726 13719 13713 13727 13724
subst 13716 13719 13717 13725 13728
subst 13716 13717 13263 13718 13729
* 583 6620
* 5 13731
* 590 10026
* 17 13733
= 13734 70
= 13733 1
* 1 12933
* 5 12935
= 13738 59
refl 13737
law 13740
subst 13739 12933 12044 12938 13741
* 9394 435
spec 12990 435 12991
* 9374 435
* 9420 583
= 13746 9394
refl 13745
law 13748
subst 13747 9374 9394 12809 13749
= 1 13746
spec 9423 435 13001
subst 13751 13745 13731 13752 13749
subst 13736 13745 13743 13750 13753
subst 13736 13743 13737 13744 13754
subst 13736 13737 12973 13742 13755
refl 13732
law 13757
subst 13735 13731 12973 13756 13758
spec 10031 6620 10032
subst 13712 13732 13713 13759 13760
subst 13712 13713 13263 13730 13761
refl 13709
law 13763
subst 13711 13704 13263 13762 13764
+ 1 13706
= 13707 13766
refl 13705
law 13768
subst 13767 12576 12710 12815 13769
subst 13708 13709 13698 13765 13770
* 10028 8
+ 12783 10029
= 13772 13773
* 13387 8
* 13387 5
* 13387 1
+ 13776 13777
= 13775 13778
all 13779
spec 74 10026 3744
spec 13780 1 13781
spec 13774 6620 13782
subst 13697 13705 13698 13771 13783
subst 13697 13698 13264 13703 13784
refl 13694
law 13786
subst 13696 13689 13264 13785 13787
+ 1 13691
= 13692 13789
refl 13690
law 13791
subst 13790 13175 13119 13214 13792
subst 13693 13694 13677 13788 13793
spec 12827 13174 12833
subst 13676 13690 13677 13794 13795
subst 13676 13677 13266 13688 13796
* 12777 10335
* 12779 973
= 13799 12825
refl 13798
law 13801
subst 13800 10335 13174 13239 13802
* 1 973
= 11436 13804
refl 10336
law 13806
subst 13805 973 12777 12863 13807
subst 13673 13798 13674 13803 13808
subst 13673 13674 13266 13797 13809
refl 10337
law 13811
subst 13672 10336 13266 13810 13812
subst 11438 13665 13267 13670 13813
subst 11438 13267 12065 13664 13814
subst 11438 12065 11445 13261 13815
subst 11438 11445 10338 12038 13816
mp 10339 11435 13817
mp 10334 3744 13818
intro 13819
gen 13820
mp 5716 5717 13821
intro 13822
dne 13823
mp 10303 3744 13824
intro 13825
gen 13826
mp 5716 5717 13827
intro 13828
dne 13829
mp 10271 3744 13830
intro 13831
gen 13832
mp 5716 5717 13833
intro 13834
dne 13835
intro 13836
intro 13837
intro 13838
gen 13839
gen 13840
gen 13841
gen 13842
gen 13843
mp 1724 10246 13844
intro 13845
mp 1211 3744 3744
intro 13847
intro 13848
mp 1213 3744 13849
intro 13850
dne 13851
spec 1106 112 3744
mp 1034 13853 3744
intro 13854
mp 1108 13852 13855
= 6619 112
= 9382 127
* 4817 590
= 13859 435
* 5783 761
= 13861 583
* 12933 794
= 13863 1
= 1 590
= 5721 1122
imp 13866 89
all 13867
imp 13868 89
+ 1127 794
= 17 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13869 13875
imp 13876 89
imp 13877 89
imp 1118 13878
imp 13879 89
imp 13880 89
imp 247 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
= 5875 2201
imp 13890 89
all 13891
imp 13892 89
+ 2206 894
= 17 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 89
imp 2198 13902
imp 13903 89
imp 13904 89
imp 247 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
= 736 2201
imp 13914 89
all 13915
imp 13916 89
+ 2206 112
= 17 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13925 89
imp 2198 13926
imp 13927 89
imp 13928 89
imp 247 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
= 590 1
imp 13937 13938
imp 13913 13939
= 736 3329
imp 13941 89
all 13942
imp 13943 89
+ 3334 112
= 17 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13944 13950
imp 13951 89
imp 13952 89
imp 3326 13953
imp 13954 89
imp 13955 89
imp 247 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 104
imp 3354 13965
all 13966
spec 1441 894 3744
spec 13967 583 13968
spec 13940 17 13969
mp 13889 13970 3744
mp 1147 13971 3744
refl 583
law 13973
subst 13865 583 17 13972 13974
* 6620 794
= 13976 112
= 1 583
= 2178 1159
imp 13979 89
all 13980
imp 13981 89
+ 1164 761
= 17 13983
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
imp 13982 13988
imp 13989 89
imp 13990 89
imp 1155 13991
imp 13992 89
imp 13993 89
imp 247 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
= 736 1122
imp 14003 89
all 14004
imp 14005 89
+ 1127 112
= 17 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14006 14012
imp 14013 89
imp 14014 89
imp 1118 14015
imp 14016 89
imp 14017 89
imp 247 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
= 583 1
imp 14026 14027
imp 13889 14028
imp 13937 104
imp 3179 14030
all 14031
spec 1441 794 3744
spec 14032 435 14033
spec 14029 5 14034
mp 14002 14035 3744
mp 1184 14036 3744
refl 435
law 14038
subst 13978 435 5 14037 14039
* 70 794
= 14041 112
= 1 435
= 1097 1513
imp 14044 89
all 14045
imp 14046 89
+ 1518 590
= 17 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14047 14053
imp 14054 89
imp 14055 89
imp 1510 14056
imp 14057 89
imp 14058 89
imp 247 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
= 2178 1478
imp 14068 89
all 14069
imp 14070 89
+ 1483 761
= 17 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14071 14077
imp 14078 89
imp 14079 89
imp 1475 14080
imp 14081 89
imp 14082 89
imp 247 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 6047 4816
imp 14091 14092
= 736 1159
imp 14094 89
all 14095
imp 14096 89
+ 1164 112
= 17 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14097 14103
imp 14104 89
imp 14105 89
imp 1155 14106
imp 14107 89
imp 14108 89
imp 247 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 104
imp 1184 14118
all 14119
spec 1441 590 3744
spec 14120 127 14121
spec 14093 1 14122
mp 14067 14123 3744
imp 582 286
all 14125
all 14126
* 369 5
s 14128
= 633 14129
imp 14130 89
all 14131
imp 14132 89
* 1 14129
+ 14134 127
= 17 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 14133 14140
imp 14141 89
imp 14142 89
imp 14127 14143
imp 14144 89
imp 14145 89
imp 247 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
+ 794 590
= 1109 14155
+ 1 761
= 4205 14157
= 127 761
imp 14158 14159
= 3753 13
= 435 5
imp 14161 14162
all 14163
spec 46 112 3744
spec 14164 590 14165
spec 14160 794 14166
= 4444 1
+ 894 761
= 1 14169
refl 14155
law 14171
subst 14170 14155 894 3744 14172
subst 14168 894 14155 14173 3744
mp 14156 14167 14174
subst 14154 112 590 14175 3744
mp 4870 14124 14176
refl 127
law 14178
subst 14043 127 1 14177 14179
subst 14042 1 127 14180 3744
subst 13977 5 435 14040 14181
subst 13864 17 583 13975 14182
intro 14183
mp 1186 3744 3744
intro 14185
intro 14186
mp 1188 3744 14187
intro 14188
dne 14189
mp 1186 14184 14190
intro 14191
mp 999 3744 3744
intro 14193
intro 14194
mp 1188 3744 14195
intro 14196
dne 14197
mp 999 14192 14198
intro 14199
mp 1189 3744 3744
intro 14201
intro 14202
mp 1191 3744 14203
intro 14204
dne 14205
mp 1189 14200 14206
intro 14207
mp 1184 3744 3744
intro 14209
intro 14210
mp 1191 3744 14211
intro 14212
dne 14213
mp 1184 14208 14214
intro 14215
mp 1192 3744 3744
intro 14217
intro 14218
mp 1194 3744 14219
intro 14220
dne 14221
mp 1192 14216 14222
intro 14223
mp 1147 3744 3744
intro 14225
intro 14226
mp 1194 3744 14227
intro 14228
dne 14229
mp 1147 14224 14230
intro 14231
mp 1195 3744 3744
intro 14233
intro 14234
mp 1197 3744 14235
intro 14236
dne 14237
mp 1195 14232 14238
intro 14239
mp 1110 3744 3744
intro 14241
intro 14242
mp 1197 3744 14243
intro 14244
dne 14245
mp 1110 14240 14246
intro 14247
mp 1198 14248 3744
mp 13862 3744 14249
intro 14250
gen 14251
mp 1200 3744 14252
intro 14253
dne 14254
mp 13860 3744 14255
intro 14256
gen 14257
mp 1203 3744 14258
intro 14259
dne 14260
mp 13858 3744 14261
intro 14262
gen 14263
mp 1206 3744 14264
intro 14265
dne 14266
mp 13857 3744 14267
intro 14268
gen 14269
mp 1209 13856 14270
intro 14271
dne 14272
intro 14273
intro 14274
intro 14275
intro 14276
intro 14277
gen 14278
gen 14279
gen 14280
gen 14281
gen 14282
gen 14283
gen 14284
mp 1454 13846 14285
intro 14286
= 633 10155
imp 14288 89
all 14289
imp 14290 89
+ 10160 127
= 17 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14299 89
imp 10153 14300
imp 14301 89
imp 14302 89
imp 247 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 10180 104
imp 14311 14312
all 14313
all 14314
imp 1441 14315
all 14316
imp 1341 104
imp 1282 14318
all 14319
all 14320
ind 1441
spec 1343 5 3744
mp 1282 14323 3744
subst 4844 51 1 10141 14324
intro 14325
intro 14326
gen 14327
gen 14328
mp 14321 14322 14329
= 17 374
imp 14331 89
imp 999 14332
imp 14333 89
imp 14334 89
all 14335
= 169 903
imp 14337 89
all 14338
imp 14339 89
imp 14340 286
all 14341
all 14342
* 7324 5
s 14344
= 736 14345
imp 14346 89
all 14347
imp 14348 89
* 1 14345
+ 14350 112
= 17 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14349 14356
imp 14357 89
imp 14358 89
imp 14343 14359
imp 14360 89
imp 14361 89
imp 247 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
= 5 642
imp 14371 89
imp 9343 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14370 14377
spec 1412 17 3744
spec 14378 5 14379
mp 14311 14380 3744
= 17 642
imp 14382 89
imp 9343 14383
imp 14384 89
imp 14385 89
all 14386
= 633 14345
imp 14388 89
all 14389
imp 14390 89
+ 14350 127
= 17 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14391 14397
imp 14398 89
imp 14399 89
imp 14343 14400
imp 14401 89
imp 14402 89
imp 247 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
= 169 1043
imp 14412 89
all 14413
imp 14414 89
imp 14415 286
all 14416
all 14417
* 7681 5
s 14419
= 736 14420
imp 14421 89
all 14422
imp 14423 89
* 1 14420
+ 14425 112
= 17 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14424 14431
imp 14432 89
imp 14433 89
imp 14418 14434
imp 14435 89
imp 14436 89
imp 247 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
= 5 10335
imp 14446 89
imp 2311 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14445 14452
spec 1412 112 3744
spec 14453 5 14454
mp 14411 14455 3744
= 11455 1
mp 14382 3744 3744
intro 14458
intro 14459
mp 14384 3744 14460
intro 14461
dne 14462
subst 8051 17 642 14463 8053
= 11455 10335
imp 2311 4844
imp 930 14466
imp 4843 104
imp 1820 14468
all 14469
spec 14470 5 3744
spec 14467 1 14471
= 112 639
imp 14473 89
imp 965 14474
intro 4356
intro 14476
mp 14475 3744 14477
intro 14478
dne 14479
mp 965 14472 14480
mp 9343 3744 3744
intro 14482
intro 14483
mp 14384 3744 14484
intro 14485
dne 14486
mp 9343 14481 14487
refl 639
law 14489
subst 14465 5 1 14488 14490
subst 14457 642 17 14464 14491
mp 14473 3744 3744
intro 14493
intro 14494
mp 14475 3744 14495
intro 14496
dne 14497
subst 9381 639 17 14492 14498
mp 8028 3744 14499
intro 14500
gen 14501
mp 14387 14456 14502
intro 14503
dne 14504
mp 37 3744 14505
intro 14506
gen 14507
mp 14336 14381 14508
intro 14509
dne 14510
intro 14511
intro 14512
gen 14513
gen 14514
intro 14515
gen 14516
mp 14317 14330 14517
mp 1442 14287 14518
intro 14519
imp 14336 89
= 112 642
imp 14522 89
imp 9343 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
s 11455
= 7 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 5
= 112 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
imp 14542 89
all 14543
= 435 259
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 257 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
all 14554
spec 406 5 3744
spec 14555 1 14556
spec 404 112 14557
= 127 10335
imp 14559 89
imp 2311 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
spec 14563 1 3744
= 127 240
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 238 14571
imp 14572 89
= 583 259
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 257 14578
imp 14579 89
= 583 278
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
imp 276 14585
imp 14586 89
imp 14580 14587
imp 969 14588
all 14589
all 14590
= 169 974
imp 14592 89
all 14593
imp 14594 89
+ 979 17
= 127 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14595 14601
imp 14602 89
imp 14603 89
imp 14591 14604
imp 14605 89
imp 14606 89
imp 14573 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
spec 9341 17 3744
s 11480
= 232 14614
imp 14615 89
all 14616
imp 14617 89
* 1 14614
+ 14619 51
= 112 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14618 14625
imp 14626 89
* 270 127
s 14628
= 269 14629
imp 14630 89
all 14631
imp 14632 89
* 1 14629
+ 14634 267
= 435 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14633 14640
imp 14641 89
imp 818 14642
imp 1372 14643
all 14644
all 14645
imp 14646 14543
imp 14647 89
imp 14648 89
imp 14627 14649
imp 14650 89
spec 14610 5 3744
mp 14627 3744 3744
= 7 455
imp 14654 89
all 14655
imp 14656 89
* 1 455
+ 14658 5
= 583 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
+ 14129 1
* 6902 435
s 14668
= 14667 14669
imp 14670 89
all 14671
imp 14672 89
* 1 14669
+ 14674 14128
= 583 14675
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 14673 14680
imp 14681 89
imp 14666 14682
imp 7823 14683
* 270 583
s 14685
= 269 14686
imp 14687 89
all 14688
imp 14689 89
* 1 14686
+ 14691 267
= 590 14692
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14690 14697
imp 14698 89
imp 599 14699
imp 14415 14700
all 14701
spec 14702 5 3744
spec 14684 1 14703
= 2184 938
imp 14705 89
all 14706
imp 14707 89
= 736 5
imp 14709 89
all 14710
imp 14711 89
imp 3871 14712
imp 4057 14713
imp 108 8036
imp 7141 14715
all 14716
spec 125 6 3744
spec 14717 583 14718
spec 14714 844 14719
mp 1372 14720 3744
spec 102 583 3744
mp 14708 14721 14722
mp 10150 14704 14723
mp 818 14724 3744
intro 14725
intro 14726
gen 14727
gen 14728
mp 14646 3744 14729
mp 14542 14730 3744
intro 14731
mp 14648 14653 14732
intro 14733
mp 14651 14652 14734
intro 14735
mp 14612 14613 14736
intro 14737
mp 9343 3744 14738
+ 1377 1
* 1643 17
s 14741
= 14740 14742
imp 14743 89
all 14744
imp 14745 89
* 1 14742
+ 14747 1376
= 112 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14746 14753
imp 14754 89
= 633 14742
imp 14756 89
all 14757
imp 14758 89
+ 14747 127
= 112 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
* 7324 112
s 14768
= 902 14769
imp 14770 89
all 14771
imp 14772 89
* 1 14769
+ 14774 435
= 127 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14773 14780
imp 14781 89
= 7 14769
imp 14783 89
all 14784
imp 14785 89
+ 14774 5
= 127 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 14786 14792
imp 14793 89
imp 14794 9381
imp 14782 14795
* 7681 127
s 14797
= 169 14798
imp 14799 89
all 14800
imp 14801 89
* 1 14798
+ 14803 17
= 435 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14802 14809
imp 14810 89
= 7 14798
imp 14812 89
all 14813
imp 14814 89
+ 14803 5
= 435 14816
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 14815 14821
imp 14822 89
imp 14823 104
imp 14811 14824
all 14825
= 169 455
imp 14827 89
all 14828
imp 14829 89
+ 14658 17
= 583 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 14830 14836
imp 14837 89
imp 14666 104
imp 14838 14839
all 14840
all 14841
= 590 533
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 531 14847
imp 14848 89
= 590 688
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 687 14854
imp 14855 89
imp 14856 104
imp 14849 14857
all 14858
all 14859
all 14860
spec 701 17 3744
spec 14861 5 14862
spec 14842 632 14863
spec 14826 112 14864
spec 14796 642 14865
mp 14767 14866 3744
= 902 634
imp 14868 89
all 14869
imp 14870 89
= 2921 844
imp 14872 89
all 14873
imp 14874 89
s 11458
= 7 14876
imp 14877 89
all 14878
imp 14879 89
* 1 14876
+ 14881 5
= 127 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14880 14887
imp 14888 89
+ 974 1
= 14890 14769
imp 14891 89
all 14892
imp 14893 89
+ 14774 973
= 127 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14894 14900
imp 14901 89
imp 14889 14902
imp 14875 14903
imp 10150 14643
all 14905
spec 14906 127 3744
spec 14904 1 14907
spec 92 632 3744
mp 14871 14908 14909
mp 14542 14910 3744
mp 14755 14867 14911
mp 14522 14739 14912
intro 14913
mp 14525 14566 14914
intro 14915
mp 14565 3744 14916
intro 14917
gen 14918
mp 14544 14558 14919
intro 14920
dne 14921
intro 14922
mp 1356 3744 3744
intro 14924
intro 14925
mp 1358 3744 14926
intro 14927
dne 14928
mp 1356 14923 14929
intro 14930
mp 851 3744 3744
intro 14932
intro 14933
mp 1358 3744 14934
intro 14935
dne 14936
mp 851 14931 14937
intro 14938
mp 1359 3744 3744
intro 14940
intro 14941
mp 1361 3744 14942
intro 14943
dne 14944
mp 1359 14939 14945
intro 14946
mp 247 3744 3744
intro 14948
intro 14949
mp 1361 3744 14950
intro 14951
dne 14952
mp 247 14947 14953
intro 14954
mp 1362 14955 3744
mp 14528 3744 14956
intro 14957
gen 14958
mp 1364 3744 14959
intro 14960
dne 14961
mp 14521 3744 14962
intro 14963
gen 14964
mp 1367 3744 14965
intro 14966
dne 14967
intro 14968
gen 14969
gen 14970
mp 1413 14520 14971
intro 14972
= 5 51
= 17 51
= 633 14614
imp 14976 89
all 14977
imp 14978 89
+ 14619 127
= 112 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14979 14985
imp 14986 89
= 7 14614
imp 14988 89
all 14989
imp 14990 89
+ 14619 5
= 112 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14991 14997
imp 14998 89
imp 14999 5110
imp 14987 15000
s 11483
= 169 15002
imp 15003 89
all 15004
imp 15005 89
* 1 15002
+ 15007 17
= 127 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15006 15013
imp 15014 89
= 7 15002
imp 15016 89
all 15017
imp 15018 89
+ 15007 5
= 127 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15019 15025
imp 15026 89
imp 15027 104
imp 15015 15028
all 15029
= 583 533
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 531 15035
imp 15036 89
= 583 688
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 687 15042
imp 15043 89
imp 15044 104
imp 15037 15045
all 15046
all 15047
all 15048
spec 701 5 3744
spec 15049 1 15050
spec 699 0 15051
spec 15030 17 15052
spec 15001 51 15053
mp 1329 15054 3744
mp 247 15055 3744
intro 15056
mp 1329 3744 3744
intro 15058
intro 15059
mp 1331 3744 15060
intro 15061
dne 15062
mp 1329 15057 15063
intro 15064
mp 289 3744 3744
intro 15066
intro 15067
mp 1331 3744 15068
intro 15069
dne 15070
mp 289 15065 15071
intro 15072
mp 1332 3744 3744
intro 15074
intro 15075
mp 1334 3744 15076
intro 15077
dne 15078
mp 1332 15073 15079
intro 15080
mp 1334 3744 14950
intro 15082
dne 15083
mp 247 15081 15084
intro 15085
mp 1335 15086 3744
mp 14975 3744 15087
intro 15088
gen 15089
mp 1337 3744 15090
intro 15091
dne 15092
mp 14974 3744 15093
intro 15094
gen 15095
mp 1340 3744 15096
intro 15097
dne 15098
intro 15099
gen 15100
mp 1344 14973 15101
intro 15102
imp 204 89
spec 630 1 3744
spec 629 5 15105
mp 15104 15106 3744
mp 186 3744 15107
intro 15108
dne 15109
intro 15110
gen 15111
gen 15112
mp 1317 15103 15113
intro 15114
imp 251 1231
= 2 17
imp 15117 89
all 15118
imp 15119 89
= 1233 435
imp 930 1291
imp 15122 89
imp 15123 89
imp 15121 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15120 15138
imp 15139 89
imp 15116 15140
imp 15141 89
* 55 51
= 15143 1
+ 0 5
= 15145 5
+ 0 17
= 15147 17
= 15143 5
= 736 0
imp 15150 89
all 15151
imp 15152 89
imp 15153 1231
= 2 112
imp 15155 89
all 15156
imp 15157 89
= 1233 583
imp 1070 1291
imp 15160 89
imp 15161 89
imp 15159 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15158 15176
imp 15177 89
imp 15154 15178
imp 15179 89
imp 15149 15180
imp 1402 15181
imp 301 15182
imp 1437 15183
imp 15148 15184
= 1233 112
= 633 0
imp 15187 89
all 15188
imp 15189 89
imp 15190 1231
= 2 127
imp 15192 89
all 15193
imp 15194 89
= 1233 590
imp 1796 1291
imp 15197 89
imp 15198 89
imp 15196 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15195 15213
imp 15214 89
imp 15191 15215
imp 15216 89
imp 1284 15217
imp 999 15218
imp 1282 15219
imp 2177 15220
imp 15186 15221
all 15222
+ 0 127
= 15224 127
= 902 0
imp 15226 89
all 15227
imp 15228 89
imp 15229 1231
= 2 435
imp 15231 89
all 15232
imp 15233 89
= 1233 761
imp 1503 1291
imp 15236 89
imp 15237 89
imp 15235 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15234 15252
imp 15253 89
imp 15230 15254
imp 15255 89
imp 1284 15256
imp 9343 15257
imp 1282 15258
imp 1258 15259
imp 15225 15260
all 15261
all 15262
= 2921 0
imp 15264 89
all 15265
imp 15266 89
imp 15267 1231
= 2 583
imp 15269 89
all 15270
imp 15271 89
= 1233 794
imp 7298 1291
imp 15274 89
imp 15275 89
imp 15273 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15272 15290
imp 15291 89
imp 15268 15292
imp 15293 89
imp 1284 15294
imp 999 15295
imp 1282 15296
imp 930 15297
imp 15121 15298
all 15299
all 15300
all 15301
= 1097 0
imp 15303 89
all 15304
imp 15305 89
imp 15306 1102
= 2 590
imp 15308 89
all 15309
imp 15310 89
= 1233 894
imp 1282 1190
imp 15313 89
imp 15314 89
imp 1147 15315
imp 15316 89
imp 15317 89
imp 15312 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15311 15332
imp 15333 89
imp 15307 15334
imp 15335 89
imp 1096 15336
imp 999 15337
imp 1282 15338
imp 1070 15339
imp 15159 15340
all 15341
all 15342
all 15343
all 15344
spec 9262 0 9263
spec 15345 51 15346
spec 15302 5 15347
spec 15263 1 15348
spec 15223 51 15349
spec 15185 1 15350
spec 3 5 3744
mp 15146 15351 15352
mp 843 15353 3744
mp 301 15354 3744
mp 843 15355 3744
* 233 51
= 15357 1
= 15357 52
refl 15143
law 15360
subst 15359 55 1 13228 15361
subst 15358 52 1 9279 15362
mp 15144 15356 15363
mp 15142 3744 15364
intro 15365
gen 15366
mp 887 9024 15367
intro 15368
dne 15369
gen 15370
mp 1313 15115 15371
intro 15372
spec 181 583 3744
= 2178 5
imp 15375 89
all 15376
imp 15377 89
imp 2527 15378
imp 2182 15379
= 5721 5
imp 15381 89
all 15382
imp 15383 89
imp 108 15384
imp 5725 15385
all 15386
spec 125 844 3744
spec 15387 435 15388
spec 15380 583 15389
mp 1101 15390 3744
mp 1108 15391 13855
mp 9182 15374 15392
intro 15393
dne 15394
intro 15395
mp 1103 3744 15396
+ 761 583
= 15398 794
imp 4843 4888
imp 15400 89
imp 15401 89
imp 2619 15402
imp 15403 89
imp 15404 89
imp 7298 15405
imp 15406 89
imp 15407 89
imp 15399 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
spec 1208 112 3744
+ 590 435
= 15421 761
= 1097 1478
imp 15423 89
all 15424
imp 15425 89
+ 1483 590
= 17 15427
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 15426 15432
imp 15433 89
imp 15434 89
imp 1475 15435
imp 15436 89
imp 15437 89
imp 247 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 11737 89
imp 2311 15447
imp 15448 89
imp 15449 89
imp 1538 15450
imp 15451 89
imp 15452 89
imp 15446 15453
imp 15454 89
imp 15455 89
imp 15422 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
spec 15417 17 3744
= 7562 590
= 2921 1513
imp 15467 89
all 15468
imp 15469 89
+ 1518 583
= 17 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15470 15476
imp 15477 89
imp 15478 89
imp 1510 15479
imp 15480 89
imp 15481 89
imp 247 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 11729 89
imp 9343 15491
imp 15492 89
imp 15493 89
imp 1070 15494
imp 15495 89
imp 15496 89
imp 15490 15497
imp 15498 89
imp 15499 89
imp 15466 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
spec 15462 5 3744
spec 15503 1 3744
mp 1034 3744 3744
mp 1070 3744 3744
mp 1096 14193 3744
intro 15510
mp 1617 5027 15511
intro 15512
mp 1734 15509 15513
intro 15514
mp 1737 15508 15515
intro 15516
mp 1740 15507 15517
intro 15518
mp 15505 15506 15519
intro 15520
mp 15464 15465 15521
intro 15522
mp 15419 15420 15523
intro 15524
intro 15525
mp 1211 15397 15526
intro 15527
intro 15528
intro 15529
intro 15530
intro 15531
intro 15532
gen 15533
gen 15534
gen 15535
gen 15536
gen 15537
gen 15538
gen 15539
mp 1226 15373 15540
intro 15541
mp 891 3744 5701
spec 181 5 3744
imp 108 14712
imp 1731 15545
spec 14717 1 14718
spec 15546 5 15547
mp 186 15548 3744
mp 204 15549 3744
mp 9028 15544 15550
intro 15551
dne 15552
intro 15553
mp 1026 15543 15554
intro 15555
intro 15556
gen 15557
gen 15558
mp 1032 15542 15559
intro 15560
imp 1368 89
all 15562
imp 15563 89
imp 888 15564
all 15565
imp 1341 89
all 15567
imp 15568 89
ind 888
spec 15567 51 3744
mp 301 15571 3744
intro 15572
mp 15569 15570 15573
imp 10180 89
all 15575
imp 15576 89
spec 15575 58 3744
* 634 112
s 15579
+ 15580 1
= 15581 10155
imp 15582 89
all 15583
imp 15584 89
+ 10160 15579
= 17 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15585 15591
imp 15592 89
imp 15593 89
imp 10153 15594
imp 15595 89
imp 15596 89
imp 247 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 1402 15605
spec 884 5 3744
spec 15606 1 15607
mp 843 15608 3744
mp 882 15578 15609
intro 15610
mp 15577 3744 15611
intro 15612
gen 15613
mp 887 3744 15614
intro 15615
dne 15616
intro 15617
gen 15618
mp 15566 15574 15619
mp 889 15561 15620
intro 15621
* 634 127
s 15623
+ 15624 1
= 15625 10155
imp 15626 89
all 15627
imp 15628 89
+ 10160 15623
= 17 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
imp 15637 89
imp 10153 15638
imp 15639 89
imp 15640 89
imp 247 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
* 844 435
s 15650
+ 15651 1
= 15652 14345
imp 15653 89
all 15654
imp 15655 89
+ 14350 15650
= 17 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
imp 15664 89
imp 14343 15665
imp 15666 89
imp 15667 89
imp 247 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
= 7 452
imp 15677 89
all 15678
imp 15679 89
* 1 452
+ 15681 5
= 583 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15680 15687
imp 15688 89
imp 15689 266
imp 14340 15690
all 15691
all 15692
imp 15693 89
imp 15664 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 599 266
imp 14415 15702
all 15703
all 15704
imp 15705 89
imp 14433 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
* 369 17
= 794 763
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 760 15720
imp 15721 89
imp 15722 266
imp 754 15723
all 15724
all 15725
imp 15726 89
imp 750 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
all 15735
all 15736
spec 786 5 3744
spec 15737 1 15738
spec 784 369 15739
spec 15714 15715 15740
* 938 583
s 15742
+ 15743 1
= 15744 14420
imp 15745 89
all 15746
imp 15747 89
+ 14425 15742
= 17 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15748 15754
imp 15755 89
imp 15756 89
imp 14418 15757
imp 15758 89
imp 15759 89
imp 247 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
* 903 590
s 15769
+ 15770 1
= 15771 7933
imp 15772 89
all 15773
imp 15774 89
+ 7938 15769
= 17 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15775 15781
imp 15782 89
imp 15783 89
imp 7931 15784
imp 15785 89
imp 15786 89
imp 247 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
= 112 240
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 238 15800
imp 15801 89
= 435 278
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 276 15807
imp 15808 89
imp 14551 15809
imp 14415 15810
all 15811
all 15812
= 112 15749
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15748 15818
imp 15819 89
imp 15820 89
imp 15813 15821
imp 15822 89
imp 15823 89
imp 15802 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
spec 15793 5 3744
spec 15827 1 3744
= 232 15002
imp 15832 89
all 15833
imp 15834 89
+ 15007 51
= 127 15836
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15835 15841
imp 15842 89
= 302 844
imp 15844 89
all 15845
imp 15846 89
= 302 938
imp 15848 89
all 15849
imp 15850 89
* 51 127
s 15852
= 7 15853
imp 15854 89
all 15855
imp 15856 89
* 1 15853
+ 15858 5
= 435 15859
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 15857 15864
imp 15865 89
imp 15866 14999
imp 15851 15867
spec 15692 0 3744
spec 15868 51 15869
spec 306 435 3744
mp 15847 15870 15871
mp 15843 15872 3744
mp 247 3744 15873
= 5 590
imp 15875 89
* 270 435
s 15877
= 269 15878
imp 15879 89
all 15880
imp 15881 89
* 1 15878
+ 15883 267
= 583 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15882 15889
imp 15890 89
= 7914 903
imp 15892 89
all 15893
imp 15894 89
= 6903 1043
imp 15896 89
all 15897
imp 15898 89
* 6902 583
s 15900
= 7 15901
imp 15902 89
all 15903
imp 15904 89
* 1 15901
+ 15906 5
= 590 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15905 15912
imp 15913 89
* 6902 127
s 15915
= 7 15916
imp 15917 89
all 15918
imp 15919 89
* 1 15916
+ 15921 5
= 435 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15920 15927
imp 15928 89
imp 15914 15929
imp 15899 15930
imp 770 15689
imp 7928 15932
all 15933
spec 15934 6 3744
spec 15931 58 15935
= 6903 6
imp 15937 89
all 15938
imp 15939 89
imp 14712 15940
spec 175 6 3744
spec 15941 590 15942
mp 969 15943 3744
mp 15895 15936 15944
= 736 794
imp 15946 89
all 15947
imp 15948 89
* 369 583
s 15950
= 7 15951
imp 15952 89
all 15953
imp 15954 89
* 1 15951
+ 15956 5
= 590 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15955 15962
imp 15963 89
= 14667 15901
imp 15965 89
all 15966
imp 15967 89
+ 15906 14128
= 590 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 15964 15976
imp 15949 15977
* 270 590
s 15979
= 269 15980
imp 15981 89
all 15982
imp 15983 89
* 1 15980
+ 15985 267
= 761 15986
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 15984 15991
imp 15992 89
imp 770 15993
imp 898 15994
all 15995
spec 15996 5 3744
spec 15978 1 15997
mp 969 15998 3744
all 15934
imp 1917 804
all 16001
all 16002
= 736 1043
imp 16004 89
all 16005
imp 16006 89
imp 695 15964
imp 16007 16008
imp 16003 16009
* 168 794
s 16011
= 7 16012
imp 16013 89
all 16014
imp 16015 89
* 1 16012
+ 16017 5
= 894 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16016 16023
imp 16024 89
imp 16025 770
imp 1583 16026
all 16027
all 16028
imp 15689 770
imp 7928 16030
imp 16029 16031
all 16032
* 168 894
s 16034
= 7 16035
imp 16036 89
all 16037
imp 16038 89
* 1 16035
+ 16040 5
= 1035 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16039 16046
imp 16047 89
imp 16048 803
imp 582 16049
all 16050
all 16051
imp 599 803
imp 811 16053
imp 16052 16054
all 16055
all 16056
* 168 1035
s 16058
= 7 16059
imp 16060 89
all 16061
imp 16062 89
* 1 16059
+ 16064 5
= 1156 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16063 16070
imp 16071 89
= 894 592
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 589 16077
imp 16078 89
imp 16072 16079
imp 582 16080
all 16081
all 16082
= 761 714
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 712 16088
imp 16089 89
imp 16090 16025
imp 811 16091
imp 16083 16092
all 16093
all 16094
all 16095
* 168 1156
s 16097
= 7 16098
imp 16099 89
all 16100
imp 16101 89
* 1 16098
+ 16103 5
= 1119 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16102 16109
imp 16110 89
imp 16111 599
imp 582 16112
all 16113
all 16114
imp 818 16048
imp 811 16116
imp 16115 16117
all 16118
all 16119
all 16120
all 16121
= 1148 796
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 793 16127
imp 16128 89
imp 16129 599
imp 582 16130
all 16131
all 16132
= 1156 592
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 589 16138
imp 16139 89
imp 818 16140
imp 811 16141
imp 16133 16142
all 16143
all 16144
all 16145
all 16146
all 16147
spec 827 435 3744
spec 16148 127 16149
spec 16122 112 16150
spec 16096 17 16151
spec 16057 938 16152
spec 16033 5 16153
spec 16010 1 16154
mp 16000 16155 3744
mp 14340 16156 3744
mp 266 16157 3744
mp 15689 15999 16158
mp 15891 15945 16159
intro 16160
= 25 761
imp 16162 89
all 16163
imp 16164 89
imp 4844 89
imp 16166 14712
imp 121 16167
spec 210 5 3744
spec 16168 590 16169
= 736 6
imp 16171 89
all 16172
imp 16173 89
imp 16174 121
spec 338 5 3744
spec 16175 590 16176
mp 14340 16177 3744
mp 16165 16170 16178
mp 15876 16179 3744
mp 969 16161 16180
mp 285 3744 16181
intro 16182
* 6 17
s 16184
+ 16185 1
s 6
* 16187 127
s 16188
= 16186 16189
imp 16190 89
all 16191
imp 16192 89
* 1 16189
+ 16194 16184
= 435 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16193 16200
imp 16201 89
subst 4819 5 590 3744 4880
+ 1045 1
* 1921 127
s 16205
= 16204 16206
imp 16207 89
all 16208
imp 16209 89
* 1 16206
+ 16211 1044
= 435 16212
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 16210 16217
imp 16218 89
= 7 10341
imp 16220 89
all 16221
imp 16222 89
* 1 10341
+ 16224 5
= 127 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16223 16230
imp 16231 89
= 1097 10341
imp 16233 89
all 16234
imp 16235 89
+ 16224 590
= 127 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16236 16242
imp 16243 89
= 2178 10368
imp 16245 89
all 16246
imp 16247 89
* 1 10368
+ 16249 761
= 435 16250
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 16248 16255
imp 16256 89
= 7 10368
imp 16258 89
all 16259
imp 16260 89
+ 16249 5
= 435 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 16261 16267
imp 16268 89
imp 16269 13938
imp 16257 16270
= 169 10395
imp 16272 89
all 16273
imp 16274 89
* 1 10395
+ 16276 17
= 583 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16275 16282
imp 16283 89
= 7 10395
imp 16285 89
all 16286
imp 16287 89
+ 16276 5
= 583 16289
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 16288 16294
imp 16295 89
imp 16296 104
imp 16284 16297
all 16298
= 169 15951
imp 16300 89
all 16301
imp 16302 89
+ 15956 17
= 590 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 15964 104
imp 16311 16312
all 16313
all 16314
= 761 533
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 531 16320
imp 16321 89
= 761 688
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 687 16327
imp 16328 89
imp 16329 104
imp 16322 16330
all 16331
all 16332
all 16333
spec 701 112 3744
spec 16334 17 16335
spec 16315 590 16336
spec 16299 583 16337
spec 16271 1 16338
* 903 435
s 16340
= 1097 16341
imp 16342 89
all 16343
imp 16344 89
* 1 16341
+ 16346 590
= 583 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16345 16352
imp 16353 89
= 2178 903
imp 16355 89
all 16356
imp 16357 89
= 5721 1043
imp 16359 89
all 16360
imp 16361 89
* 1043 583
s 16363
= 7 16364
imp 16365 89
all 16366
imp 16367 89
* 1 16364
+ 16369 5
= 590 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 16368 16375
imp 16376 89
imp 16377 16269
imp 16362 16378
spec 15934 590 3744
spec 16379 583 16380
spec 92 938 3744
mp 16358 16381 16382
mp 16354 16383 3744
mp 16244 16339 16384
= 169 496
imp 16386 89
all 16387
imp 16388 89
* 1 496
+ 16390 17
= 435 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16389 16396
imp 16397 89
subst 16398 5 590 3744 3744
mp 16232 16385 16399
subst 16219 583 1 16400 3744
subst 16202 590 5 16203 16401
mp 285 3744 16402
intro 16403
mp 15876 16183 16404
intro 16405
dne 16406
intro 16407
intro 16408
gen 16409
gen 16410
mp 14343 3744 16411
mp 15664 16412 3744
intro 16413
mp 15667 15874 16414
intro 16415
mp 15670 15831 16416
intro 16417
mp 15829 15830 16418
intro 16419
intro 16420
mp 15693 3744 3744
intro 16422
intro 16423
mp 15695 3744 16424
intro 16425
dne 16426
mp 15693 16421 16427
intro 16428
mp 15664 3744 3744
intro 16430
intro 16431
mp 15695 3744 16432
intro 16433
dne 16434
mp 15664 16429 16435
intro 16436
mp 15696 16437 3744
mp 15795 3744 16438
intro 16439
gen 16440
mp 15698 3744 16441
intro 16442
dne 16443
mp 15768 3744 16444
intro 16445
gen 16446
mp 15701 15741 16447
intro 16448
dne 16449
intro 16450
mp 750 3744 3744
intro 16452
intro 16453
mp 833 3744 16454
intro 16455
dne 16456
mp 750 16451 16457
intro 16458
mp 831 3744 3744
intro 16460
intro 16461
mp 833 3744 16462
intro 16463
dne 16464
mp 831 16459 16465
intro 16466
mp 834 3744 3744
intro 16468
intro 16469
mp 836 3744 16470
intro 16471
dne 16472
mp 834 16467 16473
intro 16474
mp 836 3744 14950
intro 16476
dne 16477
mp 247 16475 16478
intro 16479
mp 837 16480 3744
mp 15676 3744 16481
intro 16482
gen 16483
mp 839 3744 16484
intro 16485
dne 16486
mp 15649 3744 16487
intro 16488
gen 16489
mp 842 3744 16490
intro 16491
dne 16492
intro 16493
gen 16494
gen 16495
mp 885 15622 16496
intro 16497
* 369 590
s 16499
= 7 16500
imp 16501 89
all 16502
imp 16503 89
* 1 16500
+ 16505 5
= 761 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16504 16511
imp 16512 89
imp 16513 89
all 16514
imp 803 89
all 16516
imp 16517 89
= 894 259
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 257 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
all 16528
spec 406 583 3744
spec 16529 435 16530
spec 16518 5 16531
= 169 16500
imp 16533 89
all 16534
imp 16535 89
+ 16505 17
= 761 16537
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 16536 16542
imp 16543 89
* 632 761
s 16545
= 7 16546
imp 16547 89
all 16548
imp 16549 89
* 1 16546
+ 16551 5
= 794 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16550 16557
imp 16558 89
* 632 583
s 16560
= 169 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 17
= 590 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
= 7 16561
imp 16575 89
all 16576
imp 16577 89
+ 16566 5
= 590 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16578 16584
imp 16585 89
imp 16586 104
imp 16574 16587
* 634 590
s 16589
= 169 16590
imp 16591 89
all 16592
imp 16593 89
* 1 16590
+ 16595 17
= 761 16596
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 16594 16601
imp 16602 89
= 7 16590
imp 16604 89
all 16605
imp 16606 89
+ 16595 5
= 761 16608
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 16607 16613
imp 16614 89
imp 16615 104
imp 16603 16616
all 16617
* 369 761
s 16619
= 169 16620
imp 16621 89
all 16622
imp 16623 89
* 1 16620
+ 16625 17
= 794 16626
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
imp 16624 16631
imp 16632 89
= 7 16620
imp 16634 89
all 16635
imp 16636 89
+ 16625 5
= 794 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16637 16643
imp 16644 89
imp 16645 104
imp 16633 16646
all 16647
all 16648
= 894 533
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 531 16654
imp 16655 89
= 894 688
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 687 16661
imp 16662 89
imp 16663 104
imp 16656 16664
all 16665
all 16666
all 16667
spec 701 435 3744
spec 16668 127 16669
spec 16649 17 16670
spec 16618 1 16671
spec 16588 5 16672
imp 16559 16586
imp 1577 16674
imp 754 16026
all 16676
spec 16677 17 3744
spec 16675 1 16678
mp 1911 16679 3744
mp 16513 16680 3744
mp 14666 16673 16681
mp 14838 16682 3744
subst 16559 1 5 16683 3744
mp 16544 3744 16684
intro 16685
gen 16686
mp 16515 16532 16687
intro 16688
dne 16689
intro 16690
intro 16691
intro 16692
gen 16693
gen 16694
gen 16695
gen 16696
gen 16697
gen 16698
gen 16699
mp 828 16498 16700
intro 16701
imp 434 354
imp 315 16703
all 16704
+ 435 17
+ 16706 1
= 16707 5
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16705 16712
imp 16713 89
imp 16714 89
imp 315 16715
imp 16716 89
imp 16717 89
all 16718
+ 1771 1
= 16720 5
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
imp 357 16725
imp 16726 89
imp 16727 89
imp 315 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
spec 367 113 3744
spec 16733 5 16734
imp 803 266
imp 1372 16736
all 16737
all 16738
imp 16739 89
imp 1425 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 770 721
imp 754 16749
all 16750
all 16751
imp 16752 89
all 16753
imp 5450 354
imp 315 16755
all 16756
imp 803 721
imp 1372 16758
all 16759
all 16760
imp 16761 89
all 16762
imp 16763 89
imp 2679 16764
imp 16757 16765
imp 315 16766
imp 16025 721
imp 582 16768
all 16769
all 16770
imp 16771 89
all 16772
imp 16773 89
imp 2527 16774
imp 357 16775
imp 315 16776
all 16777
= 1035 592
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 589 16783
imp 16784 89
imp 16785 721
imp 582 16786
all 16787
all 16788
imp 16789 89
all 16790
imp 16791 89
imp 3871 16792
imp 357 16793
imp 315 16794
all 16795
all 16796
spec 734 127 3744
spec 16797 112 16798
spec 16778 17 16799
spec 16767 1 16800
mp 315 16801 3744
mp 16705 16802 3744
= 2139 16706
imp 16804 89
all 16805
imp 16806 89
= 1104 1771
imp 16808 89
all 16809
imp 16810 89
imp 16724 2679
imp 16811 16812
= 2184 17
imp 16814 89
all 16815
imp 16816 89
imp 108 2527
imp 16817 16818
all 16819
spec 125 127 3744
spec 16820 11615 16821
spec 16813 1 16822
= 11615 11615
spec 16805 5 3744
refl 11615
law 16826
mp 16824 16825 16827
intro 16828
mp 16807 16823 16829
mp 16711 16830 3744
mp 2593 16803 16831
imp 16025 266
imp 969 16833
all 16834
all 16835
imp 16836 89
imp 2165 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
= 633 15580
imp 16846 89
all 16847
imp 16848 89
* 1 15580
+ 16850 127
= 5 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 16849 16856
imp 16857 89
= 127 15682
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 15680 16863
imp 16864 89
= 112 15682
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 15680 16870
imp 16871 89
imp 16865 16872
imp 1372 16873
all 16874
all 16875
imp 16876 89
imp 16858 16877
imp 16878 89
imp 16879 89
all 16880
imp 5450 487
imp 315 16882
all 16883
= 8 583
imp 16885 89
all 16886
imp 16887 89
imp 16888 568
imp 315 16889
all 16890
* 844 127
s 16892
= 169 16893
imp 16894 89
all 16895
imp 16896 89
* 1 16893
+ 16898 17
= 5 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16897 16904
imp 16905 89
= 435 592
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 589 16911
imp 16912 89
imp 16913 606
imp 969 16914
all 16915
all 16916
imp 16917 89
imp 16906 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 350 16923
imp 16891 16924
imp 564 16925
imp 350 439
imp 315 16927
all 16928
= 5 14831
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
imp 14830 16934
imp 16935 89
= 583 763
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 760 16941
imp 16942 89
= 112 763
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 760 16948
imp 16949 89
imp 16943 16950
imp 582 16951
all 16952
all 16953
imp 16954 89
imp 16936 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 434 16960
imp 16929 16961
imp 430 16962
all 16963
spec 622 1 3744
spec 621 5 16965
spec 16964 112 16966
spec 16926 17 16967
mp 311 16968 3744
mp 16884 16969 3744
= 16720 17
imp 16971 89
all 16972
imp 16973 89
= 113 1771
imp 16975 89
all 16976
imp 16977 89
= 128 8201
imp 16979 89
all 16980
imp 16981 89
+ 8201 1
= 16983 5
imp 16984 89
all 16985
imp 16986 89
imp 16987 706
imp 16982 16988
imp 108 2593
imp 5062 16990
all 16991
spec 125 17 3744
spec 16992 16706 16993
spec 16989 5 16994
+ 17 435
= 16996 16706
spec 16976 435 3744
= 113 5430
spec 15 17 3744
spec 16999 435 17000
mp 16997 16998 17001
intro 17002
mp 16978 16995 17003
mp 16974 17004 3744
mp 117 16970 17005
= 2921 940
imp 17007 89
all 17008
imp 17009 89
+ 945 583
= 17 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 17010 17016
imp 17017 89
imp 16048 266
imp 934 17019
all 17020
all 17021
imp 17022 89
imp 17018 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
spec 17029 1 3744
imp 803 16872
imp 1372 17033
all 17034
all 17035
imp 17036 89
imp 16858 17037
imp 17038 89
spec 16840 17 3744
mp 16858 3744 3744
= 435 15957
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 15955 17046
imp 17047 89
= 127 15957
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
imp 15955 17053
imp 17054 89
imp 17048 17055
imp 4057 17056
= 435 763
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 760 17062
imp 17063 89
imp 16943 17064
imp 934 17065
all 17066
spec 17067 5 3744
spec 17057 1 17068
mp 1372 17069 3744
* 369 794
s 17071
= 7 17072
imp 17073 89
all 17074
imp 17075 89
* 1 17072
+ 17077 5
= 894 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17076 17083
imp 17084 89
imp 17085 17048
imp 4057 17086
imp 16048 16943
imp 934 17088
all 17089
spec 17090 5 3744
spec 17087 1 17091
mp 1372 17092 3744
mp 803 17093 3744
mp 16865 17070 17094
intro 17095
intro 17096
gen 17097
gen 17098
mp 17036 17041 17099
intro 17100
mp 17039 17040 17101
intro 17102
mp 16842 17032 17103
intro 17104
intro 17105
mp 16876 3744 3744
intro 17107
intro 17108
mp 16878 3744 17109
intro 17110
dne 17111
mp 16876 17106 17112
intro 17113
intro 17041
intro 17115
mp 16878 3744 17116
intro 17117
dne 17118
mp 16858 17114 17119
intro 17120
mp 16879 17121 3744
mp 17031 3744 17122
intro 17123
gen 17124
mp 16881 17006 17125
intro 17126
dne 17127
mp 16845 3744 17128
intro 17129
gen 17130
mp 16754 16832 17131
intro 17132
dne 17133
intro 17134
mp 16711 3744 3744
intro 17136
intro 17137
mp 16713 3744 17138
intro 17139
dne 17140
mp 16711 17135 17141
intro 17142
mp 16705 3744 3744
intro 17144
intro 17145
mp 16713 3744 17146
intro 17147
dne 17148
mp 16705 17143 17149
intro 17150
mp 16714 3744 3744
intro 17152
intro 17153
mp 16716 3744 17154
intro 17155
dne 17156
mp 16714 17151 17157
intro 17158
mp 315 3744 3744
intro 17160
intro 17161
mp 16716 3744 17162
intro 17163
dne 17164
mp 315 17159 17165
intro 17166
mp 16717 17167 3744
mp 16748 3744 17168
intro 17169
gen 17170
mp 16719 16735 17171
intro 17172
dne 17173
gen 17174
gen 17175
gen 17176
gen 17177
mp 787 16702 17178
intro 17179
imp 770 16872
imp 5305 17181
all 17182
all 17183
imp 17184 89
all 17185
imp 17186 89
imp 350 17187
all 17188
spec 17188 5 3744
spec 92 5 3744
mp 9033 17190 17191
intro 17192
= 169 632
imp 17194 89
all 17195
imp 17196 89
imp 17197 17181
all 17198
all 17199
imp 17200 89
all 17201
imp 17202 89
imp 494 17203
imp 17188 17204
all 17205
imp 251 722
all 17207
all 17208
imp 17209 89
all 17210
imp 17211 89
imp 15120 17212
ind 17188
= 0 259
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 257 17219
imp 17220 89
imp 15689 17221
imp 251 17222
all 17223
all 17224
spec 17210 0 3744
imp 97 14712
imp 15153 17227
spec 14717 0 14718
spec 17228 5 17229
mp 251 17230 3744
spec 97 5 3744
mp 15120 17231 17232
mp 9028 15544 17233
intro 17234
dne 17235
intro 17236
intro 17237
gen 17238
gen 17239
mp 17225 17226 17240
intro 17241
intro 17242
mp 17213 17214 17243
mp 350 3744 3744
= 169 634
imp 17246 89
all 17247
imp 17248 89
imp 803 606
imp 17249 17250
all 17251
all 17252
imp 17253 89
all 17254
imp 17255 89
imp 15964 89
all 17257
imp 770 89
all 17259
imp 17260 89
= 794 259
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 257 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
all 17271
spec 406 435 3744
spec 17272 127 17273
spec 17261 5 17274
imp 16025 16950
imp 848 17276
all 17277
all 17278
imp 17279 89
all 17280
imp 17281 89
* 632 435
s 17283
= 169 17284
imp 17285 89
all 17286
imp 17287 89
* 1 17284
+ 17289 17
= 5 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 17288 17295
imp 17296 89
imp 17064 16950
imp 754 17298
all 17299
all 17300
imp 17301 89
imp 17297 17302
imp 17303 89
imp 17304 89
all 17305
= 302 435
imp 17307 89
all 17308
imp 17309 89
= 59 583
imp 17311 89
all 17312
imp 17313 89
imp 5450 17314
imp 315 17315
all 17316
* 634 583
s 17318
= 169 17319
imp 17320 89
all 17321
imp 17322 89
* 1 17319
+ 17324 17
= 5 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17323 17330
imp 17331 89
= 583 796
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 793 17337
imp 17338 89
= 112 796
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 793 17344
imp 17345 89
imp 17339 17346
imp 1372 17347
all 17348
all 17349
imp 17350 89
imp 17332 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 5450 17356
imp 17317 17357
imp 17310 17358
= 302 583
imp 17360 89
all 17361
imp 17362 89
= 59 590
imp 17364 89
all 17365
imp 17366 89
imp 350 17367
imp 315 17368
all 17369
= 5 16537
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
imp 16536 17375
imp 17376 89
= 590 16018
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
imp 16016 17382
imp 17383 89
= 112 16018
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 16016 17389
imp 17390 89
imp 17384 17391
imp 582 17392
all 17393
all 17394
imp 17395 89
imp 17377 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 16888 17401
imp 17370 17402
imp 17363 17403
all 17404
= 761 592
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 589 17410
imp 17411 89
imp 17412 606
imp 582 17413
all 17414
all 17415
imp 17416 89
imp 578 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 350 17422
imp 571 17423
imp 564 17424
all 17425
all 17426
spec 622 5 3744
spec 17427 112 17428
spec 17405 17 17429
spec 17359 1 17430
mp 430 17431 3744
= 8 590
imp 17433 89
all 17434
imp 17435 89
imp 17436 17314
imp 315 17437
spec 17438 1 3744
mp 315 17439 3744
imp 2593 108
imp 5605 17441
spec 125 1 3744
spec 124 112 17443
spec 17442 435 17444
mp 434 17445 3744
mp 7502 17446 3744
mp 16888 17440 17447
intro 17448
intro 17449
gen 17450
mp 442 17432 17451
= 2184 127
imp 17453 89
all 17454
imp 17455 89
imp 3871 108
imp 16165 17457
spec 124 583 17443
spec 17458 112 17459
* 632 590
s 17461
= 7 17462
imp 17463 89
all 17464
imp 17465 89
* 1 17462
+ 17467 5
= 761 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17466 17473
imp 17474 89
= 8 761
imp 17476 89
all 17477
imp 17478 89
imp 17475 17479
= 8 794
imp 17481 89
all 17482
imp 17483 89
imp 803 17484
all 17485
= 8 894
imp 17487 89
all 17488
imp 17489 89
imp 16525 17490
all 17491
all 17492
spec 627 583 3744
spec 17493 435 17494
spec 17486 17 17495
spec 17480 1 17496
mp 15964 17497 3744
mp 17436 17460 17498
mp 17456 17499 3744
mp 434 17452 17500
imp 16048 17346
imp 10150 17502
all 17503
all 17504
imp 17505 89
all 17506
imp 17507 89
spec 17506 1 3744
= 5 435
imp 17510 89
= 583 16638
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 16637 17516
imp 17517 89
= 127 16638
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 16637 17523
imp 17524 89
imp 17518 17525
imp 3933 17526
= 435 16018
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 16016 17532
imp 17533 89
imp 17384 17534
imp 969 17535
all 17536
spec 17537 5 3744
spec 17527 1 17538
mp 754 17539 3744
* 369 894
s 17541
= 7 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 5
= 1035 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
imp 17555 17518
imp 3933 17556
imp 16072 17384
imp 969 17558
all 17559
spec 17560 5 3744
spec 17557 1 17561
mp 754 17562 3744
mp 16025 17563 3744
mp 17064 17540 17564
intro 17565
spec 16168 435 16169
spec 16175 435 16176
mp 848 17568 3744
mp 7273 17567 17569
mp 17511 17570 3744
mp 754 17566 17571
mp 16950 3744 17572
intro 17573
* 6 761
s 17575
= 169 17576
imp 17577 89
all 17578
imp 17579 89
* 1 17576
+ 17581 17
= 127 17582
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
imp 17580 17587
imp 17588 89
subst 4819 5 435 3744 4880
* 844 794
s 17591
= 7 17592
imp 17593 89
all 17594
imp 17595 89
* 1 17592
+ 17597 5
= 894 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
* 938 761
s 17606
= 7 17607
imp 17608 89
all 17609
imp 17610 89
* 1 17607
+ 17612 5
= 127 17613
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17611 17618
imp 17619 89
= 633 17592
imp 17621 89
all 17622
imp 17623 89
+ 17597 127
= 894 17625
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 17624 17630
imp 17631 89
* 938 894
s 17633
= 902 17634
imp 17635 89
all 17636
imp 17637 89
* 1 17634
+ 17639 435
= 1035 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17638 17645
imp 17646 89
= 7 17634
imp 17648 89
all 17649
imp 17650 89
+ 17639 5
= 1035 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 17651 17657
imp 17658 89
imp 17659 9381
imp 17647 17660
* 903 1035
s 17662
= 169 17663
imp 17664 89
all 17665
imp 17666 89
* 1 17663
+ 17668 17
= 1156 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17667 17674
imp 17675 89
= 7 17663
imp 17677 89
all 17678
imp 17679 89
+ 17668 5
= 1156 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17680 17686
imp 17687 89
imp 17688 104
imp 17676 17689
all 17690
* 369 1156
s 17692
= 169 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 17
= 1119 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
= 7 17693
imp 17707 89
all 17708
imp 17709 89
+ 17698 5
= 1119 17711
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
imp 17718 104
imp 17706 17719
all 17720
all 17721
= 1148 533
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 531 17727
imp 17728 89
= 1148 688
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 687 17734
imp 17735 89
imp 17736 104
imp 17729 17737
all 17738
all 17739
all 17740
spec 701 794 3744
spec 17741 761 17742
spec 17722 435 17743
spec 17691 112 17744
spec 17661 1 17745
mp 17632 17746 3744
mp 17605 17747 3744
subst 17620 112 1 17748 3744
intro 17749
* 6 894
s 17751
= 169 17752
imp 17753 89
all 17754
imp 17755 89
* 1 17752
+ 17757 17
= 1035 17758
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 17756 17763
imp 17764 89
subst 13978 435 5 17590 14039
subst 17765 5 435 17766 3744
mp 17605 17750 17767
subst 17589 435 5 17590 17768
mp 16950 3744 17769
intro 17770
mp 17511 17574 17771
intro 17772
dne 17773
intro 17774
intro 17775
gen 17776
gen 17777
mp 17279 17509 17778
intro 17779
intro 17780
mp 17301 3744 3744
intro 17782
intro 17783
mp 17303 3744 17784
intro 17785
dne 17786
mp 17301 17781 17787
intro 17788
mp 17297 3744 3744
intro 17790
intro 17791
mp 17303 3744 17792
intro 17793
dne 17794
mp 17297 17789 17795
intro 17796
mp 17304 17797 3744
mp 17508 3744 17798
intro 17799
gen 17800
mp 17306 17501 17801
intro 17802
dne 17803
mp 17282 3744 17804
intro 17805
gen 17806
mp 17258 17275 17807
intro 17808
dne 17809
mp 17256 3744 17810
intro 17811
gen 17812
mp 17186 17245 17813
intro 17814
dne 17815
intro 17816
= 25 168
imp 17818 89
all 17819
imp 17820 89
imp 186 108
imp 17821 17822
spec 124 193 17443
spec 17823 17 17824
spec 102 1 3744
mp 102 17825 17826
mp 494 17827 3744
mp 350 17817 17828
intro 17829
intro 17830
gen 17831
mp 17206 17244 17832
mp 17189 17193 17833
intro 17834
intro 17835
intro 17836
gen 17837
gen 17838
gen 17839
gen 17840
mp 735 17180 17841
intro 17842
+ 541 5
= 17844 435
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
imp 687 17849
imp 17850 89
+ 541 17
= 17852 435
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 531 17857
imp 17858 89
= 736 17284
imp 17860 89
all 17861
imp 17862 89
* 17284 1
+ 17864 112
= 17865 583
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17863 17870
imp 17871 89
= 7 17284
imp 17873 89
all 17874
imp 17875 89
+ 17864 5
= 17877 583
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 17876 17882
imp 17883 89
imp 17884 4844
imp 17872 17885
* 17319 1
+ 17887 17
= 17888 590
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17323 17893
imp 17894 89
= 7 17319
imp 17896 89
all 17897
imp 17898 89
+ 17887 5
= 17900 590
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17899 17905
imp 17906 89
imp 17907 104
imp 17895 17908
all 17909
= 658 761
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 657 17915
imp 17916 89
= 375 761
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 373 17922
imp 17923 89
imp 17924 104
imp 17917 17925
all 17926
all 17927
spec 677 127 3744
spec 17928 252 17929
spec 17910 5 17930
spec 17886 1 17931
+ 17289 5
= 583 17933
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
imp 17876 17938
imp 17939 89
imp 17940 17884
* 585 1
+ 17942 5
= 17943 590
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 589 17948
imp 17949 89
imp 599 17950
all 17951
= 761 259
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 257 17957
imp 17958 89
= 389 761
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 257 17964
imp 17965 89
imp 17959 17966
all 17967
all 17968
spec 682 127 3744
spec 17969 112 17970
spec 17952 17 17971
spec 17941 5 17972
mp 540 17973 3744
mp 17859 17932 17974
spec 17941 1 17972
mp 695 17976 3744
mp 17851 17975 17977
intro 17978
intro 17979
gen 17980
gen 17981
gen 17982
gen 17983
gen 17984
mp 702 17843 17985
intro 17986
mp 257 3744 3744
intro 17988
intro 17989
mp 265 3744 17990
intro 17991
dne 17992
mp 257 3744 17993
mp 263 3744 3744
intro 17995
intro 17996
mp 265 3744 17997
intro 17998
dne 17999
spec 17854 1 3744
* 499 5
+ 18002 17
= 18003 1
subst 14043 127 259 3744 14179
= 18003 42
= 541 532
spec 66 253 3744
spec 18007 1 18008
refl 389
law 18010
subst 18006 388 258 18009 18011
subst 18004 259 127 18005 18012
mp 390 18001 18013
intro 18014
mp 17856 3744 18015
intro 18016
gen 18017
mp 262 18000 18018
intro 18019
dne 18020
mp 393 17994 18021
intro 18022
intro 18023
gen 18024
gen 18025
gen 18026
gen 18027
mp 683 17987 18028
intro 18029
imp 644 89
all 18031
+ 639 17
= 640 18033
= 4205 5430
imp 18035 9295
spec 14164 17 14165
spec 18036 639 18037
+ 11455 127
= 18039 1
+ 10335 112
+ 11455 112
= 18041 18042
imp 350 4844
imp 121 18044
spec 214 5 3744
spec 18045 1 18046
= 736 634
imp 18048 89
all 18049
imp 18050 89
+ 1376 112
= 18052 583
+ 10335 127
= 18054 583
imp 18055 204
imp 18053 18056
imp 7560 18057
+ 973 127
= 18059 590
+ 11783 435
= 18061 590
imp 18062 204
imp 18060 18063
imp 7691 18064
all 18065
= 2921 903
imp 18067 89
all 18068
imp 18069 89
+ 939 435
= 18071 761
+ 11698 17
= 18073 761
imp 18074 204
imp 18072 18075
imp 18070 18076
all 18077
all 18078
+ 904 112
= 18080 794
* 903 1
+ 18082 17
= 18083 794
imp 18084 204
imp 18081 18085
imp 8528 18086
all 18087
all 18088
all 18089
= 640 894
= 643 894
imp 18092 204
imp 18091 18093
imp 638 18094
all 18095
all 18096
all 18097
all 18098
spec 652 435 3744
spec 18099 127 18100
spec 18090 17 18101
spec 18079 112 18102
spec 18066 1 18103
spec 18058 5 18104
mp 18051 18105 3744
mp 644 18106 3744
mp 641 18107 3744
mp 108 18047 18108
= 18039 583
= 18041 583
imp 18111 350
imp 18110 18112
imp 8199 18113
+ 973 435
= 18115 590
+ 11783 127
= 18117 590
imp 18118 204
imp 18116 18119
imp 8326 18120
all 18121
+ 939 583
= 18123 761
imp 18124 18075
imp 8425 18125
all 18126
all 18127
spec 18090 112 18101
spec 18128 17 18129
spec 18122 5 18130
spec 18114 1 18131
mp 638 18132 3744
mp 641 18133 3744
mp 644 18134 3744
mp 204 18109 18135
subst 4819 5 1 18136 4880
subst 4884 1 5 18137 4995
refl 18033
law 18139
subst 18043 5 1 18138 18140
= 1 18052
refl 643
law 18143
subst 18142 643 435 3744 18144
subst 14027 643 18033 18141 18145
subst 18040 435 18033 18146 3744
mp 18034 18038 18147
mp 8028 3744 18148
intro 18149
gen 18150
mp 18032 3744 18151
intro 18152
dne 18153
mp 37 3744 18154
intro 18155
gen 18156
mp 661 3744 18157
intro 18158
dne 18159
intro 18160
mp 669 3744 3744
intro 18162
intro 18163
mp 671 3744 18164
intro 18165
dne 18166
mp 669 18161 18167
intro 18168
mp 373 3744 3744
intro 18170
intro 18171
mp 671 3744 18172
intro 18173
dne 18174
mp 373 18169 18175
intro 18176
mp 672 18177 3744
intro 18178
mp 662 3744 3744
intro 18180
intro 18181
mp 664 3744 18182
intro 18183
dne 18184
mp 662 18179 18185
intro 18186
mp 657 3744 3744
intro 18188
intro 18189
mp 664 3744 18190
intro 18191
dne 18192
mp 657 18187 18193
intro 18194
mp 665 18195 3744
intro 18196
intro 18197
gen 18198
gen 18199
gen 18200
gen 18201
mp 678 18030 18202
intro 18203
s 18039
+ 18205 1
= 18206 18039
imp 18207 89
all 18208
imp 18209 89
spec 181 640 3744
+ 18052 1
= 18212 18039
imp 18213 89
all 18214
imp 18215 89
= 18206 18052
imp 18217 89
all 18218
imp 18219 89
+ 11458 435
s 18221
+ 18222 1
+ 11454 127
= 18223 18224
imp 18225 89
all 18226
imp 18227 89
+ 18224 1
= 18229 5
imp 18230 89
all 18231
imp 18232 89
= 18223 5
imp 18234 89
all 18235
imp 18236 89
imp 18233 18237
imp 18228 18238
* 938 127
+ 18240 583
s 18241
+ 18242 1
= 18243 17
imp 18244 89
all 18245
imp 18246 89
= 18243 5
imp 18248 89
all 18249
imp 18250 89
imp 108 18251
imp 18247 18252
all 18253
s 640
spec 125 18255 3744
spec 18254 643 18256
spec 18239 640 18257
+ 11455 634
+ 18259 1
= 18260 18052
imp 18261 89
all 18262
imp 18263 89
= 18206 18259
imp 18265 89
all 18266
imp 18267 89
+ 11458 844
= 18223 18269
imp 18270 89
all 18271
imp 18272 89
+ 18269 1
= 18274 5
imp 18275 89
all 18276
imp 18277 89
imp 18278 18237
imp 18273 18279
+ 639 632
spec 18254 18281 18256
spec 18280 643 18282
+ 11455 632
+ 18284 1
= 18285 18259
imp 18286 89
all 18287
imp 18288 89
= 18206 18284
imp 18290 89
all 18291
imp 18292 89
+ 11458 634
= 18223 18294
imp 18295 89
all 18296
imp 18297 89
+ 18294 1
= 18299 5
imp 18300 89
all 18301
imp 18302 89
imp 18303 18237
imp 18298 18304
+ 639 369
spec 18254 18306 18256
spec 18305 18281 18307
= 18255 18306
= 18205 1
imp 18310 18237
spec 110 18255 3744
spec 18311 18306 18312
= 1 18284
addS 639 112
law 18315
refl 18306
law 18317
subst 18314 18306 18255 18316 18318
mp 18309 18313 18319
mp 18293 18308 18320
+ 11455 1
= 18322 11455
imp 18323 89
all 18324
imp 18325 89
+ 11458 1
= 18327 11458
imp 18328 89
all 18329
imp 18330 89
+ 11458 5
= 18299 18332
imp 18333 89
all 18334
imp 18335 89
imp 8044 18336
imp 18331 18337
+ 18240 1
= 18339 18240
imp 18340 89
all 18341
imp 18342 89
+ 18240 17
+ 18344 1
+ 18240 5
= 18345 18346
imp 18347 89
all 18348
imp 18349 89
imp 108 18350
imp 18343 18351
all 18352
+ 16340 1
= 18354 112
imp 18355 89
all 18356
imp 18357 89
+ 16340 17
+ 18359 1
= 18360 135
imp 18361 89
all 18362
imp 18363 89
imp 108 18364
imp 18358 18365
all 18366
all 18367
spec 144 639 3744
spec 18368 639 18369
spec 18353 369 18370
spec 18338 632 18371
spec 92 639 3744
mp 18326 18372 18373
mp 638 18374 3744
mp 18289 18321 18375
mp 18268 18283 18376
+ 1376 1
= 18378 18052
imp 18379 89
all 18380
imp 18381 89
= 18260 1376
imp 18383 89
all 18384
imp 18385 89
= 18274 11454
imp 18387 89
all 18388
imp 18389 89
+ 11454 1
= 18391 5
imp 18392 89
all 18393
imp 18394 89
imp 18395 18278
imp 18390 18396
+ 18240 938
+ 18398 1
= 18399 17
imp 18400 89
all 18401
imp 18402 89
= 18399 5
imp 18404 89
all 18405
imp 18406 89
imp 108 18407
imp 18403 18408
all 18409
spec 125 18281 3744
spec 18410 642 18411
spec 18397 643 18412
* 634 168
+ 18414 1
= 18415 1376
imp 18416 89
all 18417
imp 18418 89
= 18260 18414
imp 18420 89
all 18421
imp 18422 89
* 844 369
= 18274 18424
imp 18425 89
all 18426
imp 18427 89
+ 18424 1
= 18429 5
imp 18430 89
all 18431
imp 18432 89
imp 18433 18278
imp 18428 18434
* 632 6
spec 18410 18436 18411
spec 18435 642 18437
= 18281 18436
= 18259 1
imp 18440 18278
spec 110 18281 3744
spec 18441 18436 18442
= 1 18414
mulS 632 5
law 18445
refl 18436
law 18447
subst 18444 18436 18281 18446 18448
mp 18439 18443 18449
mp 18423 18438 18450
= 18429 973
imp 18452 89
all 18453
imp 18454 89
imp 14712 18455
imp 14875 18456
= 1097 938
imp 18458 89
all 18459
imp 18460 89
+ 10338 1
= 18462 939
imp 18463 89
all 18464
imp 18465 89
imp 108 18466
imp 18461 18467
all 18468
* 903 17
+ 18470 1
= 18471 148
imp 18472 89
all 18473
imp 18474 89
imp 108 18475
imp 7758 18476
all 18477
all 18478
spec 157 632 3744
spec 18479 632 18480
spec 18469 6 18481
spec 18457 1 18482
mp 14871 18483 14909
mp 186 18484 3744
mp 18419 18451 18485
mp 18386 18413 18486
= 643 643
spec 18380 17 3744
mp 18488 18489 18144
intro 18490
mp 18382 18487 18491
mp 18264 18377 18492
mp 18220 18258 18493
= 643 640
= 18052 1
imp 18496 18233
spec 110 643 3744
spec 18497 640 18498
= 1 18039
refl 640
law 18501
subst 18500 640 435 3744 18502
subst 18496 435 640 18503 3744
mp 18495 18499 18504
mp 18216 18494 18505
mp 18210 18211 18506
intro 18507
mp 186 18508 15107
intro 18509
dne 18510
intro 18511
intro 18512
intro 18513
gen 18514
gen 18515
gen 18516
gen 18517
gen 18518
gen 18519
mp 653 18204 18520
intro 18521
imp 4884 89
spec 210 1 3744
spec 209 5 18524
mp 204 18525 5659
imp 4844 121
spec 110 5 3744
spec 18527 1 18528
subst 4884 1 5 3744 4995
mp 104 18529 18530
mp 108 3744 18531
intro 18532
mp 18523 18526 18533
intro 18534
gen 18535
gen 18536
mp 631 18522 18537
intro 18538
+ 5 258
= 18540 127
spec 5603 258 3744
* 5 499
+ 17 18543
= 18544 1
= 25 42
spec 15 5 3744
spec 18546 258 18547
subst 18545 259 127 18005 18548
mp 18541 18542 18549
intro 18550
mp 5605 3744 18551
intro 18552
gen 18553
mp 262 18000 18554
intro 18555
dne 18556
intro 18557
gen 18558
gen 18559
gen 18560
gen 18561
mp 628 18539 18562
intro 18563
* 6 435
s 18565
* 18566 1
* 17284 17
s 18568
= 18567 18569
imp 18570 89
all 18571
imp 18572 89
imp 2422 18573
all 18574
imp 18575 89
all 18576
imp 204 439
imp 315 18578
all 18579
* 6 583
s 18581
* 18582 1
* 15951 17
s 18584
= 18583 18585
imp 18586 89
all 18587
imp 18588 89
imp 494 18589
all 18590
imp 18591 89
all 18592
imp 18593 89
imp 18580 18594
imp 430 18595
spec 513 17 3744
spec 18596 5 18597
mp 564 18598 3744
mp 571 18599 3744
+ 17289 112
= 5 18601
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
imp 17863 18606
imp 18607 89
imp 770 16950
imp 754 18609
all 18610
all 18611
imp 18612 89
imp 18608 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
s 18002
* 498 435
+ 18620 17
* 18619 18621
+ 435 18622
= 18623 533
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
imp 531 18628
imp 18629 89
* 17319 112
s 18631
* 17318 590
+ 18633 127
* 18632 18634
+ 590 18635
= 18636 592
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 589 18641
imp 18642 89
imp 599 18643
imp 582 18644
all 18645
all 18646
imp 18647 89
imp 18630 18648
imp 18649 89
s 388
* 252 127
+ 18652 5
* 18651 18653
+ 127 18654
spec 18616 18655 3744
= 25 498
imp 18657 89
all 18658
imp 18659 89
imp 121 16174
spec 175 5 3744
spec 18661 252 18662
= 128 498
imp 18664 89
all 18665
imp 18666 89
imp 2593 121
imp 7471 18668
imp 108 706
imp 5310 18670
all 18671
spec 125 5 3744
spec 18672 112 18673
spec 18669 252 18674
mp 7146 18675 3744
+ 15852 1
= 18677 498
imp 18678 89
all 18679
imp 18680 89
= 128 15852
imp 18682 89
all 18683
imp 18684 89
* 51 435
= 2139 18686
imp 18687 89
all 18688
imp 18689 89
+ 18686 1
= 18691 5
imp 18692 89
all 18693
imp 18694 89
imp 18695 2593
imp 18690 18696
= 1104 17
imp 18698 89
all 18699
imp 18700 89
imp 108 2679
imp 18701 18702
all 18703
spec 125 112 3744
spec 18704 11483 18705
spec 18697 252 18706
= 112 11483
imp 9381 2593
spec 110 112 3744
spec 18709 11483 18710
= 1 15852
spec 56 112 3744
refl 11483
law 18714
subst 18712 11483 112 18713 18715
mp 18708 18711 18716
mp 18685 18707 18717
= 18691 639
imp 18719 89
all 18720
imp 18721 89
imp 2593 18722
imp 10200 18723
= 302 634
imp 18725 89
all 18726
imp 18727 89
+ 11480 1
= 18729 1376
imp 18730 89
all 18731
imp 18732 89
imp 108 18733
imp 18728 18734
all 18735
= 18729 148
imp 18737 89
all 18738
imp 18739 89
imp 108 18740
imp 564 18741
all 18742
all 18743
spec 157 51 3744
spec 18744 168 18745
spec 18736 112 18746
spec 18724 112 18747
mp 10196 18748 10209
spec 92 112 3744
mp 8696 18749 18750
mp 18681 18718 18751
mp 18667 18676 18752
mp 18660 18663 18753
mp 531 3744 18754
* 1 18653
+ 18756 127
* 18757 253
+ 18758 5
= 18655 18759
spec 18625 18757 3744
s 541
* 18762 18621
+ 435 18763
* 1 18621
+ 18765 435
* 18766 499
+ 18767 17
= 18764 18768
s 17864
* 17283 583
+ 18771 5
* 18770 18772
+ 583 18773
* 1 18772
+ 18775 583
* 18776 17284
+ 18777 5
= 18774 18778
all 18779
s 17887
* 17318 17
+ 18782 5
* 18781 18783
+ 17 18784
* 1 18783
+ 18786 17
* 18787 17319
+ 18788 5
= 18785 18789
all 18790
all 18791
spec 526 252 3744
spec 18792 127 18793
spec 18780 5 18794
spec 18769 1 18795
mp 18760 18761 18796
intro 18797
mp 18627 18755 18798
intro 18799
mp 18630 3744 18800
= 17942 18635
imp 18802 89
all 18803
imp 18804 89
* 16500 1
= 18806 5
imp 18807 89
all 18808
imp 18809 89
+ 761 5
= 18811 16537
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 16536 18816
imp 18817 89
imp 18810 18818
imp 16544 18819
+ 18771 112
* 18569 18821
= 169 16546
imp 18823 89
all 18824
imp 18825 89
+ 16551 17
= 794 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18826 18832
imp 18833 89
* 16546 1
= 18835 5
imp 18836 89
all 18837
imp 18838 89
+ 794 5
= 18840 18827
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
imp 18826 18845
imp 18846 89
imp 18839 18847
imp 18834 18848
all 18849
= 169 17072
imp 18851 89
all 18852
imp 18853 89
+ 17077 17
= 894 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18854 18860
imp 18861 89
* 17072 1
= 18863 5
imp 18864 89
all 18865
imp 18866 89
+ 894 5
= 18868 18855
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 18854 18873
imp 18874 89
imp 18867 18875
imp 18862 18876
all 18877
all 18878
= 1035 533
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 531 18884
imp 18885 89
+ 1035 5
= 18887 533
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
imp 531 18892
imp 18893 89
imp 545 18894
imp 18886 18895
all 18896
all 18897
all 18898
spec 559 583 3744
spec 18899 435 18900
spec 18879 5 18901
spec 18850 1 18902
spec 18820 18822 18903
mp 599 18904 3744
= 17942 18632
imp 18906 89
all 18907
imp 18908 89
* 844 590
s 18910
* 18911 127
s 18912
= 18806 18913
imp 18914 89
all 18915
imp 18916 89
* 18913 5
= 18806 18918
imp 18919 89
all 18920
imp 18921 89
imp 18917 18922
= 18835 17
imp 18924 89
all 18925
imp 18926 89
= 18835 69
imp 18928 89
all 18929
imp 18930 89
imp 18927 18931
all 18932
spec 335 18566 3744
spec 18933 18569 18934
spec 18923 18821 18935
* 6 590
s 18937
* 18938 1
= 18939 18913
imp 18940 89
all 18941
imp 18942 89
imp 2674 18943
spec 18944 5 3744
mp 582 18945 3744
mp 18909 18936 18946
mp 18805 18905 18947
intro 18948
intro 18949
gen 18950
gen 18951
mp 18647 18801 18952
intro 18953
mp 18650 18656 18954
intro 18955
mp 18618 3744 18956
intro 18957
gen 18958
mp 18577 18600 18959
intro 18960
dne 18961
intro 18962
intro 18963
intro 18964
gen 18965
gen 18966
gen 18967
gen 18968
mp 623 18564 18969
intro 18970
mp 531 3744 3744
intro 18972
intro 18973
mp 539 3744 18974
intro 18975
dne 18976
mp 531 3744 18977
mp 537 3744 3744
intro 18979
intro 18980
mp 539 3744 18981
intro 18982
dne 18983
+ 583 17
= 18985 18601
imp 18986 89
all 18987
imp 18988 89
= 17864 17
imp 18990 89
all 18991
+ 17324 127
= 1467 18993
imp 18994 89
all 18995
imp 18996 89
* 8 17284
+ 18998 112
= 18985 18999
spec 18995 8 3744
* 18 17319
+ 19002 127
= 5430 19003
* 5 17284
+ 19005 112
subst 13865 583 19006 3744 13974
* 17 17319
+ 19008 127
+ 19009 1
= 19010 19003
* 17319 5
= 1 19012
refl 17864
law 19014
subst 19013 17864 17 3744 19015
subst 8051 17 17864 19016 8053
+ 19009 19012
= 19018 1
* 1 12050
+ 6608 112
+ 12051 19021
+ 5 19022
+ 6620 19023
+ 19020 19024
+ 1 19025
= 1 19003
= 19003 1
+ 12051 6608
+ 5 19029
+ 6620 19030
+ 19020 19031
+ 1 19032
+ 19033 112
+ 12071 9402
+ 17 19035
+ 10026 19036
+ 13262 19037
+ 5 19038
+ 19039 127
= 19040 1
+ 19032 112
+ 1 19042
+ 19038 127
+ 5 19044
= 19045 8
= 19044 1
+ 19031 112
+ 19020 19048
+ 19037 127
+ 13262 19050
+ 13262 1
= 19051 19052
= 19050 1
+ 19030 112
+ 6620 19055
+ 19036 127
+ 10026 19057
+ 10026 1
= 19058 19059
= 19057 1
+ 19029 112
+ 5 19062
+ 19035 127
+ 17 19064
= 19065 25
+ 19035 1
+ 9402 1
+ 12071 19068
= 19067 19069
+ 12208 5
+ 19071 1
+ 12208 8
= 19072 19073
all 19074
spec 23 12051 3744
spec 19075 6608 19076
spec 19070 112 19077
refl 19063
law 19079
subst 19066 19062 19022 19078 19080
+ 19036 1
+ 17 19067
= 19082 19083
+ 112 8
= 159 19085
all 19086
spec 23 5 3744
spec 19087 19029 19088
spec 19084 112 19089
subst 19061 19063 19023 19081 19090
refl 19056
law 19092
subst 19060 19055 19023 19091 19093
+ 19037 1
+ 10026 19082
= 19095 19096
+ 10028 5
+ 19098 1
+ 10028 8
= 19099 19100
all 19101
spec 23 6620 3744
spec 19102 19030 19103
spec 19097 112 19104
subst 19054 19056 19024 19094 19105
refl 19049
law 19107
subst 19053 19048 19024 19106 19108
+ 19038 1
+ 13262 19095
= 19110 19111
+ 13268 5
+ 19113 1
+ 13268 8
= 19114 19115
all 19116
spec 23 19020 3744
spec 19117 19031 19118
spec 19112 112 19119
subst 19047 19049 19025 19109 19120
refl 19043
law 19122
subst 19046 19042 19025 19121 19123
+ 19039 1
+ 5 19110
= 19125 19126
spec 23 1 3744
spec 22 19032 19128
spec 19127 112 19129
subst 19041 19043 19026 19124 19130
= 19003 4205
= 19002 1
+ 12050 435
+ 51 19134
* 13 19135
+ 5 17
+ 12044 583
+ 51 19138
* 19137 19139
= 19140 1
+ 19020 6620
+ 1 19142
+ 19143 19030
+ 13262 10026
+ 5 19145
+ 19146 19036
= 19147 1
+ 19142 19030
+ 1 19149
+ 19145 19036
+ 5 19151
= 19152 8
+ 19145 1
+ 13262 19059
= 19154 19155
spec 19117 6620 19118
spec 19156 19030 19157
refl 19150
law 19159
subst 19153 19149 19032 19158 19160
+ 19146 1
+ 5 19154
= 19162 19163
spec 22 19142 19128
spec 19164 19030 19165
subst 19148 19150 19033 19161 19166
* 1 19135
* 5 19135
+ 19168 19169
* 5 19139
* 17 19139
+ 19171 19172
= 19173 1
+ 19143 19169
+ 19146 19172
= 19176 19162
= 19172 1
* 5 19134
+ 9276 19179
* 17 51
* 17 19138
+ 19181 19182
= 19183 1
+ 5 19179
+ 17 19182
= 19186 25
+ 12044 1
* 17 19188
+ 12071 70
= 19189 19190
spec 13210 12050 13211
spec 19191 435 19192
refl 19185
law 19194
subst 19187 19179 19029 19193 19195
+ 1 19182
= 19183 19197
spec 53 5 3744
refl 19180
law 19200
subst 19198 9276 5 19199 19201
subst 19184 19185 19030 19196 19202
* 17 302
+ 19181 70
= 19204 19205
spec 13210 51 13211
spec 19206 19134 19207
subst 19178 19180 19030 19203 19208
refl 19175
law 19210
subst 19177 19169 19030 19209 19211
+ 1 19172
= 19173 19213
= 19171 1
* 1 19134
+ 52 19216
* 5 19138
+ 9276 19218
= 19219 1
+ 1 19216
+ 5 19218
= 19222 8
* 5 19188
+ 13262 59
= 19224 19225
spec 74 1 3744
spec 73 12050 19227
spec 19226 435 19228
refl 19221
law 19230
subst 19223 19216 19142 19229 19231
+ 1 19218
= 19219 19233
refl 19217
law 19235
subst 19234 52 1 9279 19236
subst 19220 19221 19143 19232 19237
* 5 302
+ 9276 59
= 19239 19240
spec 73 51 19227
spec 19241 19134 19242
subst 19215 19217 19143 19238 19243
refl 19170
law 19245
subst 19214 19168 19143 19244 19246
subst 19174 19175 19144 19212 19247
* 19137 1
+ 59 70
= 19249 19250
spec 80 1 3744
spec 79 5 19252
spec 19251 19135 19253
subst 19141 19170 19144 19248 19254
subst 19141 19144 19033 19167 19255
* 13 17284
* 19137 17319
= 19258 19249
= 17319 1
+ 19134 51
+ 19138 51
= 19262 1
+ 12050 4186
+ 12044 302
+ 51 19188
= 19265 19266
+ 12073 8
+ 12073 1
+ 5 19269
= 19268 19270
all 19271
spec 34 12050 3744
spec 19272 51 19273
spec 19267 435 19274
+ 12050 3791
+ 12044 3914
= 19277 19188
refl 19276
law 19279
subst 19278 3791 4186 11309 19280
+ 19138 1
+ 12044 1104
= 19282 19283
+ 12073 5
+ 19285 1
= 19286 19268
all 19287
spec 23 12050 3744
spec 19288 435 19289
spec 19284 51 19290
subst 19263 19276 19264 19281 19291
subst 19263 19264 19135 19275 19292
s 19134
= 1 19262
+ 19134 0
s 19296
+ 19138 0
s 19298
= 19299 193
add0 19134
law 19301
refl 19297
law 19303
subst 19300 19296 19134 19302 19304
addS 19134 0
law 19306
subst 19263 19297 19294 19305 19307
refl 19261
law 19309
subst 19295 19261 19294 19308 19310
= 17319 193
= 17318 1
* 4184 435
* 4186 583
= 19315 1
+ 435 12050
spec 11307 12050 11308
+ 18686 12050
* 51 583
+ 19320 12044
+ 1 12044
= 19321 19322
spec 56 435 3744
refl 19319
law 19325
subst 19323 18686 435 19324 19326
= 13217 13219
spec 11544 127 11545
spec 19328 435 19329
subst 19316 19319 19317 19327 19330
subst 19316 19317 19134 19318 19331
= 17318 9394
= 634 1
= 1 3791
= 3791 1
s 9103
= 11313 193
add0 127
law 19339
refl 19337
law 19341
subst 19338 9103 127 19340 19342
addS 127 0
law 19344
subst 19336 19337 632 19343 19345
refl 3798
law 19347
subst 19335 3798 632 19346 19348
subst 19334 3798 4184 4207 19349
refl 17283
law 19351
subst 19333 632 4184 19350 19352
subst 19313 19314 19134 19332 19353
refl 17284
law 19355
subst 19312 17283 19134 19354 19356
subst 19260 19294 19261 19311 19357
subst 19260 19261 19135 19293 19358
refl 19257
law 19360
subst 19259 17284 19135 19359 19361
= 19002 17324
spec 18546 1 18547
refl 18998
law 19365
subst 19363 8 13 19364 19366
subst 19133 19257 19136 19362 19367
subst 19133 19136 19033 19256 19368
refl 18999
law 19370
subst 19132 18998 19033 19369 19371
subst 19028 19034 19026 19131 19372
subst 19027 18999 19026 19373 19371
+ 19023 19143
+ 9402 127
+ 12071 19376
+ 17 19377
+ 19378 19146
= 19379 1
+ 6620 19022
+ 19020 19381
+ 1 19382
+ 5 19383
+ 10026 19377
+ 13262 19385
+ 5 19386
+ 17 19387
= 19388 1
+ 5 19382
+ 1 19390
+ 17 19386
+ 5 19392
= 19393 8
= 19392 1
+ 5 19381
+ 19020 19396
+ 17 19385
+ 13262 19398
= 19399 19052
+ 17 19059
+ 10026 25
= 19401 19402
+ 5 113
= 19085 19404
all 19405
spec 34 5 3744
spec 19406 6620 19407
spec 19403 19022 19408
refl 19397
law 19410
subst 19400 19396 19024 19409 19411
+ 17 19052
+ 13262 25
= 19413 19414
spec 19406 19020 19407
spec 19415 19381 19416
subst 19395 19397 19025 19412 19417
refl 19391
law 19419
subst 19394 19390 19025 19418 19420
spec 19406 1 19407
spec 32 19382 19422
subst 19389 19391 19026 19421 19423
+ 19022 19143
+ 5 19425
+ 19377 19146
+ 17 19427
= 19428 25
= 19427 1
+ 6620 19021
+ 19020 19431
+ 1 19432
+ 12051 19433
+ 10026 19376
+ 13262 19435
+ 5 19436
+ 12071 19437
= 19438 1
+ 12051 19432
+ 1 19440
+ 12071 19436
+ 5 19442
= 19443 8
= 19442 1
+ 12051 19431
+ 19020 19446
+ 12071 19435
+ 13262 19448
= 19449 19052
+ 12071 19059
+ 12071 1
+ 10026 19452
= 19451 19453
+ 12208 1
+ 5 19455
= 19073 19456
all 19457
spec 34 12051 3744
spec 19458 6620 19459
spec 19454 19021 19460
refl 19447
law 19462
subst 19450 19446 19381 19461 19463
+ 12071 19052
+ 13262 19452
= 19465 19466
spec 19458 19020 19459
spec 19467 19431 19468
subst 19445 19447 19382 19464 19469
refl 19441
law 19471
subst 19444 19440 19382 19470 19472
+ 12071 8
+ 5 19452
= 19474 19475
spec 19458 1 19459
spec 19476 19432 19477
subst 19439 19441 19383 19473 19478
+ 19021 19143
+ 12051 19480
+ 19376 19146
+ 12071 19482
= 19483 19452
= 19482 1
+ 6620 112
+ 19020 19486
+ 1 19487
+ 6608 19488
+ 10026 127
+ 13262 19490
+ 5 19491
+ 9402 19492
= 19493 1
+ 6608 19487
+ 1 19495
+ 9402 19491
+ 5 19497
= 19498 8
= 19497 1
+ 6608 19486
+ 19020 19501
+ 9402 19490
+ 13262 19503
= 19504 19052
+ 9402 19059
+ 10026 19068
= 19506 19507
+ 11573 8
+ 5 11589
= 19509 19510
all 19511
spec 34 6608 3744
spec 19512 6620 19513
spec 19508 112 19514
refl 19502
law 19516
subst 19505 19501 19431 19515 19517
+ 9402 19052
+ 13262 19068
= 19519 19520
spec 19512 19020 19513
spec 19521 19486 19522
subst 19500 19502 19432 19518 19523
refl 19496
law 19525
subst 19499 19495 19432 19524 19526
+ 9402 8
+ 5 19068
= 19528 19529
spec 19512 1 19513
spec 19530 19487 19531
subst 19494 19496 19433 19527 19532
+ 112 19143
+ 6608 19534
+ 127 19146
+ 9402 19536
= 19537 19068
= 19536 1
+ 112 19142
+ 1 19540
+ 127 19145
+ 5 19542
= 19543 8
= 19542 1
+ 112 6620
+ 19020 19546
+ 127 10026
+ 13262 19548
= 19549 19052
= 128 4205
spec 15 112 3744
spec 19551 6620 19552
refl 19547
law 19554
subst 19550 19546 19486 19553 19555
+ 127 19052
+ 13262 128
= 19557 19558
+ 435 8
+ 5 2139
= 19560 19561
all 19562
spec 34 112 3744
spec 19563 19020 19564
spec 19559 6620 19565
subst 19545 19547 19487 19556 19566
refl 19541
law 19568
subst 19544 19540 19487 19567 19569
+ 5 128
= 11617 19571
spec 19563 1 19564
spec 19572 19142 19573
subst 19539 19541 19488 19570 19574
refl 19535
law 19576
subst 19538 19534 19488 19575 19577
+ 19376 1
+ 9402 128
= 19579 19580
+ 11573 5
+ 19582 1
= 19583 19509
all 19584
spec 23 6608 3744
spec 19585 112 19586
spec 19581 19143 19587
subst 19485 19535 19489 19578 19588
subst 19485 19489 19433 19533 19589
refl 19481
law 19591
subst 19484 19480 19433 19590 19592
+ 19377 1
+ 12071 19579
= 19594 19595
spec 19075 19021 19076
spec 19596 19143 19597
subst 19430 19481 19434 19593 19598
subst 19430 19434 19383 19479 19599
refl 19426
law 19601
subst 19429 19425 19383 19600 19602
+ 19378 1
+ 17 19594
= 19604 19605
spec 19087 19022 19088
spec 19606 19143 19607
subst 19380 19426 19384 19603 19608
subst 19380 19384 19026 19424 19609
+ 19023 17864
+ 19378 19012
= 19612 19604
= 19012 1
* 19135 1
* 19139 5
= 19616 1
* 19134 1
+ 55 19618
* 19138 5
+ 233 19620
= 19621 1
+ 1 19618
+ 5 19620
= 19624 8
= 19620 1
* 12050 1
+ 19627 6343
* 12044 5
+ 19629 6687
= 19630 1
+ 19020 6343
+ 13262 6687
= 19633 19052
refl 19632
law 19635
subst 19634 6343 6620 12585 19636
= 19630 13226
= 19629 1
* 127 6620
* 435 10026
= 19641 1
* 6606 435
spec 6674 435 6675
* 4882 435
* 6641 583
= 19646 9394
refl 19645
law 19648
subst 19647 4882 6606 6646 19649
= 1 19646
spec 6686 435 6693
subst 19651 19645 19640 19652 19649
subst 19642 19645 19643 19650 19653
subst 19642 19643 19020 19644 19654
* 127 6343
* 435 6687
= 19657 6343
refl 19656
law 19659
subst 19658 6343 6620 12585 19660
spec 13434 1 13435
subst 19639 19656 19640 19661 19662
subst 19639 19640 19020 19655 19663
refl 19628
law 19665
subst 19638 19627 19020 19664 19666
subst 19631 19632 19142 19637 19667
* 19138 1
+ 13432 9374
= 19669 19670
* 19285 1
+ 13458 59
= 19672 19673
all 19674
spec 80 12050 3744
spec 19675 435 19676
spec 19671 1 19677
subst 19626 19628 19142 19668 19678
refl 19623
law 19680
subst 19625 19618 19142 19679 19681
+ 1 19620
= 19621 19683
refl 19619
law 19685
subst 19684 55 1 13228 19686
subst 19622 19623 19143 19682 19687
* 19139 1
+ 55 19669
= 19689 19690
spec 11544 19134 11545
spec 19691 1 19692
subst 19617 19619 19143 19688 19693
= 19012 64
subst 19695 17284 19135 19359 19015
subst 19614 19615 19143 19694 19696
refl 19611
law 19698
subst 19613 17864 19143 19697 19699
+ 1 19012
= 19018 19701
= 19009 1
= 19009 4205
= 19008 1
= 19008 70
refl 19005
law 19707
subst 19706 17284 19135 19359 19708
subst 19705 19169 19030 19209 19709
refl 19006
law 19711
subst 19704 19005 19030 19710 19712
subst 19703 19055 19023 19091 19713
+ 19006 17864
refl 19715
law 19716
subst 19702 19006 19023 19714 19717
subst 19019 19611 19375 19700 19718
subst 19019 19375 19026 19610 19719
subst 19019 19026 18999 19374 19720
subst 19011 17864 17 19017 19721
subst 19004 19006 583 19007 19722
mp 19000 19001 19723
intro 19724
mp 18997 3744 19725
intro 19726
gen 19727
mp 18992 3744 19728
intro 19729
dne 19730
mp 18989 3744 19731
intro 19732
gen 19733
mp 536 18984 19734
intro 19735
dne 19736
mp 550 18978 19737
intro 19738
intro 19739
intro 19740
gen 19741
gen 19742
gen 19743
gen 19744
gen 19745
mp 560 18971 19746
intro 19747
+ 4817 17
* 737 19749
+ 112 19750
= 19751 1
* 1 9388
* 112 112
* 17 19754
* 1 19755
+ 17 9388
+ 5 19757
+ 19756 19758
+ 19753 19759
+ 12040 19760
+ 64 19761
* 5 19749
+ 19763 112
* 19764 632
+ 19765 17
= 1 19766
= 19766 1
+ 19756 19757
+ 19753 19769
+ 12040 19770
+ 64 19771
+ 19772 5
* 112 127
* 5 19774
* 127 127
* 112 19776
* 5 19777
+ 112 19774
+ 19778 19779
+ 19775 19780
+ 12084 19781
+ 6612 19782
+ 19783 17
= 19784 1
+ 19771 5
+ 64 19786
+ 19782 17
+ 6612 19788
= 19789 12788
= 19788 1
+ 19770 5
+ 12040 19792
+ 19781 17
+ 12084 19794
= 19795 12113
= 19794 1
+ 19769 5
+ 19753 19798
+ 19780 17
+ 19775 19800
+ 19775 1
= 19801 19802
= 19800 1
+ 19757 5
+ 19756 19805
+ 19779 17
+ 19778 19807
+ 19778 1
= 19808 19809
= 19807 1
+ 5 9388
+ 17 19812
+ 112 25
+ 17 113
= 19814 19815
all 19572
spec 34 17 3744
spec 19817 5 19818
spec 19816 9388 19819
+ 17 12766
+ 19774 17
+ 112 19822
= 19823 113
+ 19774 1
+ 1 19774
= 19825 19826
spec 15 9388 3744
spec 19827 5 19828
refl 19821
law 19830
subst 19824 12766 19812 19829 19831
+ 19779 1
+ 112 19825
= 19833 19834
spec 11619 9388 11620
spec 19835 5 19836
subst 19811 19821 19813 19832 19837
subst 19811 19813 19758 19820 19838
refl 19806
law 19840
subst 19810 19805 19758 19839 19841
+ 19780 1
+ 19778 19833
= 19843 19844
* 435 435
* 127 19846
* 17 19847
+ 19848 5
+ 19849 1
+ 19848 8
= 19850 19851
all 19852
spec 23 19756 3744
spec 19853 19757 19854
spec 19845 5 19855
subst 19804 19806 19759 19842 19856
refl 19799
law 19858
subst 19803 19798 19759 19857 19859
+ 19781 1
+ 19775 19843
= 19861 19862
* 17 12050
+ 19864 5
+ 19865 1
+ 19864 8
= 19866 19867
all 19868
spec 23 19753 3744
spec 19869 19769 19870
spec 19863 5 19871
subst 19797 19799 19760 19860 19872
refl 19793
law 19874
subst 19796 19792 19760 19873 19875
+ 19782 1
+ 12084 19861
= 19877 19878
spec 12489 19770 12490
spec 19879 5 19880
subst 19791 19793 19761 19876 19881
refl 19787
law 19883
subst 19790 19786 19761 19882 19884
+ 19783 1
+ 6612 19877
= 19886 19887
spec 13685 19771 13686
spec 19888 5 19889
subst 19785 19787 19762 19885 19890
= 19766 42
= 19765 1
+ 19753 17
+ 64 19894
+ 51 112
* 19895 19896
+ 19775 112
+ 6612 19898
* 19899 4184
= 19900 1
+ 64 12040
+ 19902 19770
+ 6612 12084
+ 19904 1
+ 6612 12113
= 19905 19906
spec 13685 12040 13686
spec 19907 19770 19908
* 64 19896
* 19894 19896
+ 19910 19911
* 6612 4184
* 19898 4184
+ 19913 19914
= 19915 1
+ 19902 19911
+ 19904 19914
= 19918 19905
= 19914 1
+ 19753 19756
+ 19921 19757
+ 19775 19778
+ 19923 1
+ 19775 19809
= 19924 19925
spec 19869 19756 19870
spec 19926 19757 19927
* 19753 19896
* 17 19896
+ 19929 19930
* 19775 4184
* 112 4184
+ 19932 19933
= 19934 1
+ 19921 19930
+ 19923 19933
= 19937 19924
= 19933 1
+ 19181 9388
* 112 51
+ 19941 19774
= 19942 19826
spec 53 17 3744
refl 19940
law 19945
subst 19943 19181 17 19944 19946
* 112 302
+ 19941 324
= 19948 19949
* 127 8
+ 3249 4882
= 19951 19952
all 19953
spec 74 17 3744
spec 19954 51 19955
spec 19950 112 19956
subst 19939 19940 19757 19947 19957
refl 19936
law 19959
subst 19938 19930 19757 19958 19960
+ 1 19933
= 19934 19962
= 19932 1
* 19753 51
* 19753 112
+ 19965 19966
* 19775 51
* 19775 127
+ 19968 19969
= 19970 1
+ 19753 19966
+ 19775 19969
= 19973 19802
= 19969 1
* 9388 112
* 1 19976
* 19774 127
* 5 19978
= 19979 59
* 19774 1
* 112 4882
= 19981 19982
* 3249 1
= 19984 6700
all 19985
spec 86 17 3744
spec 19986 112 19987
spec 19983 112 19988
refl 19977
law 19990
subst 19980 19976 19755 19989 19991
* 19775 1
* 5 19981
= 19993 19994
spec 85 9388 6616
spec 19995 112 19996
subst 19975 19977 19756 19992 19997
refl 19972
law 19999
subst 19974 19966 19756 19998 20000
+ 1 19969
= 19970 20002
spec 53 19753 3744
refl 19967
law 20005
subst 20003 19965 19753 20004 20006
subst 19971 19972 19921 20001 20007
* 19775 302
+ 19968 19993
= 20009 20010
* 19864 8
* 19864 5
* 19864 1
+ 20013 20014
= 20012 20015
all 20016
spec 74 19753 3744
spec 20017 51 20018
spec 20011 112 20019
subst 19964 19967 19921 20008 20020
refl 19931
law 20022
subst 19963 19929 19921 20021 20023
subst 19935 19936 19922 19961 20024
* 19898 1
+ 19993 324
= 20026 20027
* 19865 1
+ 20014 59
= 20029 20030
all 20031
spec 80 19753 3744
spec 20032 17 20033
spec 20028 19896 20034
subst 19920 19931 19922 20025 20035
subst 19920 19922 19770 19928 20036
refl 19917
law 20038
subst 19919 19911 19770 20037 20039
+ 1 19914
= 19915 20041
= 19913 1
* 64 51
+ 20044 12717
* 6612 51
+ 20046 12720
= 20047 1
+ 64 12717
+ 6612 12720
= 20050 12788
refl 20049
law 20052
subst 20051 12717 12040 12758 20053
+ 1 12720
= 20047 20055
spec 53 64 3744
refl 20045
law 20058
subst 20056 20044 64 20057 20059
subst 20048 20049 19902 20054 20060
* 6612 302
+ 20046 6613
= 20062 20063
spec 13649 51 13650
spec 20064 112 20065
subst 20043 20045 19902 20061 20066
refl 19912
law 20068
subst 20042 19910 19902 20067 20069
subst 19916 19917 19903 20040 20070
* 19899 1
+ 6613 20026
= 20072 20073
spec 12770 19894 12771
spec 20074 19896 20075
subst 19901 19912 19903 20071 20076
subst 19901 19903 19772 19909 20077
* 19895 369
* 19899 632
= 20080 20072
= 632 1
+ 112 51
spec 19551 51 19552
= 1 3798
= 3798 1
s 9070
= 19337 193
add0 112
law 20089
refl 20087
law 20091
subst 20088 9070 112 20090 20092
addS 112 0
law 20094
subst 20086 20087 369 20093 20095
refl 20083
law 20097
subst 20085 20083 369 20096 20098
subst 20082 20083 19896 20084 20099
refl 20079
law 20101
subst 20081 369 19896 20100 20102
* 1 632
= 19765 20104
= 19764 1
+ 64 19753
+ 20107 17
+ 6612 19775
+ 20109 1
+ 6612 19802
= 20110 20111
spec 13685 19753 13686
spec 20112 17 20113
= 19764 5430
= 19763 1
* 1 19812
* 5 25
+ 6612 59
= 20118 20119
spec 73 5 19227
spec 20120 9388 20121
= 19763 59
= 19749 1
= 19749 42
= 4882 6606
spec 66 112 3744
spec 20126 17 20127
refl 516
law 20129
subst 20125 419 9388 20128 20130
subst 20124 12766 19812 19829 20131
refl 519
law 20133
subst 20123 516 19812 20132 20134
subst 20116 20117 20107 20122 20135
refl 520
law 20137
subst 20115 519 20107 20136 20138
subst 20106 20108 19895 20114 20139
refl 521
law 20141
subst 20105 520 19895 20140 20142
subst 19893 20079 19897 20103 20143
subst 19893 19897 19772 20078 20144
refl 522
law 20146
subst 19892 521 19772 20145 20147
subst 19768 19773 19762 19891 20148
subst 19767 522 19762 20149 20147
+ 19756 19812
+ 19753 20151
+ 12040 20152
+ 64 20153
+ 17 20154
+ 17 19774
+ 19778 20156
+ 19775 20157
+ 12084 20158
+ 6612 20159
+ 112 20160
= 20161 1
+ 17 20153
+ 64 20163
+ 112 20159
+ 6612 20165
= 20166 12788
= 20165 1
+ 17 20152
+ 12040 20169
+ 112 20158
+ 12084 20171
= 20172 12113
= 20171 1
+ 17 20151
+ 19753 20175
+ 112 20157
+ 19775 20177
= 20178 19802
= 20177 1
+ 19756 19813
+ 112 20156
+ 19778 20182
= 20183 19809
refl 20181
law 20185
subst 20184 19813 19758 19820 20186
+ 112 19809
+ 19778 113
= 20188 20189
spec 19817 19756 19818
spec 20190 19812 20191
subst 20180 20181 19759 20187 20192
refl 20176
law 20194
subst 20179 20175 19759 20193 20195
+ 112 19802
+ 19775 113
= 20197 20198
spec 19817 19753 19818
spec 20199 20151 20200
subst 20174 20176 19760 20196 20201
refl 20170
law 20203
subst 20173 20169 19760 20202 20204
+ 112 12113
+ 12084 113
= 20206 20207
spec 19817 12040 19818
spec 20208 20152 20209
subst 20168 20170 19761 20205 20210
refl 20164
law 20212
subst 20167 20163 19761 20211 20213
+ 112 12788
+ 6612 113
= 20215 20216
spec 19817 64 19818
spec 20217 20153 20218
subst 20162 20164 19762 20214 20219
= 19751 113
= 19750 1
+ 1 9410
+ 51 20223
* 20224 19812
+ 5 5785
+ 51 20226
* 20227 20156
= 20228 1
+ 12040 19921
+ 64 20230
+ 19812 20231
+ 12084 19923
+ 6612 20233
+ 20156 20234
= 20235 1
+ 19756 9388
+ 19753 20237
+ 12040 20238
+ 64 20239
+ 5 20240
+ 19778 19774
+ 19775 20242
+ 12084 20243
+ 6612 20244
+ 17 20245
= 20246 1
+ 5 20239
+ 64 20248
+ 17 20244
+ 6612 20250
= 20251 12788
= 20250 1
+ 5 20238
+ 12040 20254
+ 17 20243
+ 12084 20256
= 20257 12113
= 20256 1
+ 5 20237
+ 19753 20260
+ 17 20242
+ 19775 20262
= 20263 19802
+ 17 19809
+ 19778 25
= 20265 20266
spec 19406 19756 19407
spec 20267 9388 20268
refl 20261
law 20270
subst 20264 20260 20151 20269 20271
+ 17 19802
+ 19775 25
= 20273 20274
spec 19406 19753 19407
spec 20275 20237 20276
subst 20259 20261 20152 20272 20277
refl 20255
law 20279
subst 20258 20254 20152 20278 20280
+ 17 12113
+ 12084 25
= 20282 20283
spec 19406 12040 19407
spec 20284 20238 20285
subst 20253 20255 20153 20281 20286
refl 20249
law 20288
subst 20252 20248 20153 20287 20289
+ 17 12788
+ 6612 25
= 20291 20292
spec 19406 64 19407
spec 20293 20239 20294
subst 20247 20249 20154 20290 20295
+ 9388 20231
+ 5 20297
+ 19774 20234
+ 17 20299
= 20300 25
= 20299 1
+ 9388 20230
+ 64 20303
+ 19774 20233
+ 6612 20305
= 20306 12788
= 20305 1
+ 9388 19921
+ 12040 20309
+ 19774 19923
+ 12084 20311
= 20312 12113
= 20311 1
+ 9388 19756
+ 19753 20315
+ 19774 19778
+ 19775 20317
= 20318 19802
spec 19827 19756 19828
refl 20316
law 20321
subst 20319 20315 20237 20320 20322
+ 19774 19802
+ 19775 19825
= 20324 20325
+ 12050 8
+ 12050 1
+ 5 20328
= 20327 20329
all 20330
spec 34 9388 3744
spec 20331 19753 20332
spec 20326 19756 20333
subst 20314 20316 20238 20323 20334
refl 20310
law 20336
subst 20313 20309 20238 20335 20337
+ 19774 12113
+ 12084 19825
= 20339 20340
spec 20331 12040 20332
spec 20341 19921 20342
subst 20308 20310 20239 20338 20343
refl 20304
law 20345
subst 20307 20303 20239 20344 20346
+ 19774 12788
+ 6612 19825
= 20348 20349
spec 20331 64 20332
spec 20350 20230 20351
subst 20302 20304 20240 20347 20352
refl 20298
law 20354
subst 20301 20297 20240 20353 20355
+ 20156 1
+ 17 19825
= 20357 20358
spec 19087 9388 19088
spec 20359 20231 20360
subst 20236 20298 20241 20356 20361
subst 20236 20241 20154 20296 20362
* 51 19812
* 20223 19812
+ 20364 20365
* 51 20156
* 20226 20156
+ 20367 20368
= 20369 1
+ 19812 20365
+ 20156 20368
= 20372 20357
= 20368 1
+ 12040 19756
+ 20107 20375
+ 12084 19778
+ 20109 20377
= 20378 1
+ 19753 20375
+ 64 20380
+ 19775 20377
+ 6612 20382
= 20383 12788
+ 19775 12113
+ 12084 19802
= 20385 20386
+ 19864 1
+ 5 20388
= 19867 20389
all 20390
spec 34 19753 3744
spec 20391 12040 20392
spec 20387 19756 20393
refl 20381
law 20395
subst 20384 20380 20230 20394 20396
spec 20112 20375 20113
subst 20379 20381 20231 20397 20398
* 9410 19812
+ 20117 20400
* 5 20156
* 5785 20156
+ 20402 20403
= 20404 1
+ 20107 20400
+ 20109 20403
= 20407 20110
= 20403 1
* 9410 5
* 9410 9388
+ 20410 20411
* 5785 17
* 5785 19774
+ 20413 20414
= 20415 1
+ 12040 20411
+ 12084 20414
= 20418 12113
= 20414 1
* 112 9388
* 1 20421
* 127 19774
* 5 20423
= 20424 59
= 20423 1
* 419 112
* 4817 127
= 20428 6606
refl 20427
law 20430
subst 20429 419 9388 20128 20431
= 1 20428
* 4817 1
* 127 324
= 20434 20435
spec 12532 17 12533
spec 20436 112 20437
subst 20433 20427 20421 20438 20431
subst 20426 20427 19976 20432 20439
subst 20426 19976 19755 19989 20440
refl 20422
law 20442
subst 20425 20421 19755 20441 20443
= 5786 6640
spec 85 112 6616
spec 20445 9388 20446
subst 20420 20422 19756 20444 20447
refl 20417
law 20449
subst 20419 20411 19756 20448 20450
+ 1 20414
= 20415 20452
= 20413 1
* 1 148
* 5 146
= 20456 59
spec 20126 5 20127
refl 20455
law 20459
subst 20457 148 12039 20458 20460
spec 20445 5 20446
subst 20454 20455 12040 20461 20462
refl 20412
law 20464
subst 20453 20410 12040 20463 20465
subst 20416 20417 20375 20451 20466
* 5785 25
+ 20413 5786
= 20468 20469
* 6344 8
+ 6345 6650
= 20471 20472
all 20473
spec 74 9410 3744
spec 20474 5 20475
spec 20470 9388 20476
subst 20409 20412 20375 20467 20477
refl 20406
law 20479
subst 20408 20400 20375 20478 20480
+ 1 20403
= 20404 20482
refl 20401
law 20484
subst 20483 20117 20107 20122 20485
subst 20405 20406 20376 20481 20486
* 20226 1
+ 59 5786
= 20488 20489
spec 79 9410 19252
spec 20490 19812 20491
subst 20374 20401 20376 20487 20492
subst 20374 20376 20231 20399 20493
refl 20371
law 20495
subst 20373 20365 20231 20494 20496
+ 1 20368
= 20369 20498
= 20367 1
* 51 9388
+ 233 20501
* 51 19774
+ 11480 20503
= 20504 1
+ 5 20501
+ 17 20503
= 20507 25
spec 56 9388 3744
refl 20506
law 20510
subst 20508 20501 9388 20509 20511
+ 1 20503
= 20504 20513
refl 20502
law 20515
subst 20514 233 5 12852 20516
subst 20505 20506 19812 20512 20517
* 51 25
+ 11480 55
= 20519 20520
spec 12694 5 12695
spec 20521 9388 20522
subst 20500 20502 19812 20518 20523
refl 20366
law 20525
subst 20499 20364 19812 20524 20526
subst 20370 20371 20232 20497 20527
* 20227 1
+ 55 20488
= 20529 20530
spec 11544 20223 11545
spec 20531 19812 20532
subst 20229 20366 20232 20528 20533
subst 20229 20232 20154 20363 20534
* 20224 516
* 20227 19749
= 20537 20529
refl 20536
law 20539
subst 20538 516 19812 20132 20540
* 1 19749
= 19750 20542
= 737 1
+ 20223 51
+ 20226 51
= 20546 1
+ 51 9410
+ 1 20548
+ 5 302
= 20550 4198
spec 34 1 3744
spec 33 51 20552
spec 20551 9410 20553
+ 9410 51
+ 1 20555
+ 5785 51
+ 5 20557
= 20558 8
+ 5785 1
+ 1 5785
= 20560 20561
spec 15 9410 3744
spec 20562 51 20563
refl 20556
law 20565
subst 20559 20555 20548 20564 20566
+ 20226 1
+ 5 20560
= 20568 20569
spec 22 9410 19128
spec 20570 51 20571
subst 20547 20556 20549 20567 20572
subst 20547 20549 20224 20554 20573
s 20223
= 1 20546
+ 20223 0
s 20577
+ 20226 0
s 20579
= 20580 193
add0 20223
law 20582
refl 20578
law 20584
subst 20581 20577 20223 20583 20585
addS 20223 0
law 20587
subst 20547 20578 20575 20586 20588
refl 20545
law 20590
subst 20576 20545 20575 20589 20591
= 737 193
= 639 1
* 19896 1
* 4184 5
= 20596 1
+ 55 324
+ 233 3249
= 20599 1
+ 1 324
+ 5 3249
= 20602 8
spec 20126 1 20127
refl 20601
law 20605
subst 20603 324 9410 20604 20606
+ 1 3249
= 20599 20608
refl 20598
law 20610
subst 20609 55 1 13228 20611
subst 20600 20601 20223 20607 20612
* 4184 1
+ 55 4882
= 20614 20615
spec 11544 112 11545
spec 20616 1 20617
subst 20597 20598 20223 20613 20618
= 639 64
refl 374
law 20621
subst 20620 369 19896 20100 20622
subst 20594 20595 20223 20619 20623
refl 515
law 20625
subst 20593 374 20223 20624 20626
subst 20544 20575 20545 20592 20627
subst 20544 20545 20224 20574 20628
refl 517
law 20630
subst 20543 515 20224 20629 20631
subst 20222 20536 20225 20541 20632
subst 20222 20225 20154 20535 20633
refl 518
law 20635
subst 20221 517 20154 20634 20636
subst 19752 20155 19762 20220 20637
subst 19752 19762 522 20150 20638
gen 20639
gen 20640
gen 20641
gen 20642
mp 527 19748 20643
intro 20644
imp 494 18573
all 20646
imp 20647 89
all 20648
imp 20649 89
imp 204 20650
all 20651
spec 20651 1 3744
spec 92 1 3744
mp 92 20653 20654
intro 20655
imp 373 18573
all 20657
imp 20658 89
all 20659
imp 20660 89
imp 450 20661
imp 20651 20662
all 20663
imp 1230 505
all 20665
imp 20666 89
all 20667
imp 20668 89
imp 97 20669
ind 20651
* 6 112
s 20672
* 20673 1
* 253 0
s 20675
= 20674 20676
imp 20677 89
all 20678
imp 20679 89
imp 1230 20680
all 20681
spec 20667 0 3744
spec 181 1 3744
imp 97 186
imp 251 20685
all 15546
spec 125 193 3744
spec 20687 0 20688
spec 20686 1 20689
mp 1230 20690 3744
mp 97 20691 7056
mp 180 20684 20692
intro 20693
dne 20694
intro 20695
gen 20696
mp 20682 20683 20697
intro 20698
intro 20699
mp 20670 20671 20700
spec 17823 5 17824
mp 102 20702 17826
mp 450 20703 3744
mp 204 3744 20704
* 17319 17
s 20706
= 18583 20707
imp 20708 89
all 20709
imp 20710 89
imp 8877 20711
all 20712
imp 20713 89
all 20714
imp 20715 89
* 455 5
= 20717 18770
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
* 585 5
= 20724 18781
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 2422 20731
imp 8696 20732
imp 17317 20733
imp 17310 20734
imp 16888 17367
imp 315 20736
all 20737
* 756 5
s 18806
= 20739 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 450 20747
imp 5605 20748
imp 20738 20749
imp 17363 20750
all 20751
= 302 590
imp 20753 89
all 20754
imp 20755 89
= 59 761
imp 20757 89
all 20758
imp 20759 89
imp 434 20760
imp 315 20761
all 20762
* 789 5
* 16620 1
s 20765
= 20764 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 450 20773
imp 446 20774
imp 20763 20775
imp 20756 20776
all 20777
all 20778
spec 471 112 3744
spec 20779 17 20780
spec 20752 17 20781
spec 20735 5 20782
mp 430 20783 3744
mp 442 20784 3744
spec 92 17 3744
mp 8640 20785 20786
mp 811 20787 3744
= 7 634
imp 20789 89
all 20790
imp 20791 89
* 18911 17
s 20793
= 18939 20794
imp 20795 89
all 20796
imp 20797 89
imp 20792 20798
all 20799
imp 20800 89
all 20801
imp 20802 89
= 7 844
imp 20804 89
all 20805
imp 20806 89
* 17576 1
* 17607 17
s 20809
= 20808 20810
imp 20811 89
all 20812
imp 20813 89
imp 20807 20814
all 20815
imp 20816 89
all 20817
imp 20818 89
* 127 20794
+ 20820 17
* 18911 20821
s 20822
= 18939 20823
imp 20824 89
all 20825
imp 20826 89
imp 20792 20827
all 20828
* 17 18770
+ 20830 1
spec 20817 20831 3744
* 789 1
= 20833 5
imp 20834 89
all 20835
imp 20836 89
s 19012
* 18632 20838
* 112 20838
+ 20840 5
* 17319 20841
s 20842
= 1 20823
* 18911 1
s 20845
* 127 20846
+ 20847 1
* 18911 20848
s 20849
* 18913 20846
= 20850 20851
* 17607 1
s 20853
* 5 20854
+ 20855 1
* 17607 20856
s 20857
* 17607 5
s 20859
* 20860 20854
= 20858 20861
all 20862
spec 482 17319 3744
spec 20863 112 20864
spec 20852 5 20865
refl 20843
law 20867
subst 20844 20843 20839 20866 20868
imp 6347 89
* 18913 20794
= 18939 20871
imp 20872 89
all 20873
imp 20874 89
* 17607 435
s 20876
= 20833 20877
imp 20878 89
all 20879
imp 20880 89
* 20877 5
= 20833 20882
imp 20883 89
all 20884
imp 20885 89
imp 20881 20886
= 18863 17
imp 20888 89
all 20889
imp 20890 89
= 18863 69
imp 20892 89
all 20893
imp 20894 89
imp 20891 20895
all 20896
* 193 583
s 20898
spec 335 20899 3744
spec 20897 18632 20900
spec 20887 20838 20901
= 20808 20877
imp 20903 89
all 20904
imp 20905 89
imp 2674 20906
spec 20907 1 3744
spec 209 127 18524
spec 338 1 3744
spec 337 127 20910
mp 20792 20911 3744
mp 5450 20909 20912
mp 20870 20913 3744
mp 2588 20908 20914
mp 18943 20902 20915
mp 20875 3744 20916
intro 20917
* 17607 112
s 20919
* 20877 20920
= 20808 20921
imp 20922 89
all 20923
imp 20924 89
subst 4884 1 127 3744 4995
* 844 761
s 20927
* 20928 1
= 20929 5
imp 20930 89
all 20931
imp 20932 89
* 20838 18632
= 1 20871
* 18913 1
* 1 18913
= 20936 20937
spec 66 18632 3744
spec 20938 20838 20939
refl 20839
law 20941
subst 20935 20839 20934 20940 20942
* 16590 1
= 20944 20794
imp 20945 89
all 20946
imp 20947 89
= 20929 20920
imp 20949 89
all 20950
imp 20951 89
* 20920 5
= 20929 20953
imp 20954 89
all 20955
imp 20956 89
imp 20952 20957
* 938 794
s 20959
* 20960 1
= 20961 17
imp 20962 89
all 20963
imp 20964 89
= 20961 69
imp 20966 89
all 20967
imp 20968 89
imp 20965 20969
all 20970
spec 335 16561 3744
spec 20971 20838 20972
spec 20958 18632 20973
* 16561 17
= 20975 20838
spec 20946 17 3744
mp 20976 20977 3744
intro 20978
mp 20948 20974 20979
subst 20933 20934 20839 20943 20980
subst 20925 127 1 20926 20981
mp 20875 3744 20982
intro 20983
mp 20870 20918 20984
intro 20985
dne 20986
subst 20837 20839 20843 20869 20987
intro 20988
gen 20989
mp 20829 20832 20990
intro 20991
mp 20819 3744 20992
intro 20993
gen 20994
mp 20720 3744 20995
intro 20996
dne 20997
mp 20803 3744 20998
intro 20999
gen 21000
mp 20723 20788 21001
intro 21002
dne 21003
mp 20716 3744 21004
intro 21005
gen 21006
mp 20649 20705 21007
intro 21008
dne 21009
intro 21010
intro 21011
gen 21012
mp 20664 20701 21013
mp 20652 20656 21014
intro 21015
intro 21016
gen 21017
gen 21018
mp 514 20645 21019
intro 21020
s 148
* 17 21022
+ 21023 5
* 112 21024
s 21025
= 21026 1
* 17 17
* 5 21028
* 1 21029
+ 6622 6612
+ 21030 21031
+ 51 21032
s 419
* 21034 21022
= 1 21035
= 21035 1
+ 51 6612
+ 51 6622
* 21038 21039
+ 51 9388
+ 51 12039
* 21041 21042
= 21043 1
+ 21030 6612
+ 21039 21045
* 5 19755
+ 21047 9388
+ 21042 21048
= 21049 1
+ 6622 21045
+ 51 21051
+ 12039 21048
+ 51 21053
= 21054 302
+ 21047 1
+ 12039 21056
+ 12039 1
+ 21047 21058
= 21057 21059
+ 12083 8
+ 12083 1
+ 5 21062
= 21061 21063
all 21064
spec 34 6622 3744
spec 21065 21030 21066
spec 21060 6612 21067
refl 21052
law 21069
subst 21055 21051 21032 21068 21070
+ 21042 1
+ 51 21058
= 21072 21073
spec 4200 6622 4201
spec 21074 21045 21075
subst 21050 21052 21033 21071 21076
* 51 21039
* 6612 21039
+ 21078 21079
* 51 21042
* 9388 21042
+ 21081 21082
= 21083 1
+ 21039 21079
+ 21042 21082
= 21086 21072
= 21082 1
+ 6612 21030
+ 9388 1
+ 1 9388
= 21090 21091
spec 15 6612 3744
spec 21092 21030 21093
* 6612 6622
+ 20046 21095
* 9388 51
* 9388 12039
+ 21097 21098
= 21099 1
+ 6612 21095
+ 9388 21098
= 21102 21090
= 21098 1
* 1 21028
* 5 21105
* 5 19754
* 17 21107
= 21108 1
* 64 21028
spec 6615 21028 6617
* 59 21028
* 69 19754
* 1 19754
= 21113 21114
refl 21112
law 21116
subst 21115 59 64 6625 21117
= 1 21113
spec 84 21028 6635
subst 21119 21112 21106 21120 21117
subst 21109 21112 21110 21118 21121
subst 21109 21110 21030 21111 21122
* 17 6622
* 5 21124
* 112 12039
* 17 21126
= 21127 70
= 21126 1
* 6622 17
* 12039 1
* 5 324
= 21131 21132
spec 85 17 6616
spec 21133 17 21134
* 70 17
* 148 112
= 21137 9410
spec 9433 1 9434
refl 21136
law 21140
subst 21138 70 6622 21139 21141
= 1 21137
spec 19986 1 19987
spec 6632 17 21144
subst 21143 21136 21124 21145 21141
subst 21129 21136 21130 21142 21146
subst 21129 21130 21105 21135 21147
refl 21125
law 21149
subst 21128 21124 21105 21148 21150
spec 9444 6622 9445
subst 21104 21125 21106 21151 21152
subst 21104 21106 21030 21123 21153
refl 21101
law 21155
subst 21103 21095 21030 21154 21156
+ 1 21098
= 21099 21158
spec 53 6612 3744
refl 21096
law 21161
subst 21159 20046 6612 21160 21162
subst 21100 21101 21089 21157 21163
* 9388 302
+ 21097 9442
= 21165 21166
* 19774 8
* 19774 5
+ 21169 19981
= 21168 21170
all 21171
spec 74 6612 3744
spec 21172 51 21173
spec 21167 6622 21174
subst 21088 21096 21089 21164 21175
subst 21088 21089 21045 21094 21176
refl 21085
law 21178
subst 21087 21079 21045 21177 21179
+ 1 21082
= 21083 21181
= 21081 1
* 51 51
* 51 6622
+ 21184 21185
* 51 12039
+ 21184 21187
= 21188 1
+ 51 21185
+ 51 21187
= 21191 302
spec 56 6622 3744
refl 21190
law 21194
subst 21192 21185 6622 21193 21195
+ 1 21187
= 21188 21197
spec 56 51 3744
refl 21186
law 21200
subst 21198 21184 51 21199 21201
subst 21189 21190 21039 21196 21202
* 51 302
+ 21184 55
= 21204 21205
spec 12694 51 12695
spec 21206 6622 21207
subst 21183 21186 21039 21203 21208
refl 21080
law 21210
subst 21182 21078 21039 21209 21211
subst 21084 21085 21046 21180 21212
* 21041 1
+ 55 9442
= 21214 21215
spec 11544 6612 11545
spec 21216 21039 21217
subst 21044 21080 21046 21213 21218
subst 21044 21046 21033 21077 21219
* 21038 473
* 21041 21022
= 21222 21214
= 21022 1
+ 6622 51
+ 1 12039
= 21058 21226
spec 15 6622 3744
spec 21227 51 21228
s 6622
+ 12039 51
= 1 21231
= 21231 1
+ 6622 0
s 21234
+ 12039 0
s 21236
= 21237 193
add0 6622
law 21239
refl 21235
law 21241
subst 21238 21234 6622 21240 21242
addS 6622 0
law 21244
subst 21233 21235 21230 21243 21245
refl 21225
law 21247
subst 21232 21225 21230 21246 21248
= 21022 193
refl 473
law 21251
subst 21250 70 6622 21139 21252
subst 21224 21230 21225 21249 21253
subst 21224 21225 21039 21229 21254
refl 21221
law 21256
subst 21223 473 21039 21255 21257
* 1 21022
= 21035 21259
= 21034 1
+ 6612 51
spec 21092 51 21093
s 6612
+ 9388 51
= 1 21265
= 21265 1
+ 6612 0
s 21268
+ 9388 0
s 21270
= 21271 193
add0 6612
law 21273
refl 21269
law 21275
subst 21272 21268 6612 21274 21276
addS 6612 0
law 21278
subst 21267 21269 21264 21277 21279
refl 21262
law 21281
subst 21266 21262 21264 21280 21282
= 21034 193
refl 478
law 21285
subst 21284 69 6612 9435 21286
subst 21261 21264 21262 21283 21287
subst 21261 21262 21038 21263 21288
refl 479
law 21290
subst 21260 478 21038 21289 21291
subst 21037 21221 21040 21258 21292
subst 21037 21040 21033 21220 21293
subst 21036 479 21033 21294 21291
+ 21032 51
+ 12039 9388
+ 21047 21297
+ 21298 51
= 21299 1
+ 51 21031
+ 21030 21301
+ 21047 302
+ 51 21056
= 21303 21304
* 17 19777
+ 21306 8
+ 21306 1
+ 5 21308
= 21307 21309
all 21310
spec 34 21030 3744
spec 21311 51 21312
spec 21305 21031 21313
+ 21031 51
+ 21030 21315
+ 21297 51
+ 21047 21317
= 21318 21056
= 21317 1
+ 6622 21038
+ 12039 302
= 21322 21073
spec 21065 51 21066
spec 21323 6612 21324
+ 6622 21262
+ 12039 21265
= 21327 21058
refl 21326
law 21329
subst 21328 21262 21038 21263 21330
+ 21297 1
+ 12039 21090
= 21332 21333
+ 12083 5
+ 21335 1
= 21336 21061
all 21337
spec 23 6622 3744
spec 21338 6612 21339
spec 21334 51 21340
subst 21320 21326 21321 21331 21341
subst 21320 21321 21301 21325 21342
refl 21316
law 21344
subst 21319 21315 21301 21343 21345
+ 21298 1
+ 21047 21332
= 21347 21348
+ 21306 5
+ 21350 1
= 21351 21307
all 21352
spec 23 21030 3744
spec 21353 21031 21354
spec 21349 51 21355
subst 21300 21316 21302 21346 21356
subst 21300 21302 21033 21314 21357
s 21032
= 1 21299
+ 21032 0
s 21361
+ 21298 0
s 21363
= 21364 193
add0 21032
law 21366
refl 21362
law 21368
subst 21365 21361 21032 21367 21369
addS 21032 0
law 21371
subst 21300 21362 21359 21370 21372
refl 21296
law 21374
subst 21360 21296 21359 21373 21375
= 21026 193
= 21025 1
* 1 6612
+ 21379 5
+ 1 21380
* 17 21381
* 5 9388
+ 21383 17
+ 5 21384
* 112 21385
= 21386 1
* 17 21380
+ 70 21388
* 112 21384
+ 148 21390
= 21391 1
+ 6622 21388
+ 12039 21390
= 21394 21058
= 21390 1
* 17 21379
+ 21397 69
* 112 21383
+ 21399 419
= 21400 1
+ 21030 69
+ 21047 419
= 21403 21056
refl 21402
law 21405
subst 21404 69 6612 9435 21406
+ 1 419
= 21400 21408
= 21399 1
* 17 6612
* 1 21411
* 5 20421
= 21413 59
= 20421 1
* 6612 17
spec 9444 17 9445
* 69 17
= 20427 9410
refl 21418
law 21420
subst 21419 69 6612 9435 21421
= 1 20427
* 419 1
* 112 70
= 21424 21425
spec 19986 5 19987
spec 21426 17 21427
subst 21423 21418 21411 21428 21421
subst 21415 21418 21416 21422 21429
subst 21415 21416 21029 21417 21430
refl 21412
law 21432
subst 21414 21411 21029 21431 21433
* 6622 6612
spec 21133 6612 21134
* 70 6612
* 148 9388
= 21438 19753
refl 21437
law 21440
subst 21439 70 6622 21139 21441
= 1 21438
spec 6632 6612 21144
subst 21443 21437 21397 21444 21441
subst 21410 21437 21435 21442 21445
subst 21410 21435 21412 21436 21446
subst 21410 21412 21030 21434 21447
refl 21398
law 21449
subst 21409 21397 21030 21448 21450
subst 21401 21402 21045 21407 21451
+ 21383 1
* 112 21453
+ 21399 324
= 21454 21455
spec 19954 21379 19955
spec 21456 5 21457
subst 21396 21398 21045 21452 21458
refl 21393
law 21460
subst 21395 21388 21045 21459 21461
+ 1 21390
= 21391 21463
refl 21389
law 21465
subst 21464 70 6622 21139 21466
subst 21392 21393 21051 21462 21467
spec 19954 1 19955
spec 13209 21380 21469
subst 21387 21389 21051 21468 21470
subst 21387 21051 21032 21068 21471
= 21025 324
= 21024 1
+ 21380 1
+ 21384 5
= 21476 1
+ 21379 13
+ 21383 8
+ 5 21453
= 21479 21480
* 17 19774
+ 21482 8
+ 21482 1
+ 5 21484
= 21483 21485
all 21486
spec 34 21379 3744
spec 21487 1 21488
spec 21481 5 21489
+ 21379 8
+ 21383 18
= 21492 21453
refl 21491
law 21494
subst 21493 8 13 19364 21495
+ 21384 1
+ 21383 25
= 21497 21498
+ 21482 5
+ 21500 1
= 21501 21483
all 21502
spec 23 21379 3744
spec 21503 5 21504
spec 21499 1 21505
subst 21477 21491 21478 21496 21506
subst 21477 21478 21381 21490 21507
= 21024 13
= 21023 1
* 5 21039
* 17 21042
= 21512 1
+ 5 21379
spec 18546 21379 18547
* 5 6622
+ 9276 21516
* 17 12039
+ 19181 21518
= 21519 1
+ 5 21516
+ 17 21518
= 21522 25
= 21518 1
* 64 17
spec 6615 17 6617
* 69 112
= 21527 9410
refl 5956
law 21529
subst 21528 59 64 6625 21530
= 1 21527
spec 84 17 6635
subst 21532 5956 21516 21533 21530
subst 21524 5956 21525 21531 21534
subst 21524 21525 21379 21526 21535
refl 21521
law 21537
subst 21523 21516 21379 21536 21538
+ 1 21518
= 21519 21540
refl 21517
law 21542
subst 21541 9276 5 19199 21543
subst 21520 21521 21514 21539 21544
spec 19206 6622 19207
subst 21513 21517 21514 21545 21546
subst 21513 21514 21380 21515 21547
= 21023 70
refl 474
law 21550
subst 21549 473 21039 21255 21551
subst 21510 21511 21380 21548 21552
refl 475
law 21554
subst 21509 474 21380 21553 21555
subst 21474 21475 21381 21508 21556
refl 476
law 21558
subst 21473 475 21381 21557 21559
subst 21378 21382 21032 21472 21560
refl 477
law 21562
subst 21377 476 21032 21561 21563
subst 21027 21359 21296 21376 21564
subst 21027 21296 21033 21358 21565
subst 21027 21033 479 21295 21566
gen 21567
gen 21568
gen 21569
mp 483 21021 21570
intro 21571
* 15951 5
* 16561 1
s 21574
= 21573 21575
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
= 58 435
imp 21583 89
all 21584
spec 17316 193 3744
spec 306 1 3744
mp 306 21586 21587
imp 706 186
imp 5305 21589
spec 20687 17 20688
spec 21590 112 21591
+ 193 5
= 21593 17
spec 492 5 3744
+ 6 17
= 21596 1
+ 51 13
+ 168 5
= 1 21599
= 21599 1
+ 4357 5
= 21602 1
+ 51 18
= 21604 302
refl 4198
law 21606
subst 21605 8 13 19364 21607
+ 4357 1
+ 51 25
= 21609 21610
spec 4200 5 4201
spec 21611 1 21612
subst 21603 4198 21598 21608 21613
= 21599 13
= 168 1
+ 5 51
spec 18546 51 18547
+ 17 51
= 1 21619
= 21619 1
s 5688
s 9062
= 21623 193
refl 21622
law 21625
subst 21624 5688 5 9271 21626
addS 5 0
law 21628
subst 21621 21622 6 21627 21629
refl 21617
law 21631
subst 21620 21617 6 21630 21632
subst 21616 21617 4196 21618 21633
refl 7
law 21635
subst 21615 6 4196 21634 21636
subst 21601 4197 21598 21614 21637
subst 21600 7 21598 21638 21636
+ 302 5
spec 4200 1 4201
spec 4199 5 21641
= 21596 42
= 6 1
+ 1 51
spec 15 1 3744
spec 14 51 21646
= 1 21617
= 21617 1
s 5680
= 21622 193
refl 21650
law 21652
subst 21651 5680 1 5695 21653
addS 1 0
law 21655
subst 21649 21650 193 21654 21656
refl 21645
law 21658
subst 21648 21645 193 21657 21659
subst 21644 21645 302 21647 21660
refl 21593
law 21662
subst 21643 193 302 21661 21663
subst 21597 21640 21598 21642 21664
subst 21597 21598 7 21639 21665
subst 21597 7 17 3744 21666
mp 21594 21595 21667
intro 21668
mp 494 21592 21669
mp 1770 21670 3744
mp 2422 21588 21671
* 17462 5
s 20944
= 21673 21674
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
* 15951 1
* 15950 15950
* 15950 21683
s 21684
= 21682 21685
imp 21686 89
all 21687
= 302 15950
imp 21689 89
all 21690
imp 21691 89
spec 417 451 3744
spec 10206 435 10207
mp 10196 21694 10209
mp 17363 21695 3744
mp 21692 21693 21696
* 634 761
s 21698
* 21699 5
s 20929
= 21700 21701
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
* 632 17
* 632 17461
* 21709 21710
+ 21711 5
* 17462 21712
= 21713 21674
imp 21714 89
all 21715
imp 21716 89
* 369 15950
* 14128 21718
+ 21719 1
spec 21706 21720 3744
* 15951 21720
* 16561 21719
s 21723
= 21722 21724
spec 21715 21719 3744
= 21713 1
* 15951 21719
+ 21728 21682
* 17462 21711
+ 21730 21673
= 21731 1
+ 21728 21685
* 17461 17461
* 17461 21734
s 21735
+ 21730 21736
= 21737 1
* 584 21719
s 21739
+ 21728 21740
* 16499 21711
s 21742
+ 21730 21743
= 21744 1
+ 15951 584
* 21746 21719
s 21747
+ 17462 16499
* 21749 21711
s 21750
* 1 21711
s 21752
= 21751 21753
= 1 16590
= 16590 1
+ 369 168
* 21757 583
s 21758
+ 632 369
* 21760 590
s 21761
= 21762 1
+ 15950 584
s 21764
= 1 21749
+ 17462 1
+ 17461 1
s 21768
= 21767 21769
spec 11 15950 3744
spec 21770 584 21771
refl 21746
law 21773
subst 21766 21746 21765 21772 21774
= 21762 193
* 21760 1
+ 642 374
= 21777 21778
+ 634 5
* 21780 1
+ 10335 59
= 21781 21782
all 21783
spec 80 369 3744
spec 21784 168 21785
spec 21779 583 21786
refl 21759
law 21788
subst 21776 21758 21764 21787 21789
subst 21763 21765 21746 21775 21790
s 10006
= 16590 21792
s 1455
= 1 21760
addS 369 17
law 21796
refl 21757
law 21798
subst 21795 21757 21794 21797 21799
= 634 193
+ 632 112
= 1 21802
refl 1455
law 21804
subst 21803 1455 127 3744 21805
refl 632
law 21807
subst 21801 127 1455 21806 21808
subst 19334 21794 21757 21800 21809
refl 16561
law 21811
subst 21793 632 21757 21810 21812
subst 21756 21759 21746 21791 21813
subst 21755 16561 21746 21814 21812
refl 21748
law 21816
subst 21754 21746 16561 21815 21817
+ 21728 21739
s 21819
+ 21730 21742
s 21821
= 21822 193
= 1 21750
* 21749 1
* 17462 1
* 16499 1
+ 21826 21827
= 21825 21828
+ 21699 5
* 21830 1
* 21699 1
+ 21832 59
= 21831 21833
all 21834
spec 80 15951 3744
spec 21835 584 21836
spec 21829 21719 21837
refl 21747
law 21839
subst 21824 21747 21819 21838 21840
refl 21820
law 21842
subst 21823 21819 21747 21841 21843
addS 21728 21739
law 21845
subst 21745 21820 21748 21844 21846
subst 21745 21748 21724 21818 21847
+ 21730 193
= 21737 21849
= 1 21742
= 21742 1
* 168 14128
* 583 21718
* 21853 21854
* 590 21710
* 1 21856
= 21857 21735
* 369 21709
= 1 21859
= 21859 1
* 369 267
* 632 15715
= 21863 642
refl 21862
law 21865
subst 21864 267 583 3744 21866
+ 21383 12039
+ 6612 21868
+ 5 21869
= 1 21863
= 21863 1
+ 5 6612
* 19896 21873
* 4184 19757
= 21875 1
+ 21873 21868
+ 19757 1
+ 17 21090
= 21878 21879
spec 19087 6612 19088
spec 21880 21868 21881
* 51 21873
* 112 21873
+ 21883 21884
* 51 19757
* 127 19757
+ 21886 21887
= 21888 1
+ 21873 21884
+ 19757 21887
= 21891 21878
= 21887 1
+ 12039 21383
+ 1 12083
= 21062 21895
spec 15 12039 3744
spec 21896 21383 21897
* 112 6612
+ 148 21899
* 127 9388
+ 146 21901
= 21902 1
+ 12039 21899
+ 12083 21901
= 21905 21062
= 21901 1
* 5 419
* 17 4817
= 21909 70
refl 21908
law 21911
subst 21910 419 9388 20128 21912
* 12039 17
* 12083 1
* 17 4882
= 21915 21916
spec 6633 112 6634
spec 21917 17 21918
* 148 17
* 146 112
= 21921 9410
refl 21920
law 21923
subst 21922 148 12039 20458 21924
= 1 21921
* 146 1
* 127 70
= 21927 21928
spec 12532 5 12533
spec 21929 17 21930
subst 21926 21920 21899 21931 21924
subst 21907 21920 21914 21925 21932
subst 21907 21914 21908 21919 21933
subst 21907 21908 21383 21913 21934
refl 21904
law 21936
subst 21906 21899 21383 21935 21937
+ 1 21901
= 21902 21939
refl 21900
law 21941
subst 21940 148 12039 20458 21942
subst 21903 21904 21894 21938 21943
* 127 25
+ 146 4882
= 21945 21946
* 435 8
+ 6641 6343
= 21948 21949
all 21950
spec 74 112 3744
spec 21951 5 21952
spec 21947 6612 21953
subst 21893 21900 21894 21944 21954
subst 21893 21894 21868 21898 21955
refl 21890
law 21957
subst 21892 21884 21868 21956 21958
+ 1 21887
= 21888 21960
= 21886 1
* 51 6612
+ 233 21963
+ 11480 20501
= 21965 1
+ 5 21963
+ 17 20501
= 21968 25
spec 56 6612 3744
refl 21967
law 21971
subst 21969 21963 6612 21970 21972
+ 1 20501
= 21965 21974
refl 21964
law 21976
subst 21975 233 5 12852 21977
subst 21966 21967 21873 21973 21978
spec 20521 6612 20522
subst 21962 21964 21873 21979 21980
refl 21885
law 21982
subst 21961 21883 21873 21981 21983
subst 21889 21890 21877 21959 21984
spec 20616 21873 20617
subst 21876 21885 21877 21985 21986
subst 21876 21877 21870 21882 21987
* 19896 267
* 4184 15715
= 21990 20614
= 15715 1
* 4357 5
* 19896 17
= 21994 1
+ 233 69
+ 11480 419
= 21997 1
+ 5 69
+ 17 419
= 22000 25
refl 21999
law 22002
subst 22001 69 6612 9435 22003
= 21997 21408
refl 21996
law 22006
subst 22005 233 5 12852 22007
subst 21998 21999 21873 22004 22008
= 20595 20598
spec 11544 17 11545
spec 22010 5 22011
subst 21995 21996 21873 22009 22012
= 15715 6622
= 369 1
spec 16999 51 17000
= 1 20083
= 20083 1
= 20087 193
add0 17
law 22020
refl 21623
law 22022
subst 22019 9062 17 22021 22023
addS 17 0
law 22025
subst 22018 21623 168 22024 22026
refl 21619
law 22028
subst 22017 21619 168 22027 22029
subst 22015 21619 4357 22016 22030
refl 267
law 22032
subst 22014 168 4357 22031 22033
subst 21992 21993 21873 22013 22034
refl 21989
law 22036
subst 21991 267 21873 22035 22037
* 1 15715
= 21863 22039
subst 22040 369 19896 20100 21866
subst 21872 21989 21874 22038 22041
subst 21872 21874 21870 21988 22042
subst 21871 21862 21870 22043 21866
+ 5 12039
* 4357 22045
+ 17 12083
* 19896 22047
= 22048 1
+ 6612 21383
+ 22045 22050
+ 9388 21482
+ 22047 22052
= 22053 1
+ 12039 22050
+ 5 22055
+ 12083 22052
+ 17 22057
= 22058 25
= 22057 1
+ 6612 21894
+ 12083 21482
+ 9388 22062
= 22063 21090
refl 22061
law 22065
subst 22064 21894 21868 21898 22066
+ 12083 21090
+ 9388 21062
= 22068 22069
+ 12041 8
+ 12041 1
+ 5 22072
= 22071 22073
all 22074
spec 34 12039 3744
spec 22075 6612 22076
spec 22070 21383 22077
subst 22060 22061 21869 22067 22078
refl 22056
law 22080
subst 22059 22055 21869 22079 22081
+ 22047 1
+ 17 21062
= 22083 22084
spec 19087 12039 19088
spec 22085 22050 22086
subst 22054 22056 21870 22082 22087
* 51 22045
* 17 22045
+ 22089 22090
* 51 22047
* 112 22047
+ 22092 22093
= 22094 1
+ 22045 22090
+ 22047 22093
= 22097 22083
= 22093 1
+ 69 21518
* 112 12083
+ 419 22101
= 22102 1
+ 6612 21518
+ 9388 22101
= 22105 21090
= 22101 1
* 6612 112
spec 9444 112 9445
* 419 127
= 22110 6606
refl 21527
law 22112
subst 22111 69 6612 9435 22113
= 1 22110
spec 21426 112 21427
subst 22115 21527 21518 22116 22113
subst 22107 21527 22108 22114 22117
subst 22107 22108 21383 22109 22118
refl 22104
law 22120
subst 22106 21518 21383 22119 22121
+ 1 22101
= 22102 22123
refl 22100
law 22125
subst 22124 69 6612 9435 22126
subst 22103 22104 22050 22122 22127
* 112 25
+ 419 324
= 22129 22130
spec 19954 5 19955
spec 22131 12039 22132
subst 22099 22100 22050 22128 22133
refl 22096
law 22135
subst 22098 22090 22050 22134 22136
+ 1 22093
= 22094 22138
= 22092 1
+ 233 21187
* 51 12083
+ 11480 22142
= 22143 1
+ 5 21187
+ 17 22142
= 22146 25
spec 56 12039 3744
refl 22145
law 22149
subst 22147 21187 12039 22148 22150
+ 1 22142
= 22143 22152
refl 22141
law 22154
subst 22153 233 5 12852 22155
subst 22144 22145 22045 22151 22156
spec 20521 12039 20522
subst 22140 22141 22045 22157 22158
refl 22091
law 22160
subst 22139 22089 22045 22159 22161
subst 22095 22096 22051 22137 22162
spec 22010 22045 22011
subst 22049 22091 22051 22163 22164
subst 22049 22051 21870 22088 22165
* 4357 14128
* 19896 21709
= 22168 20595
= 21709 1
* 19896 5
* 4184 17
= 22172 1
+ 233 148
+ 11480 146
= 22175 1
+ 5 148
+ 17 146
= 22178 25
refl 22177
law 22180
subst 22179 148 12039 20458 22181
+ 1 146
= 22175 22183
refl 22174
law 22185
subst 22184 233 5 12852 22186
subst 22176 22177 22045 22182 22187
spec 20616 5 20617
subst 22173 22174 22045 22188 22189
= 21709 6622
refl 14128
law 22192
subst 22191 369 19896 20100 22193
subst 22170 22171 22045 22190 22194
refl 22167
law 22196
subst 22169 14128 22045 22195 22197
* 1 21709
= 21859 22199
refl 21853
law 22201
subst 22200 168 4357 22031 22202
subst 21861 22167 22046 22198 22203
subst 21861 22046 21870 22166 22204
subst 21861 21870 21862 22044 22205
subst 21861 21862 15950 21867 22206
subst 21860 21853 15950 22207 22202
* 17461 1
= 22209 21735
= 1 21856
= 21856 1
* 583 369
* 22213 15950
* 590 632
* 22215 17461
* 1 17461
= 22216 22217
spec 10020 369 10021
refl 22214
law 22220
subst 22218 22213 15950 22219 22221
= 1 22216
* 22215 1
* 590 642
= 22224 22225
spec 10050 369 10051
spec 22226 15950 22227
subst 22223 22214 21854 22228 22221
subst 22212 22214 21683 22222 22229
refl 21854
law 22231
subst 22211 21854 21683 22230 22232
refl 21684
law 22234
subst 22210 21683 21854 22233 22235
subst 21858 15950 21853 22208 22236
* 21709 1
* 16499 22238
* 21859 9373
= 22239 22240
* 16545 59
* 639 13065
= 22242 22243
all 22244
* 11455 59
* 1376 70
= 22246 22247
all 22248
all 22249
spec 425 168 3744
spec 22250 583 22251
spec 22245 14128 22252
spec 22241 21718 22253
subst 21852 21855 21684 22237 22254
refl 21739
law 22256
subst 21851 21739 21684 22255 22257
refl 21733
law 22259
subst 21850 21684 21739 22258 22260
subst 21738 21741 21724 21848 22261
+ 21730 1
= 21731 22263
refl 21729
law 22265
subst 22264 21682 21685 3744 22266
subst 21732 21733 21724 22262 22267
+ 21711 1
* 17462 22269
+ 21730 21826
= 22270 22271
* 21699 8
+ 21700 21832
= 22273 22274
all 22275
spec 74 15951 3744
spec 22276 21719 22277
spec 22272 1 22278
subst 21727 21729 21724 22268 22279
mp 21725 21726 22280
intro 22281
mp 21717 21721 22282
intro 22283
mp 21708 3744 22284
intro 22285
gen 22286
mp 21688 21697 22287
intro 22288
dne 22289
mp 21681 3744 22290
intro 22291
gen 22292
mp 21585 21672 22293
intro 22294
dne 22295
mp 21582 3744 22296
intro 22297
gen 22298
mp 449 3744 22299
intro 22300
dne 22301
intro 22302
intro 22303
intro 22304
intro 22305
gen 22306
gen 22307
gen 22308
gen 22309
mp 472 21572 22310
intro 22311
* 4817 69
= 22313 1
* 112 83
* 112 69
* 127 22316
= 22317 1
* 112 6614
* 146 148
= 1 22320
spec 21929 70 21930
refl 421
law 22323
subst 22321 421 22319 22322 22324
= 22317 4882
= 22316 1
* 17 148
= 1 22328
= 22328 1
= 22328 70
refl 6614
law 22332
subst 22331 70 6622 21139 22333
subst 22330 21516 21379 21536 22334
subst 22329 6614 21379 22335 22333
* 17 64
= 21899 1
* 1 69
= 21908 59
refl 22339
law 22341
subst 22340 69 6612 9435 22342
* 6622 5
spec 21133 5 21134
= 21920 6622
refl 5868
law 22347
subst 22346 70 6622 21139 22348
= 1 21920
spec 6632 5 21144
subst 22350 5868 22337 22351 22348
subst 22338 5868 22344 22349 22352
subst 22338 22344 22339 22345 22353
subst 22338 22339 21379 22343 22354
= 22316 324
refl 83
law 22357
subst 22356 59 64 6625 22358
subst 22327 22337 21379 22355 22359
subst 22327 21379 6614 22336 22360
refl 22315
law 22362
subst 22326 83 6614 22361 22363
subst 22318 22319 421 22325 22364
spec 20436 59 20437
subst 22314 22315 421 22365 22366
gen 22367
gen 22368
gen 22369
gen 22370
mp 426 22312 22371
intro 22372
spec 408 1 3744
mp 315 22374 3744
* 17 21028
s 22376
= 1403 22377
imp 22378 89
all 22379
imp 22380 89
s 59
* 6 22382
= 22383 412
spec 22379 22382 3744
s 64
* 193 22386
* 1 1
* 1 22388
s 22389
= 22387 22390
subst 4819 5 193 3744 4880
* 6 5
s 22393
* 16187 22394
= 22395 1
+ 22388 22389
+ 22388 22397
+ 22388 22398
+ 1 22399
+ 1 22400
+ 1 22401
+ 51 22402
+ 51 22403
* 193 193
* 193 22405
s 22406
* 6 6
* 6 22408
s 22409
= 1 22410
= 22410 1
+ 22403 51
+ 410 411
+ 410 22414
+ 410 22415
+ 5 22416
+ 5 22417
+ 5 22418
+ 51 22419
+ 22420 51
= 22421 1
+ 22402 51
+ 51 22423
+ 22419 51
+ 51 22425
= 22426 302
= 22425 1
+ 51 22401
+ 1 22429
spec 20551 22401 20553
+ 22401 51
+ 1 22432
+ 22418 51
+ 5 22434
= 22435 8
= 22434 1
+ 51 22400
+ 1 22438
spec 20551 22400 20553
+ 22400 51
+ 1 22441
+ 22417 51
+ 5 22443
= 22444 8
= 22443 1
+ 51 22399
+ 1 22447
spec 20551 22399 20553
+ 22399 51
+ 1 22450
+ 22416 51
+ 5 22452
= 22453 8
= 22452 1
+ 51 22398
+ 22388 22456
+ 410 302
+ 410 1
+ 51 22459
= 22458 22460
+ 21028 8
+ 21028 1
+ 5 22463
= 22462 22464
all 22465
spec 34 22388 3744
spec 22466 51 22467
spec 22461 22398 22468
+ 22398 51
+ 22388 22470
+ 22415 51
+ 410 22472
= 22473 22459
= 22472 1
+ 51 22397
+ 22388 22476
spec 22461 22397 22468
+ 22397 51
+ 22388 22479
+ 22414 51
+ 410 22481
= 22482 22459
= 22481 1
+ 51 22389
+ 22388 22485
spec 22461 22389 22468
+ 22389 51
+ 22388 22488
+ 411 51
+ 410 22490
= 22491 22459
+ 411 1
+ 1 411
= 22493 22494
spec 15 22389 3744
spec 22495 51 22496
refl 22489
law 22498
subst 22492 22488 22485 22497 22499
+ 22414 1
+ 410 22493
= 22501 22502
+ 21028 5
+ 22504 1
= 22505 22462
all 22506
spec 23 22388 3744
spec 22507 22389 22508
spec 22503 51 22509
subst 22484 22489 22486 22500 22510
subst 22484 22486 22476 22487 22511
refl 22480
law 22513
subst 22483 22479 22476 22512 22514
+ 22415 1
+ 410 22501
= 22516 22517
spec 22507 22397 22508
spec 22518 51 22519
subst 22475 22480 22477 22515 22520
subst 22475 22477 22456 22478 22521
refl 22471
law 22523
subst 22474 22470 22456 22522 22524
+ 22416 1
+ 410 22516
= 22526 22527
spec 22507 22398 22508
spec 22528 51 22529
subst 22455 22471 22457 22525 22530
subst 22455 22457 22447 22469 22531
refl 22451
law 22533
subst 22454 22450 22447 22532 22534
+ 22417 1
+ 5 22526
= 22536 22537
spec 22 22399 19128
spec 22538 51 22539
subst 22446 22451 22448 22535 22540
subst 22446 22448 22438 22449 22541
refl 22442
law 22543
subst 22445 22441 22438 22542 22544
+ 22418 1
+ 5 22536
= 22546 22547
spec 22 22400 19128
spec 22548 51 22549
subst 22437 22442 22439 22545 22550
subst 22437 22439 22429 22440 22551
refl 22433
law 22553
subst 22436 22432 22429 22552 22554
+ 22419 1
+ 5 22546
= 22556 22557
spec 22 22401 19128
spec 22558 51 22559
subst 22428 22433 22430 22555 22560
subst 22428 22430 22403 22431 22561
refl 22424
law 22563
subst 22427 22423 22403 22562 22564
+ 22420 1
+ 51 22556
= 22566 22567
spec 4200 22402 4201
spec 22568 51 22569
subst 22422 22424 22404 22565 22570
s 22403
= 1 22421
+ 22403 0
s 22574
+ 22420 0
s 22576
= 22577 193
add0 22403
law 22579
refl 22575
law 22581
subst 22578 22574 22403 22580 22582
addS 22403 0
law 22584
subst 22422 22575 22572 22583 22585
refl 22413
law 22587
subst 22573 22413 22572 22586 22588
= 22410 193
= 22409 1
+ 1 22388
+ 1 22592
+ 51 22593
* 302 22594
+ 5 410
+ 5 22596
+ 51 22597
* 4196 22598
= 22599 1
+ 1 22398
+ 22594 22601
+ 5 22415
+ 22598 22603
= 22604 1
+ 22593 22601
+ 51 22606
+ 22597 22603
+ 51 22608
= 22609 302
= 22608 1
+ 22592 22601
+ 1 22612
+ 22596 22603
+ 5 22614
= 22615 8
= 22614 1
+ 22388 22601
+ 1 22618
+ 410 22603
+ 5 22620
= 22621 8
+ 410 8
+ 5 22459
= 22623 22624
spec 22466 1 22467
spec 22625 22398 22626
refl 22619
law 22628
subst 22622 22618 22400 22627 22629
+ 22596 1
= 22631 22624
spec 22 22388 19128
spec 22632 22601 22633
subst 22617 22619 22401 22630 22634
refl 22613
law 22636
subst 22616 22612 22401 22635 22637
+ 22597 1
+ 5 22631
= 22639 22640
spec 22 22592 19128
spec 22641 22601 22642
subst 22611 22613 22402 22638 22643
refl 22607
law 22645
subst 22610 22606 22402 22644 22646
+ 22598 1
+ 51 22639
= 22648 22649
spec 4200 22593 4201
spec 22650 22601 22651
subst 22605 22607 22403 22647 22652
* 51 22594
* 1 22594
+ 22654 22655
* 51 22598
* 5 22598
+ 22657 22658
= 22659 1
+ 22594 22655
+ 22598 22658
= 22662 22648
= 22658 1
* 1 22593
+ 52 22665
* 5 22597
+ 9276 22667
= 22668 1
+ 1 22665
+ 5 22667
= 22671 8
= 22667 1
* 1 22592
+ 22388 22674
* 5 22596
+ 410 22676
= 22677 22459
* 5 8
+ 410 59
= 22679 22680
spec 73 1 19227
spec 22681 22388 22682
refl 22675
law 22684
subst 22678 22674 22397 22683 22685
spec 22681 22592 22682
subst 22673 22675 22398 22686 22687
refl 22670
law 22689
subst 22672 22665 22398 22688 22690
+ 1 22667
= 22668 22692
refl 22666
law 22694
subst 22693 52 1 9279 22695
subst 22669 22670 22601 22691 22696
spec 19241 22593 19242
subst 22664 22666 22601 22697 22698
refl 22661
law 22700
subst 22663 22655 22601 22699 22701
+ 1 22658
= 22659 22703
= 22657 1
* 51 22593
+ 21184 22706
* 51 22597
+ 21184 22708
= 22709 1
+ 51 22706
+ 51 22708
= 22712 302
= 22708 1
* 51 22592
+ 55 22715
* 51 22596
+ 233 22717
= 22718 1
+ 1 22715
+ 5 22717
= 22721 8
= 22717 1
* 51 22388
+ 55 22724
* 51 410
+ 233 22726
= 22727 1
+ 1 22724
+ 5 22726
= 22730 8
spec 56 22388 3744
refl 22729
law 22733
subst 22731 22724 22388 22732 22734
+ 1 22726
= 22727 22736
refl 22725
law 22738
subst 22737 55 1 13228 22739
subst 22728 22729 22592 22735 22740
spec 12694 1 12695
spec 12693 22388 22742
subst 22723 22725 22592 22741 22743
refl 22720
law 22745
subst 22722 22715 22592 22744 22746
+ 1 22717
= 22718 22748
refl 22716
law 22750
subst 22749 55 1 13228 22751
subst 22719 22720 22593 22747 22752
spec 12693 22592 22742
subst 22714 22716 22593 22753 22754
refl 22711
law 22756
subst 22713 22706 22593 22755 22757
+ 1 22708
= 22709 22759
refl 22707
law 22761
subst 22760 21184 51 21199 22762
subst 22710 22711 22594 22758 22763
spec 21206 22593 21207
subst 22705 22707 22594 22764 22765
refl 22656
law 22767
subst 22704 22654 22594 22766 22768
subst 22660 22661 22602 22702 22769
spec 11544 1 11545
spec 11543 22594 22771
subst 22600 22656 22602 22770 22772
subst 22600 22602 22403 22653 22773
* 302 22405
* 4196 22408
= 22776 11541
= 22408 1
* 302 302
* 4196 4196
= 22780 1
+ 302 22592
spec 4199 22592 21641
* 1 302
+ 21204 22784
* 51 4196
* 5 4196
+ 22786 22787
= 22788 1
+ 302 22784
+ 4196 22787
= 22791 4197
= 22787 1
+ 52 22388
+ 9276 410
+ 1 410
= 22795 22796
refl 22794
law 22798
subst 22797 52 1 9279 22799
spec 19241 1 19242
subst 22793 22794 22592 22800 22801
refl 22790
law 22803
subst 22792 22784 22592 22802 22804
+ 1 22787
= 22788 22806
= 22786 1
+ 21184 233
= 22809 1
+ 51 55
+ 51 233
= 22812 302
refl 22811
law 22814
subst 22813 55 1 13228 22815
+ 1 233
= 22809 22817
refl 21205
law 22819
subst 22818 21184 51 21199 22820
subst 22810 22811 302 22816 22821
spec 21206 1 21207
subst 22808 21205 302 22822 22823
refl 22785
law 22825
subst 22807 21204 302 22824 22826
subst 22789 22790 22782 22805 22827
spec 11543 302 22771
subst 22781 22785 22782 22828 22829
subst 22781 22782 22594 22783 22830
* 302 193
* 4196 6
= 22833 11541
refl 22832
law 22835
subst 22834 193 302 21661 22836
* 1 6
= 22408 22838
refl 22405
law 22840
subst 22839 193 302 21661 22841
subst 22778 22832 22779 22837 22842
subst 22778 22779 22594 22831 22843
refl 22775
law 22845
subst 22777 22405 22594 22844 22846
* 1 22408
= 22409 22848
refl 22406
law 22850
subst 22849 193 302 21661 22851
subst 22591 22775 22595 22847 22852
subst 22591 22595 22403 22774 22853
refl 22407
law 22855
subst 22590 22406 22403 22854 22856
subst 22412 22572 22413 22589 22857
subst 22412 22413 22404 22571 22858
subst 22411 22407 22404 22859 22856
+ 51 302
+ 51 22592
* 22861 22862
+ 51 4196
+ 51 22596
* 22864 22865
= 22866 1
+ 1 22601
+ 51 22868
+ 22862 22869
+ 5 22603
+ 51 22871
+ 22865 22872
= 22873 1
+ 22592 22869
+ 51 22875
+ 22596 22872
+ 51 22877
= 22878 302
= 22877 1
+ 22388 22869
+ 1 22881
+ 410 22872
+ 5 22883
= 22884 8
= 22883 1
+ 22388 22868
+ 51 22887
+ 410 22871
+ 51 22889
= 22890 302
= 22889 1
spec 22625 22601 22626
subst 22892 22619 22401 22630 22893
refl 22888
law 22895
subst 22891 22887 22401 22894 22896
spec 22461 22868 22468
subst 22886 22888 22429 22897 22898
refl 22882
law 22900
subst 22885 22881 22429 22899 22901
spec 22632 22869 22633
subst 22880 22882 22430 22902 22903
subst 22880 22430 22403 22431 22904
refl 22876
law 22906
subst 22879 22875 22403 22905 22907
+ 22865 1
+ 51 22631
= 22909 22910
spec 4200 22592 4201
spec 22911 22869 22912
subst 22874 22876 22404 22908 22913
* 51 22862
* 302 22862
+ 22915 22916
* 51 22865
* 4196 22865
+ 22918 22919
= 22920 1
+ 22862 22916
+ 22865 22919
= 22923 22909
= 22919 1
+ 1 22397
+ 22862 22926
+ 5 22414
+ 22865 22928
= 22929 1
+ 22592 22926
+ 51 22931
+ 22596 22928
+ 51 22933
= 22934 302
= 22933 1
+ 22388 22926
+ 1 22937
+ 410 22928
+ 5 22939
= 22940 8
spec 22625 22397 22626
refl 22938
law 22943
subst 22941 22937 22601 22942 22944
spec 22632 22926 22633
subst 22936 22938 22868 22945 22946
refl 22932
law 22948
subst 22935 22931 22868 22947 22949
spec 22911 22926 22912
subst 22930 22932 22869 22950 22951
* 1 22862
+ 22915 22953
* 5 22865
+ 22918 22955
= 22956 1
+ 22862 22953
+ 22865 22955
= 22959 22909
= 22955 1
+ 52 22674
+ 9276 22676
= 22963 1
+ 1 22674
+ 5 22676
= 22966 8
refl 22965
law 22968
subst 22967 22674 22397 22683 22969
+ 1 22676
= 22963 22971
refl 22962
law 22973
subst 22972 52 1 9279 22974
subst 22964 22965 22926 22970 22975
spec 19241 22592 19242
subst 22961 22962 22926 22976 22977
refl 22958
law 22979
subst 22960 22953 22926 22978 22980
+ 1 22955
= 22956 22982
= 22918 1
+ 21184 22715
+ 21184 22717
= 22986 1
+ 51 22715
+ 51 22717
= 22989 302
refl 22988
law 22991
subst 22990 22715 22592 22744 22992
= 22986 22748
refl 22985
law 22995
subst 22994 21184 51 21199 22996
subst 22987 22988 22862 22993 22997
spec 21206 22592 21207
subst 22984 22985 22862 22998 22999
refl 22954
law 23001
subst 22983 22915 22862 23000 23002
subst 22957 22958 22927 22981 23003
spec 11543 22862 22771
subst 22925 22954 22927 23004 23005
subst 22925 22927 22869 22952 23006
refl 22922
law 23008
subst 22924 22916 22869 23007 23009
+ 1 22919
= 22920 23011
refl 22917
law 23013
subst 23012 22915 22862 23000 23014
subst 22921 22922 22870 23010 23015
* 22864 1
+ 55 11541
= 23017 23018
spec 11544 302 11545
spec 23019 22862 23020
subst 22867 22917 22870 23016 23021
subst 22867 22870 22404 22914 23022
* 193 1
s 23024
* 22861 23025
* 22864 22394
= 23027 23017
= 22394 1
+ 22592 51
+ 22596 51
= 23031 1
+ 51 22388
+ 1 23033
spec 20551 22388 20553
+ 22388 51
+ 1 23036
+ 410 51
+ 5 23038
= 23039 8
= 22459 22796
spec 15 22388 3744
spec 23041 51 23042
refl 23037
law 23044
subst 23040 23036 23033 23043 23045
spec 22632 51 22633
subst 23032 23037 23034 23046 23047
subst 23032 23034 22862 23035 23048
s 22592
= 1 23031
+ 22592 0
s 23052
+ 22596 0
s 23054
= 23055 193
add0 22592
law 23057
refl 23053
law 23059
subst 23056 23052 22592 23058 23060
addS 22592 0
law 23062
subst 23032 23053 23050 23061 23063
refl 23030
law 23065
subst 23051 23030 23050 23064 23066
= 22394 193
= 22393 1
* 302 1
* 4196 5
= 23071 1
+ 55 22388
+ 233 410
= 23074 22796
refl 23073
law 23076
subst 23075 55 1 13228 23077
spec 11543 1 22771
subst 23072 23073 22592 23078 23079
= 22393 64
refl 23024
law 23082
subst 23081 193 302 21661 23083
subst 23069 23070 22592 23080 23084
refl 23025
law 23086
subst 23068 23024 22592 23085 23087
subst 23029 23050 23030 23067 23088
subst 23029 23030 22862 23049 23089
refl 23026
law 23091
subst 23028 23025 22862 23090 23092
* 1 22394
= 22395 23094
s 193
= 16187 1
+ 302 51
+ 4196 51
= 23099 1
+ 51 21645
+ 51 21617
= 23102 302
refl 23101
law 23104
subst 23103 21645 302 21647 23105
spec 4199 51 21641
subst 23100 23101 22861 23106 23107
s 302
= 1 23099
+ 302 0
s 23111
+ 4196 0
s 23113
= 23114 193
add0 302
law 23116
refl 23112
law 23118
subst 23115 23111 302 23117 23119
addS 302 0
law 23121
subst 23100 23112 23109 23120 23122
refl 23098
law 23124
subst 23110 23098 23109 23123 23125
= 16187 193
refl 23096
law 23128
subst 23127 193 302 21661 23129
subst 23097 23109 23098 23126 23130
subst 23097 23098 22861 23108 23131
* 23096 23025
refl 23133
law 23134
subst 23095 23096 22861 23132 23135
subst 22396 23026 22863 23093 23136
subst 22396 22863 22404 23023 23137
subst 22396 22404 22407 22860 23138
subst 22391 193 5 22392 23139
mp 22384 22385 23140
intro 23141
mp 22381 3744 23142
intro 23143
gen 23144
mp 196 22375 23145
intro 23146
dne 23147
intro 23148
gen 23149
mp 418 22373 23150
intro 23151
spec 9304 1 9305
mp 315 23153 3744
mp 7050 23154 7090
intro 23155
mp 192 7102 23156
intro 23157
gen 23158
mp 409 23152 23159
intro 23160
imp 396 89
all 23162
= 17844 17
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
imp 687 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
* 193 5
spec 386 23174 3744
spec 23173 17 23175
imp 695 89
all 23177
imp 23178 89
spec 23177 1 3744
imp 17851 695
* 452 1
+ 23182 5
= 23183 583
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 15680 23188
imp 23189 89
imp 23190 15689
all 23191
= 389 590
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
imp 257 23197
imp 23198 89
= 590 259
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 257 23204
imp 23205 89
imp 23199 23206
all 23207
all 23208
spec 400 112 3744
spec 23209 17 23210
spec 23192 5 23211
spec 23181 1 23212
mp 396 23213 3744
mp 266 23180 23214
intro 23215
mp 23179 3744 23216
intro 23217
gen 23218
mp 23163 23176 23219
intro 23220
dne 23221
gen 23222
gen 23223
gen 23224
mp 407 23161 23225
intro 23226
mp 395 3744 17990
intro 23228
dne 23229
mp 257 3744 23230
mp 393 3744 3744
intro 23232
intro 23233
mp 395 3744 23234
intro 23235
dne 23236
spec 535 1 3744
= 1 18003
subst 23239 389 127 3744 18011
subst 4816 389 259 18012 23240
mp 260 23238 23241
intro 23242
mp 537 3744 23243
intro 23244
gen 23245
mp 392 23237 23246
intro 23247
dne 23248
mp 263 23231 23249
intro 23250
intro 23251
gen 23252
gen 23253
gen 23254
gen 23255
mp 401 23227 23256
intro 23257
= 375 168
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
imp 373 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 385 23268
all 23269
= 7 168
imp 23271 89
all 23272
imp 23273 89
+ 1403 5
= 23275 0
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23274 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
ind 385
+ 58 0
= 23287 0
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
imp 306 23292
imp 23293 89
spec 23283 0 3744
mp 306 3744 21587
* 193 0
+ 23297 0
= 23298 0
spec 23289 0 3744
* 6 0
+ 23301 0
= 23302 1
mul0 193
law 23304
add0 23297
law 23306
subst 23303 23297 0 23305 23307
mp 23299 23300 23308
intro 23309
mp 23291 23296 23310
intro 23311
mp 23294 23295 23312
intro 23313
mp 23285 23286 23314
+ 642 5
= 23316 369
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
imp 8877 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
mp 379 3744 3744
intro 23327
intro 23328
mp 381 3744 23329
intro 23330
dne 23331
+ 10335 5
= 23333 632
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
imp 20792 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
= 6 369
imp 23344 89
= 7914 632
imp 23346 89
all 23347
imp 23348 89
+ 642 168
= 23350 369
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23349 23355
imp 23356 89
spec 23341 6 3744
imp 21616 89
imp 23359 7984
imp 14712 23360
spec 210 6 3744
spec 23361 369 23362
mp 17197 23363 3744
mp 23345 23364 3744
mp 23349 3744 23365
+ 374 6
= 23367 168
spec 23352 1 3744
+ 639 168
= 23370 1
s 375
s 18033
= 23373 193
refl 23372
law 23375
subst 23374 375 17 3744 23376
addS 374 5
law 23378
subst 23371 23372 168 23377 23379
mp 23368 23369 23380
intro 23381
mp 23354 23366 23382
intro 23383
mp 23357 23358 23384
intro 23385
mp 23343 3744 23386
intro 23387
+ 642 0
= 23389 369
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
imp 10200 23394
imp 23395 89
spec 23341 0 3744
spec 306 112 3744
mp 10200 3744 23398
* 369 193
+ 23400 0
= 23401 168
spec 23391 193 3744
+ 18436 0
= 23404 1
+ 374 369
= 18281 1
+ 64 1
+ 64 168
= 23408 23409
= 1 632
= 1 168
refl 6
law 23413
subst 23412 6 369 3744 23414
refl 369
law 23416
subst 23411 369 6 23415 23417
+ 58 6
refl 23419
law 23420
subst 23410 6 369 23418 23421
subst 23407 23367 168 23380 23422
mulS 369 1
law 23424
add0 23400
law 23426
subst 23405 23400 23406 23425 23427
subst 23405 23406 168 23423 23428
mp 23402 23403 23429
intro 23430
mp 23393 23399 23431
intro 23432
mp 23396 23397 23433
intro 23434
mp 23343 3744 23435
intro 23436
mp 23345 23388 23437
intro 23438
dne 23439
mp 23343 3744 23440
intro 23441
gen 23442
mp 378 23332 23443
intro 23444
dne 23445
intro 23446
mp 381 3744 18172
intro 23448
dne 23449
mp 373 23447 23450
mp 23326 3744 23451
intro 23452
gen 23453
mp 384 3744 23454
intro 23455
dne 23456
intro 23457
gen 23458
mp 23270 23315 23459
gen 23460
mp 387 23258 23461
intro 23462
imp 7989 354
imp 315 23464
all 23465
imp 23466 358
imp 23467 89
imp 23468 89
imp 315 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 366 23474
all 23475
imp 7024 354
imp 315 23477
all 23478
imp 23479 200
imp 23480 89
imp 23481 89
imp 315 23482
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
ind 366
= 59 168
imp 23489 89
all 23490
imp 23491 89
imp 7024 23492
imp 315 23493
all 23494
imp 102 89
imp 23495 23496
imp 23497 89
imp 23498 89
imp 306 23499
imp 23500 89
spec 23485 193 3744
= 302 0
imp 23503 89
all 23504
imp 23505 89
spec 181 0 3744
imp 108 315
imp 311 23508
all 23509
spec 125 51 3744
spec 23510 1 23511
spec 23509 0 23512
mp 315 23513 3744
mp 7024 23514 3744
mp 23506 23507 23515
intro 23516
dne 23517
intro 23518
intro 23519
gen 23520
mp 23495 3744 23521
mp 102 23522 17826
intro 23523
mp 23498 23296 23524
intro 23525
mp 23501 23502 23526
intro 23527
mp 23487 23488 23528
= 8 632
imp 23530 89
all 23531
imp 23532 89
imp 23533 354
imp 315 23534
all 23535
imp 706 89
imp 23536 23537
imp 23538 89
imp 23539 89
imp 315 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
* 5 168
= 302 23546
imp 23547 89
all 23548
imp 23549 89
* 17 369
= 59 23551
imp 23552 89
all 23553
imp 23554 89
imp 7989 23555
imp 315 23556
all 23557
= 113 23546
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
imp 23558 23563
imp 23564 89
imp 23565 89
imp 23550 23566
imp 23567 89
spec 23543 22838 3744
= 302 168
imp 23570 89
all 23571
imp 23572 89
spec 322 1 3744
spec 321 6 23574
mp 315 23575 3744
spec 306 5 3744
mp 23573 23576 23577
mp 23550 3744 23578
imp 23412 89
= 70 112
imp 23581 89
all 23582
imp 23583 89
= 70 148
imp 23585 89
all 23586
imp 23587 89
imp 23584 23588
spec 335 1 3744
spec 334 5 23590
spec 23589 168 23591
imp 434 487
imp 315 23593
spec 23594 1 3744
mp 315 23595 3744
spec 337 17 20910
spec 209 168 18524
mp 7989 23598 3744
mp 23580 23599 3744
mp 373 23597 23600
mp 350 23596 23601
mp 354 23592 23602
mp 23555 3744 23603
intro 23604
= 64 23546
spec 23553 5 3744
= 6622 23551
subst 4884 1 168 3744 4995
* 1 369
= 374 23610
spec 66 168 3744
spec 23611 5 23612
subst 23608 168 1 23609 23613
mp 23606 23607 23614
intro 23615
mp 23555 3744 23616
intro 23617
mp 23580 23605 23618
intro 23619
dne 23620
intro 23621
intro 23622
gen 23623
mp 23558 3744 23624
= 8 23546
imp 23626 89
all 23627
imp 23628 89
spec 16992 1 16993
spec 18671 22838 23630
mp 121 23631 3744
spec 345 1 3744
spec 344 6 23633
mp 23573 23634 23577
mp 23629 23632 23635
mp 23562 23625 23636
intro 23637
mp 23565 23579 23638
intro 23639
mp 23568 23569 23640
intro 23641
intro 23642
mp 121 3744 3744
intro 23644
intro 23645
mp 359 3744 23646
intro 23647
dne 23648
mp 121 23643 23649
intro 23650
mp 357 3744 3744
intro 23652
intro 23653
mp 359 3744 23654
intro 23655
dne 23656
mp 357 23651 23657
intro 23658
mp 360 3744 3744
intro 23660
intro 23661
mp 362 3744 23662
intro 23663
dne 23664
mp 360 23659 23665
intro 23666
mp 362 3744 17162
intro 23668
dne 23669
mp 315 23667 23670
intro 23671
mp 363 23672 3744
mp 23545 3744 23673
intro 23674
gen 23675
mp 365 3744 23676
intro 23677
dne 23678
intro 23679
gen 23680
mp 23476 23529 23681
gen 23682
mp 368 23463 23683
intro 23684
+ 19181 1
= 23686 69
imp 23687 89
all 23688
imp 23689 89
= 25 19181
imp 23691 89
all 23692
imp 23693 89
= 113 19941
imp 23695 89
all 23696
imp 23697 89
+ 19941 1
= 23699 5
imp 23700 89
all 23701
imp 23702 89
imp 23703 121
imp 23698 23704
spec 18672 9276 18673
spec 23705 59 23706
= 5 9276
spec 18527 9276 18528
= 1 19181
refl 9276
law 23711
subst 23710 9276 5 19199 23712
mp 23708 23709 23713
mp 23694 23707 23714
= 23699 148
imp 23716 89
all 23717
imp 23718 89
imp 315 23719
imp 8640 23720
= 147 3249
imp 23722 89
all 23723
imp 23724 89
imp 108 23725
imp 8696 23726
all 23727
+ 6664 1
= 23729 148
imp 23730 89
all 23731
imp 23732 89
imp 108 23733
imp 2730 23734
all 23735
all 23736
spec 157 5 3744
spec 23737 5 23738
spec 23728 51 23739
spec 23721 1 23740
mp 9033 23741 17191
mp 315 23742 3744
mp 23690 23715 23743
intro 23744
gen 23745
gen 23746
mp 346 23685 23747
intro 23748
+ 21619 1
= 23750 21617
imp 23751 89
all 23752
imp 23753 89
= 11616 18
imp 23755 89
all 23756
imp 23757 89
imp 23758 5310
all 23759
spec 166 5 3744
spec 23760 1 23761
spec 164 51 23762
= 169 21617
imp 23764 89
all 23765
imp 23766 89
= 23750 168
imp 23768 89
all 23769
imp 23770 89
+ 20083 1
= 23772 369
imp 23773 89
all 23774
imp 23775 89
= 23772 5
imp 23777 89
all 23778
imp 23779 89
imp 14712 23780
imp 23776 23781
+ 3798 1
= 23783 17
imp 23784 89
all 23785
imp 23786 89
= 23783 5
imp 23788 89
all 23789
imp 23790 89
imp 108 23791
imp 23787 23792
all 23793
spec 125 21617 3744
spec 23794 6 23795
spec 23782 21645 23796
= 21617 6
imp 21621 23780
spec 110 21617 3744
spec 23799 6 23800
subst 23412 6 4196 21634 23414
subst 21621 4196 6 23802 21618
mp 23798 23801 23803
mp 23771 23797 23804
= 7 21617
imp 23806 89
all 23807
imp 23808 89
= 736 168
imp 23810 89
all 23811
imp 23812 89
imp 186 14712
imp 23813 23814
spec 14717 193 14718
spec 23815 21645 23816
mp 173 23817 3744
= 193 21645
imp 21644 186
spec 110 193 3744
spec 23820 21645 23821
subst 21648 21645 302 21647 21659
subst 21644 302 21645 23823 21661
mp 23819 23822 23824
mp 23809 23818 23825
mp 23767 23805 23826
mp 23754 23763 23827
intro 23828
gen 23829
gen 23830
mp 339 23749 23831
intro 23832
= 4882 419
imp 23834 89
all 23835
imp 23836 89
* 112 64
= 23838 69
spec 23835 64 3744
* 127 6612
= 23841 1
* 324 5
* 3249 17
= 23844 6622
refl 23843
law 23846
subst 23845 324 17 3744 23847
= 1 23844
spec 12532 1 12533
spec 19985 5 23850
subst 23849 23843 23838 23851 23847
subst 23842 23843 69 23848 23852
mp 23839 23840 23853
intro 23854
mp 23837 3744 23855
intro 23856
gen 23857
mp 327 3744 23858
intro 23859
dne 23860
intro 23861
gen 23862
gen 23863
gen 23864
mp 336 23833 23865
intro 23866
+ 21184 1
= 23868 69
imp 23869 89
all 23870
imp 23871 89
= 302 21184
imp 23873 89
all 23874
imp 23875 89
= 23868 5
imp 23877 89
all 23878
imp 23879 89
imp 23880 315
imp 23876 23881
spec 23510 21184 23511
spec 23882 59 23883
= 51 21184
= 51 1
imp 23886 315
spec 110 51 3744
spec 23887 21184 23888
= 1 21184
refl 21184
law 23891
subst 23890 21184 51 21199 23892
mp 23885 23889 23893
mp 23876 23884 23894
= 23868 148
imp 23896 89
all 23897
imp 23898 89
imp 315 23899
imp 564 23900
= 18729 3249
imp 23902 89
all 23903
imp 23904 89
imp 108 23905
imp 430 23906
all 23907
spec 18744 5 18745
spec 23908 51 23909
spec 23901 1 23910
mp 311 23911 3744
mp 315 23912 3744
mp 23872 23895 23913
intro 23914
intro 23915
gen 23916
gen 23917
mp 323 23867 23918
intro 23919
imp 97 306
spec 175 0 3744
spec 23921 1 23922
mp 97 23923 7056
gen 23924
mp 307 23920 23925
intro 23926
= 51 240
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 238 23932
imp 23933 89
= 51 259
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 257 23939
imp 23940 89
= 51 278
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
imp 276 23946
imp 23947 89
imp 23941 23948
imp 251 23949
all 23950
all 23951
imp 23934 89
imp 23952 23953
imp 23954 89
imp 23955 89
imp 23934 23956
imp 23957 89
imp 23958 89
all 23959
imp 23960 89
spec 299 51 3744
s 21184
= 232 23963
imp 23964 89
all 23965
imp 23966 89
* 1 23963
+ 23968 51
= 51 23969
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
imp 23967 23974
imp 23975 89
* 168 51
s 23977
= 7 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 5
= 51 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
* 270 51
s 23992
= 269 23993
imp 23994 89
all 23995
imp 23996 89
* 1 23993
+ 23998 267
= 51 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23997 24004
imp 24005 89
imp 23991 24006
imp 251 24007
all 24008
all 24009
imp 23976 89
imp 24010 24011
imp 24012 89
imp 24013 89
imp 23976 24014
imp 24015 89
spec 23959 51 3744
+ 231 0
= 24018 23963
spec 23965 0 3744
= 24018 1
+ 51 51
= 1 23963
= 23963 1
= 1 24022
= 24022 1
+ 51 0
s 24027
= 24028 193
refl 24028
law 24030
subst 24029 24027 51 8885 24031
addS 51 0
law 24033
subst 24026 24028 231 24032 24034
refl 24022
law 24036
subst 24025 24022 231 24035 24037
= 23963 193
refl 23963
law 24040
subst 24039 21184 51 21199 24041
subst 24024 231 24022 24038 24042
subst 24023 23963 24022 24043 24041
+ 24022 0
add0 24022
law 24046
= 24018 5680
refl 24018
law 24049
subst 24048 231 24022 24038 24050
subst 24021 24045 24022 24047 24051
subst 24021 24022 23963 24044 24052
mp 24019 24020 24053
intro 24054
mp 23967 3744 24055
* 0 23963
+ 24057 51
= 51 24058
spec 23971 0 3744
= 1 24058
= 24058 1
+ 0 51
spec 3 51 3744
= 24058 21645
= 24057 1
* 0 24022
spec 49 24022 3744
= 24057 48
refl 24057
law 24070
subst 24069 23963 24022 24043 24071
subst 24066 24067 0 24068 24072
refl 24058
law 24074
subst 24065 24057 0 24073 24075
subst 24062 24063 51 24064 24076
subst 24061 24058 51 24077 24075
mp 24059 24060 24078
intro 24079
mp 23973 24056 24080
intro 24081
mp 23976 3744 24082
mp 24010 3744 17240
mp 23976 24084 24082
intro 24085
mp 24013 24083 24086
intro 24087
mp 24016 24017 24088
intro 24089
mp 23961 23962 24090
intro 24091
mp 301 23927 24092
intro 24093
imp 117 89
= 221 220
* 112 193
= 220 24097
imp 24098 8030
imp 1770 24099
= 24097 221
imp 24101 5432
imp 5310 24102
all 24103
spec 226 5 3744
spec 24104 17 24105
spec 24100 1 24106
imp 23537 434
spec 206 17 3744
spec 24108 5 24109
mp 24095 24110 3744
mp 446 24107 24111
* 112 6
= 1 24113
refl 220
law 24115
subst 24114 220 221 3744 24116
mp 24096 24112 24117
subst 4819 5 17 24118 4880
mp 37 3744 24119
intro 24120
= 24097 220
imp 24122 8028
imp 132 24123
* 127 193
= 24125 221
= 127 5
imp 24126 24127
imp 5062 24128
all 24129
spec 226 17 3744
spec 24130 5 24131
spec 24124 1 24132
mp 117 24133 3744
mp 222 24134 3744
mp 37 3744 24135
intro 24136
mp 24095 24121 24137
intro 24138
dne 24139
intro 24140
gen 24141
gen 24142
gen 24143
mp 230 24094 24144
intro 24145
= 22838 0
= 127 128
= 1 9103
refl 9070
law 24150
subst 24149 9070 112 20090 24151
subst 24148 0 1 7090 24152
subst 9381 113 17 3744 24153
intro 24154
= 23408 0
= 12788 0
imp 24157 191
spec 218 64 3744
spec 24158 1 24159
+ 6612 5
= 24161 1
= 1 23546
mulS 1 5
law 24164
refl 22838
law 24166
subst 24163 22838 23408 24165 24167
subst 24162 22838 0 3744 24168
mp 24156 24160 24169
mp 191 24155 24170
intro 24171
+ 24113 22838
+ 24113 0
= 24173 24174
+ 1 23546
= 24176 5680
= 23546 0
imp 24177 24178
+ 1 23551
= 24180 13
= 23551 5
imp 24181 24182
all 24183
spec 46 22838 3744
spec 24184 0 24185
spec 24179 24113 24186
* 127 168
+ 24188 23546
= 24189 1
* 113 6
* 11615 168
= 24192 1
* 17 6
* 112 168
= 24195 1
+ 24188 0
= 1 24197
add0 24113
law 24199
refl 24174
law 24201
subst 24198 24174 24113 24200 24202
= 1 24188
refl 24113
law 24205
subst 24204 24113 24194 3744 24206
subst 24196 24113 24174 24203 24207
* 1 168
= 24192 24209
refl 24191
law 24211
subst 24210 113 17 3744 24212
subst 24193 24194 24174 24208 24213
+ 12039 112
+ 64 24215
+ 1 24216
= 1 24192
* 5430 4196
+ 5 127
* 24220 4357
= 24221 1
+ 1 64
+ 24223 24215
+ 21873 1
+ 5 12788
= 24225 24226
spec 22 64 19128
spec 24227 24215 24228
* 1 4196
* 112 4196
+ 24230 24231
* 5 4357
* 127 4357
+ 24233 24234
= 24235 1
+ 24223 24231
+ 21873 24234
= 24238 24225
= 24234 1
+ 112 12039
spec 19551 12039 19552
+ 19941 148
* 127 51
+ 24244 146
= 24245 1
+ 112 148
+ 127 146
= 24248 128
refl 24247
law 24250
subst 24249 148 12039 20458 24251
= 24245 22183
spec 53 112 3744
refl 24243
law 24255
subst 24253 19941 112 24254 24256
subst 24246 24247 24241 24252 24257
* 127 302
+ 24244 4882
= 24259 24260
spec 21951 51 21952
spec 24261 5 24262
subst 24240 24243 24241 24258 24263
subst 24240 24241 24215 24242 24264
refl 24237
law 24266
subst 24239 24231 24215 24265 24267
+ 1 24234
= 24235 24269
= 24233 1
+ 52 64
+ 9276 6612
+ 1 6612
= 24273 24274
refl 24272
law 24276
subst 24275 52 1 9279 24277
spec 19241 5 19242
subst 24271 24272 24223 24278 24279
refl 24232
law 24281
subst 24270 24230 24223 24280 24282
subst 24236 24237 24224 24268 24283
* 24220 1
+ 59 4882
= 24285 24286
spec 79 112 19252
spec 24287 4196 24288
subst 24222 24232 24224 24284 24289
subst 24222 24224 24217 24229 24290
* 5430 6
* 24220 168
= 24293 24285
refl 24292
law 24295
subst 24294 6 4196 21634 24296
spec 19551 1 19552
subst 24210 113 5430 24298 24212
subst 24193 24292 24219 24297 24299
subst 24193 24219 24217 24291 24300
subst 24218 24191 24217 24301 24212
+ 24215 24223
+ 12083 127
+ 24304 21873
= 24305 1
+ 64 112
+ 1 24307
+ 12039 24308
+ 6612 127
+ 5 24310
+ 12083 24311
= 24312 1
+ 12039 24307
+ 1 24314
+ 12083 24310
+ 5 24316
= 24317 8
+ 12083 12788
+ 6612 21062
= 24319 24320
spec 22075 64 22076
spec 24321 112 24322
refl 24315
law 24324
subst 24318 24314 24216 24323 24325
spec 22075 1 22076
spec 21064 24307 24327
subst 24313 24315 24217 24326 24328
+ 112 24223
+ 12039 24330
+ 127 21873
+ 12083 24332
= 24333 21062
= 24332 1
+ 112 64
+ 1 24336
+ 127 6612
+ 5 24338
= 24339 8
spec 19551 64 19552
refl 24337
law 24342
subst 24340 24336 24307 24341 24343
spec 19572 64 19573
subst 24335 24337 24308 24344 24345
refl 24331
law 24347
subst 24334 24330 24308 24346 24348
+ 24304 1
+ 12083 128
= 24350 24351
+ 12041 5
+ 24353 1
= 24354 22071
all 24355
spec 23 12039 3744
spec 24356 112 24357
spec 24352 24223 24358
subst 24306 24331 24309 24349 24359
subst 24306 24309 24217 24329 24360
+ 24215 22838
+ 24304 23546
= 24363 24350
= 23546 1
= 23546 59
subst 24366 6 4196 21634 24167
subst 24365 24230 24223 24280 24367
refl 24362
law 24369
subst 24364 22838 24223 24368 24370
= 24189 24176
= 24188 1
= 24188 4882
subst 24374 6 4196 21634 24206
subst 24373 24231 24215 24265 24375
refl 24173
law 24377
subst 24372 24113 24215 24376 24378
subst 24190 24362 24303 24371 24379
subst 24190 24303 24217 24361 24380
subst 24190 24217 24191 24302 24381
subst 24190 24191 24174 24214 24382
mp 24175 24187 24383
mp 24147 24172 24384
mp 8028 3744 24385
intro 24386
gen 24387
mp 116 3744 24388
intro 24389
dne 24390
intro 24391
intro 24392
gen 24393
gen 24394
gen 24395
mp 227 24146 24396
intro 24397
+ 5 193
= 24399 0
= 193 0
imp 24400 24401
imp 217 24402
all 24403
= 5680 0
imp 24405 890
ind 217
mp 24406 24407 5701
= 9 0
nz 8
law 24410
s 18
= 24412 1
+ 17 6
= 1 24414
addS 5 1
law 24416
refl 24399
law 24418
subst 24415 24399 9 24417 24419
subst 24413 24399 0 3744 24420
mp 24409 24411 24421
intro 24422
dne 24423
intro 24424
intro 24425
gen 24426
mp 24404 24408 24427
gen 24428
mp 219 24398 24429
intro 24430
spec 16168 1 16169
mp 108 24432 3744
mp 187 24433 3744
mp 186 15548 24434
mp 204 24435 3744
mp 9028 15544 24436
intro 24437
dne 24438
intro 24439
intro 24440
gen 24441
gen 24442
mp 215 24431 24443
intro 24444
spec 1763 1 3744
= 8130 1
= 1 133
refl 135
law 24449
subst 24448 135 17 3744 24450
subst 8051 17 135 24451 8053
= 8130 128
+ 51 5430
+ 112 193
+ 127 6
= 1 24456
= 24456 1
+ 112 302
+ 127 4196
= 24460 1
+ 51 113
+ 51 11615
= 24463 302
refl 24462
law 24465
subst 24464 113 5430 24298 24466
+ 127 302
+ 51 128
= 24468 24469
spec 19563 51 19564
spec 24470 1 24471
subst 24461 24462 24454 24467 24472
= 24456 128
refl 24455
law 24475
subst 24474 193 302 21661 24476
subst 24458 24459 24454 24473 24477
subst 24457 24455 24454 24478 24476
+ 19896 1
+ 4184 5
= 24481 1
+ 4184 1
= 24483 24469
spec 4200 112 4201
spec 24484 1 24485
subst 24482 24462 24454 24467 24486
= 8130 13
refl 736
law 24489
subst 24488 369 19896 20100 24490
subst 24447 24480 24454 24487 24491
subst 24447 24454 24455 24479 24492
subst 24453 193 5 22392 24493
subst 24447 135 17 24452 24494
mp 1728 24446 24495
intro 24496
mp 1765 3744 24497
intro 24498
gen 24499
mp 196 7103 24500
intro 24501
dne 24502
mp 1731 3744 24503
intro 24504
= 112 113
= 1 9070
refl 9062
law 24508
subst 24507 9062 17 22021 24509
subst 24506 0 1 7090 24510
subst 5110 25 5 3744 24511
mp 37 3744 24512
intro 24513
dne 24514
mp 1731 3744 24515
intro 24516
mp 192 24505 24517
intro 24518
dne 24519
mp 1731 3744 24520
intro 24521
gen 24522
mp 107 3744 24523
intro 24524
dne 24525
intro 24526
intro 24527
gen 24528
gen 24529
mp 211 24445 24530
intro 24531
imp 1314 7923
all 24533
imp 206 24534
all 24535
imp 97 89
imp 24537 7024
all 24538
ind 206
mp 97 3744 7056
intro 24541
dne 24542
intro 24543
gen 24544
mp 24539 24540 24545
spec 175 1 3744
spec 174 17 24547
spec 24108 1 3744
= 633 6
imp 24550 89
all 24551
imp 24552 89
imp 706 24553
spec 175 17 3744
spec 24554 1 24555
mp 121 24556 3744
subst 8036 193 5 22392 24557
mp 1731 3744 24558
intro 24559
mp 358 24549 24560
mp 350 24548 24561
subst 23533 193 5 22392 24562
mp 6912 3744 24563
intro 24564
gen 24565
mp 196 7103 24566
intro 24567
dne 24568
mp 7923 3744 24569
intro 24570
spec 97 6 3744
subst 7989 0 1 7090 24572
mp 7923 3744 24573
intro 24574
mp 192 24571 24575
intro 24576
dne 24577
intro 24578
gen 24579
intro 24580
gen 24581
mp 24536 24546 24582
mp 207 24532 24583
intro 24584
imp 24401 89
= 6 193
imp 24587 89
all 24588
imp 24589 89
imp 24586 24590
imp 198 24591
all 24592
imp 890 89
= 0 193
imp 24595 89
all 24596
imp 24597 89
imp 24594 24598
ind 198
mp 890 3744 5700
intro 24601
dne 24602
intro 24603
mp 24599 24600 24604
= 193 193
spec 24588 1 3744
refl 193
law 24608
mp 24606 24607 24609
intro 24610
intro 24611
intro 24612
gen 24613
mp 24593 24605 24614
mp 199 24585 24615
intro 24616
spec 110 1 3744
spec 109 5 24618
subst 4819 5 1 3744 4880
mp 4884 24619 24620
mp 204 15549 24621
mp 9028 15544 24622
intro 24623
intro 24624
gen 24625
gen 24626
mp 190 24617 24627
intro 24628
nz 1
law 24630
= 24399 5688
+ 1 6
= 24633 5680
= 6 0
imp 24634 24635
+ 1 168
= 24637 13
= 168 5
imp 24638 24639
all 24640
spec 46 193 3744
spec 24641 0 24642
spec 24636 5 24643
= 24414 1
= 1 9062
refl 5688
law 24647
subst 24646 5688 5 9271 24648
subst 21601 5 5688 24649 3744
+ 17 4196
= 24651 1
+ 17 302
= 24653 21610
spec 19406 51 19407
spec 24654 1 24655
subst 24652 4198 21598 21608 24656
= 24414 25
subst 24658 193 302 21661 24419
subst 24645 20550 21598 24657 24659
subst 24645 21598 7 21639 24660
subst 24645 7 5688 24650 24661
mp 24632 24644 24662
mp 24401 24631 24663
mp 89 3744 24664
intro 24665
gen 24666
mp 179 3744 24667
intro 24668
dne 24669
intro 24670
gen 24671
mp 182 24629 24672
intro 24673
spec 23811 1 3744
+ 369 5
= 24676 193
subst 5439 25 5 3744 5457
subst 4819 5 25 24678 4880
= 24676 1
+ 51 42
s 25
s 135
= 1 24683
= 24683 1
+ 42 51
+ 5 112
+ 24687 51
= 24688 1
+ 1 4357
spec 20551 17 20553
+ 1 21619
+ 5 20083
= 24693 8
refl 24692
law 24695
subst 24694 21619 4357 22016 24696
+ 24687 1
= 24698 19404
spec 22 17 19128
spec 24699 51 24700
subst 24689 24692 24690 24697 24701
subst 24689 24690 24681 24691 24702
s 42
= 1 24688
+ 42 0
s 24706
+ 24687 0
s 24708
= 24709 193
add0 42
law 24711
refl 24707
law 24713
subst 24710 24706 42 24712 24714
addS 42 0
law 24716
subst 24689 24707 24704 24715 24717
refl 24686
law 24719
subst 24705 24686 24704 24718 24720
= 24683 193
spec 16999 1 17000
refl 24682
law 24724
subst 24722 25 42 24723 24725
subst 24685 24704 24686 24721 24726
subst 24685 24686 24681 24703 24727
subst 24684 24682 24681 24728 24725
+ 19896 5
= 24730 1
+ 51 135
= 24732 302
refl 21610
law 24734
subst 24733 25 42 24723 24735
= 24480 24462
spec 4200 17 4201
spec 24737 1 24738
subst 24731 21610 24681 24736 24739
= 24676 13
refl 169
law 24742
subst 24741 168 4357 22031 24743
subst 24680 21609 24681 24740 24744
subst 24680 24681 24682 24729 24745
subst 24677 25 5 24679 24746
mp 170 24675 24747
intro 24748
mp 23813 3744 24749
intro 24750
gen 24751
mp 107 3744 24752
intro 24753
dne 24754
intro 24755
gen 24756
gen 24757
mp 176 24674 24758
intro 24759
spec 130 1 3744
+ 113 5
= 24762 18
= 11616 113
= 11615 112
imp 24764 24765
= 16707 8
= 16706 5
imp 24767 24768
all 24769
spec 40 113 3744
spec 24770 17 24771
spec 24766 5 24772
+ 11615 17
= 24774 1
+ 1 24687
+ 133 5
= 1 24777
= 24777 1
+ 17 127
+ 24780 5
= 24781 1
+ 5 5430
spec 32 112 19422
+ 17 11615
= 24785 25
refl 19404
law 24787
subst 24786 113 5430 24298 24788
+ 24780 1
+ 17 128
= 24790 24791
spec 19087 112 19088
spec 24792 1 24793
subst 24782 19404 24783 24789 24794
subst 24782 24783 24776 24784 24795
= 24777 13
spec 19551 5 19552
refl 159
law 24799
subst 24797 135 24687 24798 24800
subst 24779 24698 24776 24796 24801
subst 24778 159 24776 24802 24800
+ 5430 5
+ 24220 17
= 24805 1
+ 1 135
+ 5 133
= 24808 8
refl 24807
law 24810
subst 24809 135 24687 24798 24811
+ 24220 1
= 24813 19571
spec 22 112 19128
spec 24814 5 24815
subst 24806 24807 24776 24812 24816
= 24774 42
refl 24762
law 24819
subst 24818 113 5430 24298 24820
subst 24775 24804 24776 24817 24821
subst 24775 24776 159 24803 24822
subst 24775 159 18 3744 24823
mp 24763 24773 24824
mp 114 24761 24825
intro 24826
mp 132 3744 24827
intro 24828
gen 24829
mp 162 3744 24830
intro 24831
dne 24832
intro 24833
gen 24834
gen 24835
gen 24836
mp 167 24760 24837
intro 24838
+ 12536 1
= 24840 146
imp 24841 89
all 24842
imp 24843 89
+ 12538 1
= 24845 12536
imp 24846 89
all 24847
imp 24848 89
+ 12039 4882
+ 12536 24850
= 24851 146
spec 24847 24850 3744
+ 12083 64
+ 12538 24854
= 24855 9410
= 1 18985
refl 546
law 24858
subst 24857 546 127 3744 24859
subst 14043 127 546 24860 14179
* 18985 5
+ 12083 24862
+ 12538 24863
* 18985 1
= 24864 24865
= 1 11615
refl 113
law 24868
subst 24867 113 17 3744 24869
subst 8051 17 113 24870 8053
= 24864 1
+ 12039 12041
+ 6620 24873
+ 64 24874
* 546 113
* 18985 11615
= 1 24877
= 24877 1
+ 5 435
* 24880 5430
+ 17 583
* 24882 24220
= 24883 1
+ 64 12039
+ 6620 12041
+ 24885 24886
+ 6612 12083
+ 10026 12056
+ 24888 24889
= 24890 1
+ 12039 24886
+ 64 24892
+ 12083 24889
+ 6612 24894
= 24895 12788
+ 12083 19059
+ 10026 21062
= 24897 24898
spec 22075 6620 22076
spec 24899 12041 24900
refl 24893
law 24902
subst 24896 24892 24874 24901 24903
+ 24888 1
= 24905 24320
spec 13685 12039 13686
spec 24906 24886 24907
subst 24891 24893 24875 24904 24908
* 5 5430
* 435 5430
+ 24910 24911
* 17 24220
* 583 24220
+ 24913 24914
= 24915 1
+ 24885 24911
+ 24888 24914
= 24918 24905
= 24914 1
+ 6343 12536
+ 6687 12538
= 24922 1
+ 6620 12536
+ 10026 12538
= 24925 19059
refl 24924
law 24927
subst 24926 12536 12041 12541 24928
+ 1 12538
= 24922 24930
refl 24921
law 24932
subst 24931 6343 6620 12585 24933
subst 24923 24924 24886 24929 24934
* 583 8
+ 6687 9374
= 24936 24937
spec 12656 1 12657
spec 24938 112 24939
subst 24920 24921 24886 24935 24940
refl 24917
law 24942
subst 24919 24911 24886 24941 24943
+ 1 24914
= 24915 24945
= 24913 1
+ 59 12039
+ 69 12083
= 24949 21895
refl 24948
law 24951
subst 24950 59 64 6625 24952
spec 72 112 13212
subst 24947 24948 24885 24953 24954
refl 24912
law 24956
subst 24946 24910 24885 24955 24957
subst 24916 24917 24887 24944 24958
* 24882 1
+ 70 9374
= 24960 24961
spec 12831 435 12832
spec 24962 5430 24963
subst 24884 24912 24887 24959 24964
subst 24884 24887 24875 24909 24965
* 24880 113
* 24882 11615
= 24968 24960
refl 24967
law 24970
subst 24969 113 5430 24298 24971
* 1 11615
= 24877 24973
spec 11307 5 11308
refl 24876
law 24976
subst 24974 546 24880 24975 24977
subst 24879 24967 24881 24972 24978
subst 24879 24881 24875 24966 24979
subst 24878 24876 24875 24980 24977
+ 6620 12039
+ 64 24982
+ 12041 24983
+ 10026 12083
+ 6612 24985
+ 12056 24986
= 24987 1
+ 12041 24982
+ 64 24989
+ 12056 24985
+ 6612 24991
= 24992 12788
= 24991 1
+ 12041 12039
+ 6620 24995
+ 12056 12083
+ 10026 24997
= 24998 19059
+ 12056 1
+ 1 12056
= 25000 25001
spec 15 12041 3744
spec 25002 12039 25003
refl 24996
law 25005
subst 24999 24995 24873 25004 25006
+ 12056 19059
+ 10026 25000
= 25008 25009
+ 12077 8
+ 12077 1
+ 5 25012
= 25011 25013
all 25014
spec 34 12041 3744
spec 25015 6620 25016
spec 25010 12039 25017
subst 24994 24996 24874 25007 25018
refl 24990
law 25020
subst 24993 24989 24874 25019 25021
+ 12056 12788
+ 6612 25000
= 25023 25024
spec 25015 64 25016
spec 25025 24982 25026
subst 24988 24990 24875 25022 25027
* 546 1
+ 12039 25029
+ 12041 25030
+ 12056 24863
= 25032 25000
= 24863 1
+ 64 6620
+ 12039 25035
+ 6612 10026
+ 12083 25037
= 25038 1
+ 12039 6620
+ 64 25040
+ 12083 10026
+ 6612 25042
= 25043 12788
spec 21896 6620 21897
refl 25041
law 25046
subst 25044 25040 24982 25045 25047
spec 24321 6620 24322
subst 25039 25041 24983 25048 25049
= 24863 21062
= 24862 1
* 24880 1
* 24882 5
= 25054 1
+ 59 6343
+ 69 6687
= 25057 1
+ 64 6343
+ 6612 6687
= 25060 12788
refl 25059
law 25062
subst 25061 6343 6620 12585 25063
= 25057 13226
refl 25056
law 25066
subst 25065 59 64 6625 25067
subst 25058 25059 25035 25064 25068
spec 24962 1 24963
subst 25055 25056 25035 25069 25070
= 24862 64
refl 25029
law 25073
subst 25072 546 24880 24975 25074
subst 25052 25053 25035 25071 25075
refl 25030
law 25077
subst 25051 25029 25035 25076 25078
subst 25034 25036 24983 25050 25079
refl 25031
law 25081
subst 25033 25030 24983 25080 25082
+ 1 24863
= 24864 25084
+ 12536 25030
refl 25086
law 25087
subst 25085 12536 12041 12541 25088
subst 24872 25031 24984 25083 25089
subst 24872 24984 24875 25028 25090
subst 24872 24875 24876 24981 25091
subst 24866 113 17 24871 25092
subst 24856 546 127 24861 25093
mp 24852 24853 25094
intro 25095
mp 24849 3744 25096
intro 25097
gen 25098
mp 116 3744 25099
intro 25100
dne 25101
mp 24844 3744 25102
intro 25103
gen 25104
mp 131 3744 25105
intro 25106
dne 25107
intro 25108
intro 25109
gen 25110
gen 25111
gen 25112
gen 25113
mp 158 24839 25114
intro 25115
+ 1033 1
= 25117 133
imp 25118 89
all 25119
imp 25120 89
+ 7562 1
= 25122 1033
imp 25123 89
all 25124
imp 25125 89
+ 1033 8
= 25127 133
spec 25124 8 3744
+ 7562 18
= 25130 5430
+ 18985 1
= 25130 25132
= 25130 1
+ 112 435
+ 5 25135
+ 1 25136
+ 546 113
+ 18985 11615
= 1 25139
= 25139 1
+ 24880 5430
+ 24882 24220
= 25143 1
+ 1 25135
+ 5 25145
spec 32 25135 19422
+ 435 5430
+ 5 25148
+ 583 24220
+ 17 25150
= 25151 25
= 25150 1
+ 1 1033
+ 5 7562
= 25155 8
spec 11307 112 11308
refl 25154
law 25158
subst 25156 1033 25135 25157 25159
+ 583 8
+ 5 1104
= 25161 25162
spec 11178 1 11179
spec 25163 112 25164
subst 25153 25154 25145 25160 25165
refl 25149
law 25167
subst 25152 25148 25145 25166 25168
+ 24882 1
+ 17 1104
= 25170 25171
spec 19087 435 19088
spec 25172 5430 25173
subst 25144 25149 25146 25169 25174
subst 25144 25146 25137 25147 25175
+ 24880 113
+ 24882 11615
= 25178 25170
refl 25177
law 25180
subst 25179 113 5430 24298 25181
+ 1 11615
= 25139 25183
refl 25138
law 25185
subst 25184 546 24880 24975 25186
subst 25141 25177 25142 25182 25187
subst 25141 25142 25137 25176 25188
subst 25140 25138 25137 25189 25186
+ 25135 13
+ 127 583
+ 25192 19137
= 25193 1
+ 1 24880
+ 112 25195
+ 5 24882
+ 127 25197
= 25198 1
+ 112 24880
+ 1 25200
+ 127 24882
+ 5 25202
= 25203 8
+ 127 25
= 25205 24791
spec 19563 5 19564
spec 25206 435 25207
refl 25201
law 25209
subst 25204 25200 25136 25208 25210
spec 19572 24880 19573
subst 25199 25201 25137 25211 25212
+ 435 13
+ 112 25214
+ 583 19137
+ 127 25216
= 25217 128
= 25216 1
+ 1 546
+ 5 18985
= 25221 8
refl 25220
law 25223
subst 25222 546 24880 24975 25224
spec 25163 5 25164
subst 25219 25220 25195 25225 25226
refl 25215
law 25228
subst 25218 25214 25195 25227 25229
+ 25192 1
+ 127 1104
= 25231 25232
+ 546 1
= 25234 19560
all 25235
spec 23 112 3744
spec 25236 435 25237
spec 25233 13 25238
subst 25194 25215 25196 25230 25239
subst 25194 25196 25137 25213 25240
+ 25135 8
+ 25192 18
= 25243 25231
refl 25242
law 25245
subst 25244 8 13 19364 25246
+ 1 18
= 25130 25248
refl 25127
law 25250
subst 25249 1033 25135 25157 25251
subst 25134 25242 25191 25247 25252
subst 25134 25191 25137 25241 25253
subst 25134 25137 25138 25190 25254
subst 25133 113 17 24871 25255
subst 25131 546 127 24861 25256
mp 25128 25129 25257
intro 25258
mp 25126 3744 25259
intro 25260
gen 25261
mp 116 3744 25262
intro 25263
dne 25264
mp 25121 3744 25265
intro 25266
gen 25267
mp 131 3744 25268
intro 25269
dne 25270
intro 25271
intro 25272
gen 25273
gen 25274
gen 25275
gen 25276
mp 145 25116 25277
intro 25278
= 11617 17
spec 2728 8 3744
+ 435 18
= 25282 1
= 25282 13
= 1 16706
subst 25285 11615 112 3744 16827
subst 6347 112 11615 25286 6599
+ 1 24220
+ 16706 5
= 1 25289
= 25289 1
+ 16996 5
= 25292 1
+ 5 4205
spec 32 127 19422
+ 17 546
= 25296 25
spec 3754 1 3755
refl 19571
law 25299
subst 25297 128 4205 25298 25300
+ 16996 1
+ 17 2139
= 25302 25303
spec 19087 127 19088
spec 25304 1 25305
subst 25293 19571 25294 25301 25306
subst 25293 25294 25288 25295 25307
= 25289 13
spec 3754 5 3755
refl 11616
law 25311
subst 25309 11615 24220 25310 25312
subst 25291 24813 25288 25308 25313
subst 25290 11616 25288 25314 25312
+ 127 13
+ 435 19137
= 25317 1
+ 5 16706
= 25319 8
refl 25183
law 25321
subst 25320 11615 24220 25310 25322
all 25163
spec 34 127 3744
spec 25324 1 25325
spec 19562 5 25326
subst 25318 25183 25288 25323 25327
= 25282 2139
refl 11617
law 25330
subst 25329 8 13 19364 25331
subst 25283 25316 25288 25328 25332
subst 25283 25288 11616 25315 25333
subst 25284 11615 112 25287 25334
subst 25283 113 17 24871 25335
mp 25280 25281 25336
intro 25337
mp 2730 3744 25338
intro 25339
gen 25340
mp 116 3744 25341
intro 25342
dne 25343
mp 5310 3744 25344
intro 25345
gen 25346
mp 116 3744 25347
intro 25348
dne 25349
intro 25350
intro 25351
gen 25352
gen 25353
gen 25354
mp 126 25279 25355
intro 25356
spec 106 0 3744
= 9062 1
subst 25359 5 1 3744 9271
mp 5689 25358 25360
intro 25361
intro 25362
gen 25363
gen 25364
mp 111 25357 25365
intro 25366
= 21645 193
spec 100 51 3744
= 1 6
subst 25370 193 302 21661 24609
subst 21649 302 193 25371 21647
mp 25368 25369 25372
intro 25373
gen 25374
mp 103 25367 25375
intro 25376
spec 95 1 3744
spec 3 1 3744
mp 3 25378 25379
intro 25380
gen 25381
mp 98 25377 25382
intro 25383
= 5680 1
spec 90 0 3744
mp 25385 25386 5695
intro 25387
gen 25388
mp 93 25384 25389
intro 25390
* 69 193
* 17 221
= 25392 25393
imp 84 25394
all 25395
* 1 0
* 5 25397
= 1000 25398
ind 84
* 69 0
= 25401 1
* 5 0
* 17 0
= 25404 70
= 1 25403
mul0 1
law 25407
refl 25397
law 25409
subst 25406 25397 0 25408 25410
refl 25403
law 25412
subst 25405 0 25397 25411 25413
= 1 25404
mul0 5
law 25416
subst 25415 25403 0 25417 25413
subst 7050 25403 25398 25414 25418
mul0 59
law 25420
subst 25402 0 25398 25419 25421
mp 25399 25400 25422
* 419 6
= 25424 1
+ 82 69
* 419 5
+ 25427 419
= 25428 1
+ 83 69
+ 22316 419
= 25431 1
+ 59 5
* 17 25433
+ 69 17
* 112 25435
= 25436 324
= 1 24194
mulS 5 1
law 25439
refl 221
law 25441
subst 25438 221 25433 25440 25442
refl 25434
law 25444
subst 25437 25433 221 25443 25445
= 1 25436
+ 69 1
* 112 25448
+ 22316 324
= 25449 25450
spec 19954 59 19955
spec 25451 5 25452
subst 25447 25434 25430 25453 25445
subst 25432 25434 25393 25446 25454
= 25428 21408
refl 25426
law 25457
subst 25456 82 83 3744 25458
subst 25429 25430 25393 25455 25459
mulS 69 1
law 25461
subst 25425 25426 25393 25460 25462
intro 25463
gen 25464
mp 25396 25423 25465
gen 25466
gen 25467
mp 87 25391 25468
intro 25469
* 2342 5
= 25471 1
* 1 18
* 5 2342
= 25474 1
+ 6622 64
+ 12039 6612
= 25477 1
+ 70 64
+ 148 6612
+ 148 1
= 25480 25481
spec 66 1 3744
spec 65 5 25483
refl 25479
law 25485
subst 25482 64 59 25484 25486
= 25477 24274
spec 65 17 25483
refl 25476
law 25490
subst 25488 6622 70 25489 25491
subst 25478 25479 77 25487 25492
* 5 113
+ 12039 59
= 25494 25495
spec 73 17 19227
spec 25496 5 25497
subst 25475 25476 77 25493 25498
* 2342 1
* 1 2342
= 25500 25501
spec 66 18 3744
spec 25502 1 25503
subst 25472 25473 77 25499 25504
gen 25505
gen 25506
gen 25507
mp 81 25470 25508
intro 25509
* 17 24399
+ 69 220
= 25511 25512
imp 72 25513
all 25514
* 5 5680
+ 59 25403
= 25516 25517
ind 72
* 17 5688
= 25520 1
+ 59 0
+ 69 0
= 25523 25448
refl 25522
law 25525
subst 25524 0 25403 25418 25526
= 1 25523
add0 59
law 25529
subst 25528 25522 59 25530 25526
subst 2312 25522 25517 25527 25531
= 25520 70
refl 25516
law 25534
subst 25533 5680 1 5695 25535
subst 25521 59 25517 25532 25536
mp 25518 25519 25537
* 112 24414
= 25539 1
* 17 9
* 112 24412
= 25542 1
+ 68 17
* 112 18
+ 25545 112
= 25546 1
+ 71 17
+ 419 148
+ 25549 112
= 25550 1
+ 70 17
+ 69 25552
+ 148 112
+ 419 25554
+ 419 1
= 25555 25556
mulS 17 1
law 25558
subst 24114 220 25552 25559 24116
refl 25553
law 25561
subst 25557 25552 220 25560 25562
+ 25549 1
+ 419 25481
= 25564 25565
+ 4817 5
+ 25567 1
+ 4817 8
= 25568 25569
all 25570
spec 23 69 3744
spec 25571 70 25572
spec 25566 17 25573
subst 25551 25553 25512 25563 25574
= 25546 5430
refl 25544
law 25577
subst 25576 68 71 3744 25578
subst 25547 25548 25512 25575 25579
mulS 17 8
law 25581
subst 25543 25544 25512 25580 25582
= 25539 324
refl 25511
law 25585
subst 25584 24399 9 24417 25586
subst 25540 25541 25512 25583 25587
intro 25588
gen 25589
mp 25515 25538 25590
gen 25591
gen 25592
mp 75 25510 25593
intro 25594
= 221 23174
imp 65 25596
all 25597
= 25397 48
ind 65
= 25403 1
* 0 5
= 1 25602
spec 49 1 3744
refl 48
law 25605
subst 25603 48 0 25604 25606
subst 25601 0 48 25607 25408
mp 25599 25600 25608
= 24194 1
= 25435 1
+ 64 5
= 1 16184
spec 62 1 3744
spec 61 5 25614
refl 23174
law 25616
subst 25613 23174 25612 25615 25617
= 25435 42
refl 25433
law 25620
subst 25619 59 64 3744 25621
subst 25611 25612 23174 25618 25622
subst 25610 25433 23174 25623 25440
intro 25624
gen 25625
mp 25598 25609 25626
gen 25627
mp 67 25595 25628
intro 25629
* 6 193
+ 221 193
= 25631 25632
imp 61 25633
all 25634
+ 25397 0
= 23297 25636
ind 61
= 23301 1
+ 25403 0
= 1 25640
add0 25397
law 25642
refl 25636
law 25644
subst 25641 25636 25397 25643 25645
subst 7050 25397 25636 25646 25411
subst 25639 0 25636 25647 23305
mp 25637 25638 25648
* 168 6
= 25650 1
+ 267 168
= 25652 1
+ 60 6
+ 69 5
+ 25655 168
= 25656 1
+ 60 5
s 25658
+ 25655 17
s 25660
= 25661 1
+ 25433 1
s 25663
+ 25435 5
s 25665
= 25666 1
+ 25433 193
+ 25435 6
= 25669 24633
refl 25668
law 25671
subst 25670 25433 221 25443 25672
= 1 25669
addS 25433 1
law 25675
subst 25674 25668 25664 25676 25672
subst 25667 25668 25632 25673 25677
= 25661 193
+ 25655 1
+ 25448 5
= 25680 25681
+ 516 1
+ 25556 5
= 25683 25684
all 25685
spec 29 59 3744
spec 25686 1 25687
spec 25682 5 25688
refl 25659
law 25690
subst 25679 25658 25663 25689 25691
subst 25662 25664 25632 25678 25692
addS 60 5
law 25694
subst 25657 25659 25632 25693 25695
= 25652 24637
subst 25697 58 60 3744 23421
subst 25653 25654 25632 25696 25698
mulS 6 1
law 25700
subst 25651 23419 25632 25699 25701
intro 25702
gen 25703
mp 25635 25649 25704
gen 25705
mp 63 25630 25706
intro 25707
* 51 193
= 25709 193
imp 56 25710
all 25711
* 51 0
= 25713 0
ind 56
mul0 51
law 25716
mp 25714 25715 25717
* 51 6
= 25719 1
+ 55 51
+ 233 51
= 25722 1
+ 55 0
s 25724
+ 233 0
s 25726
= 25727 1
s 55
= 234 193
refl 25729
law 25731
subst 25730 55 1 3744 25732
= 25727 193
add0 55
law 25735
refl 25725
law 25737
subst 25734 25724 55 25736 25738
subst 25728 25729 193 25733 25739
addS 55 0
law 25741
subst 25723 25725 193 25740 25742
mulS 51 1
law 25744
subst 25720 25721 193 25743 25745
intro 25746
gen 25747
mp 25712 25718 25748
mp 57 25708 25749
intro 25750
= 9276 1
+ 25397 1
+ 25403 5
= 25754 1
= 25754 13
refl 25753
law 25757
subst 25756 25397 0 25408 25758
subst 25755 2 1 25379 25759
mulS 1 0
law 25761
subst 25752 25753 1 25760 25762
gen 25763
mp 54 25751 25764
intro 25765
* 0 193
= 25767 0
imp 49 25768
all 25769
* 0 0
= 25771 0
ind 49
mul0 0
law 25774
mp 25772 25773 25775
* 0 6
= 25777 1
+ 48 0
+ 25602 0
= 25780 1
add0 48
law 25782
subst 25781 48 0 3744 25783
mulS 0 1
law 25785
subst 25778 25779 0 25784 25786
intro 25787
gen 25788
mp 25770 25776 25789
mp 50 25766 25790
intro 25791
= 113 25
imp 25793 8028
= 128 8
imp 25795 24127
all 25796
spec 40 17 3744
spec 25797 5 25798
spec 25794 1 25799
= 24687 1
spec 14 5 21646
subst 25801 13 8 25802 3744
subst 5632 42 8 25803 24723
mp 36 25800 25804
intro 25805
gen 25806
gen 25807
gen 25808
mp 47 25792 25809
intro 25810
+ 17 193
= 25812 24399
imp 25813 37
imp 38 25814
all 25815
= 5688 5680
imp 25817 104
ind 38
subst 25359 5680 1 5695 3744
subst 4844 5688 1 25820 24649
intro 25821
mp 25818 25819 25822
= 24682 9
inj 25 8
law 25825
+ 112 6
= 25827 1
subst 25828 24399 9 24417 3744
= 1 25827
addS 17 1
law 25831
refl 25812
law 25833
subst 25830 25812 24682 25832 25834
subst 24685 25812 9 25829 25835
mp 25824 25826 25836
mp 36 3744 25837
intro 25838
intro 25839
gen 25840
mp 25816 25823 25841
gen 25842
gen 25843
mp 41 25811 25844
intro 25845
+ 112 18
= 25847 1
+ 2342 5
= 25849 1
+ 19137 1
+ 17 112
+ 25852 1
= 25853 19815
spec 19087 17 19088
spec 25854 1 25855
= 25849 13
spec 16999 5 17000
refl 19
law 25859
subst 25857 18 19137 25858 25860
subst 25850 25851 31 25856 25861
= 1 25849
= 5504 19814
spec 11619 5 11620
spec 25864 1 25865
subst 25863 19 20 25866 25860
subst 25848 19 31 25862 25867
gen 25868
gen 25869
gen 25870
mp 35 25846 25871
intro 25872
+ 17 13
+ 135 17
= 1 25875
spec 11619 1 11620
spec 19086 5 25877
refl 26
law 25879
subst 25876 26 25874 25878 25880
= 25847 113
refl 20
law 25883
subst 25882 8 13 19364 25884
subst 25848 25874 26 25881 25885
subst 25850 20 26 25886 25866
gen 25887
gen 25888
gen 25889
mp 30 25873 25890
intro 25891
+ 18 193
+ 17 24399
= 25893 25894
imp 21 25895
all 25896
+ 8 0
+ 5 5680
= 25898 25899
ind 21
+ 18 0
= 25902 1
= 1 5688
refl 5680
law 25905
subst 25904 5680 1 5695 25906
subst 5429 1 5680 25907 8889
add0 8
law 25909
subst 25903 8 25899 25908 25910
mp 25900 25901 25911
+ 2342 6
= 25913 1
s 19
s 25849
= 25916 1
s 20
s 25847
= 25919 1
+ 17 9
+ 112 24412
= 25922 113
refl 25921
law 25924
subst 25923 9 24399 24420 25925
= 1 25922
addS 17 8
law 25928
subst 25927 25921 25918 25929 25925
subst 25920 25921 25894 25926 25930
= 25916 193
refl 25915
law 25933
subst 25932 19 20 3744 25934
subst 25917 25918 25894 25931 25935
addS 18 1
law 25937
subst 25914 25915 25894 25936 25938
intro 25939
gen 25940
mp 25897 25912 25941
gen 25942
gen 25943
mp 24 25892 25944
intro 25945
= 24399 21593
imp 14 25947
all 25948
= 5680 2
ind 14
= 1 15145
refl 2
law 25953
subst 25952 2 1 25379 25954
subst 5689 1 2 25955 5695
mp 25950 25951 25956
s 13
= 1 21596
spec 11 1 3744
spec 10 5 25960
subst 25959 21593 25958 25961 21663
= 24412 193
refl 9
law 25964
subst 25963 8 13 3744 25965
subst 24413 25958 21593 25962 25966
subst 24645 9 21593 25967 24417
intro 25968
gen 25969
mp 25949 25957 25970
gen 25971
mp 16 25946 25972
intro 25973
+ 6 193
s 24399
= 25975 25976
imp 10 25977
all 25978
+ 193 0
= 25980 21650
ind 10
+ 6 0
= 25983 1
subst 24587 1 5680 25907 24609
add0 193
law 25986
subst 25984 193 21650 25985 25987
mp 25981 25982 25988
+ 168 6
= 25990 1
s 7
s 21599
= 25993 1
s 9
s 24412
= 25996 193
refl 25995
law 25998
subst 25997 9 24399 24420 25999
= 25993 193
refl 25992
law 26002
subst 26001 7 9 3744 26003
subst 25994 25995 25976 26000 26004
addS 6 1
law 26006
subst 25991 25992 25976 26005 26007
intro 26008
gen 26009
mp 25979 25989 26010
gen 26011
mp 12 25974 26012
intro 26013
+ 0 193
= 26015 193
imp 3 26016
all 26017
+ 0 0
= 26019 0
ind 3
mp 26020 26021 8963
+ 0 6
= 26023 1
s 2
s 15145
= 26026 193
refl 26025
law 26028
subst 26027 2 1 3744 26029
addS 0 1
law 26031
subst 26024 26025 193 26030 26032
intro 26033
gen 26034
mp 26018 26022 26035
mp 4 26014 26036"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 9 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n8 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 + n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n3) = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n7) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n8 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n3 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 + n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)))))))) → ((n2 * n3) = n4))))))))) :=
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
