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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n7
= 3 10
imp 11 6
all 12
imp 13 6
v n4
+ 1 15
v n6
= 16 17
imp 14 18
+ 10 2
= 20 1
imp 21 6
all 22
imp 23 6
= 15 0
imp 24 25
imp 26 6
imp 19 27
imp 28 6
s 1
+ 30 2
v n1
* 1 32
s 33
= 31 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 1
= 4 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 4
+ 48 2
v n9
= 49 50
imp 51 6
all 52
imp 53 6
s 32
+ 55 2
v n3
* 48 57
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 32
= 15 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
* 48 32
s 73
+ 74 2
s 48
* 76 57
s 77
= 75 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 73
= 15 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
imp 72 91
imp 54 92
all 93
all 94
s 17
+ 96 2
s 10
* 98 32
s 99
= 97 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 17
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 95 114
imp 115 6
imp 116 6
imp 47 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
v n12
= 49 126
imp 127 6
all 128
imp 129 6
imp 130 92
all 131
all 132
s 15
+ 134 2
v n10
s 136
* 137 32
s 138
= 135 139
imp 140 6
all 141
imp 142 6
* 2 139
+ 144 15
= 4 145
imp 146 6
all 147
imp 148 6
imp 149 6
imp 143 150
imp 151 6
imp 152 6
imp 133 153
imp 154 6
imp 155 6
imp 47 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
all 162
imp 163 6
+ 136 50
= 3 165
imp 166 6
all 167
imp 168 6
v n8
+ 50 170
= 3 171
imp 169 172
+ 165 2
= 174 1
imp 175 6
all 176
imp 177 6
= 2 0
imp 178 179
imp 180 6
imp 173 181
imp 182 6
= 56 50
imp 184 6
all 185
imp 186 6
= 32 0
imp 187 188
+ 50 2
= 190 32
imp 191 6
all 192
imp 193 6
+ 126 57
= 195 15
v n5
s 197
+ 198 2
= 199 100
imp 200 6
all 201
imp 202 6
+ 105 197
= 4 204
imp 205 6
all 206
imp 207 6
imp 208 6
imp 203 209
imp 210 6
imp 211 6
imp 95 212
imp 213 6
imp 214 6
imp 47 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
v n17
= 49 224
imp 225 6
all 226
imp 227 6
imp 228 92
all 229
all 230
v n15
s 232
* 233 32
s 234
= 135 235
imp 236 6
all 237
imp 238 6
* 2 235
+ 240 15
= 4 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 239 246
imp 247 6
imp 248 6
imp 231 249
imp 250 6
imp 251 6
imp 47 252
imp 253 6
imp 254 6
all 255
imp 256 6
imp 257 6
all 258
imp 259 6
= 49 170
imp 261 6
all 262
imp 263 6
imp 264 92
all 265
all 266
s 57
+ 268 2
* 96 32
s 270
= 269 271
imp 272 6
all 273
imp 274 6
* 2 271
+ 276 57
= 4 277
imp 278 6
all 279
imp 280 6
imp 281 6
imp 275 282
imp 283 6
imp 284 6
imp 267 285
imp 286 6
imp 287 6
imp 47 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 6
all 294
imp 295 6
* 32 2
* 297 197
= 298 4
imp 299 6
imp 296 300
imp 301 6
imp 302 6
imp 260 303
imp 304 6
imp 305 6
imp 223 306
imp 307 6
imp 308 6
imp 196 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 314 6
all 315
imp 316 6
imp 317 6
all 318
imp 319 6
imp 320 6
all 321
imp 322 6
imp 194 323
imp 324 6
imp 189 325
imp 326 6
imp 327 6
imp 183 328
imp 329 6
imp 330 6
all 331
imp 332 6
= 15 297
imp 334 6
imp 333 335
imp 336 6
imp 337 6
imp 164 338
imp 339 6
imp 340 6
all 341
imp 342 6
imp 343 6
all 344
imp 345 6
+ 10 17
= 3 347
imp 348 6
all 349
imp 350 6
+ 1 32
+ 17 197
= 352 353
imp 351 354
+ 347 2
= 356 1
imp 357 6
all 358
imp 359 6
imp 360 188
imp 361 6
imp 355 362
imp 363 6
= 49 17
imp 365 6
all 366
imp 367 6
imp 368 92
all 369
all 370
* 134 32
s 372
= 269 373
imp 374 6
all 375
imp 376 6
* 2 373
+ 378 57
= 4 379
imp 380 6
all 381
imp 382 6
imp 383 6
imp 377 384
imp 385 6
imp 386 6
imp 371 387
imp 388 6
imp 389 6
imp 47 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
* 57 4
= 399 2
imp 398 400
imp 364 401
imp 346 402
imp 125 403
imp 29 404
all 405
all 406
all 407
all 408
all 409
imp 9 410
all 411
all 412"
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
+ 761 51
+ 2773 590
= 302 2774
imp 2775 89
all 2776
imp 2777 89
+ 590 51
+ 2779 583
= 302 2780
imp 2778 2781
+ 2774 1
= 2783 51
imp 2784 89
all 2785
imp 2786 89
imp 2787 191
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 2553
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 2276
imp 2797 89
imp 2798 89
imp 1094 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
+ 794 761
= 169 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 286
all 2813
all 2814
s 2507
* 2816 5
s 2817
= 736 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 112
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 2815 2832
imp 2833 89
imp 2834 89
imp 247 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 2312
imp 2807 2844
imp 1258 2845
all 2846
all 2847
all 2848
all 2849
all 2850
= 302 590
imp 2852 89
all 2853
imp 2854 89
+ 51 127
= 2856 583
imp 2855 2857
= 2184 51
imp 2859 89
all 2860
imp 2861 89
imp 2862 1102
imp 2863 89
imp 2858 2864
imp 2865 89
+ 844 1
= 2867 940
imp 2868 89
all 2869
imp 2870 89
+ 945 583
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 2879 89
imp 937 2880
imp 2881 89
imp 2882 89
imp 247 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
+ 894 794
= 302 2892
imp 2893 89
all 2894
imp 2895 89
= 302 2808
imp 2896 2897
+ 2892 1
= 2899 51
imp 2900 89
all 2901
imp 2902 89
imp 2903 191
imp 2904 89
imp 2898 2905
imp 2906 89
= 7 794
imp 2908 89
all 2909
imp 2910 89
imp 2911 1461
+ 794 1
= 2913 5
imp 2914 89
all 2915
imp 2916 89
+ 1156 112
= 2918 127
v n17
= 169 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 286
all 2925
all 2926
s 1111
* 2928 5
s 2929
= 633 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 127
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
imp 2927 2944
imp 2945 89
imp 2946 89
imp 247 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 1544
imp 2956 89
imp 2957 89
imp 1258 2958
imp 2959 89
imp 2960 89
imp 2919 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2917 2975
imp 2976 89
imp 2912 2977
imp 2978 89
imp 2979 89
imp 2907 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 2069
imp 2986 89
imp 2987 89
imp 1538 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
+ 51 5
= 2997 2570
imp 2660 2998
imp 2666 1461
imp 3000 89
imp 2999 3001
imp 3002 89
= 419 1
imp 843 3004
imp 3003 3005
imp 2996 3006
imp 2891 3007
imp 2866 3008
imp 2855 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
all 3016
= 302 761
imp 3018 89
all 3019
imp 3020 89
+ 51 435
= 3022 590
imp 3021 3023
+ 761 1
= 3025 51
imp 3026 89
all 3027
imp 3028 89
= 435 0
imp 3029 3030
imp 3031 89
imp 3024 3032
imp 3033 89
= 1097 905
imp 3035 89
all 3036
imp 3037 89
+ 910 590
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 3046 89
imp 901 3047
imp 3048 89
imp 3049 89
imp 247 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
+ 1035 894
= 302 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 2893
+ 3059 1
= 3065 51
imp 3066 89
all 3067
imp 3068 89
imp 3069 191
imp 3070 89
imp 3064 3071
imp 3072 89
= 7 894
imp 3074 89
all 3075
imp 3076 89
imp 3077 1461
+ 894 1
= 3079 5
imp 3080 89
all 3081
imp 3082 89
+ 1119 112
= 3084 127
v n18
= 169 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 286
all 3091
all 3092
s 2191
* 3094 5
s 3095
= 633 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 127
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
imp 3109 89
imp 3093 3110
imp 3111 89
imp 3112 89
imp 247 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 1544
imp 3122 89
imp 3123 89
imp 1258 3124
imp 3125 89
imp 3126 89
imp 3085 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3083 3141
imp 3142 89
imp 3078 3143
imp 3144 89
imp 3145 89
imp 3073 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
= 435 59
imp 3152 89
imp 3151 3153
imp 3154 89
imp 3155 89
imp 2619 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
+ 51 17
= 3165 2507
imp 2506 3166
imp 2514 2423
imp 3168 89
imp 3167 3169
imp 3170 89
* 127 112
= 3172 1
imp 1402 3173
imp 3171 3174
imp 3164 3175
imp 3058 3176
imp 3034 3177
imp 3021 3178
= 302 794
imp 3180 89
all 3181
imp 3182 89
+ 51 583
= 3184 761
imp 3183 3185
= 2913 51
imp 3187 89
all 3188
imp 3189 89
= 583 0
imp 3190 3191
imp 3192 89
imp 3186 3193
imp 3194 89
= 2178 1045
imp 3196 89
all 3197
imp 3198 89
+ 1050 761
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 1042 3208
imp 3209 89
imp 3210 89
imp 247 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
+ 1156 1035
= 302 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 3060
+ 3220 1
= 3226 51
imp 3227 89
all 3228
imp 3229 89
imp 3230 191
imp 3231 89
imp 3225 3232
imp 3233 89
= 7 1035
imp 3235 89
all 3236
imp 3237 89
imp 3238 1461
+ 1035 1
= 3240 5
imp 3241 89
all 3242
imp 3243 89
+ 1148 112
= 3245 127
v n19
= 169 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 286
all 3252
all 3253
s 2920
* 3255 5
s 3256
= 633 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 3254 3271
imp 3272 89
imp 3273 89
imp 247 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 1544
imp 3283 89
imp 3284 89
imp 1258 3285
imp 3286 89
imp 3287 89
imp 3246 3288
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
imp 3299 89
all 3300
imp 3301 89
imp 3244 3302
imp 3303 89
imp 3239 3304
imp 3305 89
imp 3306 89
imp 3234 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
= 583 59
imp 3313 89
imp 3312 3314
imp 3315 89
imp 3316 89
imp 1184 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2897 89
all 3326
imp 3327 89
= 2997 2502
imp 3328 3329
+ 2808 1
= 3331 51
imp 3332 89
all 3333
imp 3334 89
imp 3335 1461
imp 3336 89
imp 3330 3337
imp 3338 89
* 435 127
= 3340 1
imp 843 3341
imp 3339 3342
imp 3325 3343
imp 3219 3344
imp 3195 3345
imp 3183 3346
all 3347
= 302 894
imp 3349 89
all 3350
imp 3351 89
+ 51 590
= 3353 794
imp 3352 3354
= 3079 51
imp 3356 89
all 3357
imp 3358 89
= 590 0
imp 3359 3360
imp 3361 89
imp 3355 3362
imp 3363 89
+ 1043 1
= 3365 1513
imp 3366 89
all 3367
imp 3368 89
+ 1518 794
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 1510 3378
imp 3379 89
imp 3380 89
imp 247 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 1119 1156
= 302 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 3221
+ 3390 1
= 3396 51
imp 3397 89
all 3398
imp 3399 89
imp 3400 191
imp 3401 89
imp 3395 3402
imp 3403 89
= 7 1156
imp 3405 89
all 3406
imp 3407 89
imp 3408 1461
+ 1156 1
= 3410 5
imp 3411 89
all 3412
imp 3413 89
+ 1111 112
= 3415 127
v n20
= 169 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 286
all 3422
all 3423
s 3086
* 3425 5
s 3426
= 633 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 127
= 17 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
imp 3440 89
imp 3424 3441
imp 3442 89
imp 3443 89
imp 247 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 1544
imp 3453 89
imp 3454 89
imp 1258 3455
imp 3456 89
imp 3457 89
imp 3416 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3414 3472
imp 3473 89
imp 3409 3474
imp 3475 89
imp 3476 89
imp 3404 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 2069
imp 3483 89
imp 3484 89
imp 2250 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
= 2997 2808
imp 2896 3494
imp 2903 1461
imp 3496 89
imp 3495 3497
imp 3498 89
* 583 17
= 3500 1
imp 843 3501
imp 3499 3502
imp 3493 3503
imp 3389 3504
imp 3364 3505
imp 3352 3506
all 3507
all 3508
= 302 1035
imp 3510 89
all 3511
imp 3512 89
+ 51 761
= 3514 894
imp 3513 3515
= 3240 51
imp 3517 89
all 3518
imp 3519 89
= 761 0
imp 3520 3521
imp 3522 89
imp 3516 3523
imp 3524 89
= 2867 1478
imp 3526 89
all 3527
imp 3528 89
+ 1483 583
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 3537 89
imp 1475 3538
imp 3539 89
imp 3540 89
imp 247 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
= 633 2201
imp 3550 89
all 3551
imp 3552 89
+ 2206 127
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 89
imp 2198 3562
imp 3563 89
imp 3564 89
imp 247 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
+ 1148 1119
= 302 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 3391
+ 3574 1
= 3580 51
imp 3581 89
all 3582
imp 3583 89
imp 3584 191
imp 3585 89
imp 3579 3586
imp 3587 89
= 7 1119
imp 3589 89
all 3590
imp 3591 89
imp 3592 1461
+ 1119 1
= 3594 5
imp 3595 89
all 3596
imp 3597 89
+ 2191 112
= 3599 127
v n21
= 169 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 286
all 3606
all 3607
s 3247
* 3609 5
s 3610
= 633 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 127
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3624 89
imp 3608 3625
imp 3626 89
imp 3627 89
imp 247 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 1544
imp 3637 89
imp 3638 89
imp 1258 3639
imp 3640 89
imp 3641 89
imp 3600 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3598 3656
imp 3657 89
imp 3593 3658
imp 3659 89
imp 3660 89
imp 3588 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 2069
imp 3667 89
imp 3668 89
imp 3573 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 2997 2892
imp 3063 3678
imp 3069 1461
imp 3680 89
imp 3679 3681
imp 3682 89
imp 3683 3005
imp 3677 3684
imp 3549 3685
imp 3525 3686
imp 3513 3687
all 3688
all 3689
all 3690
= 302 1156
imp 3692 89
all 3693
imp 3694 89
= 2856 1035
imp 3695 3696
= 3410 51
imp 3698 89
all 3699
imp 3700 89
imp 3701 1102
imp 3702 89
imp 3697 3703
imp 3704 89
+ 1111 1148
= 302 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 3575
+ 3706 1
= 3712 51
imp 3713 89
all 3714
imp 3715 89
imp 3716 191
imp 3717 89
imp 3711 3718
imp 3719 89
= 7 1148
imp 3721 89
all 3722
imp 3723 89
imp 3724 1461
+ 1148 1
= 3726 5
imp 3727 89
all 3728
imp 3729 89
+ 2920 112
= 3731 127
v n22
= 169 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 286
all 3738
all 3739
s 3417
* 3741 5
s 3742
= 633 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 127
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3756 89
imp 3740 3757
imp 3758 89
imp 3759 89
imp 247 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 1544
imp 3769 89
imp 3770 89
imp 1258 3771
imp 3772 89
imp 3773 89
imp 3732 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3730 3788
imp 3789 89
imp 3725 3790
imp 3791 89
imp 3792 89
imp 3720 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 2069
imp 3799 89
imp 3800 89
imp 2955 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
= 2997 3059
imp 3224 3810
imp 3230 1461
imp 3812 89
imp 3811 3813
imp 3814 89
imp 3815 3005
imp 3809 3816
imp 2891 3817
imp 3705 3818
imp 3695 3819
all 3820
all 3821
all 3822
all 3823
= 302 1119
imp 3825 89
all 3826
imp 3827 89
= 2856 1156
imp 3828 3829
= 3594 51
imp 3831 89
all 3832
imp 3833 89
imp 3834 1102
imp 3835 89
imp 3830 3836
imp 3837 89
+ 2191 794
= 302 3839
imp 3840 89
all 3841
imp 3842 89
+ 1111 761
= 302 3844
imp 3843 3845
+ 3839 1
= 3847 51
imp 3848 89
all 3849
imp 3850 89
imp 3851 191
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3855 2980
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 2069
imp 3861 89
imp 3862 89
imp 1538 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 1119 583
= 302 3872
imp 3873 89
all 3874
imp 3875 89
+ 1156 435
= 2997 3877
imp 3876 3878
+ 3872 1
= 3880 51
imp 3881 89
all 3882
imp 3883 89
imp 3884 1461
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 3005
imp 3871 3889
imp 2891 3890
imp 3838 3891
imp 3828 3892
all 3893
all 3894
all 3895
all 3896
all 3897
hyp
spec 3016 583 3899
spec 3898 435 3900
spec 3824 127 3901
spec 3691 112 3902
spec 3509 17 3903
spec 3348 5 3904
spec 3179 1 3905
mp 2855 3906 3899
mp 2866 3907 3899
mp 2891 3908 3899
mp 2996 3909 3899
mp 3003 3910 3899
mp 843 3911 3899
intro 3912
intro 3913
intro 3914
intro 3915
intro 3916
gen 3917
gen 3918
gen 3919
gen 3920
gen 3921
intro 3922
gen 3923
gen 3924
intro 3925
+ 794 894
= 169 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 286
all 3932
all 3933
+ 590 761
s 3935
* 3936 5
s 3937
= 736 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 112
= 17 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
imp 3951 89
imp 3934 3952
imp 3953 89
imp 3954 89
imp 247 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
+ 2773 794
= 302 3964
imp 3965 89
all 3966
imp 3967 89
+ 2779 761
= 302 3969
imp 3968 3970
+ 3964 1
= 3972 51
imp 3973 89
all 3974
imp 3975 89
imp 3976 191
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 2980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 2069
imp 3986 89
imp 3987 89
imp 1538 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
+ 794 51
+ 3997 894
= 302 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 3965
+ 3998 1
= 4004 51
imp 4005 89
all 4006
imp 4007 89
imp 4008 191
imp 4009 89
imp 4003 4010
imp 4011 89
imp 4012 3146
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 3153
imp 4018 89
imp 4019 89
imp 2619 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 894 1035
= 169 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 286
all 4034
all 4035
+ 761 794
s 4037
* 4038 5
s 4039
= 736 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 112
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4036 4054
imp 4055 89
imp 4056 89
imp 247 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 3173
imp 4028 4066
imp 3058 4067
+ 894 51
+ 4069 1035
= 302 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 3999
+ 4070 1
= 4076 51
imp 4077 89
all 4078
imp 4079 89
imp 4080 191
imp 4081 89
imp 4075 4082
imp 4083 89
imp 4084 3307
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 2276
imp 4090 89
imp 4091 89
imp 1184 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
+ 1035 1156
= 169 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 286
all 4106
all 4107
s 3927
* 4109 5
s 4110
= 736 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 112
= 17 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
imp 4124 89
imp 4108 4125
imp 4126 89
imp 4127 89
imp 247 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
* 435 5
= 4137 1
imp 4136 4138
imp 4100 4139
imp 3219 4140
all 4141
+ 1035 51
+ 4143 1156
= 302 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 4071
+ 4144 1
= 4150 51
imp 4151 89
all 4152
imp 4153 89
imp 4154 191
imp 4155 89
imp 4149 4156
imp 4157 89
imp 4158 3477
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 2276
imp 4164 89
imp 4165 89
imp 2250 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
+ 1156 1119
= 169 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 286
all 4180
all 4181
s 4029
* 4183 5
s 4184
= 736 4185
imp 4186 89
all 4187
imp 4188 89
* 1 4185
+ 4190 112
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4189 4196
imp 4197 89
imp 4198 89
imp 4182 4199
imp 4200 89
imp 4201 89
imp 247 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 2312
imp 4174 4211
imp 1796 4212
all 4213
all 4214
+ 1156 51
+ 4216 590
= 302 4217
imp 4218 89
all 4219
imp 4220 89
+ 4143 583
= 302 4222
imp 4221 4223
+ 4217 1
= 4225 51
imp 4226 89
all 4227
imp 4228 89
imp 4229 191
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 2553
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 2276
imp 4239 89
imp 4240 89
imp 1094 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
+ 1119 761
= 169 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 286
all 4255
all 4256
+ 1035 583
s 4258
* 4259 5
s 4260
= 736 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 112
= 17 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 4274 89
imp 4257 4275
imp 4276 89
imp 4277 89
imp 247 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 2312
imp 4249 4287
imp 1503 4288
all 4289
all 4290
all 4291
spec 2850 127 3899
spec 4292 435 4293
spec 4215 112 4294
spec 4142 17 4295
spec 4068 1 4296
mp 2891 4297 3899
+ 127 894
= 302 4299
imp 4300 89
all 4301
imp 4302 89
+ 112 794
= 302 4304
imp 4303 4305
+ 4299 1
= 4307 51
imp 4308 89
all 4309
imp 4310 89
imp 4311 191
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 3146
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 3153
imp 4321 89
imp 4322 89
imp 2619 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
+ 127 51
+ 435 51
= 1 4333
= 4333 1
mp 2858 3899 3899
intro 4336
intro 4337
mp 2865 3899 4338
intro 4339
dne 4340
mp 2855 4341 3899
+ 1 435
= 2139 4343
spec 15 127 3899
spec 4344 51 4345
subst 4335 2856 583 4342 4346
refl 4332
law 4348
subst 4334 4332 583 4347 4349
subst 4331 583 4332 4350 3899
mp 3996 4298 4351
imp 582 286
all 4353
all 4354
* 369 5
s 4356
= 633 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4355 4371
imp 4372 89
imp 4373 89
imp 247 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
+ 127 435
+ 435 583
= 1 4384
+ 51 4383
= 4386 2997
+ 1 4384
= 4388 42
= 4384 17
imp 4389 4390
+ 583 590
+ 1 4392
= 4393 13
= 4392 5
imp 4394 4395
all 4396
spec 46 4383 3899
spec 4397 5 4398
spec 4391 51 4399
+ 51 4384
= 4401 1
= 1 3165
mp 2999 3899 3899
intro 4404
intro 4405
mp 3002 3899 4406
intro 4407
dne 4408
= 2184 2507
imp 4410 89
all 4411
imp 4412 89
= 3025 5
imp 4414 89
all 4415
imp 4416 89
imp 4417 315
imp 3021 4418
imp 108 315
imp 311 4420
all 4421
spec 125 51 3899
spec 4422 583 4423
spec 4419 2570 4424
mp 2855 4425 3899
= 2570 2570
spec 4411 435 3899
refl 2570
law 4429
mp 4427 4428 4430
intro 4431
mp 4413 4426 4432
mp 2660 4409 4433
refl 2997
law 4435
subst 4403 2997 2570 4434 4436
+ 1 583
= 4401 4438
= 1 590
= 1 3022
refl 2856
law 4442
subst 4441 2856 583 4342 4443
refl 583
law 4445
subst 4440 583 2856 4444 4446
+ 3022 583
= 1 4448
+ 2856 435
+ 3022 1
+ 51 2139
= 4451 4452
+ 2997 1
+ 51 8
= 4454 4455
all 4456
spec 23 51 3899
spec 4457 127 4458
spec 4453 435 4459
refl 4450
law 4461
subst 4449 4450 4386 4460 4462
subst 4439 2856 583 4447 4463
subst 4402 2570 2997 4437 4464
mp 4387 4400 4465
refl 4383
law 4467
subst 4385 4383 5 4466 4468
subst 4382 5 4383 4469 3899
mp 3963 4352 4470
intro 4471
intro 4472
intro 4473
intro 4474
intro 4475
intro 4476
gen 4477
gen 4478
gen 4479
gen 4480
gen 4481
gen 4482
gen 4483
mp 3017 3926 4484
intro 4485
+ 2816 1
= 4487 583
imp 4488 89
all 4489
imp 4490 89
imp 4491 191
= 1104 2507
imp 4493 89
all 4494
imp 4495 89
= 1109 2892
= 169 3706
imp 4498 89
all 4499
imp 4500 89
imp 4501 286
all 4502
all 4503
s 3390
* 4505 5
s 4506
= 902 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 435
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 4504 4521
imp 4522 89
imp 4523 89
imp 247 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 2046
imp 4533 89
imp 4534 89
imp 4497 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4496 4549
imp 4550 89
imp 4492 4551
imp 4552 89
imp 4553 2276
imp 4554 89
imp 4555 89
imp 1094 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
= 128 1686
imp 4565 89
all 4566
imp 4567 89
+ 112 127
= 4569 892
imp 4568 4570
= 2410 127
imp 4572 89
all 4573
imp 4574 89
imp 4575 1102
imp 4576 89
imp 4571 4577
imp 4578 89
= 2139 2570
imp 4580 89
all 4581
imp 4582 89
= 4383 1686
imp 4583 4584
= 2576 435
imp 4586 89
all 4587
imp 4588 89
imp 4589 3030
imp 4590 89
imp 4585 4591
imp 4592 89
= 2867 905
imp 4594 89
all 4595
imp 4596 89
+ 910 583
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 901 4606
imp 4607 89
imp 4608 89
imp 247 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
s 2502
+ 4618 1
= 4619 590
imp 4620 89
all 4621
imp 4622 89
imp 4623 191
= 2184 2502
imp 4625 89
all 4626
imp 4627 89
= 2189 3059
+ 2191 1111
= 169 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 286
all 4635
all 4636
s 3574
* 4638 5
s 4639
= 902 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 435
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4637 4654
imp 4655 89
imp 4656 89
imp 247 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 2253
imp 4666 89
imp 4667 89
imp 4629 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4628 4682
imp 4683 89
imp 4624 4684
imp 4685 89
imp 4686 2069
imp 4687 89
imp 4688 89
imp 1820 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 169 2892
imp 4698 89
all 4699
imp 4700 89
imp 4701 286
all 4702
all 4703
* 4618 5
s 4705
= 736 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 112
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
imp 4719 89
imp 4704 4720
imp 4721 89
imp 4722 89
imp 247 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 3004
imp 4697 4732
imp 4617 4733
imp 4593 4734
imp 4583 4735
= 4384 2570
imp 4496 4737
= 2662 583
imp 4739 89
all 4740
imp 4741 89
imp 4742 3191
imp 4743 89
imp 4738 4744
imp 4745 89
= 1097 1045
imp 4747 89
all 4748
imp 4749 89
+ 1050 590
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 4758 89
imp 1042 4759
imp 4760 89
imp 4761 89
imp 247 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
s 2808
+ 4771 1
= 4772 761
imp 4773 89
all 4774
imp 4775 89
imp 4776 191
= 3025 2808
imp 4778 89
all 4779
imp 4780 89
+ 1035 112
= 4782 3220
+ 2920 2191
= 169 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 286
all 4789
all 4790
s 3706
* 4792 5
s 4793
= 902 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 435
= 17 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
imp 4807 89
imp 4791 4808
imp 4809 89
imp 4810 89
imp 247 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 3573 1618
imp 4820 89
imp 4821 89
imp 4819 4822
imp 4823 89
imp 4824 89
imp 4783 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4781 4839
imp 4840 89
imp 4777 4841
imp 4842 89
imp 4843 2276
imp 4844 89
imp 4845 89
imp 1538 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
= 169 3059
imp 4855 89
all 4856
imp 4857 89
imp 4858 286
all 4859
all 4860
* 4771 5
s 4862
= 736 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 112
= 17 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
imp 4876 89
imp 4861 4877
imp 4878 89
imp 4879 89
imp 247 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
* 127 5
= 4889 1
imp 4888 4890
imp 4854 4891
imp 4770 4892
imp 4746 4893
imp 4496 4894
all 4895
= 4392 2507
imp 4628 4897
= 2510 590
imp 4899 89
all 4900
imp 4901 89
imp 4902 3360
imp 4903 89
imp 4898 4904
imp 4905 89
s 2892
+ 4907 1
= 4908 794
imp 4909 89
all 4910
imp 4911 89
imp 4912 191
= 2913 2892
imp 4914 89
all 4915
imp 4916 89
= 2918 3390
+ 3086 2920
= 169 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 286
all 4924
all 4925
s 4630
* 4927 5
s 4928
= 902 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 435
= 17 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
imp 4942 89
imp 4926 4943
imp 4944 89
imp 4945 89
imp 247 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 2955 1618
imp 4955 89
imp 4956 89
imp 4954 4957
imp 4958 89
imp 4959 89
imp 4918 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4917 4974
imp 4975 89
imp 4913 4976
imp 4977 89
imp 4978 2276
imp 4979 89
imp 4980 89
imp 2619 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
= 169 3220
imp 4990 89
all 4991
imp 4992 89
imp 4993 286
all 4994
all 4995
* 4907 5
s 4997
= 736 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 112
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
imp 5011 89
imp 4996 5012
imp 5013 89
imp 5014 89
imp 247 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 2312
imp 4989 5024
imp 1796 5025
imp 4906 5026
imp 4628 5027
all 5028
all 5029
= 1467 2502
imp 4781 5031
= 3331 761
imp 5033 89
all 5034
imp 5035 89
imp 5036 2149
imp 5037 89
imp 5032 5038
imp 5039 89
s 3059
+ 5041 1
= 5042 894
imp 5043 89
all 5044
imp 5045 89
imp 5046 191
= 3079 3059
imp 5048 89
all 5049
imp 5050 89
= 3084 3574
+ 3247 3086
= 169 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 286
all 5058
all 5059
s 4784
* 5061 5
s 5062
= 902 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 435
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
imp 5076 89
imp 5060 5077
imp 5078 89
imp 5079 89
imp 247 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 3121 1618
imp 5089 89
imp 5090 89
imp 5088 5091
imp 5092 89
imp 5093 89
imp 5052 5094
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
imp 5105 89
all 5106
imp 5107 89
imp 5051 5108
imp 5109 89
imp 5047 5110
imp 5111 89
imp 5112 2276
imp 5113 89
imp 5114 89
imp 1184 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 169 3390
imp 5124 89
all 5125
imp 5126 89
imp 5127 286
all 5128
all 5129
* 5041 5
s 5131
= 736 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 112
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5130 5146
imp 5147 89
imp 5148 89
imp 247 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 2312
imp 5123 5158
imp 2177 5159
imp 5040 5160
imp 4781 5161
all 5162
all 5163
all 5164
= 2139 2892
imp 5166 89
all 5167
imp 5168 89
= 892 2808
imp 5169 5170
= 2899 435
imp 5172 89
all 5173
imp 5174 89
imp 5175 2149
imp 5176 89
imp 5171 5177
imp 5178 89
s 3220
+ 5180 1
= 5181 590
imp 5182 89
all 5183
imp 5184 89
imp 5185 191
= 2184 3220
imp 5187 89
all 5188
imp 5189 89
= 2189 3706
+ 3417 3247
= 169 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 286
all 5197
all 5198
s 4919
* 5200 5
s 5201
= 902 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 435
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
imp 5215 89
imp 5199 5216
imp 5217 89
imp 5218 89
imp 247 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 2253
imp 5228 89
imp 5229 89
imp 5191 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5190 5244
imp 5245 89
imp 5186 5246
imp 5247 89
imp 5248 2276
imp 5249 89
imp 5250 89
imp 1820 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 169 3574
imp 5260 89
all 5261
imp 5262 89
imp 5263 286
all 5264
all 5265
* 5180 5
s 5267
= 736 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 112
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 5266 5282
imp 5283 89
imp 5284 89
imp 247 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 2312
imp 5259 5294
imp 2177 5295
imp 5179 5296
imp 5169 5297
all 5298
all 5299
all 5300
all 5301
spec 2322 892 3899
spec 5302 112 5303
spec 5165 127 5304
spec 5030 17 5305
spec 4896 5 5306
spec 4736 1 5307
spec 4566 127 3899
= 1 1686
spec 4344 112 4345
refl 892
law 5312
subst 5310 892 4569 5311 5313
mp 4570 5309 5314
intro 5315
mp 4568 5308 5316
imp 4583 4565
imp 4589 191
imp 5319 89
imp 5318 5320
imp 5321 89
imp 4565 5322
= 8 2570
= 25 2507
imp 5325 89
all 5326
imp 5327 89
imp 5328 5324
= 2662 17
imp 5330 89
all 5331
imp 5332 89
imp 5333 191
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5324 5337
all 5338
spec 2336 892 3899
spec 5339 112 5340
spec 5323 127 5341
mp 4570 5342 5314
mp 4579 5317 5343
mp 1258 5344 3899
+ 4333 127
= 302 5346
imp 5347 89
all 5348
imp 5349 89
+ 51 892
+ 4332 112
= 5351 5352
imp 5350 5353
+ 5346 1
= 5355 51
imp 5356 89
all 5357
imp 5358 89
= 892 0
imp 5359 5360
imp 5361 89
imp 5354 5362
imp 5363 89
+ 3997 761
= 302 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 2775
+ 5365 1
= 5371 51
imp 5372 89
all 5373
imp 5374 89
imp 5375 191
imp 5376 89
imp 5370 5377
imp 5378 89
= 7 761
imp 5380 89
all 5381
imp 5382 89
imp 5383 1461
= 4782 127
imp 3573 1544
imp 5386 89
imp 5387 89
imp 1258 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 4417 5405
imp 5406 89
imp 5384 5407
imp 5408 89
imp 5409 89
imp 5379 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 2069
imp 5416 89
imp 5417 89
imp 1820 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
+ 583 51
+ 5427 435
= 302 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 5347
+ 5428 1
= 5434 51
imp 5435 89
all 5436
imp 5437 89
imp 5438 191
imp 5439 89
imp 5433 5440
imp 5441 89
= 736 590
imp 5443 89
all 5444
imp 5445 89
imp 5446 191
= 2184 112
imp 5448 89
all 5449
imp 5450 89
= 2189 583
imp 1070 2253
imp 5453 89
imp 5454 89
imp 5452 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5451 5469
imp 5470 89
imp 5447 5471
imp 5472 89
imp 5473 2069
imp 5474 89
imp 5475 89
imp 1820 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5442 5484
imp 5426 5485
+ 4069 794
= 302 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 5366
+ 5487 1
= 5493 51
imp 5494 89
all 5495
imp 5496 89
imp 5497 191
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 2980
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 2276
imp 5507 89
imp 5508 89
imp 1538 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 2781 89
all 5518
imp 5519 89
imp 5520 5429
+ 2780 1
= 5522 51
imp 5523 89
all 5524
imp 5525 89
imp 5526 191
imp 5527 89
imp 5521 5528
imp 5529 89
= 736 761
imp 5531 89
all 5532
imp 5533 89
imp 5534 191
= 3025 112
imp 5536 89
all 5537
imp 5538 89
= 4782 583
imp 1070 4822
imp 5541 89
imp 5542 89
imp 5540 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5539 5557
imp 5558 89
imp 5535 5559
imp 5560 89
imp 5561 2276
imp 5562 89
imp 5563 89
imp 1538 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5530 5572
imp 5517 5573
all 5574
imp 4223 89
all 5576
imp 5577 89
+ 4069 435
= 302 5579
imp 5578 5580
+ 4222 1
= 5582 51
imp 5583 89
all 5584
imp 5585 89
imp 5586 191
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 2705
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 2276
imp 5596 89
imp 5597 89
imp 965 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
+ 2773 112
= 302 5607
imp 5608 89
all 5609
imp 5610 89
+ 2779 17
= 302 5612
imp 5611 5613
+ 5607 1
= 5615 51
imp 5616 89
all 5617
imp 5618 89
imp 5619 191
imp 5620 89
imp 5614 5621
imp 5622 89
imp 5623 2766
imp 5606 5624
all 5625
all 5626
spec 2771 4332 3899
spec 5627 112 5628
spec 5575 5 5629
spec 5486 892 5630
mp 2807 5631 3899
imp 5347 5442
= 8 5428
= 25 2780
imp 5635 89
all 5636
imp 5637 89
imp 5638 5634
= 5522 17
imp 5640 89
all 5641
imp 5642 89
imp 5643 191
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5634 5647
all 5648
spec 2336 5352 3899
spec 5649 51 5650
spec 5633 892 5651
+ 51 1686
= 5653 1
+ 51 4569
= 1 5346
= 5346 1
+ 2856 112
+ 3022 127
= 5659 1
= 5653 302
refl 5351
law 5662
subst 5661 892 4569 5311 5663
spec 4453 112 4459
subst 5660 5351 5655 5664 5665
+ 1 127
= 5346 5667
refl 5352
law 5669
subst 5668 4332 2856 4346 5670
subst 5657 5658 5655 5666 5671
subst 5656 5352 5655 5672 5670
subst 5654 5655 5352 5673 5664
mp 5353 5652 5674
mp 5364 5632 5675
mp 4564 5345 5676
mp 2843 5677 3899
intro 5678
intro 5679
intro 5680
gen 5681
gen 5682
gen 5683
gen 5684
gen 5685
mp 2851 4486 5686
intro 5687
imp 999 89
all 5689
spec 888 17 3899
= 633 583
imp 5692 89
all 5693
imp 5694 89
imp 5695 191
= 1104 127
imp 5697 89
all 5698
imp 5699 89
= 1109 590
imp 1796 2046
imp 5702 89
imp 5703 89
imp 5701 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5700 5718
imp 5719 89
imp 5696 5720
imp 5721 89
imp 5722 2069
imp 5723 89
imp 5724 89
imp 1094 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 2710 89
all 5734
= 302 2594
imp 5736 89
all 5737
imp 5738 89
+ 590 17
= 302 5740
imp 5739 5741
+ 2594 1
= 5743 51
imp 5744 89
all 5745
imp 5746 89
imp 5747 191
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 2377
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
spec 2386 127 3899
spec 5759 112 5760
= 902 590
imp 5762 89
all 5763
imp 5764 89
imp 5765 191
= 2184 435
imp 5767 89
all 5768
imp 5769 89
= 2189 761
imp 1503 2253
imp 5772 89
imp 5773 89
imp 5771 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5770 5788
imp 5789 89
imp 5766 5790
imp 5791 89
imp 5792 3153
imp 5793 89
imp 5794 89
imp 1820 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 127 70
imp 5804 89
imp 5722 5805
imp 5806 89
imp 5807 89
imp 930 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
spec 5801 5 3899
spec 5811 1 3899
mp 965 3899 3899
= 3165 1686
imp 2574 5817
imp 2580 2423
imp 5819 89
imp 5818 5820
imp 5821 89
imp 2522 2423
imp 2250 2431
imp 5824 89
imp 5825 89
imp 1258 5826
imp 5827 89
imp 5828 89
imp 2528 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 2527 5843
imp 5844 89
imp 5823 5845
imp 5846 89
imp 5847 89
imp 2518 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 2670 2704
imp 5853 5854
imp 3328 2503
imp 3335 191
imp 5857 89
imp 5856 5858
imp 5859 89
imp 5383 2423
imp 3573 2431
imp 5862 89
imp 5863 89
imp 1258 5864
imp 5865 89
imp 5866 89
imp 5385 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 4417 5881
imp 5882 89
imp 5861 5883
imp 5884 89
imp 5885 89
imp 5860 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 2518 2552
imp 5891 5892
all 5893
+ 894 127
= 302 5895
imp 5896 89
all 5897
imp 5898 89
= 302 1109
imp 5899 5900
+ 5895 1
= 5902 51
imp 5903 89
all 5904
imp 5905 89
imp 5906 191
imp 5907 89
imp 5901 5908
imp 5909 89
imp 5910 2456
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5900 89
all 5916
imp 5917 89
+ 761 17
= 302 5919
imp 5918 5920
+ 1109 1
= 5922 51
imp 5923 89
all 5924
imp 5925 89
imp 5926 191
imp 5927 89
imp 5921 5928
imp 5929 89
imp 5930 2376
imp 5915 5931
all 5932
all 5933
spec 2466 435 3899
spec 5934 127 5935
spec 5894 1 5936
spec 5855 17 5937
mp 2710 5938 3899
mp 5822 5939 3899
mp 2755 3899 5940
imp 5860 5410
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 3153
imp 5947 89
imp 5948 89
imp 1820 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 2985 3314
imp 5958 89
imp 5959 89
imp 1538 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 2558 5804
imp 930 5969
imp 5968 5970
= 590 59
imp 5972 89
imp 3151 5973
imp 5974 89
imp 5975 89
imp 2619 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5946 3152
imp 1820 5985
imp 5984 5986
all 5987
imp 3312 2069
imp 5989 89
imp 5990 89
imp 1184 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 2985 2130
imp 1538 6000
imp 5999 6001
all 6002
all 6003
+ 1119 590
= 302 6005
imp 6006 89
all 6007
imp 6008 89
+ 1156 583
= 302 6010
imp 6009 6011
+ 6005 1
= 6013 51
imp 6014 89
all 6015
imp 6016 89
imp 6017 191
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 2553
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 2069
imp 6027 89
imp 6028 89
imp 1094 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
+ 1035 435
= 302 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 5896
+ 6038 1
= 6044 51
imp 6045 89
all 6046
imp 6047 89
imp 6048 191
imp 6049 89
imp 6043 6050
imp 6051 89
imp 6052 2644
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 2130
imp 2104 6058
imp 6037 6059
all 6060
all 6061
all 6062
spec 2656 435 3899
spec 6063 127 6064
spec 6004 112 6065
spec 5988 5 6066
spec 5971 1 6067
mp 5957 6068 3899
mp 965 6069 3899
mp 2710 6070 3899
mp 2275 5941 6071
intro 6072
mp 2757 5816 6073
intro 6074
mp 2760 5815 6075
intro 6076
mp 5813 5814 6077
intro 6078
mp 5803 3899 6079
intro 6080
gen 6081
mp 5735 5761 6082
intro 6083
dne 6084
mp 5733 3899 6085
intro 6086
gen 6087
mp 5690 5691 6088
intro 6089
dne 6090
intro 6091
intro 6092
gen 6093
gen 6094
gen 6095
gen 6096
mp 2772 5688 6097
intro 6098
= 112 69
= 127 419
= 435 1
= 64 3172
= 1 17
= 736 1045
imp 6105 89
all 6106
imp 6107 89
+ 1050 112
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
imp 1042 6117
imp 6118 89
imp 6119 89
imp 247 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
= 17 1
imp 6128 6129
imp 1070 6130
= 736 1513
imp 6132 89
all 6133
imp 6134 89
+ 1518 112
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 89
imp 1510 6144
imp 6145 89
imp 6146 89
imp 247 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 104
imp 1538 6156
all 6157
spec 1441 435 3899
spec 6158 5 6159
spec 6131 112 6160
mp 1094 6161 3899
mp 4617 6162 3899
refl 5
law 6164
subst 6104 5 112 6163 6165
* 127 1
= 6167 3172
= 1 5
imp 2522 2149
* 59 590
= 6171 17
imp 6172 89
imp 999 6173
imp 6174 89
imp 6175 89
imp 2250 6176
imp 6177 89
imp 6178 89
imp 1258 6179
imp 6180 89
imp 6181 89
imp 2528 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 2527 6196
imp 6197 89
imp 6170 6198
imp 6199 89
imp 6200 89
imp 2518 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 5946 104
imp 5891 6207
imp 2911 2423
imp 2955 2431
imp 6210 89
imp 6211 89
imp 1258 6212
imp 6213 89
imp 6214 89
imp 2919 6215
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
imp 6226 89
all 6227
imp 6228 89
imp 2917 6229
imp 6230 89
imp 6209 6231
imp 6232 89
imp 6233 89
imp 2907 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 2985 104
imp 6239 6240
all 6241
+ 1035 127
= 302 6243
imp 6244 89
all 6245
imp 6246 89
= 302 2189
imp 6247 6248
+ 6243 1
= 6250 51
imp 6251 89
all 6252
imp 6253 89
imp 6254 191
imp 6255 89
imp 6249 6256
imp 6257 89
imp 6258 2456
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6258 2490
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 104
imp 6263 6269
all 6270
all 6271
spec 2500 583 3899
spec 6272 435 6273
spec 6242 1 6274
spec 6208 17 6275
mp 2558 6276 3899
mp 6206 6277 3899
refl 1
law 6279
subst 6169 1 17 6278 6280
refl 419
law 6282
subst 6168 17 1 6281 6283
subst 6103 112 5 6166 6284
subst 6102 59 419 6285 3899
intro 6286
mp 2068 3899 3899
intro 6288
intro 6289
mp 2559 3899 6290
intro 6291
dne 6292
mp 2068 6287 6293
intro 6294
mp 2558 3899 3899
intro 6296
intro 6297
mp 2559 3899 6298
intro 6299
dne 6300
mp 2558 6295 6301
intro 6302
mp 2560 3899 3899
intro 6304
intro 6305
mp 2562 3899 6306
intro 6307
dne 6308
mp 2560 6303 6309
intro 6310
mp 1094 3899 3899
intro 6312
intro 6313
mp 2562 3899 6314
intro 6315
dne 6316
mp 1094 6311 6317
intro 6318
mp 2563 6319 3899
mp 6101 3899 6320
intro 6321
gen 6322
mp 2565 3899 6323
intro 6324
dne 6325
mp 6100 3899 6326
intro 6327
gen 6328
mp 2568 3899 6329
intro 6330
dne 6331
intro 6332
intro 6333
intro 6334
gen 6335
gen 6336
gen 6337
gen 6338
gen 6339
mp 2657 6099 6340
intro 6341
imp 582 2149
= 2139 17
imp 6344 89
all 6345
imp 6346 89
= 2594 435
imp 2619 6176
imp 6349 89
imp 6350 89
imp 930 6351
imp 6352 89
imp 6353 89
imp 6348 6354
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
imp 6365 89
all 6366
imp 6367 89
imp 6347 6368
imp 6369 89
imp 6343 6370
imp 6371 89
imp 582 191
imp 930 2734
imp 6374 89
imp 6375 89
imp 6348 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6347 6390
imp 6391 89
imp 6373 6392
imp 6393 89
= 112 1
imp 6394 6395
imp 6372 6396
= 736 583
imp 6398 89
all 6399
imp 6400 89
imp 6401 1461
= 1104 112
imp 6403 89
all 6404
imp 6405 89
= 1109 583
imp 1070 2683
imp 6408 89
imp 6409 89
imp 6407 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6406 6424
imp 6425 89
imp 6402 6426
imp 6427 89
imp 6401 191
imp 1070 2046
imp 6430 89
imp 6431 89
imp 6407 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6406 6446
imp 6447 89
imp 6429 6448
imp 6449 89
imp 6450 104
imp 6428 6451
all 6452
spec 1874 1 3899
spec 1873 112 6454
spec 6453 17 6455
spec 6397 5 6456
mp 2455 6457 3899
imp 2588 2423
imp 2619 2431
imp 6460 89
imp 6461 89
imp 1258 6462
imp 6463 89
imp 6464 89
imp 2595 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 2593 6479
imp 6480 89
imp 6459 6481
imp 6482 89
imp 6483 89
imp 2584 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 2674 2149
imp 1184 6176
imp 6491 89
imp 6492 89
imp 1258 6493
imp 6494 89
imp 6495 89
imp 2680 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 2679 6510
imp 6511 89
imp 6490 6512
imp 6513 89
imp 6514 89
imp 2670 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 2584 6483
imp 6520 6521
all 5855
+ 794 127
= 302 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 5736
+ 6524 1
= 6530 51
imp 6531 89
all 6532
imp 6533 89
imp 6534 191
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6538 2456
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 5751 2376
imp 6543 6544
all 6545
all 6546
spec 2466 127 3899
spec 6547 112 6548
spec 6523 5 6549
spec 6522 1 6550
mp 6489 6551 3899
mp 2418 6552 3899
mp 2489 6458 6553
intro 6554
mp 2455 3899 3899
intro 6556
intro 6557
mp 2457 3899 6558
intro 6559
dne 6560
mp 2455 6555 6561
intro 6562
mp 2418 3899 3899
intro 6564
intro 6565
mp 2457 3899 6566
intro 6567
dne 6568
mp 2418 6563 6569
intro 6570
mp 2458 6571 3899
mp 37 3899 6572
intro 6573
gen 6574
mp 2460 3899 6575
intro 6576
dne 6577
intro 6578
intro 6579
gen 6580
gen 6581
gen 6582
gen 6583
mp 2501 6342 6584
intro 6585
= 169 127
imp 6587 89
all 6588
imp 6589 89
imp 6590 2423
= 128 17
imp 6592 89
all 6593
imp 6594 89
= 1467 435
imp 930 2434
imp 6597 89
imp 6598 89
imp 6596 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6595 6613
imp 6614 89
imp 6591 6615
imp 6616 89
imp 2588 2149
imp 1258 6351
imp 6619 89
imp 6620 89
imp 2595 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 2593 6635
imp 6636 89
imp 6618 6637
imp 6638 89
= 2997 892
imp 2408 6640
imp 2414 1461
imp 6642 89
imp 6641 6643
imp 6644 89
= 2997 1686
imp 2574 6646
imp 2580 1461
imp 6648 89
imp 6647 6649
imp 6650 89
imp 2584 104
imp 6651 6652
imp 2670 104
imp 3003 6654
all 6655
= 113 2502
imp 6657 89
all 6658
imp 6659 89
= 18 2507
imp 6660 6661
= 2510 112
imp 6663 89
all 6664
imp 6665 89
imp 6666 1461
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6660 5325
imp 6666 191
imp 6672 89
imp 6671 6673
imp 6674 89
imp 6675 104
imp 6670 6676
all 6677
all 6678
spec 2403 892 3899
spec 6679 51 6680
spec 6656 1 6681
spec 6653 5 6682
mp 2418 6683 3899
mp 6645 6684 3899
subst 6639 1 5 6685 3899
intro 6686
mp 2455 6687 6561
intro 6688
mp 2418 6689 6569
intro 6690
mp 2458 6691 3899
mp 6617 3899 6692
intro 6693
gen 6694
mp 2460 3899 6695
intro 6696
dne 6697
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
mp 2467 6586 6704
intro 6705
imp 132 89
= 18 25
+ 1 112
= 6709 13
= 112 5
imp 6710 6711
all 6712
spec 46 5 3899
spec 6713 1 6714
spec 44 17 6715
= 2342 1
= 1 135
mp 2394 3899 3899
intro 6719
intro 6720
mp 2397 3899 6721
intro 6722
dne 6723
imp 2593 89
= 8 435
imp 6726 89
all 6727
imp 6728 89
imp 6725 6729
spec 206 112 3899
spec 6730 17 6731
mp 6707 6732 3899
mp 1770 6724 6733
refl 25
law 6735
subst 6718 25 112 6734 6736
mp 2389 3899 3899
intro 6738
intro 6739
mp 2392 3899 6740
intro 6741
dne 6742
mp 1770 6743 6733
subst 6717 112 25 6737 6744
mp 6708 6716 6745
mp 104 3899 6746
intro 6747
mp 2395 3899 3899
intro 6749
intro 6750
mp 2397 3899 6751
intro 6752
dne 6753
mp 132 6754 3899
subst 6169 1 0 6755 6280
mp 2390 3899 3899
intro 6757
intro 6758
mp 2392 3899 6759
intro 6760
dne 6761
mp 132 6762 3899
subst 6129 0 1 6756 6763
mp 104 3899 6764
intro 6765
mp 6707 6748 6766
intro 6767
dne 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
gen 6774
mp 2404 6706 6775
intro 6776
imp 2343 89
all 6778
imp 6779 89
= 302 18
imp 6780 6781
+ 2342 1
= 6783 51
imp 6784 89
all 6785
imp 6786 89
imp 6787 191
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6791 89
all 6792
= 25 892
imp 6794 89
all 6795
imp 6796 89
= 8 2342
imp 6797 6798
= 2345 17
imp 6800 89
all 6801
imp 6802 89
imp 6803 191
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
spec 2332 8 3899
spec 6810 51 6811
imp 2495 89
all 6813
imp 6814 89
imp 811 191
= 1771 435
imp 930 1848
imp 6818 89
imp 6819 89
imp 6817 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 117 6834
imp 6835 89
imp 6816 6836
imp 6837 89
imp 6838 89
all 6839
spec 2041 1 3899
spec 2040 5 6841
imp 2649 89
all 6843
imp 6844 89
spec 6843 1 3899
= 2997 2342
imp 2341 6847
imp 2349 1461
imp 6849 89
imp 6848 6850
imp 6851 89
imp 6852 6839
imp 6853 89
spec 2493 5 3899
mp 6852 3899 3899
mp 6838 6856 3899
intro 6857
mp 6854 6855 6858
intro 6859
mp 2495 6846 6860
intro 6861
mp 6845 3899 6862
intro 6863
gen 6864
mp 6840 6842 6865
intro 6866
dne 6867
mp 6815 3899 6868
intro 6869
gen 6870
mp 6793 6812 6871
intro 6872
dne 6873
gen 6874
gen 6875
mp 2387 6777 6876
intro 6877
imp 2398 89
all 6879
= 25 435
imp 6881 89
all 6882
imp 6883 89
imp 6884 431
imp 6347 191
imp 6886 89
imp 6885 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
spec 2332 17 3899
spec 6892 5 6893
imp 1466 1767
= 2139 127
imp 6896 89
all 6897
imp 6898 89
imp 6899 191
imp 6900 89
imp 6895 6901
imp 6902 89
= 25 18
= 13 42
= 5 17
imp 6905 6906
spec 46 1 3899
spec 45 5 6908
spec 6907 17 6909
= 135 1
= 1 2342
refl 18
law 6913
subst 6912 18 112 3899 6914
spec 1768 5 3899
mp 2388 6916 3899
intro 6917
mp 1770 6724 6918
subst 6911 112 18 6915 6919
mp 6904 6910 6920
subst 6903 1 5 6921 3899
mp 2393 3899 6922
intro 6923
gen 6924
mp 6880 6894 6925
intro 6926
dne 6927
intro 6928
gen 6929
gen 6930
gen 6931
mp 2337 6878 6932
intro 6933
imp 358 350
spec 206 5 3899
spec 6935 1 6936
mp 200 6937 3899
imp 6880 89
spec 6879 1 3899
intro 3899
mp 2324 3899 6941
mp 117 3899 3899
intro 6943
dne 6944
intro 6945
mp 2325 6942 6946
intro 6947
mp 2328 6940 6948
intro 6949
mp 6939 3899 6950
intro 6951
gen 6952
mp 203 6938 6953
intro 6954
dne 6955
mp 2331 3899 6956
intro 6957
+ 1 0
= 6959 5
imp 204 6960
imp 108 890
imp 6962 89
imp 6961 6963
imp 6964 89
spec 2329 0 3899
+ 5 0
= 6967 1
spec 214 1 3899
spec 213 5 6969
mp 204 6970 3899
mp 108 6971 3899
add0 1
law 6973
subst 6968 1 5 6972 6974
intro 6975
mp 6961 3899 6976
refl 0
law 6978
intro 6979
mp 6962 6977 6980
intro 6981
mp 6965 6966 6982
intro 6983
mp 2331 3899 6984
intro 6985
mp 200 6958 6986
intro 6987
dne 6988
gen 6989
gen 6990
mp 2333 6934 6991
intro 6992
imp 2311 89
all 6994
spec 888 127 3899
= 419 5
imp 2274 89
all 6998
= 3365 17
imp 7000 89
all 7001
imp 7002 89
imp 7003 191
= 25 794
imp 7005 89
all 7006
imp 7007 89
= 1033 1156
= 902 2930
imp 7010 89
all 7011
imp 7012 89
+ 2935 435
= 17 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7013 7019
imp 7020 89
imp 7021 89
imp 2927 7022
imp 7023 89
imp 7024 89
imp 247 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 1735
imp 7034 89
imp 7035 89
imp 7009 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7008 7050
imp 7051 89
imp 7004 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
spec 2041 583 3899
spec 7057 435 7058
= 3172 17
* 5 127
* 7061 1
= 2570 590
= 3365 761
imp 7064 89
all 7065
imp 7066 89
imp 7067 1461
= 3025 794
imp 7069 89
all 7070
imp 7071 89
= 4782 1156
imp 7033 5388
imp 7074 89
imp 7075 89
imp 7073 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7072 7090
imp 7091 89
imp 7068 7092
imp 7093 89
= 2507 761
* 70 5
= 7096 112
imp 6128 7097
imp 1796 7098
imp 3549 7099
imp 7095 7100
imp 7094 7101
+ 1511 1
= 7103 794
imp 7104 89
all 7105
imp 7106 89
imp 7107 2423
= 2913 894
imp 7109 89
all 7110
imp 7111 89
= 2918 1119
= 902 3096
imp 7114 89
all 7115
imp 7116 89
+ 3101 435
= 17 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
imp 7125 89
imp 3093 7126
imp 7127 89
imp 7128 89
imp 247 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 6212
imp 7138 89
imp 7139 89
imp 7113 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7112 7154
imp 7155 89
imp 7108 7156
imp 7157 89
= 2502 794
= 1097 1159
imp 7160 89
all 7161
imp 7162 89
+ 1164 590
= 17 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
imp 7171 89
imp 1155 7172
imp 7173 89
imp 7174 89
imp 247 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
* 59 17
= 7184 127
imp 6155 7185
imp 2619 7186
imp 7183 7187
imp 7159 7188
imp 7158 7189
all 7190
+ 1476 1
= 7192 894
imp 7193 89
all 7194
imp 7195 89
imp 7196 2149
= 3079 1035
imp 7198 89
all 7199
imp 7200 89
= 3084 1148
= 902 3257
imp 7203 89
all 7204
imp 7205 89
+ 3262 435
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 89
imp 3254 7215
imp 7216 89
imp 7217 89
imp 247 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 3121 6176
imp 7227 89
imp 7228 89
imp 7226 7229
imp 7230 89
imp 7231 89
imp 7202 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7201 7246
imp 7247 89
imp 7197 7248
imp 7249 89
= 2808 894
= 736 1478
imp 7252 89
all 7253
imp 7254 89
+ 1483 112
= 17 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
imp 7263 89
imp 1475 7264
imp 7265 89
imp 7266 89
imp 247 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
* 59 112
= 7276 17
imp 7275 7277
imp 1184 7278
imp 1147 7279
imp 7251 7280
imp 7250 7281
all 7282
all 7283
+ 1157 1
= 7285 1035
imp 7286 89
all 7287
imp 7288 89
imp 7289 1102
= 3240 1156
imp 7291 89
all 7292
imp 7293 89
= 3245 1111
= 902 3427
imp 7296 89
all 7297
imp 7298 89
+ 3432 435
= 17 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
imp 7307 89
imp 3424 7308
imp 7309 89
imp 7310 89
imp 247 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 3282 1190
imp 7320 89
imp 7321 89
imp 7319 7322
imp 7323 89
imp 7324 89
imp 7295 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7294 7339
imp 7340 89
imp 7290 7341
imp 7342 89
imp 2250 1443
imp 2226 7344
imp 2190 7345
imp 7343 7346
all 7347
all 7348
all 7349
+ 1120 1
= 7351 1156
imp 7352 89
all 7353
imp 7354 89
imp 7355 1102
= 3410 1119
imp 7357 89
all 7358
imp 7359 89
= 3415 2191
= 902 3611
imp 7362 89
all 7363
imp 7364 89
+ 3616 435
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 3608 7374
imp 7375 89
imp 7376 89
imp 247 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 3452 1190
imp 7386 89
imp 7387 89
imp 7385 7388
imp 7389 89
imp 7390 89
imp 7361 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7360 7405
imp 7406 89
imp 7356 7407
imp 7408 89
imp 3573 1443
imp 7033 7410
imp 7073 7411
imp 7409 7412
all 7413
all 7414
all 7415
all 7416
+ 2199 1
= 7418 583
imp 7419 89
all 7420
imp 7421 89
imp 7422 1102
= 1104 1148
imp 7424 89
all 7425
imp 7426 89
= 1109 2920
= 902 3743
imp 7429 89
all 7430
imp 7431 89
+ 3748 435
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 89
imp 3740 7441
imp 7442 89
imp 7443 89
imp 247 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 1193
imp 7453 89
imp 7454 89
imp 7428 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7427 7469
imp 7470 89
imp 7423 7471
imp 7472 89
= 1033 1119
imp 7137 1444
imp 7474 7475
imp 7473 7476
all 7477
all 7478
all 7479
all 7480
all 7481
spec 1453 590 3899
spec 7482 583 7483
spec 7417 1 7484
spec 7350 435 7485
spec 7284 17 7486
spec 7191 5 7487
spec 7102 127 7488
mp 2274 7489 3899
imp 2188 7063
= 3025 590
imp 7492 89
all 7493
imp 7494 89
imp 7495 3030
imp 7496 89
imp 7491 7497
mp 7491 3899 3899
intro 7499
intro 7500
mp 7498 3899 7501
intro 7502
dne 7503
mp 2188 7504 3899
mp 7063 7490 7505
mp 1796 7506 3899
mp 1820 7507 3899
mp 3058 7508 3899
* 435 1
* 17 435
* 7511 5
= 7510 7512
= 1 127
imp 7107 191
imp 7137 4957
imp 7516 89
imp 7517 89
imp 7113 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7112 7532
imp 7533 89
imp 7515 7534
imp 7535 89
imp 7536 3153
imp 7537 89
imp 7538 89
imp 2619 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7196 191
imp 7226 5091
imp 7549 89
imp 7550 89
imp 7202 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7201 7565
imp 7566 89
imp 7548 7567
imp 7568 89
imp 7569 3314
imp 7570 89
imp 7571 89
imp 1184 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7067 191
imp 7033 4822
imp 7582 89
imp 7583 89
imp 7073 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7072 7598
imp 7599 89
imp 7581 7600
imp 7601 89
imp 7602 5804
imp 1796 7603
imp 7580 7604
imp 7289 191
imp 3282 1618
imp 7607 89
imp 7608 89
imp 7319 7609
imp 7610 89
imp 7611 89
imp 7295 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7294 7626
imp 7627 89
imp 7606 7628
imp 7629 89
imp 7630 5973
imp 7631 89
imp 7632 89
imp 2250 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7536 3152
imp 2619 7642
imp 7641 7643
all 7644
imp 7355 191
imp 3452 1618
imp 7647 89
imp 7648 89
imp 7385 7649
imp 7650 89
imp 7651 89
imp 7361 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7360 7666
imp 7667 89
imp 7646 7668
imp 7669 89
imp 7670 2069
imp 7671 89
imp 7672 89
imp 3573 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7569 2130
imp 1184 7682
imp 7681 7683
all 7684
all 7685
imp 7422 191
imp 7452 2046
imp 7688 89
imp 7689 89
imp 7428 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7427 7704
imp 7705 89
imp 7687 7706
imp 7707 89
imp 7708 2069
imp 7709 89
imp 7710 89
imp 1094 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
= 7285 127
imp 7720 89
all 7721
imp 7722 89
imp 7723 191
= 128 1156
imp 7725 89
all 7726
imp 7727 89
= 1467 1111
imp 7319 2108
imp 7730 89
imp 7731 89
imp 7729 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7728 7746
imp 7747 89
imp 7724 7748
imp 7749 89
imp 7750 2130
imp 2104 7751
imp 7719 7752
all 7753
all 7754
all 7755
spec 2137 590 3899
spec 7756 583 7757
spec 7686 112 7758
spec 7645 5 7759
spec 7605 1 7760
mp 7547 7761 3899
mp 1820 7762 3899
mp 2274 7763 3899
refl 112
law 7765
subst 7514 112 59 7764 7766
* 435 69
= 7768 1
* 1 7061
= 1 7512
= 7512 1
* 1 127
* 5 7773
* 5 435
* 17 7775
= 7776 1
* 64 127
* 5 17
* 7779 1
* 5 70
= 7780 7781
spec 86 1 3899
spec 85 5 7783
spec 7782 127 7784
* 69 435
* 1 435
= 7786 7787
* 1 17
= 70 7789
spec 66 5 3899
spec 7790 1 7791
refl 1095
law 7793
subst 7788 59 64 7792 7794
= 1 7786
* 148 1
* 112 59
= 7797 7798
all 7799
spec 86 5 3899
spec 7800 1 7801
spec 84 127 7802
subst 7796 1095 7774 7803 7794
subst 7777 1095 7778 7795 7804
subst 7777 7778 7770 7785 7805
* 5 6167
* 17 4137
= 7808 70
= 7510 7787
spec 66 127 3899
spec 7810 1 7811
refl 7807
law 7813
subst 7809 6167 7773 7812 7814
* 7511 1
* 17 7510
= 7816 7817
spec 7800 127 7801
spec 7818 1 7819
subst 7772 7807 7774 7815 7820
subst 7772 7774 7770 7806 7821
refl 7062
law 7823
subst 7771 7062 7770 7822 7824
* 127 64
* 435 7779
= 7827 1
* 1 4889
* 435 17
* 5 7830
= 7831 59
spec 7810 5 7811
refl 7829
law 7834
subst 7832 4889 7061 7833 7835
* 7773 5
* 7775 1
* 5 7510
= 7838 7839
spec 85 127 7783
spec 7840 5 7841
* 6167 5
* 4137 17
= 7844 7789
refl 7843
law 7846
subst 7845 6167 7773 7812 7847
= 1 7844
* 4137 1
* 435 59
= 7850 7851
* 583 5
* 7853 1
* 583 59
= 7854 7855
all 7856
spec 86 127 3899
spec 7857 1 7858
spec 7852 5 7859
subst 7849 7843 7826 7860 7847
subst 7828 7843 7837 7848 7861
subst 7828 7837 7829 7842 7862
subst 7828 7829 7770 7836 7863
= 7768 7510
* 127 59
refl 7866
law 7867
subst 7865 59 64 7792 7868
subst 7769 7826 7770 7864 7869
subst 7769 7770 7062 7825 7870
subst 7513 59 112 7767 7871
subst 3341 7062 17 7509 7872
mp 7060 3899 7873
intro 7874
gen 7875
mp 6999 7059 7876
intro 7877
dne 7878
mp 6997 3899 7879
intro 7880
gen 7881
mp 6995 6996 7882
intro 7883
dne 7884
intro 7885
intro 7886
intro 7887
intro 7888
intro 7889
gen 7890
gen 7891
gen 7892
gen 7893
gen 7894
gen 7895
mp 2323 6993 7896
intro 7897
imp 1101 2423
imp 1184 2431
imp 7900 89
imp 7901 89
imp 1147 7902
imp 7903 89
imp 7904 89
imp 1110 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 1108 7919
imp 7920 89
imp 7899 7921
imp 7922 89
imp 2182 1461
imp 2226 2531
imp 7925 89
imp 7926 89
imp 2190 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 2188 7941
imp 7942 89
imp 7924 7943
imp 7944 89
imp 2274 104
imp 7945 7946
imp 7602 104
imp 7094 7948
all 7949
= 7103 112
imp 7951 89
all 7952
imp 7953 89
imp 7954 1461
= 113 894
imp 7956 89
all 7957
imp 7958 89
= 1771 1119
imp 7137 1823
imp 7961 89
imp 7962 89
imp 7960 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7959 7977
imp 7978 89
imp 7955 7979
imp 7980 89
imp 7954 191
imp 7137 1848
imp 7983 89
imp 7984 89
imp 7960 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7959 7999
imp 8000 89
imp 7982 8001
imp 8002 89
imp 8003 104
imp 7981 8004
all 8005
all 8006
spec 1874 583 3899
spec 8007 435 8008
spec 7950 1 8009
spec 7947 17 8010
mp 2067 8011 3899
mp 7923 8012 3899
subst 6169 1 17 8013 6280
subst 6168 17 1 8014 6283
subst 6103 112 5 6166 8015
subst 6102 59 419 8016 3899
intro 8017
mp 2070 3899 6290
intro 8019
dne 8020
mp 2068 8018 8021
intro 8022
mp 2067 3899 3899
intro 8024
intro 8025
mp 2070 3899 8026
intro 8027
dne 8028
mp 2067 8023 8029
intro 8030
mp 2071 3899 3899
intro 8032
intro 8033
mp 2073 3899 8034
intro 8035
dne 8036
mp 2071 8031 8037
intro 8038
mp 2073 3899 6314
intro 8040
dne 8041
mp 1094 8039 8042
intro 8043
mp 2074 8044 3899
mp 6101 3899 8045
intro 8046
gen 8047
mp 2076 3899 8048
intro 8049
dne 8050
mp 6100 3899 8051
intro 8052
gen 8053
mp 2079 3899 8054
intro 8055
dne 8056
intro 8057
intro 8058
intro 8059
gen 8060
gen 8061
gen 8062
gen 8063
gen 8064
mp 2138 7898 8065
intro 8066
s 369
+ 8068 1
= 8069 17
imp 8070 89
all 8071
imp 8072 89
imp 8073 191
= 25 369
imp 8075 89
all 8076
imp 8077 89
= 1033 844
= 902 1923
imp 8080 89
all 8081
imp 8082 89
+ 1928 435
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 1920 8092
imp 8093 89
imp 8094 89
imp 247 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 1735
imp 8104 89
imp 8105 89
imp 8079 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8078 8120
imp 8121 89
imp 8074 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
all 8127
imp 2041 8128
all 8129
imp 311 191
= 25 0
imp 8132 89
all 8133
imp 8134 89
= 1033 0
= 902 234
imp 8137 89
all 8138
imp 8139 89
+ 239 435
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 8148 89
imp 289 8149
imp 8150 89
imp 8151 89
imp 247 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 1735
imp 8161 89
imp 8162 89
imp 8136 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8135 8177
imp 8178 89
imp 8131 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
all 8184
ind 2041
imp 315 890
imp 216 89
all 8188
imp 8189 89
imp 8160 1008
imp 8191 89
imp 8192 89
imp 5360 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8190 8207
imp 8208 89
imp 8187 8209
imp 8210 89
spec 8182 0 3899
imp 315 8211
spec 1031 0 3899
spec 8213 1 8214
= 0 1
imp 8216 89
imp 8217 315
imp 97 8218
spec 210 0 3899
spec 8219 1 8220
spec 97 1 3899
mp 97 8221 8222
subst 191 0 1 3899 6979
mp 191 3899 8224
intro 8225
mp 8217 8223 8226
mp 315 8215 8227
mp 8211 8212 8228
intro 8229
mp 8184 3899 8230
intro 8231
imp 315 1231
imp 8160 1880
imp 8234 89
imp 8235 89
imp 5360 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8190 8250
imp 8251 89
imp 8233 8252
imp 8253 89
spec 8182 51 3899
subst 6169 1 0 3899 6280
spec 1312 0 3899
subst 8254 0 1 8256 8257
mp 8254 8255 8258
intro 8259
mp 8184 3899 8260
intro 8261
mp 192 8232 8262
intro 8263
dne 8264
gen 8265
mp 8185 8186 8266
spec 198 1 3899
mp 192 8268 3899
= 1973 112
imp 8270 89
all 8271
imp 8272 89
imp 8273 191
= 113 632
imp 8275 89
all 8276
imp 8277 89
= 1771 938
imp 2007 1848
imp 8280 89
imp 8281 89
imp 8279 8282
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
imp 8278 8296
imp 8297 89
imp 8274 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
= 633 17
imp 8304 89
all 8305
imp 8306 89
imp 8307 191
= 25 127
imp 8309 89
all 8310
imp 8311 89
= 1033 590
imp 1796 1735
imp 8314 89
imp 8315 89
imp 8313 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8312 8330
imp 8331 89
imp 8308 8332
imp 8333 89
imp 8334 89
all 8335
= 902 17
imp 8337 89
all 8338
imp 8339 89
imp 8340 191
= 1033 761
imp 1503 1735
imp 8343 89
imp 8344 89
imp 8342 8345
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
imp 8356 89
all 8357
imp 8358 89
imp 6884 8359
imp 8360 89
imp 8341 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
spec 8366 1 3899
= 1644 127
imp 8368 89
all 8369
imp 8370 89
imp 8371 191
= 128 634
imp 8373 89
all 8374
imp 8375 89
= 1467 903
imp 1685 2108
imp 8378 89
imp 8379 89
imp 8377 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8376 8394
imp 8395 89
imp 8372 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
= 902 369
imp 8402 89
all 8403
imp 8404 89
imp 8405 191
= 1912 761
imp 1503 1951
imp 8408 89
imp 8409 89
imp 8407 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 2725 8424
imp 8425 89
imp 8406 8426
imp 8427 89
imp 8428 89
all 8429
= 2867 17
imp 8431 89
all 8432
imp 8433 89
imp 8434 191
= 25 583
imp 8436 89
all 8437
imp 8438 89
= 1033 794
= 902 1159
imp 8441 89
all 8442
imp 8443 89
+ 1164 435
= 17 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8444 8450
imp 8451 89
imp 8452 89
imp 1155 8453
imp 8454 89
imp 8455 89
imp 247 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 1735
imp 8465 89
imp 8466 89
imp 8440 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8439 8481
imp 8482 89
imp 8435 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
spec 8488 6 3899
s 844
+ 8490 1
= 8491 435
imp 8492 89
all 8493
imp 8494 89
imp 8495 191
= 2139 844
imp 8497 89
all 8498
imp 8499 89
= 2594 1043
= 169 2199
imp 8502 89
all 8503
imp 8504 89
imp 8505 286
all 8506
all 8507
s 1157
* 8509 5
s 8510
= 902 8511
imp 8512 89
all 8513
imp 8514 89
* 1 8511
+ 8516 435
= 17 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
imp 8524 89
imp 8508 8525
imp 8526 89
imp 8527 89
imp 247 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 2734
imp 8537 89
imp 8538 89
imp 8501 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8500 8553
imp 8554 89
imp 8496 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8371 216
imp 1538 1692
imp 8562 89
imp 8563 89
imp 1685 8564
imp 8565 89
imp 8566 89
imp 8377 8567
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
imp 8376 8581
imp 8582 89
imp 8561 8583
imp 8584 89
spec 8558 8 3899
= 8491 5
imp 8587 89
all 8588
imp 8589 89
= 18 0
imp 8590 8591
= 8 844
imp 8593 89
all 8594
imp 8595 89
= 892 1043
* 59 2570
= 8598 17
imp 8599 89
imp 999 8600
imp 8601 89
imp 8602 89
imp 965 8603
imp 8604 89
imp 8605 89
imp 8536 8606
imp 8607 89
imp 8608 89
imp 8597 8609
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
imp 8620 89
all 8621
imp 8622 89
imp 8596 8623
imp 8624 89
imp 8592 8625
imp 8626 89
subst 7514 112 168 3899 7766
= 902 112
imp 8629 89
all 8630
imp 8631 89
imp 8632 1461
= 113 435
imp 8634 89
all 8635
imp 8636 89
= 1771 761
imp 1503 1823
imp 8639 89
imp 8640 89
imp 8638 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8637 8655
imp 8656 89
imp 8633 8657
imp 8658 89
= 2867 127
imp 8660 89
all 8661
imp 8662 89
imp 8663 2423
= 128 583
imp 8665 89
all 8666
imp 8667 89
= 1467 794
imp 8464 2434
imp 8670 89
imp 8671 89
imp 8669 8672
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
imp 8683 89
all 8684
imp 8685 89
imp 8668 8686
imp 8687 89
imp 8664 8688
imp 8689 89
= 2867 632
imp 8691 89
all 8692
imp 8693 89
imp 8694 191
= 1578 794
imp 8464 1621
imp 8697 89
imp 8698 89
imp 8696 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 5695 8713
imp 8714 89
imp 8695 8715
imp 8716 89
= 8491 632
imp 8718 89
all 8719
imp 8720 89
imp 8721 8132
= 633 844
imp 8723 89
all 8724
imp 8725 89
= 1578 1043
+ 583 127
* 59 8728
= 8729 17
imp 8730 89
imp 999 8731
imp 8732 89
imp 8733 89
imp 1614 8734
imp 8735 89
imp 8736 89
imp 8536 8737
imp 8738 89
imp 8739 89
imp 8727 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8726 8754
imp 8755 89
imp 8722 8756
imp 8757 89
imp 8717 8758
imp 8690 8759
= 1097 435
imp 8761 89
all 8762
imp 8763 89
imp 8764 1461
= 2139 590
imp 8766 89
all 8767
imp 8768 89
= 2594 894
imp 1147 2622
imp 8771 89
imp 8772 89
imp 8770 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8769 8787
imp 8788 89
imp 8765 8789
imp 8790 89
= 1097 634
imp 8792 89
all 8793
imp 8794 89
imp 8795 191
+ 903 112
= 8797 894
= 633 1660
imp 8799 89
all 8800
imp 8801 89
+ 1665 127
= 17 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8802 8808
imp 8809 89
imp 8810 89
imp 1657 8811
imp 8812 89
imp 8813 89
imp 247 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 1618
imp 8823 89
imp 8824 89
imp 1147 8825
imp 8826 89
imp 8827 89
imp 8798 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 5765 8842
imp 8843 89
imp 8796 8844
imp 8845 89
s 938
+ 8847 1
= 8848 634
imp 8849 89
all 8850
imp 8851 89
imp 8852 216
= 902 938
imp 8854 89
all 8855
imp 8856 89
= 8797 1511
= 169 2928
imp 8859 89
all 8860
imp 8861 89
imp 8862 286
all 8863
all 8864
s 1120
* 8866 5
s 8867
= 902 8868
imp 8869 89
all 8870
imp 8871 89
* 1 8868
+ 8873 435
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8872 8879
imp 8880 89
imp 8881 89
imp 8865 8882
imp 8883 89
imp 8884 89
imp 247 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8822 1692
imp 8894 89
imp 8895 89
imp 8893 8896
imp 8897 89
imp 8898 89
imp 8858 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8857 8913
imp 8914 89
imp 8853 8915
imp 8916 89
imp 8846 8917
imp 8791 8918
all 8919
= 2178 112
imp 8921 89
all 8922
imp 8923 89
imp 8924 1461
= 113 761
imp 8926 89
all 8927
imp 8928 89
= 1771 1035
imp 2226 1823
imp 8931 89
imp 8932 89
imp 8930 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8929 8947
imp 8948 89
imp 8925 8949
imp 8950 89
= 2178 369
imp 8952 89
all 8953
imp 8954 89
imp 8955 191
= 1912 1035
imp 2226 1951
imp 8958 89
imp 8959 89
imp 8957 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 5534 8974
imp 8975 89
imp 8956 8976
imp 8977 89
s 903
+ 8979 1
= 8980 369
imp 8981 89
all 8982
imp 8983 89
imp 8984 216
= 736 903
imp 8986 89
all 8987
imp 8988 89
= 1912 1476
= 169 3094
imp 8991 89
all 8992
imp 8993 89
imp 8994 286
all 8995
all 8996
s 2199
* 8998 5
s 8999
= 902 9000
imp 9001 89
all 9002
imp 9003 89
* 1 9000
+ 9005 435
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9004 9011
imp 9012 89
imp 9013 89
imp 8997 9014
imp 9015 89
imp 9016 89
imp 247 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 2010
imp 9026 89
imp 9027 89
imp 8990 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 8989 9042
imp 9043 89
imp 8985 9044
imp 9045 89
imp 8978 9046
imp 8951 9047
all 9048
all 9049
spec 2036 127 3899
spec 9050 17 9051
spec 8920 5 9052
spec 8760 1 9053
mp 8659 9054 3899
mp 8428 9055 3899
subst 8627 168 112 8628 9056
mp 8585 8586 9057
intro 9058
mp 8560 3899 9059
intro 9060
gen 9061
mp 8430 8489 9062
intro 9063
dne 9064
mp 8401 3899 9065
intro 9066
gen 9067
mp 8336 8367 9068
intro 9069
dne 9070
mp 8303 3899 9071
intro 9072
gen 9073
mp 196 8269 9074
intro 9075
dne 9076
mp 8127 3899 9077
intro 9078
+ 270 1
= 9080 5
imp 9081 89
all 9082
imp 9083 89
imp 9084 1231
= 8 168
imp 9086 89
all 9087
imp 9088 89
= 892 634
= 169 1511
imp 9091 89
all 9092
imp 9093 89
imp 9094 286
all 9095
all 9096
* 8979 5
s 9098
= 902 9099
imp 9100 89
all 9101
imp 9102 89
* 1 9099
+ 9104 435
= 17 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
imp 9112 89
imp 9097 9113
imp 9114 89
imp 9115 89
imp 247 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 1880
imp 9125 89
imp 9126 89
imp 9090 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9089 9141
imp 9142 89
imp 9085 9143
imp 9144 89
spec 8125 51 3899
= 8069 5
imp 9147 89
all 9148
imp 9149 89
imp 9150 1231
= 8 369
imp 9152 89
all 9153
imp 9154 89
= 892 844
imp 8103 1880
imp 9157 89
imp 9158 89
imp 9156 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9155 9173
imp 9174 89
imp 9151 9175
imp 9176 89
spec 1312 6 3899
subst 9177 0 1 8256 9178
mp 9145 9146 9179
intro 9180
mp 8127 3899 9181
intro 9182
mp 192 9079 9183
intro 9184
dne 9185
gen 9186
intro 9187
gen 9188
mp 8130 8267 9189
mp 2042 8067 9190
intro 9191
imp 1765 89
= 112 17
imp 9194 89
= 17 112
imp 9196 89
imp 6395 89
= 633 5
imp 9199 89
all 9200
imp 9201 89
imp 9198 9202
imp 706 9203
spec 210 17 3899
spec 9204 112 9205
= 902 5
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9211 6729
spec 1316 112 3899
spec 9212 17 9213
mp 9193 9214 3899
mp 1770 9206 9215
= 1 112
refl 17
law 9218
subst 9217 17 112 3899 9219
mp 9194 3899 9220
intro 9221
mp 9197 9216 9222
imp 1648 8591
imp 1614 8603
imp 9225 89
imp 9226 89
imp 1685 9227
imp 9228 89
imp 9229 89
imp 1650 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 638 9244
imp 9245 89
imp 9224 9246
imp 9247 89
imp 1572 1461
imp 1614 1544
imp 9250 89
imp 9251 89
imp 1503 9252
imp 9253 89
imp 9254 89
imp 1579 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 1577 9269
imp 9270 89
imp 9249 9271
imp 9272 89
imp 1460 2423
imp 1503 2434
imp 9275 89
imp 9276 89
imp 1468 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 1466 9291
imp 9292 89
imp 9274 9293
imp 9294 89
+ 632 5
= 9296 435
= 2867 435
imp 9298 89
all 9299
imp 9300 89
imp 9301 2149
= 2594 794
imp 8464 6351
imp 9304 89
imp 9305 89
imp 9303 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 2143 9320
imp 9321 89
imp 9302 9322
imp 9323 89
= 2867 634
imp 9325 89
all 9326
imp 9327 89
imp 9328 191
= 902 583
imp 9330 89
all 9331
imp 9332 89
= 8797 794
imp 8464 8825
imp 9335 89
imp 9336 89
imp 9334 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9333 9351
imp 9352 89
imp 9329 9353
imp 9354 89
= 8491 634
imp 9356 89
all 9357
imp 9358 89
= 113 0
imp 9359 9360
= 902 844
imp 9362 89
all 9363
imp 9364 89
= 8797 1043
+ 590 127
* 59 9367
= 9368 17
imp 9369 89
imp 999 9370
imp 9371 89
imp 9372 89
imp 8822 9373
imp 9374 89
imp 9375 89
imp 8536 9376
imp 9377 89
imp 9378 89
imp 9366 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9365 9393
imp 9394 89
imp 9361 9395
imp 9396 89
imp 9355 9397
imp 9324 9398
imp 9297 9399
+ 634 17
= 9401 583
imp 1101 1461
imp 1147 2683
imp 9404 89
imp 9405 89
imp 1110 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 1108 9420
imp 9421 89
imp 9403 9422
imp 9423 89
= 1097 844
imp 9425 89
all 9426
imp 9427 89
imp 9428 191
= 2867 590
imp 9430 89
all 9431
imp 9432 89
+ 1043 112
= 9434 894
= 633 8511
imp 9436 89
all 9437
imp 9438 89
+ 8516 127
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9439 9445
imp 9446 89
imp 9447 89
imp 8508 9448
imp 9449 89
imp 9450 89
imp 247 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 1618
imp 9460 89
imp 9461 89
imp 1147 9462
imp 9463 89
imp 9464 89
imp 9435 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9433 9479
imp 9480 89
imp 9429 9481
imp 9482 89
= 8848 844
imp 9484 89
all 9485
imp 9486 89
imp 9487 216
= 2867 938
imp 9489 89
all 9490
imp 9491 89
= 9434 1511
imp 9459 1692
imp 9494 89
imp 9495 89
imp 8893 9496
imp 9497 89
imp 9498 89
imp 9493 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9492 9513
imp 9514 89
imp 9488 9515
imp 9516 89
imp 9483 9517
imp 9424 9518
imp 9402 9519
all 9520
+ 844 17
= 9522 590
= 2178 938
imp 9524 89
all 9525
imp 9526 89
imp 9527 191
= 1097 761
imp 9529 89
all 9530
imp 9531 89
+ 1511 112
= 9533 1035
= 633 8868
imp 9535 89
all 9536
imp 9537 89
+ 8873 127
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 8865 9547
imp 9548 89
imp 9549 89
imp 247 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 1618
imp 9559 89
imp 9560 89
imp 2226 9561
imp 9562 89
imp 9563 89
imp 9534 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9532 9578
imp 9579 89
imp 9528 9580
imp 9581 89
= 8980 938
imp 9583 89
all 9584
imp 9585 89
imp 9586 216
= 1097 903
imp 9588 89
all 9589
imp 9590 89
= 9533 1476
imp 9558 1692
imp 9593 89
imp 9594 89
imp 9025 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9591 9612
imp 9613 89
imp 9587 9614
imp 9615 89
imp 9582 9616
imp 7945 9617
imp 9523 9618
all 9619
all 9620
= 1455 761
= 3365 127
imp 9623 89
all 9624
imp 9625 89
imp 9626 1461
= 128 794
imp 9628 89
all 9629
imp 9630 89
= 1467 1156
imp 7033 1547
imp 9633 89
imp 9634 89
imp 9632 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9631 9649
imp 9650 89
imp 9627 9651
imp 9652 89
= 3365 632
imp 9654 89
all 9655
imp 9656 89
imp 9657 191
= 633 794
imp 9659 89
all 9660
imp 9661 89
= 1578 1156
imp 7033 1621
imp 9664 89
imp 9665 89
imp 9663 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9662 9680
imp 9681 89
imp 9658 9682
imp 9683 89
+ 1921 1
= 9685 632
imp 9686 89
all 9687
imp 9688 89
imp 9689 216
= 633 1043
imp 9691 89
all 9692
imp 9693 89
= 1578 1157
= 169 3255
imp 9696 89
all 9697
imp 9698 89
imp 9699 286
all 9700
all 9701
s 2928
* 9703 5
s 9704
= 902 9705
imp 9706 89
all 9707
imp 9708 89
* 1 9705
+ 9710 435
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
imp 247 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 1695
imp 9731 89
imp 9732 89
imp 9695 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9694 9747
imp 9748 89
imp 9690 9749
imp 9750 89
imp 9684 9751
imp 9653 9752
imp 9622 9753
all 9754
all 9755
all 9756
spec 1723 127 3899
spec 9757 112 9758
spec 9621 1 9759
spec 9521 17 9760
spec 9400 5 9761
mp 1908 9762 3899
mp 9295 9763 3899
mp 9273 9764 3899
mp 9248 3899 9765
intro 9766
gen 9767
mp 1910 9223 9768
intro 9769
dne 9770
mp 2031 3899 9771
intro 9772
imp 1648 191
imp 1685 1621
imp 9775 89
imp 9776 89
imp 1650 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 638 9791
imp 9792 89
imp 9774 9793
imp 9794 89
= 1 18
= 13 51
= 736 112
imp 9798 89
all 9799
imp 9800 89
imp 9801 1231
= 113 112
imp 9803 89
all 9804
imp 9805 89
= 1771 583
imp 1820 1288
imp 9808 89
imp 9809 89
imp 1070 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9806 9827
imp 9828 89
imp 9802 9829
imp 9830 89
imp 9801 1461
imp 1070 1823
imp 9833 89
imp 9834 89
imp 9807 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9806 9849
imp 9850 89
imp 9832 9851
imp 9852 89
= 633 127
imp 9854 89
all 9855
imp 9856 89
imp 9857 2423
= 128 127
imp 9859 89
all 9860
imp 9861 89
= 1467 590
imp 1796 2434
imp 9864 89
imp 9865 89
imp 9863 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9862 9880
imp 9881 89
imp 9858 9882
imp 9883 89
imp 9857 191
imp 1796 2108
imp 9886 89
imp 9887 89
imp 9863 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9862 9902
imp 9903 89
imp 9885 9904
imp 9905 89
imp 9906 6129
imp 9884 9907
= 902 435
imp 9909 89
all 9910
imp 9911 89
imp 9912 1461
= 2139 435
imp 9914 89
all 9915
imp 9916 89
= 2594 761
imp 1503 2622
imp 9919 89
imp 9920 89
imp 9918 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9917 9935
imp 9936 89
imp 9913 9937
imp 9938 89
imp 9912 191
imp 1503 2734
imp 9941 89
imp 9942 89
imp 9918 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9917 9957
imp 9958 89
imp 9940 9959
imp 9960 89
imp 9961 104
imp 9939 9962
all 9963
= 2867 112
imp 9965 89
all 9966
imp 9967 89
imp 9968 1461
= 113 583
imp 9970 89
all 9971
imp 9972 89
= 1771 794
imp 8464 1823
imp 9975 89
imp 9976 89
imp 9974 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9973 9991
imp 9992 89
imp 9969 9993
imp 9994 89
imp 9968 191
imp 8464 1848
imp 9997 89
imp 9998 89
imp 9974 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 9973 10013
imp 10014 89
imp 9996 10015
imp 10016 89
imp 10017 104
imp 9995 10018
all 10019
all 10020
spec 1874 17 3899
spec 10021 17 10022
spec 9964 5 10023
spec 9908 51 10024
subst 2455 112 17 3899 3899
mp 9853 10025 10026
spec 1901 17 3899
mp 9831 10027 10028
subst 6104 5 51 10029 6165
= 302 51
imp 1642 191
imp 1572 10032
imp 8485 191
imp 8434 10034
all 10035
spec 1760 112 3899
spec 10036 168 10037
spec 10033 1 10038
= 7 632
imp 10040 89
all 10041
imp 10042 89
subst 7514 112 17 3899 7766
spec 92 168 3899
subst 10043 17 112 10044 10045
mp 1906 10039 10046
mp 1972 10047 3899
subst 6169 1 0 10048 6280
add0 51
law 10050
subst 10031 0 1 10049 10051
subst 9797 51 5 10030 10052
refl 8
law 10054
subst 9796 8 51 10053 10055
imp 10043 1231
= 1578 127
imp 1614 1288
imp 10059 89
imp 10060 89
imp 1258 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 9202 10078
imp 10079 89
imp 10057 10080
imp 10081 89
= 369 193
refl 168
law 10084
subst 10083 17 112 10044 10085
spec 1901 168 3899
subst 10082 168 369 10086 10087
subst 9795 51 8 10056 10088
mp 2031 3899 10089
intro 10090
mp 9195 9773 10091
intro 10092
dne 10093
mp 2031 3899 10094
intro 10095
= 13 0
imp 2129 191
imp 1460 10098
spec 10036 17 10037
spec 10099 5 10100
mp 1765 10101 3899
mp 1844 10102 3899
subst 6104 5 0 10103 6165
= 2 0
= 113 369
imp 10106 89
all 10107
imp 10108 89
imp 706 9210
imp 1460 10110
= 2867 5
imp 10112 89
all 10113
imp 10114 89
imp 108 10115
imp 8434 10116
all 10117
spec 125 369 3899
spec 10118 17 10119
spec 10111 168 10120
mp 1765 10121 3899
spec 102 17 3899
mp 10109 10122 10123
mp 1906 10039 10124
mp 1972 10125 3899
subst 6169 1 0 10126 6280
add0 0
law 10128
subst 10105 0 1 10127 10129
subst 10097 0 5 10104 10130
subst 9796 8 0 10131 10055
= 1644 5
imp 10133 89
all 10134
imp 10135 89
imp 10136 890
= 8 634
imp 10138 89
all 10139
imp 10140 89
= 892 903
imp 1685 1008
imp 10143 89
imp 10144 89
imp 10142 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10141 10159
imp 10160 89
imp 10137 10161
imp 10162 89
imp 10136 10163
spec 1031 369 3899
spec 10164 168 10165
= 1644 6
imp 10167 89
all 10168
imp 10169 89
imp 9210 10170
spec 175 369 3899
spec 10171 17 10172
mp 1765 10173 3899
mp 1977 10166 10174
subst 9795 0 8 10132 10175
mp 2031 3899 10176
intro 10177
mp 9193 10096 10178
intro 10179
dne 10180
intro 10181
intro 10182
gen 10183
gen 10184
gen 10185
gen 10186
mp 2037 9192 10187
intro 10188
spec 888 1 3899
= 169 17
imp 10191 89
all 10192
imp 10193 89
imp 10194 1231
= 25 17
imp 10196 89
all 10197
imp 10198 89
= 1033 435
imp 1094 1288
imp 10201 89
imp 10202 89
imp 930 10203
imp 10204 89
imp 10205 89
imp 10200 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10199 10220
imp 10221 89
imp 10195 10222
imp 10223 89
* 52 51
= 10225 1
= 6967 5
+ 17 0
= 10228 17
= 1283 5
imp 10230 9831
imp 1341 10231
imp 1437 10232
imp 1437 10233
imp 10229 10234
+ 112 0
= 10236 112
imp 9857 1231
imp 1538 1288
imp 10239 89
imp 10240 89
imp 1796 10241
imp 10242 89
imp 10243 89
imp 9863 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 9862 10258
imp 10259 89
imp 10238 10260
imp 10261 89
imp 1284 10262
imp 1341 10263
imp 2104 10264
imp 2177 10265
imp 10237 10266
all 10267
+ 127 0
= 10269 127
imp 9912 1231
imp 2619 1288
imp 10272 89
imp 10273 89
imp 1503 10274
imp 10275 89
imp 10276 89
imp 9918 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 9917 10291
imp 10292 89
imp 10271 10293
imp 10294 89
imp 1284 10295
imp 1341 10296
imp 965 10297
imp 1258 10298
imp 10270 10299
all 10300
all 10301
= 2867 583
imp 10303 89
all 10304
imp 10305 89
imp 10306 1231
= 1104 583
imp 10308 89
all 10309
imp 10310 89
= 1109 794
imp 1184 1288
imp 10313 89
imp 10314 89
imp 8464 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10311 10332
imp 10333 89
imp 10307 10334
imp 10335 89
imp 1284 10336
imp 999 10337
imp 1094 10338
imp 930 10339
imp 10200 10340
all 10341
all 10342
all 10343
= 1097 590
imp 10345 89
all 10346
imp 10347 89
imp 10348 1102
= 2184 590
imp 10350 89
all 10351
imp 10352 89
= 2189 894
imp 2250 1190
imp 10355 89
imp 10356 89
imp 1147 10357
imp 10358 89
imp 10359 89
imp 10354 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10353 10374
imp 10375 89
imp 10349 10376
imp 10377 89
imp 1096 10378
imp 999 10379
imp 1820 10380
imp 1070 10381
imp 9807 10382
all 10383
all 10384
all 10385
all 10386
= 2178 583
imp 10388 89
all 10389
imp 10390 89
imp 10391 1102
= 1104 761
imp 10393 89
all 10394
imp 10395 89
= 1109 1035
imp 2226 1193
imp 10398 89
imp 10399 89
imp 10397 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10396 10414
imp 10415 89
imp 10392 10416
imp 10417 89
imp 1096 10418
imp 999 10419
imp 1094 10420
imp 1796 10421
imp 8313 10422
all 10423
all 10424
all 10425
all 10426
all 10427
spec 1225 5 3899
spec 10428 5 10429
spec 10387 51 10430
spec 10344 0 10431
spec 10302 1 10432
spec 10268 1 10433
spec 10235 51 10434
add0 5
law 10436
mp 10227 10435 10437
mp 843 10438 3899
mp 843 10439 3899
mp 301 10440 3899
* 5 51
* 10442 51
= 10443 1
spec 53 1 3899
= 10443 52
refl 10225
law 10447
subst 10446 52 1 10445 10448
subst 10444 52 1 10445 10449
mp 10226 10441 10450
mp 10224 3899 10451
intro 10452
gen 10453
mp 887 10190 10454
intro 10455
dne 10456
gen 10457
mp 1902 10189 10458
intro 10459
= 127 112
= 435 127
= 69 193
imp 10463 89
all 10464
= 59 0
imp 10466 89
spec 198 59 3899
= 0 59
imp 315 8217
spec 189 0 3899
spec 10470 59 10471
= 302 148
imp 10473 89
all 10474
imp 10475 89
imp 315 10476
imp 564 10477
spec 322 5 3899
spec 10478 1 10479
imp 6155 315
spec 1726 583 3899
spec 10481 5 10482
mp 1820 10483 3899
mp 311 10480 10484
= 736 940
imp 10486 89
all 10487
imp 10488 89
+ 945 112
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 89
imp 937 10498
imp 10499 89
imp 10500 89
imp 247 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 315
spec 1726 112 3899
spec 10510 1 10511
mp 999 10512 3899
mp 315 10485 10513
mp 319 10472 10514
= 1 69
refl 59
law 10517
subst 10516 59 0 3899 10518
mp 10469 10515 10519
intro 10520
mp 10467 10468 10521
= 583 435
* 583 193
* 435 193
= 10524 10525
* 590 193
= 10527 10524
= 590 583
imp 10528 10529
* 761 193
= 10531 221
= 761 5
imp 10532 10533
all 10534
spec 229 583 3899
spec 10535 435 10536
spec 10530 1 10537
* 590 1
* 583 1
= 10539 10540
* 590 419
= 10542 1
* 69 583
* 419 590
= 10545 1
= 127 1
* 419 583
= 10548 1
* 5 7511
* 583 419
= 1 10551
= 10551 1
* 17 112
* 583 10554
= 10555 1
* 583 112
* 17 10557
= 10558 70
* 1 583
= 10540 10560
spec 66 435 3899
spec 10561 17 10562
refl 7831
law 10564
subst 10559 7830 7511 10563 10565
* 7775 17
* 17 583
* 10568 1
* 17 10540
= 10569 10570
spec 7800 435 7801
spec 10571 17 10572
* 3500 112
* 1 112
= 10574 10575
spec 10561 5 10562
refl 7844
law 10578
subst 10576 4137 7775 10577 10579
= 1 10574
* 3500 1
* 583 70
= 10582 10583
* 590 5
* 10585 1
* 590 59
= 10586 10587
all 10588
spec 86 435 3899
spec 10589 5 10590
spec 10584 17 10591
subst 10581 7844 7827 10592 10579
subst 10556 7844 10567 10580 10593
subst 10556 10567 7831 10573 10594
subst 10556 7831 10550 10566 10595
= 10551 10540
= 324 10575
spec 66 17 3899
spec 10598 5 10599
refl 7768
law 10601
subst 10597 69 7779 10600 10602
subst 10553 7827 10550 10596 10603
subst 10552 7768 10550 10604 10602
* 7779 435
* 10554 1
* 17 324
= 10607 10608
spec 7800 17 7801
spec 10609 435 10610
= 10548 10560
refl 7786
law 10613
subst 10612 69 7779 10600 10614
subst 10549 10606 10550 10611 10615
subst 10549 10550 7768 10605 10616
= 1 10548
= 9367 761
imp 7067 3030
* 59 794
= 10621 17
imp 10622 89
imp 999 10623
imp 10624 89
imp 10625 89
imp 3573 10626
imp 10627 89
imp 10628 89
imp 7033 10629
imp 10630 89
imp 10631 89
imp 7073 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 7072 10646
imp 10647 89
imp 10620 10648
imp 10649 89
imp 7107 3191
* 59 894
= 10652 17
imp 10653 89
imp 999 10654
imp 10655 89
imp 10656 89
imp 2955 10657
imp 10658 89
imp 10659 89
imp 7137 10660
imp 10661 89
imp 10662 89
imp 7113 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 7112 10677
imp 10678 89
imp 10651 10679
imp 10680 89
+ 761 435
= 10682 794
* 324 583
= 10684 127
imp 2311 10685
imp 3549 10686
imp 7183 10687
imp 10683 10688
imp 10681 10689
imp 7196 3360
* 59 1035
= 10692 17
imp 10693 89
imp 999 10694
imp 10695 89
imp 10696 89
imp 3121 10697
imp 10698 89
imp 10699 89
imp 7226 10700
imp 10701 89
imp 10702 89
imp 7202 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 7201 10717
imp 10718 89
imp 10691 10719
imp 10720 89
+ 794 583
= 10722 894
= 2178 1122
imp 10724 89
all 10725
imp 10726 89
+ 1127 761
= 17 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10727 10733
imp 10734 89
imp 10735 89
imp 1118 10736
imp 10737 89
imp 10738 89
imp 247 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
= 6171 435
imp 6128 10748
imp 1184 10749
imp 10747 10750
imp 10723 10751
imp 10721 10752
all 10753
imp 7289 3521
* 59 1156
= 10756 17
imp 10757 89
imp 999 10758
imp 10759 89
imp 10760 89
imp 3282 10761
imp 10762 89
imp 10763 89
imp 7319 10764
imp 10765 89
imp 10766 89
imp 7295 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 7294 10781
imp 10782 89
imp 10755 10783
imp 10784 89
+ 894 590
= 10786 1035
imp 6155 1186
imp 2250 10788
imp 2226 10789
imp 10787 10790
imp 10785 10791
all 10792
all 10793
= 794 0
imp 7355 10795
* 59 1119
= 10797 17
imp 10798 89
imp 999 10799
imp 10800 89
imp 10801 89
imp 3452 10802
imp 10803 89
imp 10804 89
imp 7385 10805
imp 10806 89
imp 10807 89
imp 7361 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 7360 10822
imp 10823 89
imp 10796 10824
imp 10825 89
imp 999 10622
imp 3573 10827
imp 7033 10828
imp 7073 10829
imp 10826 10830
all 10831
all 10832
all 10833
= 7418 1119
imp 10835 89
all 10836
imp 10837 89
imp 10838 1102
= 3594 1148
imp 10840 89
all 10841
imp 10842 89
= 3599 2920
imp 3636 1190
imp 10845 89
imp 10846 89
imp 7452 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10843 10864
imp 10865 89
imp 10839 10866
imp 10867 89
imp 2955 1443
imp 7137 10869
imp 7113 10870
imp 10868 10871
all 10872
all 10873
all 10874
all 10875
+ 2928 1
= 10877 583
imp 10878 89
all 10879
imp 10880 89
imp 10881 1102
= 1104 1111
imp 10883 89
all 10884
imp 10885 89
= 1109 3086
v n23
= 169 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 286
all 10893
all 10894
s 3601
* 10896 5
s 10897
= 902 10898
imp 10899 89
all 10900
imp 10901 89
* 1 10898
+ 10903 435
= 17 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10902 10909
imp 10910 89
imp 10911 89
imp 10895 10912
imp 10913 89
imp 10914 89
imp 247 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 1193
imp 10924 89
imp 10925 89
imp 10887 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10886 10940
imp 10941 89
imp 10882 10942
imp 10943 89
= 1033 1148
imp 7226 1444
imp 10945 10946
imp 10944 10947
all 10948
all 10949
all 10950
all 10951
all 10952
spec 1453 761 3899
spec 10953 590 10954
spec 10876 435 10955
spec 10834 127 10956
spec 10794 112 10957
spec 10754 17 10958
spec 10690 5 10959
mp 10650 10960 3899
mp 10619 10961 3899
mp 3549 10962 3899
mp 1796 10963 3899
mp 965 10964 3899
subst 10618 7786 112 10965 10614
subst 10547 7786 7768 10617 10966
imp 7067 3191
imp 3573 10657
imp 10969 89
imp 10970 89
imp 7033 10971
imp 10972 89
imp 10973 89
imp 7073 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 7072 10988
imp 10989 89
imp 10968 10990
imp 10991 89
imp 7107 3360
imp 2955 10697
imp 10994 89
imp 10995 89
imp 7137 10996
imp 10997 89
imp 10998 89
imp 7113 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 7112 11013
imp 11014 89
imp 10993 11015
imp 11016 89
* 324 590
= 11018 127
imp 2311 11019
imp 3549 11020
imp 7183 11021
imp 10683 11022
imp 11017 11023
imp 7196 3521
imp 3121 10761
imp 11026 89
imp 11027 89
imp 7226 11028
imp 11029 89
imp 11030 89
imp 7202 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 7201 11045
imp 11046 89
imp 11025 11047
imp 11048 89
= 1185 435
imp 6128 11050
imp 1184 11051
imp 10747 11052
imp 10723 11053
imp 11049 11054
all 11055
imp 7289 10795
imp 3282 10802
imp 11058 89
imp 11059 89
imp 7319 11060
imp 11061 89
imp 11062 89
imp 7295 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 7294 11077
imp 11078 89
imp 11057 11079
imp 11080 89
imp 6155 10622
imp 2250 11082
imp 2226 11083
imp 10787 11084
imp 11081 11085
all 11086
all 11087
= 894 0
imp 7355 11089
* 59 1148
= 11091 17
imp 11092 89
imp 999 11093
imp 11094 89
imp 11095 89
imp 3452 11096
imp 11097 89
imp 11098 89
imp 7385 11099
imp 11100 89
imp 11101 89
imp 7361 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 7360 11116
imp 11117 89
imp 11090 11118
imp 11119 89
imp 999 10653
imp 3573 11121
imp 7033 11122
imp 7073 11123
imp 11120 11124
all 11125
all 11126
all 11127
spec 10876 583 10955
spec 11128 127 11129
spec 11088 112 11130
spec 11056 17 11131
spec 11024 5 11132
mp 10992 11133 3899
mp 10619 11134 3899
mp 3549 11135 3899
mp 1796 11136 3899
mp 965 11137 3899
subst 10546 112 7768 10967 11138
* 5 10568
= 1 10545
* 7779 583
spec 10609 583 10610
* 1 590
= 10545 11144
refl 10544
law 11146
subst 11145 69 7779 10600 11147
subst 10546 11142 11140 11143 11148
subst 11141 10544 11140 11149 11147
* 583 7779
* 590 10554
= 11152 1
* 5 3500
* 590 112
* 17 11155
= 11156 70
= 10539 11144
spec 66 583 3899
spec 11158 17 11159
refl 11154
law 11161
subst 11157 3500 10568 11160 11162
* 5 583
* 11164 17
* 17 590
* 11166 1
* 17 10539
= 11167 11168
spec 7800 583 7801
spec 11169 17 11170
* 7853 17
* 590 17
* 11173 112
= 11174 10575
spec 11158 5 11159
refl 11172
law 11177
subst 11175 7853 11164 11176 11178
= 1 11174
* 11173 1
* 590 70
= 11181 11182
* 761 5
* 11184 1
* 761 59
= 11185 11186
all 11187
spec 86 583 3899
spec 11188 5 11189
spec 11183 17 11190
subst 11180 11172 11151 11191 11178
subst 11153 11172 11165 11179 11192
subst 11153 11165 11154 11171 11193
subst 11153 11154 11140 11163 11194
= 10542 10539
* 583 69
refl 11197
law 11198
subst 11196 69 7779 10600 11199
subst 10543 11151 11140 11195 11200
subst 10543 11140 10544 11150 11201
subst 10543 10544 7768 11139 11202
subst 10541 69 193 3899 11203
mp 10526 10538 11204
mp 10523 3899 11205
intro 11206
gen 11207
mp 10465 10522 11208
intro 11209
dne 11210
mp 10462 3899 11211
intro 11212
gen 11213
mp 5690 5691 11214
intro 11215
dne 11216
mp 10461 3899 11217
intro 11218
gen 11219
mp 6995 6996 11220
intro 11221
dne 11222
mp 9194 3899 11223
intro 11224
gen 11225
mp 6995 6996 11226
intro 11227
dne 11228
mp 37 3899 11229
intro 11230
gen 11231
mp 1769 9215 11232
intro 11233
dne 11234
mp 104 3899 11235
intro 11236
spec 10099 1 10100
mp 1765 11238 3899
mp 1869 11239 3899
subst 6169 1 0 11240 6280
subst 6129 0 1 11241 10103
mp 104 3899 11242
intro 11243
mp 9193 11237 11244
intro 11245
dne 11246
intro 11247
intro 11248
gen 11249
gen 11250
gen 11251
gen 11252
mp 1875 10460 11253
intro 11254
mp 1732 3899 3899
intro 11256
intro 11257
mp 1755 3899 11258
intro 11259
dne 11260
mp 1731 11261 3899
intro 11262
intro 11263
gen 11264
gen 11265
gen 11266
mp 1761 11255 11267
intro 11268
imp 1368 315
all 11270
imp 1726 11271
all 11272
imp 1341 315
all 11274
ind 1726
spec 1343 1 3899
mp 1341 11277 3899
subst 6169 1 51 11278 6280
spec 306 0 3899
subst 315 51 1 11279 11280
intro 11281
gen 11282
mp 11275 11276 11283
= 169 938
imp 11285 89
all 11286
imp 11287 89
imp 11288 286
all 11289
all 11290
* 1643 5
s 11292
= 736 11293
imp 11294 89
all 11295
imp 11296 89
* 1 11293
+ 11298 112
= 17 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11297 11304
imp 11305 89
imp 11306 89
imp 11291 11307
imp 11308 89
imp 11309 89
imp 247 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
= 5 374
imp 11319 89
imp 999 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11318 11325
spec 1412 5 3899
spec 11326 1 11327
mp 1368 11328 3899
subst 6104 5 1403 3899 6165
= 302 369
imp 11331 89
all 11332
imp 11333 89
= 302 632
imp 11335 89
all 11336
imp 11337 89
= 302 639
imp 11339 89
all 11340
imp 11341 89
imp 315 11342
imp 11338 11343
spec 322 168 3899
spec 11344 1 11345
spec 306 17 3899
mp 11334 11346 11347
imp 999 315
spec 11349 1 3899
mp 1402 11350 3899
mp 315 11348 11351
subst 315 1403 5 11330 11352
intro 11353
mp 1404 3899 3899
intro 11355
intro 11356
mp 1406 3899 11357
intro 11358
dne 11359
mp 1404 11354 11360
intro 11361
mp 1402 3899 3899
intro 11363
intro 11364
mp 1406 3899 11365
intro 11366
dne 11367
mp 1402 11362 11368
intro 11369
mp 1407 11370 3899
mp 311 3899 11371
intro 11372
gen 11373
mp 1409 11329 11374
intro 11375
dne 11376
intro 11377
gen 11378
intro 11379
gen 11380
mp 11273 11284 11381
mp 1727 11269 11382
intro 11383
imp 9359 8591
imp 8822 8603
imp 11386 89
imp 11387 89
imp 8536 11388
imp 11389 89
imp 11390 89
imp 9366 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 9365 11405
imp 11406 89
imp 11385 11407
imp 11408 89
= 2342 0
imp 9487 11410
* 59 2507
= 11412 17
imp 11413 89
imp 999 11414
imp 11415 89
imp 11416 89
imp 9459 11417
imp 11418 89
imp 11419 89
imp 8893 11420
imp 11421 89
imp 11422 89
imp 9493 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 9492 11437
imp 11438 89
imp 11411 11439
imp 11440 89
imp 9586 5360
* 59 2502
= 11443 17
imp 11444 89
imp 999 11445
imp 11446 89
imp 11447 89
imp 9558 11448
imp 11449 89
imp 11450 89
imp 9025 11451
imp 11452 89
imp 11453 89
imp 9592 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 9591 11468
imp 11469 89
imp 11442 11470
imp 11471 89
* 634 1
* 973 11473
* 11474 892
* 938 17
= 11475 11476
* 903 112
s 11478
+ 11479 1
= 11480 9099
imp 11481 89
all 11482
imp 11483 89
+ 9104 11478
= 17 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 11484 11490
imp 11491 89
imp 11492 89
imp 9097 11493
imp 11494 89
imp 11495 89
imp 247 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
* 1043 127
s 11505
+ 11506 1
= 11507 1923
imp 11508 89
all 11509
imp 11510 89
+ 1928 11505
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
imp 11519 89
imp 1920 11520
imp 11521 89
imp 11522 89
imp 247 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
* 1511 435
s 11532
+ 11533 1
= 11534 1589
imp 11535 89
all 11536
imp 11537 89
+ 1594 11532
= 17 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 89
imp 1586 11547
imp 11548 89
imp 11549 89
imp 247 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
+ 844 634
= 11559 938
+ 938 844
= 11561 903
* 1476 583
s 11563
+ 11564 1
= 11565 1660
imp 11566 89
all 11567
imp 11568 89
+ 1665 11563
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11569 11575
imp 11576 89
imp 11577 89
imp 1657 11578
imp 11579 89
imp 11580 89
imp 247 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 736 1923
imp 11590 89
all 11591
imp 11592 89
+ 1928 112
= 17 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 11593 11599
imp 11600 89
imp 11601 89
imp 1920 11602
imp 11603 89
imp 11604 89
imp 247 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
* 11476 1
* 11614 1686
= 11615 11478
= 9685 903
imp 11617 89
all 11618
imp 11619 89
= 1686 0
imp 11620 11621
= 2178 1043
imp 11623 89
all 11624
imp 11625 89
+ 1476 112
= 11627 1157
= 633 9000
imp 11629 89
all 11630
imp 11631 89
+ 9005 127
= 17 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11632 11638
imp 11639 89
imp 11640 89
imp 8997 11641
imp 11642 89
imp 11643 89
imp 247 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
* 59 2808
= 11653 17
imp 11654 89
imp 999 11655
imp 11656 89
imp 11657 89
imp 11652 11658
imp 11659 89
imp 11660 89
imp 9730 11661
imp 11662 89
imp 11663 89
imp 11628 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11626 11678
imp 11679 89
imp 11622 11680
imp 11681 89
imp 11616 11682
imp 11613 11683
imp 11558 11684
imp 11589 11685
imp 11562 11686
+ 903 938
= 11688 1043
* 1157 590
s 11690
+ 11691 1
= 11692 8511
imp 11693 89
all 11694
imp 11695 89
+ 8516 11690
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
imp 8508 11705
imp 11706 89
imp 11707 89
imp 247 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
= 736 1589
imp 11717 89
all 11718
imp 11719 89
+ 1594 112
= 17 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11720 11726
imp 11727 89
imp 11728 89
imp 1586 11729
imp 11730 89
imp 11731 89
imp 247 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
= 8598 11505
+ 1587 1
= 11742 1043
imp 11743 89
all 11744
imp 11745 89
= 2570 0
imp 11746 11747
= 3365 1511
imp 11749 89
all 11750
imp 11751 89
+ 1157 112
= 11753 1120
= 169 3425
imp 11755 89
all 11756
imp 11757 89
imp 11758 286
all 11759
all 11760
s 3094
* 11762 5
s 11763
= 902 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 435
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
imp 11777 89
imp 11761 11778
imp 11779 89
imp 11780 89
imp 247 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
= 633 9705
imp 11790 89
all 11791
imp 11792 89
+ 9710 127
= 17 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11793 11799
imp 11800 89
imp 11801 89
imp 9702 11802
imp 11803 89
imp 11804 89
imp 247 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
* 59 2892
= 11814 17
imp 11815 89
imp 999 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11821 89
imp 11789 11822
imp 11823 89
imp 11824 89
imp 11754 11825
imp 11826 89
imp 11827 89
all 11828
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
imp 11752 11839
imp 11840 89
imp 11748 11841
imp 11842 89
imp 11741 11843
imp 11740 11844
imp 8822 11845
imp 11716 11846
imp 11689 11847
all 11848
+ 1043 903
= 11850 1511
= 736 1660
imp 11852 89
all 11853
imp 11854 89
+ 1665 112
= 17 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11855 11861
imp 11862 89
imp 11863 89
imp 1657 11864
imp 11865 89
imp 11866 89
imp 247 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
+ 1658 1
= 11876 1511
imp 11877 89
all 11878
imp 11879 89
= 2507 0
imp 11880 11881
= 7103 1476
imp 11883 89
all 11884
imp 11885 89
+ 1120 112
= 11887 2199
= 169 3609
imp 11889 89
all 11890
imp 11891 89
imp 11892 286
all 11893
all 11894
s 3255
* 11896 5
s 11897
= 902 11898
imp 11899 89
all 11900
imp 11901 89
* 1 11898
+ 11903 435
= 17 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11902 11909
imp 11910 89
imp 11911 89
imp 11895 11912
imp 11913 89
imp 11914 89
imp 247 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
= 633 11764
imp 11924 89
all 11925
imp 11926 89
+ 11769 127
= 17 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11927 11933
imp 11934 89
imp 11935 89
imp 11761 11936
imp 11937 89
imp 11938 89
imp 247 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
* 59 3059
= 11948 17
imp 11949 89
imp 999 11950
imp 11951 89
imp 11952 89
imp 11947 11953
imp 11954 89
imp 11955 89
imp 11923 11956
imp 11957 89
imp 11958 89
imp 11888 11959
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
imp 11970 89
all 11971
imp 11972 89
imp 11886 11973
imp 11974 89
imp 11882 11975
imp 11976 89
imp 11413 11977
imp 11875 11978
imp 9459 11979
imp 8893 11980
imp 11851 11981
all 11982
all 11983
+ 8509 1
= 11985 1476
imp 11986 89
all 11987
imp 11988 89
= 2502 0
imp 11989 11990
= 7192 1157
imp 11992 89
all 11993
imp 11994 89
+ 2199 112
= 11996 2928
= 169 3741
imp 11998 89
all 11999
imp 12000 89
imp 12001 286
all 12002
all 12003
s 3425
* 12005 5
s 12006
= 902 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 435
= 17 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
imp 12020 89
imp 12004 12021
imp 12022 89
imp 12023 89
imp 247 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
= 633 11898
imp 12033 89
all 12034
imp 12035 89
+ 11903 127
= 17 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12036 12042
imp 12043 89
imp 12044 89
imp 11895 12045
imp 12046 89
imp 12047 89
imp 247 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
* 59 3220
= 12057 17
imp 12058 89
imp 999 12059
imp 12060 89
imp 12061 89
imp 12056 12062
imp 12063 89
imp 12064 89
imp 12032 12065
imp 12066 89
imp 12067 89
imp 11997 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 11995 12082
imp 12083 89
imp 11991 12084
imp 12085 89
imp 11444 12086
imp 999 12087
imp 9558 12088
imp 9025 12089
imp 9592 12090
all 12091
all 12092
all 12093
+ 8866 1
= 12095 1157
imp 12096 89
all 12097
imp 12098 89
imp 12099 1102
= 7285 1120
imp 12101 89
all 12102
imp 12103 89
+ 2928 112
= 12105 3094
= 169 10896
imp 12107 89
all 12108
imp 12109 89
imp 12110 286
all 12111
all 12112
s 3609
* 12114 5
s 12115
= 902 12116
imp 12117 89
all 12118
imp 12119 89
* 1 12116
+ 12121 435
= 17 12122
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 12120 12127
imp 12128 89
imp 12129 89
imp 12113 12130
imp 12131 89
imp 12132 89
imp 247 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
= 633 12007
imp 12142 89
all 12143
imp 12144 89
+ 12012 127
= 17 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12145 12151
imp 12152 89
imp 12153 89
imp 12004 12154
imp 12155 89
imp 12156 89
imp 247 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 1190
imp 12166 89
imp 12167 89
imp 12141 12168
imp 12169 89
imp 12170 89
imp 12106 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12104 12185
imp 12186 89
imp 12100 12187
imp 12188 89
imp 1096 12189
imp 999 12190
imp 11652 12191
imp 9730 12192
imp 11628 12193
all 12194
all 12195
all 12196
all 12197
= 1033 1120
+ 8998 1
= 12200 583
imp 12201 89
all 12202
imp 12203 89
imp 12204 1102
= 1104 2199
imp 12206 89
all 12207
imp 12208 89
= 1109 3255
s 3733
= 169 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 286
all 12216
all 12217
s 3741
* 12219 5
s 12220
= 902 12221
imp 12222 89
all 12223
imp 12224 89
* 1 12221
+ 12226 435
= 17 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12225 12232
imp 12233 89
imp 12234 89
imp 12218 12235
imp 12236 89
imp 12237 89
imp 247 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 1193
imp 12247 89
imp 12248 89
imp 12210 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 12209 12263
imp 12264 89
imp 12205 12265
imp 12266 89
imp 1096 12267
imp 999 12268
imp 1094 12269
imp 11789 12270
imp 12199 12271
all 12272
all 12273
all 12274
all 12275
all 12276
spec 1225 938 3899
spec 12277 844 12278
spec 12198 892 12279
spec 12094 634 12280
spec 11984 11476 12281
spec 11849 973 12282
spec 11687 11473 12283
= 11561 1
+ 844 435
s 12286
+ 938 583
s 12288
= 12289 193
refl 12287
law 12291
subst 12290 12286 590 3899 12292
+ 51 4401
= 1 12289
= 12289 1
+ 4401 51
+ 51 4392
+ 12298 51
= 12299 1
+ 4384 51
+ 51 12301
+ 4392 51
+ 51 12303
= 12304 302
= 12303 1
+ 435 3184
+ 583 302
+ 51 1104
= 12308 12309
+ 590 8
+ 5 2184
= 12311 12312
all 12313
spec 34 435 3899
spec 12314 51 12315
spec 12310 583 12316
+ 435 5427
+ 583 2779
= 12319 1104
+ 1 590
= 2184 12321
spec 15 583 3899
spec 12322 51 12323
refl 12318
law 12325
subst 12320 5427 3184 12324 12326
+ 4392 1
+ 583 2184
= 12328 12329
+ 590 5
+ 12331 1
= 12332 12311
all 12333
spec 23 435 3899
spec 12334 583 12335
spec 12330 51 12336
subst 12306 12318 12307 12327 12337
subst 12306 12307 4401 12317 12338
refl 12302
law 12340
subst 12305 12301 4401 12339 12341
+ 12298 1
+ 51 12328
= 12343 12344
spec 4457 4384 4458
spec 12345 51 12346
subst 12300 12302 12294 12342 12347
s 4401
= 1 12299
+ 4401 0
s 12351
+ 12298 0
s 12353
= 12354 193
add0 4401
law 12356
refl 12352
law 12358
subst 12355 12351 4401 12357 12359
addS 4401 0
law 12361
subst 12300 12352 12349 12360 12362
refl 12297
law 12364
subst 12350 12297 12349 12363 12365
= 12288 1
+ 3184 435
+ 3353 583
= 12369 1
+ 51 2570
+ 51 2507
= 12372 302
spec 12322 435 12323
refl 12371
law 12375
subst 12373 2570 4384 12374 12376
+ 3353 1
+ 51 2184
= 12378 12379
spec 4457 583 4458
spec 12380 435 12381
subst 12370 12371 4401 12377 12382
= 12288 4438
= 938 1
= 1 2779
= 2779 1
+ 583 0
s 12388
+ 590 0
s 12390
= 12391 193
add0 583
law 12393
refl 12389
law 12395
subst 12392 12388 583 12394 12396
addS 583 0
law 12398
subst 12387 12389 844 12397 12399
refl 5427
law 12401
subst 12386 5427 844 12400 12402
subst 12385 5427 3184 12324 12403
refl 12286
law 12405
subst 12384 844 3184 12404 12406
subst 12367 12368 4401 12383 12407
subst 12290 12286 4401 12408 12292
subst 12296 12349 12297 12366 12409
subst 12296 12297 12294 12348 12410
subst 12295 12287 12294 12411 12292
+ 3184 3022
+ 3353 3184
= 12414 1
+ 583 3022
+ 51 12416
+ 590 3184
+ 51 12418
= 12419 302
= 12418 1
+ 590 302
= 12422 12379
+ 761 8
+ 5 3025
= 12424 12425
all 12426
spec 34 583 3899
spec 12427 51 12428
spec 12423 435 12429
subst 12421 12371 4401 12377 12430
refl 12417
law 12432
subst 12420 12416 4401 12431 12433
spec 12380 3022 12381
subst 12415 12417 12294 12434 12435
+ 3184 634
+ 3353 844
= 12438 12378
= 844 1
= 1104 4438
spec 15 435 3899
spec 12441 51 12442
= 1 5427
= 5427 1
+ 435 0
s 12446
= 12389 193
add0 435
law 12449
refl 12447
law 12451
subst 12448 12446 435 12450 12452
addS 435 0
law 12454
subst 12445 12447 634 12453 12455
refl 4333
law 12457
subst 12444 4333 634 12456 12458
subst 12440 4333 3022 12443 12459
refl 12437
law 12461
subst 12439 634 3022 12460 12462
+ 1 844
= 11561 12464
refl 11559
law 12466
subst 12465 844 3184 12404 12467
subst 12285 12437 12413 12463 12468
subst 12285 12413 12294 12436 12469
subst 12285 12294 12287 12412 12470
subst 12285 12287 938 12293 12471
mp 11560 12284 12472
* 1476 112
s 12474
+ 12475 1
= 12476 1660
imp 12477 89
all 12478
imp 12479 89
+ 1665 12474
= 17 12481
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12480 12486
imp 12487 89
imp 12488 89
imp 1657 12489
imp 12490 89
imp 12491 89
imp 247 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 7275 12500
spec 884 590 3899
spec 12501 17 12502
mp 1796 12503 3899
mp 11558 12473 12504
* 1511 112
s 12506
+ 12507 1
= 12508 1589
imp 12509 89
all 12510
imp 12511 89
+ 1594 12506
= 17 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
imp 12520 89
imp 1586 12521
imp 12522 89
imp 12523 89
imp 247 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 6155 12532
spec 884 583 3899
spec 12533 5 12534
mp 1820 12535 3899
mp 11531 12505 12536
* 1043 112
s 12538
+ 12539 1
= 12540 1923
imp 12541 89
all 12542
imp 12543 89
+ 1928 12538
= 17 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
imp 12552 89
imp 1920 12553
imp 12554 89
imp 12555 89
imp 247 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 6128 12564
spec 884 435 3899
spec 12565 1 12566
mp 2311 12567 3899
mp 11504 12537 12568
* 11476 973
* 12570 1686
= 12571 1
* 5 11473
* 12573 127
* 844 12574
* 973 1
* 12576 112
* 634 12577
+ 12575 12578
* 17 973
* 12580 435
* 938 12581
* 11476 5
* 12583 127
* 844 12584
+ 12582 12585
= 12586 1
* 844 17
* 634 17
+ 12588 12589
* 938 112
* 844 112
+ 12591 12592
* 193 112
= 12593 12594
= 1 761
= 1 12288
subst 12597 12286 590 3899 12406
refl 590
law 12599
subst 12596 590 12286 12598 12600
= 12593 1
+ 7511 10568
+ 17 12603
+ 17 12604
* 12287 17
* 12289 112
= 1 12607
= 12607 1
* 12294 17
+ 51 12298
* 12611 112
= 12612 1
* 51 17
* 4401 17
+ 12614 12615
* 51 112
* 12298 112
+ 12617 12618
= 12619 1
+ 17 12615
+ 112 12618
= 12622 113
= 12618 1
* 4384 17
+ 12614 12625
* 4392 112
+ 12617 12627
= 12628 1
+ 17 12625
+ 112 12627
= 12631 113
= 12627 1
+ 7830 3500
+ 10557 11155
= 12635 1
+ 7511 3500
* 112 583
+ 12638 11155
+ 12638 1
= 12639 12640
refl 12637
law 12642
subst 12641 3500 10568 11160 12643
+ 1 11155
= 12635 12645
refl 12634
law 12647
subst 12646 7830 7511 10563 12648
subst 12636 12637 12603 12644 12649
* 4392 1
+ 10540 10539
= 12651 12652
* 12331 1
+ 10539 59
= 12654 12655
all 12656
spec 80 435 3899
spec 12657 583 12658
spec 12653 17 12659
subst 12633 12634 12603 12650 12660
refl 12630
law 12662
subst 12632 12625 12603 12661 12663
+ 1 12627
= 12628 12665
spec 56 17 3899
refl 12626
law 12668
subst 12666 12614 17 12667 12669
subst 12629 12630 12604 12664 12670
* 12298 1
+ 55 12651
= 12672 12673
* 2997 1
+ 55 59
= 12675 12676
all 12677
spec 80 51 3899
spec 12678 4384 12679
spec 12674 17 12680
subst 12624 12626 12604 12671 12681
refl 12621
law 12683
subst 12623 12615 12604 12682 12684
+ 1 12618
= 12619 12686
refl 12616
law 12688
subst 12687 12614 17 12667 12689
subst 12620 12621 12605 12685 12690
* 12611 1
+ 55 12672
= 12692 12693
spec 12678 4401 12679
spec 12694 17 12695
subst 12613 12616 12605 12691 12696
= 12607 10575
refl 12606
law 12699
subst 12698 12287 12294 12411 12700
subst 12609 12610 12605 12697 12701
subst 12608 12606 12605 12702 12700
+ 17 10568
+ 17 7511
+ 12704 12705
* 112 590
+ 112 12707
+ 112 12638
+ 12708 12709
= 12710 1
+ 10568 12705
+ 17 12712
+ 12707 12709
+ 112 12714
= 12715 113
= 12714 1
+ 10568 7511
+ 17 12718
+ 12707 12638
+ 112 12720
= 12721 113
+ 12707 1
+ 1 12707
= 12723 12724
spec 15 10568 3899
spec 12725 7511 12726
refl 12719
law 12728
subst 12722 12718 12603 12727 12729
+ 12707 113
+ 112 12723
= 12731 12732
* 127 761
+ 12734 8
+ 12734 1
+ 5 12736
= 12735 12737
all 12738
spec 34 10568 3899
spec 12739 17 12740
spec 12733 7511 12741
subst 12717 12719 12604 12730 12742
refl 12713
law 12744
subst 12716 12712 12604 12743 12745
+ 12708 1
= 12747 12732
+ 127 5
+ 12749 1
+ 127 8
= 12750 12751
all 12752
spec 23 17 3899
spec 12753 10568 12754
spec 12748 12705 12755
subst 12711 12713 12605 12746 12756
+ 12704 12589
+ 12708 12592
= 12759 12747
= 12592 1
* 3022 17
* 3184 112
= 12763 1
+ 12614 7830
+ 12617 10557
= 12766 1
+ 17 7830
+ 112 10557
= 12769 113
refl 12768
law 12771
subst 12770 7830 7511 10563 12772
+ 1 10557
= 12766 12774
refl 12765
law 12776
subst 12775 12614 17 12667 12777
subst 12767 12768 12705 12773 12778
* 3184 1
+ 55 10540
= 12780 12781
spec 12678 435 12679
spec 12782 17 12783
subst 12764 12765 12705 12779 12784
= 12592 10575
refl 12589
law 12787
subst 12786 634 3022 12460 12788
subst 12761 12762 12705 12785 12789
refl 12758
law 12791
subst 12760 12589 12705 12790 12792
+ 1 12592
= 12593 12794
= 12591 1
* 3184 17
* 3353 112
= 12798 1
+ 12614 3500
+ 12617 11155
= 12801 1
+ 17 3500
+ 112 11155
= 12804 113
refl 12803
law 12806
subst 12805 3500 10568 11160 12807
= 12801 12645
refl 12800
law 12810
subst 12809 12614 17 12667 12811
subst 12802 12803 12704 12808 12812
* 3353 1
+ 55 10539
= 12814 12815
spec 12678 583 12679
spec 12816 17 12817
subst 12799 12800 12704 12813 12818
= 12591 10575
refl 12588
law 12821
subst 12820 844 3184 12404 12822
subst 12796 12797 12704 12819 12823
refl 12590
law 12825
subst 12795 12588 12704 12824 12826
subst 12602 12758 12706 12793 12827
subst 12602 12706 12605 12757 12828
subst 12602 12605 12606 12703 12829
subst 12595 12286 590 12601 12830
* 938 1
+ 12832 12585
= 12833 12593
= 1 12581
+ 583 634
= 12836 590
imp 2182 1102
imp 2226 10357
imp 12839 89
imp 12840 89
imp 2190 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 2188 12855
imp 12856 89
imp 12838 12857
imp 12858 89
+ 590 844
= 12860 761
* 70 435
= 12862 112
imp 11613 12863
imp 1796 12864
imp 3549 12865
imp 12861 12866
imp 10650 12867
+ 761 938
= 12869 794
= 2426 127
imp 11740 12871
imp 2619 12872
imp 7183 12873
imp 12870 12874
imp 10681 12875
all 12876
+ 794 903
= 12878 894
imp 11875 6172
imp 1184 12880
imp 1147 12881
imp 12879 12882
imp 10721 12883
all 12884
all 12885
imp 999 1186
imp 2250 12887
imp 2226 12888
imp 2190 12889
imp 10785 12890
all 12891
all 12892
all 12893
spec 7417 127 7484
spec 12894 634 12895
spec 12886 17 12896
spec 12877 5 12897
spec 12868 11473 12898
mp 12859 12899 3899
= 12860 1
subst 12597 12286 4401 12408 12406
= 12860 2184
refl 12836
law 12904
subst 12903 634 3022 12460 12905
subst 12901 12416 4401 12431 12906
subst 12901 4401 12286 12902 12907
subst 12901 12286 590 3899 12908
mp 12837 12900 12909
mp 1796 12910 3899
mp 1820 12911 3899
mp 11504 12912 12568
refl 12574
law 12914
subst 12835 12574 17 12913 12915
* 844 1
+ 12591 12917
= 12918 12593
= 1 12584
= 12286 590
imp 9527 2149
imp 9558 6176
imp 12923 89
imp 12924 89
imp 2226 12925
imp 12926 89
imp 12927 89
imp 9534 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 9532 12942
imp 12943 89
imp 12922 12944
imp 12945 89
= 3365 903
imp 12947 89
all 12948
imp 12949 89
imp 12950 1102
= 2178 794
imp 12952 89
all 12953
imp 12954 89
= 11627 1156
imp 11652 1190
imp 12957 89
imp 12958 89
imp 7033 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12955 12976
imp 12977 89
imp 12951 12978
imp 12979 89
= 12288 761
* 11614 127
= 12982 112
imp 6128 12983
imp 11558 12984
imp 3549 12985
imp 12981 12986
imp 12980 12987
= 7103 1043
imp 12989 89
all 12990
imp 12991 89
imp 12992 3030
= 3365 894
imp 12994 89
all 12995
imp 12996 89
= 11753 1119
imp 11813 10626
imp 12999 89
imp 13000 89
imp 7137 13001
imp 13002 89
imp 13003 89
imp 12998 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 12997 13018
imp 13019 89
imp 12993 13020
imp 13021 89
+ 903 590
= 13023 794
= 1539 127
imp 6155 13025
imp 8822 13026
imp 7183 13027
imp 13024 13028
imp 13022 13029
all 13030
= 7192 1511
imp 13032 89
all 13033
imp 13034 89
imp 13035 3191
= 7103 1035
imp 13037 89
all 13038
imp 13039 89
= 11887 1148
imp 11947 10657
imp 13042 89
imp 13043 89
imp 7226 13044
imp 13045 89
imp 13046 89
imp 13041 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13040 13061
imp 13062 89
imp 13036 13063
imp 13064 89
+ 1043 761
= 13066 894
imp 7275 2427
imp 9459 13068
imp 1147 13069
imp 13067 13070
imp 13065 13071
all 13072
all 13073
= 7285 1476
imp 13075 89
all 13076
imp 13077 89
imp 13078 3360
= 7192 1156
imp 13080 89
all 13081
imp 13082 89
= 11996 1111
imp 12056 10697
imp 13085 89
imp 13086 89
imp 7319 13087
imp 13088 89
imp 13089 89
imp 13084 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13083 13104
imp 13105 89
imp 13079 13106
imp 13107 89
imp 999 6172
imp 9558 13109
imp 2226 13110
imp 9534 13111
imp 13108 13112
all 13113
all 13114
all 13115
= 7351 1157
imp 13117 89
all 13118
imp 13119 89
imp 13120 1102
= 7285 1119
imp 13122 89
all 13123
imp 13124 89
= 12105 2191
imp 7385 12168
imp 13127 89
imp 13128 89
imp 13126 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13125 13143
imp 13144 89
imp 13121 13145
imp 13146 89
imp 11652 1443
imp 7033 13148
imp 12956 13149
imp 13147 13150
all 13151
all 13152
all 13153
all 13154
spec 7482 844 7483
spec 13155 112 13156
spec 13116 435 13157
spec 13074 17 13158
spec 13031 973 13159
spec 12988 1 13160
mp 12946 13161 3899
mp 12921 13162 3899
mp 1796 13163 3899
mp 11531 13164 12536
mp 2311 13165 3899
refl 12577
law 13167
subst 12920 12577 17 13166 13168
subst 12919 17 12577 13169 12826
subst 12834 17 12574 12916 13170
subst 12587 12590 11476 12831 13171
* 5 112
* 1 13173
* 112 435
* 5 13175
* 1 13176
* 435 583
* 112 13178
* 5 13179
* 1 13180
* 5 12638
* 1 13182
* 127 435
* 5 13184
* 1 13185
* 127 13178
* 5 13187
* 1 13188
* 127 583
* 5 13190
* 1 13191
+ 13189 13192
+ 13186 13193
+ 7770 13194
+ 13183 13195
+ 13181 13196
+ 13177 13197
+ 13174 13198
= 1 12586
+ 13181 13183
+ 13177 13201
+ 13174 13202
+ 13195 13203
* 17 13178
* 5 13205
* 583 590
* 435 13207
* 17 13208
* 5 13209
* 435 590
* 17 13211
* 5 13212
+ 13210 13213
+ 13206 13214
+ 10550 13215
* 17 127
* 5 13217
* 17 13190
* 5 13219
* 127 13207
* 17 13221
* 5 13222
* 127 590
* 17 13224
* 5 13225
+ 13223 13226
+ 13220 13227
+ 13218 13228
+ 13216 13229
= 13230 1
+ 13183 13194
+ 13181 13232
+ 13177 13233
+ 13174 13234
+ 7770 13235
+ 13226 13215
+ 13223 13237
+ 13220 13238
+ 13218 13239
+ 10550 13240
= 13241 1
+ 7770 13234
+ 13174 13243
+ 10550 13239
+ 13218 13245
+ 13218 1
= 13246 13247
= 13245 1
+ 7770 13233
+ 13177 13250
+ 10550 13238
+ 13220 13252
+ 13220 1
= 13253 13254
= 13252 1
+ 7770 13232
+ 13181 13257
+ 10550 13237
+ 13223 13259
+ 13223 1
= 13260 13261
+ 13226 1
+ 10550 13263
+ 10550 1
+ 13226 13265
= 13264 13266
* 17 12638
+ 13268 8
+ 13268 1
+ 5 13270
= 13269 13271
all 13272
spec 34 7770 3899
spec 13273 13183 13274
spec 13267 13194 13275
refl 13258
law 13277
subst 13262 13257 13196 13276 13278
+ 10550 13261
+ 13223 13265
= 13280 13281
spec 13273 13181 13274
spec 13282 13232 13283
subst 13256 13258 13197 13279 13284
refl 13251
law 13286
subst 13255 13250 13197 13285 13287
+ 10550 13254
+ 13220 13265
= 13289 13290
spec 13273 13177 13274
spec 13291 13233 13292
subst 13249 13251 13198 13288 13293
refl 13244
law 13295
subst 13248 13243 13198 13294 13296
+ 10550 13247
+ 13218 13265
= 13298 13299
spec 13273 13174 13274
spec 13300 13234 13301
subst 13242 13244 13199 13297 13302
+ 13194 13203
+ 7770 13304
+ 13215 13229
+ 10550 13306
= 13307 13265
= 13306 1
+ 13183 13193
+ 13181 13310
+ 13177 13311
+ 13174 13312
+ 13186 13313
+ 13226 13214
+ 13223 13315
+ 13220 13316
+ 13218 13317
+ 13206 13318
= 13319 1
+ 13186 13312
+ 13174 13321
+ 13206 13317
+ 13218 13323
= 13324 13247
= 13323 1
+ 13186 13311
+ 13177 13327
+ 13206 13316
+ 13220 13329
= 13330 13254
= 13329 1
+ 13186 13310
+ 13181 13333
+ 13206 13315
+ 13223 13335
= 13336 13261
+ 13206 13263
+ 13206 1
+ 13226 13339
= 13338 13340
* 112 13207
* 17 13342
+ 13343 8
+ 13343 1
+ 5 13345
= 13344 13346
all 13347
spec 34 13186 3899
spec 13348 13183 13349
spec 13341 13193 13350
refl 13334
law 13352
subst 13337 13333 13232 13351 13353
+ 13206 13261
+ 13223 13339
= 13355 13356
spec 13348 13181 13349
spec 13357 13310 13358
subst 13332 13334 13233 13354 13359
refl 13328
law 13361
subst 13331 13327 13233 13360 13362
+ 13206 13254
+ 13220 13339
= 13364 13365
spec 13348 13177 13349
spec 13366 13311 13367
subst 13326 13328 13234 13363 13368
refl 13322
law 13370
subst 13325 13321 13234 13369 13371
+ 13206 13247
+ 13218 13339
= 13373 13374
spec 13348 13174 13349
spec 13375 13312 13376
subst 13320 13322 13235 13372 13377
+ 13193 13203
+ 13186 13379
+ 13214 13229
+ 13206 13381
= 13382 13339
= 13381 1
+ 13183 13192
+ 13181 13385
+ 13177 13386
+ 13174 13387
+ 13189 13388
+ 13226 13213
+ 13223 13390
+ 13220 13391
+ 13218 13392
+ 13210 13393
= 13394 1
+ 13189 13387
+ 13174 13396
+ 13210 13392
+ 13218 13398
= 13399 13247
= 13398 1
+ 13189 13386
+ 13177 13402
+ 13210 13391
+ 13220 13404
= 13405 13254
= 13404 1
+ 13189 13385
+ 13181 13408
+ 13210 13390
+ 13223 13410
= 13411 13261
+ 13210 13263
+ 13210 1
+ 13226 13414
= 13413 13415
* 590 761
* 583 13417
* 112 13418
* 17 13419
+ 13420 8
+ 13420 1
+ 5 13422
= 13421 13423
all 13424
spec 34 13189 3899
spec 13425 13183 13426
spec 13416 13192 13427
refl 13409
law 13429
subst 13412 13408 13310 13428 13430
+ 13210 13261
+ 13223 13414
= 13432 13433
spec 13425 13181 13426
spec 13434 13385 13435
subst 13407 13409 13311 13431 13436
refl 13403
law 13438
subst 13406 13402 13311 13437 13439
+ 13210 13254
+ 13220 13414
= 13441 13442
spec 13425 13177 13426
spec 13443 13386 13444
subst 13401 13403 13312 13440 13445
refl 13397
law 13447
subst 13400 13396 13312 13446 13448
+ 13210 13247
+ 13218 13414
= 13450 13451
spec 13425 13174 13426
spec 13452 13387 13453
subst 13395 13397 13313 13449 13454
+ 13192 13203
+ 13189 13456
+ 13213 13229
+ 13210 13458
= 13459 13414
= 13458 1
+ 13192 13202
+ 13174 13462
+ 13213 13228
+ 13218 13464
= 13465 13247
= 13464 1
+ 13192 13201
+ 13177 13468
+ 13213 13227
+ 13220 13470
= 13471 13254
= 13470 1
+ 13192 13183
+ 13181 13474
+ 13213 13226
+ 13223 13476
= 13477 13261
+ 13213 1
+ 1 13213
= 13479 13480
spec 15 13192 3899
spec 13481 13183 13482
refl 13475
law 13484
subst 13478 13474 13385 13483 13485
+ 13213 13261
+ 13223 13479
= 13487 13488
* 583 761
* 112 13490
* 17 13491
+ 13492 8
+ 13492 1
+ 5 13494
= 13493 13495
all 13496
spec 34 13192 3899
spec 13497 13181 13498
spec 13489 13183 13499
subst 13473 13475 13386 13486 13500
refl 13469
law 13502
subst 13472 13468 13386 13501 13503
+ 13213 13254
+ 13220 13479
= 13505 13506
spec 13497 13177 13498
spec 13507 13201 13508
subst 13467 13469 13387 13504 13509
refl 13463
law 13511
subst 13466 13462 13387 13510 13512
+ 13213 13247
+ 13218 13479
= 13514 13515
spec 13497 13174 13498
spec 13516 13202 13517
subst 13461 13463 13388 13513 13518
refl 13457
law 13520
subst 13460 13456 13388 13519 13521
+ 13214 1
+ 13210 13479
= 13523 13524
+ 13420 5
+ 13526 1
= 13527 13421
all 13528
spec 23 13189 3899
spec 13529 13192 13530
spec 13525 13203 13531
subst 13384 13457 13389 13522 13532
subst 13384 13389 13313 13455 13533
refl 13380
law 13535
subst 13383 13379 13313 13534 13536
+ 13215 1
+ 13206 13523
= 13538 13539
+ 13343 5
+ 13541 1
= 13542 13344
all 13543
spec 23 13186 3899
spec 13544 13193 13545
spec 13540 13203 13546
subst 13309 13380 13314 13537 13547
subst 13309 13314 13235 13378 13548
refl 13305
law 13550
subst 13308 13304 13235 13549 13551
+ 13216 1
+ 10550 13538
= 13553 13554
+ 13268 5
+ 13556 1
= 13557 13269
all 13558
spec 23 7770 3899
spec 13559 13194 13560
spec 13555 13203 13561
subst 13231 13305 13236 13552 13562
subst 13231 13236 13199 13303 13563
+ 13195 12578
+ 13216 12585
= 13566 13553
= 12585 1
+ 13174 13183
* 3022 13569
+ 13218 13226
* 3184 13571
= 13572 1
+ 13177 13181
+ 13569 13574
+ 13220 13223
+ 13571 13576
= 13577 1
+ 13183 13574
+ 13174 13579
+ 13226 13576
+ 13218 13581
= 13582 13247
= 13581 1
+ 13183 13181
+ 13177 13585
+ 13226 13223
+ 13220 13587
= 13588 13254
+ 1 13226
= 13263 13590
spec 15 13183 3899
spec 13591 13181 13592
refl 13586
law 13594
subst 13589 13585 13201 13593 13595
+ 13226 13254
+ 13220 13263
= 13597 13598
* 435 761
* 112 13600
* 17 13601
+ 13602 8
+ 13602 1
+ 5 13604
= 13603 13605
all 13606
spec 34 13183 3899
spec 13607 13177 13608
spec 13599 13181 13609
subst 13584 13586 13202 13596 13610
refl 13580
law 13612
subst 13583 13579 13202 13611 13613
+ 13571 1
+ 13218 13263
= 13615 13616
* 17 13175
+ 13618 5
+ 13619 1
+ 13618 8
= 13620 13621
all 13622
spec 23 13174 3899
spec 13623 13183 13624
spec 13617 13574 13625
subst 13578 13580 13203 13614 13626
* 51 13569
* 435 13569
+ 13628 13629
* 51 13571
* 583 13571
+ 13631 13632
= 13633 1
+ 13569 13629
+ 13571 13632
= 13636 13615
= 13632 1
* 435 13174
* 435 13183
+ 13639 13640
* 583 13218
* 583 13226
+ 13642 13643
= 13644 1
+ 13177 13640
+ 13220 13643
= 13647 13254
= 13643 1
* 435 13182
* 1 13650
* 583 13225
* 5 13652
= 13653 59
= 13652 1
* 435 12638
* 5 13656
* 583 13224
* 17 13658
= 13659 70
= 13658 1
* 13175 583
* 13190 1
* 127 10540
= 13663 13664
all 7852
spec 86 112 3899
spec 13666 435 13667
spec 13665 583 13668
* 435 112
* 13670 583
* 583 127
* 13672 590
= 13673 11144
spec 10561 112 10562
refl 13671
law 13676
subst 13674 13670 13175 13675 13677
= 1 13673
* 13672 1
* 583 6167
= 13680 13681
spec 10589 112 10590
spec 13682 583 13683
subst 13679 13671 13656 13684 13677
subst 13661 13671 13662 13678 13685
subst 13661 13662 13179 13669 13686
refl 13657
law 13688
subst 13660 13656 13179 13687 13689
* 7775 12638
spec 10571 12638 10572
* 4137 12638
* 3500 13224
* 1 13224
= 13694 13695
refl 13693
law 13697
subst 13696 4137 7775 10577 13698
= 1 13694
spec 10584 12638 10591
subst 13700 13693 13650 13701 13698
subst 13655 13693 13691 13699 13702
subst 13655 13691 13657 13692 13703
subst 13655 13657 13180 13690 13704
refl 13651
law 13706
subst 13654 13650 13180 13705 13707
* 7787 13182
* 11164 1
* 5 10540
= 13710 13711
spec 85 435 7783
spec 13712 13182 13713
* 7510 13182
* 7853 13225
* 1 13225
= 13716 13717
spec 10561 1 10562
refl 13715
law 13720
subst 13718 7510 7787 13719 13721
= 1 13716
spec 10589 1 10590
spec 7856 13182 13724
subst 13723 13715 13640 13725 13721
subst 13649 13715 13709 13722 13726
subst 13649 13709 13651 13714 13727
subst 13649 13651 13181 13708 13728
refl 13646
law 13730
subst 13648 13640 13181 13729 13731
+ 1 13643
= 13644 13733
= 13642 1
* 435 13173
* 1 13736
* 583 13217
* 5 13738
= 13739 59
= 13738 1
* 5 13670
* 17 13672
= 13743 70
refl 13742
law 13745
subst 13744 13670 13175 13675 13746
* 7775 112
spec 10571 112 10572
* 4137 112
* 3500 127
= 13751 7773
refl 13750
law 13753
subst 13752 4137 7775 10577 13754
= 1 13751
spec 10584 112 10591
subst 13756 13750 13736 13757 13754
subst 13741 13750 13748 13755 13758
subst 13741 13748 13742 13749 13759
subst 13741 13742 13176 13747 13760
refl 13737
law 13762
subst 13740 13736 13176 13761 13763
* 7787 13173
spec 13712 13173 13713
* 7510 13173
* 7853 13217
* 1 13217
= 13768 13769
refl 13767
law 13771
subst 13770 7510 7787 13719 13772
= 1 13768
spec 7856 13173 13724
subst 13774 13767 13639 13775 13772
subst 13735 13767 13765 13773 13776
subst 13735 13765 13737 13766 13777
subst 13735 13737 13177 13764 13778
refl 13641
law 13780
subst 13734 13639 13177 13779 13781
subst 13645 13646 13574 13732 13782
* 583 13247
+ 13642 10540
= 13784 13785
* 590 8
+ 10585 10539
= 13787 13788
all 13789
spec 74 435 3899
spec 13790 13174 13791
spec 13786 13183 13792
subst 13638 13641 13574 13783 13793
refl 13635
law 13795
subst 13637 13629 13574 13794 13796
+ 1 13632
= 13633 13798
= 13631 1
* 51 13174
* 51 13183
+ 13801 13802
* 51 13218
* 51 13226
+ 13804 13805
= 13806 1
+ 13174 13802
+ 13218 13805
= 13809 13247
spec 56 13183 3899
refl 13808
law 13812
subst 13810 13802 13183 13811 13813
+ 1 13805
= 13806 13815
spec 56 13174 3899
refl 13803
law 13818
subst 13816 13801 13174 13817 13819
subst 13807 13808 13569 13814 13820
* 51 13247
+ 13804 55
= 13822 13823
* 51 8
+ 233 55
= 13825 13826
all 13827
spec 74 51 3899
spec 13828 13174 13829
spec 13824 13183 13830
subst 13800 13803 13569 13821 13831
refl 13630
law 13833
subst 13799 13628 13569 13832 13834
subst 13634 13635 13575 13797 13835
spec 12782 13569 12783
subst 13573 13630 13575 13836 13837
subst 13573 13575 13203 13627 13838
* 3022 12577
* 3184 12584
= 13841 12780
= 12584 1
* 1 11164
+ 64 13844
* 13845 112
* 5 11166
+ 7779 13847
* 13848 127
= 13849 1
* 64 112
* 13844 112
+ 13851 13852
* 7779 127
* 13847 127
+ 13854 13855
= 13856 1
+ 13174 13852
+ 13218 13855
= 13859 13247
= 13855 1
* 11164 112
* 1 13862
* 11166 127
* 5 13864
= 13865 59
= 13864 1
* 5 10557
* 590 127
* 17 13869
= 13870 70
spec 11158 112 11159
refl 13868
law 13873
subst 13871 10557 12638 13872 13874
spec 11169 112 11170
subst 13867 13868 13182 13875 13876
refl 13863
law 13878
subst 13866 13862 13182 13877 13879
* 13847 1
* 5 11167
= 13881 13882
spec 85 11164 7783
spec 13883 112 13884
subst 13861 13863 13183 13880 13885
refl 13858
law 13887
subst 13860 13852 13183 13886 13888
+ 1 13855
= 13856 13890
spec 7782 112 7784
refl 13853
law 13893
subst 13891 13851 13174 13892 13894
subst 13857 13858 13569 13889 13895
* 13848 1
+ 7780 13881
= 13897 13898
+ 10554 5
* 13900 1
+ 10607 59
= 13901 13902
all 13903
spec 80 64 3899
spec 13904 13844 13905
spec 13899 112 13906
subst 13850 13853 13569 13896 13907
= 12584 7773
= 12583 1
+ 5 11164
* 13911 1
+ 17 11166
* 13913 5
= 13914 1
+ 59 13710
* 11166 5
+ 69 13917
= 13918 1
+ 64 13710
+ 7779 13917
+ 7779 1
= 13921 13922
= 13917 1
* 5 10560
* 5 590
* 17 13926
= 13927 1
* 64 583
spec 7782 583 7784
* 69 590
= 13931 11144
refl 2426
law 13933
subst 13932 59 64 7792 13934
= 1 13931
spec 84 583 7802
subst 13936 2426 13925 13937 13934
subst 13928 2426 13929 13935 13938
subst 13928 13929 13844 13930 13939
* 17 10585
= 13941 70
spec 11158 1 11159
refl 13711
law 13944
subst 13942 10540 10560 13943 13945
spec 11169 1 11170
subst 13924 13711 13925 13946 13947
subst 13924 13925 13844 13940 13948
refl 13920
law 13950
subst 13923 13710 13844 13949 13951
+ 1 13917
= 13918 13953
refl 13916
law 13955
subst 13954 59 64 7792 13956
subst 13919 13920 13845 13952 13957
* 13913 1
+ 70 11167
= 13959 13960
* 135 1
+ 324 59
= 13962 13963
all 13964
spec 80 5 3899
spec 13965 11164 13966
spec 13961 1 13967
subst 13915 13916 13845 13958 13968
= 12583 64
= 11476 1
* 3184 5
* 3353 17
= 13973 1
+ 233 7853
+ 12614 11173
= 13976 1
+ 5 7853
+ 17 11173
= 13979 25
refl 13978
law 13981
subst 13980 7853 11164 11176 13982
+ 1 11173
= 13976 13984
spec 56 5 3899
refl 13975
law 13987
subst 13985 233 5 13986 13988
subst 13977 13978 13911 13983 13989
spec 12816 5 12817
subst 13974 13975 13911 13990 13991
= 11476 7789
refl 973
law 13994
subst 13993 844 3184 12404 13995
subst 13971 13972 13911 13992 13996
refl 12576
law 13998
subst 13970 973 13911 13997 13999
subst 13910 13912 13845 13969 14000
subst 13909 12576 13845 14001 13168
subst 13843 13846 13569 13908 14002
refl 13840
law 14004
subst 13842 12577 13569 14003 14005
* 1 12584
= 12585 14007
refl 12578
law 14009
subst 14008 634 3022 12460 14010
subst 13568 13840 13570 14006 14011
subst 13568 13570 13203 13839 14012
refl 13565
law 14014
subst 13567 12578 13203 14013 14015
+ 1 12585
= 12586 14017
= 12582 1
+ 7770 13186
* 3184 14020
+ 10550 13206
* 3353 14022
= 14023 1
+ 14020 13193
+ 14022 1
+ 10550 13339
= 14026 14027
spec 13559 13186 13560
spec 14028 13193 14029
* 51 14020
* 583 14020
+ 14031 14032
* 51 14022
* 590 14022
+ 14034 14035
= 14036 1
+ 14020 14032
+ 14022 14035
= 14039 14026
= 14035 1
+ 13192 13189
spec 13481 13189 13482
* 583 7770
* 583 13186
+ 14044 14045
* 590 10550
* 590 13206
+ 14047 14048
= 14049 1
+ 13192 14045
+ 13213 14048
= 14052 13479
= 14048 1
* 583 13185
* 1 14055
* 590 13205
* 5 14057
= 14058 59
= 14057 1
* 583 13184
* 5 14061
* 590 13178
* 17 14063
= 14064 70
= 14063 1
* 583 435
* 127 14067
* 590 583
* 435 14069
= 14070 7510
spec 11158 435 11159
refl 14068
law 14073
subst 14071 14067 13178 14072 14074
* 13190 435
* 13211 1
* 435 10539
= 14077 14078
spec 7857 583 7858
spec 14079 435 14080
* 13672 435
* 590 435
* 14083 583
= 14084 10560
spec 11158 127 11159
refl 14082
law 14087
subst 14085 13672 13190 14086 14088
= 1 14084
* 14083 1
* 590 7510
= 14091 14092
spec 11188 127 11189
spec 14093 435 14094
subst 14090 14082 14061 14095 14088
subst 14066 14082 14076 14089 14096
subst 14066 14076 14068 14081 14097
subst 14066 14068 13187 14075 14098
refl 14062
law 14100
subst 14065 14061 13187 14099 14101
* 11164 13184
spec 11169 13184 11170
* 7853 13184
* 11173 13178
* 1 13178
= 14106 14107
refl 14105
law 14109
subst 14108 7853 11164 11176 14110
= 1 14106
spec 11183 13184 11190
subst 14112 14105 14055 14113 14110
subst 14060 14105 14103 14111 14114
subst 14060 14103 14062 14104 14115
subst 14060 14062 13188 14102 14116
refl 14056
law 14118
subst 14059 14055 13188 14117 14119
* 10560 13185
* 13926 1
* 5 10539
= 14122 14123
spec 85 583 7783
spec 14124 13185 14125
* 10540 13185
* 10585 13205
* 1 13205
= 14128 14129
refl 14127
law 14131
subst 14130 10540 10560 13943 14132
= 1 14128
spec 11188 1 11189
spec 10588 13185 14135
subst 14134 14127 14045 14136 14132
subst 14054 14127 14121 14133 14137
subst 14054 14121 14056 14126 14138
subst 14054 14056 13189 14120 14139
refl 14051
law 14141
subst 14053 14045 13189 14140 14142
+ 1 14048
= 14049 14144
= 14047 1
* 583 7061
* 1 14147
* 590 7511
* 5 14149
= 14150 59
= 14149 1
* 5 13672
* 17 14083
= 14154 70
refl 14153
law 14156
subst 14155 13672 13190 14086 14157
* 11164 127
spec 11169 127 11170
* 7853 127
* 11173 435
= 14162 7787
refl 14161
law 14164
subst 14163 7853 11164 11176 14165
= 1 14162
spec 11183 127 11190
subst 14167 14161 14147 14168 14165
subst 14152 14161 14159 14166 14169
subst 14152 14159 14153 14160 14170
subst 14152 14153 13191 14158 14171
refl 14148
law 14173
subst 14151 14147 13191 14172 14174
* 10560 7061
spec 14124 7061 14125
* 10540 7061
* 10585 7511
* 1 7511
= 14179 14180
refl 14178
law 14182
subst 14181 10540 10560 13943 14183
= 1 14179
spec 10588 7061 14135
subst 14185 14178 14044 14186 14183
subst 14146 14178 14176 14184 14187
subst 14146 14176 14148 14177 14188
subst 14146 14148 13192 14175 14189
refl 14046
law 14191
subst 14145 14044 13192 14190 14192
subst 14050 14051 14042 14143 14193
* 590 13265
+ 14047 10539
= 14195 14196
* 761 8
* 761 1
+ 11184 14199
= 14198 14200
all 14201
spec 74 583 3899
spec 14202 7770 14203
spec 14197 13186 14204
subst 14041 14046 14042 14194 14205
subst 14041 14042 13193 14043 14206
refl 14038
law 14208
subst 14040 14032 13193 14207 14209
+ 1 14035
= 14036 14211
= 14034 1
* 51 7770
* 51 13186
+ 14214 14215
* 51 10550
* 51 13206
+ 14217 14218
= 14219 1
+ 7770 14215
+ 10550 14218
= 14222 13265
spec 56 13186 3899
refl 14221
law 14225
subst 14223 14215 13186 14224 14226
+ 1 14218
= 14219 14228
spec 56 7770 3899
refl 14216
law 14231
subst 14229 14214 7770 14230 14232
subst 14220 14221 14020 14227 14233
* 51 13265
+ 14217 55
= 14235 14236
spec 13828 7770 13829
spec 14237 13186 14238
subst 14213 14216 14020 14234 14239
refl 14033
law 14241
subst 14212 14031 14020 14240 14242
subst 14037 14038 14025 14210 14243
spec 12816 14020 12817
subst 14024 14033 14025 14244 14245
subst 14024 14025 13195 14030 14246
* 3184 12574
* 3353 12581
= 14249 12814
= 12581 1
* 1 7775
+ 64 14252
* 14253 127
+ 7779 11140
* 14255 435
= 14256 1
* 14252 127
+ 7778 14258
* 11140 435
+ 10606 14260
= 14261 1
+ 7770 14258
+ 10550 14260
= 14264 13265
= 14260 1
* 7775 127
* 1 14267
* 10568 435
* 5 14269
= 14270 59
= 14269 1
* 5 3340
* 17 14067
= 14274 70
spec 10561 127 10562
refl 14273
law 14277
subst 14275 3340 13184 14276 14278
spec 10571 127 10572
subst 14272 14273 13185 14279 14280
refl 14268
law 14282
subst 14271 14267 13185 14281 14283
* 11140 1
* 5 10569
= 14285 14286
spec 85 7775 7783
spec 14287 127 14288
subst 14266 14268 13186 14284 14289
refl 14263
law 14291
subst 14265 14258 13186 14290 14292
+ 1 14260
= 14261 14294
refl 14259
law 14296
subst 14295 7778 7770 7785 14297
subst 14262 14263 14020 14293 14298
* 14255 1
+ 7780 14285
= 14300 14301
spec 13904 14252 13905
spec 14302 127 14303
subst 14257 14259 14020 14299 14304
= 12581 7787
= 12580 1
+ 1 7787
* 5 14308
* 17 13911
= 14310 1
* 5 7787
+ 59 14312
* 17 11164
+ 69 14314
= 14315 1
+ 64 14312
+ 7779 14314
= 14318 13922
= 14314 1
* 64 435
spec 7782 435 7784
= 10544 10560
refl 1539
law 14324
subst 14323 59 64 7792 14325
= 1 10544
spec 84 435 7802
subst 14327 1539 14312 14328 14325
subst 14320 1539 14321 14326 14329
subst 14320 14321 14252 14322 14330
refl 14317
law 14332
subst 14319 14312 14252 14331 14333
+ 1 14314
= 14315 14335
refl 14313
law 14337
subst 14336 59 64 7792 14338
subst 14316 14317 14253 14334 14339
* 112 8
+ 148 324
= 14341 14342
all 14343
spec 74 5 3899
spec 14344 1 14345
spec 72 7787 14346
subst 14311 14313 14253 14340 14347
= 12580 70
= 973 1
* 3022 1
= 13972 1
+ 55 7510
= 13975 1
+ 1 7510
= 13978 8
refl 14355
law 14357
subst 14356 7510 7787 13719 14358
+ 1 7853
= 13975 14360
spec 56 1 3899
refl 14353
law 14363
subst 14361 55 1 14362 14364
subst 14354 14355 14308 14359 14365
spec 12782 1 12783
subst 14352 14353 14308 14366 14367
= 973 64
refl 11473
law 14370
subst 14369 634 3022 12460 14371
subst 14350 14351 14308 14368 14372
refl 12573
law 14374
subst 14349 11473 14308 14373 14375
subst 14307 14309 14253 14348 14376
subst 14306 12573 14253 14377 12915
subst 14251 14254 14020 14305 14378
refl 14248
law 14380
subst 14250 12574 14020 14379 14381
* 1 12581
= 12582 14383
refl 12575
law 14385
subst 14384 844 3184 12404 14386
subst 14019 14248 14021 14382 14387
subst 14019 14021 13195 14247 14388
refl 12579
law 14390
subst 14018 12575 13195 14389 14391
subst 12587 13565 13204 14016 14392
subst 12587 13204 13199 13564 14393
subst 13200 12579 13199 14394 14391
* 5 13178
* 1 14396
+ 14397 13844
+ 14252 14398
+ 64 14399
* 14400 4569
* 17 13207
* 5 14402
+ 14403 13847
+ 11140 14404
+ 7779 14405
* 14406 4383
= 14407 1
+ 13174 7770
+ 14409 13234
+ 13218 10550
+ 14411 13239
= 14412 1
+ 14411 1
= 14414 13299
spec 13623 7770 13624
spec 14415 13234 14416
subst 14413 13244 13199 13297 14417
* 64 4569
* 14399 4569
+ 14419 14420
* 7779 4383
* 14405 4383
+ 14422 14423
= 14424 1
+ 14409 14420
+ 14411 14423
= 14427 14414
= 14423 1
+ 13177 13186
+ 14430 13311
+ 13220 13206
+ 14432 13316
= 14433 1
+ 14432 1
= 14435 13365
* 112 13211
* 17 14437
+ 14438 5
+ 14439 1
+ 14438 8
= 14440 14441
all 14442
spec 23 13177 3899
spec 14443 13186 14444
spec 14436 13311 14445
subst 14434 13328 13234 13363 14446
* 14252 4569
* 14398 4569
+ 14448 14449
* 11140 4383
* 14404 4383
+ 14451 14452
= 14453 1
+ 14430 14449
+ 14432 14452
= 14456 14435
= 14452 1
+ 13181 13189
+ 14459 13385
+ 13223 13210
+ 14461 13390
= 14462 1
+ 14461 1
= 14464 13433
* 435 13417
* 112 14466
* 17 14467
+ 14468 5
+ 14469 1
+ 14468 8
= 14470 14471
all 14472
spec 23 13181 3899
spec 14473 13189 14474
spec 14465 13385 14475
subst 14463 13409 13311 13431 14476
* 14397 4569
* 13844 4569
+ 14478 14479
* 14403 4383
* 13847 4383
+ 14481 14482
= 14483 1
+ 14459 14479
+ 14461 14482
= 14486 14464
= 14482 1
* 13844 127
+ 13852 14489
* 13847 435
+ 13855 14491
= 14492 1
+ 13183 14489
+ 13226 14491
= 14495 13263
= 14491 1
* 1 14159
* 11166 435
* 5 14499
= 14500 59
= 14499 1
subst 14502 14153 13191 14158 14160
refl 14498
law 14504
subst 14501 14159 13191 14503 14505
spec 13883 127 13884
subst 14497 14498 13192 14506 14507
refl 14494
law 14509
subst 14496 14489 13192 14508 14510
+ 1 14491
= 14492 14512
refl 14490
law 14514
subst 14513 13852 13183 13886 14515
subst 14493 14494 13385 14511 14516
* 13847 128
+ 13855 13881
= 14518 14519
* 112 761
* 17 14521
* 14522 8
* 14522 5
* 14522 1
+ 14524 14525
= 14523 14526
all 14527
spec 74 13844 3899
spec 14528 112 14529
spec 14520 127 14530
subst 14488 14490 13385 14517 14531
refl 14485
law 14533
subst 14487 14479 13385 14532 14534
+ 1 14482
= 14483 14536
= 14481 1
* 14397 112
* 14397 127
+ 14539 14540
* 14403 127
* 14403 435
+ 14542 14543
= 14544 1
+ 13181 14540
+ 13223 14543
= 14547 13261
= 14543 1
* 14396 127
* 1 14550
* 14402 435
* 5 14552
= 14553 59
= 14552 1
* 13178 127
* 5 14556
* 13207 435
* 17 14558
= 14559 70
= 14558 1
* 435 13190
* 583 13211
= 14563 1
* 13184 583
* 13178 1
* 435 10540
= 14566 14567
spec 7857 435 7858
spec 14568 583 14569
* 3340 583
* 14067 590
= 14572 11144
refl 14571
law 14574
subst 14573 3340 13184 14276 14575
= 1 14572
* 14067 1
* 583 7510
= 14578 14579
spec 10589 127 10590
spec 14580 583 14581
subst 14577 14571 14562 14582 14575
subst 14564 14571 14565 14576 14583
subst 14564 14565 13187 14570 14584
* 435 13672
* 583 14083
= 14587 10540
refl 14586
law 14589
subst 14588 13672 13190 14086 14590
* 13207 1
* 583 10539
= 14592 14593
spec 10589 583 10590
spec 14594 127 14595
subst 14561 14586 14562 14591 14596
subst 14561 14562 13187 14585 14597
refl 14557
law 14599
subst 14560 14556 13187 14598 14600
* 14402 1
* 17 14592
= 14602 14603
spec 7800 13178 7801
spec 14604 127 14605
subst 14555 14557 13188 14601 14606
refl 14551
law 14608
subst 14554 14550 13188 14607 14609
* 14403 1
* 5 14602
= 14611 14612
spec 85 14396 7783
spec 14613 127 14614
subst 14549 14551 13189 14610 14615
refl 14546
law 14617
subst 14548 14540 13189 14616 14618
+ 1 14543
= 14544 14620
= 14542 1
* 14396 112
* 1 14623
* 14402 127
* 5 14625
= 14626 59
= 14625 1
* 13178 112
* 5 14629
* 13207 127
* 17 14631
= 14632 70
= 14631 1
* 435 10557
* 583 13869
= 14636 10540
refl 14635
law 14638
subst 14637 10557 12638 13872 14639
spec 14594 112 14595
subst 14634 14635 13656 14640 14641
subst 14634 13656 13179 13687 14642
refl 14630
law 14644
subst 14633 14629 13179 14643 14645
spec 14604 112 14605
subst 14628 14630 13180 14646 14647
refl 14624
law 14649
subst 14627 14623 13180 14648 14650
spec 14613 112 14614
subst 14622 14624 13181 14651 14652
refl 14541
law 14654
subst 14621 14539 13181 14653 14655
subst 14545 14546 14459 14619 14656
* 14403 128
+ 14542 14611
= 14658 14659
* 112 13417
* 17 14661
* 14662 8
* 14662 5
* 14662 1
+ 14664 14665
= 14663 14666
all 14667
spec 74 14397 3899
spec 14668 112 14669
spec 14660 127 14670
subst 14538 14541 14459 14657 14671
refl 14480
law 14673
subst 14537 14478 14459 14672 14674
subst 14484 14485 14460 14535 14675
* 14404 1
+ 14611 13881
= 14677 14678
+ 14662 5
* 14680 1
+ 14665 59
= 14681 14682
all 14683
spec 80 14397 3899
spec 14684 13844 14685
spec 14679 4569 14686
subst 14458 14480 14460 14676 14687
subst 14458 14460 13311 14477 14688
refl 14455
law 14690
subst 14457 14449 13311 14689 14691
+ 1 14452
= 14453 14693
= 14451 1
* 14252 112
+ 14696 14258
* 11140 127
+ 14698 14260
= 14699 1
+ 13177 14258
+ 13220 14260
= 14702 13254
refl 14701
law 14704
subst 14703 14258 13186 14290 14705
= 14699 14294
= 14698 1
* 1 13748
* 10568 127
* 5 14710
= 14711 59
= 14710 1
subst 14713 13742 13176 13747 13749
refl 14709
law 14715
subst 14712 13748 13176 14714 14716
spec 14287 112 14288
subst 14708 14709 13177 14717 14718
refl 14697
law 14720
subst 14707 14696 13177 14719 14721
subst 14700 14701 14430 14706 14722
* 11140 128
+ 14698 14285
= 14724 14725
* 17 12707
* 14727 8
* 14727 5
* 14727 1
+ 14729 14730
= 14728 14731
all 14732
spec 74 14252 3899
spec 14733 112 14734
spec 14726 127 14735
subst 14695 14697 14430 14723 14736
refl 14450
law 14738
subst 14694 14448 14430 14737 14739
subst 14454 14455 14431 14692 14740
* 14405 1
+ 14285 14677
= 14742 14743
+ 14727 5
* 14745 1
+ 14730 59
= 14746 14747
all 14748
spec 80 14252 3899
spec 14749 14398 14750
spec 14744 4569 14751
subst 14429 14450 14431 14741 14752
subst 14429 14431 13234 14447 14753
refl 14426
law 14755
subst 14428 14420 13234 14754 14756
+ 1 14423
= 14424 14758
= 14422 1
+ 13851 7778
+ 13854 10606
= 14762 1
+ 13174 7778
+ 13218 10606
= 14765 13247
refl 14764
law 14767
subst 14766 7778 7770 7785 14768
+ 1 10606
= 14762 14770
refl 14761
law 14772
subst 14771 13851 13174 13892 14773
subst 14763 14764 14409 14769 14774
* 7779 128
+ 13854 7780
= 14776 14777
* 10554 8
* 10554 5
+ 14780 10607
= 14779 14781
all 14782
spec 74 64 3899
spec 14783 112 14784
spec 14778 127 14785
subst 14760 14761 14409 14775 14786
refl 14421
law 14788
subst 14759 14419 14409 14787 14789
subst 14425 14426 14410 14757 14790
* 14406 1
+ 7780 14742
= 14792 14793
spec 13904 14399 13905
spec 14794 4569 14795
subst 14408 14421 14410 14791 14796
subst 14408 14410 13199 14418 14797
* 14400 892
* 14406 1686
= 14800 14792
refl 14799
law 14802
subst 14801 892 4569 5311 14803
* 1 1686
= 12571 14805
= 12570 1
* 13911 14308
* 13913 13911
= 14809 1
+ 14253 14398
+ 14255 1
+ 11140 1
+ 7779 14813
= 14812 14814
+ 13900 1
+ 10554 8
= 14816 14817
all 14818
spec 23 64 3899
spec 14819 14252 14820
spec 14815 14398 14821
* 11164 14308
+ 14309 14823
* 11166 13911
+ 14310 14825
= 14826 1
+ 14253 14823
+ 14255 14825
= 14829 14812
= 14825 1
+ 13844 14397
+ 13847 1
+ 1 13847
= 14833 14834
spec 15 13844 3899
spec 14835 14397 14836
* 11164 7787
+ 13710 14838
* 11166 11164
+ 13917 14840
= 14841 1
+ 13844 14838
+ 13847 14840
= 14844 14833
= 14840 1
* 5 14107
* 5 13207
* 17 14848
= 14849 1
* 64 13178
spec 7782 13178 7784
* 59 13178
* 69 13207
* 1 13207
= 14854 14855
refl 14853
law 14857
subst 14856 59 64 7792 14858
= 1 14854
spec 84 13178 7802
subst 14860 14853 14847 14861 14858
subst 14850 14853 14851 14859 14862
subst 14850 14851 14397 14852 14863
* 583 7787
* 5 14865
* 590 11164
* 17 14867
= 14868 70
= 14867 1
* 1 14067
* 5 14069
= 14872 59
refl 14871
law 14874
subst 14873 14067 13178 14072 14875
* 10560 435
spec 14124 435 14125
* 10540 435
* 10585 583
= 14880 10560
refl 14879
law 14882
subst 14881 10540 10560 13943 14883
= 1 14880
spec 10588 435 14135
subst 14885 14879 14865 14886 14883
subst 14870 14879 14877 14884 14887
subst 14870 14877 14871 14878 14888
subst 14870 14871 14107 14876 14889
refl 14866
law 14891
subst 14869 14865 14107 14890 14892
spec 11169 7787 11170
subst 14846 14866 14847 14893 14894
subst 14846 14847 14397 14864 14895
refl 14843
law 14897
subst 14845 14838 14397 14896 14898
+ 1 14840
= 14841 14900
refl 14839
law 14902
subst 14901 13710 13844 13949 14903
subst 14842 14843 14832 14899 14904
* 11166 8
+ 13917 11167
= 14906 14907
* 14521 8
* 14521 5
* 14521 1
+ 14910 14911
= 14909 14912
all 14913
spec 74 11164 3899
spec 14914 1 14915
spec 14908 7787 14916
subst 14831 14839 14832 14905 14917
subst 14831 14832 14398 14837 14918
refl 14828
law 14920
subst 14830 14823 14398 14919 14921
+ 1 14825
= 14826 14923
refl 14824
law 14925
subst 14924 14309 14253 14348 14926
subst 14827 14828 14811 14922 14927
spec 13961 14308 13967
subst 14810 14824 14811 14928 14929
subst 14810 14811 14400 14822 14930
* 13911 11473
* 13913 973
= 14933 13959
refl 14932
law 14935
subst 14934 11473 14308 14373 14936
* 1 973
= 12570 14938
refl 11474
law 14940
subst 14939 973 13911 13997 14941
subst 14807 14932 14808 14937 14942
subst 14807 14808 14400 14931 14943
refl 11475
law 14945
subst 14806 11474 14400 14944 14946
subst 12572 14799 14401 14804 14947
subst 12572 14401 13199 14798 14948
subst 12572 13199 12579 14395 14949
subst 12572 12579 11476 13172 14950
mp 11477 12569 14951
mp 11472 3899 14952
intro 14953
gen 14954
mp 6995 6996 14955
intro 14956
dne 14957
mp 11441 3899 14958
intro 14959
gen 14960
mp 6995 6996 14961
intro 14962
dne 14963
mp 11409 3899 14964
intro 14965
gen 14966
mp 6995 6996 14967
intro 14968
dne 14969
intro 14970
intro 14971
intro 14972
gen 14973
gen 14974
gen 14975
gen 14976
gen 14977
mp 1724 11384 14978
intro 14979
mp 1211 3899 3899
intro 14981
intro 14982
mp 1213 3899 14983
intro 14984
dne 14985
spec 1106 112 3899
mp 1034 14987 3899
intro 14988
mp 1108 14986 14989
= 7786 112
= 10548 127
* 3172 590
= 14993 435
* 3340 761
= 14995 583
* 14067 794
= 14997 1
= 3365 1122
imp 14999 89
all 15000
imp 15001 89
+ 1127 794
= 17 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15002 15008
imp 15009 89
imp 15010 89
imp 1118 15011
imp 15012 89
imp 15013 89
imp 247 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
= 7103 2201
imp 15023 89
all 15024
imp 15025 89
+ 2206 894
= 17 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
imp 15034 89
imp 2198 15035
imp 15036 89
imp 15037 89
imp 247 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
= 736 2201
imp 15047 89
all 15048
imp 15049 89
+ 2206 112
= 17 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 15050 15056
imp 15057 89
imp 15058 89
imp 2198 15059
imp 15060 89
imp 15061 89
imp 247 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
= 590 1
imp 15070 15071
imp 15046 15072
= 736 2930
imp 15074 89
all 15075
imp 15076 89
+ 2935 112
= 17 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 15077 15083
imp 15084 89
imp 15085 89
imp 2927 15086
imp 15087 89
imp 15088 89
imp 247 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 104
imp 2955 15098
all 15099
spec 1441 894 3899
spec 15100 583 15101
spec 15073 17 15102
mp 15022 15103 3899
mp 1147 15104 3899
subst 4440 583 17 15105 4446
* 7787 794
= 15107 112
= 1 583
= 2178 1159
imp 15110 89
all 15111
imp 15112 89
+ 1164 761
= 17 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15113 15119
imp 15120 89
imp 15121 89
imp 1155 15122
imp 15123 89
imp 15124 89
imp 247 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
= 736 1122
imp 15134 89
all 15135
imp 15136 89
+ 1127 112
= 17 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15137 15143
imp 15144 89
imp 15145 89
imp 1118 15146
imp 15147 89
imp 15148 89
imp 247 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
= 583 1
imp 15157 15158
imp 15022 15159
imp 15070 104
imp 3573 15161
all 15162
spec 1441 794 3899
spec 15163 435 15164
spec 15160 5 15165
mp 15133 15166 3899
mp 1184 15167 3899
refl 435
law 15169
subst 15109 435 5 15168 15170
* 70 794
= 15172 112
= 1 435
= 1097 1513
imp 15175 89
all 15176
imp 15177 89
+ 1518 590
= 17 15179
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 15178 15184
imp 15185 89
imp 15186 89
imp 1510 15187
imp 15188 89
imp 15189 89
imp 247 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
= 2178 1478
imp 15199 89
all 15200
imp 15201 89
+ 1483 761
= 17 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15202 15208
imp 15209 89
imp 15210 89
imp 1475 15211
imp 15212 89
imp 15213 89
imp 247 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 7275 6102
imp 15222 15223
= 736 1159
imp 15225 89
all 15226
imp 15227 89
+ 1164 112
= 17 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 15228 15234
imp 15235 89
imp 15236 89
imp 1155 15237
imp 15238 89
imp 15239 89
imp 247 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 104
imp 1184 15249
all 15250
spec 1441 590 3899
spec 15251 127 15252
spec 15224 1 15253
mp 15198 15254 3899
+ 794 590
= 1109 15256
+ 1 761
= 5667 15258
= 127 761
imp 15259 15260
= 4343 13
= 435 5
imp 15262 15263
all 15264
spec 46 112 3899
spec 15265 590 15266
spec 15261 794 15267
= 5895 1
+ 894 761
= 1 15270
refl 15256
law 15272
subst 15271 15256 894 3899 15273
subst 15269 894 15256 15274 3899
mp 15257 15268 15275
subst 4382 112 590 15276 3899
mp 6155 15255 15277
refl 127
law 15279
subst 15174 127 1 15278 15280
subst 15173 1 127 15281 3899
subst 15108 5 435 15171 15282
subst 14998 17 583 15106 15283
intro 15284
mp 1186 3899 3899
intro 15286
intro 15287
mp 1188 3899 15288
intro 15289
dne 15290
mp 1186 15285 15291
intro 15292
mp 999 3899 3899
intro 15294
intro 15295
mp 1188 3899 15296
intro 15297
dne 15298
mp 999 15293 15299
intro 15300
mp 1189 3899 3899
intro 15302
intro 15303
mp 1191 3899 15304
intro 15305
dne 15306
mp 1189 15301 15307
intro 15308
mp 1184 3899 3899
intro 15310
intro 15311
mp 1191 3899 15312
intro 15313
dne 15314
mp 1184 15309 15315
intro 15316
mp 1192 3899 3899
intro 15318
intro 15319
mp 1194 3899 15320
intro 15321
dne 15322
mp 1192 15317 15323
intro 15324
mp 1147 3899 3899
intro 15326
intro 15327
mp 1194 3899 15328
intro 15329
dne 15330
mp 1147 15325 15331
intro 15332
mp 1195 3899 3899
intro 15334
intro 15335
mp 1197 3899 15336
intro 15337
dne 15338
mp 1195 15333 15339
intro 15340
mp 1110 3899 3899
intro 15342
intro 15343
mp 1197 3899 15344
intro 15345
dne 15346
mp 1110 15341 15347
intro 15348
mp 1198 15349 3899
mp 14996 3899 15350
intro 15351
gen 15352
mp 1200 3899 15353
intro 15354
dne 15355
mp 14994 3899 15356
intro 15357
gen 15358
mp 1203 3899 15359
intro 15360
dne 15361
mp 14992 3899 15362
intro 15363
gen 15364
mp 1206 3899 15365
intro 15366
dne 15367
mp 14991 3899 15368
intro 15369
gen 15370
mp 1209 14990 15371
intro 15372
dne 15373
intro 15374
intro 15375
intro 15376
intro 15377
intro 15378
gen 15379
gen 15380
gen 15381
gen 15382
gen 15383
gen 15384
gen 15385
mp 1454 14980 15386
intro 15387
= 633 11293
imp 15389 89
all 15390
imp 15391 89
+ 11298 127
= 17 15393
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 15392 15398
imp 15399 89
imp 15400 89
imp 11291 15401
imp 15402 89
imp 15403 89
imp 247 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 11318 104
imp 15412 15413
all 15414
all 15415
imp 1441 15416
all 15417
imp 1341 104
imp 1282 15419
all 15420
all 15421
ind 1441
spec 1343 5 3899
mp 1282 15424 3899
subst 6129 51 1 11279 15425
intro 15426
intro 15427
gen 15428
gen 15429
mp 15422 15423 15430
= 17 374
imp 15432 89
imp 999 15433
imp 15434 89
imp 15435 89
all 15436
= 169 903
imp 15438 89
all 15439
imp 15440 89
imp 15441 286
all 15442
all 15443
* 8490 5
s 15445
= 736 15446
imp 15447 89
all 15448
imp 15449 89
* 1 15446
+ 15451 112
= 17 15452
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
imp 15450 15457
imp 15458 89
imp 15459 89
imp 15444 15460
imp 15461 89
imp 15462 89
imp 247 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
= 5 642
imp 15472 89
imp 10509 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15471 15478
spec 1412 17 3899
spec 15479 5 15480
mp 15412 15481 3899
= 17 642
imp 15483 89
imp 10509 15484
imp 15485 89
imp 15486 89
all 15487
= 633 15446
imp 15489 89
all 15490
imp 15491 89
+ 15451 127
= 17 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15492 15498
imp 15499 89
imp 15500 89
imp 15444 15501
imp 15502 89
imp 15503 89
imp 247 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
= 169 1043
imp 15513 89
all 15514
imp 15515 89
imp 15516 286
all 15517
all 15518
* 8847 5
s 15520
= 736 15521
imp 15522 89
all 15523
imp 15524 89
* 1 15521
+ 15526 112
= 17 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15525 15532
imp 15533 89
imp 15534 89
imp 15519 15535
imp 15536 89
imp 15537 89
imp 247 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
= 5 11473
imp 15547 89
imp 2311 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15546 15553
spec 1412 112 3899
spec 15554 5 15555
mp 15512 15556 3899
= 12589 1
mp 15483 3899 3899
intro 15559
intro 15560
mp 15485 3899 15561
intro 15562
dne 15563
subst 9217 17 642 15564 9219
= 12589 11473
imp 2311 6129
imp 930 15567
imp 6128 104
imp 1820 15569
all 15570
spec 15571 5 3899
spec 15568 1 15572
= 112 639
imp 15574 89
imp 965 15575
intro 5816
intro 15577
mp 15576 3899 15578
intro 15579
dne 15580
mp 965 15573 15581
mp 10509 3899 3899
intro 15583
intro 15584
mp 15485 3899 15585
intro 15586
dne 15587
mp 10509 15582 15588
refl 639
law 15590
subst 15566 5 1 15589 15591
subst 15558 642 17 15565 15592
mp 15574 3899 3899
intro 15594
intro 15595
mp 15576 3899 15596
intro 15597
dne 15598
subst 10547 639 17 15593 15599
mp 9194 3899 15600
intro 15601
gen 15602
mp 15488 15557 15603
intro 15604
dne 15605
mp 37 3899 15606
intro 15607
gen 15608
mp 15437 15482 15609
intro 15610
dne 15611
intro 15612
intro 15613
gen 15614
gen 15615
intro 15616
gen 15617
mp 15418 15431 15618
mp 1442 15388 15619
intro 15620
imp 15437 89
= 112 642
imp 15623 89
imp 10509 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
s 12589
= 7 15630
imp 15631 89
all 15632
imp 15633 89
* 1 15630
+ 15635 5
= 112 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15634 15641
imp 15642 89
imp 15643 89
all 15644
= 435 259
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 257 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
all 15655
spec 406 5 3899
spec 15656 1 15657
spec 404 112 15658
= 127 11473
imp 15660 89
imp 2311 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
spec 15664 1 3899
= 127 240
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 238 15672
imp 15673 89
= 583 259
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 257 15679
imp 15680 89
= 583 278
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 276 15686
imp 15687 89
imp 15681 15688
imp 969 15689
all 15690
all 15691
= 169 974
imp 15693 89
all 15694
imp 15695 89
+ 979 17
= 127 15697
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 15696 15702
imp 15703 89
imp 15704 89
imp 15692 15705
imp 15706 89
imp 15707 89
imp 15674 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
spec 10507 17 3899
s 12614
= 232 15715
imp 15716 89
all 15717
imp 15718 89
* 1 15715
+ 15720 51
= 112 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15719 15726
imp 15727 89
* 270 127
s 15729
= 269 15730
imp 15731 89
all 15732
imp 15733 89
* 1 15730
+ 15735 267
= 435 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15734 15741
imp 15742 89
imp 818 15743
imp 1372 15744
all 15745
all 15746
imp 15747 15644
imp 15748 89
imp 15749 89
imp 15728 15750
imp 15751 89
spec 15711 5 3899
mp 15728 3899 3899
= 7 455
imp 15755 89
all 15756
imp 15757 89
* 1 455
+ 15759 5
= 583 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 15758 15765
imp 15766 89
+ 4357 1
* 8068 435
s 15769
= 15768 15770
imp 15771 89
all 15772
imp 15773 89
* 1 15770
+ 15775 4356
= 583 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15774 15781
imp 15782 89
imp 15767 15783
imp 8989 15784
* 270 583
s 15786
= 269 15787
imp 15788 89
all 15789
imp 15790 89
* 1 15787
+ 15792 267
= 590 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 15791 15798
imp 15799 89
imp 599 15800
imp 15516 15801
all 15802
spec 15803 5 3899
spec 15785 1 15804
= 2184 938
imp 15806 89
all 15807
imp 15808 89
= 736 5
imp 15810 89
all 15811
imp 15812 89
imp 4417 15813
imp 5534 15814
imp 108 9202
imp 8307 15816
all 15817
spec 125 6 3899
spec 15818 583 15819
spec 15815 844 15820
mp 1372 15821 3899
spec 102 583 3899
mp 15809 15822 15823
mp 11288 15805 15824
mp 818 15825 3899
intro 15826
intro 15827
gen 15828
gen 15829
mp 15747 3899 15830
mp 15643 15831 3899
intro 15832
mp 15749 15754 15833
intro 15834
mp 15752 15753 15835
intro 15836
mp 15713 15714 15837
intro 15838
mp 10509 3899 15839
+ 1377 1
* 1643 17
s 15842
= 15841 15843
imp 15844 89
all 15845
imp 15846 89
* 1 15843
+ 15848 1376
= 112 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
= 633 15843
imp 15857 89
all 15858
imp 15859 89
+ 15848 127
= 112 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15860 15866
imp 15867 89
* 8490 112
s 15869
= 902 15870
imp 15871 89
all 15872
imp 15873 89
* 1 15870
+ 15875 435
= 127 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15874 15881
imp 15882 89
= 7 15870
imp 15884 89
all 15885
imp 15886 89
+ 15875 5
= 127 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 15887 15893
imp 15894 89
imp 15895 10547
imp 15883 15896
* 8847 127
s 15898
= 169 15899
imp 15900 89
all 15901
imp 15902 89
* 1 15899
+ 15904 17
= 435 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15903 15910
imp 15911 89
= 7 15899
imp 15913 89
all 15914
imp 15915 89
+ 15904 5
= 435 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15916 15922
imp 15923 89
imp 15924 104
imp 15912 15925
all 15926
= 169 455
imp 15928 89
all 15929
imp 15930 89
+ 15759 17
= 583 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15931 15937
imp 15938 89
imp 15767 104
imp 15939 15940
all 15941
all 15942
= 590 533
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 531 15948
imp 15949 89
= 590 688
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 687 15955
imp 15956 89
imp 15957 104
imp 15950 15958
all 15959
all 15960
all 15961
spec 701 17 3899
spec 15962 5 15963
spec 15943 632 15964
spec 15927 112 15965
spec 15897 642 15966
mp 15868 15967 3899
= 902 634
imp 15969 89
all 15970
imp 15971 89
= 2867 844
imp 15973 89
all 15974
imp 15975 89
s 12592
= 7 15977
imp 15978 89
all 15979
imp 15980 89
* 1 15977
+ 15982 5
= 127 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15981 15988
imp 15989 89
+ 974 1
= 15991 15870
imp 15992 89
all 15993
imp 15994 89
+ 15875 973
= 127 15996
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15995 16001
imp 16002 89
imp 15990 16003
imp 15976 16004
imp 11288 15744
all 16006
spec 16007 127 3899
spec 16005 1 16008
spec 92 632 3899
mp 15972 16009 16010
mp 15643 16011 3899
mp 15856 15968 16012
mp 15623 15840 16013
intro 16014
mp 15626 15667 16015
intro 16016
mp 15666 3899 16017
intro 16018
gen 16019
mp 15645 15659 16020
intro 16021
dne 16022
intro 16023
mp 1356 3899 3899
intro 16025
intro 16026
mp 1358 3899 16027
intro 16028
dne 16029
mp 1356 16024 16030
intro 16031
mp 851 3899 3899
intro 16033
intro 16034
mp 1358 3899 16035
intro 16036
dne 16037
mp 851 16032 16038
intro 16039
mp 1359 3899 3899
intro 16041
intro 16042
mp 1361 3899 16043
intro 16044
dne 16045
mp 1359 16040 16046
intro 16047
mp 247 3899 3899
intro 16049
intro 16050
mp 1361 3899 16051
intro 16052
dne 16053
mp 247 16048 16054
intro 16055
mp 1362 16056 3899
mp 15629 3899 16057
intro 16058
gen 16059
mp 1364 3899 16060
intro 16061
dne 16062
mp 15622 3899 16063
intro 16064
gen 16065
mp 1367 3899 16066
intro 16067
dne 16068
intro 16069
gen 16070
gen 16071
mp 1413 15621 16072
intro 16073
= 5 51
= 17 51
= 633 15715
imp 16077 89
all 16078
imp 16079 89
+ 15720 127
= 112 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16080 16086
imp 16087 89
= 7 15715
imp 16089 89
all 16090
imp 16091 89
+ 15720 5
= 112 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16092 16098
imp 16099 89
imp 16100 6395
imp 16088 16101
s 12617
= 169 16103
imp 16104 89
all 16105
imp 16106 89
* 1 16103
+ 16108 17
= 127 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16107 16114
imp 16115 89
= 7 16103
imp 16117 89
all 16118
imp 16119 89
+ 16108 5
= 127 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 104
imp 16116 16129
all 16130
= 583 533
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 531 16136
imp 16137 89
= 583 688
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 687 16143
imp 16144 89
imp 16145 104
imp 16138 16146
all 16147
all 16148
all 16149
spec 701 5 3899
spec 16150 1 16151
spec 699 0 16152
spec 16131 17 16153
spec 16102 51 16154
mp 1329 16155 3899
mp 247 16156 3899
intro 16157
mp 1329 3899 3899
intro 16159
intro 16160
mp 1331 3899 16161
intro 16162
dne 16163
mp 1329 16158 16164
intro 16165
mp 289 3899 3899
intro 16167
intro 16168
mp 1331 3899 16169
intro 16170
dne 16171
mp 289 16166 16172
intro 16173
mp 1332 3899 3899
intro 16175
intro 16176
mp 1334 3899 16177
intro 16178
dne 16179
mp 1332 16174 16180
intro 16181
mp 1334 3899 16051
intro 16183
dne 16184
mp 247 16182 16185
intro 16186
mp 1335 16187 3899
mp 16076 3899 16188
intro 16189
gen 16190
mp 1337 3899 16191
intro 16192
dne 16193
mp 16075 3899 16194
intro 16195
gen 16196
mp 1340 3899 16197
intro 16198
dne 16199
intro 16200
gen 16201
mp 1344 16074 16202
intro 16203
imp 204 89
spec 630 1 3899
spec 629 5 16206
mp 16205 16207 3899
mp 186 3899 16208
intro 16209
dne 16210
intro 16211
gen 16212
gen 16213
mp 1317 16204 16214
intro 16215
imp 251 1231
= 2 17
imp 16218 89
all 16219
imp 16220 89
= 1233 435
imp 930 1291
imp 16223 89
imp 16224 89
imp 16222 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16221 16239
imp 16240 89
imp 16217 16241
imp 16242 89
* 55 51
= 16244 1
+ 0 5
= 16246 5
+ 0 17
= 16248 17
= 16244 5
= 736 0
imp 16251 89
all 16252
imp 16253 89
imp 16254 1231
= 2 112
imp 16256 89
all 16257
imp 16258 89
= 1233 583
imp 1070 1291
imp 16261 89
imp 16262 89
imp 16260 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16259 16277
imp 16278 89
imp 16255 16279
imp 16280 89
imp 16250 16281
imp 1402 16282
imp 301 16283
imp 1437 16284
imp 16249 16285
= 1233 112
= 633 0
imp 16288 89
all 16289
imp 16290 89
imp 16291 1231
= 2 127
imp 16293 89
all 16294
imp 16295 89
= 1233 590
imp 1796 1291
imp 16298 89
imp 16299 89
imp 16297 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16296 16314
imp 16315 89
imp 16292 16316
imp 16317 89
imp 1284 16318
imp 999 16319
imp 1282 16320
imp 2177 16321
imp 16287 16322
all 16323
+ 0 127
= 16325 127
= 902 0
imp 16327 89
all 16328
imp 16329 89
imp 16330 1231
= 2 435
imp 16332 89
all 16333
imp 16334 89
= 1233 761
imp 1503 1291
imp 16337 89
imp 16338 89
imp 16336 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16335 16353
imp 16354 89
imp 16331 16355
imp 16356 89
imp 1284 16357
imp 10509 16358
imp 1282 16359
imp 1258 16360
imp 16326 16361
all 16362
all 16363
= 2867 0
imp 16365 89
all 16366
imp 16367 89
imp 16368 1231
= 2 583
imp 16370 89
all 16371
imp 16372 89
= 1233 794
imp 8464 1291
imp 16375 89
imp 16376 89
imp 16374 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16373 16391
imp 16392 89
imp 16369 16393
imp 16394 89
imp 1284 16395
imp 999 16396
imp 1282 16397
imp 930 16398
imp 16222 16399
all 16400
all 16401
all 16402
= 1097 0
imp 16404 89
all 16405
imp 16406 89
imp 16407 1102
= 2 590
imp 16409 89
all 16410
imp 16411 89
= 1233 894
imp 1282 1190
imp 16414 89
imp 16415 89
imp 1147 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16412 16433
imp 16434 89
imp 16408 16435
imp 16436 89
imp 1096 16437
imp 999 16438
imp 1282 16439
imp 1070 16440
imp 16260 16441
all 16442
all 16443
all 16444
all 16445
spec 10428 0 10429
spec 16446 51 16447
spec 16403 5 16448
spec 16364 1 16449
spec 16324 51 16450
spec 16286 1 16451
spec 3 5 3899
mp 16247 16452 16453
mp 843 16454 3899
mp 301 16455 3899
mp 843 16456 3899
* 233 51
= 16458 1
= 16458 52
refl 16244
law 16461
subst 16460 55 1 14362 16462
subst 16459 52 1 10445 16463
mp 16245 16457 16464
mp 16243 3899 16465
intro 16466
gen 16467
mp 887 10190 16468
intro 16469
dne 16470
gen 16471
mp 1313 16216 16472
intro 16473
spec 181 583 3899
= 2178 5
imp 16476 89
all 16477
imp 16478 89
imp 2527 16479
imp 2182 16480
= 3365 5
imp 16482 89
all 16483
imp 16484 89
imp 108 16485
imp 7003 16486
all 16487
spec 125 844 3899
spec 16488 435 16489
spec 16481 583 16490
mp 1101 16491 3899
mp 1108 16492 14989
mp 10348 16475 16493
intro 16494
dne 16495
intro 16496
mp 1103 3899 16497
+ 761 583
= 16499 794
imp 6128 6173
imp 16501 89
imp 16502 89
imp 2619 16503
imp 16504 89
imp 16505 89
imp 8464 16506
imp 16507 89
imp 16508 89
imp 16500 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
spec 1208 112 3899
+ 590 435
= 16522 761
= 1097 1478
imp 16524 89
all 16525
imp 16526 89
+ 1483 590
= 17 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 16535 89
imp 1475 16536
imp 16537 89
imp 16538 89
imp 247 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 12871 89
imp 2311 16548
imp 16549 89
imp 16550 89
imp 1538 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 89
imp 16523 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
spec 16518 17 3899
= 8728 590
= 2867 1513
imp 16568 89
all 16569
imp 16570 89
+ 1518 583
= 17 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
imp 16571 16577
imp 16578 89
imp 16579 89
imp 1510 16580
imp 16581 89
imp 16582 89
imp 247 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 12863 89
imp 10509 16592
imp 16593 89
imp 16594 89
imp 1070 16595
imp 16596 89
imp 16597 89
imp 16591 16598
imp 16599 89
imp 16600 89
imp 16567 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
spec 16563 5 3899
spec 16604 1 3899
mp 1034 3899 3899
mp 1070 3899 3899
mp 1096 15294 3899
intro 16611
mp 1617 6312 16612
intro 16613
mp 1734 16610 16614
intro 16615
mp 1737 16609 16616
intro 16617
mp 1740 16608 16618
intro 16619
mp 16606 16607 16620
intro 16621
mp 16565 16566 16622
intro 16623
mp 16520 16521 16624
intro 16625
intro 16626
mp 1211 16498 16627
intro 16628
intro 16629
intro 16630
intro 16631
intro 16632
intro 16633
gen 16634
gen 16635
gen 16636
gen 16637
gen 16638
gen 16639
gen 16640
mp 1226 16474 16641
intro 16642
mp 891 3899 6980
spec 181 5 3899
imp 108 15813
imp 1731 16646
spec 15818 1 15819
spec 16647 5 16648
mp 186 16649 3899
mp 204 16650 3899
mp 10194 16645 16651
intro 16652
dne 16653
intro 16654
mp 1026 16644 16655
intro 16656
intro 16657
gen 16658
gen 16659
mp 1032 16643 16660
intro 16661
imp 1368 89
all 16663
imp 16664 89
imp 888 16665
all 16666
imp 1341 89
all 16668
imp 16669 89
ind 888
spec 16668 51 3899
mp 301 16672 3899
intro 16673
mp 16670 16671 16674
imp 11318 89
all 16676
imp 16677 89
spec 16676 58 3899
* 634 112
s 16680
+ 16681 1
= 16682 11293
imp 16683 89
all 16684
imp 16685 89
+ 11298 16680
= 17 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16686 16692
imp 16693 89
imp 16694 89
imp 11291 16695
imp 16696 89
imp 16697 89
imp 247 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 1402 16706
spec 884 5 3899
spec 16707 1 16708
mp 843 16709 3899
mp 882 16679 16710
intro 16711
mp 16678 3899 16712
intro 16713
gen 16714
mp 887 3899 16715
intro 16716
dne 16717
intro 16718
gen 16719
mp 16667 16675 16720
mp 889 16662 16721
intro 16722
* 634 127
s 16724
+ 16725 1
= 16726 11293
imp 16727 89
all 16728
imp 16729 89
+ 11298 16724
= 17 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16730 16736
imp 16737 89
imp 16738 89
imp 11291 16739
imp 16740 89
imp 16741 89
imp 247 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
* 844 435
s 16751
+ 16752 1
= 16753 15446
imp 16754 89
all 16755
imp 16756 89
+ 15451 16751
= 17 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16757 16763
imp 16764 89
imp 16765 89
imp 15444 16766
imp 16767 89
imp 16768 89
imp 247 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
= 7 452
imp 16778 89
all 16779
imp 16780 89
* 1 452
+ 16782 5
= 583 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16781 16788
imp 16789 89
imp 16790 266
imp 15441 16791
all 16792
all 16793
imp 16794 89
imp 16765 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 599 266
imp 15516 16803
all 16804
all 16805
imp 16806 89
imp 15534 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
* 369 17
= 794 763
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 760 16821
imp 16822 89
imp 16823 266
imp 754 16824
all 16825
all 16826
imp 16827 89
imp 750 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
all 16836
all 16837
spec 786 5 3899
spec 16838 1 16839
spec 784 369 16840
spec 16815 16816 16841
* 938 583
s 16843
+ 16844 1
= 16845 15521
imp 16846 89
all 16847
imp 16848 89
+ 15526 16843
= 17 16850
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 16849 16855
imp 16856 89
imp 16857 89
imp 15519 16858
imp 16859 89
imp 16860 89
imp 247 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
* 903 590
s 16870
+ 16871 1
= 16872 9099
imp 16873 89
all 16874
imp 16875 89
+ 9104 16870
= 17 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16876 16882
imp 16883 89
imp 16884 89
imp 9097 16885
imp 16886 89
imp 16887 89
imp 247 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
= 112 240
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
imp 238 16901
imp 16902 89
= 435 278
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 276 16908
imp 16909 89
imp 15652 16910
imp 15516 16911
all 16912
all 16913
= 112 16850
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 16849 16919
imp 16920 89
imp 16921 89
imp 16914 16922
imp 16923 89
imp 16924 89
imp 16903 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
spec 16894 5 3899
spec 16928 1 3899
= 232 16103
imp 16933 89
all 16934
imp 16935 89
+ 16108 51
= 127 16937
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 16936 16942
imp 16943 89
= 302 844
imp 16945 89
all 16946
imp 16947 89
= 302 938
imp 16949 89
all 16950
imp 16951 89
* 51 127
s 16953
= 7 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 5
= 435 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
imp 16967 16100
imp 16952 16968
spec 16793 0 3899
spec 16969 51 16970
spec 306 435 3899
mp 16948 16971 16972
mp 16944 16973 3899
mp 247 3899 16974
= 5 590
imp 16976 89
* 270 435
s 16978
= 269 16979
imp 16980 89
all 16981
imp 16982 89
* 1 16979
+ 16984 267
= 583 16985
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 16983 16990
imp 16991 89
= 9080 903
imp 16993 89
all 16994
imp 16995 89
= 8069 1043
imp 16997 89
all 16998
imp 16999 89
* 8068 583
s 17001
= 7 17002
imp 17003 89
all 17004
imp 17005 89
* 1 17002
+ 17007 5
= 590 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17006 17013
imp 17014 89
* 8068 127
s 17016
= 7 17017
imp 17018 89
all 17019
imp 17020 89
* 1 17017
+ 17022 5
= 435 17023
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
imp 17021 17028
imp 17029 89
imp 17015 17030
imp 17000 17031
imp 770 16790
imp 9094 17033
all 17034
spec 17035 6 3899
spec 17032 58 17036
= 8069 6
imp 17038 89
all 17039
imp 17040 89
imp 15813 17041
spec 175 6 3899
spec 17042 590 17043
mp 969 17044 3899
mp 16996 17037 17045
= 736 794
imp 17047 89
all 17048
imp 17049 89
* 369 583
s 17051
= 7 17052
imp 17053 89
all 17054
imp 17055 89
* 1 17052
+ 17057 5
= 590 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17056 17063
imp 17064 89
= 15768 17002
imp 17066 89
all 17067
imp 17068 89
+ 17007 4356
= 590 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17069 17075
imp 17076 89
imp 17065 17077
imp 17050 17078
* 270 590
s 17080
= 269 17081
imp 17082 89
all 17083
imp 17084 89
* 1 17081
+ 17086 267
= 761 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17085 17092
imp 17093 89
imp 770 17094
imp 898 17095
all 17096
spec 17097 5 3899
spec 17079 1 17098
mp 969 17099 3899
all 17035
imp 1917 804
all 17102
all 17103
= 736 1043
imp 17105 89
all 17106
imp 17107 89
imp 695 17065
imp 17108 17109
imp 17104 17110
* 168 794
s 17112
= 7 17113
imp 17114 89
all 17115
imp 17116 89
* 1 17113
+ 17118 5
= 894 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17117 17124
imp 17125 89
imp 17126 770
imp 1583 17127
all 17128
all 17129
imp 16790 770
imp 9094 17131
imp 17130 17132
all 17133
* 168 894
s 17135
= 7 17136
imp 17137 89
all 17138
imp 17139 89
* 1 17136
+ 17141 5
= 1035 17142
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 17140 17147
imp 17148 89
imp 17149 803
imp 582 17150
all 17151
all 17152
imp 599 803
imp 811 17154
imp 17153 17155
all 17156
all 17157
* 168 1035
s 17159
= 7 17160
imp 17161 89
all 17162
imp 17163 89
* 1 17160
+ 17165 5
= 1156 17166
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 17164 17171
imp 17172 89
= 894 592
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 589 17178
imp 17179 89
imp 17173 17180
imp 582 17181
all 17182
all 17183
= 761 714
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
imp 712 17189
imp 17190 89
imp 17191 17126
imp 811 17192
imp 17184 17193
all 17194
all 17195
all 17196
* 168 1156
s 17198
= 7 17199
imp 17200 89
all 17201
imp 17202 89
* 1 17199
+ 17204 5
= 1119 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17203 17210
imp 17211 89
imp 17212 599
imp 582 17213
all 17214
all 17215
imp 818 17149
imp 811 17217
imp 17216 17218
all 17219
all 17220
all 17221
all 17222
= 1148 796
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 793 17228
imp 17229 89
imp 17230 599
imp 582 17231
all 17232
all 17233
= 1156 592
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 589 17239
imp 17240 89
imp 818 17241
imp 811 17242
imp 17234 17243
all 17244
all 17245
all 17246
all 17247
all 17248
spec 827 435 3899
spec 17249 127 17250
spec 17223 112 17251
spec 17197 17 17252
spec 17158 938 17253
spec 17134 5 17254
spec 17111 1 17255
mp 17101 17256 3899
mp 15441 17257 3899
mp 266 17258 3899
mp 16790 17100 17259
mp 16992 17046 17260
intro 17261
= 25 761
imp 17263 89
all 17264
imp 17265 89
imp 6129 89
imp 17267 15813
imp 121 17268
spec 210 5 3899
spec 17269 590 17270
= 736 6
imp 17272 89
all 17273
imp 17274 89
imp 17275 121
spec 338 5 3899
spec 17276 590 17277
mp 15441 17278 3899
mp 17266 17271 17279
mp 16977 17280 3899
mp 969 17262 17281
mp 285 3899 17282
intro 17283
* 6 17
s 17285
+ 17286 1
s 6
* 17288 127
s 17289
= 17287 17290
imp 17291 89
all 17292
imp 17293 89
* 1 17290
+ 17295 17285
= 435 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17294 17301
imp 17302 89
subst 6104 5 590 3899 6165
+ 1045 1
* 1921 127
s 17306
= 17305 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 1044
= 435 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
= 7 11479
imp 17321 89
all 17322
imp 17323 89
* 1 11479
+ 17325 5
= 127 17326
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 17324 17331
imp 17332 89
= 1097 11479
imp 17334 89
all 17335
imp 17336 89
+ 17325 590
= 127 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17337 17343
imp 17344 89
= 2178 11506
imp 17346 89
all 17347
imp 17348 89
* 1 11506
+ 17350 761
= 435 17351
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17349 17356
imp 17357 89
= 7 11506
imp 17359 89
all 17360
imp 17361 89
+ 17350 5
= 435 17363
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 17362 17368
imp 17369 89
imp 17370 15071
imp 17358 17371
= 169 11533
imp 17373 89
all 17374
imp 17375 89
* 1 11533
+ 17377 17
= 583 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 17376 17383
imp 17384 89
= 7 11533
imp 17386 89
all 17387
imp 17388 89
+ 17377 5
= 583 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17389 17395
imp 17396 89
imp 17397 104
imp 17385 17398
all 17399
= 169 17052
imp 17401 89
all 17402
imp 17403 89
+ 17057 17
= 590 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 17404 17410
imp 17411 89
imp 17065 104
imp 17412 17413
all 17414
all 17415
= 761 533
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 531 17421
imp 17422 89
= 761 688
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 687 17428
imp 17429 89
imp 17430 104
imp 17423 17431
all 17432
all 17433
all 17434
spec 701 112 3899
spec 17435 17 17436
spec 17416 590 17437
spec 17400 583 17438
spec 17372 1 17439
* 903 435
s 17441
= 1097 17442
imp 17443 89
all 17444
imp 17445 89
* 1 17442
+ 17447 590
= 583 17448
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
imp 17446 17453
imp 17454 89
= 2178 903
imp 17456 89
all 17457
imp 17458 89
= 3365 1043
imp 17460 89
all 17461
imp 17462 89
* 1043 583
s 17464
= 7 17465
imp 17466 89
all 17467
imp 17468 89
* 1 17465
+ 17470 5
= 590 17471
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
imp 17469 17476
imp 17477 89
imp 17478 17370
imp 17463 17479
spec 17035 590 3899
spec 17480 583 17481
spec 92 938 3899
mp 17459 17482 17483
mp 17455 17484 3899
mp 17345 17440 17485
= 169 496
imp 17487 89
all 17488
imp 17489 89
* 1 496
+ 17491 17
= 435 17492
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 17490 17497
imp 17498 89
subst 17499 5 590 3899 3899
mp 17333 17486 17500
subst 17320 583 1 17501 3899
subst 17303 590 5 17304 17502
mp 285 3899 17503
intro 17504
mp 16977 17284 17505
intro 17506
dne 17507
intro 17508
intro 17509
gen 17510
gen 17511
mp 15444 3899 17512
mp 16765 17513 3899
intro 17514
mp 16768 16975 17515
intro 17516
mp 16771 16932 17517
intro 17518
mp 16930 16931 17519
intro 17520
intro 17521
mp 16794 3899 3899
intro 17523
intro 17524
mp 16796 3899 17525
intro 17526
dne 17527
mp 16794 17522 17528
intro 17529
mp 16765 3899 3899
intro 17531
intro 17532
mp 16796 3899 17533
intro 17534
dne 17535
mp 16765 17530 17536
intro 17537
mp 16797 17538 3899
mp 16896 3899 17539
intro 17540
gen 17541
mp 16799 3899 17542
intro 17543
dne 17544
mp 16869 3899 17545
intro 17546
gen 17547
mp 16802 16842 17548
intro 17549
dne 17550
intro 17551
mp 750 3899 3899
intro 17553
intro 17554
mp 833 3899 17555
intro 17556
dne 17557
mp 750 17552 17558
intro 17559
mp 831 3899 3899
intro 17561
intro 17562
mp 833 3899 17563
intro 17564
dne 17565
mp 831 17560 17566
intro 17567
mp 834 3899 3899
intro 17569
intro 17570
mp 836 3899 17571
intro 17572
dne 17573
mp 834 17568 17574
intro 17575
mp 836 3899 16051
intro 17577
dne 17578
mp 247 17576 17579
intro 17580
mp 837 17581 3899
mp 16777 3899 17582
intro 17583
gen 17584
mp 839 3899 17585
intro 17586
dne 17587
mp 16750 3899 17588
intro 17589
gen 17590
mp 842 3899 17591
intro 17592
dne 17593
intro 17594
gen 17595
gen 17596
mp 885 16723 17597
intro 17598
* 369 590
s 17600
= 7 17601
imp 17602 89
all 17603
imp 17604 89
* 1 17601
+ 17606 5
= 761 17607
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 17605 17612
imp 17613 89
imp 17614 89
all 17615
imp 803 89
all 17617
imp 17618 89
= 894 259
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 257 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
all 17629
spec 406 583 3899
spec 17630 435 17631
spec 17619 5 17632
= 169 17601
imp 17634 89
all 17635
imp 17636 89
+ 17606 17
= 761 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17637 17643
imp 17644 89
* 632 761
s 17646
= 7 17647
imp 17648 89
all 17649
imp 17650 89
* 1 17647
+ 17652 5
= 794 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17651 17658
imp 17659 89
* 632 583
s 17661
= 169 17662
imp 17663 89
all 17664
imp 17665 89
* 1 17662
+ 17667 17
= 590 17668
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 17666 17673
imp 17674 89
= 7 17662
imp 17676 89
all 17677
imp 17678 89
+ 17667 5
= 590 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17679 17685
imp 17686 89
imp 17687 104
imp 17675 17688
* 634 590
s 17690
= 169 17691
imp 17692 89
all 17693
imp 17694 89
* 1 17691
+ 17696 17
= 761 17697
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
imp 17695 17702
imp 17703 89
= 7 17691
imp 17705 89
all 17706
imp 17707 89
+ 17696 5
= 761 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 17708 17714
imp 17715 89
imp 17716 104
imp 17704 17717
all 17718
* 369 761
s 17720
= 169 17721
imp 17722 89
all 17723
imp 17724 89
* 1 17721
+ 17726 17
= 794 17727
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 17725 17732
imp 17733 89
= 7 17721
imp 17735 89
all 17736
imp 17737 89
+ 17726 5
= 794 17739
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
imp 17738 17744
imp 17745 89
imp 17746 104
imp 17734 17747
all 17748
all 17749
= 894 533
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 531 17755
imp 17756 89
= 894 688
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 687 17762
imp 17763 89
imp 17764 104
imp 17757 17765
all 17766
all 17767
all 17768
spec 701 435 3899
spec 17769 127 17770
spec 17750 17 17771
spec 17719 1 17772
spec 17689 5 17773
imp 17660 17687
imp 1577 17775
imp 754 17127
all 17777
spec 17778 17 3899
spec 17776 1 17779
mp 1911 17780 3899
mp 17614 17781 3899
mp 15767 17774 17782
mp 15939 17783 3899
subst 17660 1 5 17784 3899
mp 17645 3899 17785
intro 17786
gen 17787
mp 17616 17633 17788
intro 17789
dne 17790
intro 17791
intro 17792
intro 17793
gen 17794
gen 17795
gen 17796
gen 17797
gen 17798
gen 17799
gen 17800
mp 828 17599 17801
intro 17802
imp 434 354
imp 315 17804
all 17805
+ 435 17
+ 17807 1
= 17808 5
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 17806 17813
imp 17814 89
imp 17815 89
imp 315 17816
imp 17817 89
imp 17818 89
all 17819
+ 1771 1
= 17821 5
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 357 17826
imp 17827 89
imp 17828 89
imp 315 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
spec 367 113 3899
spec 17834 5 17835
imp 803 266
imp 1372 17837
all 17838
all 17839
imp 17840 89
imp 1425 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 770 721
imp 754 17850
all 17851
all 17852
imp 17853 89
all 17854
imp 6729 354
imp 315 17856
all 17857
imp 803 721
imp 1372 17859
all 17860
all 17861
imp 17862 89
all 17863
imp 17864 89
imp 2679 17865
imp 17858 17866
imp 315 17867
imp 17126 721
imp 582 17869
all 17870
all 17871
imp 17872 89
all 17873
imp 17874 89
imp 2527 17875
imp 357 17876
imp 315 17877
all 17878
= 1035 592
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
imp 589 17884
imp 17885 89
imp 17886 721
imp 582 17887
all 17888
all 17889
imp 17890 89
all 17891
imp 17892 89
imp 4417 17893
imp 357 17894
imp 315 17895
all 17896
all 17897
spec 734 127 3899
spec 17898 112 17899
spec 17879 17 17900
spec 17868 1 17901
mp 315 17902 3899
mp 17806 17903 3899
= 2139 17807
imp 17905 89
all 17906
imp 17907 89
= 1104 1771
imp 17909 89
all 17910
imp 17911 89
imp 17825 2679
imp 17912 17913
= 2184 17
imp 17915 89
all 17916
imp 17917 89
imp 108 2527
imp 17918 17919
all 17920
spec 125 127 3899
spec 17921 12749 17922
spec 17914 1 17923
= 12749 12749
spec 17906 5 3899
refl 12749
law 17927
mp 17925 17926 17928
intro 17929
mp 17908 17924 17930
mp 17812 17931 3899
mp 2593 17904 17932
imp 17126 266
imp 969 17934
all 17935
all 17936
imp 17937 89
imp 2165 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
= 633 16681
imp 17947 89
all 17948
imp 17949 89
* 1 16681
+ 17951 127
= 5 17952
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 17950 17957
imp 17958 89
= 127 16783
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 16781 17964
imp 17965 89
= 112 16783
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 16781 17971
imp 17972 89
imp 17966 17973
imp 1372 17974
all 17975
all 17976
imp 17977 89
imp 17959 17978
imp 17979 89
imp 17980 89
all 17981
imp 6729 487
imp 315 17983
all 17984
= 8 583
imp 17986 89
all 17987
imp 17988 89
imp 17989 568
imp 315 17990
all 17991
* 844 127
s 17993
= 169 17994
imp 17995 89
all 17996
imp 17997 89
* 1 17994
+ 17999 17
= 5 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17998 18005
imp 18006 89
= 435 592
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 589 18012
imp 18013 89
imp 18014 606
imp 969 18015
all 18016
all 18017
imp 18018 89
imp 18007 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 350 18024
imp 17992 18025
imp 564 18026
imp 350 439
imp 315 18028
all 18029
= 5 15932
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 15931 18035
imp 18036 89
= 583 763
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 760 18042
imp 18043 89
= 112 763
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 760 18049
imp 18050 89
imp 18044 18051
imp 582 18052
all 18053
all 18054
imp 18055 89
imp 18037 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 434 18061
imp 18030 18062
imp 430 18063
all 18064
spec 622 1 3899
spec 621 5 18066
spec 18065 112 18067
spec 18027 17 18068
mp 311 18069 3899
mp 17985 18070 3899
= 17821 17
imp 18072 89
all 18073
imp 18074 89
= 113 1771
imp 18076 89
all 18077
imp 18078 89
= 128 9367
imp 18080 89
all 18081
imp 18082 89
+ 9367 1
= 18084 5
imp 18085 89
all 18086
imp 18087 89
imp 18088 706
imp 18083 18089
imp 108 2593
imp 6347 18091
all 18092
spec 125 17 3899
spec 18093 17807 18094
spec 18090 5 18095
+ 17 435
= 18097 17807
spec 18077 435 3899
= 113 6709
spec 15 17 3899
spec 18100 435 18101
mp 18098 18099 18102
intro 18103
mp 18079 18096 18104
mp 18075 18105 3899
mp 117 18071 18106
imp 17149 266
imp 934 18108
all 18109
all 18110
imp 18111 89
imp 2879 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
spec 18118 1 3899
imp 803 17973
imp 1372 18122
all 18123
all 18124
imp 18125 89
imp 17959 18126
imp 18127 89
spec 17941 17 3899
mp 17959 3899 3899
= 435 17058
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 17056 18135
imp 18136 89
= 127 17058
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 17056 18142
imp 18143 89
imp 18137 18144
imp 5534 18145
= 435 763
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 760 18151
imp 18152 89
imp 18044 18153
imp 934 18154
all 18155
spec 18156 5 3899
spec 18146 1 18157
mp 1372 18158 3899
* 369 794
s 18160
= 7 18161
imp 18162 89
all 18163
imp 18164 89
* 1 18161
+ 18166 5
= 894 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18165 18172
imp 18173 89
imp 18174 18137
imp 5534 18175
imp 17149 18044
imp 934 18177
all 18178
spec 18179 5 3899
spec 18176 1 18180
mp 1372 18181 3899
mp 803 18182 3899
mp 17966 18159 18183
intro 18184
intro 18185
gen 18186
gen 18187
mp 18125 18130 18188
intro 18189
mp 18128 18129 18190
intro 18191
mp 17943 18121 18192
intro 18193
intro 18194
mp 17977 3899 3899
intro 18196
intro 18197
mp 17979 3899 18198
intro 18199
dne 18200
mp 17977 18195 18201
intro 18202
intro 18130
intro 18204
mp 17979 3899 18205
intro 18206
dne 18207
mp 17959 18203 18208
intro 18209
mp 17980 18210 3899
mp 18120 3899 18211
intro 18212
gen 18213
mp 17982 18107 18214
intro 18215
dne 18216
mp 17946 3899 18217
intro 18218
gen 18219
mp 17855 17933 18220
intro 18221
dne 18222
intro 18223
mp 17812 3899 3899
intro 18225
intro 18226
mp 17814 3899 18227
intro 18228
dne 18229
mp 17812 18224 18230
intro 18231
mp 17806 3899 3899
intro 18233
intro 18234
mp 17814 3899 18235
intro 18236
dne 18237
mp 17806 18232 18238
intro 18239
mp 17815 3899 3899
intro 18241
intro 18242
mp 17817 3899 18243
intro 18244
dne 18245
mp 17815 18240 18246
intro 18247
mp 315 3899 3899
intro 18249
intro 18250
mp 17817 3899 18251
intro 18252
dne 18253
mp 315 18248 18254
intro 18255
mp 17818 18256 3899
mp 17849 3899 18257
intro 18258
gen 18259
mp 17820 17836 18260
intro 18261
dne 18262
gen 18263
gen 18264
gen 18265
gen 18266
mp 787 17803 18267
intro 18268
imp 770 17973
imp 6590 18270
all 18271
all 18272
imp 18273 89
all 18274
imp 18275 89
imp 350 18276
all 18277
spec 18277 5 3899
spec 92 5 3899
mp 10199 18279 18280
intro 18281
= 169 632
imp 18283 89
all 18284
imp 18285 89
imp 18286 18270
all 18287
all 18288
imp 18289 89
all 18290
imp 18291 89
imp 494 18292
imp 18277 18293
all 18294
imp 251 722
all 18296
all 18297
imp 18298 89
all 18299
imp 18300 89
imp 16221 18301
ind 18277
= 0 259
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
imp 257 18308
imp 18309 89
imp 16790 18310
imp 251 18311
all 18312
all 18313
spec 18299 0 3899
imp 97 15813
imp 16254 18316
spec 15818 0 15819
spec 18317 5 18318
mp 251 18319 3899
spec 97 5 3899
mp 16221 18320 18321
mp 10194 16645 18322
intro 18323
dne 18324
intro 18325
intro 18326
gen 18327
gen 18328
mp 18314 18315 18329
intro 18330
intro 18331
mp 18302 18303 18332
mp 350 3899 3899
= 169 634
imp 18335 89
all 18336
imp 18337 89
imp 803 606
imp 18338 18339
all 18340
all 18341
imp 18342 89
all 18343
imp 18344 89
imp 17065 89
all 18346
imp 770 89
all 18348
imp 18349 89
= 794 259
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 257 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
all 18360
spec 406 435 3899
spec 18361 127 18362
spec 18350 5 18363
imp 17126 18051
imp 848 18365
all 18366
all 18367
imp 18368 89
all 18369
imp 18370 89
* 632 435
s 18372
= 169 18373
imp 18374 89
all 18375
imp 18376 89
* 1 18373
+ 18378 17
= 5 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18377 18384
imp 18385 89
imp 18153 18051
imp 754 18387
all 18388
all 18389
imp 18390 89
imp 18386 18391
imp 18392 89
imp 18393 89
all 18394
= 302 435
imp 18396 89
all 18397
imp 18398 89
= 59 583
imp 18400 89
all 18401
imp 18402 89
imp 6729 18403
imp 315 18404
all 18405
* 634 583
s 18407
= 169 18408
imp 18409 89
all 18410
imp 18411 89
* 1 18408
+ 18413 17
= 5 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18412 18419
imp 18420 89
= 583 796
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 793 18426
imp 18427 89
= 112 796
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 793 18433
imp 18434 89
imp 18428 18435
imp 1372 18436
all 18437
all 18438
imp 18439 89
imp 18421 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 6729 18445
imp 18406 18446
imp 18399 18447
= 302 583
imp 18449 89
all 18450
imp 18451 89
= 59 590
imp 18453 89
all 18454
imp 18455 89
imp 350 18456
imp 315 18457
all 18458
= 5 17638
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 17637 18464
imp 18465 89
= 590 17119
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 17117 18471
imp 18472 89
= 112 17119
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 17117 18478
imp 18479 89
imp 18473 18480
imp 582 18481
all 18482
all 18483
imp 18484 89
imp 18466 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 17989 18490
imp 18459 18491
imp 18452 18492
all 18493
= 761 592
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 589 18499
imp 18500 89
imp 18501 606
imp 582 18502
all 18503
all 18504
imp 18505 89
imp 578 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 350 18511
imp 571 18512
imp 564 18513
all 18514
all 18515
spec 622 5 3899
spec 18516 112 18517
spec 18494 17 18518
spec 18448 1 18519
mp 430 18520 3899
= 8 590
imp 18522 89
all 18523
imp 18524 89
imp 18525 18403
imp 315 18526
spec 18527 1 3899
mp 315 18528 3899
imp 2593 108
imp 6884 18530
spec 125 1 3899
spec 124 112 18532
spec 18531 435 18533
mp 434 18534 3899
mp 8668 18535 3899
mp 17989 18529 18536
intro 18537
intro 18538
gen 18539
mp 442 18521 18540
= 2184 127
imp 18542 89
all 18543
imp 18544 89
imp 4417 108
imp 17266 18546
spec 124 583 18532
spec 18547 112 18548
* 632 590
s 18550
= 7 18551
imp 18552 89
all 18553
imp 18554 89
* 1 18551
+ 18556 5
= 761 18557
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
imp 18555 18562
imp 18563 89
= 8 761
imp 18565 89
all 18566
imp 18567 89
imp 18564 18568
= 8 794
imp 18570 89
all 18571
imp 18572 89
imp 803 18573
all 18574
= 8 894
imp 18576 89
all 18577
imp 18578 89
imp 17626 18579
all 18580
all 18581
spec 627 583 3899
spec 18582 435 18583
spec 18575 17 18584
spec 18569 1 18585
mp 17065 18586 3899
mp 18525 18549 18587
mp 18545 18588 3899
mp 434 18541 18589
imp 17149 18435
imp 11288 18591
all 18592
all 18593
imp 18594 89
all 18595
imp 18596 89
spec 18595 1 3899
= 5 435
imp 18599 89
= 583 17739
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
imp 17738 18605
imp 18606 89
= 127 17739
imp 18608 89
all 18609
imp 18610 89
imp 18611 89
imp 17738 18612
imp 18613 89
imp 18607 18614
imp 5446 18615
= 435 17119
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
imp 17117 18621
imp 18622 89
imp 18473 18623
imp 969 18624
all 18625
spec 18626 5 3899
spec 18616 1 18627
mp 754 18628 3899
* 369 894
s 18630
= 7 18631
imp 18632 89
all 18633
imp 18634 89
* 1 18631
+ 18636 5
= 1035 18637
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 18635 18642
imp 18643 89
imp 18644 18607
imp 5446 18645
imp 17173 18473
imp 969 18647
all 18648
spec 18649 5 3899
spec 18646 1 18650
mp 754 18651 3899
mp 17126 18652 3899
mp 18153 18629 18653
intro 18654
spec 17269 435 17270
spec 17276 435 17277
mp 848 18657 3899
mp 8439 18656 18658
mp 18600 18659 3899
mp 754 18655 18660
mp 18051 3899 18661
intro 18662
* 6 761
s 18664
= 169 18665
imp 18666 89
all 18667
imp 18668 89
* 1 18665
+ 18670 17
= 127 18671
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 18669 18676
imp 18677 89
subst 6104 5 435 3899 6165
* 844 794
s 18680
= 7 18681
imp 18682 89
all 18683
imp 18684 89
* 1 18681
+ 18686 5
= 894 18687
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
imp 18685 18692
imp 18693 89
* 938 761
s 18695
= 7 18696
imp 18697 89
all 18698
imp 18699 89
* 1 18696
+ 18701 5
= 127 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 18700 18707
imp 18708 89
= 633 18681
imp 18710 89
all 18711
imp 18712 89
+ 18686 127
= 894 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 18713 18719
imp 18720 89
* 938 894
s 18722
= 902 18723
imp 18724 89
all 18725
imp 18726 89
* 1 18723
+ 18728 435
= 1035 18729
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 18727 18734
imp 18735 89
= 7 18723
imp 18737 89
all 18738
imp 18739 89
+ 18728 5
= 1035 18741
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 18740 18746
imp 18747 89
imp 18748 10547
imp 18736 18749
* 903 1035
s 18751
= 169 18752
imp 18753 89
all 18754
imp 18755 89
* 1 18752
+ 18757 17
= 1156 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 18756 18763
imp 18764 89
= 7 18752
imp 18766 89
all 18767
imp 18768 89
+ 18757 5
= 1156 18770
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 18769 18775
imp 18776 89
imp 18777 104
imp 18765 18778
all 18779
* 369 1156
s 18781
= 169 18782
imp 18783 89
all 18784
imp 18785 89
* 1 18782
+ 18787 17
= 1119 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18786 18793
imp 18794 89
= 7 18782
imp 18796 89
all 18797
imp 18798 89
+ 18787 5
= 1119 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 18799 18805
imp 18806 89
imp 18807 104
imp 18795 18808
all 18809
all 18810
= 1148 533
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 531 18816
imp 18817 89
= 1148 688
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 687 18823
imp 18824 89
imp 18825 104
imp 18818 18826
all 18827
all 18828
all 18829
spec 701 794 3899
spec 18830 761 18831
spec 18811 435 18832
spec 18780 112 18833
spec 18750 1 18834
mp 18721 18835 3899
mp 18694 18836 3899
subst 18709 112 1 18837 3899
intro 18838
* 6 894
s 18840
= 169 18841
imp 18842 89
all 18843
imp 18844 89
* 1 18841
+ 18846 17
= 1035 18847
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 18845 18852
imp 18853 89
subst 15109 435 5 18679 15170
subst 18854 5 435 18855 3899
mp 18694 18839 18856
subst 18678 435 5 18679 18857
mp 18051 3899 18858
intro 18859
mp 18600 18663 18860
intro 18861
dne 18862
intro 18863
intro 18864
gen 18865
gen 18866
mp 18368 18598 18867
intro 18868
intro 18869
mp 18390 3899 3899
intro 18871
intro 18872
mp 18392 3899 18873
intro 18874
dne 18875
mp 18390 18870 18876
intro 18877
mp 18386 3899 3899
intro 18879
intro 18880
mp 18392 3899 18881
intro 18882
dne 18883
mp 18386 18878 18884
intro 18885
mp 18393 18886 3899
mp 18597 3899 18887
intro 18888
gen 18889
mp 18395 18590 18890
intro 18891
dne 18892
mp 18371 3899 18893
intro 18894
gen 18895
mp 18347 18364 18896
intro 18897
dne 18898
mp 18345 3899 18899
intro 18900
gen 18901
mp 18275 18334 18902
intro 18903
dne 18904
intro 18905
= 25 168
imp 18907 89
all 18908
imp 18909 89
imp 186 108
imp 18910 18911
spec 124 193 18532
spec 18912 17 18913
spec 102 1 3899
mp 102 18914 18915
mp 494 18916 3899
mp 350 18906 18917
intro 18918
intro 18919
gen 18920
mp 18295 18333 18921
mp 18278 18282 18922
intro 18923
intro 18924
intro 18925
gen 18926
gen 18927
gen 18928
gen 18929
mp 735 18269 18930
intro 18931
+ 541 5
= 18933 435
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 687 18938
imp 18939 89
+ 541 17
= 18941 435
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 531 18946
imp 18947 89
= 736 18373
imp 18949 89
all 18950
imp 18951 89
* 18373 1
+ 18953 112
= 18954 583
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18952 18959
imp 18960 89
= 7 18373
imp 18962 89
all 18963
imp 18964 89
+ 18953 5
= 18966 583
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 18965 18971
imp 18972 89
imp 18973 6129
imp 18961 18974
* 18408 1
+ 18976 17
= 18977 590
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18412 18982
imp 18983 89
= 7 18408
imp 18985 89
all 18986
imp 18987 89
+ 18976 5
= 18989 590
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 18988 18994
imp 18995 89
imp 18996 104
imp 18984 18997
all 18998
= 658 761
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
imp 657 19004
imp 19005 89
= 375 761
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 373 19011
imp 19012 89
imp 19013 104
imp 19006 19014
all 19015
all 19016
spec 677 127 3899
spec 19017 252 19018
spec 18999 5 19019
spec 18975 1 19020
+ 18378 5
= 583 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 18965 19027
imp 19028 89
imp 19029 18973
* 585 1
+ 19031 5
= 19032 590
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
imp 589 19037
imp 19038 89
imp 599 19039
all 19040
= 761 259
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 257 19046
imp 19047 89
= 389 761
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 257 19053
imp 19054 89
imp 19048 19055
all 19056
all 19057
spec 682 127 3899
spec 19058 112 19059
spec 19041 17 19060
spec 19030 5 19061
mp 540 19062 3899
mp 18948 19021 19063
spec 19030 1 19061
mp 695 19065 3899
mp 18940 19064 19066
intro 19067
intro 19068
gen 19069
gen 19070
gen 19071
gen 19072
gen 19073
mp 702 18932 19074
intro 19075
mp 257 3899 3899
intro 19077
intro 19078
mp 265 3899 19079
intro 19080
dne 19081
mp 257 3899 19082
mp 263 3899 3899
intro 19084
intro 19085
mp 265 3899 19086
intro 19087
dne 19088
spec 18943 1 3899
* 499 5
+ 19091 17
= 19092 1
subst 15174 127 259 3899 15280
= 19092 42
= 541 532
spec 66 253 3899
spec 19096 1 19097
refl 389
law 19099
subst 19095 388 258 19098 19100
subst 19093 259 127 19094 19101
mp 390 19090 19102
intro 19103
mp 18945 3899 19104
intro 19105
gen 19106
mp 262 19089 19107
intro 19108
dne 19109
mp 393 19083 19110
intro 19111
intro 19112
gen 19113
gen 19114
gen 19115
gen 19116
mp 683 19076 19117
intro 19118
imp 644 89
all 19120
+ 639 17
= 640 19122
= 5667 6709
imp 19124 10461
spec 15265 17 15266
spec 19125 639 19126
+ 12589 127
= 19128 1
+ 11473 112
+ 12589 112
= 19130 19131
imp 350 6129
imp 121 19133
spec 214 5 3899
spec 19134 1 19135
= 736 634
imp 19137 89
all 19138
imp 19139 89
+ 1376 112
= 19141 583
+ 11473 127
= 19143 583
imp 19144 204
imp 19142 19145
imp 8726 19146
+ 973 127
= 19148 590
+ 12917 435
= 19150 590
imp 19151 204
imp 19149 19152
imp 8857 19153
all 19154
= 2867 903
imp 19156 89
all 19157
imp 19158 89
+ 939 435
= 19160 761
+ 12832 17
= 19162 761
imp 19163 204
imp 19161 19164
imp 19159 19165
all 19166
all 19167
+ 904 112
= 19169 794
* 903 1
+ 19171 17
= 19172 794
imp 19173 204
imp 19170 19174
imp 9694 19175
all 19176
all 19177
all 19178
= 640 894
= 643 894
imp 19181 204
imp 19180 19182
imp 638 19183
all 19184
all 19185
all 19186
all 19187
spec 652 435 3899
spec 19188 127 19189
spec 19179 17 19190
spec 19168 112 19191
spec 19155 1 19192
spec 19147 5 19193
mp 19140 19194 3899
mp 644 19195 3899
mp 641 19196 3899
mp 108 19136 19197
= 19128 583
= 19130 583
imp 19200 350
imp 19199 19201
imp 9365 19202
+ 973 435
= 19204 590
+ 12917 127
= 19206 590
imp 19207 204
imp 19205 19208
imp 9492 19209
all 19210
+ 939 583
= 19212 761
imp 19213 19164
imp 9591 19214
all 19215
all 19216
spec 19179 112 19190
spec 19217 17 19218
spec 19211 5 19219
spec 19203 1 19220
mp 638 19221 3899
mp 641 19222 3899
mp 644 19223 3899
mp 204 19198 19224
subst 6104 5 1 19225 6165
subst 6169 1 5 19226 6280
refl 19122
law 19228
subst 19132 5 1 19227 19229
= 1 19141
refl 643
law 19232
subst 19231 643 435 3899 19233
subst 15158 643 19122 19230 19234
subst 19129 435 19122 19235 3899
mp 19123 19127 19236
mp 9194 3899 19237
intro 19238
gen 19239
mp 19121 3899 19240
intro 19241
dne 19242
mp 37 3899 19243
intro 19244
gen 19245
mp 661 3899 19246
intro 19247
dne 19248
intro 19249
mp 669 3899 3899
intro 19251
intro 19252
mp 671 3899 19253
intro 19254
dne 19255
mp 669 19250 19256
intro 19257
mp 373 3899 3899
intro 19259
intro 19260
mp 671 3899 19261
intro 19262
dne 19263
mp 373 19258 19264
intro 19265
mp 672 19266 3899
intro 19267
mp 662 3899 3899
intro 19269
intro 19270
mp 664 3899 19271
intro 19272
dne 19273
mp 662 19268 19274
intro 19275
mp 657 3899 3899
intro 19277
intro 19278
mp 664 3899 19279
intro 19280
dne 19281
mp 657 19276 19282
intro 19283
mp 665 19284 3899
intro 19285
intro 19286
gen 19287
gen 19288
gen 19289
gen 19290
mp 678 19119 19291
intro 19292
s 19128
+ 19294 1
= 19295 19128
imp 19296 89
all 19297
imp 19298 89
spec 181 640 3899
+ 19141 1
= 19301 19128
imp 19302 89
all 19303
imp 19304 89
= 19295 19141
imp 19306 89
all 19307
imp 19308 89
+ 12592 435
s 19310
+ 19311 1
+ 12588 127
= 19312 19313
imp 19314 89
all 19315
imp 19316 89
+ 19313 1
= 19318 5
imp 19319 89
all 19320
imp 19321 89
= 19312 5
imp 19323 89
all 19324
imp 19325 89
imp 19322 19326
imp 19317 19327
* 938 127
+ 19329 583
s 19330
+ 19331 1
= 19332 17
imp 19333 89
all 19334
imp 19335 89
= 19332 5
imp 19337 89
all 19338
imp 19339 89
imp 108 19340
imp 19336 19341
all 19342
s 640
spec 125 19344 3899
spec 19343 643 19345
spec 19328 640 19346
+ 12589 634
+ 19348 1
= 19349 19141
imp 19350 89
all 19351
imp 19352 89
= 19295 19348
imp 19354 89
all 19355
imp 19356 89
+ 12592 844
= 19312 19358
imp 19359 89
all 19360
imp 19361 89
+ 19358 1
= 19363 5
imp 19364 89
all 19365
imp 19366 89
imp 19367 19326
imp 19362 19368
+ 639 632
spec 19343 19370 19345
spec 19369 643 19371
+ 12589 632
+ 19373 1
= 19374 19348
imp 19375 89
all 19376
imp 19377 89
= 19295 19373
imp 19379 89
all 19380
imp 19381 89
+ 12592 634
= 19312 19383
imp 19384 89
all 19385
imp 19386 89
+ 19383 1
= 19388 5
imp 19389 89
all 19390
imp 19391 89
imp 19392 19326
imp 19387 19393
+ 639 369
spec 19343 19395 19345
spec 19394 19370 19396
= 19344 19395
= 19294 1
imp 19399 19326
spec 110 19344 3899
spec 19400 19395 19401
= 1 19373
addS 639 112
law 19404
refl 19395
law 19406
subst 19403 19395 19344 19405 19407
mp 19398 19402 19408
mp 19382 19397 19409
+ 12589 1
= 19411 12589
imp 19412 89
all 19413
imp 19414 89
+ 12592 1
= 19416 12592
imp 19417 89
all 19418
imp 19419 89
+ 12592 5
= 19388 19421
imp 19422 89
all 19423
imp 19424 89
imp 9210 19425
imp 19420 19426
+ 19329 1
= 19428 19329
imp 19429 89
all 19430
imp 19431 89
+ 19329 17
+ 19433 1
+ 19329 5
= 19434 19435
imp 19436 89
all 19437
imp 19438 89
imp 108 19439
imp 19432 19440
all 19441
+ 17441 1
= 19443 112
imp 19444 89
all 19445
imp 19446 89
+ 17441 17
+ 19448 1
= 19449 135
imp 19450 89
all 19451
imp 19452 89
imp 108 19453
imp 19447 19454
all 19455
all 19456
spec 144 639 3899
spec 19457 639 19458
spec 19442 369 19459
spec 19427 632 19460
spec 92 639 3899
mp 19415 19461 19462
mp 638 19463 3899
mp 19378 19410 19464
mp 19357 19372 19465
+ 1376 1
= 19467 19141
imp 19468 89
all 19469
imp 19470 89
= 19349 1376
imp 19472 89
all 19473
imp 19474 89
= 19363 12588
imp 19476 89
all 19477
imp 19478 89
+ 12588 1
= 19480 5
imp 19481 89
all 19482
imp 19483 89
imp 19484 19367
imp 19479 19485
+ 19329 938
+ 19487 1
= 19488 17
imp 19489 89
all 19490
imp 19491 89
= 19488 5
imp 19493 89
all 19494
imp 19495 89
imp 108 19496
imp 19492 19497
all 19498
spec 125 19370 3899
spec 19499 642 19500
spec 19486 643 19501
* 634 168
+ 19503 1
= 19504 1376
imp 19505 89
all 19506
imp 19507 89
= 19349 19503
imp 19509 89
all 19510
imp 19511 89
* 844 369
= 19363 19513
imp 19514 89
all 19515
imp 19516 89
+ 19513 1
= 19518 5
imp 19519 89
all 19520
imp 19521 89
imp 19522 19367
imp 19517 19523
* 632 6
spec 19499 19525 19500
spec 19524 642 19526
= 19370 19525
= 19348 1
imp 19529 19367
spec 110 19370 3899
spec 19530 19525 19531
= 1 19503
mulS 632 5
law 19534
refl 19525
law 19536
subst 19533 19525 19370 19535 19537
mp 19528 19532 19538
mp 19512 19527 19539
= 19518 973
imp 19541 89
all 19542
imp 19543 89
imp 15813 19544
imp 15976 19545
= 1097 938
imp 19547 89
all 19548
imp 19549 89
+ 11476 1
= 19551 939
imp 19552 89
all 19553
imp 19554 89
imp 108 19555
imp 19550 19556
all 19557
* 903 17
+ 19559 1
= 19560 148
imp 19561 89
all 19562
imp 19563 89
imp 108 19564
imp 8924 19565
all 19566
all 19567
spec 157 632 3899
spec 19568 632 19569
spec 19558 6 19570
spec 19546 1 19571
mp 15972 19572 16010
mp 186 19573 3899
mp 19508 19540 19574
mp 19475 19502 19575
= 643 643
spec 19469 17 3899
mp 19577 19578 19233
intro 19579
mp 19471 19576 19580
mp 19353 19466 19581
mp 19309 19347 19582
= 643 640
= 19141 1
imp 19585 19322
spec 110 643 3899
spec 19586 640 19587
= 1 19128
refl 640
law 19590
subst 19589 640 435 3899 19591
subst 19585 435 640 19592 3899
mp 19584 19588 19593
mp 19305 19583 19594
mp 19299 19300 19595
intro 19596
mp 186 19597 16208
intro 19598
dne 19599
intro 19600
intro 19601
intro 19602
gen 19603
gen 19604
gen 19605
gen 19606
gen 19607
gen 19608
mp 653 19293 19609
intro 19610
imp 6169 89
spec 210 1 3899
spec 209 5 19613
mp 204 19614 6938
imp 6129 121
spec 110 5 3899
spec 19616 1 19617
subst 6169 1 5 3899 6280
mp 104 19618 19619
mp 108 3899 19620
intro 19621
mp 19612 19615 19622
intro 19623
gen 19624
gen 19625
mp 631 19611 19626
intro 19627
+ 5 258
= 19629 127
spec 6882 258 3899
* 5 499
+ 17 19632
= 19633 1
= 25 42
spec 15 5 3899
spec 19635 258 19636
subst 19634 259 127 19094 19637
mp 19630 19631 19638
intro 19639
mp 6884 3899 19640
intro 19641
gen 19642
mp 262 19089 19643
intro 19644
dne 19645
intro 19646
gen 19647
gen 19648
gen 19649
gen 19650
mp 628 19628 19651
intro 19652
* 6 435
s 19654
* 19655 1
* 18373 17
s 19657
= 19656 19658
imp 19659 89
all 19660
imp 19661 89
imp 2422 19662
all 19663
imp 19664 89
all 19665
imp 204 439
imp 315 19667
all 19668
* 6 583
s 19670
* 19671 1
* 17052 17
s 19673
= 19672 19674
imp 19675 89
all 19676
imp 19677 89
imp 494 19678
all 19679
imp 19680 89
all 19681
imp 19682 89
imp 19669 19683
imp 430 19684
spec 513 17 3899
spec 19685 5 19686
mp 564 19687 3899
mp 571 19688 3899
+ 18378 112
= 5 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 18952 19695
imp 19696 89
imp 770 18051
imp 754 19698
all 19699
all 19700
imp 19701 89
imp 19697 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
s 19091
* 498 435
+ 19709 17
* 19708 19710
+ 435 19711
= 19712 533
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
imp 531 19717
imp 19718 89
* 18408 112
s 19720
* 18407 590
+ 19722 127
* 19721 19723
+ 590 19724
= 19725 592
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 589 19730
imp 19731 89
imp 599 19732
imp 582 19733
all 19734
all 19735
imp 19736 89
imp 19719 19737
imp 19738 89
s 388
* 252 127
+ 19741 5
* 19740 19742
+ 127 19743
spec 19705 19744 3899
= 25 498
imp 19746 89
all 19747
imp 19748 89
imp 121 17275
spec 175 5 3899
spec 19750 252 19751
= 128 498
imp 19753 89
all 19754
imp 19755 89
imp 2593 121
imp 8637 19757
imp 108 706
imp 6595 19759
all 19760
spec 125 5 3899
spec 19761 112 19762
spec 19758 252 19763
mp 8312 19764 3899
+ 16953 1
= 19766 498
imp 19767 89
all 19768
imp 19769 89
= 128 16953
imp 19771 89
all 19772
imp 19773 89
* 51 435
= 2139 19775
imp 19776 89
all 19777
imp 19778 89
+ 19775 1
= 19780 5
imp 19781 89
all 19782
imp 19783 89
imp 19784 2593
imp 19779 19785
= 1104 17
imp 19787 89
all 19788
imp 19789 89
imp 108 2679
imp 19790 19791
all 19792
spec 125 112 3899
spec 19793 12617 19794
spec 19786 252 19795
= 112 12617
imp 10547 2593
spec 110 112 3899
spec 19798 12617 19799
= 1 16953
spec 56 112 3899
refl 12617
law 19803
subst 19801 12617 112 19802 19804
mp 19797 19800 19805
mp 19774 19796 19806
= 19780 639
imp 19808 89
all 19809
imp 19810 89
imp 2593 19811
imp 11338 19812
= 302 634
imp 19814 89
all 19815
imp 19816 89
+ 12614 1
= 19818 1376
imp 19819 89
all 19820
imp 19821 89
imp 108 19822
imp 19817 19823
all 19824
= 19818 148
imp 19826 89
all 19827
imp 19828 89
imp 108 19829
imp 564 19830
all 19831
all 19832
spec 157 51 3899
spec 19833 168 19834
spec 19825 112 19835
spec 19813 112 19836
mp 11334 19837 11347
spec 92 112 3899
mp 9862 19838 19839
mp 19770 19807 19840
mp 19756 19765 19841
mp 19749 19752 19842
mp 531 3899 19843
* 1 19742
+ 19845 127
* 19846 253
+ 19847 5
= 19744 19848
spec 19714 19846 3899
s 541
* 19851 19710
+ 435 19852
* 1 19710
+ 19854 435
* 19855 499
+ 19856 17
= 19853 19857
s 18953
* 18372 583
+ 19860 5
* 19859 19861
+ 583 19862
* 1 19861
+ 19864 583
* 19865 18373
+ 19866 5
= 19863 19867
all 19868
s 18976
* 18407 17
+ 19871 5
* 19870 19872
+ 17 19873
* 1 19872
+ 19875 17
* 19876 18408
+ 19877 5
= 19874 19878
all 19879
all 19880
spec 526 252 3899
spec 19881 127 19882
spec 19869 5 19883
spec 19858 1 19884
mp 19849 19850 19885
intro 19886
mp 19716 19844 19887
intro 19888
mp 19719 3899 19889
= 19031 19724
imp 19891 89
all 19892
imp 19893 89
* 17601 1
= 19895 5
imp 19896 89
all 19897
imp 19898 89
+ 761 5
= 19900 17638
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
imp 17637 19905
imp 19906 89
imp 19899 19907
imp 17645 19908
+ 19860 112
* 19658 19910
= 169 17647
imp 19912 89
all 19913
imp 19914 89
+ 17652 17
= 794 19916
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 19915 19921
imp 19922 89
* 17647 1
= 19924 5
imp 19925 89
all 19926
imp 19927 89
+ 794 5
= 19929 19916
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19915 19934
imp 19935 89
imp 19928 19936
imp 19923 19937
all 19938
= 169 18161
imp 19940 89
all 19941
imp 19942 89
+ 18166 17
= 894 19944
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
imp 19943 19949
imp 19950 89
* 18161 1
= 19952 5
imp 19953 89
all 19954
imp 19955 89
+ 894 5
= 19957 19944
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 19943 19962
imp 19963 89
imp 19956 19964
imp 19951 19965
all 19966
all 19967
= 1035 533
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 531 19973
imp 19974 89
+ 1035 5
= 19976 533
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
imp 531 19981
imp 19982 89
imp 545 19983
imp 19975 19984
all 19985
all 19986
all 19987
spec 559 583 3899
spec 19988 435 19989
spec 19968 5 19990
spec 19939 1 19991
spec 19909 19911 19992
mp 599 19993 3899
= 19031 19721
imp 19995 89
all 19996
imp 19997 89
* 844 590
s 19999
* 20000 127
s 20001
= 19895 20002
imp 20003 89
all 20004
imp 20005 89
* 20002 5
= 19895 20007
imp 20008 89
all 20009
imp 20010 89
imp 20006 20011
= 19924 17
imp 20013 89
all 20014
imp 20015 89
= 19924 69
imp 20017 89
all 20018
imp 20019 89
imp 20016 20020
all 20021
spec 335 19655 3899
spec 20022 19658 20023
spec 20012 19910 20024
* 6 590
s 20026
* 20027 1
= 20028 20002
imp 20029 89
all 20030
imp 20031 89
imp 2674 20032
spec 20033 5 3899
mp 582 20034 3899
mp 19998 20025 20035
mp 19894 19994 20036
intro 20037
intro 20038
gen 20039
gen 20040
mp 19736 19890 20041
intro 20042
mp 19739 19745 20043
intro 20044
mp 19707 3899 20045
intro 20046
gen 20047
mp 19666 19689 20048
intro 20049
dne 20050
intro 20051
intro 20052
intro 20053
gen 20054
gen 20055
gen 20056
gen 20057
mp 623 19653 20058
intro 20059
mp 531 3899 3899
intro 20061
intro 20062
mp 539 3899 20063
intro 20064
dne 20065
mp 531 3899 20066
mp 537 3899 3899
intro 20068
intro 20069
mp 539 3899 20070
intro 20071
dne 20072
+ 583 17
= 20074 19690
imp 20075 89
all 20076
imp 20077 89
= 18953 17
imp 20079 89
all 20080
+ 18413 127
= 1467 20082
imp 20083 89
all 20084
imp 20085 89
* 8 18373
+ 20087 112
= 20074 20088
spec 20084 8 3899
* 18 18408
+ 20091 127
= 6709 20092
* 5 18373
+ 20094 112
subst 4440 583 20095 3899 4446
* 17 18408
+ 20097 127
+ 20098 1
= 20099 20092
* 18408 5
= 1 20101
refl 18953
law 20103
subst 20102 18953 17 3899 20104
subst 9217 17 18953 20105 9219
+ 20098 20101
= 20107 1
* 1 13184
+ 7775 112
+ 13185 20110
+ 5 20111
+ 7787 20112
+ 20109 20113
+ 1 20114
= 1 20092
= 20092 1
+ 13185 7775
+ 5 20118
+ 7787 20119
+ 20109 20120
+ 1 20121
+ 20122 112
+ 13205 10568
+ 17 20124
+ 11164 20125
+ 14396 20126
+ 5 20127
+ 20128 127
= 20129 1
+ 20121 112
+ 1 20131
+ 20127 127
+ 5 20133
= 20134 8
= 20133 1
+ 20120 112
+ 20109 20137
+ 20126 127
+ 14396 20139
+ 14396 1
= 20140 20141
= 20139 1
+ 20119 112
+ 7787 20144
+ 20125 127
+ 11164 20146
+ 11164 1
= 20147 20148
= 20146 1
+ 20118 112
+ 5 20151
+ 20124 127
+ 17 20153
= 20154 25
+ 20124 1
+ 10568 1
+ 13205 20157
= 20156 20158
+ 13342 5
+ 20160 1
+ 13342 8
= 20161 20162
all 20163
spec 23 13185 3899
spec 20164 7775 20165
spec 20159 112 20166
refl 20152
law 20168
subst 20155 20151 20111 20167 20169
+ 20125 1
+ 17 20156
= 20171 20172
+ 112 8
= 159 20174
all 20175
spec 23 5 3899
spec 20176 20118 20177
spec 20173 112 20178
subst 20150 20152 20112 20170 20179
refl 20145
law 20181
subst 20149 20144 20112 20180 20182
+ 20126 1
+ 11164 20171
= 20184 20185
+ 11166 5
+ 20187 1
+ 11166 8
= 20188 20189
all 20190
spec 23 7787 3899
spec 20191 20119 20192
spec 20186 112 20193
subst 20143 20145 20113 20183 20194
refl 20138
law 20196
subst 20142 20137 20113 20195 20197
+ 20127 1
+ 14396 20184
= 20199 20200
+ 14402 5
+ 20202 1
+ 14402 8
= 20203 20204
all 20205
spec 23 20109 3899
spec 20206 20120 20207
spec 20201 112 20208
subst 20136 20138 20114 20198 20209
refl 20132
law 20211
subst 20135 20131 20114 20210 20212
+ 20128 1
+ 5 20199
= 20214 20215
spec 23 1 3899
spec 22 20121 20217
spec 20216 112 20218
subst 20130 20132 20115 20213 20219
= 20092 5667
= 20091 1
+ 13184 435
+ 51 20223
* 13 20224
+ 5 17
+ 13178 583
+ 51 20227
* 20226 20228
= 20229 1
+ 20109 7787
+ 1 20231
+ 20232 20119
+ 14396 11164
+ 5 20234
+ 20235 20125
= 20236 1
+ 20231 20119
+ 1 20238
+ 20234 20125
+ 5 20240
= 20241 8
+ 20234 1
+ 14396 20148
= 20243 20244
spec 20206 7787 20207
spec 20245 20119 20246
refl 20239
law 20248
subst 20242 20238 20121 20247 20249
+ 20235 1
+ 5 20243
= 20251 20252
spec 22 20231 20217
spec 20253 20119 20254
subst 20237 20239 20122 20250 20255
* 1 20224
* 5 20224
+ 20257 20258
* 5 20228
* 17 20228
+ 20260 20261
= 20262 1
+ 20232 20258
+ 20235 20261
= 20265 20251
= 20261 1
* 5 20223
+ 10442 20268
* 17 51
* 17 20227
+ 20270 20271
= 20272 1
+ 5 20268
+ 17 20271
= 20275 25
+ 13178 1
* 17 20277
+ 13205 70
= 20278 20279
spec 14344 13184 14345
spec 20280 435 20281
refl 20274
law 20283
subst 20276 20268 20118 20282 20284
+ 1 20271
= 20272 20286
spec 53 5 3899
refl 20269
law 20289
subst 20287 10442 5 20288 20290
subst 20273 20274 20119 20285 20291
* 17 302
+ 20270 70
= 20293 20294
spec 14344 51 14345
spec 20295 20223 20296
subst 20267 20269 20119 20292 20297
refl 20264
law 20299
subst 20266 20258 20119 20298 20300
+ 1 20261
= 20262 20302
= 20260 1
* 1 20223
+ 52 20305
* 5 20227
+ 10442 20307
= 20308 1
+ 1 20305
+ 5 20307
= 20311 8
* 5 20277
+ 14396 59
= 20313 20314
spec 74 1 3899
spec 73 13184 20316
spec 20315 435 20317
refl 20310
law 20319
subst 20312 20305 20231 20318 20320
+ 1 20307
= 20308 20322
refl 20306
law 20324
subst 20323 52 1 10445 20325
subst 20309 20310 20232 20321 20326
* 5 302
+ 10442 59
= 20328 20329
spec 73 51 20316
spec 20330 20223 20331
subst 20304 20306 20232 20327 20332
refl 20259
law 20334
subst 20303 20257 20232 20333 20335
subst 20263 20264 20233 20301 20336
* 20226 1
+ 59 70
= 20338 20339
spec 80 1 3899
spec 79 5 20341
spec 20340 20224 20342
subst 20230 20259 20233 20337 20343
subst 20230 20233 20122 20256 20344
* 13 18373
* 20226 18408
= 20347 20338
= 18408 1
+ 20223 51
+ 20227 51
= 20351 1
+ 13184 3022
+ 13178 302
+ 51 20277
= 20354 20355
+ 13207 8
+ 13207 1
+ 5 20358
= 20357 20359
all 20360
spec 34 13184 3899
spec 20361 51 20362
spec 20356 435 20363
+ 13184 4333
+ 13178 5427
= 20366 20277
refl 20365
law 20368
subst 20367 4333 3022 12443 20369
+ 20227 1
+ 13178 1104
= 20371 20372
+ 13207 5
+ 20374 1
= 20375 20357
all 20376
spec 23 13184 3899
spec 20377 435 20378
spec 20373 51 20379
subst 20352 20365 20353 20370 20380
subst 20352 20353 20224 20364 20381
s 20223
= 1 20351
+ 20223 0
s 20385
+ 20227 0
s 20387
= 20388 193
add0 20223
law 20390
refl 20386
law 20392
subst 20389 20385 20223 20391 20393
addS 20223 0
law 20395
subst 20352 20386 20383 20394 20396
refl 20350
law 20398
subst 20384 20350 20383 20397 20399
= 18408 193
= 18407 1
* 2856 435
* 3022 583
= 20404 1
+ 435 13184
spec 12441 13184 12442
+ 19775 13184
* 51 583
+ 20409 13178
+ 1 13178
= 20410 20411
spec 56 435 3899
refl 20408
law 20414
subst 20412 19775 435 20413 20415
= 14351 14353
spec 12678 127 12679
spec 20417 435 20418
subst 20405 20408 20406 20416 20419
subst 20405 20406 20223 20407 20420
= 18407 10560
= 634 1
s 10269
= 12447 193
add0 127
law 20426
refl 20424
law 20428
subst 20425 10269 127 20427 20429
addS 127 0
law 20431
subst 4335 20424 632 20430 20432
subst 4334 4332 632 20433 4349
subst 20423 4332 2856 4346 20434
refl 18372
law 20436
subst 20422 632 2856 20435 20437
subst 20402 20403 20223 20421 20438
refl 18373
law 20440
subst 20401 18372 20223 20439 20441
subst 20349 20383 20350 20400 20442
subst 20349 20350 20224 20382 20443
refl 20346
law 20445
subst 20348 18373 20224 20444 20446
= 20091 18413
spec 19635 1 19636
refl 20087
law 20450
subst 20448 8 13 20449 20451
subst 20222 20346 20225 20447 20452
subst 20222 20225 20122 20345 20453
refl 20088
law 20455
subst 20221 20087 20122 20454 20456
subst 20117 20123 20115 20220 20457
subst 20116 20088 20115 20458 20456
+ 20112 20232
+ 10568 127
+ 13205 20461
+ 17 20462
+ 20463 20235
= 20464 1
+ 7787 20111
+ 20109 20466
+ 1 20467
+ 5 20468
+ 11164 20462
+ 14396 20470
+ 5 20471
+ 17 20472
= 20473 1
+ 5 20467
+ 1 20475
+ 17 20471
+ 5 20477
= 20478 8
= 20477 1
+ 5 20466
+ 20109 20481
+ 17 20470
+ 14396 20483
= 20484 20141
+ 17 20148
+ 11164 25
= 20486 20487
+ 5 113
= 20174 20489
all 20490
spec 34 5 3899
spec 20491 7787 20492
spec 20488 20111 20493
refl 20482
law 20495
subst 20485 20481 20113 20494 20496
+ 17 20141
+ 14396 25
= 20498 20499
spec 20491 20109 20492
spec 20500 20466 20501
subst 20480 20482 20114 20497 20502
refl 20476
law 20504
subst 20479 20475 20114 20503 20505
spec 20491 1 20492
spec 32 20467 20507
subst 20474 20476 20115 20506 20508
+ 20111 20232
+ 5 20510
+ 20462 20235
+ 17 20512
= 20513 25
= 20512 1
+ 7787 20110
+ 20109 20516
+ 1 20517
+ 13185 20518
+ 11164 20461
+ 14396 20520
+ 5 20521
+ 13205 20522
= 20523 1
+ 13185 20517
+ 1 20525
+ 13205 20521
+ 5 20527
= 20528 8
= 20527 1
+ 13185 20516
+ 20109 20531
+ 13205 20520
+ 14396 20533
= 20534 20141
+ 13205 20148
+ 13205 1
+ 11164 20537
= 20536 20538
+ 13342 1
+ 5 20540
= 20162 20541
all 20542
spec 34 13185 3899
spec 20543 7787 20544
spec 20539 20110 20545
refl 20532
law 20547
subst 20535 20531 20466 20546 20548
+ 13205 20141
+ 14396 20537
= 20550 20551
spec 20543 20109 20544
spec 20552 20516 20553
subst 20530 20532 20467 20549 20554
refl 20526
law 20556
subst 20529 20525 20467 20555 20557
+ 13205 8
+ 5 20537
= 20559 20560
spec 20543 1 20544
spec 20561 20517 20562
subst 20524 20526 20468 20558 20563
+ 20110 20232
+ 13185 20565
+ 20461 20235
+ 13205 20567
= 20568 20537
= 20567 1
+ 7787 112
+ 20109 20571
+ 1 20572
+ 7775 20573
+ 11164 127
+ 14396 20575
+ 5 20576
+ 10568 20577
= 20578 1
+ 7775 20572
+ 1 20580
+ 10568 20576
+ 5 20582
= 20583 8
= 20582 1
+ 7775 20571
+ 20109 20586
+ 10568 20575
+ 14396 20588
= 20589 20141
+ 10568 20148
+ 11164 20157
= 20591 20592
+ 12707 8
+ 5 12723
= 20594 20595
all 20596
spec 34 7775 3899
spec 20597 7787 20598
spec 20593 112 20599
refl 20587
law 20601
subst 20590 20586 20516 20600 20602
+ 10568 20141
+ 14396 20157
= 20604 20605
spec 20597 20109 20598
spec 20606 20571 20607
subst 20585 20587 20517 20603 20608
refl 20581
law 20610
subst 20584 20580 20517 20609 20611
+ 10568 8
+ 5 20157
= 20613 20614
spec 20597 1 20598
spec 20615 20572 20616
subst 20579 20581 20518 20612 20617
+ 112 20232
+ 7775 20619
+ 127 20235
+ 10568 20621
= 20622 20157
= 20621 1
+ 112 20231
+ 1 20625
+ 127 20234
+ 5 20627
= 20628 8
= 20627 1
+ 112 7787
+ 20109 20631
+ 127 11164
+ 14396 20633
= 20634 20141
= 128 5667
spec 15 112 3899
spec 20636 7787 20637
refl 20632
law 20639
subst 20635 20631 20571 20638 20640
+ 127 20141
+ 14396 128
= 20642 20643
+ 435 8
+ 5 2139
= 20645 20646
all 20647
spec 34 112 3899
spec 20648 20109 20649
spec 20644 7787 20650
subst 20630 20632 20572 20641 20651
refl 20626
law 20653
subst 20629 20625 20572 20652 20654
+ 5 128
= 12751 20656
spec 20648 1 20649
spec 20657 20231 20658
subst 20624 20626 20573 20655 20659
refl 20620
law 20661
subst 20623 20619 20573 20660 20662
+ 20461 1
+ 10568 128
= 20664 20665
+ 12707 5
+ 20667 1
= 20668 20594
all 20669
spec 23 7775 3899
spec 20670 112 20671
spec 20666 20232 20672
subst 20570 20620 20574 20663 20673
subst 20570 20574 20518 20618 20674
refl 20566
law 20676
subst 20569 20565 20518 20675 20677
+ 20462 1
+ 13205 20664
= 20679 20680
spec 20164 20110 20165
spec 20681 20232 20682
subst 20515 20566 20519 20678 20683
subst 20515 20519 20468 20564 20684
refl 20511
law 20686
subst 20514 20510 20468 20685 20687
+ 20463 1
+ 17 20679
= 20689 20690
spec 20176 20111 20177
spec 20691 20232 20692
subst 20465 20511 20469 20688 20693
subst 20465 20469 20115 20509 20694
+ 20112 18953
+ 20463 20101
= 20697 20689
= 20101 1
* 20224 1
* 20228 5
= 20701 1
* 20223 1
+ 55 20703
* 20227 5
+ 233 20705
= 20706 1
+ 1 20703
+ 5 20705
= 20709 8
= 20705 1
* 13184 1
+ 20712 7510
* 13178 5
+ 20714 7853
= 20715 1
+ 20109 7510
+ 14396 7853
= 20718 20141
refl 20717
law 20720
subst 20719 7510 7787 13719 20721
= 20715 14360
= 20714 1
* 127 7787
* 435 11164
= 20726 1
* 7773 435
spec 7840 435 7841
* 6167 435
* 4137 583
= 20731 10560
refl 20730
law 20733
subst 20732 6167 7773 7812 20734
= 1 20731
spec 7852 435 7859
subst 20736 20730 20725 20737 20734
subst 20727 20730 20728 20735 20738
subst 20727 20728 20109 20729 20739
* 127 7510
* 435 7853
= 20742 7510
refl 20741
law 20744
subst 20743 7510 7787 13719 20745
spec 14568 1 14569
subst 20724 20741 20725 20746 20747
subst 20724 20725 20109 20740 20748
refl 20713
law 20750
subst 20723 20712 20109 20749 20751
subst 20716 20717 20231 20722 20752
* 20227 1
+ 14566 10540
= 20754 20755
* 20374 1
+ 14592 59
= 20757 20758
all 20759
spec 80 13184 3899
spec 20760 435 20761
spec 20756 1 20762
subst 20711 20713 20231 20753 20763
refl 20708
law 20765
subst 20710 20703 20231 20764 20766
+ 1 20705
= 20706 20768
refl 20704
law 20770
subst 20769 55 1 14362 20771
subst 20707 20708 20232 20767 20772
* 20228 1
+ 55 20754
= 20774 20775
spec 12678 20223 12679
spec 20776 1 20777
subst 20702 20704 20232 20773 20778
= 20101 64
subst 20780 18373 20224 20444 20104
subst 20699 20700 20232 20779 20781
refl 20696
law 20783
subst 20698 18953 20232 20782 20784
+ 1 20101
= 20107 20786
= 20098 1
= 20098 5667
= 20097 1
= 20097 70
refl 20094
law 20792
subst 20791 18373 20224 20444 20793
subst 20790 20258 20119 20298 20794
refl 20095
law 20796
subst 20789 20094 20119 20795 20797
subst 20788 20144 20112 20180 20798
+ 20095 18953
refl 20800
law 20801
subst 20787 20095 20112 20799 20802
subst 20108 20696 20460 20785 20803
subst 20108 20460 20115 20695 20804
subst 20108 20115 20088 20459 20805
subst 20100 18953 17 20106 20806
subst 20093 20095 583 20096 20807
mp 20089 20090 20808
intro 20809
mp 20086 3899 20810
intro 20811
gen 20812
mp 20081 3899 20813
intro 20814
dne 20815
mp 20078 3899 20816
intro 20817
gen 20818
mp 536 20073 20819
intro 20820
dne 20821
mp 550 20067 20822
intro 20823
intro 20824
intro 20825
gen 20826
gen 20827
gen 20828
gen 20829
gen 20830
mp 560 20060 20831
intro 20832
+ 3172 17
* 737 20834
+ 112 20835
= 20836 1
* 1 10554
* 112 112
* 17 20839
* 1 20840
+ 17 10554
+ 5 20842
+ 20841 20843
+ 20838 20844
+ 13174 20845
+ 64 20846
* 5 20834
+ 20848 112
* 20849 632
+ 20850 17
= 1 20851
= 20851 1
+ 20841 20842
+ 20838 20854
+ 13174 20855
+ 64 20856
+ 20857 5
* 112 127
* 5 20859
* 127 127
* 112 20861
* 5 20862
+ 112 20859
+ 20863 20864
+ 20860 20865
+ 13218 20866
+ 7779 20867
+ 20868 17
= 20869 1
+ 20856 5
+ 64 20871
+ 20867 17
+ 7779 20873
= 20874 13922
= 20873 1
+ 20855 5
+ 13174 20877
+ 20866 17
+ 13218 20879
= 20880 13247
= 20879 1
+ 20854 5
+ 20838 20883
+ 20865 17
+ 20860 20885
+ 20860 1
= 20886 20887
= 20885 1
+ 20842 5
+ 20841 20890
+ 20864 17
+ 20863 20892
+ 20863 1
= 20893 20894
= 20892 1
+ 5 10554
+ 17 20897
+ 112 25
+ 17 113
= 20899 20900
all 20657
spec 34 17 3899
spec 20902 5 20903
spec 20901 10554 20904
+ 17 13900
+ 20859 17
+ 112 20907
= 20908 113
+ 20859 1
+ 1 20859
= 20910 20911
spec 15 10554 3899
spec 20912 5 20913
refl 20906
law 20915
subst 20909 13900 20897 20914 20916
+ 20864 1
+ 112 20910
= 20918 20919
spec 12753 10554 12754
spec 20920 5 20921
subst 20896 20906 20898 20917 20922
subst 20896 20898 20843 20905 20923
refl 20891
law 20925
subst 20895 20890 20843 20924 20926
+ 20865 1
+ 20863 20918
= 20928 20929
* 435 435
* 127 20931
* 17 20932
+ 20933 5
+ 20934 1
+ 20933 8
= 20935 20936
all 20937
spec 23 20841 3899
spec 20938 20842 20939
spec 20930 5 20940
subst 20889 20891 20844 20927 20941
refl 20884
law 20943
subst 20888 20883 20844 20942 20944
+ 20866 1
+ 20860 20928
= 20946 20947
* 17 13184
+ 20949 5
+ 20950 1
+ 20949 8
= 20951 20952
all 20953
spec 23 20838 3899
spec 20954 20854 20955
spec 20948 5 20956
subst 20882 20884 20845 20945 20957
refl 20878
law 20959
subst 20881 20877 20845 20958 20960
+ 20867 1
+ 13218 20946
= 20962 20963
spec 13623 20855 13624
spec 20964 5 20965
subst 20876 20878 20846 20961 20966
refl 20872
law 20968
subst 20875 20871 20846 20967 20969
+ 20868 1
+ 7779 20962
= 20971 20972
spec 14819 20856 14820
spec 20973 5 20974
subst 20870 20872 20847 20970 20975
= 20851 42
= 20850 1
+ 20838 17
+ 64 20979
+ 51 112
* 20980 20981
+ 20860 112
+ 7779 20983
* 20984 2856
= 20985 1
+ 64 13174
+ 20987 20855
+ 7779 13218
+ 20989 1
+ 7779 13247
= 20990 20991
spec 14819 13174 14820
spec 20992 20855 20993
* 64 20981
* 20979 20981
+ 20995 20996
* 7779 2856
* 20983 2856
+ 20998 20999
= 21000 1
+ 20987 20996
+ 20989 20999
= 21003 20990
= 20999 1
+ 20838 20841
+ 21006 20842
+ 20860 20863
+ 21008 1
+ 20860 20894
= 21009 21010
spec 20954 20841 20955
spec 21011 20842 21012
* 20838 20981
* 17 20981
+ 21014 21015
* 20860 2856
* 112 2856
+ 21017 21018
= 21019 1
+ 21006 21015
+ 21008 21018
= 21022 21009
= 21018 1
+ 20270 10554
* 112 51
+ 21026 20859
= 21027 20911
spec 53 17 3899
refl 21025
law 21030
subst 21028 20270 17 21029 21031
* 112 302
+ 21026 324
= 21033 21034
* 127 8
+ 4889 6167
= 21036 21037
all 21038
spec 74 17 3899
spec 21039 51 21040
spec 21035 112 21041
subst 21024 21025 20842 21032 21042
refl 21021
law 21044
subst 21023 21015 20842 21043 21045
+ 1 21018
= 21019 21047
= 21017 1
* 20838 51
* 20838 112
+ 21050 21051
* 20860 51
* 20860 127
+ 21053 21054
= 21055 1
+ 20838 21051
+ 20860 21054
= 21058 20887
= 21054 1
* 10554 112
* 1 21061
* 20859 127
* 5 21063
= 21064 59
* 20859 1
* 112 6167
= 21066 21067
* 4889 1
= 21069 7866
all 21070
spec 86 17 3899
spec 21071 112 21072
spec 21068 112 21073
refl 21062
law 21075
subst 21065 21061 20840 21074 21076
* 20860 1
* 5 21066
= 21078 21079
spec 85 10554 7783
spec 21080 112 21081
subst 21060 21062 20841 21077 21082
refl 21057
law 21084
subst 21059 21051 20841 21083 21085
+ 1 21054
= 21055 21087
spec 53 20838 3899
refl 21052
law 21090
subst 21088 21050 20838 21089 21091
subst 21056 21057 21006 21086 21092
* 20860 302
+ 21053 21078
= 21094 21095
* 20949 8
* 20949 5
* 20949 1
+ 21098 21099
= 21097 21100
all 21101
spec 74 20838 3899
spec 21102 51 21103
spec 21096 112 21104
subst 21049 21052 21006 21093 21105
refl 21016
law 21107
subst 21048 21014 21006 21106 21108
subst 21020 21021 21007 21046 21109
* 20983 1
+ 21078 324
= 21111 21112
* 20950 1
+ 21099 59
= 21114 21115
all 21116
spec 80 20838 3899
spec 21117 17 21118
spec 21113 20981 21119
subst 21005 21016 21007 21110 21120
subst 21005 21007 20855 21013 21121
refl 21002
law 21123
subst 21004 20996 20855 21122 21124
+ 1 20999
= 21000 21126
= 20998 1
* 64 51
+ 21129 13851
* 7779 51
+ 21131 13854
= 21132 1
+ 64 13851
+ 7779 13854
= 21135 13922
refl 21134
law 21137
subst 21136 13851 13174 13892 21138
+ 1 13854
= 21132 21140
spec 53 64 3899
refl 21130
law 21143
subst 21141 21129 64 21142 21144
subst 21133 21134 20987 21139 21145
* 7779 302
+ 21131 7780
= 21147 21148
spec 14783 51 14784
spec 21149 112 21150
subst 21128 21130 20987 21146 21151
refl 20997
law 21153
subst 21127 20995 20987 21152 21154
subst 21001 21002 20988 21125 21155
* 20984 1
+ 7780 21111
= 21157 21158
spec 13904 20979 13905
spec 21159 20981 21160
subst 20986 20997 20988 21156 21161
subst 20986 20988 20857 20994 21162
* 20980 369
* 20984 632
= 21165 21157
= 632 1
+ 112 51
spec 20636 51 20637
= 1 4332
= 4332 1
s 10236
= 20424 193
add0 112
law 21174
refl 21172
law 21176
subst 21173 10236 112 21175 21177
addS 112 0
law 21179
subst 21171 21172 369 21178 21180
refl 21168
law 21182
subst 21170 21168 369 21181 21183
subst 21167 21168 20981 21169 21184
refl 21164
law 21186
subst 21166 369 20981 21185 21187
* 1 632
= 20850 21189
= 20849 1
+ 64 20838
+ 21192 17
+ 7779 20860
+ 21194 1
+ 7779 20887
= 21195 21196
spec 14819 20838 14820
spec 21197 17 21198
= 20849 6709
= 20848 1
* 1 20897
* 5 25
+ 7779 59
= 21203 21204
spec 73 5 20316
spec 21205 10554 21206
= 20848 59
= 20834 1
= 20834 42
= 6167 7773
spec 66 112 3899
spec 21211 17 21212
refl 516
law 21214
subst 21210 419 10554 21213 21215
subst 21209 13900 20897 20914 21216
refl 519
law 21218
subst 21208 516 20897 21217 21219
subst 21201 21202 21192 21207 21220
refl 520
law 21222
subst 21200 519 21192 21221 21223
subst 21191 21193 20980 21199 21224
refl 521
law 21226
subst 21190 520 20980 21225 21227
subst 20978 21164 20982 21188 21228
subst 20978 20982 20857 21163 21229
refl 522
law 21231
subst 20977 521 20857 21230 21232
subst 20853 20858 20847 20976 21233
subst 20852 522 20847 21234 21232
+ 20841 20897
+ 20838 21236
+ 13174 21237
+ 64 21238
+ 17 21239
+ 17 20859
+ 20863 21241
+ 20860 21242
+ 13218 21243
+ 7779 21244
+ 112 21245
= 21246 1
+ 17 21238
+ 64 21248
+ 112 21244
+ 7779 21250
= 21251 13922
= 21250 1
+ 17 21237
+ 13174 21254
+ 112 21243
+ 13218 21256
= 21257 13247
= 21256 1
+ 17 21236
+ 20838 21260
+ 112 21242
+ 20860 21262
= 21263 20887
= 21262 1
+ 20841 20898
+ 112 21241
+ 20863 21267
= 21268 20894
refl 21266
law 21270
subst 21269 20898 20843 20905 21271
+ 112 20894
+ 20863 113
= 21273 21274
spec 20902 20841 20903
spec 21275 20897 21276
subst 21265 21266 20844 21272 21277
refl 21261
law 21279
subst 21264 21260 20844 21278 21280
+ 112 20887
+ 20860 113
= 21282 21283
spec 20902 20838 20903
spec 21284 21236 21285
subst 21259 21261 20845 21281 21286
refl 21255
law 21288
subst 21258 21254 20845 21287 21289
+ 112 13247
+ 13218 113
= 21291 21292
spec 20902 13174 20903
spec 21293 21237 21294
subst 21253 21255 20846 21290 21295
refl 21249
law 21297
subst 21252 21248 20846 21296 21298
+ 112 13922
+ 7779 113
= 21300 21301
spec 20902 64 20903
spec 21302 21238 21303
subst 21247 21249 20847 21299 21304
= 20836 113
= 20835 1
+ 1 10575
+ 51 21308
* 21309 20897
+ 5 7061
+ 51 21311
* 21312 21241
= 21313 1
+ 13174 21006
+ 64 21315
+ 20897 21316
+ 13218 21008
+ 7779 21318
+ 21241 21319
= 21320 1
+ 20841 10554
+ 20838 21322
+ 13174 21323
+ 64 21324
+ 5 21325
+ 20863 20859
+ 20860 21327
+ 13218 21328
+ 7779 21329
+ 17 21330
= 21331 1
+ 5 21324
+ 64 21333
+ 17 21329
+ 7779 21335
= 21336 13922
= 21335 1
+ 5 21323
+ 13174 21339
+ 17 21328
+ 13218 21341
= 21342 13247
= 21341 1
+ 5 21322
+ 20838 21345
+ 17 21327
+ 20860 21347
= 21348 20887
+ 17 20894
+ 20863 25
= 21350 21351
spec 20491 20841 20492
spec 21352 10554 21353
refl 21346
law 21355
subst 21349 21345 21236 21354 21356
+ 17 20887
+ 20860 25
= 21358 21359
spec 20491 20838 20492
spec 21360 21322 21361
subst 21344 21346 21237 21357 21362
refl 21340
law 21364
subst 21343 21339 21237 21363 21365
+ 17 13247
+ 13218 25
= 21367 21368
spec 20491 13174 20492
spec 21369 21323 21370
subst 21338 21340 21238 21366 21371
refl 21334
law 21373
subst 21337 21333 21238 21372 21374
+ 17 13922
+ 7779 25
= 21376 21377
spec 20491 64 20492
spec 21378 21324 21379
subst 21332 21334 21239 21375 21380
+ 10554 21316
+ 5 21382
+ 20859 21319
+ 17 21384
= 21385 25
= 21384 1
+ 10554 21315
+ 64 21388
+ 20859 21318
+ 7779 21390
= 21391 13922
= 21390 1
+ 10554 21006
+ 13174 21394
+ 20859 21008
+ 13218 21396
= 21397 13247
= 21396 1
+ 10554 20841
+ 20838 21400
+ 20859 20863
+ 20860 21402
= 21403 20887
spec 20912 20841 20913
refl 21401
law 21406
subst 21404 21400 21322 21405 21407
+ 20859 20887
+ 20860 20910
= 21409 21410
+ 13184 8
+ 13184 1
+ 5 21413
= 21412 21414
all 21415
spec 34 10554 3899
spec 21416 20838 21417
spec 21411 20841 21418
subst 21399 21401 21323 21408 21419
refl 21395
law 21421
subst 21398 21394 21323 21420 21422
+ 20859 13247
+ 13218 20910
= 21424 21425
spec 21416 13174 21417
spec 21426 21006 21427
subst 21393 21395 21324 21423 21428
refl 21389
law 21430
subst 21392 21388 21324 21429 21431
+ 20859 13922
+ 7779 20910
= 21433 21434
spec 21416 64 21417
spec 21435 21315 21436
subst 21387 21389 21325 21432 21437
refl 21383
law 21439
subst 21386 21382 21325 21438 21440
+ 21241 1
+ 17 20910
= 21442 21443
spec 20176 10554 20177
spec 21444 21316 21445
subst 21321 21383 21326 21441 21446
subst 21321 21326 21239 21381 21447
* 51 20897
* 21308 20897
+ 21449 21450
* 51 21241
* 21311 21241
+ 21452 21453
= 21454 1
+ 20897 21450
+ 21241 21453
= 21457 21442
= 21453 1
+ 13174 20841
+ 21192 21460
+ 13218 20863
+ 21194 21462
= 21463 1
+ 20838 21460
+ 64 21465
+ 20860 21462
+ 7779 21467
= 21468 13922
+ 20860 13247
+ 13218 20887
= 21470 21471
+ 20949 1
+ 5 21473
= 20952 21474
all 21475
spec 34 20838 3899
spec 21476 13174 21477
spec 21472 20841 21478
refl 21466
law 21480
subst 21469 21465 21315 21479 21481
spec 21197 21460 21198
subst 21464 21466 21316 21482 21483
* 10575 20897
+ 21202 21485
* 5 21241
* 7061 21241
+ 21487 21488
= 21489 1
+ 21192 21485
+ 21194 21488
= 21492 21195
= 21488 1
* 10575 5
* 10575 10554
+ 21495 21496
* 7061 17
* 7061 20859
+ 21498 21499
= 21500 1
+ 13174 21496
+ 13218 21499
= 21503 13247
= 21499 1
* 112 10554
* 1 21506
* 127 20859
* 5 21508
= 21509 59
= 21508 1
* 419 112
* 3172 127
= 21513 7773
refl 21512
law 21515
subst 21514 419 10554 21213 21516
= 1 21513
* 3172 1
* 127 324
= 21519 21520
spec 13666 17 13667
spec 21521 112 21522
subst 21518 21512 21506 21523 21516
subst 21511 21512 21061 21517 21524
subst 21511 21061 20840 21074 21525
refl 21507
law 21527
subst 21510 21506 20840 21526 21528
= 7062 7807
spec 85 112 7783
spec 21530 10554 21531
subst 21505 21507 20841 21529 21532
refl 21502
law 21534
subst 21504 21496 20841 21533 21535
+ 1 21499
= 21500 21537
= 21498 1
* 1 148
* 5 146
= 21541 59
spec 21211 5 21212
refl 21540
law 21544
subst 21542 148 13173 21543 21545
spec 21530 5 21531
subst 21539 21540 13174 21546 21547
refl 21497
law 21549
subst 21538 21495 13174 21548 21550
subst 21501 21502 21460 21536 21551
* 7061 25
+ 21498 7062
= 21553 21554
* 7511 8
+ 7512 7816
= 21556 21557
all 21558
spec 74 10575 3899
spec 21559 5 21560
spec 21555 10554 21561
subst 21494 21497 21460 21552 21562
refl 21491
law 21564
subst 21493 21485 21460 21563 21565
+ 1 21488
= 21489 21567
refl 21486
law 21569
subst 21568 21202 21192 21207 21570
subst 21490 21491 21461 21566 21571
* 21311 1
+ 59 7062
= 21573 21574
spec 79 10575 20341
spec 21575 20897 21576
subst 21459 21486 21461 21572 21577
subst 21459 21461 21316 21484 21578
refl 21456
law 21580
subst 21458 21450 21316 21579 21581
+ 1 21453
= 21454 21583
= 21452 1
* 51 10554
+ 233 21586
* 51 20859
+ 12614 21588
= 21589 1
+ 5 21586
+ 17 21588
= 21592 25
spec 56 10554 3899
refl 21591
law 21595
subst 21593 21586 10554 21594 21596
+ 1 21588
= 21589 21598
refl 21587
law 21600
subst 21599 233 5 13986 21601
subst 21590 21591 20897 21597 21602
* 51 25
+ 12614 55
= 21604 21605
spec 13828 5 13829
spec 21606 10554 21607
subst 21585 21587 20897 21603 21608
refl 21451
law 21610
subst 21584 21449 20897 21609 21611
subst 21455 21456 21317 21582 21612
* 21312 1
+ 55 21573
= 21614 21615
spec 12678 21308 12679
spec 21616 20897 21617
subst 21314 21451 21317 21613 21618
subst 21314 21317 21239 21448 21619
* 21309 516
* 21312 20834
= 21622 21614
refl 21621
law 21624
subst 21623 516 20897 21217 21625
* 1 20834
= 20835 21627
= 737 1
+ 21308 51
+ 21311 51
= 21631 1
+ 51 10575
+ 1 21633
+ 5 302
= 21635 4455
spec 34 1 3899
spec 33 51 21637
spec 21636 10575 21638
+ 10575 51
+ 1 21640
+ 7061 51
+ 5 21642
= 21643 8
+ 7061 1
+ 1 7061
= 21645 21646
spec 15 10575 3899
spec 21647 51 21648
refl 21641
law 21650
subst 21644 21640 21633 21649 21651
+ 21311 1
+ 5 21645
= 21653 21654
spec 22 10575 20217
spec 21655 51 21656
subst 21632 21641 21634 21652 21657
subst 21632 21634 21309 21639 21658
s 21308
= 1 21631
+ 21308 0
s 21662
+ 21311 0
s 21664
= 21665 193
add0 21308
law 21667
refl 21663
law 21669
subst 21666 21662 21308 21668 21670
addS 21308 0
law 21672
subst 21632 21663 21660 21671 21673
refl 21630
law 21675
subst 21661 21630 21660 21674 21676
= 737 193
= 639 1
* 20981 1
* 2856 5
= 21681 1
+ 55 324
+ 233 4889
= 21684 1
+ 1 324
+ 5 4889
= 21687 8
spec 21211 1 21212
refl 21686
law 21690
subst 21688 324 10575 21689 21691
+ 1 4889
= 21684 21693
refl 21683
law 21695
subst 21694 55 1 14362 21696
subst 21685 21686 21308 21692 21697
* 2856 1
+ 55 6167
= 21699 21700
spec 12678 112 12679
spec 21701 1 21702
subst 21682 21683 21308 21698 21703
= 639 64
refl 374
law 21706
subst 21705 369 20981 21185 21707
subst 21679 21680 21308 21704 21708
refl 515
law 21710
subst 21678 374 21308 21709 21711
subst 21629 21660 21630 21677 21712
subst 21629 21630 21309 21659 21713
refl 517
law 21715
subst 21628 515 21309 21714 21716
subst 21307 21621 21310 21626 21717
subst 21307 21310 21239 21620 21718
refl 518
law 21720
subst 21306 517 21239 21719 21721
subst 20837 21240 20847 21305 21722
subst 20837 20847 522 21235 21723
gen 21724
gen 21725
gen 21726
gen 21727
mp 527 20833 21728
intro 21729
imp 494 19662
all 21731
imp 21732 89
all 21733
imp 21734 89
imp 204 21735
all 21736
spec 21736 1 3899
spec 92 1 3899
mp 92 21738 21739
intro 21740
imp 373 19662
all 21742
imp 21743 89
all 21744
imp 21745 89
imp 450 21746
imp 21736 21747
all 21748
imp 1230 505
all 21750
imp 21751 89
all 21752
imp 21753 89
imp 97 21754
ind 21736
* 6 112
s 21757
* 21758 1
* 253 0
s 21760
= 21759 21761
imp 21762 89
all 21763
imp 21764 89
imp 1230 21765
all 21766
spec 21752 0 3899
spec 181 1 3899
imp 97 186
imp 251 21770
all 16647
spec 125 193 3899
spec 21772 0 21773
spec 21771 1 21774
mp 1230 21775 3899
mp 97 21776 8222
mp 180 21769 21777
intro 21778
dne 21779
intro 21780
gen 21781
mp 21767 21768 21782
intro 21783
intro 21784
mp 21755 21756 21785
spec 18912 5 18913
mp 102 21787 18915
mp 450 21788 3899
mp 204 3899 21789
* 18408 17
s 21791
= 19672 21792
imp 21793 89
all 21794
imp 21795 89
imp 10043 21796
all 21797
imp 21798 89
all 21799
imp 21800 89
* 455 5
= 21802 19859
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
all 21807
* 585 5
= 21809 19870
imp 21810 89
all 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 2422 21816
imp 9862 21817
imp 18406 21818
imp 18399 21819
imp 17989 18456
imp 315 21821
all 21822
* 756 5
s 19895
= 21824 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 450 21832
imp 6884 21833
imp 21823 21834
imp 18452 21835
all 21836
= 59 761
imp 21838 89
all 21839
imp 21840 89
imp 434 21841
imp 315 21842
all 21843
* 789 5
* 17721 1
s 21846
= 21845 21847
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
imp 450 21854
imp 446 21855
imp 21844 21856
imp 2855 21857
all 21858
all 21859
spec 471 112 3899
spec 21860 17 21861
spec 21837 17 21862
spec 21820 5 21863
mp 430 21864 3899
mp 442 21865 3899
spec 92 17 3899
mp 9806 21866 21867
mp 811 21868 3899
= 7 634
imp 21870 89
all 21871
imp 21872 89
* 20000 17
s 21874
= 20028 21875
imp 21876 89
all 21877
imp 21878 89
imp 21873 21879
all 21880
imp 21881 89
all 21882
imp 21883 89
= 7 844
imp 21885 89
all 21886
imp 21887 89
* 18665 1
* 18696 17
s 21890
= 21889 21891
imp 21892 89
all 21893
imp 21894 89
imp 21888 21895
all 21896
imp 21897 89
all 21898
imp 21899 89
* 127 21875
+ 21901 17
* 20000 21902
s 21903
= 20028 21904
imp 21905 89
all 21906
imp 21907 89
imp 21873 21908
all 21909
* 17 19859
+ 21911 1
spec 21898 21912 3899
* 789 1
= 21914 5
imp 21915 89
all 21916
imp 21917 89
s 20101
* 19721 21919
* 112 21919
+ 21921 5
* 18408 21922
s 21923
= 1 21904
* 20000 1
s 21926
* 127 21927
+ 21928 1
* 20000 21929
s 21930
* 20002 21927
= 21931 21932
* 18696 1
s 21934
* 5 21935
+ 21936 1
* 18696 21937
s 21938
* 18696 5
s 21940
* 21941 21935
= 21939 21942
all 21943
spec 482 18408 3899
spec 21944 112 21945
spec 21933 5 21946
refl 21924
law 21948
subst 21925 21924 21920 21947 21949
imp 7514 89
* 20002 21875
= 20028 21952
imp 21953 89
all 21954
imp 21955 89
* 18696 435
s 21957
= 21914 21958
imp 21959 89
all 21960
imp 21961 89
* 21958 5
= 21914 21963
imp 21964 89
all 21965
imp 21966 89
imp 21962 21967
= 19952 17
imp 21969 89
all 21970
imp 21971 89
= 19952 69
imp 21973 89
all 21974
imp 21975 89
imp 21972 21976
all 21977
* 193 583
s 21979
spec 335 21980 3899
spec 21978 19721 21981
spec 21968 21919 21982
= 21889 21958
imp 21984 89
all 21985
imp 21986 89
imp 2674 21987
spec 21988 1 3899
spec 209 127 19613
spec 338 1 3899
spec 337 127 21991
mp 21873 21992 3899
mp 6729 21990 21993
mp 21951 21994 3899
mp 2588 21989 21995
mp 20032 21983 21996
mp 21956 3899 21997
intro 21998
* 18696 112
s 22000
* 21958 22001
= 21889 22002
imp 22003 89
all 22004
imp 22005 89
subst 6169 1 127 3899 6280
* 844 761
s 22008
* 22009 1
= 22010 5
imp 22011 89
all 22012
imp 22013 89
* 21919 19721
= 1 21952
* 20002 1
* 1 20002
= 22017 22018
spec 66 19721 3899
spec 22019 21919 22020
refl 21920
law 22022
subst 22016 21920 22015 22021 22023
* 17691 1
= 22025 21875
imp 22026 89
all 22027
imp 22028 89
= 22010 22001
imp 22030 89
all 22031
imp 22032 89
* 22001 5
= 22010 22034
imp 22035 89
all 22036
imp 22037 89
imp 22033 22038
* 938 794
s 22040
* 22041 1
= 22042 17
imp 22043 89
all 22044
imp 22045 89
= 22042 69
imp 22047 89
all 22048
imp 22049 89
imp 22046 22050
all 22051
spec 335 17662 3899
spec 22052 21919 22053
spec 22039 19721 22054
* 17662 17
= 22056 21919
spec 22027 17 3899
mp 22057 22058 3899
intro 22059
mp 22029 22055 22060
subst 22014 22015 21920 22024 22061
subst 22006 127 1 22007 22062
mp 21956 3899 22063
intro 22064
mp 21951 21999 22065
intro 22066
dne 22067
subst 21918 21920 21924 21950 22068
intro 22069
gen 22070
mp 21910 21913 22071
intro 22072
mp 21900 3899 22073
intro 22074
gen 22075
mp 21805 3899 22076
intro 22077
dne 22078
mp 21884 3899 22079
intro 22080
gen 22081
mp 21808 21869 22082
intro 22083
dne 22084
mp 21801 3899 22085
intro 22086
gen 22087
mp 21734 21790 22088
intro 22089
dne 22090
intro 22091
intro 22092
gen 22093
mp 21749 21786 22094
mp 21737 21741 22095
intro 22096
intro 22097
gen 22098
gen 22099
mp 514 21730 22100
intro 22101
s 148
* 17 22103
+ 22104 5
* 112 22105
s 22106
= 22107 1
* 17 17
* 5 22109
* 1 22110
+ 7789 7779
+ 22111 22112
+ 51 22113
s 419
* 22115 22103
= 1 22116
= 22116 1
+ 51 7779
+ 51 7789
* 22119 22120
+ 51 10554
+ 51 13173
* 22122 22123
= 22124 1
+ 22111 7779
+ 22120 22126
* 5 20840
+ 22128 10554
+ 22123 22129
= 22130 1
+ 7789 22126
+ 51 22132
+ 13173 22129
+ 51 22134
= 22135 302
+ 22128 1
+ 13173 22137
+ 13173 1
+ 22128 22139
= 22138 22140
+ 13217 8
+ 13217 1
+ 5 22143
= 22142 22144
all 22145
spec 34 7789 3899
spec 22146 22111 22147
spec 22141 7779 22148
refl 22133
law 22150
subst 22136 22132 22113 22149 22151
+ 22123 1
+ 51 22139
= 22153 22154
spec 4457 7789 4458
spec 22155 22126 22156
subst 22131 22133 22114 22152 22157
* 51 22120
* 7779 22120
+ 22159 22160
* 51 22123
* 10554 22123
+ 22162 22163
= 22164 1
+ 22120 22160
+ 22123 22163
= 22167 22153
= 22163 1
+ 7779 22111
+ 10554 1
+ 1 10554
= 22171 22172
spec 15 7779 3899
spec 22173 22111 22174
* 7779 7789
+ 21131 22176
* 10554 51
* 10554 13173
+ 22178 22179
= 22180 1
+ 7779 22176
+ 10554 22179
= 22183 22171
= 22179 1
* 1 22109
* 5 22186
* 5 20839
* 17 22188
= 22189 1
* 64 22109
spec 7782 22109 7784
* 59 22109
* 69 20839
* 1 20839
= 22194 22195
refl 22193
law 22197
subst 22196 59 64 7792 22198
= 1 22194
spec 84 22109 7802
subst 22200 22193 22187 22201 22198
subst 22190 22193 22191 22199 22202
subst 22190 22191 22111 22192 22203
* 17 7789
* 5 22205
* 112 13173
* 17 22207
= 22208 70
= 22207 1
* 7789 17
* 13173 1
* 5 324
= 22212 22213
spec 85 17 7783
spec 22214 17 22215
* 70 17
* 148 112
= 22218 10575
spec 10598 1 10599
refl 22217
law 22221
subst 22219 70 7789 22220 22222
= 1 22218
spec 21071 1 21072
spec 7799 17 22225
subst 22224 22217 22205 22226 22222
subst 22210 22217 22211 22223 22227
subst 22210 22211 22186 22216 22228
refl 22206
law 22230
subst 22209 22205 22186 22229 22231
spec 10609 7789 10610
subst 22185 22206 22187 22232 22233
subst 22185 22187 22111 22204 22234
refl 22182
law 22236
subst 22184 22176 22111 22235 22237
+ 1 22179
= 22180 22239
spec 53 7779 3899
refl 22177
law 22242
subst 22240 21131 7779 22241 22243
subst 22181 22182 22170 22238 22244
* 10554 302
+ 22178 10607
= 22246 22247
* 20859 8
* 20859 5
+ 22250 21066
= 22249 22251
all 22252
spec 74 7779 3899
spec 22253 51 22254
spec 22248 7789 22255
subst 22169 22177 22170 22245 22256
subst 22169 22170 22126 22175 22257
refl 22166
law 22259
subst 22168 22160 22126 22258 22260
+ 1 22163
= 22164 22262
= 22162 1
* 51 51
* 51 7789
+ 22265 22266
* 51 13173
+ 22265 22268
= 22269 1
+ 51 22266
+ 51 22268
= 22272 302
spec 56 7789 3899
refl 22271
law 22275
subst 22273 22266 7789 22274 22276
+ 1 22268
= 22269 22278
spec 56 51 3899
refl 22267
law 22281
subst 22279 22265 51 22280 22282
subst 22270 22271 22120 22277 22283
* 51 302
+ 22265 55
= 22285 22286
spec 13828 51 13829
spec 22287 7789 22288
subst 22264 22267 22120 22284 22289
refl 22161
law 22291
subst 22263 22159 22120 22290 22292
subst 22165 22166 22127 22261 22293
* 22122 1
+ 55 10607
= 22295 22296
spec 12678 7779 12679
spec 22297 22120 22298
subst 22125 22161 22127 22294 22299
subst 22125 22127 22114 22158 22300
* 22119 473
* 22122 22103
= 22303 22295
= 22103 1
+ 7789 51
+ 1 13173
= 22139 22307
spec 15 7789 3899
spec 22308 51 22309
s 7789
+ 13173 51
= 1 22312
= 22312 1
+ 7789 0
s 22315
+ 13173 0
s 22317
= 22318 193
add0 7789
law 22320
refl 22316
law 22322
subst 22319 22315 7789 22321 22323
addS 7789 0
law 22325
subst 22314 22316 22311 22324 22326
refl 22306
law 22328
subst 22313 22306 22311 22327 22329
= 22103 193
refl 473
law 22332
subst 22331 70 7789 22220 22333
subst 22305 22311 22306 22330 22334
subst 22305 22306 22120 22310 22335
refl 22302
law 22337
subst 22304 473 22120 22336 22338
* 1 22103
= 22116 22340
= 22115 1
+ 7779 51
spec 22173 51 22174
s 7779
+ 10554 51
= 1 22346
= 22346 1
+ 7779 0
s 22349
+ 10554 0
s 22351
= 22352 193
add0 7779
law 22354
refl 22350
law 22356
subst 22353 22349 7779 22355 22357
addS 7779 0
law 22359
subst 22348 22350 22345 22358 22360
refl 22343
law 22362
subst 22347 22343 22345 22361 22363
= 22115 193
refl 478
law 22366
subst 22365 69 7779 10600 22367
subst 22342 22345 22343 22364 22368
subst 22342 22343 22119 22344 22369
refl 479
law 22371
subst 22341 478 22119 22370 22372
subst 22118 22302 22121 22339 22373
subst 22118 22121 22114 22301 22374
subst 22117 479 22114 22375 22372
+ 22113 51
+ 13173 10554
+ 22128 22378
+ 22379 51
= 22380 1
+ 51 22112
+ 22111 22382
+ 22128 302
+ 51 22137
= 22384 22385
* 17 20862
+ 22387 8
+ 22387 1
+ 5 22389
= 22388 22390
all 22391
spec 34 22111 3899
spec 22392 51 22393
spec 22386 22112 22394
+ 22112 51
+ 22111 22396
+ 22378 51
+ 22128 22398
= 22399 22137
= 22398 1
+ 7789 22119
+ 13173 302
= 22403 22154
spec 22146 51 22147
spec 22404 7779 22405
+ 7789 22343
+ 13173 22346
= 22408 22139
refl 22407
law 22410
subst 22409 22343 22119 22344 22411
+ 22378 1
+ 13173 22171
= 22413 22414
+ 13217 5
+ 22416 1
= 22417 22142
all 22418
spec 23 7789 3899
spec 22419 7779 22420
spec 22415 51 22421
subst 22401 22407 22402 22412 22422
subst 22401 22402 22382 22406 22423
refl 22397
law 22425
subst 22400 22396 22382 22424 22426
+ 22379 1
+ 22128 22413
= 22428 22429
+ 22387 5
+ 22431 1
= 22432 22388
all 22433
spec 23 22111 3899
spec 22434 22112 22435
spec 22430 51 22436
subst 22381 22397 22383 22427 22437
subst 22381 22383 22114 22395 22438
s 22113
= 1 22380
+ 22113 0
s 22442
+ 22379 0
s 22444
= 22445 193
add0 22113
law 22447
refl 22443
law 22449
subst 22446 22442 22113 22448 22450
addS 22113 0
law 22452
subst 22381 22443 22440 22451 22453
refl 22377
law 22455
subst 22441 22377 22440 22454 22456
= 22107 193
= 22106 1
* 1 7779
+ 22460 5
+ 1 22461
* 17 22462
* 5 10554
+ 22464 17
+ 5 22465
* 112 22466
= 22467 1
* 17 22461
+ 70 22469
* 112 22465
+ 148 22471
= 22472 1
+ 7789 22469
+ 13173 22471
= 22475 22139
= 22471 1
* 17 22460
+ 22478 69
* 112 22464
+ 22480 419
= 22481 1
+ 22111 69
+ 22128 419
= 22484 22137
refl 22483
law 22486
subst 22485 69 7779 10600 22487
+ 1 419
= 22481 22489
= 22480 1
* 17 7779
* 1 22492
* 5 21506
= 22494 59
= 21506 1
* 7779 17
spec 10609 17 10610
* 69 17
= 21512 10575
refl 22499
law 22501
subst 22500 69 7779 10600 22502
= 1 21512
* 419 1
* 112 70
= 22505 22506
spec 21071 5 21072
spec 22507 17 22508
subst 22504 22499 22492 22509 22502
subst 22496 22499 22497 22503 22510
subst 22496 22497 22110 22498 22511
refl 22493
law 22513
subst 22495 22492 22110 22512 22514
* 7789 7779
spec 22214 7779 22215
* 70 7779
* 148 10554
= 22519 20838
refl 22518
law 22521
subst 22520 70 7789 22220 22522
= 1 22519
spec 7799 7779 22225
subst 22524 22518 22478 22525 22522
subst 22491 22518 22516 22523 22526
subst 22491 22516 22493 22517 22527
subst 22491 22493 22111 22515 22528
refl 22479
law 22530
subst 22490 22478 22111 22529 22531
subst 22482 22483 22126 22488 22532
+ 22464 1
* 112 22534
+ 22480 324
= 22535 22536
spec 21039 22460 21040
spec 22537 5 22538
subst 22477 22479 22126 22533 22539
refl 22474
law 22541
subst 22476 22469 22126 22540 22542
+ 1 22471
= 22472 22544
refl 22470
law 22546
subst 22545 70 7789 22220 22547
subst 22473 22474 22132 22543 22548
spec 21039 1 21040
spec 14343 22461 22550
subst 22468 22470 22132 22549 22551
subst 22468 22132 22113 22149 22552
= 22106 324
= 22105 1
+ 22461 1
+ 22465 5
= 22557 1
+ 22460 13
+ 22464 8
+ 5 22534
= 22560 22561
* 17 20859
+ 22563 8
+ 22563 1
+ 5 22565
= 22564 22566
all 22567
spec 34 22460 3899
spec 22568 1 22569
spec 22562 5 22570
+ 22460 8
+ 22464 18
= 22573 22534
refl 22572
law 22575
subst 22574 8 13 20449 22576
+ 22465 1
+ 22464 25
= 22578 22579
+ 22563 5
+ 22581 1
= 22582 22564
all 22583
spec 23 22460 3899
spec 22584 5 22585
spec 22580 1 22586
subst 22558 22572 22559 22577 22587
subst 22558 22559 22462 22571 22588
= 22105 13
= 22104 1
* 5 22120
* 17 22123
= 22593 1
+ 5 22460
spec 19635 22460 19636
* 5 7789
+ 10442 22597
* 17 13173
+ 20270 22599
= 22600 1
+ 5 22597
+ 17 22599
= 22603 25
= 22599 1
* 64 17
spec 7782 17 7784
* 69 112
= 22608 10575
refl 7184
law 22610
subst 22609 59 64 7792 22611
= 1 22608
spec 84 17 7802
subst 22613 7184 22597 22614 22611
subst 22605 7184 22606 22612 22615
subst 22605 22606 22460 22607 22616
refl 22602
law 22618
subst 22604 22597 22460 22617 22619
+ 1 22599
= 22600 22621
refl 22598
law 22623
subst 22622 10442 5 20288 22624
subst 22601 22602 22595 22620 22625
spec 20295 7789 20296
subst 22594 22598 22595 22626 22627
subst 22594 22595 22461 22596 22628
= 22104 70
refl 474
law 22631
subst 22630 473 22120 22336 22632
subst 22591 22592 22461 22629 22633
refl 475
law 22635
subst 22590 474 22461 22634 22636
subst 22555 22556 22462 22589 22637
refl 476
law 22639
subst 22554 475 22462 22638 22640
subst 22459 22463 22113 22553 22641
refl 477
law 22643
subst 22458 476 22113 22642 22644
subst 22108 22440 22377 22457 22645
subst 22108 22377 22114 22439 22646
subst 22108 22114 479 22376 22647
gen 22648
gen 22649
gen 22650
mp 483 22102 22651
intro 22652
* 17052 5
* 17662 1
s 22655
= 22654 22656
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
= 58 435
imp 22664 89
all 22665
spec 18405 193 3899
spec 306 1 3899
mp 306 22667 22668
imp 706 186
imp 6590 22670
spec 21772 17 21773
spec 22671 112 22672
+ 193 5
= 22674 17
spec 492 5 3899
+ 6 17
= 22677 1
+ 51 13
+ 168 5
= 1 22680
= 22680 1
+ 3165 5
= 22683 1
+ 51 18
= 22685 302
refl 4455
law 22687
subst 22686 8 13 20449 22688
+ 3165 1
+ 51 25
= 22690 22691
spec 4457 5 4458
spec 22692 1 22693
subst 22684 4455 22679 22689 22694
= 22680 13
= 168 1
+ 5 51
spec 19635 51 19636
+ 17 51
= 1 22700
= 22700 1
s 6967
s 10228
= 22704 193
refl 22703
law 22706
subst 22705 6967 5 10437 22707
addS 5 0
law 22709
subst 22702 22703 6 22708 22710
refl 22698
law 22712
subst 22701 22698 6 22711 22713
subst 22697 22698 2997 22699 22714
refl 7
law 22716
subst 22696 6 2997 22715 22717
subst 22682 4454 22679 22695 22718
subst 22681 7 22679 22719 22717
+ 302 5
spec 4457 1 4458
spec 4456 5 22722
= 22677 42
= 6 1
+ 1 51
spec 15 1 3899
spec 14 51 22727
= 1 22698
= 22698 1
s 6959
= 22703 193
refl 22731
law 22733
subst 22732 6959 1 6974 22734
addS 1 0
law 22736
subst 22730 22731 193 22735 22737
refl 22726
law 22739
subst 22729 22726 193 22738 22740
subst 22725 22726 302 22728 22741
refl 22674
law 22743
subst 22724 193 302 22742 22744
subst 22678 22721 22679 22723 22745
subst 22678 22679 7 22720 22746
subst 22678 7 17 3899 22747
mp 22675 22676 22748
intro 22749
mp 494 22673 22750
mp 1770 22751 3899
mp 2422 22669 22752
* 18551 5
s 22025
= 22754 22755
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
* 17052 1
* 17051 17051
* 17051 22764
s 22765
= 22763 22766
imp 22767 89
all 22768
= 302 17051
imp 22770 89
all 22771
imp 22772 89
spec 417 451 3899
spec 11344 435 11345
mp 11334 22775 11347
mp 18452 22776 3899
mp 22773 22774 22777
* 634 761
s 22779
* 22780 5
s 22010
= 22781 22782
imp 22783 89
all 22784
imp 22785 89
imp 22786 89
all 22787
imp 22788 89
* 632 17
* 632 18550
* 22790 22791
+ 22792 5
* 18551 22793
= 22794 22755
imp 22795 89
all 22796
imp 22797 89
* 369 17051
* 4356 22799
+ 22800 1
spec 22787 22801 3899
* 17052 22801
* 17662 22800
s 22804
= 22803 22805
spec 22796 22800 3899
= 22794 1
* 17052 22800
+ 22809 22763
* 18551 22792
+ 22811 22754
= 22812 1
+ 22809 22766
* 18550 18550
* 18550 22815
s 22816
+ 22811 22817
= 22818 1
* 584 22800
s 22820
+ 22809 22821
* 17600 22792
s 22823
+ 22811 22824
= 22825 1
+ 17052 584
* 22827 22800
s 22828
+ 18551 17600
* 22830 22792
s 22831
* 1 22792
s 22833
= 22832 22834
= 1 17691
= 17691 1
+ 369 168
* 22838 583
s 22839
+ 632 369
* 22841 590
s 22842
= 22843 1
+ 17051 584
s 22845
= 1 22830
+ 18551 1
+ 18550 1
s 22849
= 22848 22850
spec 11 17051 3899
spec 22851 584 22852
refl 22827
law 22854
subst 22847 22827 22846 22853 22855
= 22843 193
* 22841 1
+ 642 374
= 22858 22859
+ 634 5
* 22861 1
+ 11473 59
= 22862 22863
all 22864
spec 80 369 3899
spec 22865 168 22866
spec 22860 583 22867
refl 22840
law 22869
subst 22857 22839 22845 22868 22870
subst 22844 22846 22827 22856 22871
s 11144
= 17691 22873
s 1455
= 1 22841
addS 369 17
law 22877
refl 22838
law 22879
subst 22876 22838 22875 22878 22880
= 634 193
+ 632 112
= 1 22883
refl 1455
law 22885
subst 22884 1455 127 3899 22886
refl 632
law 22888
subst 22882 127 1455 22887 22889
subst 20423 22875 22838 22881 22890
refl 17662
law 22892
subst 22874 632 22838 22891 22893
subst 22837 22840 22827 22872 22894
subst 22836 17662 22827 22895 22893
refl 22829
law 22897
subst 22835 22827 17662 22896 22898
+ 22809 22820
s 22900
+ 22811 22823
s 22902
= 22903 193
= 1 22831
* 22830 1
* 18551 1
* 17600 1
+ 22907 22908
= 22906 22909
+ 22780 5
* 22911 1
* 22780 1
+ 22913 59
= 22912 22914
all 22915
spec 80 17052 3899
spec 22916 584 22917
spec 22910 22800 22918
refl 22828
law 22920
subst 22905 22828 22900 22919 22921
refl 22901
law 22923
subst 22904 22900 22828 22922 22924
addS 22809 22820
law 22926
subst 22826 22901 22829 22925 22927
subst 22826 22829 22805 22899 22928
+ 22811 193
= 22818 22930
= 1 22823
= 22823 1
* 168 4356
* 583 22799
* 22934 22935
* 590 22791
* 1 22937
= 22938 22816
* 369 22790
= 1 22940
= 22940 1
* 369 267
* 632 16816
= 22944 642
refl 22943
law 22946
subst 22945 267 583 3899 22947
+ 22464 13173
+ 7779 22949
+ 5 22950
= 1 22944
= 22944 1
+ 5 7779
* 20981 22954
* 2856 20842
= 22956 1
+ 22954 22949
+ 20842 1
+ 17 22171
= 22959 22960
spec 20176 7779 20177
spec 22961 22949 22962
* 51 22954
* 112 22954
+ 22964 22965
* 51 20842
* 127 20842
+ 22967 22968
= 22969 1
+ 22954 22965
+ 20842 22968
= 22972 22959
= 22968 1
+ 13173 22464
+ 1 13217
= 22143 22976
spec 15 13173 3899
spec 22977 22464 22978
* 112 7779
+ 148 22980
* 127 10554
+ 146 22982
= 22983 1
+ 13173 22980
+ 13217 22982
= 22986 22143
= 22982 1
* 5 419
* 17 3172
= 22990 70
refl 22989
law 22992
subst 22991 419 10554 21213 22993
* 13173 17
* 13217 1
* 17 6167
= 22996 22997
spec 7800 112 7801
spec 22998 17 22999
* 148 17
* 146 112
= 23002 10575
refl 23001
law 23004
subst 23003 148 13173 21543 23005
= 1 23002
* 146 1
* 127 70
= 23008 23009
spec 13666 5 13667
spec 23010 17 23011
subst 23007 23001 22980 23012 23005
subst 22988 23001 22995 23006 23013
subst 22988 22995 22989 23000 23014
subst 22988 22989 22464 22994 23015
refl 22985
law 23017
subst 22987 22980 22464 23016 23018
+ 1 22982
= 22983 23020
refl 22981
law 23022
subst 23021 148 13173 21543 23023
subst 22984 22985 22975 23019 23024
* 127 25
+ 146 6167
= 23026 23027
* 435 8
+ 4137 7510
= 23029 23030
all 23031
spec 74 112 3899
spec 23032 5 23033
spec 23028 7779 23034
subst 22974 22981 22975 23025 23035
subst 22974 22975 22949 22979 23036
refl 22971
law 23038
subst 22973 22965 22949 23037 23039
+ 1 22968
= 22969 23041
= 22967 1
* 51 7779
+ 233 23044
+ 12614 21586
= 23046 1
+ 5 23044
+ 17 21586
= 23049 25
spec 56 7779 3899
refl 23048
law 23052
subst 23050 23044 7779 23051 23053
+ 1 21586
= 23046 23055
refl 23045
law 23057
subst 23056 233 5 13986 23058
subst 23047 23048 22954 23054 23059
spec 21606 7779 21607
subst 23043 23045 22954 23060 23061
refl 22966
law 23063
subst 23042 22964 22954 23062 23064
subst 22970 22971 22958 23040 23065
spec 21701 22954 21702
subst 22957 22966 22958 23066 23067
subst 22957 22958 22951 22963 23068
* 20981 267
* 2856 16816
= 23071 21699
= 16816 1
* 3165 5
* 20981 17
= 23075 1
+ 233 69
+ 12614 419
= 23078 1
+ 5 69
+ 17 419
= 23081 25
refl 23080
law 23083
subst 23082 69 7779 10600 23084
= 23078 22489
refl 23077
law 23087
subst 23086 233 5 13986 23088
subst 23079 23080 22954 23085 23089
= 21680 21683
spec 12678 17 12679
spec 23091 5 23092
subst 23076 23077 22954 23090 23093
= 16816 7789
= 369 1
spec 18100 51 18101
= 1 21168
= 21168 1
= 21172 193
add0 17
law 23101
refl 22704
law 23103
subst 23100 10228 17 23102 23104
addS 17 0
law 23106
subst 23099 22704 168 23105 23107
refl 22700
law 23109
subst 23098 22700 168 23108 23110
subst 23096 22700 3165 23097 23111
refl 267
law 23113
subst 23095 168 3165 23112 23114
subst 23073 23074 22954 23094 23115
refl 23070
law 23117
subst 23072 267 22954 23116 23118
* 1 16816
= 22944 23120
subst 23121 369 20981 21185 22947
subst 22953 23070 22955 23119 23122
subst 22953 22955 22951 23069 23123
subst 22952 22943 22951 23124 22947
+ 5 13173
* 3165 23126
+ 17 13217
* 20981 23128
= 23129 1
+ 7779 22464
+ 23126 23131
+ 10554 22563
+ 23128 23133
= 23134 1
+ 13173 23131
+ 5 23136
+ 13217 23133
+ 17 23138
= 23139 25
= 23138 1
+ 7779 22975
+ 13217 22563
+ 10554 23143
= 23144 22171
refl 23142
law 23146
subst 23145 22975 22949 22979 23147
+ 13217 22171
+ 10554 22143
= 23149 23150
+ 13175 8
+ 13175 1
+ 5 23153
= 23152 23154
all 23155
spec 34 13173 3899
spec 23156 7779 23157
spec 23151 22464 23158
subst 23141 23142 22950 23148 23159
refl 23137
law 23161
subst 23140 23136 22950 23160 23162
+ 23128 1
+ 17 22143
= 23164 23165
spec 20176 13173 20177
spec 23166 23131 23167
subst 23135 23137 22951 23163 23168
* 51 23126
* 17 23126
+ 23170 23171
* 51 23128
* 112 23128
+ 23173 23174
= 23175 1
+ 23126 23171
+ 23128 23174
= 23178 23164
= 23174 1
+ 69 22599
* 112 13217
+ 419 23182
= 23183 1
+ 7779 22599
+ 10554 23182
= 23186 22171
= 23182 1
* 7779 112
spec 10609 112 10610
* 419 127
= 23191 7773
refl 22608
law 23193
subst 23192 69 7779 10600 23194
= 1 23191
spec 22507 112 22508
subst 23196 22608 22599 23197 23194
subst 23188 22608 23189 23195 23198
subst 23188 23189 22464 23190 23199
refl 23185
law 23201
subst 23187 22599 22464 23200 23202
+ 1 23182
= 23183 23204
refl 23181
law 23206
subst 23205 69 7779 10600 23207
subst 23184 23185 23131 23203 23208
* 112 25
+ 419 324
= 23210 23211
spec 21039 5 21040
spec 23212 13173 23213
subst 23180 23181 23131 23209 23214
refl 23177
law 23216
subst 23179 23171 23131 23215 23217
+ 1 23174
= 23175 23219
= 23173 1
+ 233 22268
* 51 13217
+ 12614 23223
= 23224 1
+ 5 22268
+ 17 23223
= 23227 25
spec 56 13173 3899
refl 23226
law 23230
subst 23228 22268 13173 23229 23231
+ 1 23223
= 23224 23233
refl 23222
law 23235
subst 23234 233 5 13986 23236
subst 23225 23226 23126 23232 23237
spec 21606 13173 21607
subst 23221 23222 23126 23238 23239
refl 23172
law 23241
subst 23220 23170 23126 23240 23242
subst 23176 23177 23132 23218 23243
spec 23091 23126 23092
subst 23130 23172 23132 23244 23245
subst 23130 23132 22951 23169 23246
* 3165 4356
* 20981 22790
= 23249 21680
= 22790 1
* 20981 5
* 2856 17
= 23253 1
+ 233 148
+ 12614 146
= 23256 1
+ 5 148
+ 17 146
= 23259 25
refl 23258
law 23261
subst 23260 148 13173 21543 23262
+ 1 146
= 23256 23264
refl 23255
law 23266
subst 23265 233 5 13986 23267
subst 23257 23258 23126 23263 23268
spec 21701 5 21702
subst 23254 23255 23126 23269 23270
= 22790 7789
refl 4356
law 23273
subst 23272 369 20981 21185 23274
subst 23251 23252 23126 23271 23275
refl 23248
law 23277
subst 23250 4356 23126 23276 23278
* 1 22790
= 22940 23280
refl 22934
law 23282
subst 23281 168 3165 23112 23283
subst 22942 23248 23127 23279 23284
subst 22942 23127 22951 23247 23285
subst 22942 22951 22943 23125 23286
subst 22942 22943 17051 22948 23287
subst 22941 22934 17051 23288 23283
* 18550 1
= 23290 22816
= 1 22937
= 22937 1
* 583 369
* 23294 17051
* 590 632
* 23296 18550
* 1 18550
= 23297 23298
spec 11158 369 11159
refl 23295
law 23301
subst 23299 23294 17051 23300 23302
= 1 23297
* 23296 1
* 590 642
= 23305 23306
spec 11188 369 11189
spec 23307 17051 23308
subst 23304 23295 22935 23309 23302
subst 23293 23295 22764 23303 23310
refl 22935
law 23312
subst 23292 22935 22764 23311 23313
refl 22765
law 23315
subst 23291 22764 22935 23314 23316
subst 22939 17051 22934 23289 23317
* 22790 1
* 17600 23319
* 22940 10539
= 23320 23321
* 17646 59
* 639 14199
= 23323 23324
all 23325
* 12589 59
* 1376 70
= 23327 23328
all 23329
all 23330
spec 425 168 3899
spec 23331 583 23332
spec 23326 4356 23333
spec 23322 22799 23334
subst 22933 22936 22765 23318 23335
refl 22820
law 23337
subst 22932 22820 22765 23336 23338
refl 22814
law 23340
subst 22931 22765 22820 23339 23341
subst 22819 22822 22805 22929 23342
+ 22811 1
= 22812 23344
refl 22810
law 23346
subst 23345 22763 22766 3899 23347
subst 22813 22814 22805 23343 23348
+ 22792 1
* 18551 23350
+ 22811 22907
= 23351 23352
* 22780 8
+ 22781 22913
= 23354 23355
all 23356
spec 74 17052 3899
spec 23357 22800 23358
spec 23353 1 23359
subst 22808 22810 22805 23349 23360
mp 22806 22807 23361
intro 23362
mp 22798 22802 23363
intro 23364
mp 22789 3899 23365
intro 23366
gen 23367
mp 22769 22778 23368
intro 23369
dne 23370
mp 22762 3899 23371
intro 23372
gen 23373
mp 22666 22753 23374
intro 23375
dne 23376
mp 22663 3899 23377
intro 23378
gen 23379
mp 449 3899 23380
intro 23381
dne 23382
intro 23383
intro 23384
intro 23385
intro 23386
gen 23387
gen 23388
gen 23389
gen 23390
mp 472 22653 23391
intro 23392
* 3172 69
= 23394 1
* 112 83
* 112 69
* 127 23397
= 23398 1
* 112 7781
* 146 148
= 1 23401
spec 23010 70 23011
refl 421
law 23404
subst 23402 421 23400 23403 23405
= 23398 6167
= 23397 1
* 17 148
= 1 23409
= 23409 1
= 23409 70
refl 7781
law 23413
subst 23412 70 7789 22220 23414
subst 23411 22597 22460 22617 23415
subst 23410 7781 22460 23416 23414
* 17 64
= 22980 1
* 1 69
= 22989 59
refl 23420
law 23422
subst 23421 69 7779 10600 23423
* 7789 5
spec 22214 5 22215
= 23001 7789
refl 7096
law 23428
subst 23427 70 7789 22220 23429
= 1 23001
spec 7799 5 22225
subst 23431 7096 23418 23432 23429
subst 23419 7096 23425 23430 23433
subst 23419 23425 23420 23426 23434
subst 23419 23420 22460 23424 23435
= 23397 324
refl 83
law 23438
subst 23437 59 64 7792 23439
subst 23408 23418 22460 23436 23440
subst 23408 22460 7781 23417 23441
refl 23396
law 23443
subst 23407 83 7781 23442 23444
subst 23399 23400 421 23406 23445
spec 21521 59 21522
subst 23395 23396 421 23446 23447
gen 23448
gen 23449
gen 23450
gen 23451
mp 426 23393 23452
intro 23453
spec 408 1 3899
mp 315 23455 3899
* 17 22109
s 23457
= 1403 23458
imp 23459 89
all 23460
imp 23461 89
s 59
* 6 23463
= 23464 412
spec 23460 23463 3899
s 64
* 193 23467
* 1 1
* 1 23469
s 23470
= 23468 23471
subst 6104 5 193 3899 6165
* 6 5
s 23474
* 17288 23475
= 23476 1
+ 23469 23470
+ 23469 23478
+ 23469 23479
+ 1 23480
+ 1 23481
+ 1 23482
+ 51 23483
+ 51 23484
* 193 193
* 193 23486
s 23487
* 6 6
* 6 23489
s 23490
= 1 23491
= 23491 1
+ 23484 51
+ 410 411
+ 410 23495
+ 410 23496
+ 5 23497
+ 5 23498
+ 5 23499
+ 51 23500
+ 23501 51
= 23502 1
+ 23483 51
+ 51 23504
+ 23500 51
+ 51 23506
= 23507 302
= 23506 1
+ 51 23482
+ 1 23510
spec 21636 23482 21638
+ 23482 51
+ 1 23513
+ 23499 51
+ 5 23515
= 23516 8
= 23515 1
+ 51 23481
+ 1 23519
spec 21636 23481 21638
+ 23481 51
+ 1 23522
+ 23498 51
+ 5 23524
= 23525 8
= 23524 1
+ 51 23480
+ 1 23528
spec 21636 23480 21638
+ 23480 51
+ 1 23531
+ 23497 51
+ 5 23533
= 23534 8
= 23533 1
+ 51 23479
+ 23469 23537
+ 410 302
+ 410 1
+ 51 23540
= 23539 23541
+ 22109 8
+ 22109 1
+ 5 23544
= 23543 23545
all 23546
spec 34 23469 3899
spec 23547 51 23548
spec 23542 23479 23549
+ 23479 51
+ 23469 23551
+ 23496 51
+ 410 23553
= 23554 23540
= 23553 1
+ 51 23478
+ 23469 23557
spec 23542 23478 23549
+ 23478 51
+ 23469 23560
+ 23495 51
+ 410 23562
= 23563 23540
= 23562 1
+ 51 23470
+ 23469 23566
spec 23542 23470 23549
+ 23470 51
+ 23469 23569
+ 411 51
+ 410 23571
= 23572 23540
+ 411 1
+ 1 411
= 23574 23575
spec 15 23470 3899
spec 23576 51 23577
refl 23570
law 23579
subst 23573 23569 23566 23578 23580
+ 23495 1
+ 410 23574
= 23582 23583
+ 22109 5
+ 23585 1
= 23586 23543
all 23587
spec 23 23469 3899
spec 23588 23470 23589
spec 23584 51 23590
subst 23565 23570 23567 23581 23591
subst 23565 23567 23557 23568 23592
refl 23561
law 23594
subst 23564 23560 23557 23593 23595
+ 23496 1
+ 410 23582
= 23597 23598
spec 23588 23478 23589
spec 23599 51 23600
subst 23556 23561 23558 23596 23601
subst 23556 23558 23537 23559 23602
refl 23552
law 23604
subst 23555 23551 23537 23603 23605
+ 23497 1
+ 410 23597
= 23607 23608
spec 23588 23479 23589
spec 23609 51 23610
subst 23536 23552 23538 23606 23611
subst 23536 23538 23528 23550 23612
refl 23532
law 23614
subst 23535 23531 23528 23613 23615
+ 23498 1
+ 5 23607
= 23617 23618
spec 22 23480 20217
spec 23619 51 23620
subst 23527 23532 23529 23616 23621
subst 23527 23529 23519 23530 23622
refl 23523
law 23624
subst 23526 23522 23519 23623 23625
+ 23499 1
+ 5 23617
= 23627 23628
spec 22 23481 20217
spec 23629 51 23630
subst 23518 23523 23520 23626 23631
subst 23518 23520 23510 23521 23632
refl 23514
law 23634
subst 23517 23513 23510 23633 23635
+ 23500 1
+ 5 23627
= 23637 23638
spec 22 23482 20217
spec 23639 51 23640
subst 23509 23514 23511 23636 23641
subst 23509 23511 23484 23512 23642
refl 23505
law 23644
subst 23508 23504 23484 23643 23645
+ 23501 1
+ 51 23637
= 23647 23648
spec 4457 23483 4458
spec 23649 51 23650
subst 23503 23505 23485 23646 23651
s 23484
= 1 23502
+ 23484 0
s 23655
+ 23501 0
s 23657
= 23658 193
add0 23484
law 23660
refl 23656
law 23662
subst 23659 23655 23484 23661 23663
addS 23484 0
law 23665
subst 23503 23656 23653 23664 23666
refl 23494
law 23668
subst 23654 23494 23653 23667 23669
= 23491 193
= 23490 1
+ 1 23469
+ 1 23673
+ 51 23674
* 302 23675
+ 5 410
+ 5 23677
+ 51 23678
* 2997 23679
= 23680 1
+ 1 23479
+ 23675 23682
+ 5 23496
+ 23679 23684
= 23685 1
+ 23674 23682
+ 51 23687
+ 23678 23684
+ 51 23689
= 23690 302
= 23689 1
+ 23673 23682
+ 1 23693
+ 23677 23684
+ 5 23695
= 23696 8
= 23695 1
+ 23469 23682
+ 1 23699
+ 410 23684
+ 5 23701
= 23702 8
+ 410 8
+ 5 23540
= 23704 23705
spec 23547 1 23548
spec 23706 23479 23707
refl 23700
law 23709
subst 23703 23699 23481 23708 23710
+ 23677 1
= 23712 23705
spec 22 23469 20217
spec 23713 23682 23714
subst 23698 23700 23482 23711 23715
refl 23694
law 23717
subst 23697 23693 23482 23716 23718
+ 23678 1
+ 5 23712
= 23720 23721
spec 22 23673 20217
spec 23722 23682 23723
subst 23692 23694 23483 23719 23724
refl 23688
law 23726
subst 23691 23687 23483 23725 23727
+ 23679 1
+ 51 23720
= 23729 23730
spec 4457 23674 4458
spec 23731 23682 23732
subst 23686 23688 23484 23728 23733
* 51 23675
* 1 23675
+ 23735 23736
* 51 23679
* 5 23679
+ 23738 23739
= 23740 1
+ 23675 23736
+ 23679 23739
= 23743 23729
= 23739 1
* 1 23674
+ 52 23746
* 5 23678
+ 10442 23748
= 23749 1
+ 1 23746
+ 5 23748
= 23752 8
= 23748 1
* 1 23673
+ 23469 23755
* 5 23677
+ 410 23757
= 23758 23540
* 5 8
+ 410 59
= 23760 23761
spec 73 1 20316
spec 23762 23469 23763
refl 23756
law 23765
subst 23759 23755 23478 23764 23766
spec 23762 23673 23763
subst 23754 23756 23479 23767 23768
refl 23751
law 23770
subst 23753 23746 23479 23769 23771
+ 1 23748
= 23749 23773
refl 23747
law 23775
subst 23774 52 1 10445 23776
subst 23750 23751 23682 23772 23777
spec 20330 23674 20331
subst 23745 23747 23682 23778 23779
refl 23742
law 23781
subst 23744 23736 23682 23780 23782
+ 1 23739
= 23740 23784
= 23738 1
* 51 23674
+ 22265 23787
* 51 23678
+ 22265 23789
= 23790 1
+ 51 23787
+ 51 23789
= 23793 302
= 23789 1
* 51 23673
+ 55 23796
* 51 23677
+ 233 23798
= 23799 1
+ 1 23796
+ 5 23798
= 23802 8
= 23798 1
* 51 23469
+ 55 23805
* 51 410
+ 233 23807
= 23808 1
+ 1 23805
+ 5 23807
= 23811 8
spec 56 23469 3899
refl 23810
law 23814
subst 23812 23805 23469 23813 23815
+ 1 23807
= 23808 23817
refl 23806
law 23819
subst 23818 55 1 14362 23820
subst 23809 23810 23673 23816 23821
spec 13828 1 13829
spec 13827 23469 23823
subst 23804 23806 23673 23822 23824
refl 23801
law 23826
subst 23803 23796 23673 23825 23827
+ 1 23798
= 23799 23829
refl 23797
law 23831
subst 23830 55 1 14362 23832
subst 23800 23801 23674 23828 23833
spec 13827 23673 23823
subst 23795 23797 23674 23834 23835
refl 23792
law 23837
subst 23794 23787 23674 23836 23838
+ 1 23789
= 23790 23840
refl 23788
law 23842
subst 23841 22265 51 22280 23843
subst 23791 23792 23675 23839 23844
spec 22287 23674 22288
subst 23786 23788 23675 23845 23846
refl 23737
law 23848
subst 23785 23735 23675 23847 23849
subst 23741 23742 23683 23783 23850
spec 12678 1 12679
spec 12677 23675 23852
subst 23681 23737 23683 23851 23853
subst 23681 23683 23484 23734 23854
* 302 23486
* 2997 23489
= 23857 12675
= 23489 1
* 302 302
* 2997 2997
= 23861 1
+ 302 23673
spec 4456 23673 22722
* 1 302
+ 22285 23865
* 51 2997
* 5 2997
+ 23867 23868
= 23869 1
+ 302 23865
+ 2997 23868
= 23872 4454
= 23868 1
+ 52 23469
+ 10442 410
+ 1 410
= 23876 23877
refl 23875
law 23879
subst 23878 52 1 10445 23880
spec 20330 1 20331
subst 23874 23875 23673 23881 23882
refl 23871
law 23884
subst 23873 23865 23673 23883 23885
+ 1 23868
= 23869 23887
= 23867 1
+ 22265 233
= 23890 1
+ 51 55
+ 51 233
= 23893 302
refl 23892
law 23895
subst 23894 55 1 14362 23896
+ 1 233
= 23890 23898
refl 22286
law 23900
subst 23899 22265 51 22280 23901
subst 23891 23892 302 23897 23902
spec 22287 1 22288
subst 23889 22286 302 23903 23904
refl 23866
law 23906
subst 23888 22285 302 23905 23907
subst 23870 23871 23863 23886 23908
spec 12677 302 23852
subst 23862 23866 23863 23909 23910
subst 23862 23863 23675 23864 23911
* 302 193
* 2997 6
= 23914 12675
refl 23913
law 23916
subst 23915 193 302 22742 23917
* 1 6
= 23489 23919
refl 23486
law 23921
subst 23920 193 302 22742 23922
subst 23859 23913 23860 23918 23923
subst 23859 23860 23675 23912 23924
refl 23856
law 23926
subst 23858 23486 23675 23925 23927
* 1 23489
= 23490 23929
refl 23487
law 23931
subst 23930 193 302 22742 23932
subst 23672 23856 23676 23928 23933
subst 23672 23676 23484 23855 23934
refl 23488
law 23936
subst 23671 23487 23484 23935 23937
subst 23493 23653 23494 23670 23938
subst 23493 23494 23485 23652 23939
subst 23492 23488 23485 23940 23937
+ 51 302
+ 51 23673
* 23942 23943
+ 51 2997
+ 51 23677
* 23945 23946
= 23947 1
+ 1 23682
+ 51 23949
+ 23943 23950
+ 5 23684
+ 51 23952
+ 23946 23953
= 23954 1
+ 23673 23950
+ 51 23956
+ 23677 23953
+ 51 23958
= 23959 302
= 23958 1
+ 23469 23950
+ 1 23962
+ 410 23953
+ 5 23964
= 23965 8
= 23964 1
+ 23469 23949
+ 51 23968
+ 410 23952
+ 51 23970
= 23971 302
= 23970 1
spec 23706 23682 23707
subst 23973 23700 23482 23711 23974
refl 23969
law 23976
subst 23972 23968 23482 23975 23977
spec 23542 23949 23549
subst 23967 23969 23510 23978 23979
refl 23963
law 23981
subst 23966 23962 23510 23980 23982
spec 23713 23950 23714
subst 23961 23963 23511 23983 23984
subst 23961 23511 23484 23512 23985
refl 23957
law 23987
subst 23960 23956 23484 23986 23988
+ 23946 1
+ 51 23712
= 23990 23991
spec 4457 23673 4458
spec 23992 23950 23993
subst 23955 23957 23485 23989 23994
* 51 23943
* 302 23943
+ 23996 23997
* 51 23946
* 2997 23946
+ 23999 24000
= 24001 1
+ 23943 23997
+ 23946 24000
= 24004 23990
= 24000 1
+ 1 23478
+ 23943 24007
+ 5 23495
+ 23946 24009
= 24010 1
+ 23673 24007
+ 51 24012
+ 23677 24009
+ 51 24014
= 24015 302
= 24014 1
+ 23469 24007
+ 1 24018
+ 410 24009
+ 5 24020
= 24021 8
spec 23706 23478 23707
refl 24019
law 24024
subst 24022 24018 23682 24023 24025
spec 23713 24007 23714
subst 24017 24019 23949 24026 24027
refl 24013
law 24029
subst 24016 24012 23949 24028 24030
spec 23992 24007 23993
subst 24011 24013 23950 24031 24032
* 1 23943
+ 23996 24034
* 5 23946
+ 23999 24036
= 24037 1
+ 23943 24034
+ 23946 24036
= 24040 23990
= 24036 1
+ 52 23755
+ 10442 23757
= 24044 1
+ 1 23755
+ 5 23757
= 24047 8
refl 24046
law 24049
subst 24048 23755 23478 23764 24050
+ 1 23757
= 24044 24052
refl 24043
law 24054
subst 24053 52 1 10445 24055
subst 24045 24046 24007 24051 24056
spec 20330 23673 20331
subst 24042 24043 24007 24057 24058
refl 24039
law 24060
subst 24041 24034 24007 24059 24061
+ 1 24036
= 24037 24063
= 23999 1
+ 22265 23796
+ 22265 23798
= 24067 1
+ 51 23796
+ 51 23798
= 24070 302
refl 24069
law 24072
subst 24071 23796 23673 23825 24073
= 24067 23829
refl 24066
law 24076
subst 24075 22265 51 22280 24077
subst 24068 24069 23943 24074 24078
spec 22287 23673 22288
subst 24065 24066 23943 24079 24080
refl 24035
law 24082
subst 24064 23996 23943 24081 24083
subst 24038 24039 24008 24062 24084
spec 12677 23943 23852
subst 24006 24035 24008 24085 24086
subst 24006 24008 23950 24033 24087
refl 24003
law 24089
subst 24005 23997 23950 24088 24090
+ 1 24000
= 24001 24092
refl 23998
law 24094
subst 24093 23996 23943 24081 24095
subst 24002 24003 23951 24091 24096
* 23945 1
+ 55 12675
= 24098 24099
spec 12678 302 12679
spec 24100 23943 24101
subst 23948 23998 23951 24097 24102
subst 23948 23951 23485 23995 24103
* 193 1
s 24105
* 23942 24106
* 23945 23475
= 24108 24098
= 23475 1
+ 23673 51
+ 23677 51
= 24112 1
+ 51 23469
+ 1 24114
spec 21636 23469 21638
+ 23469 51
+ 1 24117
+ 410 51
+ 5 24119
= 24120 8
= 23540 23877
spec 15 23469 3899
spec 24122 51 24123
refl 24118
law 24125
subst 24121 24117 24114 24124 24126
spec 23713 51 23714
subst 24113 24118 24115 24127 24128
subst 24113 24115 23943 24116 24129
s 23673
= 1 24112
+ 23673 0
s 24133
+ 23677 0
s 24135
= 24136 193
add0 23673
law 24138
refl 24134
law 24140
subst 24137 24133 23673 24139 24141
addS 23673 0
law 24143
subst 24113 24134 24131 24142 24144
refl 24111
law 24146
subst 24132 24111 24131 24145 24147
= 23475 193
= 23474 1
* 302 1
* 2997 5
= 24152 1
+ 55 23469
+ 233 410
= 24155 23877
refl 24154
law 24157
subst 24156 55 1 14362 24158
spec 12677 1 23852
subst 24153 24154 23673 24159 24160
= 23474 64
refl 24105
law 24163
subst 24162 193 302 22742 24164
subst 24150 24151 23673 24161 24165
refl 24106
law 24167
subst 24149 24105 23673 24166 24168
subst 24110 24131 24111 24148 24169
subst 24110 24111 23943 24130 24170
refl 24107
law 24172
subst 24109 24106 23943 24171 24173
* 1 23475
= 23476 24175
s 193
= 17288 1
+ 302 51
+ 2997 51
= 24180 1
+ 51 22726
+ 51 22698
= 24183 302
refl 24182
law 24185
subst 24184 22726 302 22728 24186
spec 4456 51 22722
subst 24181 24182 23942 24187 24188
s 302
= 1 24180
+ 302 0
s 24192
+ 2997 0
s 24194
= 24195 193
add0 302
law 24197
refl 24193
law 24199
subst 24196 24192 302 24198 24200
addS 302 0
law 24202
subst 24181 24193 24190 24201 24203
refl 24179
law 24205
subst 24191 24179 24190 24204 24206
= 17288 193
refl 24177
law 24209
subst 24208 193 302 22742 24210
subst 24178 24190 24179 24207 24211
subst 24178 24179 23942 24189 24212
* 24177 24106
refl 24214
law 24215
subst 24176 24177 23942 24213 24216
subst 23477 24107 23944 24174 24217
subst 23477 23944 23485 24104 24218
subst 23477 23485 23488 23941 24219
subst 23472 193 5 23473 24220
mp 23465 23466 24221
intro 24222
mp 23462 3899 24223
intro 24224
gen 24225
mp 196 23456 24226
intro 24227
dne 24228
intro 24229
gen 24230
mp 418 23454 24231
intro 24232
spec 10470 1 10471
mp 315 24234 3899
mp 8216 24235 8256
intro 24236
mp 192 8268 24237
intro 24238
gen 24239
mp 409 24233 24240
intro 24241
imp 396 89
all 24243
= 18933 17
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
imp 687 24249
imp 24250 89
imp 24251 89
all 24252
imp 24253 89
* 193 5
spec 386 24255 3899
spec 24254 17 24256
imp 695 89
all 24258
imp 24259 89
spec 24258 1 3899
imp 18940 695
* 452 1
+ 24263 5
= 24264 583
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 16781 24269
imp 24270 89
imp 24271 16790
all 24272
= 389 590
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 257 24278
imp 24279 89
= 590 259
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 257 24285
imp 24286 89
imp 24280 24287
all 24288
all 24289
spec 400 112 3899
spec 24290 17 24291
spec 24273 5 24292
spec 24262 1 24293
mp 396 24294 3899
mp 266 24261 24295
intro 24296
mp 24260 3899 24297
intro 24298
gen 24299
mp 24244 24257 24300
intro 24301
dne 24302
gen 24303
gen 24304
gen 24305
mp 407 24242 24306
intro 24307
mp 395 3899 19079
intro 24309
dne 24310
mp 257 3899 24311
mp 393 3899 3899
intro 24313
intro 24314
mp 395 3899 24315
intro 24316
dne 24317
spec 535 1 3899
= 1 19092
subst 24320 389 127 3899 19100
subst 6102 389 259 19101 24321
mp 260 24319 24322
intro 24323
mp 537 3899 24324
intro 24325
gen 24326
mp 392 24318 24327
intro 24328
dne 24329
mp 263 24312 24330
intro 24331
intro 24332
gen 24333
gen 24334
gen 24335
gen 24336
mp 401 24308 24337
intro 24338
= 375 168
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
imp 373 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 385 24349
all 24350
= 7 168
imp 24352 89
all 24353
imp 24354 89
+ 1403 5
= 24356 0
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 24355 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
ind 385
+ 58 0
= 24368 0
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 306 24373
imp 24374 89
spec 24364 0 3899
mp 306 3899 22668
* 193 0
+ 24378 0
= 24379 0
spec 24370 0 3899
* 6 0
+ 24382 0
= 24383 1
mul0 193
law 24385
add0 24378
law 24387
subst 24384 24378 0 24386 24388
mp 24380 24381 24389
intro 24390
mp 24372 24377 24391
intro 24392
mp 24375 24376 24393
intro 24394
mp 24366 24367 24395
+ 642 5
= 24397 369
imp 24398 89
all 24399
imp 24400 89
imp 24401 89
imp 10043 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
mp 379 3899 3899
intro 24408
intro 24409
mp 381 3899 24410
intro 24411
dne 24412
+ 11473 5
= 24414 632
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
imp 21873 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
= 6 369
imp 24425 89
= 9080 632
imp 24427 89
all 24428
imp 24429 89
+ 642 168
= 24431 369
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
imp 24430 24436
imp 24437 89
spec 24422 6 3899
imp 22697 89
imp 24440 9150
imp 15813 24441
spec 210 6 3899
spec 24442 369 24443
mp 18286 24444 3899
mp 24426 24445 3899
mp 24430 3899 24446
+ 374 6
= 24448 168
spec 24433 1 3899
+ 639 168
= 24451 1
s 375
s 19122
= 24454 193
refl 24453
law 24456
subst 24455 375 17 3899 24457
addS 374 5
law 24459
subst 24452 24453 168 24458 24460
mp 24449 24450 24461
intro 24462
mp 24435 24447 24463
intro 24464
mp 24438 24439 24465
intro 24466
mp 24424 3899 24467
intro 24468
+ 642 0
= 24470 369
imp 24471 89
all 24472
imp 24473 89
imp 24474 89
imp 11338 24475
imp 24476 89
spec 24422 0 3899
spec 306 112 3899
mp 11338 3899 24479
* 369 193
+ 24481 0
= 24482 168
spec 24472 193 3899
+ 19525 0
= 24485 1
+ 374 369
= 19370 1
+ 64 1
+ 64 168
= 24489 24490
= 1 632
= 1 168
refl 6
law 24494
subst 24493 6 369 3899 24495
refl 369
law 24497
subst 24492 369 6 24496 24498
+ 58 6
refl 24500
law 24501
subst 24491 6 369 24499 24502
subst 24488 24448 168 24461 24503
mulS 369 1
law 24505
add0 24481
law 24507
subst 24486 24481 24487 24506 24508
subst 24486 24487 168 24504 24509
mp 24483 24484 24510
intro 24511
mp 24474 24480 24512
intro 24513
mp 24477 24478 24514
intro 24515
mp 24424 3899 24516
intro 24517
mp 24426 24469 24518
intro 24519
dne 24520
mp 24424 3899 24521
intro 24522
gen 24523
mp 378 24413 24524
intro 24525
dne 24526
intro 24527
mp 381 3899 19261
intro 24529
dne 24530
mp 373 24528 24531
mp 24407 3899 24532
intro 24533
gen 24534
mp 384 3899 24535
intro 24536
dne 24537
intro 24538
gen 24539
mp 24351 24396 24540
gen 24541
mp 387 24339 24542
intro 24543
imp 9155 354
imp 315 24545
all 24546
imp 24547 358
imp 24548 89
imp 24549 89
imp 315 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 366 24555
all 24556
imp 8190 354
imp 315 24558
all 24559
imp 24560 200
imp 24561 89
imp 24562 89
imp 315 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
ind 366
= 59 168
imp 24570 89
all 24571
imp 24572 89
imp 8190 24573
imp 315 24574
all 24575
imp 102 89
imp 24576 24577
imp 24578 89
imp 24579 89
imp 306 24580
imp 24581 89
spec 24566 193 3899
= 302 0
imp 24584 89
all 24585
imp 24586 89
spec 181 0 3899
spec 4422 1 4423
spec 4421 0 24589
mp 315 24590 3899
mp 8190 24591 3899
mp 24587 24588 24592
intro 24593
dne 24594
intro 24595
intro 24596
gen 24597
mp 24576 3899 24598
mp 102 24599 18915
intro 24600
mp 24579 24377 24601
intro 24602
mp 24582 24583 24603
intro 24604
mp 24568 24569 24605
= 8 632
imp 24607 89
all 24608
imp 24609 89
imp 24610 354
imp 315 24611
all 24612
imp 706 89
imp 24613 24614
imp 24615 89
imp 24616 89
imp 315 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
* 5 168
= 302 24623
imp 24624 89
all 24625
imp 24626 89
* 17 369
= 59 24628
imp 24629 89
all 24630
imp 24631 89
imp 9155 24632
imp 315 24633
all 24634
= 113 24623
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 24635 24640
imp 24641 89
imp 24642 89
imp 24627 24643
imp 24644 89
spec 24620 23919 3899
= 302 168
imp 24647 89
all 24648
imp 24649 89
spec 322 1 3899
spec 321 6 24651
mp 315 24652 3899
spec 306 5 3899
mp 24650 24653 24654
mp 24627 3899 24655
imp 24493 89
= 70 112
imp 24658 89
all 24659
imp 24660 89
= 70 148
imp 24662 89
all 24663
imp 24664 89
imp 24661 24665
spec 335 1 3899
spec 334 5 24667
spec 24666 168 24668
imp 434 487
imp 315 24670
spec 24671 1 3899
mp 315 24672 3899
spec 337 17 21991
spec 209 168 19613
mp 9155 24675 3899
mp 24657 24676 3899
mp 373 24674 24677
mp 350 24673 24678
mp 354 24669 24679
mp 24632 3899 24680
intro 24681
= 64 24623
spec 24630 5 3899
= 7789 24628
subst 6169 1 168 3899 6280
* 1 369
= 374 24687
spec 66 168 3899
spec 24688 5 24689
subst 24685 168 1 24686 24690
mp 24683 24684 24691
intro 24692
mp 24632 3899 24693
intro 24694
mp 24657 24682 24695
intro 24696
dne 24697
intro 24698
intro 24699
gen 24700
mp 24635 3899 24701
= 8 24623
imp 24703 89
all 24704
imp 24705 89
spec 18093 1 18094
spec 19760 23919 24707
mp 121 24708 3899
spec 345 1 3899
spec 344 6 24710
mp 24650 24711 24654
mp 24706 24709 24712
mp 24639 24702 24713
intro 24714
mp 24642 24656 24715
intro 24716
mp 24645 24646 24717
intro 24718
intro 24719
mp 121 3899 3899
intro 24721
intro 24722
mp 359 3899 24723
intro 24724
dne 24725
mp 121 24720 24726
intro 24727
mp 357 3899 3899
intro 24729
intro 24730
mp 359 3899 24731
intro 24732
dne 24733
mp 357 24728 24734
intro 24735
mp 360 3899 3899
intro 24737
intro 24738
mp 362 3899 24739
intro 24740
dne 24741
mp 360 24736 24742
intro 24743
mp 362 3899 18251
intro 24745
dne 24746
mp 315 24744 24747
intro 24748
mp 363 24749 3899
mp 24622 3899 24750
intro 24751
gen 24752
mp 365 3899 24753
intro 24754
dne 24755
intro 24756
gen 24757
mp 24557 24606 24758
gen 24759
mp 368 24544 24760
intro 24761
+ 20270 1
= 24763 69
imp 24764 89
all 24765
imp 24766 89
= 25 20270
imp 24768 89
all 24769
imp 24770 89
= 113 21026
imp 24772 89
all 24773
imp 24774 89
+ 21026 1
= 24776 5
imp 24777 89
all 24778
imp 24779 89
imp 24780 121
imp 24775 24781
spec 19761 10442 19762
spec 24782 59 24783
= 5 10442
spec 19616 10442 19617
= 1 20270
refl 10442
law 24788
subst 24787 10442 5 20288 24789
mp 24785 24786 24790
mp 24771 24784 24791
= 24776 148
imp 24793 89
all 24794
imp 24795 89
imp 315 24796
imp 9806 24797
= 147 4889
imp 24799 89
all 24800
imp 24801 89
imp 108 24802
imp 9862 24803
all 24804
+ 7830 1
= 24806 148
imp 24807 89
all 24808
imp 24809 89
imp 108 24810
imp 2730 24811
all 24812
all 24813
spec 157 5 3899
spec 24814 5 24815
spec 24805 51 24816
spec 24798 1 24817
mp 10199 24818 18280
mp 315 24819 3899
mp 24767 24792 24820
intro 24821
gen 24822
gen 24823
mp 346 24762 24824
intro 24825
+ 22700 1
= 24827 22698
imp 24828 89
all 24829
imp 24830 89
= 12750 18
imp 24832 89
all 24833
imp 24834 89
imp 24835 6595
all 24836
spec 166 5 3899
spec 24837 1 24838
spec 164 51 24839
= 169 22698
imp 24841 89
all 24842
imp 24843 89
= 24827 168
imp 24845 89
all 24846
imp 24847 89
+ 21168 1
= 24849 369
imp 24850 89
all 24851
imp 24852 89
= 24849 5
imp 24854 89
all 24855
imp 24856 89
imp 15813 24857
imp 24853 24858
+ 4332 1
= 24860 17
imp 24861 89
all 24862
imp 24863 89
= 24860 5
imp 24865 89
all 24866
imp 24867 89
imp 108 24868
imp 24864 24869
all 24870
spec 125 22698 3899
spec 24871 6 24872
spec 24859 22726 24873
= 22698 6
imp 22702 24857
spec 110 22698 3899
spec 24876 6 24877
subst 24493 6 2997 22715 24495
subst 22702 2997 6 24879 22699
mp 24875 24878 24880
mp 24848 24874 24881
= 7 22698
imp 24883 89
all 24884
imp 24885 89
= 736 168
imp 24887 89
all 24888
imp 24889 89
imp 186 15813
imp 24890 24891
spec 15818 193 15819
spec 24892 22726 24893
mp 173 24894 3899
= 193 22726
imp 22725 186
spec 110 193 3899
spec 24897 22726 24898
subst 22729 22726 302 22728 22740
subst 22725 302 22726 24900 22742
mp 24896 24899 24901
mp 24886 24895 24902
mp 24844 24882 24903
mp 24831 24840 24904
intro 24905
gen 24906
gen 24907
mp 339 24826 24908
intro 24909
= 6167 419
imp 24911 89
all 24912
imp 24913 89
* 112 64
= 24915 69
spec 24912 64 3899
* 127 7779
= 24918 1
* 324 5
* 4889 17
= 24921 7789
refl 24920
law 24923
subst 24922 324 17 3899 24924
= 1 24921
spec 13666 1 13667
spec 21070 5 24927
subst 24926 24920 24915 24928 24924
subst 24919 24920 69 24925 24929
mp 24916 24917 24930
intro 24931
mp 24914 3899 24932
intro 24933
gen 24934
mp 327 3899 24935
intro 24936
dne 24937
intro 24938
gen 24939
gen 24940
gen 24941
mp 336 24910 24942
intro 24943
+ 22265 1
= 24945 69
imp 24946 89
all 24947
imp 24948 89
= 302 22265
imp 24950 89
all 24951
imp 24952 89
= 24945 5
imp 24954 89
all 24955
imp 24956 89
imp 24957 315
imp 24953 24958
spec 4422 22265 4423
spec 24959 59 24960
= 51 22265
= 51 1
imp 24963 315
spec 110 51 3899
spec 24964 22265 24965
= 1 22265
refl 22265
law 24968
subst 24967 22265 51 22280 24969
mp 24962 24966 24970
mp 24953 24961 24971
= 24945 148
imp 24973 89
all 24974
imp 24975 89
imp 315 24976
imp 564 24977
= 19818 4889
imp 24979 89
all 24980
imp 24981 89
imp 108 24982
imp 430 24983
all 24984
spec 19833 5 19834
spec 24985 51 24986
spec 24978 1 24987
mp 311 24988 3899
mp 315 24989 3899
mp 24949 24972 24990
intro 24991
intro 24992
gen 24993
gen 24994
mp 323 24944 24995
intro 24996
imp 97 306
spec 175 0 3899
spec 24998 1 24999
mp 97 25000 8222
gen 25001
mp 307 24997 25002
intro 25003
= 51 240
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 238 25009
imp 25010 89
= 51 259
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
imp 257 25016
imp 25017 89
= 51 278
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
imp 276 25023
imp 25024 89
imp 25018 25025
imp 251 25026
all 25027
all 25028
imp 25011 89
imp 25029 25030
imp 25031 89
imp 25032 89
imp 25011 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
spec 299 51 3899
s 22265
= 232 25040
imp 25041 89
all 25042
imp 25043 89
* 1 25040
+ 25045 51
= 51 25046
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 25044 25051
imp 25052 89
* 168 51
s 25054
= 7 25055
imp 25056 89
all 25057
imp 25058 89
* 1 25055
+ 25060 5
= 51 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
imp 25059 25066
imp 25067 89
* 270 51
s 25069
= 269 25070
imp 25071 89
all 25072
imp 25073 89
* 1 25070
+ 25075 267
= 51 25076
imp 25077 89
all 25078
imp 25079 89
imp 25080 89
imp 25074 25081
imp 25082 89
imp 25068 25083
imp 251 25084
all 25085
all 25086
imp 25053 89
imp 25087 25088
imp 25089 89
imp 25090 89
imp 25053 25091
imp 25092 89
spec 25036 51 3899
+ 231 0
= 25095 25040
spec 25042 0 3899
= 25095 1
+ 51 51
= 1 25040
= 25040 1
= 1 25099
= 25099 1
+ 51 0
s 25104
= 25105 193
refl 25105
law 25107
subst 25106 25104 51 10051 25108
addS 51 0
law 25110
subst 25103 25105 231 25109 25111
refl 25099
law 25113
subst 25102 25099 231 25112 25114
= 25040 193
refl 25040
law 25117
subst 25116 22265 51 22280 25118
subst 25101 231 25099 25115 25119
subst 25100 25040 25099 25120 25118
+ 25099 0
add0 25099
law 25123
= 25095 6959
refl 25095
law 25126
subst 25125 231 25099 25115 25127
subst 25098 25122 25099 25124 25128
subst 25098 25099 25040 25121 25129
mp 25096 25097 25130
intro 25131
mp 25044 3899 25132
* 0 25040
+ 25134 51
= 51 25135
spec 25048 0 3899
= 1 25135
= 25135 1
+ 0 51
spec 3 51 3899
= 25135 22726
= 25134 1
* 0 25099
spec 49 25099 3899
= 25134 48
refl 25134
law 25147
subst 25146 25040 25099 25120 25148
subst 25143 25144 0 25145 25149
refl 25135
law 25151
subst 25142 25134 0 25150 25152
subst 25139 25140 51 25141 25153
subst 25138 25135 51 25154 25152
mp 25136 25137 25155
intro 25156
mp 25050 25133 25157
intro 25158
mp 25053 3899 25159
mp 25087 3899 18329
mp 25053 25161 25159
intro 25162
mp 25090 25160 25163
intro 25164
mp 25093 25094 25165
intro 25166
mp 25038 25039 25167
intro 25168
mp 301 25004 25169
intro 25170
imp 117 89
= 221 220
* 112 193
= 220 25174
imp 25175 9196
imp 1770 25176
= 25174 221
imp 25178 6711
imp 6595 25179
all 25180
spec 226 5 3899
spec 25181 17 25182
spec 25177 1 25183
imp 24614 434
spec 206 17 3899
spec 25185 5 25186
mp 25172 25187 3899
mp 446 25184 25188
* 112 6
= 1 25190
refl 220
law 25192
subst 25191 220 221 3899 25193
mp 25173 25189 25194
subst 6104 5 17 25195 6165
mp 37 3899 25196
intro 25197
= 25174 220
imp 25199 9194
imp 132 25200
* 127 193
= 25202 221
= 127 5
imp 25203 25204
imp 6347 25205
all 25206
spec 226 17 3899
spec 25207 5 25208
spec 25201 1 25209
mp 117 25210 3899
mp 222 25211 3899
mp 37 3899 25212
intro 25213
mp 25172 25198 25214
intro 25215
dne 25216
intro 25217
gen 25218
gen 25219
gen 25220
mp 230 25171 25221
intro 25222
= 23919 0
= 127 128
= 1 10269
refl 10236
law 25227
subst 25226 10236 112 21175 25228
subst 25225 0 1 8256 25229
subst 10547 113 17 3899 25230
intro 25231
= 24489 0
= 13922 0
imp 25234 191
spec 218 64 3899
spec 25235 1 25236
+ 7779 5
= 25238 1
= 1 24623
mulS 1 5
law 25241
refl 23919
law 25243
subst 25240 23919 24489 25242 25244
subst 25239 23919 0 3899 25245
mp 25233 25237 25246
mp 191 25232 25247
intro 25248
+ 25190 23919
+ 25190 0
= 25250 25251
+ 1 24623
= 25253 6959
= 24623 0
imp 25254 25255
+ 1 24628
= 25257 13
= 24628 5
imp 25258 25259
all 25260
spec 46 23919 3899
spec 25261 0 25262
spec 25256 25190 25263
* 127 168
+ 25265 24623
= 25266 1
* 113 6
* 12749 168
= 25269 1
* 17 6
* 112 168
= 25272 1
+ 25265 0
= 1 25274
add0 25190
law 25276
refl 25251
law 25278
subst 25275 25251 25190 25277 25279
= 1 25265
refl 25190
law 25282
subst 25281 25190 25271 3899 25283
subst 25273 25190 25251 25280 25284
* 1 168
= 25269 25286
refl 25268
law 25288
subst 25287 113 17 3899 25289
subst 25270 25271 25251 25285 25290
+ 13173 112
+ 64 25292
+ 1 25293
= 1 25269
* 6709 2997
+ 5 127
* 25297 3165
= 25298 1
+ 1 64
+ 25300 25292
+ 22954 1
+ 5 13922
= 25302 25303
spec 22 64 20217
spec 25304 25292 25305
* 1 2997
* 112 2997
+ 25307 25308
* 5 3165
* 127 3165
+ 25310 25311
= 25312 1
+ 25300 25308
+ 22954 25311
= 25315 25302
= 25311 1
+ 112 13173
spec 20636 13173 20637
+ 21026 148
* 127 51
+ 25321 146
= 25322 1
+ 112 148
+ 127 146
= 25325 128
refl 25324
law 25327
subst 25326 148 13173 21543 25328
= 25322 23264
spec 53 112 3899
refl 25320
law 25332
subst 25330 21026 112 25331 25333
subst 25323 25324 25318 25329 25334
* 127 302
+ 25321 6167
= 25336 25337
spec 23032 51 23033
spec 25338 5 25339
subst 25317 25320 25318 25335 25340
subst 25317 25318 25292 25319 25341
refl 25314
law 25343
subst 25316 25308 25292 25342 25344
+ 1 25311
= 25312 25346
= 25310 1
+ 52 64
+ 10442 7779
+ 1 7779
= 25350 25351
refl 25349
law 25353
subst 25352 52 1 10445 25354
spec 20330 5 20331
subst 25348 25349 25300 25355 25356
refl 25309
law 25358
subst 25347 25307 25300 25357 25359
subst 25313 25314 25301 25345 25360
* 25297 1
+ 59 6167
= 25362 25363
spec 79 112 20341
spec 25364 2997 25365
subst 25299 25309 25301 25361 25366
subst 25299 25301 25294 25306 25367
* 6709 6
* 25297 168
= 25370 25362
refl 25369
law 25372
subst 25371 6 2997 22715 25373
spec 20636 1 20637
subst 25287 113 6709 25375 25289
subst 25270 25369 25296 25374 25376
subst 25270 25296 25294 25368 25377
subst 25295 25268 25294 25378 25289
+ 25292 25300
+ 13217 127
+ 25381 22954
= 25382 1
+ 64 112
+ 1 25384
+ 13173 25385
+ 7779 127
+ 5 25387
+ 13217 25388
= 25389 1
+ 13173 25384
+ 1 25391
+ 13217 25387
+ 5 25393
= 25394 8
+ 13217 13922
+ 7779 22143
= 25396 25397
spec 23156 64 23157
spec 25398 112 25399
refl 25392
law 25401
subst 25395 25391 25293 25400 25402
spec 23156 1 23157
spec 22145 25384 25404
subst 25390 25392 25294 25403 25405
+ 112 25300
+ 13173 25407
+ 127 22954
+ 13217 25409
= 25410 22143
= 25409 1
+ 112 64
+ 1 25413
+ 127 7779
+ 5 25415
= 25416 8
spec 20636 64 20637
refl 25414
law 25419
subst 25417 25413 25384 25418 25420
spec 20657 64 20658
subst 25412 25414 25385 25421 25422
refl 25408
law 25424
subst 25411 25407 25385 25423 25425
+ 25381 1
+ 13217 128
= 25427 25428
+ 13175 5
+ 25430 1
= 25431 23152
all 25432
spec 23 13173 3899
spec 25433 112 25434
spec 25429 25300 25435
subst 25383 25408 25386 25426 25436
subst 25383 25386 25294 25406 25437
+ 25292 23919
+ 25381 24623
= 25440 25427
= 24623 1
= 24623 59
subst 25443 6 2997 22715 25244
subst 25442 25307 25300 25357 25444
refl 25439
law 25446
subst 25441 23919 25300 25445 25447
= 25266 25253
= 25265 1
= 25265 6167
subst 25451 6 2997 22715 25283
subst 25450 25308 25292 25342 25452
refl 25250
law 25454
subst 25449 25190 25292 25453 25455
subst 25267 25439 25380 25448 25456
subst 25267 25380 25294 25438 25457
subst 25267 25294 25268 25379 25458
subst 25267 25268 25251 25291 25459
mp 25252 25264 25460
mp 25224 25249 25461
mp 9194 3899 25462
intro 25463
gen 25464
mp 116 3899 25465
intro 25466
dne 25467
intro 25468
intro 25469
gen 25470
gen 25471
gen 25472
mp 227 25223 25473
intro 25474
+ 5 193
= 25476 0
= 193 0
imp 25477 25478
imp 217 25479
all 25480
= 6959 0
imp 25482 890
ind 217
mp 25483 25484 6980
= 9 0
nz 8
law 25487
s 18
= 25489 1
+ 17 6
= 1 25491
addS 5 1
law 25493
refl 25476
law 25495
subst 25492 25476 9 25494 25496
subst 25490 25476 0 3899 25497
mp 25486 25488 25498
intro 25499
dne 25500
intro 25501
intro 25502
gen 25503
mp 25481 25485 25504
gen 25505
mp 219 25475 25506
intro 25507
spec 17269 1 17270
mp 108 25509 3899
mp 187 25510 3899
mp 186 16649 25511
mp 204 25512 3899
mp 10194 16645 25513
intro 25514
dne 25515
intro 25516
intro 25517
gen 25518
gen 25519
mp 215 25508 25520
intro 25521
spec 1763 1 3899
= 9296 1
= 1 133
refl 135
law 25526
subst 25525 135 17 3899 25527
subst 9217 17 135 25528 9219
= 9296 128
+ 51 6709
+ 112 193
+ 127 6
= 1 25533
= 25533 1
+ 112 302
+ 127 2997
= 25537 1
+ 51 113
+ 51 12749
= 25540 302
refl 25539
law 25542
subst 25541 113 6709 25375 25543
+ 127 302
+ 51 128
= 25545 25546
spec 20648 51 20649
spec 25547 1 25548
subst 25538 25539 25531 25544 25549
= 25533 128
refl 25532
law 25552
subst 25551 193 302 22742 25553
subst 25535 25536 25531 25550 25554
subst 25534 25532 25531 25555 25553
+ 20981 1
+ 2856 5
= 25558 1
+ 2856 1
= 25560 25546
spec 4457 112 4458
spec 25561 1 25562
subst 25559 25539 25531 25544 25563
= 9296 13
refl 736
law 25566
subst 25565 369 20981 21185 25567
subst 25524 25557 25531 25564 25568
subst 25524 25531 25532 25556 25569
subst 25530 193 5 23473 25570
subst 25524 135 17 25529 25571
mp 1728 25523 25572
intro 25573
mp 1765 3899 25574
intro 25575
gen 25576
mp 196 8269 25577
intro 25578
dne 25579
mp 1731 3899 25580
intro 25581
= 112 113
= 1 10236
refl 10228
law 25585
subst 25584 10228 17 23102 25586
subst 25583 0 1 8256 25587
subst 6395 25 5 3899 25588
mp 37 3899 25589
intro 25590
dne 25591
mp 1731 3899 25592
intro 25593
mp 192 25582 25594
intro 25595
dne 25596
mp 1731 3899 25597
intro 25598
gen 25599
mp 107 3899 25600
intro 25601
dne 25602
intro 25603
intro 25604
gen 25605
gen 25606
mp 211 25522 25607
intro 25608
imp 1314 9089
all 25610
imp 206 25611
all 25612
imp 97 89
imp 25614 8190
all 25615
ind 206
mp 97 3899 8222
intro 25618
dne 25619
intro 25620
gen 25621
mp 25616 25617 25622
spec 175 1 3899
spec 174 17 25624
spec 25185 1 3899
= 633 6
imp 25627 89
all 25628
imp 25629 89
imp 706 25630
spec 175 17 3899
spec 25631 1 25632
mp 121 25633 3899
subst 9202 193 5 23473 25634
mp 1731 3899 25635
intro 25636
mp 358 25626 25637
mp 350 25625 25638
subst 24610 193 5 23473 25639
mp 8078 3899 25640
intro 25641
gen 25642
mp 196 8269 25643
intro 25644
dne 25645
mp 9089 3899 25646
intro 25647
spec 97 6 3899
subst 9155 0 1 8256 25649
mp 9089 3899 25650
intro 25651
mp 192 25648 25652
intro 25653
dne 25654
intro 25655
gen 25656
intro 25657
gen 25658
mp 25613 25623 25659
mp 207 25609 25660
intro 25661
imp 25478 89
= 6 193
imp 25664 89
all 25665
imp 25666 89
imp 25663 25667
imp 198 25668
all 25669
imp 890 89
= 0 193
imp 25672 89
all 25673
imp 25674 89
imp 25671 25675
ind 198
mp 890 3899 6979
intro 25678
dne 25679
intro 25680
mp 25676 25677 25681
= 193 193
spec 25665 1 3899
refl 193
law 25685
mp 25683 25684 25686
intro 25687
intro 25688
intro 25689
gen 25690
mp 25670 25682 25691
mp 199 25662 25692
intro 25693
spec 110 1 3899
spec 109 5 25695
subst 6104 5 1 3899 6165
mp 6169 25696 25697
mp 204 16650 25698
mp 10194 16645 25699
intro 25700
intro 25701
gen 25702
gen 25703
mp 190 25694 25704
intro 25705
nz 1
law 25707
= 25476 6967
+ 1 6
= 25710 6959
= 6 0
imp 25711 25712
+ 1 168
= 25714 13
= 168 5
imp 25715 25716
all 25717
spec 46 193 3899
spec 25718 0 25719
spec 25713 5 25720
= 25491 1
= 1 10228
refl 6967
law 25724
subst 25723 6967 5 10437 25725
subst 22682 5 6967 25726 3899
+ 17 2997
= 25728 1
+ 17 302
= 25730 22691
spec 20491 51 20492
spec 25731 1 25732
subst 25729 4455 22679 22689 25733
= 25491 25
subst 25735 193 302 22742 25496
subst 25722 21635 22679 25734 25736
subst 25722 22679 7 22720 25737
subst 25722 7 6967 25727 25738
mp 25709 25721 25739
mp 25478 25708 25740
mp 89 3899 25741
intro 25742
gen 25743
mp 179 3899 25744
intro 25745
dne 25746
intro 25747
gen 25748
mp 182 25706 25749
intro 25750
spec 24888 1 3899
+ 369 5
= 25753 193
subst 6718 25 5 3899 6736
subst 6104 5 25 25755 6165
= 25753 1
+ 51 42
s 25
s 135
= 1 25760
= 25760 1
+ 42 51
+ 5 112
+ 25764 51
= 25765 1
+ 1 3165
spec 21636 17 21638
+ 1 22700
+ 5 21168
= 25770 8
refl 25769
law 25772
subst 25771 22700 3165 23097 25773
+ 25764 1
= 25775 20489
spec 22 17 20217
spec 25776 51 25777
subst 25766 25769 25767 25774 25778
subst 25766 25767 25758 25768 25779
s 42
= 1 25765
+ 42 0
s 25783
+ 25764 0
s 25785
= 25786 193
add0 42
law 25788
refl 25784
law 25790
subst 25787 25783 42 25789 25791
addS 42 0
law 25793
subst 25766 25784 25781 25792 25794
refl 25763
law 25796
subst 25782 25763 25781 25795 25797
= 25760 193
spec 18100 1 18101
refl 25759
law 25801
subst 25799 25 42 25800 25802
subst 25762 25781 25763 25798 25803
subst 25762 25763 25758 25780 25804
subst 25761 25759 25758 25805 25802
+ 20981 5
= 25807 1
+ 51 135
= 25809 302
refl 22691
law 25811
subst 25810 25 42 25800 25812
= 25557 25539
spec 4457 17 4458
spec 25814 1 25815
subst 25808 22691 25758 25813 25816
= 25753 13
refl 169
law 25819
subst 25818 168 3165 23112 25820
subst 25757 22690 25758 25817 25821
subst 25757 25758 25759 25806 25822
subst 25754 25 5 25756 25823
mp 170 25752 25824
intro 25825
mp 24890 3899 25826
intro 25827
gen 25828
mp 107 3899 25829
intro 25830
dne 25831
intro 25832
gen 25833
gen 25834
mp 176 25751 25835
intro 25836
spec 130 1 3899
+ 113 5
= 25839 18
= 12750 113
= 12749 112
imp 25841 25842
= 17808 8
= 17807 5
imp 25844 25845
all 25846
spec 40 113 3899
spec 25847 17 25848
spec 25843 5 25849
+ 12749 17
= 25851 1
+ 1 25764
+ 133 5
= 1 25854
= 25854 1
+ 17 127
+ 25857 5
= 25858 1
+ 5 6709
spec 32 112 20507
+ 17 12749
= 25862 25
refl 20489
law 25864
subst 25863 113 6709 25375 25865
+ 25857 1
+ 17 128
= 25867 25868
spec 20176 112 20177
spec 25869 1 25870
subst 25859 20489 25860 25866 25871
subst 25859 25860 25853 25861 25872
= 25854 13
spec 20636 5 20637
refl 159
law 25876
subst 25874 135 25764 25875 25877
subst 25856 25775 25853 25873 25878
subst 25855 159 25853 25879 25877
+ 6709 5
+ 25297 17
= 25882 1
+ 1 135
+ 5 133
= 25885 8
refl 25884
law 25887
subst 25886 135 25764 25875 25888
+ 25297 1
= 25890 20656
spec 22 112 20217
spec 25891 5 25892
subst 25883 25884 25853 25889 25893
= 25851 42
refl 25839
law 25896
subst 25895 113 6709 25375 25897
subst 25852 25881 25853 25894 25898
subst 25852 25853 159 25880 25899
subst 25852 159 18 3899 25900
mp 25840 25850 25901
mp 114 25838 25902
intro 25903
mp 132 3899 25904
intro 25905
gen 25906
mp 162 3899 25907
intro 25908
dne 25909
intro 25910
gen 25911
gen 25912
gen 25913
mp 167 25837 25914
intro 25915
+ 13670 1
= 25917 146
imp 25918 89
all 25919
imp 25920 89
+ 13672 1
= 25922 13670
imp 25923 89
all 25924
imp 25925 89
+ 13173 6167
+ 13670 25927
= 25928 146
spec 25924 25927 3899
+ 13217 64
+ 13672 25931
= 25932 10575
= 1 20074
refl 546
law 25935
subst 25934 546 127 3899 25936
subst 15174 127 546 25937 15280
* 20074 5
+ 13217 25939
+ 13672 25940
* 20074 1
= 25941 25942
= 1 12749
refl 113
law 25945
subst 25944 113 17 3899 25946
subst 9217 17 113 25947 9219
= 25941 1
+ 13173 13175
+ 7787 25950
+ 64 25951
* 546 113
* 20074 12749
= 1 25954
= 25954 1
+ 5 435
* 25957 6709
+ 17 583
* 25959 25297
= 25960 1
+ 64 13173
+ 7787 13175
+ 25962 25963
+ 7779 13217
+ 11164 13190
+ 25965 25966
= 25967 1
+ 13173 25963
+ 64 25969
+ 13217 25966
+ 7779 25971
= 25972 13922
+ 13217 20148
+ 11164 22143
= 25974 25975
spec 23156 7787 23157
spec 25976 13175 25977
refl 25970
law 25979
subst 25973 25969 25951 25978 25980
+ 25965 1
= 25982 25397
spec 14819 13173 14820
spec 25983 25963 25984
subst 25968 25970 25952 25981 25985
* 5 6709
* 435 6709
+ 25987 25988
* 17 25297
* 583 25297
+ 25990 25991
= 25992 1
+ 25962 25988
+ 25965 25991
= 25995 25982
= 25991 1
+ 7510 13670
+ 7853 13672
= 25999 1
+ 7787 13670
+ 11164 13672
= 26002 20148
refl 26001
law 26004
subst 26003 13670 13175 13675 26005
+ 1 13672
= 25999 26007
refl 25998
law 26009
subst 26008 7510 7787 13719 26010
subst 26000 26001 25963 26006 26011
* 583 8
+ 7853 10540
= 26013 26014
spec 13790 1 13791
spec 26015 112 26016
subst 25997 25998 25963 26012 26017
refl 25994
law 26019
subst 25996 25988 25963 26018 26020
+ 1 25991
= 25992 26022
= 25990 1
+ 59 13173
+ 69 13217
= 26026 22976
refl 26025
law 26028
subst 26027 59 64 7792 26029
spec 72 112 14346
subst 26024 26025 25962 26030 26031
refl 25989
law 26033
subst 26023 25987 25962 26032 26034
subst 25993 25994 25964 26021 26035
* 25959 1
+ 70 10540
= 26037 26038
spec 13965 435 13966
spec 26039 6709 26040
subst 25961 25989 25964 26036 26041
subst 25961 25964 25952 25986 26042
* 25957 113
* 25959 12749
= 26045 26037
refl 26044
law 26047
subst 26046 113 6709 25375 26048
* 1 12749
= 25954 26050
spec 12441 5 12442
refl 25953
law 26053
subst 26051 546 25957 26052 26054
subst 25956 26044 25958 26049 26055
subst 25956 25958 25952 26043 26056
subst 25955 25953 25952 26057 26054
+ 7787 13173
+ 64 26059
+ 13175 26060
+ 11164 13217
+ 7779 26062
+ 13190 26063
= 26064 1
+ 13175 26059
+ 64 26066
+ 13190 26062
+ 7779 26068
= 26069 13922
= 26068 1
+ 13175 13173
+ 7787 26072
+ 13190 13217
+ 11164 26074
= 26075 20148
+ 13190 1
+ 1 13190
= 26077 26078
spec 15 13175 3899
spec 26079 13173 26080
refl 26073
law 26082
subst 26076 26072 25950 26081 26083
+ 13190 20148
+ 11164 26077
= 26085 26086
+ 13211 8
+ 13211 1
+ 5 26089
= 26088 26090
all 26091
spec 34 13175 3899
spec 26092 7787 26093
spec 26087 13173 26094
subst 26071 26073 25951 26084 26095
refl 26067
law 26097
subst 26070 26066 25951 26096 26098
+ 13190 13922
+ 7779 26077
= 26100 26101
spec 26092 64 26093
spec 26102 26059 26103
subst 26065 26067 25952 26099 26104
* 546 1
+ 13173 26106
+ 13175 26107
+ 13190 25940
= 26109 26077
= 25940 1
+ 64 7787
+ 13173 26112
+ 7779 11164
+ 13217 26114
= 26115 1
+ 13173 7787
+ 64 26117
+ 13217 11164
+ 7779 26119
= 26120 13922
spec 22977 7787 22978
refl 26118
law 26123
subst 26121 26117 26059 26122 26124
spec 25398 7787 25399
subst 26116 26118 26060 26125 26126
= 25940 22143
= 25939 1
* 25957 1
* 25959 5
= 26131 1
+ 59 7510
+ 69 7853
= 26134 1
+ 64 7510
+ 7779 7853
= 26137 13922
refl 26136
law 26139
subst 26138 7510 7787 13719 26140
= 26134 14360
refl 26133
law 26143
subst 26142 59 64 7792 26144
subst 26135 26136 26112 26141 26145
spec 26039 1 26040
subst 26132 26133 26112 26146 26147
= 25939 64
refl 26106
law 26150
subst 26149 546 25957 26052 26151
subst 26129 26130 26112 26148 26152
refl 26107
law 26154
subst 26128 26106 26112 26153 26155
subst 26111 26113 26060 26127 26156
refl 26108
law 26158
subst 26110 26107 26060 26157 26159
+ 1 25940
= 25941 26161
+ 13670 26107
refl 26163
law 26164
subst 26162 13670 13175 13675 26165
subst 25949 26108 26061 26160 26166
subst 25949 26061 25952 26105 26167
subst 25949 25952 25953 26058 26168
subst 25943 113 17 25948 26169
subst 25933 546 127 25938 26170
mp 25929 25930 26171
intro 26172
mp 25926 3899 26173
intro 26174
gen 26175
mp 116 3899 26176
intro 26177
dne 26178
mp 25921 3899 26179
intro 26180
gen 26181
mp 131 3899 26182
intro 26183
dne 26184
intro 26185
intro 26186
gen 26187
gen 26188
gen 26189
gen 26190
mp 158 25916 26191
intro 26192
+ 1033 1
= 26194 133
imp 26195 89
all 26196
imp 26197 89
+ 8728 1
= 26199 1033
imp 26200 89
all 26201
imp 26202 89
+ 1033 8
= 26204 133
spec 26201 8 3899
+ 8728 18
= 26207 6709
+ 20074 1
= 26207 26209
= 26207 1
+ 112 435
+ 5 26212
+ 1 26213
+ 546 113
+ 20074 12749
= 1 26216
= 26216 1
+ 25957 6709
+ 25959 25297
= 26220 1
+ 1 26212
+ 5 26222
spec 32 26212 20507
+ 435 6709
+ 5 26225
+ 583 25297
+ 17 26227
= 26228 25
= 26227 1
+ 1 1033
+ 5 8728
= 26232 8
spec 12441 112 12442
refl 26231
law 26235
subst 26233 1033 26212 26234 26236
+ 583 8
+ 5 1104
= 26238 26239
spec 12314 1 12315
spec 26240 112 26241
subst 26230 26231 26222 26237 26242
refl 26226
law 26244
subst 26229 26225 26222 26243 26245
+ 25959 1
+ 17 1104
= 26247 26248
spec 20176 435 20177
spec 26249 6709 26250
subst 26221 26226 26223 26246 26251
subst 26221 26223 26214 26224 26252
+ 25957 113
+ 25959 12749
= 26255 26247
refl 26254
law 26257
subst 26256 113 6709 25375 26258
+ 1 12749
= 26216 26260
refl 26215
law 26262
subst 26261 546 25957 26052 26263
subst 26218 26254 26219 26259 26264
subst 26218 26219 26214 26253 26265
subst 26217 26215 26214 26266 26263
+ 26212 13
+ 127 583
+ 26269 20226
= 26270 1
+ 1 25957
+ 112 26272
+ 5 25959
+ 127 26274
= 26275 1
+ 112 25957
+ 1 26277
+ 127 25959
+ 5 26279
= 26280 8
+ 127 25
= 26282 25868
spec 20648 5 20649
spec 26283 435 26284
refl 26278
law 26286
subst 26281 26277 26213 26285 26287
spec 20657 25957 20658
subst 26276 26278 26214 26288 26289
+ 435 13
+ 112 26291
+ 583 20226
+ 127 26293
= 26294 128
= 26293 1
+ 1 546
+ 5 20074
= 26298 8
refl 26297
law 26300
subst 26299 546 25957 26052 26301
spec 26240 5 26241
subst 26296 26297 26272 26302 26303
refl 26292
law 26305
subst 26295 26291 26272 26304 26306
+ 26269 1
+ 127 1104
= 26308 26309
+ 546 1
= 26311 20645
all 26312
spec 23 112 3899
spec 26313 435 26314
spec 26310 13 26315
subst 26271 26292 26273 26307 26316
subst 26271 26273 26214 26290 26317
+ 26212 8
+ 26269 18
= 26320 26308
refl 26319
law 26322
subst 26321 8 13 20449 26323
+ 1 18
= 26207 26325
refl 26204
law 26327
subst 26326 1033 26212 26234 26328
subst 26211 26319 26268 26324 26329
subst 26211 26268 26214 26318 26330
subst 26211 26214 26215 26267 26331
subst 26210 113 17 25948 26332
subst 26208 546 127 25938 26333
mp 26205 26206 26334
intro 26335
mp 26203 3899 26336
intro 26337
gen 26338
mp 116 3899 26339
intro 26340
dne 26341
mp 26198 3899 26342
intro 26343
gen 26344
mp 131 3899 26345
intro 26346
dne 26347
intro 26348
intro 26349
gen 26350
gen 26351
gen 26352
gen 26353
mp 145 26193 26354
intro 26355
= 12751 17
spec 2728 8 3899
+ 435 18
= 26359 1
= 26359 13
= 1 17807
subst 26362 12749 112 3899 17928
subst 7514 112 12749 26363 7766
+ 1 25297
+ 17807 5
= 1 26366
= 26366 1
+ 18097 5
= 26369 1
+ 5 5667
spec 32 127 20507
+ 17 546
= 26373 25
spec 4344 1 4345
refl 20656
law 26376
subst 26374 128 5667 26375 26377
+ 18097 1
+ 17 2139
= 26379 26380
spec 20176 127 20177
spec 26381 1 26382
subst 26370 20656 26371 26378 26383
subst 26370 26371 26365 26372 26384
= 26366 13
spec 4344 5 4345
refl 12750
law 26388
subst 26386 12749 25297 26387 26389
subst 26368 25890 26365 26385 26390
subst 26367 12750 26365 26391 26389
+ 127 13
+ 435 20226
= 26394 1
+ 5 17807
= 26396 8
refl 26260
law 26398
subst 26397 12749 25297 26387 26399
all 26240
spec 34 127 3899
spec 26401 1 26402
spec 20647 5 26403
subst 26395 26260 26365 26400 26404
= 26359 2139
refl 12751
law 26407
subst 26406 8 13 20449 26408
subst 26360 26393 26365 26405 26409
subst 26360 26365 12750 26392 26410
subst 26361 12749 112 26364 26411
subst 26360 113 17 25948 26412
mp 26357 26358 26413
intro 26414
mp 2730 3899 26415
intro 26416
gen 26417
mp 116 3899 26418
intro 26419
dne 26420
mp 6595 3899 26421
intro 26422
gen 26423
mp 116 3899 26424
intro 26425
dne 26426
intro 26427
intro 26428
gen 26429
gen 26430
gen 26431
mp 126 26356 26432
intro 26433
spec 106 0 3899
= 10228 1
subst 26436 5 1 3899 10437
mp 6968 26435 26437
intro 26438
intro 26439
gen 26440
gen 26441
mp 111 26434 26442
intro 26443
= 22726 193
spec 100 51 3899
= 1 6
subst 26447 193 302 22742 25686
subst 22730 302 193 26448 22728
mp 26445 26446 26449
intro 26450
gen 26451
mp 103 26444 26452
intro 26453
spec 95 1 3899
spec 3 1 3899
mp 3 26455 26456
intro 26457
gen 26458
mp 98 26454 26459
intro 26460
= 6959 1
spec 90 0 3899
mp 26462 26463 6974
intro 26464
gen 26465
mp 93 26461 26466
intro 26467
* 69 193
* 17 221
= 26469 26470
imp 84 26471
all 26472
* 1 0
* 5 26474
= 1000 26475
ind 84
* 69 0
= 26478 1
* 5 0
* 17 0
= 26481 70
= 1 26480
mul0 1
law 26484
refl 26474
law 26486
subst 26483 26474 0 26485 26487
refl 26480
law 26489
subst 26482 0 26474 26488 26490
= 1 26481
mul0 5
law 26493
subst 26492 26480 0 26494 26490
subst 8216 26480 26475 26491 26495
mul0 59
law 26497
subst 26479 0 26475 26496 26498
mp 26476 26477 26499
* 419 6
= 26501 1
+ 82 69
* 419 5
+ 26504 419
= 26505 1
+ 83 69
+ 23397 419
= 26508 1
+ 59 5
* 17 26510
+ 69 17
* 112 26512
= 26513 324
= 1 25271
mulS 5 1
law 26516
refl 221
law 26518
subst 26515 221 26510 26517 26519
refl 26511
law 26521
subst 26514 26510 221 26520 26522
= 1 26513
+ 69 1
* 112 26525
+ 23397 324
= 26526 26527
spec 21039 59 21040
spec 26528 5 26529
subst 26524 26511 26507 26530 26522
subst 26509 26511 26470 26523 26531
= 26505 22489
refl 26503
law 26534
subst 26533 82 83 3899 26535
subst 26506 26507 26470 26532 26536
mulS 69 1
law 26538
subst 26502 26503 26470 26537 26539
intro 26540
gen 26541
mp 26473 26500 26542
gen 26543
gen 26544
mp 87 26468 26545
intro 26546
* 2342 5
= 26548 1
* 1 18
* 5 2342
= 26551 1
+ 7789 64
+ 13173 7779
= 26554 1
+ 70 64
+ 148 7779
+ 148 1
= 26557 26558
spec 66 1 3899
spec 65 5 26560
refl 26556
law 26562
subst 26559 64 59 26561 26563
= 26554 25351
spec 65 17 26560
refl 26553
law 26567
subst 26565 7789 70 26566 26568
subst 26555 26556 77 26564 26569
* 5 113
+ 13173 59
= 26571 26572
spec 73 17 20316
spec 26573 5 26574
subst 26552 26553 77 26570 26575
* 2342 1
* 1 2342
= 26577 26578
spec 66 18 3899
spec 26579 1 26580
subst 26549 26550 77 26576 26581
gen 26582
gen 26583
gen 26584
mp 81 26547 26585
intro 26586
* 17 25476
+ 69 220
= 26588 26589
imp 72 26590
all 26591
* 5 6959
+ 59 26480
= 26593 26594
ind 72
* 17 6967
= 26597 1
+ 59 0
+ 69 0
= 26600 26525
refl 26599
law 26602
subst 26601 0 26480 26495 26603
= 1 26600
add0 59
law 26606
subst 26605 26599 59 26607 26603
subst 2312 26599 26594 26604 26608
= 26597 70
refl 26593
law 26611
subst 26610 6959 1 6974 26612
subst 26598 59 26594 26609 26613
mp 26595 26596 26614
* 112 25491
= 26616 1
* 17 9
* 112 25489
= 26619 1
+ 68 17
* 112 18
+ 26622 112
= 26623 1
+ 71 17
+ 419 148
+ 26626 112
= 26627 1
+ 70 17
+ 69 26629
+ 148 112
+ 419 26631
+ 419 1
= 26632 26633
mulS 17 1
law 26635
subst 25191 220 26629 26636 25193
refl 26630
law 26638
subst 26634 26629 220 26637 26639
+ 26626 1
+ 419 26558
= 26641 26642
+ 3172 5
+ 26644 1
+ 3172 8
= 26645 26646
all 26647
spec 23 69 3899
spec 26648 70 26649
spec 26643 17 26650
subst 26628 26630 26589 26640 26651
= 26623 6709
refl 26621
law 26654
subst 26653 68 71 3899 26655
subst 26624 26625 26589 26652 26656
mulS 17 8
law 26658
subst 26620 26621 26589 26657 26659
= 26616 324
refl 26588
law 26662
subst 26661 25476 9 25494 26663
subst 26617 26618 26589 26660 26664
intro 26665
gen 26666
mp 26592 26615 26667
gen 26668
gen 26669
mp 75 26587 26670
intro 26671
= 221 24255
imp 65 26673
all 26674
= 26474 48
ind 65
= 26480 1
* 0 5
= 1 26679
spec 49 1 3899
refl 48
law 26682
subst 26680 48 0 26681 26683
subst 26678 0 48 26684 26485
mp 26676 26677 26685
= 25271 1
= 26512 1
+ 64 5
= 1 17285
spec 62 1 3899
spec 61 5 26691
refl 24255
law 26693
subst 26690 24255 26689 26692 26694
= 26512 42
refl 26510
law 26697
subst 26696 59 64 3899 26698
subst 26688 26689 24255 26695 26699
subst 26687 26510 24255 26700 26517
intro 26701
gen 26702
mp 26675 26686 26703
gen 26704
mp 67 26672 26705
intro 26706
* 6 193
+ 221 193
= 26708 26709
imp 61 26710
all 26711
+ 26474 0
= 24378 26713
ind 61
= 24382 1
+ 26480 0
= 1 26717
add0 26474
law 26719
refl 26713
law 26721
subst 26718 26713 26474 26720 26722
subst 8216 26474 26713 26723 26488
subst 26716 0 26713 26724 24386
mp 26714 26715 26725
* 168 6
= 26727 1
+ 267 168
= 26729 1
+ 60 6
+ 69 5
+ 26732 168
= 26733 1
+ 60 5
s 26735
+ 26732 17
s 26737
= 26738 1
+ 26510 1
s 26740
+ 26512 5
s 26742
= 26743 1
+ 26510 193
+ 26512 6
= 26746 25710
refl 26745
law 26748
subst 26747 26510 221 26520 26749
= 1 26746
addS 26510 1
law 26752
subst 26751 26745 26741 26753 26749
subst 26744 26745 26709 26750 26754
= 26738 193
+ 26732 1
+ 26525 5
= 26757 26758
+ 516 1
+ 26633 5
= 26760 26761
all 26762
spec 29 59 3899
spec 26763 1 26764
spec 26759 5 26765
refl 26736
law 26767
subst 26756 26735 26740 26766 26768
subst 26739 26741 26709 26755 26769
addS 60 5
law 26771
subst 26734 26736 26709 26770 26772
= 26729 25714
subst 26774 58 60 3899 24502
subst 26730 26731 26709 26773 26775
mulS 6 1
law 26777
subst 26728 24500 26709 26776 26778
intro 26779
gen 26780
mp 26712 26726 26781
gen 26782
mp 63 26707 26783
intro 26784
* 51 193
= 26786 193
imp 56 26787
all 26788
* 51 0
= 26790 0
ind 56
mul0 51
law 26793
mp 26791 26792 26794
* 51 6
= 26796 1
+ 55 51
+ 233 51
= 26799 1
+ 55 0
s 26801
+ 233 0
s 26803
= 26804 1
s 55
= 234 193
refl 26806
law 26808
subst 26807 55 1 3899 26809
= 26804 193
add0 55
law 26812
refl 26802
law 26814
subst 26811 26801 55 26813 26815
subst 26805 26806 193 26810 26816
addS 55 0
law 26818
subst 26800 26802 193 26817 26819
mulS 51 1
law 26821
subst 26797 26798 193 26820 26822
intro 26823
gen 26824
mp 26789 26795 26825
mp 57 26785 26826
intro 26827
= 10442 1
+ 26474 1
+ 26480 5
= 26831 1
= 26831 13
refl 26830
law 26834
subst 26833 26474 0 26485 26835
subst 26832 2 1 26456 26836
mulS 1 0
law 26838
subst 26829 26830 1 26837 26839
gen 26840
mp 54 26828 26841
intro 26842
* 0 193
= 26844 0
imp 49 26845
all 26846
* 0 0
= 26848 0
ind 49
mul0 0
law 26851
mp 26849 26850 26852
* 0 6
= 26854 1
+ 48 0
+ 26679 0
= 26857 1
add0 48
law 26859
subst 26858 48 0 3899 26860
mulS 0 1
law 26862
subst 26855 26856 0 26861 26863
intro 26864
gen 26865
mp 26847 26853 26866
mp 50 26843 26867
intro 26868
= 113 25
imp 26870 9194
= 128 8
imp 26872 25204
all 26873
spec 40 17 3899
spec 26874 5 26875
spec 26871 1 26876
= 25764 1
spec 14 5 22727
subst 26878 13 8 26879 3899
subst 6911 42 8 26880 25800
mp 36 26877 26881
intro 26882
gen 26883
gen 26884
gen 26885
mp 47 26869 26886
intro 26887
+ 17 193
= 26889 25476
imp 26890 37
imp 38 26891
all 26892
= 6967 6959
imp 26894 104
ind 38
subst 26436 6959 1 6974 3899
subst 6129 6967 1 26897 25726
intro 26898
mp 26895 26896 26899
= 25759 9
inj 25 8
law 26902
+ 112 6
= 26904 1
subst 26905 25476 9 25494 3899
= 1 26904
addS 17 1
law 26908
refl 26889
law 26910
subst 26907 26889 25759 26909 26911
subst 25762 26889 9 26906 26912
mp 26901 26903 26913
mp 36 3899 26914
intro 26915
intro 26916
gen 26917
mp 26893 26900 26918
gen 26919
gen 26920
mp 41 26888 26921
intro 26922
+ 112 18
= 26924 1
+ 2342 5
= 26926 1
+ 20226 1
+ 17 112
+ 26929 1
= 26930 20900
spec 20176 17 20177
spec 26931 1 26932
= 26926 13
spec 18100 5 18101
refl 19
law 26936
subst 26934 18 20226 26935 26937
subst 26927 26928 31 26933 26938
= 1 26926
= 6783 20899
spec 12753 5 12754
spec 26941 1 26942
subst 26940 19 20 26943 26937
subst 26925 19 31 26939 26944
gen 26945
gen 26946
gen 26947
mp 35 26923 26948
intro 26949
+ 17 13
+ 135 17
= 1 26952
spec 12753 1 12754
spec 20175 5 26954
refl 26
law 26956
subst 26953 26 26951 26955 26957
= 26924 113
refl 20
law 26960
subst 26959 8 13 20449 26961
subst 26925 26951 26 26958 26962
subst 26927 20 26 26963 26943
gen 26964
gen 26965
gen 26966
mp 30 26950 26967
intro 26968
+ 18 193
+ 17 25476
= 26970 26971
imp 21 26972
all 26973
+ 8 0
+ 5 6959
= 26975 26976
ind 21
+ 18 0
= 26979 1
= 1 6967
refl 6959
law 26982
subst 26981 6959 1 6974 26983
subst 6708 1 6959 26984 10055
add0 8
law 26986
subst 26980 8 26976 26985 26987
mp 26977 26978 26988
+ 2342 6
= 26990 1
s 19
s 26926
= 26993 1
s 20
s 26924
= 26996 1
+ 17 9
+ 112 25489
= 26999 113
refl 26998
law 27001
subst 27000 9 25476 25497 27002
= 1 26999
addS 17 8
law 27005
subst 27004 26998 26995 27006 27002
subst 26997 26998 26971 27003 27007
= 26993 193
refl 26992
law 27010
subst 27009 19 20 3899 27011
subst 26994 26995 26971 27008 27012
addS 18 1
law 27014
subst 26991 26992 26971 27013 27015
intro 27016
gen 27017
mp 26974 26989 27018
gen 27019
gen 27020
mp 24 26969 27021
intro 27022
= 25476 22674
imp 14 27024
all 27025
= 6959 2
ind 14
= 1 16246
refl 2
law 27030
subst 27029 2 1 26456 27031
subst 6968 1 2 27032 6974
mp 27027 27028 27033
s 13
= 1 22677
spec 11 1 3899
spec 10 5 27037
subst 27036 22674 27035 27038 22744
= 25489 193
refl 9
law 27041
subst 27040 8 13 3899 27042
subst 25490 27035 22674 27039 27043
subst 25722 9 22674 27044 25494
intro 27045
gen 27046
mp 27026 27034 27047
gen 27048
mp 16 27023 27049
intro 27050
+ 6 193
s 25476
= 27052 27053
imp 10 27054
all 27055
+ 193 0
= 27057 22731
ind 10
+ 6 0
= 27060 1
subst 25664 1 6959 26984 25686
add0 193
law 27063
subst 27061 193 22731 27062 27064
mp 27058 27059 27065
+ 168 6
= 27067 1
s 7
s 22680
= 27070 1
s 9
s 25489
= 27073 193
refl 27072
law 27075
subst 27074 9 25476 25497 27076
= 27070 193
refl 27069
law 27079
subst 27078 7 9 3899 27080
subst 27071 27072 27053 27077 27081
addS 6 1
law 27083
subst 27068 27069 27053 27082 27084
intro 27085
gen 27086
mp 27056 27066 27087
gen 27088
mp 12 27051 27089
intro 27090
+ 0 193
= 27092 193
imp 3 27093
all 27094
+ 0 0
= 27096 0
ind 3
mp 27097 27098 10129
+ 0 6
= 27100 1
s 2
s 16246
= 27103 193
refl 27102
law 27105
subst 27104 2 1 3899 27106
addS 0 1
law 27108
subst 27101 27102 193 27107 27109
intro 27110
gen 27111
mp 27095 27099 27112
mp 4 27091 27113"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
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
    (link Peanis.Theory.pa target part11.rest 11 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n9) = (n0 + n1))) → ((((∀ n10 : Nat, ((((n0 + n1) + n10) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = n9) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n7 : Nat, ((((n0 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = (n0 + n1))) → (((Nat.succ 0) + n9) = (n0 + n1))) ∧ ((∃ n10 : Nat, (((n0 + n1) + n10) = (Nat.succ 0))) → (n9 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = n1)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = n9)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = n9) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n9) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n9) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))))) ∧ (n4 = (n7 * n8)))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n7 : Nat, (((n0 + n1) + n7) = (Nat.succ 0))) → (n5 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((n3 * n4) = n6)))))))))))))) :=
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
