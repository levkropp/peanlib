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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
v n6
= 10 11
imp 12 5
all 13
imp 14 5
v n4
v n3
+ 16 17
= 18 9
imp 15 19
+ 11 1
= 21 9
imp 22 5
all 23
imp 24 5
z
= 17 26
imp 25 27
imp 28 5
imp 20 29
imp 30 5
s 26
s 32
+ 33 1
* 32 0
s 35
= 34 36
imp 37 5
all 38
imp 39 5
* 1 36
+ 41 32
= 3 42
imp 43 5
all 44
imp 45 5
imp 46 5
imp 40 47
imp 48 5
s 3
+ 50 1
v n8
= 51 52
imp 53 5
all 54
imp 55 5
s 0
+ 57 1
* 50 17
s 59
= 58 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 0
= 16 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
* 50 0
s 74
+ 75 1
s 50
* 77 17
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 16 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 73 92
imp 56 93
all 94
all 95
s 9
+ 97 1
s 11
* 99 0
s 100
= 98 101
imp 102 5
all 103
imp 104 5
* 1 101
+ 106 9
= 3 107
imp 108 5
all 109
imp 110 5
imp 111 5
imp 105 112
imp 113 5
imp 114 5
imp 96 115
imp 116 5
imp 117 5
imp 49 118
imp 119 5
imp 120 5
all 121
imp 122 5
imp 123 5
all 124
imp 125 5
v n11
= 51 127
imp 128 5
all 129
imp 130 5
imp 131 93
all 132
all 133
s 16
+ 135 1
v n9
s 137
* 138 0
s 139
= 136 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 16
= 3 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 134 154
imp 155 5
imp 156 5
imp 49 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
s 52
+ 166 1
v n7
= 167 168
imp 169 5
all 170
imp 171 5
= 1 26
imp 172 173
+ 168 1
= 175 52
imp 176 5
all 177
imp 178 5
v n10
+ 180 17
= 181 127
v n16
= 51 183
imp 184 5
all 185
imp 186 5
imp 187 93
all 188
all 189
v n14
s 191
* 192 0
s 193
= 98 194
imp 195 5
all 196
imp 197 5
* 1 194
+ 199 9
= 3 200
imp 201 5
all 202
imp 203 5
imp 204 5
imp 198 205
imp 206 5
imp 207 5
imp 190 208
imp 209 5
imp 210 5
imp 49 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 216 5
all 217
imp 218 5
v n15
= 51 220
imp 221 5
all 222
imp 223 5
imp 224 93
all 225
all 226
v n13
s 228
* 229 0
s 230
= 136 231
imp 232 5
all 233
imp 234 5
* 1 231
+ 236 16
= 3 237
imp 238 5
all 239
imp 240 5
imp 241 5
imp 235 242
imp 243 5
imp 244 5
imp 227 245
imp 246 5
imp 247 5
imp 49 248
imp 249 5
imp 250 5
all 251
imp 252 5
imp 253 5
all 254
imp 255 5
s 17
+ 257 1
= 258 101
imp 259 5
all 260
imp 261 5
+ 106 17
= 3 263
imp 264 5
all 265
imp 266 5
imp 267 5
imp 262 268
imp 269 5
imp 270 5
imp 96 271
imp 272 5
imp 273 5
imp 49 274
imp 275 5
imp 276 5
all 277
imp 278 5
imp 279 5
all 280
imp 281 5
* 0 1
* 283 16
= 284 3
imp 285 5
imp 282 286
imp 287 5
imp 288 5
imp 256 289
imp 290 5
imp 291 5
imp 219 292
imp 293 5
imp 294 5
imp 182 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 300 5
all 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 179 309
imp 310 5
imp 174 311
imp 312 5
= 17 283
imp 314 5
imp 313 315
imp 316 5
imp 317 5
imp 165 318
imp 319 5
imp 320 5
all 321
imp 322 5
imp 323 5
all 324
imp 325 5
= 51 180
imp 327 5
all 328
imp 329 5
imp 330 93
all 331
all 332
* 166 0
s 334
= 258 335
imp 336 5
all 337
imp 338 5
* 1 335
+ 340 17
= 3 341
imp 342 5
all 343
imp 344 5
imp 345 5
imp 339 346
imp 347 5
imp 348 5
imp 333 349
imp 350 5
imp 351 5
imp 49 352
imp 353 5
imp 354 5
all 355
imp 356 5
imp 357 5
all 358
imp 359 5
* 3 0
= 361 1
imp 360 362
imp 326 363
imp 126 364
imp 31 365
all 366
all 367
all 368
all 369
imp 8 370
all 371
all 372"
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
= 1686 583
imp 1108 2324
= 2184 583
imp 2326 89
all 2327
imp 2328 89
imp 2329 1102
imp 2330 89
imp 2325 2331
imp 2332 89
+ 844 1
= 2334 940
imp 2335 89
all 2336
imp 2337 89
+ 945 583
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 89
imp 937 2347
imp 2348 89
imp 2349 89
imp 247 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
+ 1043 1
= 2359 761
imp 2360 89
all 2361
imp 2362 89
imp 2363 191
+ 761 1
= 2365 794
imp 2366 89
all 2367
imp 2368 89
+ 1035 112
= 2370 1156
v n17
= 169 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 286
all 2377
all 2378
s 1111
* 2380 5
s 2381
= 902 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 435
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
imp 2395 89
imp 2379 2396
imp 2397 89
imp 2398 89
imp 247 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
= 633 2201
imp 2408 89
all 2409
imp 2410 89
+ 2206 127
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 2198 2420
imp 2421 89
imp 2422 89
imp 247 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 1618
imp 2432 89
imp 2433 89
imp 2407 2434
imp 2435 89
imp 2436 89
imp 2371 2437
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
imp 2369 2451
imp 2452 89
imp 2364 2453
imp 2454 89
imp 2455 2069
imp 2456 89
imp 2457 89
imp 1538 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 736 1045
imp 2467 89
all 2468
imp 2469 89
+ 1050 112
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 89
imp 1042 2479
imp 2480 89
imp 2481 89
imp 247 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
= 419 1
imp 2490 2491
imp 2466 2492
imp 2358 2493
imp 2333 2494
imp 1108 2495
+ 583 435
= 2497 590
imp 2188 2498
= 2365 590
imp 2500 89
all 2501
imp 2502 89
= 435 0
imp 2503 2504
imp 2505 89
imp 2499 2506
imp 2507 89
= 1097 905
imp 2509 89
all 2510
imp 2511 89
+ 910 590
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 2520 89
imp 901 2521
imp 2522 89
imp 2523 89
imp 247 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 633 1478
imp 2533 89
all 2534
imp 2535 89
+ 1483 127
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 1475 2545
imp 2546 89
imp 2547 89
imp 247 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
+ 1511 1
= 2557 794
imp 2558 89
all 2559
imp 2560 89
imp 2561 191
+ 794 1
= 2563 894
imp 2564 89
all 2565
imp 2566 89
+ 1156 112
= 2568 1119
v n18
= 169 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 286
all 2575
all 2576
s 2191
* 2578 5
s 2579
= 902 2580
imp 2581 89
all 2582
imp 2583 89
* 1 2580
+ 2585 435
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2584 2591
imp 2592 89
imp 2593 89
imp 2577 2594
imp 2595 89
imp 2596 89
imp 247 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 633 2382
imp 2606 89
all 2607
imp 2608 89
+ 2387 127
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2617 89
imp 2379 2618
imp 2619 89
imp 2620 89
imp 247 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1618
imp 2630 89
imp 2631 89
imp 2605 2632
imp 2633 89
imp 2634 89
imp 2569 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2567 2649
imp 2650 89
imp 2562 2651
imp 2652 89
imp 2653 2276
imp 2654 89
imp 2655 89
imp 2556 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 736 1513
imp 2665 89
all 2666
imp 2667 89
+ 1518 112
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 1510 2677
imp 2678 89
imp 2679 89
imp 247 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
* 127 5
= 2689 1
imp 2688 2690
imp 2664 2691
imp 2532 2692
imp 2508 2693
imp 2188 2694
all 2695
+ 590 583
= 2697 761
imp 2369 2698
= 2563 761
imp 2700 89
all 2701
imp 2702 89
= 583 0
imp 2703 2704
imp 2705 89
imp 2699 2706
imp 2707 89
+ 1476 1
= 2709 894
imp 2710 89
all 2711
imp 2712 89
imp 2713 191
+ 894 1
= 2715 1035
imp 2716 89
all 2717
imp 2718 89
+ 1119 112
= 2720 1148
v n19
= 169 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 286
all 2727
all 2728
s 2372
* 2730 5
s 2731
= 902 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 435
= 17 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2729 2746
imp 2747 89
imp 2748 89
imp 247 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
= 633 2580
imp 2758 89
all 2759
imp 2760 89
+ 2585 127
= 17 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2769 89
imp 2577 2770
imp 2771 89
imp 2772 89
imp 247 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 1618
imp 2782 89
imp 2783 89
imp 2757 2784
imp 2785 89
imp 2786 89
imp 2721 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2719 2801
imp 2802 89
imp 2714 2803
imp 2804 89
imp 2805 2276
imp 2806 89
imp 2807 89
imp 1184 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
= 736 1478
imp 2817 89
all 2818
imp 2819 89
+ 1483 112
= 17 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2820 2826
imp 2827 89
imp 2828 89
imp 1475 2829
imp 2830 89
imp 2831 89
imp 247 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 2312
imp 2816 2841
imp 1070 2842
imp 2708 2843
imp 2369 2844
all 2845
all 2846
+ 761 112
= 2848 794
imp 2567 2849
= 2715 794
imp 2851 89
all 2852
imp 2853 89
imp 2854 2149
imp 2855 89
imp 2850 2856
imp 2857 89
+ 1157 1
= 2859 1035
imp 2860 89
all 2861
imp 2862 89
imp 2863 191
+ 1035 1
= 2865 1156
imp 2866 89
all 2867
imp 2868 89
+ 1148 112
= 2870 1111
v n20
= 169 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 286
all 2877
all 2878
s 2570
* 2880 5
s 2881
= 902 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 435
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2879 2896
imp 2897 89
imp 2898 89
imp 247 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
= 633 2732
imp 2908 89
all 2909
imp 2910 89
+ 2737 127
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
imp 2729 2920
imp 2921 89
imp 2922 89
imp 247 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 1618
imp 2932 89
imp 2933 89
imp 2907 2934
imp 2935 89
imp 2936 89
imp 2871 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2869 2951
imp 2952 89
imp 2864 2953
imp 2954 89
imp 2955 2276
imp 2956 89
imp 2957 89
imp 2250 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 736 1159
imp 2967 89
all 2968
imp 2969 89
+ 1164 112
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 1155 2979
imp 2980 89
imp 2981 89
imp 247 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 2312
imp 2966 2991
imp 2177 2992
imp 2858 2993
imp 2567 2994
all 2995
all 2996
all 2997
= 2139 1035
imp 2999 89
all 3000
imp 3001 89
= 892 894
imp 3002 3003
= 2865 435
imp 3005 89
all 3006
imp 3007 89
imp 3008 2149
imp 3009 89
imp 3004 3010
imp 3011 89
+ 1120 1
= 3013 590
imp 3014 89
all 3015
imp 3016 89
imp 3017 191
= 2184 1119
imp 3019 89
all 3020
imp 3021 89
= 2189 2191
v n21
= 169 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 286
all 3029
all 3030
s 2722
* 3032 5
s 3033
= 902 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 435
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 3031 3048
imp 3049 89
imp 3050 89
imp 247 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 2253
imp 3060 89
imp 3061 89
imp 3023 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3022 3076
imp 3077 89
imp 3018 3078
imp 3079 89
imp 3080 2276
imp 3081 89
imp 3082 89
imp 1820 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
= 736 1122
imp 3092 89
all 3093
imp 3094 89
+ 1127 112
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 1118 3104
imp 3105 89
imp 3106 89
imp 247 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 2312
imp 3091 3116
imp 2177 3117
imp 3012 3118
imp 3002 3119
all 3120
all 3121
all 3122
all 3123
hyp
spec 2322 435 3125
spec 3124 127 3126
spec 2998 112 3127
spec 2847 17 3128
spec 2696 5 3129
spec 2496 1 3130
mp 2143 3131 3125
mp 2153 3132 3125
mp 2177 3133 3125
mp 2287 3134 3125
mp 2311 3135 3125
intro 3136
intro 3137
intro 3138
intro 3139
gen 3140
gen 3141
gen 3142
gen 3143
intro 3144
gen 3145
gen 3146
intro 3147
imp 2311 89
all 3149
spec 888 127 3125
= 419 5
imp 2274 89
all 3153
= 2359 17
imp 3155 89
all 3156
imp 3157 89
imp 3158 191
= 25 794
imp 3160 89
all 3161
imp 3162 89
= 1033 1156
imp 2407 1735
imp 3165 89
imp 3166 89
imp 3164 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3163 3181
imp 3182 89
imp 3159 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
spec 2041 583 3125
spec 3188 435 3189
* 127 112
= 3191 17
* 435 127
= 3193 1
* 5 127
* 3195 1
imp 2363 1461
imp 2431 1544
imp 3198 89
imp 3199 89
imp 2407 3200
imp 3201 89
imp 3202 89
imp 2371 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 2369 3217
imp 3218 89
imp 3197 3219
imp 3220 89
= 2334 1478
imp 3222 89
all 3223
imp 3224 89
+ 1483 583
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3233 89
imp 1475 3234
imp 3235 89
imp 3236 89
imp 247 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
* 70 5
= 3246 112
imp 2490 3247
imp 1796 3248
imp 3245 3249
imp 2698 3250
imp 3221 3251
= 17 0
imp 2561 3253
* 59 583
= 3255 17
imp 3256 89
imp 999 3257
imp 3258 89
imp 3259 89
imp 2629 3260
imp 3261 89
imp 3262 89
imp 2605 3263
imp 3264 89
imp 3265 89
imp 2569 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 2567 3280
imp 3281 89
imp 3254 3282
imp 3283 89
+ 761 590
= 3285 794
= 1097 1159
imp 3287 89
all 3288
imp 3289 89
+ 1164 590
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
imp 1155 3299
imp 3300 89
imp 3301 89
imp 247 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
* 59 17
= 3311 127
imp 2688 3312
imp 2556 3313
imp 3310 3314
imp 3286 3315
imp 3284 3316
all 3317
imp 2713 2149
* 59 590
= 3320 17
imp 3321 89
imp 999 3322
imp 3323 89
imp 3324 89
imp 2781 3325
imp 3326 89
imp 3327 89
imp 2757 3328
imp 3329 89
imp 3330 89
imp 2721 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 2719 3345
imp 3346 89
imp 3319 3347
imp 3348 89
+ 794 761
= 3350 894
* 59 112
= 3352 17
imp 2840 3353
imp 1184 3354
imp 1147 3355
imp 3351 3356
imp 3349 3357
all 3358
all 3359
imp 2863 1102
imp 2931 1190
imp 3362 89
imp 3363 89
imp 2907 3364
imp 3365 89
imp 3366 89
imp 2871 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 2869 3381
imp 3382 89
imp 3361 3383
imp 3384 89
imp 2250 1443
imp 2226 3386
imp 2190 3387
imp 3385 3388
all 3389
all 3390
all 3391
= 3013 1156
imp 3393 89
all 3394
imp 3395 89
imp 3396 1102
+ 1156 1
= 3398 1119
imp 3399 89
all 3400
imp 3401 89
+ 1111 112
= 3403 2191
= 633 2882
imp 3405 89
all 3406
imp 3407 89
+ 2887 127
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 89
imp 2879 3417
imp 3418 89
imp 3419 89
imp 247 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 1190
imp 3429 89
imp 3430 89
imp 3059 3431
imp 3432 89
imp 3433 89
imp 3404 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3402 3448
imp 3449 89
imp 3397 3450
imp 3451 89
imp 2431 1443
imp 2407 3453
imp 2371 3454
imp 3452 3455
all 3456
all 3457
all 3458
all 3459
+ 2199 1
= 3461 583
imp 3462 89
all 3463
imp 3464 89
imp 3465 1102
= 1104 1148
imp 3467 89
all 3468
imp 3469 89
= 1109 2372
v n22
= 169 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 286
all 3477
all 3478
s 2872
* 3480 5
s 3481
= 902 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 435
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 89
imp 3479 3496
imp 3497 89
imp 3498 89
imp 247 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 1193
imp 3508 89
imp 3509 89
imp 3471 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3470 3524
imp 3525 89
imp 3466 3526
imp 3527 89
= 1033 1119
imp 2605 1444
imp 3529 3530
imp 3528 3531
all 3532
all 3533
all 3534
all 3535
all 3536
spec 1453 590 3125
spec 3537 583 3538
spec 3460 1 3539
spec 3392 435 3540
spec 3360 17 3541
spec 3318 5 3542
spec 3252 127 3543
mp 2274 3544 3125
mp 2499 3125 3125
intro 3546
intro 3547
mp 2507 3125 3548
intro 3549
dne 3550
mp 2188 3551 3125
mp 2498 3545 3552
mp 1796 3553 3125
mp 1820 3554 3125
mp 2532 3555 3125
* 435 1
* 17 435
* 3558 5
= 3557 3559
= 1 127
= 435 59
imp 3562 89
imp 2653 3563
imp 3564 89
imp 3565 89
imp 2556 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
= 583 59
imp 3575 89
imp 2805 3576
imp 3577 89
imp 3578 89
imp 1184 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 127 70
imp 2455 3588
imp 1796 3589
imp 3587 3590
= 590 59
imp 3592 89
imp 2955 3593
imp 3594 89
imp 3595 89
imp 2250 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2653 3562
imp 2556 3605
imp 3604 3606
all 3607
imp 3396 191
imp 3428 1618
imp 3610 89
imp 3611 89
imp 3059 3612
imp 3613 89
imp 3614 89
imp 3404 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3402 3629
imp 3630 89
imp 3609 3631
imp 3632 89
imp 3633 2069
imp 3634 89
imp 3635 89
imp 2431 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 2805 2130
imp 1184 3645
imp 3644 3646
all 3647
all 3648
imp 3465 191
imp 3507 2046
imp 3651 89
imp 3652 89
imp 3471 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3470 3667
imp 3668 89
imp 3650 3669
imp 3670 89
imp 3671 2069
imp 3672 89
imp 3673 89
imp 1094 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 2859 127
imp 3683 89
all 3684
imp 3685 89
imp 3686 191
= 128 1156
imp 3688 89
all 3689
imp 3690 89
= 1467 1111
imp 2907 2108
imp 3693 89
imp 3694 89
imp 3692 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3691 3709
imp 3710 89
imp 3687 3711
imp 3712 89
imp 3713 2130
imp 2104 3714
imp 3682 3715
all 3716
all 3717
all 3718
spec 2137 590 3125
spec 3719 583 3720
spec 3649 112 3721
spec 3608 5 3722
spec 3591 1 3723
mp 3574 3724 3125
mp 1820 3725 3125
mp 2274 3726 3125
refl 112
law 3728
subst 3561 112 59 3727 3729
* 435 69
= 3731 1
* 1 3195
= 1 3559
= 3559 1
* 1 127
* 5 3736
* 5 435
* 17 3738
= 3739 1
* 64 127
* 5 17
* 3742 1
* 5 70
= 3743 3744
spec 86 1 3125
spec 85 5 3746
spec 3745 127 3747
* 69 435
* 1 435
= 3749 3750
* 1 17
= 70 3752
spec 66 5 3125
spec 3753 1 3754
refl 1095
law 3756
subst 3751 59 64 3755 3757
= 1 3749
* 148 1
* 112 59
= 3760 3761
all 3762
spec 86 5 3125
spec 3763 1 3764
spec 84 127 3765
subst 3759 1095 3737 3766 3757
subst 3740 1095 3741 3758 3767
subst 3740 3741 3733 3748 3768
* 127 1
* 5 3770
* 435 5
* 17 3772
= 3773 70
= 3557 3750
spec 66 127 3125
spec 3775 1 3776
refl 3771
law 3778
subst 3774 3770 3736 3777 3779
* 3558 1
* 17 3557
= 3781 3782
spec 3763 127 3764
spec 3783 1 3784
subst 3735 3771 3737 3780 3785
subst 3735 3737 3733 3769 3786
refl 3196
law 3788
subst 3734 3196 3733 3787 3789
* 127 64
* 435 3742
= 3792 1
* 1 2689
* 435 17
* 5 3795
= 3796 59
spec 3775 5 3776
refl 3794
law 3799
subst 3797 2689 3195 3798 3800
* 3736 5
* 3738 1
* 5 3557
= 3803 3804
spec 85 127 3746
spec 3805 5 3806
* 3770 5
* 3772 17
= 3809 3752
refl 3808
law 3811
subst 3810 3770 3736 3777 3812
= 1 3809
* 3772 1
* 435 59
= 3815 3816
* 583 5
* 3818 1
* 583 59
= 3819 3820
all 3821
spec 86 127 3125
spec 3822 1 3823
spec 3817 5 3824
subst 3814 3808 3791 3825 3812
subst 3793 3808 3802 3813 3826
subst 3793 3802 3794 3807 3827
subst 3793 3794 3733 3801 3828
= 3731 3557
* 127 59
refl 3831
law 3832
subst 3830 59 64 3755 3833
subst 3732 3791 3733 3829 3834
subst 3732 3733 3196 3790 3835
subst 3560 59 112 3730 3836
subst 3194 3196 17 3556 3837
mp 3192 3125 3838
intro 3839
gen 3840
mp 3154 3190 3841
intro 3842
dne 3843
mp 3152 3125 3844
intro 3845
gen 3846
mp 3150 3151 3847
intro 3848
dne 3849
intro 3850
intro 3851
intro 3852
intro 3853
intro 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 2323 3148 3861
intro 3862
= 112 69
= 127 419
= 435 1
= 64 3191
= 1 17
= 2334 905
imp 3869 89
all 3870
imp 3871 89
+ 910 583
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3879 89
imp 3880 89
imp 901 3881
imp 3882 89
imp 3883 89
imp 247 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
= 17 1
imp 2490 3893
imp 1070 3894
imp 2688 104
imp 1538 3896
all 3897
spec 1441 435 3125
spec 3898 5 3899
spec 3895 112 3900
mp 1094 3901 3125
mp 3892 3902 3125
refl 5
law 3904
subst 3868 5 112 3903 3905
= 3770 3191
= 1 5
imp 1101 3253
imp 1184 3260
imp 3910 89
imp 3911 89
imp 1147 3912
imp 3913 89
imp 3914 89
imp 1110 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 1108 3929
imp 3930 89
imp 3909 3931
imp 3932 89
imp 2182 1461
imp 2250 1544
imp 3935 89
imp 3936 89
imp 2226 3937
imp 3938 89
imp 3939 89
imp 2190 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 2188 3954
imp 3955 89
imp 3934 3956
imp 3957 89
imp 2274 104
imp 3958 3959
imp 2455 104
imp 3221 3961
all 3962
= 2557 112
imp 3964 89
all 3965
imp 3966 89
imp 3967 1461
= 113 894
imp 3969 89
all 3970
imp 3971 89
= 1771 1119
imp 2605 1823
imp 3974 89
imp 3975 89
imp 3973 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3972 3990
imp 3991 89
imp 3968 3992
imp 3993 89
imp 3967 191
imp 2605 1848
imp 3996 89
imp 3997 89
imp 3973 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3972 4012
imp 4013 89
imp 3995 4014
imp 4015 89
imp 4016 104
imp 3994 4017
all 4018
all 4019
spec 1874 583 3125
spec 4020 435 4021
spec 3963 1 4022
spec 3960 17 4023
mp 2067 4024 3125
mp 3933 4025 3125
refl 1
law 4027
subst 3908 1 17 4026 4028
refl 419
law 4030
subst 3907 17 1 4029 4031
subst 3867 112 5 3906 4032
subst 3866 59 419 4033 3125
intro 4034
mp 2068 3125 3125
intro 4036
intro 4037
mp 2070 3125 4038
intro 4039
dne 4040
mp 2068 4035 4041
intro 4042
mp 2067 3125 3125
intro 4044
intro 4045
mp 2070 3125 4046
intro 4047
dne 4048
mp 2067 4043 4049
intro 4050
mp 2071 3125 3125
intro 4052
intro 4053
mp 2073 3125 4054
intro 4055
dne 4056
mp 2071 4051 4057
intro 4058
mp 1094 3125 3125
intro 4060
intro 4061
mp 2073 3125 4062
intro 4063
dne 4064
mp 1094 4059 4065
intro 4066
mp 2074 4067 3125
mp 3865 3125 4068
intro 4069
gen 4070
mp 2076 3125 4071
intro 4072
dne 4073
mp 3864 3125 4074
intro 4075
gen 4076
mp 2079 3125 4077
intro 4078
dne 4079
intro 4080
intro 4081
intro 4082
gen 4083
gen 4084
gen 4085
gen 4086
gen 4087
mp 2138 3863 4088
intro 4089
s 369
+ 4091 1
= 4092 17
imp 4093 89
all 4094
imp 4095 89
imp 4096 191
= 25 369
imp 4098 89
all 4099
imp 4100 89
= 1033 844
= 902 1923
imp 4103 89
all 4104
imp 4105 89
+ 1928 435
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 1920 4115
imp 4116 89
imp 4117 89
imp 247 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 1735
imp 4127 89
imp 4128 89
imp 4102 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4101 4143
imp 4144 89
imp 4097 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
all 4150
imp 2041 4151
all 4152
imp 311 191
= 25 0
imp 4155 89
all 4156
imp 4157 89
= 1033 0
= 902 234
imp 4160 89
all 4161
imp 4162 89
+ 239 435
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 289 4172
imp 4173 89
imp 4174 89
imp 247 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 1735
imp 4184 89
imp 4185 89
imp 4159 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4158 4200
imp 4201 89
imp 4154 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
all 4207
ind 2041
imp 315 890
imp 216 89
all 4211
imp 4212 89
= 892 0
imp 4183 1008
imp 4215 89
imp 4216 89
imp 4214 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4210 4233
imp 4234 89
spec 4205 0 3125
imp 315 4235
spec 1031 0 3125
spec 4237 1 4238
= 0 1
imp 4240 89
imp 4241 315
imp 97 4242
spec 210 0 3125
spec 4243 1 4244
spec 97 1 3125
mp 97 4245 4246
refl 0
law 4248
subst 191 0 1 3125 4249
mp 191 3125 4250
intro 4251
mp 4241 4247 4252
mp 315 4239 4253
mp 4235 4236 4254
intro 4255
mp 4207 3125 4256
intro 4257
imp 315 1231
imp 4183 1880
imp 4260 89
imp 4261 89
imp 4214 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4213 4276
imp 4277 89
imp 4259 4278
imp 4279 89
spec 4205 51 3125
subst 3908 1 0 3125 4028
spec 1312 0 3125
subst 4280 0 1 4282 4283
mp 4280 4281 4284
intro 4285
mp 4207 3125 4286
intro 4287
mp 192 4258 4288
intro 4289
dne 4290
gen 4291
mp 4208 4209 4292
spec 198 1 3125
mp 192 4294 3125
= 1973 112
imp 4296 89
all 4297
imp 4298 89
imp 4299 191
= 113 632
imp 4301 89
all 4302
imp 4303 89
= 1771 938
imp 2007 1848
imp 4306 89
imp 4307 89
imp 4305 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4304 4322
imp 4323 89
imp 4300 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
= 633 17
imp 4330 89
all 4331
imp 4332 89
imp 4333 191
= 25 127
imp 4335 89
all 4336
imp 4337 89
= 1033 590
imp 1796 1735
imp 4340 89
imp 4341 89
imp 4339 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4334 4358
imp 4359 89
imp 4360 89
all 4361
= 902 17
imp 4363 89
all 4364
imp 4365 89
imp 4366 191
= 25 435
imp 4368 89
all 4369
imp 4370 89
= 1033 761
imp 1503 1735
imp 4373 89
imp 4374 89
imp 4372 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4371 4389
imp 4390 89
imp 4367 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
spec 4396 1 3125
= 1644 127
imp 4398 89
all 4399
imp 4400 89
imp 4401 191
= 128 634
imp 4403 89
all 4404
imp 4405 89
= 1467 903
imp 1685 2108
imp 4408 89
imp 4409 89
imp 4407 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4406 4424
imp 4425 89
imp 4402 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
= 902 369
imp 4432 89
all 4433
imp 4434 89
imp 4435 191
= 736 435
imp 4437 89
all 4438
imp 4439 89
= 1912 761
imp 1503 1951
imp 4442 89
imp 4443 89
imp 4441 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4440 4458
imp 4459 89
imp 4436 4460
imp 4461 89
imp 4462 89
all 4463
= 2334 17
imp 4465 89
all 4466
imp 4467 89
imp 4468 191
= 25 583
imp 4470 89
all 4471
imp 4472 89
= 1033 794
= 902 1159
imp 4475 89
all 4476
imp 4477 89
+ 1164 435
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 1155 4487
imp 4488 89
imp 4489 89
imp 247 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 1735
imp 4499 89
imp 4500 89
imp 4474 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4473 4515
imp 4516 89
imp 4469 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
spec 4522 6 3125
s 844
+ 4524 1
= 4525 435
imp 4526 89
all 4527
imp 4528 89
imp 4529 191
= 2139 844
imp 4531 89
all 4532
imp 4533 89
= 2848 1043
= 169 2199
imp 4536 89
all 4537
imp 4538 89
imp 4539 286
all 4540
all 4541
s 1157
* 4543 5
s 4544
= 902 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 435
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
imp 4558 89
imp 4542 4559
imp 4560 89
imp 4561 89
imp 247 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 2556 1618
imp 4571 89
imp 4572 89
imp 4570 4573
imp 4574 89
imp 4575 89
imp 4535 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4534 4590
imp 4591 89
imp 4530 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4401 216
imp 1538 1692
imp 4599 89
imp 4600 89
imp 1685 4601
imp 4602 89
imp 4603 89
imp 4407 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4406 4618
imp 4619 89
imp 4598 4620
imp 4621 89
spec 4595 8 3125
= 4525 5
imp 4624 89
all 4625
imp 4626 89
= 18 0
imp 4627 4628
= 8 844
imp 4630 89
all 4631
imp 4632 89
= 892 1043
* 59 2497
= 4635 17
imp 4636 89
imp 999 4637
imp 4638 89
imp 4639 89
imp 965 4640
imp 4641 89
imp 4642 89
imp 4570 4643
imp 4644 89
imp 4645 89
imp 4634 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4633 4660
imp 4661 89
imp 4629 4662
imp 4663 89
subst 3561 112 168 3125 3729
= 902 112
imp 4666 89
all 4667
imp 4668 89
imp 4669 1461
= 113 435
imp 4671 89
all 4672
imp 4673 89
= 1771 761
imp 1503 1823
imp 4676 89
imp 4677 89
imp 4675 4678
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
imp 4674 4692
imp 4693 89
imp 4670 4694
imp 4695 89
= 2334 127
imp 4697 89
all 4698
imp 4699 89
imp 4700 3253
= 128 583
imp 4702 89
all 4703
imp 4704 89
= 1467 794
imp 1538 3260
imp 4707 89
imp 4708 89
imp 4498 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4705 4726
imp 4727 89
imp 4701 4728
imp 4729 89
= 2334 632
imp 4731 89
all 4732
imp 4733 89
imp 4734 191
= 633 583
imp 4736 89
all 4737
imp 4738 89
= 1578 794
imp 4498 1621
imp 4741 89
imp 4742 89
imp 4740 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4739 4757
imp 4758 89
imp 4735 4759
imp 4760 89
= 4525 632
imp 4762 89
all 4763
imp 4764 89
imp 4765 4155
= 633 844
imp 4767 89
all 4768
imp 4769 89
= 1578 1043
+ 583 127
* 59 4772
= 4773 17
imp 4774 89
imp 999 4775
imp 4776 89
imp 4777 89
imp 1614 4778
imp 4779 89
imp 4780 89
imp 4570 4781
imp 4782 89
imp 4783 89
imp 4771 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4770 4798
imp 4799 89
imp 4766 4800
imp 4801 89
imp 4761 4802
imp 4730 4803
= 1097 435
imp 4805 89
all 4806
imp 4807 89
imp 4808 1461
= 2139 590
imp 4810 89
all 4811
imp 4812 89
= 2848 894
imp 2556 1544
imp 4815 89
imp 4816 89
imp 1147 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4813 4834
imp 4835 89
imp 4809 4836
imp 4837 89
= 1097 634
imp 4839 89
all 4840
imp 4841 89
imp 4842 191
= 902 590
imp 4844 89
all 4845
imp 4846 89
+ 903 112
= 4848 894
= 633 1660
imp 4850 89
all 4851
imp 4852 89
+ 1665 127
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 1657 4862
imp 4863 89
imp 4864 89
imp 247 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 1618
imp 4874 89
imp 4875 89
imp 1147 4876
imp 4877 89
imp 4878 89
imp 4849 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4847 4893
imp 4894 89
imp 4843 4895
imp 4896 89
s 938
+ 4898 1
= 4899 634
imp 4900 89
all 4901
imp 4902 89
imp 4903 216
= 902 938
imp 4905 89
all 4906
imp 4907 89
= 4848 1511
= 169 2380
imp 4910 89
all 4911
imp 4912 89
imp 4913 286
all 4914
all 4915
s 1120
* 4917 5
s 4918
= 902 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 435
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
imp 4932 89
imp 4916 4933
imp 4934 89
imp 4935 89
imp 247 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4873 1692
imp 4945 89
imp 4946 89
imp 4944 4947
imp 4948 89
imp 4949 89
imp 4909 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4908 4964
imp 4965 89
imp 4904 4966
imp 4967 89
imp 4897 4968
imp 4838 4969
all 4970
= 2178 112
imp 4972 89
all 4973
imp 4974 89
imp 4975 1461
= 113 761
imp 4977 89
all 4978
imp 4979 89
= 1771 1035
imp 2226 1823
imp 4982 89
imp 4983 89
imp 4981 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4980 4998
imp 4999 89
imp 4976 5000
imp 5001 89
= 2178 369
imp 5003 89
all 5004
imp 5005 89
imp 5006 191
= 736 761
imp 5008 89
all 5009
imp 5010 89
= 1912 1035
imp 2226 1951
imp 5013 89
imp 5014 89
imp 5012 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5011 5029
imp 5030 89
imp 5007 5031
imp 5032 89
s 903
+ 5034 1
= 5035 369
imp 5036 89
all 5037
imp 5038 89
imp 5039 216
= 736 903
imp 5041 89
all 5042
imp 5043 89
= 1912 1476
= 169 2578
imp 5046 89
all 5047
imp 5048 89
imp 5049 286
all 5050
all 5051
s 2199
* 5053 5
s 5054
= 902 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 435
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
imp 5068 89
imp 5052 5069
imp 5070 89
imp 5071 89
imp 247 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 2010
imp 5081 89
imp 5082 89
imp 5045 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5044 5097
imp 5098 89
imp 5040 5099
imp 5100 89
imp 5033 5101
imp 5002 5102
all 5103
all 5104
spec 2036 127 3125
spec 5105 17 5106
spec 4971 5 5107
spec 4804 1 5108
mp 4696 5109 3125
mp 4462 5110 3125
subst 4664 168 112 4665 5111
mp 4622 4623 5112
intro 5113
mp 4597 3125 5114
intro 5115
gen 5116
mp 4464 4523 5117
intro 5118
dne 5119
mp 4431 3125 5120
intro 5121
gen 5122
mp 4362 4397 5123
intro 5124
dne 5125
mp 4329 3125 5126
intro 5127
gen 5128
mp 196 4295 5129
intro 5130
dne 5131
mp 4150 3125 5132
intro 5133
+ 270 1
= 5135 5
imp 5136 89
all 5137
imp 5138 89
imp 5139 1231
= 8 168
imp 5141 89
all 5142
imp 5143 89
= 892 634
= 169 1511
imp 5146 89
all 5147
imp 5148 89
imp 5149 286
all 5150
all 5151
* 5034 5
s 5153
= 902 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 435
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
imp 5167 89
imp 5152 5168
imp 5169 89
imp 5170 89
imp 247 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 1880
imp 5180 89
imp 5181 89
imp 5145 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5144 5196
imp 5197 89
imp 5140 5198
imp 5199 89
spec 4148 51 3125
= 4092 5
imp 5202 89
all 5203
imp 5204 89
imp 5205 1231
= 8 369
imp 5207 89
all 5208
imp 5209 89
= 892 844
imp 4126 1880
imp 5212 89
imp 5213 89
imp 5211 5214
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
imp 5225 89
all 5226
imp 5227 89
imp 5210 5228
imp 5229 89
imp 5206 5230
imp 5231 89
spec 1312 6 3125
subst 5232 0 1 4282 5233
mp 5200 5201 5234
intro 5235
mp 4150 3125 5236
intro 5237
mp 192 5134 5238
intro 5239
dne 5240
gen 5241
intro 5242
gen 5243
mp 4153 4293 5244
mp 2042 4090 5245
intro 5246
imp 1765 89
= 112 17
imp 5249 89
= 17 112
imp 5251 89
= 112 1
imp 5253 89
= 633 5
imp 5255 89
all 5256
imp 5257 89
imp 5254 5258
imp 706 5259
spec 210 17 3125
spec 5260 112 5261
= 902 5
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
= 8 435
imp 5268 89
all 5269
imp 5270 89
imp 5267 5271
spec 1316 112 3125
spec 5272 17 5273
mp 5248 5274 3125
mp 1770 5262 5275
= 1 112
refl 17
law 5278
subst 5277 17 112 3125 5279
mp 5249 3125 5280
intro 5281
mp 5252 5276 5282
imp 1648 4628
imp 1614 4640
imp 5285 89
imp 5286 89
imp 1685 5287
imp 5288 89
imp 5289 89
imp 1650 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 638 5304
imp 5305 89
imp 5284 5306
imp 5307 89
imp 1572 1461
imp 1614 1544
imp 5310 89
imp 5311 89
imp 1503 5312
imp 5313 89
imp 5314 89
imp 1579 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 1577 5329
imp 5330 89
imp 5309 5331
imp 5332 89
imp 1460 3253
imp 1503 4709
imp 5335 89
imp 5336 89
imp 1468 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1466 5351
imp 5352 89
imp 5334 5353
imp 5354 89
+ 632 5
= 5356 435
= 2334 435
imp 5358 89
all 5359
imp 5360 89
imp 5361 2149
imp 2556 3325
imp 5363 89
imp 5364 89
imp 4498 5365
imp 5366 89
imp 5367 89
imp 2849 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 2143 5382
imp 5383 89
imp 5362 5384
imp 5385 89
= 2334 634
imp 5387 89
all 5388
imp 5389 89
imp 5390 191
= 902 583
imp 5392 89
all 5393
imp 5394 89
= 4848 794
imp 4498 4876
imp 5397 89
imp 5398 89
imp 5396 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5395 5413
imp 5414 89
imp 5391 5415
imp 5416 89
= 4525 634
imp 5418 89
all 5419
imp 5420 89
= 113 0
imp 5421 5422
= 902 844
imp 5424 89
all 5425
imp 5426 89
= 4848 1043
+ 590 127
* 59 5429
= 5430 17
imp 5431 89
imp 999 5432
imp 5433 89
imp 5434 89
imp 4873 5435
imp 5436 89
imp 5437 89
imp 4570 5438
imp 5439 89
imp 5440 89
imp 5428 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5427 5455
imp 5456 89
imp 5423 5457
imp 5458 89
imp 5417 5459
imp 5386 5460
imp 5357 5461
+ 634 17
= 5463 583
imp 1101 1461
imp 1184 1544
imp 5466 89
imp 5467 89
imp 1147 5468
imp 5469 89
imp 5470 89
imp 1110 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 1108 5485
imp 5486 89
imp 5465 5487
imp 5488 89
= 1097 844
imp 5490 89
all 5491
imp 5492 89
imp 5493 191
= 2334 590
imp 5495 89
all 5496
imp 5497 89
+ 1043 112
= 5499 894
= 633 4545
imp 5501 89
all 5502
imp 5503 89
+ 4550 127
= 17 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5504 5510
imp 5511 89
imp 5512 89
imp 4542 5513
imp 5514 89
imp 5515 89
imp 247 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 1618
imp 5525 89
imp 5526 89
imp 1147 5527
imp 5528 89
imp 5529 89
imp 5500 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5498 5544
imp 5545 89
imp 5494 5546
imp 5547 89
= 4899 844
imp 5549 89
all 5550
imp 5551 89
imp 5552 216
= 2334 938
imp 5554 89
all 5555
imp 5556 89
= 5499 1511
imp 5524 1692
imp 5559 89
imp 5560 89
imp 4944 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5557 5578
imp 5579 89
imp 5553 5580
imp 5581 89
imp 5548 5582
imp 5489 5583
imp 5464 5584
all 5585
+ 844 17
= 5587 590
= 2178 938
imp 5589 89
all 5590
imp 5591 89
imp 5592 191
= 1097 761
imp 5594 89
all 5595
imp 5596 89
+ 1511 112
= 5598 1035
= 633 4919
imp 5600 89
all 5601
imp 5602 89
+ 4924 127
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 89
imp 4916 5612
imp 5613 89
imp 5614 89
imp 247 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 1618
imp 5624 89
imp 5625 89
imp 2226 5626
imp 5627 89
imp 5628 89
imp 5599 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5597 5643
imp 5644 89
imp 5593 5645
imp 5646 89
= 5035 938
imp 5648 89
all 5649
imp 5650 89
imp 5651 216
= 1097 903
imp 5653 89
all 5654
imp 5655 89
= 5598 1476
imp 5623 1692
imp 5658 89
imp 5659 89
imp 5080 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5656 5677
imp 5678 89
imp 5652 5679
imp 5680 89
imp 5647 5681
imp 3958 5682
imp 5588 5683
all 5684
all 5685
= 1455 761
= 2359 127
imp 5688 89
all 5689
imp 5690 89
imp 5691 1461
= 128 794
imp 5693 89
all 5694
imp 5695 89
= 1467 1156
imp 2407 1547
imp 5698 89
imp 5699 89
imp 5697 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5696 5714
imp 5715 89
imp 5692 5716
imp 5717 89
= 2359 632
imp 5719 89
all 5720
imp 5721 89
imp 5722 191
= 633 794
imp 5724 89
all 5725
imp 5726 89
= 1578 1156
imp 2407 1621
imp 5729 89
imp 5730 89
imp 5728 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5727 5745
imp 5746 89
imp 5723 5747
imp 5748 89
+ 1921 1
= 5750 632
imp 5751 89
all 5752
imp 5753 89
imp 5754 216
= 633 1043
imp 5756 89
all 5757
imp 5758 89
= 1578 1157
= 169 2730
imp 5761 89
all 5762
imp 5763 89
imp 5764 286
all 5765
all 5766
s 2380
* 5768 5
s 5769
= 902 5770
imp 5771 89
all 5772
imp 5773 89
* 1 5770
+ 5775 435
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5774 5781
imp 5782 89
imp 5783 89
imp 5767 5784
imp 5785 89
imp 5786 89
imp 247 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 1695
imp 5796 89
imp 5797 89
imp 5760 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5759 5812
imp 5813 89
imp 5755 5814
imp 5815 89
imp 5749 5816
imp 5718 5817
imp 5687 5818
all 5819
all 5820
all 5821
spec 1723 127 3125
spec 5822 112 5823
spec 5686 1 5824
spec 5586 17 5825
spec 5462 5 5826
mp 1908 5827 3125
mp 5355 5828 3125
mp 5333 5829 3125
mp 5308 3125 5830
intro 5831
gen 5832
mp 1910 5283 5833
intro 5834
dne 5835
mp 2031 3125 5836
intro 5837
imp 1648 191
imp 1685 1621
imp 5840 89
imp 5841 89
imp 1650 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 638 5856
imp 5857 89
imp 5839 5858
imp 5859 89
= 1 18
= 13 51
= 736 112
imp 5863 89
all 5864
imp 5865 89
imp 5866 1231
= 113 112
imp 5868 89
all 5869
imp 5870 89
= 1771 583
imp 1820 1288
imp 5873 89
imp 5874 89
imp 1070 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5871 5892
imp 5893 89
imp 5867 5894
imp 5895 89
imp 5866 1461
imp 1070 1823
imp 5898 89
imp 5899 89
imp 5872 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5871 5914
imp 5915 89
imp 5897 5916
imp 5917 89
= 633 127
imp 5919 89
all 5920
imp 5921 89
imp 5922 3253
= 128 127
imp 5924 89
all 5925
imp 5926 89
= 1467 590
imp 1796 4709
imp 5929 89
imp 5930 89
imp 5928 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5927 5945
imp 5946 89
imp 5923 5947
imp 5948 89
imp 5922 191
imp 1796 2108
imp 5951 89
imp 5952 89
imp 5928 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5927 5967
imp 5968 89
imp 5950 5969
imp 5970 89
imp 5971 3893
imp 5949 5972
= 902 435
imp 5974 89
all 5975
imp 5976 89
imp 5977 1461
= 2139 435
imp 5979 89
all 5980
imp 5981 89
= 2848 761
imp 1503 4817
imp 5984 89
imp 5985 89
imp 5983 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5982 6000
imp 6001 89
imp 5978 6002
imp 6003 89
imp 5977 191
imp 1503 4573
imp 6006 89
imp 6007 89
imp 5983 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 5982 6022
imp 6023 89
imp 6005 6024
imp 6025 89
imp 6026 104
imp 6004 6027
all 6028
= 2334 112
imp 6030 89
all 6031
imp 6032 89
imp 6033 1461
= 113 583
imp 6035 89
all 6036
imp 6037 89
= 1771 794
imp 4498 1823
imp 6040 89
imp 6041 89
imp 6039 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6038 6056
imp 6057 89
imp 6034 6058
imp 6059 89
imp 6033 191
imp 4498 1848
imp 6062 89
imp 6063 89
imp 6039 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6038 6078
imp 6079 89
imp 6061 6080
imp 6081 89
imp 6082 104
imp 6060 6083
all 6084
all 6085
spec 1874 17 3125
spec 6086 17 6087
spec 6029 5 6088
spec 5973 51 6089
= 7 127
imp 6091 89
all 6092
imp 6093 89
imp 6094 3253
= 1467 127
imp 1258 4709
imp 6097 89
imp 6098 89
imp 6096 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 706 6113
imp 6114 89
imp 6095 6115
imp 6116 89
subst 6117 112 17 3125 3125
mp 5918 6090 6118
spec 1901 17 3125
mp 5896 6119 6120
subst 3868 5 51 6121 3905
= 302 51
imp 1642 191
imp 1572 6124
imp 4519 191
imp 4468 6126
all 6127
spec 1760 112 3125
spec 6128 168 6129
spec 6125 1 6130
= 7 632
imp 6132 89
all 6133
imp 6134 89
subst 3561 112 17 3125 3729
spec 92 168 3125
subst 6135 17 112 6136 6137
mp 1906 6131 6138
mp 1972 6139 3125
subst 3908 1 0 6140 4028
add0 51
law 6142
subst 6123 0 1 6141 6143
subst 5862 51 5 6122 6144
refl 8
law 6146
subst 5861 8 51 6145 6147
imp 6135 1231
= 1578 127
imp 1614 1288
imp 6151 89
imp 6152 89
imp 1258 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 5258 6170
imp 6171 89
imp 6149 6172
imp 6173 89
= 369 193
refl 168
law 6176
subst 6175 17 112 6136 6177
spec 1901 168 3125
subst 6174 168 369 6178 6179
subst 5860 51 8 6148 6180
mp 2031 3125 6181
intro 6182
mp 5250 5838 6183
intro 6184
dne 6185
mp 2031 3125 6186
intro 6187
= 13 0
imp 2129 191
imp 1460 6190
spec 6128 17 6129
spec 6191 5 6192
mp 1765 6193 3125
mp 1844 6194 3125
subst 3868 5 0 6195 3905
= 2 0
= 113 369
imp 6198 89
all 6199
imp 6200 89
imp 706 5266
imp 1460 6202
= 2334 5
imp 6204 89
all 6205
imp 6206 89
imp 108 6207
imp 4468 6208
all 6209
spec 125 369 3125
spec 6210 17 6211
spec 6203 168 6212
mp 1765 6213 3125
spec 102 17 3125
mp 6201 6214 6215
mp 1906 6131 6216
mp 1972 6217 3125
subst 3908 1 0 6218 4028
add0 0
law 6220
subst 6197 0 1 6219 6221
subst 6189 0 5 6196 6222
subst 5861 8 0 6223 6147
= 1644 5
imp 6225 89
all 6226
imp 6227 89
imp 6228 890
= 8 634
imp 6230 89
all 6231
imp 6232 89
= 892 903
imp 1685 1008
imp 6235 89
imp 6236 89
imp 6234 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6233 6251
imp 6252 89
imp 6229 6253
imp 6254 89
imp 6228 6255
spec 1031 369 3125
spec 6256 168 6257
= 1644 6
imp 6259 89
all 6260
imp 6261 89
imp 5266 6262
spec 175 369 3125
spec 6263 17 6264
mp 1765 6265 3125
mp 1977 6258 6266
subst 5860 0 8 6224 6267
mp 2031 3125 6268
intro 6269
mp 5248 6188 6270
intro 6271
dne 6272
intro 6273
intro 6274
gen 6275
gen 6276
gen 6277
gen 6278
mp 2037 5247 6279
intro 6280
spec 888 1 3125
= 169 17
imp 6283 89
all 6284
imp 6285 89
imp 6286 1231
= 25 17
imp 6288 89
all 6289
imp 6290 89
= 1033 435
imp 1094 1288
imp 6293 89
imp 6294 89
imp 930 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6291 6312
imp 6313 89
imp 6287 6314
imp 6315 89
* 52 51
= 6317 1
+ 5 0
= 6319 5
+ 17 0
= 6321 17
= 1283 5
imp 6323 5896
imp 1341 6324
imp 1437 6325
imp 1437 6326
imp 6322 6327
+ 112 0
= 6329 112
imp 5922 1231
imp 1538 1288
imp 6332 89
imp 6333 89
imp 1796 6334
imp 6335 89
imp 6336 89
imp 5928 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 5927 6351
imp 6352 89
imp 6331 6353
imp 6354 89
imp 1284 6355
imp 1341 6356
imp 2104 6357
imp 2177 6358
imp 6330 6359
all 6360
+ 127 0
= 6362 127
imp 5977 1231
imp 2556 1288
imp 6365 89
imp 6366 89
imp 1503 6367
imp 6368 89
imp 6369 89
imp 5983 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 5982 6384
imp 6385 89
imp 6364 6386
imp 6387 89
imp 1284 6388
imp 1341 6389
imp 965 6390
imp 1258 6391
imp 6363 6392
all 6393
all 6394
= 2334 583
imp 6396 89
all 6397
imp 6398 89
imp 6399 1231
= 1104 583
imp 6401 89
all 6402
imp 6403 89
= 1109 794
imp 1184 1288
imp 6406 89
imp 6407 89
imp 4498 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6404 6425
imp 6426 89
imp 6400 6427
imp 6428 89
imp 1284 6429
imp 999 6430
imp 1094 6431
imp 930 6432
imp 6292 6433
all 6434
all 6435
all 6436
= 1097 590
imp 6438 89
all 6439
imp 6440 89
imp 6441 1102
= 2184 590
imp 6443 89
all 6444
imp 6445 89
= 2189 894
imp 2250 1190
imp 6448 89
imp 6449 89
imp 1147 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6446 6467
imp 6468 89
imp 6442 6469
imp 6470 89
imp 1096 6471
imp 999 6472
imp 1820 6473
imp 1070 6474
imp 5872 6475
all 6476
all 6477
all 6478
all 6479
= 2178 583
imp 6481 89
all 6482
imp 6483 89
imp 6484 1102
= 1104 761
imp 6486 89
all 6487
imp 6488 89
= 1109 1035
imp 2226 1193
imp 6491 89
imp 6492 89
imp 6490 6493
imp 6494 89
imp 6495 89
all 6496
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
imp 6489 6507
imp 6508 89
imp 6485 6509
imp 6510 89
imp 1096 6511
imp 999 6512
imp 1094 6513
imp 1796 6514
imp 4339 6515
all 6516
all 6517
all 6518
all 6519
all 6520
spec 1225 5 3125
spec 6521 5 6522
spec 6480 51 6523
spec 6437 0 6524
spec 6395 1 6525
spec 6361 1 6526
spec 6328 51 6527
add0 5
law 6529
mp 6320 6528 6530
mp 843 6531 3125
mp 843 6532 3125
mp 301 6533 3125
* 5 51
* 6535 51
= 6536 1
spec 53 1 3125
= 6536 52
refl 6317
law 6540
subst 6539 52 1 6538 6541
subst 6537 52 1 6538 6542
mp 6318 6534 6543
mp 6316 3125 6544
intro 6545
gen 6546
mp 887 6282 6547
intro 6548
dne 6549
gen 6550
mp 1902 6281 6551
intro 6552
= 127 112
imp 999 89
all 6555
spec 888 17 3125
= 435 127
= 69 193
imp 6559 89
all 6560
= 59 0
imp 6562 89
spec 198 59 3125
= 0 59
imp 315 4241
spec 189 0 3125
spec 6566 59 6567
= 302 148
imp 6569 89
all 6570
imp 6571 89
imp 315 6572
imp 564 6573
spec 322 5 3125
spec 6574 1 6575
imp 2688 315
spec 1726 583 3125
spec 6577 5 6578
mp 1820 6579 3125
mp 311 6576 6580
= 736 940
imp 6582 89
all 6583
imp 6584 89
+ 945 112
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 6593 89
imp 937 6594
imp 6595 89
imp 6596 89
imp 247 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 315
spec 1726 112 3125
spec 6606 1 6607
mp 999 6608 3125
mp 315 6581 6609
mp 319 6568 6610
= 1 69
refl 59
law 6613
subst 6612 59 0 3125 6614
mp 6565 6611 6615
intro 6616
mp 6563 6564 6617
= 583 435
* 583 193
* 435 193
= 6620 6621
* 590 193
= 6623 6620
= 590 583
imp 6624 6625
* 761 193
= 6627 221
= 761 5
imp 6628 6629
all 6630
spec 229 583 3125
spec 6631 435 6632
spec 6626 1 6633
* 590 1
* 583 1
= 6635 6636
* 590 419
= 6638 1
* 69 583
* 419 590
= 6641 1
= 127 1
* 419 583
= 6644 1
* 5 3558
* 583 419
= 1 6647
= 6647 1
* 17 112
* 583 6650
= 6651 1
* 583 112
* 17 6653
= 6654 70
* 1 583
= 6636 6656
spec 66 435 3125
spec 6657 17 6658
refl 3796
law 6660
subst 6655 3795 3558 6659 6661
* 3738 17
* 17 583
* 6664 1
* 17 6636
= 6665 6666
spec 3763 435 3764
spec 6667 17 6668
* 583 17
* 6670 112
* 1 112
= 6671 6672
spec 6657 5 6658
refl 3809
law 6675
subst 6673 3772 3738 6674 6676
= 1 6671
* 6670 1
* 583 70
= 6679 6680
* 590 5
* 6682 1
* 590 59
= 6683 6684
all 6685
spec 86 435 3125
spec 6686 5 6687
spec 6681 17 6688
subst 6678 3809 3792 6689 6676
subst 6652 3809 6663 6677 6690
subst 6652 6663 3796 6669 6691
subst 6652 3796 6646 6662 6692
= 6647 6636
= 324 6672
spec 66 17 3125
spec 6695 5 6696
refl 3731
law 6698
subst 6694 69 3742 6697 6699
subst 6649 3792 6646 6693 6700
subst 6648 3731 6646 6701 6699
* 3742 435
* 6650 1
* 17 324
= 6704 6705
spec 3763 17 3764
spec 6706 435 6707
= 6644 6656
refl 3749
law 6710
subst 6709 69 3742 6697 6711
subst 6645 6703 6646 6708 6712
subst 6645 6646 3731 6702 6713
= 1 6644
= 5429 761
imp 2363 2504
* 59 794
= 6718 17
imp 6719 89
imp 999 6720
imp 6721 89
imp 6722 89
imp 2431 6723
imp 6724 89
imp 6725 89
imp 2407 6726
imp 6727 89
imp 6728 89
imp 2371 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 2369 6743
imp 6744 89
imp 6717 6745
imp 6746 89
imp 2561 2704
* 59 894
= 6749 17
imp 6750 89
imp 999 6751
imp 6752 89
imp 6753 89
imp 2629 6754
imp 6755 89
imp 6756 89
imp 2605 6757
imp 6758 89
imp 6759 89
imp 2569 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 2567 6774
imp 6775 89
imp 6748 6776
imp 6777 89
+ 761 435
= 6779 794
* 324 583
= 6781 127
imp 2311 6782
imp 3245 6783
imp 3310 6784
imp 6780 6785
imp 6778 6786
= 590 0
imp 2713 6788
* 59 1035
= 6790 17
imp 6791 89
imp 999 6792
imp 6793 89
imp 6794 89
imp 2781 6795
imp 6796 89
imp 6797 89
imp 2757 6798
imp 6799 89
imp 6800 89
imp 2721 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 2719 6815
imp 6816 89
imp 6789 6817
imp 6818 89
+ 794 583
= 6820 894
= 2178 1122
imp 6822 89
all 6823
imp 6824 89
+ 1127 761
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 89
imp 1118 6834
imp 6835 89
imp 6836 89
imp 247 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 3320 435
imp 2490 6846
imp 1184 6847
imp 6845 6848
imp 6821 6849
imp 6819 6850
all 6851
= 761 0
imp 2863 6853
* 59 1156
= 6855 17
imp 6856 89
imp 999 6857
imp 6858 89
imp 6859 89
imp 2931 6860
imp 6861 89
imp 6862 89
imp 2907 6863
imp 6864 89
imp 6865 89
imp 2871 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 2869 6880
imp 6881 89
imp 6854 6882
imp 6883 89
+ 894 590
= 6885 1035
imp 2688 1186
imp 2250 6887
imp 2226 6888
imp 6886 6889
imp 6884 6890
all 6891
all 6892
= 794 0
imp 3396 6894
* 59 1119
= 6896 17
imp 6897 89
imp 999 6898
imp 6899 89
imp 6900 89
imp 3428 6901
imp 6902 89
imp 6903 89
imp 3059 6904
imp 6905 89
imp 6906 89
imp 3404 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 3402 6921
imp 6922 89
imp 6895 6923
imp 6924 89
imp 999 6719
imp 2431 6926
imp 2407 6927
imp 2371 6928
imp 6925 6929
all 6930
all 6931
all 6932
= 3461 1119
imp 6934 89
all 6935
imp 6936 89
imp 6937 1102
+ 1119 1
= 6939 1148
imp 6940 89
all 6941
imp 6942 89
+ 2191 112
= 6944 2372
= 633 3034
imp 6946 89
all 6947
imp 6948 89
+ 3039 127
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 89
imp 3031 6958
imp 6959 89
imp 6960 89
imp 247 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 1190
imp 6970 89
imp 6971 89
imp 3507 6972
imp 6973 89
imp 6974 89
imp 6945 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6943 6989
imp 6990 89
imp 6938 6991
imp 6992 89
imp 2629 1443
imp 2605 6994
imp 2569 6995
imp 6993 6996
all 6997
all 6998
all 6999
all 7000
+ 2380 1
= 7002 583
imp 7003 89
all 7004
imp 7005 89
imp 7006 1102
= 1104 1111
imp 7008 89
all 7009
imp 7010 89
= 1109 2570
v n23
= 169 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 286
all 7018
all 7019
s 3024
* 7021 5
s 7022
= 902 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 435
= 17 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
imp 7036 89
imp 7020 7037
imp 7038 89
imp 7039 89
imp 247 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 1193
imp 7049 89
imp 7050 89
imp 7012 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7011 7065
imp 7066 89
imp 7007 7067
imp 7068 89
= 1033 1148
imp 2757 1444
imp 7070 7071
imp 7069 7072
all 7073
all 7074
all 7075
all 7076
all 7077
spec 1453 761 3125
spec 7078 590 7079
spec 7001 435 7080
spec 6933 127 7081
spec 6893 112 7082
spec 6852 17 7083
spec 6787 5 7084
mp 6747 7085 3125
mp 6716 7086 3125
mp 3245 7087 3125
mp 1796 7088 3125
mp 965 7089 3125
subst 6715 3749 112 7090 6711
subst 6643 3749 3731 6714 7091
imp 2363 2704
imp 2431 6754
imp 7094 89
imp 7095 89
imp 2407 7096
imp 7097 89
imp 7098 89
imp 2371 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 2369 7113
imp 7114 89
imp 7093 7115
imp 7116 89
imp 2561 6788
imp 2629 6795
imp 7119 89
imp 7120 89
imp 2605 7121
imp 7122 89
imp 7123 89
imp 2569 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 2567 7138
imp 7139 89
imp 7118 7140
imp 7141 89
* 324 590
= 7143 127
imp 2311 7144
imp 3245 7145
imp 3310 7146
imp 6780 7147
imp 7142 7148
imp 2713 6853
imp 2781 6860
imp 7151 89
imp 7152 89
imp 2757 7153
imp 7154 89
imp 7155 89
imp 2721 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 2719 7170
imp 7171 89
imp 7150 7172
imp 7173 89
= 1185 435
imp 2490 7175
imp 1184 7176
imp 6845 7177
imp 6821 7178
imp 7174 7179
all 7180
imp 2863 6894
imp 2931 6901
imp 7183 89
imp 7184 89
imp 2907 7185
imp 7186 89
imp 7187 89
imp 2871 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 2869 7202
imp 7203 89
imp 7182 7204
imp 7205 89
imp 2688 6719
imp 2250 7207
imp 2226 7208
imp 6886 7209
imp 7206 7210
all 7211
all 7212
= 894 0
imp 3396 7214
* 59 1148
= 7216 17
imp 7217 89
imp 999 7218
imp 7219 89
imp 7220 89
imp 3428 7221
imp 7222 89
imp 7223 89
imp 3059 7224
imp 7225 89
imp 7226 89
imp 3404 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 3402 7241
imp 7242 89
imp 7215 7243
imp 7244 89
imp 999 6750
imp 2431 7246
imp 2407 7247
imp 2371 7248
imp 7245 7249
all 7250
all 7251
all 7252
spec 7001 583 7080
spec 7253 127 7254
spec 7213 112 7255
spec 7181 17 7256
spec 7149 5 7257
mp 7117 7258 3125
mp 6716 7259 3125
mp 3245 7260 3125
mp 1796 7261 3125
mp 965 7262 3125
subst 6642 112 3731 7092 7263
* 5 6664
= 1 6641
* 3742 583
spec 6706 583 6707
* 1 590
= 6641 7269
refl 6640
law 7271
subst 7270 69 3742 6697 7272
subst 6642 7267 7265 7268 7273
subst 7266 6640 7265 7274 7272
* 583 3742
* 590 6650
= 7277 1
* 5 6670
* 590 112
* 17 7280
= 7281 70
= 6635 7269
spec 66 583 3125
spec 7283 17 7284
refl 7279
law 7286
subst 7282 6670 6664 7285 7287
* 5 583
* 7289 17
* 17 590
* 7291 1
* 17 6635
= 7292 7293
spec 3763 583 3764
spec 7294 17 7295
* 3818 17
* 590 17
* 7298 112
= 7299 6672
spec 7283 5 7284
refl 7297
law 7302
subst 7300 3818 7289 7301 7303
= 1 7299
* 7298 1
* 590 70
= 7306 7307
* 761 5
* 7309 1
* 761 59
= 7310 7311
all 7312
spec 86 583 3125
spec 7313 5 7314
spec 7308 17 7315
subst 7305 7297 7276 7316 7303
subst 7278 7297 7290 7304 7317
subst 7278 7290 7279 7296 7318
subst 7278 7279 7265 7288 7319
= 6638 6635
* 583 69
refl 7322
law 7323
subst 7321 69 3742 6697 7324
subst 6639 7276 7265 7320 7325
subst 6639 7265 6640 7275 7326
subst 6639 6640 3731 7264 7327
subst 6637 69 193 3125 7328
mp 6622 6634 7329
mp 6619 3125 7330
intro 7331
gen 7332
mp 6561 6618 7333
intro 7334
dne 7335
mp 6558 3125 7336
intro 7337
gen 7338
mp 6556 6557 7339
intro 7340
dne 7341
mp 6554 3125 7342
intro 7343
gen 7344
mp 3150 3151 7345
intro 7346
dne 7347
mp 5249 3125 7348
intro 7349
gen 7350
mp 3150 3151 7351
intro 7352
dne 7353
mp 37 3125 7354
intro 7355
gen 7356
mp 1769 5275 7357
intro 7358
dne 7359
mp 104 3125 7360
intro 7361
spec 6191 1 6192
mp 1765 7363 3125
mp 1869 7364 3125
subst 3908 1 0 7365 4028
subst 3893 0 1 7366 6195
mp 104 3125 7367
intro 7368
mp 5248 7362 7369
intro 7370
dne 7371
intro 7372
intro 7373
gen 7374
gen 7375
gen 7376
gen 7377
mp 1875 6553 7378
intro 7379
mp 1732 3125 3125
intro 7381
intro 7382
mp 1755 3125 7383
intro 7384
dne 7385
mp 1731 7386 3125
intro 7387
intro 7388
gen 7389
gen 7390
gen 7391
mp 1761 7380 7392
intro 7393
imp 1368 315
all 7395
imp 1726 7396
all 7397
imp 1341 315
all 7399
ind 1726
spec 1343 1 3125
mp 1341 7402 3125
subst 3908 1 51 7403 4028
spec 306 0 3125
subst 315 51 1 7404 7405
intro 7406
gen 7407
mp 7400 7401 7408
= 169 938
imp 7410 89
all 7411
imp 7412 89
imp 7413 286
all 7414
all 7415
* 1643 5
s 7417
= 736 7418
imp 7419 89
all 7420
imp 7421 89
* 1 7418
+ 7423 112
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
imp 7431 89
imp 7416 7432
imp 7433 89
imp 7434 89
imp 247 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
= 5 374
imp 7444 89
imp 999 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7443 7450
spec 1412 5 3125
spec 7451 1 7452
mp 1368 7453 3125
subst 3868 5 1403 3125 3905
= 302 369
imp 7456 89
all 7457
imp 7458 89
= 302 632
imp 7460 89
all 7461
imp 7462 89
= 302 639
imp 7464 89
all 7465
imp 7466 89
imp 315 7467
imp 7463 7468
spec 322 168 3125
spec 7469 1 7470
spec 306 17 3125
mp 7459 7471 7472
imp 999 315
spec 7474 1 3125
mp 1402 7475 3125
mp 315 7473 7476
subst 315 1403 5 7455 7477
intro 7478
mp 1404 3125 3125
intro 7480
intro 7481
mp 1406 3125 7482
intro 7483
dne 7484
mp 1404 7479 7485
intro 7486
mp 1402 3125 3125
intro 7488
intro 7489
mp 1406 3125 7490
intro 7491
dne 7492
mp 1402 7487 7493
intro 7494
mp 1407 7495 3125
mp 311 3125 7496
intro 7497
gen 7498
mp 1409 7454 7499
intro 7500
dne 7501
intro 7502
gen 7503
intro 7504
gen 7505
mp 7398 7409 7506
mp 1727 7394 7507
intro 7508
imp 5421 4628
imp 4873 4640
imp 7511 89
imp 7512 89
imp 4570 7513
imp 7514 89
imp 7515 89
imp 5428 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 5427 7530
imp 7531 89
imp 7510 7532
imp 7533 89
+ 112 17
= 7535 0
imp 5552 7536
* 59 2697
= 7538 17
imp 7539 89
imp 999 7540
imp 7541 89
imp 7542 89
imp 5524 7543
imp 7544 89
imp 7545 89
imp 4944 7546
imp 7547 89
imp 7548 89
imp 5558 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 5557 7563
imp 7564 89
imp 7537 7565
imp 7566 89
imp 5651 4214
* 59 3285
= 7569 17
imp 7570 89
imp 999 7571
imp 7572 89
imp 7573 89
imp 5623 7574
imp 7575 89
imp 7576 89
imp 5080 7577
imp 7578 89
imp 7579 89
imp 5657 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 5656 7594
imp 7595 89
imp 7568 7596
imp 7597 89
* 634 1
* 973 7599
* 7600 892
* 938 17
= 7601 7602
* 903 112
s 7604
+ 7605 1
= 7606 5154
imp 7607 89
all 7608
imp 7609 89
+ 5159 7604
= 17 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
imp 7618 89
imp 5152 7619
imp 7620 89
imp 7621 89
imp 247 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
* 1043 127
s 7631
+ 7632 1
= 7633 1923
imp 7634 89
all 7635
imp 7636 89
+ 1928 7631
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 1920 7646
imp 7647 89
imp 7648 89
imp 247 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
* 1511 435
s 7658
+ 7659 1
= 7660 1589
imp 7661 89
all 7662
imp 7663 89
+ 1594 7658
= 17 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7664 7670
imp 7671 89
imp 7672 89
imp 1586 7673
imp 7674 89
imp 7675 89
imp 247 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
+ 844 634
= 7685 938
+ 938 844
= 7687 903
* 1476 583
s 7689
+ 7690 1
= 7691 1660
imp 7692 89
all 7693
imp 7694 89
+ 1665 7689
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 1657 7704
imp 7705 89
imp 7706 89
imp 247 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
= 736 1923
imp 7716 89
all 7717
imp 7718 89
+ 1928 112
= 17 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7719 7725
imp 7726 89
imp 7727 89
imp 1920 7728
imp 7729 89
imp 7730 89
imp 247 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
* 7602 1
* 7740 1686
= 7741 7604
= 5750 903
imp 7743 89
all 7744
imp 7745 89
= 1686 0
imp 7746 7747
= 2178 1043
imp 7749 89
all 7750
imp 7751 89
+ 1476 112
= 7753 1157
= 633 5055
imp 7755 89
all 7756
imp 7757 89
+ 5060 127
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 89
imp 5052 7767
imp 7768 89
imp 7769 89
imp 247 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
* 59 3350
= 7779 17
imp 7780 89
imp 999 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
imp 7786 89
imp 5795 7787
imp 7788 89
imp 7789 89
imp 7754 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7752 7804
imp 7805 89
imp 7748 7806
imp 7807 89
imp 7742 7808
imp 7739 7809
imp 7684 7810
imp 7715 7811
imp 7688 7812
+ 903 938
= 7814 1043
* 1157 590
s 7816
+ 7817 1
= 7818 4545
imp 7819 89
all 7820
imp 7821 89
+ 4550 7816
= 17 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
imp 7830 89
imp 4542 7831
imp 7832 89
imp 7833 89
imp 247 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
= 736 1589
imp 7843 89
all 7844
imp 7845 89
+ 1594 112
= 17 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
imp 7854 89
imp 1586 7855
imp 7856 89
imp 7857 89
imp 247 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
= 4635 7631
+ 1587 1
= 7868 1043
imp 7869 89
all 7870
imp 7871 89
= 2497 0
imp 7872 7873
= 2359 1511
imp 7875 89
all 7876
imp 7877 89
+ 1157 112
= 7879 1120
= 169 2880
imp 7881 89
all 7882
imp 7883 89
imp 7884 286
all 7885
all 7886
s 2578
* 7888 5
s 7889
= 902 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 435
= 17 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
imp 7903 89
imp 7887 7904
imp 7905 89
imp 7906 89
imp 247 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 633 5770
imp 7916 89
all 7917
imp 7918 89
+ 5775 127
= 17 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7919 7925
imp 7926 89
imp 7927 89
imp 5767 7928
imp 7929 89
imp 7930 89
imp 247 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
+ 894 794
* 59 7940
= 7941 17
imp 7942 89
imp 999 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 89
imp 7915 7949
imp 7950 89
imp 7951 89
imp 7880 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7878 7966
imp 7967 89
imp 7874 7968
imp 7969 89
imp 7867 7970
imp 7866 7971
imp 4873 7972
imp 7842 7973
imp 7815 7974
all 7975
+ 1043 903
= 7977 1511
= 736 1660
imp 7979 89
all 7980
imp 7981 89
+ 1665 112
= 17 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7982 7988
imp 7989 89
imp 7990 89
imp 1657 7991
imp 7992 89
imp 7993 89
imp 247 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
+ 1658 1
= 8003 1511
imp 8004 89
all 8005
imp 8006 89
= 2697 0
imp 8007 8008
= 2557 1476
imp 8010 89
all 8011
imp 8012 89
+ 1120 112
= 8014 2199
= 169 3032
imp 8016 89
all 8017
imp 8018 89
imp 8019 286
all 8020
all 8021
s 2730
* 8023 5
s 8024
= 902 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 435
= 17 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
imp 8038 89
imp 8022 8039
imp 8040 89
imp 8041 89
imp 247 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
= 633 7890
imp 8051 89
all 8052
imp 8053 89
+ 7895 127
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 89
imp 7887 8063
imp 8064 89
imp 8065 89
imp 247 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
+ 1035 894
* 59 8075
= 8076 17
imp 8077 89
imp 999 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
imp 8083 89
imp 8050 8084
imp 8085 89
imp 8086 89
imp 8015 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8013 8101
imp 8102 89
imp 8009 8103
imp 8104 89
imp 7539 8105
imp 8002 8106
imp 5524 8107
imp 4944 8108
imp 7978 8109
all 8110
all 8111
+ 4543 1
= 8113 1476
imp 8114 89
all 8115
imp 8116 89
= 3285 0
imp 8117 8118
= 2709 1157
imp 8120 89
all 8121
imp 8122 89
+ 2199 112
= 8124 2380
= 169 3480
imp 8126 89
all 8127
imp 8128 89
imp 8129 286
all 8130
all 8131
s 2880
* 8133 5
s 8134
= 902 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 435
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
imp 8148 89
imp 8132 8149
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
= 633 8025
imp 8161 89
all 8162
imp 8163 89
+ 8030 127
= 17 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8172 89
imp 8022 8173
imp 8174 89
imp 8175 89
imp 247 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
+ 1156 1035
* 59 8185
= 8186 17
imp 8187 89
imp 999 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
imp 8193 89
imp 8160 8194
imp 8195 89
imp 8196 89
imp 8125 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8123 8211
imp 8212 89
imp 8119 8213
imp 8214 89
imp 7570 8215
imp 999 8216
imp 5623 8217
imp 5080 8218
imp 5657 8219
all 8220
all 8221
all 8222
+ 4917 1
= 8224 1157
imp 8225 89
all 8226
imp 8227 89
imp 8228 1102
= 2859 1120
imp 8230 89
all 8231
imp 8232 89
+ 2380 112
= 8234 2578
= 169 7021
imp 8236 89
all 8237
imp 8238 89
imp 8239 286
all 8240
all 8241
s 3032
* 8243 5
s 8244
= 902 8245
imp 8246 89
all 8247
imp 8248 89
* 1 8245
+ 8250 435
= 17 8251
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 8249 8256
imp 8257 89
imp 8258 89
imp 8242 8259
imp 8260 89
imp 8261 89
imp 247 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
= 633 8135
imp 8271 89
all 8272
imp 8273 89
+ 8140 127
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 8132 8283
imp 8284 89
imp 8285 89
imp 247 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 1190
imp 8295 89
imp 8296 89
imp 8270 8297
imp 8298 89
imp 8299 89
imp 8235 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8233 8314
imp 8315 89
imp 8229 8316
imp 8317 89
imp 1096 8318
imp 999 8319
imp 7778 8320
imp 5795 8321
imp 7754 8322
all 8323
all 8324
all 8325
all 8326
= 1033 1120
+ 5053 1
= 8329 583
imp 8330 89
all 8331
imp 8332 89
imp 8333 1102
= 1104 2199
imp 8335 89
all 8336
imp 8337 89
= 1109 2730
s 3472
= 169 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 286
all 8345
all 8346
s 3480
* 8348 5
s 8349
= 902 8350
imp 8351 89
all 8352
imp 8353 89
* 1 8350
+ 8355 435
= 17 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8354 8361
imp 8362 89
imp 8363 89
imp 8347 8364
imp 8365 89
imp 8366 89
imp 247 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 1193
imp 8376 89
imp 8377 89
imp 8339 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8338 8392
imp 8393 89
imp 8334 8394
imp 8395 89
imp 1096 8396
imp 999 8397
imp 1094 8398
imp 7915 8399
imp 8328 8400
all 8401
all 8402
all 8403
all 8404
all 8405
spec 1225 938 3125
spec 8406 844 8407
spec 8327 892 8408
spec 8223 634 8409
spec 8112 7602 8410
spec 7976 973 8411
spec 7813 7599 8412
= 7687 1
+ 844 435
s 8415
+ 938 583
s 8417
= 8418 193
refl 8416
law 8420
subst 8419 8415 590 3125 8421
+ 435 583
+ 51 8423
+ 51 8424
= 1 8418
= 8418 1
+ 8424 51
+ 583 590
+ 51 8429
+ 8430 51
= 8431 1
+ 8423 51
+ 51 8433
+ 8429 51
+ 51 8435
= 8436 302
= 8435 1
+ 51 583
+ 435 8439
+ 583 302
+ 51 1104
= 8441 8442
+ 590 8
+ 5 2184
= 8444 8445
all 8446
spec 34 435 3125
spec 8447 51 8448
spec 8443 583 8449
+ 583 51
+ 435 8451
+ 590 51
+ 583 8453
= 8454 1104
+ 1 590
= 2184 8456
spec 15 583 3125
spec 8457 51 8458
refl 8452
law 8460
subst 8455 8451 8439 8459 8461
+ 8429 1
+ 583 2184
= 8463 8464
+ 590 5
+ 8466 1
= 8467 8444
all 8468
spec 23 435 3125
spec 8469 583 8470
spec 8465 51 8471
subst 8438 8452 8440 8462 8472
subst 8438 8440 8424 8450 8473
refl 8434
law 8475
subst 8437 8433 8424 8474 8476
+ 8430 1
+ 51 8463
= 8478 8479
+ 51 5
+ 8481 1
+ 51 8
= 8482 8483
all 8484
spec 23 51 3125
spec 8485 8423 8486
spec 8480 51 8487
subst 8432 8434 8425 8477 8488
s 8424
= 1 8431
+ 8424 0
s 8492
+ 8430 0
s 8494
= 8495 193
add0 8424
law 8497
refl 8493
law 8499
subst 8496 8492 8424 8498 8500
addS 8424 0
law 8502
subst 8432 8493 8490 8501 8503
refl 8428
law 8505
subst 8491 8428 8490 8504 8506
= 8417 1
+ 8439 435
+ 51 590
+ 8510 583
= 8511 1
+ 51 2497
+ 51 2697
= 8514 302
spec 8457 435 8458
refl 8513
law 8517
subst 8515 2497 8423 8516 8518
+ 8510 1
+ 51 2184
= 8520 8521
spec 8485 583 8486
spec 8522 435 8523
subst 8512 8513 8424 8519 8524
+ 1 583
= 8417 8526
= 938 1
= 1 8453
= 8453 1
+ 583 0
s 8531
+ 590 0
s 8533
= 8534 193
add0 583
law 8536
refl 8532
law 8538
subst 8535 8531 583 8537 8539
addS 583 0
law 8541
subst 8530 8532 844 8540 8542
refl 8451
law 8544
subst 8529 8451 844 8543 8545
subst 8528 8451 8439 8459 8546
refl 8415
law 8548
subst 8527 844 8439 8547 8549
subst 8508 8509 8424 8525 8550
subst 8419 8415 8424 8551 8421
subst 8427 8490 8428 8507 8552
subst 8427 8428 8425 8489 8553
subst 8426 8416 8425 8554 8421
+ 51 435
+ 8439 8556
+ 8510 8439
= 8558 1
+ 583 8556
+ 51 8560
+ 590 8439
+ 51 8562
= 8563 302
= 8562 1
+ 590 302
= 8566 8521
+ 761 8
+ 5 2365
= 8568 8569
all 8570
spec 34 583 3125
spec 8571 51 8572
spec 8567 435 8573
subst 8565 8513 8424 8519 8574
refl 8561
law 8576
subst 8564 8560 8424 8575 8577
spec 8522 8556 8523
subst 8559 8561 8425 8578 8579
+ 8439 634
+ 8510 844
= 8582 8520
= 844 1
+ 435 51
= 1104 8526
spec 15 435 3125
spec 8586 51 8587
= 1 8451
= 8451 1
+ 435 0
s 8591
= 8532 193
add0 435
law 8594
refl 8592
law 8596
subst 8593 8591 435 8595 8597
addS 435 0
law 8599
subst 8590 8592 634 8598 8600
refl 8585
law 8602
subst 8589 8585 634 8601 8603
subst 8584 8585 8556 8588 8604
refl 8581
law 8606
subst 8583 634 8556 8605 8607
+ 1 844
= 7687 8609
refl 7685
law 8611
subst 8610 844 8439 8547 8612
subst 8414 8581 8557 8608 8613
subst 8414 8557 8425 8580 8614
subst 8414 8425 8416 8555 8615
subst 8414 8416 938 8422 8616
mp 7686 8413 8617
* 1476 112
s 8619
+ 8620 1
= 8621 1660
imp 8622 89
all 8623
imp 8624 89
+ 1665 8619
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 89
imp 1657 8634
imp 8635 89
imp 8636 89
imp 247 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 2840 8645
spec 884 590 3125
spec 8646 17 8647
mp 1796 8648 3125
mp 7684 8618 8649
* 1511 112
s 8651
+ 8652 1
= 8653 1589
imp 8654 89
all 8655
imp 8656 89
+ 1594 8651
= 17 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
imp 8665 89
imp 1586 8666
imp 8667 89
imp 8668 89
imp 247 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 2688 8677
spec 884 583 3125
spec 8678 5 8679
mp 1820 8680 3125
mp 7657 8650 8681
* 1043 112
s 8683
+ 8684 1
= 8685 1923
imp 8686 89
all 8687
imp 8688 89
+ 1928 8683
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 1920 8698
imp 8699 89
imp 8700 89
imp 247 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 2490 8709
spec 884 435 3125
spec 8710 1 8711
mp 2311 8712 3125
mp 7630 8682 8713
* 7602 973
* 8715 1686
= 8716 1
* 5 7599
* 8718 127
* 844 8719
* 973 1
* 8721 112
* 634 8722
+ 8720 8723
* 17 973
* 8725 435
* 938 8726
* 7602 5
* 8728 127
* 844 8729
+ 8727 8730
= 8731 1
* 844 17
* 634 17
+ 8733 8734
* 938 112
* 844 112
+ 8736 8737
* 193 112
= 8738 8739
= 1 761
= 1 8417
subst 8742 8415 590 3125 8549
refl 590
law 8744
subst 8741 590 8415 8743 8745
= 8738 1
+ 3558 6664
+ 17 8748
+ 17 8749
* 8416 17
* 8418 112
= 1 8752
= 8752 1
* 8425 17
+ 51 8430
* 8756 112
= 8757 1
* 51 17
* 8424 17
+ 8759 8760
* 51 112
* 8430 112
+ 8762 8763
= 8764 1
+ 17 8760
+ 112 8763
= 8767 113
= 8763 1
* 8423 17
+ 8759 8770
* 8429 112
+ 8762 8772
= 8773 1
+ 17 8770
+ 112 8772
= 8776 113
= 8772 1
+ 3795 6670
+ 6653 7280
= 8780 1
+ 3558 6670
* 112 583
+ 8783 7280
+ 8783 1
= 8784 8785
refl 8782
law 8787
subst 8786 6670 6664 7285 8788
+ 1 7280
= 8780 8790
refl 8779
law 8792
subst 8791 3795 3558 6659 8793
subst 8781 8782 8748 8789 8794
* 8429 1
+ 6636 6635
= 8796 8797
* 8466 1
+ 6635 59
= 8799 8800
all 8801
spec 80 435 3125
spec 8802 583 8803
spec 8798 17 8804
subst 8778 8779 8748 8795 8805
refl 8775
law 8807
subst 8777 8770 8748 8806 8808
+ 1 8772
= 8773 8810
spec 56 17 3125
refl 8771
law 8813
subst 8811 8759 17 8812 8814
subst 8774 8775 8749 8809 8815
* 8430 1
+ 55 8796
= 8817 8818
* 8481 1
+ 55 59
= 8820 8821
all 8822
spec 80 51 3125
spec 8823 8423 8824
spec 8819 17 8825
subst 8769 8771 8749 8816 8826
refl 8766
law 8828
subst 8768 8760 8749 8827 8829
+ 1 8763
= 8764 8831
refl 8761
law 8833
subst 8832 8759 17 8812 8834
subst 8765 8766 8750 8830 8835
* 8756 1
+ 55 8817
= 8837 8838
spec 8823 8424 8824
spec 8839 17 8840
subst 8758 8761 8750 8836 8841
= 8752 6672
refl 8751
law 8844
subst 8843 8416 8425 8554 8845
subst 8754 8755 8750 8842 8846
subst 8753 8751 8750 8847 8845
+ 17 6664
+ 17 3558
+ 8849 8850
* 112 590
+ 112 8852
+ 112 8783
+ 8853 8854
= 8855 1
+ 6664 8850
+ 17 8857
+ 8852 8854
+ 112 8859
= 8860 113
= 8859 1
+ 6664 3558
+ 17 8863
+ 8852 8783
+ 112 8865
= 8866 113
+ 8852 1
+ 1 8852
= 8868 8869
spec 15 6664 3125
spec 8870 3558 8871
refl 8864
law 8873
subst 8867 8863 8748 8872 8874
+ 8852 113
+ 112 8868
= 8876 8877
* 127 761
+ 8879 8
+ 8879 1
+ 5 8881
= 8880 8882
all 8883
spec 34 6664 3125
spec 8884 17 8885
spec 8878 3558 8886
subst 8862 8864 8749 8875 8887
refl 8858
law 8889
subst 8861 8857 8749 8888 8890
+ 8853 1
= 8892 8877
+ 127 5
+ 8894 1
+ 127 8
= 8895 8896
all 8897
spec 23 17 3125
spec 8898 6664 8899
spec 8893 8850 8900
subst 8856 8858 8750 8891 8901
+ 8849 8734
+ 8853 8737
= 8904 8892
= 8737 1
* 8556 17
* 8439 112
= 8908 1
+ 8759 3795
+ 8762 6653
= 8911 1
+ 17 3795
+ 112 6653
= 8914 113
refl 8913
law 8916
subst 8915 3795 3558 6659 8917
+ 1 6653
= 8911 8919
refl 8910
law 8921
subst 8920 8759 17 8812 8922
subst 8912 8913 8850 8918 8923
* 8439 1
+ 55 6636
= 8925 8926
spec 8823 435 8824
spec 8927 17 8928
subst 8909 8910 8850 8924 8929
= 8737 6672
refl 8734
law 8932
subst 8931 634 8556 8605 8933
subst 8906 8907 8850 8930 8934
refl 8903
law 8936
subst 8905 8734 8850 8935 8937
+ 1 8737
= 8738 8939
= 8736 1
* 8439 17
* 8510 112
= 8943 1
+ 8759 6670
+ 8762 7280
= 8946 1
+ 17 6670
+ 112 7280
= 8949 113
refl 8948
law 8951
subst 8950 6670 6664 7285 8952
= 8946 8790
refl 8945
law 8955
subst 8954 8759 17 8812 8956
subst 8947 8948 8849 8953 8957
* 8510 1
+ 55 6635
= 8959 8960
spec 8823 583 8824
spec 8961 17 8962
subst 8944 8945 8849 8958 8963
= 8736 6672
refl 8733
law 8966
subst 8965 844 8439 8547 8967
subst 8941 8942 8849 8964 8968
refl 8735
law 8970
subst 8940 8733 8849 8969 8971
subst 8747 8903 8851 8938 8972
subst 8747 8851 8750 8902 8973
subst 8747 8750 8751 8848 8974
subst 8740 8415 590 8746 8975
* 938 1
+ 8977 8730
= 8978 8738
= 1 8726
+ 583 634
= 8981 590
imp 2182 1102
imp 2226 6450
imp 8984 89
imp 8985 89
imp 2190 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 2188 9000
imp 9001 89
imp 8983 9002
imp 9003 89
+ 590 844
= 9005 761
* 70 435
= 9007 112
imp 7739 9008
imp 1796 9009
imp 3245 9010
imp 9006 9011
imp 6747 9012
+ 761 938
= 9014 794
= 3255 127
imp 7866 9016
imp 2556 9017
imp 3310 9018
imp 9015 9019
imp 6778 9020
all 9021
+ 794 903
= 9023 894
imp 8002 3321
imp 1184 9025
imp 1147 9026
imp 9024 9027
imp 6819 9028
all 9029
all 9030
imp 999 1186
imp 2250 9032
imp 2226 9033
imp 2190 9034
imp 6884 9035
all 9036
all 9037
all 9038
spec 3460 127 3539
spec 9039 634 9040
spec 9031 17 9041
spec 9022 5 9042
spec 9013 7599 9043
mp 9004 9044 3125
= 9005 1
subst 8742 8415 8424 8551 8549
= 9005 2184
refl 8981
law 9049
subst 9048 634 8556 8605 9050
subst 9046 8560 8424 8575 9051
subst 9046 8424 8415 9047 9052
subst 9046 8415 590 3125 9053
mp 8982 9045 9054
mp 1796 9055 3125
mp 1820 9056 3125
mp 7630 9057 8713
refl 8719
law 9059
subst 8980 8719 17 9058 9060
* 844 1
+ 8736 9062
= 9063 8738
= 1 8729
= 8415 590
imp 5592 2149
imp 5623 3325
imp 9068 89
imp 9069 89
imp 2226 9070
imp 9071 89
imp 9072 89
imp 5599 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 5597 9087
imp 9088 89
imp 9067 9089
imp 9090 89
= 2359 903
imp 9092 89
all 9093
imp 9094 89
imp 9095 1102
= 2178 794
imp 9097 89
all 9098
imp 9099 89
= 7753 1156
imp 7778 1190
imp 9102 89
imp 9103 89
imp 2407 9104
imp 9105 89
imp 9106 89
imp 9101 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9100 9121
imp 9122 89
imp 9096 9123
imp 9124 89
= 8417 761
* 7740 127
= 9127 112
imp 2490 9128
imp 7684 9129
imp 3245 9130
imp 9126 9131
imp 9125 9132
= 2557 1043
imp 9134 89
all 9135
imp 9136 89
imp 9137 2504
= 2359 894
imp 9139 89
all 9140
imp 9141 89
= 7879 1119
imp 7939 6723
imp 9144 89
imp 9145 89
imp 2605 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 9151 89
all 9152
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
imp 9142 9163
imp 9164 89
imp 9138 9165
imp 9166 89
+ 903 590
= 9168 794
= 1539 127
imp 2688 9170
imp 4873 9171
imp 3310 9172
imp 9169 9173
imp 9167 9174
all 9175
= 2709 1511
imp 9177 89
all 9178
imp 9179 89
imp 9180 2704
= 2557 1035
imp 9182 89
all 9183
imp 9184 89
= 8014 1148
imp 8074 6754
imp 9187 89
imp 9188 89
imp 2757 9189
imp 9190 89
imp 9191 89
imp 9186 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9185 9206
imp 9207 89
imp 9181 9208
imp 9209 89
+ 1043 761
= 9211 894
imp 2840 3256
imp 5524 9213
imp 1147 9214
imp 9212 9215
imp 9210 9216
all 9217
all 9218
= 2859 1476
imp 9220 89
all 9221
imp 9222 89
imp 9223 6788
= 2709 1156
imp 9225 89
all 9226
imp 9227 89
= 8124 1111
imp 8184 6795
imp 9230 89
imp 9231 89
imp 2907 9232
imp 9233 89
imp 9234 89
imp 9229 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9228 9249
imp 9250 89
imp 9224 9251
imp 9252 89
imp 999 3321
imp 5623 9254
imp 2226 9255
imp 5599 9256
imp 9253 9257
all 9258
all 9259
all 9260
= 3013 1157
imp 9262 89
all 9263
imp 9264 89
imp 9265 1102
= 2859 1119
imp 9267 89
all 9268
imp 9269 89
= 8234 2191
imp 3059 8297
imp 9272 89
imp 9273 89
imp 9271 9274
imp 9275 89
imp 9276 89
all 9277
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
imp 9270 9288
imp 9289 89
imp 9266 9290
imp 9291 89
imp 7778 1443
imp 2407 9293
imp 9101 9294
imp 9292 9295
all 9296
all 9297
all 9298
all 9299
spec 3537 844 3538
spec 9300 112 9301
spec 9261 435 9302
spec 9219 17 9303
spec 9176 973 9304
spec 9133 1 9305
mp 9091 9306 3125
mp 9066 9307 3125
mp 1796 9308 3125
mp 7657 9309 8681
mp 2311 9310 3125
refl 8722
law 9312
subst 9065 8722 17 9311 9313
subst 9064 17 8722 9314 8971
subst 8979 17 8719 9061 9315
subst 8732 8735 7602 8976 9316
* 5 112
* 1 9318
* 112 435
* 5 9320
* 1 9321
* 435 583
* 112 9323
* 5 9324
* 1 9325
* 5 8783
* 1 9327
* 127 435
* 5 9329
* 1 9330
* 127 9323
* 5 9332
* 1 9333
* 127 583
* 5 9335
* 1 9336
+ 9334 9337
+ 9331 9338
+ 3733 9339
+ 9328 9340
+ 9326 9341
+ 9322 9342
+ 9319 9343
= 1 8731
+ 9326 9328
+ 9322 9346
+ 9319 9347
+ 9340 9348
* 17 9323
* 5 9350
* 583 590
* 435 9352
* 17 9353
* 5 9354
* 435 590
* 17 9356
* 5 9357
+ 9355 9358
+ 9351 9359
+ 6646 9360
* 17 127
* 5 9362
* 17 9335
* 5 9364
* 127 9352
* 17 9366
* 5 9367
* 127 590
* 17 9369
* 5 9370
+ 9368 9371
+ 9365 9372
+ 9363 9373
+ 9361 9374
= 9375 1
+ 9328 9339
+ 9326 9377
+ 9322 9378
+ 9319 9379
+ 3733 9380
+ 9371 9360
+ 9368 9382
+ 9365 9383
+ 9363 9384
+ 6646 9385
= 9386 1
+ 3733 9379
+ 9319 9388
+ 6646 9384
+ 9363 9390
+ 9363 1
= 9391 9392
= 9390 1
+ 3733 9378
+ 9322 9395
+ 6646 9383
+ 9365 9397
+ 9365 1
= 9398 9399
= 9397 1
+ 3733 9377
+ 9326 9402
+ 6646 9382
+ 9368 9404
+ 9368 1
= 9405 9406
+ 9371 1
+ 6646 9408
+ 6646 1
+ 9371 9410
= 9409 9411
* 17 8783
+ 9413 8
+ 9413 1
+ 5 9415
= 9414 9416
all 9417
spec 34 3733 3125
spec 9418 9328 9419
spec 9412 9339 9420
refl 9403
law 9422
subst 9407 9402 9341 9421 9423
+ 6646 9406
+ 9368 9410
= 9425 9426
spec 9418 9326 9419
spec 9427 9377 9428
subst 9401 9403 9342 9424 9429
refl 9396
law 9431
subst 9400 9395 9342 9430 9432
+ 6646 9399
+ 9365 9410
= 9434 9435
spec 9418 9322 9419
spec 9436 9378 9437
subst 9394 9396 9343 9433 9438
refl 9389
law 9440
subst 9393 9388 9343 9439 9441
+ 6646 9392
+ 9363 9410
= 9443 9444
spec 9418 9319 9419
spec 9445 9379 9446
subst 9387 9389 9344 9442 9447
+ 9339 9348
+ 3733 9449
+ 9360 9374
+ 6646 9451
= 9452 9410
= 9451 1
+ 9328 9338
+ 9326 9455
+ 9322 9456
+ 9319 9457
+ 9331 9458
+ 9371 9359
+ 9368 9460
+ 9365 9461
+ 9363 9462
+ 9351 9463
= 9464 1
+ 9331 9457
+ 9319 9466
+ 9351 9462
+ 9363 9468
= 9469 9392
= 9468 1
+ 9331 9456
+ 9322 9472
+ 9351 9461
+ 9365 9474
= 9475 9399
= 9474 1
+ 9331 9455
+ 9326 9478
+ 9351 9460
+ 9368 9480
= 9481 9406
+ 9351 9408
+ 9351 1
+ 9371 9484
= 9483 9485
* 112 9352
* 17 9487
+ 9488 8
+ 9488 1
+ 5 9490
= 9489 9491
all 9492
spec 34 9331 3125
spec 9493 9328 9494
spec 9486 9338 9495
refl 9479
law 9497
subst 9482 9478 9377 9496 9498
+ 9351 9406
+ 9368 9484
= 9500 9501
spec 9493 9326 9494
spec 9502 9455 9503
subst 9477 9479 9378 9499 9504
refl 9473
law 9506
subst 9476 9472 9378 9505 9507
+ 9351 9399
+ 9365 9484
= 9509 9510
spec 9493 9322 9494
spec 9511 9456 9512
subst 9471 9473 9379 9508 9513
refl 9467
law 9515
subst 9470 9466 9379 9514 9516
+ 9351 9392
+ 9363 9484
= 9518 9519
spec 9493 9319 9494
spec 9520 9457 9521
subst 9465 9467 9380 9517 9522
+ 9338 9348
+ 9331 9524
+ 9359 9374
+ 9351 9526
= 9527 9484
= 9526 1
+ 9328 9337
+ 9326 9530
+ 9322 9531
+ 9319 9532
+ 9334 9533
+ 9371 9358
+ 9368 9535
+ 9365 9536
+ 9363 9537
+ 9355 9538
= 9539 1
+ 9334 9532
+ 9319 9541
+ 9355 9537
+ 9363 9543
= 9544 9392
= 9543 1
+ 9334 9531
+ 9322 9547
+ 9355 9536
+ 9365 9549
= 9550 9399
= 9549 1
+ 9334 9530
+ 9326 9553
+ 9355 9535
+ 9368 9555
= 9556 9406
+ 9355 9408
+ 9355 1
+ 9371 9559
= 9558 9560
* 590 761
* 583 9562
* 112 9563
* 17 9564
+ 9565 8
+ 9565 1
+ 5 9567
= 9566 9568
all 9569
spec 34 9334 3125
spec 9570 9328 9571
spec 9561 9337 9572
refl 9554
law 9574
subst 9557 9553 9455 9573 9575
+ 9355 9406
+ 9368 9559
= 9577 9578
spec 9570 9326 9571
spec 9579 9530 9580
subst 9552 9554 9456 9576 9581
refl 9548
law 9583
subst 9551 9547 9456 9582 9584
+ 9355 9399
+ 9365 9559
= 9586 9587
spec 9570 9322 9571
spec 9588 9531 9589
subst 9546 9548 9457 9585 9590
refl 9542
law 9592
subst 9545 9541 9457 9591 9593
+ 9355 9392
+ 9363 9559
= 9595 9596
spec 9570 9319 9571
spec 9597 9532 9598
subst 9540 9542 9458 9594 9599
+ 9337 9348
+ 9334 9601
+ 9358 9374
+ 9355 9603
= 9604 9559
= 9603 1
+ 9337 9347
+ 9319 9607
+ 9358 9373
+ 9363 9609
= 9610 9392
= 9609 1
+ 9337 9346
+ 9322 9613
+ 9358 9372
+ 9365 9615
= 9616 9399
= 9615 1
+ 9337 9328
+ 9326 9619
+ 9358 9371
+ 9368 9621
= 9622 9406
+ 9358 1
+ 1 9358
= 9624 9625
spec 15 9337 3125
spec 9626 9328 9627
refl 9620
law 9629
subst 9623 9619 9530 9628 9630
+ 9358 9406
+ 9368 9624
= 9632 9633
* 583 761
* 112 9635
* 17 9636
+ 9637 8
+ 9637 1
+ 5 9639
= 9638 9640
all 9641
spec 34 9337 3125
spec 9642 9326 9643
spec 9634 9328 9644
subst 9618 9620 9531 9631 9645
refl 9614
law 9647
subst 9617 9613 9531 9646 9648
+ 9358 9399
+ 9365 9624
= 9650 9651
spec 9642 9322 9643
spec 9652 9346 9653
subst 9612 9614 9532 9649 9654
refl 9608
law 9656
subst 9611 9607 9532 9655 9657
+ 9358 9392
+ 9363 9624
= 9659 9660
spec 9642 9319 9643
spec 9661 9347 9662
subst 9606 9608 9533 9658 9663
refl 9602
law 9665
subst 9605 9601 9533 9664 9666
+ 9359 1
+ 9355 9624
= 9668 9669
+ 9565 5
+ 9671 1
= 9672 9566
all 9673
spec 23 9334 3125
spec 9674 9337 9675
spec 9670 9348 9676
subst 9529 9602 9534 9667 9677
subst 9529 9534 9458 9600 9678
refl 9525
law 9680
subst 9528 9524 9458 9679 9681
+ 9360 1
+ 9351 9668
= 9683 9684
+ 9488 5
+ 9686 1
= 9687 9489
all 9688
spec 23 9331 3125
spec 9689 9338 9690
spec 9685 9348 9691
subst 9454 9525 9459 9682 9692
subst 9454 9459 9380 9523 9693
refl 9450
law 9695
subst 9453 9449 9380 9694 9696
+ 9361 1
+ 6646 9683
= 9698 9699
+ 9413 5
+ 9701 1
= 9702 9414
all 9703
spec 23 3733 3125
spec 9704 9339 9705
spec 9700 9348 9706
subst 9376 9450 9381 9697 9707
subst 9376 9381 9344 9448 9708
+ 9340 8723
+ 9361 8730
= 9711 9698
= 8730 1
+ 9319 9328
* 8556 9714
+ 9363 9371
* 8439 9716
= 9717 1
+ 9322 9326
+ 9714 9719
+ 9365 9368
+ 9716 9721
= 9722 1
+ 9328 9719
+ 9319 9724
+ 9371 9721
+ 9363 9726
= 9727 9392
= 9726 1
+ 9328 9326
+ 9322 9730
+ 9371 9368
+ 9365 9732
= 9733 9399
+ 1 9371
= 9408 9735
spec 15 9328 3125
spec 9736 9326 9737
refl 9731
law 9739
subst 9734 9730 9346 9738 9740
+ 9371 9399
+ 9365 9408
= 9742 9743
* 435 761
* 112 9745
* 17 9746
+ 9747 8
+ 9747 1
+ 5 9749
= 9748 9750
all 9751
spec 34 9328 3125
spec 9752 9322 9753
spec 9744 9326 9754
subst 9729 9731 9347 9741 9755
refl 9725
law 9757
subst 9728 9724 9347 9756 9758
+ 9716 1
+ 9363 9408
= 9760 9761
* 17 9320
+ 9763 5
+ 9764 1
+ 9763 8
= 9765 9766
all 9767
spec 23 9319 3125
spec 9768 9328 9769
spec 9762 9719 9770
subst 9723 9725 9348 9759 9771
* 51 9714
* 435 9714
+ 9773 9774
* 51 9716
* 583 9716
+ 9776 9777
= 9778 1
+ 9714 9774
+ 9716 9777
= 9781 9760
= 9777 1
* 435 9319
* 435 9328
+ 9784 9785
* 583 9363
* 583 9371
+ 9787 9788
= 9789 1
+ 9322 9785
+ 9365 9788
= 9792 9399
= 9788 1
* 435 9327
* 1 9795
* 583 9370
* 5 9797
= 9798 59
= 9797 1
* 435 8783
* 5 9801
* 583 9369
* 17 9803
= 9804 70
= 9803 1
* 9320 583
* 9335 1
* 127 6636
= 9808 9809
all 3817
spec 86 112 3125
spec 9811 435 9812
spec 9810 583 9813
* 435 112
* 9815 583
* 583 127
* 9817 590
= 9818 7269
spec 6657 112 6658
refl 9816
law 9821
subst 9819 9815 9320 9820 9822
= 1 9818
* 9817 1
* 583 3770
= 9825 9826
spec 6686 112 6687
spec 9827 583 9828
subst 9824 9816 9801 9829 9822
subst 9806 9816 9807 9823 9830
subst 9806 9807 9324 9814 9831
refl 9802
law 9833
subst 9805 9801 9324 9832 9834
* 3738 8783
spec 6667 8783 6668
* 3772 8783
* 6670 9369
* 1 9369
= 9839 9840
refl 9838
law 9842
subst 9841 3772 3738 6674 9843
= 1 9839
spec 6681 8783 6688
subst 9845 9838 9795 9846 9843
subst 9800 9838 9836 9844 9847
subst 9800 9836 9802 9837 9848
subst 9800 9802 9325 9835 9849
refl 9796
law 9851
subst 9799 9795 9325 9850 9852
* 3750 9327
* 7289 1
* 5 6636
= 9855 9856
spec 85 435 3746
spec 9857 9327 9858
* 3557 9327
* 3818 9370
* 1 9370
= 9861 9862
spec 6657 1 6658
refl 9860
law 9865
subst 9863 3557 3750 9864 9866
= 1 9861
spec 6686 1 6687
spec 3821 9327 9869
subst 9868 9860 9785 9870 9866
subst 9794 9860 9854 9867 9871
subst 9794 9854 9796 9859 9872
subst 9794 9796 9326 9853 9873
refl 9791
law 9875
subst 9793 9785 9326 9874 9876
+ 1 9788
= 9789 9878
= 9787 1
* 435 9318
* 1 9881
* 583 9362
* 5 9883
= 9884 59
= 9883 1
* 5 9815
* 17 9817
= 9888 70
refl 9887
law 9890
subst 9889 9815 9320 9820 9891
* 3738 112
spec 6667 112 6668
* 3772 112
* 6670 127
= 9896 3736
refl 9895
law 9898
subst 9897 3772 3738 6674 9899
= 1 9896
spec 6681 112 6688
subst 9901 9895 9881 9902 9899
subst 9886 9895 9893 9900 9903
subst 9886 9893 9887 9894 9904
subst 9886 9887 9321 9892 9905
refl 9882
law 9907
subst 9885 9881 9321 9906 9908
* 3750 9318
spec 9857 9318 9858
* 3557 9318
* 3818 9362
* 1 9362
= 9913 9914
refl 9912
law 9916
subst 9915 3557 3750 9864 9917
= 1 9913
spec 3821 9318 9869
subst 9919 9912 9784 9920 9917
subst 9880 9912 9910 9918 9921
subst 9880 9910 9882 9911 9922
subst 9880 9882 9322 9909 9923
refl 9786
law 9925
subst 9879 9784 9322 9924 9926
subst 9790 9791 9719 9877 9927
* 583 9392
+ 9787 6636
= 9929 9930
* 590 8
+ 6682 6635
= 9932 9933
all 9934
spec 74 435 3125
spec 9935 9319 9936
spec 9931 9328 9937
subst 9783 9786 9719 9928 9938
refl 9780
law 9940
subst 9782 9774 9719 9939 9941
+ 1 9777
= 9778 9943
= 9776 1
* 51 9319
* 51 9328
+ 9946 9947
* 51 9363
* 51 9371
+ 9949 9950
= 9951 1
+ 9319 9947
+ 9363 9950
= 9954 9392
spec 56 9328 3125
refl 9953
law 9957
subst 9955 9947 9328 9956 9958
+ 1 9950
= 9951 9960
spec 56 9319 3125
refl 9948
law 9963
subst 9961 9946 9319 9962 9964
subst 9952 9953 9714 9959 9965
* 51 9392
+ 9949 55
= 9967 9968
* 51 8
+ 233 55
= 9970 9971
all 9972
spec 74 51 3125
spec 9973 9319 9974
spec 9969 9328 9975
subst 9945 9948 9714 9966 9976
refl 9775
law 9978
subst 9944 9773 9714 9977 9979
subst 9779 9780 9720 9942 9980
spec 8927 9714 8928
subst 9718 9775 9720 9981 9982
subst 9718 9720 9348 9772 9983
* 8556 8722
* 8439 8729
= 9986 8925
= 8729 1
* 1 7289
+ 64 9989
* 9990 112
* 5 7291
+ 3742 9992
* 9993 127
= 9994 1
* 64 112
* 9989 112
+ 9996 9997
* 3742 127
* 9992 127
+ 9999 10000
= 10001 1
+ 9319 9997
+ 9363 10000
= 10004 9392
= 10000 1
* 7289 112
* 1 10007
* 7291 127
* 5 10009
= 10010 59
= 10009 1
* 5 6653
* 590 127
* 17 10014
= 10015 70
spec 7283 112 7284
refl 10013
law 10018
subst 10016 6653 8783 10017 10019
spec 7294 112 7295
subst 10012 10013 9327 10020 10021
refl 10008
law 10023
subst 10011 10007 9327 10022 10024
* 9992 1
* 5 7292
= 10026 10027
spec 85 7289 3746
spec 10028 112 10029
subst 10006 10008 9328 10025 10030
refl 10003
law 10032
subst 10005 9997 9328 10031 10033
+ 1 10000
= 10001 10035
spec 3745 112 3747
refl 9998
law 10038
subst 10036 9996 9319 10037 10039
subst 10002 10003 9714 10034 10040
* 9993 1
+ 3743 10026
= 10042 10043
+ 6650 5
* 10045 1
+ 6704 59
= 10046 10047
all 10048
spec 80 64 3125
spec 10049 9989 10050
spec 10044 112 10051
subst 9995 9998 9714 10041 10052
= 8729 3736
= 8728 1
+ 5 7289
* 10056 1
+ 17 7291
* 10058 5
= 10059 1
+ 59 9855
* 7291 5
+ 69 10062
= 10063 1
+ 64 9855
+ 3742 10062
+ 3742 1
= 10066 10067
= 10062 1
* 5 6656
* 5 590
* 17 10071
= 10072 1
* 64 583
spec 3745 583 3747
* 69 590
= 10076 7269
refl 3255
law 10078
subst 10077 59 64 3755 10079
= 1 10076
spec 84 583 3765
subst 10081 3255 10070 10082 10079
subst 10073 3255 10074 10080 10083
subst 10073 10074 9989 10075 10084
* 17 6682
= 10086 70
spec 7283 1 7284
refl 9856
law 10089
subst 10087 6636 6656 10088 10090
spec 7294 1 7295
subst 10069 9856 10070 10091 10092
subst 10069 10070 9989 10085 10093
refl 10065
law 10095
subst 10068 9855 9989 10094 10096
+ 1 10062
= 10063 10098
refl 10061
law 10100
subst 10099 59 64 3755 10101
subst 10064 10065 9990 10097 10102
* 10058 1
+ 70 7292
= 10104 10105
* 135 1
+ 324 59
= 10107 10108
all 10109
spec 80 5 3125
spec 10110 7289 10111
spec 10106 1 10112
subst 10060 10061 9990 10103 10113
= 8728 64
= 7602 1
* 8439 5
* 8510 17
= 10118 1
+ 233 3818
+ 8759 7298
= 10121 1
+ 5 3818
+ 17 7298
= 10124 25
refl 10123
law 10126
subst 10125 3818 7289 7301 10127
+ 1 7298
= 10121 10129
spec 56 5 3125
refl 10120
law 10132
subst 10130 233 5 10131 10133
subst 10122 10123 10056 10128 10134
spec 8961 5 8962
subst 10119 10120 10056 10135 10136
= 7602 3752
refl 973
law 10139
subst 10138 844 8439 8547 10140
subst 10116 10117 10056 10137 10141
refl 8721
law 10143
subst 10115 973 10056 10142 10144
subst 10055 10057 9990 10114 10145
subst 10054 8721 9990 10146 9313
subst 9988 9991 9714 10053 10147
refl 9985
law 10149
subst 9987 8722 9714 10148 10150
* 1 8729
= 8730 10152
refl 8723
law 10154
subst 10153 634 8556 8605 10155
subst 9713 9985 9715 10151 10156
subst 9713 9715 9348 9984 10157
refl 9710
law 10159
subst 9712 8723 9348 10158 10160
+ 1 8730
= 8731 10162
= 8727 1
+ 3733 9331
* 8439 10165
+ 6646 9351
* 8510 10167
= 10168 1
+ 10165 9338
+ 10167 1
+ 6646 9484
= 10171 10172
spec 9704 9331 9705
spec 10173 9338 10174
* 51 10165
* 583 10165
+ 10176 10177
* 51 10167
* 590 10167
+ 10179 10180
= 10181 1
+ 10165 10177
+ 10167 10180
= 10184 10171
= 10180 1
+ 9337 9334
spec 9626 9334 9627
* 583 3733
* 583 9331
+ 10189 10190
* 590 6646
* 590 9351
+ 10192 10193
= 10194 1
+ 9337 10190
+ 9358 10193
= 10197 9624
= 10193 1
* 583 9330
* 1 10200
* 590 9350
* 5 10202
= 10203 59
= 10202 1
* 583 9329
* 5 10206
* 590 9323
* 17 10208
= 10209 70
= 10208 1
* 583 435
* 127 10212
* 590 583
* 435 10214
= 10215 3557
spec 7283 435 7284
refl 10213
law 10218
subst 10216 10212 9323 10217 10219
* 9335 435
* 9356 1
* 435 6635
= 10222 10223
spec 3822 583 3823
spec 10224 435 10225
* 9817 435
* 590 435
* 10228 583
= 10229 6656
spec 7283 127 7284
refl 10227
law 10232
subst 10230 9817 9335 10231 10233
= 1 10229
* 10228 1
* 590 3557
= 10236 10237
spec 7313 127 7314
spec 10238 435 10239
subst 10235 10227 10206 10240 10233
subst 10211 10227 10221 10234 10241
subst 10211 10221 10213 10226 10242
subst 10211 10213 9332 10220 10243
refl 10207
law 10245
subst 10210 10206 9332 10244 10246
* 7289 9329
spec 7294 9329 7295
* 3818 9329
* 7298 9323
* 1 9323
= 10251 10252
refl 10250
law 10254
subst 10253 3818 7289 7301 10255
= 1 10251
spec 7308 9329 7315
subst 10257 10250 10200 10258 10255
subst 10205 10250 10248 10256 10259
subst 10205 10248 10207 10249 10260
subst 10205 10207 9333 10247 10261
refl 10201
law 10263
subst 10204 10200 9333 10262 10264
* 6656 9330
* 10071 1
* 5 6635
= 10267 10268
spec 85 583 3746
spec 10269 9330 10270
* 6636 9330
* 6682 9350
* 1 9350
= 10273 10274
refl 10272
law 10276
subst 10275 6636 6656 10088 10277
= 1 10273
spec 7313 1 7314
spec 6685 9330 10280
subst 10279 10272 10190 10281 10277
subst 10199 10272 10266 10278 10282
subst 10199 10266 10201 10271 10283
subst 10199 10201 9334 10265 10284
refl 10196
law 10286
subst 10198 10190 9334 10285 10287
+ 1 10193
= 10194 10289
= 10192 1
* 583 3195
* 1 10292
* 590 3558
* 5 10294
= 10295 59
= 10294 1
* 5 9817
* 17 10228
= 10299 70
refl 10298
law 10301
subst 10300 9817 9335 10231 10302
* 7289 127
spec 7294 127 7295
* 3818 127
* 7298 435
= 10307 3750
refl 10306
law 10309
subst 10308 3818 7289 7301 10310
= 1 10307
spec 7308 127 7315
subst 10312 10306 10292 10313 10310
subst 10297 10306 10304 10311 10314
subst 10297 10304 10298 10305 10315
subst 10297 10298 9336 10303 10316
refl 10293
law 10318
subst 10296 10292 9336 10317 10319
* 6656 3195
spec 10269 3195 10270
* 6636 3195
* 6682 3558
* 1 3558
= 10324 10325
refl 10323
law 10327
subst 10326 6636 6656 10088 10328
= 1 10324
spec 6685 3195 10280
subst 10330 10323 10189 10331 10328
subst 10291 10323 10321 10329 10332
subst 10291 10321 10293 10322 10333
subst 10291 10293 9337 10320 10334
refl 10191
law 10336
subst 10290 10189 9337 10335 10337
subst 10195 10196 10187 10288 10338
* 590 9410
+ 10192 6635
= 10340 10341
* 761 8
* 761 1
+ 7309 10344
= 10343 10345
all 10346
spec 74 583 3125
spec 10347 3733 10348
spec 10342 9331 10349
subst 10186 10191 10187 10339 10350
subst 10186 10187 9338 10188 10351
refl 10183
law 10353
subst 10185 10177 9338 10352 10354
+ 1 10180
= 10181 10356
= 10179 1
* 51 3733
* 51 9331
+ 10359 10360
* 51 6646
* 51 9351
+ 10362 10363
= 10364 1
+ 3733 10360
+ 6646 10363
= 10367 9410
spec 56 9331 3125
refl 10366
law 10370
subst 10368 10360 9331 10369 10371
+ 1 10363
= 10364 10373
spec 56 3733 3125
refl 10361
law 10376
subst 10374 10359 3733 10375 10377
subst 10365 10366 10165 10372 10378
* 51 9410
+ 10362 55
= 10380 10381
spec 9973 3733 9974
spec 10382 9331 10383
subst 10358 10361 10165 10379 10384
refl 10178
law 10386
subst 10357 10176 10165 10385 10387
subst 10182 10183 10170 10355 10388
spec 8961 10165 8962
subst 10169 10178 10170 10389 10390
subst 10169 10170 9340 10175 10391
* 8439 8719
* 8510 8726
= 10394 8959
= 8726 1
* 1 3738
+ 64 10397
* 10398 127
+ 3742 7265
* 10400 435
= 10401 1
* 10397 127
+ 3741 10403
* 7265 435
+ 6703 10405
= 10406 1
+ 3733 10403
+ 6646 10405
= 10409 9410
= 10405 1
* 3738 127
* 1 10412
* 6664 435
* 5 10414
= 10415 59
= 10414 1
* 5 3193
* 17 10212
= 10419 70
spec 6657 127 6658
refl 10418
law 10422
subst 10420 3193 9329 10421 10423
spec 6667 127 6668
subst 10417 10418 9330 10424 10425
refl 10413
law 10427
subst 10416 10412 9330 10426 10428
* 7265 1
* 5 6665
= 10430 10431
spec 85 3738 3746
spec 10432 127 10433
subst 10411 10413 9331 10429 10434
refl 10408
law 10436
subst 10410 10403 9331 10435 10437
+ 1 10405
= 10406 10439
refl 10404
law 10441
subst 10440 3741 3733 3748 10442
subst 10407 10408 10165 10438 10443
* 10400 1
+ 3743 10430
= 10445 10446
spec 10049 10397 10050
spec 10447 127 10448
subst 10402 10404 10165 10444 10449
= 8726 3750
= 8725 1
+ 1 3750
* 5 10453
* 17 10056
= 10455 1
* 5 3750
+ 59 10457
* 17 7289
+ 69 10459
= 10460 1
+ 64 10457
+ 3742 10459
= 10463 10067
= 10459 1
* 64 435
spec 3745 435 3747
= 6640 6656
refl 1539
law 10469
subst 10468 59 64 3755 10470
= 1 6640
spec 84 435 3765
subst 10472 1539 10457 10473 10470
subst 10465 1539 10466 10471 10474
subst 10465 10466 10397 10467 10475
refl 10462
law 10477
subst 10464 10457 10397 10476 10478
+ 1 10459
= 10460 10480
refl 10458
law 10482
subst 10481 59 64 3755 10483
subst 10461 10462 10398 10479 10484
* 112 8
+ 148 324
= 10486 10487
all 10488
spec 74 5 3125
spec 10489 1 10490
spec 72 3750 10491
subst 10456 10458 10398 10485 10492
= 8725 70
= 973 1
* 8556 1
= 10117 1
+ 55 3557
= 10120 1
+ 1 3557
= 10123 8
refl 10500
law 10502
subst 10501 3557 3750 9864 10503
+ 1 3818
= 10120 10505
spec 56 1 3125
refl 10498
law 10508
subst 10506 55 1 10507 10509
subst 10499 10500 10453 10504 10510
spec 8927 1 8928
subst 10497 10498 10453 10511 10512
= 973 64
refl 7599
law 10515
subst 10514 634 8556 8605 10516
subst 10495 10496 10453 10513 10517
refl 8718
law 10519
subst 10494 7599 10453 10518 10520
subst 10452 10454 10398 10493 10521
subst 10451 8718 10398 10522 9060
subst 10396 10399 10165 10450 10523
refl 10393
law 10525
subst 10395 8719 10165 10524 10526
* 1 8726
= 8727 10528
refl 8720
law 10530
subst 10529 844 8439 8547 10531
subst 10164 10393 10166 10527 10532
subst 10164 10166 9340 10392 10533
refl 8724
law 10535
subst 10163 8720 9340 10534 10536
subst 8732 9710 9349 10161 10537
subst 8732 9349 9344 9709 10538
subst 9345 8724 9344 10539 10536
* 5 9323
* 1 10541
+ 10542 9989
+ 10397 10543
+ 64 10544
+ 112 127
* 10545 10546
* 17 9352
* 5 10548
+ 10549 9992
+ 7265 10550
+ 3742 10551
+ 127 435
* 10552 10553
= 10554 1
+ 9319 3733
+ 10556 9379
+ 9363 6646
+ 10558 9384
= 10559 1
+ 10558 1
= 10561 9444
spec 9768 3733 9769
spec 10562 9379 10563
subst 10560 9389 9344 9442 10564
* 64 10546
* 10544 10546
+ 10566 10567
* 3742 10553
* 10551 10553
+ 10569 10570
= 10571 1
+ 10556 10567
+ 10558 10570
= 10574 10561
= 10570 1
+ 9322 9331
+ 10577 9456
+ 9365 9351
+ 10579 9461
= 10580 1
+ 10579 1
= 10582 9510
* 112 9356
* 17 10584
+ 10585 5
+ 10586 1
+ 10585 8
= 10587 10588
all 10589
spec 23 9322 3125
spec 10590 9331 10591
spec 10583 9456 10592
subst 10581 9473 9379 9508 10593
* 10397 10546
* 10543 10546
+ 10595 10596
* 7265 10553
* 10550 10553
+ 10598 10599
= 10600 1
+ 10577 10596
+ 10579 10599
= 10603 10582
= 10599 1
+ 9326 9334
+ 10606 9530
+ 9368 9355
+ 10608 9535
= 10609 1
+ 10608 1
= 10611 9578
* 435 9562
* 112 10613
* 17 10614
+ 10615 5
+ 10616 1
+ 10615 8
= 10617 10618
all 10619
spec 23 9326 3125
spec 10620 9334 10621
spec 10612 9530 10622
subst 10610 9554 9456 9576 10623
* 10542 10546
* 9989 10546
+ 10625 10626
* 10549 10553
* 9992 10553
+ 10628 10629
= 10630 1
+ 10606 10626
+ 10608 10629
= 10633 10611
= 10629 1
* 9989 127
+ 9997 10636
* 9992 435
+ 10000 10638
= 10639 1
+ 9328 10636
+ 9371 10638
= 10642 9408
= 10638 1
* 1 10304
* 7291 435
* 5 10646
= 10647 59
= 10646 1
subst 10649 10298 9336 10303 10305
refl 10645
law 10651
subst 10648 10304 9336 10650 10652
spec 10028 127 10029
subst 10644 10645 9337 10653 10654
refl 10641
law 10656
subst 10643 10636 9337 10655 10657
+ 1 10638
= 10639 10659
refl 10637
law 10661
subst 10660 9997 9328 10031 10662
subst 10640 10641 9530 10658 10663
* 9992 128
+ 10000 10026
= 10665 10666
* 112 761
* 17 10668
* 10669 8
* 10669 5
* 10669 1
+ 10671 10672
= 10670 10673
all 10674
spec 74 9989 3125
spec 10675 112 10676
spec 10667 127 10677
subst 10635 10637 9530 10664 10678
refl 10632
law 10680
subst 10634 10626 9530 10679 10681
+ 1 10629
= 10630 10683
= 10628 1
* 10542 112
* 10542 127
+ 10686 10687
* 10549 127
* 10549 435
+ 10689 10690
= 10691 1
+ 9326 10687
+ 9368 10690
= 10694 9406
= 10690 1
* 10541 127
* 1 10697
* 10548 435
* 5 10699
= 10700 59
= 10699 1
* 9323 127
* 5 10703
* 9352 435
* 17 10705
= 10706 70
= 10705 1
* 435 9335
* 583 9356
= 10710 1
* 9329 583
* 9323 1
* 435 6636
= 10713 10714
spec 3822 435 3823
spec 10715 583 10716
* 3193 583
* 10212 590
= 10719 7269
refl 10718
law 10721
subst 10720 3193 9329 10421 10722
= 1 10719
* 10212 1
* 583 3557
= 10725 10726
spec 6686 127 6687
spec 10727 583 10728
subst 10724 10718 10709 10729 10722
subst 10711 10718 10712 10723 10730
subst 10711 10712 9332 10717 10731
* 435 9817
* 583 10228
= 10734 6636
refl 10733
law 10736
subst 10735 9817 9335 10231 10737
* 9352 1
* 583 6635
= 10739 10740
spec 6686 583 6687
spec 10741 127 10742
subst 10708 10733 10709 10738 10743
subst 10708 10709 9332 10732 10744
refl 10704
law 10746
subst 10707 10703 9332 10745 10747
* 10548 1
* 17 10739
= 10749 10750
spec 3763 9323 3764
spec 10751 127 10752
subst 10702 10704 9333 10748 10753
refl 10698
law 10755
subst 10701 10697 9333 10754 10756
* 10549 1
* 5 10749
= 10758 10759
spec 85 10541 3746
spec 10760 127 10761
subst 10696 10698 9334 10757 10762
refl 10693
law 10764
subst 10695 10687 9334 10763 10765
+ 1 10690
= 10691 10767
= 10689 1
* 10541 112
* 1 10770
* 10548 127
* 5 10772
= 10773 59
= 10772 1
* 9323 112
* 5 10776
* 9352 127
* 17 10778
= 10779 70
= 10778 1
* 435 6653
* 583 10014
= 10783 6636
refl 10782
law 10785
subst 10784 6653 8783 10017 10786
spec 10741 112 10742
subst 10781 10782 9801 10787 10788
subst 10781 9801 9324 9832 10789
refl 10777
law 10791
subst 10780 10776 9324 10790 10792
spec 10751 112 10752
subst 10775 10777 9325 10793 10794
refl 10771
law 10796
subst 10774 10770 9325 10795 10797
spec 10760 112 10761
subst 10769 10771 9326 10798 10799
refl 10688
law 10801
subst 10768 10686 9326 10800 10802
subst 10692 10693 10606 10766 10803
* 10549 128
+ 10689 10758
= 10805 10806
* 112 9562
* 17 10808
* 10809 8
* 10809 5
* 10809 1
+ 10811 10812
= 10810 10813
all 10814
spec 74 10542 3125
spec 10815 112 10816
spec 10807 127 10817
subst 10685 10688 10606 10804 10818
refl 10627
law 10820
subst 10684 10625 10606 10819 10821
subst 10631 10632 10607 10682 10822
* 10550 1
+ 10758 10026
= 10824 10825
+ 10809 5
* 10827 1
+ 10812 59
= 10828 10829
all 10830
spec 80 10542 3125
spec 10831 9989 10832
spec 10826 10546 10833
subst 10605 10627 10607 10823 10834
subst 10605 10607 9456 10624 10835
refl 10602
law 10837
subst 10604 10596 9456 10836 10838
+ 1 10599
= 10600 10840
= 10598 1
* 10397 112
+ 10843 10403
* 7265 127
+ 10845 10405
= 10846 1
+ 9322 10403
+ 9365 10405
= 10849 9399
refl 10848
law 10851
subst 10850 10403 9331 10435 10852
= 10846 10439
= 10845 1
* 1 9893
* 6664 127
* 5 10857
= 10858 59
= 10857 1
subst 10860 9887 9321 9892 9894
refl 10856
law 10862
subst 10859 9893 9321 10861 10863
spec 10432 112 10433
subst 10855 10856 9322 10864 10865
refl 10844
law 10867
subst 10854 10843 9322 10866 10868
subst 10847 10848 10577 10853 10869
* 7265 128
+ 10845 10430
= 10871 10872
* 17 8852
* 10874 8
* 10874 5
* 10874 1
+ 10876 10877
= 10875 10878
all 10879
spec 74 10397 3125
spec 10880 112 10881
spec 10873 127 10882
subst 10842 10844 10577 10870 10883
refl 10597
law 10885
subst 10841 10595 10577 10884 10886
subst 10601 10602 10578 10839 10887
* 10551 1
+ 10430 10824
= 10889 10890
+ 10874 5
* 10892 1
+ 10877 59
= 10893 10894
all 10895
spec 80 10397 3125
spec 10896 10543 10897
spec 10891 10546 10898
subst 10576 10597 10578 10888 10899
subst 10576 10578 9379 10594 10900
refl 10573
law 10902
subst 10575 10567 9379 10901 10903
+ 1 10570
= 10571 10905
= 10569 1
+ 9996 3741
+ 9999 6703
= 10909 1
+ 9319 3741
+ 9363 6703
= 10912 9392
refl 10911
law 10914
subst 10913 3741 3733 3748 10915
+ 1 6703
= 10909 10917
refl 10908
law 10919
subst 10918 9996 9319 10037 10920
subst 10910 10911 10556 10916 10921
* 3742 128
+ 9999 3743
= 10923 10924
* 6650 8
* 6650 5
+ 10927 6704
= 10926 10928
all 10929
spec 74 64 3125
spec 10930 112 10931
spec 10925 127 10932
subst 10907 10908 10556 10922 10933
refl 10568
law 10935
subst 10906 10566 10556 10934 10936
subst 10572 10573 10557 10904 10937
* 10552 1
+ 3743 10889
= 10939 10940
spec 10049 10544 10050
spec 10941 10546 10942
subst 10555 10568 10557 10938 10943
subst 10555 10557 9344 10565 10944
* 10545 892
* 10552 1686
= 10947 10939
+ 1 435
= 2139 10949
spec 15 127 3125
spec 10950 112 10951
refl 10946
law 10953
subst 10948 892 10546 10952 10954
* 1 1686
= 8716 10956
= 8715 1
* 10056 10453
* 10058 10056
= 10960 1
+ 10398 10543
+ 10400 1
+ 7265 1
+ 3742 10964
= 10963 10965
+ 10045 1
+ 6650 8
= 10967 10968
all 10969
spec 23 64 3125
spec 10970 10397 10971
spec 10966 10543 10972
* 7289 10453
+ 10454 10974
* 7291 10056
+ 10455 10976
= 10977 1
+ 10398 10974
+ 10400 10976
= 10980 10963
= 10976 1
+ 9989 10542
+ 9992 1
+ 1 9992
= 10984 10985
spec 15 9989 3125
spec 10986 10542 10987
* 7289 3750
+ 9855 10989
* 7291 7289
+ 10062 10991
= 10992 1
+ 9989 10989
+ 9992 10991
= 10995 10984
= 10991 1
* 5 10252
* 5 9352
* 17 10999
= 11000 1
* 64 9323
spec 3745 9323 3747
* 59 9323
* 69 9352
* 1 9352
= 11005 11006
refl 11004
law 11008
subst 11007 59 64 3755 11009
= 1 11005
spec 84 9323 3765
subst 11011 11004 10998 11012 11009
subst 11001 11004 11002 11010 11013
subst 11001 11002 10542 11003 11014
* 583 3750
* 5 11016
* 590 7289
* 17 11018
= 11019 70
= 11018 1
* 1 10212
* 5 10214
= 11023 59
refl 11022
law 11025
subst 11024 10212 9323 10217 11026
* 6656 435
spec 10269 435 10270
* 6636 435
* 6682 583
= 11031 6656
refl 11030
law 11033
subst 11032 6636 6656 10088 11034
= 1 11031
spec 6685 435 10280
subst 11036 11030 11016 11037 11034
subst 11021 11030 11028 11035 11038
subst 11021 11028 11022 11029 11039
subst 11021 11022 10252 11027 11040
refl 11017
law 11042
subst 11020 11016 10252 11041 11043
spec 7294 3750 7295
subst 10997 11017 10998 11044 11045
subst 10997 10998 10542 11015 11046
refl 10994
law 11048
subst 10996 10989 10542 11047 11049
+ 1 10991
= 10992 11051
refl 10990
law 11053
subst 11052 9855 9989 10094 11054
subst 10993 10994 10983 11050 11055
* 7291 8
+ 10062 7292
= 11057 11058
* 10668 8
* 10668 5
* 10668 1
+ 11061 11062
= 11060 11063
all 11064
spec 74 7289 3125
spec 11065 1 11066
spec 11059 3750 11067
subst 10982 10990 10983 11056 11068
subst 10982 10983 10543 10988 11069
refl 10979
law 11071
subst 10981 10974 10543 11070 11072
+ 1 10976
= 10977 11074
refl 10975
law 11076
subst 11075 10454 10398 10493 11077
subst 10978 10979 10962 11073 11078
spec 10106 10453 10112
subst 10961 10975 10962 11079 11080
subst 10961 10962 10545 10973 11081
* 10056 7599
* 10058 973
= 11084 10104
refl 11083
law 11086
subst 11085 7599 10453 10518 11087
* 1 973
= 8715 11089
refl 7600
law 11091
subst 11090 973 10056 10142 11092
subst 10958 11083 10959 11088 11093
subst 10958 10959 10545 11082 11094
refl 7601
law 11096
subst 10957 7600 10545 11095 11097
subst 8717 10946 10547 10955 11098
subst 8717 10547 9344 10945 11099
subst 8717 9344 8724 10540 11100
subst 8717 8724 7602 9317 11101
mp 7603 8714 11102
mp 7598 3125 11103
intro 11104
gen 11105
mp 3150 3151 11106
intro 11107
dne 11108
mp 7567 3125 11109
intro 11110
gen 11111
mp 3150 3151 11112
intro 11113
dne 11114
mp 7534 3125 11115
intro 11116
gen 11117
mp 3150 3151 11118
intro 11119
dne 11120
intro 11121
intro 11122
intro 11123
gen 11124
gen 11125
gen 11126
gen 11127
gen 11128
mp 1724 7509 11129
intro 11130
mp 1211 3125 3125
intro 11132
intro 11133
mp 1213 3125 11134
intro 11135
dne 11136
spec 1106 112 3125
mp 1034 11138 3125
intro 11139
mp 1108 11137 11140
= 3749 112
= 6644 127
* 3191 590
= 11144 435
* 3193 761
= 11146 583
* 10212 794
= 11148 1
= 1 590
= 2359 1122
imp 11151 89
all 11152
imp 11153 89
+ 1127 794
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 89
imp 1118 11163
imp 11164 89
imp 11165 89
imp 247 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
= 2557 2201
imp 11175 89
all 11176
imp 11177 89
+ 2206 894
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 2198 11187
imp 11188 89
imp 11189 89
imp 247 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 736 2201
imp 11199 89
all 11200
imp 11201 89
+ 2206 112
= 17 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 89
imp 2198 11211
imp 11212 89
imp 11213 89
imp 247 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
= 590 1
imp 11222 11223
imp 11198 11224
= 736 2382
imp 11226 89
all 11227
imp 11228 89
+ 2387 112
= 17 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
imp 11237 89
imp 2379 11238
imp 11239 89
imp 11240 89
imp 247 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 104
imp 2629 11250
all 11251
spec 1441 894 3125
spec 11252 583 11253
spec 11225 17 11254
mp 11174 11255 3125
mp 1147 11256 3125
refl 583
law 11258
subst 11150 583 17 11257 11259
* 3750 794
= 11261 112
= 1 583
= 2178 1159
imp 11264 89
all 11265
imp 11266 89
+ 1164 761
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
imp 11275 89
imp 1155 11276
imp 11277 89
imp 11278 89
imp 247 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
= 583 1
imp 3115 11288
imp 11174 11289
imp 11222 104
imp 2431 11291
all 11292
spec 1441 794 3125
spec 11293 435 11294
spec 11290 5 11295
mp 11287 11296 3125
mp 1184 11297 3125
refl 435
law 11299
subst 11263 435 5 11298 11300
* 70 794
= 11302 112
= 1 435
= 1097 1513
imp 11305 89
all 11306
imp 11307 89
+ 1518 590
= 17 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11308 11314
imp 11315 89
imp 11316 89
imp 1510 11317
imp 11318 89
imp 11319 89
imp 247 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
= 2178 1478
imp 11329 89
all 11330
imp 11331 89
+ 1483 761
= 17 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11332 11338
imp 11339 89
imp 11340 89
imp 1475 11341
imp 11342 89
imp 11343 89
imp 247 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 2840 3866
imp 11352 11353
imp 2990 104
imp 1184 11355
all 11356
spec 1441 590 3125
spec 11357 127 11358
spec 11354 1 11359
mp 11328 11360 3125
imp 582 286
all 11362
all 11363
* 369 5
s 11365
= 633 11366
imp 11367 89
all 11368
imp 11369 89
* 1 11366
+ 11371 127
= 17 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11370 11377
imp 11378 89
imp 11379 89
imp 11364 11380
imp 11381 89
imp 11382 89
imp 247 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
+ 794 590
= 1109 11392
+ 1 127
+ 1 761
= 11394 11395
= 127 761
imp 11396 11397
= 10949 13
= 435 5
imp 11399 11400
all 11401
spec 46 112 3125
spec 11402 590 11403
spec 11398 794 11404
+ 894 127
= 11406 1
+ 894 761
= 1 11408
refl 11392
law 11410
subst 11409 11392 894 3125 11411
subst 11407 894 11392 11412 3125
mp 11393 11405 11413
subst 11391 112 590 11414 3125
mp 2688 11361 11415
refl 127
law 11417
subst 11304 127 1 11416 11418
subst 11303 1 127 11419 3125
subst 11262 5 435 11301 11420
subst 11149 17 583 11260 11421
intro 11422
mp 1186 3125 3125
intro 11424
intro 11425
mp 1188 3125 11426
intro 11427
dne 11428
mp 1186 11423 11429
intro 11430
mp 999 3125 3125
intro 11432
intro 11433
mp 1188 3125 11434
intro 11435
dne 11436
mp 999 11431 11437
intro 11438
mp 1189 3125 3125
intro 11440
intro 11441
mp 1191 3125 11442
intro 11443
dne 11444
mp 1189 11439 11445
intro 11446
mp 1184 3125 3125
intro 11448
intro 11449
mp 1191 3125 11450
intro 11451
dne 11452
mp 1184 11447 11453
intro 11454
mp 1192 3125 3125
intro 11456
intro 11457
mp 1194 3125 11458
intro 11459
dne 11460
mp 1192 11455 11461
intro 11462
mp 1147 3125 3125
intro 11464
intro 11465
mp 1194 3125 11466
intro 11467
dne 11468
mp 1147 11463 11469
intro 11470
mp 1195 3125 3125
intro 11472
intro 11473
mp 1197 3125 11474
intro 11475
dne 11476
mp 1195 11471 11477
intro 11478
mp 1110 3125 3125
intro 11480
intro 11481
mp 1197 3125 11482
intro 11483
dne 11484
mp 1110 11479 11485
intro 11486
mp 1198 11487 3125
mp 11147 3125 11488
intro 11489
gen 11490
mp 1200 3125 11491
intro 11492
dne 11493
mp 11145 3125 11494
intro 11495
gen 11496
mp 1203 3125 11497
intro 11498
dne 11499
mp 11143 3125 11500
intro 11501
gen 11502
mp 1206 3125 11503
intro 11504
dne 11505
mp 11142 3125 11506
intro 11507
gen 11508
mp 1209 11141 11509
intro 11510
dne 11511
intro 11512
intro 11513
intro 11514
intro 11515
intro 11516
gen 11517
gen 11518
gen 11519
gen 11520
gen 11521
gen 11522
gen 11523
mp 1454 11131 11524
intro 11525
= 633 7418
imp 11527 89
all 11528
imp 11529 89
+ 7423 127
= 17 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11530 11536
imp 11537 89
imp 11538 89
imp 7416 11539
imp 11540 89
imp 11541 89
imp 247 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 7443 104
imp 11550 11551
all 11552
all 11553
imp 1441 11554
all 11555
imp 1341 104
imp 1282 11557
all 11558
all 11559
ind 1441
spec 1343 5 3125
mp 1282 11562 3125
subst 3893 51 1 7404 11563
intro 11564
intro 11565
gen 11566
gen 11567
mp 11560 11561 11568
= 17 374
imp 11570 89
imp 999 11571
imp 11572 89
imp 11573 89
all 11574
= 169 903
imp 11576 89
all 11577
imp 11578 89
imp 11579 286
all 11580
all 11581
* 4524 5
s 11583
= 736 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 112
= 17 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
imp 11597 89
imp 11582 11598
imp 11599 89
imp 11600 89
imp 247 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
= 5 642
imp 11610 89
imp 6605 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11609 11616
spec 1412 17 3125
spec 11617 5 11618
mp 11550 11619 3125
= 17 642
imp 11621 89
imp 6605 11622
imp 11623 89
imp 11624 89
all 11625
= 633 11584
imp 11627 89
all 11628
imp 11629 89
+ 11589 127
= 17 11631
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 11630 11636
imp 11637 89
imp 11638 89
imp 11582 11639
imp 11640 89
imp 11641 89
imp 247 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
= 169 1043
imp 11651 89
all 11652
imp 11653 89
imp 11654 286
all 11655
all 11656
* 4898 5
s 11658
= 736 11659
imp 11660 89
all 11661
imp 11662 89
* 1 11659
+ 11664 112
= 17 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11663 11670
imp 11671 89
imp 11672 89
imp 11657 11673
imp 11674 89
imp 11675 89
imp 247 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
= 5 7599
imp 11685 89
imp 2311 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11684 11691
spec 1412 112 3125
spec 11692 5 11693
mp 11650 11694 3125
= 8734 1
mp 11621 3125 3125
intro 11697
intro 11698
mp 11623 3125 11699
intro 11700
dne 11701
subst 5277 17 642 11702 5279
= 8734 7599
imp 2311 3893
imp 930 11705
imp 2490 104
imp 1820 11707
all 11708
spec 11709 5 3125
spec 11706 1 11710
= 112 639
imp 11712 89
imp 965 11713
mp 965 3125 3125
intro 11715
intro 11716
mp 11714 3125 11717
intro 11718
dne 11719
mp 965 11711 11720
mp 6605 3125 3125
intro 11722
intro 11723
mp 11623 3125 11724
intro 11725
dne 11726
mp 6605 11721 11727
refl 639
law 11729
subst 11704 5 1 11728 11730
subst 11696 642 17 11703 11731
mp 11712 3125 3125
intro 11733
intro 11734
mp 11714 3125 11735
intro 11736
dne 11737
subst 6643 639 17 11732 11738
mp 5249 3125 11739
intro 11740
gen 11741
mp 11626 11695 11742
intro 11743
dne 11744
mp 37 3125 11745
intro 11746
gen 11747
mp 11575 11620 11748
intro 11749
dne 11750
intro 11751
intro 11752
gen 11753
gen 11754
intro 11755
gen 11756
mp 11556 11569 11757
mp 1442 11526 11758
intro 11759
imp 11575 89
= 112 642
imp 11762 89
imp 6605 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
s 8734
= 7 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 5
= 112 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
imp 11782 89
all 11783
= 435 259
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 257 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
all 11794
spec 406 5 3125
spec 11795 1 11796
spec 404 112 11797
= 127 7599
imp 11799 89
imp 2311 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
spec 11803 1 3125
= 127 240
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 238 11811
imp 11812 89
= 583 259
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 257 11818
imp 11819 89
= 583 278
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 276 11825
imp 11826 89
imp 11820 11827
imp 969 11828
all 11829
all 11830
= 169 974
imp 11832 89
all 11833
imp 11834 89
+ 979 17
= 127 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11835 11841
imp 11842 89
imp 11843 89
imp 11831 11844
imp 11845 89
imp 11846 89
imp 11813 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
spec 6603 17 3125
s 8759
= 232 11854
imp 11855 89
all 11856
imp 11857 89
* 1 11854
+ 11859 51
= 112 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11858 11865
imp 11866 89
* 270 127
s 11868
= 269 11869
imp 11870 89
all 11871
imp 11872 89
* 1 11869
+ 11874 267
= 435 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11873 11880
imp 11881 89
imp 818 11882
imp 1372 11883
all 11884
all 11885
imp 11886 11783
imp 11887 89
imp 11888 89
imp 11867 11889
imp 11890 89
spec 11850 5 3125
mp 11867 3125 3125
= 7 455
imp 11894 89
all 11895
imp 11896 89
* 1 455
+ 11898 5
= 583 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11897 11904
imp 11905 89
+ 11366 1
* 4091 435
s 11908
= 11907 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 11365
= 583 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 11906 11922
imp 5044 11923
* 270 583
s 11925
= 269 11926
imp 11927 89
all 11928
imp 11929 89
* 1 11926
+ 11931 267
= 590 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11930 11937
imp 11938 89
imp 599 11939
imp 11654 11940
all 11941
spec 11942 5 3125
spec 11924 1 11943
= 2184 938
imp 11945 89
all 11946
imp 11947 89
= 2365 5
imp 11949 89
all 11950
imp 11951 89
= 736 5
imp 11953 89
all 11954
imp 11955 89
imp 11952 11956
imp 5011 11957
imp 108 5258
imp 4333 11959
all 11960
spec 125 6 3125
spec 11961 583 11962
spec 11958 844 11963
mp 1372 11964 3125
spec 102 583 3125
mp 11948 11965 11966
mp 7413 11944 11967
mp 818 11968 3125
intro 11969
intro 11970
gen 11971
gen 11972
mp 11886 3125 11973
mp 11782 11974 3125
intro 11975
mp 11888 11893 11976
intro 11977
mp 11891 11892 11978
intro 11979
mp 11852 11853 11980
intro 11981
mp 6605 3125 11982
+ 1377 1
* 1643 17
s 11985
= 11984 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 1376
= 112 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
= 633 11986
imp 12000 89
all 12001
imp 12002 89
+ 11991 127
= 112 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12003 12009
imp 12010 89
* 4524 112
s 12012
= 902 12013
imp 12014 89
all 12015
imp 12016 89
* 1 12013
+ 12018 435
= 127 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12017 12024
imp 12025 89
= 7 12013
imp 12027 89
all 12028
imp 12029 89
+ 12018 5
= 127 12031
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
imp 12030 12036
imp 12037 89
imp 12038 6643
imp 12026 12039
* 4898 127
s 12041
= 169 12042
imp 12043 89
all 12044
imp 12045 89
* 1 12042
+ 12047 17
= 435 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12046 12053
imp 12054 89
= 7 12042
imp 12056 89
all 12057
imp 12058 89
+ 12047 5
= 435 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12059 12065
imp 12066 89
imp 12067 104
imp 12055 12068
all 12069
= 169 455
imp 12071 89
all 12072
imp 12073 89
+ 11898 17
= 583 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 12074 12080
imp 12081 89
imp 11906 104
imp 12082 12083
all 12084
all 12085
= 590 533
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 531 12091
imp 12092 89
= 590 688
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 687 12098
imp 12099 89
imp 12100 104
imp 12093 12101
all 12102
all 12103
all 12104
spec 701 17 3125
spec 12105 5 12106
spec 12086 632 12107
spec 12070 112 12108
spec 12040 642 12109
mp 12011 12110 3125
= 902 634
imp 12112 89
all 12113
imp 12114 89
= 2334 844
imp 12116 89
all 12117
imp 12118 89
s 8737
= 7 12120
imp 12121 89
all 12122
imp 12123 89
* 1 12120
+ 12125 5
= 127 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12124 12131
imp 12132 89
+ 974 1
= 12134 12013
imp 12135 89
all 12136
imp 12137 89
+ 12018 973
= 127 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
imp 12133 12146
imp 12119 12147
imp 7413 11883
all 12149
spec 12150 127 3125
spec 12148 1 12151
spec 92 632 3125
mp 12115 12152 12153
mp 11782 12154 3125
mp 11999 12111 12155
mp 11762 11983 12156
intro 12157
mp 11765 11806 12158
intro 12159
mp 11805 3125 12160
intro 12161
gen 12162
mp 11784 11798 12163
intro 12164
dne 12165
intro 12166
mp 1356 3125 3125
intro 12168
intro 12169
mp 1358 3125 12170
intro 12171
dne 12172
mp 1356 12167 12173
intro 12174
mp 851 3125 3125
intro 12176
intro 12177
mp 1358 3125 12178
intro 12179
dne 12180
mp 851 12175 12181
intro 12182
mp 1359 3125 3125
intro 12184
intro 12185
mp 1361 3125 12186
intro 12187
dne 12188
mp 1359 12183 12189
intro 12190
mp 247 3125 3125
intro 12192
intro 12193
mp 1361 3125 12194
intro 12195
dne 12196
mp 247 12191 12197
intro 12198
mp 1362 12199 3125
mp 11768 3125 12200
intro 12201
gen 12202
mp 1364 3125 12203
intro 12204
dne 12205
mp 11761 3125 12206
intro 12207
gen 12208
mp 1367 3125 12209
intro 12210
dne 12211
intro 12212
gen 12213
gen 12214
mp 1413 11760 12215
intro 12216
= 5 51
= 17 51
= 633 11854
imp 12220 89
all 12221
imp 12222 89
+ 11859 127
= 112 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
= 7 11854
imp 12232 89
all 12233
imp 12234 89
+ 11859 5
= 112 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12235 12241
imp 12242 89
imp 12243 5253
imp 12231 12244
s 8762
= 169 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 17
= 127 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
= 7 12246
imp 12260 89
all 12261
imp 12262 89
+ 12251 5
= 127 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
imp 12271 104
imp 12259 12272
all 12273
= 583 533
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 531 12279
imp 12280 89
= 583 688
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 687 12286
imp 12287 89
imp 12288 104
imp 12281 12289
all 12290
all 12291
all 12292
spec 701 5 3125
spec 12293 1 12294
spec 699 0 12295
spec 12274 17 12296
spec 12245 51 12297
mp 1329 12298 3125
mp 247 12299 3125
intro 12300
mp 1329 3125 3125
intro 12302
intro 12303
mp 1331 3125 12304
intro 12305
dne 12306
mp 1329 12301 12307
intro 12308
mp 289 3125 3125
intro 12310
intro 12311
mp 1331 3125 12312
intro 12313
dne 12314
mp 289 12309 12315
intro 12316
mp 1332 3125 3125
intro 12318
intro 12319
mp 1334 3125 12320
intro 12321
dne 12322
mp 1332 12317 12323
intro 12324
mp 1334 3125 12194
intro 12326
dne 12327
mp 247 12325 12328
intro 12329
mp 1335 12330 3125
mp 12219 3125 12331
intro 12332
gen 12333
mp 1337 3125 12334
intro 12335
dne 12336
mp 12218 3125 12337
intro 12338
gen 12339
mp 1340 3125 12340
intro 12341
dne 12342
intro 12343
gen 12344
mp 1344 12217 12345
intro 12346
imp 204 89
spec 630 1 3125
spec 629 5 12349
mp 12348 12350 3125
mp 186 3125 12351
intro 12352
dne 12353
intro 12354
gen 12355
gen 12356
mp 1317 12347 12357
intro 12358
imp 251 1231
= 2 17
imp 12361 89
all 12362
imp 12363 89
= 1233 435
imp 930 1291
imp 12366 89
imp 12367 89
imp 12365 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12364 12382
imp 12383 89
imp 12360 12384
imp 12385 89
* 55 51
= 12387 1
+ 0 5
= 12389 5
+ 0 17
= 12391 17
= 12387 5
= 736 0
imp 12394 89
all 12395
imp 12396 89
imp 12397 1231
= 2 112
imp 12399 89
all 12400
imp 12401 89
= 1233 583
imp 1070 1291
imp 12404 89
imp 12405 89
imp 12403 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12402 12420
imp 12421 89
imp 12398 12422
imp 12423 89
imp 12393 12424
imp 1402 12425
imp 301 12426
imp 1437 12427
imp 12392 12428
= 1233 112
= 633 0
imp 12431 89
all 12432
imp 12433 89
imp 12434 1231
= 2 127
imp 12436 89
all 12437
imp 12438 89
= 1233 590
imp 1796 1291
imp 12441 89
imp 12442 89
imp 12440 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12439 12457
imp 12458 89
imp 12435 12459
imp 12460 89
imp 1284 12461
imp 999 12462
imp 1282 12463
imp 2177 12464
imp 12430 12465
all 12466
+ 0 127
= 12468 127
= 902 0
imp 12470 89
all 12471
imp 12472 89
imp 12473 1231
= 2 435
imp 12475 89
all 12476
imp 12477 89
= 1233 761
imp 1503 1291
imp 12480 89
imp 12481 89
imp 12479 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12478 12496
imp 12497 89
imp 12474 12498
imp 12499 89
imp 1284 12500
imp 6605 12501
imp 1282 12502
imp 1258 12503
imp 12469 12504
all 12505
all 12506
= 2334 0
imp 12508 89
all 12509
imp 12510 89
imp 12511 1231
= 2 583
imp 12513 89
all 12514
imp 12515 89
= 1233 794
imp 4498 1291
imp 12518 89
imp 12519 89
imp 12517 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12516 12534
imp 12535 89
imp 12512 12536
imp 12537 89
imp 1284 12538
imp 999 12539
imp 1282 12540
imp 930 12541
imp 12365 12542
all 12543
all 12544
all 12545
= 1097 0
imp 12547 89
all 12548
imp 12549 89
imp 12550 1102
= 2 590
imp 12552 89
all 12553
imp 12554 89
= 1233 894
imp 1282 1190
imp 12557 89
imp 12558 89
imp 1147 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12555 12576
imp 12577 89
imp 12551 12578
imp 12579 89
imp 1096 12580
imp 999 12581
imp 1282 12582
imp 1070 12583
imp 12403 12584
all 12585
all 12586
all 12587
all 12588
spec 6521 0 6522
spec 12589 51 12590
spec 12546 5 12591
spec 12507 1 12592
spec 12467 51 12593
spec 12429 1 12594
spec 3 5 3125
mp 12390 12595 12596
mp 843 12597 3125
mp 301 12598 3125
mp 843 12599 3125
* 233 51
= 12601 1
= 12601 52
refl 12387
law 12604
subst 12603 55 1 10507 12605
subst 12602 52 1 6538 12606
mp 12388 12600 12607
mp 12386 3125 12608
intro 12609
gen 12610
mp 887 6282 12611
intro 12612
dne 12613
gen 12614
mp 1313 12359 12615
intro 12616
spec 181 583 3125
= 2184 5
imp 12619 89
all 12620
imp 12621 89
= 2178 5
imp 12623 89
all 12624
imp 12625 89
imp 12622 12626
imp 2182 12627
= 2359 5
imp 12629 89
all 12630
imp 12631 89
imp 108 12632
imp 3158 12633
all 12634
spec 125 844 3125
spec 12635 435 12636
spec 12628 583 12637
mp 1101 12638 3125
mp 1108 12639 11140
mp 6441 12618 12640
intro 12641
dne 12642
intro 12643
mp 1103 3125 12644
+ 761 583
= 12646 794
imp 2490 3322
imp 12648 89
imp 12649 89
imp 2556 12650
imp 12651 89
imp 12652 89
imp 4498 12653
imp 12654 89
imp 12655 89
imp 12647 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
spec 1208 112 3125
+ 590 435
= 12669 761
= 1097 1478
imp 12671 89
all 12672
imp 12673 89
+ 1483 590
= 17 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12674 12680
imp 12681 89
imp 12682 89
imp 1475 12683
imp 12684 89
imp 12685 89
imp 247 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 9016 89
imp 2311 12695
imp 12696 89
imp 12697 89
imp 1538 12698
imp 12699 89
imp 12700 89
imp 12694 12701
imp 12702 89
imp 12703 89
imp 12670 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
spec 12665 17 3125
= 4772 590
= 2334 1513
imp 12715 89
all 12716
imp 12717 89
+ 1518 583
= 17 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12726 89
imp 1510 12727
imp 12728 89
imp 12729 89
imp 247 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 9008 89
imp 6605 12739
imp 12740 89
imp 12741 89
imp 1070 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
imp 12747 89
imp 12714 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
spec 12710 5 3125
spec 12751 1 3125
mp 1034 3125 3125
mp 1070 3125 3125
mp 1096 11432 3125
intro 12758
mp 1617 4060 12759
intro 12760
mp 1734 12757 12761
intro 12762
mp 1737 12756 12763
intro 12764
mp 1740 12755 12765
intro 12766
mp 12753 12754 12767
intro 12768
mp 12712 12713 12769
intro 12770
mp 12667 12668 12771
intro 12772
intro 12773
mp 1211 12645 12774
intro 12775
intro 12776
intro 12777
intro 12778
intro 12779
intro 12780
gen 12781
gen 12782
gen 12783
gen 12784
gen 12785
gen 12786
gen 12787
mp 1226 12617 12788
intro 12789
intro 4249
mp 891 3125 12791
spec 181 5 3125
imp 108 11956
imp 1731 12794
spec 11961 1 11962
spec 12795 5 12796
mp 186 12797 3125
mp 204 12798 3125
mp 6286 12793 12799
intro 12800
dne 12801
intro 12802
mp 1026 12792 12803
intro 12804
intro 12805
gen 12806
gen 12807
mp 1032 12790 12808
intro 12809
imp 1368 89
all 12811
imp 12812 89
imp 888 12813
all 12814
imp 1341 89
all 12816
imp 12817 89
ind 888
spec 12816 51 3125
mp 301 12820 3125
intro 12821
mp 12818 12819 12822
imp 7443 89
all 12824
imp 12825 89
spec 12824 58 3125
* 634 112
s 12828
+ 12829 1
= 12830 7418
imp 12831 89
all 12832
imp 12833 89
+ 7423 12828
= 17 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12834 12840
imp 12841 89
imp 12842 89
imp 7416 12843
imp 12844 89
imp 12845 89
imp 247 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 1402 12854
spec 884 5 3125
spec 12855 1 12856
mp 843 12857 3125
mp 882 12827 12858
intro 12859
mp 12826 3125 12860
intro 12861
gen 12862
mp 887 3125 12863
intro 12864
dne 12865
intro 12866
gen 12867
mp 12815 12823 12868
mp 889 12810 12869
intro 12870
* 634 127
s 12872
+ 12873 1
= 12874 7418
imp 12875 89
all 12876
imp 12877 89
+ 7423 12872
= 17 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12878 12884
imp 12885 89
imp 12886 89
imp 7416 12887
imp 12888 89
imp 12889 89
imp 247 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
* 844 435
s 12899
+ 12900 1
= 12901 11584
imp 12902 89
all 12903
imp 12904 89
+ 11589 12899
= 17 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12905 12911
imp 12912 89
imp 12913 89
imp 11582 12914
imp 12915 89
imp 12916 89
imp 247 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
= 7 452
imp 12926 89
all 12927
imp 12928 89
* 1 452
+ 12930 5
= 583 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12929 12936
imp 12937 89
imp 12938 266
imp 11579 12939
all 12940
all 12941
imp 12942 89
imp 12913 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 599 266
imp 11654 12951
all 12952
all 12953
imp 12954 89
imp 11672 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
* 369 17
= 794 763
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 760 12969
imp 12970 89
imp 12971 266
imp 754 12972
all 12973
all 12974
imp 12975 89
imp 750 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
all 12984
all 12985
spec 786 5 3125
spec 12986 1 12987
spec 784 369 12988
spec 12963 12964 12989
* 938 583
s 12991
+ 12992 1
= 12993 11659
imp 12994 89
all 12995
imp 12996 89
+ 11664 12991
= 17 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12997 13003
imp 13004 89
imp 13005 89
imp 11657 13006
imp 13007 89
imp 13008 89
imp 247 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
* 903 590
s 13018
+ 13019 1
= 13020 5154
imp 13021 89
all 13022
imp 13023 89
+ 5159 13018
= 17 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13024 13030
imp 13031 89
imp 13032 89
imp 5152 13033
imp 13034 89
imp 13035 89
imp 247 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
= 112 240
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 238 13049
imp 13050 89
= 435 278
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 276 13056
imp 13057 89
imp 11791 13058
imp 11654 13059
all 13060
all 13061
= 112 12998
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 12997 13067
imp 13068 89
imp 13069 89
imp 13062 13070
imp 13071 89
imp 13072 89
imp 13051 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
spec 13042 5 3125
spec 13076 1 3125
= 232 12246
imp 13081 89
all 13082
imp 13083 89
+ 12251 51
= 127 13085
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 13084 13090
imp 13091 89
= 302 844
imp 13093 89
all 13094
imp 13095 89
= 302 938
imp 13097 89
all 13098
imp 13099 89
* 51 127
s 13101
= 7 13102
imp 13103 89
all 13104
imp 13105 89
* 1 13102
+ 13107 5
= 435 13108
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 13106 13113
imp 13114 89
imp 13115 12243
imp 13100 13116
spec 12941 0 3125
spec 13117 51 13118
spec 306 435 3125
mp 13096 13119 13120
mp 13092 13121 3125
mp 247 3125 13122
= 5 590
imp 13124 89
* 270 435
s 13126
= 269 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 267
= 583 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
= 5135 903
imp 13141 89
all 13142
imp 13143 89
= 4092 1043
imp 13145 89
all 13146
imp 13147 89
* 4091 583
s 13149
= 7 13150
imp 13151 89
all 13152
imp 13153 89
* 1 13150
+ 13155 5
= 590 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13154 13161
imp 13162 89
* 4091 127
s 13164
= 7 13165
imp 13166 89
all 13167
imp 13168 89
* 1 13165
+ 13170 5
= 435 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 13169 13176
imp 13177 89
imp 13163 13178
imp 13148 13179
imp 770 12938
imp 5149 13181
all 13182
spec 13183 6 3125
spec 13180 58 13184
= 4092 6
imp 13186 89
all 13187
imp 13188 89
imp 11956 13189
spec 175 6 3125
spec 13190 590 13191
mp 969 13192 3125
mp 13144 13185 13193
= 736 794
imp 13195 89
all 13196
imp 13197 89
* 369 583
s 13199
= 7 13200
imp 13201 89
all 13202
imp 13203 89
* 1 13200
+ 13205 5
= 590 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 13204 13211
imp 13212 89
= 11907 13150
imp 13214 89
all 13215
imp 13216 89
+ 13155 11365
= 590 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13217 13223
imp 13224 89
imp 13213 13225
imp 13198 13226
* 270 590
s 13228
= 269 13229
imp 13230 89
all 13231
imp 13232 89
* 1 13229
+ 13234 267
= 761 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13233 13240
imp 13241 89
imp 770 13242
imp 898 13243
all 13244
spec 13245 5 3125
spec 13227 1 13246
mp 969 13247 3125
all 13183
imp 1917 804
all 13250
all 13251
= 736 1043
imp 13253 89
all 13254
imp 13255 89
imp 695 13213
imp 13256 13257
imp 13252 13258
* 168 794
s 13260
= 7 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 5
= 894 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
imp 13274 770
imp 1583 13275
all 13276
all 13277
imp 12938 770
imp 5149 13279
imp 13278 13280
all 13281
* 168 894
s 13283
= 7 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 5
= 1035 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
imp 13297 803
imp 582 13298
all 13299
all 13300
imp 599 803
imp 811 13302
imp 13301 13303
all 13304
all 13305
* 168 1035
s 13307
= 7 13308
imp 13309 89
all 13310
imp 13311 89
* 1 13308
+ 13313 5
= 1156 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13312 13319
imp 13320 89
= 894 592
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 589 13326
imp 13327 89
imp 13321 13328
imp 582 13329
all 13330
all 13331
= 761 714
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 712 13337
imp 13338 89
imp 13339 13274
imp 811 13340
imp 13332 13341
all 13342
all 13343
all 13344
* 168 1156
s 13346
= 7 13347
imp 13348 89
all 13349
imp 13350 89
* 1 13347
+ 13352 5
= 1119 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13351 13358
imp 13359 89
imp 13360 599
imp 582 13361
all 13362
all 13363
imp 818 13297
imp 811 13365
imp 13364 13366
all 13367
all 13368
all 13369
all 13370
= 1148 796
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 793 13376
imp 13377 89
imp 13378 599
imp 582 13379
all 13380
all 13381
= 1156 592
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 589 13387
imp 13388 89
imp 818 13389
imp 811 13390
imp 13382 13391
all 13392
all 13393
all 13394
all 13395
all 13396
spec 827 435 3125
spec 13397 127 13398
spec 13371 112 13399
spec 13345 17 13400
spec 13306 938 13401
spec 13282 5 13402
spec 13259 1 13403
mp 13249 13404 3125
mp 11579 13405 3125
mp 266 13406 3125
mp 12938 13248 13407
mp 13140 13194 13408
intro 13409
= 25 761
imp 13411 89
all 13412
imp 13413 89
imp 3893 89
imp 13415 11956
imp 121 13416
spec 210 5 3125
spec 13417 590 13418
= 736 6
imp 13420 89
all 13421
imp 13422 89
imp 13423 121
spec 338 5 3125
spec 13424 590 13425
mp 11579 13426 3125
mp 13414 13419 13427
mp 13125 13428 3125
mp 969 13410 13429
mp 285 3125 13430
intro 13431
* 6 17
s 13433
+ 13434 1
s 6
* 13436 127
s 13437
= 13435 13438
imp 13439 89
all 13440
imp 13441 89
* 1 13438
+ 13443 13433
= 435 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13442 13449
imp 13450 89
subst 3868 5 590 3125 3905
+ 1045 1
* 1921 127
s 13454
= 13453 13455
imp 13456 89
all 13457
imp 13458 89
* 1 13455
+ 13460 1044
= 435 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 13459 13466
imp 13467 89
= 7 7605
imp 13469 89
all 13470
imp 13471 89
* 1 7605
+ 13473 5
= 127 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13472 13479
imp 13480 89
= 1097 7605
imp 13482 89
all 13483
imp 13484 89
+ 13473 590
= 127 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
= 2178 7632
imp 13494 89
all 13495
imp 13496 89
* 1 7632
+ 13498 761
= 435 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
= 7 7632
imp 13507 89
all 13508
imp 13509 89
+ 13498 5
= 435 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13510 13516
imp 13517 89
imp 13518 11223
imp 13506 13519
= 169 7659
imp 13521 89
all 13522
imp 13523 89
* 1 7659
+ 13525 17
= 583 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
= 7 7659
imp 13534 89
all 13535
imp 13536 89
+ 13525 5
= 583 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 104
imp 13533 13546
all 13547
= 169 13200
imp 13549 89
all 13550
imp 13551 89
+ 13205 17
= 590 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13552 13558
imp 13559 89
imp 13213 104
imp 13560 13561
all 13562
all 13563
= 761 533
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 531 13569
imp 13570 89
= 761 688
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 687 13576
imp 13577 89
imp 13578 104
imp 13571 13579
all 13580
all 13581
all 13582
spec 701 112 3125
spec 13583 17 13584
spec 13564 590 13585
spec 13548 583 13586
spec 13520 1 13587
* 903 435
s 13589
= 1097 13590
imp 13591 89
all 13592
imp 13593 89
* 1 13590
+ 13595 590
= 583 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13594 13601
imp 13602 89
= 2178 903
imp 13604 89
all 13605
imp 13606 89
= 2359 1043
imp 13608 89
all 13609
imp 13610 89
* 1043 583
s 13612
= 7 13613
imp 13614 89
all 13615
imp 13616 89
* 1 13613
+ 13618 5
= 590 13619
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 13617 13624
imp 13625 89
imp 13626 13518
imp 13611 13627
spec 13183 590 3125
spec 13628 583 13629
spec 92 938 3125
mp 13607 13630 13631
mp 13603 13632 3125
mp 13493 13588 13633
= 169 496
imp 13635 89
all 13636
imp 13637 89
* 1 496
+ 13639 17
= 435 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13638 13645
imp 13646 89
subst 13647 5 590 3125 3125
mp 13481 13634 13648
subst 13468 583 1 13649 3125
subst 13451 590 5 13452 13650
mp 285 3125 13651
intro 13652
mp 13125 13432 13653
intro 13654
dne 13655
intro 13656
intro 13657
gen 13658
gen 13659
mp 11582 3125 13660
mp 12913 13661 3125
intro 13662
mp 12916 13123 13663
intro 13664
mp 12919 13080 13665
intro 13666
mp 13078 13079 13667
intro 13668
intro 13669
mp 12942 3125 3125
intro 13671
intro 13672
mp 12944 3125 13673
intro 13674
dne 13675
mp 12942 13670 13676
intro 13677
mp 12913 3125 3125
intro 13679
intro 13680
mp 12944 3125 13681
intro 13682
dne 13683
mp 12913 13678 13684
intro 13685
mp 12945 13686 3125
mp 13044 3125 13687
intro 13688
gen 13689
mp 12947 3125 13690
intro 13691
dne 13692
mp 13017 3125 13693
intro 13694
gen 13695
mp 12950 12990 13696
intro 13697
dne 13698
intro 13699
mp 750 3125 3125
intro 13701
intro 13702
mp 833 3125 13703
intro 13704
dne 13705
mp 750 13700 13706
intro 13707
mp 831 3125 3125
intro 13709
intro 13710
mp 833 3125 13711
intro 13712
dne 13713
mp 831 13708 13714
intro 13715
mp 834 3125 3125
intro 13717
intro 13718
mp 836 3125 13719
intro 13720
dne 13721
mp 834 13716 13722
intro 13723
mp 836 3125 12194
intro 13725
dne 13726
mp 247 13724 13727
intro 13728
mp 837 13729 3125
mp 12925 3125 13730
intro 13731
gen 13732
mp 839 3125 13733
intro 13734
dne 13735
mp 12898 3125 13736
intro 13737
gen 13738
mp 842 3125 13739
intro 13740
dne 13741
intro 13742
gen 13743
gen 13744
mp 885 12871 13745
intro 13746
* 369 590
s 13748
= 7 13749
imp 13750 89
all 13751
imp 13752 89
* 1 13749
+ 13754 5
= 761 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13753 13760
imp 13761 89
imp 13762 89
all 13763
imp 803 89
all 13765
imp 13766 89
= 894 259
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 257 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
all 13777
spec 406 583 3125
spec 13778 435 13779
spec 13767 5 13780
= 169 13749
imp 13782 89
all 13783
imp 13784 89
+ 13754 17
= 761 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13785 13791
imp 13792 89
* 632 761
s 13794
= 7 13795
imp 13796 89
all 13797
imp 13798 89
* 1 13795
+ 13800 5
= 794 13801
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13799 13806
imp 13807 89
* 632 583
s 13809
= 169 13810
imp 13811 89
all 13812
imp 13813 89
* 1 13810
+ 13815 17
= 590 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13814 13821
imp 13822 89
= 7 13810
imp 13824 89
all 13825
imp 13826 89
+ 13815 5
= 590 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
imp 13835 104
imp 13823 13836
* 634 590
s 13838
= 169 13839
imp 13840 89
all 13841
imp 13842 89
* 1 13839
+ 13844 17
= 761 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13843 13850
imp 13851 89
= 7 13839
imp 13853 89
all 13854
imp 13855 89
+ 13844 5
= 761 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
imp 13864 104
imp 13852 13865
all 13866
* 369 761
s 13868
= 169 13869
imp 13870 89
all 13871
imp 13872 89
* 1 13869
+ 13874 17
= 794 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13873 13880
imp 13881 89
= 7 13869
imp 13883 89
all 13884
imp 13885 89
+ 13874 5
= 794 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13886 13892
imp 13893 89
imp 13894 104
imp 13882 13895
all 13896
all 13897
= 894 533
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 531 13903
imp 13904 89
= 894 688
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 687 13910
imp 13911 89
imp 13912 104
imp 13905 13913
all 13914
all 13915
all 13916
spec 701 435 3125
spec 13917 127 13918
spec 13898 17 13919
spec 13867 1 13920
spec 13837 5 13921
imp 13808 13835
imp 1577 13923
imp 754 13275
all 13925
spec 13926 17 3125
spec 13924 1 13927
mp 1911 13928 3125
mp 13762 13929 3125
mp 11906 13922 13930
mp 12082 13931 3125
subst 13808 1 5 13932 3125
mp 13793 3125 13933
intro 13934
gen 13935
mp 13764 13781 13936
intro 13937
dne 13938
intro 13939
intro 13940
intro 13941
gen 13942
gen 13943
gen 13944
gen 13945
gen 13946
gen 13947
gen 13948
mp 828 13747 13949
intro 13950
imp 434 354
imp 315 13952
all 13953
+ 435 17
+ 13955 1
= 13956 5
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13954 13961
imp 13962 89
imp 13963 89
imp 315 13964
imp 13965 89
imp 13966 89
all 13967
+ 1771 1
= 13969 5
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 357 13974
imp 13975 89
imp 13976 89
imp 315 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
spec 367 113 3125
spec 13982 5 13983
imp 803 266
imp 1372 13985
all 13986
all 13987
imp 13988 89
imp 1425 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 770 721
imp 754 13998
all 13999
all 14000
imp 14001 89
all 14002
= 2139 5
imp 14004 89
all 14005
imp 14006 89
imp 5271 354
imp 315 14008
all 14009
= 1104 5
imp 14011 89
all 14012
imp 14013 89
imp 803 721
imp 1372 14015
all 14016
all 14017
imp 14018 89
all 14019
imp 14020 89
imp 14014 14021
imp 14010 14022
imp 315 14023
imp 13274 721
imp 582 14025
all 14026
all 14027
imp 14028 89
all 14029
imp 14030 89
imp 12622 14031
imp 357 14032
imp 315 14033
all 14034
= 1035 592
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 589 14040
imp 14041 89
imp 14042 721
imp 582 14043
all 14044
all 14045
imp 14046 89
all 14047
imp 14048 89
imp 11952 14049
imp 357 14050
imp 315 14051
all 14052
all 14053
spec 734 127 3125
spec 14054 112 14055
spec 14035 17 14056
spec 14024 1 14057
mp 315 14058 3125
mp 13954 14059 3125
= 2139 13955
imp 14061 89
all 14062
imp 14063 89
= 1104 1771
imp 14065 89
all 14066
imp 14067 89
imp 13973 14014
imp 14068 14069
= 2184 17
imp 14071 89
all 14072
imp 14073 89
imp 108 12622
imp 14074 14075
all 14076
spec 125 127 3125
spec 14077 8894 14078
spec 14070 1 14079
= 8894 8894
spec 14062 5 3125
refl 8894
law 14083
mp 14081 14082 14084
intro 14085
mp 14064 14080 14086
mp 13960 14087 3125
mp 14007 14060 14088
imp 13274 266
imp 969 14090
all 14091
all 14092
imp 14093 89
imp 2165 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
= 633 12829
imp 14103 89
all 14104
imp 14105 89
* 1 12829
+ 14107 127
= 5 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14106 14113
imp 14114 89
= 127 12931
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 12929 14120
imp 14121 89
= 112 12931
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 12929 14127
imp 14128 89
imp 14122 14129
imp 1372 14130
all 14131
all 14132
imp 14133 89
imp 14115 14134
imp 14135 89
imp 14136 89
all 14137
imp 5271 487
imp 315 14139
all 14140
= 8 583
imp 14142 89
all 14143
imp 14144 89
imp 14145 568
imp 315 14146
all 14147
* 844 127
s 14149
= 169 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 17
= 5 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
= 435 592
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 589 14168
imp 14169 89
imp 14170 606
imp 969 14171
all 14172
all 14173
imp 14174 89
imp 14163 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 350 14180
imp 14148 14181
imp 564 14182
imp 350 439
imp 315 14184
all 14185
= 5 12075
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 12074 14191
imp 14192 89
= 583 763
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 760 14198
imp 14199 89
= 112 763
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 760 14205
imp 14206 89
imp 14200 14207
imp 582 14208
all 14209
all 14210
imp 14211 89
imp 14193 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 434 14217
imp 14186 14218
imp 430 14219
all 14220
spec 622 1 3125
spec 621 5 14222
spec 14221 112 14223
spec 14183 17 14224
mp 311 14225 3125
mp 14141 14226 3125
= 13969 17
imp 14228 89
all 14229
imp 14230 89
= 113 1771
imp 14232 89
all 14233
imp 14234 89
= 128 5429
imp 14236 89
all 14237
imp 14238 89
+ 5429 1
= 14240 5
imp 14241 89
all 14242
imp 14243 89
imp 14244 706
imp 14239 14245
= 2139 17
imp 14247 89
all 14248
imp 14249 89
imp 108 14007
imp 14250 14251
all 14252
spec 125 17 3125
spec 14253 13955 14254
spec 14246 5 14255
+ 17 435
= 14257 13955
spec 14233 435 3125
+ 1 112
= 113 14260
spec 15 17 3125
spec 14261 435 14262
mp 14258 14259 14263
intro 14264
mp 14235 14256 14265
mp 14231 14266 3125
mp 117 14227 14267
imp 13297 266
imp 934 14269
all 14270
all 14271
imp 14272 89
imp 2346 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
spec 14279 1 3125
imp 803 14129
imp 1372 14283
all 14284
all 14285
imp 14286 89
imp 14115 14287
imp 14288 89
spec 14097 17 3125
mp 14115 3125 3125
= 435 13206
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 13204 14296
imp 14297 89
= 127 13206
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 13204 14303
imp 14304 89
imp 14298 14305
imp 5011 14306
= 435 763
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 760 14312
imp 14313 89
imp 14200 14314
imp 934 14315
all 14316
spec 14317 5 3125
spec 14307 1 14318
mp 1372 14319 3125
* 369 794
s 14321
= 7 14322
imp 14323 89
all 14324
imp 14325 89
* 1 14322
+ 14327 5
= 894 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14326 14333
imp 14334 89
imp 14335 14298
imp 5011 14336
imp 13297 14200
imp 934 14338
all 14339
spec 14340 5 3125
spec 14337 1 14341
mp 1372 14342 3125
mp 803 14343 3125
mp 14122 14320 14344
intro 14345
intro 14346
gen 14347
gen 14348
mp 14286 14291 14349
intro 14350
mp 14289 14290 14351
intro 14352
mp 14099 14282 14353
intro 14354
intro 14355
mp 14133 3125 3125
intro 14357
intro 14358
mp 14135 3125 14359
intro 14360
dne 14361
mp 14133 14356 14362
intro 14363
intro 14291
intro 14365
mp 14135 3125 14366
intro 14367
dne 14368
mp 14115 14364 14369
intro 14370
mp 14136 14371 3125
mp 14281 3125 14372
intro 14373
gen 14374
mp 14138 14268 14375
intro 14376
dne 14377
mp 14102 3125 14378
intro 14379
gen 14380
mp 14003 14089 14381
intro 14382
dne 14383
intro 14384
mp 13960 3125 3125
intro 14386
intro 14387
mp 13962 3125 14388
intro 14389
dne 14390
mp 13960 14385 14391
intro 14392
mp 13954 3125 3125
intro 14394
intro 14395
mp 13962 3125 14396
intro 14397
dne 14398
mp 13954 14393 14399
intro 14400
mp 13963 3125 3125
intro 14402
intro 14403
mp 13965 3125 14404
intro 14405
dne 14406
mp 13963 14401 14407
intro 14408
mp 315 3125 3125
intro 14410
intro 14411
mp 13965 3125 14412
intro 14413
dne 14414
mp 315 14409 14415
intro 14416
mp 13966 14417 3125
mp 13997 3125 14418
intro 14419
gen 14420
mp 13968 13984 14421
intro 14422
dne 14423
gen 14424
gen 14425
gen 14426
gen 14427
mp 787 13951 14428
intro 14429
= 169 127
imp 14431 89
all 14432
imp 14433 89
imp 770 14129
imp 14434 14435
all 14436
all 14437
imp 14438 89
all 14439
imp 14440 89
imp 350 14441
all 14442
spec 14442 5 3125
spec 92 5 3125
mp 6291 14444 14445
intro 14446
= 169 632
imp 14448 89
all 14449
imp 14450 89
imp 14451 14435
all 14452
all 14453
imp 14454 89
all 14455
imp 14456 89
imp 494 14457
imp 14442 14458
all 14459
imp 251 722
all 14461
all 14462
imp 14463 89
all 14464
imp 14465 89
imp 12364 14466
ind 14442
= 0 259
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 257 14473
imp 14474 89
imp 12938 14475
imp 251 14476
all 14477
all 14478
spec 14464 0 3125
imp 97 11956
imp 12397 14481
spec 11961 0 11962
spec 14482 5 14483
mp 251 14484 3125
spec 97 5 3125
mp 12364 14485 14486
mp 6286 12793 14487
intro 14488
dne 14489
intro 14490
intro 14491
gen 14492
gen 14493
mp 14479 14480 14494
intro 14495
intro 14496
mp 14467 14468 14497
mp 350 3125 3125
= 169 634
imp 14500 89
all 14501
imp 14502 89
imp 803 606
imp 14503 14504
all 14505
all 14506
imp 14507 89
all 14508
imp 14509 89
imp 13213 89
all 14511
imp 770 89
all 14513
imp 14514 89
= 794 259
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 257 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
all 14525
spec 406 435 3125
spec 14526 127 14527
spec 14515 5 14528
imp 13274 14207
imp 848 14530
all 14531
all 14532
imp 14533 89
all 14534
imp 14535 89
* 632 435
s 14537
= 169 14538
imp 14539 89
all 14540
imp 14541 89
* 1 14538
+ 14543 17
= 5 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14542 14549
imp 14550 89
imp 14314 14207
imp 754 14552
all 14553
all 14554
imp 14555 89
imp 14551 14556
imp 14557 89
imp 14558 89
all 14559
= 302 435
imp 14561 89
all 14562
imp 14563 89
= 59 583
imp 14565 89
all 14566
imp 14567 89
imp 5271 14568
imp 315 14569
all 14570
* 634 583
s 14572
= 169 14573
imp 14574 89
all 14575
imp 14576 89
* 1 14573
+ 14578 17
= 5 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14577 14584
imp 14585 89
= 583 796
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 793 14591
imp 14592 89
= 112 796
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 793 14598
imp 14599 89
imp 14593 14600
imp 1372 14601
all 14602
all 14603
imp 14604 89
imp 14586 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 5271 14610
imp 14571 14611
imp 14564 14612
= 302 583
imp 14614 89
all 14615
imp 14616 89
= 59 590
imp 14618 89
all 14619
imp 14620 89
imp 350 14621
imp 315 14622
all 14623
= 5 13786
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 13785 14629
imp 14630 89
= 590 13267
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 13265 14636
imp 14637 89
= 112 13267
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 13265 14643
imp 14644 89
imp 14638 14645
imp 582 14646
all 14647
all 14648
imp 14649 89
imp 14631 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14145 14655
imp 14624 14656
imp 14617 14657
all 14658
= 761 592
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 589 14664
imp 14665 89
imp 14666 606
imp 582 14667
all 14668
all 14669
imp 14670 89
imp 578 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 350 14676
imp 571 14677
imp 564 14678
all 14679
all 14680
spec 622 5 3125
spec 14681 112 14682
spec 14659 17 14683
spec 14613 1 14684
mp 430 14685 3125
= 8 590
imp 14687 89
all 14688
imp 14689 89
imp 14690 14568
imp 315 14691
spec 14692 1 3125
mp 315 14693 3125
imp 14007 108
imp 4371 14695
spec 125 1 3125
spec 124 112 14697
spec 14696 435 14698
mp 434 14699 3125
mp 4705 14700 3125
mp 14145 14694 14701
intro 14702
intro 14703
gen 14704
mp 442 14686 14705
= 2184 127
imp 14707 89
all 14708
imp 14709 89
imp 11952 108
imp 13414 14711
spec 124 583 14697
spec 14712 112 14713
* 632 590
s 14715
= 7 14716
imp 14717 89
all 14718
imp 14719 89
* 1 14716
+ 14721 5
= 761 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14720 14727
imp 14728 89
= 8 761
imp 14730 89
all 14731
imp 14732 89
imp 14729 14733
= 8 794
imp 14735 89
all 14736
imp 14737 89
imp 803 14738
all 14739
= 8 894
imp 14741 89
all 14742
imp 14743 89
imp 13774 14744
all 14745
all 14746
spec 627 583 3125
spec 14747 435 14748
spec 14740 17 14749
spec 14734 1 14750
mp 13213 14751 3125
mp 14690 14714 14752
mp 14710 14753 3125
mp 434 14706 14754
imp 13297 14600
imp 7413 14756
all 14757
all 14758
imp 14759 89
all 14760
imp 14761 89
spec 14760 1 3125
= 5 435
imp 14764 89
= 736 590
imp 14766 89
all 14767
imp 14768 89
= 583 13887
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 13886 14774
imp 14775 89
= 127 13887
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 13886 14781
imp 14782 89
imp 14776 14783
imp 14769 14784
= 435 13267
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 13265 14790
imp 14791 89
imp 14638 14792
imp 969 14793
all 14794
spec 14795 5 3125
spec 14785 1 14796
mp 754 14797 3125
* 369 894
s 14799
= 7 14800
imp 14801 89
all 14802
imp 14803 89
* 1 14800
+ 14805 5
= 1035 14806
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 14804 14811
imp 14812 89
imp 14813 14776
imp 14769 14814
imp 13321 14638
imp 969 14816
all 14817
spec 14818 5 3125
spec 14815 1 14819
mp 754 14820 3125
mp 13274 14821 3125
mp 14314 14798 14822
intro 14823
spec 13417 435 13418
spec 13424 435 13425
mp 848 14826 3125
mp 4473 14825 14827
mp 14765 14828 3125
mp 754 14824 14829
mp 14207 3125 14830
intro 14831
* 6 761
s 14833
= 169 14834
imp 14835 89
all 14836
imp 14837 89
* 1 14834
+ 14839 17
= 127 14840
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 14838 14845
imp 14846 89
subst 3868 5 435 3125 3905
* 844 794
s 14849
= 7 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 5
= 894 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
* 938 761
s 14864
= 7 14865
imp 14866 89
all 14867
imp 14868 89
* 1 14865
+ 14870 5
= 127 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14869 14876
imp 14877 89
= 633 14850
imp 14879 89
all 14880
imp 14881 89
+ 14855 127
= 894 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14882 14888
imp 14889 89
* 938 894
s 14891
= 902 14892
imp 14893 89
all 14894
imp 14895 89
* 1 14892
+ 14897 435
= 1035 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14896 14903
imp 14904 89
= 7 14892
imp 14906 89
all 14907
imp 14908 89
+ 14897 5
= 1035 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14909 14915
imp 14916 89
imp 14917 6643
imp 14905 14918
* 903 1035
s 14920
= 169 14921
imp 14922 89
all 14923
imp 14924 89
* 1 14921
+ 14926 17
= 1156 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
= 7 14921
imp 14935 89
all 14936
imp 14937 89
+ 14926 5
= 1156 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
imp 14946 104
imp 14934 14947
all 14948
* 369 1156
s 14950
= 169 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 17
= 1119 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
= 7 14951
imp 14965 89
all 14966
imp 14967 89
+ 14956 5
= 1119 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14968 14974
imp 14975 89
imp 14976 104
imp 14964 14977
all 14978
all 14979
= 1148 533
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 531 14985
imp 14986 89
= 1148 688
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 687 14992
imp 14993 89
imp 14994 104
imp 14987 14995
all 14996
all 14997
all 14998
spec 701 794 3125
spec 14999 761 15000
spec 14980 435 15001
spec 14949 112 15002
spec 14919 1 15003
mp 14890 15004 3125
mp 14863 15005 3125
subst 14878 112 1 15006 3125
intro 15007
* 6 894
s 15009
= 169 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 17
= 1035 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
subst 11263 435 5 14848 11300
subst 15023 5 435 15024 3125
mp 14863 15008 15025
subst 14847 435 5 14848 15026
mp 14207 3125 15027
intro 15028
mp 14765 14832 15029
intro 15030
dne 15031
intro 15032
intro 15033
gen 15034
gen 15035
mp 14533 14763 15036
intro 15037
intro 15038
mp 14555 3125 3125
intro 15040
intro 15041
mp 14557 3125 15042
intro 15043
dne 15044
mp 14555 15039 15045
intro 15046
mp 14551 3125 3125
intro 15048
intro 15049
mp 14557 3125 15050
intro 15051
dne 15052
mp 14551 15047 15053
intro 15054
mp 14558 15055 3125
mp 14762 3125 15056
intro 15057
gen 15058
mp 14560 14755 15059
intro 15060
dne 15061
mp 14536 3125 15062
intro 15063
gen 15064
mp 14512 14529 15065
intro 15066
dne 15067
mp 14510 3125 15068
intro 15069
gen 15070
mp 14440 14499 15071
intro 15072
dne 15073
intro 15074
= 25 168
imp 15076 89
all 15077
imp 15078 89
imp 186 108
imp 15079 15080
spec 124 193 14697
spec 15081 17 15082
spec 102 1 3125
mp 102 15083 15084
mp 494 15085 3125
mp 350 15075 15086
intro 15087
intro 15088
gen 15089
mp 14460 14498 15090
mp 14443 14447 15091
intro 15092
intro 15093
intro 15094
gen 15095
gen 15096
gen 15097
gen 15098
mp 735 14430 15099
intro 15100
+ 541 5
= 15102 435
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 687 15107
imp 15108 89
+ 541 17
= 15110 435
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 531 15115
imp 15116 89
= 736 14538
imp 15118 89
all 15119
imp 15120 89
* 14538 1
+ 15122 112
= 15123 583
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15121 15128
imp 15129 89
= 7 14538
imp 15131 89
all 15132
imp 15133 89
+ 15122 5
= 15135 583
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
imp 15142 3893
imp 15130 15143
* 14573 1
+ 15145 17
= 15146 590
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 14577 15151
imp 15152 89
= 7 14573
imp 15154 89
all 15155
imp 15156 89
+ 15145 5
= 15158 590
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
imp 15165 104
imp 15153 15166
all 15167
= 658 761
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 657 15173
imp 15174 89
= 375 761
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 373 15180
imp 15181 89
imp 15182 104
imp 15175 15183
all 15184
all 15185
spec 677 127 3125
spec 15186 252 15187
spec 15168 5 15188
spec 15144 1 15189
+ 14543 5
= 583 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15134 15196
imp 15197 89
imp 15198 15142
* 585 1
+ 15200 5
= 15201 590
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 589 15206
imp 15207 89
imp 599 15208
all 15209
= 761 259
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
imp 257 15215
imp 15216 89
= 389 761
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 257 15222
imp 15223 89
imp 15217 15224
all 15225
all 15226
spec 682 127 3125
spec 15227 112 15228
spec 15210 17 15229
spec 15199 5 15230
mp 540 15231 3125
mp 15117 15190 15232
spec 15199 1 15230
mp 695 15234 3125
mp 15109 15233 15235
intro 15236
intro 15237
gen 15238
gen 15239
gen 15240
gen 15241
gen 15242
mp 702 15101 15243
intro 15244
mp 257 3125 3125
intro 15246
intro 15247
mp 265 3125 15248
intro 15249
dne 15250
mp 257 3125 15251
mp 263 3125 3125
intro 15253
intro 15254
mp 265 3125 15255
intro 15256
dne 15257
spec 15112 1 3125
* 499 5
+ 15260 17
= 15261 1
subst 11304 127 259 3125 11418
= 15261 42
= 541 532
spec 66 253 3125
spec 15265 1 15266
refl 389
law 15268
subst 15264 388 258 15267 15269
subst 15262 259 127 15263 15270
mp 390 15259 15271
intro 15272
mp 15114 3125 15273
intro 15274
gen 15275
mp 262 15258 15276
intro 15277
dne 15278
mp 393 15252 15279
intro 15280
intro 15281
gen 15282
gen 15283
gen 15284
gen 15285
mp 683 15245 15286
intro 15287
imp 644 89
all 15289
+ 639 17
= 640 15291
= 11394 14260
imp 15293 6554
spec 11402 17 11403
spec 15294 639 15295
+ 8734 127
= 15297 1
+ 7599 112
+ 8734 112
= 15299 15300
imp 350 3893
imp 121 15302
spec 214 5 3125
spec 15303 1 15304
= 736 634
imp 15306 89
all 15307
imp 15308 89
+ 1376 112
= 15310 583
+ 7599 127
= 15312 583
imp 15313 204
imp 15311 15314
imp 4770 15315
+ 973 127
= 15317 590
+ 9062 435
= 15319 590
imp 15320 204
imp 15318 15321
imp 4908 15322
all 15323
= 2334 903
imp 15325 89
all 15326
imp 15327 89
+ 939 435
= 15329 761
+ 8977 17
= 15331 761
imp 15332 204
imp 15330 15333
imp 15328 15334
all 15335
all 15336
+ 904 112
= 15338 794
* 903 1
+ 15340 17
= 15341 794
imp 15342 204
imp 15339 15343
imp 5759 15344
all 15345
all 15346
all 15347
= 640 894
= 643 894
imp 15350 204
imp 15349 15351
imp 638 15352
all 15353
all 15354
all 15355
all 15356
spec 652 435 3125
spec 15357 127 15358
spec 15348 17 15359
spec 15337 112 15360
spec 15324 1 15361
spec 15316 5 15362
mp 15309 15363 3125
mp 644 15364 3125
mp 641 15365 3125
mp 108 15305 15366
= 15297 583
= 15299 583
imp 15369 350
imp 15368 15370
imp 5427 15371
+ 973 435
= 15373 590
+ 9062 127
= 15375 590
imp 15376 204
imp 15374 15377
imp 5557 15378
all 15379
+ 939 583
= 15381 761
imp 15382 15333
imp 5656 15383
all 15384
all 15385
spec 15348 112 15359
spec 15386 17 15387
spec 15380 5 15388
spec 15372 1 15389
mp 638 15390 3125
mp 641 15391 3125
mp 644 15392 3125
mp 204 15367 15393
subst 3868 5 1 15394 3905
subst 3908 1 5 15395 4028
refl 15291
law 15397
subst 15301 5 1 15396 15398
= 1 15310
refl 643
law 15401
subst 15400 643 435 3125 15402
subst 11288 643 15291 15399 15403
subst 15298 435 15291 15404 3125
mp 15292 15296 15405
mp 5249 3125 15406
intro 15407
gen 15408
mp 15290 3125 15409
intro 15410
dne 15411
mp 37 3125 15412
intro 15413
gen 15414
mp 661 3125 15415
intro 15416
dne 15417
intro 15418
mp 669 3125 3125
intro 15420
intro 15421
mp 671 3125 15422
intro 15423
dne 15424
mp 669 15419 15425
intro 15426
mp 373 3125 3125
intro 15428
intro 15429
mp 671 3125 15430
intro 15431
dne 15432
mp 373 15427 15433
intro 15434
mp 672 15435 3125
intro 15436
mp 662 3125 3125
intro 15438
intro 15439
mp 664 3125 15440
intro 15441
dne 15442
mp 662 15437 15443
intro 15444
mp 657 3125 3125
intro 15446
intro 15447
mp 664 3125 15448
intro 15449
dne 15450
mp 657 15445 15451
intro 15452
mp 665 15453 3125
intro 15454
intro 15455
gen 15456
gen 15457
gen 15458
gen 15459
mp 678 15288 15460
intro 15461
s 15297
+ 15463 1
= 15464 15297
imp 15465 89
all 15466
imp 15467 89
spec 181 640 3125
+ 15310 1
= 15470 15297
imp 15471 89
all 15472
imp 15473 89
= 15464 15310
imp 15475 89
all 15476
imp 15477 89
+ 8737 435
s 15479
+ 15480 1
+ 8733 127
= 15481 15482
imp 15483 89
all 15484
imp 15485 89
+ 15482 1
= 15487 5
imp 15488 89
all 15489
imp 15490 89
= 15481 5
imp 15492 89
all 15493
imp 15494 89
imp 15491 15495
imp 15486 15496
* 938 127
+ 15498 583
s 15499
+ 15500 1
= 15501 17
imp 15502 89
all 15503
imp 15504 89
= 15501 5
imp 15506 89
all 15507
imp 15508 89
imp 108 15509
imp 15505 15510
all 15511
s 640
spec 125 15513 3125
spec 15512 643 15514
spec 15497 640 15515
+ 8734 634
+ 15517 1
= 15518 15310
imp 15519 89
all 15520
imp 15521 89
= 15464 15517
imp 15523 89
all 15524
imp 15525 89
+ 8737 844
= 15481 15527
imp 15528 89
all 15529
imp 15530 89
+ 15527 1
= 15532 5
imp 15533 89
all 15534
imp 15535 89
imp 15536 15495
imp 15531 15537
+ 639 632
spec 15512 15539 15514
spec 15538 643 15540
+ 8734 632
+ 15542 1
= 15543 15517
imp 15544 89
all 15545
imp 15546 89
= 15464 15542
imp 15548 89
all 15549
imp 15550 89
+ 8737 634
= 15481 15552
imp 15553 89
all 15554
imp 15555 89
+ 15552 1
= 15557 5
imp 15558 89
all 15559
imp 15560 89
imp 15561 15495
imp 15556 15562
+ 639 369
spec 15512 15564 15514
spec 15563 15539 15565
= 15513 15564
= 15463 1
imp 15568 15495
spec 110 15513 3125
spec 15569 15564 15570
= 1 15542
addS 639 112
law 15573
refl 15564
law 15575
subst 15572 15564 15513 15574 15576
mp 15567 15571 15577
mp 15551 15566 15578
+ 8734 1
= 15580 8734
imp 15581 89
all 15582
imp 15583 89
+ 8737 1
= 15585 8737
imp 15586 89
all 15587
imp 15588 89
+ 8737 5
= 15557 15590
imp 15591 89
all 15592
imp 15593 89
imp 5266 15594
imp 15589 15595
+ 15498 1
= 15597 15498
imp 15598 89
all 15599
imp 15600 89
+ 15498 17
+ 15602 1
+ 15498 5
= 15603 15604
imp 15605 89
all 15606
imp 15607 89
imp 108 15608
imp 15601 15609
all 15610
+ 13589 1
= 15612 112
imp 15613 89
all 15614
imp 15615 89
+ 13589 17
+ 15617 1
= 15618 135
imp 15619 89
all 15620
imp 15621 89
imp 108 15622
imp 15616 15623
all 15624
all 15625
spec 144 639 3125
spec 15626 639 15627
spec 15611 369 15628
spec 15596 632 15629
spec 92 639 3125
mp 15584 15630 15631
mp 638 15632 3125
mp 15547 15579 15633
mp 15526 15541 15634
+ 1376 1
= 15636 15310
imp 15637 89
all 15638
imp 15639 89
= 15518 1376
imp 15641 89
all 15642
imp 15643 89
= 15532 8733
imp 15645 89
all 15646
imp 15647 89
+ 8733 1
= 15649 5
imp 15650 89
all 15651
imp 15652 89
imp 15653 15536
imp 15648 15654
+ 15498 938
+ 15656 1
= 15657 17
imp 15658 89
all 15659
imp 15660 89
= 15657 5
imp 15662 89
all 15663
imp 15664 89
imp 108 15665
imp 15661 15666
all 15667
spec 125 15539 3125
spec 15668 642 15669
spec 15655 643 15670
* 634 168
+ 15672 1
= 15673 1376
imp 15674 89
all 15675
imp 15676 89
= 15518 15672
imp 15678 89
all 15679
imp 15680 89
* 844 369
= 15532 15682
imp 15683 89
all 15684
imp 15685 89
+ 15682 1
= 15687 5
imp 15688 89
all 15689
imp 15690 89
imp 15691 15536
imp 15686 15692
* 632 6
spec 15668 15694 15669
spec 15693 642 15695
= 15539 15694
= 15517 1
imp 15698 15536
spec 110 15539 3125
spec 15699 15694 15700
= 1 15672
mulS 632 5
law 15703
refl 15694
law 15705
subst 15702 15694 15539 15704 15706
mp 15697 15701 15707
mp 15681 15696 15708
= 15687 973
imp 15710 89
all 15711
imp 15712 89
imp 11956 15713
imp 12119 15714
= 1097 938
imp 15716 89
all 15717
imp 15718 89
+ 7602 1
= 15720 939
imp 15721 89
all 15722
imp 15723 89
imp 108 15724
imp 15719 15725
all 15726
* 903 17
+ 15728 1
= 15729 148
imp 15730 89
all 15731
imp 15732 89
imp 108 15733
imp 4975 15734
all 15735
all 15736
spec 157 632 3125
spec 15737 632 15738
spec 15727 6 15739
spec 15715 1 15740
mp 12115 15741 12153
mp 186 15742 3125
mp 15677 15709 15743
mp 15644 15671 15744
= 643 643
spec 15638 17 3125
mp 15746 15747 15402
intro 15748
mp 15640 15745 15749
mp 15522 15635 15750
mp 15478 15516 15751
= 643 640
= 15310 1
imp 15754 15491
spec 110 643 3125
spec 15755 640 15756
= 1 15297
refl 640
law 15759
subst 15758 640 435 3125 15760
subst 15754 435 640 15761 3125
mp 15753 15757 15762
mp 15474 15752 15763
mp 15468 15469 15764
intro 15765
mp 186 15766 12351
intro 15767
dne 15768
intro 15769
intro 15770
intro 15771
gen 15772
gen 15773
gen 15774
gen 15775
gen 15776
gen 15777
mp 653 15462 15778
intro 15779
imp 3908 89
spec 210 1 3125
spec 209 5 15782
imp 358 350
spec 206 5 3125
spec 15784 1 15785
mp 200 15786 3125
mp 204 15783 15787
imp 3893 121
spec 110 5 3125
spec 15789 1 15790
subst 3908 1 5 3125 4028
mp 104 15791 15792
mp 108 3125 15793
intro 15794
mp 15781 15788 15795
intro 15796
gen 15797
gen 15798
mp 631 15780 15799
intro 15800
+ 5 258
= 15802 127
spec 4369 258 3125
* 5 499
+ 17 15805
= 15806 1
= 25 42
spec 15 5 3125
spec 15808 258 15809
subst 15807 259 127 15263 15810
mp 15803 15804 15811
intro 15812
mp 4371 3125 15813
intro 15814
gen 15815
mp 262 15258 15816
intro 15817
dne 15818
intro 15819
gen 15820
gen 15821
gen 15822
gen 15823
mp 628 15801 15824
intro 15825
* 6 435
s 15827
* 15828 1
* 14538 17
s 15830
= 15829 15831
imp 15832 89
all 15833
imp 15834 89
imp 6094 15835
all 15836
imp 15837 89
all 15838
imp 204 439
imp 315 15840
all 15841
* 6 583
s 15843
* 15844 1
* 13200 17
s 15846
= 15845 15847
imp 15848 89
all 15849
imp 15850 89
imp 494 15851
all 15852
imp 15853 89
all 15854
imp 15855 89
imp 15842 15856
imp 430 15857
spec 513 17 3125
spec 15858 5 15859
mp 564 15860 3125
mp 571 15861 3125
+ 14543 112
= 5 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15121 15868
imp 15869 89
imp 770 14207
imp 754 15871
all 15872
all 15873
imp 15874 89
imp 15870 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
s 15260
* 498 435
+ 15882 17
* 15881 15883
+ 435 15884
= 15885 533
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 531 15890
imp 15891 89
* 14573 112
s 15893
* 14572 590
+ 15895 127
* 15894 15896
+ 590 15897
= 15898 592
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 589 15903
imp 15904 89
imp 599 15905
imp 582 15906
all 15907
all 15908
imp 15909 89
imp 15892 15910
imp 15911 89
s 388
* 252 127
+ 15914 5
* 15913 15915
+ 127 15916
spec 15878 15917 3125
= 25 498
imp 15919 89
all 15920
imp 15921 89
imp 121 13423
spec 175 5 3125
spec 15923 252 15924
= 128 498
imp 15926 89
all 15927
imp 15928 89
imp 14007 121
imp 4674 15930
= 128 17
imp 15932 89
all 15933
imp 15934 89
imp 108 706
imp 15935 15936
all 15937
spec 125 5 3125
spec 15938 112 15939
spec 15931 252 15940
mp 4338 15941 3125
+ 13101 1
= 15943 498
imp 15944 89
all 15945
imp 15946 89
= 128 13101
imp 15948 89
all 15949
imp 15950 89
* 51 435
= 2139 15952
imp 15953 89
all 15954
imp 15955 89
+ 15952 1
= 15957 5
imp 15958 89
all 15959
imp 15960 89
imp 15961 14007
imp 15956 15962
= 1104 17
imp 15964 89
all 15965
imp 15966 89
imp 108 14014
imp 15967 15968
all 15969
spec 125 112 3125
spec 15970 8762 15971
spec 15963 252 15972
= 112 8762
imp 6643 14007
spec 110 112 3125
spec 15975 8762 15976
= 1 13101
spec 56 112 3125
refl 8762
law 15980
subst 15978 8762 112 15979 15981
mp 15974 15977 15982
mp 15951 15973 15983
= 15957 639
imp 15985 89
all 15986
imp 15987 89
imp 14007 15988
imp 7463 15989
= 302 634
imp 15991 89
all 15992
imp 15993 89
+ 8759 1
= 15995 1376
imp 15996 89
all 15997
imp 15998 89
imp 108 15999
imp 15994 16000
all 16001
= 15995 148
imp 16003 89
all 16004
imp 16005 89
imp 108 16006
imp 564 16007
all 16008
all 16009
spec 157 51 3125
spec 16010 168 16011
spec 16002 112 16012
spec 15990 112 16013
mp 7459 16014 7472
spec 92 112 3125
mp 5927 16015 16016
mp 15947 15984 16017
mp 15929 15942 16018
mp 15922 15925 16019
mp 531 3125 16020
* 1 15915
+ 16022 127
* 16023 253
+ 16024 5
= 15917 16025
spec 15887 16023 3125
s 541
* 16028 15883
+ 435 16029
* 1 15883
+ 16031 435
* 16032 499
+ 16033 17
= 16030 16034
s 15122
* 14537 583
+ 16037 5
* 16036 16038
+ 583 16039
* 1 16038
+ 16041 583
* 16042 14538
+ 16043 5
= 16040 16044
all 16045
s 15145
* 14572 17
+ 16048 5
* 16047 16049
+ 17 16050
* 1 16049
+ 16052 17
* 16053 14573
+ 16054 5
= 16051 16055
all 16056
all 16057
spec 526 252 3125
spec 16058 127 16059
spec 16046 5 16060
spec 16035 1 16061
mp 16026 16027 16062
intro 16063
mp 15889 16021 16064
intro 16065
mp 15892 3125 16066
= 15200 15897
imp 16068 89
all 16069
imp 16070 89
* 13749 1
= 16072 5
imp 16073 89
all 16074
imp 16075 89
+ 761 5
= 16077 13786
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 13785 16082
imp 16083 89
imp 16076 16084
imp 13793 16085
+ 16037 112
* 15831 16087
= 169 13795
imp 16089 89
all 16090
imp 16091 89
+ 13800 17
= 794 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16092 16098
imp 16099 89
* 13795 1
= 16101 5
imp 16102 89
all 16103
imp 16104 89
+ 794 5
= 16106 16093
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16092 16111
imp 16112 89
imp 16105 16113
imp 16100 16114
all 16115
= 169 14322
imp 16117 89
all 16118
imp 16119 89
+ 14327 17
= 894 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
* 14322 1
= 16129 5
imp 16130 89
all 16131
imp 16132 89
+ 894 5
= 16134 16121
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 16120 16139
imp 16140 89
imp 16133 16141
imp 16128 16142
all 16143
all 16144
= 1035 533
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 531 16150
imp 16151 89
+ 1035 5
= 16153 533
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 531 16158
imp 16159 89
imp 545 16160
imp 16152 16161
all 16162
all 16163
all 16164
spec 559 583 3125
spec 16165 435 16166
spec 16145 5 16167
spec 16116 1 16168
spec 16086 16088 16169
mp 599 16170 3125
= 15200 15894
imp 16172 89
all 16173
imp 16174 89
* 844 590
s 16176
* 16177 127
s 16178
= 16072 16179
imp 16180 89
all 16181
imp 16182 89
* 16179 5
= 16072 16184
imp 16185 89
all 16186
imp 16187 89
imp 16183 16188
= 16101 17
imp 16190 89
all 16191
imp 16192 89
= 16101 69
imp 16194 89
all 16195
imp 16196 89
imp 16193 16197
all 16198
spec 335 15828 3125
spec 16199 15831 16200
spec 16189 16087 16201
= 7 583
imp 16203 89
all 16204
imp 16205 89
* 6 590
s 16207
* 16208 1
= 16209 16179
imp 16210 89
all 16211
imp 16212 89
imp 16206 16213
spec 16214 5 3125
mp 582 16215 3125
mp 16175 16202 16216
mp 16071 16171 16217
intro 16218
intro 16219
gen 16220
gen 16221
mp 15909 16067 16222
intro 16223
mp 15912 15918 16224
intro 16225
mp 15880 3125 16226
intro 16227
gen 16228
mp 15839 15862 16229
intro 16230
dne 16231
intro 16232
intro 16233
intro 16234
gen 16235
gen 16236
gen 16237
gen 16238
mp 623 15826 16239
intro 16240
mp 531 3125 3125
intro 16242
intro 16243
mp 539 3125 16244
intro 16245
dne 16246
mp 531 3125 16247
mp 537 3125 3125
intro 16249
intro 16250
mp 539 3125 16251
intro 16252
dne 16253
+ 583 17
= 16255 15863
imp 16256 89
all 16257
imp 16258 89
= 15122 17
imp 16260 89
all 16261
+ 14578 127
= 1467 16263
imp 16264 89
all 16265
imp 16266 89
* 8 14538
+ 16268 112
= 16255 16269
spec 16265 8 3125
* 18 14573
+ 16272 127
= 14260 16273
* 5 14538
+ 16275 112
subst 11150 583 16276 3125 11259
* 17 14573
+ 16278 127
+ 16279 1
= 16280 16273
* 14573 5
= 1 16282
refl 15122
law 16284
subst 16283 15122 17 3125 16285
subst 5277 17 15122 16286 5279
+ 16279 16282
= 16288 1
* 1 9329
+ 3738 112
+ 9330 16291
+ 5 16292
+ 3750 16293
+ 16290 16294
+ 1 16295
= 1 16273
= 16273 1
+ 9330 3738
+ 5 16299
+ 3750 16300
+ 16290 16301
+ 1 16302
+ 16303 112
+ 9350 6664
+ 17 16305
+ 7289 16306
+ 10541 16307
+ 5 16308
+ 16309 127
= 16310 1
+ 16302 112
+ 1 16312
+ 16308 127
+ 5 16314
= 16315 8
= 16314 1
+ 16301 112
+ 16290 16318
+ 16307 127
+ 10541 16320
+ 10541 1
= 16321 16322
= 16320 1
+ 16300 112
+ 3750 16325
+ 16306 127
+ 7289 16327
+ 7289 1
= 16328 16329
= 16327 1
+ 16299 112
+ 5 16332
+ 16305 127
+ 17 16334
= 16335 25
+ 16305 1
+ 6664 1
+ 9350 16338
= 16337 16339
+ 9487 5
+ 16341 1
+ 9487 8
= 16342 16343
all 16344
spec 23 9330 3125
spec 16345 3738 16346
spec 16340 112 16347
refl 16333
law 16349
subst 16336 16332 16292 16348 16350
+ 16306 1
+ 17 16337
= 16352 16353
+ 112 8
= 159 16355
all 16356
spec 23 5 3125
spec 16357 16299 16358
spec 16354 112 16359
subst 16331 16333 16293 16351 16360
refl 16326
law 16362
subst 16330 16325 16293 16361 16363
+ 16307 1
+ 7289 16352
= 16365 16366
+ 7291 5
+ 16368 1
+ 7291 8
= 16369 16370
all 16371
spec 23 3750 3125
spec 16372 16300 16373
spec 16367 112 16374
subst 16324 16326 16294 16364 16375
refl 16319
law 16377
subst 16323 16318 16294 16376 16378
+ 16308 1
+ 10541 16365
= 16380 16381
+ 10548 5
+ 16383 1
+ 10548 8
= 16384 16385
all 16386
spec 23 16290 3125
spec 16387 16301 16388
spec 16382 112 16389
subst 16317 16319 16295 16379 16390
refl 16313
law 16392
subst 16316 16312 16295 16391 16393
+ 16309 1
+ 5 16380
= 16395 16396
spec 23 1 3125
spec 22 16302 16398
spec 16397 112 16399
subst 16311 16313 16296 16394 16400
= 16273 11394
= 16272 1
+ 9329 435
+ 51 16404
* 13 16405
+ 5 17
+ 9323 583
+ 51 16408
* 16407 16409
= 16410 1
+ 16290 3750
+ 1 16412
+ 16413 16300
+ 10541 7289
+ 5 16415
+ 16416 16306
= 16417 1
+ 16412 16300
+ 1 16419
+ 16415 16306
+ 5 16421
= 16422 8
+ 16415 1
+ 10541 16329
= 16424 16425
spec 16387 3750 16388
spec 16426 16300 16427
refl 16420
law 16429
subst 16423 16419 16302 16428 16430
+ 16416 1
+ 5 16424
= 16432 16433
spec 22 16412 16398
spec 16434 16300 16435
subst 16418 16420 16303 16431 16436
* 1 16405
* 5 16405
+ 16438 16439
* 5 16409
* 17 16409
+ 16441 16442
= 16443 1
+ 16413 16439
+ 16416 16442
= 16446 16432
= 16442 1
* 5 16404
+ 6535 16449
* 17 51
* 17 16408
+ 16451 16452
= 16453 1
+ 5 16449
+ 17 16452
= 16456 25
+ 9323 1
* 17 16458
+ 9350 70
= 16459 16460
spec 10489 9329 10490
spec 16461 435 16462
refl 16455
law 16464
subst 16457 16449 16299 16463 16465
+ 1 16452
= 16453 16467
spec 53 5 3125
refl 16450
law 16470
subst 16468 6535 5 16469 16471
subst 16454 16455 16300 16466 16472
* 17 302
+ 16451 70
= 16474 16475
spec 10489 51 10490
spec 16476 16404 16477
subst 16448 16450 16300 16473 16478
refl 16445
law 16480
subst 16447 16439 16300 16479 16481
+ 1 16442
= 16443 16483
= 16441 1
* 1 16404
+ 52 16486
* 5 16408
+ 6535 16488
= 16489 1
+ 1 16486
+ 5 16488
= 16492 8
* 5 16458
+ 10541 59
= 16494 16495
spec 74 1 3125
spec 73 9329 16497
spec 16496 435 16498
refl 16491
law 16500
subst 16493 16486 16412 16499 16501
+ 1 16488
= 16489 16503
refl 16487
law 16505
subst 16504 52 1 6538 16506
subst 16490 16491 16413 16502 16507
* 5 302
+ 6535 59
= 16509 16510
spec 73 51 16497
spec 16511 16404 16512
subst 16485 16487 16413 16508 16513
refl 16440
law 16515
subst 16484 16438 16413 16514 16516
subst 16444 16445 16414 16482 16517
* 16407 1
+ 59 70
= 16519 16520
spec 80 1 3125
spec 79 5 16522
spec 16521 16405 16523
subst 16411 16440 16414 16518 16524
subst 16411 16414 16303 16437 16525
* 13 14538
* 16407 14573
= 16528 16519
= 14573 1
+ 16404 51
+ 16408 51
= 16532 1
+ 9329 8556
+ 9323 302
+ 51 16458
= 16535 16536
+ 9352 8
+ 9352 1
+ 5 16539
= 16538 16540
all 16541
spec 34 9329 3125
spec 16542 51 16543
spec 16537 435 16544
+ 9329 8585
+ 9323 8451
= 16547 16458
refl 16546
law 16549
subst 16548 8585 8556 8588 16550
+ 16408 1
+ 9323 1104
= 16552 16553
+ 9352 5
+ 16555 1
= 16556 16538
all 16557
spec 23 9329 3125
spec 16558 435 16559
spec 16554 51 16560
subst 16533 16546 16534 16551 16561
subst 16533 16534 16405 16545 16562
s 16404
= 1 16532
+ 16404 0
s 16566
+ 16408 0
s 16568
= 16569 193
add0 16404
law 16571
refl 16567
law 16573
subst 16570 16566 16404 16572 16574
addS 16404 0
law 16576
subst 16533 16567 16564 16575 16577
refl 16531
law 16579
subst 16565 16531 16564 16578 16580
= 14573 193
= 14572 1
+ 51 127
* 16584 435
* 8556 583
= 16586 1
+ 435 9329
spec 8586 9329 8587
+ 15952 9329
* 51 583
+ 16591 9323
+ 1 9323
= 16592 16593
spec 56 435 3125
refl 16590
law 16596
subst 16594 15952 435 16595 16597
= 10496 10498
spec 8823 127 8824
spec 16599 435 16600
subst 16587 16590 16588 16598 16601
subst 16587 16588 16404 16589 16602
= 14572 6656
= 634 1
+ 127 51
spec 10950 51 10951
= 1 8585
= 8585 1
s 6362
= 8592 193
add0 127
law 16612
refl 16610
law 16614
subst 16611 6362 127 16613 16615
addS 127 0
law 16617
subst 16609 16610 632 16616 16618
refl 16606
law 16620
subst 16608 16606 632 16619 16621
subst 16605 16606 16584 16607 16622
refl 14537
law 16624
subst 16604 632 16584 16623 16625
subst 16583 16585 16404 16603 16626
refl 14538
law 16628
subst 16582 14537 16404 16627 16629
subst 16530 16564 16531 16581 16630
subst 16530 16531 16405 16563 16631
refl 16527
law 16633
subst 16529 14538 16405 16632 16634
= 16272 14578
spec 15808 1 15809
refl 16268
law 16638
subst 16636 8 13 16637 16639
subst 16403 16527 16406 16635 16640
subst 16403 16406 16303 16526 16641
refl 16269
law 16643
subst 16402 16268 16303 16642 16644
subst 16298 16304 16296 16401 16645
subst 16297 16269 16296 16646 16644
+ 16293 16413
+ 6664 127
+ 9350 16649
+ 17 16650
+ 16651 16416
= 16652 1
+ 3750 16292
+ 16290 16654
+ 1 16655
+ 5 16656
+ 7289 16650
+ 10541 16658
+ 5 16659
+ 17 16660
= 16661 1
+ 5 16655
+ 1 16663
+ 17 16659
+ 5 16665
= 16666 8
= 16665 1
+ 5 16654
+ 16290 16669
+ 17 16658
+ 10541 16671
= 16672 16322
+ 17 16329
+ 7289 25
= 16674 16675
+ 5 113
= 16355 16677
all 16678
spec 34 5 3125
spec 16679 3750 16680
spec 16676 16292 16681
refl 16670
law 16683
subst 16673 16669 16294 16682 16684
+ 17 16322
+ 10541 25
= 16686 16687
spec 16679 16290 16680
spec 16688 16654 16689
subst 16668 16670 16295 16685 16690
refl 16664
law 16692
subst 16667 16663 16295 16691 16693
spec 16679 1 16680
spec 32 16655 16695
subst 16662 16664 16296 16694 16696
+ 16292 16413
+ 5 16698
+ 16650 16416
+ 17 16700
= 16701 25
= 16700 1
+ 3750 16291
+ 16290 16704
+ 1 16705
+ 9330 16706
+ 7289 16649
+ 10541 16708
+ 5 16709
+ 9350 16710
= 16711 1
+ 9330 16705
+ 1 16713
+ 9350 16709
+ 5 16715
= 16716 8
= 16715 1
+ 9330 16704
+ 16290 16719
+ 9350 16708
+ 10541 16721
= 16722 16322
+ 9350 16329
+ 9350 1
+ 7289 16725
= 16724 16726
+ 9487 1
+ 5 16728
= 16343 16729
all 16730
spec 34 9330 3125
spec 16731 3750 16732
spec 16727 16291 16733
refl 16720
law 16735
subst 16723 16719 16654 16734 16736
+ 9350 16322
+ 10541 16725
= 16738 16739
spec 16731 16290 16732
spec 16740 16704 16741
subst 16718 16720 16655 16737 16742
refl 16714
law 16744
subst 16717 16713 16655 16743 16745
+ 9350 8
+ 5 16725
= 16747 16748
spec 16731 1 16732
spec 16749 16705 16750
subst 16712 16714 16656 16746 16751
+ 16291 16413
+ 9330 16753
+ 16649 16416
+ 9350 16755
= 16756 16725
= 16755 1
+ 3750 112
+ 16290 16759
+ 1 16760
+ 3738 16761
+ 7289 127
+ 10541 16763
+ 5 16764
+ 6664 16765
= 16766 1
+ 3738 16760
+ 1 16768
+ 6664 16764
+ 5 16770
= 16771 8
= 16770 1
+ 3738 16759
+ 16290 16774
+ 6664 16763
+ 10541 16776
= 16777 16322
+ 6664 16329
+ 7289 16338
= 16779 16780
+ 8852 8
+ 5 8868
= 16782 16783
all 16784
spec 34 3738 3125
spec 16785 3750 16786
spec 16781 112 16787
refl 16775
law 16789
subst 16778 16774 16704 16788 16790
+ 6664 16322
+ 10541 16338
= 16792 16793
spec 16785 16290 16786
spec 16794 16759 16795
subst 16773 16775 16705 16791 16796
refl 16769
law 16798
subst 16772 16768 16705 16797 16799
+ 6664 8
+ 5 16338
= 16801 16802
spec 16785 1 16786
spec 16803 16760 16804
subst 16767 16769 16706 16800 16805
+ 112 16413
+ 3738 16807
+ 127 16416
+ 6664 16809
= 16810 16338
= 16809 1
+ 112 16412
+ 1 16813
+ 127 16415
+ 5 16815
= 16816 8
= 16815 1
+ 112 3750
+ 16290 16819
+ 127 7289
+ 10541 16821
= 16822 16322
= 128 11394
spec 15 112 3125
spec 16824 3750 16825
refl 16820
law 16827
subst 16823 16819 16759 16826 16828
+ 127 16322
+ 10541 128
= 16830 16831
+ 435 8
+ 5 2139
= 16833 16834
all 16835
spec 34 112 3125
spec 16836 16290 16837
spec 16832 3750 16838
subst 16818 16820 16760 16829 16839
refl 16814
law 16841
subst 16817 16813 16760 16840 16842
+ 5 128
= 8896 16844
spec 16836 1 16837
spec 16845 16412 16846
subst 16812 16814 16761 16843 16847
refl 16808
law 16849
subst 16811 16807 16761 16848 16850
+ 16649 1
+ 6664 128
= 16852 16853
+ 8852 5
+ 16855 1
= 16856 16782
all 16857
spec 23 3738 3125
spec 16858 112 16859
spec 16854 16413 16860
subst 16758 16808 16762 16851 16861
subst 16758 16762 16706 16806 16862
refl 16754
law 16864
subst 16757 16753 16706 16863 16865
+ 16650 1
+ 9350 16852
= 16867 16868
spec 16345 16291 16346
spec 16869 16413 16870
subst 16703 16754 16707 16866 16871
subst 16703 16707 16656 16752 16872
refl 16699
law 16874
subst 16702 16698 16656 16873 16875
+ 16651 1
+ 17 16867
= 16877 16878
spec 16357 16292 16358
spec 16879 16413 16880
subst 16653 16699 16657 16876 16881
subst 16653 16657 16296 16697 16882
+ 16293 15122
+ 16651 16282
= 16885 16877
= 16282 1
* 16405 1
* 16409 5
= 16889 1
* 16404 1
+ 55 16891
* 16408 5
+ 233 16893
= 16894 1
+ 1 16891
+ 5 16893
= 16897 8
= 16893 1
* 9329 1
+ 16900 3557
* 9323 5
+ 16902 3818
= 16903 1
+ 16290 3557
+ 10541 3818
= 16906 16322
refl 16905
law 16908
subst 16907 3557 3750 9864 16909
= 16903 10505
= 16902 1
* 127 3750
* 435 7289
= 16914 1
* 3736 435
spec 3805 435 3806
* 3770 435
* 3772 583
= 16919 6656
refl 16918
law 16921
subst 16920 3770 3736 3777 16922
= 1 16919
spec 3817 435 3824
subst 16924 16918 16913 16925 16922
subst 16915 16918 16916 16923 16926
subst 16915 16916 16290 16917 16927
* 127 3557
* 435 3818
= 16930 3557
refl 16929
law 16932
subst 16931 3557 3750 9864 16933
spec 10715 1 10716
subst 16912 16929 16913 16934 16935
subst 16912 16913 16290 16928 16936
refl 16901
law 16938
subst 16911 16900 16290 16937 16939
subst 16904 16905 16412 16910 16940
* 16408 1
+ 10713 6636
= 16942 16943
* 16555 1
+ 10739 59
= 16945 16946
all 16947
spec 80 9329 3125
spec 16948 435 16949
spec 16944 1 16950
subst 16899 16901 16412 16941 16951
refl 16896
law 16953
subst 16898 16891 16412 16952 16954
+ 1 16893
= 16894 16956
refl 16892
law 16958
subst 16957 55 1 10507 16959
subst 16895 16896 16413 16955 16960
* 16409 1
+ 55 16942
= 16962 16963
spec 8823 16404 8824
spec 16964 1 16965
subst 16890 16892 16413 16961 16966
= 16282 64
subst 16968 14538 16405 16632 16285
subst 16887 16888 16413 16967 16969
refl 16884
law 16971
subst 16886 15122 16413 16970 16972
+ 1 16282
= 16288 16974
= 16279 1
= 16279 11394
= 16278 1
= 16278 70
refl 16275
law 16980
subst 16979 14538 16405 16632 16981
subst 16978 16439 16300 16479 16982
refl 16276
law 16984
subst 16977 16275 16300 16983 16985
subst 16976 16325 16293 16361 16986
+ 16276 15122
refl 16988
law 16989
subst 16975 16276 16293 16987 16990
subst 16289 16884 16648 16973 16991
subst 16289 16648 16296 16883 16992
subst 16289 16296 16269 16647 16993
subst 16281 15122 17 16287 16994
subst 16274 16276 583 16277 16995
mp 16270 16271 16996
intro 16997
mp 16267 3125 16998
intro 16999
gen 17000
mp 16262 3125 17001
intro 17002
dne 17003
mp 16259 3125 17004
intro 17005
gen 17006
mp 536 16254 17007
intro 17008
dne 17009
mp 550 16248 17010
intro 17011
intro 17012
intro 17013
gen 17014
gen 17015
gen 17016
gen 17017
gen 17018
mp 560 16241 17019
intro 17020
+ 3191 17
* 737 17022
+ 112 17023
= 17024 1
* 1 6650
* 112 112
* 17 17027
* 1 17028
+ 17 6650
+ 5 17030
+ 17029 17031
+ 17026 17032
+ 9319 17033
+ 64 17034
* 5 17022
+ 17036 112
* 17037 632
+ 17038 17
= 1 17039
= 17039 1
+ 17029 17030
+ 17026 17042
+ 9319 17043
+ 64 17044
+ 17045 5
* 112 127
* 5 17047
* 127 127
* 112 17049
* 5 17050
+ 112 17047
+ 17051 17052
+ 17048 17053
+ 9363 17054
+ 3742 17055
+ 17056 17
= 17057 1
+ 17044 5
+ 64 17059
+ 17055 17
+ 3742 17061
= 17062 10067
= 17061 1
+ 17043 5
+ 9319 17065
+ 17054 17
+ 9363 17067
= 17068 9392
= 17067 1
+ 17042 5
+ 17026 17071
+ 17053 17
+ 17048 17073
+ 17048 1
= 17074 17075
= 17073 1
+ 17030 5
+ 17029 17078
+ 17052 17
+ 17051 17080
+ 17051 1
= 17081 17082
= 17080 1
+ 5 6650
+ 17 17085
+ 112 25
+ 17 113
= 17087 17088
all 16845
spec 34 17 3125
spec 17090 5 17091
spec 17089 6650 17092
+ 17 10045
+ 17047 17
+ 112 17095
= 17096 113
+ 17047 1
+ 1 17047
= 17098 17099
spec 15 6650 3125
spec 17100 5 17101
refl 17094
law 17103
subst 17097 10045 17085 17102 17104
+ 17052 1
+ 112 17098
= 17106 17107
spec 8898 6650 8899
spec 17108 5 17109
subst 17084 17094 17086 17105 17110
subst 17084 17086 17031 17093 17111
refl 17079
law 17113
subst 17083 17078 17031 17112 17114
+ 17053 1
+ 17051 17106
= 17116 17117
* 435 435
* 127 17119
* 17 17120
+ 17121 5
+ 17122 1
+ 17121 8
= 17123 17124
all 17125
spec 23 17029 3125
spec 17126 17030 17127
spec 17118 5 17128
subst 17077 17079 17032 17115 17129
refl 17072
law 17131
subst 17076 17071 17032 17130 17132
+ 17054 1
+ 17048 17116
= 17134 17135
* 17 9329
+ 17137 5
+ 17138 1
+ 17137 8
= 17139 17140
all 17141
spec 23 17026 3125
spec 17142 17042 17143
spec 17136 5 17144
subst 17070 17072 17033 17133 17145
refl 17066
law 17147
subst 17069 17065 17033 17146 17148
+ 17055 1
+ 9363 17134
= 17150 17151
spec 9768 17043 9769
spec 17152 5 17153
subst 17064 17066 17034 17149 17154
refl 17060
law 17156
subst 17063 17059 17034 17155 17157
+ 17056 1
+ 3742 17150
= 17159 17160
spec 10970 17044 10971
spec 17161 5 17162
subst 17058 17060 17035 17158 17163
= 17039 42
= 17038 1
+ 17026 17
+ 64 17167
+ 51 112
* 17168 17169
+ 17048 112
+ 3742 17171
* 17172 16584
= 17173 1
+ 64 9319
+ 17175 17043
+ 3742 9363
+ 17177 1
+ 3742 9392
= 17178 17179
spec 10970 9319 10971
spec 17180 17043 17181
* 64 17169
* 17167 17169
+ 17183 17184
* 3742 16584
* 17171 16584
+ 17186 17187
= 17188 1
+ 17175 17184
+ 17177 17187
= 17191 17178
= 17187 1
+ 17026 17029
+ 17194 17030
+ 17048 17051
+ 17196 1
+ 17048 17082
= 17197 17198
spec 17142 17029 17143
spec 17199 17030 17200
* 17026 17169
* 17 17169
+ 17202 17203
* 17048 16584
* 112 16584
+ 17205 17206
= 17207 1
+ 17194 17203
+ 17196 17206
= 17210 17197
= 17206 1
+ 16451 6650
* 112 51
+ 17214 17047
= 17215 17099
spec 53 17 3125
refl 17213
law 17218
subst 17216 16451 17 17217 17219
* 112 302
+ 17214 324
= 17221 17222
* 127 8
+ 2689 3770
= 17224 17225
all 17226
spec 74 17 3125
spec 17227 51 17228
spec 17223 112 17229
subst 17212 17213 17030 17220 17230
refl 17209
law 17232
subst 17211 17203 17030 17231 17233
+ 1 17206
= 17207 17235
= 17205 1
* 17026 51
* 17026 112
+ 17238 17239
* 17048 51
* 17048 127
+ 17241 17242
= 17243 1
+ 17026 17239
+ 17048 17242
= 17246 17075
= 17242 1
* 6650 112
* 1 17249
* 17047 127
* 5 17251
= 17252 59
* 17047 1
* 112 3770
= 17254 17255
* 2689 1
= 17257 3831
all 17258
spec 86 17 3125
spec 17259 112 17260
spec 17256 112 17261
refl 17250
law 17263
subst 17253 17249 17028 17262 17264
* 17048 1
* 5 17254
= 17266 17267
spec 85 6650 3746
spec 17268 112 17269
subst 17248 17250 17029 17265 17270
refl 17245
law 17272
subst 17247 17239 17029 17271 17273
+ 1 17242
= 17243 17275
spec 53 17026 3125
refl 17240
law 17278
subst 17276 17238 17026 17277 17279
subst 17244 17245 17194 17274 17280
* 17048 302
+ 17241 17266
= 17282 17283
* 17137 8
* 17137 5
* 17137 1
+ 17286 17287
= 17285 17288
all 17289
spec 74 17026 3125
spec 17290 51 17291
spec 17284 112 17292
subst 17237 17240 17194 17281 17293
refl 17204
law 17295
subst 17236 17202 17194 17294 17296
subst 17208 17209 17195 17234 17297
* 17171 1
+ 17266 324
= 17299 17300
* 17138 1
+ 17287 59
= 17302 17303
all 17304
spec 80 17026 3125
spec 17305 17 17306
spec 17301 17169 17307
subst 17193 17204 17195 17298 17308
subst 17193 17195 17043 17201 17309
refl 17190
law 17311
subst 17192 17184 17043 17310 17312
+ 1 17187
= 17188 17314
= 17186 1
* 64 51
+ 17317 9996
* 3742 51
+ 17319 9999
= 17320 1
+ 64 9996
+ 3742 9999
= 17323 10067
refl 17322
law 17325
subst 17324 9996 9319 10037 17326
+ 1 9999
= 17320 17328
spec 53 64 3125
refl 17318
law 17331
subst 17329 17317 64 17330 17332
subst 17321 17322 17175 17327 17333
* 3742 302
+ 17319 3743
= 17335 17336
spec 10930 51 10931
spec 17337 112 17338
subst 17316 17318 17175 17334 17339
refl 17185
law 17341
subst 17315 17183 17175 17340 17342
subst 17189 17190 17176 17313 17343
* 17172 1
+ 3743 17299
= 17345 17346
spec 10049 17167 10050
spec 17347 17169 17348
subst 17174 17185 17176 17344 17349
subst 17174 17176 17045 17182 17350
* 17168 369
* 17172 632
= 17353 17345
= 632 1
+ 112 51
spec 16824 51 16825
= 1 16606
= 16606 1
s 6329
= 16610 193
add0 112
law 17362
refl 17360
law 17364
subst 17361 6329 112 17363 17365
addS 112 0
law 17367
subst 17359 17360 369 17366 17368
refl 17356
law 17370
subst 17358 17356 369 17369 17371
subst 17355 17356 17169 17357 17372
refl 17352
law 17374
subst 17354 369 17169 17373 17375
* 1 632
= 17038 17377
= 17037 1
+ 64 17026
+ 17380 17
+ 3742 17048
+ 17382 1
+ 3742 17075
= 17383 17384
spec 10970 17026 10971
spec 17385 17 17386
= 17037 14260
= 17036 1
* 1 17085
* 5 25
+ 3742 59
= 17391 17392
spec 73 5 16497
spec 17393 6650 17394
= 17036 59
= 17022 1
= 17022 42
= 3770 3736
spec 66 112 3125
spec 17399 17 17400
refl 516
law 17402
subst 17398 419 6650 17401 17403
subst 17397 10045 17085 17102 17404
refl 519
law 17406
subst 17396 516 17085 17405 17407
subst 17389 17390 17380 17395 17408
refl 520
law 17410
subst 17388 519 17380 17409 17411
subst 17379 17381 17168 17387 17412
refl 521
law 17414
subst 17378 520 17168 17413 17415
subst 17166 17352 17170 17376 17416
subst 17166 17170 17045 17351 17417
refl 522
law 17419
subst 17165 521 17045 17418 17420
subst 17041 17046 17035 17164 17421
subst 17040 522 17035 17422 17420
+ 17029 17085
+ 17026 17424
+ 9319 17425
+ 64 17426
+ 17 17427
+ 17 17047
+ 17051 17429
+ 17048 17430
+ 9363 17431
+ 3742 17432
+ 112 17433
= 17434 1
+ 17 17426
+ 64 17436
+ 112 17432
+ 3742 17438
= 17439 10067
= 17438 1
+ 17 17425
+ 9319 17442
+ 112 17431
+ 9363 17444
= 17445 9392
= 17444 1
+ 17 17424
+ 17026 17448
+ 112 17430
+ 17048 17450
= 17451 17075
= 17450 1
+ 17029 17086
+ 112 17429
+ 17051 17455
= 17456 17082
refl 17454
law 17458
subst 17457 17086 17031 17093 17459
+ 112 17082
+ 17051 113
= 17461 17462
spec 17090 17029 17091
spec 17463 17085 17464
subst 17453 17454 17032 17460 17465
refl 17449
law 17467
subst 17452 17448 17032 17466 17468
+ 112 17075
+ 17048 113
= 17470 17471
spec 17090 17026 17091
spec 17472 17424 17473
subst 17447 17449 17033 17469 17474
refl 17443
law 17476
subst 17446 17442 17033 17475 17477
+ 112 9392
+ 9363 113
= 17479 17480
spec 17090 9319 17091
spec 17481 17425 17482
subst 17441 17443 17034 17478 17483
refl 17437
law 17485
subst 17440 17436 17034 17484 17486
+ 112 10067
+ 3742 113
= 17488 17489
spec 17090 64 17091
spec 17490 17426 17491
subst 17435 17437 17035 17487 17492
= 17024 113
= 17023 1
+ 1 6672
+ 51 17496
* 17497 17085
+ 5 3195
+ 51 17499
* 17500 17429
= 17501 1
+ 9319 17194
+ 64 17503
+ 17085 17504
+ 9363 17196
+ 3742 17506
+ 17429 17507
= 17508 1
+ 17029 6650
+ 17026 17510
+ 9319 17511
+ 64 17512
+ 5 17513
+ 17051 17047
+ 17048 17515
+ 9363 17516
+ 3742 17517
+ 17 17518
= 17519 1
+ 5 17512
+ 64 17521
+ 17 17517
+ 3742 17523
= 17524 10067
= 17523 1
+ 5 17511
+ 9319 17527
+ 17 17516
+ 9363 17529
= 17530 9392
= 17529 1
+ 5 17510
+ 17026 17533
+ 17 17515
+ 17048 17535
= 17536 17075
+ 17 17082
+ 17051 25
= 17538 17539
spec 16679 17029 16680
spec 17540 6650 17541
refl 17534
law 17543
subst 17537 17533 17424 17542 17544
+ 17 17075
+ 17048 25
= 17546 17547
spec 16679 17026 16680
spec 17548 17510 17549
subst 17532 17534 17425 17545 17550
refl 17528
law 17552
subst 17531 17527 17425 17551 17553
+ 17 9392
+ 9363 25
= 17555 17556
spec 16679 9319 16680
spec 17557 17511 17558
subst 17526 17528 17426 17554 17559
refl 17522
law 17561
subst 17525 17521 17426 17560 17562
+ 17 10067
+ 3742 25
= 17564 17565
spec 16679 64 16680
spec 17566 17512 17567
subst 17520 17522 17427 17563 17568
+ 6650 17504
+ 5 17570
+ 17047 17507
+ 17 17572
= 17573 25
= 17572 1
+ 6650 17503
+ 64 17576
+ 17047 17506
+ 3742 17578
= 17579 10067
= 17578 1
+ 6650 17194
+ 9319 17582
+ 17047 17196
+ 9363 17584
= 17585 9392
= 17584 1
+ 6650 17029
+ 17026 17588
+ 17047 17051
+ 17048 17590
= 17591 17075
spec 17100 17029 17101
refl 17589
law 17594
subst 17592 17588 17510 17593 17595
+ 17047 17075
+ 17048 17098
= 17597 17598
+ 9329 8
+ 9329 1
+ 5 17601
= 17600 17602
all 17603
spec 34 6650 3125
spec 17604 17026 17605
spec 17599 17029 17606
subst 17587 17589 17511 17596 17607
refl 17583
law 17609
subst 17586 17582 17511 17608 17610
+ 17047 9392
+ 9363 17098
= 17612 17613
spec 17604 9319 17605
spec 17614 17194 17615
subst 17581 17583 17512 17611 17616
refl 17577
law 17618
subst 17580 17576 17512 17617 17619
+ 17047 10067
+ 3742 17098
= 17621 17622
spec 17604 64 17605
spec 17623 17503 17624
subst 17575 17577 17513 17620 17625
refl 17571
law 17627
subst 17574 17570 17513 17626 17628
+ 17429 1
+ 17 17098
= 17630 17631
spec 16357 6650 16358
spec 17632 17504 17633
subst 17509 17571 17514 17629 17634
subst 17509 17514 17427 17569 17635
* 51 17085
* 17496 17085
+ 17637 17638
* 51 17429
* 17499 17429
+ 17640 17641
= 17642 1
+ 17085 17638
+ 17429 17641
= 17645 17630
= 17641 1
+ 9319 17029
+ 17380 17648
+ 9363 17051
+ 17382 17650
= 17651 1
+ 17026 17648
+ 64 17653
+ 17048 17650
+ 3742 17655
= 17656 10067
+ 17048 9392
+ 9363 17075
= 17658 17659
+ 17137 1
+ 5 17661
= 17140 17662
all 17663
spec 34 17026 3125
spec 17664 9319 17665
spec 17660 17029 17666
refl 17654
law 17668
subst 17657 17653 17503 17667 17669
spec 17385 17648 17386
subst 17652 17654 17504 17670 17671
* 6672 17085
+ 17390 17673
* 5 17429
* 3195 17429
+ 17675 17676
= 17677 1
+ 17380 17673
+ 17382 17676
= 17680 17383
= 17676 1
* 6672 5
* 6672 6650
+ 17683 17684
* 3195 17
* 3195 17047
+ 17686 17687
= 17688 1
+ 9319 17684
+ 9363 17687
= 17691 9392
= 17687 1
* 112 6650
* 1 17694
* 127 17047
* 5 17696
= 17697 59
= 17696 1
* 419 112
* 3191 127
= 17701 3736
refl 17700
law 17703
subst 17702 419 6650 17401 17704
= 1 17701
* 3191 1
* 127 324
= 17707 17708
spec 9811 17 9812
spec 17709 112 17710
subst 17706 17700 17694 17711 17704
subst 17699 17700 17249 17705 17712
subst 17699 17249 17028 17262 17713
refl 17695
law 17715
subst 17698 17694 17028 17714 17716
= 3196 3771
spec 85 112 3746
spec 17718 6650 17719
subst 17693 17695 17029 17717 17720
refl 17690
law 17722
subst 17692 17684 17029 17721 17723
+ 1 17687
= 17688 17725
= 17686 1
* 1 148
* 5 146
= 17729 59
spec 17399 5 17400
refl 17728
law 17732
subst 17730 148 9318 17731 17733
spec 17718 5 17719
subst 17727 17728 9319 17734 17735
refl 17685
law 17737
subst 17726 17683 9319 17736 17738
subst 17689 17690 17648 17724 17739
* 3195 25
+ 17686 3196
= 17741 17742
* 3558 8
+ 3559 3781
= 17744 17745
all 17746
spec 74 6672 3125
spec 17747 5 17748
spec 17743 6650 17749
subst 17682 17685 17648 17740 17750
refl 17679
law 17752
subst 17681 17673 17648 17751 17753
+ 1 17676
= 17677 17755
refl 17674
law 17757
subst 17756 17390 17380 17395 17758
subst 17678 17679 17649 17754 17759
* 17499 1
+ 59 3196
= 17761 17762
spec 79 6672 16522
spec 17763 17085 17764
subst 17647 17674 17649 17760 17765
subst 17647 17649 17504 17672 17766
refl 17644
law 17768
subst 17646 17638 17504 17767 17769
+ 1 17641
= 17642 17771
= 17640 1
* 51 6650
+ 233 17774
* 51 17047
+ 8759 17776
= 17777 1
+ 5 17774
+ 17 17776
= 17780 25
spec 56 6650 3125
refl 17779
law 17783
subst 17781 17774 6650 17782 17784
+ 1 17776
= 17777 17786
refl 17775
law 17788
subst 17787 233 5 10131 17789
subst 17778 17779 17085 17785 17790
* 51 25
+ 8759 55
= 17792 17793
spec 9973 5 9974
spec 17794 6650 17795
subst 17773 17775 17085 17791 17796
refl 17639
law 17798
subst 17772 17637 17085 17797 17799
subst 17643 17644 17505 17770 17800
* 17500 1
+ 55 17761
= 17802 17803
spec 8823 17496 8824
spec 17804 17085 17805
subst 17502 17639 17505 17801 17806
subst 17502 17505 17427 17636 17807
* 17497 516
* 17500 17022
= 17810 17802
refl 17809
law 17812
subst 17811 516 17085 17405 17813
* 1 17022
= 17023 17815
= 737 1
+ 17496 51
+ 17499 51
= 17819 1
+ 51 6672
+ 1 17821
+ 5 302
= 17823 8483
spec 34 1 3125
spec 33 51 17825
spec 17824 6672 17826
+ 6672 51
+ 1 17828
+ 3195 51
+ 5 17830
= 17831 8
+ 3195 1
+ 1 3195
= 17833 17834
spec 15 6672 3125
spec 17835 51 17836
refl 17829
law 17838
subst 17832 17828 17821 17837 17839
+ 17499 1
+ 5 17833
= 17841 17842
spec 22 6672 16398
spec 17843 51 17844
subst 17820 17829 17822 17840 17845
subst 17820 17822 17497 17827 17846
s 17496
= 1 17819
+ 17496 0
s 17850
+ 17499 0
s 17852
= 17853 193
add0 17496
law 17855
refl 17851
law 17857
subst 17854 17850 17496 17856 17858
addS 17496 0
law 17860
subst 17820 17851 17848 17859 17861
refl 17818
law 17863
subst 17849 17818 17848 17862 17864
= 737 193
= 639 1
* 17169 1
* 16584 5
= 17869 1
+ 55 324
+ 233 2689
= 17872 1
+ 1 324
+ 5 2689
= 17875 8
spec 17399 1 17400
refl 17874
law 17878
subst 17876 324 6672 17877 17879
+ 1 2689
= 17872 17881
refl 17871
law 17883
subst 17882 55 1 10507 17884
subst 17873 17874 17496 17880 17885
* 16584 1
+ 55 3770
= 17887 17888
spec 8823 112 8824
spec 17889 1 17890
subst 17870 17871 17496 17886 17891
= 639 64
refl 374
law 17894
subst 17893 369 17169 17373 17895
subst 17867 17868 17496 17892 17896
refl 515
law 17898
subst 17866 374 17496 17897 17899
subst 17817 17848 17818 17865 17900
subst 17817 17818 17497 17847 17901
refl 517
law 17903
subst 17816 515 17497 17902 17904
subst 17495 17809 17498 17814 17905
subst 17495 17498 17427 17808 17906
refl 518
law 17908
subst 17494 517 17427 17907 17909
subst 17025 17428 17035 17493 17910
subst 17025 17035 522 17423 17911
gen 17912
gen 17913
gen 17914
gen 17915
mp 527 17021 17916
intro 17917
imp 494 15835
all 17919
imp 17920 89
all 17921
imp 17922 89
imp 204 17923
all 17924
spec 17924 1 3125
spec 92 1 3125
mp 92 17926 17927
intro 17928
imp 373 15835
all 17930
imp 17931 89
all 17932
imp 17933 89
imp 450 17934
imp 17924 17935
all 17936
imp 1230 505
all 17938
imp 17939 89
all 17940
imp 17941 89
imp 97 17942
ind 17924
* 6 112
s 17945
* 17946 1
* 253 0
s 17948
= 17947 17949
imp 17950 89
all 17951
imp 17952 89
imp 1230 17953
all 17954
spec 17940 0 3125
spec 181 1 3125
imp 97 186
imp 251 17958
all 12795
spec 125 193 3125
spec 17960 0 17961
spec 17959 1 17962
mp 1230 17963 3125
mp 97 17964 4246
mp 180 17957 17965
intro 17966
dne 17967
intro 17968
gen 17969
mp 17955 17956 17970
intro 17971
intro 17972
mp 17943 17944 17973
spec 15081 5 15082
mp 102 17975 15084
mp 450 17976 3125
mp 204 3125 17977
* 14573 17
s 17979
= 15845 17980
imp 17981 89
all 17982
imp 17983 89
imp 6135 17984
all 17985
imp 17986 89
all 17987
imp 17988 89
* 455 5
= 17990 16036
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
all 17995
* 585 5
= 17997 16047
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 6094 18004
imp 5927 18005
imp 14571 18006
imp 14564 18007
imp 14145 14621
imp 315 18009
all 18010
* 756 5
s 16072
= 18012 18013
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 450 18020
imp 4371 18021
imp 18011 18022
imp 14617 18023
all 18024
= 302 590
imp 18026 89
all 18027
imp 18028 89
= 59 761
imp 18030 89
all 18031
imp 18032 89
imp 434 18033
imp 315 18034
all 18035
* 789 5
* 13869 1
s 18038
= 18037 18039
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 450 18046
imp 446 18047
imp 18036 18048
imp 18029 18049
all 18050
all 18051
spec 471 112 3125
spec 18052 17 18053
spec 18025 17 18054
spec 18008 5 18055
mp 430 18056 3125
mp 442 18057 3125
spec 92 17 3125
mp 5871 18058 18059
mp 811 18060 3125
= 7 634
imp 18062 89
all 18063
imp 18064 89
* 16177 17
s 18066
= 16209 18067
imp 18068 89
all 18069
imp 18070 89
imp 18065 18071
all 18072
imp 18073 89
all 18074
imp 18075 89
= 7 844
imp 18077 89
all 18078
imp 18079 89
* 14834 1
* 14865 17
s 18082
= 18081 18083
imp 18084 89
all 18085
imp 18086 89
imp 18080 18087
all 18088
imp 18089 89
all 18090
imp 18091 89
* 127 18067
+ 18093 17
* 16177 18094
s 18095
= 16209 18096
imp 18097 89
all 18098
imp 18099 89
imp 18065 18100
all 18101
* 17 16036
+ 18103 1
spec 18090 18104 3125
* 789 1
= 18106 5
imp 18107 89
all 18108
imp 18109 89
s 16282
* 15894 18111
* 112 18111
+ 18113 5
* 14573 18114
s 18115
= 1 18096
* 16177 1
s 18118
* 127 18119
+ 18120 1
* 16177 18121
s 18122
* 16179 18119
= 18123 18124
* 14865 1
s 18126
* 5 18127
+ 18128 1
* 14865 18129
s 18130
* 14865 5
s 18132
* 18133 18127
= 18131 18134
all 18135
spec 482 14573 3125
spec 18136 112 18137
spec 18125 5 18138
refl 18116
law 18140
subst 18117 18116 18112 18139 18141
imp 3561 89
* 16179 18067
= 16209 18144
imp 18145 89
all 18146
imp 18147 89
* 14865 435
s 18149
= 18106 18150
imp 18151 89
all 18152
imp 18153 89
* 18150 5
= 18106 18155
imp 18156 89
all 18157
imp 18158 89
imp 18154 18159
= 16129 17
imp 18161 89
all 18162
imp 18163 89
= 16129 69
imp 18165 89
all 18166
imp 18167 89
imp 18164 18168
all 18169
* 193 583
s 18171
spec 335 18172 3125
spec 18170 15894 18173
spec 18160 18111 18174
= 7 435
imp 18176 89
all 18177
imp 18178 89
= 18081 18150
imp 18180 89
all 18181
imp 18182 89
imp 16206 18183
spec 18184 1 3125
spec 209 127 15782
spec 338 1 3125
spec 337 127 18187
mp 18065 18188 3125
mp 5271 18186 18189
mp 18143 18190 3125
mp 18179 18185 18191
mp 16213 18175 18192
mp 18148 3125 18193
intro 18194
* 14865 112
s 18196
* 18150 18197
= 18081 18198
imp 18199 89
all 18200
imp 18201 89
subst 3908 1 127 3125 4028
* 844 761
s 18204
* 18205 1
= 18206 5
imp 18207 89
all 18208
imp 18209 89
* 18111 15894
= 1 18144
* 16179 1
* 1 16179
= 18213 18214
spec 66 15894 3125
spec 18215 18111 18216
refl 18112
law 18218
subst 18212 18112 18211 18217 18219
* 13839 1
= 18221 18067
imp 18222 89
all 18223
imp 18224 89
= 18206 18197
imp 18226 89
all 18227
imp 18228 89
* 18197 5
= 18206 18230
imp 18231 89
all 18232
imp 18233 89
imp 18229 18234
* 938 794
s 18236
* 18237 1
= 18238 17
imp 18239 89
all 18240
imp 18241 89
= 18238 69
imp 18243 89
all 18244
imp 18245 89
imp 18242 18246
all 18247
spec 335 13810 3125
spec 18248 18111 18249
spec 18235 15894 18250
* 13810 17
= 18252 18111
spec 18223 17 3125
mp 18253 18254 3125
intro 18255
mp 18225 18251 18256
subst 18210 18211 18112 18220 18257
subst 18202 127 1 18203 18258
mp 18148 3125 18259
intro 18260
mp 18143 18195 18261
intro 18262
dne 18263
subst 18110 18112 18116 18142 18264
intro 18265
gen 18266
mp 18102 18105 18267
intro 18268
mp 18092 3125 18269
intro 18270
gen 18271
mp 17993 3125 18272
intro 18273
dne 18274
mp 18076 3125 18275
intro 18276
gen 18277
mp 17996 18061 18278
intro 18279
dne 18280
mp 17989 3125 18281
intro 18282
gen 18283
mp 17922 17978 18284
intro 18285
dne 18286
intro 18287
intro 18288
gen 18289
mp 17937 17974 18290
mp 17925 17929 18291
intro 18292
intro 18293
gen 18294
gen 18295
mp 514 17918 18296
intro 18297
s 148
* 17 18299
+ 18300 5
* 112 18301
s 18302
= 18303 1
* 17 17
* 5 18305
* 1 18306
+ 3752 3742
+ 18307 18308
+ 51 18309
s 419
* 18311 18299
= 1 18312
= 18312 1
+ 51 3742
+ 51 3752
* 18315 18316
+ 51 6650
+ 51 9318
* 18318 18319
= 18320 1
+ 18307 3742
+ 18316 18322
* 5 17028
+ 18324 6650
+ 18319 18325
= 18326 1
+ 3752 18322
+ 51 18328
+ 9318 18325
+ 51 18330
= 18331 302
+ 18324 1
+ 9318 18333
+ 9318 1
+ 18324 18335
= 18334 18336
+ 9362 8
+ 9362 1
+ 5 18339
= 18338 18340
all 18341
spec 34 3752 3125
spec 18342 18307 18343
spec 18337 3742 18344
refl 18329
law 18346
subst 18332 18328 18309 18345 18347
+ 18319 1
+ 51 18335
= 18349 18350
spec 8485 3752 8486
spec 18351 18322 18352
subst 18327 18329 18310 18348 18353
* 51 18316
* 3742 18316
+ 18355 18356
* 51 18319
* 6650 18319
+ 18358 18359
= 18360 1
+ 18316 18356
+ 18319 18359
= 18363 18349
= 18359 1
+ 3742 18307
+ 6650 1
+ 1 6650
= 18367 18368
spec 15 3742 3125
spec 18369 18307 18370
* 3742 3752
+ 17319 18372
* 6650 51
* 6650 9318
+ 18374 18375
= 18376 1
+ 3742 18372
+ 6650 18375
= 18379 18367
= 18375 1
* 1 18305
* 5 18382
* 5 17027
* 17 18384
= 18385 1
* 64 18305
spec 3745 18305 3747
* 59 18305
* 69 17027
* 1 17027
= 18390 18391
refl 18389
law 18393
subst 18392 59 64 3755 18394
= 1 18390
spec 84 18305 3765
subst 18396 18389 18383 18397 18394
subst 18386 18389 18387 18395 18398
subst 18386 18387 18307 18388 18399
* 17 3752
* 5 18401
* 112 9318
* 17 18403
= 18404 70
= 18403 1
* 3752 17
* 9318 1
* 5 324
= 18408 18409
spec 85 17 3746
spec 18410 17 18411
* 70 17
* 148 112
= 18414 6672
spec 6695 1 6696
refl 18413
law 18417
subst 18415 70 3752 18416 18418
= 1 18414
spec 17259 1 17260
spec 3762 17 18421
subst 18420 18413 18401 18422 18418
subst 18406 18413 18407 18419 18423
subst 18406 18407 18382 18412 18424
refl 18402
law 18426
subst 18405 18401 18382 18425 18427
spec 6706 3752 6707
subst 18381 18402 18383 18428 18429
subst 18381 18383 18307 18400 18430
refl 18378
law 18432
subst 18380 18372 18307 18431 18433
+ 1 18375
= 18376 18435
spec 53 3742 3125
refl 18373
law 18438
subst 18436 17319 3742 18437 18439
subst 18377 18378 18366 18434 18440
* 6650 302
+ 18374 6704
= 18442 18443
* 17047 8
* 17047 5
+ 18446 17254
= 18445 18447
all 18448
spec 74 3742 3125
spec 18449 51 18450
spec 18444 3752 18451
subst 18365 18373 18366 18441 18452
subst 18365 18366 18322 18371 18453
refl 18362
law 18455
subst 18364 18356 18322 18454 18456
+ 1 18359
= 18360 18458
= 18358 1
* 51 51
* 51 3752
+ 18461 18462
* 51 9318
+ 18461 18464
= 18465 1
+ 51 18462
+ 51 18464
= 18468 302
spec 56 3752 3125
refl 18467
law 18471
subst 18469 18462 3752 18470 18472
+ 1 18464
= 18465 18474
spec 56 51 3125
refl 18463
law 18477
subst 18475 18461 51 18476 18478
subst 18466 18467 18316 18473 18479
* 51 302
+ 18461 55
= 18481 18482
spec 9973 51 9974
spec 18483 3752 18484
subst 18460 18463 18316 18480 18485
refl 18357
law 18487
subst 18459 18355 18316 18486 18488
subst 18361 18362 18323 18457 18489
* 18318 1
+ 55 6704
= 18491 18492
spec 8823 3742 8824
spec 18493 18316 18494
subst 18321 18357 18323 18490 18495
subst 18321 18323 18310 18354 18496
* 18315 473
* 18318 18299
= 18499 18491
= 18299 1
+ 3752 51
+ 1 9318
= 18335 18503
spec 15 3752 3125
spec 18504 51 18505
s 3752
+ 9318 51
= 1 18508
= 18508 1
+ 3752 0
s 18511
+ 9318 0
s 18513
= 18514 193
add0 3752
law 18516
refl 18512
law 18518
subst 18515 18511 3752 18517 18519
addS 3752 0
law 18521
subst 18510 18512 18507 18520 18522
refl 18502
law 18524
subst 18509 18502 18507 18523 18525
= 18299 193
refl 473
law 18528
subst 18527 70 3752 18416 18529
subst 18501 18507 18502 18526 18530
subst 18501 18502 18316 18506 18531
refl 18498
law 18533
subst 18500 473 18316 18532 18534
* 1 18299
= 18312 18536
= 18311 1
+ 3742 51
spec 18369 51 18370
s 3742
+ 6650 51
= 1 18542
= 18542 1
+ 3742 0
s 18545
+ 6650 0
s 18547
= 18548 193
add0 3742
law 18550
refl 18546
law 18552
subst 18549 18545 3742 18551 18553
addS 3742 0
law 18555
subst 18544 18546 18541 18554 18556
refl 18539
law 18558
subst 18543 18539 18541 18557 18559
= 18311 193
refl 478
law 18562
subst 18561 69 3742 6697 18563
subst 18538 18541 18539 18560 18564
subst 18538 18539 18315 18540 18565
refl 479
law 18567
subst 18537 478 18315 18566 18568
subst 18314 18498 18317 18535 18569
subst 18314 18317 18310 18497 18570
subst 18313 479 18310 18571 18568
+ 18309 51
+ 9318 6650
+ 18324 18574
+ 18575 51
= 18576 1
+ 51 18308
+ 18307 18578
+ 18324 302
+ 51 18333
= 18580 18581
* 17 17050
+ 18583 8
+ 18583 1
+ 5 18585
= 18584 18586
all 18587
spec 34 18307 3125
spec 18588 51 18589
spec 18582 18308 18590
+ 18308 51
+ 18307 18592
+ 18574 51
+ 18324 18594
= 18595 18333
= 18594 1
+ 3752 18315
+ 9318 302
= 18599 18350
spec 18342 51 18343
spec 18600 3742 18601
+ 3752 18539
+ 9318 18542
= 18604 18335
refl 18603
law 18606
subst 18605 18539 18315 18540 18607
+ 18574 1
+ 9318 18367
= 18609 18610
+ 9362 5
+ 18612 1
= 18613 18338
all 18614
spec 23 3752 3125
spec 18615 3742 18616
spec 18611 51 18617
subst 18597 18603 18598 18608 18618
subst 18597 18598 18578 18602 18619
refl 18593
law 18621
subst 18596 18592 18578 18620 18622
+ 18575 1
+ 18324 18609
= 18624 18625
+ 18583 5
+ 18627 1
= 18628 18584
all 18629
spec 23 18307 3125
spec 18630 18308 18631
spec 18626 51 18632
subst 18577 18593 18579 18623 18633
subst 18577 18579 18310 18591 18634
s 18309
= 1 18576
+ 18309 0
s 18638
+ 18575 0
s 18640
= 18641 193
add0 18309
law 18643
refl 18639
law 18645
subst 18642 18638 18309 18644 18646
addS 18309 0
law 18648
subst 18577 18639 18636 18647 18649
refl 18573
law 18651
subst 18637 18573 18636 18650 18652
= 18303 193
= 18302 1
* 1 3742
+ 18656 5
+ 1 18657
* 17 18658
* 5 6650
+ 18660 17
+ 5 18661
* 112 18662
= 18663 1
* 17 18657
+ 70 18665
* 112 18661
+ 148 18667
= 18668 1
+ 3752 18665
+ 9318 18667
= 18671 18335
= 18667 1
* 17 18656
+ 18674 69
* 112 18660
+ 18676 419
= 18677 1
+ 18307 69
+ 18324 419
= 18680 18333
refl 18679
law 18682
subst 18681 69 3742 6697 18683
+ 1 419
= 18677 18685
= 18676 1
* 17 3742
* 1 18688
* 5 17694
= 18690 59
= 17694 1
* 3742 17
spec 6706 17 6707
* 69 17
= 17700 6672
refl 18695
law 18697
subst 18696 69 3742 6697 18698
= 1 17700
* 419 1
* 112 70
= 18701 18702
spec 17259 5 17260
spec 18703 17 18704
subst 18700 18695 18688 18705 18698
subst 18692 18695 18693 18699 18706
subst 18692 18693 18306 18694 18707
refl 18689
law 18709
subst 18691 18688 18306 18708 18710
* 3752 3742
spec 18410 3742 18411
* 70 3742
* 148 6650
= 18715 17026
refl 18714
law 18717
subst 18716 70 3752 18416 18718
= 1 18715
spec 3762 3742 18421
subst 18720 18714 18674 18721 18718
subst 18687 18714 18712 18719 18722
subst 18687 18712 18689 18713 18723
subst 18687 18689 18307 18711 18724
refl 18675
law 18726
subst 18686 18674 18307 18725 18727
subst 18678 18679 18322 18684 18728
+ 18660 1
* 112 18730
+ 18676 324
= 18731 18732
spec 17227 18656 17228
spec 18733 5 18734
subst 18673 18675 18322 18729 18735
refl 18670
law 18737
subst 18672 18665 18322 18736 18738
+ 1 18667
= 18668 18740
refl 18666
law 18742
subst 18741 70 3752 18416 18743
subst 18669 18670 18328 18739 18744
spec 17227 1 17228
spec 10488 18657 18746
subst 18664 18666 18328 18745 18747
subst 18664 18328 18309 18345 18748
= 18302 324
= 18301 1
+ 18657 1
+ 18661 5
= 18753 1
+ 18656 13
+ 18660 8
+ 5 18730
= 18756 18757
* 17 17047
+ 18759 8
+ 18759 1
+ 5 18761
= 18760 18762
all 18763
spec 34 18656 3125
spec 18764 1 18765
spec 18758 5 18766
+ 18656 8
+ 18660 18
= 18769 18730
refl 18768
law 18771
subst 18770 8 13 16637 18772
+ 18661 1
+ 18660 25
= 18774 18775
+ 18759 5
+ 18777 1
= 18778 18760
all 18779
spec 23 18656 3125
spec 18780 5 18781
spec 18776 1 18782
subst 18754 18768 18755 18773 18783
subst 18754 18755 18658 18767 18784
= 18301 13
= 18300 1
* 5 18316
* 17 18319
= 18789 1
+ 5 18656
spec 15808 18656 15809
* 5 3752
+ 6535 18793
* 17 9318
+ 16451 18795
= 18796 1
+ 5 18793
+ 17 18795
= 18799 25
= 18795 1
* 64 17
spec 3745 17 3747
* 69 112
= 18804 6672
refl 3311
law 18806
subst 18805 59 64 3755 18807
= 1 18804
spec 84 17 3765
subst 18809 3311 18793 18810 18807
subst 18801 3311 18802 18808 18811
subst 18801 18802 18656 18803 18812
refl 18798
law 18814
subst 18800 18793 18656 18813 18815
+ 1 18795
= 18796 18817
refl 18794
law 18819
subst 18818 6535 5 16469 18820
subst 18797 18798 18791 18816 18821
spec 16476 3752 16477
subst 18790 18794 18791 18822 18823
subst 18790 18791 18657 18792 18824
= 18300 70
refl 474
law 18827
subst 18826 473 18316 18532 18828
subst 18787 18788 18657 18825 18829
refl 475
law 18831
subst 18786 474 18657 18830 18832
subst 18751 18752 18658 18785 18833
refl 476
law 18835
subst 18750 475 18658 18834 18836
subst 18655 18659 18309 18749 18837
refl 477
law 18839
subst 18654 476 18309 18838 18840
subst 18304 18636 18573 18653 18841
subst 18304 18573 18310 18635 18842
subst 18304 18310 479 18572 18843
gen 18844
gen 18845
gen 18846
mp 483 18298 18847
intro 18848
* 13200 5
* 13810 1
s 18851
= 18850 18852
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
= 58 435
imp 18860 89
all 18861
spec 14570 193 3125
spec 306 1 3125
mp 306 18863 18864
imp 706 186
imp 14434 18866
spec 17960 17 17961
spec 18867 112 18868
+ 193 5
= 18870 17
spec 492 5 3125
+ 6 17
= 18873 1
+ 51 13
+ 168 5
= 1 18876
= 18876 1
+ 51 17
+ 18879 5
= 18880 1
+ 51 18
= 18882 302
refl 8483
law 18884
subst 18883 8 13 16637 18885
+ 18879 1
+ 51 25
= 18887 18888
spec 8485 5 8486
spec 18889 1 18890
subst 18881 8483 18875 18886 18891
= 18876 13
= 168 1
+ 5 51
spec 15808 51 15809
+ 17 51
= 1 18897
= 18897 1
s 6319
s 6321
= 18901 193
refl 18900
law 18903
subst 18902 6319 5 6530 18904
addS 5 0
law 18906
subst 18899 18900 6 18905 18907
refl 18895
law 18909
subst 18898 18895 6 18908 18910
subst 18894 18895 8481 18896 18911
refl 7
law 18913
subst 18893 6 8481 18912 18914
subst 18878 8482 18875 18892 18915
subst 18877 7 18875 18916 18914
+ 302 5
spec 8485 1 8486
spec 8484 5 18919
= 18873 42
= 6 1
+ 1 51
spec 15 1 3125
spec 14 51 18924
= 1 18895
= 18895 1
+ 1 0
s 18928
= 18900 193
add0 1
law 18931
refl 18929
law 18933
subst 18930 18928 1 18932 18934
addS 1 0
law 18936
subst 18927 18929 193 18935 18937
refl 18923
law 18939
subst 18926 18923 193 18938 18940
subst 18922 18923 302 18925 18941
refl 18870
law 18943
subst 18921 193 302 18942 18944
subst 18874 18918 18875 18920 18945
subst 18874 18875 7 18917 18946
subst 18874 7 17 3125 18947
mp 18871 18872 18948
intro 18949
mp 494 18869 18950
mp 1770 18951 3125
mp 6094 18865 18952
* 14716 5
s 18221
= 18954 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
* 13200 1
* 13199 13199
* 13199 18964
s 18965
= 18963 18966
imp 18967 89
all 18968
= 302 13199
imp 18970 89
all 18971
imp 18972 89
spec 417 451 3125
spec 7469 435 7470
mp 7459 18975 7472
mp 14617 18976 3125
mp 18973 18974 18977
* 634 761
s 18979
* 18980 5
s 18206
= 18981 18982
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
* 632 17
* 632 14715
* 18990 18991
+ 18992 5
* 14716 18993
= 18994 18955
imp 18995 89
all 18996
imp 18997 89
* 369 13199
* 11365 18999
+ 19000 1
spec 18987 19001 3125
* 13200 19001
* 13810 19000
s 19004
= 19003 19005
spec 18996 19000 3125
= 18994 1
* 13200 19000
+ 19009 18963
* 14716 18992
+ 19011 18954
= 19012 1
+ 19009 18966
* 14715 14715
* 14715 19015
s 19016
+ 19011 19017
= 19018 1
* 584 19000
s 19020
+ 19009 19021
* 13748 18992
s 19023
+ 19011 19024
= 19025 1
+ 13200 584
* 19027 19000
s 19028
+ 14716 13748
* 19030 18992
s 19031
* 1 18992
s 19033
= 19032 19034
= 1 13839
= 13839 1
+ 369 168
* 19038 583
s 19039
+ 632 369
* 19041 590
s 19042
= 19043 1
+ 13199 584
s 19045
= 1 19030
+ 14716 1
+ 14715 1
s 19049
= 19048 19050
spec 11 13199 3125
spec 19051 584 19052
refl 19027
law 19054
subst 19047 19027 19046 19053 19055
= 19043 193
* 19041 1
+ 642 374
= 19058 19059
+ 634 5
* 19061 1
+ 7599 59
= 19062 19063
all 19064
spec 80 369 3125
spec 19065 168 19066
spec 19060 583 19067
refl 19040
law 19069
subst 19057 19039 19045 19068 19070
subst 19044 19046 19027 19056 19071
s 7269
= 13839 19073
s 1455
= 1 19041
addS 369 17
law 19077
refl 19038
law 19079
subst 19076 19038 19075 19078 19080
= 634 193
+ 632 112
= 1 19083
refl 1455
law 19085
subst 19084 1455 127 3125 19086
refl 632
law 19088
subst 19082 127 1455 19087 19089
subst 16605 19075 19038 19081 19090
refl 13810
law 19092
subst 19074 632 19038 19091 19093
subst 19037 19040 19027 19072 19094
subst 19036 13810 19027 19095 19093
refl 19029
law 19097
subst 19035 19027 13810 19096 19098
+ 19009 19020
s 19100
+ 19011 19023
s 19102
= 19103 193
= 1 19031
* 19030 1
* 14716 1
* 13748 1
+ 19107 19108
= 19106 19109
+ 18980 5
* 19111 1
* 18980 1
+ 19113 59
= 19112 19114
all 19115
spec 80 13200 3125
spec 19116 584 19117
spec 19110 19000 19118
refl 19028
law 19120
subst 19105 19028 19100 19119 19121
refl 19101
law 19123
subst 19104 19100 19028 19122 19124
addS 19009 19020
law 19126
subst 19026 19101 19029 19125 19127
subst 19026 19029 19005 19099 19128
+ 19011 193
= 19018 19130
= 1 19023
= 19023 1
* 168 11365
* 583 18999
* 19134 19135
* 590 18991
* 1 19137
= 19138 19016
* 369 18990
= 1 19140
= 19140 1
* 369 267
* 632 12964
= 19144 642
refl 19143
law 19146
subst 19145 267 583 3125 19147
+ 18660 9318
+ 3742 19149
+ 5 19150
= 1 19144
= 19144 1
+ 5 3742
* 17169 19154
* 16584 17030
= 19156 1
+ 19154 19149
+ 17030 1
+ 17 18367
= 19159 19160
spec 16357 3742 16358
spec 19161 19149 19162
* 51 19154
* 112 19154
+ 19164 19165
* 51 17030
* 127 17030
+ 19167 19168
= 19169 1
+ 19154 19165
+ 17030 19168
= 19172 19159
= 19168 1
+ 9318 18660
+ 1 9362
= 18339 19176
spec 15 9318 3125
spec 19177 18660 19178
* 112 3742
+ 148 19180
* 127 6650
+ 146 19182
= 19183 1
+ 9318 19180
+ 9362 19182
= 19186 18339
= 19182 1
* 5 419
* 17 3191
= 19190 70
refl 19189
law 19192
subst 19191 419 6650 17401 19193
* 9318 17
* 9362 1
* 17 3770
= 19196 19197
spec 3763 112 3764
spec 19198 17 19199
* 148 17
* 146 112
= 19202 6672
refl 19201
law 19204
subst 19203 148 9318 17731 19205
= 1 19202
* 146 1
* 127 70
= 19208 19209
spec 9811 5 9812
spec 19210 17 19211
subst 19207 19201 19180 19212 19205
subst 19188 19201 19195 19206 19213
subst 19188 19195 19189 19200 19214
subst 19188 19189 18660 19194 19215
refl 19185
law 19217
subst 19187 19180 18660 19216 19218
+ 1 19182
= 19183 19220
refl 19181
law 19222
subst 19221 148 9318 17731 19223
subst 19184 19185 19175 19219 19224
* 127 25
+ 146 3770
= 19226 19227
* 435 8
+ 3772 3557
= 19229 19230
all 19231
spec 74 112 3125
spec 19232 5 19233
spec 19228 3742 19234
subst 19174 19181 19175 19225 19235
subst 19174 19175 19149 19179 19236
refl 19171
law 19238
subst 19173 19165 19149 19237 19239
+ 1 19168
= 19169 19241
= 19167 1
* 51 3742
+ 233 19244
+ 8759 17774
= 19246 1
+ 5 19244
+ 17 17774
= 19249 25
spec 56 3742 3125
refl 19248
law 19252
subst 19250 19244 3742 19251 19253
+ 1 17774
= 19246 19255
refl 19245
law 19257
subst 19256 233 5 10131 19258
subst 19247 19248 19154 19254 19259
spec 17794 3742 17795
subst 19243 19245 19154 19260 19261
refl 19166
law 19263
subst 19242 19164 19154 19262 19264
subst 19170 19171 19158 19240 19265
spec 17889 19154 17890
subst 19157 19166 19158 19266 19267
subst 19157 19158 19151 19163 19268
* 17169 267
* 16584 12964
= 19271 17887
= 12964 1
* 18879 5
* 17169 17
= 19275 1
+ 233 69
+ 8759 419
= 19278 1
+ 5 69
+ 17 419
= 19281 25
refl 19280
law 19283
subst 19282 69 3742 6697 19284
= 19278 18685
refl 19277
law 19287
subst 19286 233 5 10131 19288
subst 19279 19280 19154 19285 19289
= 17868 17871
spec 8823 17 8824
spec 19291 5 19292
subst 19276 19277 19154 19290 19293
= 12964 3752
= 369 1
spec 14261 51 14262
= 1 17356
= 17356 1
= 17360 193
add0 17
law 19301
refl 18901
law 19303
subst 19300 6321 17 19302 19304
addS 17 0
law 19306
subst 19299 18901 168 19305 19307
refl 18897
law 19309
subst 19298 18897 168 19308 19310
subst 19296 18897 18879 19297 19311
refl 267
law 19313
subst 19295 168 18879 19312 19314
subst 19273 19274 19154 19294 19315
refl 19270
law 19317
subst 19272 267 19154 19316 19318
* 1 12964
= 19144 19320
subst 19321 369 17169 17373 19147
subst 19153 19270 19155 19319 19322
subst 19153 19155 19151 19269 19323
subst 19152 19143 19151 19324 19147
+ 5 9318
* 18879 19326
+ 17 9362
* 17169 19328
= 19329 1
+ 3742 18660
+ 19326 19331
+ 6650 18759
+ 19328 19333
= 19334 1
+ 9318 19331
+ 5 19336
+ 9362 19333
+ 17 19338
= 19339 25
= 19338 1
+ 3742 19175
+ 9362 18759
+ 6650 19343
= 19344 18367
refl 19342
law 19346
subst 19345 19175 19149 19179 19347
+ 9362 18367
+ 6650 18339
= 19349 19350
+ 9320 8
+ 9320 1
+ 5 19353
= 19352 19354
all 19355
spec 34 9318 3125
spec 19356 3742 19357
spec 19351 18660 19358
subst 19341 19342 19150 19348 19359
refl 19337
law 19361
subst 19340 19336 19150 19360 19362
+ 19328 1
+ 17 18339
= 19364 19365
spec 16357 9318 16358
spec 19366 19331 19367
subst 19335 19337 19151 19363 19368
* 51 19326
* 17 19326
+ 19370 19371
* 51 19328
* 112 19328
+ 19373 19374
= 19375 1
+ 19326 19371
+ 19328 19374
= 19378 19364
= 19374 1
+ 69 18795
* 112 9362
+ 419 19382
= 19383 1
+ 3742 18795
+ 6650 19382
= 19386 18367
= 19382 1
* 3742 112
spec 6706 112 6707
* 419 127
= 19391 3736
refl 18804
law 19393
subst 19392 69 3742 6697 19394
= 1 19391
spec 18703 112 18704
subst 19396 18804 18795 19397 19394
subst 19388 18804 19389 19395 19398
subst 19388 19389 18660 19390 19399
refl 19385
law 19401
subst 19387 18795 18660 19400 19402
+ 1 19382
= 19383 19404
refl 19381
law 19406
subst 19405 69 3742 6697 19407
subst 19384 19385 19331 19403 19408
* 112 25
+ 419 324
= 19410 19411
spec 17227 5 17228
spec 19412 9318 19413
subst 19380 19381 19331 19409 19414
refl 19377
law 19416
subst 19379 19371 19331 19415 19417
+ 1 19374
= 19375 19419
= 19373 1
+ 233 18464
* 51 9362
+ 8759 19423
= 19424 1
+ 5 18464
+ 17 19423
= 19427 25
spec 56 9318 3125
refl 19426
law 19430
subst 19428 18464 9318 19429 19431
+ 1 19423
= 19424 19433
refl 19422
law 19435
subst 19434 233 5 10131 19436
subst 19425 19426 19326 19432 19437
spec 17794 9318 17795
subst 19421 19422 19326 19438 19439
refl 19372
law 19441
subst 19420 19370 19326 19440 19442
subst 19376 19377 19332 19418 19443
spec 19291 19326 19292
subst 19330 19372 19332 19444 19445
subst 19330 19332 19151 19369 19446
* 18879 11365
* 17169 18990
= 19449 17868
= 18990 1
* 17169 5
* 16584 17
= 19453 1
+ 233 148
+ 8759 146
= 19456 1
+ 5 148
+ 17 146
= 19459 25
refl 19458
law 19461
subst 19460 148 9318 17731 19462
+ 1 146
= 19456 19464
refl 19455
law 19466
subst 19465 233 5 10131 19467
subst 19457 19458 19326 19463 19468
spec 17889 5 17890
subst 19454 19455 19326 19469 19470
= 18990 3752
refl 11365
law 19473
subst 19472 369 17169 17373 19474
subst 19451 19452 19326 19471 19475
refl 19448
law 19477
subst 19450 11365 19326 19476 19478
* 1 18990
= 19140 19480
refl 19134
law 19482
subst 19481 168 18879 19312 19483
subst 19142 19448 19327 19479 19484
subst 19142 19327 19151 19447 19485
subst 19142 19151 19143 19325 19486
subst 19142 19143 13199 19148 19487
subst 19141 19134 13199 19488 19483
* 14715 1
= 19490 19016
= 1 19137
= 19137 1
* 583 369
* 19494 13199
* 590 632
* 19496 14715
* 1 14715
= 19497 19498
spec 7283 369 7284
refl 19495
law 19501
subst 19499 19494 13199 19500 19502
= 1 19497
* 19496 1
* 590 642
= 19505 19506
spec 7313 369 7314
spec 19507 13199 19508
subst 19504 19495 19135 19509 19502
subst 19493 19495 18964 19503 19510
refl 19135
law 19512
subst 19492 19135 18964 19511 19513
refl 18965
law 19515
subst 19491 18964 19135 19514 19516
subst 19139 13199 19134 19489 19517
* 18990 1
* 13748 19519
* 19140 6635
= 19520 19521
* 13794 59
* 639 10344
= 19523 19524
all 19525
* 8734 59
* 1376 70
= 19527 19528
all 19529
all 19530
spec 425 168 3125
spec 19531 583 19532
spec 19526 11365 19533
spec 19522 18999 19534
subst 19133 19136 18965 19518 19535
refl 19020
law 19537
subst 19132 19020 18965 19536 19538
refl 19014
law 19540
subst 19131 18965 19020 19539 19541
subst 19019 19022 19005 19129 19542
+ 19011 1
= 19012 19544
refl 19010
law 19546
subst 19545 18963 18966 3125 19547
subst 19013 19014 19005 19543 19548
+ 18992 1
* 14716 19550
+ 19011 19107
= 19551 19552
* 18980 8
+ 18981 19113
= 19554 19555
all 19556
spec 74 13200 3125
spec 19557 19000 19558
spec 19553 1 19559
subst 19008 19010 19005 19549 19560
mp 19006 19007 19561
intro 19562
mp 18998 19002 19563
intro 19564
mp 18989 3125 19565
intro 19566
gen 19567
mp 18969 18978 19568
intro 19569
dne 19570
mp 18962 3125 19571
intro 19572
gen 19573
mp 18862 18953 19574
intro 19575
dne 19576
mp 18859 3125 19577
intro 19578
gen 19579
mp 449 3125 19580
intro 19581
dne 19582
intro 19583
intro 19584
intro 19585
intro 19586
gen 19587
gen 19588
gen 19589
gen 19590
mp 472 18849 19591
intro 19592
* 3191 69
= 19594 1
* 112 83
* 112 69
* 127 19597
= 19598 1
* 112 3744
* 146 148
= 1 19601
spec 19210 70 19211
refl 421
law 19604
subst 19602 421 19600 19603 19605
= 19598 3770
= 19597 1
* 17 148
= 1 19609
= 19609 1
= 19609 70
refl 3744
law 19613
subst 19612 70 3752 18416 19614
subst 19611 18793 18656 18813 19615
subst 19610 3744 18656 19616 19614
* 17 64
= 19180 1
* 1 69
= 19189 59
refl 19620
law 19622
subst 19621 69 3742 6697 19623
* 3752 5
spec 18410 5 18411
= 19201 3752
refl 3246
law 19628
subst 19627 70 3752 18416 19629
= 1 19201
spec 3762 5 18421
subst 19631 3246 19618 19632 19629
subst 19619 3246 19625 19630 19633
subst 19619 19625 19620 19626 19634
subst 19619 19620 18656 19624 19635
= 19597 324
refl 83
law 19638
subst 19637 59 64 3755 19639
subst 19608 19618 18656 19636 19640
subst 19608 18656 3744 19617 19641
refl 19596
law 19643
subst 19607 83 3744 19642 19644
subst 19599 19600 421 19606 19645
spec 17709 59 17710
subst 19595 19596 421 19646 19647
gen 19648
gen 19649
gen 19650
gen 19651
mp 426 19593 19652
intro 19653
spec 408 1 3125
mp 315 19655 3125
* 17 18305
s 19657
= 1403 19658
imp 19659 89
all 19660
imp 19661 89
s 59
* 6 19663
= 19664 412
spec 19660 19663 3125
s 64
* 193 19667
* 1 1
* 1 19669
s 19670
= 19668 19671
subst 3868 5 193 3125 3905
* 6 5
s 19674
* 13436 19675
= 19676 1
+ 19669 19670
+ 19669 19678
+ 19669 19679
+ 1 19680
+ 1 19681
+ 1 19682
+ 51 19683
+ 51 19684
* 193 193
* 193 19686
s 19687
* 6 6
* 6 19689
s 19690
= 1 19691
= 19691 1
+ 19684 51
+ 410 411
+ 410 19695
+ 410 19696
+ 5 19697
+ 5 19698
+ 5 19699
+ 51 19700
+ 19701 51
= 19702 1
+ 19683 51
+ 51 19704
+ 19700 51
+ 51 19706
= 19707 302
= 19706 1
+ 51 19682
+ 1 19710
spec 17824 19682 17826
+ 19682 51
+ 1 19713
+ 19699 51
+ 5 19715
= 19716 8
= 19715 1
+ 51 19681
+ 1 19719
spec 17824 19681 17826
+ 19681 51
+ 1 19722
+ 19698 51
+ 5 19724
= 19725 8
= 19724 1
+ 51 19680
+ 1 19728
spec 17824 19680 17826
+ 19680 51
+ 1 19731
+ 19697 51
+ 5 19733
= 19734 8
= 19733 1
+ 51 19679
+ 19669 19737
+ 410 302
+ 410 1
+ 51 19740
= 19739 19741
+ 18305 8
+ 18305 1
+ 5 19744
= 19743 19745
all 19746
spec 34 19669 3125
spec 19747 51 19748
spec 19742 19679 19749
+ 19679 51
+ 19669 19751
+ 19696 51
+ 410 19753
= 19754 19740
= 19753 1
+ 51 19678
+ 19669 19757
spec 19742 19678 19749
+ 19678 51
+ 19669 19760
+ 19695 51
+ 410 19762
= 19763 19740
= 19762 1
+ 51 19670
+ 19669 19766
spec 19742 19670 19749
+ 19670 51
+ 19669 19769
+ 411 51
+ 410 19771
= 19772 19740
+ 411 1
+ 1 411
= 19774 19775
spec 15 19670 3125
spec 19776 51 19777
refl 19770
law 19779
subst 19773 19769 19766 19778 19780
+ 19695 1
+ 410 19774
= 19782 19783
+ 18305 5
+ 19785 1
= 19786 19743
all 19787
spec 23 19669 3125
spec 19788 19670 19789
spec 19784 51 19790
subst 19765 19770 19767 19781 19791
subst 19765 19767 19757 19768 19792
refl 19761
law 19794
subst 19764 19760 19757 19793 19795
+ 19696 1
+ 410 19782
= 19797 19798
spec 19788 19678 19789
spec 19799 51 19800
subst 19756 19761 19758 19796 19801
subst 19756 19758 19737 19759 19802
refl 19752
law 19804
subst 19755 19751 19737 19803 19805
+ 19697 1
+ 410 19797
= 19807 19808
spec 19788 19679 19789
spec 19809 51 19810
subst 19736 19752 19738 19806 19811
subst 19736 19738 19728 19750 19812
refl 19732
law 19814
subst 19735 19731 19728 19813 19815
+ 19698 1
+ 5 19807
= 19817 19818
spec 22 19680 16398
spec 19819 51 19820
subst 19727 19732 19729 19816 19821
subst 19727 19729 19719 19730 19822
refl 19723
law 19824
subst 19726 19722 19719 19823 19825
+ 19699 1
+ 5 19817
= 19827 19828
spec 22 19681 16398
spec 19829 51 19830
subst 19718 19723 19720 19826 19831
subst 19718 19720 19710 19721 19832
refl 19714
law 19834
subst 19717 19713 19710 19833 19835
+ 19700 1
+ 5 19827
= 19837 19838
spec 22 19682 16398
spec 19839 51 19840
subst 19709 19714 19711 19836 19841
subst 19709 19711 19684 19712 19842
refl 19705
law 19844
subst 19708 19704 19684 19843 19845
+ 19701 1
+ 51 19837
= 19847 19848
spec 8485 19683 8486
spec 19849 51 19850
subst 19703 19705 19685 19846 19851
s 19684
= 1 19702
+ 19684 0
s 19855
+ 19701 0
s 19857
= 19858 193
add0 19684
law 19860
refl 19856
law 19862
subst 19859 19855 19684 19861 19863
addS 19684 0
law 19865
subst 19703 19856 19853 19864 19866
refl 19694
law 19868
subst 19854 19694 19853 19867 19869
= 19691 193
= 19690 1
+ 1 19669
+ 1 19873
+ 51 19874
* 302 19875
+ 5 410
+ 5 19877
+ 51 19878
* 8481 19879
= 19880 1
+ 1 19679
+ 19875 19882
+ 5 19696
+ 19879 19884
= 19885 1
+ 19874 19882
+ 51 19887
+ 19878 19884
+ 51 19889
= 19890 302
= 19889 1
+ 19873 19882
+ 1 19893
+ 19877 19884
+ 5 19895
= 19896 8
= 19895 1
+ 19669 19882
+ 1 19899
+ 410 19884
+ 5 19901
= 19902 8
+ 410 8
+ 5 19740
= 19904 19905
spec 19747 1 19748
spec 19906 19679 19907
refl 19900
law 19909
subst 19903 19899 19681 19908 19910
+ 19877 1
= 19912 19905
spec 22 19669 16398
spec 19913 19882 19914
subst 19898 19900 19682 19911 19915
refl 19894
law 19917
subst 19897 19893 19682 19916 19918
+ 19878 1
+ 5 19912
= 19920 19921
spec 22 19873 16398
spec 19922 19882 19923
subst 19892 19894 19683 19919 19924
refl 19888
law 19926
subst 19891 19887 19683 19925 19927
+ 19879 1
+ 51 19920
= 19929 19930
spec 8485 19874 8486
spec 19931 19882 19932
subst 19886 19888 19684 19928 19933
* 51 19875
* 1 19875
+ 19935 19936
* 51 19879
* 5 19879
+ 19938 19939
= 19940 1
+ 19875 19936
+ 19879 19939
= 19943 19929
= 19939 1
* 1 19874
+ 52 19946
* 5 19878
+ 6535 19948
= 19949 1
+ 1 19946
+ 5 19948
= 19952 8
= 19948 1
* 1 19873
+ 19669 19955
* 5 19877
+ 410 19957
= 19958 19740
* 5 8
+ 410 59
= 19960 19961
spec 73 1 16497
spec 19962 19669 19963
refl 19956
law 19965
subst 19959 19955 19678 19964 19966
spec 19962 19873 19963
subst 19954 19956 19679 19967 19968
refl 19951
law 19970
subst 19953 19946 19679 19969 19971
+ 1 19948
= 19949 19973
refl 19947
law 19975
subst 19974 52 1 6538 19976
subst 19950 19951 19882 19972 19977
spec 16511 19874 16512
subst 19945 19947 19882 19978 19979
refl 19942
law 19981
subst 19944 19936 19882 19980 19982
+ 1 19939
= 19940 19984
= 19938 1
* 51 19874
+ 18461 19987
* 51 19878
+ 18461 19989
= 19990 1
+ 51 19987
+ 51 19989
= 19993 302
= 19989 1
* 51 19873
+ 55 19996
* 51 19877
+ 233 19998
= 19999 1
+ 1 19996
+ 5 19998
= 20002 8
= 19998 1
* 51 19669
+ 55 20005
* 51 410
+ 233 20007
= 20008 1
+ 1 20005
+ 5 20007
= 20011 8
spec 56 19669 3125
refl 20010
law 20014
subst 20012 20005 19669 20013 20015
+ 1 20007
= 20008 20017
refl 20006
law 20019
subst 20018 55 1 10507 20020
subst 20009 20010 19873 20016 20021
spec 9973 1 9974
spec 9972 19669 20023
subst 20004 20006 19873 20022 20024
refl 20001
law 20026
subst 20003 19996 19873 20025 20027
+ 1 19998
= 19999 20029
refl 19997
law 20031
subst 20030 55 1 10507 20032
subst 20000 20001 19874 20028 20033
spec 9972 19873 20023
subst 19995 19997 19874 20034 20035
refl 19992
law 20037
subst 19994 19987 19874 20036 20038
+ 1 19989
= 19990 20040
refl 19988
law 20042
subst 20041 18461 51 18476 20043
subst 19991 19992 19875 20039 20044
spec 18483 19874 18484
subst 19986 19988 19875 20045 20046
refl 19937
law 20048
subst 19985 19935 19875 20047 20049
subst 19941 19942 19883 19983 20050
spec 8823 1 8824
spec 8822 19875 20052
subst 19881 19937 19883 20051 20053
subst 19881 19883 19684 19934 20054
* 302 19686
* 8481 19689
= 20057 8820
= 19689 1
* 302 302
* 8481 8481
= 20061 1
+ 302 19873
spec 8484 19873 18919
* 1 302
+ 18481 20065
* 51 8481
* 5 8481
+ 20067 20068
= 20069 1
+ 302 20065
+ 8481 20068
= 20072 8482
= 20068 1
+ 52 19669
+ 6535 410
+ 1 410
= 20076 20077
refl 20075
law 20079
subst 20078 52 1 6538 20080
spec 16511 1 16512
subst 20074 20075 19873 20081 20082
refl 20071
law 20084
subst 20073 20065 19873 20083 20085
+ 1 20068
= 20069 20087
= 20067 1
+ 18461 233
= 20090 1
+ 51 55
+ 51 233
= 20093 302
refl 20092
law 20095
subst 20094 55 1 10507 20096
+ 1 233
= 20090 20098
refl 18482
law 20100
subst 20099 18461 51 18476 20101
subst 20091 20092 302 20097 20102
spec 18483 1 18484
subst 20089 18482 302 20103 20104
refl 20066
law 20106
subst 20088 18481 302 20105 20107
subst 20070 20071 20063 20086 20108
spec 8822 302 20052
subst 20062 20066 20063 20109 20110
subst 20062 20063 19875 20064 20111
* 302 193
* 8481 6
= 20114 8820
refl 20113
law 20116
subst 20115 193 302 18942 20117
* 1 6
= 19689 20119
refl 19686
law 20121
subst 20120 193 302 18942 20122
subst 20059 20113 20060 20118 20123
subst 20059 20060 19875 20112 20124
refl 20056
law 20126
subst 20058 19686 19875 20125 20127
* 1 19689
= 19690 20129
refl 19687
law 20131
subst 20130 193 302 18942 20132
subst 19872 20056 19876 20128 20133
subst 19872 19876 19684 20055 20134
refl 19688
law 20136
subst 19871 19687 19684 20135 20137
subst 19693 19853 19694 19870 20138
subst 19693 19694 19685 19852 20139
subst 19692 19688 19685 20140 20137
+ 51 302
+ 51 19873
* 20142 20143
+ 51 8481
+ 51 19877
* 20145 20146
= 20147 1
+ 1 19882
+ 51 20149
+ 20143 20150
+ 5 19884
+ 51 20152
+ 20146 20153
= 20154 1
+ 19873 20150
+ 51 20156
+ 19877 20153
+ 51 20158
= 20159 302
= 20158 1
+ 19669 20150
+ 1 20162
+ 410 20153
+ 5 20164
= 20165 8
= 20164 1
+ 19669 20149
+ 51 20168
+ 410 20152
+ 51 20170
= 20171 302
= 20170 1
spec 19906 19882 19907
subst 20173 19900 19682 19911 20174
refl 20169
law 20176
subst 20172 20168 19682 20175 20177
spec 19742 20149 19749
subst 20167 20169 19710 20178 20179
refl 20163
law 20181
subst 20166 20162 19710 20180 20182
spec 19913 20150 19914
subst 20161 20163 19711 20183 20184
subst 20161 19711 19684 19712 20185
refl 20157
law 20187
subst 20160 20156 19684 20186 20188
+ 20146 1
+ 51 19912
= 20190 20191
spec 8485 19873 8486
spec 20192 20150 20193
subst 20155 20157 19685 20189 20194
* 51 20143
* 302 20143
+ 20196 20197
* 51 20146
* 8481 20146
+ 20199 20200
= 20201 1
+ 20143 20197
+ 20146 20200
= 20204 20190
= 20200 1
+ 1 19678
+ 20143 20207
+ 5 19695
+ 20146 20209
= 20210 1
+ 19873 20207
+ 51 20212
+ 19877 20209
+ 51 20214
= 20215 302
= 20214 1
+ 19669 20207
+ 1 20218
+ 410 20209
+ 5 20220
= 20221 8
spec 19906 19678 19907
refl 20219
law 20224
subst 20222 20218 19882 20223 20225
spec 19913 20207 19914
subst 20217 20219 20149 20226 20227
refl 20213
law 20229
subst 20216 20212 20149 20228 20230
spec 20192 20207 20193
subst 20211 20213 20150 20231 20232
* 1 20143
+ 20196 20234
* 5 20146
+ 20199 20236
= 20237 1
+ 20143 20234
+ 20146 20236
= 20240 20190
= 20236 1
+ 52 19955
+ 6535 19957
= 20244 1
+ 1 19955
+ 5 19957
= 20247 8
refl 20246
law 20249
subst 20248 19955 19678 19964 20250
+ 1 19957
= 20244 20252
refl 20243
law 20254
subst 20253 52 1 6538 20255
subst 20245 20246 20207 20251 20256
spec 16511 19873 16512
subst 20242 20243 20207 20257 20258
refl 20239
law 20260
subst 20241 20234 20207 20259 20261
+ 1 20236
= 20237 20263
= 20199 1
+ 18461 19996
+ 18461 19998
= 20267 1
+ 51 19996
+ 51 19998
= 20270 302
refl 20269
law 20272
subst 20271 19996 19873 20025 20273
= 20267 20029
refl 20266
law 20276
subst 20275 18461 51 18476 20277
subst 20268 20269 20143 20274 20278
spec 18483 19873 18484
subst 20265 20266 20143 20279 20280
refl 20235
law 20282
subst 20264 20196 20143 20281 20283
subst 20238 20239 20208 20262 20284
spec 8822 20143 20052
subst 20206 20235 20208 20285 20286
subst 20206 20208 20150 20233 20287
refl 20203
law 20289
subst 20205 20197 20150 20288 20290
+ 1 20200
= 20201 20292
refl 20198
law 20294
subst 20293 20196 20143 20281 20295
subst 20202 20203 20151 20291 20296
* 20145 1
+ 55 8820
= 20298 20299
spec 8823 302 8824
spec 20300 20143 20301
subst 20148 20198 20151 20297 20302
subst 20148 20151 19685 20195 20303
* 193 1
s 20305
* 20142 20306
* 20145 19675
= 20308 20298
= 19675 1
+ 19873 51
+ 19877 51
= 20312 1
+ 51 19669
+ 1 20314
spec 17824 19669 17826
+ 19669 51
+ 1 20317
+ 410 51
+ 5 20319
= 20320 8
= 19740 20077
spec 15 19669 3125
spec 20322 51 20323
refl 20318
law 20325
subst 20321 20317 20314 20324 20326
spec 19913 51 19914
subst 20313 20318 20315 20327 20328
subst 20313 20315 20143 20316 20329
s 19873
= 1 20312
+ 19873 0
s 20333
+ 19877 0
s 20335
= 20336 193
add0 19873
law 20338
refl 20334
law 20340
subst 20337 20333 19873 20339 20341
addS 19873 0
law 20343
subst 20313 20334 20331 20342 20344
refl 20311
law 20346
subst 20332 20311 20331 20345 20347
= 19675 193
= 19674 1
* 302 1
* 8481 5
= 20352 1
+ 55 19669
+ 233 410
= 20355 20077
refl 20354
law 20357
subst 20356 55 1 10507 20358
spec 8822 1 20052
subst 20353 20354 19873 20359 20360
= 19674 64
refl 20305
law 20363
subst 20362 193 302 18942 20364
subst 20350 20351 19873 20361 20365
refl 20306
law 20367
subst 20349 20305 19873 20366 20368
subst 20310 20331 20311 20348 20369
subst 20310 20311 20143 20330 20370
refl 20307
law 20372
subst 20309 20306 20143 20371 20373
* 1 19675
= 19676 20375
s 193
= 13436 1
+ 302 51
+ 8481 51
= 20380 1
+ 51 18923
+ 51 18895
= 20383 302
refl 20382
law 20385
subst 20384 18923 302 18925 20386
spec 8484 51 18919
subst 20381 20382 20142 20387 20388
s 302
= 1 20380
+ 302 0
s 20392
+ 8481 0
s 20394
= 20395 193
add0 302
law 20397
refl 20393
law 20399
subst 20396 20392 302 20398 20400
addS 302 0
law 20402
subst 20381 20393 20390 20401 20403
refl 20379
law 20405
subst 20391 20379 20390 20404 20406
= 13436 193
refl 20377
law 20409
subst 20408 193 302 18942 20410
subst 20378 20390 20379 20407 20411
subst 20378 20379 20142 20389 20412
* 20377 20306
refl 20414
law 20415
subst 20376 20377 20142 20413 20416
subst 19677 20307 20144 20374 20417
subst 19677 20144 19685 20304 20418
subst 19677 19685 19688 20141 20419
subst 19672 193 5 19673 20420
mp 19665 19666 20421
intro 20422
mp 19662 3125 20423
intro 20424
gen 20425
mp 196 19656 20426
intro 20427
dne 20428
intro 20429
gen 20430
mp 418 19654 20431
intro 20432
spec 6566 1 6567
mp 315 20434 3125
mp 4240 20435 4282
intro 20436
mp 192 4294 20437
intro 20438
gen 20439
mp 409 20433 20440
intro 20441
imp 396 89
all 20443
= 15102 17
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
imp 687 20449
imp 20450 89
imp 20451 89
all 20452
imp 20453 89
* 193 5
spec 386 20455 3125
spec 20454 17 20456
imp 695 89
all 20458
imp 20459 89
spec 20458 1 3125
imp 15109 695
* 452 1
+ 20463 5
= 20464 583
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 12929 20469
imp 20470 89
imp 20471 12938
all 20472
= 389 590
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
imp 257 20478
imp 20479 89
= 590 259
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
imp 257 20485
imp 20486 89
imp 20480 20487
all 20488
all 20489
spec 400 112 3125
spec 20490 17 20491
spec 20473 5 20492
spec 20462 1 20493
mp 396 20494 3125
mp 266 20461 20495
intro 20496
mp 20460 3125 20497
intro 20498
gen 20499
mp 20444 20457 20500
intro 20501
dne 20502
gen 20503
gen 20504
gen 20505
mp 407 20442 20506
intro 20507
mp 395 3125 15248
intro 20509
dne 20510
mp 257 3125 20511
mp 393 3125 3125
intro 20513
intro 20514
mp 395 3125 20515
intro 20516
dne 20517
spec 535 1 3125
= 1 15261
subst 20520 389 127 3125 15269
subst 3866 389 259 15270 20521
mp 260 20519 20522
intro 20523
mp 537 3125 20524
intro 20525
gen 20526
mp 392 20518 20527
intro 20528
dne 20529
mp 263 20512 20530
intro 20531
intro 20532
gen 20533
gen 20534
gen 20535
gen 20536
mp 401 20508 20537
intro 20538
= 375 168
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 373 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 385 20549
all 20550
= 7 168
imp 20552 89
all 20553
imp 20554 89
+ 1403 5
= 20556 0
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 20555 20561
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
ind 385
+ 58 0
= 20568 0
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 306 20573
imp 20574 89
spec 20564 0 3125
mp 306 3125 18864
* 193 0
+ 20578 0
= 20579 0
spec 20570 0 3125
* 6 0
+ 20582 0
= 20583 1
mul0 193
law 20585
add0 20578
law 20587
subst 20584 20578 0 20586 20588
mp 20580 20581 20589
intro 20590
mp 20572 20577 20591
intro 20592
mp 20575 20576 20593
intro 20594
mp 20566 20567 20595
+ 642 5
= 20597 369
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
imp 6135 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
mp 379 3125 3125
intro 20608
intro 20609
mp 381 3125 20610
intro 20611
dne 20612
+ 7599 5
= 20614 632
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
imp 18065 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
= 6 369
imp 20625 89
= 5135 632
imp 20627 89
all 20628
imp 20629 89
+ 642 168
= 20631 369
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20630 20636
imp 20637 89
spec 20622 6 3125
imp 18894 89
imp 20640 5205
imp 11956 20641
spec 210 6 3125
spec 20642 369 20643
mp 14451 20644 3125
mp 20626 20645 3125
mp 20630 3125 20646
+ 374 6
= 20648 168
spec 20633 1 3125
+ 639 168
= 20651 1
s 375
s 15291
= 20654 193
refl 20653
law 20656
subst 20655 375 17 3125 20657
addS 374 5
law 20659
subst 20652 20653 168 20658 20660
mp 20649 20650 20661
intro 20662
mp 20635 20647 20663
intro 20664
mp 20638 20639 20665
intro 20666
mp 20624 3125 20667
intro 20668
+ 642 0
= 20670 369
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 7463 20675
imp 20676 89
spec 20622 0 3125
spec 306 112 3125
mp 7463 3125 20679
* 369 193
+ 20681 0
= 20682 168
spec 20672 193 3125
+ 15694 0
= 20685 1
+ 374 369
= 15539 1
+ 64 1
+ 64 168
= 20689 20690
= 1 632
= 1 168
refl 6
law 20694
subst 20693 6 369 3125 20695
refl 369
law 20697
subst 20692 369 6 20696 20698
+ 58 6
refl 20700
law 20701
subst 20691 6 369 20699 20702
subst 20688 20648 168 20661 20703
mulS 369 1
law 20705
add0 20681
law 20707
subst 20686 20681 20687 20706 20708
subst 20686 20687 168 20704 20709
mp 20683 20684 20710
intro 20711
mp 20674 20680 20712
intro 20713
mp 20677 20678 20714
intro 20715
mp 20624 3125 20716
intro 20717
mp 20626 20669 20718
intro 20719
dne 20720
mp 20624 3125 20721
intro 20722
gen 20723
mp 378 20613 20724
intro 20725
dne 20726
intro 20727
mp 381 3125 15430
intro 20729
dne 20730
mp 373 20728 20731
mp 20607 3125 20732
intro 20733
gen 20734
mp 384 3125 20735
intro 20736
dne 20737
intro 20738
gen 20739
mp 20551 20596 20740
gen 20741
mp 387 20539 20742
intro 20743
imp 5210 354
imp 315 20745
all 20746
imp 20747 358
imp 20748 89
imp 20749 89
imp 315 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 366 20755
all 20756
imp 4213 354
imp 315 20758
all 20759
imp 20760 200
imp 20761 89
imp 20762 89
imp 315 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
ind 366
= 59 168
imp 20770 89
all 20771
imp 20772 89
imp 4213 20773
imp 315 20774
all 20775
imp 102 89
imp 20776 20777
imp 20778 89
imp 20779 89
imp 306 20780
imp 20781 89
spec 20766 193 3125
= 302 0
imp 20784 89
all 20785
imp 20786 89
spec 181 0 3125
imp 108 315
imp 311 20789
all 20790
spec 125 51 3125
spec 20791 1 20792
spec 20790 0 20793
mp 315 20794 3125
mp 4213 20795 3125
mp 20787 20788 20796
intro 20797
dne 20798
intro 20799
intro 20800
gen 20801
mp 20776 3125 20802
mp 102 20803 15084
intro 20804
mp 20779 20577 20805
intro 20806
mp 20782 20783 20807
intro 20808
mp 20768 20769 20809
= 8 632
imp 20811 89
all 20812
imp 20813 89
imp 20814 354
imp 315 20815
all 20816
imp 706 89
imp 20817 20818
imp 20819 89
imp 20820 89
imp 315 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
* 5 168
= 302 20827
imp 20828 89
all 20829
imp 20830 89
* 17 369
= 59 20832
imp 20833 89
all 20834
imp 20835 89
imp 5210 20836
imp 315 20837
all 20838
= 113 20827
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 20839 20844
imp 20845 89
imp 20846 89
imp 20831 20847
imp 20848 89
spec 20824 20119 3125
= 302 168
imp 20851 89
all 20852
imp 20853 89
spec 322 1 3125
spec 321 6 20855
mp 315 20856 3125
spec 306 5 3125
mp 20854 20857 20858
mp 20831 3125 20859
imp 20693 89
= 70 112
imp 20862 89
all 20863
imp 20864 89
= 70 148
imp 20866 89
all 20867
imp 20868 89
imp 20865 20869
spec 335 1 3125
spec 334 5 20871
spec 20870 168 20872
imp 434 487
imp 315 20874
spec 20875 1 3125
mp 315 20876 3125
spec 337 17 18187
spec 209 168 15782
mp 5210 20879 3125
mp 20861 20880 3125
mp 373 20878 20881
mp 350 20877 20882
mp 354 20873 20883
mp 20836 3125 20884
intro 20885
= 64 20827
spec 20834 5 3125
= 3752 20832
subst 3908 1 168 3125 4028
* 1 369
= 374 20891
spec 66 168 3125
spec 20892 5 20893
subst 20889 168 1 20890 20894
mp 20887 20888 20895
intro 20896
mp 20836 3125 20897
intro 20898
mp 20861 20886 20899
intro 20900
dne 20901
intro 20902
intro 20903
gen 20904
mp 20839 3125 20905
= 8 20827
imp 20907 89
all 20908
imp 20909 89
spec 14253 1 14254
spec 15937 20119 20911
mp 121 20912 3125
spec 345 1 3125
spec 344 6 20914
mp 20854 20915 20858
mp 20910 20913 20916
mp 20843 20906 20917
intro 20918
mp 20846 20860 20919
intro 20920
mp 20849 20850 20921
intro 20922
intro 20923
mp 121 3125 3125
intro 20925
intro 20926
mp 359 3125 20927
intro 20928
dne 20929
mp 121 20924 20930
intro 20931
mp 357 3125 3125
intro 20933
intro 20934
mp 359 3125 20935
intro 20936
dne 20937
mp 357 20932 20938
intro 20939
mp 360 3125 3125
intro 20941
intro 20942
mp 362 3125 20943
intro 20944
dne 20945
mp 360 20940 20946
intro 20947
mp 362 3125 14412
intro 20949
dne 20950
mp 315 20948 20951
intro 20952
mp 363 20953 3125
mp 20826 3125 20954
intro 20955
gen 20956
mp 365 3125 20957
intro 20958
dne 20959
intro 20960
gen 20961
mp 20757 20810 20962
gen 20963
mp 368 20744 20964
intro 20965
+ 16451 1
= 20967 69
imp 20968 89
all 20969
imp 20970 89
= 25 16451
imp 20972 89
all 20973
imp 20974 89
= 113 17214
imp 20976 89
all 20977
imp 20978 89
+ 17214 1
= 20980 5
imp 20981 89
all 20982
imp 20983 89
imp 20984 121
imp 20979 20985
spec 15938 6535 15939
spec 20986 59 20987
= 5 6535
spec 15789 6535 15790
= 1 16451
refl 6535
law 20992
subst 20991 6535 5 16469 20993
mp 20989 20990 20994
mp 20975 20988 20995
= 20980 148
imp 20997 89
all 20998
imp 20999 89
imp 315 21000
imp 5871 21001
= 147 2689
imp 21003 89
all 21004
imp 21005 89
imp 108 21006
imp 5927 21007
all 21008
= 2139 112
imp 21010 89
all 21011
imp 21012 89
+ 3795 1
= 21014 148
imp 21015 89
all 21016
imp 21017 89
imp 108 21018
imp 21013 21019
all 21020
all 21021
spec 157 5 3125
spec 21022 5 21023
spec 21009 51 21024
spec 21002 1 21025
mp 6291 21026 14445
mp 315 21027 3125
mp 20971 20996 21028
intro 21029
gen 21030
gen 21031
mp 346 20966 21032
intro 21033
+ 18897 1
= 21035 18895
imp 21036 89
all 21037
imp 21038 89
= 8895 18
imp 21040 89
all 21041
imp 21042 89
imp 21043 15935
all 21044
spec 166 5 3125
spec 21045 1 21046
spec 164 51 21047
= 169 18895
imp 21049 89
all 21050
imp 21051 89
= 21035 168
imp 21053 89
all 21054
imp 21055 89
+ 17356 1
= 21057 369
imp 21058 89
all 21059
imp 21060 89
= 21057 5
imp 21062 89
all 21063
imp 21064 89
imp 11956 21065
imp 21061 21066
+ 16606 1
= 21068 17
imp 21069 89
all 21070
imp 21071 89
= 21068 5
imp 21073 89
all 21074
imp 21075 89
imp 108 21076
imp 21072 21077
all 21078
spec 125 18895 3125
spec 21079 6 21080
spec 21067 18923 21081
= 18895 6
imp 18899 21065
spec 110 18895 3125
spec 21084 6 21085
subst 20693 6 8481 18912 20695
subst 18899 8481 6 21087 18896
mp 21083 21086 21088
mp 21056 21082 21089
= 7 18895
imp 21091 89
all 21092
imp 21093 89
= 736 168
imp 21095 89
all 21096
imp 21097 89
imp 186 11956
imp 21098 21099
spec 11961 193 11962
spec 21100 18923 21101
mp 173 21102 3125
= 193 18923
imp 18922 186
spec 110 193 3125
spec 21105 18923 21106
subst 18926 18923 302 18925 18940
subst 18922 302 18923 21108 18942
mp 21104 21107 21109
mp 21094 21103 21110
mp 21052 21090 21111
mp 21039 21048 21112
intro 21113
gen 21114
gen 21115
mp 339 21034 21116
intro 21117
= 3770 419
imp 21119 89
all 21120
imp 21121 89
* 112 64
= 21123 69
spec 21120 64 3125
* 127 3742
= 21126 1
* 324 5
* 2689 17
= 21129 3752
refl 21128
law 21131
subst 21130 324 17 3125 21132
= 1 21129
spec 9811 1 9812
spec 17258 5 21135
subst 21134 21128 21123 21136 21132
subst 21127 21128 69 21133 21137
mp 21124 21125 21138
intro 21139
mp 21122 3125 21140
intro 21141
gen 21142
mp 327 3125 21143
intro 21144
dne 21145
intro 21146
gen 21147
gen 21148
gen 21149
mp 336 21118 21150
intro 21151
+ 18461 1
= 21153 69
imp 21154 89
all 21155
imp 21156 89
= 302 18461
imp 21158 89
all 21159
imp 21160 89
= 21153 5
imp 21162 89
all 21163
imp 21164 89
imp 21165 315
imp 21161 21166
spec 20791 18461 20792
spec 21167 59 21168
= 51 18461
= 51 1
imp 21171 315
spec 110 51 3125
spec 21172 18461 21173
= 1 18461
refl 18461
law 21176
subst 21175 18461 51 18476 21177
mp 21170 21174 21178
mp 21161 21169 21179
= 21153 148
imp 21181 89
all 21182
imp 21183 89
imp 315 21184
imp 564 21185
= 15995 2689
imp 21187 89
all 21188
imp 21189 89
imp 108 21190
imp 430 21191
all 21192
spec 16010 5 16011
spec 21193 51 21194
spec 21186 1 21195
mp 311 21196 3125
mp 315 21197 3125
mp 21157 21180 21198
intro 21199
intro 21200
gen 21201
gen 21202
mp 323 21152 21203
intro 21204
imp 97 306
spec 175 0 3125
spec 21206 1 21207
mp 97 21208 4246
gen 21209
mp 307 21205 21210
intro 21211
= 51 240
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 238 21217
imp 21218 89
= 51 259
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 257 21224
imp 21225 89
= 51 278
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 276 21231
imp 21232 89
imp 21226 21233
imp 251 21234
all 21235
all 21236
imp 21219 89
imp 21237 21238
imp 21239 89
imp 21240 89
imp 21219 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
spec 299 51 3125
s 18461
= 232 21248
imp 21249 89
all 21250
imp 21251 89
* 1 21248
+ 21253 51
= 51 21254
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 21252 21259
imp 21260 89
* 168 51
s 21262
= 7 21263
imp 21264 89
all 21265
imp 21266 89
* 1 21263
+ 21268 5
= 51 21269
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
imp 21267 21274
imp 21275 89
* 270 51
s 21277
= 269 21278
imp 21279 89
all 21280
imp 21281 89
* 1 21278
+ 21283 267
= 51 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21282 21289
imp 21290 89
imp 21276 21291
imp 251 21292
all 21293
all 21294
imp 21261 89
imp 21295 21296
imp 21297 89
imp 21298 89
imp 21261 21299
imp 21300 89
spec 21244 51 3125
+ 231 0
= 21303 21248
spec 21250 0 3125
= 21303 1
+ 51 51
= 1 21248
= 21248 1
= 1 21307
= 21307 1
+ 51 0
s 21312
= 21313 193
refl 21313
law 21315
subst 21314 21312 51 6143 21316
addS 51 0
law 21318
subst 21311 21313 231 21317 21319
refl 21307
law 21321
subst 21310 21307 231 21320 21322
= 21248 193
refl 21248
law 21325
subst 21324 18461 51 18476 21326
subst 21309 231 21307 21323 21327
subst 21308 21248 21307 21328 21326
+ 21307 0
add0 21307
law 21331
= 21303 18928
refl 21303
law 21334
subst 21333 231 21307 21323 21335
subst 21306 21330 21307 21332 21336
subst 21306 21307 21248 21329 21337
mp 21304 21305 21338
intro 21339
mp 21252 3125 21340
* 0 21248
+ 21342 51
= 51 21343
spec 21256 0 3125
= 1 21343
= 21343 1
+ 0 51
spec 3 51 3125
= 21343 18923
= 21342 1
* 0 21307
spec 49 21307 3125
= 21342 48
refl 21342
law 21355
subst 21354 21248 21307 21328 21356
subst 21351 21352 0 21353 21357
refl 21343
law 21359
subst 21350 21342 0 21358 21360
subst 21347 21348 51 21349 21361
subst 21346 21343 51 21362 21360
mp 21344 21345 21363
intro 21364
mp 21258 21341 21365
intro 21366
mp 21261 3125 21367
mp 21295 3125 14494
mp 21261 21369 21367
intro 21370
mp 21298 21368 21371
intro 21372
mp 21301 21302 21373
intro 21374
mp 21246 21247 21375
intro 21376
mp 301 21212 21377
intro 21378
imp 117 89
= 221 220
* 112 193
= 220 21382
imp 21383 5251
imp 1770 21384
= 21382 221
= 112 5
imp 21386 21387
imp 15935 21388
all 21389
spec 226 5 3125
spec 21390 17 21391
spec 21385 1 21392
imp 20818 434
spec 206 17 3125
spec 21394 5 21395
mp 21380 21396 3125
mp 446 21393 21397
* 112 6
= 1 21399
refl 220
law 21401
subst 21400 220 221 3125 21402
mp 21381 21398 21403
subst 3868 5 17 21404 3905
mp 37 3125 21405
intro 21406
= 21382 220
imp 21408 5249
imp 132 21409
* 127 193
= 21411 221
= 127 5
imp 21412 21413
imp 14250 21414
all 21415
spec 226 17 3125
spec 21416 5 21417
spec 21410 1 21418
mp 117 21419 3125
mp 222 21420 3125
mp 37 3125 21421
intro 21422
mp 21380 21407 21423
intro 21424
dne 21425
intro 21426
gen 21427
gen 21428
gen 21429
mp 230 21379 21430
intro 21431
= 20119 0
= 127 128
= 1 6362
refl 6329
law 21436
subst 21435 6329 112 17363 21437
subst 21434 0 1 4282 21438
subst 6643 113 17 3125 21439
intro 21440
= 20689 0
= 10067 0
imp 21443 191
spec 218 64 3125
spec 21444 1 21445
+ 3742 5
= 21447 1
= 1 20827
mulS 1 5
law 21450
refl 20119
law 21452
subst 21449 20119 20689 21451 21453
subst 21448 20119 0 3125 21454
mp 21442 21446 21455
mp 191 21441 21456
intro 21457
+ 21399 20119
+ 21399 0
= 21459 21460
+ 1 20827
= 21462 18928
= 20827 0
imp 21463 21464
+ 1 20832
= 21466 13
= 20832 5
imp 21467 21468
all 21469
spec 46 20119 3125
spec 21470 0 21471
spec 21465 21399 21472
* 127 168
+ 21474 20827
= 21475 1
* 113 6
* 8894 168
= 21478 1
* 17 6
* 112 168
= 21481 1
+ 21474 0
= 1 21483
add0 21399
law 21485
refl 21460
law 21487
subst 21484 21460 21399 21486 21488
= 1 21474
refl 21399
law 21491
subst 21490 21399 21480 3125 21492
subst 21482 21399 21460 21489 21493
* 1 168
= 21478 21495
refl 21477
law 21497
subst 21496 113 17 3125 21498
subst 21479 21480 21460 21494 21499
+ 9318 112
+ 64 21501
+ 1 21502
= 1 21478
* 14260 8481
+ 5 127
* 21506 18879
= 21507 1
+ 1 64
+ 21509 21501
+ 19154 1
+ 5 10067
= 21511 21512
spec 22 64 16398
spec 21513 21501 21514
* 1 8481
* 112 8481
+ 21516 21517
* 5 18879
* 127 18879
+ 21519 21520
= 21521 1
+ 21509 21517
+ 19154 21520
= 21524 21511
= 21520 1
+ 112 9318
spec 16824 9318 16825
+ 17214 148
* 127 51
+ 21530 146
= 21531 1
+ 112 148
+ 127 146
= 21534 128
refl 21533
law 21536
subst 21535 148 9318 17731 21537
= 21531 19464
spec 53 112 3125
refl 21529
law 21541
subst 21539 17214 112 21540 21542
subst 21532 21533 21527 21538 21543
* 127 302
+ 21530 3770
= 21545 21546
spec 19232 51 19233
spec 21547 5 21548
subst 21526 21529 21527 21544 21549
subst 21526 21527 21501 21528 21550
refl 21523
law 21552
subst 21525 21517 21501 21551 21553
+ 1 21520
= 21521 21555
= 21519 1
+ 52 64
+ 6535 3742
+ 1 3742
= 21559 21560
refl 21558
law 21562
subst 21561 52 1 6538 21563
spec 16511 5 16512
subst 21557 21558 21509 21564 21565
refl 21518
law 21567
subst 21556 21516 21509 21566 21568
subst 21522 21523 21510 21554 21569
* 21506 1
+ 59 3770
= 21571 21572
spec 79 112 16522
spec 21573 8481 21574
subst 21508 21518 21510 21570 21575
subst 21508 21510 21503 21515 21576
* 14260 6
* 21506 168
= 21579 21571
refl 21578
law 21581
subst 21580 6 8481 18912 21582
spec 16824 1 16825
subst 21496 113 14260 21584 21498
subst 21479 21578 21505 21583 21585
subst 21479 21505 21503 21577 21586
subst 21504 21477 21503 21587 21498
+ 21501 21509
+ 9362 127
+ 21590 19154
= 21591 1
+ 64 112
+ 1 21593
+ 9318 21594
+ 3742 127
+ 5 21596
+ 9362 21597
= 21598 1
+ 9318 21593
+ 1 21600
+ 9362 21596
+ 5 21602
= 21603 8
+ 9362 10067
+ 3742 18339
= 21605 21606
spec 19356 64 19357
spec 21607 112 21608
refl 21601
law 21610
subst 21604 21600 21502 21609 21611
spec 19356 1 19357
spec 18341 21593 21613
subst 21599 21601 21503 21612 21614
+ 112 21509
+ 9318 21616
+ 127 19154
+ 9362 21618
= 21619 18339
= 21618 1
+ 112 64
+ 1 21622
+ 127 3742
+ 5 21624
= 21625 8
spec 16824 64 16825
refl 21623
law 21628
subst 21626 21622 21593 21627 21629
spec 16845 64 16846
subst 21621 21623 21594 21630 21631
refl 21617
law 21633
subst 21620 21616 21594 21632 21634
+ 21590 1
+ 9362 128
= 21636 21637
+ 9320 5
+ 21639 1
= 21640 19352
all 21641
spec 23 9318 3125
spec 21642 112 21643
spec 21638 21509 21644
subst 21592 21617 21595 21635 21645
subst 21592 21595 21503 21615 21646
+ 21501 20119
+ 21590 20827
= 21649 21636
= 20827 1
= 20827 59
subst 21652 6 8481 18912 21453
subst 21651 21516 21509 21566 21653
refl 21648
law 21655
subst 21650 20119 21509 21654 21656
= 21475 21462
= 21474 1
= 21474 3770
subst 21660 6 8481 18912 21492
subst 21659 21517 21501 21551 21661
refl 21459
law 21663
subst 21658 21399 21501 21662 21664
subst 21476 21648 21589 21657 21665
subst 21476 21589 21503 21647 21666
subst 21476 21503 21477 21588 21667
subst 21476 21477 21460 21500 21668
mp 21461 21473 21669
mp 21433 21458 21670
mp 5249 3125 21671
intro 21672
gen 21673
mp 116 3125 21674
intro 21675
dne 21676
intro 21677
intro 21678
gen 21679
gen 21680
gen 21681
mp 227 21432 21682
intro 21683
+ 5 193
= 21685 0
= 193 0
imp 21686 21687
imp 217 21688
all 21689
= 18928 0
imp 21691 890
ind 217
mp 21692 21693 12791
= 9 0
nz 8
law 21696
s 18
= 21698 1
+ 17 6
= 1 21700
addS 5 1
law 21702
refl 21685
law 21704
subst 21701 21685 9 21703 21705
subst 21699 21685 0 3125 21706
mp 21695 21697 21707
intro 21708
dne 21709
intro 21710
intro 21711
gen 21712
mp 21690 21694 21713
gen 21714
mp 219 21684 21715
intro 21716
spec 13417 1 13418
mp 108 21718 3125
mp 187 21719 3125
mp 186 12797 21720
mp 204 21721 3125
mp 6286 12793 21722
intro 21723
dne 21724
intro 21725
intro 21726
gen 21727
gen 21728
mp 215 21717 21729
intro 21730
spec 1763 1 3125
= 5356 1
= 1 133
refl 135
law 21735
subst 21734 135 17 3125 21736
subst 5277 17 135 21737 5279
= 5356 128
+ 51 14260
+ 112 193
+ 127 6
= 1 21742
= 21742 1
+ 112 302
+ 127 8481
= 21746 1
+ 51 113
+ 51 8894
= 21749 302
refl 21748
law 21751
subst 21750 113 14260 21584 21752
+ 127 302
+ 51 128
= 21754 21755
spec 16836 51 16837
spec 21756 1 21757
subst 21747 21748 21740 21753 21758
= 21742 128
refl 21741
law 21761
subst 21760 193 302 18942 21762
subst 21744 21745 21740 21759 21763
subst 21743 21741 21740 21764 21762
+ 17169 1
+ 16584 5
= 21767 1
+ 16584 1
= 21769 21755
spec 8485 112 8486
spec 21770 1 21771
subst 21768 21748 21740 21753 21772
= 5356 13
refl 736
law 21775
subst 21774 369 17169 17373 21776
subst 21733 21766 21740 21773 21777
subst 21733 21740 21741 21765 21778
subst 21739 193 5 19673 21779
subst 21733 135 17 21738 21780
mp 1728 21732 21781
intro 21782
mp 1765 3125 21783
intro 21784
gen 21785
mp 196 4295 21786
intro 21787
dne 21788
mp 1731 3125 21789
intro 21790
= 112 113
= 1 6329
refl 6321
law 21794
subst 21793 6321 17 19302 21795
subst 21792 0 1 4282 21796
subst 5253 25 5 3125 21797
mp 37 3125 21798
intro 21799
dne 21800
mp 1731 3125 21801
intro 21802
mp 192 21791 21803
intro 21804
dne 21805
mp 1731 3125 21806
intro 21807
gen 21808
mp 107 3125 21809
intro 21810
dne 21811
intro 21812
intro 21813
gen 21814
gen 21815
mp 211 21731 21816
intro 21817
imp 1314 5144
all 21819
imp 206 21820
all 21821
imp 97 89
imp 21823 4213
all 21824
ind 206
mp 97 3125 4246
intro 21827
dne 21828
intro 21829
gen 21830
mp 21825 21826 21831
spec 175 1 3125
spec 174 17 21833
spec 21394 1 3125
= 633 6
imp 21836 89
all 21837
imp 21838 89
imp 706 21839
spec 175 17 3125
spec 21840 1 21841
mp 121 21842 3125
subst 5258 193 5 19673 21843
mp 1731 3125 21844
intro 21845
mp 358 21835 21846
mp 350 21834 21847
subst 20814 193 5 19673 21848
mp 4101 3125 21849
intro 21850
gen 21851
mp 196 4295 21852
intro 21853
dne 21854
mp 5144 3125 21855
intro 21856
spec 97 6 3125
subst 5210 0 1 4282 21858
mp 5144 3125 21859
intro 21860
mp 192 21857 21861
intro 21862
dne 21863
intro 21864
gen 21865
intro 21866
gen 21867
mp 21822 21832 21868
mp 207 21818 21869
intro 21870
imp 21687 89
= 6 193
imp 21873 89
all 21874
imp 21875 89
imp 21872 21876
imp 198 21877
all 21878
imp 890 89
= 0 193
imp 21881 89
all 21882
imp 21883 89
imp 21880 21884
ind 198
mp 890 3125 4249
intro 21887
dne 21888
intro 21889
mp 21885 21886 21890
= 193 193
spec 21874 1 3125
refl 193
law 21894
mp 21892 21893 21895
intro 21896
intro 21897
intro 21898
gen 21899
mp 21879 21891 21900
mp 199 21871 21901
intro 21902
spec 110 1 3125
spec 109 5 21904
subst 3868 5 1 3125 3905
mp 3908 21905 21906
mp 204 12798 21907
mp 6286 12793 21908
intro 21909
intro 21910
gen 21911
gen 21912
mp 190 21903 21913
intro 21914
nz 1
law 21916
= 21685 6319
+ 1 6
= 21919 18928
= 6 0
imp 21920 21921
+ 1 168
= 21923 13
= 168 5
imp 21924 21925
all 21926
spec 46 193 3125
spec 21927 0 21928
spec 21922 5 21929
= 21700 1
= 1 6321
refl 6319
law 21933
subst 21932 6319 5 6530 21934
subst 18878 5 6319 21935 3125
+ 17 8481
= 21937 1
+ 17 302
= 21939 18888
spec 16679 51 16680
spec 21940 1 21941
subst 21938 8483 18875 18886 21942
= 21700 25
subst 21944 193 302 18942 21705
subst 21931 17823 18875 21943 21945
subst 21931 18875 7 18917 21946
subst 21931 7 6319 21936 21947
mp 21918 21930 21948
mp 21687 21917 21949
mp 89 3125 21950
intro 21951
gen 21952
mp 179 3125 21953
intro 21954
dne 21955
intro 21956
gen 21957
mp 182 21915 21958
intro 21959
spec 21096 1 3125
+ 369 5
= 21962 193
= 1 135
refl 25
law 21965
subst 21964 25 5 3125 21966
subst 3868 5 25 21967 3905
= 21962 1
+ 51 42
s 25
s 135
= 1 21972
= 21972 1
+ 42 51
+ 5 112
+ 21976 51
= 21977 1
+ 1 18879
spec 17824 17 17826
+ 1 18897
+ 5 17356
= 21982 8
refl 21981
law 21984
subst 21983 18897 18879 19297 21985
+ 21976 1
= 21987 16677
spec 22 17 16398
spec 21988 51 21989
subst 21978 21981 21979 21986 21990
subst 21978 21979 21970 21980 21991
s 42
= 1 21977
+ 42 0
s 21995
+ 21976 0
s 21997
= 21998 193
add0 42
law 22000
refl 21996
law 22002
subst 21999 21995 42 22001 22003
addS 42 0
law 22005
subst 21978 21996 21993 22004 22006
refl 21975
law 22008
subst 21994 21975 21993 22007 22009
= 21972 193
spec 14261 1 14262
refl 21971
law 22013
subst 22011 25 42 22012 22014
subst 21974 21993 21975 22010 22015
subst 21974 21975 21970 21992 22016
subst 21973 21971 21970 22017 22014
+ 17169 5
= 22019 1
+ 51 135
= 22021 302
refl 18888
law 22023
subst 22022 25 42 22012 22024
= 21766 21748
spec 8485 17 8486
spec 22026 1 22027
subst 22020 18888 21970 22025 22028
= 21962 13
refl 169
law 22031
subst 22030 168 18879 19312 22032
subst 21969 18887 21970 22029 22033
subst 21969 21970 21971 22018 22034
subst 21963 25 5 21968 22035
mp 170 21961 22036
intro 22037
mp 21098 3125 22038
intro 22039
gen 22040
mp 107 3125 22041
intro 22042
dne 22043
intro 22044
gen 22045
gen 22046
mp 176 21960 22047
intro 22048
spec 130 1 3125
+ 113 5
= 22051 18
= 8895 113
= 8894 112
imp 22053 22054
= 13956 8
= 13955 5
imp 22056 22057
all 22058
spec 40 113 3125
spec 22059 17 22060
spec 22055 5 22061
+ 8894 17
= 22063 1
+ 1 21976
+ 133 5
= 1 22066
= 22066 1
+ 17 127
+ 22069 5
= 22070 1
+ 5 14260
spec 32 112 16695
+ 17 8894
= 22074 25
refl 16677
law 22076
subst 22075 113 14260 21584 22077
+ 22069 1
+ 17 128
= 22079 22080
spec 16357 112 16358
spec 22081 1 22082
subst 22071 16677 22072 22078 22083
subst 22071 22072 22065 22073 22084
= 22066 13
spec 16824 5 16825
refl 159
law 22088
subst 22086 135 21976 22087 22089
subst 22068 21987 22065 22085 22090
subst 22067 159 22065 22091 22089
+ 14260 5
+ 21506 17
= 22094 1
+ 1 135
+ 5 133
= 22097 8
refl 22096
law 22099
subst 22098 135 21976 22087 22100
+ 21506 1
= 22102 16844
spec 22 112 16398
spec 22103 5 22104
subst 22095 22096 22065 22101 22105
= 22063 42
refl 22051
law 22108
subst 22107 113 14260 21584 22109
subst 22064 22093 22065 22106 22110
subst 22064 22065 159 22092 22111
subst 22064 159 18 3125 22112
mp 22052 22062 22113
mp 114 22050 22114
intro 22115
mp 132 3125 22116
intro 22117
gen 22118
mp 162 3125 22119
intro 22120
dne 22121
intro 22122
gen 22123
gen 22124
gen 22125
mp 167 22049 22126
intro 22127
+ 9815 1
= 22129 146
imp 22130 89
all 22131
imp 22132 89
+ 9817 1
= 22134 9815
imp 22135 89
all 22136
imp 22137 89
+ 9318 3770
+ 9815 22139
= 22140 146
spec 22136 22139 3125
+ 9362 64
+ 9817 22143
= 22144 6672
= 1 16255
refl 546
law 22147
subst 22146 546 127 3125 22148
subst 11304 127 546 22149 11418
* 16255 5
+ 9362 22151
+ 9817 22152
* 16255 1
= 22153 22154
= 1 8894
refl 113
law 22157
subst 22156 113 17 3125 22158
subst 5277 17 113 22159 5279
= 22153 1
+ 9318 9320
+ 3750 22162
+ 64 22163
* 546 113
* 16255 8894
= 1 22166
= 22166 1
+ 5 435
* 22169 14260
+ 17 583
* 22171 21506
= 22172 1
+ 64 9318
+ 3750 9320
+ 22174 22175
+ 3742 9362
+ 7289 9335
+ 22177 22178
= 22179 1
+ 9318 22175
+ 64 22181
+ 9362 22178
+ 3742 22183
= 22184 10067
+ 9362 16329
+ 7289 18339
= 22186 22187
spec 19356 3750 19357
spec 22188 9320 22189
refl 22182
law 22191
subst 22185 22181 22163 22190 22192
+ 22177 1
= 22194 21606
spec 10970 9318 10971
spec 22195 22175 22196
subst 22180 22182 22164 22193 22197
* 5 14260
* 435 14260
+ 22199 22200
* 17 21506
* 583 21506
+ 22202 22203
= 22204 1
+ 22174 22200
+ 22177 22203
= 22207 22194
= 22203 1
+ 3557 9815
+ 3818 9817
= 22211 1
+ 3750 9815
+ 7289 9817
= 22214 16329
refl 22213
law 22216
subst 22215 9815 9320 9820 22217
+ 1 9817
= 22211 22219
refl 22210
law 22221
subst 22220 3557 3750 9864 22222
subst 22212 22213 22175 22218 22223
* 583 8
+ 3818 6636
= 22225 22226
spec 9935 1 9936
spec 22227 112 22228
subst 22209 22210 22175 22224 22229
refl 22206
law 22231
subst 22208 22200 22175 22230 22232
+ 1 22203
= 22204 22234
= 22202 1
+ 59 9318
+ 69 9362
= 22238 19176
refl 22237
law 22240
subst 22239 59 64 3755 22241
spec 72 112 10491
subst 22236 22237 22174 22242 22243
refl 22201
law 22245
subst 22235 22199 22174 22244 22246
subst 22205 22206 22176 22233 22247
* 22171 1
+ 70 6636
= 22249 22250
spec 10110 435 10111
spec 22251 14260 22252
subst 22173 22201 22176 22248 22253
subst 22173 22176 22164 22198 22254
* 22169 113
* 22171 8894
= 22257 22249
refl 22256
law 22259
subst 22258 113 14260 21584 22260
* 1 8894
= 22166 22262
spec 8586 5 8587
refl 22165
law 22265
subst 22263 546 22169 22264 22266
subst 22168 22256 22170 22261 22267
subst 22168 22170 22164 22255 22268
subst 22167 22165 22164 22269 22266
+ 3750 9318
+ 64 22271
+ 9320 22272
+ 7289 9362
+ 3742 22274
+ 9335 22275
= 22276 1
+ 9320 22271
+ 64 22278
+ 9335 22274
+ 3742 22280
= 22281 10067
= 22280 1
+ 9320 9318
+ 3750 22284
+ 9335 9362
+ 7289 22286
= 22287 16329
+ 9335 1
+ 1 9335
= 22289 22290
spec 15 9320 3125
spec 22291 9318 22292
refl 22285
law 22294
subst 22288 22284 22162 22293 22295
+ 9335 16329
+ 7289 22289
= 22297 22298
+ 9356 8
+ 9356 1
+ 5 22301
= 22300 22302
all 22303
spec 34 9320 3125
spec 22304 3750 22305
spec 22299 9318 22306
subst 22283 22285 22163 22296 22307
refl 22279
law 22309
subst 22282 22278 22163 22308 22310
+ 9335 10067
+ 3742 22289
= 22312 22313
spec 22304 64 22305
spec 22314 22271 22315
subst 22277 22279 22164 22311 22316
* 546 1
+ 9318 22318
+ 9320 22319
+ 9335 22152
= 22321 22289
= 22152 1
+ 64 3750
+ 9318 22324
+ 3742 7289
+ 9362 22326
= 22327 1
+ 9318 3750
+ 64 22329
+ 9362 7289
+ 3742 22331
= 22332 10067
spec 19177 3750 19178
refl 22330
law 22335
subst 22333 22329 22271 22334 22336
spec 21607 3750 21608
subst 22328 22330 22272 22337 22338
= 22152 18339
= 22151 1
* 22169 1
* 22171 5
= 22343 1
+ 59 3557
+ 69 3818
= 22346 1
+ 64 3557
+ 3742 3818
= 22349 10067
refl 22348
law 22351
subst 22350 3557 3750 9864 22352
= 22346 10505
refl 22345
law 22355
subst 22354 59 64 3755 22356
subst 22347 22348 22324 22353 22357
spec 22251 1 22252
subst 22344 22345 22324 22358 22359
= 22151 64
refl 22318
law 22362
subst 22361 546 22169 22264 22363
subst 22341 22342 22324 22360 22364
refl 22319
law 22366
subst 22340 22318 22324 22365 22367
subst 22323 22325 22272 22339 22368
refl 22320
law 22370
subst 22322 22319 22272 22369 22371
+ 1 22152
= 22153 22373
+ 9815 22319
refl 22375
law 22376
subst 22374 9815 9320 9820 22377
subst 22161 22320 22273 22372 22378
subst 22161 22273 22164 22317 22379
subst 22161 22164 22165 22270 22380
subst 22155 113 17 22160 22381
subst 22145 546 127 22150 22382
mp 22141 22142 22383
intro 22384
mp 22138 3125 22385
intro 22386
gen 22387
mp 116 3125 22388
intro 22389
dne 22390
mp 22133 3125 22391
intro 22392
gen 22393
mp 131 3125 22394
intro 22395
dne 22396
intro 22397
intro 22398
gen 22399
gen 22400
gen 22401
gen 22402
mp 158 22128 22403
intro 22404
+ 1033 1
= 22406 133
imp 22407 89
all 22408
imp 22409 89
+ 4772 1
= 22411 1033
imp 22412 89
all 22413
imp 22414 89
+ 1033 8
= 22416 133
spec 22413 8 3125
+ 4772 18
= 22419 14260
+ 16255 1
= 22419 22421
= 22419 1
+ 112 435
+ 5 22424
+ 1 22425
+ 546 113
+ 16255 8894
= 1 22428
= 22428 1
+ 22169 14260
+ 22171 21506
= 22432 1
+ 1 22424
+ 5 22434
spec 32 22424 16695
+ 435 14260
+ 5 22437
+ 583 21506
+ 17 22439
= 22440 25
= 22439 1
+ 1 1033
+ 5 4772
= 22444 8
spec 8586 112 8587
refl 22443
law 22447
subst 22445 1033 22424 22446 22448
+ 583 8
+ 5 1104
= 22450 22451
spec 8447 1 8448
spec 22452 112 22453
subst 22442 22443 22434 22449 22454
refl 22438
law 22456
subst 22441 22437 22434 22455 22457
+ 22171 1
+ 17 1104
= 22459 22460
spec 16357 435 16358
spec 22461 14260 22462
subst 22433 22438 22435 22458 22463
subst 22433 22435 22426 22436 22464
+ 22169 113
+ 22171 8894
= 22467 22459
refl 22466
law 22469
subst 22468 113 14260 21584 22470
+ 1 8894
= 22428 22472
refl 22427
law 22474
subst 22473 546 22169 22264 22475
subst 22430 22466 22431 22471 22476
subst 22430 22431 22426 22465 22477
subst 22429 22427 22426 22478 22475
+ 22424 13
+ 127 583
+ 22481 16407
= 22482 1
+ 1 22169
+ 112 22484
+ 5 22171
+ 127 22486
= 22487 1
+ 112 22169
+ 1 22489
+ 127 22171
+ 5 22491
= 22492 8
+ 127 25
= 22494 22080
spec 16836 5 16837
spec 22495 435 22496
refl 22490
law 22498
subst 22493 22489 22425 22497 22499
spec 16845 22169 16846
subst 22488 22490 22426 22500 22501
+ 435 13
+ 112 22503
+ 583 16407
+ 127 22505
= 22506 128
= 22505 1
+ 1 546
+ 5 16255
= 22510 8
refl 22509
law 22512
subst 22511 546 22169 22264 22513
spec 22452 5 22453
subst 22508 22509 22484 22514 22515
refl 22504
law 22517
subst 22507 22503 22484 22516 22518
+ 22481 1
+ 127 1104
= 22520 22521
+ 546 1
= 22523 16833
all 22524
spec 23 112 3125
spec 22525 435 22526
spec 22522 13 22527
subst 22483 22504 22485 22519 22528
subst 22483 22485 22426 22502 22529
+ 22424 8
+ 22481 18
= 22532 22520
refl 22531
law 22534
subst 22533 8 13 16637 22535
+ 1 18
= 22419 22537
refl 22416
law 22539
subst 22538 1033 22424 22446 22540
subst 22423 22531 22480 22536 22541
subst 22423 22480 22426 22530 22542
subst 22423 22426 22427 22479 22543
subst 22422 113 17 22160 22544
subst 22420 546 127 22150 22545
mp 22417 22418 22546
intro 22547
mp 22415 3125 22548
intro 22549
gen 22550
mp 116 3125 22551
intro 22552
dne 22553
mp 22410 3125 22554
intro 22555
gen 22556
mp 131 3125 22557
intro 22558
dne 22559
intro 22560
intro 22561
gen 22562
gen 22563
gen 22564
gen 22565
mp 145 22405 22566
intro 22567
= 8896 17
spec 21011 8 3125
+ 435 18
= 22571 1
= 22571 13
= 1 13955
subst 22574 8894 112 3125 14084
subst 3561 112 8894 22575 3729
+ 1 21506
+ 13955 5
= 1 22578
= 22578 1
+ 14257 5
= 22581 1
+ 5 11394
spec 32 127 16695
+ 17 546
= 22585 25
spec 10950 1 10951
refl 16844
law 22588
subst 22586 128 11394 22587 22589
+ 14257 1
+ 17 2139
= 22591 22592
spec 16357 127 16358
spec 22593 1 22594
subst 22582 16844 22583 22590 22595
subst 22582 22583 22577 22584 22596
= 22578 13
spec 10950 5 10951
refl 8895
law 22600
subst 22598 8894 21506 22599 22601
subst 22580 22102 22577 22597 22602
subst 22579 8895 22577 22603 22601
+ 127 13
+ 435 16407
= 22606 1
+ 5 13955
= 22608 8
refl 22472
law 22610
subst 22609 8894 21506 22599 22611
all 22452
spec 34 127 3125
spec 22613 1 22614
spec 16835 5 22615
subst 22607 22472 22577 22612 22616
= 22571 2139
refl 8896
law 22619
subst 22618 8 13 16637 22620
subst 22572 22605 22577 22617 22621
subst 22572 22577 8895 22604 22622
subst 22573 8894 112 22576 22623
subst 22572 113 17 22160 22624
mp 22569 22570 22625
intro 22626
mp 21013 3125 22627
intro 22628
gen 22629
mp 116 3125 22630
intro 22631
dne 22632
mp 15935 3125 22633
intro 22634
gen 22635
mp 116 3125 22636
intro 22637
dne 22638
intro 22639
intro 22640
gen 22641
gen 22642
gen 22643
mp 126 22568 22644
intro 22645
= 6319 1
spec 106 0 3125
= 6321 1
subst 22649 5 1 3125 6530
mp 22647 22648 22650
intro 22651
intro 22652
gen 22653
gen 22654
mp 111 22646 22655
intro 22656
= 18923 193
spec 100 51 3125
= 1 6
subst 22660 193 302 18942 21895
subst 18927 302 193 22661 18925
mp 22658 22659 22662
intro 22663
gen 22664
mp 103 22657 22665
intro 22666
spec 95 1 3125
spec 3 1 3125
mp 3 22668 22669
intro 22670
gen 22671
mp 98 22667 22672
intro 22673
= 18928 1
spec 90 0 3125
mp 22675 22676 18932
intro 22677
gen 22678
mp 93 22674 22679
intro 22680
* 69 193
* 17 221
= 22682 22683
imp 84 22684
all 22685
* 1 0
* 5 22687
= 1000 22688
ind 84
* 69 0
= 22691 1
* 5 0
* 17 0
= 22694 70
= 1 22693
mul0 1
law 22697
refl 22687
law 22699
subst 22696 22687 0 22698 22700
refl 22693
law 22702
subst 22695 0 22687 22701 22703
= 1 22694
mul0 5
law 22706
subst 22705 22693 0 22707 22703
subst 4240 22693 22688 22704 22708
mul0 59
law 22710
subst 22692 0 22688 22709 22711
mp 22689 22690 22712
* 419 6
= 22714 1
+ 82 69
* 419 5
+ 22717 419
= 22718 1
+ 83 69
+ 19597 419
= 22721 1
+ 59 5
* 17 22723
+ 69 17
* 112 22725
= 22726 324
= 1 21480
mulS 5 1
law 22729
refl 221
law 22731
subst 22728 221 22723 22730 22732
refl 22724
law 22734
subst 22727 22723 221 22733 22735
= 1 22726
+ 69 1
* 112 22738
+ 19597 324
= 22739 22740
spec 17227 59 17228
spec 22741 5 22742
subst 22737 22724 22720 22743 22735
subst 22722 22724 22683 22736 22744
= 22718 18685
refl 22716
law 22747
subst 22746 82 83 3125 22748
subst 22719 22720 22683 22745 22749
mulS 69 1
law 22751
subst 22715 22716 22683 22750 22752
intro 22753
gen 22754
mp 22686 22713 22755
gen 22756
gen 22757
mp 87 22681 22758
intro 22759
* 7535 5
= 22761 1
* 1 18
* 5 7535
= 22764 1
+ 3752 64
+ 9318 3742
= 22767 1
+ 70 64
+ 148 3742
+ 148 1
= 22770 22771
spec 66 1 3125
spec 65 5 22773
refl 22769
law 22775
subst 22772 64 59 22774 22776
= 22767 21560
spec 65 17 22773
refl 22766
law 22780
subst 22778 3752 70 22779 22781
subst 22768 22769 77 22777 22782
* 5 113
+ 9318 59
= 22784 22785
spec 73 17 16497
spec 22786 5 22787
subst 22765 22766 77 22783 22788
* 7535 1
* 1 7535
= 22790 22791
spec 66 18 3125
spec 22792 1 22793
subst 22762 22763 77 22789 22794
gen 22795
gen 22796
gen 22797
mp 81 22760 22798
intro 22799
* 17 21685
+ 69 220
= 22801 22802
imp 72 22803
all 22804
* 5 18928
+ 59 22693
= 22806 22807
ind 72
* 17 6319
= 22810 1
+ 59 0
+ 69 0
= 22813 22738
refl 22812
law 22815
subst 22814 0 22693 22708 22816
= 1 22813
add0 59
law 22819
subst 22818 22812 59 22820 22816
subst 2312 22812 22807 22817 22821
= 22810 70
refl 22806
law 22824
subst 22823 18928 1 18932 22825
subst 22811 59 22807 22822 22826
mp 22808 22809 22827
* 112 21700
= 22829 1
* 17 9
* 112 21698
= 22832 1
+ 68 17
* 112 18
+ 22835 112
= 22836 1
+ 71 17
+ 419 148
+ 22839 112
= 22840 1
+ 70 17
+ 69 22842
+ 148 112
+ 419 22844
+ 419 1
= 22845 22846
mulS 17 1
law 22848
subst 21400 220 22842 22849 21402
refl 22843
law 22851
subst 22847 22842 220 22850 22852
+ 22839 1
+ 419 22771
= 22854 22855
+ 3191 5
+ 22857 1
+ 3191 8
= 22858 22859
all 22860
spec 23 69 3125
spec 22861 70 22862
spec 22856 17 22863
subst 22841 22843 22802 22853 22864
= 22836 14260
refl 22834
law 22867
subst 22866 68 71 3125 22868
subst 22837 22838 22802 22865 22869
mulS 17 8
law 22871
subst 22833 22834 22802 22870 22872
= 22829 324
refl 22801
law 22875
subst 22874 21685 9 21703 22876
subst 22830 22831 22802 22873 22877
intro 22878
gen 22879
mp 22805 22828 22880
gen 22881
gen 22882
mp 75 22800 22883
intro 22884
= 221 20455
imp 65 22886
all 22887
= 22687 48
ind 65
= 22693 1
* 0 5
= 1 22892
spec 49 1 3125
refl 48
law 22895
subst 22893 48 0 22894 22896
subst 22891 0 48 22897 22698
mp 22889 22890 22898
= 21480 1
= 22725 1
+ 64 5
= 1 13433
spec 62 1 3125
spec 61 5 22904
refl 20455
law 22906
subst 22903 20455 22902 22905 22907
= 22725 42
refl 22723
law 22910
subst 22909 59 64 3125 22911
subst 22901 22902 20455 22908 22912
subst 22900 22723 20455 22913 22730
intro 22914
gen 22915
mp 22888 22899 22916
gen 22917
mp 67 22885 22918
intro 22919
* 6 193
+ 221 193
= 22921 22922
imp 61 22923
all 22924
+ 22687 0
= 20578 22926
ind 61
= 20582 1
+ 22693 0
= 1 22930
add0 22687
law 22932
refl 22926
law 22934
subst 22931 22926 22687 22933 22935
subst 4240 22687 22926 22936 22701
subst 22929 0 22926 22937 20586
mp 22927 22928 22938
* 168 6
= 22940 1
+ 267 168
= 22942 1
+ 60 6
+ 69 5
+ 22945 168
= 22946 1
+ 60 5
s 22948
+ 22945 17
s 22950
= 22951 1
+ 22723 1
s 22953
+ 22725 5
s 22955
= 22956 1
+ 22723 193
+ 22725 6
= 22959 21919
refl 22958
law 22961
subst 22960 22723 221 22733 22962
= 1 22959
addS 22723 1
law 22965
subst 22964 22958 22954 22966 22962
subst 22957 22958 22922 22963 22967
= 22951 193
+ 22945 1
+ 22738 5
= 22970 22971
+ 516 1
+ 22846 5
= 22973 22974
all 22975
spec 29 59 3125
spec 22976 1 22977
spec 22972 5 22978
refl 22949
law 22980
subst 22969 22948 22953 22979 22981
subst 22952 22954 22922 22968 22982
addS 60 5
law 22984
subst 22947 22949 22922 22983 22985
= 22942 21923
subst 22987 58 60 3125 20702
subst 22943 22944 22922 22986 22988
mulS 6 1
law 22990
subst 22941 20700 22922 22989 22991
intro 22992
gen 22993
mp 22925 22939 22994
gen 22995
mp 63 22920 22996
intro 22997
* 51 193
= 22999 193
imp 56 23000
all 23001
* 51 0
= 23003 0
ind 56
mul0 51
law 23006
mp 23004 23005 23007
* 51 6
= 23009 1
+ 55 51
+ 233 51
= 23012 1
+ 55 0
s 23014
+ 233 0
s 23016
= 23017 1
s 55
= 234 193
refl 23019
law 23021
subst 23020 55 1 3125 23022
= 23017 193
add0 55
law 23025
refl 23015
law 23027
subst 23024 23014 55 23026 23028
subst 23018 23019 193 23023 23029
addS 55 0
law 23031
subst 23013 23015 193 23030 23032
mulS 51 1
law 23034
subst 23010 23011 193 23033 23035
intro 23036
gen 23037
mp 23002 23008 23038
mp 57 22998 23039
intro 23040
= 6535 1
+ 22687 1
+ 22693 5
= 23044 1
= 23044 13
refl 23043
law 23047
subst 23046 22687 0 22698 23048
subst 23045 2 1 22669 23049
mulS 1 0
law 23051
subst 23042 23043 1 23050 23052
gen 23053
mp 54 23041 23054
intro 23055
* 0 193
= 23057 0
imp 49 23058
all 23059
* 0 0
= 23061 0
ind 49
mul0 0
law 23064
mp 23062 23063 23065
* 0 6
= 23067 1
+ 48 0
+ 22892 0
= 23070 1
add0 48
law 23072
subst 23071 48 0 3125 23073
mulS 0 1
law 23075
subst 23068 23069 0 23074 23076
intro 23077
gen 23078
mp 23060 23066 23079
mp 50 23056 23080
intro 23081
= 113 25
imp 23083 5249
= 128 8
imp 23085 21413
all 23086
spec 40 17 3125
spec 23087 5 23088
spec 23084 1 23089
= 135 1
= 21976 1
spec 14 5 18924
subst 23092 13 8 23093 3125
subst 23091 42 8 23094 22012
mp 36 23090 23095
intro 23096
gen 23097
gen 23098
gen 23099
mp 47 23082 23100
intro 23101
+ 17 193
= 23103 21685
imp 23104 37
imp 38 23105
all 23106
= 6319 18928
imp 23108 104
ind 38
subst 22649 18928 1 18932 3125
subst 3893 6319 1 23111 21935
intro 23112
mp 23109 23110 23113
= 21971 9
inj 25 8
law 23116
+ 112 6
= 23118 1
subst 23119 21685 9 21703 3125
= 1 23118
addS 17 1
law 23122
refl 23103
law 23124
subst 23121 23103 21971 23123 23125
subst 21974 23103 9 23120 23126
mp 23115 23117 23127
mp 36 3125 23128
intro 23129
intro 23130
gen 23131
mp 23107 23114 23132
gen 23133
gen 23134
mp 41 23102 23135
intro 23136
+ 112 18
= 23138 1
+ 7535 5
= 23140 1
+ 16407 1
+ 17 112
+ 23143 1
= 23144 17088
spec 16357 17 16358
spec 23145 1 23146
= 23140 13
spec 14261 5 14262
refl 19
law 23150
subst 23148 18 16407 23149 23151
subst 23141 23142 31 23147 23152
= 1 23140
+ 7535 1
= 23155 17087
spec 8898 5 8899
spec 23156 1 23157
subst 23154 19 20 23158 23151
subst 23139 19 31 23153 23159
gen 23160
gen 23161
gen 23162
mp 35 23137 23163
intro 23164
+ 17 13
+ 135 17
= 1 23167
spec 8898 1 8899
spec 16356 5 23169
refl 26
law 23171
subst 23168 26 23166 23170 23172
= 23138 113
refl 20
law 23175
subst 23174 8 13 16637 23176
subst 23139 23166 26 23173 23177
subst 23141 20 26 23178 23158
gen 23179
gen 23180
gen 23181
mp 30 23165 23182
intro 23183
+ 18 193
+ 17 21685
= 23185 23186
imp 21 23187
all 23188
+ 8 0
+ 5 18928
= 23190 23191
ind 21
+ 18 0
= 23194 1
= 18 25
= 1 6319
refl 18928
law 23198
subst 23197 18928 1 18932 23199
subst 23196 1 18928 23200 6147
add0 8
law 23202
subst 23195 8 23191 23201 23203
mp 23192 23193 23204
+ 7535 6
= 23206 1
s 19
s 23140
= 23209 1
s 20
s 23138
= 23212 1
+ 17 9
+ 112 21698
= 23215 113
refl 23214
law 23217
subst 23216 9 21685 21706 23218
= 1 23215
addS 17 8
law 23221
subst 23220 23214 23211 23222 23218
subst 23213 23214 23186 23219 23223
= 23209 193
refl 23208
law 23226
subst 23225 19 20 3125 23227
subst 23210 23211 23186 23224 23228
addS 18 1
law 23230
subst 23207 23208 23186 23229 23231
intro 23232
gen 23233
mp 23189 23205 23234
gen 23235
gen 23236
mp 24 23184 23237
intro 23238
= 21685 18870
imp 14 23240
all 23241
= 18928 2
ind 14
= 1 12389
refl 2
law 23246
subst 23245 2 1 22669 23247
subst 22647 1 2 23248 18932
mp 23243 23244 23249
s 13
= 1 18873
spec 11 1 3125
spec 10 5 23253
subst 23252 18870 23251 23254 18944
= 21698 193
refl 9
law 23257
subst 23256 8 13 3125 23258
subst 21699 23251 18870 23255 23259
subst 21931 9 18870 23260 21703
intro 23261
gen 23262
mp 23242 23250 23263
gen 23264
mp 16 23239 23265
intro 23266
+ 6 193
s 21685
= 23268 23269
imp 10 23270
all 23271
+ 193 0
= 23273 18929
ind 10
+ 6 0
= 23276 1
subst 21873 1 18928 23200 21895
add0 193
law 23279
subst 23277 193 18929 23278 23280
mp 23274 23275 23281
+ 168 6
= 23283 1
s 7
s 18876
= 23286 1
s 9
s 21698
= 23289 193
refl 23288
law 23291
subst 23290 9 21685 21706 23292
= 23286 193
refl 23285
law 23295
subst 23294 7 9 3125 23296
subst 23287 23288 23269 23293 23297
addS 6 1
law 23299
subst 23284 23285 23269 23298 23300
intro 23301
gen 23302
mp 23272 23282 23303
gen 23304
mp 12 23267 23305
intro 23306
+ 0 193
= 23308 193
imp 3 23309
all 23310
+ 0 0
= 23312 0
ind 3
mp 23313 23314 6221
+ 0 6
= 23316 1
s 2
s 12389
= 23319 193
refl 23318
law 23321
subst 23320 2 1 3125 23322
addS 0 1
law 23324
subst 23317 23318 193 23323 23325
intro 23326
gen 23327
mp 23311 23315 23328
mp 4 23307 23329"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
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
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n3 * n4) = n5)))))))))))) :=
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
