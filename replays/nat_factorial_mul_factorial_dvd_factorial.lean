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
z
s 9
s 10
+ 11 1
* 10 0
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 3 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 3
+ 28 1
v n9
= 29 30
imp 31 5
all 32
imp 33 5
s 0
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
+ 45 0
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 28 0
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
v n6
s 77
+ 78 1
v n7
s 80
* 81 0
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 77
= 3 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 76 97
imp 98 5
imp 99 5
imp 27 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n5
+ 109 1
= 110 77
imp 111 5
all 112
imp 113 5
+ 44 3
= 115 109
imp 114 116
+ 77 1
= 118 109
imp 119 5
all 120
imp 121 5
= 3 9
imp 122 123
imp 124 5
imp 117 125
imp 126 5
= 29 80
imp 128 5
all 129
imp 130 5
imp 131 73
all 132
all 133
s 44
+ 135 1
s 109
* 137 0
s 138
= 136 139
imp 140 5
all 141
imp 142 5
* 1 139
+ 144 44
= 3 145
imp 146 5
all 147
imp 148 5
imp 149 5
imp 143 150
imp 151 5
imp 152 5
imp 134 153
imp 154 5
imp 155 5
imp 27 156
imp 157 5
imp 158 5
all 159
imp 160 5
imp 161 5
all 162
imp 163 5
v n10
= 29 165
imp 166 5
all 167
imp 168 5
imp 169 73
all 170
all 171
s 37
+ 173 1
v n8
s 175
* 176 0
s 177
= 174 178
imp 179 5
all 180
imp 181 5
* 1 178
+ 183 37
= 3 184
imp 185 5
all 186
imp 187 5
imp 188 5
imp 182 189
imp 190 5
imp 191 5
imp 172 192
imp 193 5
imp 194 5
imp 27 195
imp 196 5
imp 197 5
all 198
imp 199 5
imp 200 5
all 201
imp 202 5
* 44 3
* 204 1
= 205 0
imp 206 5
all 207
imp 208 5
imp 203 209
imp 164 210
imp 127 211
imp 108 212
all 213
all 214
all 215
all 216
imp 8 217
all 218
all 219"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
imp 2067 89
all 2068
+ 299 1
= 2070 17
imp 2071 89
all 2072
imp 2073 89
imp 2074 191
= 25 298
imp 2076 89
all 2077
imp 2078 89
= 1033 1035
v n16
= 169 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 292
all 2086
all 2087
s 1148
* 2089 5
s 2090
= 297 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 234
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2088 2105
imp 2106 89
imp 2107 89
imp 252 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 1735
imp 2117 89
imp 2118 89
imp 2080 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2079 2133
imp 2134 89
imp 2075 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
hyp
spec 2041 234 2141
spec 2140 127 2142
* 234 112
* 2144 1
= 2145 17
imp 2146 89
all 2147
imp 2148 89
* 146 1
= 2150 5
spec 2147 1 2141
= 297 378
imp 2153 89
all 2154
imp 2155 89
+ 383 234
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 89
imp 372 2165
imp 2166 89
imp 2167 89
imp 252 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
= 1097 301
imp 2177 89
all 2178
imp 2179 89
+ 306 337
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 295 2189
imp 2190 89
imp 2191 89
imp 252 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
= 2070 337
imp 2201 89
all 2202
imp 2203 89
imp 2204 1461
+ 337 1
= 2206 298
imp 2207 89
all 2208
imp 2209 89
+ 253 112
= 2211 1035
= 336 1122
imp 2213 89
all 2214
imp 2215 89
+ 1127 127
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
imp 2224 89
imp 1118 2225
imp 2226 89
imp 2227 89
imp 252 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 1544
imp 2237 89
imp 2238 89
imp 2116 2239
imp 2240 89
imp 2241 89
imp 2212 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2210 2256
imp 2257 89
imp 2205 2258
imp 2259 89
+ 375 127
= 2261 337
= 2070 1045
imp 2263 89
all 2264
imp 2265 89
+ 1050 298
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 89
imp 1042 2275
imp 2276 89
imp 2277 89
imp 252 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 374 340
imp 2287 89
all 2288
imp 2289 89
+ 345 112
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
imp 2298 89
imp 334 2299
imp 2300 89
imp 2301 89
imp 252 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
* 234 1
* 2311 5
= 2312 17
imp 2310 2313
imp 2286 2314
imp 1796 2315
imp 2262 2316
imp 2260 2317
+ 1043 1
= 2319 298
imp 2320 89
all 2321
imp 2322 89
= 17 0
imp 2323 2324
+ 298 1
= 2326 327
imp 2327 89
all 2328
imp 2329 89
+ 1035 112
= 2331 1156
v n17
= 169 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 292
all 2338
all 2339
s 1111
* 2341 5
s 2342
= 297 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 234
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2340 2357
imp 2358 89
imp 2359 89
imp 252 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 336 2091
imp 2369 89
all 2370
imp 2371 89
+ 2096 127
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
imp 2380 89
imp 2088 2381
imp 2382 89
imp 2383 89
imp 252 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
* 59 375
= 2393 17
imp 2394 89
imp 403 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 2368 2401
imp 2402 89
imp 2403 89
imp 2332 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2330 2418
imp 2419 89
imp 2325 2420
imp 2421 89
+ 337 234
= 2423 298
+ 376 1
= 2425 1478
imp 2426 89
all 2427
imp 2428 89
+ 1483 375
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 1475 2438
imp 2439 89
imp 2440 89
imp 252 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
= 374 301
imp 2450 89
all 2451
imp 2452 89
+ 306 112
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 295 2462
imp 2463 89
imp 2464 89
imp 252 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
* 59 17
= 2474 112
imp 2473 2475
imp 1538 2476
imp 2449 2477
imp 2424 2478
imp 2422 2479
all 2480
+ 1511 1
= 2482 327
imp 2483 89
all 2484
imp 2485 89
= 112 0
imp 2486 2487
+ 327 1
= 2489 253
imp 2490 89
all 2491
imp 2492 89
+ 1156 112
= 2494 1119
v n18
= 169 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 292
all 2501
all 2502
s 2081
* 2504 5
s 2505
= 297 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 234
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
imp 2503 2520
imp 2521 89
imp 2522 89
imp 252 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
= 336 2343
imp 2532 89
all 2533
imp 2534 89
+ 2348 127
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2535 2541
imp 2542 89
imp 2543 89
imp 2340 2544
imp 2545 89
imp 2546 89
imp 252 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
* 59 337
= 2556 17
imp 2557 89
imp 403 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 89
imp 2531 2564
imp 2565 89
imp 2566 89
imp 2495 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2493 2581
imp 2582 89
imp 2488 2583
imp 2584 89
+ 298 375
= 2586 327
= 297 1159
imp 2588 89
all 2589
imp 2590 89
+ 1164 234
= 17 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
imp 2599 89
imp 1155 2600
imp 2601 89
imp 2602 89
imp 252 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
= 336 1478
imp 2612 89
all 2613
imp 2614 89
+ 1483 127
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 1475 2624
imp 2625 89
imp 2626 89
imp 252 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
= 374 1045
imp 2636 89
all 2637
imp 2638 89
+ 1050 112
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1042 2648
imp 2649 89
imp 2650 89
imp 252 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
* 59 112
= 2660 17
imp 2659 2661
imp 2635 2662
imp 2611 2663
imp 2587 2664
imp 2585 2665
all 2666
all 2667
+ 1476 1
= 2669 253
imp 2670 89
all 2671
imp 2672 89
imp 2673 1102
+ 253 1
= 2675 1035
imp 2676 89
all 2677
imp 2678 89
+ 1119 112
= 2680 1148
v n19
= 169 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 292
all 2687
all 2688
s 2333
* 2690 5
s 2691
= 297 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 234
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2689 2706
imp 2707 89
imp 2708 89
imp 252 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
= 336 2506
imp 2718 89
all 2719
imp 2720 89
+ 2511 127
= 17 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 89
imp 2503 2730
imp 2731 89
imp 2732 89
imp 252 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 1190
imp 2742 89
imp 2743 89
imp 2717 2744
imp 2745 89
imp 2746 89
imp 2681 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2679 2761
imp 2762 89
imp 2674 2763
imp 2764 89
imp 1184 1443
imp 1147 2766
imp 1110 2767
imp 2765 2768
all 2769
all 2770
all 2771
+ 1157 1
= 2773 1035
imp 2774 89
all 2775
imp 2776 89
imp 2777 1102
+ 1035 1
= 2779 1156
imp 2780 89
all 2781
imp 2782 89
+ 1148 112
= 2784 1111
v n20
= 169 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 292
all 2791
all 2792
s 2496
* 2794 5
s 2795
= 297 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 234
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2793 2810
imp 2811 89
imp 2812 89
imp 252 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
= 336 2692
imp 2822 89
all 2823
imp 2824 89
+ 2697 127
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
imp 2833 89
imp 2689 2834
imp 2835 89
imp 2836 89
imp 252 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 1190
imp 2846 89
imp 2847 89
imp 2821 2848
imp 2849 89
imp 2850 89
imp 2785 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2783 2865
imp 2866 89
imp 2778 2867
imp 2868 89
imp 2236 1443
imp 2116 2870
imp 2212 2871
imp 2869 2872
all 2873
all 2874
all 2875
all 2876
+ 1120 1
= 2878 375
imp 2879 89
all 2880
imp 2881 89
imp 2882 1102
= 1104 1119
imp 2884 89
all 2885
imp 2886 89
= 1109 2081
v n21
= 169 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 292
all 2894
all 2895
s 2682
* 2897 5
s 2898
= 297 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 234
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 252 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 1193
imp 2925 89
imp 2926 89
imp 2888 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2887 2941
imp 2942 89
imp 2883 2943
imp 2944 89
= 1033 1156
imp 2368 1444
imp 2946 2947
imp 2945 2948
all 2949
all 2950
all 2951
all 2952
all 2953
spec 1453 375 2141
spec 2954 234 2955
spec 2877 1 2956
spec 2772 112 2957
spec 2668 5 2958
spec 2481 127 2959
spec 2318 17 2960
mp 2067 2961 2141
imp 1108 1034
= 2206 375
imp 2964 89
all 2965
imp 2966 89
imp 2967 2487
imp 2968 89
imp 2963 2969
mp 2963 2141 2141
intro 2971
intro 2972
mp 2970 2141 2973
intro 2974
dne 2975
mp 1108 2976 2141
mp 1034 2962 2977
mp 1820 2978 2141
mp 2200 2979 2141
mp 2176 2980 2141
mp 2151 2152 2981
intro 2982
mp 2149 2141 2983
intro 2984
gen 2985
mp 2069 2143 2986
intro 2987
dne 2988
intro 2989
intro 2990
intro 2991
intro 2992
gen 2993
gen 2994
gen 2995
gen 2996
intro 2997
gen 2998
gen 2999
intro 3000
s 373
+ 3002 1
= 3003 17
imp 3004 89
all 3005
imp 3006 89
imp 3007 191
= 25 373
imp 3009 89
all 3010
imp 3011 89
= 1033 376
= 297 1923
imp 3014 89
all 3015
imp 3016 89
+ 1928 234
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 1920 3026
imp 3027 89
imp 3028 89
imp 252 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 1735
imp 3038 89
imp 3039 89
imp 3013 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3012 3054
imp 3055 89
imp 3008 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
all 3061
imp 2041 3062
all 3063
imp 465 191
= 25 0
imp 3066 89
all 3067
imp 3068 89
= 1033 0
= 297 239
imp 3071 89
all 3072
imp 3073 89
+ 244 234
= 17 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 3082 89
imp 443 3083
imp 3084 89
imp 3085 89
imp 252 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 1735
imp 3095 89
imp 3096 89
imp 3070 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3069 3111
imp 3112 89
imp 3065 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
all 3118
ind 2041
imp 469 231
imp 216 89
all 3122
imp 3123 89
= 233 0
imp 3094 412
imp 3126 89
imp 3127 89
imp 3125 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3124 3142
imp 3143 89
imp 3121 3144
imp 3145 89
spec 3116 0 2141
imp 469 3146
spec 435 0 2141
spec 3148 1 3149
= 0 1
imp 3151 89
imp 3152 469
imp 97 3153
spec 210 0 2141
spec 3154 1 3155
spec 97 1 2141
mp 97 3156 3157
refl 0
law 3159
subst 191 0 1 2141 3160
mp 191 2141 3161
intro 3162
mp 3152 3158 3163
mp 469 3150 3164
mp 3146 3147 3165
intro 3166
mp 3118 2141 3167
intro 3168
imp 469 1231
imp 3094 1880
imp 3171 89
imp 3172 89
imp 3125 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3124 3187
imp 3188 89
imp 3170 3189
imp 3190 89
spec 3116 51 2141
= 1 5
refl 1
law 3194
subst 3193 1 0 2141 3195
spec 1312 0 2141
subst 3191 0 1 3196 3197
mp 3191 3192 3198
intro 3199
mp 3118 2141 3200
intro 3201
mp 192 3169 3202
intro 3203
dne 3204
gen 3205
mp 3119 3120 3206
spec 198 1 2141
mp 192 3208 2141
= 1973 112
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
= 113 335
imp 3215 89
all 3216
imp 3217 89
= 1771 338
imp 2007 1848
imp 3220 89
imp 3221 89
imp 3219 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3218 3236
imp 3237 89
imp 3214 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 336 17
imp 3244 89
all 3245
imp 3246 89
imp 3247 191
= 25 127
imp 3249 89
all 3250
imp 3251 89
= 1033 337
imp 1796 1735
imp 3254 89
imp 3255 89
imp 3253 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3252 3270
imp 3271 89
imp 3248 3272
imp 3273 89
imp 3274 89
all 3275
= 297 17
imp 3277 89
all 3278
imp 3279 89
imp 3280 191
= 25 234
imp 3282 89
all 3283
imp 3284 89
= 1033 298
imp 1503 1735
imp 3287 89
imp 3288 89
imp 3286 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3285 3303
imp 3304 89
imp 3281 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
spec 3310 1 2141
= 1644 127
imp 3312 89
all 3313
imp 3314 89
imp 3315 191
= 128 296
imp 3317 89
all 3318
imp 3319 89
= 1467 299
imp 1538 1618
imp 3322 89
imp 3323 89
imp 1685 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3320 3341
imp 3342 89
imp 3316 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
= 297 373
imp 3349 89
all 3350
imp 3351 89
imp 3352 191
= 374 234
imp 3354 89
all 3355
imp 3356 89
= 1912 298
imp 1503 1951
imp 3359 89
imp 3360 89
imp 3358 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3357 3375
imp 3376 89
imp 3353 3377
imp 3378 89
imp 3379 89
all 3380
= 2425 17
imp 3382 89
all 3383
imp 3384 89
imp 3385 191
= 25 375
imp 3387 89
all 3388
imp 3389 89
= 1033 327
imp 2611 1735
imp 3392 89
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3390 3408
imp 3409 89
imp 3386 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
spec 3415 6 2141
s 376
+ 3417 1
= 3418 234
imp 3419 89
all 3420
imp 3421 89
imp 3422 191
+ 234 1
= 3424 376
imp 3425 89
all 3426
imp 3427 89
+ 298 112
= 3429 1043
= 169 2089
imp 3431 89
all 3432
imp 3433 89
imp 3434 292
all 3435
all 3436
s 1157
* 3438 5
s 3439
= 297 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 234
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3437 3454
imp 3455 89
imp 3456 89
imp 252 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 2635 1618
imp 3466 89
imp 3467 89
imp 3465 3468
imp 3469 89
imp 3470 89
imp 3430 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3428 3485
imp 3486 89
imp 3423 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3315 216
imp 1538 1692
imp 3494 89
imp 3495 89
imp 1685 3496
imp 3497 89
imp 3498 89
imp 3321 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3320 3513
imp 3514 89
imp 3493 3515
imp 3516 89
spec 3490 8 2141
= 3418 5
imp 3519 89
all 3520
imp 3521 89
= 18 0
imp 3522 3523
= 8 376
imp 3525 89
all 3526
imp 3527 89
= 233 1043
+ 375 234
* 59 3530
= 3531 17
imp 3532 89
imp 403 3533
imp 3534 89
imp 3535 89
imp 365 3536
imp 3537 89
imp 3538 89
imp 3465 3539
imp 3540 89
imp 3541 89
imp 3529 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3528 3556
imp 3557 89
imp 3524 3558
imp 3559 89
= 1 127
refl 112
law 3562
subst 3561 112 168 2141 3563
= 297 112
imp 3565 89
all 3566
imp 3567 89
imp 3568 1461
= 113 234
imp 3570 89
all 3571
imp 3572 89
= 1771 298
imp 1503 1823
imp 3575 89
imp 3576 89
imp 3574 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3573 3591
imp 3592 89
imp 3569 3593
imp 3594 89
= 2425 127
imp 3596 89
all 3597
imp 3598 89
imp 3599 2324
= 128 375
imp 3601 89
all 3602
imp 3603 89
= 1467 327
imp 1538 2398
imp 3606 89
imp 3607 89
imp 2611 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3604 3625
imp 3626 89
imp 3600 3627
imp 3628 89
= 2425 335
imp 3630 89
all 3631
imp 3632 89
imp 3633 191
= 336 375
imp 3635 89
all 3636
imp 3637 89
= 1578 327
imp 2611 1621
imp 3640 89
imp 3641 89
imp 3639 3642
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
imp 3638 3656
imp 3657 89
imp 3634 3658
imp 3659 89
= 3418 335
imp 3661 89
all 3662
imp 3663 89
imp 3664 3066
= 336 376
imp 3666 89
all 3667
imp 3668 89
= 1578 1043
* 59 2261
= 3671 17
imp 3672 89
imp 403 3673
imp 3674 89
imp 3675 89
imp 1614 3676
imp 3677 89
imp 3678 89
imp 3465 3679
imp 3680 89
imp 3681 89
imp 3670 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3669 3696
imp 3697 89
imp 3665 3698
imp 3699 89
imp 3660 3700
imp 3629 3701
= 1097 234
imp 3703 89
all 3704
imp 3705 89
imp 3706 1461
= 3424 337
imp 3708 89
all 3709
imp 3710 89
= 3429 253
imp 2635 1544
imp 3713 89
imp 3714 89
imp 1147 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3711 3732
imp 3733 89
imp 3707 3734
imp 3735 89
= 1097 296
imp 3737 89
all 3738
imp 3739 89
imp 3740 191
= 297 337
imp 3742 89
all 3743
imp 3744 89
+ 299 112
= 3746 253
= 336 1660
imp 3748 89
all 3749
imp 3750 89
+ 1665 127
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 1657 3760
imp 3761 89
imp 3762 89
imp 252 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 1618
imp 3772 89
imp 3773 89
imp 1147 3774
imp 3775 89
imp 3776 89
imp 3747 3777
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
imp 3788 89
all 3789
imp 3790 89
imp 3745 3791
imp 3792 89
imp 3741 3793
imp 3794 89
s 338
+ 3796 1
= 3797 296
imp 3798 89
all 3799
imp 3800 89
imp 3801 216
= 297 338
imp 3803 89
all 3804
imp 3805 89
= 3746 1511
= 169 2341
imp 3808 89
all 3809
imp 3810 89
imp 3811 292
all 3812
all 3813
s 1120
* 3815 5
s 3816
= 297 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 234
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3830 89
imp 3814 3831
imp 3832 89
imp 3833 89
imp 252 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3771 1692
imp 3843 89
imp 3844 89
imp 3842 3845
imp 3846 89
imp 3847 89
imp 3807 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3806 3862
imp 3863 89
imp 3802 3864
imp 3865 89
imp 3795 3866
imp 3736 3867
all 3868
= 2070 112
imp 3870 89
all 3871
imp 3872 89
imp 3873 1461
= 113 298
imp 3875 89
all 3876
imp 3877 89
= 1771 1035
imp 2116 1823
imp 3880 89
imp 3881 89
imp 3879 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3878 3896
imp 3897 89
imp 3874 3898
imp 3899 89
= 2070 373
imp 3901 89
all 3902
imp 3903 89
imp 3904 191
= 374 298
imp 3906 89
all 3907
imp 3908 89
= 1912 1035
imp 2116 1951
imp 3911 89
imp 3912 89
imp 3910 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3909 3927
imp 3928 89
imp 3905 3929
imp 3930 89
s 299
+ 3932 1
= 3933 373
imp 3934 89
all 3935
imp 3936 89
imp 3937 216
= 374 299
imp 3939 89
all 3940
imp 3941 89
= 1912 1476
= 169 2504
imp 3944 89
all 3945
imp 3946 89
imp 3947 292
all 3948
all 3949
s 2089
* 3951 5
s 3952
= 297 3953
imp 3954 89
all 3955
imp 3956 89
* 1 3953
+ 3958 234
= 17 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3957 3964
imp 3965 89
imp 3966 89
imp 3950 3967
imp 3968 89
imp 3969 89
imp 252 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 2010
imp 3979 89
imp 3980 89
imp 3943 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3942 3995
imp 3996 89
imp 3938 3997
imp 3998 89
imp 3931 3999
imp 3900 4000
all 4001
all 4002
spec 2036 127 2141
spec 4003 17 4004
spec 3869 5 4005
spec 3702 1 4006
mp 3595 4007 2141
mp 3379 4008 2141
subst 3560 168 112 3564 4009
mp 3517 3518 4010
intro 4011
mp 3492 2141 4012
intro 4013
gen 4014
mp 3381 3416 4015
intro 4016
dne 4017
mp 3348 2141 4018
intro 4019
gen 4020
mp 3276 3311 4021
intro 4022
dne 4023
mp 3243 2141 4024
intro 4025
gen 4026
mp 196 3209 4027
intro 4028
dne 4029
mp 3061 2141 4030
intro 4031
+ 276 1
= 4033 5
imp 4034 89
all 4035
imp 4036 89
imp 4037 1231
= 8 168
imp 4039 89
all 4040
imp 4041 89
= 233 296
= 169 1511
imp 4044 89
all 4045
imp 4046 89
imp 4047 292
all 4048
all 4049
* 3932 5
s 4051
= 297 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 234
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4050 4066
imp 4067 89
imp 4068 89
imp 252 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 1880
imp 4078 89
imp 4079 89
imp 4043 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4042 4094
imp 4095 89
imp 4038 4096
imp 4097 89
spec 3059 51 2141
= 3003 5
imp 4100 89
all 4101
imp 4102 89
imp 4103 1231
= 8 373
imp 4105 89
all 4106
imp 4107 89
= 233 376
imp 3037 1880
imp 4110 89
imp 4111 89
imp 4109 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4108 4126
imp 4127 89
imp 4104 4128
imp 4129 89
spec 1312 6 2141
subst 4130 0 1 3196 4131
mp 4098 4099 4132
intro 4133
mp 3061 2141 4134
intro 4135
mp 192 4032 4136
intro 4137
dne 4138
gen 4139
intro 4140
gen 4141
mp 3064 3207 4142
mp 2042 3001 4143
intro 4144
imp 1765 89
= 112 17
imp 4147 89
= 17 112
imp 4149 89
= 112 1
imp 4151 89
= 336 5
imp 4153 89
all 4154
imp 4155 89
imp 4152 4156
imp 853 4157
spec 210 17 2141
spec 4158 112 4159
= 297 5
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
= 8 234
imp 4166 89
all 4167
imp 4168 89
imp 4165 4169
spec 1316 112 2141
spec 4170 17 4171
mp 4146 4172 2141
mp 1770 4160 4173
= 1 112
refl 17
law 4176
subst 4175 17 112 2141 4177
mp 4147 2141 4178
intro 4179
mp 4150 4174 4180
imp 1648 3523
imp 1614 3536
imp 4183 89
imp 4184 89
imp 1685 4185
imp 4186 89
imp 4187 89
imp 1650 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 785 4202
imp 4203 89
imp 4182 4204
imp 4205 89
imp 1572 1461
imp 1614 1544
imp 4208 89
imp 4209 89
imp 1503 4210
imp 4211 89
imp 4212 89
imp 1579 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 1577 4227
imp 4228 89
imp 4207 4229
imp 4230 89
imp 1460 2324
imp 1503 3608
imp 4233 89
imp 4234 89
imp 1468 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 1466 4249
imp 4250 89
imp 4232 4251
imp 4252 89
+ 335 5
= 4254 234
= 2425 234
imp 4256 89
all 4257
imp 4258 89
imp 4259 2487
= 3424 375
imp 4261 89
all 4262
imp 4263 89
= 3429 327
imp 2635 2561
imp 4266 89
imp 4267 89
imp 2611 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4264 4285
imp 4286 89
imp 4260 4287
imp 4288 89
= 2425 296
imp 4290 89
all 4291
imp 4292 89
imp 4293 191
= 297 375
imp 4295 89
all 4296
imp 4297 89
= 3746 327
imp 2611 3774
imp 4300 89
imp 4301 89
imp 4299 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4298 4316
imp 4317 89
imp 4294 4318
imp 4319 89
= 3418 296
imp 4321 89
all 4322
imp 4323 89
= 113 0
imp 4324 4325
= 297 376
imp 4327 89
all 4328
imp 4329 89
= 3746 1043
+ 337 127
* 59 4332
= 4333 17
imp 4334 89
imp 403 4335
imp 4336 89
imp 4337 89
imp 3771 4338
imp 4339 89
imp 4340 89
imp 3465 4341
imp 4342 89
imp 4343 89
imp 4331 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4330 4358
imp 4359 89
imp 4326 4360
imp 4361 89
imp 4320 4362
imp 4289 4363
imp 4255 4364
+ 296 17
= 4366 375
imp 1101 1461
imp 1184 1544
imp 4369 89
imp 4370 89
imp 1147 4371
imp 4372 89
imp 4373 89
imp 1110 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 1108 4388
imp 4389 89
imp 4368 4390
imp 4391 89
= 1097 376
imp 4393 89
all 4394
imp 4395 89
imp 4396 191
= 2425 337
imp 4398 89
all 4399
imp 4400 89
+ 1043 112
= 4402 253
= 336 3440
imp 4404 89
all 4405
imp 4406 89
+ 3445 127
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4415 89
imp 3437 4416
imp 4417 89
imp 4418 89
imp 252 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 1618
imp 4428 89
imp 4429 89
imp 1147 4430
imp 4431 89
imp 4432 89
imp 4403 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4401 4447
imp 4448 89
imp 4397 4449
imp 4450 89
= 3797 376
imp 4452 89
all 4453
imp 4454 89
imp 4455 216
= 2425 338
imp 4457 89
all 4458
imp 4459 89
= 4402 1511
imp 4427 1692
imp 4462 89
imp 4463 89
imp 3842 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4460 4481
imp 4482 89
imp 4456 4483
imp 4484 89
imp 4451 4485
imp 4392 4486
imp 4367 4487
all 4488
+ 376 17
= 4490 337
= 2070 338
imp 4492 89
all 4493
imp 4494 89
imp 4495 191
= 1097 298
imp 4497 89
all 4498
imp 4499 89
+ 1511 112
= 4501 1035
= 336 3817
imp 4503 89
all 4504
imp 4505 89
+ 3822 127
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
imp 3814 4515
imp 4516 89
imp 4517 89
imp 252 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 1618
imp 4527 89
imp 4528 89
imp 2116 4529
imp 4530 89
imp 4531 89
imp 4502 4532
imp 4533 89
imp 4534 89
all 4535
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
imp 4500 4546
imp 4547 89
imp 4496 4548
imp 4549 89
= 3933 338
imp 4551 89
all 4552
imp 4553 89
imp 4554 216
= 1097 299
imp 4556 89
all 4557
imp 4558 89
= 4501 1476
imp 4526 1692
imp 4561 89
imp 4562 89
imp 3978 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4559 4580
imp 4581 89
imp 4555 4582
imp 4583 89
imp 4550 4584
imp 2260 4585
imp 4491 4586
all 4587
all 4588
= 1455 298
= 2319 127
imp 4591 89
all 4592
imp 4593 89
imp 4594 1461
= 128 327
imp 4596 89
all 4597
imp 4598 89
= 1467 1156
imp 2368 1547
imp 4601 89
imp 4602 89
imp 4600 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4599 4617
imp 4618 89
imp 4595 4619
imp 4620 89
= 2319 335
imp 4622 89
all 4623
imp 4624 89
imp 4625 191
= 336 327
imp 4627 89
all 4628
imp 4629 89
= 1578 1156
imp 2368 1621
imp 4632 89
imp 4633 89
imp 4631 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4630 4648
imp 4649 89
imp 4626 4650
imp 4651 89
+ 1921 1
= 4653 335
imp 4654 89
all 4655
imp 4656 89
imp 4657 216
= 336 1043
imp 4659 89
all 4660
imp 4661 89
= 1578 1157
= 169 2690
imp 4664 89
all 4665
imp 4666 89
imp 4667 292
all 4668
all 4669
s 2341
* 4671 5
s 4672
= 297 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 234
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4686 89
imp 4670 4687
imp 4688 89
imp 4689 89
imp 252 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 1695
imp 4699 89
imp 4700 89
imp 4663 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4662 4715
imp 4716 89
imp 4658 4717
imp 4718 89
imp 4652 4719
imp 4621 4720
imp 4590 4721
all 4722
all 4723
all 4724
spec 1723 127 2141
spec 4725 112 4726
spec 4589 1 4727
spec 4489 17 4728
spec 4365 5 4729
mp 1908 4730 2141
mp 4253 4731 2141
mp 4231 4732 2141
mp 4206 2141 4733
intro 4734
gen 4735
mp 1910 4181 4736
intro 4737
dne 4738
mp 2031 2141 4739
intro 4740
imp 1648 191
imp 1685 1621
imp 4743 89
imp 4744 89
imp 1650 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 785 4759
imp 4760 89
imp 4742 4761
imp 4762 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 4767 89
all 4768
imp 4769 89
imp 4770 1231
= 113 112
imp 4772 89
all 4773
imp 4774 89
= 1771 375
imp 1820 1288
imp 4777 89
imp 4778 89
imp 1070 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4775 4796
imp 4797 89
imp 4771 4798
imp 4799 89
imp 4770 1461
imp 1070 1823
imp 4802 89
imp 4803 89
imp 4776 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4775 4818
imp 4819 89
imp 4801 4820
imp 4821 89
= 336 127
imp 4823 89
all 4824
imp 4825 89
imp 4826 2324
= 128 127
imp 4828 89
all 4829
imp 4830 89
= 1467 337
imp 1796 3608
imp 4833 89
imp 4834 89
imp 4832 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4831 4849
imp 4850 89
imp 4827 4851
imp 4852 89
imp 4826 191
imp 1796 3324
imp 4855 89
imp 4856 89
imp 4832 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4831 4871
imp 4872 89
imp 4854 4873
imp 4874 89
= 17 1
imp 4875 4876
imp 4853 4877
= 297 234
imp 4879 89
all 4880
imp 4881 89
imp 4882 1461
= 3424 234
imp 4884 89
all 4885
imp 4886 89
= 3429 298
imp 1503 3715
imp 4889 89
imp 4890 89
imp 4888 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4887 4905
imp 4906 89
imp 4883 4907
imp 4908 89
imp 4882 191
imp 1503 3468
imp 4911 89
imp 4912 89
imp 4888 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4887 4927
imp 4928 89
imp 4910 4929
imp 4930 89
imp 4931 104
imp 4909 4932
all 4933
= 2425 112
imp 4935 89
all 4936
imp 4937 89
imp 4938 1461
= 113 375
imp 4940 89
all 4941
imp 4942 89
= 1771 327
imp 2611 1823
imp 4945 89
imp 4946 89
imp 4944 4947
imp 4948 89
imp 4949 89
all 4950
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
imp 4943 4961
imp 4962 89
imp 4939 4963
imp 4964 89
imp 4938 191
imp 2611 1848
imp 4967 89
imp 4968 89
imp 4944 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4943 4983
imp 4984 89
imp 4966 4985
imp 4986 89
imp 4987 104
imp 4965 4988
all 4989
all 4990
spec 1874 17 2141
spec 4991 17 4992
spec 4934 5 4993
spec 4878 51 4994
= 7 127
imp 4996 89
all 4997
imp 4998 89
imp 4999 2324
= 1467 127
imp 1258 3608
imp 5002 89
imp 5003 89
imp 5001 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 853 5018
imp 5019 89
imp 5000 5020
imp 5021 89
subst 5022 112 17 2141 2141
mp 4822 4995 5023
spec 1901 17 2141
mp 4800 5024 5025
refl 5
law 5027
subst 4766 5 51 5026 5028
= 456 51
imp 1642 191
imp 1572 5031
imp 3412 191
imp 3385 5033
all 5034
spec 1760 112 2141
spec 5035 168 5036
spec 5032 1 5037
= 7 335
imp 5039 89
all 5040
imp 5041 89
subst 3561 112 17 2141 3563
spec 92 168 2141
subst 5042 17 112 5043 5044
mp 1906 5038 5045
mp 1972 5046 2141
subst 3193 1 0 5047 3195
add0 51
law 5049
subst 5030 0 1 5048 5050
subst 4765 51 5 5029 5051
refl 8
law 5053
subst 4764 8 51 5052 5054
imp 5042 1231
= 1578 127
imp 1614 1288
imp 5058 89
imp 5059 89
imp 1258 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 4156 5077
imp 5078 89
imp 5056 5079
imp 5080 89
= 373 193
refl 168
law 5083
subst 5082 17 112 5043 5084
spec 1901 168 2141
subst 5081 168 373 5085 5086
subst 4763 51 8 5055 5087
mp 2031 2141 5088
intro 5089
mp 4148 4741 5090
intro 5091
dne 5092
mp 2031 2141 5093
intro 5094
= 13 0
imp 1460 191
imp 1503 3324
imp 5098 89
imp 5099 89
imp 1468 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 1466 5114
imp 5115 89
imp 5097 5116
imp 5117 89
imp 5118 191
imp 1460 5119
spec 5035 17 5036
spec 5120 5 5121
mp 1765 5122 2141
mp 1844 5123 2141
subst 4766 5 0 5124 5028
= 2 0
= 113 373
imp 5127 89
all 5128
imp 5129 89
imp 853 4164
imp 1460 5131
= 2425 5
imp 5133 89
all 5134
imp 5135 89
imp 108 5136
imp 3385 5137
all 5138
spec 125 373 2141
spec 5139 17 5140
spec 5132 168 5141
mp 1765 5142 2141
spec 102 17 2141
mp 5130 5143 5144
mp 1906 5038 5145
mp 1972 5146 2141
subst 3193 1 0 5147 3195
add0 0
law 5149
subst 5126 0 1 5148 5150
subst 5096 0 5 5125 5151
subst 4764 8 0 5152 5054
= 1644 5
imp 5154 89
all 5155
imp 5156 89
imp 5157 231
= 8 296
imp 5159 89
all 5160
imp 5161 89
= 233 299
imp 1685 412
imp 5164 89
imp 5165 89
imp 5163 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5162 5180
imp 5181 89
imp 5158 5182
imp 5183 89
imp 5157 5184
spec 435 373 2141
spec 5185 168 5186
= 1644 6
imp 5188 89
all 5189
imp 5190 89
imp 4164 5191
spec 175 373 2141
spec 5192 17 5193
mp 1765 5194 2141
mp 1977 5187 5195
subst 4763 0 8 5153 5196
mp 2031 2141 5197
intro 5198
mp 4146 5095 5199
intro 5200
dne 5201
intro 5202
intro 5203
gen 5204
gen 5205
gen 5206
gen 5207
mp 2037 4145 5208
intro 5209
spec 1031 1 2141
= 169 17
imp 5212 89
all 5213
imp 5214 89
imp 5215 1231
= 25 17
imp 5217 89
all 5218
imp 5219 89
= 1033 234
imp 1094 1288
imp 5222 89
imp 5223 89
imp 326 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
all 5230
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
imp 5220 5241
imp 5242 89
imp 5216 5243
imp 5244 89
* 52 51
= 5246 1
+ 5 0
= 5248 5
+ 17 0
= 5250 17
= 1283 5
imp 5252 4800
imp 1341 5253
imp 1437 5254
imp 1437 5255
imp 5251 5256
+ 112 0
= 5258 112
= 336 378
imp 5260 89
all 5261
imp 5262 89
+ 383 127
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 372 5272
imp 5273 89
imp 5274 89
imp 252 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 4826 1231
imp 1538 1288
imp 5285 89
imp 5286 89
imp 1796 5287
imp 5288 89
imp 5289 89
imp 4832 5290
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
imp 4831 5304
imp 5305 89
imp 5284 5306
imp 5307 89
imp 1284 5308
imp 1341 5309
imp 5283 5310
imp 2176 5311
imp 5259 5312
all 5313
+ 127 0
= 5315 127
imp 4882 1231
imp 2635 1288
imp 5318 89
imp 5319 89
imp 1503 5320
imp 5321 89
imp 5322 89
imp 4888 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 4887 5337
imp 5338 89
imp 5317 5339
imp 5340 89
imp 1284 5341
imp 1341 5342
imp 365 5343
imp 1258 5344
imp 5316 5345
all 5346
all 5347
= 2425 375
imp 5349 89
all 5350
imp 5351 89
imp 5352 1231
= 1104 375
imp 5354 89
all 5355
imp 5356 89
= 1109 327
imp 1184 1288
imp 5359 89
imp 5360 89
imp 2611 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5357 5378
imp 5379 89
imp 5353 5380
imp 5381 89
imp 1284 5382
imp 403 5383
imp 1094 5384
imp 326 5385
imp 5221 5386
all 5387
all 5388
all 5389
= 1097 337
imp 5391 89
all 5392
imp 5393 89
imp 5394 1102
= 2206 337
imp 5396 89
all 5397
imp 5398 89
= 2211 253
imp 2236 1190
imp 5401 89
imp 5402 89
imp 1147 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5399 5420
imp 5421 89
imp 5395 5422
imp 5423 89
imp 1096 5424
imp 403 5425
imp 1820 5426
imp 1070 5427
imp 4776 5428
all 5429
all 5430
all 5431
all 5432
= 2070 375
imp 5434 89
all 5435
imp 5436 89
imp 5437 1102
= 1104 298
imp 5439 89
all 5440
imp 5441 89
= 1109 1035
imp 2116 1193
imp 5444 89
imp 5445 89
imp 5443 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5442 5460
imp 5461 89
imp 5438 5462
imp 5463 89
imp 1096 5464
imp 403 5465
imp 1094 5466
imp 1796 5467
imp 3253 5468
all 5469
all 5470
all 5471
all 5472
all 5473
spec 1225 5 2141
spec 5474 5 5475
spec 5433 51 5476
spec 5390 0 5477
spec 5348 1 5478
spec 5314 1 5479
spec 5257 51 5480
add0 5
law 5482
mp 5249 5481 5483
mp 987 5484 2141
mp 987 5485 2141
mp 455 5486 2141
* 5 51
* 5488 51
= 5489 1
spec 53 1 2141
= 5489 52
refl 5246
law 5493
subst 5492 52 1 5491 5494
subst 5490 52 1 5491 5495
mp 5247 5487 5496
mp 5245 2141 5497
intro 5498
gen 5499
mp 1030 5211 5500
intro 5501
dne 5502
gen 5503
mp 1902 5210 5504
intro 5505
imp 2473 89
all 5507
spec 1031 127 2141
= 127 112
imp 403 89
all 5511
spec 1031 17 2141
= 234 127
= 69 193
imp 5515 89
all 5516
= 59 0
imp 5518 89
spec 198 59 2141
= 0 59
imp 469 3152
spec 189 0 2141
spec 5522 59 5523
= 456 148
imp 5525 89
all 5526
imp 5527 89
imp 469 5528
imp 716 5529
spec 476 5 2141
spec 5530 1 5531
= 374 1513
imp 5533 89
all 5534
imp 5535 89
+ 1518 112
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 1510 5545
imp 5546 89
imp 5547 89
imp 252 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 469
spec 1726 375 2141
spec 5557 5 5558
mp 1820 5559 2141
mp 465 5532 5560
imp 2310 469
spec 1726 112 2141
spec 5562 1 5563
mp 403 5564 2141
mp 469 5561 5565
mp 473 5524 5566
= 1 69
refl 59
law 5569
subst 5568 59 0 2141 5570
mp 5521 5567 5571
intro 5572
mp 5519 5520 5573
= 375 234
* 375 193
* 234 193
= 5576 5577
* 337 193
= 5579 5576
= 337 375
imp 5580 5581
* 298 193
= 5583 221
= 298 5
imp 5584 5585
all 5586
spec 229 375 2141
spec 5587 234 5588
spec 5582 1 5589
* 337 1
* 375 1
= 5591 5592
* 337 572
= 5594 1
* 69 375
* 234 69
* 572 337
= 5598 1
= 127 1
* 69 234
* 572 375
= 5602 1
* 17 234
* 5 5604
* 375 572
= 1 5606
= 5606 1
* 5 17
* 234 5609
* 17 112
* 375 5611
= 5612 1
* 234 17
* 5 5614
* 375 112
* 17 5616
= 5617 70
* 1 375
= 5592 5619
spec 66 234 2141
spec 5620 17 5621
refl 5615
law 5623
subst 5618 5614 5604 5622 5624
* 5 234
* 5626 17
* 17 375
* 5628 1
* 17 5592
= 5629 5630
* 148 1
* 112 59
= 5632 5633
all 5634
spec 86 5 2141
spec 5635 234 5636
spec 5631 17 5637
* 234 5
* 5639 17
* 375 17
* 5641 112
* 1 112
= 5642 5643
spec 5620 5 5621
refl 5640
law 5646
subst 5644 5639 5626 5645 5647
= 1 5642
* 5641 1
* 375 70
= 5650 5651
* 337 5
* 5653 1
* 337 59
= 5654 5655
all 5656
spec 86 234 2141
spec 5657 5 5658
spec 5652 17 5659
subst 5649 5640 5610 5660 5647
subst 5613 5640 5627 5648 5661
subst 5613 5627 5615 5638 5662
subst 5613 5615 5605 5625 5663
= 5606 5592
= 478 5643
spec 66 17 2141
spec 5666 5 5667
refl 5597
law 5669
subst 5665 69 5609 5668 5670
subst 5608 5610 5605 5664 5671
subst 5607 5597 5605 5672 5670
* 5609 234
* 5611 1
* 17 478
= 5675 5676
spec 5635 17 5636
spec 5677 234 5678
= 5602 5619
refl 5601
law 5681
subst 5680 69 5609 5668 5682
subst 5603 5674 5605 5679 5683
subst 5603 5605 5597 5673 5684
= 1 5602
= 4332 298
= 234 0
imp 2323 5688
* 59 327
= 5690 17
imp 5691 89
imp 403 5692
imp 5693 89
imp 5694 89
imp 2392 5695
imp 5696 89
imp 5697 89
imp 2368 5698
imp 5699 89
imp 5700 89
imp 2332 5701
imp 5702 89
imp 5703 89
all 5704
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
imp 2330 5715
imp 5716 89
imp 5689 5717
imp 5718 89
= 375 0
imp 2486 5720
* 59 253
= 5722 17
imp 5723 89
imp 403 5724
imp 5725 89
imp 5726 89
imp 2555 5727
imp 5728 89
imp 5729 89
imp 2531 5730
imp 5731 89
imp 5732 89
imp 2495 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 2493 5747
imp 5748 89
imp 5721 5749
imp 5750 89
+ 298 234
= 5752 327
= 1097 1159
imp 5754 89
all 5755
imp 5756 89
+ 1164 337
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 5765 89
imp 1155 5766
imp 5767 89
imp 5768 89
imp 252 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
* 478 375
= 5778 127
imp 2473 5779
imp 2449 5780
imp 5777 5781
imp 5753 5782
imp 5751 5783
= 337 0
imp 2673 5785
* 59 1035
= 5787 17
imp 5788 89
imp 403 5789
imp 5790 89
imp 5791 89
imp 2741 5792
imp 5793 89
imp 5794 89
imp 2717 5795
imp 5796 89
imp 5797 89
imp 2681 5798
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
imp 2679 5812
imp 5813 89
imp 5786 5814
imp 5815 89
+ 327 375
= 5817 253
= 2070 1122
imp 5819 89
all 5820
imp 5821 89
+ 1127 298
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 5830 89
imp 1118 5831
imp 5832 89
imp 5833 89
imp 252 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
= 2556 234
imp 2659 5843
imp 1184 5844
imp 5842 5845
imp 5818 5846
imp 5816 5847
all 5848
= 298 0
imp 2777 5850
* 59 1156
= 5852 17
imp 5853 89
imp 403 5854
imp 5855 89
imp 5856 89
imp 2845 5857
imp 5858 89
imp 5859 89
imp 2821 5860
imp 5861 89
imp 5862 89
imp 2785 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 2783 5877
imp 5878 89
imp 5851 5879
imp 5880 89
+ 253 337
= 5882 1035
imp 5556 1186
imp 2236 5884
imp 2116 5885
imp 5883 5886
imp 5881 5887
all 5888
all 5889
= 2878 1156
imp 5891 89
all 5892
imp 5893 89
= 327 0
imp 5894 5895
+ 1156 1
= 5897 1119
imp 5898 89
all 5899
imp 5900 89
+ 1111 112
= 5902 2081
= 336 2796
imp 5904 89
all 5905
imp 5906 89
+ 2801 127
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 2793 5916
imp 5917 89
imp 5918 89
imp 252 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
* 59 1119
= 5928 17
imp 5929 89
imp 403 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
imp 5935 89
imp 2924 5936
imp 5937 89
imp 5938 89
imp 5903 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5901 5953
imp 5954 89
imp 5896 5955
imp 5956 89
imp 403 5691
imp 2392 5958
imp 2368 5959
imp 2332 5960
imp 5957 5961
all 5962
all 5963
all 5964
+ 2089 1
= 5966 1119
imp 5967 89
all 5968
imp 5969 89
imp 5970 1102
+ 1119 1
= 5972 1148
imp 5973 89
all 5974
imp 5975 89
+ 2081 112
= 5977 2333
v n22
= 169 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 292
all 5984
all 5985
s 2786
* 5987 5
s 5988
= 297 5989
imp 5990 89
all 5991
imp 5992 89
* 1 5989
+ 5994 234
= 17 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
imp 6002 89
imp 5986 6003
imp 6004 89
imp 6005 89
imp 252 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
= 336 2899
imp 6015 89
all 6016
imp 6017 89
+ 2904 127
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 89
imp 2896 6027
imp 6028 89
imp 6029 89
imp 252 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 1190
imp 6039 89
imp 6040 89
imp 6014 6041
imp 6042 89
imp 6043 89
imp 5978 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 5976 6058
imp 6059 89
imp 5971 6060
imp 6061 89
imp 2555 1443
imp 2531 6063
imp 2495 6064
imp 6062 6065
all 6066
all 6067
all 6068
all 6069
+ 2341 1
= 6071 375
imp 6072 89
all 6073
imp 6074 89
imp 6075 1102
= 1104 1111
imp 6077 89
all 6078
imp 6079 89
= 1109 2496
v n23
= 169 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 292
all 6087
all 6088
s 2889
* 6090 5
s 6091
= 297 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 234
= 17 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 89
imp 6089 6106
imp 6107 89
imp 6108 89
imp 252 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 1193
imp 6118 89
imp 6119 89
imp 6081 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6080 6134
imp 6135 89
imp 6076 6136
imp 6137 89
= 1033 1148
imp 2717 1444
imp 6139 6140
imp 6138 6141
all 6142
all 6143
all 6144
all 6145
all 6146
spec 1453 298 2141
spec 6147 337 6148
spec 6070 234 6149
spec 5965 127 6150
spec 5890 112 6151
spec 5849 17 6152
spec 5784 5 6153
mp 5719 6154 2141
mp 5687 6155 2141
mp 2449 6156 2141
mp 1796 6157 2141
mp 365 6158 2141
subst 5686 5601 112 6159 5682
subst 5600 5601 5597 5685 6160
imp 2323 5720
imp 2392 5727
imp 6163 89
imp 6164 89
imp 2368 6165
imp 6166 89
imp 6167 89
imp 2332 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 2330 6182
imp 6183 89
imp 6162 6184
imp 6185 89
imp 2486 5785
imp 2555 5792
imp 6188 89
imp 6189 89
imp 2531 6190
imp 6191 89
imp 6192 89
imp 2495 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 2493 6207
imp 6208 89
imp 6187 6209
imp 6210 89
* 478 337
= 6212 127
imp 2473 6213
imp 2449 6214
imp 5777 6215
imp 5753 6216
imp 6211 6217
imp 2673 5850
imp 2741 5857
imp 6220 89
imp 6221 89
imp 2717 6222
imp 6223 89
imp 6224 89
imp 2681 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 2679 6239
imp 6240 89
imp 6219 6241
imp 6242 89
= 1185 234
imp 2659 6244
imp 1184 6245
imp 5842 6246
imp 5818 6247
imp 6243 6248
all 6249
imp 2777 5895
imp 2845 5933
imp 6252 89
imp 6253 89
imp 2821 6254
imp 6255 89
imp 6256 89
imp 2785 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 2783 6271
imp 6272 89
imp 6251 6273
imp 6274 89
imp 5556 5691
imp 2236 6276
imp 2116 6277
imp 5883 6278
imp 6275 6279
all 6280
all 6281
= 253 0
imp 5894 6283
* 59 1148
= 6285 17
imp 6286 89
imp 403 6287
imp 6288 89
imp 6289 89
imp 5927 6290
imp 6291 89
imp 6292 89
imp 2924 6293
imp 6294 89
imp 6295 89
imp 5903 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 5901 6310
imp 6311 89
imp 6284 6312
imp 6313 89
imp 403 5723
imp 2392 6315
imp 2368 6316
imp 2332 6317
imp 6314 6318
all 6319
all 6320
all 6321
spec 6070 375 6149
spec 6322 127 6323
spec 6282 112 6324
spec 6250 17 6325
spec 6218 5 6326
mp 6186 6327 2141
mp 5687 6328 2141
mp 2449 6329 2141
mp 1796 6330 2141
mp 365 6331 2141
subst 5599 112 5597 6161 6332
* 5 5628
= 1 5598
* 5609 375
spec 5677 375 5678
* 1 337
= 5598 6338
refl 5596
law 6340
subst 6339 69 5609 5668 6341
subst 5599 6336 6334 6337 6342
subst 6335 5596 6334 6343 6341
* 375 5609
* 337 5611
= 6346 1
* 5 5641
* 337 112
* 17 6349
= 6350 70
= 5591 6338
spec 66 375 2141
spec 6352 17 6353
refl 6348
law 6355
subst 6351 5641 5628 6354 6356
* 5 375
* 6358 17
* 17 337
* 6360 1
* 17 5591
= 6361 6362
spec 5635 375 5636
spec 6363 17 6364
* 375 5
* 6366 17
* 337 17
* 6368 112
= 6369 5643
spec 6352 5 6353
refl 6367
law 6372
subst 6370 6366 6358 6371 6373
= 1 6369
* 6368 1
* 337 70
= 6376 6377
* 298 5
* 6379 1
* 298 59
= 6380 6381
all 6382
spec 86 375 2141
spec 6383 5 6384
spec 6378 17 6385
subst 6375 6367 6345 6386 6373
subst 6347 6367 6359 6374 6387
subst 6347 6359 6348 6365 6388
subst 6347 6348 6334 6357 6389
= 5594 5591
* 375 69
refl 6392
law 6393
subst 6391 69 5609 5668 6394
subst 5595 6345 6334 6390 6395
subst 5595 6334 5596 6344 6396
subst 5595 5596 5597 6333 6397
subst 5593 69 193 2141 6398
mp 5578 5590 6399
mp 5575 2141 6400
intro 6401
gen 6402
mp 5517 5574 6403
intro 6404
dne 6405
mp 5514 2141 6406
intro 6407
gen 6408
mp 5512 5513 6409
intro 6410
dne 6411
mp 5510 2141 6412
intro 6413
gen 6414
mp 5508 5509 6415
intro 6416
dne 6417
mp 4147 2141 6418
intro 6419
gen 6420
mp 5508 5509 6421
intro 6422
dne 6423
mp 37 2141 6424
intro 6425
gen 6426
mp 1769 4173 6427
intro 6428
dne 6429
mp 104 2141 6430
intro 6431
spec 5120 1 5121
mp 1765 6433 2141
mp 1869 6434 2141
subst 3193 1 0 6435 3195
subst 4876 0 1 6436 5124
mp 104 2141 6437
intro 6438
mp 4146 6432 6439
intro 6440
dne 6441
intro 6442
intro 6443
gen 6444
gen 6445
gen 6446
gen 6447
mp 1875 5506 6448
intro 6449
mp 1732 2141 2141
intro 6451
intro 6452
mp 1755 2141 6453
intro 6454
dne 6455
mp 1731 6456 2141
intro 6457
intro 6458
gen 6459
gen 6460
gen 6461
mp 1761 6450 6462
intro 6463
imp 1368 469
all 6465
imp 1726 6466
all 6467
imp 1341 469
all 6469
ind 1726
spec 1343 1 2141
mp 1341 6472 2141
subst 3193 1 51 6473 3195
spec 460 0 2141
subst 469 51 1 6474 6475
intro 6476
gen 6477
mp 6470 6471 6478
= 169 338
imp 6480 89
all 6481
imp 6482 89
imp 6483 292
all 6484
all 6485
* 1643 5
s 6487
= 374 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 112
= 17 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
imp 6501 89
imp 6486 6502
imp 6503 89
imp 6504 89
imp 252 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
= 5 527
imp 6514 89
imp 403 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6513 6520
spec 1412 5 2141
spec 6521 1 6522
mp 1368 6523 2141
subst 4766 5 1403 2141 5028
= 456 373
imp 6526 89
all 6527
imp 6528 89
= 456 335
imp 6530 89
all 6531
imp 6532 89
= 456 786
imp 6534 89
all 6535
imp 6536 89
imp 469 6537
imp 6533 6538
spec 476 168 2141
spec 6539 1 6540
spec 460 17 2141
mp 6529 6541 6542
imp 403 469
spec 6544 1 2141
mp 1402 6545 2141
mp 469 6543 6546
subst 469 1403 5 6525 6547
intro 6548
mp 1404 2141 2141
intro 6550
intro 6551
mp 1406 2141 6552
intro 6553
dne 6554
mp 1404 6549 6555
intro 6556
mp 1402 2141 2141
intro 6558
intro 6559
mp 1406 2141 6560
intro 6561
dne 6562
mp 1402 6557 6563
intro 6564
mp 1407 6565 2141
mp 465 2141 6566
intro 6567
gen 6568
mp 1409 6524 6569
intro 6570
dne 6571
intro 6572
gen 6573
intro 6574
gen 6575
mp 6468 6479 6576
mp 1727 6464 6577
intro 6578
imp 4324 3523
imp 3771 3536
imp 6581 89
imp 6582 89
imp 3465 6583
imp 6584 89
imp 6585 89
imp 4331 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 4330 6600
imp 6601 89
imp 6580 6602
imp 6603 89
+ 112 17
= 6605 0
imp 4455 6606
+ 337 375
* 59 6608
= 6609 17
imp 6610 89
imp 403 6611
imp 6612 89
imp 6613 89
imp 4427 6614
imp 6615 89
imp 6616 89
imp 3842 6617
imp 6618 89
imp 6619 89
imp 4461 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 4460 6634
imp 6635 89
imp 6607 6636
imp 6637 89
imp 4554 3125
+ 298 337
* 59 6640
= 6641 17
imp 6642 89
imp 403 6643
imp 6644 89
imp 6645 89
imp 4526 6646
imp 6647 89
imp 6648 89
imp 3978 6649
imp 6650 89
imp 6651 89
imp 4560 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 4559 6666
imp 6667 89
imp 6639 6668
imp 6669 89
* 296 1
* 377 6671
* 6672 233
* 338 17
= 6673 6674
* 299 112
s 6676
+ 6677 1
= 6678 4052
imp 6679 89
all 6680
imp 6681 89
+ 4057 6676
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 4050 6691
imp 6692 89
imp 6693 89
imp 252 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
* 1043 127
s 6703
+ 6704 1
= 6705 1923
imp 6706 89
all 6707
imp 6708 89
+ 1928 6703
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 6717 89
imp 1920 6718
imp 6719 89
imp 6720 89
imp 252 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
* 1511 234
s 6730
+ 6731 1
= 6732 1589
imp 6733 89
all 6734
imp 6735 89
+ 1594 6730
= 17 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6736 6742
imp 6743 89
imp 6744 89
imp 1586 6745
imp 6746 89
imp 6747 89
imp 252 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
+ 376 296
= 6757 338
+ 338 376
= 6759 299
* 1476 375
s 6761
+ 6762 1
= 6763 1660
imp 6764 89
all 6765
imp 6766 89
+ 1665 6761
= 17 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6767 6773
imp 6774 89
imp 6775 89
imp 1657 6776
imp 6777 89
imp 6778 89
imp 252 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 374 1923
imp 6788 89
all 6789
imp 6790 89
+ 1928 112
= 17 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 89
imp 1920 6800
imp 6801 89
imp 6802 89
imp 252 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
* 6674 1
* 6812 1686
= 6813 6676
= 4653 299
imp 6815 89
all 6816
imp 6817 89
= 1686 0
imp 6818 6819
= 2070 1043
imp 6821 89
all 6822
imp 6823 89
+ 1476 112
= 6825 1157
= 336 3953
imp 6827 89
all 6828
imp 6829 89
+ 3958 127
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 3950 6839
imp 6840 89
imp 6841 89
imp 252 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
+ 327 298
* 59 6851
= 6852 17
imp 6853 89
imp 403 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
imp 6859 89
imp 4698 6860
imp 6861 89
imp 6862 89
imp 6826 6863
imp 6864 89
imp 6865 89
all 6866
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
imp 6824 6877
imp 6878 89
imp 6820 6879
imp 6880 89
imp 6814 6881
imp 6811 6882
imp 6756 6883
imp 6787 6884
imp 6760 6885
+ 299 338
= 6887 1043
* 1157 337
s 6889
+ 6890 1
= 6891 3440
imp 6892 89
all 6893
imp 6894 89
+ 3445 6889
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 6903 89
imp 3437 6904
imp 6905 89
imp 6906 89
imp 252 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
= 374 1589
imp 6916 89
all 6917
imp 6918 89
+ 1594 112
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 1586 6928
imp 6929 89
imp 6930 89
imp 252 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
= 3531 6703
+ 1587 1
= 6941 1043
imp 6942 89
all 6943
imp 6944 89
= 3530 0
imp 6945 6946
= 2319 1511
imp 6948 89
all 6949
imp 6950 89
+ 1157 112
= 6952 1120
= 169 2794
imp 6954 89
all 6955
imp 6956 89
imp 6957 292
all 6958
all 6959
s 2504
* 6961 5
s 6962
= 297 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 234
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
imp 6976 89
imp 6960 6977
imp 6978 89
imp 6979 89
imp 252 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
= 336 4673
imp 6989 89
all 6990
imp 6991 89
+ 4678 127
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 4670 7001
imp 7002 89
imp 7003 89
imp 252 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
+ 253 327
* 59 7013
= 7014 17
imp 7015 89
imp 403 7016
imp 7017 89
imp 7018 89
imp 7012 7019
imp 7020 89
imp 7021 89
imp 6988 7022
imp 7023 89
imp 7024 89
imp 6953 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 6951 7039
imp 7040 89
imp 6947 7041
imp 7042 89
imp 6940 7043
imp 6939 7044
imp 3771 7045
imp 6915 7046
imp 6888 7047
all 7048
+ 1043 299
= 7050 1511
= 374 1660
imp 7052 89
all 7053
imp 7054 89
+ 1665 112
= 17 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
imp 7063 89
imp 1657 7064
imp 7065 89
imp 7066 89
imp 252 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
+ 1658 1
= 7076 1511
imp 7077 89
all 7078
imp 7079 89
= 6608 0
imp 7080 7081
= 2482 1476
imp 7083 89
all 7084
imp 7085 89
+ 1120 112
= 7087 2089
= 169 2897
imp 7089 89
all 7090
imp 7091 89
imp 7092 292
all 7093
all 7094
s 2690
* 7096 5
s 7097
= 297 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 234
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 89
imp 7095 7112
imp 7113 89
imp 7114 89
imp 252 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
= 336 6963
imp 7124 89
all 7125
imp 7126 89
+ 6968 127
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 6960 7136
imp 7137 89
imp 7138 89
imp 252 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
+ 1035 253
* 59 7148
= 7149 17
imp 7150 89
imp 403 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
imp 7156 89
imp 7123 7157
imp 7158 89
imp 7159 89
imp 7088 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7086 7174
imp 7175 89
imp 7082 7176
imp 7177 89
imp 6610 7178
imp 7075 7179
imp 4427 7180
imp 3842 7181
imp 7051 7182
all 7183
all 7184
+ 3438 1
= 7186 1476
imp 7187 89
all 7188
imp 7189 89
= 6640 0
imp 7190 7191
= 2669 1157
imp 7193 89
all 7194
imp 7195 89
+ 2089 112
= 7197 2341
= 169 5987
imp 7199 89
all 7200
imp 7201 89
imp 7202 292
all 7203
all 7204
s 2794
* 7206 5
s 7207
= 297 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 234
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
imp 7221 89
imp 7205 7222
imp 7223 89
imp 7224 89
imp 252 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
= 336 7098
imp 7234 89
all 7235
imp 7236 89
+ 7103 127
= 17 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7237 7243
imp 7244 89
imp 7245 89
imp 7095 7246
imp 7247 89
imp 7248 89
imp 252 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
+ 1156 1035
* 59 7258
= 7259 17
imp 7260 89
imp 403 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
imp 7266 89
imp 7233 7267
imp 7268 89
imp 7269 89
imp 7198 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7196 7284
imp 7285 89
imp 7192 7286
imp 7287 89
imp 6642 7288
imp 403 7289
imp 4526 7290
imp 3978 7291
imp 4560 7292
all 7293
all 7294
all 7295
+ 3815 1
= 7297 1157
imp 7298 89
all 7299
imp 7300 89
imp 7301 1102
= 2773 1120
imp 7303 89
all 7304
imp 7305 89
+ 2341 112
= 7307 2504
= 169 6090
imp 7309 89
all 7310
imp 7311 89
imp 7312 292
all 7313
all 7314
s 2897
* 7316 5
s 7317
= 297 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 234
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
imp 7331 89
imp 7315 7332
imp 7333 89
imp 7334 89
imp 252 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
= 336 7208
imp 7344 89
all 7345
imp 7346 89
+ 7213 127
= 17 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7347 7353
imp 7354 89
imp 7355 89
imp 7205 7356
imp 7357 89
imp 7358 89
imp 252 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 1190
imp 7368 89
imp 7369 89
imp 7343 7370
imp 7371 89
imp 7372 89
imp 7308 7373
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
imp 7306 7387
imp 7388 89
imp 7302 7389
imp 7390 89
imp 1096 7391
imp 403 7392
imp 6850 7393
imp 4698 7394
imp 6826 7395
all 7396
all 7397
all 7398
all 7399
= 1033 1120
+ 3951 1
= 7402 375
imp 7403 89
all 7404
imp 7405 89
imp 7406 1102
= 1104 2089
imp 7408 89
all 7409
imp 7410 89
= 1109 2690
s 5979
= 169 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 292
all 7418
all 7419
s 5987
* 7421 5
s 7422
= 297 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 234
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
imp 7436 89
imp 7420 7437
imp 7438 89
imp 7439 89
imp 252 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 1193
imp 7449 89
imp 7450 89
imp 7412 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7411 7465
imp 7466 89
imp 7407 7467
imp 7468 89
imp 1096 7469
imp 403 7470
imp 1094 7471
imp 6988 7472
imp 7401 7473
all 7474
all 7475
all 7476
all 7477
all 7478
spec 1225 338 2141
spec 7479 376 7480
spec 7400 233 7481
spec 7296 296 7482
spec 7185 6674 7483
spec 7049 377 7484
spec 6886 6671 7485
= 6759 1
+ 376 234
s 7488
+ 338 375
s 7490
= 7491 193
refl 7489
law 7493
subst 7492 7488 337 2141 7494
+ 234 375
+ 51 7496
+ 51 7497
= 1 7491
= 7491 1
+ 7497 51
+ 375 337
+ 51 7502
+ 7503 51
= 7504 1
+ 7496 51
+ 51 7506
+ 7502 51
+ 51 7508
= 7509 456
= 7508 1
+ 51 375
+ 234 7512
+ 375 456
+ 51 1104
= 7514 7515
+ 337 8
+ 5 2206
= 7517 7518
all 7519
spec 34 234 2141
spec 7520 51 7521
spec 7516 375 7522
+ 375 51
+ 234 7524
+ 337 51
+ 375 7526
= 7527 1104
+ 1 337
= 2206 7529
spec 15 375 2141
spec 7530 51 7531
refl 7525
law 7533
subst 7528 7524 7512 7532 7534
+ 7502 1
+ 375 2206
= 7536 7537
+ 337 5
+ 7539 1
= 7540 7517
all 7541
spec 23 234 2141
spec 7542 375 7543
spec 7538 51 7544
subst 7511 7525 7513 7535 7545
subst 7511 7513 7497 7523 7546
refl 7507
law 7548
subst 7510 7506 7497 7547 7549
+ 7503 1
+ 51 7536
= 7551 7552
+ 51 5
+ 7554 1
+ 51 8
= 7555 7556
all 7557
spec 23 51 2141
spec 7558 7496 7559
spec 7553 51 7560
subst 7505 7507 7498 7550 7561
s 7497
= 1 7504
+ 7497 0
s 7565
+ 7503 0
s 7567
= 7568 193
add0 7497
law 7570
refl 7566
law 7572
subst 7569 7565 7497 7571 7573
addS 7497 0
law 7575
subst 7505 7566 7563 7574 7576
refl 7501
law 7578
subst 7564 7501 7563 7577 7579
= 7490 1
+ 7512 234
+ 51 337
+ 7583 375
= 7584 1
+ 51 3530
+ 51 6608
= 7587 456
spec 7530 234 7531
refl 7586
law 7590
subst 7588 3530 7496 7589 7591
+ 7583 1
+ 51 2206
= 7593 7594
spec 7558 375 7559
spec 7595 234 7596
subst 7585 7586 7497 7592 7597
+ 1 375
= 7490 7599
= 338 1
= 1 7526
= 7526 1
+ 375 0
s 7604
+ 337 0
s 7606
= 7607 193
add0 375
law 7609
refl 7605
law 7611
subst 7608 7604 375 7610 7612
addS 375 0
law 7614
subst 7603 7605 376 7613 7615
refl 7524
law 7617
subst 7602 7524 376 7616 7618
subst 7601 7524 7512 7532 7619
refl 7488
law 7621
subst 7600 376 7512 7620 7622
subst 7581 7582 7497 7598 7623
subst 7492 7488 7497 7624 7494
subst 7500 7563 7501 7580 7625
subst 7500 7501 7498 7562 7626
subst 7499 7489 7498 7627 7494
+ 51 234
+ 7512 7629
+ 7583 7512
= 7631 1
+ 375 7629
+ 51 7633
+ 337 7512
+ 51 7635
= 7636 456
= 7635 1
+ 337 456
= 7639 7594
+ 298 8
+ 5 2326
= 7641 7642
all 7643
spec 34 375 2141
spec 7644 51 7645
spec 7640 234 7646
subst 7638 7586 7497 7592 7647
refl 7634
law 7649
subst 7637 7633 7497 7648 7650
spec 7595 7629 7596
subst 7632 7634 7498 7651 7652
+ 7512 296
+ 7583 376
= 7655 7593
= 376 1
+ 234 51
= 1104 7599
spec 15 234 2141
spec 7659 51 7660
= 1 7524
= 7524 1
+ 234 0
s 7664
= 7605 193
add0 234
law 7667
refl 7665
law 7669
subst 7666 7664 234 7668 7670
addS 234 0
law 7672
subst 7663 7665 296 7671 7673
refl 7658
law 7675
subst 7662 7658 296 7674 7676
subst 7657 7658 7629 7661 7677
refl 7654
law 7679
subst 7656 296 7629 7678 7680
+ 1 376
= 6759 7682
refl 6757
law 7684
subst 7683 376 7512 7620 7685
subst 7487 7654 7630 7681 7686
subst 7487 7630 7498 7653 7687
subst 7487 7498 7489 7628 7688
subst 7487 7489 338 7495 7689
mp 6758 7486 7690
= 374 1478
imp 7692 89
all 7693
imp 7694 89
+ 1483 112
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 1475 7704
imp 7705 89
imp 7706 89
imp 252 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
* 1476 112
s 7716
+ 7717 1
= 7718 1660
imp 7719 89
all 7720
imp 7721 89
+ 1665 7716
= 17 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7722 7728
imp 7729 89
imp 7730 89
imp 1657 7731
imp 7732 89
imp 7733 89
imp 252 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7715 7742
spec 1027 337 2141
spec 7743 17 7744
mp 1796 7745 2141
mp 6756 7691 7746
* 1511 112
s 7748
+ 7749 1
= 7750 1589
imp 7751 89
all 7752
imp 7753 89
+ 1594 7748
= 17 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7754 7760
imp 7761 89
imp 7762 89
imp 1586 7763
imp 7764 89
imp 7765 89
imp 252 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 5556 7774
spec 1027 375 2141
spec 7775 5 7776
mp 1820 7777 2141
mp 6729 7747 7778
* 1043 112
s 7780
+ 7781 1
= 7782 1923
imp 7783 89
all 7784
imp 7785 89
+ 1928 7780
= 17 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7786 7792
imp 7793 89
imp 7794 89
imp 1920 7795
imp 7796 89
imp 7797 89
imp 252 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 2659 7806
spec 1027 234 2141
spec 7807 1 7808
mp 2473 7809 2141
mp 6702 7779 7810
* 6674 377
* 7812 1686
= 7813 1
* 5 6671
* 7815 127
* 376 7816
* 377 1
* 7818 112
* 296 7819
+ 7817 7820
* 17 377
* 7822 234
* 338 7823
* 6674 5
* 7825 127
* 376 7826
+ 7824 7827
= 7828 1
* 376 17
* 296 17
+ 7830 7831
* 338 112
* 376 112
+ 7833 7834
* 193 112
= 7835 7836
= 1 298
= 1 7490
subst 7839 7488 337 2141 7622
refl 337
law 7841
subst 7838 337 7488 7840 7842
= 7835 1
+ 5604 5628
+ 17 7845
+ 17 7846
* 7489 17
* 7491 112
= 1 7849
= 7849 1
* 7498 17
+ 51 7503
* 7853 112
= 7854 1
* 51 17
* 7497 17
+ 7856 7857
* 51 112
* 7503 112
+ 7859 7860
= 7861 1
+ 17 7857
+ 112 7860
= 7864 113
= 7860 1
* 7496 17
+ 7856 7867
* 7502 112
+ 7859 7869
= 7870 1
+ 17 7867
+ 112 7869
= 7873 113
= 7869 1
+ 5614 5641
+ 5616 6349
= 7877 1
+ 5604 5641
* 112 375
+ 7880 6349
+ 7880 1
= 7881 7882
refl 7879
law 7884
subst 7883 5641 5628 6354 7885
+ 1 6349
= 7877 7887
refl 7876
law 7889
subst 7888 5614 5604 5622 7890
subst 7878 7879 7845 7886 7891
* 7502 1
+ 5592 5591
= 7893 7894
* 7539 1
+ 5591 59
= 7896 7897
all 7898
spec 80 234 2141
spec 7899 375 7900
spec 7895 17 7901
subst 7875 7876 7845 7892 7902
refl 7872
law 7904
subst 7874 7867 7845 7903 7905
+ 1 7869
= 7870 7907
spec 56 17 2141
refl 7868
law 7910
subst 7908 7856 17 7909 7911
subst 7871 7872 7846 7906 7912
* 7503 1
+ 55 7893
= 7914 7915
* 7554 1
+ 55 59
= 7917 7918
all 7919
spec 80 51 2141
spec 7920 7496 7921
spec 7916 17 7922
subst 7866 7868 7846 7913 7923
refl 7863
law 7925
subst 7865 7857 7846 7924 7926
+ 1 7860
= 7861 7928
refl 7858
law 7930
subst 7929 7856 17 7909 7931
subst 7862 7863 7847 7927 7932
* 7853 1
+ 55 7914
= 7934 7935
spec 7920 7497 7921
spec 7936 17 7937
subst 7855 7858 7847 7933 7938
= 7849 5643
refl 7848
law 7941
subst 7940 7489 7498 7627 7942
subst 7851 7852 7847 7939 7943
subst 7850 7848 7847 7944 7942
+ 17 5628
+ 17 5604
+ 7946 7947
* 112 337
+ 112 7949
+ 112 7880
+ 7950 7951
= 7952 1
+ 5628 7947
+ 17 7954
+ 7949 7951
+ 112 7956
= 7957 113
= 7956 1
+ 5628 5604
+ 17 7960
+ 7949 7880
+ 112 7962
= 7963 113
+ 7949 1
+ 1 7949
= 7965 7966
spec 15 5628 2141
spec 7967 5604 7968
refl 7961
law 7970
subst 7964 7960 7845 7969 7971
+ 7949 113
+ 112 7965
= 7973 7974
* 127 298
+ 7976 8
+ 7976 1
+ 5 7978
= 7977 7979
all 7980
spec 34 5628 2141
spec 7981 17 7982
spec 7975 5604 7983
subst 7959 7961 7846 7972 7984
refl 7955
law 7986
subst 7958 7954 7846 7985 7987
+ 7950 1
= 7989 7974
+ 127 5
+ 7991 1
+ 127 8
= 7992 7993
all 7994
spec 23 17 2141
spec 7995 5628 7996
spec 7990 7947 7997
subst 7953 7955 7847 7988 7998
+ 7946 7831
+ 7950 7834
= 8001 7989
= 7834 1
* 7629 17
* 7512 112
= 8005 1
+ 7856 5614
+ 7859 5616
= 8008 1
+ 17 5614
+ 112 5616
= 8011 113
refl 8010
law 8013
subst 8012 5614 5604 5622 8014
+ 1 5616
= 8008 8016
refl 8007
law 8018
subst 8017 7856 17 7909 8019
subst 8009 8010 7947 8015 8020
* 7512 1
+ 55 5592
= 8022 8023
spec 7920 234 7921
spec 8024 17 8025
subst 8006 8007 7947 8021 8026
= 7834 5643
refl 7831
law 8029
subst 8028 296 7629 7678 8030
subst 8003 8004 7947 8027 8031
refl 8000
law 8033
subst 8002 7831 7947 8032 8034
+ 1 7834
= 7835 8036
= 7833 1
* 7512 17
* 7583 112
= 8040 1
+ 7856 5641
+ 7859 6349
= 8043 1
+ 17 5641
+ 112 6349
= 8046 113
refl 8045
law 8048
subst 8047 5641 5628 6354 8049
= 8043 7887
refl 8042
law 8052
subst 8051 7856 17 7909 8053
subst 8044 8045 7946 8050 8054
* 7583 1
+ 55 5591
= 8056 8057
spec 7920 375 7921
spec 8058 17 8059
subst 8041 8042 7946 8055 8060
= 7833 5643
refl 7830
law 8063
subst 8062 376 7512 7620 8064
subst 8038 8039 7946 8061 8065
refl 7832
law 8067
subst 8037 7830 7946 8066 8068
subst 7844 8000 7948 8035 8069
subst 7844 7948 7847 7999 8070
subst 7844 7847 7848 7945 8071
subst 7837 7488 337 7843 8072
* 338 1
+ 8074 7827
= 8075 7835
= 1 7823
+ 375 296
= 8078 337
imp 2204 1102
imp 2116 5403
imp 8081 89
imp 8082 89
imp 2212 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 2210 8097
imp 8098 89
imp 8080 8099
imp 8100 89
+ 337 376
= 8102 298
* 70 234
= 8104 112
imp 6811 8105
imp 1796 8106
imp 2449 8107
imp 8103 8108
imp 5719 8109
+ 298 338
= 8111 327
= 2393 127
imp 6939 8113
imp 2635 8114
imp 5777 8115
imp 8112 8116
imp 5751 8117
all 8118
+ 327 299
= 8120 253
imp 7075 2557
imp 1184 8122
imp 1147 8123
imp 8121 8124
imp 5816 8125
all 8126
all 8127
imp 403 1186
imp 2236 8129
imp 2116 8130
imp 2212 8131
imp 5881 8132
all 8133
all 8134
all 8135
imp 5894 1102
imp 5927 1190
imp 8138 89
imp 8139 89
imp 2924 8140
imp 8141 89
imp 8142 89
imp 5903 8143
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
imp 8154 89
all 8155
imp 8156 89
imp 5901 8157
imp 8158 89
imp 8137 8159
imp 8160 89
imp 2392 1443
imp 2368 8162
imp 2332 8163
imp 8161 8164
all 8165
all 8166
all 8167
all 8168
= 5966 375
imp 8170 89
all 8171
imp 8172 89
imp 8173 1102
= 1104 1148
imp 8175 89
all 8176
imp 8177 89
= 1109 2333
imp 6014 1193
imp 8180 89
imp 8181 89
imp 8179 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8178 8196
imp 8197 89
imp 8174 8198
imp 8199 89
= 1033 1119
imp 2531 1444
imp 8201 8202
imp 8200 8203
all 8204
all 8205
all 8206
all 8207
all 8208
spec 1453 337 2141
spec 8209 375 8210
spec 8169 127 8211
spec 8136 296 8212
spec 8128 17 8213
spec 8119 5 8214
spec 8110 6671 8215
mp 8101 8216 2141
= 8102 1
subst 7839 7488 7497 7624 7622
= 8102 2206
refl 8078
law 8221
subst 8220 296 7629 7678 8222
subst 8218 7633 7497 7648 8223
subst 8218 7497 7488 8219 8224
subst 8218 7488 337 2141 8225
mp 8079 8217 8226
mp 1796 8227 2141
mp 1820 8228 2141
mp 6702 8229 7810
refl 7816
law 8231
subst 8077 7816 17 8230 8232
* 376 1
+ 7833 8234
= 8235 7835
= 1 7826
= 7488 337
imp 4495 2487
imp 4526 2561
imp 8240 89
imp 8241 89
imp 2116 8242
imp 8243 89
imp 8244 89
imp 4502 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 4500 8259
imp 8260 89
imp 8239 8261
imp 8262 89
= 2319 299
imp 8264 89
all 8265
imp 8266 89
imp 8267 1102
= 2070 327
imp 8269 89
all 8270
imp 8271 89
= 6825 1156
imp 6850 1190
imp 8274 89
imp 8275 89
imp 2368 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
imp 8281 89
all 8282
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
imp 8272 8293
imp 8294 89
imp 8268 8295
imp 8296 89
= 7490 298
* 6812 127
= 8299 112
imp 2659 8300
imp 6756 8301
imp 2449 8302
imp 8298 8303
imp 8297 8304
= 2482 1043
imp 8306 89
all 8307
imp 8308 89
imp 8309 5688
= 2319 253
imp 8311 89
all 8312
imp 8313 89
= 6952 1119
imp 7012 5695
imp 8316 89
imp 8317 89
imp 2531 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8314 8335
imp 8336 89
imp 8310 8337
imp 8338 89
+ 299 337
= 8340 327
= 1539 127
imp 5556 8342
imp 3771 8343
imp 5777 8344
imp 8341 8345
imp 8339 8346
all 8347
= 2669 1511
imp 8349 89
all 8350
imp 8351 89
imp 8352 5720
= 2482 1035
imp 8354 89
all 8355
imp 8356 89
= 7087 1148
imp 7147 5727
imp 8359 89
imp 8360 89
imp 2717 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8357 8378
imp 8379 89
imp 8353 8380
imp 8381 89
+ 1043 298
= 8383 253
imp 7715 2394
imp 4427 8385
imp 1147 8386
imp 8384 8387
imp 8382 8388
all 8389
all 8390
= 2773 1476
imp 8392 89
all 8393
imp 8394 89
imp 8395 5785
= 2669 1156
imp 8397 89
all 8398
imp 8399 89
= 7197 1111
imp 7257 5792
imp 8402 89
imp 8403 89
imp 2821 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 89
all 8410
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
imp 8400 8421
imp 8422 89
imp 8396 8423
imp 8424 89
imp 403 2557
imp 4526 8426
imp 2116 8427
imp 4502 8428
imp 8425 8429
all 8430
all 8431
all 8432
= 2878 1157
imp 8434 89
all 8435
imp 8436 89
imp 8437 1102
= 2773 1119
imp 8439 89
all 8440
imp 8441 89
= 7307 2081
imp 2924 7370
imp 8444 89
imp 8445 89
imp 8443 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8442 8460
imp 8461 89
imp 8438 8462
imp 8463 89
imp 6850 1443
imp 2368 8465
imp 8273 8466
imp 8464 8467
all 8468
all 8469
all 8470
all 8471
spec 8209 376 8210
spec 8472 112 8473
spec 8433 234 8474
spec 8391 17 8475
spec 8348 377 8476
spec 8305 1 8477
mp 8263 8478 2141
mp 8238 8479 2141
mp 1796 8480 2141
mp 6729 8481 7778
mp 2473 8482 2141
refl 7819
law 8484
subst 8237 7819 17 8483 8485
subst 8236 17 7819 8486 8068
subst 8076 17 7816 8233 8487
subst 7829 7832 6674 8073 8488
* 5 112
* 1 8490
* 112 234
* 5 8492
* 1 8493
* 234 375
* 112 8495
* 5 8496
* 1 8497
* 5 7880
* 1 8499
* 5 127
* 1 8501
* 127 234
* 5 8503
* 1 8504
* 127 8495
* 5 8506
* 1 8507
* 127 375
* 5 8509
* 1 8510
+ 8508 8511
+ 8505 8512
+ 8502 8513
+ 8500 8514
+ 8498 8515
+ 8494 8516
+ 8491 8517
= 1 7828
+ 8498 8500
+ 8494 8520
+ 8491 8521
+ 8514 8522
* 17 8495
* 5 8524
* 375 337
* 234 8526
* 17 8527
* 5 8528
* 234 337
* 17 8530
* 5 8531
+ 8529 8532
+ 8525 8533
+ 5605 8534
* 17 127
* 5 8536
* 17 8509
* 5 8538
* 127 8526
* 17 8540
* 5 8541
* 127 337
* 17 8543
* 5 8544
+ 8542 8545
+ 8539 8546
+ 8537 8547
+ 8535 8548
= 8549 1
+ 8500 8513
+ 8498 8551
+ 8494 8552
+ 8491 8553
+ 8502 8554
+ 8545 8534
+ 8542 8556
+ 8539 8557
+ 8537 8558
+ 5605 8559
= 8560 1
+ 8502 8553
+ 8491 8562
+ 5605 8558
+ 8537 8564
+ 8537 1
= 8565 8566
= 8564 1
+ 8502 8552
+ 8494 8569
+ 5605 8557
+ 8539 8571
+ 8539 1
= 8572 8573
= 8571 1
+ 8502 8551
+ 8498 8576
+ 5605 8556
+ 8542 8578
+ 8542 1
= 8579 8580
+ 8545 1
+ 5605 8582
+ 5605 1
+ 8545 8584
= 8583 8585
* 17 7880
+ 8587 8
+ 8587 1
+ 5 8589
= 8588 8590
all 8591
spec 34 8502 2141
spec 8592 8500 8593
spec 8586 8513 8594
refl 8577
law 8596
subst 8581 8576 8515 8595 8597
+ 5605 8580
+ 8542 8584
= 8599 8600
spec 8592 8498 8593
spec 8601 8551 8602
subst 8575 8577 8516 8598 8603
refl 8570
law 8605
subst 8574 8569 8516 8604 8606
+ 5605 8573
+ 8539 8584
= 8608 8609
spec 8592 8494 8593
spec 8610 8552 8611
subst 8568 8570 8517 8607 8612
refl 8563
law 8614
subst 8567 8562 8517 8613 8615
+ 5605 8566
+ 8537 8584
= 8617 8618
spec 8592 8491 8593
spec 8619 8553 8620
subst 8561 8563 8518 8616 8621
+ 8513 8522
+ 8502 8623
+ 8534 8548
+ 5605 8625
= 8626 8584
= 8625 1
+ 8500 8512
+ 8498 8629
+ 8494 8630
+ 8491 8631
+ 8505 8632
+ 8545 8533
+ 8542 8634
+ 8539 8635
+ 8537 8636
+ 8525 8637
= 8638 1
+ 8505 8631
+ 8491 8640
+ 8525 8636
+ 8537 8642
= 8643 8566
= 8642 1
+ 8505 8630
+ 8494 8646
+ 8525 8635
+ 8539 8648
= 8649 8573
= 8648 1
+ 8505 8629
+ 8498 8652
+ 8525 8634
+ 8542 8654
= 8655 8580
+ 8525 8582
+ 8525 1
+ 8545 8658
= 8657 8659
* 112 8526
* 17 8661
+ 8662 8
+ 8662 1
+ 5 8664
= 8663 8665
all 8666
spec 34 8505 2141
spec 8667 8500 8668
spec 8660 8512 8669
refl 8653
law 8671
subst 8656 8652 8551 8670 8672
+ 8525 8580
+ 8542 8658
= 8674 8675
spec 8667 8498 8668
spec 8676 8629 8677
subst 8651 8653 8552 8673 8678
refl 8647
law 8680
subst 8650 8646 8552 8679 8681
+ 8525 8573
+ 8539 8658
= 8683 8684
spec 8667 8494 8668
spec 8685 8630 8686
subst 8645 8647 8553 8682 8687
refl 8641
law 8689
subst 8644 8640 8553 8688 8690
+ 8525 8566
+ 8537 8658
= 8692 8693
spec 8667 8491 8668
spec 8694 8631 8695
subst 8639 8641 8554 8691 8696
+ 8512 8522
+ 8505 8698
+ 8533 8548
+ 8525 8700
= 8701 8658
= 8700 1
+ 8500 8511
+ 8498 8704
+ 8494 8705
+ 8491 8706
+ 8508 8707
+ 8545 8532
+ 8542 8709
+ 8539 8710
+ 8537 8711
+ 8529 8712
= 8713 1
+ 8508 8706
+ 8491 8715
+ 8529 8711
+ 8537 8717
= 8718 8566
= 8717 1
+ 8508 8705
+ 8494 8721
+ 8529 8710
+ 8539 8723
= 8724 8573
= 8723 1
+ 8508 8704
+ 8498 8727
+ 8529 8709
+ 8542 8729
= 8730 8580
+ 8529 8582
+ 8529 1
+ 8545 8733
= 8732 8734
* 337 298
* 375 8736
* 112 8737
* 17 8738
+ 8739 8
+ 8739 1
+ 5 8741
= 8740 8742
all 8743
spec 34 8508 2141
spec 8744 8500 8745
spec 8735 8511 8746
refl 8728
law 8748
subst 8731 8727 8629 8747 8749
+ 8529 8580
+ 8542 8733
= 8751 8752
spec 8744 8498 8745
spec 8753 8704 8754
subst 8726 8728 8630 8750 8755
refl 8722
law 8757
subst 8725 8721 8630 8756 8758
+ 8529 8573
+ 8539 8733
= 8760 8761
spec 8744 8494 8745
spec 8762 8705 8763
subst 8720 8722 8631 8759 8764
refl 8716
law 8766
subst 8719 8715 8631 8765 8767
+ 8529 8566
+ 8537 8733
= 8769 8770
spec 8744 8491 8745
spec 8771 8706 8772
subst 8714 8716 8632 8768 8773
+ 8511 8522
+ 8508 8775
+ 8532 8548
+ 8529 8777
= 8778 8733
= 8777 1
+ 8511 8521
+ 8491 8781
+ 8532 8547
+ 8537 8783
= 8784 8566
= 8783 1
+ 8511 8520
+ 8494 8787
+ 8532 8546
+ 8539 8789
= 8790 8573
= 8789 1
+ 8511 8500
+ 8498 8793
+ 8532 8545
+ 8542 8795
= 8796 8580
+ 8532 1
+ 1 8532
= 8798 8799
spec 15 8511 2141
spec 8800 8500 8801
refl 8794
law 8803
subst 8797 8793 8704 8802 8804
+ 8532 8580
+ 8542 8798
= 8806 8807
* 375 298
* 112 8809
* 17 8810
+ 8811 8
+ 8811 1
+ 5 8813
= 8812 8814
all 8815
spec 34 8511 2141
spec 8816 8498 8817
spec 8808 8500 8818
subst 8792 8794 8705 8805 8819
refl 8788
law 8821
subst 8791 8787 8705 8820 8822
+ 8532 8573
+ 8539 8798
= 8824 8825
spec 8816 8494 8817
spec 8826 8520 8827
subst 8786 8788 8706 8823 8828
refl 8782
law 8830
subst 8785 8781 8706 8829 8831
+ 8532 8566
+ 8537 8798
= 8833 8834
spec 8816 8491 8817
spec 8835 8521 8836
subst 8780 8782 8707 8832 8837
refl 8776
law 8839
subst 8779 8775 8707 8838 8840
+ 8533 1
+ 8529 8798
= 8842 8843
+ 8739 5
+ 8845 1
= 8846 8740
all 8847
spec 23 8508 2141
spec 8848 8511 8849
spec 8844 8522 8850
subst 8703 8776 8708 8841 8851
subst 8703 8708 8632 8774 8852
refl 8699
law 8854
subst 8702 8698 8632 8853 8855
+ 8534 1
+ 8525 8842
= 8857 8858
+ 8662 5
+ 8860 1
= 8861 8663
all 8862
spec 23 8505 2141
spec 8863 8512 8864
spec 8859 8522 8865
subst 8628 8699 8633 8856 8866
subst 8628 8633 8554 8697 8867
refl 8624
law 8869
subst 8627 8623 8554 8868 8870
+ 8535 1
+ 5605 8857
= 8872 8873
+ 8587 5
+ 8875 1
= 8876 8588
all 8877
spec 23 8502 2141
spec 8878 8513 8879
spec 8874 8522 8880
subst 8550 8624 8555 8871 8881
subst 8550 8555 8518 8622 8882
+ 8514 7820
+ 8535 7827
= 8885 8872
= 7827 1
+ 8491 8500
* 7629 8888
+ 8537 8545
* 7512 8890
= 8891 1
+ 8494 8498
+ 8888 8893
+ 8539 8542
+ 8890 8895
= 8896 1
+ 8500 8893
+ 8491 8898
+ 8545 8895
+ 8537 8900
= 8901 8566
= 8900 1
+ 8500 8498
+ 8494 8904
+ 8545 8542
+ 8539 8906
= 8907 8573
+ 1 8545
= 8582 8909
spec 15 8500 2141
spec 8910 8498 8911
refl 8905
law 8913
subst 8908 8904 8520 8912 8914
+ 8545 8573
+ 8539 8582
= 8916 8917
* 234 298
* 112 8919
* 17 8920
+ 8921 8
+ 8921 1
+ 5 8923
= 8922 8924
all 8925
spec 34 8500 2141
spec 8926 8494 8927
spec 8918 8498 8928
subst 8903 8905 8521 8915 8929
refl 8899
law 8931
subst 8902 8898 8521 8930 8932
+ 8890 1
+ 8537 8582
= 8934 8935
* 17 8492
+ 8937 5
+ 8938 1
+ 8937 8
= 8939 8940
all 8941
spec 23 8491 2141
spec 8942 8500 8943
spec 8936 8893 8944
subst 8897 8899 8522 8933 8945
* 51 8888
* 234 8888
+ 8947 8948
* 51 8890
* 375 8890
+ 8950 8951
= 8952 1
+ 8888 8948
+ 8890 8951
= 8955 8934
= 8951 1
* 234 8491
* 234 8500
+ 8958 8959
* 375 8537
* 375 8545
+ 8961 8962
= 8963 1
+ 8494 8959
+ 8539 8962
= 8966 8573
= 8962 1
* 234 8499
* 1 8969
* 375 8544
* 5 8971
= 8972 59
= 8971 1
* 234 7880
* 5 8975
* 375 8543
* 17 8977
= 8978 70
= 8977 1
* 8492 375
* 8509 1
* 127 5592
= 8982 8983
* 5639 1
* 234 59
= 8985 8986
all 8987
spec 86 112 2141
spec 8988 234 8989
spec 8984 375 8990
* 2144 375
* 375 127
* 8993 337
= 8994 6338
spec 5620 112 5621
refl 8992
law 8997
subst 8995 2144 8492 8996 8998
= 1 8994
* 8993 1
* 127 1
* 375 9002
= 9001 9003
spec 5657 112 5658
spec 9004 375 9005
subst 9000 8992 8975 9006 8998
subst 8980 8992 8981 8999 9007
subst 8980 8981 8496 8991 9008
refl 8976
law 9010
subst 8979 8975 8496 9009 9011
* 5626 7880
spec 5631 7880 5637
* 5639 7880
* 5641 8543
* 1 8543
= 9016 9017
refl 9015
law 9019
subst 9018 5639 5626 5645 9020
= 1 9016
spec 5652 7880 5659
subst 9022 9015 8969 9023 9020
subst 8974 9015 9013 9021 9024
subst 8974 9013 8976 9014 9025
subst 8974 8976 8497 9012 9026
refl 8970
law 9028
subst 8973 8969 8497 9027 9029
* 1 234
* 9031 8499
* 6358 1
* 5 5592
= 9033 9034
spec 86 1 2141
spec 85 234 9036
spec 9035 8499 9037
* 2311 8499
* 6366 8544
* 1 8544
= 9040 9041
spec 5620 1 5621
refl 9039
law 9044
subst 9042 2311 9031 9043 9045
= 1 9040
* 6366 1
* 375 59
= 9048 9049
spec 5657 1 5658
spec 9050 8499 9051
subst 9047 9039 8959 9052 9045
subst 8968 9039 9032 9046 9053
subst 8968 9032 8970 9038 9054
subst 8968 8970 8498 9030 9055
refl 8965
law 9057
subst 8967 8959 8498 9056 9058
+ 1 8962
= 8963 9060
= 8961 1
* 234 8490
* 1 9063
* 375 8536
* 5 9065
= 9066 59
= 9065 1
* 5 2144
* 17 8993
= 9070 70
refl 9069
law 9072
subst 9071 2144 8492 8996 9073
* 5626 112
spec 5631 112 5637
* 5639 112
* 5641 127
* 1 127
= 9078 9079
refl 9077
law 9081
subst 9080 5639 5626 5645 9082
= 1 9078
spec 5652 112 5659
subst 9084 9077 9063 9085 9082
subst 9068 9077 9075 9083 9086
subst 9068 9075 9069 9076 9087
subst 9068 9069 8493 9074 9088
refl 9064
law 9090
subst 9067 9063 8493 9089 9091
* 9031 8490
spec 9035 8490 9037
* 2311 8490
* 6366 8536
* 1 8536
= 9096 9097
refl 9095
law 9099
subst 9098 2311 9031 9043 9100
= 1 9096
spec 9050 8490 9051
subst 9102 9095 8958 9103 9100
subst 9062 9095 9093 9101 9104
subst 9062 9093 9064 9094 9105
subst 9062 9064 8494 9092 9106
refl 8960
law 9108
subst 9061 8958 8494 9107 9109
subst 8964 8965 8893 9059 9110
* 375 8566
+ 8961 5592
= 9112 9113
* 337 8
+ 5653 5591
= 9115 9116
all 9117
spec 74 234 2141
spec 9118 8491 9119
spec 9114 8500 9120
subst 8957 8960 8893 9111 9121
refl 8954
law 9123
subst 8956 8948 8893 9122 9124
+ 1 8951
= 8952 9126
= 8950 1
* 51 8491
* 51 8500
+ 9129 9130
* 51 8537
* 51 8545
+ 9132 9133
= 9134 1
+ 8491 9130
+ 8537 9133
= 9137 8566
spec 56 8500 2141
refl 9136
law 9140
subst 9138 9130 8500 9139 9141
+ 1 9133
= 9134 9143
spec 56 8491 2141
refl 9131
law 9146
subst 9144 9129 8491 9145 9147
subst 9135 9136 8888 9142 9148
* 51 8566
+ 9132 55
= 9150 9151
* 51 8
+ 238 55
= 9153 9154
all 9155
spec 74 51 2141
spec 9156 8491 9157
spec 9152 8500 9158
subst 9128 9131 8888 9149 9159
refl 8949
law 9161
subst 9127 8947 8888 9160 9162
subst 8953 8954 8894 9125 9163
spec 8024 8888 8025
subst 8892 8949 8894 9164 9165
subst 8892 8894 8522 8946 9166
* 7629 7819
* 7512 7826
= 9169 8022
= 7826 1
* 1 6358
+ 64 9172
* 9173 112
* 5 6360
+ 5609 9175
* 9176 127
= 9177 1
* 64 112
* 9172 112
+ 9179 9180
* 5609 127
* 9175 127
+ 9182 9183
= 9184 1
+ 8491 9180
+ 8537 9183
= 9187 8566
= 9183 1
* 6358 112
* 1 9190
* 6360 127
* 5 9192
= 9193 59
= 9192 1
* 5 5616
* 337 127
* 17 9197
= 9198 70
spec 6352 112 6353
refl 9196
law 9201
subst 9199 5616 7880 9200 9202
spec 6363 112 6364
subst 9195 9196 8499 9203 9204
refl 9191
law 9206
subst 9194 9190 8499 9205 9207
* 9175 1
* 5 6361
= 9209 9210
spec 85 6358 9036
spec 9211 112 9212
subst 9189 9191 8500 9208 9213
refl 9186
law 9215
subst 9188 9180 8500 9214 9216
+ 1 9183
= 9184 9218
* 5609 1
* 5 70
= 9220 9221
spec 85 5 9036
spec 9222 112 9223
refl 9181
law 9225
subst 9219 9179 8491 9224 9226
subst 9185 9186 8888 9217 9227
* 9176 1
+ 9220 9209
= 9229 9230
+ 5611 5
* 9232 1
+ 5675 59
= 9233 9234
all 9235
spec 80 64 2141
spec 9236 9172 9237
spec 9231 112 9238
subst 9178 9181 8888 9228 9239
= 7826 9079
= 7825 1
+ 5 6358
* 9243 1
+ 17 6360
* 9245 5
= 9246 1
+ 59 9033
* 6360 5
+ 69 9249
= 9250 1
+ 64 9033
+ 5609 9249
+ 5609 1
= 9253 9254
= 9249 1
* 5 5619
* 5 337
* 17 9258
= 9259 1
* 64 375
spec 9222 375 9223
* 69 337
= 9263 6338
* 1 17
= 70 9265
spec 66 5 2141
spec 9266 1 9267
refl 2393
law 9269
subst 9264 59 64 9268 9270
= 1 9263
spec 5635 1 5636
spec 84 375 9273
subst 9272 2393 9257 9274 9270
subst 9260 2393 9261 9271 9275
subst 9260 9261 9172 9262 9276
* 17 5653
= 9278 70
spec 6352 1 6353
refl 9034
law 9281
subst 9279 5592 5619 9280 9282
spec 6363 1 6364
subst 9256 9034 9257 9283 9284
subst 9256 9257 9172 9277 9285
refl 9252
law 9287
subst 9255 9033 9172 9286 9288
+ 1 9249
= 9250 9290
refl 9248
law 9292
subst 9291 59 64 9268 9293
subst 9251 9252 9173 9289 9294
* 9245 1
+ 70 6361
= 9296 9297
* 135 1
+ 478 59
= 9299 9300
all 9301
spec 80 5 2141
spec 9302 6358 9303
spec 9298 1 9304
subst 9247 9248 9173 9295 9305
= 7825 64
= 6674 1
* 7512 5
* 7583 17
= 9310 1
+ 238 6366
+ 7856 6368
= 9313 1
+ 5 6366
+ 17 6368
= 9316 25
refl 9315
law 9318
subst 9317 6366 6358 6371 9319
+ 1 6368
= 9313 9321
spec 56 5 2141
refl 9312
law 9324
subst 9322 238 5 9323 9325
subst 9314 9315 9243 9320 9326
spec 8058 5 8059
subst 9311 9312 9243 9327 9328
= 6674 9265
refl 377
law 9331
subst 9330 376 7512 7620 9332
subst 9308 9309 9243 9329 9333
refl 7818
law 9335
subst 9307 377 9243 9334 9336
subst 9242 9244 9173 9306 9337
subst 9241 7818 9173 9338 8485
subst 9171 9174 8888 9240 9339
refl 9168
law 9341
subst 9170 7819 8888 9340 9342
* 1 7826
= 7827 9344
refl 7820
law 9346
subst 9345 296 7629 7678 9347
subst 8887 9168 8889 9343 9348
subst 8887 8889 8522 9167 9349
refl 8884
law 9351
subst 8886 7820 8522 9350 9352
+ 1 7827
= 7828 9354
= 7824 1
+ 8502 8505
* 7512 9357
+ 5605 8525
* 7583 9359
= 9360 1
+ 9357 8512
+ 9359 1
+ 5605 8658
= 9363 9364
spec 8878 8505 8879
spec 9365 8512 9366
* 51 9357
* 375 9357
+ 9368 9369
* 51 9359
* 337 9359
+ 9371 9372
= 9373 1
+ 9357 9369
+ 9359 9372
= 9376 9363
= 9372 1
+ 8511 8508
spec 8800 8508 8801
* 375 8502
* 375 8505
+ 9381 9382
* 337 5605
* 337 8525
+ 9384 9385
= 9386 1
+ 8511 9382
+ 8532 9385
= 9389 8798
= 9385 1
* 375 8504
* 1 9392
* 337 8524
* 5 9394
= 9395 59
= 9394 1
* 375 8503
* 5 9398
* 337 8495
* 17 9400
= 9401 70
= 9400 1
* 375 234
* 127 9404
* 337 375
* 234 9406
= 9407 2311
spec 6352 234 6353
refl 9405
law 9410
subst 9408 9404 8495 9409 9411
* 8509 234
* 8530 1
* 234 5591
= 9414 9415
all 9050
spec 86 127 2141
spec 9417 375 9418
spec 9416 234 9419
* 8993 234
* 337 234
* 9422 375
= 9423 5619
spec 6352 127 6353
refl 9421
law 9426
subst 9424 8993 8509 9425 9427
= 1 9423
* 9422 1
* 337 2311
= 9430 9431
spec 6383 127 6384
spec 9432 234 9433
subst 9429 9421 9398 9434 9427
subst 9403 9421 9413 9428 9435
subst 9403 9413 9405 9420 9436
subst 9403 9405 8506 9412 9437
refl 9399
law 9439
subst 9402 9398 8506 9438 9440
* 6358 8503
spec 6363 8503 6364
* 6366 8503
* 6368 8495
* 1 8495
= 9445 9446
refl 9444
law 9448
subst 9447 6366 6358 6371 9449
= 1 9445
spec 6378 8503 6385
subst 9451 9444 9392 9452 9449
subst 9397 9444 9442 9450 9453
subst 9397 9442 9399 9443 9454
subst 9397 9399 8507 9441 9455
refl 9393
law 9457
subst 9396 9392 8507 9456 9458
* 5619 8504
* 9258 1
* 5 5591
= 9461 9462
spec 85 375 9036
spec 9463 8504 9464
* 5592 8504
* 5653 8524
* 1 8524
= 9467 9468
refl 9466
law 9470
subst 9469 5592 5619 9280 9471
= 1 9467
spec 6383 1 6384
spec 5656 8504 9474
subst 9473 9466 9382 9475 9471
subst 9391 9466 9460 9472 9476
subst 9391 9460 9393 9465 9477
subst 9391 9393 8508 9459 9478
refl 9388
law 9480
subst 9390 9382 8508 9479 9481
+ 1 9385
= 9386 9483
= 9384 1
* 375 8501
* 1 9486
* 337 5604
* 5 9488
= 9489 59
= 9488 1
* 5 8993
* 17 9422
= 9493 70
refl 9492
law 9495
subst 9494 8993 8509 9425 9496
* 6358 127
spec 6363 127 6364
* 6366 127
* 6368 234
= 9501 9031
refl 9500
law 9503
subst 9502 6366 6358 6371 9504
= 1 9501
spec 6378 127 6385
subst 9506 9500 9486 9507 9504
subst 9491 9500 9498 9505 9508
subst 9491 9498 9492 9499 9509
subst 9491 9492 8510 9497 9510
refl 9487
law 9512
subst 9490 9486 8510 9511 9513
* 5619 8501
spec 9463 8501 9464
* 5592 8501
* 5653 5604
* 1 5604
= 9518 9519
refl 9517
law 9521
subst 9520 5592 5619 9280 9522
= 1 9518
spec 5656 8501 9474
subst 9524 9517 9381 9525 9522
subst 9485 9517 9515 9523 9526
subst 9485 9515 9487 9516 9527
subst 9485 9487 8511 9514 9528
refl 9383
law 9530
subst 9484 9381 8511 9529 9531
subst 9387 9388 9379 9482 9532
* 337 8584
+ 9384 5591
= 9534 9535
* 298 8
* 298 1
+ 6379 9538
= 9537 9539
all 9540
spec 74 375 2141
spec 9541 8502 9542
spec 9536 8505 9543
subst 9378 9383 9379 9533 9544
subst 9378 9379 8512 9380 9545
refl 9375
law 9547
subst 9377 9369 8512 9546 9548
+ 1 9372
= 9373 9550
= 9371 1
* 51 8502
* 51 8505
+ 9553 9554
* 51 5605
* 51 8525
+ 9556 9557
= 9558 1
+ 8502 9554
+ 5605 9557
= 9561 8584
spec 56 8505 2141
refl 9560
law 9564
subst 9562 9554 8505 9563 9565
+ 1 9557
= 9558 9567
spec 56 8502 2141
refl 9555
law 9570
subst 9568 9553 8502 9569 9571
subst 9559 9560 9357 9566 9572
* 51 8584
+ 9556 55
= 9574 9575
spec 9156 8502 9157
spec 9576 8505 9577
subst 9552 9555 9357 9573 9578
refl 9370
law 9580
subst 9551 9368 9357 9579 9581
subst 9374 9375 9362 9549 9582
spec 8058 9357 8059
subst 9361 9370 9362 9583 9584
subst 9361 9362 8514 9367 9585
* 7512 7816
* 7583 7823
= 9588 8056
= 7823 1
* 1 5626
+ 64 9591
* 9592 127
+ 5609 6334
* 9594 234
= 9595 1
* 64 127
* 9591 127
+ 9597 9598
* 6334 234
+ 5674 9600
= 9601 1
+ 8502 9598
+ 5605 9600
= 9604 8584
= 9600 1
* 5626 127
* 1 9607
* 5628 234
* 5 9609
= 9610 59
= 9609 1
* 234 127
* 5 9613
* 17 9404
= 9615 70
spec 5620 127 5621
refl 9614
law 9618
subst 9616 9613 8503 9617 9619
spec 5631 127 5637
subst 9612 9614 8504 9620 9621
refl 9608
law 9623
subst 9611 9607 8504 9622 9624
* 6334 1
* 5 5629
= 9626 9627
spec 85 5626 9036
spec 9628 127 9629
subst 9606 9608 8505 9625 9630
refl 9603
law 9632
subst 9605 9598 8505 9631 9633
+ 1 9600
= 9601 9635
spec 9222 127 9223
refl 9599
law 9638
subst 9636 9597 8502 9637 9639
subst 9602 9603 9357 9634 9640
* 9594 1
+ 9220 9626
= 9642 9643
spec 9236 9591 9237
spec 9644 127 9645
subst 9596 9599 9357 9641 9646
= 7823 9031
= 7822 1
+ 1 9031
* 5 9650
* 17 9243
= 9652 1
* 5 9031
+ 59 9654
* 17 6358
+ 69 9656
= 9657 1
+ 64 9654
+ 5609 9656
= 9660 9254
= 9656 1
* 64 234
spec 9222 234 9223
= 5596 5619
refl 1539
law 9666
subst 9665 59 64 9268 9667
= 1 5596
spec 84 234 9273
subst 9669 1539 9654 9670 9667
subst 9662 1539 9663 9668 9671
subst 9662 9663 9591 9664 9672
refl 9659
law 9674
subst 9661 9654 9591 9673 9675
+ 1 9656
= 9657 9677
refl 9655
law 9679
subst 9678 59 64 9268 9680
subst 9658 9659 9592 9676 9681
* 112 8
+ 148 478
= 9683 9684
all 9685
spec 74 5 2141
spec 9686 1 9687
spec 72 9031 9688
subst 9653 9655 9592 9682 9689
= 7822 70
= 377 1
* 7629 1
= 9309 1
+ 55 2311
= 9312 1
+ 1 2311
= 9315 8
refl 9697
law 9699
subst 9698 2311 9031 9043 9700
+ 1 6366
= 9312 9702
spec 56 1 2141
refl 9695
law 9705
subst 9703 55 1 9704 9706
subst 9696 9697 9650 9701 9707
spec 8024 1 8025
subst 9694 9695 9650 9708 9709
= 377 64
refl 6671
law 9712
subst 9711 296 7629 7678 9713
subst 9692 9693 9650 9710 9714
refl 7815
law 9716
subst 9691 6671 9650 9715 9717
subst 9649 9651 9592 9690 9718
subst 9648 7815 9592 9719 8232
subst 9590 9593 9357 9647 9720
refl 9587
law 9722
subst 9589 7816 9357 9721 9723
* 1 7823
= 7824 9725
refl 7817
law 9727
subst 9726 376 7512 7620 9728
subst 9356 9587 9358 9724 9729
subst 9356 9358 8514 9586 9730
refl 7821
law 9732
subst 9355 7817 8514 9731 9733
subst 7829 8884 8523 9353 9734
subst 7829 8523 8518 8883 9735
subst 8519 7821 8518 9736 9733
* 5 8495
* 1 9738
+ 9739 9172
+ 9591 9740
+ 64 9741
+ 112 127
* 9742 9743
* 17 8526
* 5 9745
+ 9746 9175
+ 6334 9747
+ 5609 9748
+ 127 234
* 9749 9750
= 9751 1
+ 8491 8502
+ 9753 8553
+ 8537 5605
+ 9755 8558
= 9756 1
+ 9755 1
= 9758 8618
spec 8942 8502 8943
spec 9759 8553 9760
subst 9757 8563 8518 8616 9761
* 64 9743
* 9741 9743
+ 9763 9764
* 5609 9750
* 9748 9750
+ 9766 9767
= 9768 1
+ 9753 9764
+ 9755 9767
= 9771 9758
= 9767 1
+ 8494 8505
+ 9774 8630
+ 8539 8525
+ 9776 8635
= 9777 1
+ 9776 1
= 9779 8684
* 112 8530
* 17 9781
+ 9782 5
+ 9783 1
+ 9782 8
= 9784 9785
all 9786
spec 23 8494 2141
spec 9787 8505 9788
spec 9780 8630 9789
subst 9778 8647 8553 8682 9790
* 9591 9743
* 9740 9743
+ 9792 9793
* 6334 9750
* 9747 9750
+ 9795 9796
= 9797 1
+ 9774 9793
+ 9776 9796
= 9800 9779
= 9796 1
+ 8498 8508
+ 9803 8704
+ 8542 8529
+ 9805 8709
= 9806 1
+ 9805 1
= 9808 8752
* 234 8736
* 112 9810
* 17 9811
+ 9812 5
+ 9813 1
+ 9812 8
= 9814 9815
all 9816
spec 23 8498 2141
spec 9817 8508 9818
spec 9809 8704 9819
subst 9807 8728 8630 8750 9820
* 9739 9743
* 9172 9743
+ 9822 9823
* 9746 9750
* 9175 9750
+ 9825 9826
= 9827 1
+ 9803 9823
+ 9805 9826
= 9830 9808
= 9826 1
* 9172 127
+ 9180 9833
* 9175 234
+ 9183 9835
= 9836 1
+ 8500 9833
+ 8545 9835
= 9839 8582
= 9835 1
* 1 9498
* 6360 234
* 5 9843
= 9844 59
= 9843 1
subst 9846 9492 8510 9497 9499
refl 9842
law 9848
subst 9845 9498 8510 9847 9849
spec 9211 127 9212
subst 9841 9842 8511 9850 9851
refl 9838
law 9853
subst 9840 9833 8511 9852 9854
+ 1 9835
= 9836 9856
refl 9834
law 9858
subst 9857 9180 8500 9214 9859
subst 9837 9838 8704 9855 9860
* 9175 128
+ 9183 9209
= 9862 9863
* 112 298
* 17 9865
* 9866 8
* 9866 5
* 9866 1
+ 9868 9869
= 9867 9870
all 9871
spec 74 9172 2141
spec 9872 112 9873
spec 9864 127 9874
subst 9832 9834 8704 9861 9875
refl 9829
law 9877
subst 9831 9823 8704 9876 9878
+ 1 9826
= 9827 9880
= 9825 1
* 9739 112
* 9739 127
+ 9883 9884
* 9746 127
* 9746 234
+ 9886 9887
= 9888 1
+ 8498 9884
+ 8542 9887
= 9891 8580
= 9887 1
* 9738 127
* 1 9894
* 9745 234
* 5 9896
= 9897 59
= 9896 1
* 8495 127
* 5 9900
* 8526 234
* 17 9902
= 9903 70
= 9902 1
* 234 8509
* 375 8530
= 9907 1
* 8503 375
* 8495 1
* 234 5592
= 9910 9911
spec 9417 234 9418
spec 9912 375 9913
* 9613 375
* 9404 337
= 9916 6338
refl 9915
law 9918
subst 9917 9613 8503 9617 9919
= 1 9916
* 9404 1
* 375 2311
= 9922 9923
spec 5657 127 5658
spec 9924 375 9925
subst 9921 9915 9906 9926 9919
subst 9908 9915 9909 9920 9927
subst 9908 9909 8506 9914 9928
* 234 8993
* 375 9422
= 9931 5592
refl 9930
law 9933
subst 9932 8993 8509 9425 9934
* 8526 1
* 375 5591
= 9936 9937
spec 5657 375 5658
spec 9938 127 9939
subst 9905 9930 9906 9935 9940
subst 9905 9906 8506 9929 9941
refl 9901
law 9943
subst 9904 9900 8506 9942 9944
* 9745 1
* 17 9936
= 9946 9947
spec 5635 8495 5636
spec 9948 127 9949
subst 9899 9901 8507 9945 9950
refl 9895
law 9952
subst 9898 9894 8507 9951 9953
* 9746 1
* 5 9946
= 9955 9956
spec 85 9738 9036
spec 9957 127 9958
subst 9893 9895 8508 9954 9959
refl 9890
law 9961
subst 9892 9884 8508 9960 9962
+ 1 9887
= 9888 9964
= 9886 1
* 9738 112
* 1 9967
* 9745 127
* 5 9969
= 9970 59
= 9969 1
* 8495 112
* 5 9973
* 8526 127
* 17 9975
= 9976 70
= 9975 1
* 234 5616
* 375 9197
= 9980 5592
refl 9979
law 9982
subst 9981 5616 7880 9200 9983
spec 9938 112 9939
subst 9978 9979 8975 9984 9985
subst 9978 8975 8496 9009 9986
refl 9974
law 9988
subst 9977 9973 8496 9987 9989
spec 9948 112 9949
subst 9972 9974 8497 9990 9991
refl 9968
law 9993
subst 9971 9967 8497 9992 9994
spec 9957 112 9958
subst 9966 9968 8498 9995 9996
refl 9885
law 9998
subst 9965 9883 8498 9997 9999
subst 9889 9890 9803 9963 10000
* 9746 128
+ 9886 9955
= 10002 10003
* 112 8736
* 17 10005
* 10006 8
* 10006 5
* 10006 1
+ 10008 10009
= 10007 10010
all 10011
spec 74 9739 2141
spec 10012 112 10013
spec 10004 127 10014
subst 9882 9885 9803 10001 10015
refl 9824
law 10017
subst 9881 9822 9803 10016 10018
subst 9828 9829 9804 9879 10019
* 9747 1
+ 9955 9209
= 10021 10022
+ 10006 5
* 10024 1
+ 10009 59
= 10025 10026
all 10027
spec 80 9739 2141
spec 10028 9172 10029
spec 10023 9743 10030
subst 9802 9824 9804 10020 10031
subst 9802 9804 8630 9821 10032
refl 9799
law 10034
subst 9801 9793 8630 10033 10035
+ 1 9796
= 9797 10037
= 9795 1
* 9591 112
+ 10040 9598
* 6334 127
+ 10042 9600
= 10043 1
+ 8494 9598
+ 8539 9600
= 10046 8573
refl 10045
law 10048
subst 10047 9598 8505 9631 10049
= 10043 9635
= 10042 1
* 1 9075
* 5628 127
* 5 10054
= 10055 59
= 10054 1
subst 10057 9069 8493 9074 9076
refl 10053
law 10059
subst 10056 9075 8493 10058 10060
spec 9628 112 9629
subst 10052 10053 8494 10061 10062
refl 10041
law 10064
subst 10051 10040 8494 10063 10065
subst 10044 10045 9774 10050 10066
* 6334 128
+ 10042 9626
= 10068 10069
* 17 7949
* 10071 8
* 10071 5
* 10071 1
+ 10073 10074
= 10072 10075
all 10076
spec 74 9591 2141
spec 10077 112 10078
spec 10070 127 10079
subst 10039 10041 9774 10067 10080
refl 9794
law 10082
subst 10038 9792 9774 10081 10083
subst 9798 9799 9775 10036 10084
* 9748 1
+ 9626 10021
= 10086 10087
+ 10071 5
* 10089 1
+ 10074 59
= 10090 10091
all 10092
spec 80 9591 2141
spec 10093 9740 10094
spec 10088 9743 10095
subst 9773 9794 9775 10085 10096
subst 9773 9775 8553 9791 10097
refl 9770
law 10099
subst 9772 9764 8553 10098 10100
+ 1 9767
= 9768 10102
= 9766 1
+ 9179 9597
+ 9182 5674
= 10106 1
+ 8491 9597
+ 8537 5674
= 10109 8566
refl 10108
law 10111
subst 10110 9597 8502 9637 10112
+ 1 5674
= 10106 10114
refl 10105
law 10116
subst 10115 9179 8491 9224 10117
subst 10107 10108 9753 10113 10118
* 5609 128
+ 9182 9220
= 10120 10121
* 5611 8
* 5611 5
+ 10124 5675
= 10123 10125
all 10126
spec 74 64 2141
spec 10127 112 10128
spec 10122 127 10129
subst 10104 10105 9753 10119 10130
refl 9765
law 10132
subst 10103 9763 9753 10131 10133
subst 9769 9770 9754 10101 10134
* 9749 1
+ 9220 10086
= 10136 10137
spec 9236 9741 9237
spec 10138 9743 10139
subst 9752 9765 9754 10135 10140
subst 9752 9754 8518 9762 10141
* 9742 233
* 9749 1686
= 10144 10136
+ 1 234
= 3424 10146
spec 15 127 2141
spec 10147 112 10148
refl 10143
law 10150
subst 10145 233 9743 10149 10151
* 1 1686
= 7813 10153
= 7812 1
* 9243 9650
* 9245 9243
= 10157 1
+ 9592 9740
+ 9594 1
+ 6334 1
+ 5609 10161
= 10160 10162
+ 9232 1
+ 5611 8
= 10164 10165
all 10166
spec 23 64 2141
spec 10167 9591 10168
spec 10163 9740 10169
* 6358 9650
+ 9651 10171
* 6360 9243
+ 9652 10173
= 10174 1
+ 9592 10171
+ 9594 10173
= 10177 10160
= 10173 1
+ 9172 9739
+ 9175 1
+ 1 9175
= 10181 10182
spec 15 9172 2141
spec 10183 9739 10184
* 6358 9031
+ 9033 10186
* 6360 6358
+ 9249 10188
= 10189 1
+ 9172 10186
+ 9175 10188
= 10192 10181
= 10188 1
* 5 9446
* 5 8526
* 17 10196
= 10197 1
* 64 8495
spec 9222 8495 9223
* 59 8495
* 69 8526
* 1 8526
= 10202 10203
refl 10201
law 10205
subst 10204 59 64 9268 10206
= 1 10202
spec 84 8495 9273
subst 10208 10201 10195 10209 10206
subst 10198 10201 10199 10207 10210
subst 10198 10199 9739 10200 10211
* 375 9031
* 5 10213
* 337 6358
* 17 10215
= 10216 70
= 10215 1
* 1 9404
* 5 9406
= 10220 59
refl 10219
law 10222
subst 10221 9404 8495 9409 10223
* 5619 234
spec 9463 234 9464
* 5592 234
* 5653 375
= 10228 5619
refl 10227
law 10230
subst 10229 5592 5619 9280 10231
= 1 10228
spec 5656 234 9474
subst 10233 10227 10213 10234 10231
subst 10218 10227 10225 10232 10235
subst 10218 10225 10219 10226 10236
subst 10218 10219 9446 10224 10237
refl 10214
law 10239
subst 10217 10213 9446 10238 10240
spec 6363 9031 6364
subst 10194 10214 10195 10241 10242
subst 10194 10195 9739 10212 10243
refl 10191
law 10245
subst 10193 10186 9739 10244 10246
+ 1 10188
= 10189 10248
refl 10187
law 10250
subst 10249 9033 9172 9286 10251
subst 10190 10191 10180 10247 10252
* 6360 8
+ 9249 6361
= 10254 10255
* 9865 8
* 9865 5
* 9865 1
+ 10258 10259
= 10257 10260
all 10261
spec 74 6358 2141
spec 10262 1 10263
spec 10256 9031 10264
subst 10179 10187 10180 10253 10265
subst 10179 10180 9740 10185 10266
refl 10176
law 10268
subst 10178 10171 9740 10267 10269
+ 1 10173
= 10174 10271
refl 10172
law 10273
subst 10272 9651 9592 9690 10274
subst 10175 10176 10159 10270 10275
spec 9298 9650 9304
subst 10158 10172 10159 10276 10277
subst 10158 10159 9742 10170 10278
* 9243 6671
* 9245 377
= 10281 9296
refl 10280
law 10283
subst 10282 6671 9650 9715 10284
* 1 377
= 7812 10286
refl 6672
law 10288
subst 10287 377 9243 9334 10289
subst 10155 10280 10156 10285 10290
subst 10155 10156 9742 10279 10291
refl 6673
law 10293
subst 10154 6672 9742 10292 10294
subst 7814 10143 9744 10152 10295
subst 7814 9744 8518 10142 10296
subst 7814 8518 7821 9737 10297
subst 7814 7821 6674 8489 10298
mp 6675 7811 10299
mp 6670 2141 10300
intro 10301
gen 10302
mp 5508 5509 10303
intro 10304
dne 10305
mp 6638 2141 10306
intro 10307
gen 10308
mp 5508 5509 10309
intro 10310
dne 10311
mp 6604 2141 10312
intro 10313
gen 10314
mp 5508 5509 10315
intro 10316
dne 10317
intro 10318
intro 10319
intro 10320
gen 10321
gen 10322
gen 10323
gen 10324
gen 10325
mp 1724 6579 10326
intro 10327
mp 1211 2141 2141
intro 10329
intro 10330
mp 1213 2141 10331
intro 10332
dne 10333
spec 1106 112 2141
mp 1034 10335 2141
intro 10336
mp 1108 10334 10337
= 5601 112
= 5602 127
* 127 112
* 10341 337
= 10342 234
* 9613 298
= 10344 375
* 9404 327
= 10346 1
= 1 337
= 2319 1122
imp 10349 89
all 10350
imp 10351 89
+ 1127 327
= 17 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10352 10358
imp 10359 89
imp 10360 89
imp 1118 10361
imp 10362 89
imp 10363 89
imp 252 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
= 2482 2091
imp 10373 89
all 10374
imp 10375 89
+ 2096 253
= 17 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10376 10382
imp 10383 89
imp 10384 89
imp 2088 10385
imp 10386 89
imp 10387 89
imp 252 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
= 374 2091
imp 10397 89
all 10398
imp 10399 89
+ 2096 112
= 17 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10400 10406
imp 10407 89
imp 10408 89
imp 2088 10409
imp 10410 89
imp 10411 89
imp 252 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
= 337 1
imp 10420 10421
imp 10396 10422
= 374 2343
imp 10424 89
all 10425
imp 10426 89
+ 2348 112
= 17 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10427 10433
imp 10434 89
imp 10435 89
imp 2340 10436
imp 10437 89
imp 10438 89
imp 252 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 104
imp 2555 10448
all 10449
spec 1441 253 2141
spec 10450 375 10451
spec 10423 17 10452
mp 10372 10453 2141
mp 1147 10454 2141
refl 375
law 10456
subst 10348 375 17 10455 10457
* 9031 327
= 10459 112
= 1 375
= 2070 1159
imp 10462 89
all 10463
imp 10464 89
+ 1164 298
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 89
imp 1155 10474
imp 10475 89
imp 10476 89
imp 252 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
= 374 1122
imp 10486 89
all 10487
imp 10488 89
+ 1127 112
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 89
imp 1118 10498
imp 10499 89
imp 10500 89
imp 252 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
= 375 1
imp 10509 10510
imp 10372 10511
imp 10420 104
imp 2392 10513
all 10514
spec 1441 327 2141
spec 10515 234 10516
spec 10512 5 10517
mp 10485 10518 2141
mp 1184 10519 2141
refl 234
law 10521
subst 10461 234 5 10520 10522
* 70 327
= 10524 112
= 1 234
= 1097 1513
imp 10527 89
all 10528
imp 10529 89
+ 1518 337
= 17 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 10538 89
imp 1510 10539
imp 10540 89
imp 10541 89
imp 252 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
= 2070 1478
imp 10551 89
all 10552
imp 10553 89
+ 1483 298
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10554 10560
imp 10561 89
imp 10562 89
imp 1475 10563
imp 10564 89
imp 10565 89
imp 252 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
= 234 1
imp 7715 10575
imp 10574 10576
= 374 1159
imp 10578 89
all 10579
imp 10580 89
+ 1164 112
= 17 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10581 10587
imp 10588 89
imp 10589 89
imp 1155 10590
imp 10591 89
imp 10592 89
imp 252 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 104
imp 1184 10602
all 10603
spec 1441 337 2141
spec 10604 127 10605
spec 10577 1 10606
mp 10550 10607 2141
imp 734 292
all 10609
all 10610
* 373 5
s 10612
= 336 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 127
= 17 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
imp 10626 89
imp 10611 10627
imp 10628 89
imp 10629 89
imp 252 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
+ 327 337
= 1109 10639
+ 1 127
+ 1 298
= 10641 10642
= 127 298
imp 10643 10644
= 10146 13
= 234 5
imp 10646 10647
all 10648
spec 46 112 2141
spec 10649 337 10650
spec 10645 327 10651
+ 253 127
= 10653 1
+ 253 298
= 1 10655
refl 10639
law 10657
subst 10656 10639 253 2141 10658
subst 10654 253 10639 10659 2141
mp 10640 10652 10660
subst 10638 112 337 10661 2141
mp 5556 10608 10662
refl 127
law 10664
subst 10526 127 1 10663 10665
subst 10525 1 127 10666 2141
subst 10460 5 234 10523 10667
subst 10347 17 375 10458 10668
intro 10669
mp 1186 2141 2141
intro 10671
intro 10672
mp 1188 2141 10673
intro 10674
dne 10675
mp 1186 10670 10676
intro 10677
mp 403 2141 2141
intro 10679
intro 10680
mp 1188 2141 10681
intro 10682
dne 10683
mp 403 10678 10684
intro 10685
mp 1189 2141 2141
intro 10687
intro 10688
mp 1191 2141 10689
intro 10690
dne 10691
mp 1189 10686 10692
intro 10693
mp 1184 2141 2141
intro 10695
intro 10696
mp 1191 2141 10697
intro 10698
dne 10699
mp 1184 10694 10700
intro 10701
mp 1192 2141 2141
intro 10703
intro 10704
mp 1194 2141 10705
intro 10706
dne 10707
mp 1192 10702 10708
intro 10709
mp 1147 2141 2141
intro 10711
intro 10712
mp 1194 2141 10713
intro 10714
dne 10715
mp 1147 10710 10716
intro 10717
mp 1195 2141 2141
intro 10719
intro 10720
mp 1197 2141 10721
intro 10722
dne 10723
mp 1195 10718 10724
intro 10725
mp 1110 2141 2141
intro 10727
intro 10728
mp 1197 2141 10729
intro 10730
dne 10731
mp 1110 10726 10732
intro 10733
mp 1198 10734 2141
mp 10345 2141 10735
intro 10736
gen 10737
mp 1200 2141 10738
intro 10739
dne 10740
mp 10343 2141 10741
intro 10742
gen 10743
mp 1203 2141 10744
intro 10745
dne 10746
mp 10340 2141 10747
intro 10748
gen 10749
mp 1206 2141 10750
intro 10751
dne 10752
mp 10339 2141 10753
intro 10754
gen 10755
mp 1209 10338 10756
intro 10757
dne 10758
intro 10759
intro 10760
intro 10761
intro 10762
intro 10763
gen 10764
gen 10765
gen 10766
gen 10767
gen 10768
gen 10769
gen 10770
mp 1454 10328 10771
intro 10772
= 336 6488
imp 10774 89
all 10775
imp 10776 89
+ 6493 127
= 17 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10777 10783
imp 10784 89
imp 10785 89
imp 6486 10786
imp 10787 89
imp 10788 89
imp 252 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 6513 104
imp 10797 10798
all 10799
all 10800
imp 1441 10801
all 10802
imp 1341 104
imp 1282 10804
all 10805
all 10806
ind 1441
spec 1343 5 2141
mp 1282 10809 2141
subst 4876 51 1 6474 10810
intro 10811
intro 10812
gen 10813
gen 10814
mp 10807 10808 10815
= 17 527
imp 10817 89
imp 403 10818
imp 10819 89
imp 10820 89
all 10821
= 169 299
imp 10823 89
all 10824
imp 10825 89
imp 10826 292
all 10827
all 10828
* 3417 5
s 10830
= 374 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 112
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
imp 10844 89
imp 10829 10845
imp 10846 89
imp 10847 89
imp 252 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
= 5 789
imp 10857 89
imp 2310 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10856 10863
spec 1412 17 2141
spec 10864 5 10865
mp 10797 10866 2141
= 17 789
imp 10868 89
imp 2310 10869
imp 10870 89
imp 10871 89
all 10872
= 336 10831
imp 10874 89
all 10875
imp 10876 89
+ 10836 127
= 17 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10877 10883
imp 10884 89
imp 10885 89
imp 10829 10886
imp 10887 89
imp 10888 89
imp 252 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
= 169 1043
imp 10898 89
all 10899
imp 10900 89
imp 10901 292
all 10902
all 10903
* 3796 5
s 10905
= 374 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 112
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
imp 10919 89
imp 10904 10920
imp 10921 89
imp 10922 89
imp 252 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
= 5 6671
imp 10932 89
imp 2473 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10931 10938
spec 1412 112 2141
spec 10939 5 10940
mp 10897 10941 2141
= 7831 1
mp 10868 2141 2141
intro 10944
intro 10945
mp 10870 2141 10946
intro 10947
dne 10948
subst 4175 17 789 10949 4177
= 7831 6671
imp 2473 4876
imp 326 10952
imp 2659 104
imp 1820 10954
all 10955
spec 10956 5 2141
spec 10953 1 10957
= 112 786
imp 10959 89
imp 365 10960
mp 365 2141 2141
intro 10962
intro 10963
mp 10961 2141 10964
intro 10965
dne 10966
mp 365 10958 10967
mp 2310 2141 2141
intro 10969
intro 10970
mp 10870 2141 10971
intro 10972
dne 10973
mp 2310 10968 10974
refl 786
law 10976
subst 10951 5 1 10975 10977
subst 10943 789 17 10950 10978
mp 10959 2141 2141
intro 10980
intro 10981
mp 10961 2141 10982
intro 10983
dne 10984
subst 5600 786 17 10979 10985
mp 4147 2141 10986
intro 10987
gen 10988
mp 10873 10942 10989
intro 10990
dne 10991
mp 37 2141 10992
intro 10993
gen 10994
mp 10822 10867 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
gen 11001
intro 11002
gen 11003
mp 10803 10816 11004
mp 1442 10773 11005
intro 11006
imp 10822 89
= 112 789
imp 11009 89
imp 2310 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
s 7831
= 7 11016
imp 11017 89
all 11018
imp 11019 89
* 1 11016
+ 11021 5
= 112 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11020 11027
imp 11028 89
imp 11029 89
all 11030
= 234 265
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
imp 263 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
all 11041
spec 559 5 2141
spec 11042 1 11043
spec 557 112 11044
= 127 6671
imp 11046 89
imp 2473 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
spec 11050 1 2141
= 127 245
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 243 11058
imp 11059 89
= 375 265
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 263 11065
imp 11066 89
= 375 284
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 282 11072
imp 11073 89
imp 11067 11074
imp 369 11075
all 11076
all 11077
= 169 378
imp 11079 89
all 11080
imp 11081 89
+ 383 17
= 127 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 89
imp 11078 11091
imp 11092 89
imp 11093 89
imp 11060 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
spec 2308 17 2141
s 7856
= 237 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 51
= 112 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
* 276 127
s 11115
= 275 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 273
= 234 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
imp 962 11129
imp 1372 11130
all 11131
all 11132
imp 11133 11030
imp 11134 89
imp 11135 89
imp 11114 11136
imp 11137 89
spec 11097 5 2141
mp 11114 2141 2141
= 7 607
imp 11141 89
all 11142
imp 11143 89
* 1 607
+ 11145 5
= 375 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
+ 10613 1
* 3002 234
s 11155
= 11154 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 10612
= 375 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11153 11169
imp 3942 11170
* 276 375
s 11172
= 275 11173
imp 11174 89
all 11175
imp 11176 89
* 1 11173
+ 11178 273
= 337 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11177 11184
imp 11185 89
imp 749 11186
imp 10901 11187
all 11188
spec 11189 5 2141
spec 11171 1 11190
= 2206 338
imp 11192 89
all 11193
imp 11194 89
= 2326 5
imp 11196 89
all 11197
imp 11198 89
= 374 5
imp 11200 89
all 11201
imp 11202 89
imp 11199 11203
imp 3909 11204
imp 108 4156
imp 3247 11206
all 11207
spec 125 6 2141
spec 11208 375 11209
spec 11205 376 11210
mp 1372 11211 2141
spec 102 375 2141
mp 11195 11212 11213
mp 6483 11191 11214
mp 962 11215 2141
intro 11216
intro 11217
gen 11218
gen 11219
mp 11133 2141 11220
mp 11029 11221 2141
intro 11222
mp 11135 11140 11223
intro 11224
mp 11138 11139 11225
intro 11226
mp 11099 11100 11227
intro 11228
mp 2310 2141 11229
+ 1377 1
* 1643 17
s 11232
= 11231 11233
imp 11234 89
all 11235
imp 11236 89
* 1 11233
+ 11238 1376
= 112 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11237 11244
imp 11245 89
= 336 11233
imp 11247 89
all 11248
imp 11249 89
+ 11238 127
= 112 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
* 3417 112
s 11259
= 297 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 234
= 127 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
= 7 11260
imp 11274 89
all 11275
imp 11276 89
+ 11265 5
= 127 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11277 11283
imp 11284 89
imp 11285 5600
imp 11273 11286
* 3796 127
s 11288
= 169 11289
imp 11290 89
all 11291
imp 11292 89
* 1 11289
+ 11294 17
= 234 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11293 11300
imp 11301 89
= 7 11289
imp 11303 89
all 11304
imp 11305 89
+ 11294 5
= 234 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
imp 11314 104
imp 11302 11315
all 11316
= 169 607
imp 11318 89
all 11319
imp 11320 89
+ 11145 17
= 375 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11321 11327
imp 11328 89
imp 11153 104
imp 11329 11330
all 11331
all 11332
= 337 685
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 683 11338
imp 11339 89
= 337 835
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 834 11345
imp 11346 89
imp 11347 104
imp 11340 11348
all 11349
all 11350
all 11351
spec 848 17 2141
spec 11352 5 11353
spec 11333 335 11354
spec 11317 112 11355
spec 11287 789 11356
mp 11258 11357 2141
= 297 296
imp 11359 89
all 11360
imp 11361 89
= 2425 376
imp 11363 89
all 11364
imp 11365 89
s 7834
= 7 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 5
= 127 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
+ 378 1
= 11381 11260
imp 11382 89
all 11383
imp 11384 89
+ 11265 377
= 127 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11385 11391
imp 11392 89
imp 11380 11393
imp 11366 11394
imp 6483 11130
all 11396
spec 11397 127 2141
spec 11395 1 11398
spec 92 335 2141
mp 11362 11399 11400
mp 11029 11401 2141
mp 11246 11358 11402
mp 11009 11230 11403
intro 11404
mp 11012 11053 11405
intro 11406
mp 11052 2141 11407
intro 11408
gen 11409
mp 11031 11045 11410
intro 11411
dne 11412
intro 11413
mp 1356 2141 2141
intro 11415
intro 11416
mp 1358 2141 11417
intro 11418
dne 11419
mp 1356 11414 11420
intro 11421
mp 994 2141 2141
intro 11423
intro 11424
mp 1358 2141 11425
intro 11426
dne 11427
mp 994 11422 11428
intro 11429
mp 1359 2141 2141
intro 11431
intro 11432
mp 1361 2141 11433
intro 11434
dne 11435
mp 1359 11430 11436
intro 11437
mp 252 2141 2141
intro 11439
intro 11440
mp 1361 2141 11441
intro 11442
dne 11443
mp 252 11438 11444
intro 11445
mp 1362 11446 2141
mp 11015 2141 11447
intro 11448
gen 11449
mp 1364 2141 11450
intro 11451
dne 11452
mp 11008 2141 11453
intro 11454
gen 11455
mp 1367 2141 11456
intro 11457
dne 11458
intro 11459
gen 11460
gen 11461
mp 1413 11007 11462
intro 11463
= 5 51
= 17 51
= 336 11101
imp 11467 89
all 11468
imp 11469 89
+ 11106 127
= 112 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11470 11476
imp 11477 89
= 7 11101
imp 11479 89
all 11480
imp 11481 89
+ 11106 5
= 112 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11482 11488
imp 11489 89
imp 11490 4151
imp 11478 11491
s 7859
= 169 11493
imp 11494 89
all 11495
imp 11496 89
* 1 11493
+ 11498 17
= 127 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11497 11504
imp 11505 89
= 7 11493
imp 11507 89
all 11508
imp 11509 89
+ 11498 5
= 127 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
imp 11518 104
imp 11506 11519
all 11520
= 375 685
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 683 11526
imp 11527 89
= 375 835
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 834 11533
imp 11534 89
imp 11535 104
imp 11528 11536
all 11537
all 11538
all 11539
spec 848 5 2141
spec 11540 1 11541
spec 846 0 11542
spec 11521 17 11543
spec 11492 51 11544
mp 1329 11545 2141
mp 252 11546 2141
intro 11547
mp 1329 2141 2141
intro 11549
intro 11550
mp 1331 2141 11551
intro 11552
dne 11553
mp 1329 11548 11554
intro 11555
mp 443 2141 2141
intro 11557
intro 11558
mp 1331 2141 11559
intro 11560
dne 11561
mp 443 11556 11562
intro 11563
mp 1332 2141 2141
intro 11565
intro 11566
mp 1334 2141 11567
intro 11568
dne 11569
mp 1332 11564 11570
intro 11571
mp 1334 2141 11441
intro 11573
dne 11574
mp 252 11572 11575
intro 11576
mp 1335 11577 2141
mp 11466 2141 11578
intro 11579
gen 11580
mp 1337 2141 11581
intro 11582
dne 11583
mp 11465 2141 11584
intro 11585
gen 11586
mp 1340 2141 11587
intro 11588
dne 11589
intro 11590
gen 11591
mp 1344 11464 11592
intro 11593
imp 204 89
spec 780 1 2141
spec 779 5 11596
mp 11595 11597 2141
mp 186 2141 11598
intro 11599
dne 11600
intro 11601
gen 11602
gen 11603
mp 1317 11594 11604
intro 11605
imp 440 1231
= 2 17
imp 11608 89
all 11609
imp 11610 89
= 1233 234
imp 326 1291
imp 11613 89
imp 11614 89
imp 11612 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11611 11629
imp 11630 89
imp 11607 11631
imp 11632 89
* 55 51
= 11634 1
+ 0 5
= 11636 5
+ 0 17
= 11638 17
= 11634 5
= 374 0
imp 11641 89
all 11642
imp 11643 89
imp 11644 1231
= 2 112
imp 11646 89
all 11647
imp 11648 89
= 1233 375
imp 1070 1291
imp 11651 89
imp 11652 89
imp 11650 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11649 11667
imp 11668 89
imp 11645 11669
imp 11670 89
imp 11640 11671
imp 1402 11672
imp 455 11673
imp 1437 11674
imp 11639 11675
= 1233 112
= 336 0
imp 11678 89
all 11679
imp 11680 89
imp 11681 1231
= 2 127
imp 11683 89
all 11684
imp 11685 89
= 1233 337
imp 1796 1291
imp 11688 89
imp 11689 89
imp 11687 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11686 11704
imp 11705 89
imp 11682 11706
imp 11707 89
imp 1284 11708
imp 403 11709
imp 1282 11710
imp 2176 11711
imp 11677 11712
all 11713
+ 0 127
= 11715 127
= 297 0
imp 11717 89
all 11718
imp 11719 89
imp 11720 1231
= 2 234
imp 11722 89
all 11723
imp 11724 89
= 1233 298
imp 1503 1291
imp 11727 89
imp 11728 89
imp 11726 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11725 11743
imp 11744 89
imp 11721 11745
imp 11746 89
imp 1284 11747
imp 2310 11748
imp 1282 11749
imp 1258 11750
imp 11716 11751
all 11752
all 11753
= 2425 0
imp 11755 89
all 11756
imp 11757 89
imp 11758 1231
= 2 375
imp 11760 89
all 11761
imp 11762 89
= 1233 327
imp 2611 1291
imp 11765 89
imp 11766 89
imp 11764 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11763 11781
imp 11782 89
imp 11759 11783
imp 11784 89
imp 1284 11785
imp 403 11786
imp 1282 11787
imp 326 11788
imp 11612 11789
all 11790
all 11791
all 11792
= 1097 0
imp 11794 89
all 11795
imp 11796 89
imp 11797 1102
= 2 337
imp 11799 89
all 11800
imp 11801 89
= 1233 253
imp 1282 1190
imp 11804 89
imp 11805 89
imp 1147 11806
imp 11807 89
imp 11808 89
imp 11803 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11802 11823
imp 11824 89
imp 11798 11825
imp 11826 89
imp 1096 11827
imp 403 11828
imp 1282 11829
imp 1070 11830
imp 11650 11831
all 11832
all 11833
all 11834
all 11835
spec 5474 0 5475
spec 11836 51 11837
spec 11793 5 11838
spec 11754 1 11839
spec 11714 51 11840
spec 11676 1 11841
spec 3 5 2141
mp 11637 11842 11843
mp 987 11844 2141
mp 455 11845 2141
mp 987 11846 2141
* 238 51
= 11848 1
= 11848 52
refl 11634
law 11851
subst 11850 55 1 9704 11852
subst 11849 52 1 5491 11853
mp 11635 11847 11854
mp 11633 2141 11855
intro 11856
gen 11857
mp 1030 5211 11858
intro 11859
dne 11860
gen 11861
mp 1313 11606 11862
intro 11863
spec 181 375 2141
= 2206 5
imp 11866 89
all 11867
imp 11868 89
= 2070 5
imp 11870 89
all 11871
imp 11872 89
imp 11869 11873
imp 2204 11874
= 2319 17
imp 11876 89
all 11877
imp 11878 89
= 2319 5
imp 11880 89
all 11881
imp 11882 89
imp 108 11883
imp 11879 11884
all 11885
spec 125 376 2141
spec 11886 234 11887
spec 11875 375 11888
mp 1101 11889 2141
mp 1108 11890 10337
mp 5394 11865 11891
intro 11892
dne 11893
intro 11894
mp 1103 2141 11895
imp 2659 2558
imp 11897 89
imp 11898 89
imp 2635 11899
imp 11900 89
imp 11901 89
imp 2611 11902
imp 11903 89
imp 11904 89
imp 2587 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
spec 1208 112 2141
= 1097 1478
imp 11918 89
all 11919
imp 11920 89
+ 1483 337
= 17 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 11929 89
imp 1475 11930
imp 11931 89
imp 11932 89
imp 252 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 8113 89
imp 2473 11942
imp 11943 89
imp 11944 89
imp 1538 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
imp 11950 89
imp 2424 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
spec 11914 17 2141
= 2425 1513
imp 11961 89
all 11962
imp 11963 89
+ 1518 375
= 17 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
imp 11972 89
imp 1510 11973
imp 11974 89
imp 11975 89
imp 252 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 8105 89
imp 2310 11985
imp 11986 89
imp 11987 89
imp 1070 11988
imp 11989 89
imp 11990 89
imp 11984 11991
imp 11992 89
imp 11993 89
imp 2262 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
spec 11957 5 2141
spec 11997 1 2141
mp 1034 2141 2141
mp 1070 2141 2141
mp 1094 2141 2141
mp 1096 10679 2141
intro 12005
mp 1617 12004 12006
intro 12007
mp 1734 12003 12008
intro 12009
mp 1737 12002 12010
intro 12011
mp 1740 12001 12012
intro 12013
mp 11999 12000 12014
intro 12015
mp 11959 11960 12016
intro 12017
mp 11916 11917 12018
intro 12019
intro 12020
mp 1211 11896 12021
intro 12022
intro 12023
intro 12024
intro 12025
intro 12026
intro 12027
gen 12028
gen 12029
gen 12030
gen 12031
gen 12032
gen 12033
gen 12034
mp 1226 11864 12035
intro 12036
imp 1368 89
all 12038
imp 12039 89
imp 1031 12040
all 12041
imp 1341 89
all 12043
imp 12044 89
ind 1031
spec 12043 51 2141
mp 455 12047 2141
intro 12048
mp 12045 12046 12049
imp 6513 89
all 12051
imp 12052 89
spec 12051 58 2141
* 296 112
s 12055
+ 12056 1
= 12057 6488
imp 12058 89
all 12059
imp 12060 89
+ 6493 12055
= 17 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12061 12067
imp 12068 89
imp 12069 89
imp 6486 12070
imp 12071 89
imp 12072 89
imp 252 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 1402 12081
spec 1027 5 2141
spec 12082 1 12083
mp 987 12084 2141
mp 1025 12054 12085
intro 12086
mp 12053 2141 12087
intro 12088
gen 12089
mp 1030 2141 12090
intro 12091
dne 12092
intro 12093
gen 12094
mp 12042 12050 12095
mp 1032 12037 12096
intro 12097
* 296 127
s 12099
+ 12100 1
= 12101 6488
imp 12102 89
all 12103
imp 12104 89
+ 6493 12099
= 17 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12105 12111
imp 12112 89
imp 12113 89
imp 6486 12114
imp 12115 89
imp 12116 89
imp 252 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
* 376 234
s 12126
+ 12127 1
= 12128 10831
imp 12129 89
all 12130
imp 12131 89
+ 10836 12126
= 17 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12132 12138
imp 12139 89
imp 12140 89
imp 10829 12141
imp 12142 89
imp 12143 89
imp 252 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
= 7 604
imp 12153 89
all 12154
imp 12155 89
* 1 604
+ 12157 5
= 375 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12156 12163
imp 12164 89
imp 12165 272
imp 10826 12166
all 12167
all 12168
imp 12169 89
imp 12140 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 749 272
imp 10901 12178
all 12179
all 12180
imp 12181 89
imp 10919 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
* 373 17
= 327 908
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 906 12196
imp 12197 89
imp 12198 272
imp 900 12199
all 12200
all 12201
imp 12202 89
imp 896 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
all 12211
all 12212
spec 931 5 2141
spec 12213 1 12214
spec 929 373 12215
spec 12190 12191 12216
* 338 375
s 12218
+ 12219 1
= 12220 10906
imp 12221 89
all 12222
imp 12223 89
+ 10911 12218
= 17 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12224 12230
imp 12231 89
imp 12232 89
imp 10904 12233
imp 12234 89
imp 12235 89
imp 252 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
* 299 337
s 12245
+ 12246 1
= 12247 4052
imp 12248 89
all 12249
imp 12250 89
+ 4057 12245
= 17 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
imp 12259 89
imp 4050 12260
imp 12261 89
imp 12262 89
imp 252 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
= 112 245
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 243 12276
imp 12277 89
= 234 284
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 282 12283
imp 12284 89
imp 11038 12285
imp 10901 12286
all 12287
all 12288
= 112 12225
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12224 12294
imp 12295 89
imp 12296 89
imp 12289 12297
imp 12298 89
imp 12299 89
imp 12278 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
spec 12269 5 2141
spec 12303 1 2141
= 237 11493
imp 12308 89
all 12309
imp 12310 89
+ 11498 51
= 127 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12311 12317
imp 12318 89
= 456 376
imp 12320 89
all 12321
imp 12322 89
= 456 338
imp 12324 89
all 12325
imp 12326 89
* 51 127
s 12328
= 7 12329
imp 12330 89
all 12331
imp 12332 89
* 1 12329
+ 12334 5
= 234 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12333 12340
imp 12341 89
imp 12342 11490
imp 12327 12343
spec 12168 0 2141
spec 12344 51 12345
spec 460 234 2141
mp 12323 12346 12347
mp 12319 12348 2141
mp 252 2141 12349
= 5 337
imp 12351 89
* 276 234
s 12353
= 275 12354
imp 12355 89
all 12356
imp 12357 89
* 1 12354
+ 12359 273
= 375 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 12358 12365
imp 12366 89
= 4033 299
imp 12368 89
all 12369
imp 12370 89
= 3003 1043
imp 12372 89
all 12373
imp 12374 89
* 3002 375
s 12376
= 7 12377
imp 12378 89
all 12379
imp 12380 89
* 1 12377
+ 12382 5
= 337 12383
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 12381 12388
imp 12389 89
* 3002 127
s 12391
= 7 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 5
= 234 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
imp 12390 12405
imp 12375 12406
imp 915 12165
imp 4047 12408
all 12409
spec 12410 6 2141
spec 12407 58 12411
= 3003 6
imp 12413 89
all 12414
imp 12415 89
imp 11203 12416
spec 175 6 2141
spec 12417 337 12418
mp 369 12419 2141
mp 12371 12412 12420
= 374 327
imp 12422 89
all 12423
imp 12424 89
* 373 375
s 12426
= 7 12427
imp 12428 89
all 12429
imp 12430 89
* 1 12427
+ 12432 5
= 337 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 12431 12438
imp 12439 89
= 11154 12377
imp 12441 89
all 12442
imp 12443 89
+ 12382 10612
= 337 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12444 12450
imp 12451 89
imp 12440 12452
imp 12425 12453
* 276 337
s 12455
= 275 12456
imp 12457 89
all 12458
imp 12459 89
* 1 12456
+ 12461 273
= 298 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12460 12467
imp 12468 89
imp 915 12469
imp 257 12470
all 12471
spec 12472 5 2141
spec 12454 1 12473
mp 369 12474 2141
all 12410
imp 1917 948
all 12477
all 12478
= 374 1043
imp 12480 89
all 12481
imp 12482 89
imp 842 12440
imp 12483 12484
imp 12479 12485
* 168 327
s 12487
= 7 12488
imp 12489 89
all 12490
imp 12491 89
* 1 12488
+ 12493 5
= 253 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12492 12499
imp 12500 89
imp 12501 915
imp 1583 12502
all 12503
all 12504
imp 12165 915
imp 4047 12506
imp 12505 12507
all 12508
* 168 253
s 12510
= 7 12511
imp 12512 89
all 12513
imp 12514 89
* 1 12511
+ 12516 5
= 1035 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
imp 12524 947
imp 734 12525
all 12526
all 12527
imp 749 947
imp 955 12529
imp 12528 12530
all 12531
all 12532
* 168 1035
s 12534
= 7 12535
imp 12536 89
all 12537
imp 12538 89
* 1 12535
+ 12540 5
= 1156 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12539 12546
imp 12547 89
= 253 742
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 740 12553
imp 12554 89
imp 12548 12555
imp 734 12556
all 12557
all 12558
= 298 861
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 859 12564
imp 12565 89
imp 12566 12501
imp 955 12567
imp 12559 12568
all 12569
all 12570
all 12571
* 168 1156
s 12573
= 7 12574
imp 12575 89
all 12576
imp 12577 89
* 1 12574
+ 12579 5
= 1119 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12578 12585
imp 12586 89
imp 12587 749
imp 734 12588
all 12589
all 12590
imp 962 12524
imp 955 12592
imp 12591 12593
all 12594
all 12595
all 12596
all 12597
= 1148 940
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 938 12603
imp 12604 89
imp 12605 749
imp 734 12606
all 12607
all 12608
= 1156 742
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 740 12614
imp 12615 89
imp 962 12616
imp 955 12617
imp 12609 12618
all 12619
all 12620
all 12621
all 12622
all 12623
spec 971 234 2141
spec 12624 127 12625
spec 12598 112 12626
spec 12572 17 12627
spec 12533 338 12628
spec 12509 5 12629
spec 12486 1 12630
mp 12476 12631 2141
mp 10826 12632 2141
mp 272 12633 2141
mp 12165 12475 12634
mp 12367 12421 12635
intro 12636
imp 4876 89
imp 12638 11203
imp 121 12639
spec 210 5 2141
spec 12640 337 12641
= 374 6
imp 12643 89
all 12644
imp 12645 89
imp 12646 121
spec 492 5 2141
spec 12647 337 12648
mp 10826 12649 2141
mp 2079 12642 12650
mp 12352 12651 2141
mp 369 12637 12652
mp 291 2141 12653
intro 12654
* 6 17
s 12656
+ 12657 1
s 6
* 12659 127
s 12660
= 12658 12661
imp 12662 89
all 12663
imp 12664 89
* 1 12661
+ 12666 12656
= 234 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12665 12672
imp 12673 89
subst 4766 5 337 2141 5028
+ 1045 1
* 1921 127
s 12677
= 12676 12678
imp 12679 89
all 12680
imp 12681 89
* 1 12678
+ 12683 1044
= 234 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 12682 12689
imp 12690 89
= 7 6677
imp 12692 89
all 12693
imp 12694 89
* 1 6677
+ 12696 5
= 127 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12695 12702
imp 12703 89
= 1097 6677
imp 12705 89
all 12706
imp 12707 89
+ 12696 337
= 127 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12708 12714
imp 12715 89
= 2070 6704
imp 12717 89
all 12718
imp 12719 89
* 1 6704
+ 12721 298
= 234 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 12720 12727
imp 12728 89
= 7 6704
imp 12730 89
all 12731
imp 12732 89
+ 12721 5
= 234 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12733 12739
imp 12740 89
imp 12741 10421
imp 12729 12742
= 169 6731
imp 12744 89
all 12745
imp 12746 89
* 1 6731
+ 12748 17
= 375 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12747 12754
imp 12755 89
= 7 6731
imp 12757 89
all 12758
imp 12759 89
+ 12748 5
= 375 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12760 12766
imp 12767 89
imp 12768 104
imp 12756 12769
all 12770
= 169 12427
imp 12772 89
all 12773
imp 12774 89
+ 12432 17
= 337 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12440 104
imp 12783 12784
all 12785
all 12786
= 298 685
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 683 12792
imp 12793 89
= 298 835
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 834 12799
imp 12800 89
imp 12801 104
imp 12794 12802
all 12803
all 12804
all 12805
spec 848 112 2141
spec 12806 17 12807
spec 12787 337 12808
spec 12771 375 12809
spec 12743 1 12810
* 299 234
s 12812
= 1097 12813
imp 12814 89
all 12815
imp 12816 89
* 1 12813
+ 12818 337
= 375 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12817 12824
imp 12825 89
= 2070 299
imp 12827 89
all 12828
imp 12829 89
= 2319 1043
imp 12831 89
all 12832
imp 12833 89
* 1043 375
s 12835
= 7 12836
imp 12837 89
all 12838
imp 12839 89
* 1 12836
+ 12841 5
= 337 12842
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 12840 12847
imp 12848 89
imp 12849 12741
imp 12834 12850
spec 12410 337 2141
spec 12851 375 12852
spec 92 338 2141
mp 12830 12853 12854
mp 12826 12855 2141
mp 12716 12811 12856
= 169 648
imp 12858 89
all 12859
imp 12860 89
* 1 648
+ 12862 17
= 234 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12861 12868
imp 12869 89
subst 12870 5 337 2141 2141
mp 12704 12857 12871
subst 12691 375 1 12872 2141
subst 12674 337 5 12675 12873
mp 291 2141 12874
intro 12875
mp 12352 12655 12876
intro 12877
dne 12878
intro 12879
intro 12880
gen 12881
gen 12882
mp 10829 2141 12883
mp 12140 12884 2141
intro 12885
mp 12143 12350 12886
intro 12887
mp 12146 12307 12888
intro 12889
mp 12305 12306 12890
intro 12891
intro 12892
mp 12169 2141 2141
intro 12894
intro 12895
mp 12171 2141 12896
intro 12897
dne 12898
mp 12169 12893 12899
intro 12900
mp 12140 2141 2141
intro 12902
intro 12903
mp 12171 2141 12904
intro 12905
dne 12906
mp 12140 12901 12907
intro 12908
mp 12172 12909 2141
mp 12271 2141 12910
intro 12911
gen 12912
mp 12174 2141 12913
intro 12914
dne 12915
mp 12244 2141 12916
intro 12917
gen 12918
mp 12177 12217 12919
intro 12920
dne 12921
intro 12922
mp 896 2141 2141
intro 12924
intro 12925
mp 977 2141 12926
intro 12927
dne 12928
mp 896 12923 12929
intro 12930
mp 975 2141 2141
intro 12932
intro 12933
mp 977 2141 12934
intro 12935
dne 12936
mp 975 12931 12937
intro 12938
mp 978 2141 2141
intro 12940
intro 12941
mp 980 2141 12942
intro 12943
dne 12944
mp 978 12939 12945
intro 12946
mp 980 2141 11441
intro 12948
dne 12949
mp 252 12947 12950
intro 12951
mp 981 12952 2141
mp 12152 2141 12953
intro 12954
gen 12955
mp 983 2141 12956
intro 12957
dne 12958
mp 12125 2141 12959
intro 12960
gen 12961
mp 986 2141 12962
intro 12963
dne 12964
intro 12965
gen 12966
gen 12967
mp 1028 12098 12968
intro 12969
* 373 337
s 12971
= 7 12972
imp 12973 89
all 12974
imp 12975 89
* 1 12972
+ 12977 5
= 298 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12976 12983
imp 12984 89
imp 12985 89
all 12986
imp 947 89
all 12988
imp 12989 89
= 253 265
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 263 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
all 13000
spec 559 375 2141
spec 13001 234 13002
spec 12990 5 13003
= 169 12972
imp 13005 89
all 13006
imp 13007 89
+ 12977 17
= 298 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13008 13014
imp 13015 89
* 335 298
s 13017
= 7 13018
imp 13019 89
all 13020
imp 13021 89
* 1 13018
+ 13023 5
= 327 13024
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 13022 13029
imp 13030 89
* 335 375
s 13032
= 169 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 17
= 337 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
= 7 13033
imp 13047 89
all 13048
imp 13049 89
+ 13038 5
= 337 13051
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 13050 13056
imp 13057 89
imp 13058 104
imp 13046 13059
* 296 337
s 13061
= 169 13062
imp 13063 89
all 13064
imp 13065 89
* 1 13062
+ 13067 17
= 298 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13066 13073
imp 13074 89
= 7 13062
imp 13076 89
all 13077
imp 13078 89
+ 13067 5
= 298 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13079 13085
imp 13086 89
imp 13087 104
imp 13075 13088
all 13089
* 373 298
s 13091
= 169 13092
imp 13093 89
all 13094
imp 13095 89
* 1 13092
+ 13097 17
= 327 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 13096 13103
imp 13104 89
= 7 13092
imp 13106 89
all 13107
imp 13108 89
+ 13097 5
= 327 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13109 13115
imp 13116 89
imp 13117 104
imp 13105 13118
all 13119
all 13120
= 253 685
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 683 13126
imp 13127 89
= 253 835
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 834 13133
imp 13134 89
imp 13135 104
imp 13128 13136
all 13137
all 13138
all 13139
spec 848 234 2141
spec 13140 127 13141
spec 13121 17 13142
spec 13090 1 13143
spec 13060 5 13144
imp 13031 13058
imp 1577 13146
imp 900 12502
all 13148
spec 13149 17 2141
spec 13147 1 13150
mp 1911 13151 2141
mp 12985 13152 2141
mp 11153 13145 13153
mp 11329 13154 2141
subst 13031 1 5 13155 2141
mp 13016 2141 13156
intro 13157
gen 13158
mp 12987 13004 13159
intro 13160
dne 13161
intro 13162
intro 13163
intro 13164
gen 13165
gen 13166
gen 13167
gen 13168
gen 13169
gen 13170
gen 13171
mp 972 12970 13172
intro 13173
imp 587 508
imp 469 13175
all 13176
+ 234 17
+ 13178 1
= 13179 5
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
imp 13186 89
imp 469 13187
imp 13188 89
imp 13189 89
all 13190
+ 1771 1
= 13192 5
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 511 13197
imp 13198 89
imp 13199 89
imp 469 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
spec 521 113 2141
spec 13205 5 13206
imp 947 272
imp 1372 13208
all 13209
all 13210
imp 13211 89
imp 1425 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 915 868
imp 900 13221
all 13222
all 13223
imp 13224 89
all 13225
= 3424 5
imp 13227 89
all 13228
imp 13229 89
imp 4169 508
imp 469 13231
all 13232
= 1104 5
imp 13234 89
all 13235
imp 13236 89
imp 947 868
imp 1372 13238
all 13239
all 13240
imp 13241 89
all 13242
imp 13243 89
imp 13237 13244
imp 13233 13245
imp 469 13246
imp 12501 868
imp 734 13248
all 13249
all 13250
imp 13251 89
all 13252
imp 13253 89
imp 11869 13254
imp 511 13255
imp 469 13256
all 13257
= 1035 742
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 740 13263
imp 13264 89
imp 13265 868
imp 734 13266
all 13267
all 13268
imp 13269 89
all 13270
imp 13271 89
imp 11199 13272
imp 511 13273
imp 469 13274
all 13275
all 13276
spec 881 127 2141
spec 13277 112 13278
spec 13258 17 13279
spec 13247 1 13280
mp 469 13281 2141
mp 13177 13282 2141
= 3424 13178
imp 13284 89
all 13285
imp 13286 89
= 1104 1771
imp 13288 89
all 13289
imp 13290 89
imp 13196 13237
imp 13291 13292
= 2206 17
imp 13294 89
all 13295
imp 13296 89
imp 108 11869
imp 13297 13298
all 13299
spec 125 127 2141
spec 13300 7991 13301
spec 13293 1 13302
= 7991 7991
spec 13285 5 2141
refl 7991
law 13306
mp 13304 13305 13307
intro 13308
mp 13287 13303 13309
mp 13183 13310 2141
mp 13230 13283 13311
imp 12501 272
imp 369 13313
all 13314
all 13315
imp 13316 89
imp 2164 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
= 336 12056
imp 13326 89
all 13327
imp 13328 89
* 1 12056
+ 13330 127
= 5 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13329 13336
imp 13337 89
= 127 12158
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 12156 13343
imp 13344 89
= 112 12158
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 12156 13350
imp 13351 89
imp 13345 13352
imp 1372 13353
all 13354
all 13355
imp 13356 89
imp 13338 13357
imp 13358 89
imp 13359 89
all 13360
imp 4169 639
imp 469 13362
all 13363
= 8 375
imp 13365 89
all 13366
imp 13367 89
imp 13368 720
imp 469 13369
all 13370
* 376 127
s 13372
= 169 13373
imp 13374 89
all 13375
imp 13376 89
* 1 13373
+ 13378 17
= 5 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13377 13384
imp 13385 89
= 234 742
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 740 13391
imp 13392 89
imp 13393 756
imp 369 13394
all 13395
all 13396
imp 13397 89
imp 13386 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 504 13403
imp 13371 13404
imp 716 13405
imp 504 591
imp 469 13407
all 13408
= 5 11322
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 11321 13414
imp 13415 89
= 375 908
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 906 13421
imp 13422 89
= 112 908
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 906 13428
imp 13429 89
imp 13423 13430
imp 734 13431
all 13432
all 13433
imp 13434 89
imp 13416 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 587 13440
imp 13409 13441
imp 583 13442
all 13443
spec 772 1 2141
spec 771 5 13445
spec 13444 112 13446
spec 13406 17 13447
mp 465 13448 2141
mp 13364 13449 2141
= 13192 17
imp 13451 89
all 13452
imp 13453 89
= 113 1771
imp 13455 89
all 13456
imp 13457 89
= 128 4332
imp 13459 89
all 13460
imp 13461 89
+ 4332 1
= 13463 5
imp 13464 89
all 13465
imp 13466 89
imp 13467 853
imp 13462 13468
= 3424 17
imp 13470 89
all 13471
imp 13472 89
imp 108 13230
imp 13473 13474
all 13475
spec 125 17 2141
spec 13476 13178 13477
spec 13469 5 13478
+ 17 234
= 13480 13178
spec 13456 234 2141
+ 1 112
= 113 13483
spec 15 17 2141
spec 13484 234 13485
mp 13481 13482 13486
intro 13487
mp 13458 13479 13488
mp 13454 13489 2141
mp 117 13450 13490
= 2425 340
imp 13492 89
all 13493
imp 13494 89
+ 345 375
= 17 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
imp 12524 272
imp 331 13504
all 13505
all 13506
imp 13507 89
imp 13503 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
spec 13514 1 2141
imp 947 13352
imp 1372 13518
all 13519
all 13520
imp 13521 89
imp 13338 13522
imp 13523 89
spec 13320 17 2141
mp 13338 2141 2141
= 234 12433
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 12431 13531
imp 13532 89
= 127 12433
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 12431 13538
imp 13539 89
imp 13533 13540
imp 3909 13541
= 234 908
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 906 13547
imp 13548 89
imp 13423 13549
imp 331 13550
all 13551
spec 13552 5 2141
spec 13542 1 13553
mp 1372 13554 2141
* 373 327
s 13556
= 7 13557
imp 13558 89
all 13559
imp 13560 89
* 1 13557
+ 13562 5
= 253 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13561 13568
imp 13569 89
imp 13570 13533
imp 3909 13571
imp 12524 13423
imp 331 13573
all 13574
spec 13575 5 2141
spec 13572 1 13576
mp 1372 13577 2141
mp 947 13578 2141
mp 13345 13555 13579
intro 13580
intro 13581
gen 13582
gen 13583
mp 13521 13526 13584
intro 13585
mp 13524 13525 13586
intro 13587
mp 13322 13517 13588
intro 13589
intro 13590
mp 13356 2141 2141
intro 13592
intro 13593
mp 13358 2141 13594
intro 13595
dne 13596
mp 13356 13591 13597
intro 13598
intro 13526
intro 13600
mp 13358 2141 13601
intro 13602
dne 13603
mp 13338 13599 13604
intro 13605
mp 13359 13606 2141
mp 13516 2141 13607
intro 13608
gen 13609
mp 13361 13491 13610
intro 13611
dne 13612
mp 13325 2141 13613
intro 13614
gen 13615
mp 13226 13312 13616
intro 13617
dne 13618
intro 13619
mp 13183 2141 2141
intro 13621
intro 13622
mp 13185 2141 13623
intro 13624
dne 13625
mp 13183 13620 13626
intro 13627
mp 13177 2141 2141
intro 13629
intro 13630
mp 13185 2141 13631
intro 13632
dne 13633
mp 13177 13628 13634
intro 13635
mp 13186 2141 2141
intro 13637
intro 13638
mp 13188 2141 13639
intro 13640
dne 13641
mp 13186 13636 13642
intro 13643
mp 469 2141 2141
intro 13645
intro 13646
mp 13188 2141 13647
intro 13648
dne 13649
mp 469 13644 13650
intro 13651
mp 13189 13652 2141
mp 13220 2141 13653
intro 13654
gen 13655
mp 13191 13207 13656
intro 13657
dne 13658
gen 13659
gen 13660
gen 13661
gen 13662
mp 932 13174 13663
intro 13664
= 169 127
imp 13666 89
all 13667
imp 13668 89
imp 915 13352
imp 13669 13670
all 13671
all 13672
imp 13673 89
all 13674
imp 13675 89
imp 504 13676
all 13677
spec 13677 5 2141
spec 92 5 2141
mp 5220 13679 13680
intro 13681
= 169 335
imp 13683 89
all 13684
imp 13685 89
imp 13686 13670
all 13687
all 13688
imp 13689 89
all 13690
imp 13691 89
imp 646 13692
imp 13677 13693
all 13694
imp 440 869
all 13696
all 13697
imp 13698 89
all 13699
imp 13700 89
imp 11611 13701
ind 13677
= 0 265
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 263 13708
imp 13709 89
imp 12165 13710
imp 440 13711
all 13712
all 13713
spec 13699 0 2141
spec 181 5 2141
imp 97 11203
imp 11644 13717
spec 11208 0 11209
spec 13718 5 13719
mp 440 13720 2141
spec 97 5 2141
mp 11611 13721 13722
mp 5215 13716 13723
intro 13724
dne 13725
intro 13726
intro 13727
gen 13728
gen 13729
mp 13714 13715 13730
intro 13731
intro 13732
mp 13702 13703 13733
mp 504 2141 2141
= 169 296
imp 13736 89
all 13737
imp 13738 89
imp 947 756
imp 13739 13740
all 13741
all 13742
imp 13743 89
all 13744
imp 13745 89
imp 12440 89
all 13747
imp 915 89
all 13749
imp 13750 89
= 327 265
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 263 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
all 13761
spec 559 234 2141
spec 13762 127 13763
spec 13751 5 13764
imp 12501 13430
imp 991 13766
all 13767
all 13768
imp 13769 89
all 13770
imp 13771 89
* 335 234
s 13773
= 169 13774
imp 13775 89
all 13776
imp 13777 89
* 1 13774
+ 13779 17
= 5 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13778 13785
imp 13786 89
imp 13549 13430
imp 900 13788
all 13789
all 13790
imp 13791 89
imp 13787 13792
imp 13793 89
imp 13794 89
all 13795
= 456 234
imp 13797 89
all 13798
imp 13799 89
= 59 375
imp 13801 89
all 13802
imp 13803 89
imp 4169 13804
imp 469 13805
all 13806
* 296 375
s 13808
= 169 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 17
= 5 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
= 375 940
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 938 13827
imp 13828 89
= 112 940
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 938 13834
imp 13835 89
imp 13829 13836
imp 1372 13837
all 13838
all 13839
imp 13840 89
imp 13822 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 4169 13846
imp 13807 13847
imp 13800 13848
= 456 375
imp 13850 89
all 13851
imp 13852 89
= 59 337
imp 13854 89
all 13855
imp 13856 89
imp 504 13857
imp 469 13858
all 13859
= 5 13009
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13008 13865
imp 13866 89
= 337 12494
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 12492 13872
imp 13873 89
= 112 12494
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 12492 13879
imp 13880 89
imp 13874 13881
imp 734 13882
all 13883
all 13884
imp 13885 89
imp 13867 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13368 13891
imp 13860 13892
imp 13853 13893
all 13894
= 298 742
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 740 13900
imp 13901 89
imp 13902 756
imp 734 13903
all 13904
all 13905
imp 13906 89
imp 730 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 504 13912
imp 723 13913
imp 716 13914
all 13915
all 13916
spec 772 5 2141
spec 13917 112 13918
spec 13895 17 13919
spec 13849 1 13920
mp 583 13921 2141
= 8 337
imp 13923 89
all 13924
imp 13925 89
imp 13926 13804
imp 469 13927
spec 13928 1 2141
mp 469 13929 2141
imp 13230 108
imp 3285 13931
spec 125 1 2141
spec 124 112 13933
spec 13932 234 13934
mp 587 13935 2141
mp 3604 13936 2141
mp 13368 13930 13937
intro 13938
intro 13939
gen 13940
mp 594 13922 13941
= 2206 127
imp 13943 89
all 13944
imp 13945 89
imp 11199 108
imp 2079 13947
spec 124 375 13933
spec 13948 112 13949
* 335 337
s 13951
= 7 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 5
= 298 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
= 8 298
imp 13966 89
all 13967
imp 13968 89
imp 13965 13969
= 8 327
imp 13971 89
all 13972
imp 13973 89
imp 947 13974
all 13975
= 8 253
imp 13977 89
all 13978
imp 13979 89
imp 12997 13980
all 13981
all 13982
spec 777 375 2141
spec 13983 234 13984
spec 13976 17 13985
spec 13970 1 13986
mp 12440 13987 2141
mp 13926 13950 13988
mp 13946 13989 2141
mp 587 13942 13990
imp 12524 13836
imp 6483 13992
all 13993
all 13994
imp 13995 89
all 13996
imp 13997 89
spec 13996 1 2141
= 5 234
imp 14000 89
= 374 337
imp 14002 89
all 14003
imp 14004 89
= 375 13110
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 13109 14010
imp 14011 89
= 127 13110
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 13109 14017
imp 14018 89
imp 14012 14019
imp 14005 14020
= 234 12494
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 12492 14026
imp 14027 89
imp 13874 14028
imp 369 14029
all 14030
spec 14031 5 2141
spec 14021 1 14032
mp 900 14033 2141
* 373 253
s 14035
= 7 14036
imp 14037 89
all 14038
imp 14039 89
* 1 14036
+ 14041 5
= 1035 14042
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 14040 14047
imp 14048 89
imp 14049 14012
imp 14005 14050
imp 12548 13874
imp 369 14052
all 14053
spec 14054 5 2141
spec 14051 1 14055
mp 900 14056 2141
mp 12501 14057 2141
mp 13549 14034 14058
intro 14059
spec 12640 234 12641
spec 12647 234 12648
mp 991 14062 2141
mp 3390 14061 14063
mp 14001 14064 2141
mp 900 14060 14065
mp 13430 2141 14066
intro 14067
* 6 298
s 14069
= 169 14070
imp 14071 89
all 14072
imp 14073 89
* 1 14070
+ 14075 17
= 127 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14074 14081
imp 14082 89
subst 4766 5 234 2141 5028
* 376 327
s 14085
= 7 14086
imp 14087 89
all 14088
imp 14089 89
* 1 14086
+ 14091 5
= 253 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14090 14097
imp 14098 89
* 338 298
s 14100
= 7 14101
imp 14102 89
all 14103
imp 14104 89
* 1 14101
+ 14106 5
= 127 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14105 14112
imp 14113 89
= 336 14086
imp 14115 89
all 14116
imp 14117 89
+ 14091 127
= 253 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14118 14124
imp 14125 89
* 338 253
s 14127
= 297 14128
imp 14129 89
all 14130
imp 14131 89
* 1 14128
+ 14133 234
= 1035 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14132 14139
imp 14140 89
= 7 14128
imp 14142 89
all 14143
imp 14144 89
+ 14133 5
= 1035 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14153 5600
imp 14141 14154
* 299 1035
s 14156
= 169 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 17
= 1156 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
= 7 14157
imp 14171 89
all 14172
imp 14173 89
+ 14162 5
= 1156 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14174 14180
imp 14181 89
imp 14182 104
imp 14170 14183
all 14184
* 373 1156
s 14186
= 169 14187
imp 14188 89
all 14189
imp 14190 89
* 1 14187
+ 14192 17
= 1119 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 14191 14198
imp 14199 89
= 7 14187
imp 14201 89
all 14202
imp 14203 89
+ 14192 5
= 1119 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14204 14210
imp 14211 89
imp 14212 104
imp 14200 14213
all 14214
all 14215
= 1148 685
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 683 14221
imp 14222 89
= 1148 835
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 834 14228
imp 14229 89
imp 14230 104
imp 14223 14231
all 14232
all 14233
all 14234
spec 848 327 2141
spec 14235 298 14236
spec 14216 234 14237
spec 14185 112 14238
spec 14155 1 14239
mp 14126 14240 2141
mp 14099 14241 2141
subst 14114 112 1 14242 2141
intro 14243
* 6 253
s 14245
= 169 14246
imp 14247 89
all 14248
imp 14249 89
* 1 14246
+ 14251 17
= 1035 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14250 14257
imp 14258 89
subst 10461 234 5 14084 10522
subst 14259 5 234 14260 2141
mp 14099 14244 14261
subst 14083 234 5 14084 14262
mp 13430 2141 14263
intro 14264
mp 14001 14068 14265
intro 14266
dne 14267
intro 14268
intro 14269
gen 14270
gen 14271
mp 13769 13999 14272
intro 14273
intro 14274
mp 13791 2141 2141
intro 14276
intro 14277
mp 13793 2141 14278
intro 14279
dne 14280
mp 13791 14275 14281
intro 14282
mp 13787 2141 2141
intro 14284
intro 14285
mp 13793 2141 14286
intro 14287
dne 14288
mp 13787 14283 14289
intro 14290
mp 13794 14291 2141
mp 13998 2141 14292
intro 14293
gen 14294
mp 13796 13991 14295
intro 14296
dne 14297
mp 13772 2141 14298
intro 14299
gen 14300
mp 13748 13765 14301
intro 14302
dne 14303
mp 13746 2141 14304
intro 14305
gen 14306
mp 13675 13735 14307
intro 14308
dne 14309
intro 14310
= 25 168
imp 14312 89
all 14313
imp 14314 89
imp 186 108
imp 14315 14316
spec 124 193 13933
spec 14317 17 14318
spec 102 1 2141
mp 102 14319 14320
mp 646 14321 2141
mp 504 14311 14322
intro 14323
intro 14324
gen 14325
mp 13695 13734 14326
mp 13678 13682 14327
intro 14328
intro 14329
intro 14330
gen 14331
gen 14332
gen 14333
gen 14334
mp 882 13665 14335
intro 14336
+ 693 5
= 14338 234
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 834 14343
imp 14344 89
+ 693 17
= 14346 234
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 683 14351
imp 14352 89
= 374 13774
imp 14354 89
all 14355
imp 14356 89
* 13774 1
+ 14358 112
= 14359 375
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 14357 14364
imp 14365 89
= 7 13774
imp 14367 89
all 14368
imp 14369 89
+ 14358 5
= 14371 375
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 14378 4876
imp 14366 14379
* 13809 1
+ 14381 17
= 14382 337
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 13813 14387
imp 14388 89
= 7 13809
imp 14390 89
all 14391
imp 14392 89
+ 14381 5
= 14394 337
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14393 14399
imp 14400 89
imp 14401 104
imp 14389 14402
all 14403
= 805 298
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 804 14409
imp 14410 89
= 528 298
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 526 14416
imp 14417 89
imp 14418 104
imp 14411 14419
all 14420
all 14421
spec 824 127 2141
spec 14422 258 14423
spec 14404 5 14424
spec 14380 1 14425
+ 13779 5
= 375 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14370 14432
imp 14433 89
imp 14434 14378
* 736 1
+ 14436 5
= 14437 337
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 740 14442
imp 14443 89
imp 749 14444
all 14445
= 298 265
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 263 14451
imp 14452 89
= 542 298
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 263 14458
imp 14459 89
imp 14453 14460
all 14461
all 14462
spec 829 127 2141
spec 14463 112 14464
spec 14446 17 14465
spec 14435 5 14466
mp 692 14467 2141
mp 14353 14426 14468
spec 14435 1 14466
mp 842 14470 2141
mp 14345 14469 14471
intro 14472
intro 14473
gen 14474
gen 14475
gen 14476
gen 14477
gen 14478
mp 849 14337 14479
intro 14480
mp 263 2141 2141
intro 14482
intro 14483
mp 271 2141 14484
intro 14485
dne 14486
mp 263 2141 14487
mp 269 2141 2141
intro 14489
intro 14490
mp 271 2141 14491
intro 14492
dne 14493
spec 14348 1 2141
* 651 5
+ 14496 17
= 14497 1
subst 10526 127 265 2141 10665
= 14497 42
= 693 684
spec 66 259 2141
spec 14501 1 14502
refl 542
law 14504
subst 14500 541 264 14503 14505
subst 14498 265 127 14499 14506
mp 543 14495 14507
intro 14508
mp 14350 2141 14509
intro 14510
gen 14511
mp 268 14494 14512
intro 14513
dne 14514
mp 546 14488 14515
intro 14516
intro 14517
gen 14518
gen 14519
gen 14520
gen 14521
mp 830 14481 14522
intro 14523
imp 791 89
all 14525
+ 786 17
= 787 14527
= 10641 13483
imp 14529 5510
spec 10649 17 10650
spec 14530 786 14531
+ 7831 127
= 14533 1
+ 6671 112
+ 7831 112
= 14535 14536
imp 504 4876
imp 121 14538
spec 214 5 2141
spec 14539 1 14540
= 374 296
imp 14542 89
all 14543
imp 14544 89
+ 1376 112
= 14546 375
+ 6671 127
= 14548 375
imp 14549 204
imp 14547 14550
imp 3669 14551
+ 377 127
= 14553 337
+ 8234 234
= 14555 337
imp 14556 204
imp 14554 14557
imp 3806 14558
all 14559
= 2425 299
imp 14561 89
all 14562
imp 14563 89
+ 339 234
= 14565 298
+ 8074 17
= 14567 298
imp 14568 204
imp 14566 14569
imp 14564 14570
all 14571
all 14572
+ 300 112
= 14574 327
* 299 1
+ 14576 17
= 14577 327
imp 14578 204
imp 14575 14579
imp 4662 14580
all 14581
all 14582
all 14583
= 787 253
= 790 253
imp 14586 204
imp 14585 14587
imp 785 14588
all 14589
all 14590
all 14591
all 14592
spec 799 234 2141
spec 14593 127 14594
spec 14584 17 14595
spec 14573 112 14596
spec 14560 1 14597
spec 14552 5 14598
mp 14545 14599 2141
mp 791 14600 2141
mp 788 14601 2141
mp 108 14541 14602
= 14533 375
= 14535 375
imp 14605 504
imp 14604 14606
imp 4330 14607
+ 377 234
= 14609 337
+ 8234 127
= 14611 337
imp 14612 204
imp 14610 14613
imp 4460 14614
all 14615
+ 339 375
= 14617 298
imp 14618 14569
imp 4559 14619
all 14620
all 14621
spec 14584 112 14595
spec 14622 17 14623
spec 14616 5 14624
spec 14608 1 14625
mp 785 14626 2141
mp 788 14627 2141
mp 791 14628 2141
mp 204 14603 14629
subst 4766 5 1 14630 5028
subst 3193 1 5 14631 3195
refl 14527
law 14633
subst 14537 5 1 14632 14634
= 1 14546
refl 790
law 14637
subst 14636 790 234 2141 14638
subst 10510 790 14527 14635 14639
subst 14534 234 14527 14640 2141
mp 14528 14532 14641
mp 4147 2141 14642
intro 14643
gen 14644
mp 14526 2141 14645
intro 14646
dne 14647
mp 37 2141 14648
intro 14649
gen 14650
mp 808 2141 14651
intro 14652
dne 14653
intro 14654
mp 816 2141 2141
intro 14656
intro 14657
mp 818 2141 14658
intro 14659
dne 14660
mp 816 14655 14661
intro 14662
mp 526 2141 2141
intro 14664
intro 14665
mp 818 2141 14666
intro 14667
dne 14668
mp 526 14663 14669
intro 14670
mp 819 14671 2141
intro 14672
mp 809 2141 2141
intro 14674
intro 14675
mp 811 2141 14676
intro 14677
dne 14678
mp 809 14673 14679
intro 14680
mp 804 2141 2141
intro 14682
intro 14683
mp 811 2141 14684
intro 14685
dne 14686
mp 804 14681 14687
intro 14688
mp 812 14689 2141
intro 14690
intro 14691
gen 14692
gen 14693
gen 14694
gen 14695
mp 825 14524 14696
intro 14697
s 14533
+ 14699 1
= 14700 14533
imp 14701 89
all 14702
imp 14703 89
spec 181 787 2141
+ 14546 1
= 14706 14533
imp 14707 89
all 14708
imp 14709 89
= 14700 14546
imp 14711 89
all 14712
imp 14713 89
+ 7834 234
s 14715
+ 14716 1
+ 7830 127
= 14717 14718
imp 14719 89
all 14720
imp 14721 89
+ 14718 1
= 14723 5
imp 14724 89
all 14725
imp 14726 89
= 14717 5
imp 14728 89
all 14729
imp 14730 89
imp 14727 14731
imp 14722 14732
* 338 127
+ 14734 375
s 14735
+ 14736 1
= 14737 17
imp 14738 89
all 14739
imp 14740 89
= 14737 5
imp 14742 89
all 14743
imp 14744 89
imp 108 14745
imp 14741 14746
all 14747
s 787
spec 125 14749 2141
spec 14748 790 14750
spec 14733 787 14751
+ 7831 296
+ 14753 1
= 14754 14546
imp 14755 89
all 14756
imp 14757 89
= 14700 14753
imp 14759 89
all 14760
imp 14761 89
+ 7834 376
= 14717 14763
imp 14764 89
all 14765
imp 14766 89
+ 14763 1
= 14768 5
imp 14769 89
all 14770
imp 14771 89
imp 14772 14731
imp 14767 14773
+ 786 335
spec 14748 14775 14750
spec 14774 790 14776
+ 7831 335
+ 14778 1
= 14779 14753
imp 14780 89
all 14781
imp 14782 89
= 14700 14778
imp 14784 89
all 14785
imp 14786 89
+ 7834 296
= 14717 14788
imp 14789 89
all 14790
imp 14791 89
+ 14788 1
= 14793 5
imp 14794 89
all 14795
imp 14796 89
imp 14797 14731
imp 14792 14798
+ 786 373
spec 14748 14800 14750
spec 14799 14775 14801
= 14749 14800
= 14699 1
imp 14804 14731
spec 110 14749 2141
spec 14805 14800 14806
= 1 14778
addS 786 112
law 14809
refl 14800
law 14811
subst 14808 14800 14749 14810 14812
mp 14803 14807 14813
mp 14787 14802 14814
+ 7831 1
= 14816 7831
imp 14817 89
all 14818
imp 14819 89
+ 7834 1
= 14821 7834
imp 14822 89
all 14823
imp 14824 89
+ 7834 5
= 14793 14826
imp 14827 89
all 14828
imp 14829 89
imp 4164 14830
imp 14825 14831
+ 14734 1
= 14833 14734
imp 14834 89
all 14835
imp 14836 89
+ 14734 17
+ 14838 1
+ 14734 5
= 14839 14840
imp 14841 89
all 14842
imp 14843 89
imp 108 14844
imp 14837 14845
all 14846
+ 12812 1
= 14848 112
imp 14849 89
all 14850
imp 14851 89
+ 12812 17
+ 14853 1
= 14854 135
imp 14855 89
all 14856
imp 14857 89
imp 108 14858
imp 14852 14859
all 14860
all 14861
spec 144 786 2141
spec 14862 786 14863
spec 14847 373 14864
spec 14832 335 14865
spec 92 786 2141
mp 14820 14866 14867
mp 785 14868 2141
mp 14783 14815 14869
mp 14762 14777 14870
+ 1376 1
= 14872 14546
imp 14873 89
all 14874
imp 14875 89
= 14754 1376
imp 14877 89
all 14878
imp 14879 89
= 14768 7830
imp 14881 89
all 14882
imp 14883 89
+ 7830 1
= 14885 5
imp 14886 89
all 14887
imp 14888 89
imp 14889 14772
imp 14884 14890
+ 14734 338
+ 14892 1
= 14893 17
imp 14894 89
all 14895
imp 14896 89
= 14893 5
imp 14898 89
all 14899
imp 14900 89
imp 108 14901
imp 14897 14902
all 14903
spec 125 14775 2141
spec 14904 789 14905
spec 14891 790 14906
* 296 168
+ 14908 1
= 14909 1376
imp 14910 89
all 14911
imp 14912 89
= 14754 14908
imp 14914 89
all 14915
imp 14916 89
* 376 373
= 14768 14918
imp 14919 89
all 14920
imp 14921 89
+ 14918 1
= 14923 5
imp 14924 89
all 14925
imp 14926 89
imp 14927 14772
imp 14922 14928
* 335 6
spec 14904 14930 14905
spec 14929 789 14931
= 14775 14930
= 14753 1
imp 14934 14772
spec 110 14775 2141
spec 14935 14930 14936
= 1 14908
mulS 335 5
law 14939
refl 14930
law 14941
subst 14938 14930 14775 14940 14942
mp 14933 14937 14943
mp 14917 14932 14944
= 14923 377
imp 14946 89
all 14947
imp 14948 89
imp 11203 14949
imp 11366 14950
= 1097 338
imp 14952 89
all 14953
imp 14954 89
+ 6674 1
= 14956 339
imp 14957 89
all 14958
imp 14959 89
imp 108 14960
imp 14955 14961
all 14962
* 299 17
+ 14964 1
= 14965 148
imp 14966 89
all 14967
imp 14968 89
imp 108 14969
imp 3873 14970
all 14971
all 14972
spec 157 335 2141
spec 14973 335 14974
spec 14963 6 14975
spec 14951 1 14976
mp 11362 14977 11400
mp 186 14978 2141
mp 14913 14945 14979
mp 14880 14907 14980
= 790 790
spec 14874 17 2141
mp 14982 14983 14638
intro 14984
mp 14876 14981 14985
mp 14758 14871 14986
mp 14714 14752 14987
= 790 787
= 14546 1
imp 14990 14727
spec 110 790 2141
spec 14991 787 14992
= 1 14533
refl 787
law 14995
subst 14994 787 234 2141 14996
subst 14990 234 787 14997 2141
mp 14989 14993 14998
mp 14710 14988 14999
mp 14704 14705 15000
intro 15001
mp 186 15002 11598
intro 15003
dne 15004
intro 15005
intro 15006
intro 15007
gen 15008
gen 15009
gen 15010
gen 15011
gen 15012
gen 15013
mp 800 14698 15014
intro 15015
imp 3193 89
spec 210 1 2141
spec 209 5 15018
imp 512 504
spec 206 5 2141
spec 15020 1 15021
mp 200 15022 2141
mp 204 15019 15023
imp 4876 121
spec 110 5 2141
spec 15025 1 15026
subst 3193 1 5 2141 3195
mp 104 15027 15028
mp 108 2141 15029
intro 15030
mp 15017 15024 15031
intro 15032
gen 15033
gen 15034
mp 781 15016 15035
intro 15036
+ 5 264
= 15038 127
spec 3283 264 2141
* 5 651
+ 17 15041
= 15042 1
= 25 42
spec 15 5 2141
spec 15044 264 15045
subst 15043 265 127 14499 15046
mp 15039 15040 15047
intro 15048
mp 3285 2141 15049
intro 15050
gen 15051
mp 268 14494 15052
intro 15053
dne 15054
intro 15055
gen 15056
gen 15057
gen 15058
gen 15059
mp 778 15037 15060
intro 15061
* 6 234
s 15063
* 15064 1
* 13774 17
s 15066
= 15065 15067
imp 15068 89
all 15069
imp 15070 89
imp 4999 15071
all 15072
imp 15073 89
all 15074
imp 204 591
imp 469 15076
all 15077
* 6 375
s 15079
* 15080 1
* 12427 17
s 15082
= 15081 15083
imp 15084 89
all 15085
imp 15086 89
imp 646 15087
all 15088
imp 15089 89
all 15090
imp 15091 89
imp 15078 15092
imp 583 15093
spec 665 17 2141
spec 15094 5 15095
mp 716 15096 2141
mp 723 15097 2141
+ 13779 112
= 5 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 14357 15104
imp 15105 89
imp 915 13430
imp 900 15107
all 15108
all 15109
imp 15110 89
imp 15106 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
s 14496
* 650 234
+ 15118 17
* 15117 15119
+ 234 15120
= 15121 685
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 683 15126
imp 15127 89
* 13809 112
s 15129
* 13808 337
+ 15131 127
* 15130 15132
+ 337 15133
= 15134 742
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 740 15139
imp 15140 89
imp 749 15141
imp 734 15142
all 15143
all 15144
imp 15145 89
imp 15128 15146
imp 15147 89
s 541
* 258 127
+ 15150 5
* 15149 15151
+ 127 15152
spec 15114 15153 2141
= 25 650
imp 15155 89
all 15156
imp 15157 89
imp 121 12646
spec 175 5 2141
spec 15159 258 15160
= 128 650
imp 15162 89
all 15163
imp 15164 89
imp 13230 121
imp 3573 15166
= 128 17
imp 15168 89
all 15169
imp 15170 89
imp 108 853
imp 15171 15172
all 15173
spec 125 5 2141
spec 15174 112 15175
spec 15167 258 15176
mp 3252 15177 2141
+ 12328 1
= 15179 650
imp 15180 89
all 15181
imp 15182 89
= 128 12328
imp 15184 89
all 15185
imp 15186 89
* 51 234
= 3424 15188
imp 15189 89
all 15190
imp 15191 89
+ 15188 1
= 15193 5
imp 15194 89
all 15195
imp 15196 89
imp 15197 13230
imp 15192 15198
= 1104 17
imp 15200 89
all 15201
imp 15202 89
imp 108 13237
imp 15203 15204
all 15205
spec 125 112 2141
spec 15206 7859 15207
spec 15199 258 15208
= 112 7859
imp 5600 13230
spec 110 112 2141
spec 15211 7859 15212
= 1 12328
spec 56 112 2141
refl 7859
law 15216
subst 15214 7859 112 15215 15217
mp 15210 15213 15218
mp 15187 15209 15219
= 15193 786
imp 15221 89
all 15222
imp 15223 89
imp 13230 15224
imp 6533 15225
= 456 296
imp 15227 89
all 15228
imp 15229 89
+ 7856 1
= 15231 1376
imp 15232 89
all 15233
imp 15234 89
imp 108 15235
imp 15230 15236
all 15237
= 15231 148
imp 15239 89
all 15240
imp 15241 89
imp 108 15242
imp 716 15243
all 15244
all 15245
spec 157 51 2141
spec 15246 168 15247
spec 15238 112 15248
spec 15226 112 15249
mp 6529 15250 6542
spec 92 112 2141
mp 4831 15251 15252
mp 15183 15220 15253
mp 15165 15178 15254
mp 15158 15161 15255
mp 683 2141 15256
* 1 15151
+ 15258 127
* 15259 259
+ 15260 5
= 15153 15261
spec 15123 15259 2141
s 693
* 15264 15119
+ 234 15265
* 1 15119
+ 15267 234
* 15268 651
+ 15269 17
= 15266 15270
s 14358
* 13773 375
+ 15273 5
* 15272 15274
+ 375 15275
* 1 15274
+ 15277 375
* 15278 13774
+ 15279 5
= 15276 15280
all 15281
s 14381
* 13808 17
+ 15284 5
* 15283 15285
+ 17 15286
* 1 15285
+ 15288 17
* 15289 13809
+ 15290 5
= 15287 15291
all 15292
all 15293
spec 678 258 2141
spec 15294 127 15295
spec 15282 5 15296
spec 15271 1 15297
mp 15262 15263 15298
intro 15299
mp 15125 15257 15300
intro 15301
mp 15128 2141 15302
= 14436 15133
imp 15304 89
all 15305
imp 15306 89
* 12972 1
= 15308 5
imp 15309 89
all 15310
imp 15311 89
+ 298 5
= 15313 13009
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 13008 15318
imp 15319 89
imp 15312 15320
imp 13016 15321
+ 15273 112
* 15067 15323
= 169 13018
imp 15325 89
all 15326
imp 15327 89
+ 13023 17
= 327 15329
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 15328 15334
imp 15335 89
* 13018 1
= 15337 5
imp 15338 89
all 15339
imp 15340 89
+ 327 5
= 15342 15329
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15328 15347
imp 15348 89
imp 15341 15349
imp 15336 15350
all 15351
= 169 13557
imp 15353 89
all 15354
imp 15355 89
+ 13562 17
= 253 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 15356 15362
imp 15363 89
* 13557 1
= 15365 5
imp 15366 89
all 15367
imp 15368 89
+ 253 5
= 15370 15357
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15356 15375
imp 15376 89
imp 15369 15377
imp 15364 15378
all 15379
all 15380
= 1035 685
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 683 15386
imp 15387 89
+ 1035 5
= 15389 685
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 683 15394
imp 15395 89
imp 697 15396
imp 15388 15397
all 15398
all 15399
all 15400
spec 711 375 2141
spec 15401 234 15402
spec 15381 5 15403
spec 15352 1 15404
spec 15322 15324 15405
mp 749 15406 2141
= 14436 15130
imp 15408 89
all 15409
imp 15410 89
* 376 337
s 15412
* 15413 127
s 15414
= 15308 15415
imp 15416 89
all 15417
imp 15418 89
* 15415 5
= 15308 15420
imp 15421 89
all 15422
imp 15423 89
imp 15419 15424
= 15337 17
imp 15426 89
all 15427
imp 15428 89
= 15337 69
imp 15430 89
all 15431
imp 15432 89
imp 15429 15433
all 15434
spec 489 15064 2141
spec 15435 15067 15436
spec 15425 15323 15437
= 7 375
imp 15439 89
all 15440
imp 15441 89
* 6 337
s 15443
* 15444 1
= 15445 15415
imp 15446 89
all 15447
imp 15448 89
imp 15442 15449
spec 15450 5 2141
mp 734 15451 2141
mp 15411 15438 15452
mp 15307 15407 15453
intro 15454
intro 15455
gen 15456
gen 15457
mp 15145 15303 15458
intro 15459
mp 15148 15154 15460
intro 15461
mp 15116 2141 15462
intro 15463
gen 15464
mp 15075 15098 15465
intro 15466
dne 15467
intro 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
mp 773 15062 15475
intro 15476
mp 683 2141 2141
intro 15478
intro 15479
mp 691 2141 15480
intro 15481
dne 15482
mp 683 2141 15483
mp 689 2141 2141
intro 15485
intro 15486
mp 691 2141 15487
intro 15488
dne 15489
+ 375 17
= 15491 15099
imp 15492 89
all 15493
imp 15494 89
= 14358 17
imp 15496 89
all 15497
+ 13814 127
= 1467 15499
imp 15500 89
all 15501
imp 15502 89
* 8 13774
+ 15504 112
= 15491 15505
spec 15501 8 2141
* 18 13809
+ 15508 127
= 13483 15509
* 5 13774
+ 15511 112
subst 10348 375 15512 2141 10457
* 17 13809
+ 15514 127
+ 15515 1
= 15516 15509
* 13809 5
= 1 15518
refl 14358
law 15520
subst 15519 14358 17 2141 15521
subst 4175 17 14358 15522 4177
+ 15515 15518
= 15524 1
* 1 8503
+ 5626 112
+ 8504 15527
+ 5 15528
+ 9031 15529
+ 15526 15530
+ 1 15531
= 1 15509
= 15509 1
+ 8504 5626
+ 5 15535
+ 9031 15536
+ 15526 15537
+ 1 15538
+ 15539 112
+ 8524 5628
+ 17 15541
+ 6358 15542
+ 9738 15543
+ 5 15544
+ 15545 127
= 15546 1
+ 15538 112
+ 1 15548
+ 15544 127
+ 5 15550
= 15551 8
= 15550 1
+ 15537 112
+ 15526 15554
+ 15543 127
+ 9738 15556
+ 9738 1
= 15557 15558
= 15556 1
+ 15536 112
+ 9031 15561
+ 15542 127
+ 6358 15563
+ 6358 1
= 15564 15565
= 15563 1
+ 15535 112
+ 5 15568
+ 15541 127
+ 17 15570
= 15571 25
+ 15541 1
+ 5628 1
+ 8524 15574
= 15573 15575
+ 8661 5
+ 15577 1
+ 8661 8
= 15578 15579
all 15580
spec 23 8504 2141
spec 15581 5626 15582
spec 15576 112 15583
refl 15569
law 15585
subst 15572 15568 15528 15584 15586
+ 15542 1
+ 17 15573
= 15588 15589
+ 112 8
= 159 15591
all 15592
spec 23 5 2141
spec 15593 15535 15594
spec 15590 112 15595
subst 15567 15569 15529 15587 15596
refl 15562
law 15598
subst 15566 15561 15529 15597 15599
+ 15543 1
+ 6358 15588
= 15601 15602
+ 6360 5
+ 15604 1
+ 6360 8
= 15605 15606
all 15607
spec 23 9031 2141
spec 15608 15536 15609
spec 15603 112 15610
subst 15560 15562 15530 15600 15611
refl 15555
law 15613
subst 15559 15554 15530 15612 15614
+ 15544 1
+ 9738 15601
= 15616 15617
+ 9745 5
+ 15619 1
+ 9745 8
= 15620 15621
all 15622
spec 23 15526 2141
spec 15623 15537 15624
spec 15618 112 15625
subst 15553 15555 15531 15615 15626
refl 15549
law 15628
subst 15552 15548 15531 15627 15629
+ 15545 1
+ 5 15616
= 15631 15632
spec 23 1 2141
spec 22 15538 15634
spec 15633 112 15635
subst 15547 15549 15532 15630 15636
= 15509 10641
= 15508 1
+ 8503 234
+ 51 15640
* 13 15641
+ 5 17
+ 8495 375
+ 51 15644
* 15643 15645
= 15646 1
+ 15526 9031
+ 1 15648
+ 15649 15536
+ 9738 6358
+ 5 15651
+ 15652 15542
= 15653 1
+ 15648 15536
+ 1 15655
+ 15651 15542
+ 5 15657
= 15658 8
+ 15651 1
+ 9738 15565
= 15660 15661
spec 15623 9031 15624
spec 15662 15536 15663
refl 15656
law 15665
subst 15659 15655 15538 15664 15666
+ 15652 1
+ 5 15660
= 15668 15669
spec 22 15648 15634
spec 15670 15536 15671
subst 15654 15656 15539 15667 15672
* 1 15641
* 5 15641
+ 15674 15675
* 5 15645
* 17 15645
+ 15677 15678
= 15679 1
+ 15649 15675
+ 15652 15678
= 15682 15668
= 15678 1
* 5 15640
+ 5488 15685
* 17 51
* 17 15644
+ 15687 15688
= 15689 1
+ 5 15685
+ 17 15688
= 15692 25
+ 8495 1
* 17 15694
+ 8524 70
= 15695 15696
spec 9686 8503 9687
spec 15697 234 15698
refl 15691
law 15700
subst 15693 15685 15535 15699 15701
+ 1 15688
= 15689 15703
spec 53 5 2141
refl 15686
law 15706
subst 15704 5488 5 15705 15707
subst 15690 15691 15536 15702 15708
* 17 456
+ 15687 70
= 15710 15711
spec 9686 51 9687
spec 15712 15640 15713
subst 15684 15686 15536 15709 15714
refl 15681
law 15716
subst 15683 15675 15536 15715 15717
+ 1 15678
= 15679 15719
= 15677 1
* 1 15640
+ 52 15722
* 5 15644
+ 5488 15724
= 15725 1
+ 1 15722
+ 5 15724
= 15728 8
* 5 15694
+ 9738 59
= 15730 15731
spec 74 1 2141
spec 73 8503 15733
spec 15732 234 15734
refl 15727
law 15736
subst 15729 15722 15648 15735 15737
+ 1 15724
= 15725 15739
refl 15723
law 15741
subst 15740 52 1 5491 15742
subst 15726 15727 15649 15738 15743
* 5 456
+ 5488 59
= 15745 15746
spec 73 51 15733
spec 15747 15640 15748
subst 15721 15723 15649 15744 15749
refl 15676
law 15751
subst 15720 15674 15649 15750 15752
subst 15680 15681 15650 15718 15753
* 15643 1
+ 59 70
= 15755 15756
spec 80 1 2141
spec 79 5 15758
spec 15757 15641 15759
subst 15647 15676 15650 15754 15760
subst 15647 15650 15539 15673 15761
* 13 13774
* 15643 13809
= 15764 15755
= 13809 1
+ 15640 51
+ 15644 51
= 15768 1
+ 8503 7629
+ 8495 456
+ 51 15694
= 15771 15772
+ 8526 8
+ 8526 1
+ 5 15775
= 15774 15776
all 15777
spec 34 8503 2141
spec 15778 51 15779
spec 15773 234 15780
+ 8503 7658
+ 8495 7524
= 15783 15694
refl 15782
law 15785
subst 15784 7658 7629 7661 15786
+ 15644 1
+ 8495 1104
= 15788 15789
+ 8526 5
+ 15791 1
= 15792 15774
all 15793
spec 23 8503 2141
spec 15794 234 15795
spec 15790 51 15796
subst 15769 15782 15770 15787 15797
subst 15769 15770 15641 15781 15798
s 15640
= 1 15768
+ 15640 0
s 15802
+ 15644 0
s 15804
= 15805 193
add0 15640
law 15807
refl 15803
law 15809
subst 15806 15802 15640 15808 15810
addS 15640 0
law 15812
subst 15769 15803 15800 15811 15813
refl 15767
law 15815
subst 15801 15767 15800 15814 15816
= 13809 193
= 13808 1
+ 51 127
* 15820 234
* 7629 375
= 15822 1
+ 234 8503
spec 7659 8503 7660
+ 15188 8503
* 51 375
+ 15827 8495
+ 1 8495
= 15828 15829
spec 56 234 2141
refl 15826
law 15832
subst 15830 15188 234 15831 15833
= 9693 9695
spec 7920 127 7921
spec 15835 234 15836
subst 15823 15826 15824 15834 15837
subst 15823 15824 15640 15825 15838
= 13808 5619
= 296 1
+ 127 51
spec 10147 51 10148
= 1 7658
= 7658 1
s 5315
= 7665 193
add0 127
law 15848
refl 15846
law 15850
subst 15847 5315 127 15849 15851
addS 127 0
law 15853
subst 15845 15846 335 15852 15854
refl 15842
law 15856
subst 15844 15842 335 15855 15857
subst 15841 15842 15820 15843 15858
refl 13773
law 15860
subst 15840 335 15820 15859 15861
subst 15819 15821 15640 15839 15862
refl 13774
law 15864
subst 15818 13773 15640 15863 15865
subst 15766 15800 15767 15817 15866
subst 15766 15767 15641 15799 15867
refl 15763
law 15869
subst 15765 13774 15641 15868 15870
= 15508 13814
spec 15044 1 15045
refl 15504
law 15874
subst 15872 8 13 15873 15875
subst 15639 15763 15642 15871 15876
subst 15639 15642 15539 15762 15877
refl 15505
law 15879
subst 15638 15504 15539 15878 15880
subst 15534 15540 15532 15637 15881
subst 15533 15505 15532 15882 15880
+ 15529 15649
+ 5628 127
+ 8524 15885
+ 17 15886
+ 15887 15652
= 15888 1
+ 9031 15528
+ 15526 15890
+ 1 15891
+ 5 15892
+ 6358 15886
+ 9738 15894
+ 5 15895
+ 17 15896
= 15897 1
+ 5 15891
+ 1 15899
+ 17 15895
+ 5 15901
= 15902 8
= 15901 1
+ 5 15890
+ 15526 15905
+ 17 15894
+ 9738 15907
= 15908 15558
+ 17 15565
+ 6358 25
= 15910 15911
+ 5 113
= 15591 15913
all 15914
spec 34 5 2141
spec 15915 9031 15916
spec 15912 15528 15917
refl 15906
law 15919
subst 15909 15905 15530 15918 15920
+ 17 15558
+ 9738 25
= 15922 15923
spec 15915 15526 15916
spec 15924 15890 15925
subst 15904 15906 15531 15921 15926
refl 15900
law 15928
subst 15903 15899 15531 15927 15929
spec 15915 1 15916
spec 32 15891 15931
subst 15898 15900 15532 15930 15932
+ 15528 15649
+ 5 15934
+ 15886 15652
+ 17 15936
= 15937 25
= 15936 1
+ 9031 15527
+ 15526 15940
+ 1 15941
+ 8504 15942
+ 6358 15885
+ 9738 15944
+ 5 15945
+ 8524 15946
= 15947 1
+ 8504 15941
+ 1 15949
+ 8524 15945
+ 5 15951
= 15952 8
= 15951 1
+ 8504 15940
+ 15526 15955
+ 8524 15944
+ 9738 15957
= 15958 15558
+ 8524 15565
+ 8524 1
+ 6358 15961
= 15960 15962
+ 8661 1
+ 5 15964
= 15579 15965
all 15966
spec 34 8504 2141
spec 15967 9031 15968
spec 15963 15527 15969
refl 15956
law 15971
subst 15959 15955 15890 15970 15972
+ 8524 15558
+ 9738 15961
= 15974 15975
spec 15967 15526 15968
spec 15976 15940 15977
subst 15954 15956 15891 15973 15978
refl 15950
law 15980
subst 15953 15949 15891 15979 15981
+ 8524 8
+ 5 15961
= 15983 15984
spec 15967 1 15968
spec 15985 15941 15986
subst 15948 15950 15892 15982 15987
+ 15527 15649
+ 8504 15989
+ 15885 15652
+ 8524 15991
= 15992 15961
= 15991 1
+ 9031 112
+ 15526 15995
+ 1 15996
+ 5626 15997
+ 6358 127
+ 9738 15999
+ 5 16000
+ 5628 16001
= 16002 1
+ 5626 15996
+ 1 16004
+ 5628 16000
+ 5 16006
= 16007 8
= 16006 1
+ 5626 15995
+ 15526 16010
+ 5628 15999
+ 9738 16012
= 16013 15558
+ 5628 15565
+ 6358 15574
= 16015 16016
+ 7949 8
+ 5 7965
= 16018 16019
all 16020
spec 34 5626 2141
spec 16021 9031 16022
spec 16017 112 16023
refl 16011
law 16025
subst 16014 16010 15940 16024 16026
+ 5628 15558
+ 9738 15574
= 16028 16029
spec 16021 15526 16022
spec 16030 15995 16031
subst 16009 16011 15941 16027 16032
refl 16005
law 16034
subst 16008 16004 15941 16033 16035
+ 5628 8
+ 5 15574
= 16037 16038
spec 16021 1 16022
spec 16039 15996 16040
subst 16003 16005 15942 16036 16041
+ 112 15649
+ 5626 16043
+ 127 15652
+ 5628 16045
= 16046 15574
= 16045 1
+ 112 15648
+ 1 16049
+ 127 15651
+ 5 16051
= 16052 8
= 16051 1
+ 112 9031
+ 15526 16055
+ 127 6358
+ 9738 16057
= 16058 15558
= 128 10641
spec 15 112 2141
spec 16060 9031 16061
refl 16056
law 16063
subst 16059 16055 15995 16062 16064
+ 127 15558
+ 9738 128
= 16066 16067
+ 234 8
+ 5 3424
= 16069 16070
all 16071
spec 34 112 2141
spec 16072 15526 16073
spec 16068 9031 16074
subst 16054 16056 15996 16065 16075
refl 16050
law 16077
subst 16053 16049 15996 16076 16078
+ 5 128
= 7993 16080
spec 16072 1 16073
spec 16081 15648 16082
subst 16048 16050 15997 16079 16083
refl 16044
law 16085
subst 16047 16043 15997 16084 16086
+ 15885 1
+ 5628 128
= 16088 16089
+ 7949 5
+ 16091 1
= 16092 16018
all 16093
spec 23 5626 2141
spec 16094 112 16095
spec 16090 15649 16096
subst 15994 16044 15998 16087 16097
subst 15994 15998 15942 16042 16098
refl 15990
law 16100
subst 15993 15989 15942 16099 16101
+ 15886 1
+ 8524 16088
= 16103 16104
spec 15581 15527 15582
spec 16105 15649 16106
subst 15939 15990 15943 16102 16107
subst 15939 15943 15892 15988 16108
refl 15935
law 16110
subst 15938 15934 15892 16109 16111
+ 15887 1
+ 17 16103
= 16113 16114
spec 15593 15528 15594
spec 16115 15649 16116
subst 15889 15935 15893 16112 16117
subst 15889 15893 15532 15933 16118
+ 15529 14358
+ 15887 15518
= 16121 16113
= 15518 1
* 15641 1
* 15645 5
= 16125 1
* 15640 1
+ 55 16127
* 15644 5
+ 238 16129
= 16130 1
+ 1 16127
+ 5 16129
= 16133 8
= 16129 1
* 8503 1
+ 16136 2311
* 8495 5
+ 16138 6366
= 16139 1
+ 15526 2311
+ 9738 6366
= 16142 15558
refl 16141
law 16144
subst 16143 2311 9031 9043 16145
= 16139 9702
= 16138 1
* 127 9031
* 234 6358
= 16150 1
* 9079 234
* 5626 1
* 5 2311
= 16153 16154
spec 85 127 9036
spec 16155 234 16156
* 9002 234
* 5639 375
= 16159 5619
= 2311 9031
spec 66 127 2141
spec 16161 1 16162
refl 16158
law 16164
subst 16160 9002 9079 16163 16165
= 1 16159
spec 9417 1 9418
spec 8987 234 16168
subst 16167 16158 16149 16169 16165
subst 16151 16158 16152 16166 16170
subst 16151 16152 15526 16157 16171
* 127 2311
* 234 6366
= 16174 2311
refl 16173
law 16176
subst 16175 2311 9031 9043 16177
spec 9912 1 9913
subst 16148 16173 16149 16178 16179
subst 16148 16149 15526 16172 16180
refl 16137
law 16182
subst 16147 16136 15526 16181 16183
subst 16140 16141 15648 16146 16184
* 15644 1
+ 9910 5592
= 16186 16187
* 15791 1
+ 9936 59
= 16189 16190
all 16191
spec 80 8503 2141
spec 16192 234 16193
spec 16188 1 16194
subst 16135 16137 15648 16185 16195
refl 16132
law 16197
subst 16134 16127 15648 16196 16198
+ 1 16129
= 16130 16200
refl 16128
law 16202
subst 16201 55 1 9704 16203
subst 16131 16132 15649 16199 16204
* 15645 1
+ 55 16186
= 16206 16207
spec 7920 15640 7921
spec 16208 1 16209
subst 16126 16128 15649 16205 16210
= 15518 64
subst 16212 13774 15641 15868 15521
subst 16123 16124 15649 16211 16213
refl 16120
law 16215
subst 16122 14358 15649 16214 16216
+ 1 15518
= 15524 16218
= 15515 1
= 15515 10641
= 15514 1
= 15514 70
refl 15511
law 16224
subst 16223 13774 15641 15868 16225
subst 16222 15675 15536 15715 16226
refl 15512
law 16228
subst 16221 15511 15536 16227 16229
subst 16220 15561 15529 15597 16230
+ 15512 14358
refl 16232
law 16233
subst 16219 15512 15529 16231 16234
subst 15525 16120 15884 16217 16235
subst 15525 15884 15532 16119 16236
subst 15525 15532 15505 15883 16237
subst 15517 14358 17 15523 16238
subst 15510 15512 375 15513 16239
mp 15506 15507 16240
intro 16241
mp 15503 2141 16242
intro 16243
gen 16244
mp 15498 2141 16245
intro 16246
dne 16247
mp 15495 2141 16248
intro 16249
gen 16250
mp 688 15490 16251
intro 16252
dne 16253
mp 702 15484 16254
intro 16255
intro 16256
intro 16257
gen 16258
gen 16259
gen 16260
gen 16261
gen 16262
mp 712 15477 16263
intro 16264
+ 10341 17
* 883 16266
+ 112 16267
= 16268 1
* 1 5611
* 112 112
* 17 16271
* 1 16272
+ 17 5611
+ 5 16274
+ 16273 16275
+ 16270 16276
+ 8491 16277
+ 64 16278
* 5 16266
+ 16280 112
* 16281 335
+ 16282 17
= 1 16283
= 16283 1
+ 16273 16274
+ 16270 16286
+ 8491 16287
+ 64 16288
+ 16289 5
* 112 127
* 5 16291
* 127 127
* 112 16293
* 5 16294
+ 112 16291
+ 16295 16296
+ 16292 16297
+ 8537 16298
+ 5609 16299
+ 16300 17
= 16301 1
+ 16288 5
+ 64 16303
+ 16299 17
+ 5609 16305
= 16306 9254
= 16305 1
+ 16287 5
+ 8491 16309
+ 16298 17
+ 8537 16311
= 16312 8566
= 16311 1
+ 16286 5
+ 16270 16315
+ 16297 17
+ 16292 16317
+ 16292 1
= 16318 16319
= 16317 1
+ 16274 5
+ 16273 16322
+ 16296 17
+ 16295 16324
+ 16295 1
= 16325 16326
= 16324 1
+ 5 5611
+ 17 16329
+ 112 25
+ 17 113
= 16331 16332
all 16081
spec 34 17 2141
spec 16334 5 16335
spec 16333 5611 16336
+ 17 9232
+ 16291 17
+ 112 16339
= 16340 113
+ 16291 1
+ 1 16291
= 16342 16343
spec 15 5611 2141
spec 16344 5 16345
refl 16338
law 16347
subst 16341 9232 16329 16346 16348
+ 16296 1
+ 112 16342
= 16350 16351
spec 7995 5611 7996
spec 16352 5 16353
subst 16328 16338 16330 16349 16354
subst 16328 16330 16275 16337 16355
refl 16323
law 16357
subst 16327 16322 16275 16356 16358
+ 16297 1
+ 16295 16350
= 16360 16361
* 234 234
* 127 16363
* 17 16364
+ 16365 5
+ 16366 1
+ 16365 8
= 16367 16368
all 16369
spec 23 16273 2141
spec 16370 16274 16371
spec 16362 5 16372
subst 16321 16323 16276 16359 16373
refl 16316
law 16375
subst 16320 16315 16276 16374 16376
+ 16298 1
+ 16292 16360
= 16378 16379
* 17 8503
+ 16381 5
+ 16382 1
+ 16381 8
= 16383 16384
all 16385
spec 23 16270 2141
spec 16386 16286 16387
spec 16380 5 16388
subst 16314 16316 16277 16377 16389
refl 16310
law 16391
subst 16313 16309 16277 16390 16392
+ 16299 1
+ 8537 16378
= 16394 16395
spec 8942 16287 8943
spec 16396 5 16397
subst 16308 16310 16278 16393 16398
refl 16304
law 16400
subst 16307 16303 16278 16399 16401
+ 16300 1
+ 5609 16394
= 16403 16404
spec 10167 16288 10168
spec 16405 5 16406
subst 16302 16304 16279 16402 16407
= 16283 42
= 16282 1
+ 16270 17
+ 64 16411
+ 51 112
* 16412 16413
+ 16292 112
+ 5609 16415
* 16416 15820
= 16417 1
+ 64 8491
+ 16419 16287
+ 5609 8537
+ 16421 1
+ 5609 8566
= 16422 16423
spec 10167 8491 10168
spec 16424 16287 16425
* 64 16413
* 16411 16413
+ 16427 16428
* 5609 15820
* 16415 15820
+ 16430 16431
= 16432 1
+ 16419 16428
+ 16421 16431
= 16435 16422
= 16431 1
+ 16270 16273
+ 16438 16274
+ 16292 16295
+ 16440 1
+ 16292 16326
= 16441 16442
spec 16386 16273 16387
spec 16443 16274 16444
* 16270 16413
* 17 16413
+ 16446 16447
* 16292 15820
* 112 15820
+ 16449 16450
= 16451 1
+ 16438 16447
+ 16440 16450
= 16454 16441
= 16450 1
+ 15687 5611
* 112 51
+ 16458 16291
= 16459 16343
spec 53 17 2141
refl 16457
law 16462
subst 16460 15687 17 16461 16463
* 112 456
+ 16458 478
= 16465 16466
* 127 8
* 127 5
+ 16469 9002
= 16468 16470
all 16471
spec 74 17 2141
spec 16472 51 16473
spec 16467 112 16474
subst 16456 16457 16274 16464 16475
refl 16453
law 16477
subst 16455 16447 16274 16476 16478
+ 1 16450
= 16451 16480
= 16449 1
* 16270 51
* 16270 112
+ 16483 16484
* 16292 51
* 16292 127
+ 16486 16487
= 16488 1
+ 16270 16484
+ 16292 16487
= 16491 16319
= 16487 1
* 5611 112
* 1 16494
* 16291 127
* 5 16496
= 16497 59
* 16291 1
* 112 9002
= 16499 16500
* 16469 1
* 127 59
= 16502 16503
all 16504
spec 86 17 2141
spec 16505 112 16506
spec 16501 112 16507
refl 16495
law 16509
subst 16498 16494 16272 16508 16510
* 16292 1
* 5 16499
= 16512 16513
spec 85 5611 9036
spec 16514 112 16515
subst 16493 16495 16273 16511 16516
refl 16490
law 16518
subst 16492 16484 16273 16517 16519
+ 1 16487
= 16488 16521
spec 53 16270 2141
refl 16485
law 16524
subst 16522 16483 16270 16523 16525
subst 16489 16490 16438 16520 16526
* 16292 456
+ 16486 16512
= 16528 16529
* 16381 8
* 16381 5
* 16381 1
+ 16532 16533
= 16531 16534
all 16535
spec 74 16270 2141
spec 16536 51 16537
spec 16530 112 16538
subst 16482 16485 16438 16527 16539
refl 16448
law 16541
subst 16481 16446 16438 16540 16542
subst 16452 16453 16439 16479 16543
* 16415 1
+ 16512 478
= 16545 16546
* 16382 1
+ 16533 59
= 16548 16549
all 16550
spec 80 16270 2141
spec 16551 17 16552
spec 16547 16413 16553
subst 16437 16448 16439 16544 16554
subst 16437 16439 16287 16445 16555
refl 16434
law 16557
subst 16436 16428 16287 16556 16558
+ 1 16431
= 16432 16560
= 16430 1
* 64 51
+ 16563 9179
* 5609 51
+ 16565 9182
= 16566 1
+ 64 9179
+ 5609 9182
= 16569 9254
refl 16568
law 16571
subst 16570 9179 8491 9224 16572
+ 1 9182
= 16566 16574
spec 53 64 2141
refl 16564
law 16577
subst 16575 16563 64 16576 16578
subst 16567 16568 16419 16573 16579
* 5609 456
+ 16565 9220
= 16581 16582
spec 10127 51 10128
spec 16583 112 16584
subst 16562 16564 16419 16580 16585
refl 16429
law 16587
subst 16561 16427 16419 16586 16588
subst 16433 16434 16420 16559 16589
* 16416 1
+ 9220 16545
= 16591 16592
spec 9236 16411 9237
spec 16593 16413 16594
subst 16418 16429 16420 16590 16595
subst 16418 16420 16289 16426 16596
* 16412 373
* 16416 335
= 16599 16591
= 335 1
+ 112 51
spec 16060 51 16061
= 1 15842
= 15842 1
s 5258
= 15846 193
add0 112
law 16608
refl 16606
law 16610
subst 16607 5258 112 16609 16611
addS 112 0
law 16613
subst 16605 16606 373 16612 16614
refl 16602
law 16616
subst 16604 16602 373 16615 16617
subst 16601 16602 16413 16603 16618
refl 16598
law 16620
subst 16600 373 16413 16619 16621
* 1 335
= 16282 16623
= 16281 1
+ 64 16270
+ 16626 17
+ 5609 16292
+ 16628 1
+ 5609 16319
= 16629 16630
spec 10167 16270 10168
spec 16631 17 16632
= 16281 13483
= 16280 1
* 1 16329
* 5 25
+ 5609 59
= 16637 16638
spec 73 5 15733
spec 16639 5611 16640
= 16280 59
= 16266 1
= 16266 42
= 9002 9079
spec 66 112 2141
spec 16645 17 16646
refl 668
law 16648
subst 16644 572 5611 16647 16649
subst 16643 9232 16329 16346 16650
refl 671
law 16652
subst 16642 668 16329 16651 16653
subst 16635 16636 16626 16641 16654
refl 672
law 16656
subst 16634 671 16626 16655 16657
subst 16625 16627 16412 16633 16658
refl 673
law 16660
subst 16624 672 16412 16659 16661
subst 16410 16598 16414 16622 16662
subst 16410 16414 16289 16597 16663
refl 674
law 16665
subst 16409 673 16289 16664 16666
subst 16285 16290 16279 16408 16667
subst 16284 674 16279 16668 16666
+ 16273 16329
+ 16270 16670
+ 8491 16671
+ 64 16672
+ 17 16673
+ 17 16291
+ 16295 16675
+ 16292 16676
+ 8537 16677
+ 5609 16678
+ 112 16679
= 16680 1
+ 17 16672
+ 64 16682
+ 112 16678
+ 5609 16684
= 16685 9254
= 16684 1
+ 17 16671
+ 8491 16688
+ 112 16677
+ 8537 16690
= 16691 8566
= 16690 1
+ 17 16670
+ 16270 16694
+ 112 16676
+ 16292 16696
= 16697 16319
= 16696 1
+ 16273 16330
+ 112 16675
+ 16295 16701
= 16702 16326
refl 16700
law 16704
subst 16703 16330 16275 16337 16705
+ 112 16326
+ 16295 113
= 16707 16708
spec 16334 16273 16335
spec 16709 16329 16710
subst 16699 16700 16276 16706 16711
refl 16695
law 16713
subst 16698 16694 16276 16712 16714
+ 112 16319
+ 16292 113
= 16716 16717
spec 16334 16270 16335
spec 16718 16670 16719
subst 16693 16695 16277 16715 16720
refl 16689
law 16722
subst 16692 16688 16277 16721 16723
+ 112 8566
+ 8537 113
= 16725 16726
spec 16334 8491 16335
spec 16727 16671 16728
subst 16687 16689 16278 16724 16729
refl 16683
law 16731
subst 16686 16682 16278 16730 16732
+ 112 9254
+ 5609 113
= 16734 16735
spec 16334 64 16335
spec 16736 16672 16737
subst 16681 16683 16279 16733 16738
= 16268 113
= 16267 1
+ 1 5643
+ 51 16742
* 16743 16329
+ 5 8501
+ 51 16745
* 16746 16675
= 16747 1
+ 8491 16438
+ 64 16749
+ 16329 16750
+ 8537 16440
+ 5609 16752
+ 16675 16753
= 16754 1
+ 16273 5611
+ 16270 16756
+ 8491 16757
+ 64 16758
+ 5 16759
+ 16295 16291
+ 16292 16761
+ 8537 16762
+ 5609 16763
+ 17 16764
= 16765 1
+ 5 16758
+ 64 16767
+ 17 16763
+ 5609 16769
= 16770 9254
= 16769 1
+ 5 16757
+ 8491 16773
+ 17 16762
+ 8537 16775
= 16776 8566
= 16775 1
+ 5 16756
+ 16270 16779
+ 17 16761
+ 16292 16781
= 16782 16319
+ 17 16326
+ 16295 25
= 16784 16785
spec 15915 16273 15916
spec 16786 5611 16787
refl 16780
law 16789
subst 16783 16779 16670 16788 16790
+ 17 16319
+ 16292 25
= 16792 16793
spec 15915 16270 15916
spec 16794 16756 16795
subst 16778 16780 16671 16791 16796
refl 16774
law 16798
subst 16777 16773 16671 16797 16799
+ 17 8566
+ 8537 25
= 16801 16802
spec 15915 8491 15916
spec 16803 16757 16804
subst 16772 16774 16672 16800 16805
refl 16768
law 16807
subst 16771 16767 16672 16806 16808
+ 17 9254
+ 5609 25
= 16810 16811
spec 15915 64 15916
spec 16812 16758 16813
subst 16766 16768 16673 16809 16814
+ 5611 16750
+ 5 16816
+ 16291 16753
+ 17 16818
= 16819 25
= 16818 1
+ 5611 16749
+ 64 16822
+ 16291 16752
+ 5609 16824
= 16825 9254
= 16824 1
+ 5611 16438
+ 8491 16828
+ 16291 16440
+ 8537 16830
= 16831 8566
= 16830 1
+ 5611 16273
+ 16270 16834
+ 16291 16295
+ 16292 16836
= 16837 16319
spec 16344 16273 16345
refl 16835
law 16840
subst 16838 16834 16756 16839 16841
+ 16291 16319
+ 16292 16342
= 16843 16844
+ 8503 8
+ 8503 1
+ 5 16847
= 16846 16848
all 16849
spec 34 5611 2141
spec 16850 16270 16851
spec 16845 16273 16852
subst 16833 16835 16757 16842 16853
refl 16829
law 16855
subst 16832 16828 16757 16854 16856
+ 16291 8566
+ 8537 16342
= 16858 16859
spec 16850 8491 16851
spec 16860 16438 16861
subst 16827 16829 16758 16857 16862
refl 16823
law 16864
subst 16826 16822 16758 16863 16865
+ 16291 9254
+ 5609 16342
= 16867 16868
spec 16850 64 16851
spec 16869 16749 16870
subst 16821 16823 16759 16866 16871
refl 16817
law 16873
subst 16820 16816 16759 16872 16874
+ 16675 1
+ 17 16342
= 16876 16877
spec 15593 5611 15594
spec 16878 16750 16879
subst 16755 16817 16760 16875 16880
subst 16755 16760 16673 16815 16881
* 51 16329
* 16742 16329
+ 16883 16884
* 51 16675
* 16745 16675
+ 16886 16887
= 16888 1
+ 16329 16884
+ 16675 16887
= 16891 16876
= 16887 1
+ 8491 16273
+ 16626 16894
+ 8537 16295
+ 16628 16896
= 16897 1
+ 16270 16894
+ 64 16899
+ 16292 16896
+ 5609 16901
= 16902 9254
+ 16292 8566
+ 8537 16319
= 16904 16905
+ 16381 1
+ 5 16907
= 16384 16908
all 16909
spec 34 16270 2141
spec 16910 8491 16911
spec 16906 16273 16912
refl 16900
law 16914
subst 16903 16899 16749 16913 16915
spec 16631 16894 16632
subst 16898 16900 16750 16916 16917
* 5643 16329
+ 16636 16919
* 5 16675
* 8501 16675
+ 16921 16922
= 16923 1
+ 16626 16919
+ 16628 16922
= 16926 16629
= 16922 1
* 5643 5
* 5643 5611
+ 16929 16930
* 8501 17
* 8501 16291
+ 16932 16933
= 16934 1
+ 8491 16930
+ 8537 16933
= 16937 8566
= 16933 1
* 112 5611
* 1 16940
* 127 16291
* 5 16942
= 16943 59
= 16942 1
* 572 112
* 10341 127
= 16947 9079
refl 16946
law 16949
subst 16948 572 5611 16647 16950
= 1 16947
* 10341 1
* 127 478
= 16953 16954
spec 8988 17 8989
spec 16955 112 16956
subst 16952 16946 16940 16957 16950
subst 16945 16946 16494 16951 16958
subst 16945 16494 16272 16508 16959
refl 16941
law 16961
subst 16944 16940 16272 16960 16962
* 8501 1
* 5 9002
= 16964 16965
spec 85 112 9036
spec 16966 5611 16967
subst 16939 16941 16273 16963 16968
refl 16936
law 16970
subst 16938 16930 16273 16969 16971
+ 1 16933
= 16934 16973
= 16932 1
* 1 148
* 5 146
= 16977 59
spec 16645 5 16646
refl 16976
law 16980
subst 16978 148 8490 16979 16981
spec 16966 5 16967
subst 16975 16976 8491 16982 16983
refl 16931
law 16985
subst 16974 16929 8491 16984 16986
subst 16935 16936 16894 16972 16987
* 8501 25
+ 16932 16964
= 16989 16990
* 5604 8
* 5604 5
* 5604 1
+ 16993 16994
= 16992 16995
all 16996
spec 74 5643 2141
spec 16997 5 16998
spec 16991 5611 16999
subst 16928 16931 16894 16988 17000
refl 16925
law 17002
subst 16927 16919 16894 17001 17003
+ 1 16922
= 16923 17005
refl 16920
law 17007
subst 17006 16636 16626 16641 17008
subst 16924 16925 16895 17004 17009
* 16745 1
+ 59 16964
= 17011 17012
spec 79 5643 15758
spec 17013 16329 17014
subst 16893 16920 16895 17010 17015
subst 16893 16895 16750 16918 17016
refl 16890
law 17018
subst 16892 16884 16750 17017 17019
+ 1 16887
= 16888 17021
= 16886 1
* 51 5611
+ 238 17024
* 51 16291
+ 7856 17026
= 17027 1
+ 5 17024
+ 17 17026
= 17030 25
spec 56 5611 2141
refl 17029
law 17033
subst 17031 17024 5611 17032 17034
+ 1 17026
= 17027 17036
refl 17025
law 17038
subst 17037 238 5 9323 17039
subst 17028 17029 16329 17035 17040
* 51 25
+ 7856 55
= 17042 17043
spec 9156 5 9157
spec 17044 5611 17045
subst 17023 17025 16329 17041 17046
refl 16885
law 17048
subst 17022 16883 16329 17047 17049
subst 16889 16890 16751 17020 17050
* 16746 1
+ 55 17011
= 17052 17053
spec 7920 16742 7921
spec 17054 16329 17055
subst 16748 16885 16751 17051 17056
subst 16748 16751 16673 16882 17057
* 16743 668
* 16746 16266
= 17060 17052
refl 17059
law 17062
subst 17061 668 16329 16651 17063
* 1 16266
= 16267 17065
= 883 1
+ 16742 51
+ 16745 51
= 17069 1
+ 51 5643
+ 1 17071
+ 5 456
= 17073 7556
spec 34 1 2141
spec 33 51 17075
spec 17074 5643 17076
+ 5643 51
+ 1 17078
+ 8501 51
+ 5 17080
= 17081 8
+ 8501 1
+ 1 8501
= 17083 17084
spec 15 5643 2141
spec 17085 51 17086
refl 17079
law 17088
subst 17082 17078 17071 17087 17089
+ 16745 1
+ 5 17083
= 17091 17092
spec 22 5643 15634
spec 17093 51 17094
subst 17070 17079 17072 17090 17095
subst 17070 17072 16743 17077 17096
s 16742
= 1 17069
+ 16742 0
s 17100
+ 16745 0
s 17102
= 17103 193
add0 16742
law 17105
refl 17101
law 17107
subst 17104 17100 16742 17106 17108
addS 16742 0
law 17110
subst 17070 17101 17098 17109 17111
refl 17068
law 17113
subst 17099 17068 17098 17112 17114
= 883 193
= 786 1
* 16413 1
* 15820 5
= 17119 1
+ 55 478
+ 238 16469
= 17122 1
+ 1 478
+ 5 16469
= 17125 8
spec 16645 1 16646
refl 17124
law 17128
subst 17126 478 5643 17127 17129
+ 1 16469
= 17122 17131
refl 17121
law 17133
subst 17132 55 1 9704 17134
subst 17123 17124 16742 17130 17135
* 15820 1
+ 55 9002
= 17137 17138
spec 7920 112 7921
spec 17139 1 17140
subst 17120 17121 16742 17136 17141
= 786 64
refl 527
law 17144
subst 17143 373 16413 16619 17145
subst 17117 17118 16742 17142 17146
refl 667
law 17148
subst 17116 527 16742 17147 17149
subst 17067 17098 17068 17115 17150
subst 17067 17068 16743 17097 17151
refl 669
law 17153
subst 17066 667 16743 17152 17154
subst 16741 17059 16744 17064 17155
subst 16741 16744 16673 17058 17156
refl 670
law 17158
subst 16740 669 16673 17157 17159
subst 16269 16674 16279 16739 17160
subst 16269 16279 674 16669 17161
gen 17162
gen 17163
gen 17164
gen 17165
mp 679 16265 17166
intro 17167
imp 646 15071
all 17169
imp 17170 89
all 17171
imp 17172 89
imp 204 17173
all 17174
spec 17174 1 2141
spec 92 1 2141
mp 92 17176 17177
intro 17178
imp 526 15071
all 17180
imp 17181 89
all 17182
imp 17183 89
imp 602 17184
imp 17174 17185
all 17186
imp 1230 657
all 17188
imp 17189 89
all 17190
imp 17191 89
imp 97 17192
ind 17174
* 6 112
s 17195
* 17196 1
* 259 0
s 17198
= 17197 17199
imp 17200 89
all 17201
imp 17202 89
imp 1230 17203
all 17204
spec 17190 0 2141
spec 181 1 2141
imp 97 186
imp 440 17208
imp 108 11203
imp 1731 17210
all 17211
spec 125 193 2141
spec 17212 0 17213
spec 17209 1 17214
mp 1230 17215 2141
mp 97 17216 3157
mp 180 17207 17217
intro 17218
dne 17219
intro 17220
gen 17221
mp 17205 17206 17222
intro 17223
intro 17224
mp 17193 17194 17225
spec 14317 5 14318
mp 102 17227 14320
mp 602 17228 2141
mp 204 2141 17229
* 13809 17
s 17231
= 15081 17232
imp 17233 89
all 17234
imp 17235 89
imp 5042 17236
all 17237
imp 17238 89
all 17239
imp 17240 89
* 607 5
= 17242 15272
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
* 736 5
= 17249 15283
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 4999 17256
imp 4831 17257
imp 13807 17258
imp 13800 17259
imp 13368 13857
imp 469 17261
all 17262
* 902 5
s 15308
= 17264 17265
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 602 17272
imp 3285 17273
imp 17263 17274
imp 13853 17275
all 17276
= 456 337
imp 17278 89
all 17279
imp 17280 89
= 59 298
imp 17282 89
all 17283
imp 17284 89
imp 587 17285
imp 469 17286
all 17287
* 934 5
* 13092 1
s 17290
= 17289 17291
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 602 17298
imp 598 17299
imp 17288 17300
imp 17281 17301
all 17302
all 17303
spec 623 112 2141
spec 17304 17 17305
spec 17277 17 17306
spec 17260 5 17307
mp 583 17308 2141
mp 594 17309 2141
spec 92 17 2141
mp 4775 17310 17311
mp 955 17312 2141
= 7 296
imp 17314 89
all 17315
imp 17316 89
* 15413 17
s 17318
= 15445 17319
imp 17320 89
all 17321
imp 17322 89
imp 17317 17323
all 17324
imp 17325 89
all 17326
imp 17327 89
= 7 376
imp 17329 89
all 17330
imp 17331 89
* 14070 1
* 14101 17
s 17334
= 17333 17335
imp 17336 89
all 17337
imp 17338 89
imp 17332 17339
all 17340
imp 17341 89
all 17342
imp 17343 89
* 127 17319
+ 17345 17
* 15413 17346
s 17347
= 15445 17348
imp 17349 89
all 17350
imp 17351 89
imp 17317 17352
all 17353
* 17 15272
+ 17355 1
spec 17342 17356 2141
* 934 1
= 17358 5
imp 17359 89
all 17360
imp 17361 89
s 15518
* 15130 17363
* 112 17363
+ 17365 5
* 13809 17366
s 17367
= 1 17348
* 15413 1
s 17370
* 127 17371
+ 17372 1
* 15413 17373
s 17374
* 15415 17371
= 17375 17376
* 14101 1
s 17378
* 5 17379
+ 17380 1
* 14101 17381
s 17382
* 14101 5
s 17384
* 17385 17379
= 17383 17386
all 17387
spec 634 13809 2141
spec 17388 112 17389
spec 17377 5 17390
refl 17368
law 17392
subst 17369 17368 17364 17391 17393
imp 3561 89
* 15415 17319
= 15445 17396
imp 17397 89
all 17398
imp 17399 89
* 14101 234
s 17401
= 17358 17402
imp 17403 89
all 17404
imp 17405 89
* 17402 5
= 17358 17407
imp 17408 89
all 17409
imp 17410 89
imp 17406 17411
= 15365 17
imp 17413 89
all 17414
imp 17415 89
= 15365 69
imp 17417 89
all 17418
imp 17419 89
imp 17416 17420
all 17421
* 193 375
s 17423
spec 489 17424 2141
spec 17422 15130 17425
spec 17412 17363 17426
= 7 234
imp 17428 89
all 17429
imp 17430 89
= 17333 17402
imp 17432 89
all 17433
imp 17434 89
imp 15442 17435
spec 17436 1 2141
spec 209 127 15018
spec 492 1 2141
spec 491 127 17439
mp 17317 17440 2141
mp 4169 17438 17441
mp 17395 17442 2141
mp 17431 17437 17443
mp 15449 17427 17444
mp 17400 2141 17445
intro 17446
* 14101 112
s 17448
* 17402 17449
= 17333 17450
imp 17451 89
all 17452
imp 17453 89
subst 3193 1 127 2141 3195
* 376 298
s 17456
* 17457 1
= 17458 5
imp 17459 89
all 17460
imp 17461 89
* 17363 15130
= 1 17396
* 15415 1
* 1 15415
= 17465 17466
spec 66 15130 2141
spec 17467 17363 17468
refl 17364
law 17470
subst 17464 17364 17463 17469 17471
* 13062 1
= 17473 17319
imp 17474 89
all 17475
imp 17476 89
= 17458 17449
imp 17478 89
all 17479
imp 17480 89
* 17449 5
= 17458 17482
imp 17483 89
all 17484
imp 17485 89
imp 17481 17486
* 338 327
s 17488
* 17489 1
= 17490 17
imp 17491 89
all 17492
imp 17493 89
= 17490 69
imp 17495 89
all 17496
imp 17497 89
imp 17494 17498
all 17499
spec 489 13033 2141
spec 17500 17363 17501
spec 17487 15130 17502
* 13033 17
= 17504 17363
spec 17475 17 2141
mp 17505 17506 2141
intro 17507
mp 17477 17503 17508
subst 17462 17463 17364 17472 17509
subst 17454 127 1 17455 17510
mp 17400 2141 17511
intro 17512
mp 17395 17447 17513
intro 17514
dne 17515
subst 17362 17364 17368 17394 17516
intro 17517
gen 17518
mp 17354 17357 17519
intro 17520
mp 17344 2141 17521
intro 17522
gen 17523
mp 17245 2141 17524
intro 17525
dne 17526
mp 17328 2141 17527
intro 17528
gen 17529
mp 17248 17313 17530
intro 17531
dne 17532
mp 17241 2141 17533
intro 17534
gen 17535
mp 17172 17230 17536
intro 17537
dne 17538
intro 17539
intro 17540
gen 17541
mp 17187 17226 17542
mp 17175 17179 17543
intro 17544
intro 17545
gen 17546
gen 17547
mp 666 17168 17548
intro 17549
s 148
* 17 17551
+ 17552 5
* 112 17553
s 17554
= 17555 1
* 17 17
* 5 17557
* 1 17558
+ 9265 5609
+ 17559 17560
+ 51 17561
s 572
* 17563 17551
= 1 17564
= 17564 1
+ 51 5609
+ 51 9265
* 17567 17568
+ 51 5611
+ 51 8490
* 17570 17571
= 17572 1
+ 17559 5609
+ 17568 17574
* 5 16272
+ 17576 5611
+ 17571 17577
= 17578 1
+ 9265 17574
+ 51 17580
+ 8490 17577
+ 51 17582
= 17583 456
+ 17576 1
+ 8490 17585
+ 8490 1
+ 17576 17587
= 17586 17588
+ 8536 8
+ 8536 1
+ 5 17591
= 17590 17592
all 17593
spec 34 9265 2141
spec 17594 17559 17595
spec 17589 5609 17596
refl 17581
law 17598
subst 17584 17580 17561 17597 17599
+ 17571 1
+ 51 17587
= 17601 17602
spec 7558 9265 7559
spec 17603 17574 17604
subst 17579 17581 17562 17600 17605
* 51 17568
* 5609 17568
+ 17607 17608
* 51 17571
* 5611 17571
+ 17610 17611
= 17612 1
+ 17568 17608
+ 17571 17611
= 17615 17601
= 17611 1
+ 5609 17559
+ 5611 1
+ 1 5611
= 17619 17620
spec 15 5609 2141
spec 17621 17559 17622
* 5609 9265
+ 16565 17624
* 5611 51
* 5611 8490
+ 17626 17627
= 17628 1
+ 5609 17624
+ 5611 17627
= 17631 17619
= 17627 1
* 1 17557
* 5 17634
* 5 16271
* 17 17636
= 17637 1
* 64 17557
spec 9222 17557 9223
* 59 17557
* 69 16271
* 1 16271
= 17642 17643
refl 17641
law 17645
subst 17644 59 64 9268 17646
= 1 17642
spec 84 17557 9273
subst 17648 17641 17635 17649 17646
subst 17638 17641 17639 17647 17650
subst 17638 17639 17559 17640 17651
* 17 9265
* 5 17653
* 112 8490
* 17 17655
= 17656 70
= 17655 1
* 9265 17
* 8490 1
* 5 478
= 17660 17661
spec 85 17 9036
spec 17662 17 17663
* 70 17
* 148 112
= 17666 5643
spec 5666 1 5667
refl 17665
law 17669
subst 17667 70 9265 17668 17670
= 1 17666
spec 16505 1 16506
spec 5634 17 17673
subst 17672 17665 17653 17674 17670
subst 17658 17665 17659 17671 17675
subst 17658 17659 17634 17664 17676
refl 17654
law 17678
subst 17657 17653 17634 17677 17679
spec 5677 9265 5678
subst 17633 17654 17635 17680 17681
subst 17633 17635 17559 17652 17682
refl 17630
law 17684
subst 17632 17624 17559 17683 17685
+ 1 17627
= 17628 17687
spec 53 5609 2141
refl 17625
law 17690
subst 17688 16565 5609 17689 17691
subst 17629 17630 17618 17686 17692
* 5611 456
+ 17626 5675
= 17694 17695
* 16291 8
* 16291 5
+ 17698 16499
= 17697 17699
all 17700
spec 74 5609 2141
spec 17701 51 17702
spec 17696 9265 17703
subst 17617 17625 17618 17693 17704
subst 17617 17618 17574 17623 17705
refl 17614
law 17707
subst 17616 17608 17574 17706 17708
+ 1 17611
= 17612 17710
= 17610 1
* 51 51
* 51 9265
+ 17713 17714
* 51 8490
+ 17713 17716
= 17717 1
+ 51 17714
+ 51 17716
= 17720 456
spec 56 9265 2141
refl 17719
law 17723
subst 17721 17714 9265 17722 17724
+ 1 17716
= 17717 17726
spec 56 51 2141
refl 17715
law 17729
subst 17727 17713 51 17728 17730
subst 17718 17719 17568 17725 17731
* 51 456
+ 17713 55
= 17733 17734
spec 9156 51 9157
spec 17735 9265 17736
subst 17712 17715 17568 17732 17737
refl 17609
law 17739
subst 17711 17607 17568 17738 17740
subst 17613 17614 17575 17709 17741
* 17570 1
+ 55 5675
= 17743 17744
spec 7920 5609 7921
spec 17745 17568 17746
subst 17573 17609 17575 17742 17747
subst 17573 17575 17562 17606 17748
* 17567 625
* 17570 17551
= 17751 17743
= 17551 1
+ 9265 51
+ 1 8490
= 17587 17755
spec 15 9265 2141
spec 17756 51 17757
s 9265
+ 8490 51
= 1 17760
= 17760 1
+ 9265 0
s 17763
+ 8490 0
s 17765
= 17766 193
add0 9265
law 17768
refl 17764
law 17770
subst 17767 17763 9265 17769 17771
addS 9265 0
law 17773
subst 17762 17764 17759 17772 17774
refl 17754
law 17776
subst 17761 17754 17759 17775 17777
= 17551 193
refl 625
law 17780
subst 17779 70 9265 17668 17781
subst 17753 17759 17754 17778 17782
subst 17753 17754 17568 17758 17783
refl 17750
law 17785
subst 17752 625 17568 17784 17786
* 1 17551
= 17564 17788
= 17563 1
+ 5609 51
spec 17621 51 17622
s 5609
+ 5611 51
= 1 17794
= 17794 1
+ 5609 0
s 17797
+ 5611 0
s 17799
= 17800 193
add0 5609
law 17802
refl 17798
law 17804
subst 17801 17797 5609 17803 17805
addS 5609 0
law 17807
subst 17796 17798 17793 17806 17808
refl 17791
law 17810
subst 17795 17791 17793 17809 17811
= 17563 193
refl 630
law 17814
subst 17813 69 5609 5668 17815
subst 17790 17793 17791 17812 17816
subst 17790 17791 17567 17792 17817
refl 631
law 17819
subst 17789 630 17567 17818 17820
subst 17566 17750 17569 17787 17821
subst 17566 17569 17562 17749 17822
subst 17565 631 17562 17823 17820
+ 17561 51
+ 8490 5611
+ 17576 17826
+ 17827 51
= 17828 1
+ 51 17560
+ 17559 17830
+ 17576 456
+ 51 17585
= 17832 17833
* 17 16294
+ 17835 8
+ 17835 1
+ 5 17837
= 17836 17838
all 17839
spec 34 17559 2141
spec 17840 51 17841
spec 17834 17560 17842
+ 17560 51
+ 17559 17844
+ 17826 51
+ 17576 17846
= 17847 17585
= 17846 1
+ 9265 17567
+ 8490 456
= 17851 17602
spec 17594 51 17595
spec 17852 5609 17853
+ 9265 17791
+ 8490 17794
= 17856 17587
refl 17855
law 17858
subst 17857 17791 17567 17792 17859
+ 17826 1
+ 8490 17619
= 17861 17862
+ 8536 5
+ 17864 1
= 17865 17590
all 17866
spec 23 9265 2141
spec 17867 5609 17868
spec 17863 51 17869
subst 17849 17855 17850 17860 17870
subst 17849 17850 17830 17854 17871
refl 17845
law 17873
subst 17848 17844 17830 17872 17874
+ 17827 1
+ 17576 17861
= 17876 17877
+ 17835 5
+ 17879 1
= 17880 17836
all 17881
spec 23 17559 2141
spec 17882 17560 17883
spec 17878 51 17884
subst 17829 17845 17831 17875 17885
subst 17829 17831 17562 17843 17886
s 17561
= 1 17828
+ 17561 0
s 17890
+ 17827 0
s 17892
= 17893 193
add0 17561
law 17895
refl 17891
law 17897
subst 17894 17890 17561 17896 17898
addS 17561 0
law 17900
subst 17829 17891 17888 17899 17901
refl 17825
law 17903
subst 17889 17825 17888 17902 17904
= 17555 193
= 17554 1
* 1 5609
+ 17908 5
+ 1 17909
* 17 17910
* 5 5611
+ 17912 17
+ 5 17913
* 112 17914
= 17915 1
* 17 17909
+ 70 17917
* 112 17913
+ 148 17919
= 17920 1
+ 9265 17917
+ 8490 17919
= 17923 17587
= 17919 1
* 17 17908
+ 17926 69
* 112 17912
+ 17928 572
= 17929 1
+ 17559 69
+ 17576 572
= 17932 17585
refl 17931
law 17934
subst 17933 69 5609 5668 17935
+ 1 572
= 17929 17937
= 17928 1
* 17 5609
* 1 17940
* 5 16940
= 17942 59
= 16940 1
* 5609 17
spec 5677 17 5678
* 69 17
= 16946 5643
refl 17947
law 17949
subst 17948 69 5609 5668 17950
= 1 16946
* 572 1
* 112 70
= 17953 17954
spec 16505 5 16506
spec 17955 17 17956
subst 17952 17947 17940 17957 17950
subst 17944 17947 17945 17951 17958
subst 17944 17945 17558 17946 17959
refl 17941
law 17961
subst 17943 17940 17558 17960 17962
* 9265 5609
spec 17662 5609 17663
* 70 5609
* 148 5611
= 17967 16270
refl 17966
law 17969
subst 17968 70 9265 17668 17970
= 1 17967
spec 5634 5609 17673
subst 17972 17966 17926 17973 17970
subst 17939 17966 17964 17971 17974
subst 17939 17964 17941 17965 17975
subst 17939 17941 17559 17963 17976
refl 17927
law 17978
subst 17938 17926 17559 17977 17979
subst 17930 17931 17574 17936 17980
+ 17912 1
* 112 17982
+ 17928 478
= 17983 17984
spec 16472 17908 16473
spec 17985 5 17986
subst 17925 17927 17574 17981 17987
refl 17922
law 17989
subst 17924 17917 17574 17988 17990
+ 1 17919
= 17920 17992
refl 17918
law 17994
subst 17993 70 9265 17668 17995
subst 17921 17922 17580 17991 17996
spec 16472 1 16473
spec 9685 17909 17998
subst 17916 17918 17580 17997 17999
subst 17916 17580 17561 17597 18000
= 17554 478
= 17553 1
+ 17909 1
+ 17913 5
= 18005 1
+ 17908 13
+ 17912 8
+ 5 17982
= 18008 18009
* 17 16291
+ 18011 8
+ 18011 1
+ 5 18013
= 18012 18014
all 18015
spec 34 17908 2141
spec 18016 1 18017
spec 18010 5 18018
+ 17908 8
+ 17912 18
= 18021 17982
refl 18020
law 18023
subst 18022 8 13 15873 18024
+ 17913 1
+ 17912 25
= 18026 18027
+ 18011 5
+ 18029 1
= 18030 18012
all 18031
spec 23 17908 2141
spec 18032 5 18033
spec 18028 1 18034
subst 18006 18020 18007 18025 18035
subst 18006 18007 17910 18019 18036
= 17553 13
= 17552 1
* 5 17568
* 17 17571
= 18041 1
+ 5 17908
spec 15044 17908 15045
* 5 9265
+ 5488 18045
* 17 8490
+ 15687 18047
= 18048 1
+ 5 18045
+ 17 18047
= 18051 25
= 18047 1
* 64 17
spec 9222 17 9223
* 69 112
= 18056 5643
refl 2474
law 18058
subst 18057 59 64 9268 18059
= 1 18056
spec 84 17 9273
subst 18061 2474 18045 18062 18059
subst 18053 2474 18054 18060 18063
subst 18053 18054 17908 18055 18064
refl 18050
law 18066
subst 18052 18045 17908 18065 18067
+ 1 18047
= 18048 18069
refl 18046
law 18071
subst 18070 5488 5 15705 18072
subst 18049 18050 18043 18068 18073
spec 15712 9265 15713
subst 18042 18046 18043 18074 18075
subst 18042 18043 17909 18044 18076
= 17552 70
refl 626
law 18079
subst 18078 625 17568 17784 18080
subst 18039 18040 17909 18077 18081
refl 627
law 18083
subst 18038 626 17909 18082 18084
subst 18003 18004 17910 18037 18085
refl 628
law 18087
subst 18002 627 17910 18086 18088
subst 17907 17911 17561 18001 18089
refl 629
law 18091
subst 17906 628 17561 18090 18092
subst 17556 17888 17825 17905 18093
subst 17556 17825 17562 17887 18094
subst 17556 17562 631 17824 18095
gen 18096
gen 18097
gen 18098
mp 635 17550 18099
intro 18100
* 12427 5
* 13033 1
s 18103
= 18102 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
= 58 234
imp 18112 89
all 18113
spec 13806 193 2141
spec 460 1 2141
mp 460 18115 18116
imp 853 186
imp 13669 18118
spec 17212 17 17213
spec 18119 112 18120
+ 193 5
= 18122 17
spec 644 5 2141
+ 6 17
= 18125 1
+ 51 13
+ 168 5
= 1 18128
= 18128 1
+ 51 17
+ 18131 5
= 18132 1
+ 51 18
= 18134 456
refl 7556
law 18136
subst 18135 8 13 15873 18137
+ 18131 1
+ 51 25
= 18139 18140
spec 7558 5 7559
spec 18141 1 18142
subst 18133 7556 18127 18138 18143
= 18128 13
= 168 1
+ 5 51
spec 15044 51 15045
+ 17 51
= 1 18149
= 18149 1
s 5248
s 5250
= 18153 193
refl 18152
law 18155
subst 18154 5248 5 5483 18156
addS 5 0
law 18158
subst 18151 18152 6 18157 18159
refl 18147
law 18161
subst 18150 18147 6 18160 18162
subst 18146 18147 7554 18148 18163
refl 7
law 18165
subst 18145 6 7554 18164 18166
subst 18130 7555 18127 18144 18167
subst 18129 7 18127 18168 18166
+ 456 5
spec 7558 1 7559
spec 7557 5 18171
= 18125 42
= 6 1
+ 1 51
spec 15 1 2141
spec 14 51 18176
= 1 18147
= 18147 1
+ 1 0
s 18180
= 18152 193
add0 1
law 18183
refl 18181
law 18185
subst 18182 18180 1 18184 18186
addS 1 0
law 18188
subst 18179 18181 193 18187 18189
refl 18175
law 18191
subst 18178 18175 193 18190 18192
subst 18174 18175 456 18177 18193
refl 18122
law 18195
subst 18173 193 456 18194 18196
subst 18126 18170 18127 18172 18197
subst 18126 18127 7 18169 18198
subst 18126 7 17 2141 18199
mp 18123 18124 18200
intro 18201
mp 646 18121 18202
mp 1770 18203 2141
mp 4999 18117 18204
* 13952 5
s 17473
= 18206 18207
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
* 12427 1
* 12426 12426
* 12426 18216
s 18217
= 18215 18218
imp 18219 89
all 18220
= 456 12426
imp 18222 89
all 18223
imp 18224 89
spec 570 603 2141
spec 6539 234 6540
mp 6529 18227 6542
mp 13853 18228 2141
mp 18225 18226 18229
* 296 298
s 18231
* 18232 5
s 17458
= 18233 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
* 335 17
* 335 13951
* 18242 18243
+ 18244 5
* 13952 18245
= 18246 18207
imp 18247 89
all 18248
imp 18249 89
* 373 12426
* 10612 18251
+ 18252 1
spec 18239 18253 2141
* 12427 18253
* 13033 18252
s 18256
= 18255 18257
spec 18248 18252 2141
= 18246 1
* 12427 18252
+ 18261 18215
* 13952 18244
+ 18263 18206
= 18264 1
+ 18261 18218
* 13951 13951
* 13951 18267
s 18268
+ 18263 18269
= 18270 1
* 735 18252
s 18272
+ 18261 18273
* 12971 18244
s 18275
+ 18263 18276
= 18277 1
+ 12427 735
* 18279 18252
s 18280
+ 13952 12971
* 18282 18244
s 18283
* 1 18244
s 18285
= 18284 18286
= 1 13062
= 13062 1
+ 373 168
* 18290 375
s 18291
+ 335 373
* 18293 337
s 18294
= 18295 1
+ 12426 735
s 18297
= 1 18282
+ 13952 1
+ 13951 1
s 18301
= 18300 18302
spec 11 12426 2141
spec 18303 735 18304
refl 18279
law 18306
subst 18299 18279 18298 18305 18307
= 18295 193
* 18293 1
+ 789 527
= 18310 18311
+ 296 5
* 18313 1
+ 6671 59
= 18314 18315
all 18316
spec 80 373 2141
spec 18317 168 18318
spec 18312 375 18319
refl 18292
law 18321
subst 18309 18291 18297 18320 18322
subst 18296 18298 18279 18308 18323
s 6338
= 13062 18325
s 1455
= 1 18293
addS 373 17
law 18329
refl 18290
law 18331
subst 18328 18290 18327 18330 18332
= 296 193
+ 335 112
= 1 18335
refl 1455
law 18337
subst 18336 1455 127 2141 18338
refl 335
law 18340
subst 18334 127 1455 18339 18341
subst 15841 18327 18290 18333 18342
refl 13033
law 18344
subst 18326 335 18290 18343 18345
subst 18289 18292 18279 18324 18346
subst 18288 13033 18279 18347 18345
refl 18281
law 18349
subst 18287 18279 13033 18348 18350
+ 18261 18272
s 18352
+ 18263 18275
s 18354
= 18355 193
= 1 18283
* 18282 1
* 13952 1
* 12971 1
+ 18359 18360
= 18358 18361
+ 18232 5
* 18363 1
* 18232 1
+ 18365 59
= 18364 18366
all 18367
spec 80 12427 2141
spec 18368 735 18369
spec 18362 18252 18370
refl 18280
law 18372
subst 18357 18280 18352 18371 18373
refl 18353
law 18375
subst 18356 18352 18280 18374 18376
addS 18261 18272
law 18378
subst 18278 18353 18281 18377 18379
subst 18278 18281 18257 18351 18380
+ 18263 193
= 18270 18382
= 1 18275
= 18275 1
* 168 10612
* 375 18251
* 18386 18387
* 337 18243
* 1 18389
= 18390 18268
* 373 18242
= 1 18392
= 18392 1
* 373 273
* 335 12191
= 18396 789
refl 18395
law 18398
subst 18397 273 375 2141 18399
+ 17912 8490
+ 5609 18401
+ 5 18402
= 1 18396
= 18396 1
+ 5 5609
* 16413 18406
* 15820 16274
= 18408 1
+ 18406 18401
+ 16274 1
+ 17 17619
= 18411 18412
spec 15593 5609 15594
spec 18413 18401 18414
* 51 18406
* 112 18406
+ 18416 18417
* 51 16274
* 127 16274
+ 18419 18420
= 18421 1
+ 18406 18417
+ 16274 18420
= 18424 18411
= 18420 1
+ 8490 17912
+ 1 8536
= 17591 18428
spec 15 8490 2141
spec 18429 17912 18430
* 112 5609
+ 148 18432
* 127 5611
+ 146 18434
= 18435 1
+ 8490 18432
+ 8536 18434
= 18438 17591
= 18434 1
* 5 572
* 17 10341
= 18442 70
refl 18441
law 18444
subst 18443 572 5611 16647 18445
* 8490 17
* 8536 1
* 17 9002
= 18448 18449
spec 5635 112 5636
spec 18450 17 18451
* 148 17
* 146 112
= 18454 5643
refl 18453
law 18456
subst 18455 148 8490 16979 18457
= 1 18454
* 127 70
= 2150 18460
spec 8988 5 8989
spec 18461 17 18462
subst 18459 18453 18432 18463 18457
subst 18440 18453 18447 18458 18464
subst 18440 18447 18441 18452 18465
subst 18440 18441 17912 18446 18466
refl 18437
law 18468
subst 18439 18432 17912 18467 18469
+ 1 18434
= 18435 18471
refl 18433
law 18473
subst 18472 148 8490 16979 18474
subst 18436 18437 18427 18470 18475
* 127 25
+ 146 9002
= 18477 18478
* 234 8
+ 5639 2311
= 18480 18481
all 18482
spec 74 112 2141
spec 18483 5 18484
spec 18479 5609 18485
subst 18426 18433 18427 18476 18486
subst 18426 18427 18401 18431 18487
refl 18423
law 18489
subst 18425 18417 18401 18488 18490
+ 1 18420
= 18421 18492
= 18419 1
* 51 5609
+ 238 18495
+ 7856 17024
= 18497 1
+ 5 18495
+ 17 17024
= 18500 25
spec 56 5609 2141
refl 18499
law 18503
subst 18501 18495 5609 18502 18504
+ 1 17024
= 18497 18506
refl 18496
law 18508
subst 18507 238 5 9323 18509
subst 18498 18499 18406 18505 18510
spec 17044 5609 17045
subst 18494 18496 18406 18511 18512
refl 18418
law 18514
subst 18493 18416 18406 18513 18515
subst 18422 18423 18410 18491 18516
spec 17139 18406 17140
subst 18409 18418 18410 18517 18518
subst 18409 18410 18403 18415 18519
* 16413 273
* 15820 12191
= 18522 17137
= 12191 1
* 18131 5
* 16413 17
= 18526 1
+ 238 69
+ 7856 572
= 18529 1
+ 5 69
+ 17 572
= 18532 25
refl 18531
law 18534
subst 18533 69 5609 5668 18535
= 18529 17937
refl 18528
law 18538
subst 18537 238 5 9323 18539
subst 18530 18531 18406 18536 18540
= 17118 17121
spec 7920 17 7921
spec 18542 5 18543
subst 18527 18528 18406 18541 18544
= 12191 9265
= 373 1
spec 13484 51 13485
= 1 16602
= 16602 1
= 16606 193
add0 17
law 18552
refl 18153
law 18554
subst 18551 5250 17 18553 18555
addS 17 0
law 18557
subst 18550 18153 168 18556 18558
refl 18149
law 18560
subst 18549 18149 168 18559 18561
subst 18547 18149 18131 18548 18562
refl 273
law 18564
subst 18546 168 18131 18563 18565
subst 18524 18525 18406 18545 18566
refl 18521
law 18568
subst 18523 273 18406 18567 18569
* 1 12191
= 18396 18571
subst 18572 373 16413 16619 18399
subst 18405 18521 18407 18570 18573
subst 18405 18407 18403 18520 18574
subst 18404 18395 18403 18575 18399
+ 5 8490
* 18131 18577
+ 17 8536
* 16413 18579
= 18580 1
+ 5609 17912
+ 18577 18582
+ 5611 18011
+ 18579 18584
= 18585 1
+ 8490 18582
+ 5 18587
+ 8536 18584
+ 17 18589
= 18590 25
= 18589 1
+ 5609 18427
+ 8536 18011
+ 5611 18594
= 18595 17619
refl 18593
law 18597
subst 18596 18427 18401 18431 18598
+ 8536 17619
+ 5611 17591
= 18600 18601
+ 8492 8
+ 8492 1
+ 5 18604
= 18603 18605
all 18606
spec 34 8490 2141
spec 18607 5609 18608
spec 18602 17912 18609
subst 18592 18593 18402 18599 18610
refl 18588
law 18612
subst 18591 18587 18402 18611 18613
+ 18579 1
+ 17 17591
= 18615 18616
spec 15593 8490 15594
spec 18617 18582 18618
subst 18586 18588 18403 18614 18619
* 51 18577
* 17 18577
+ 18621 18622
* 51 18579
* 112 18579
+ 18624 18625
= 18626 1
+ 18577 18622
+ 18579 18625
= 18629 18615
= 18625 1
+ 69 18047
* 112 8536
+ 572 18633
= 18634 1
+ 5609 18047
+ 5611 18633
= 18637 17619
= 18633 1
* 5609 112
spec 5677 112 5678
* 572 127
= 18642 9079
refl 18056
law 18644
subst 18643 69 5609 5668 18645
= 1 18642
spec 17955 112 17956
subst 18647 18056 18047 18648 18645
subst 18639 18056 18640 18646 18649
subst 18639 18640 17912 18641 18650
refl 18636
law 18652
subst 18638 18047 17912 18651 18653
+ 1 18633
= 18634 18655
refl 18632
law 18657
subst 18656 69 5609 5668 18658
subst 18635 18636 18582 18654 18659
* 112 25
+ 572 478
= 18661 18662
spec 16472 5 16473
spec 18663 8490 18664
subst 18631 18632 18582 18660 18665
refl 18628
law 18667
subst 18630 18622 18582 18666 18668
+ 1 18625
= 18626 18670
= 18624 1
+ 238 17716
* 51 8536
+ 7856 18674
= 18675 1
+ 5 17716
+ 17 18674
= 18678 25
spec 56 8490 2141
refl 18677
law 18681
subst 18679 17716 8490 18680 18682
+ 1 18674
= 18675 18684
refl 18673
law 18686
subst 18685 238 5 9323 18687
subst 18676 18677 18577 18683 18688
spec 17044 8490 17045
subst 18672 18673 18577 18689 18690
refl 18623
law 18692
subst 18671 18621 18577 18691 18693
subst 18627 18628 18583 18669 18694
spec 18542 18577 18543
subst 18581 18623 18583 18695 18696
subst 18581 18583 18403 18620 18697
* 18131 10612
* 16413 18242
= 18700 17118
= 18242 1
* 16413 5
* 15820 17
= 18704 1
+ 238 148
+ 7856 146
= 18707 1
+ 5 148
+ 17 146
= 18710 25
refl 18709
law 18712
subst 18711 148 8490 16979 18713
+ 1 146
= 18707 18715
refl 18706
law 18717
subst 18716 238 5 9323 18718
subst 18708 18709 18577 18714 18719
spec 17139 5 17140
subst 18705 18706 18577 18720 18721
= 18242 9265
refl 10612
law 18724
subst 18723 373 16413 16619 18725
subst 18702 18703 18577 18722 18726
refl 18699
law 18728
subst 18701 10612 18577 18727 18729
* 1 18242
= 18392 18731
refl 18386
law 18733
subst 18732 168 18131 18563 18734
subst 18394 18699 18578 18730 18735
subst 18394 18578 18403 18698 18736
subst 18394 18403 18395 18576 18737
subst 18394 18395 12426 18400 18738
subst 18393 18386 12426 18739 18734
* 13951 1
= 18741 18268
= 1 18389
= 18389 1
* 375 373
* 18745 12426
* 337 335
* 18747 13951
* 1 13951
= 18748 18749
spec 6352 373 6353
refl 18746
law 18752
subst 18750 18745 12426 18751 18753
= 1 18748
* 18747 1
* 337 789
= 18756 18757
spec 6383 373 6384
spec 18758 12426 18759
subst 18755 18746 18387 18760 18753
subst 18744 18746 18216 18754 18761
refl 18387
law 18763
subst 18743 18387 18216 18762 18764
refl 18217
law 18766
subst 18742 18216 18387 18765 18767
subst 18391 12426 18386 18740 18768
* 18242 1
* 12971 18770
* 18392 5591
= 18771 18772
* 13017 59
* 786 9538
= 18774 18775
all 18776
* 7831 59
* 1376 70
= 18778 18779
all 18780
all 18781
spec 578 168 2141
spec 18782 375 18783
spec 18777 10612 18784
spec 18773 18251 18785
subst 18385 18388 18217 18769 18786
refl 18272
law 18788
subst 18384 18272 18217 18787 18789
refl 18266
law 18791
subst 18383 18217 18272 18790 18792
subst 18271 18274 18257 18381 18793
+ 18263 1
= 18264 18795
refl 18262
law 18797
subst 18796 18215 18218 2141 18798
subst 18265 18266 18257 18794 18799
+ 18244 1
* 13952 18801
+ 18263 18359
= 18802 18803
* 18232 8
+ 18233 18365
= 18805 18806
all 18807
spec 74 12427 2141
spec 18808 18252 18809
spec 18804 1 18810
subst 18260 18262 18257 18800 18811
mp 18258 18259 18812
intro 18813
mp 18250 18254 18814
intro 18815
mp 18241 2141 18816
intro 18817
gen 18818
mp 18221 18230 18819
intro 18820
dne 18821
mp 18214 2141 18822
intro 18823
gen 18824
mp 18114 18205 18825
intro 18826
dne 18827
mp 18111 2141 18828
intro 18829
gen 18830
mp 601 2141 18831
intro 18832
dne 18833
intro 18834
intro 18835
intro 18836
intro 18837
gen 18838
gen 18839
gen 18840
gen 18841
mp 624 18101 18842
intro 18843
* 10341 69
= 18845 1
* 112 83
* 112 69
* 127 18848
= 18849 1
* 112 9221
* 146 148
= 1 18852
spec 18461 70 18462
refl 574
law 18855
subst 18853 574 18851 18854 18856
= 18849 9002
= 18848 1
* 17 148
= 1 18860
= 18860 1
= 18860 70
refl 9221
law 18864
subst 18863 70 9265 17668 18865
subst 18862 18045 17908 18065 18866
subst 18861 9221 17908 18867 18865
* 17 64
= 18432 1
* 1 69
= 18441 59
refl 18871
law 18873
subst 18872 69 5609 5668 18874
* 9265 5
spec 17662 5 17663
* 70 5
= 18453 9265
refl 18878
law 18880
subst 18879 70 9265 17668 18881
= 1 18453
spec 5634 5 17673
subst 18883 18878 18869 18884 18881
subst 18870 18878 18876 18882 18885
subst 18870 18876 18871 18877 18886
subst 18870 18871 17908 18875 18887
= 18848 478
refl 83
law 18890
subst 18889 59 64 9268 18891
subst 18859 18869 17908 18888 18892
subst 18859 17908 9221 18868 18893
refl 18847
law 18895
subst 18858 83 9221 18894 18896
subst 18850 18851 574 18857 18897
spec 16955 59 16956
subst 18846 18847 574 18898 18899
gen 18900
gen 18901
gen 18902
gen 18903
mp 579 18844 18904
intro 18905
spec 561 1 2141
mp 469 18907 2141
* 17 17557
s 18909
= 1403 18910
imp 18911 89
all 18912
imp 18913 89
s 59
* 6 18915
= 18916 565
spec 18912 18915 2141
s 64
* 193 18919
* 1 1
* 1 18921
s 18922
= 18920 18923
subst 4766 5 193 2141 5028
* 6 5
s 18926
* 12659 18927
= 18928 1
+ 18921 18922
+ 18921 18930
+ 18921 18931
+ 1 18932
+ 1 18933
+ 1 18934
+ 51 18935
+ 51 18936
* 193 193
* 193 18938
s 18939
* 6 6
* 6 18941
s 18942
= 1 18943
= 18943 1
+ 18936 51
+ 563 564
+ 563 18947
+ 563 18948
+ 5 18949
+ 5 18950
+ 5 18951
+ 51 18952
+ 18953 51
= 18954 1
+ 18935 51
+ 51 18956
+ 18952 51
+ 51 18958
= 18959 456
= 18958 1
+ 51 18934
+ 1 18962
spec 17074 18934 17076
+ 18934 51
+ 1 18965
+ 18951 51
+ 5 18967
= 18968 8
= 18967 1
+ 51 18933
+ 1 18971
spec 17074 18933 17076
+ 18933 51
+ 1 18974
+ 18950 51
+ 5 18976
= 18977 8
= 18976 1
+ 51 18932
+ 1 18980
spec 17074 18932 17076
+ 18932 51
+ 1 18983
+ 18949 51
+ 5 18985
= 18986 8
= 18985 1
+ 51 18931
+ 18921 18989
+ 563 456
+ 563 1
+ 51 18992
= 18991 18993
+ 17557 8
+ 17557 1
+ 5 18996
= 18995 18997
all 18998
spec 34 18921 2141
spec 18999 51 19000
spec 18994 18931 19001
+ 18931 51
+ 18921 19003
+ 18948 51
+ 563 19005
= 19006 18992
= 19005 1
+ 51 18930
+ 18921 19009
spec 18994 18930 19001
+ 18930 51
+ 18921 19012
+ 18947 51
+ 563 19014
= 19015 18992
= 19014 1
+ 51 18922
+ 18921 19018
spec 18994 18922 19001
+ 18922 51
+ 18921 19021
+ 564 51
+ 563 19023
= 19024 18992
+ 564 1
+ 1 564
= 19026 19027
spec 15 18922 2141
spec 19028 51 19029
refl 19022
law 19031
subst 19025 19021 19018 19030 19032
+ 18947 1
+ 563 19026
= 19034 19035
+ 17557 5
+ 19037 1
= 19038 18995
all 19039
spec 23 18921 2141
spec 19040 18922 19041
spec 19036 51 19042
subst 19017 19022 19019 19033 19043
subst 19017 19019 19009 19020 19044
refl 19013
law 19046
subst 19016 19012 19009 19045 19047
+ 18948 1
+ 563 19034
= 19049 19050
spec 19040 18930 19041
spec 19051 51 19052
subst 19008 19013 19010 19048 19053
subst 19008 19010 18989 19011 19054
refl 19004
law 19056
subst 19007 19003 18989 19055 19057
+ 18949 1
+ 563 19049
= 19059 19060
spec 19040 18931 19041
spec 19061 51 19062
subst 18988 19004 18990 19058 19063
subst 18988 18990 18980 19002 19064
refl 18984
law 19066
subst 18987 18983 18980 19065 19067
+ 18950 1
+ 5 19059
= 19069 19070
spec 22 18932 15634
spec 19071 51 19072
subst 18979 18984 18981 19068 19073
subst 18979 18981 18971 18982 19074
refl 18975
law 19076
subst 18978 18974 18971 19075 19077
+ 18951 1
+ 5 19069
= 19079 19080
spec 22 18933 15634
spec 19081 51 19082
subst 18970 18975 18972 19078 19083
subst 18970 18972 18962 18973 19084
refl 18966
law 19086
subst 18969 18965 18962 19085 19087
+ 18952 1
+ 5 19079
= 19089 19090
spec 22 18934 15634
spec 19091 51 19092
subst 18961 18966 18963 19088 19093
subst 18961 18963 18936 18964 19094
refl 18957
law 19096
subst 18960 18956 18936 19095 19097
+ 18953 1
+ 51 19089
= 19099 19100
spec 7558 18935 7559
spec 19101 51 19102
subst 18955 18957 18937 19098 19103
s 18936
= 1 18954
+ 18936 0
s 19107
+ 18953 0
s 19109
= 19110 193
add0 18936
law 19112
refl 19108
law 19114
subst 19111 19107 18936 19113 19115
addS 18936 0
law 19117
subst 18955 19108 19105 19116 19118
refl 18946
law 19120
subst 19106 18946 19105 19119 19121
= 18943 193
= 18942 1
+ 1 18921
+ 1 19125
+ 51 19126
* 456 19127
+ 5 563
+ 5 19129
+ 51 19130
* 7554 19131
= 19132 1
+ 1 18931
+ 19127 19134
+ 5 18948
+ 19131 19136
= 19137 1
+ 19126 19134
+ 51 19139
+ 19130 19136
+ 51 19141
= 19142 456
= 19141 1
+ 19125 19134
+ 1 19145
+ 19129 19136
+ 5 19147
= 19148 8
= 19147 1
+ 18921 19134
+ 1 19151
+ 563 19136
+ 5 19153
= 19154 8
+ 563 8
+ 5 18992
= 19156 19157
spec 18999 1 19000
spec 19158 18931 19159
refl 19152
law 19161
subst 19155 19151 18933 19160 19162
+ 19129 1
= 19164 19157
spec 22 18921 15634
spec 19165 19134 19166
subst 19150 19152 18934 19163 19167
refl 19146
law 19169
subst 19149 19145 18934 19168 19170
+ 19130 1
+ 5 19164
= 19172 19173
spec 22 19125 15634
spec 19174 19134 19175
subst 19144 19146 18935 19171 19176
refl 19140
law 19178
subst 19143 19139 18935 19177 19179
+ 19131 1
+ 51 19172
= 19181 19182
spec 7558 19126 7559
spec 19183 19134 19184
subst 19138 19140 18936 19180 19185
* 51 19127
* 1 19127
+ 19187 19188
* 51 19131
* 5 19131
+ 19190 19191
= 19192 1
+ 19127 19188
+ 19131 19191
= 19195 19181
= 19191 1
* 1 19126
+ 52 19198
* 5 19130
+ 5488 19200
= 19201 1
+ 1 19198
+ 5 19200
= 19204 8
= 19200 1
* 1 19125
+ 18921 19207
* 5 19129
+ 563 19209
= 19210 18992
* 5 8
+ 563 59
= 19212 19213
spec 73 1 15733
spec 19214 18921 19215
refl 19208
law 19217
subst 19211 19207 18930 19216 19218
spec 19214 19125 19215
subst 19206 19208 18931 19219 19220
refl 19203
law 19222
subst 19205 19198 18931 19221 19223
+ 1 19200
= 19201 19225
refl 19199
law 19227
subst 19226 52 1 5491 19228
subst 19202 19203 19134 19224 19229
spec 15747 19126 15748
subst 19197 19199 19134 19230 19231
refl 19194
law 19233
subst 19196 19188 19134 19232 19234
+ 1 19191
= 19192 19236
= 19190 1
* 51 19126
+ 17713 19239
* 51 19130
+ 17713 19241
= 19242 1
+ 51 19239
+ 51 19241
= 19245 456
= 19241 1
* 51 19125
+ 55 19248
* 51 19129
+ 238 19250
= 19251 1
+ 1 19248
+ 5 19250
= 19254 8
= 19250 1
* 51 18921
+ 55 19257
* 51 563
+ 238 19259
= 19260 1
+ 1 19257
+ 5 19259
= 19263 8
spec 56 18921 2141
refl 19262
law 19266
subst 19264 19257 18921 19265 19267
+ 1 19259
= 19260 19269
refl 19258
law 19271
subst 19270 55 1 9704 19272
subst 19261 19262 19125 19268 19273
spec 9156 1 9157
spec 9155 18921 19275
subst 19256 19258 19125 19274 19276
refl 19253
law 19278
subst 19255 19248 19125 19277 19279
+ 1 19250
= 19251 19281
refl 19249
law 19283
subst 19282 55 1 9704 19284
subst 19252 19253 19126 19280 19285
spec 9155 19125 19275
subst 19247 19249 19126 19286 19287
refl 19244
law 19289
subst 19246 19239 19126 19288 19290
+ 1 19241
= 19242 19292
refl 19240
law 19294
subst 19293 17713 51 17728 19295
subst 19243 19244 19127 19291 19296
spec 17735 19126 17736
subst 19238 19240 19127 19297 19298
refl 19189
law 19300
subst 19237 19187 19127 19299 19301
subst 19193 19194 19135 19235 19302
spec 7920 1 7921
spec 7919 19127 19304
subst 19133 19189 19135 19303 19305
subst 19133 19135 18936 19186 19306
* 456 18938
* 7554 18941
= 19309 7917
= 18941 1
* 456 456
* 7554 7554
= 19313 1
+ 456 19125
spec 7557 19125 18171
* 1 456
+ 17733 19317
* 51 7554
* 5 7554
+ 19319 19320
= 19321 1
+ 456 19317
+ 7554 19320
= 19324 7555
= 19320 1
+ 52 18921
+ 5488 563
+ 1 563
= 19328 19329
refl 19327
law 19331
subst 19330 52 1 5491 19332
spec 15747 1 15748
subst 19326 19327 19125 19333 19334
refl 19323
law 19336
subst 19325 19317 19125 19335 19337
+ 1 19320
= 19321 19339
= 19319 1
+ 17713 238
= 19342 1
+ 51 55
+ 51 238
= 19345 456
refl 19344
law 19347
subst 19346 55 1 9704 19348
+ 1 238
= 19342 19350
refl 17734
law 19352
subst 19351 17713 51 17728 19353
subst 19343 19344 456 19349 19354
spec 17735 1 17736
subst 19341 17734 456 19355 19356
refl 19318
law 19358
subst 19340 17733 456 19357 19359
subst 19322 19323 19315 19338 19360
spec 7919 456 19304
subst 19314 19318 19315 19361 19362
subst 19314 19315 19127 19316 19363
* 456 193
* 7554 6
= 19366 7917
refl 19365
law 19368
subst 19367 193 456 18194 19369
* 1 6
= 18941 19371
refl 18938
law 19373
subst 19372 193 456 18194 19374
subst 19311 19365 19312 19370 19375
subst 19311 19312 19127 19364 19376
refl 19308
law 19378
subst 19310 18938 19127 19377 19379
* 1 18941
= 18942 19381
refl 18939
law 19383
subst 19382 193 456 18194 19384
subst 19124 19308 19128 19380 19385
subst 19124 19128 18936 19307 19386
refl 18940
law 19388
subst 19123 18939 18936 19387 19389
subst 18945 19105 18946 19122 19390
subst 18945 18946 18937 19104 19391
subst 18944 18940 18937 19392 19389
+ 51 456
+ 51 19125
* 19394 19395
+ 51 7554
+ 51 19129
* 19397 19398
= 19399 1
+ 1 19134
+ 51 19401
+ 19395 19402
+ 5 19136
+ 51 19404
+ 19398 19405
= 19406 1
+ 19125 19402
+ 51 19408
+ 19129 19405
+ 51 19410
= 19411 456
= 19410 1
+ 18921 19402
+ 1 19414
+ 563 19405
+ 5 19416
= 19417 8
= 19416 1
+ 18921 19401
+ 51 19420
+ 563 19404
+ 51 19422
= 19423 456
= 19422 1
spec 19158 19134 19159
subst 19425 19152 18934 19163 19426
refl 19421
law 19428
subst 19424 19420 18934 19427 19429
spec 18994 19401 19001
subst 19419 19421 18962 19430 19431
refl 19415
law 19433
subst 19418 19414 18962 19432 19434
spec 19165 19402 19166
subst 19413 19415 18963 19435 19436
subst 19413 18963 18936 18964 19437
refl 19409
law 19439
subst 19412 19408 18936 19438 19440
+ 19398 1
+ 51 19164
= 19442 19443
spec 7558 19125 7559
spec 19444 19402 19445
subst 19407 19409 18937 19441 19446
* 51 19395
* 456 19395
+ 19448 19449
* 51 19398
* 7554 19398
+ 19451 19452
= 19453 1
+ 19395 19449
+ 19398 19452
= 19456 19442
= 19452 1
+ 1 18930
+ 19395 19459
+ 5 18947
+ 19398 19461
= 19462 1
+ 19125 19459
+ 51 19464
+ 19129 19461
+ 51 19466
= 19467 456
= 19466 1
+ 18921 19459
+ 1 19470
+ 563 19461
+ 5 19472
= 19473 8
spec 19158 18930 19159
refl 19471
law 19476
subst 19474 19470 19134 19475 19477
spec 19165 19459 19166
subst 19469 19471 19401 19478 19479
refl 19465
law 19481
subst 19468 19464 19401 19480 19482
spec 19444 19459 19445
subst 19463 19465 19402 19483 19484
* 1 19395
+ 19448 19486
* 5 19398
+ 19451 19488
= 19489 1
+ 19395 19486
+ 19398 19488
= 19492 19442
= 19488 1
+ 52 19207
+ 5488 19209
= 19496 1
+ 1 19207
+ 5 19209
= 19499 8
refl 19498
law 19501
subst 19500 19207 18930 19216 19502
+ 1 19209
= 19496 19504
refl 19495
law 19506
subst 19505 52 1 5491 19507
subst 19497 19498 19459 19503 19508
spec 15747 19125 15748
subst 19494 19495 19459 19509 19510
refl 19491
law 19512
subst 19493 19486 19459 19511 19513
+ 1 19488
= 19489 19515
= 19451 1
+ 17713 19248
+ 17713 19250
= 19519 1
+ 51 19248
+ 51 19250
= 19522 456
refl 19521
law 19524
subst 19523 19248 19125 19277 19525
= 19519 19281
refl 19518
law 19528
subst 19527 17713 51 17728 19529
subst 19520 19521 19395 19526 19530
spec 17735 19125 17736
subst 19517 19518 19395 19531 19532
refl 19487
law 19534
subst 19516 19448 19395 19533 19535
subst 19490 19491 19460 19514 19536
spec 7919 19395 19304
subst 19458 19487 19460 19537 19538
subst 19458 19460 19402 19485 19539
refl 19455
law 19541
subst 19457 19449 19402 19540 19542
+ 1 19452
= 19453 19544
refl 19450
law 19546
subst 19545 19448 19395 19533 19547
subst 19454 19455 19403 19543 19548
* 19397 1
+ 55 7917
= 19550 19551
spec 7920 456 7921
spec 19552 19395 19553
subst 19400 19450 19403 19549 19554
subst 19400 19403 18937 19447 19555
* 193 1
s 19557
* 19394 19558
* 19397 18927
= 19560 19550
= 18927 1
+ 19125 51
+ 19129 51
= 19564 1
+ 51 18921
+ 1 19566
spec 17074 18921 17076
+ 18921 51
+ 1 19569
+ 563 51
+ 5 19571
= 19572 8
= 18992 19329
spec 15 18921 2141
spec 19574 51 19575
refl 19570
law 19577
subst 19573 19569 19566 19576 19578
spec 19165 51 19166
subst 19565 19570 19567 19579 19580
subst 19565 19567 19395 19568 19581
s 19125
= 1 19564
+ 19125 0
s 19585
+ 19129 0
s 19587
= 19588 193
add0 19125
law 19590
refl 19586
law 19592
subst 19589 19585 19125 19591 19593
addS 19125 0
law 19595
subst 19565 19586 19583 19594 19596
refl 19563
law 19598
subst 19584 19563 19583 19597 19599
= 18927 193
= 18926 1
* 456 1
* 7554 5
= 19604 1
+ 55 18921
+ 238 563
= 19607 19329
refl 19606
law 19609
subst 19608 55 1 9704 19610
spec 7919 1 19304
subst 19605 19606 19125 19611 19612
= 18926 64
refl 19557
law 19615
subst 19614 193 456 18194 19616
subst 19602 19603 19125 19613 19617
refl 19558
law 19619
subst 19601 19557 19125 19618 19620
subst 19562 19583 19563 19600 19621
subst 19562 19563 19395 19582 19622
refl 19559
law 19624
subst 19561 19558 19395 19623 19625
* 1 18927
= 18928 19627
s 193
= 12659 1
+ 456 51
+ 7554 51
= 19632 1
+ 51 18175
+ 51 18147
= 19635 456
refl 19634
law 19637
subst 19636 18175 456 18177 19638
spec 7557 51 18171
subst 19633 19634 19394 19639 19640
s 456
= 1 19632
+ 456 0
s 19644
+ 7554 0
s 19646
= 19647 193
add0 456
law 19649
refl 19645
law 19651
subst 19648 19644 456 19650 19652
addS 456 0
law 19654
subst 19633 19645 19642 19653 19655
refl 19631
law 19657
subst 19643 19631 19642 19656 19658
= 12659 193
refl 19629
law 19661
subst 19660 193 456 18194 19662
subst 19630 19642 19631 19659 19663
subst 19630 19631 19394 19641 19664
* 19629 19558
refl 19666
law 19667
subst 19628 19629 19394 19665 19668
subst 18929 19559 19396 19626 19669
subst 18929 19396 18937 19556 19670
subst 18929 18937 18940 19393 19671
subst 18924 193 5 18925 19672
mp 18917 18918 19673
intro 19674
mp 18914 2141 19675
intro 19676
gen 19677
mp 196 18908 19678
intro 19679
dne 19680
intro 19681
gen 19682
mp 571 18906 19683
intro 19684
spec 5522 1 5523
mp 469 19686 2141
mp 3151 19687 3196
intro 19688
mp 192 3208 19689
intro 19690
gen 19691
mp 562 19685 19692
intro 19693
imp 549 89
all 19695
= 14338 17
imp 19697 89
all 19698
imp 19699 89
imp 19700 89
imp 834 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
* 193 5
spec 539 19707 2141
spec 19706 17 19708
imp 842 89
all 19710
imp 19711 89
spec 19710 1 2141
imp 14345 842
* 604 1
+ 19715 5
= 19716 375
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 12156 19721
imp 19722 89
imp 19723 12165
all 19724
= 542 337
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 263 19730
imp 19731 89
= 337 265
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 263 19737
imp 19738 89
imp 19732 19739
all 19740
all 19741
spec 553 112 2141
spec 19742 17 19743
spec 19725 5 19744
spec 19714 1 19745
mp 549 19746 2141
mp 272 19713 19747
intro 19748
mp 19712 2141 19749
intro 19750
gen 19751
mp 19696 19709 19752
intro 19753
dne 19754
gen 19755
gen 19756
gen 19757
mp 560 19694 19758
intro 19759
mp 548 2141 14484
intro 19761
dne 19762
mp 263 2141 19763
mp 546 2141 2141
intro 19765
intro 19766
mp 548 2141 19767
intro 19768
dne 19769
spec 687 1 2141
= 1 14497
subst 19772 542 127 2141 14505
subst 10575 542 265 14506 19773
mp 266 19771 19774
intro 19775
mp 689 2141 19776
intro 19777
gen 19778
mp 545 19770 19779
intro 19780
dne 19781
mp 269 19764 19782
intro 19783
intro 19784
gen 19785
gen 19786
gen 19787
gen 19788
mp 554 19760 19789
intro 19790
= 528 168
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 526 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 538 19801
all 19802
= 7 168
imp 19804 89
all 19805
imp 19806 89
+ 1403 5
= 19808 0
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
imp 19807 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
ind 538
+ 58 0
= 19820 0
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 460 19825
imp 19826 89
spec 19816 0 2141
mp 460 2141 18116
* 193 0
+ 19830 0
= 19831 0
spec 19822 0 2141
* 6 0
+ 19834 0
= 19835 1
mul0 193
law 19837
add0 19830
law 19839
subst 19836 19830 0 19838 19840
mp 19832 19833 19841
intro 19842
mp 19824 19829 19843
intro 19844
mp 19827 19828 19845
intro 19846
mp 19818 19819 19847
+ 789 5
= 19849 373
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 5042 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
mp 532 2141 2141
intro 19860
intro 19861
mp 534 2141 19862
intro 19863
dne 19864
+ 6671 5
= 19866 335
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
imp 17317 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
= 6 373
imp 19877 89
= 4033 335
imp 19879 89
all 19880
imp 19881 89
+ 789 168
= 19883 373
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 19882 19888
imp 19889 89
spec 19874 6 2141
imp 18146 89
imp 19892 4103
imp 11203 19893
spec 210 6 2141
spec 19894 373 19895
mp 13686 19896 2141
mp 19878 19897 2141
mp 19882 2141 19898
+ 527 6
= 19900 168
spec 19885 1 2141
+ 786 168
= 19903 1
s 528
s 14527
= 19906 193
refl 19905
law 19908
subst 19907 528 17 2141 19909
addS 527 5
law 19911
subst 19904 19905 168 19910 19912
mp 19901 19902 19913
intro 19914
mp 19887 19899 19915
intro 19916
mp 19890 19891 19917
intro 19918
mp 19876 2141 19919
intro 19920
+ 789 0
= 19922 373
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 6533 19927
imp 19928 89
spec 19874 0 2141
spec 460 112 2141
mp 6533 2141 19931
* 373 193
+ 19933 0
= 19934 168
spec 19924 193 2141
+ 14930 0
= 19937 1
+ 527 373
= 14775 1
+ 64 1
+ 64 168
= 19941 19942
= 1 335
= 1 168
refl 6
law 19946
subst 19945 6 373 2141 19947
refl 373
law 19949
subst 19944 373 6 19948 19950
+ 58 6
refl 19952
law 19953
subst 19943 6 373 19951 19954
subst 19940 19900 168 19913 19955
mulS 373 1
law 19957
add0 19933
law 19959
subst 19938 19933 19939 19958 19960
subst 19938 19939 168 19956 19961
mp 19935 19936 19962
intro 19963
mp 19926 19932 19964
intro 19965
mp 19929 19930 19966
intro 19967
mp 19876 2141 19968
intro 19969
mp 19878 19921 19970
intro 19971
dne 19972
mp 19876 2141 19973
intro 19974
gen 19975
mp 531 19865 19976
intro 19977
dne 19978
intro 19979
mp 534 2141 14666
intro 19981
dne 19982
mp 526 19980 19983
mp 19859 2141 19984
intro 19985
gen 19986
mp 537 2141 19987
intro 19988
dne 19989
intro 19990
gen 19991
mp 19803 19848 19992
gen 19993
mp 540 19791 19994
intro 19995
imp 4108 508
imp 469 19997
all 19998
imp 19999 512
imp 20000 89
imp 20001 89
imp 469 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 520 20007
all 20008
imp 3124 508
imp 469 20010
all 20011
imp 20012 200
imp 20013 89
imp 20014 89
imp 469 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
ind 520
= 59 168
imp 20022 89
all 20023
imp 20024 89
imp 3124 20025
imp 469 20026
all 20027
imp 102 89
imp 20028 20029
imp 20030 89
imp 20031 89
imp 460 20032
imp 20033 89
spec 20018 193 2141
= 456 0
imp 20036 89
all 20037
imp 20038 89
spec 181 0 2141
imp 108 469
imp 465 20041
all 20042
spec 125 51 2141
spec 20043 1 20044
spec 20042 0 20045
mp 469 20046 2141
mp 3124 20047 2141
mp 20039 20040 20048
intro 20049
dne 20050
intro 20051
intro 20052
gen 20053
mp 20028 2141 20054
mp 102 20055 14320
intro 20056
mp 20031 19829 20057
intro 20058
mp 20034 20035 20059
intro 20060
mp 20020 20021 20061
= 8 335
imp 20063 89
all 20064
imp 20065 89
imp 20066 508
imp 469 20067
all 20068
imp 853 89
imp 20069 20070
imp 20071 89
imp 20072 89
imp 469 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
* 5 168
= 456 20079
imp 20080 89
all 20081
imp 20082 89
* 17 373
= 59 20084
imp 20085 89
all 20086
imp 20087 89
imp 4108 20088
imp 469 20089
all 20090
= 113 20079
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20091 20096
imp 20097 89
imp 20098 89
imp 20083 20099
imp 20100 89
spec 20076 19371 2141
= 456 168
imp 20103 89
all 20104
imp 20105 89
spec 476 1 2141
spec 475 6 20107
mp 469 20108 2141
spec 460 5 2141
mp 20106 20109 20110
mp 20083 2141 20111
imp 19945 89
= 70 112
imp 20114 89
all 20115
imp 20116 89
= 70 148
imp 20118 89
all 20119
imp 20120 89
imp 20117 20121
spec 489 1 2141
spec 488 5 20123
spec 20122 168 20124
imp 587 639
imp 469 20126
spec 20127 1 2141
mp 469 20128 2141
spec 491 17 17439
spec 209 168 15018
mp 4108 20131 2141
mp 20113 20132 2141
mp 526 20130 20133
mp 504 20129 20134
mp 508 20125 20135
mp 20088 2141 20136
intro 20137
= 64 20079
spec 20086 5 2141
= 9265 20084
subst 3193 1 168 2141 3195
* 1 373
= 527 20143
spec 66 168 2141
spec 20144 5 20145
subst 20141 168 1 20142 20146
mp 20139 20140 20147
intro 20148
mp 20088 2141 20149
intro 20150
mp 20113 20138 20151
intro 20152
dne 20153
intro 20154
intro 20155
gen 20156
mp 20091 2141 20157
= 8 20079
imp 20159 89
all 20160
imp 20161 89
spec 13476 1 13477
spec 15173 19371 20163
mp 121 20164 2141
spec 499 1 2141
spec 498 6 20166
mp 20106 20167 20110
mp 20162 20165 20168
mp 20095 20158 20169
intro 20170
mp 20098 20112 20171
intro 20172
mp 20101 20102 20173
intro 20174
intro 20175
mp 121 2141 2141
intro 20177
intro 20178
mp 513 2141 20179
intro 20180
dne 20181
mp 121 20176 20182
intro 20183
mp 511 2141 2141
intro 20185
intro 20186
mp 513 2141 20187
intro 20188
dne 20189
mp 511 20184 20190
intro 20191
mp 514 2141 2141
intro 20193
intro 20194
mp 516 2141 20195
intro 20196
dne 20197
mp 514 20192 20198
intro 20199
mp 516 2141 13647
intro 20201
dne 20202
mp 469 20200 20203
intro 20204
mp 517 20205 2141
mp 20078 2141 20206
intro 20207
gen 20208
mp 519 2141 20209
intro 20210
dne 20211
intro 20212
gen 20213
mp 20009 20062 20214
gen 20215
mp 522 19996 20216
intro 20217
+ 15687 1
= 20219 69
imp 20220 89
all 20221
imp 20222 89
= 25 15687
imp 20224 89
all 20225
imp 20226 89
= 113 16458
imp 20228 89
all 20229
imp 20230 89
+ 16458 1
= 20232 5
imp 20233 89
all 20234
imp 20235 89
imp 20236 121
imp 20231 20237
spec 15174 5488 15175
spec 20238 59 20239
= 5 5488
spec 15025 5488 15026
= 1 15687
refl 5488
law 20244
subst 20243 5488 5 15705 20245
mp 20241 20242 20246
mp 20227 20240 20247
= 20232 148
imp 20249 89
all 20250
imp 20251 89
imp 469 20252
imp 4775 20253
= 147 16469
imp 20255 89
all 20256
imp 20257 89
imp 108 20258
imp 4831 20259
all 20260
= 3424 112
imp 20262 89
all 20263
imp 20264 89
+ 5614 1
= 20266 148
imp 20267 89
all 20268
imp 20269 89
imp 108 20270
imp 20265 20271
all 20272
all 20273
spec 157 5 2141
spec 20274 5 20275
spec 20261 51 20276
spec 20254 1 20277
mp 5220 20278 13680
mp 469 20279 2141
mp 20223 20248 20280
intro 20281
gen 20282
gen 20283
mp 500 20218 20284
intro 20285
+ 18149 1
= 20287 18147
imp 20288 89
all 20289
imp 20290 89
= 7992 18
imp 20292 89
all 20293
imp 20294 89
imp 20295 15171
all 20296
spec 166 5 2141
spec 20297 1 20298
spec 164 51 20299
= 169 18147
imp 20301 89
all 20302
imp 20303 89
= 20287 168
imp 20305 89
all 20306
imp 20307 89
+ 16602 1
= 20309 373
imp 20310 89
all 20311
imp 20312 89
= 20309 5
imp 20314 89
all 20315
imp 20316 89
imp 11203 20317
imp 20313 20318
+ 15842 1
= 20320 17
imp 20321 89
all 20322
imp 20323 89
= 20320 5
imp 20325 89
all 20326
imp 20327 89
imp 108 20328
imp 20324 20329
all 20330
spec 125 18147 2141
spec 20331 6 20332
spec 20319 18175 20333
= 18147 6
imp 18151 20317
spec 110 18147 2141
spec 20336 6 20337
subst 19945 6 7554 18164 19947
subst 18151 7554 6 20339 18148
mp 20335 20338 20340
mp 20308 20334 20341
= 7 18147
imp 20343 89
all 20344
imp 20345 89
= 374 168
imp 20347 89
all 20348
imp 20349 89
imp 186 11203
imp 20350 20351
spec 11208 193 11209
spec 20352 18175 20353
mp 173 20354 2141
= 193 18175
imp 18174 186
spec 110 193 2141
spec 20357 18175 20358
subst 18178 18175 456 18177 18192
subst 18174 456 18175 20360 18194
mp 20356 20359 20361
mp 20346 20355 20362
mp 20304 20342 20363
mp 20291 20300 20364
intro 20365
gen 20366
gen 20367
mp 493 20286 20368
intro 20369
= 9002 572
imp 20371 89
all 20372
imp 20373 89
* 112 64
= 20375 69
spec 20372 64 2141
* 127 5609
= 20378 1
* 478 5
* 16469 17
= 20381 9265
refl 20380
law 20383
subst 20382 478 17 2141 20384
= 1 20381
spec 8988 1 8989
spec 16504 5 20387
subst 20386 20380 20375 20388 20384
subst 20379 20380 69 20385 20389
mp 20376 20377 20390
intro 20391
mp 20374 2141 20392
intro 20393
gen 20394
mp 481 2141 20395
intro 20396
dne 20397
intro 20398
gen 20399
gen 20400
gen 20401
mp 490 20370 20402
intro 20403
+ 17713 1
= 20405 69
imp 20406 89
all 20407
imp 20408 89
= 456 17713
imp 20410 89
all 20411
imp 20412 89
= 20405 5
imp 20414 89
all 20415
imp 20416 89
imp 20417 469
imp 20413 20418
spec 20043 17713 20044
spec 20419 59 20420
= 51 17713
= 51 1
imp 20423 469
spec 110 51 2141
spec 20424 17713 20425
= 1 17713
refl 17713
law 20428
subst 20427 17713 51 17728 20429
mp 20422 20426 20430
mp 20413 20421 20431
= 20405 148
imp 20433 89
all 20434
imp 20435 89
imp 469 20436
imp 716 20437
= 15231 16469
imp 20439 89
all 20440
imp 20441 89
imp 108 20442
imp 583 20443
all 20444
spec 15246 5 15247
spec 20445 51 20446
spec 20438 1 20447
mp 465 20448 2141
mp 469 20449 2141
mp 20409 20432 20450
intro 20451
intro 20452
gen 20453
gen 20454
mp 477 20404 20455
intro 20456
imp 97 460
spec 175 0 2141
spec 20458 1 20459
mp 97 20460 3157
gen 20461
mp 461 20457 20462
intro 20463
= 51 245
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 243 20469
imp 20470 89
= 51 265
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
imp 263 20476
imp 20477 89
= 51 284
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 282 20483
imp 20484 89
imp 20478 20485
imp 440 20486
all 20487
all 20488
imp 20471 89
imp 20489 20490
imp 20491 89
imp 20492 89
imp 20471 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
spec 453 51 2141
s 17713
= 237 20500
imp 20501 89
all 20502
imp 20503 89
* 1 20500
+ 20505 51
= 51 20506
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20504 20511
imp 20512 89
* 168 51
s 20514
= 7 20515
imp 20516 89
all 20517
imp 20518 89
* 1 20515
+ 20520 5
= 51 20521
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
imp 20519 20526
imp 20527 89
* 276 51
s 20529
= 275 20530
imp 20531 89
all 20532
imp 20533 89
* 1 20530
+ 20535 273
= 51 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 20534 20541
imp 20542 89
imp 20528 20543
imp 440 20544
all 20545
all 20546
imp 20513 89
imp 20547 20548
imp 20549 89
imp 20550 89
imp 20513 20551
imp 20552 89
spec 20496 51 2141
+ 236 0
= 20555 20500
spec 20502 0 2141
= 20555 1
+ 51 51
= 1 20500
= 20500 1
= 1 20559
= 20559 1
+ 51 0
s 20564
= 20565 193
refl 20565
law 20567
subst 20566 20564 51 5050 20568
addS 51 0
law 20570
subst 20563 20565 236 20569 20571
refl 20559
law 20573
subst 20562 20559 236 20572 20574
= 20500 193
refl 20500
law 20577
subst 20576 17713 51 17728 20578
subst 20561 236 20559 20575 20579
subst 20560 20500 20559 20580 20578
+ 20559 0
add0 20559
law 20583
= 20555 18180
refl 20555
law 20586
subst 20585 236 20559 20575 20587
subst 20558 20582 20559 20584 20588
subst 20558 20559 20500 20581 20589
mp 20556 20557 20590
intro 20591
mp 20504 2141 20592
* 0 20500
+ 20594 51
= 51 20595
spec 20508 0 2141
= 1 20595
= 20595 1
+ 0 51
spec 3 51 2141
= 20595 18175
= 20594 1
* 0 20559
spec 49 20559 2141
= 20594 48
refl 20594
law 20607
subst 20606 20500 20559 20580 20608
subst 20603 20604 0 20605 20609
refl 20595
law 20611
subst 20602 20594 0 20610 20612
subst 20599 20600 51 20601 20613
subst 20598 20595 51 20614 20612
mp 20596 20597 20615
intro 20616
mp 20510 20593 20617
intro 20618
mp 20513 2141 20619
mp 20547 2141 13730
mp 20513 20621 20619
intro 20622
mp 20550 20620 20623
intro 20624
mp 20553 20554 20625
intro 20626
mp 20498 20499 20627
intro 20628
mp 455 20464 20629
intro 20630
intro 3160
mp 232 2141 20632
spec 11208 1 11209
spec 17211 5 20634
mp 186 20635 2141
mp 204 20636 2141
mp 5215 13716 20637
intro 20638
dne 20639
intro 20640
mp 430 20633 20641
intro 20642
intro 20643
gen 20644
gen 20645
mp 436 20631 20646
intro 20647
imp 117 89
= 221 220
* 112 193
= 220 20651
imp 20652 4149
imp 1770 20653
= 20651 221
= 112 5
imp 20655 20656
imp 15171 20657
all 20658
spec 226 5 2141
spec 20659 17 20660
spec 20654 1 20661
imp 20070 587
spec 206 17 2141
spec 20663 5 20664
mp 20649 20665 2141
mp 598 20662 20666
* 112 6
= 1 20668
refl 220
law 20670
subst 20669 220 221 2141 20671
mp 20650 20667 20672
subst 4766 5 17 20673 5028
mp 37 2141 20674
intro 20675
= 20651 220
imp 20677 4147
imp 132 20678
* 127 193
= 20680 221
= 127 5
imp 20681 20682
imp 13473 20683
all 20684
spec 226 17 2141
spec 20685 5 20686
spec 20679 1 20687
mp 117 20688 2141
mp 222 20689 2141
mp 37 2141 20690
intro 20691
mp 20649 20676 20692
intro 20693
dne 20694
intro 20695
gen 20696
gen 20697
gen 20698
mp 230 20648 20699
intro 20700
= 19371 0
= 127 128
= 1 5315
refl 5258
law 20705
subst 20704 5258 112 16609 20706
subst 20703 0 1 3196 20707
subst 5600 113 17 2141 20708
intro 20709
= 19941 0
= 9254 0
imp 20712 191
spec 218 64 2141
spec 20713 1 20714
+ 5609 5
= 20716 1
= 1 20079
mulS 1 5
law 20719
refl 19371
law 20721
subst 20718 19371 19941 20720 20722
subst 20717 19371 0 2141 20723
mp 20711 20715 20724
mp 191 20710 20725
intro 20726
+ 20668 19371
+ 20668 0
= 20728 20729
+ 1 20079
= 20731 18180
= 20079 0
imp 20732 20733
+ 1 20084
= 20735 13
= 20084 5
imp 20736 20737
all 20738
spec 46 19371 2141
spec 20739 0 20740
spec 20734 20668 20741
* 127 168
+ 20743 20079
= 20744 1
* 113 6
* 7991 168
= 20747 1
* 17 6
* 112 168
= 20750 1
+ 20743 0
= 1 20752
add0 20668
law 20754
refl 20729
law 20756
subst 20753 20729 20668 20755 20757
= 1 20743
refl 20668
law 20760
subst 20759 20668 20749 2141 20761
subst 20751 20668 20729 20758 20762
* 1 168
= 20747 20764
refl 20746
law 20766
subst 20765 113 17 2141 20767
subst 20748 20749 20729 20763 20768
+ 8490 112
+ 64 20770
+ 1 20771
= 1 20747
* 13483 7554
+ 5 127
* 20775 18131
= 20776 1
+ 1 64
+ 20778 20770
+ 18406 1
+ 5 9254
= 20780 20781
spec 22 64 15634
spec 20782 20770 20783
* 1 7554
* 112 7554
+ 20785 20786
* 5 18131
* 127 18131
+ 20788 20789
= 20790 1
+ 20778 20786
+ 18406 20789
= 20793 20780
= 20789 1
+ 112 8490
spec 16060 8490 16061
+ 16458 148
* 127 51
+ 20799 146
= 20800 1
+ 112 148
+ 127 146
= 20803 128
refl 20802
law 20805
subst 20804 148 8490 16979 20806
= 20800 18715
spec 53 112 2141
refl 20798
law 20810
subst 20808 16458 112 20809 20811
subst 20801 20802 20796 20807 20812
* 127 456
+ 20799 9002
= 20814 20815
spec 18483 51 18484
spec 20816 5 20817
subst 20795 20798 20796 20813 20818
subst 20795 20796 20770 20797 20819
refl 20792
law 20821
subst 20794 20786 20770 20820 20822
+ 1 20789
= 20790 20824
= 20788 1
+ 52 64
+ 5488 5609
+ 1 5609
= 20828 20829
refl 20827
law 20831
subst 20830 52 1 5491 20832
spec 15747 5 15748
subst 20826 20827 20778 20833 20834
refl 20787
law 20836
subst 20825 20785 20778 20835 20837
subst 20791 20792 20779 20823 20838
* 20775 1
+ 59 9002
= 20840 20841
spec 79 112 15758
spec 20842 7554 20843
subst 20777 20787 20779 20839 20844
subst 20777 20779 20772 20784 20845
* 13483 6
* 20775 168
= 20848 20840
refl 20847
law 20850
subst 20849 6 7554 18164 20851
spec 16060 1 16061
subst 20765 113 13483 20853 20767
subst 20748 20847 20774 20852 20854
subst 20748 20774 20772 20846 20855
subst 20773 20746 20772 20856 20767
+ 20770 20778
+ 8536 127
+ 20859 18406
= 20860 1
+ 64 112
+ 1 20862
+ 8490 20863
+ 5609 127
+ 5 20865
+ 8536 20866
= 20867 1
+ 8490 20862
+ 1 20869
+ 8536 20865
+ 5 20871
= 20872 8
+ 8536 9254
+ 5609 17591
= 20874 20875
spec 18607 64 18608
spec 20876 112 20877
refl 20870
law 20879
subst 20873 20869 20771 20878 20880
spec 18607 1 18608
spec 17593 20862 20882
subst 20868 20870 20772 20881 20883
+ 112 20778
+ 8490 20885
+ 127 18406
+ 8536 20887
= 20888 17591
= 20887 1
+ 112 64
+ 1 20891
+ 127 5609
+ 5 20893
= 20894 8
spec 16060 64 16061
refl 20892
law 20897
subst 20895 20891 20862 20896 20898
spec 16081 64 16082
subst 20890 20892 20863 20899 20900
refl 20886
law 20902
subst 20889 20885 20863 20901 20903
+ 20859 1
+ 8536 128
= 20905 20906
+ 8492 5
+ 20908 1
= 20909 18603
all 20910
spec 23 8490 2141
spec 20911 112 20912
spec 20907 20778 20913
subst 20861 20886 20864 20904 20914
subst 20861 20864 20772 20884 20915
+ 20770 19371
+ 20859 20079
= 20918 20905
= 20079 1
= 20079 59
subst 20921 6 7554 18164 20722
subst 20920 20785 20778 20835 20922
refl 20917
law 20924
subst 20919 19371 20778 20923 20925
= 20744 20731
= 20743 1
= 20743 9002
subst 20929 6 7554 18164 20761
subst 20928 20786 20770 20820 20930
refl 20728
law 20932
subst 20927 20668 20770 20931 20933
subst 20745 20917 20858 20926 20934
subst 20745 20858 20772 20916 20935
subst 20745 20772 20746 20857 20936
subst 20745 20746 20729 20769 20937
mp 20730 20742 20938
mp 20702 20727 20939
mp 4147 2141 20940
intro 20941
gen 20942
mp 116 2141 20943
intro 20944
dne 20945
intro 20946
intro 20947
gen 20948
gen 20949
gen 20950
mp 227 20701 20951
intro 20952
+ 5 193
= 20954 0
= 193 0
imp 20955 20956
imp 217 20957
all 20958
= 18180 0
imp 20960 231
ind 217
mp 20961 20962 20632
= 9 0
nz 8
law 20965
s 18
= 20967 1
+ 17 6
= 1 20969
addS 5 1
law 20971
refl 20954
law 20973
subst 20970 20954 9 20972 20974
subst 20968 20954 0 2141 20975
mp 20964 20966 20976
intro 20977
dne 20978
intro 20979
intro 20980
gen 20981
mp 20959 20963 20982
gen 20983
mp 219 20953 20984
intro 20985
spec 12640 1 12641
mp 108 20987 2141
mp 187 20988 2141
mp 186 20635 20989
mp 204 20990 2141
mp 5215 13716 20991
intro 20992
dne 20993
intro 20994
intro 20995
gen 20996
gen 20997
mp 215 20986 20998
intro 20999
spec 1763 1 2141
= 4254 1
= 1 133
refl 135
law 21004
subst 21003 135 17 2141 21005
subst 4175 17 135 21006 4177
= 4254 128
+ 51 13483
+ 112 193
+ 127 6
= 1 21011
= 21011 1
+ 112 456
+ 127 7554
= 21015 1
+ 51 113
+ 51 7991
= 21018 456
refl 21017
law 21020
subst 21019 113 13483 20853 21021
+ 127 456
+ 51 128
= 21023 21024
spec 16072 51 16073
spec 21025 1 21026
subst 21016 21017 21009 21022 21027
= 21011 128
refl 21010
law 21030
subst 21029 193 456 18194 21031
subst 21013 21014 21009 21028 21032
subst 21012 21010 21009 21033 21031
+ 16413 1
+ 15820 5
= 21036 1
+ 15820 1
= 21038 21024
spec 7558 112 7559
spec 21039 1 21040
subst 21037 21017 21009 21022 21041
= 4254 13
refl 374
law 21044
subst 21043 373 16413 16619 21045
subst 21002 21035 21009 21042 21046
subst 21002 21009 21010 21034 21047
subst 21008 193 5 18925 21048
subst 21002 135 17 21007 21049
mp 1728 21001 21050
intro 21051
mp 1765 2141 21052
intro 21053
gen 21054
mp 196 3209 21055
intro 21056
dne 21057
mp 1731 2141 21058
intro 21059
= 112 113
= 1 5258
refl 5250
law 21063
subst 21062 5250 17 18553 21064
subst 21061 0 1 3196 21065
subst 4151 25 5 2141 21066
mp 37 2141 21067
intro 21068
dne 21069
mp 1731 2141 21070
intro 21071
mp 192 21060 21072
intro 21073
dne 21074
mp 1731 2141 21075
intro 21076
gen 21077
mp 107 2141 21078
intro 21079
dne 21080
intro 21081
intro 21082
gen 21083
gen 21084
mp 211 21000 21085
intro 21086
imp 1314 4042
all 21088
imp 206 21089
all 21090
imp 97 89
imp 21092 3124
all 21093
ind 206
mp 97 2141 3157
intro 21096
dne 21097
intro 21098
gen 21099
mp 21094 21095 21100
spec 175 1 2141
spec 174 17 21102
spec 20663 1 2141
= 336 6
imp 21105 89
all 21106
imp 21107 89
imp 853 21108
spec 175 17 2141
spec 21109 1 21110
mp 121 21111 2141
subst 4156 193 5 18925 21112
mp 1731 2141 21113
intro 21114
mp 512 21104 21115
mp 504 21103 21116
subst 20066 193 5 18925 21117
mp 3012 2141 21118
intro 21119
gen 21120
mp 196 3209 21121
intro 21122
dne 21123
mp 4042 2141 21124
intro 21125
spec 97 6 2141
subst 4108 0 1 3196 21127
mp 4042 2141 21128
intro 21129
mp 192 21126 21130
intro 21131
dne 21132
intro 21133
gen 21134
intro 21135
gen 21136
mp 21091 21101 21137
mp 207 21087 21138
intro 21139
imp 20956 89
= 6 193
imp 21142 89
all 21143
imp 21144 89
imp 21141 21145
imp 198 21146
all 21147
imp 231 89
= 0 193
imp 21150 89
all 21151
imp 21152 89
imp 21149 21153
ind 198
mp 231 2141 3160
intro 21156
dne 21157
intro 21158
mp 21154 21155 21159
= 193 193
spec 21143 1 2141
refl 193
law 21163
mp 21161 21162 21164
intro 21165
intro 21166
intro 21167
gen 21168
mp 21148 21160 21169
mp 199 21140 21170
intro 21171
spec 110 1 2141
spec 109 5 21173
subst 4766 5 1 2141 5028
mp 3193 21174 21175
mp 204 20636 21176
mp 5215 13716 21177
intro 21178
intro 21179
gen 21180
gen 21181
mp 190 21172 21182
intro 21183
nz 1
law 21185
= 20954 5248
+ 1 6
= 21188 18180
= 6 0
imp 21189 21190
+ 1 168
= 21192 13
= 168 5
imp 21193 21194
all 21195
spec 46 193 2141
spec 21196 0 21197
spec 21191 5 21198
= 20969 1
= 1 5250
refl 5248
law 21202
subst 21201 5248 5 5483 21203
subst 18130 5 5248 21204 2141
+ 17 7554
= 21206 1
+ 17 456
= 21208 18140
spec 15915 51 15916
spec 21209 1 21210
subst 21207 7556 18127 18138 21211
= 20969 25
subst 21213 193 456 18194 20974
subst 21200 17073 18127 21212 21214
subst 21200 18127 7 18169 21215
subst 21200 7 5248 21205 21216
mp 21187 21199 21217
mp 20956 21186 21218
mp 89 2141 21219
intro 21220
gen 21221
mp 179 2141 21222
intro 21223
dne 21224
intro 21225
gen 21226
mp 182 21184 21227
intro 21228
spec 20348 1 2141
+ 373 5
= 21231 193
= 1 135
refl 25
law 21234
subst 21233 25 5 2141 21235
subst 4766 5 25 21236 5028
= 21231 1
+ 51 42
s 25
s 135
= 1 21241
= 21241 1
+ 42 51
+ 5 112
+ 21245 51
= 21246 1
+ 1 18131
spec 17074 17 17076
+ 1 18149
+ 5 16602
= 21251 8
refl 21250
law 21253
subst 21252 18149 18131 18548 21254
+ 21245 1
= 21256 15913
spec 22 17 15634
spec 21257 51 21258
subst 21247 21250 21248 21255 21259
subst 21247 21248 21239 21249 21260
s 42
= 1 21246
+ 42 0
s 21264
+ 21245 0
s 21266
= 21267 193
add0 42
law 21269
refl 21265
law 21271
subst 21268 21264 42 21270 21272
addS 42 0
law 21274
subst 21247 21265 21262 21273 21275
refl 21244
law 21277
subst 21263 21244 21262 21276 21278
= 21241 193
spec 13484 1 13485
refl 21240
law 21282
subst 21280 25 42 21281 21283
subst 21243 21262 21244 21279 21284
subst 21243 21244 21239 21261 21285
subst 21242 21240 21239 21286 21283
+ 16413 5
= 21288 1
+ 51 135
= 21290 456
refl 18140
law 21292
subst 21291 25 42 21281 21293
= 21035 21017
spec 7558 17 7559
spec 21295 1 21296
subst 21289 18140 21239 21294 21297
= 21231 13
refl 169
law 21300
subst 21299 168 18131 18563 21301
subst 21238 18139 21239 21298 21302
subst 21238 21239 21240 21287 21303
subst 21232 25 5 21237 21304
mp 170 21230 21305
intro 21306
mp 20350 2141 21307
intro 21308
gen 21309
mp 107 2141 21310
intro 21311
dne 21312
intro 21313
gen 21314
gen 21315
mp 176 21229 21316
intro 21317
spec 130 1 2141
+ 113 5
= 21320 18
= 7992 113
= 7991 112
imp 21322 21323
= 13179 8
= 13178 5
imp 21325 21326
all 21327
spec 40 113 2141
spec 21328 17 21329
spec 21324 5 21330
+ 7991 17
= 21332 1
+ 1 21245
+ 133 5
= 1 21335
= 21335 1
+ 17 127
+ 21338 5
= 21339 1
+ 5 13483
spec 32 112 15931
+ 17 7991
= 21343 25
refl 15913
law 21345
subst 21344 113 13483 20853 21346
+ 21338 1
+ 17 128
= 21348 21349
spec 15593 112 15594
spec 21350 1 21351
subst 21340 15913 21341 21347 21352
subst 21340 21341 21334 21342 21353
= 21335 13
spec 16060 5 16061
refl 159
law 21357
subst 21355 135 21245 21356 21358
subst 21337 21256 21334 21354 21359
subst 21336 159 21334 21360 21358
+ 13483 5
+ 20775 17
= 21363 1
+ 1 135
+ 5 133
= 21366 8
refl 21365
law 21368
subst 21367 135 21245 21356 21369
+ 20775 1
= 21371 16080
spec 22 112 15634
spec 21372 5 21373
subst 21364 21365 21334 21370 21374
= 21332 42
refl 21320
law 21377
subst 21376 113 13483 20853 21378
subst 21333 21362 21334 21375 21379
subst 21333 21334 159 21361 21380
subst 21333 159 18 2141 21381
mp 21321 21331 21382
mp 114 21319 21383
intro 21384
mp 132 2141 21385
intro 21386
gen 21387
mp 162 2141 21388
intro 21389
dne 21390
intro 21391
gen 21392
gen 21393
gen 21394
mp 167 21318 21395
intro 21396
+ 2144 1
= 21398 146
imp 21399 89
all 21400
imp 21401 89
+ 8993 1
= 21403 2144
imp 21404 89
all 21405
imp 21406 89
+ 8490 9002
+ 2144 21408
= 21409 146
spec 21405 21408 2141
+ 8536 64
+ 8993 21412
= 21413 5643
= 1 15491
refl 698
law 21416
subst 21415 698 127 2141 21417
subst 10526 127 698 21418 10665
* 15491 5
+ 8536 21420
+ 8993 21421
* 15491 1
= 21422 21423
= 1 7991
refl 113
law 21426
subst 21425 113 17 2141 21427
subst 4175 17 113 21428 4177
= 21422 1
+ 8490 8492
+ 9031 21431
+ 64 21432
* 698 113
* 15491 7991
= 1 21435
= 21435 1
+ 5 234
* 21438 13483
+ 17 375
* 21440 20775
= 21441 1
+ 64 8490
+ 9031 8492
+ 21443 21444
+ 5609 8536
+ 6358 8509
+ 21446 21447
= 21448 1
+ 8490 21444
+ 64 21450
+ 8536 21447
+ 5609 21452
= 21453 9254
+ 8536 15565
+ 6358 17591
= 21455 21456
spec 18607 9031 18608
spec 21457 8492 21458
refl 21451
law 21460
subst 21454 21450 21432 21459 21461
+ 21446 1
= 21463 20875
spec 10167 8490 10168
spec 21464 21444 21465
subst 21449 21451 21433 21462 21466
* 5 13483
* 234 13483
+ 21468 21469
* 17 20775
* 375 20775
+ 21471 21472
= 21473 1
+ 21443 21469
+ 21446 21472
= 21476 21463
= 21472 1
+ 2311 2144
+ 6366 8993
= 21480 1
+ 9031 2144
+ 6358 8993
= 21483 15565
refl 21482
law 21485
subst 21484 2144 8492 8996 21486
+ 1 8993
= 21480 21488
refl 21479
law 21490
subst 21489 2311 9031 9043 21491
subst 21481 21482 21444 21487 21492
* 375 8
+ 6366 5592
= 21494 21495
spec 9118 1 9119
spec 21496 112 21497
subst 21478 21479 21444 21493 21498
refl 21475
law 21500
subst 21477 21469 21444 21499 21501
+ 1 21472
= 21473 21503
= 21471 1
+ 59 8490
+ 69 8536
= 21507 18428
refl 21506
law 21509
subst 21508 59 64 9268 21510
spec 72 112 9688
subst 21505 21506 21443 21511 21512
refl 21470
law 21514
subst 21504 21468 21443 21513 21515
subst 21474 21475 21445 21502 21516
* 21440 1
+ 70 5592
= 21518 21519
spec 9302 234 9303
spec 21520 13483 21521
subst 21442 21470 21445 21517 21522
subst 21442 21445 21433 21467 21523
* 21438 113
* 21440 7991
= 21526 21518
refl 21525
law 21528
subst 21527 113 13483 20853 21529
* 1 7991
= 21435 21531
spec 7659 5 7660
refl 21434
law 21534
subst 21532 698 21438 21533 21535
subst 21437 21525 21439 21530 21536
subst 21437 21439 21433 21524 21537
subst 21436 21434 21433 21538 21535
+ 9031 8490
+ 64 21540
+ 8492 21541
+ 6358 8536
+ 5609 21543
+ 8509 21544
= 21545 1
+ 8492 21540
+ 64 21547
+ 8509 21543
+ 5609 21549
= 21550 9254
= 21549 1
+ 8492 8490
+ 9031 21553
+ 8509 8536
+ 6358 21555
= 21556 15565
+ 8509 1
+ 1 8509
= 21558 21559
spec 15 8492 2141
spec 21560 8490 21561
refl 21554
law 21563
subst 21557 21553 21431 21562 21564
+ 8509 15565
+ 6358 21558
= 21566 21567
+ 8530 8
+ 8530 1
+ 5 21570
= 21569 21571
all 21572
spec 34 8492 2141
spec 21573 9031 21574
spec 21568 8490 21575
subst 21552 21554 21432 21565 21576
refl 21548
law 21578
subst 21551 21547 21432 21577 21579
+ 8509 9254
+ 5609 21558
= 21581 21582
spec 21573 64 21574
spec 21583 21540 21584
subst 21546 21548 21433 21580 21585
* 698 1
+ 8490 21587
+ 8492 21588
+ 8509 21421
= 21590 21558
= 21421 1
+ 64 9031
+ 8490 21593
+ 5609 6358
+ 8536 21595
= 21596 1
+ 8490 9031
+ 64 21598
+ 8536 6358
+ 5609 21600
= 21601 9254
spec 18429 9031 18430
refl 21599
law 21604
subst 21602 21598 21540 21603 21605
spec 20876 9031 20877
subst 21597 21599 21541 21606 21607
= 21421 17591
= 21420 1
* 21438 1
* 21440 5
= 21612 1
+ 59 2311
+ 69 6366
= 21615 1
+ 64 2311
+ 5609 6366
= 21618 9254
refl 21617
law 21620
subst 21619 2311 9031 9043 21621
= 21615 9702
refl 21614
law 21624
subst 21623 59 64 9268 21625
subst 21616 21617 21593 21622 21626
spec 21520 1 21521
subst 21613 21614 21593 21627 21628
= 21420 64
refl 21587
law 21631
subst 21630 698 21438 21533 21632
subst 21610 21611 21593 21629 21633
refl 21588
law 21635
subst 21609 21587 21593 21634 21636
subst 21592 21594 21541 21608 21637
refl 21589
law 21639
subst 21591 21588 21541 21638 21640
+ 1 21421
= 21422 21642
+ 2144 21588
refl 21644
law 21645
subst 21643 2144 8492 8996 21646
subst 21430 21589 21542 21641 21647
subst 21430 21542 21433 21586 21648
subst 21430 21433 21434 21539 21649
subst 21424 113 17 21429 21650
subst 21414 698 127 21419 21651
mp 21410 21411 21652
intro 21653
mp 21407 2141 21654
intro 21655
gen 21656
mp 116 2141 21657
intro 21658
dne 21659
mp 21402 2141 21660
intro 21661
gen 21662
mp 131 2141 21663
intro 21664
dne 21665
intro 21666
intro 21667
gen 21668
gen 21669
gen 21670
gen 21671
mp 158 21397 21672
intro 21673
+ 1033 1
= 21675 133
imp 21676 89
all 21677
imp 21678 89
+ 2261 1
= 21680 1033
imp 21681 89
all 21682
imp 21683 89
+ 1033 8
= 21685 133
spec 21682 8 2141
+ 2261 18
= 21688 13483
+ 15491 1
= 21688 21690
= 21688 1
+ 112 234
+ 5 21693
+ 1 21694
+ 698 113
+ 15491 7991
= 1 21697
= 21697 1
+ 21438 13483
+ 21440 20775
= 21701 1
+ 1 21693
+ 5 21703
spec 32 21693 15931
+ 234 13483
+ 5 21706
+ 375 20775
+ 17 21708
= 21709 25
= 21708 1
+ 1 1033
+ 5 2261
= 21713 8
spec 7659 112 7660
refl 21712
law 21716
subst 21714 1033 21693 21715 21717
+ 375 8
+ 5 1104
= 21719 21720
spec 7520 1 7521
spec 21721 112 21722
subst 21711 21712 21703 21718 21723
refl 21707
law 21725
subst 21710 21706 21703 21724 21726
+ 21440 1
+ 17 1104
= 21728 21729
spec 15593 234 15594
spec 21730 13483 21731
subst 21702 21707 21704 21727 21732
subst 21702 21704 21695 21705 21733
+ 21438 113
+ 21440 7991
= 21736 21728
refl 21735
law 21738
subst 21737 113 13483 20853 21739
+ 1 7991
= 21697 21741
refl 21696
law 21743
subst 21742 698 21438 21533 21744
subst 21699 21735 21700 21740 21745
subst 21699 21700 21695 21734 21746
subst 21698 21696 21695 21747 21744
+ 21693 13
+ 127 375
+ 21750 15643
= 21751 1
+ 1 21438
+ 112 21753
+ 5 21440
+ 127 21755
= 21756 1
+ 112 21438
+ 1 21758
+ 127 21440
+ 5 21760
= 21761 8
+ 127 25
= 21763 21349
spec 16072 5 16073
spec 21764 234 21765
refl 21759
law 21767
subst 21762 21758 21694 21766 21768
spec 16081 21438 16082
subst 21757 21759 21695 21769 21770
+ 234 13
+ 112 21772
+ 375 15643
+ 127 21774
= 21775 128
= 21774 1
+ 1 698
+ 5 15491
= 21779 8
refl 21778
law 21781
subst 21780 698 21438 21533 21782
spec 21721 5 21722
subst 21777 21778 21753 21783 21784
refl 21773
law 21786
subst 21776 21772 21753 21785 21787
+ 21750 1
+ 127 1104
= 21789 21790
+ 698 1
= 21792 16069
all 21793
spec 23 112 2141
spec 21794 234 21795
spec 21791 13 21796
subst 21752 21773 21754 21788 21797
subst 21752 21754 21695 21771 21798
+ 21693 8
+ 21750 18
= 21801 21789
refl 21800
law 21803
subst 21802 8 13 15873 21804
+ 1 18
= 21688 21806
refl 21685
law 21808
subst 21807 1033 21693 21715 21809
subst 21692 21800 21749 21805 21810
subst 21692 21749 21695 21799 21811
subst 21692 21695 21696 21748 21812
subst 21691 113 17 21429 21813
subst 21689 698 127 21419 21814
mp 21686 21687 21815
intro 21816
mp 21684 2141 21817
intro 21818
gen 21819
mp 116 2141 21820
intro 21821
dne 21822
mp 21679 2141 21823
intro 21824
gen 21825
mp 131 2141 21826
intro 21827
dne 21828
intro 21829
intro 21830
gen 21831
gen 21832
gen 21833
gen 21834
mp 145 21674 21835
intro 21836
= 7993 17
spec 20263 8 2141
+ 234 18
= 21840 1
= 21840 13
= 1 13178
subst 21843 7991 112 2141 13307
subst 3561 112 7991 21844 3563
+ 1 20775
+ 13178 5
= 1 21847
= 21847 1
+ 13480 5
= 21850 1
+ 5 10641
spec 32 127 15931
+ 17 698
= 21854 25
spec 10147 1 10148
refl 16080
law 21857
subst 21855 128 10641 21856 21858
+ 13480 1
+ 17 3424
= 21860 21861
spec 15593 127 15594
spec 21862 1 21863
subst 21851 16080 21852 21859 21864
subst 21851 21852 21846 21853 21865
= 21847 13
spec 10147 5 10148
refl 7992
law 21869
subst 21867 7991 20775 21868 21870
subst 21849 21371 21846 21866 21871
subst 21848 7992 21846 21872 21870
+ 127 13
+ 234 15643
= 21875 1
+ 5 13178
= 21877 8
refl 21741
law 21879
subst 21878 7991 20775 21868 21880
all 21721
spec 34 127 2141
spec 21882 1 21883
spec 16071 5 21884
subst 21876 21741 21846 21881 21885
= 21840 3424
refl 7993
law 21888
subst 21887 8 13 15873 21889
subst 21841 21874 21846 21886 21890
subst 21841 21846 7992 21873 21891
subst 21842 7991 112 21845 21892
subst 21841 113 17 21429 21893
mp 21838 21839 21894
intro 21895
mp 20265 2141 21896
intro 21897
gen 21898
mp 116 2141 21899
intro 21900
dne 21901
mp 15171 2141 21902
intro 21903
gen 21904
mp 116 2141 21905
intro 21906
dne 21907
intro 21908
intro 21909
gen 21910
gen 21911
gen 21912
mp 126 21837 21913
intro 21914
= 5248 1
spec 106 0 2141
= 5250 1
subst 21918 5 1 2141 5483
mp 21916 21917 21919
intro 21920
intro 21921
gen 21922
gen 21923
mp 111 21915 21924
intro 21925
= 18175 193
spec 100 51 2141
= 1 6
subst 21929 193 456 18194 21164
subst 18179 456 193 21930 18177
mp 21927 21928 21931
intro 21932
gen 21933
mp 103 21926 21934
intro 21935
spec 95 1 2141
spec 3 1 2141
mp 3 21937 21938
intro 21939
gen 21940
mp 98 21936 21941
intro 21942
= 18180 1
spec 90 0 2141
mp 21944 21945 18184
intro 21946
gen 21947
mp 93 21943 21948
intro 21949
* 69 193
* 17 221
= 21951 21952
imp 84 21953
all 21954
* 1 0
* 5 21956
= 404 21957
ind 84
* 69 0
= 21960 1
* 5 0
* 17 0
= 21963 70
= 1 21962
mul0 1
law 21966
refl 21956
law 21968
subst 21965 21956 0 21967 21969
refl 21962
law 21971
subst 21964 0 21956 21970 21972
= 1 21963
mul0 5
law 21975
subst 21974 21962 0 21976 21972
subst 3151 21962 21957 21973 21977
mul0 59
law 21979
subst 21961 0 21957 21978 21980
mp 21958 21959 21981
* 572 6
= 21983 1
+ 82 69
* 572 5
+ 21986 572
= 21987 1
+ 83 69
+ 18848 572
= 21990 1
+ 59 5
* 17 21992
+ 69 17
* 112 21994
= 21995 478
= 1 20749
mulS 5 1
law 21998
refl 221
law 22000
subst 21997 221 21992 21999 22001
refl 21993
law 22003
subst 21996 21992 221 22002 22004
= 1 21995
+ 69 1
* 112 22007
+ 18848 478
= 22008 22009
spec 16472 59 16473
spec 22010 5 22011
subst 22006 21993 21989 22012 22004
subst 21991 21993 21952 22005 22013
= 21987 17937
refl 21985
law 22016
subst 22015 82 83 2141 22017
subst 21988 21989 21952 22014 22018
mulS 69 1
law 22020
subst 21984 21985 21952 22019 22021
intro 22022
gen 22023
mp 21955 21982 22024
gen 22025
gen 22026
mp 87 21950 22027
intro 22028
* 6605 5
= 22030 1
* 1 18
* 5 6605
= 22033 1
+ 9265 64
+ 8490 5609
= 22036 1
+ 70 64
+ 148 5609
+ 148 1
= 22039 22040
spec 66 1 2141
spec 65 5 22042
refl 22038
law 22044
subst 22041 64 59 22043 22045
= 22036 20829
spec 65 17 22042
refl 22035
law 22049
subst 22047 9265 70 22048 22050
subst 22037 22038 77 22046 22051
* 5 113
+ 8490 59
= 22053 22054
spec 73 17 15733
spec 22055 5 22056
subst 22034 22035 77 22052 22057
* 6605 1
* 1 6605
= 22059 22060
spec 66 18 2141
spec 22061 1 22062
subst 22031 22032 77 22058 22063
gen 22064
gen 22065
gen 22066
mp 81 22029 22067
intro 22068
* 17 20954
+ 69 220
= 22070 22071
imp 72 22072
all 22073
* 5 18180
+ 59 21962
= 22075 22076
ind 72
* 17 5248
= 22079 1
= 69 1
+ 59 0
+ 69 0
= 22083 22007
refl 22082
law 22085
subst 22084 0 21962 21977 22086
= 1 22083
add0 59
law 22089
subst 22088 22082 59 22090 22086
subst 22081 22082 22076 22087 22091
= 22079 70
refl 22075
law 22094
subst 22093 18180 1 18184 22095
subst 22080 59 22076 22092 22096
mp 22077 22078 22097
* 112 20969
= 22099 1
* 17 9
* 112 20967
= 22102 1
+ 68 17
* 112 18
+ 22105 112
= 22106 1
+ 71 17
+ 572 148
+ 22109 112
= 22110 1
+ 70 17
+ 69 22112
+ 148 112
+ 572 22114
+ 572 1
= 22115 22116
mulS 17 1
law 22118
subst 20669 220 22112 22119 20671
refl 22113
law 22121
subst 22117 22112 220 22120 22122
+ 22109 1
+ 572 22040
= 22124 22125
+ 10341 5
+ 22127 1
+ 10341 8
= 22128 22129
all 22130
spec 23 69 2141
spec 22131 70 22132
spec 22126 17 22133
subst 22111 22113 22071 22123 22134
= 22106 13483
refl 22104
law 22137
subst 22136 68 71 2141 22138
subst 22107 22108 22071 22135 22139
mulS 17 8
law 22141
subst 22103 22104 22071 22140 22142
= 22099 478
refl 22070
law 22145
subst 22144 20954 9 20972 22146
subst 22100 22101 22071 22143 22147
intro 22148
gen 22149
mp 22074 22098 22150
gen 22151
gen 22152
mp 75 22069 22153
intro 22154
= 221 19707
imp 65 22156
all 22157
= 21956 48
ind 65
= 21962 1
* 0 5
= 1 22162
spec 49 1 2141
refl 48
law 22165
subst 22163 48 0 22164 22166
subst 22161 0 48 22167 21967
mp 22159 22160 22168
= 20749 1
= 21994 1
+ 64 5
= 1 12656
spec 62 1 2141
spec 61 5 22174
refl 19707
law 22176
subst 22173 19707 22172 22175 22177
= 21994 42
refl 21992
law 22180
subst 22179 59 64 2141 22181
subst 22171 22172 19707 22178 22182
subst 22170 21992 19707 22183 21999
intro 22184
gen 22185
mp 22158 22169 22186
gen 22187
mp 67 22155 22188
intro 22189
* 6 193
+ 221 193
= 22191 22192
imp 61 22193
all 22194
+ 21956 0
= 19830 22196
ind 61
= 19834 1
+ 21962 0
= 1 22200
add0 21956
law 22202
refl 22196
law 22204
subst 22201 22196 21956 22203 22205
subst 3151 21956 22196 22206 21970
subst 22199 0 22196 22207 19838
mp 22197 22198 22208
* 168 6
= 22210 1
+ 273 168
= 22212 1
+ 60 6
+ 69 5
+ 22215 168
= 22216 1
+ 60 5
s 22218
+ 22215 17
s 22220
= 22221 1
+ 21992 1
s 22223
+ 21994 5
s 22225
= 22226 1
+ 21992 193
+ 21994 6
= 22229 21188
refl 22228
law 22231
subst 22230 21992 221 22002 22232
= 1 22229
addS 21992 1
law 22235
subst 22234 22228 22224 22236 22232
subst 22227 22228 22192 22233 22237
= 22221 193
+ 22215 1
+ 22007 5
= 22240 22241
+ 668 1
+ 22116 5
= 22243 22244
all 22245
spec 29 59 2141
spec 22246 1 22247
spec 22242 5 22248
refl 22219
law 22250
subst 22239 22218 22223 22249 22251
subst 22222 22224 22192 22238 22252
addS 60 5
law 22254
subst 22217 22219 22192 22253 22255
= 22212 21192
subst 22257 58 60 2141 19954
subst 22213 22214 22192 22256 22258
mulS 6 1
law 22260
subst 22211 19952 22192 22259 22261
intro 22262
gen 22263
mp 22195 22209 22264
gen 22265
mp 63 22190 22266
intro 22267
* 51 193
= 22269 193
imp 56 22270
all 22271
* 51 0
= 22273 0
ind 56
mul0 51
law 22276
mp 22274 22275 22277
* 51 6
= 22279 1
+ 55 51
+ 238 51
= 22282 1
+ 55 0
s 22284
+ 238 0
s 22286
= 22287 1
s 55
= 239 193
refl 22289
law 22291
subst 22290 55 1 2141 22292
= 22287 193
add0 55
law 22295
refl 22285
law 22297
subst 22294 22284 55 22296 22298
subst 22288 22289 193 22293 22299
addS 55 0
law 22301
subst 22283 22285 193 22300 22302
mulS 51 1
law 22304
subst 22280 22281 193 22303 22305
intro 22306
gen 22307
mp 22272 22278 22308
mp 57 22268 22309
intro 22310
= 5488 1
+ 21956 1
+ 21962 5
= 22314 1
= 22314 13
refl 22313
law 22317
subst 22316 21956 0 21967 22318
subst 22315 2 1 21938 22319
mulS 1 0
law 22321
subst 22312 22313 1 22320 22322
gen 22323
mp 54 22311 22324
intro 22325
* 0 193
= 22327 0
imp 49 22328
all 22329
* 0 0
= 22331 0
ind 49
mul0 0
law 22334
mp 22332 22333 22335
* 0 6
= 22337 1
+ 48 0
+ 22162 0
= 22340 1
add0 48
law 22342
subst 22341 48 0 2141 22343
mulS 0 1
law 22345
subst 22338 22339 0 22344 22346
intro 22347
gen 22348
mp 22330 22336 22349
mp 50 22326 22350
intro 22351
= 113 25
imp 22353 4147
= 128 8
imp 22355 20682
all 22356
spec 40 17 2141
spec 22357 5 22358
spec 22354 1 22359
= 135 1
= 21245 1
spec 14 5 18176
subst 22362 13 8 22363 2141
subst 22361 42 8 22364 21281
mp 36 22360 22365
intro 22366
gen 22367
gen 22368
gen 22369
mp 47 22352 22370
intro 22371
+ 17 193
= 22373 20954
imp 22374 37
imp 38 22375
all 22376
= 5248 18180
imp 22378 104
ind 38
subst 21918 18180 1 18184 2141
subst 4876 5248 1 22381 21204
intro 22382
mp 22379 22380 22383
= 21240 9
inj 25 8
law 22386
+ 112 6
= 22388 1
subst 22389 20954 9 20972 2141
= 1 22388
addS 17 1
law 22392
refl 22373
law 22394
subst 22391 22373 21240 22393 22395
subst 21243 22373 9 22390 22396
mp 22385 22387 22397
mp 36 2141 22398
intro 22399
intro 22400
gen 22401
mp 22377 22384 22402
gen 22403
gen 22404
mp 41 22372 22405
intro 22406
+ 112 18
= 22408 1
+ 6605 5
= 22410 1
+ 15643 1
+ 17 112
+ 22413 1
= 22414 16332
spec 15593 17 15594
spec 22415 1 22416
= 22410 13
spec 13484 5 13485
refl 19
law 22420
subst 22418 18 15643 22419 22421
subst 22411 22412 31 22417 22422
= 1 22410
+ 6605 1
= 22425 16331
spec 7995 5 7996
spec 22426 1 22427
subst 22424 19 20 22428 22421
subst 22409 19 31 22423 22429
gen 22430
gen 22431
gen 22432
mp 35 22407 22433
intro 22434
+ 17 13
+ 135 17
= 1 22437
spec 7995 1 7996
spec 15592 5 22439
refl 26
law 22441
subst 22438 26 22436 22440 22442
= 22408 113
refl 20
law 22445
subst 22444 8 13 15873 22446
subst 22409 22436 26 22443 22447
subst 22411 20 26 22448 22428
gen 22449
gen 22450
gen 22451
mp 30 22435 22452
intro 22453
+ 18 193
+ 17 20954
= 22455 22456
imp 21 22457
all 22458
+ 8 0
+ 5 18180
= 22460 22461
ind 21
+ 18 0
= 22464 1
= 18 25
= 1 5248
refl 18180
law 22468
subst 22467 18180 1 18184 22469
subst 22466 1 18180 22470 5054
add0 8
law 22472
subst 22465 8 22461 22471 22473
mp 22462 22463 22474
+ 6605 6
= 22476 1
s 19
s 22410
= 22479 1
s 20
s 22408
= 22482 1
+ 17 9
+ 112 20967
= 22485 113
refl 22484
law 22487
subst 22486 9 20954 20975 22488
= 1 22485
addS 17 8
law 22491
subst 22490 22484 22481 22492 22488
subst 22483 22484 22456 22489 22493
= 22479 193
refl 22478
law 22496
subst 22495 19 20 2141 22497
subst 22480 22481 22456 22494 22498
addS 18 1
law 22500
subst 22477 22478 22456 22499 22501
intro 22502
gen 22503
mp 22459 22475 22504
gen 22505
gen 22506
mp 24 22454 22507
intro 22508
= 20954 18122
imp 14 22510
all 22511
= 18180 2
ind 14
= 1 11636
refl 2
law 22516
subst 22515 2 1 21938 22517
subst 21916 1 2 22518 18184
mp 22513 22514 22519
s 13
= 1 18125
spec 11 1 2141
spec 10 5 22523
subst 22522 18122 22521 22524 18196
= 20967 193
refl 9
law 22527
subst 22526 8 13 2141 22528
subst 20968 22521 18122 22525 22529
subst 21200 9 18122 22530 20972
intro 22531
gen 22532
mp 22512 22520 22533
gen 22534
mp 16 22509 22535
intro 22536
+ 6 193
s 20954
= 22538 22539
imp 10 22540
all 22541
+ 193 0
= 22543 18181
ind 10
+ 6 0
= 22546 1
subst 21142 1 18180 22470 21164
add0 193
law 22549
subst 22547 193 18181 22548 22550
mp 22544 22545 22551
+ 168 6
= 22553 1
s 7
s 18128
= 22556 1
s 9
s 20967
= 22559 193
refl 22558
law 22561
subst 22560 9 20954 20975 22562
= 22556 193
refl 22555
law 22565
subst 22564 7 9 2141 22566
subst 22557 22558 22539 22563 22567
addS 6 1
law 22569
subst 22554 22555 22539 22568 22570
intro 22571
gen 22572
mp 22542 22552 22573
gen 22574
mp 12 22537 22575
intro 22576
+ 0 193
= 22578 193
imp 3 22579
all 22580
+ 0 0
= 22582 0
ind 3
mp 22583 22584 5150
+ 0 6
= 22586 1
s 2
s 11636
= 22589 193
refl 22588
law 22591
subst 22590 2 1 2141 22592
addS 0 1
law 22594
subst 22587 22588 193 22593 22595
intro 22596
gen 22597
mp 22581 22585 22598
mp 4 22577 22599"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n2 * n4) * n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n3 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → (∃ n6 : Nat, (((n2 * n4) * n6) = n5))))))))))))) :=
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
