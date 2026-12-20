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
v n8
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 68
all 109
all 110
s 39
+ 112 3
v n6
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
+ 25 104
= 24 143
imp 144 9
all 145
imp 146 9
imp 147 68
all 148
all 149
s 32
+ 151 3
+ 75 114
s 153
* 154 5
s 155
= 152 156
imp 157 9
all 158
imp 159 9
* 3 156
+ 161 32
= 13 162
imp 163 9
all 164
imp 165 9
imp 166 9
imp 160 167
imp 168 9
imp 169 9
imp 150 170
imp 171 9
imp 172 9
imp 22 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 9
all 179
imp 180 9
* 32 13
* 182 3
= 183 5
imp 184 9
all 185
imp 186 9
imp 181 187
imp 142 188
imp 103 189
all 190
all 191
all 192
all 193
all 194"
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
+ 375 234
s 2043
+ 2044 1
= 2045 234
imp 2046 89
all 2047
imp 2048 89
imp 2049 191
+ 234 1
= 2051 2043
imp 2052 89
all 2053
imp 2054 89
+ 298 112
+ 327 298
= 2056 2057
+ 1148 1119
= 169 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 292
all 2064
all 2065
+ 1156 1035
s 2067
* 2068 5
s 2069
= 297 2070
imp 2071 89
all 2072
imp 2073 89
* 1 2070
+ 2075 234
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
imp 2083 89
imp 2066 2084
imp 2085 89
imp 2086 89
imp 252 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
= 336 1478
imp 2096 89
all 2097
imp 2098 89
+ 1483 127
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 1475 2108
imp 2109 89
imp 2110 89
imp 252 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 1618
imp 2120 89
imp 2121 89
imp 2095 2122
imp 2123 89
imp 2124 89
imp 2058 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2055 2139
imp 2140 89
imp 2050 2141
imp 2142 89
imp 2143 89
all 2144
+ 337 375
s 2146
+ 2147 1
= 2148 17
imp 2149 89
all 2150
imp 2151 89
imp 2152 191
= 25 2146
imp 2154 89
all 2155
imp 2156 89
+ 253 327
= 1033 2158
+ 1111 1148
= 169 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 292
all 2165
all 2166
+ 1119 1156
s 2168
* 2169 5
s 2170
= 297 2171
imp 2172 89
all 2173
imp 2174 89
* 1 2171
+ 2176 234
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2184 89
imp 2167 2185
imp 2186 89
imp 2187 89
imp 252 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 1735
imp 2197 89
imp 2198 89
imp 2159 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2157 2213
imp 2214 89
imp 2153 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
hyp
spec 2041 233 2221
spec 2220 112 2222
* 127 112
* 2224 1
= 2225 17
imp 2226 89
all 2227
imp 2228 89
* 572 1
= 2230 5
spec 2227 1 2221
* 2224 5
= 2233 1
* 17 112
* 2235 1
+ 376 1
= 2237 301
imp 2238 89
all 2239
imp 2240 89
+ 306 375
= 17 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 2249 89
imp 295 2250
imp 2251 89
imp 2252 89
imp 252 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
= 169 2158
imp 2262 89
all 2263
imp 2264 89
imp 2265 292
all 2266
all 2267
+ 298 337
s 2269
* 2270 5
s 2271
= 336 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 127
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 2268 2286
imp 2287 89
imp 2288 89
imp 252 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
+ 127 234
= 2298 1686
= 2148 375
imp 2300 89
all 2301
imp 2302 89
imp 2303 1461
= 1104 2146
imp 2305 89
all 2306
imp 2307 89
= 1109 2158
imp 1184 1544
imp 2310 89
imp 2311 89
imp 2196 2312
imp 2313 89
imp 2314 89
imp 2309 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2308 2329
imp 2330 89
imp 2304 2331
imp 2332 89
+ 234 375
= 2334 2043
+ 1035 253
= 169 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 292
all 2341
all 2342
s 2057
* 2344 5
s 2345
= 297 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 234
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2359 89
imp 2343 2360
imp 2361 89
imp 2362 89
imp 252 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
= 374 1045
imp 2372 89
all 2373
imp 2374 89
+ 1050 112
= 17 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2375 2381
imp 2382 89
imp 2383 89
imp 1042 2384
imp 2385 89
imp 2386 89
imp 252 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
* 478 5
= 2396 17
imp 2395 2397
imp 2261 2398
imp 2371 2399
imp 2335 2400
imp 2333 2401
+ 2270 1
= 2403 337
imp 2404 89
all 2405
imp 2406 89
= 17 0
imp 2407 2408
+ 337 1
= 2410 2269
imp 2411 89
all 2412
imp 2413 89
+ 253 112
= 2415 2336
v n16
+ 2417 1111
= 169 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 292
all 2423
all 2424
s 2059
* 2426 5
s 2427
= 297 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 234
= 17 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2425 2442
imp 2443 89
imp 2444 89
imp 252 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 336 1122
imp 2454 89
all 2455
imp 2456 89
+ 1127 127
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 89
imp 1118 2466
imp 2467 89
imp 2468 89
imp 252 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
* 59 375
= 2478 17
imp 2479 89
imp 403 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 2453 2486
imp 2487 89
imp 2488 89
imp 2416 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2414 2503
imp 2504 89
imp 2409 2505
imp 2506 89
+ 375 337
= 2508 2146
= 169 2067
imp 2510 89
all 2511
imp 2512 89
imp 2513 292
all 2514
all 2515
s 2158
* 2517 5
s 2518
= 2237 2519
imp 2520 89
all 2521
imp 2522 89
* 1 2519
+ 2524 375
= 17 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2523 2530
imp 2531 89
imp 2532 89
imp 2516 2533
imp 2534 89
imp 2535 89
imp 252 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 374 1513
imp 2545 89
all 2546
imp 2547 89
+ 1518 112
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1510 2557
imp 2558 89
imp 2559 89
imp 252 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
* 59 17
= 2569 112
imp 2568 2570
imp 1820 2571
imp 2544 2572
imp 2509 2573
imp 2507 2574
all 2575
+ 2344 1
= 2577 298
imp 2578 89
all 2579
imp 2580 89
= 112 0
imp 2581 2582
+ 298 1
= 2584 2057
imp 2585 89
all 2586
imp 2587 89
+ 1035 112
= 2589 2067
v n17
+ 2591 2417
= 169 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 292
all 2597
all 2598
s 2160
* 2600 5
s 2601
= 297 2602
imp 2603 89
all 2604
imp 2605 89
* 1 2602
+ 2607 234
= 17 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2606 2613
imp 2614 89
imp 2615 89
imp 2599 2616
imp 2617 89
imp 2618 89
imp 252 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
= 169 2417
imp 2628 89
all 2629
imp 2630 89
imp 2631 292
all 2632
all 2633
s 1148
* 2635 5
s 2636
= 336 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 127
= 17 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 89
imp 2634 2651
imp 2652 89
imp 2653 89
imp 252 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
* 59 337
= 2663 17
imp 2664 89
imp 403 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2670 89
imp 2627 2671
imp 2672 89
imp 2673 89
imp 2590 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2588 2688
imp 2689 89
imp 2583 2690
imp 2691 89
+ 337 298
= 2693 2269
= 169 2168
imp 2695 89
all 2696
imp 2697 89
imp 2698 292
all 2699
all 2700
s 2336
* 2702 5
s 2703
= 297 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 234
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 252 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
= 374 1478
imp 2730 89
all 2731
imp 2732 89
+ 1483 112
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 89
imp 1475 2742
imp 2743 89
imp 2744 89
imp 252 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
* 59 112
= 2754 17
imp 2753 2755
imp 1538 2756
imp 2729 2757
imp 2694 2758
imp 2692 2759
all 2760
all 2761
+ 2517 1
= 2763 327
imp 2764 89
all 2765
imp 2766 89
imp 2767 1102
+ 327 1
= 2769 2158
imp 2770 89
all 2771
imp 2772 89
+ 1156 112
= 2774 2168
v n18
+ 2776 2591
= 169 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 292
all 2782
all 2783
s 2418
* 2785 5
s 2786
= 297 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 234
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2784 2801
imp 2802 89
imp 2803 89
imp 252 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 169 2591
imp 2813 89
all 2814
imp 2815 89
imp 2816 292
all 2817
all 2818
s 1111
* 2820 5
s 2821
= 336 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 127
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 89
imp 2819 2836
imp 2837 89
imp 2838 89
imp 252 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 1190
imp 2848 89
imp 2849 89
imp 2812 2850
imp 2851 89
imp 2852 89
imp 2775 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2773 2867
imp 2868 89
imp 2768 2869
imp 2870 89
imp 2119 1443
imp 2095 2872
imp 2058 2873
imp 2871 2874
all 2875
all 2876
all 2877
+ 2702 1
= 2879 253
imp 2880 89
all 2881
imp 2882 89
imp 2883 1102
+ 253 1
= 2885 2336
imp 2886 89
all 2887
imp 2888 89
+ 1119 112
= 2890 2059
v n19
+ 2892 2776
= 169 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 292
all 2898
all 2899
s 2592
* 2901 5
s 2902
= 297 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 234
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2900 2917
imp 2918 89
imp 2919 89
imp 252 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
= 169 2776
imp 2929 89
all 2930
imp 2931 89
imp 2932 292
all 2933
all 2934
s 2417
* 2936 5
s 2937
= 336 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 127
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2935 2952
imp 2953 89
imp 2954 89
imp 252 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 1190
imp 2964 89
imp 2965 89
imp 2928 2966
imp 2967 89
imp 2968 89
imp 2891 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2889 2983
imp 2984 89
imp 2884 2985
imp 2986 89
imp 1184 1443
imp 2196 2988
imp 2309 2989
imp 2987 2990
all 2991
all 2992
all 2993
all 2994
+ 2068 1
= 2996 375
imp 2997 89
all 2998
imp 2999 89
imp 3000 1102
= 1104 2067
imp 3002 89
all 3003
imp 3004 89
= 1109 2160
v n20
+ 3007 2892
= 169 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 292
all 3013
all 3014
s 2777
* 3016 5
s 3017
= 297 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 234
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 89
imp 3015 3032
imp 3033 89
imp 3034 89
imp 252 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 1193
imp 3044 89
imp 3045 89
imp 3006 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3005 3060
imp 3061 89
imp 3001 3062
imp 3063 89
= 1033 2336
imp 2453 1444
imp 3065 3066
imp 3064 3067
all 3068
all 3069
all 3070
all 3071
all 3072
spec 1453 1686 2221
spec 3073 127 3074
spec 2995 1 3075
spec 2878 234 3076
spec 2762 5 3077
spec 2576 17 3078
spec 2402 112 3079
mp 2143 3080 2221
= 1 2043
+ 1 375
= 1104 3083
spec 15 234 2221
spec 3084 127 3085
refl 1686
law 3087
subst 3082 1686 2298 3086 3088
mp 2299 3081 3089
mp 2297 3090 2221
mp 1258 3091 2221
mp 2261 3092 2221
* 1 2235
* 112 127
* 3095 5
= 1 3096
= 3096 1
* 1 112
* 17 3099
* 5 127
* 112 3101
= 3102 1
* 1 17
* 3104 112
* 5 112
* 3106 1
* 5 478
= 3107 3108
spec 86 1 2221
spec 85 17 3110
spec 3109 112 3111
* 70 112
* 148 127
* 1 127
= 3114 3115
= 478 3099
spec 66 17 2221
spec 3117 1 3118
refl 3113
law 3120
subst 3116 70 3104 3119 3121
= 1 3114
* 148 1
* 112 59
= 3124 3125
* 127 5
* 3127 1
* 127 59
= 3128 3129
all 3130
spec 86 17 2221
spec 3131 1 3132
spec 3126 112 3133
subst 3123 3113 3100 3134 3121
subst 3103 3113 3105 3122 3135
subst 3103 3105 3094 3112 3136
* 17 478
* 112 3127
= 3139 478
* 127 1
= 3141 3115
spec 66 112 2221
spec 3142 1 3143
refl 3138
law 3145
subst 3140 478 3099 3144 3146
* 3095 1
* 112 3141
= 3148 3149
spec 3131 112 3132
spec 3150 1 3151
subst 3098 3138 3100 3147 3152
subst 3098 3100 3094 3137 3153
refl 2236
law 3155
subst 3097 2236 3094 3154 3156
= 2233 64
spec 3142 17 3143
refl 2230
law 3160
subst 3158 572 2235 3159 3161
subst 2234 2236 3094 3154 3162
subst 2234 3094 2236 3157 3163
subst 2234 2236 5 3093 3164
mp 2231 2232 3165
intro 3166
mp 2229 2221 3167
intro 3168
gen 3169
mp 2145 2223 3170
intro 3171
dne 3172
intro 3173
intro 3174
intro 3175
gen 3176
gen 3177
gen 3178
gen 3179
gen 3180
intro 3181
s 373
+ 3183 1
= 3184 17
imp 3185 89
all 3186
imp 3187 89
imp 3188 191
= 25 373
imp 3190 89
all 3191
imp 3192 89
= 1033 376
= 297 1923
imp 3195 89
all 3196
imp 3197 89
+ 1928 234
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
imp 1920 3207
imp 3208 89
imp 3209 89
imp 252 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 1735
imp 3219 89
imp 3220 89
imp 3194 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3193 3235
imp 3236 89
imp 3189 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
all 3242
imp 2041 3243
all 3244
imp 465 191
= 25 0
imp 3247 89
all 3248
imp 3249 89
= 1033 0
= 297 239
imp 3252 89
all 3253
imp 3254 89
+ 244 234
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 89
imp 443 3264
imp 3265 89
imp 3266 89
imp 252 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 1735
imp 3276 89
imp 3277 89
imp 3251 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3250 3292
imp 3293 89
imp 3246 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
all 3299
ind 2041
imp 469 231
imp 216 89
all 3303
imp 3304 89
= 233 0
imp 3275 412
imp 3307 89
imp 3308 89
imp 3306 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3305 3323
imp 3324 89
imp 3302 3325
imp 3326 89
spec 3297 0 2221
imp 469 3327
spec 435 0 2221
spec 3329 1 3330
= 0 1
imp 3332 89
imp 3333 469
imp 97 3334
spec 210 0 2221
spec 3335 1 3336
spec 97 1 2221
mp 97 3337 3338
refl 0
law 3340
subst 191 0 1 2221 3341
mp 191 2221 3342
intro 3343
mp 3333 3339 3344
mp 469 3331 3345
mp 3327 3328 3346
intro 3347
mp 3299 2221 3348
intro 3349
imp 469 1231
imp 3275 1880
imp 3352 89
imp 3353 89
imp 3306 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3305 3368
imp 3369 89
imp 3351 3370
imp 3371 89
spec 3297 51 2221
= 1 5
refl 1
law 3375
subst 3374 1 0 2221 3376
spec 1312 0 2221
subst 3372 0 1 3377 3378
mp 3372 3373 3379
intro 3380
mp 3299 2221 3381
intro 3382
mp 192 3350 3383
intro 3384
dne 3385
gen 3386
mp 3300 3301 3387
spec 198 1 2221
mp 192 3389 2221
= 1973 112
imp 3391 89
all 3392
imp 3393 89
imp 3394 191
= 113 335
imp 3396 89
all 3397
imp 3398 89
= 1771 338
imp 2007 1848
imp 3401 89
imp 3402 89
imp 3400 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3399 3417
imp 3418 89
imp 3395 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 336 17
imp 3425 89
all 3426
imp 3427 89
imp 3428 191
= 25 127
imp 3430 89
all 3431
imp 3432 89
= 1033 337
imp 1796 1735
imp 3435 89
imp 3436 89
imp 3434 3437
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
imp 3448 89
all 3449
imp 3450 89
imp 3433 3451
imp 3452 89
imp 3429 3453
imp 3454 89
imp 3455 89
all 3456
= 297 17
imp 3458 89
all 3459
imp 3460 89
imp 3461 191
= 25 234
imp 3463 89
all 3464
imp 3465 89
= 1033 298
imp 1503 1735
imp 3468 89
imp 3469 89
imp 3467 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3466 3484
imp 3485 89
imp 3462 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
spec 3491 1 2221
= 1644 127
imp 3493 89
all 3494
imp 3495 89
imp 3496 191
= 128 296
imp 3498 89
all 3499
imp 3500 89
= 1467 299
imp 1538 1618
imp 3503 89
imp 3504 89
imp 1685 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3501 3522
imp 3523 89
imp 3497 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
= 297 373
imp 3530 89
all 3531
imp 3532 89
imp 3533 191
= 374 234
imp 3535 89
all 3536
imp 3537 89
= 1912 298
imp 1503 1951
imp 3540 89
imp 3541 89
imp 3539 3542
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
imp 3538 3556
imp 3557 89
imp 3534 3558
imp 3559 89
imp 3560 89
all 3561
= 2237 17
imp 3563 89
all 3564
imp 3565 89
imp 3566 191
= 25 375
imp 3568 89
all 3569
imp 3570 89
= 1033 327
= 297 1159
imp 3573 89
all 3574
imp 3575 89
+ 1164 234
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 3584 89
imp 1155 3585
imp 3586 89
imp 3587 89
imp 252 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 1735
imp 3597 89
imp 3598 89
imp 3572 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3571 3613
imp 3614 89
imp 3567 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
spec 3620 6 2221
s 376
+ 3622 1
= 3623 234
imp 3624 89
all 3625
imp 3626 89
imp 3627 191
= 2051 376
imp 3629 89
all 3630
imp 3631 89
= 2056 1043
= 169 2635
imp 3634 89
all 3635
imp 3636 89
imp 3637 292
all 3638
all 3639
s 1157
* 3641 5
s 3642
= 297 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 234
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
imp 252 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 2122
imp 3669 89
imp 3670 89
imp 3633 3671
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
imp 3632 3685
imp 3686 89
imp 3628 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3496 216
imp 1538 1692
imp 3694 89
imp 3695 89
imp 1685 3696
imp 3697 89
imp 3698 89
imp 3502 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3501 3713
imp 3714 89
imp 3693 3715
imp 3716 89
spec 3690 8 2221
= 3623 5
imp 3719 89
all 3720
imp 3721 89
= 18 0
imp 3722 3723
= 8 376
imp 3725 89
all 3726
imp 3727 89
= 233 1043
* 59 2043
= 3730 17
imp 3731 89
imp 403 3732
imp 3733 89
imp 3734 89
imp 365 3735
imp 3736 89
imp 3737 89
imp 3668 3738
imp 3739 89
imp 3740 89
imp 3729 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3728 3755
imp 3756 89
imp 3724 3757
imp 3758 89
= 1 127
refl 112
law 3761
subst 3760 112 168 2221 3762
= 297 112
imp 3764 89
all 3765
imp 3766 89
imp 3767 1461
= 113 234
imp 3769 89
all 3770
imp 3771 89
= 1771 298
imp 1503 1823
imp 3774 89
imp 3775 89
imp 3773 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3772 3790
imp 3791 89
imp 3768 3792
imp 3793 89
= 2237 127
imp 3795 89
all 3796
imp 3797 89
imp 3798 2408
= 128 375
imp 3800 89
all 3801
imp 3802 89
= 1467 327
imp 1538 2483
imp 3805 89
imp 3806 89
imp 3596 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3803 3824
imp 3825 89
imp 3799 3826
imp 3827 89
= 2237 335
imp 3829 89
all 3830
imp 3831 89
imp 3832 191
= 336 375
imp 3834 89
all 3835
imp 3836 89
= 1578 327
imp 3596 1621
imp 3839 89
imp 3840 89
imp 3838 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3837 3855
imp 3856 89
imp 3833 3857
imp 3858 89
= 3623 335
imp 3860 89
all 3861
imp 3862 89
imp 3863 3247
= 336 376
imp 3865 89
all 3866
imp 3867 89
= 1578 1043
+ 375 127
* 59 3870
= 3871 17
imp 3872 89
imp 403 3873
imp 3874 89
imp 3875 89
imp 1614 3876
imp 3877 89
imp 3878 89
imp 3668 3879
imp 3880 89
imp 3881 89
imp 3869 3882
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
imp 3868 3896
imp 3897 89
imp 3864 3898
imp 3899 89
imp 3859 3900
imp 3828 3901
= 1097 234
imp 3903 89
all 3904
imp 3905 89
imp 3906 1461
= 2051 337
imp 3908 89
all 3909
imp 3910 89
= 2056 253
imp 2119 1544
imp 3913 89
imp 3914 89
imp 1147 3915
imp 3916 89
imp 3917 89
imp 3912 3918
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
imp 3929 89
all 3930
imp 3931 89
imp 3911 3932
imp 3933 89
imp 3907 3934
imp 3935 89
= 1097 296
imp 3937 89
all 3938
imp 3939 89
imp 3940 191
= 297 337
imp 3942 89
all 3943
imp 3944 89
+ 299 112
= 3946 253
= 336 1660
imp 3948 89
all 3949
imp 3950 89
+ 1665 127
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 1657 3960
imp 3961 89
imp 3962 89
imp 252 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 1618
imp 3972 89
imp 3973 89
imp 1147 3974
imp 3975 89
imp 3976 89
imp 3947 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3945 3991
imp 3992 89
imp 3941 3993
imp 3994 89
s 338
+ 3996 1
= 3997 296
imp 3998 89
all 3999
imp 4000 89
imp 4001 216
= 297 338
imp 4003 89
all 4004
imp 4005 89
= 3946 1511
= 169 2820
imp 4008 89
all 4009
imp 4010 89
imp 4011 292
all 4012
all 4013
s 1120
* 4015 5
s 4016
= 297 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 234
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
imp 4030 89
imp 4014 4031
imp 4032 89
imp 4033 89
imp 252 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 3971 1692
imp 4043 89
imp 4044 89
imp 4042 4045
imp 4046 89
imp 4047 89
imp 4007 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4006 4062
imp 4063 89
imp 4002 4064
imp 4065 89
imp 3995 4066
imp 3936 4067
all 4068
+ 299 1
= 4070 112
imp 4071 89
all 4072
imp 4073 89
imp 4074 1461
= 113 298
imp 4076 89
all 4077
imp 4078 89
= 1771 1035
= 297 2637
imp 4081 89
all 4082
imp 4083 89
+ 2642 234
= 17 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
imp 4092 89
imp 2634 4093
imp 4094 89
imp 4095 89
imp 252 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 1823
imp 4105 89
imp 4106 89
imp 4080 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4079 4121
imp 4122 89
imp 4075 4123
imp 4124 89
= 4070 373
imp 4126 89
all 4127
imp 4128 89
imp 4129 191
= 374 298
imp 4131 89
all 4132
imp 4133 89
= 1912 1035
imp 4104 1951
imp 4136 89
imp 4137 89
imp 4135 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4134 4152
imp 4153 89
imp 4130 4154
imp 4155 89
s 299
+ 4157 1
= 4158 373
imp 4159 89
all 4160
imp 4161 89
imp 4162 216
= 374 299
imp 4164 89
all 4165
imp 4166 89
= 1912 1476
= 169 2936
imp 4169 89
all 4170
imp 4171 89
imp 4172 292
all 4173
all 4174
s 2635
* 4176 5
s 4177
= 297 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 234
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 89
imp 4175 4192
imp 4193 89
imp 4194 89
imp 252 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 2010
imp 4204 89
imp 4205 89
imp 4168 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4167 4220
imp 4221 89
imp 4163 4222
imp 4223 89
imp 4156 4224
imp 4125 4225
all 4226
all 4227
spec 2036 127 2221
spec 4228 17 4229
spec 4069 5 4230
spec 3902 1 4231
mp 3794 4232 2221
mp 3560 4233 2221
subst 3759 168 112 3763 4234
mp 3717 3718 4235
intro 4236
mp 3692 2221 4237
intro 4238
gen 4239
mp 3562 3621 4240
intro 4241
dne 4242
mp 3529 2221 4243
intro 4244
gen 4245
mp 3457 3492 4246
intro 4247
dne 4248
mp 3424 2221 4249
intro 4250
gen 4251
mp 196 3390 4252
intro 4253
dne 4254
mp 3242 2221 4255
intro 4256
+ 276 1
= 4258 5
imp 4259 89
all 4260
imp 4261 89
imp 4262 1231
= 8 168
imp 4264 89
all 4265
imp 4266 89
= 233 296
= 169 1511
imp 4269 89
all 4270
imp 4271 89
imp 4272 292
all 4273
all 4274
* 4157 5
s 4276
= 297 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 234
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
imp 4290 89
imp 4275 4291
imp 4292 89
imp 4293 89
imp 252 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 1880
imp 4303 89
imp 4304 89
imp 4268 4305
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
imp 4316 89
all 4317
imp 4318 89
imp 4267 4319
imp 4320 89
imp 4263 4321
imp 4322 89
spec 3240 51 2221
= 3184 5
imp 4325 89
all 4326
imp 4327 89
imp 4328 1231
= 8 373
imp 4330 89
all 4331
imp 4332 89
= 233 376
imp 3218 1880
imp 4335 89
imp 4336 89
imp 4334 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4333 4351
imp 4352 89
imp 4329 4353
imp 4354 89
spec 1312 6 2221
subst 4355 0 1 3377 4356
mp 4323 4324 4357
intro 4358
mp 3242 2221 4359
intro 4360
mp 192 4257 4361
intro 4362
dne 4363
gen 4364
intro 4365
gen 4366
mp 3245 3388 4367
mp 2042 3182 4368
intro 4369
imp 1765 89
= 112 17
imp 4372 89
= 17 112
imp 4374 89
= 112 1
imp 4376 89
= 336 5
imp 4378 89
all 4379
imp 4380 89
imp 4377 4381
imp 853 4382
spec 210 17 2221
spec 4383 112 4384
= 297 5
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
= 8 234
imp 4391 89
all 4392
imp 4393 89
imp 4390 4394
spec 1316 112 2221
spec 4395 17 4396
mp 4371 4397 2221
mp 1770 4385 4398
= 1 112
refl 17
law 4401
subst 4400 17 112 2221 4402
mp 4372 2221 4403
intro 4404
mp 4375 4399 4405
imp 1648 3723
imp 1614 3735
imp 4408 89
imp 4409 89
imp 1685 4410
imp 4411 89
imp 4412 89
imp 1650 4413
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
imp 4424 89
all 4425
imp 4426 89
imp 785 4427
imp 4428 89
imp 4407 4429
imp 4430 89
imp 1572 1461
imp 1614 1544
imp 4433 89
imp 4434 89
imp 1503 4435
imp 4436 89
imp 4437 89
imp 1579 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 1577 4452
imp 4453 89
imp 4432 4454
imp 4455 89
imp 1460 2408
imp 1503 3807
imp 4458 89
imp 4459 89
imp 1468 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 1466 4474
imp 4475 89
imp 4457 4476
imp 4477 89
+ 335 5
= 4479 234
= 2237 234
imp 4481 89
all 4482
imp 4483 89
imp 4484 2582
= 2051 375
imp 4486 89
all 4487
imp 4488 89
= 2056 327
imp 2119 2668
imp 4491 89
imp 4492 89
imp 3596 4493
imp 4494 89
imp 4495 89
imp 4490 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4489 4510
imp 4511 89
imp 4485 4512
imp 4513 89
= 2237 296
imp 4515 89
all 4516
imp 4517 89
imp 4518 191
= 297 375
imp 4520 89
all 4521
imp 4522 89
= 3946 327
imp 3596 3974
imp 4525 89
imp 4526 89
imp 4524 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4523 4541
imp 4542 89
imp 4519 4543
imp 4544 89
= 3623 296
imp 4546 89
all 4547
imp 4548 89
= 113 0
imp 4549 4550
= 297 376
imp 4552 89
all 4553
imp 4554 89
= 3946 1043
+ 337 127
* 59 4557
= 4558 17
imp 4559 89
imp 403 4560
imp 4561 89
imp 4562 89
imp 3971 4563
imp 4564 89
imp 4565 89
imp 3668 4566
imp 4567 89
imp 4568 89
imp 4556 4569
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
imp 4580 89
all 4581
imp 4582 89
imp 4555 4583
imp 4584 89
imp 4551 4585
imp 4586 89
imp 4545 4587
imp 4514 4588
imp 4480 4589
+ 296 17
= 4591 375
imp 1101 1461
imp 1147 2312
imp 4594 89
imp 4595 89
imp 1110 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 1108 4610
imp 4611 89
imp 4593 4612
imp 4613 89
= 1097 376
imp 4615 89
all 4616
imp 4617 89
imp 4618 191
= 2237 337
imp 4620 89
all 4621
imp 4622 89
+ 1043 112
= 4624 253
= 336 3643
imp 4626 89
all 4627
imp 4628 89
+ 3648 127
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
imp 3640 4638
imp 4639 89
imp 4640 89
imp 252 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 1618
imp 4650 89
imp 4651 89
imp 1147 4652
imp 4653 89
imp 4654 89
imp 4625 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4623 4669
imp 4670 89
imp 4619 4671
imp 4672 89
= 3997 376
imp 4674 89
all 4675
imp 4676 89
imp 4677 216
= 2237 338
imp 4679 89
all 4680
imp 4681 89
= 4624 1511
imp 4649 1692
imp 4684 89
imp 4685 89
imp 4042 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4682 4703
imp 4704 89
imp 4678 4705
imp 4706 89
imp 4673 4707
imp 4614 4708
imp 4592 4709
all 4710
+ 376 17
= 4712 337
= 4070 337
imp 4714 89
all 4715
imp 4716 89
imp 4717 1461
= 2410 298
imp 4719 89
all 4720
imp 4721 89
= 2415 1035
imp 2477 1544
imp 4724 89
imp 4725 89
imp 4104 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4722 4743
imp 4744 89
imp 4718 4745
imp 4746 89
= 4070 338
imp 4748 89
all 4749
imp 4750 89
imp 4751 191
= 1097 298
imp 4753 89
all 4754
imp 4755 89
+ 1511 112
= 4757 1035
= 336 4017
imp 4759 89
all 4760
imp 4761 89
+ 4022 127
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4762 4768
imp 4769 89
imp 4770 89
imp 4014 4771
imp 4772 89
imp 4773 89
imp 252 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 1618
imp 4783 89
imp 4784 89
imp 4104 4785
imp 4786 89
imp 4787 89
imp 4758 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4756 4802
imp 4803 89
imp 4752 4804
imp 4805 89
= 4158 338
imp 4807 89
all 4808
imp 4809 89
imp 4810 216
= 1097 299
imp 4812 89
all 4813
imp 4814 89
= 4757 1476
imp 4782 1692
imp 4817 89
imp 4818 89
imp 4203 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
all 4825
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
imp 4815 4836
imp 4837 89
imp 4811 4838
imp 4839 89
imp 4806 4840
imp 4747 4841
imp 4713 4842
all 4843
all 4844
= 1455 298
+ 1043 1
= 4847 127
imp 4848 89
all 4849
imp 4850 89
imp 4851 1461
= 128 327
imp 4853 89
all 4854
imp 4855 89
= 1467 1156
= 297 2822
imp 4858 89
all 4859
imp 4860 89
+ 2827 234
= 17 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 89
imp 2819 4870
imp 4871 89
imp 4872 89
imp 252 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 1547
imp 4882 89
imp 4883 89
imp 4857 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4856 4898
imp 4899 89
imp 4852 4900
imp 4901 89
= 4847 335
imp 4903 89
all 4904
imp 4905 89
imp 4906 191
= 336 327
imp 4908 89
all 4909
imp 4910 89
= 1578 1156
imp 4881 1621
imp 4913 89
imp 4914 89
imp 4912 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4911 4929
imp 4930 89
imp 4907 4931
imp 4932 89
+ 1921 1
= 4934 335
imp 4935 89
all 4936
imp 4937 89
imp 4938 216
= 336 1043
imp 4940 89
all 4941
imp 4942 89
= 1578 1157
s 2591
= 169 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 292
all 4950
all 4951
s 2820
* 4953 5
s 4954
= 297 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 234
= 17 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 89
imp 4952 4969
imp 4970 89
imp 4971 89
imp 252 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 1695
imp 4981 89
imp 4982 89
imp 4944 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4943 4997
imp 4998 89
imp 4939 4999
imp 5000 89
imp 4933 5001
imp 4902 5002
imp 4846 5003
all 5004
all 5005
all 5006
spec 1723 127 2221
spec 5007 112 5008
spec 4845 1 5009
spec 4711 17 5010
spec 4590 5 5011
mp 1908 5012 2221
mp 4478 5013 2221
mp 4456 5014 2221
mp 4431 2221 5015
intro 5016
gen 5017
mp 1910 4406 5018
intro 5019
dne 5020
mp 2031 2221 5021
intro 5022
imp 1648 191
imp 1685 1621
imp 5025 89
imp 5026 89
imp 1650 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 785 5041
imp 5042 89
imp 5024 5043
imp 5044 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 5049 89
all 5050
imp 5051 89
imp 5052 1231
= 113 112
imp 5054 89
all 5055
imp 5056 89
= 1771 375
imp 1820 1288
imp 5059 89
imp 5060 89
imp 1070 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5057 5078
imp 5079 89
imp 5053 5080
imp 5081 89
imp 5052 1461
imp 1070 1823
imp 5084 89
imp 5085 89
imp 5058 5086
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
imp 5097 89
all 5098
imp 5099 89
imp 5057 5100
imp 5101 89
imp 5083 5102
imp 5103 89
= 336 127
imp 5105 89
all 5106
imp 5107 89
imp 5108 2408
= 128 127
imp 5110 89
all 5111
imp 5112 89
= 1467 337
imp 1796 3807
imp 5115 89
imp 5116 89
imp 5114 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5113 5131
imp 5132 89
imp 5109 5133
imp 5134 89
imp 5108 191
imp 1796 3505
imp 5137 89
imp 5138 89
imp 5114 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5113 5153
imp 5154 89
imp 5136 5155
imp 5156 89
= 17 1
imp 5157 5158
imp 5135 5159
= 297 234
imp 5161 89
all 5162
imp 5163 89
imp 5164 1461
= 2051 234
imp 5166 89
all 5167
imp 5168 89
= 2056 298
imp 1503 3915
imp 5171 89
imp 5172 89
imp 5170 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5169 5187
imp 5188 89
imp 5165 5189
imp 5190 89
imp 5164 191
imp 1503 2122
imp 5193 89
imp 5194 89
imp 5170 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5169 5209
imp 5210 89
imp 5192 5211
imp 5212 89
imp 5213 104
imp 5191 5214
all 5215
= 2237 112
imp 5217 89
all 5218
imp 5219 89
imp 5220 1461
= 113 375
imp 5222 89
all 5223
imp 5224 89
= 1771 327
imp 3596 1823
imp 5227 89
imp 5228 89
imp 5226 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5225 5243
imp 5244 89
imp 5221 5245
imp 5246 89
imp 5220 191
imp 3596 1848
imp 5249 89
imp 5250 89
imp 5226 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5225 5265
imp 5266 89
imp 5248 5267
imp 5268 89
imp 5269 104
imp 5247 5270
all 5271
all 5272
spec 1874 17 2221
spec 5273 17 5274
spec 5216 5 5275
spec 5160 51 5276
= 7 127
imp 5278 89
all 5279
imp 5280 89
imp 5281 2408
= 1467 127
imp 1258 3807
imp 5284 89
imp 5285 89
imp 5283 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 853 5300
imp 5301 89
imp 5282 5302
imp 5303 89
subst 5304 112 17 2221 2221
mp 5104 5277 5305
spec 1901 17 2221
mp 5082 5306 5307
refl 5
law 5309
subst 5048 5 51 5308 5310
= 456 51
imp 1642 191
imp 1572 5313
imp 3617 191
imp 3566 5315
all 5316
spec 1760 112 2221
spec 5317 168 5318
spec 5314 1 5319
= 7 335
imp 5321 89
all 5322
imp 5323 89
subst 3760 112 17 2221 3762
spec 92 168 2221
subst 5324 17 112 5325 5326
mp 1906 5320 5327
mp 1972 5328 2221
subst 3374 1 0 5329 3376
add0 51
law 5331
subst 5312 0 1 5330 5332
subst 5047 51 5 5311 5333
refl 8
law 5335
subst 5046 8 51 5334 5336
imp 5324 1231
= 1578 127
imp 1614 1288
imp 5340 89
imp 5341 89
imp 1258 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 4381 5359
imp 5360 89
imp 5338 5361
imp 5362 89
= 373 193
refl 168
law 5365
subst 5364 17 112 5325 5366
spec 1901 168 2221
subst 5363 168 373 5367 5368
subst 5045 51 8 5337 5369
mp 2031 2221 5370
intro 5371
mp 4373 5023 5372
intro 5373
dne 5374
mp 2031 2221 5375
intro 5376
= 13 0
imp 1460 191
imp 1503 3505
imp 5380 89
imp 5381 89
imp 1468 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 1466 5396
imp 5397 89
imp 5379 5398
imp 5399 89
imp 5400 191
imp 1460 5401
spec 5317 17 5318
spec 5402 5 5403
mp 1765 5404 2221
mp 1844 5405 2221
subst 5048 5 0 5406 5310
= 2 0
= 113 373
imp 5409 89
all 5410
imp 5411 89
imp 853 4389
imp 1460 5413
= 2237 5
imp 5415 89
all 5416
imp 5417 89
imp 108 5418
imp 3566 5419
all 5420
spec 125 373 2221
spec 5421 17 5422
spec 5414 168 5423
mp 1765 5424 2221
spec 102 17 2221
mp 5412 5425 5426
mp 1906 5320 5427
mp 1972 5428 2221
subst 3374 1 0 5429 3376
add0 0
law 5431
subst 5408 0 1 5430 5432
subst 5378 0 5 5407 5433
subst 5046 8 0 5434 5336
= 1644 5
imp 5436 89
all 5437
imp 5438 89
imp 5439 231
= 8 296
imp 5441 89
all 5442
imp 5443 89
= 233 299
imp 1685 412
imp 5446 89
imp 5447 89
imp 5445 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5444 5462
imp 5463 89
imp 5440 5464
imp 5465 89
imp 5439 5466
spec 435 373 2221
spec 5467 168 5468
= 1644 6
imp 5470 89
all 5471
imp 5472 89
imp 4389 5473
spec 175 373 2221
spec 5474 17 5475
mp 1765 5476 2221
mp 1977 5469 5477
subst 5045 0 8 5435 5478
mp 2031 2221 5479
intro 5480
mp 4371 5377 5481
intro 5482
dne 5483
intro 5484
intro 5485
gen 5486
gen 5487
gen 5488
gen 5489
mp 2037 4370 5490
intro 5491
spec 1031 1 2221
= 169 17
imp 5494 89
all 5495
imp 5496 89
imp 5497 1231
= 25 17
imp 5499 89
all 5500
imp 5501 89
= 1033 234
imp 1094 1288
imp 5504 89
imp 5505 89
imp 326 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5502 5523
imp 5524 89
imp 5498 5525
imp 5526 89
* 52 51
= 5528 1
+ 5 0
= 5530 5
+ 17 0
= 5532 17
= 1283 5
imp 5534 5082
imp 1341 5535
imp 1437 5536
imp 1437 5537
imp 5533 5538
+ 112 0
= 5540 112
= 297 378
imp 5542 89
all 5543
imp 5544 89
+ 383 234
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5545 5551
imp 5552 89
imp 5553 89
imp 372 5554
imp 5555 89
imp 5556 89
imp 252 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
= 336 378
imp 5566 89
all 5567
imp 5568 89
+ 383 127
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 372 5578
imp 5579 89
imp 5580 89
imp 252 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5108 1231
imp 1538 1288
imp 5591 89
imp 5592 89
imp 1796 5593
imp 5594 89
imp 5595 89
imp 5114 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5113 5610
imp 5611 89
imp 5590 5612
imp 5613 89
imp 1284 5614
imp 1341 5615
imp 5589 5616
imp 5565 5617
imp 5541 5618
all 5619
+ 127 0
= 5621 127
imp 5164 1231
imp 2119 1288
imp 5624 89
imp 5625 89
imp 1503 5626
imp 5627 89
imp 5628 89
imp 5170 5629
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
imp 5169 5643
imp 5644 89
imp 5623 5645
imp 5646 89
imp 1284 5647
imp 1341 5648
imp 365 5649
imp 1258 5650
imp 5622 5651
all 5652
all 5653
= 2237 375
imp 5655 89
all 5656
imp 5657 89
imp 5658 1231
= 1104 375
imp 5660 89
all 5661
imp 5662 89
= 1109 327
imp 1184 1288
imp 5665 89
imp 5666 89
imp 3596 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5663 5684
imp 5685 89
imp 5659 5686
imp 5687 89
imp 1284 5688
imp 403 5689
imp 1094 5690
imp 326 5691
imp 5503 5692
all 5693
all 5694
all 5695
= 1097 337
imp 5697 89
all 5698
imp 5699 89
imp 5700 1102
= 2410 337
imp 5702 89
all 5703
imp 5704 89
= 2415 253
imp 2477 1190
imp 5707 89
imp 5708 89
imp 1147 5709
imp 5710 89
imp 5711 89
imp 5706 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5705 5726
imp 5727 89
imp 5701 5728
imp 5729 89
imp 1096 5730
imp 403 5731
imp 1820 5732
imp 1070 5733
imp 5058 5734
all 5735
all 5736
all 5737
all 5738
= 4070 375
imp 5740 89
all 5741
imp 5742 89
imp 5743 1102
= 1104 298
imp 5745 89
all 5746
imp 5747 89
= 1109 1035
imp 4104 1193
imp 5750 89
imp 5751 89
imp 5749 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5748 5766
imp 5767 89
imp 5744 5768
imp 5769 89
imp 1096 5770
imp 403 5771
imp 1094 5772
imp 1796 5773
imp 3434 5774
all 5775
all 5776
all 5777
all 5778
all 5779
spec 1225 5 2221
spec 5780 5 5781
spec 5739 51 5782
spec 5696 0 5783
spec 5654 1 5784
spec 5620 1 5785
spec 5539 51 5786
add0 5
law 5788
mp 5531 5787 5789
mp 987 5790 2221
mp 987 5791 2221
mp 455 5792 2221
* 5 51
* 5794 51
= 5795 1
spec 53 1 2221
= 5795 52
refl 5528
law 5799
subst 5798 52 1 5797 5800
subst 5796 52 1 5797 5801
mp 5529 5793 5802
mp 5527 2221 5803
intro 5804
gen 5805
mp 1030 5493 5806
intro 5807
dne 5808
gen 5809
mp 1902 5492 5810
intro 5811
= 374 301
imp 5813 89
all 5814
imp 5815 89
+ 306 112
= 17 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 89
imp 295 5825
imp 5826 89
imp 5827 89
imp 252 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
spec 1031 127 2221
= 127 112
imp 403 89
all 5841
spec 1031 17 2221
= 234 127
= 69 193
imp 5845 89
all 5846
= 59 0
imp 5848 89
spec 198 59 2221
= 0 59
imp 469 3333
spec 189 0 2221
spec 5852 59 5853
= 456 148
imp 5855 89
all 5856
imp 5857 89
imp 469 5858
imp 716 5859
spec 476 5 2221
spec 5860 1 5861
imp 2568 469
spec 1726 375 2221
spec 5863 5 5864
mp 1820 5865 2221
mp 465 5862 5866
= 374 340
imp 5868 89
all 5869
imp 5870 89
+ 345 112
= 17 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5871 5877
imp 5878 89
imp 5879 89
imp 334 5880
imp 5881 89
imp 5882 89
imp 252 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 469
spec 1726 112 2221
spec 5892 1 5893
mp 403 5894 2221
mp 469 5867 5895
mp 473 5854 5896
= 1 69
refl 59
law 5899
subst 5898 59 0 2221 5900
mp 5851 5897 5901
intro 5902
mp 5849 5850 5903
= 375 234
* 375 193
* 234 193
= 5906 5907
* 337 193
= 5909 5906
= 337 375
imp 5910 5911
* 298 193
= 5913 221
= 298 5
imp 5914 5915
all 5916
spec 229 375 2221
spec 5917 234 5918
spec 5912 1 5919
* 337 1
* 375 1
= 5921 5922
* 337 572
= 5924 1
* 69 375
* 234 69
* 572 337
= 5928 1
= 127 1
* 69 234
* 572 375
= 5932 1
* 17 234
* 5 5934
* 375 572
= 1 5936
= 5936 1
* 5 17
* 234 5939
* 375 2235
= 5941 1
* 234 17
* 5 5943
* 375 112
* 17 5945
= 5946 70
* 1 375
= 5922 5948
spec 66 234 2221
spec 5949 17 5950
refl 5944
law 5952
subst 5947 5943 5934 5951 5953
* 5 234
* 5955 17
* 17 375
* 5957 1
* 17 5922
= 5958 5959
all 3126
spec 86 5 2221
spec 5961 234 5962
spec 5960 17 5963
* 234 5
* 5965 17
* 375 17
* 5967 112
= 5968 3099
spec 5949 5 5950
refl 5966
law 5971
subst 5969 5965 5955 5970 5972
= 1 5968
* 5967 1
* 375 70
= 5975 5976
* 337 5
* 5978 1
* 337 59
= 5979 5980
all 5981
spec 86 234 2221
spec 5982 5 5983
spec 5977 17 5984
subst 5974 5966 5940 5985 5972
subst 5942 5966 5956 5973 5986
subst 5942 5956 5944 5964 5987
subst 5942 5944 5935 5954 5988
= 5936 5922
spec 3117 5 3118
refl 5927
law 5992
subst 5990 69 5939 5991 5993
subst 5938 5940 5935 5989 5994
subst 5937 5927 5935 5995 5993
* 5939 234
= 2236 3138
spec 5961 17 5962
spec 5998 234 5999
= 5932 5948
refl 5931
law 6002
subst 6001 69 5939 5991 6003
subst 5933 5997 5935 6000 6004
subst 5933 5935 5927 5996 6005
= 1 5932
= 2237 1478
imp 6008 89
all 6009
imp 6010 89
+ 1483 375
= 17 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
imp 6019 89
imp 1475 6020
imp 6021 89
imp 6022 89
imp 252 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
= 4557 298
= 4847 298
imp 6033 89
all 6034
imp 6035 89
= 234 0
imp 6036 6037
= 2584 327
imp 6039 89
all 6040
imp 6041 89
= 2589 1156
* 59 327
= 6044 17
imp 6045 89
imp 403 6046
imp 6047 89
imp 6048 89
imp 2662 6049
imp 6050 89
imp 6051 89
imp 4881 6052
imp 6053 89
imp 6054 89
imp 6043 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6042 6069
imp 6070 89
imp 6038 6071
imp 6072 89
+ 1511 1
= 6074 327
imp 6075 89
all 6076
imp 6077 89
= 375 0
imp 6078 6079
= 2769 253
imp 6081 89
all 6082
imp 6083 89
= 2774 1119
= 297 2938
imp 6086 89
all 6087
imp 6088 89
+ 2943 234
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 6097 89
imp 2935 6098
imp 6099 89
imp 6100 89
imp 252 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
* 59 253
= 6110 17
imp 6111 89
imp 403 6112
imp 6113 89
imp 6114 89
imp 2847 6115
imp 6116 89
imp 6117 89
imp 6109 6118
imp 6119 89
imp 6120 89
imp 6085 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6084 6135
imp 6136 89
imp 6080 6137
imp 6138 89
+ 298 234
= 6140 327
= 1097 1159
imp 6142 89
all 6143
imp 6144 89
+ 1164 337
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
imp 6153 89
imp 1155 6154
imp 6155 89
imp 6156 89
imp 252 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
* 478 375
= 6166 127
imp 5836 6167
imp 6031 6168
imp 6165 6169
imp 6141 6170
imp 6139 6171
+ 1476 1
= 6173 253
imp 6174 89
all 6175
imp 6176 89
= 337 0
imp 6177 6178
= 2885 1035
imp 6180 89
all 6181
imp 6182 89
= 2890 1148
= 169 2892
imp 6185 89
all 6186
imp 6187 89
imp 6188 292
all 6189
all 6190
* 4945 5
s 6192
= 297 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 234
= 17 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
imp 6206 89
imp 6191 6207
imp 6208 89
imp 6209 89
imp 252 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
* 59 1035
= 6219 17
imp 6220 89
imp 403 6221
imp 6222 89
imp 6223 89
imp 2963 6224
imp 6225 89
imp 6226 89
imp 6218 6227
imp 6228 89
imp 6229 89
imp 6184 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6183 6244
imp 6245 89
imp 6179 6246
imp 6247 89
+ 327 375
= 6249 253
= 4070 1122
imp 6251 89
all 6252
imp 6253 89
+ 1127 298
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
imp 6262 89
imp 1118 6263
imp 6264 89
imp 6265 89
imp 252 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
= 2663 234
imp 2395 6275
imp 1184 6276
imp 6274 6277
imp 6250 6278
imp 6248 6279
all 6280
+ 1157 1
= 6282 1035
imp 6283 89
all 6284
imp 6285 89
= 298 0
imp 6286 6287
+ 1035 1
= 6289 1156
imp 6290 89
all 6291
imp 6292 89
+ 1148 112
= 6294 1111
= 169 3007
imp 6296 89
all 6297
imp 6298 89
imp 6299 292
all 6300
all 6301
s 2776
* 6303 5
s 6304
= 297 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 234
= 17 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 6302 6319
imp 6320 89
imp 6321 89
imp 252 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
= 336 6193
imp 6331 89
all 6332
imp 6333 89
+ 6198 127
= 17 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
imp 6342 89
imp 6191 6343
imp 6344 89
imp 6345 89
imp 252 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
* 59 1156
= 6355 17
imp 6356 89
imp 403 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
imp 6362 89
imp 6330 6363
imp 6364 89
imp 6365 89
imp 6295 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6293 6380
imp 6381 89
imp 6288 6382
imp 6383 89
+ 253 337
= 6385 1035
imp 2568 1186
imp 2477 6387
imp 4104 6388
imp 6386 6389
imp 6384 6390
all 6391
all 6392
+ 1120 1
= 6394 1156
imp 6395 89
all 6396
imp 6397 89
= 327 0
imp 6398 6399
+ 1156 1
= 6401 1119
imp 6402 89
all 6403
imp 6404 89
+ 1111 112
= 6406 2417
v n21
= 169 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 292
all 6413
all 6414
s 2892
* 6416 5
s 6417
= 297 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 234
= 17 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
imp 6431 89
imp 6415 6432
imp 6433 89
imp 6434 89
imp 252 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
= 336 6305
imp 6444 89
all 6445
imp 6446 89
+ 6310 127
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
imp 6302 6456
imp 6457 89
imp 6458 89
imp 252 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
* 59 1119
= 6468 17
imp 6469 89
imp 403 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 6443 6476
imp 6477 89
imp 6478 89
imp 6407 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6405 6493
imp 6494 89
imp 6400 6495
imp 6496 89
imp 403 6045
imp 2662 6498
imp 4881 6499
imp 6043 6500
imp 6497 6501
all 6502
all 6503
all 6504
+ 2635 1
= 6506 1119
imp 6507 89
all 6508
imp 6509 89
imp 6510 1102
+ 1119 1
= 6512 1148
imp 6513 89
all 6514
imp 6515 89
+ 2417 112
= 6517 2591
v n22
= 169 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 292
all 6524
all 6525
s 3007
* 6527 5
s 6528
= 297 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 234
= 17 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
imp 6542 89
imp 6526 6543
imp 6544 89
imp 6545 89
imp 252 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
= 336 6418
imp 6555 89
all 6556
imp 6557 89
+ 6423 127
= 17 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 89
imp 6415 6567
imp 6568 89
imp 6569 89
imp 252 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 1190
imp 6579 89
imp 6580 89
imp 6554 6581
imp 6582 89
imp 6583 89
imp 6518 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6516 6598
imp 6599 89
imp 6511 6600
imp 6601 89
imp 2847 1443
imp 6109 6603
imp 6085 6604
imp 6602 6605
all 6606
all 6607
all 6608
all 6609
+ 2820 1
= 6611 375
imp 6612 89
all 6613
imp 6614 89
imp 6615 1102
= 1104 1111
imp 6617 89
all 6618
imp 6619 89
= 1109 2776
v n23
= 169 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 292
all 6627
all 6628
s 6408
* 6630 5
s 6631
= 297 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 234
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 6645 89
imp 6629 6646
imp 6647 89
imp 6648 89
imp 252 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 1193
imp 6658 89
imp 6659 89
imp 6621 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6620 6674
imp 6675 89
imp 6616 6676
imp 6677 89
= 1033 1148
imp 6218 1444
imp 6679 6680
imp 6678 6681
all 6682
all 6683
all 6684
all 6685
all 6686
spec 1453 298 2221
spec 6687 337 6688
spec 6610 234 6689
spec 6505 127 6690
spec 6393 112 6691
spec 6281 17 6692
spec 6172 5 6693
mp 6073 6694 2221
mp 6032 6695 2221
mp 6031 6696 2221
mp 1796 6697 2221
mp 365 6698 2221
subst 6007 5931 112 6699 6003
subst 5930 5931 5927 6006 6700
imp 6036 6079
imp 2662 6115
imp 6703 89
imp 6704 89
imp 4881 6705
imp 6706 89
imp 6707 89
imp 6043 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6042 6722
imp 6723 89
imp 6702 6724
imp 6725 89
imp 6078 6178
imp 2847 6224
imp 6728 89
imp 6729 89
imp 6109 6730
imp 6731 89
imp 6732 89
imp 6085 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6084 6747
imp 6748 89
imp 6727 6749
imp 6750 89
* 478 337
= 6752 127
imp 5836 6753
imp 6031 6754
imp 6165 6755
imp 6141 6756
imp 6751 6757
imp 6177 6287
imp 2963 6360
imp 6760 89
imp 6761 89
imp 6218 6762
imp 6763 89
imp 6764 89
imp 6184 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6183 6779
imp 6780 89
imp 6759 6781
imp 6782 89
= 1185 234
imp 2395 6784
imp 1184 6785
imp 6274 6786
imp 6250 6787
imp 6783 6788
all 6789
imp 6286 6399
imp 6354 6473
imp 6792 89
imp 6793 89
imp 6330 6794
imp 6795 89
imp 6796 89
imp 6295 6797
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
imp 6293 6811
imp 6812 89
imp 6791 6813
imp 6814 89
imp 2568 6045
imp 2477 6816
imp 4104 6817
imp 6386 6818
imp 6815 6819
all 6820
all 6821
= 253 0
imp 6398 6823
* 59 1148
= 6825 17
imp 6826 89
imp 403 6827
imp 6828 89
imp 6829 89
imp 6467 6830
imp 6831 89
imp 6832 89
imp 6443 6833
imp 6834 89
imp 6835 89
imp 6407 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6405 6850
imp 6851 89
imp 6824 6852
imp 6853 89
imp 403 6111
imp 2662 6855
imp 4881 6856
imp 6043 6857
imp 6854 6858
all 6859
all 6860
all 6861
spec 6610 375 6689
spec 6862 127 6863
spec 6822 112 6864
spec 6790 17 6865
spec 6758 5 6866
mp 6726 6867 2221
mp 6032 6868 2221
mp 6031 6869 2221
mp 1796 6870 2221
mp 365 6871 2221
subst 5929 112 5927 6701 6872
* 5 5957
= 1 5928
* 5939 375
spec 5998 375 5999
* 1 337
= 5928 6878
refl 5926
law 6880
subst 6879 69 5939 5991 6881
subst 5929 6876 6874 6877 6882
subst 6875 5926 6874 6883 6881
* 375 5939
* 337 2235
= 6886 1
* 5 5967
* 337 112
* 17 6889
= 6890 70
= 5921 6878
spec 66 375 2221
spec 6892 17 6893
refl 6888
law 6895
subst 6891 5967 5957 6894 6896
* 5 375
* 6898 17
* 17 337
* 6900 1
* 17 5921
= 6901 6902
spec 5961 375 5962
spec 6903 17 6904
* 375 5
* 6906 17
* 337 17
* 6908 112
= 6909 3099
spec 6892 5 6893
refl 6907
law 6912
subst 6910 6906 6898 6911 6913
= 1 6909
* 6908 1
* 337 70
= 6916 6917
* 298 5
* 6919 1
* 298 59
= 6920 6921
all 6922
spec 86 375 2221
spec 6923 5 6924
spec 6918 17 6925
subst 6915 6907 6885 6926 6913
subst 6887 6907 6899 6914 6927
subst 6887 6899 6888 6905 6928
subst 6887 6888 6874 6897 6929
= 5924 5921
* 375 69
refl 6932
law 6933
subst 6931 69 5939 5991 6934
subst 5925 6885 6874 6930 6935
subst 5925 6874 5926 6884 6936
subst 5925 5926 5927 6873 6937
subst 5923 69 193 2221 6938
mp 5908 5920 6939
mp 5905 2221 6940
intro 6941
gen 6942
mp 5847 5904 6943
intro 6944
dne 6945
mp 5844 2221 6946
intro 6947
gen 6948
mp 5842 5843 6949
intro 6950
dne 6951
mp 5840 2221 6952
intro 6953
gen 6954
mp 5838 5839 6955
intro 6956
dne 6957
mp 4372 2221 6958
intro 6959
gen 6960
mp 5838 5839 6961
intro 6962
dne 6963
mp 37 2221 6964
intro 6965
gen 6966
mp 1769 4398 6967
intro 6968
dne 6969
mp 104 2221 6970
intro 6971
spec 5402 1 5403
mp 1765 6973 2221
mp 1869 6974 2221
subst 3374 1 0 6975 3376
subst 5158 0 1 6976 5406
mp 104 2221 6977
intro 6978
mp 4371 6972 6979
intro 6980
dne 6981
intro 6982
intro 6983
gen 6984
gen 6985
gen 6986
gen 6987
mp 1875 5812 6988
intro 6989
mp 1732 2221 2221
intro 6991
intro 6992
mp 1755 2221 6993
intro 6994
dne 6995
mp 1731 6996 2221
intro 6997
intro 6998
gen 6999
gen 7000
gen 7001
mp 1761 6990 7002
intro 7003
imp 1368 469
all 7005
imp 1726 7006
all 7007
imp 1341 469
all 7009
ind 1726
spec 1343 1 2221
mp 1341 7012 2221
subst 3374 1 51 7013 3376
spec 460 0 2221
subst 469 51 1 7014 7015
intro 7016
gen 7017
mp 7010 7011 7018
= 169 338
imp 7020 89
all 7021
imp 7022 89
imp 7023 292
all 7024
all 7025
* 1643 5
s 7027
= 374 7028
imp 7029 89
all 7030
imp 7031 89
* 1 7028
+ 7033 112
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 89
imp 7026 7042
imp 7043 89
imp 7044 89
imp 252 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
= 5 527
imp 7054 89
imp 403 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7053 7060
spec 1412 5 2221
spec 7061 1 7062
mp 1368 7063 2221
subst 5048 5 1403 2221 5310
= 456 373
imp 7066 89
all 7067
imp 7068 89
= 456 335
imp 7070 89
all 7071
imp 7072 89
= 456 786
imp 7074 89
all 7075
imp 7076 89
imp 469 7077
imp 7073 7078
spec 476 168 2221
spec 7079 1 7080
spec 460 17 2221
mp 7069 7081 7082
imp 403 469
spec 7084 1 2221
mp 1402 7085 2221
mp 469 7083 7086
subst 469 1403 5 7065 7087
intro 7088
mp 1404 2221 2221
intro 7090
intro 7091
mp 1406 2221 7092
intro 7093
dne 7094
mp 1404 7089 7095
intro 7096
mp 1402 2221 2221
intro 7098
intro 7099
mp 1406 2221 7100
intro 7101
dne 7102
mp 1402 7097 7103
intro 7104
mp 1407 7105 2221
mp 465 2221 7106
intro 7107
gen 7108
mp 1409 7064 7109
intro 7110
dne 7111
intro 7112
gen 7113
intro 7114
gen 7115
mp 7008 7019 7116
mp 1727 7004 7117
intro 7118
imp 4549 3723
imp 3971 3735
imp 7121 89
imp 7122 89
imp 3668 7123
imp 7124 89
imp 7125 89
imp 4556 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 4555 7140
imp 7141 89
imp 7120 7142
imp 7143 89
+ 112 17
= 7145 0
imp 4677 7146
* 59 2146
= 7148 17
imp 7149 89
imp 403 7150
imp 7151 89
imp 7152 89
imp 4649 7153
imp 7154 89
imp 7155 89
imp 4042 7156
imp 7157 89
imp 7158 89
imp 4683 7159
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
imp 7170 89
all 7171
imp 7172 89
imp 4682 7173
imp 7174 89
imp 7147 7175
imp 7176 89
imp 4810 3306
* 59 2269
= 7179 17
imp 7180 89
imp 403 7181
imp 7182 89
imp 7183 89
imp 4782 7184
imp 7185 89
imp 7186 89
imp 4203 7187
imp 7188 89
imp 7189 89
imp 4816 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 4815 7204
imp 7205 89
imp 7178 7206
imp 7207 89
* 296 1
* 377 7209
* 7210 233
* 338 17
= 7211 7212
* 299 112
s 7214
+ 7215 1
= 7216 4277
imp 7217 89
all 7218
imp 7219 89
+ 4282 7214
= 17 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7220 7226
imp 7227 89
imp 7228 89
imp 4275 7229
imp 7230 89
imp 7231 89
imp 252 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
* 1043 127
s 7241
+ 7242 1
= 7243 1923
imp 7244 89
all 7245
imp 7246 89
+ 1928 7241
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 1920 7256
imp 7257 89
imp 7258 89
imp 252 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
* 1511 234
s 7268
+ 7269 1
= 7270 1589
imp 7271 89
all 7272
imp 7273 89
+ 1594 7268
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 1586 7283
imp 7284 89
imp 7285 89
imp 252 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
+ 376 296
= 7295 338
+ 338 376
= 7297 299
* 1476 375
s 7299
+ 7300 1
= 7301 1660
imp 7302 89
all 7303
imp 7304 89
+ 1665 7299
= 17 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 89
imp 1657 7314
imp 7315 89
imp 7316 89
imp 252 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
= 374 1923
imp 7326 89
all 7327
imp 7328 89
+ 1928 112
= 17 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7329 7335
imp 7336 89
imp 7337 89
imp 1920 7338
imp 7339 89
imp 7340 89
imp 252 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
* 7212 1
* 7350 1686
= 7351 7214
= 4934 299
imp 7353 89
all 7354
imp 7355 89
= 1686 0
imp 7356 7357
= 4070 1043
imp 7359 89
all 7360
imp 7361 89
+ 1476 112
= 7363 1157
= 336 4178
imp 7365 89
all 7366
imp 7367 89
+ 4183 127
= 17 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7368 7374
imp 7375 89
imp 7376 89
imp 4175 7377
imp 7378 89
imp 7379 89
imp 252 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
* 59 2057
= 7389 17
imp 7390 89
imp 403 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
imp 7396 89
imp 4980 7397
imp 7398 89
imp 7399 89
imp 7364 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7362 7414
imp 7415 89
imp 7358 7416
imp 7417 89
imp 7352 7418
imp 7349 7419
imp 7294 7420
imp 7325 7421
imp 7298 7422
+ 299 338
= 7424 1043
* 1157 337
s 7426
+ 7427 1
= 7428 3643
imp 7429 89
all 7430
imp 7431 89
+ 3648 7426
= 17 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7432 7438
imp 7439 89
imp 7440 89
imp 3640 7441
imp 7442 89
imp 7443 89
imp 252 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
= 374 1589
imp 7453 89
all 7454
imp 7455 89
+ 1594 112
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 89
imp 1586 7465
imp 7466 89
imp 7467 89
imp 252 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
= 3730 7241
+ 1587 1
= 7478 1043
imp 7479 89
all 7480
imp 7481 89
= 2043 0
imp 7482 7483
= 4847 1511
imp 7485 89
all 7486
imp 7487 89
+ 1157 112
= 7489 1120
= 169 6303
imp 7491 89
all 7492
imp 7493 89
imp 7494 292
all 7495
all 7496
s 2936
* 7498 5
s 7499
= 297 7500
imp 7501 89
all 7502
imp 7503 89
* 1 7500
+ 7505 234
= 17 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7504 7511
imp 7512 89
imp 7513 89
imp 7497 7514
imp 7515 89
imp 7516 89
imp 252 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
= 336 4955
imp 7526 89
all 7527
imp 7528 89
+ 4960 127
= 17 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
imp 7537 89
imp 4952 7538
imp 7539 89
imp 7540 89
imp 252 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
* 59 2158
= 7550 17
imp 7551 89
imp 403 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
imp 7557 89
imp 7525 7558
imp 7559 89
imp 7560 89
imp 7490 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7488 7575
imp 7576 89
imp 7484 7577
imp 7578 89
imp 7477 7579
imp 7476 7580
imp 3971 7581
imp 7452 7582
imp 7425 7583
all 7584
+ 1043 299
= 7586 1511
= 374 1660
imp 7588 89
all 7589
imp 7590 89
+ 1665 112
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 7599 89
imp 1657 7600
imp 7601 89
imp 7602 89
imp 252 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
+ 1658 1
= 7612 1511
imp 7613 89
all 7614
imp 7615 89
= 2146 0
imp 7616 7617
= 6074 1476
imp 7619 89
all 7620
imp 7621 89
+ 1120 112
= 7623 2635
= 169 6416
imp 7625 89
all 7626
imp 7627 89
imp 7628 292
all 7629
all 7630
s 4945
* 7632 5
s 7633
= 297 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 234
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 252 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
= 336 7500
imp 7660 89
all 7661
imp 7662 89
+ 7505 127
= 17 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 89
imp 7497 7672
imp 7673 89
imp 7674 89
imp 252 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
* 59 2336
= 7684 17
imp 7685 89
imp 403 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
imp 7691 89
imp 7659 7692
imp 7693 89
imp 7694 89
imp 7624 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7622 7709
imp 7710 89
imp 7618 7711
imp 7712 89
imp 7149 7713
imp 7611 7714
imp 4649 7715
imp 4042 7716
imp 7587 7717
all 7718
all 7719
+ 3641 1
= 7721 1476
imp 7722 89
all 7723
imp 7724 89
= 2269 0
imp 7725 7726
= 6173 1157
imp 7728 89
all 7729
imp 7730 89
+ 2635 112
= 7732 2820
= 169 6527
imp 7734 89
all 7735
imp 7736 89
imp 7737 292
all 7738
all 7739
s 6303
* 7741 5
s 7742
= 297 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 234
= 17 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
imp 7756 89
imp 7740 7757
imp 7758 89
imp 7759 89
imp 252 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
= 336 7634
imp 7769 89
all 7770
imp 7771 89
+ 7639 127
= 17 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7772 7778
imp 7779 89
imp 7780 89
imp 7631 7781
imp 7782 89
imp 7783 89
imp 252 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
* 59 2067
= 7793 17
imp 7794 89
imp 403 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
imp 7800 89
imp 7768 7801
imp 7802 89
imp 7803 89
imp 7733 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7731 7818
imp 7819 89
imp 7727 7820
imp 7821 89
imp 7180 7822
imp 403 7823
imp 4782 7824
imp 4203 7825
imp 4816 7826
all 7827
all 7828
all 7829
+ 4015 1
= 7831 1157
imp 7832 89
all 7833
imp 7834 89
imp 7835 1102
= 6282 1120
imp 7837 89
all 7838
imp 7839 89
+ 2820 112
= 7841 2936
= 169 6630
imp 7843 89
all 7844
imp 7845 89
imp 7846 292
all 7847
all 7848
s 6416
* 7850 5
s 7851
= 297 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 234
= 17 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
imp 7865 89
imp 7849 7866
imp 7867 89
imp 7868 89
imp 252 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
= 336 7743
imp 7878 89
all 7879
imp 7880 89
+ 7748 127
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 7740 7890
imp 7891 89
imp 7892 89
imp 252 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 1190
imp 7902 89
imp 7903 89
imp 7877 7904
imp 7905 89
imp 7906 89
imp 7842 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7840 7921
imp 7922 89
imp 7836 7923
imp 7924 89
imp 1096 7925
imp 403 7926
imp 7388 7927
imp 4980 7928
imp 7364 7929
all 7930
all 7931
all 7932
all 7933
= 1033 1120
+ 4176 1
= 7936 375
imp 7937 89
all 7938
imp 7939 89
imp 7940 1102
= 1104 2635
imp 7942 89
all 7943
imp 7944 89
= 1109 4945
s 6519
= 169 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 292
all 7952
all 7953
s 6527
* 7955 5
s 7956
= 297 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 234
= 17 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
imp 7970 89
imp 7954 7971
imp 7972 89
imp 7973 89
imp 252 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 1193
imp 7983 89
imp 7984 89
imp 7946 7985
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
imp 7945 7999
imp 8000 89
imp 7941 8001
imp 8002 89
imp 1096 8003
imp 403 8004
imp 1094 8005
imp 7525 8006
imp 7935 8007
all 8008
all 8009
all 8010
all 8011
all 8012
spec 1225 338 2221
spec 8013 376 8014
spec 7934 233 8015
spec 7830 296 8016
spec 7720 7212 8017
spec 7585 377 8018
spec 7423 7209 8019
= 7297 1
+ 376 234
s 8022
+ 338 375
s 8024
= 8025 193
refl 8023
law 8027
subst 8026 8022 337 2221 8028
+ 51 2334
+ 51 8030
= 1 8025
= 8025 1
+ 8030 51
+ 51 2508
+ 8035 51
= 8036 1
+ 2334 51
+ 51 8038
+ 2508 51
+ 51 8040
= 8041 456
= 8040 1
+ 51 375
+ 234 8044
+ 375 456
+ 51 1104
= 8046 8047
+ 337 8
+ 5 2410
= 8049 8050
all 8051
spec 34 234 2221
spec 8052 51 8053
spec 8048 375 8054
+ 375 51
+ 234 8056
+ 337 51
+ 375 8058
= 8059 1104
+ 1 337
= 2410 8061
spec 15 375 2221
spec 8062 51 8063
refl 8057
law 8065
subst 8060 8056 8044 8064 8066
+ 2508 1
+ 375 2410
= 8068 8069
+ 337 5
+ 8071 1
= 8072 8049
all 8073
spec 23 234 2221
spec 8074 375 8075
spec 8070 51 8076
subst 8043 8057 8045 8067 8077
subst 8043 8045 8030 8055 8078
refl 8039
law 8080
subst 8042 8038 8030 8079 8081
+ 8035 1
+ 51 8068
= 8083 8084
+ 51 5
+ 8086 1
+ 51 8
= 8087 8088
all 8089
spec 23 51 2221
spec 8090 2334 8091
spec 8085 51 8092
subst 8037 8039 8031 8082 8093
s 8030
= 1 8036
+ 8030 0
s 8097
+ 8035 0
s 8099
= 8100 193
add0 8030
law 8102
refl 8098
law 8104
subst 8101 8097 8030 8103 8105
addS 8030 0
law 8107
subst 8037 8098 8095 8106 8108
refl 8034
law 8110
subst 8096 8034 8095 8109 8111
= 8024 1
+ 8044 234
+ 51 337
+ 8115 375
= 8116 1
+ 51 2043
+ 51 2146
= 8119 456
spec 8062 234 8063
refl 8118
law 8122
subst 8120 2043 2334 8121 8123
+ 8115 1
+ 51 2410
= 8125 8126
spec 8090 375 8091
spec 8127 234 8128
subst 8117 8118 8030 8124 8129
= 8024 3083
= 338 1
= 1 8058
= 8058 1
+ 375 0
s 8135
+ 337 0
s 8137
= 8138 193
add0 375
law 8140
refl 8136
law 8142
subst 8139 8135 375 8141 8143
addS 375 0
law 8145
subst 8134 8136 376 8144 8146
refl 8056
law 8148
subst 8133 8056 376 8147 8149
subst 8132 8056 8044 8064 8150
refl 8022
law 8152
subst 8131 376 8044 8151 8153
subst 8113 8114 8030 8130 8154
subst 8026 8022 8030 8155 8028
subst 8033 8095 8034 8112 8156
subst 8033 8034 8031 8094 8157
subst 8032 8023 8031 8158 8028
+ 51 234
+ 8044 8160
+ 8115 8044
= 8162 1
+ 375 8160
+ 51 8164
+ 337 8044
+ 51 8166
= 8167 456
= 8166 1
+ 337 456
= 8170 8126
+ 298 8
+ 5 2584
= 8172 8173
all 8174
spec 34 375 2221
spec 8175 51 8176
spec 8171 234 8177
subst 8169 8118 8030 8124 8178
refl 8165
law 8180
subst 8168 8164 8030 8179 8181
spec 8127 8160 8128
subst 8163 8165 8031 8182 8183
+ 8044 296
+ 8115 376
= 8186 8125
= 376 1
+ 234 51
spec 3084 51 3085
= 1 8056
= 8056 1
+ 234 0
s 8193
= 8136 193
add0 234
law 8196
refl 8194
law 8198
subst 8195 8193 234 8197 8199
addS 234 0
law 8201
subst 8192 8194 296 8200 8202
refl 8189
law 8204
subst 8191 8189 296 8203 8205
subst 8188 8189 8160 8190 8206
refl 8185
law 8208
subst 8187 296 8160 8207 8209
+ 1 376
= 7297 8211
refl 7295
law 8213
subst 8212 376 8044 8151 8214
subst 8021 8185 8161 8210 8215
subst 8021 8161 8031 8184 8216
subst 8021 8031 8023 8159 8217
subst 8021 8023 338 8029 8218
mp 7296 8020 8219
* 1476 112
s 8221
+ 8222 1
= 8223 1660
imp 8224 89
all 8225
imp 8226 89
+ 1665 8221
= 17 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
imp 8235 89
imp 1657 8236
imp 8237 89
imp 8238 89
imp 252 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 2753 8247
spec 1027 337 2221
spec 8248 17 8249
mp 1796 8250 2221
mp 7294 8220 8251
* 1511 112
s 8253
+ 8254 1
= 8255 1589
imp 8256 89
all 8257
imp 8258 89
+ 1594 8253
= 17 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
imp 8267 89
imp 1586 8268
imp 8269 89
imp 8270 89
imp 252 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 2568 8279
spec 1027 375 2221
spec 8280 5 8281
mp 1820 8282 2221
mp 7267 8252 8283
* 1043 112
s 8285
+ 8286 1
= 8287 1923
imp 8288 89
all 8289
imp 8290 89
+ 1928 8285
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 1920 8300
imp 8301 89
imp 8302 89
imp 252 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 2395 8311
spec 1027 234 2221
spec 8312 1 8313
mp 5836 8314 2221
mp 7240 8284 8315
* 7212 377
* 8317 1686
= 8318 1
* 5 7209
* 8320 127
* 376 8321
* 377 1
* 8323 112
* 296 8324
+ 8322 8325
* 17 377
* 8327 234
* 338 8328
* 7212 5
* 8330 127
* 376 8331
+ 8329 8332
= 8333 1
* 376 17
* 296 17
+ 8335 8336
* 338 112
* 376 112
+ 8338 8339
* 193 112
= 8340 8341
= 1 298
= 1 8024
subst 8344 8022 337 2221 8153
refl 337
law 8346
subst 8343 337 8022 8345 8347
= 8340 1
+ 5934 5957
+ 17 8350
+ 17 8351
* 8023 17
* 8025 112
= 1 8354
= 8354 1
* 8031 17
+ 51 8035
* 8358 112
= 8359 1
* 51 17
* 8030 17
+ 8361 8362
* 51 112
* 8035 112
+ 8364 8365
= 8366 1
+ 17 8362
+ 112 8365
= 8369 113
= 8365 1
* 2334 17
+ 8361 8372
* 2508 112
+ 8364 8374
= 8375 1
+ 17 8372
+ 112 8374
= 8378 113
= 8374 1
+ 5943 5967
+ 5945 6889
= 8382 1
+ 5934 5967
* 112 375
+ 8385 6889
+ 8385 1
= 8386 8387
refl 8384
law 8389
subst 8388 5967 5957 6894 8390
+ 1 6889
= 8382 8392
refl 8381
law 8394
subst 8393 5943 5934 5951 8395
subst 8383 8384 8350 8391 8396
* 2508 1
+ 5922 5921
= 8398 8399
* 8071 1
+ 5921 59
= 8401 8402
all 8403
spec 80 234 2221
spec 8404 375 8405
spec 8400 17 8406
subst 8380 8381 8350 8397 8407
refl 8377
law 8409
subst 8379 8372 8350 8408 8410
+ 1 8374
= 8375 8412
spec 56 17 2221
refl 8373
law 8415
subst 8413 8361 17 8414 8416
subst 8376 8377 8351 8411 8417
* 8035 1
+ 55 8398
= 8419 8420
* 8086 1
+ 55 59
= 8422 8423
all 8424
spec 80 51 2221
spec 8425 2334 8426
spec 8421 17 8427
subst 8371 8373 8351 8418 8428
refl 8368
law 8430
subst 8370 8362 8351 8429 8431
+ 1 8365
= 8366 8433
refl 8363
law 8435
subst 8434 8361 17 8414 8436
subst 8367 8368 8352 8432 8437
* 8358 1
+ 55 8419
= 8439 8440
spec 8425 8030 8426
spec 8441 17 8442
subst 8360 8363 8352 8438 8443
= 8354 3099
refl 8353
law 8446
subst 8445 8023 8031 8158 8447
subst 8356 8357 8352 8444 8448
subst 8355 8353 8352 8449 8447
+ 17 5957
+ 17 5934
+ 8451 8452
* 112 337
+ 112 8454
+ 112 8385
+ 8455 8456
= 8457 1
+ 5957 8452
+ 17 8459
+ 8454 8456
+ 112 8461
= 8462 113
= 8461 1
+ 5957 5934
+ 17 8465
+ 8454 8385
+ 112 8467
= 8468 113
+ 8454 1
+ 1 8454
= 8470 8471
spec 15 5957 2221
spec 8472 5934 8473
refl 8466
law 8475
subst 8469 8465 8350 8474 8476
+ 8454 113
+ 112 8470
= 8478 8479
* 127 298
+ 8481 8
+ 8481 1
+ 5 8483
= 8482 8484
all 8485
spec 34 5957 2221
spec 8486 17 8487
spec 8480 5934 8488
subst 8464 8466 8351 8477 8489
refl 8460
law 8491
subst 8463 8459 8351 8490 8492
+ 8455 1
= 8494 8479
+ 127 5
+ 8496 1
+ 127 8
= 8497 8498
all 8499
spec 23 17 2221
spec 8500 5957 8501
spec 8495 8452 8502
subst 8458 8460 8352 8493 8503
+ 8451 8336
+ 8455 8339
= 8506 8494
= 8339 1
* 8160 17
* 8044 112
= 8510 1
+ 8361 5943
+ 8364 5945
= 8513 1
+ 17 5943
+ 112 5945
= 8516 113
refl 8515
law 8518
subst 8517 5943 5934 5951 8519
+ 1 5945
= 8513 8521
refl 8512
law 8523
subst 8522 8361 17 8414 8524
subst 8514 8515 8452 8520 8525
* 8044 1
+ 55 5922
= 8527 8528
spec 8425 234 8426
spec 8529 17 8530
subst 8511 8512 8452 8526 8531
= 8339 3099
refl 8336
law 8534
subst 8533 296 8160 8207 8535
subst 8508 8509 8452 8532 8536
refl 8505
law 8538
subst 8507 8336 8452 8537 8539
+ 1 8339
= 8340 8541
= 8338 1
* 8044 17
* 8115 112
= 8545 1
+ 8361 5967
+ 8364 6889
= 8548 1
+ 17 5967
+ 112 6889
= 8551 113
refl 8550
law 8553
subst 8552 5967 5957 6894 8554
= 8548 8392
refl 8547
law 8557
subst 8556 8361 17 8414 8558
subst 8549 8550 8451 8555 8559
* 8115 1
+ 55 5921
= 8561 8562
spec 8425 375 8426
spec 8563 17 8564
subst 8546 8547 8451 8560 8565
= 8338 3099
refl 8335
law 8568
subst 8567 376 8044 8151 8569
subst 8543 8544 8451 8566 8570
refl 8337
law 8572
subst 8542 8335 8451 8571 8573
subst 8349 8505 8453 8540 8574
subst 8349 8453 8352 8504 8575
subst 8349 8352 8353 8450 8576
subst 8342 8022 337 8348 8577
* 338 1
+ 8579 8332
= 8580 8340
= 1 8328
+ 375 296
= 8583 337
imp 4717 1102
imp 4104 5709
imp 8586 89
imp 8587 89
imp 4723 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 4722 8602
imp 8603 89
imp 8585 8604
imp 8605 89
+ 337 376
= 8607 298
* 70 234
= 8609 112
imp 7349 8610
imp 1796 8611
imp 6031 8612
imp 8608 8613
imp 6073 8614
+ 298 338
= 8616 327
= 2478 127
imp 7476 8618
imp 2119 8619
imp 6165 8620
imp 8617 8621
imp 6139 8622
all 8623
+ 327 299
= 8625 253
imp 7611 2664
imp 1184 8627
imp 1147 8628
imp 8626 8629
imp 6248 8630
all 8631
all 8632
imp 403 1186
imp 2477 8634
imp 4104 8635
imp 4723 8636
imp 6384 8637
all 8638
all 8639
all 8640
imp 6398 1102
imp 6467 1190
imp 8643 89
imp 8644 89
imp 6443 8645
imp 8646 89
imp 8647 89
imp 6407 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 6405 8662
imp 8663 89
imp 8642 8664
imp 8665 89
imp 2662 1443
imp 4881 8667
imp 6043 8668
imp 8666 8669
all 8670
all 8671
all 8672
all 8673
= 6506 375
imp 8675 89
all 8676
imp 8677 89
imp 8678 1102
= 1104 1148
imp 8680 89
all 8681
imp 8682 89
= 1109 2591
imp 6554 1193
imp 8685 89
imp 8686 89
imp 8684 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8683 8701
imp 8702 89
imp 8679 8703
imp 8704 89
= 1033 1119
imp 6109 1444
imp 8706 8707
imp 8705 8708
all 8709
all 8710
all 8711
all 8712
all 8713
spec 1453 337 2221
spec 8714 375 8715
spec 8674 127 8716
spec 8641 296 8717
spec 8633 17 8718
spec 8624 5 8719
spec 8615 7209 8720
mp 8606 8721 2221
= 8607 1
subst 8344 8022 8030 8155 8153
= 8607 2410
refl 8583
law 8726
subst 8725 296 8160 8207 8727
subst 8723 8164 8030 8179 8728
subst 8723 8030 8022 8724 8729
subst 8723 8022 337 2221 8730
mp 8584 8722 8731
mp 1796 8732 2221
mp 1820 8733 2221
mp 7240 8734 8315
refl 8321
law 8736
subst 8582 8321 17 8735 8737
* 376 1
+ 8338 8739
= 8740 8340
= 1 8331
= 8022 337
imp 4751 2582
imp 4782 2668
imp 8745 89
imp 8746 89
imp 4104 8747
imp 8748 89
imp 8749 89
imp 4758 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 4756 8764
imp 8765 89
imp 8744 8766
imp 8767 89
= 4847 299
imp 8769 89
all 8770
imp 8771 89
imp 8772 1102
= 4070 327
imp 8774 89
all 8775
imp 8776 89
= 7363 1156
imp 7388 1190
imp 8779 89
imp 8780 89
imp 4881 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8777 8798
imp 8799 89
imp 8773 8800
imp 8801 89
= 8024 298
* 7350 127
= 8804 112
imp 2395 8805
imp 7294 8806
imp 6031 8807
imp 8803 8808
imp 8802 8809
= 6074 1043
imp 8811 89
all 8812
imp 8813 89
imp 8814 6037
= 4847 253
imp 8816 89
all 8817
imp 8818 89
= 7489 1119
imp 7549 6049
imp 8821 89
imp 8822 89
imp 6109 8823
imp 8824 89
imp 8825 89
imp 8820 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8819 8840
imp 8841 89
imp 8815 8842
imp 8843 89
+ 299 337
= 8845 327
= 1539 127
imp 2568 8847
imp 3971 8848
imp 6165 8849
imp 8846 8850
imp 8844 8851
all 8852
= 6173 1511
imp 8854 89
all 8855
imp 8856 89
imp 8857 6079
= 6074 1035
imp 8859 89
all 8860
imp 8861 89
= 7623 1148
imp 7683 6115
imp 8864 89
imp 8865 89
imp 6218 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8862 8883
imp 8884 89
imp 8858 8885
imp 8886 89
+ 1043 298
= 8888 253
imp 2753 2479
imp 4649 8890
imp 1147 8891
imp 8889 8892
imp 8887 8893
all 8894
all 8895
= 6282 1476
imp 8897 89
all 8898
imp 8899 89
imp 8900 6178
= 6173 1156
imp 8902 89
all 8903
imp 8904 89
= 7732 1111
imp 7792 6224
imp 8907 89
imp 8908 89
imp 6330 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8905 8926
imp 8927 89
imp 8901 8928
imp 8929 89
imp 403 2664
imp 4782 8931
imp 4104 8932
imp 4758 8933
imp 8930 8934
all 8935
all 8936
all 8937
= 6394 1157
imp 8939 89
all 8940
imp 8941 89
imp 8942 1102
= 6282 1119
imp 8944 89
all 8945
imp 8946 89
= 7841 2417
imp 6443 7904
imp 8949 89
imp 8950 89
imp 8948 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8947 8965
imp 8966 89
imp 8943 8967
imp 8968 89
imp 7388 1443
imp 4881 8970
imp 8778 8971
imp 8969 8972
all 8973
all 8974
all 8975
all 8976
spec 8714 376 8715
spec 8977 112 8978
spec 8938 234 8979
spec 8896 17 8980
spec 8853 377 8981
spec 8810 1 8982
mp 8768 8983 2221
mp 8743 8984 2221
mp 1796 8985 2221
mp 7267 8986 8283
mp 5836 8987 2221
refl 8324
law 8989
subst 8742 8324 17 8988 8990
subst 8741 17 8324 8991 8573
subst 8581 17 8321 8738 8992
subst 8334 8337 7212 8578 8993
* 1 3106
* 112 234
* 5 8996
* 1 8997
* 234 375
* 112 8999
* 5 9000
* 1 9001
* 5 8385
* 1 9003
* 1 3101
* 127 234
* 5 9006
* 1 9007
* 127 8999
* 5 9009
* 1 9010
* 127 375
* 5 9012
* 1 9013
+ 9011 9014
+ 9008 9015
+ 9005 9016
+ 9004 9017
+ 9002 9018
+ 8998 9019
+ 8995 9020
= 1 8333
+ 9002 9004
+ 8998 9023
+ 8995 9024
+ 9017 9025
* 17 8999
* 5 9027
* 375 337
* 234 9029
* 17 9030
* 5 9031
* 234 337
* 17 9033
* 5 9034
+ 9032 9035
+ 9028 9036
+ 5935 9037
* 17 127
* 5 9039
* 17 9012
* 5 9041
* 127 9029
* 17 9043
* 5 9044
* 127 337
* 17 9046
* 5 9047
+ 9045 9048
+ 9042 9049
+ 9040 9050
+ 9038 9051
= 9052 1
+ 9004 9016
+ 9002 9054
+ 8998 9055
+ 8995 9056
+ 9005 9057
+ 9048 9037
+ 9045 9059
+ 9042 9060
+ 9040 9061
+ 5935 9062
= 9063 1
+ 9005 9056
+ 8995 9065
+ 5935 9061
+ 9040 9067
+ 9040 1
= 9068 9069
= 9067 1
+ 9005 9055
+ 8998 9072
+ 5935 9060
+ 9042 9074
+ 9042 1
= 9075 9076
= 9074 1
+ 9005 9054
+ 9002 9079
+ 5935 9059
+ 9045 9081
+ 9045 1
= 9082 9083
+ 9048 1
+ 5935 9085
+ 5935 1
+ 9048 9087
= 9086 9088
* 17 8385
+ 9090 8
+ 9090 1
+ 5 9092
= 9091 9093
all 9094
spec 34 9005 2221
spec 9095 9004 9096
spec 9089 9016 9097
refl 9080
law 9099
subst 9084 9079 9018 9098 9100
+ 5935 9083
+ 9045 9087
= 9102 9103
spec 9095 9002 9096
spec 9104 9054 9105
subst 9078 9080 9019 9101 9106
refl 9073
law 9108
subst 9077 9072 9019 9107 9109
+ 5935 9076
+ 9042 9087
= 9111 9112
spec 9095 8998 9096
spec 9113 9055 9114
subst 9071 9073 9020 9110 9115
refl 9066
law 9117
subst 9070 9065 9020 9116 9118
+ 5935 9069
+ 9040 9087
= 9120 9121
spec 9095 8995 9096
spec 9122 9056 9123
subst 9064 9066 9021 9119 9124
+ 9016 9025
+ 9005 9126
+ 9037 9051
+ 5935 9128
= 9129 9087
= 9128 1
+ 9004 9015
+ 9002 9132
+ 8998 9133
+ 8995 9134
+ 9008 9135
+ 9048 9036
+ 9045 9137
+ 9042 9138
+ 9040 9139
+ 9028 9140
= 9141 1
+ 9008 9134
+ 8995 9143
+ 9028 9139
+ 9040 9145
= 9146 9069
= 9145 1
+ 9008 9133
+ 8998 9149
+ 9028 9138
+ 9042 9151
= 9152 9076
= 9151 1
+ 9008 9132
+ 9002 9155
+ 9028 9137
+ 9045 9157
= 9158 9083
+ 9028 9085
+ 9028 1
+ 9048 9161
= 9160 9162
* 112 9029
* 17 9164
+ 9165 8
+ 9165 1
+ 5 9167
= 9166 9168
all 9169
spec 34 9008 2221
spec 9170 9004 9171
spec 9163 9015 9172
refl 9156
law 9174
subst 9159 9155 9054 9173 9175
+ 9028 9083
+ 9045 9161
= 9177 9178
spec 9170 9002 9171
spec 9179 9132 9180
subst 9154 9156 9055 9176 9181
refl 9150
law 9183
subst 9153 9149 9055 9182 9184
+ 9028 9076
+ 9042 9161
= 9186 9187
spec 9170 8998 9171
spec 9188 9133 9189
subst 9148 9150 9056 9185 9190
refl 9144
law 9192
subst 9147 9143 9056 9191 9193
+ 9028 9069
+ 9040 9161
= 9195 9196
spec 9170 8995 9171
spec 9197 9134 9198
subst 9142 9144 9057 9194 9199
+ 9015 9025
+ 9008 9201
+ 9036 9051
+ 9028 9203
= 9204 9161
= 9203 1
+ 9004 9014
+ 9002 9207
+ 8998 9208
+ 8995 9209
+ 9011 9210
+ 9048 9035
+ 9045 9212
+ 9042 9213
+ 9040 9214
+ 9032 9215
= 9216 1
+ 9011 9209
+ 8995 9218
+ 9032 9214
+ 9040 9220
= 9221 9069
= 9220 1
+ 9011 9208
+ 8998 9224
+ 9032 9213
+ 9042 9226
= 9227 9076
= 9226 1
+ 9011 9207
+ 9002 9230
+ 9032 9212
+ 9045 9232
= 9233 9083
+ 9032 9085
+ 9032 1
+ 9048 9236
= 9235 9237
* 337 298
* 375 9239
* 112 9240
* 17 9241
+ 9242 8
+ 9242 1
+ 5 9244
= 9243 9245
all 9246
spec 34 9011 2221
spec 9247 9004 9248
spec 9238 9014 9249
refl 9231
law 9251
subst 9234 9230 9132 9250 9252
+ 9032 9083
+ 9045 9236
= 9254 9255
spec 9247 9002 9248
spec 9256 9207 9257
subst 9229 9231 9133 9253 9258
refl 9225
law 9260
subst 9228 9224 9133 9259 9261
+ 9032 9076
+ 9042 9236
= 9263 9264
spec 9247 8998 9248
spec 9265 9208 9266
subst 9223 9225 9134 9262 9267
refl 9219
law 9269
subst 9222 9218 9134 9268 9270
+ 9032 9069
+ 9040 9236
= 9272 9273
spec 9247 8995 9248
spec 9274 9209 9275
subst 9217 9219 9135 9271 9276
+ 9014 9025
+ 9011 9278
+ 9035 9051
+ 9032 9280
= 9281 9236
= 9280 1
+ 9014 9024
+ 8995 9284
+ 9035 9050
+ 9040 9286
= 9287 9069
= 9286 1
+ 9014 9023
+ 8998 9290
+ 9035 9049
+ 9042 9292
= 9293 9076
= 9292 1
+ 9014 9004
+ 9002 9296
+ 9035 9048
+ 9045 9298
= 9299 9083
+ 9035 1
+ 1 9035
= 9301 9302
spec 15 9014 2221
spec 9303 9004 9304
refl 9297
law 9306
subst 9300 9296 9207 9305 9307
+ 9035 9083
+ 9045 9301
= 9309 9310
* 375 298
* 112 9312
* 17 9313
+ 9314 8
+ 9314 1
+ 5 9316
= 9315 9317
all 9318
spec 34 9014 2221
spec 9319 9002 9320
spec 9311 9004 9321
subst 9295 9297 9208 9308 9322
refl 9291
law 9324
subst 9294 9290 9208 9323 9325
+ 9035 9076
+ 9042 9301
= 9327 9328
spec 9319 8998 9320
spec 9329 9023 9330
subst 9289 9291 9209 9326 9331
refl 9285
law 9333
subst 9288 9284 9209 9332 9334
+ 9035 9069
+ 9040 9301
= 9336 9337
spec 9319 8995 9320
spec 9338 9024 9339
subst 9283 9285 9210 9335 9340
refl 9279
law 9342
subst 9282 9278 9210 9341 9343
+ 9036 1
+ 9032 9301
= 9345 9346
+ 9242 5
+ 9348 1
= 9349 9243
all 9350
spec 23 9011 2221
spec 9351 9014 9352
spec 9347 9025 9353
subst 9206 9279 9211 9344 9354
subst 9206 9211 9135 9277 9355
refl 9202
law 9357
subst 9205 9201 9135 9356 9358
+ 9037 1
+ 9028 9345
= 9360 9361
+ 9165 5
+ 9363 1
= 9364 9166
all 9365
spec 23 9008 2221
spec 9366 9015 9367
spec 9362 9025 9368
subst 9131 9202 9136 9359 9369
subst 9131 9136 9057 9200 9370
refl 9127
law 9372
subst 9130 9126 9057 9371 9373
+ 9038 1
+ 5935 9360
= 9375 9376
+ 9090 5
+ 9378 1
= 9379 9091
all 9380
spec 23 9005 2221
spec 9381 9016 9382
spec 9377 9025 9383
subst 9053 9127 9058 9374 9384
subst 9053 9058 9021 9125 9385
+ 9017 8325
+ 9038 8332
= 9388 9375
= 8332 1
+ 8995 9004
* 8160 9391
+ 9040 9048
* 8044 9393
= 9394 1
+ 8998 9002
+ 9391 9396
+ 9042 9045
+ 9393 9398
= 9399 1
+ 9004 9396
+ 8995 9401
+ 9048 9398
+ 9040 9403
= 9404 9069
= 9403 1
+ 9004 9002
+ 8998 9407
+ 9048 9045
+ 9042 9409
= 9410 9076
+ 1 9048
= 9085 9412
spec 15 9004 2221
spec 9413 9002 9414
refl 9408
law 9416
subst 9411 9407 9023 9415 9417
+ 9048 9076
+ 9042 9085
= 9419 9420
* 234 298
* 112 9422
* 17 9423
+ 9424 8
+ 9424 1
+ 5 9426
= 9425 9427
all 9428
spec 34 9004 2221
spec 9429 8998 9430
spec 9421 9002 9431
subst 9406 9408 9024 9418 9432
refl 9402
law 9434
subst 9405 9401 9024 9433 9435
+ 9393 1
+ 9040 9085
= 9437 9438
* 17 8996
+ 9440 5
+ 9441 1
+ 9440 8
= 9442 9443
all 9444
spec 23 8995 2221
spec 9445 9004 9446
spec 9439 9396 9447
subst 9400 9402 9025 9436 9448
* 51 9391
* 234 9391
+ 9450 9451
* 51 9393
* 375 9393
+ 9453 9454
= 9455 1
+ 9391 9451
+ 9393 9454
= 9458 9437
= 9454 1
* 234 8995
* 234 9004
+ 9461 9462
* 375 9040
* 375 9048
+ 9464 9465
= 9466 1
+ 8998 9462
+ 9042 9465
= 9469 9076
= 9465 1
* 234 9003
* 1 9472
* 375 9047
* 5 9474
= 9475 59
= 9474 1
* 234 8385
* 5 9478
* 375 9046
* 17 9480
= 9481 70
= 9480 1
* 8996 375
* 9012 1
* 127 5922
= 9485 9486
* 5965 1
* 234 59
= 9488 9489
all 9490
spec 86 112 2221
spec 9491 234 9492
spec 9487 375 9493
* 234 112
* 9495 375
* 375 127
* 9497 337
= 9498 6878
spec 5949 112 5950
refl 9496
law 9501
subst 9499 9495 8996 9500 9502
= 1 9498
* 9497 1
* 375 3141
= 9505 9506
spec 5982 112 5983
spec 9507 375 9508
subst 9504 9496 9478 9509 9502
subst 9483 9496 9484 9503 9510
subst 9483 9484 9000 9494 9511
refl 9479
law 9513
subst 9482 9478 9000 9512 9514
* 5955 8385
spec 5960 8385 5963
* 5965 8385
* 5967 9046
* 1 9046
= 9519 9520
refl 9518
law 9522
subst 9521 5965 5955 5970 9523
= 1 9519
spec 5977 8385 5984
subst 9525 9518 9472 9526 9523
subst 9477 9518 9516 9524 9527
subst 9477 9516 9479 9517 9528
subst 9477 9479 9001 9515 9529
refl 9473
law 9531
subst 9476 9472 9001 9530 9532
* 1 234
* 9534 9003
* 6898 1
* 5 5922
= 9536 9537
spec 85 234 3110
spec 9538 9003 9539
* 234 1
* 9541 9003
* 6906 9047
* 1 9047
= 9543 9544
spec 5949 1 5950
refl 9542
law 9547
subst 9545 9541 9534 9546 9548
= 1 9543
* 6906 1
* 375 59
= 9551 9552
spec 5982 1 5983
spec 9553 9003 9554
subst 9550 9542 9462 9555 9548
subst 9471 9542 9535 9549 9556
subst 9471 9535 9473 9540 9557
subst 9471 9473 9002 9533 9558
refl 9468
law 9560
subst 9470 9462 9002 9559 9561
+ 1 9465
= 9466 9563
= 9464 1
* 234 3106
* 1 9566
* 375 9039
* 5 9568
= 9569 59
= 9568 1
* 5 9495
* 17 9497
= 9573 70
refl 9572
law 9575
subst 9574 9495 8996 9500 9576
* 5955 112
spec 5960 112 5963
* 5965 112
* 5967 127
= 9581 3115
refl 9580
law 9583
subst 9582 5965 5955 5970 9584
= 1 9581
spec 5977 112 5984
subst 9586 9580 9566 9587 9584
subst 9571 9580 9578 9585 9588
subst 9571 9578 9572 9579 9589
subst 9571 9572 8997 9577 9590
refl 9567
law 9592
subst 9570 9566 8997 9591 9593
* 9534 3106
spec 9538 3106 9539
* 9541 3106
* 6906 9039
* 1 9039
= 9598 9599
refl 9597
law 9601
subst 9600 9541 9534 9546 9602
= 1 9598
spec 9553 3106 9554
subst 9604 9597 9461 9605 9602
subst 9565 9597 9595 9603 9606
subst 9565 9595 9567 9596 9607
subst 9565 9567 8998 9594 9608
refl 9463
law 9610
subst 9564 9461 8998 9609 9611
subst 9467 9468 9396 9562 9612
* 375 9069
+ 9464 5922
= 9614 9615
* 337 8
+ 5978 5921
= 9617 9618
all 9619
spec 74 234 2221
spec 9620 8995 9621
spec 9616 9004 9622
subst 9460 9463 9396 9613 9623
refl 9457
law 9625
subst 9459 9451 9396 9624 9626
+ 1 9454
= 9455 9628
= 9453 1
* 51 8995
* 51 9004
+ 9631 9632
* 51 9040
* 51 9048
+ 9634 9635
= 9636 1
+ 8995 9632
+ 9040 9635
= 9639 9069
spec 56 9004 2221
refl 9638
law 9642
subst 9640 9632 9004 9641 9643
+ 1 9635
= 9636 9645
spec 56 8995 2221
refl 9633
law 9648
subst 9646 9631 8995 9647 9649
subst 9637 9638 9391 9644 9650
* 51 9069
+ 9634 55
= 9652 9653
* 51 8
+ 238 55
= 9655 9656
all 9657
spec 74 51 2221
spec 9658 8995 9659
spec 9654 9004 9660
subst 9630 9633 9391 9651 9661
refl 9452
law 9663
subst 9629 9450 9391 9662 9664
subst 9456 9457 9397 9627 9665
spec 8529 9391 8530
subst 9395 9452 9397 9666 9667
subst 9395 9397 9025 9449 9668
* 8160 8324
* 8044 8331
= 9671 8527
= 8331 1
* 1 6898
+ 64 9674
* 9675 112
* 5 6900
+ 5939 9677
* 9678 127
= 9679 1
* 64 112
* 9674 112
+ 9681 9682
* 5939 127
* 9677 127
+ 9684 9685
= 9686 1
+ 8995 9682
+ 9040 9685
= 9689 9069
= 9685 1
* 6898 112
* 1 9692
* 6900 127
* 5 9694
= 9695 59
= 9694 1
* 5 5945
* 337 127
* 17 9699
= 9700 70
spec 6892 112 6893
refl 9698
law 9703
subst 9701 5945 8385 9702 9704
spec 6903 112 6904
subst 9697 9698 9003 9705 9706
refl 9693
law 9708
subst 9696 9692 9003 9707 9709
* 9677 1
* 5 6901
= 9711 9712
spec 85 6898 3110
spec 9713 112 9714
subst 9691 9693 9004 9710 9715
refl 9688
law 9717
subst 9690 9682 9004 9716 9718
+ 1 9685
= 9686 9720
* 5939 1
* 5 70
= 9722 9723
spec 85 5 3110
spec 9724 112 9725
refl 9683
law 9727
subst 9721 9681 8995 9726 9728
subst 9687 9688 9391 9719 9729
* 9678 1
+ 9722 9711
= 9731 9732
+ 2235 5
* 9734 1
+ 2236 59
= 9735 9736
all 9737
spec 80 64 2221
spec 9738 9674 9739
spec 9733 112 9740
subst 9680 9683 9391 9730 9741
= 8331 3115
= 8330 1
+ 5 6898
* 9745 1
+ 17 6900
* 9747 5
= 9748 1
+ 59 9536
* 6900 5
+ 69 9751
= 9752 1
+ 64 9536
+ 5939 9751
+ 5939 1
= 9755 9756
= 9751 1
* 5 5948
* 5 337
* 17 9760
= 9761 1
* 64 375
spec 9724 375 9725
* 69 337
= 9765 6878
= 70 3104
spec 66 5 2221
spec 9767 1 9768
refl 2478
law 9770
subst 9766 59 64 9769 9771
= 1 9765
spec 5961 1 5962
spec 84 375 9774
subst 9773 2478 9759 9775 9771
subst 9762 2478 9763 9772 9776
subst 9762 9763 9674 9764 9777
* 17 5978
= 9779 70
spec 6892 1 6893
refl 9537
law 9782
subst 9780 5922 5948 9781 9783
spec 6903 1 6904
subst 9758 9537 9759 9784 9785
subst 9758 9759 9674 9778 9786
refl 9754
law 9788
subst 9757 9536 9674 9787 9789
+ 1 9751
= 9752 9791
refl 9750
law 9793
subst 9792 59 64 9769 9794
subst 9753 9754 9675 9790 9795
* 9747 1
+ 70 6901
= 9797 9798
* 135 1
+ 478 59
= 9800 9801
all 9802
spec 80 5 2221
spec 9803 6898 9804
spec 9799 1 9805
subst 9749 9750 9675 9796 9806
= 8330 64
= 7212 1
* 8044 5
* 8115 17
= 9811 1
+ 238 6906
+ 8361 6908
= 9814 1
+ 5 6906
+ 17 6908
= 9817 25
refl 9816
law 9819
subst 9818 6906 6898 6911 9820
+ 1 6908
= 9814 9822
spec 56 5 2221
refl 9813
law 9825
subst 9823 238 5 9824 9826
subst 9815 9816 9745 9821 9827
spec 8563 5 8564
subst 9812 9813 9745 9828 9829
= 7212 3104
refl 377
law 9832
subst 9831 376 8044 8151 9833
subst 9809 9810 9745 9830 9834
refl 8323
law 9836
subst 9808 377 9745 9835 9837
subst 9744 9746 9675 9807 9838
subst 9743 8323 9675 9839 8990
subst 9673 9676 9391 9742 9840
refl 9670
law 9842
subst 9672 8324 9391 9841 9843
* 1 8331
= 8332 9845
refl 8325
law 9847
subst 9846 296 8160 8207 9848
subst 9390 9670 9392 9844 9849
subst 9390 9392 9025 9669 9850
refl 9387
law 9852
subst 9389 8325 9025 9851 9853
+ 1 8332
= 8333 9855
= 8329 1
+ 9005 9008
* 8044 9858
+ 5935 9028
* 8115 9860
= 9861 1
+ 9858 9015
+ 9860 1
+ 5935 9161
= 9864 9865
spec 9381 9008 9382
spec 9866 9015 9867
* 51 9858
* 375 9858
+ 9869 9870
* 51 9860
* 337 9860
+ 9872 9873
= 9874 1
+ 9858 9870
+ 9860 9873
= 9877 9864
= 9873 1
+ 9014 9011
spec 9303 9011 9304
* 375 9005
* 375 9008
+ 9882 9883
* 337 5935
* 337 9028
+ 9885 9886
= 9887 1
+ 9014 9883
+ 9035 9886
= 9890 9301
= 9886 1
* 375 9007
* 1 9893
* 337 9027
* 5 9895
= 9896 59
= 9895 1
* 375 9006
* 5 9899
* 337 8999
* 17 9901
= 9902 70
= 9901 1
* 375 234
* 127 9905
* 337 375
* 234 9907
= 9908 9541
spec 6892 234 6893
refl 9906
law 9911
subst 9909 9905 8999 9910 9912
* 9012 234
* 9033 1
* 234 5921
= 9915 9916
all 9553
spec 86 127 2221
spec 9918 375 9919
spec 9917 234 9920
* 9497 234
* 337 234
* 9923 375
= 9924 5948
spec 6892 127 6893
refl 9922
law 9927
subst 9925 9497 9012 9926 9928
= 1 9924
* 9923 1
* 337 9541
= 9931 9932
spec 6923 127 6924
spec 9933 234 9934
subst 9930 9922 9899 9935 9928
subst 9904 9922 9914 9929 9936
subst 9904 9914 9906 9921 9937
subst 9904 9906 9009 9913 9938
refl 9900
law 9940
subst 9903 9899 9009 9939 9941
* 6898 9006
spec 6903 9006 6904
* 6906 9006
* 6908 8999
* 1 8999
= 9946 9947
refl 9945
law 9949
subst 9948 6906 6898 6911 9950
= 1 9946
spec 6918 9006 6925
subst 9952 9945 9893 9953 9950
subst 9898 9945 9943 9951 9954
subst 9898 9943 9900 9944 9955
subst 9898 9900 9010 9942 9956
refl 9894
law 9958
subst 9897 9893 9010 9957 9959
* 5948 9007
* 9760 1
* 5 5921
= 9962 9963
spec 85 375 3110
spec 9964 9007 9965
* 5922 9007
* 5978 9027
* 1 9027
= 9968 9969
refl 9967
law 9971
subst 9970 5922 5948 9781 9972
= 1 9968
spec 6923 1 6924
spec 5981 9007 9975
subst 9974 9967 9883 9976 9972
subst 9892 9967 9961 9973 9977
subst 9892 9961 9894 9966 9978
subst 9892 9894 9011 9960 9979
refl 9889
law 9981
subst 9891 9883 9011 9980 9982
+ 1 9886
= 9887 9984
= 9885 1
* 375 3101
* 1 9987
* 337 5934
* 5 9989
= 9990 59
= 9989 1
* 5 9497
* 17 9923
= 9994 70
refl 9993
law 9996
subst 9995 9497 9012 9926 9997
* 6898 127
spec 6903 127 6904
* 6906 127
* 6908 234
= 10002 9534
refl 10001
law 10004
subst 10003 6906 6898 6911 10005
= 1 10002
spec 6918 127 6925
subst 10007 10001 9987 10008 10005
subst 9992 10001 9999 10006 10009
subst 9992 9999 9993 10000 10010
subst 9992 9993 9013 9998 10011
refl 9988
law 10013
subst 9991 9987 9013 10012 10014
* 5948 3101
spec 9964 3101 9965
* 5922 3101
* 5978 5934
* 1 5934
= 10019 10020
refl 10018
law 10022
subst 10021 5922 5948 9781 10023
= 1 10019
spec 5981 3101 9975
subst 10025 10018 9882 10026 10023
subst 9986 10018 10016 10024 10027
subst 9986 10016 9988 10017 10028
subst 9986 9988 9014 10015 10029
refl 9884
law 10031
subst 9985 9882 9014 10030 10032
subst 9888 9889 9880 9983 10033
* 337 9087
+ 9885 5921
= 10035 10036
* 298 8
* 298 1
+ 6919 10039
= 10038 10040
all 10041
spec 74 375 2221
spec 10042 9005 10043
spec 10037 9008 10044
subst 9879 9884 9880 10034 10045
subst 9879 9880 9015 9881 10046
refl 9876
law 10048
subst 9878 9870 9015 10047 10049
+ 1 9873
= 9874 10051
= 9872 1
* 51 9005
* 51 9008
+ 10054 10055
* 51 5935
* 51 9028
+ 10057 10058
= 10059 1
+ 9005 10055
+ 5935 10058
= 10062 9087
spec 56 9008 2221
refl 10061
law 10065
subst 10063 10055 9008 10064 10066
+ 1 10058
= 10059 10068
spec 56 9005 2221
refl 10056
law 10071
subst 10069 10054 9005 10070 10072
subst 10060 10061 9858 10067 10073
* 51 9087
+ 10057 55
= 10075 10076
spec 9658 9005 9659
spec 10077 9008 10078
subst 10053 10056 9858 10074 10079
refl 9871
law 10081
subst 10052 9869 9858 10080 10082
subst 9875 9876 9863 10050 10083
spec 8563 9858 8564
subst 9862 9871 9863 10084 10085
subst 9862 9863 9017 9868 10086
* 8044 8321
* 8115 8328
= 10089 8561
= 8328 1
* 1 5955
+ 64 10092
* 10093 127
+ 5939 6874
* 10095 234
= 10096 1
* 64 127
* 10092 127
+ 10098 10099
* 6874 234
+ 5997 10101
= 10102 1
+ 9005 10099
+ 5935 10101
= 10105 9087
= 10101 1
* 5955 127
* 1 10108
* 5957 234
* 5 10110
= 10111 59
= 10110 1
* 234 127
* 5 10114
* 17 9905
= 10116 70
spec 5949 127 5950
refl 10115
law 10119
subst 10117 10114 9006 10118 10120
spec 5960 127 5963
subst 10113 10115 9007 10121 10122
refl 10109
law 10124
subst 10112 10108 9007 10123 10125
* 6874 1
* 5 5958
= 10127 10128
spec 85 5955 3110
spec 10129 127 10130
subst 10107 10109 9008 10126 10131
refl 10104
law 10133
subst 10106 10099 9008 10132 10134
+ 1 10101
= 10102 10136
spec 9724 127 9725
refl 10100
law 10139
subst 10137 10098 9005 10138 10140
subst 10103 10104 9858 10135 10141
* 10095 1
+ 9722 10127
= 10143 10144
spec 9738 10092 9739
spec 10145 127 10146
subst 10097 10100 9858 10142 10147
= 8328 9534
= 8327 1
+ 1 9534
* 5 10151
* 17 9745
= 10153 1
* 5 9534
+ 59 10155
* 17 6898
+ 69 10157
= 10158 1
+ 64 10155
+ 5939 10157
= 10161 9756
= 10157 1
* 64 234
spec 9724 234 9725
= 5926 5948
refl 1539
law 10167
subst 10166 59 64 9769 10168
= 1 5926
spec 84 234 9774
subst 10170 1539 10155 10171 10168
subst 10163 1539 10164 10169 10172
subst 10163 10164 10092 10165 10173
refl 10160
law 10175
subst 10162 10155 10092 10174 10176
+ 1 10157
= 10158 10178
refl 10156
law 10180
subst 10179 59 64 9769 10181
subst 10159 10160 10093 10177 10182
* 112 8
+ 148 478
= 10184 10185
all 10186
spec 74 5 2221
spec 10187 1 10188
spec 72 9534 10189
subst 10154 10156 10093 10183 10190
= 8327 70
= 377 1
* 8160 1
= 9810 1
+ 55 9541
= 9813 1
+ 1 9541
= 9816 8
refl 10198
law 10200
subst 10199 9541 9534 9546 10201
+ 1 6906
= 9813 10203
spec 56 1 2221
refl 10196
law 10206
subst 10204 55 1 10205 10207
subst 10197 10198 10151 10202 10208
spec 8529 1 8530
subst 10195 10196 10151 10209 10210
= 377 64
refl 7209
law 10213
subst 10212 296 8160 8207 10214
subst 10193 10194 10151 10211 10215
refl 8320
law 10217
subst 10192 7209 10151 10216 10218
subst 10150 10152 10093 10191 10219
subst 10149 8320 10093 10220 8737
subst 10091 10094 9858 10148 10221
refl 10088
law 10223
subst 10090 8321 9858 10222 10224
* 1 8328
= 8329 10226
refl 8322
law 10228
subst 10227 376 8044 8151 10229
subst 9857 10088 9859 10225 10230
subst 9857 9859 9017 10087 10231
refl 8326
law 10233
subst 9856 8322 9017 10232 10234
subst 8334 9387 9026 9854 10235
subst 8334 9026 9021 9386 10236
subst 9022 8326 9021 10237 10234
* 5 8999
* 1 10239
+ 10240 9674
+ 10092 10241
+ 64 10242
+ 112 127
* 10243 10244
* 17 9029
* 5 10246
+ 10247 9677
+ 6874 10248
+ 5939 10249
* 10250 2298
= 10251 1
+ 8995 9005
+ 10253 9056
+ 9040 5935
+ 10255 9061
= 10256 1
+ 10255 1
= 10258 9121
spec 9445 9005 9446
spec 10259 9056 10260
subst 10257 9066 9021 9119 10261
* 64 10244
* 10242 10244
+ 10263 10264
* 5939 2298
* 10249 2298
+ 10266 10267
= 10268 1
+ 10253 10264
+ 10255 10267
= 10271 10258
= 10267 1
+ 8998 9008
+ 10274 9133
+ 9042 9028
+ 10276 9138
= 10277 1
+ 10276 1
= 10279 9187
* 112 9033
* 17 10281
+ 10282 5
+ 10283 1
+ 10282 8
= 10284 10285
all 10286
spec 23 8998 2221
spec 10287 9008 10288
spec 10280 9133 10289
subst 10278 9150 9056 9185 10290
* 10092 10244
* 10241 10244
+ 10292 10293
* 6874 2298
* 10248 2298
+ 10295 10296
= 10297 1
+ 10274 10293
+ 10276 10296
= 10300 10279
= 10296 1
+ 9002 9011
+ 10303 9207
+ 9045 9032
+ 10305 9212
= 10306 1
+ 10305 1
= 10308 9255
* 234 9239
* 112 10310
* 17 10311
+ 10312 5
+ 10313 1
+ 10312 8
= 10314 10315
all 10316
spec 23 9002 2221
spec 10317 9011 10318
spec 10309 9207 10319
subst 10307 9231 9133 9253 10320
* 10240 10244
* 9674 10244
+ 10322 10323
* 10247 2298
* 9677 2298
+ 10325 10326
= 10327 1
+ 10303 10323
+ 10305 10326
= 10330 10308
= 10326 1
* 9674 127
+ 9682 10333
* 9677 234
+ 9685 10335
= 10336 1
+ 9004 10333
+ 9048 10335
= 10339 9085
= 10335 1
* 1 9999
* 6900 234
* 5 10343
= 10344 59
= 10343 1
subst 10346 9993 9013 9998 10000
refl 10342
law 10348
subst 10345 9999 9013 10347 10349
spec 9713 127 9714
subst 10341 10342 9014 10350 10351
refl 10338
law 10353
subst 10340 10333 9014 10352 10354
+ 1 10335
= 10336 10356
refl 10334
law 10358
subst 10357 9682 9004 9716 10359
subst 10337 10338 9207 10355 10360
* 9677 128
+ 9685 9711
= 10362 10363
* 112 298
* 17 10365
* 10366 8
* 10366 5
* 10366 1
+ 10368 10369
= 10367 10370
all 10371
spec 74 9674 2221
spec 10372 112 10373
spec 10364 127 10374
subst 10332 10334 9207 10361 10375
refl 10329
law 10377
subst 10331 10323 9207 10376 10378
+ 1 10326
= 10327 10380
= 10325 1
* 10240 112
* 10240 127
+ 10383 10384
* 10247 127
* 10247 234
+ 10386 10387
= 10388 1
+ 9002 10384
+ 9045 10387
= 10391 9083
= 10387 1
* 10239 127
* 1 10394
* 10246 234
* 5 10396
= 10397 59
= 10396 1
* 8999 127
* 5 10400
* 9029 234
* 17 10402
= 10403 70
= 10402 1
* 234 9012
* 375 9033
= 10407 1
* 9006 375
* 8999 1
* 234 5922
= 10410 10411
spec 9918 234 9919
spec 10412 375 10413
* 10114 375
* 9905 337
= 10416 6878
refl 10415
law 10418
subst 10417 10114 9006 10118 10419
= 1 10416
* 9905 1
* 375 9541
= 10422 10423
spec 5982 127 5983
spec 10424 375 10425
subst 10421 10415 10406 10426 10419
subst 10408 10415 10409 10420 10427
subst 10408 10409 9009 10414 10428
* 234 9497
* 375 9923
= 10431 5922
refl 10430
law 10433
subst 10432 9497 9012 9926 10434
* 9029 1
* 375 5921
= 10436 10437
spec 5982 375 5983
spec 10438 127 10439
subst 10405 10430 10406 10435 10440
subst 10405 10406 9009 10429 10441
refl 10401
law 10443
subst 10404 10400 9009 10442 10444
* 10246 1
* 17 10436
= 10446 10447
spec 5961 8999 5962
spec 10448 127 10449
subst 10399 10401 9010 10445 10450
refl 10395
law 10452
subst 10398 10394 9010 10451 10453
* 10247 1
* 5 10446
= 10455 10456
spec 85 10239 3110
spec 10457 127 10458
subst 10393 10395 9011 10454 10459
refl 10390
law 10461
subst 10392 10384 9011 10460 10462
+ 1 10387
= 10388 10464
= 10386 1
* 10239 112
* 1 10467
* 10246 127
* 5 10469
= 10470 59
= 10469 1
* 8999 112
* 5 10473
* 9029 127
* 17 10475
= 10476 70
= 10475 1
* 234 5945
* 375 9699
= 10480 5922
refl 10479
law 10482
subst 10481 5945 8385 9702 10483
spec 10438 112 10439
subst 10478 10479 9478 10484 10485
subst 10478 9478 9000 9512 10486
refl 10474
law 10488
subst 10477 10473 9000 10487 10489
spec 10448 112 10449
subst 10472 10474 9001 10490 10491
refl 10468
law 10493
subst 10471 10467 9001 10492 10494
spec 10457 112 10458
subst 10466 10468 9002 10495 10496
refl 10385
law 10498
subst 10465 10383 9002 10497 10499
subst 10389 10390 10303 10463 10500
* 10247 128
+ 10386 10455
= 10502 10503
* 112 9239
* 17 10505
* 10506 8
* 10506 5
* 10506 1
+ 10508 10509
= 10507 10510
all 10511
spec 74 10240 2221
spec 10512 112 10513
spec 10504 127 10514
subst 10382 10385 10303 10501 10515
refl 10324
law 10517
subst 10381 10322 10303 10516 10518
subst 10328 10329 10304 10379 10519
* 10248 1
+ 10455 9711
= 10521 10522
+ 10506 5
* 10524 1
+ 10509 59
= 10525 10526
all 10527
spec 80 10240 2221
spec 10528 9674 10529
spec 10523 10244 10530
subst 10302 10324 10304 10520 10531
subst 10302 10304 9133 10321 10532
refl 10299
law 10534
subst 10301 10293 9133 10533 10535
+ 1 10296
= 10297 10537
= 10295 1
* 10092 112
+ 10540 10099
* 6874 127
+ 10542 10101
= 10543 1
+ 8998 10099
+ 9042 10101
= 10546 9076
refl 10545
law 10548
subst 10547 10099 9008 10132 10549
= 10543 10136
= 10542 1
* 1 9578
* 5957 127
* 5 10554
= 10555 59
= 10554 1
subst 10557 9572 8997 9577 9579
refl 10553
law 10559
subst 10556 9578 8997 10558 10560
spec 10129 112 10130
subst 10552 10553 8998 10561 10562
refl 10541
law 10564
subst 10551 10540 8998 10563 10565
subst 10544 10545 10274 10550 10566
* 6874 128
+ 10542 10127
= 10568 10569
* 17 8454
* 10571 8
* 10571 5
* 10571 1
+ 10573 10574
= 10572 10575
all 10576
spec 74 10092 2221
spec 10577 112 10578
spec 10570 127 10579
subst 10539 10541 10274 10567 10580
refl 10294
law 10582
subst 10538 10292 10274 10581 10583
subst 10298 10299 10275 10536 10584
* 10249 1
+ 10127 10521
= 10586 10587
+ 10571 5
* 10589 1
+ 10574 59
= 10590 10591
all 10592
spec 80 10092 2221
spec 10593 10241 10594
spec 10588 10244 10595
subst 10273 10294 10275 10585 10596
subst 10273 10275 9056 10291 10597
refl 10270
law 10599
subst 10272 10264 9056 10598 10600
+ 1 10267
= 10268 10602
= 10266 1
+ 9681 10098
+ 9684 5997
= 10606 1
+ 8995 10098
+ 9040 5997
= 10609 9069
refl 10608
law 10611
subst 10610 10098 9005 10138 10612
+ 1 5997
= 10606 10614
refl 10605
law 10616
subst 10615 9681 8995 9726 10617
subst 10607 10608 10253 10613 10618
* 5939 128
+ 9684 9722
= 10620 10621
* 2235 8
* 2235 5
+ 10624 2236
= 10623 10625
all 10626
spec 74 64 2221
spec 10627 112 10628
spec 10622 127 10629
subst 10604 10605 10253 10619 10630
refl 10265
law 10632
subst 10603 10263 10253 10631 10633
subst 10269 10270 10254 10601 10634
* 10250 1
+ 9722 10586
= 10636 10637
spec 9738 10242 9739
spec 10638 10244 10639
subst 10252 10265 10254 10635 10640
subst 10252 10254 9021 10262 10641
* 10243 233
* 10250 1686
= 10644 10636
+ 1 234
= 2051 10646
spec 15 127 2221
spec 10647 112 10648
refl 10643
law 10650
subst 10645 233 10244 10649 10651
* 1 1686
= 8318 10653
= 8317 1
* 9745 10151
* 9747 9745
= 10657 1
+ 10093 10241
+ 10095 1
+ 6874 1
+ 5939 10661
= 10660 10662
+ 9734 1
+ 2235 8
= 10664 10665
all 10666
spec 23 64 2221
spec 10667 10092 10668
spec 10663 10241 10669
* 6898 10151
+ 10152 10671
* 6900 9745
+ 10153 10673
= 10674 1
+ 10093 10671
+ 10095 10673
= 10677 10660
= 10673 1
+ 9674 10240
+ 9677 1
+ 1 9677
= 10681 10682
spec 15 9674 2221
spec 10683 10240 10684
* 6898 9534
+ 9536 10686
* 6900 6898
+ 9751 10688
= 10689 1
+ 9674 10686
+ 9677 10688
= 10692 10681
= 10688 1
* 5 9947
* 5 9029
* 17 10696
= 10697 1
* 64 8999
spec 9724 8999 9725
* 59 8999
* 69 9029
* 1 9029
= 10702 10703
refl 10701
law 10705
subst 10704 59 64 9769 10706
= 1 10702
spec 84 8999 9774
subst 10708 10701 10695 10709 10706
subst 10698 10701 10699 10707 10710
subst 10698 10699 10240 10700 10711
* 375 9534
* 5 10713
* 337 6898
* 17 10715
= 10716 70
= 10715 1
* 1 9905
* 5 9907
= 10720 59
refl 10719
law 10722
subst 10721 9905 8999 9910 10723
* 5948 234
spec 9964 234 9965
* 5922 234
* 5978 375
= 10728 5948
refl 10727
law 10730
subst 10729 5922 5948 9781 10731
= 1 10728
spec 5981 234 9975
subst 10733 10727 10713 10734 10731
subst 10718 10727 10725 10732 10735
subst 10718 10725 10719 10726 10736
subst 10718 10719 9947 10724 10737
refl 10714
law 10739
subst 10717 10713 9947 10738 10740
spec 6903 9534 6904
subst 10694 10714 10695 10741 10742
subst 10694 10695 10240 10712 10743
refl 10691
law 10745
subst 10693 10686 10240 10744 10746
+ 1 10688
= 10689 10748
refl 10687
law 10750
subst 10749 9536 9674 9787 10751
subst 10690 10691 10680 10747 10752
* 6900 8
+ 9751 6901
= 10754 10755
* 10365 8
* 10365 5
* 10365 1
+ 10758 10759
= 10757 10760
all 10761
spec 74 6898 2221
spec 10762 1 10763
spec 10756 9534 10764
subst 10679 10687 10680 10753 10765
subst 10679 10680 10241 10685 10766
refl 10676
law 10768
subst 10678 10671 10241 10767 10769
+ 1 10673
= 10674 10771
refl 10672
law 10773
subst 10772 10152 10093 10191 10774
subst 10675 10676 10659 10770 10775
spec 9799 10151 9805
subst 10658 10672 10659 10776 10777
subst 10658 10659 10243 10670 10778
* 9745 7209
* 9747 377
= 10781 9797
refl 10780
law 10783
subst 10782 7209 10151 10216 10784
* 1 377
= 8317 10786
refl 7210
law 10788
subst 10787 377 9745 9835 10789
subst 10655 10780 10656 10785 10790
subst 10655 10656 10243 10779 10791
refl 7211
law 10793
subst 10654 7210 10243 10792 10794
subst 8319 10643 10245 10652 10795
subst 8319 10245 9021 10642 10796
subst 8319 9021 8326 10238 10797
subst 8319 8326 7212 8994 10798
mp 7213 8316 10799
mp 7208 2221 10800
intro 10801
gen 10802
mp 5838 5839 10803
intro 10804
dne 10805
mp 7177 2221 10806
intro 10807
gen 10808
mp 5838 5839 10809
intro 10810
dne 10811
mp 7144 2221 10812
intro 10813
gen 10814
mp 5838 5839 10815
intro 10816
dne 10817
intro 10818
intro 10819
intro 10820
gen 10821
gen 10822
gen 10823
gen 10824
gen 10825
mp 1724 7119 10826
intro 10827
mp 1211 2221 2221
intro 10829
intro 10830
mp 1213 2221 10831
intro 10832
dne 10833
spec 1106 112 2221
mp 1034 10835 2221
intro 10836
mp 1108 10834 10837
= 5931 112
= 5932 127
* 2224 337
= 10841 234
* 10114 298
= 10843 375
* 9905 327
= 10845 1
= 1 337
= 4847 1122
imp 10848 89
all 10849
imp 10850 89
+ 1127 327
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10851 10857
imp 10858 89
imp 10859 89
imp 1118 10860
imp 10861 89
imp 10862 89
imp 252 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
= 6074 2637
imp 10872 89
all 10873
imp 10874 89
+ 2642 253
= 17 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10875 10881
imp 10882 89
imp 10883 89
imp 2634 10884
imp 10885 89
imp 10886 89
imp 252 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
= 374 2637
imp 10896 89
all 10897
imp 10898 89
+ 2642 112
= 17 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
imp 10907 89
imp 2634 10908
imp 10909 89
imp 10910 89
imp 252 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
= 337 1
imp 10919 10920
imp 10895 10921
= 374 2822
imp 10923 89
all 10924
imp 10925 89
+ 2827 112
= 17 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10926 10932
imp 10933 89
imp 10934 89
imp 2819 10935
imp 10936 89
imp 10937 89
imp 252 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 104
imp 2847 10947
all 10948
spec 1441 253 2221
spec 10949 375 10950
spec 10922 17 10951
mp 10871 10952 2221
mp 1147 10953 2221
refl 375
law 10955
subst 10847 375 17 10954 10956
* 9534 327
= 10958 112
= 1 375
= 4070 1159
imp 10961 89
all 10962
imp 10963 89
+ 1164 298
= 17 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10964 10970
imp 10971 89
imp 10972 89
imp 1155 10973
imp 10974 89
imp 10975 89
imp 252 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
= 374 1122
imp 10985 89
all 10986
imp 10987 89
+ 1127 112
= 17 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10988 10994
imp 10995 89
imp 10996 89
imp 1118 10997
imp 10998 89
imp 10999 89
imp 252 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
= 375 1
imp 11008 11009
imp 10871 11010
imp 10919 104
imp 2662 11012
all 11013
spec 1441 327 2221
spec 11014 234 11015
spec 11011 5 11016
mp 10984 11017 2221
mp 1184 11018 2221
refl 234
law 11020
subst 10960 234 5 11019 11021
* 70 327
= 11023 112
= 1 234
= 1097 1513
imp 11026 89
all 11027
imp 11028 89
+ 1518 337
= 17 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11029 11035
imp 11036 89
imp 11037 89
imp 1510 11038
imp 11039 89
imp 11040 89
imp 252 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
= 4070 1478
imp 11050 89
all 11051
imp 11052 89
+ 1483 298
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 1475 11062
imp 11063 89
imp 11064 89
imp 252 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
= 234 1
imp 2753 11074
imp 11073 11075
= 374 1159
imp 11077 89
all 11078
imp 11079 89
+ 1164 112
= 17 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
imp 11088 89
imp 1155 11089
imp 11090 89
imp 11091 89
imp 252 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 104
imp 1184 11101
all 11102
spec 1441 337 2221
spec 11103 127 11104
spec 11076 1 11105
mp 11049 11106 2221
imp 734 292
all 11108
all 11109
* 373 5
s 11111
= 336 11112
imp 11113 89
all 11114
imp 11115 89
* 1 11112
+ 11117 127
= 17 11118
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
imp 11116 11123
imp 11124 89
imp 11125 89
imp 11110 11126
imp 11127 89
imp 11128 89
imp 252 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
+ 327 337
= 1109 11138
+ 1 127
+ 1 298
= 11140 11141
= 127 298
imp 11142 11143
= 10646 13
= 234 5
imp 11145 11146
all 11147
spec 46 112 2221
spec 11148 337 11149
spec 11144 327 11150
+ 253 127
= 11152 1
+ 253 298
= 1 11154
refl 11138
law 11156
subst 11155 11138 253 2221 11157
subst 11153 253 11138 11158 2221
mp 11139 11151 11159
subst 11137 112 337 11160 2221
mp 2568 11107 11161
refl 127
law 11163
subst 11025 127 1 11162 11164
subst 11024 1 127 11165 2221
subst 10959 5 234 11022 11166
subst 10846 17 375 10957 11167
intro 11168
mp 1186 2221 2221
intro 11170
intro 11171
mp 1188 2221 11172
intro 11173
dne 11174
mp 1186 11169 11175
intro 11176
mp 403 2221 2221
intro 11178
intro 11179
mp 1188 2221 11180
intro 11181
dne 11182
mp 403 11177 11183
intro 11184
mp 1189 2221 2221
intro 11186
intro 11187
mp 1191 2221 11188
intro 11189
dne 11190
mp 1189 11185 11191
intro 11192
mp 1184 2221 2221
intro 11194
intro 11195
mp 1191 2221 11196
intro 11197
dne 11198
mp 1184 11193 11199
intro 11200
mp 1192 2221 2221
intro 11202
intro 11203
mp 1194 2221 11204
intro 11205
dne 11206
mp 1192 11201 11207
intro 11208
mp 1147 2221 2221
intro 11210
intro 11211
mp 1194 2221 11212
intro 11213
dne 11214
mp 1147 11209 11215
intro 11216
mp 1195 2221 2221
intro 11218
intro 11219
mp 1197 2221 11220
intro 11221
dne 11222
mp 1195 11217 11223
intro 11224
mp 1110 2221 2221
intro 11226
intro 11227
mp 1197 2221 11228
intro 11229
dne 11230
mp 1110 11225 11231
intro 11232
mp 1198 11233 2221
mp 10844 2221 11234
intro 11235
gen 11236
mp 1200 2221 11237
intro 11238
dne 11239
mp 10842 2221 11240
intro 11241
gen 11242
mp 1203 2221 11243
intro 11244
dne 11245
mp 10840 2221 11246
intro 11247
gen 11248
mp 1206 2221 11249
intro 11250
dne 11251
mp 10839 2221 11252
intro 11253
gen 11254
mp 1209 10838 11255
intro 11256
dne 11257
intro 11258
intro 11259
intro 11260
intro 11261
intro 11262
gen 11263
gen 11264
gen 11265
gen 11266
gen 11267
gen 11268
gen 11269
mp 1454 10828 11270
intro 11271
= 336 7028
imp 11273 89
all 11274
imp 11275 89
+ 7033 127
= 17 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11276 11282
imp 11283 89
imp 11284 89
imp 7026 11285
imp 11286 89
imp 11287 89
imp 252 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 7053 104
imp 11296 11297
all 11298
all 11299
imp 1441 11300
all 11301
imp 1341 104
imp 1282 11303
all 11304
all 11305
ind 1441
spec 1343 5 2221
mp 1282 11308 2221
subst 5158 51 1 7014 11309
intro 11310
intro 11311
gen 11312
gen 11313
mp 11306 11307 11314
= 17 527
imp 11316 89
imp 403 11317
imp 11318 89
imp 11319 89
all 11320
= 169 299
imp 11322 89
all 11323
imp 11324 89
imp 11325 292
all 11326
all 11327
* 3622 5
s 11329
= 374 11330
imp 11331 89
all 11332
imp 11333 89
* 1 11330
+ 11335 112
= 17 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11334 11341
imp 11342 89
imp 11343 89
imp 11328 11344
imp 11345 89
imp 11346 89
imp 252 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
= 5 789
imp 11356 89
imp 5891 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11355 11362
spec 1412 17 2221
spec 11363 5 11364
mp 11296 11365 2221
= 17 789
imp 11367 89
imp 5891 11368
imp 11369 89
imp 11370 89
all 11371
= 336 11330
imp 11373 89
all 11374
imp 11375 89
+ 11335 127
= 17 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 11328 11385
imp 11386 89
imp 11387 89
imp 252 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
= 169 1043
imp 11397 89
all 11398
imp 11399 89
imp 11400 292
all 11401
all 11402
* 3996 5
s 11404
= 374 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 112
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 89
imp 11403 11419
imp 11420 89
imp 11421 89
imp 252 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
= 5 7209
imp 11431 89
imp 5836 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11430 11437
spec 1412 112 2221
spec 11438 5 11439
mp 11396 11440 2221
= 8336 1
mp 11367 2221 2221
intro 11443
intro 11444
mp 11369 2221 11445
intro 11446
dne 11447
subst 4400 17 789 11448 4402
= 8336 7209
imp 5836 5158
imp 326 11451
imp 2395 104
imp 1820 11453
all 11454
spec 11455 5 2221
spec 11452 1 11456
= 112 786
imp 11458 89
imp 365 11459
mp 365 2221 2221
intro 11461
intro 11462
mp 11460 2221 11463
intro 11464
dne 11465
mp 365 11457 11466
mp 5891 2221 2221
intro 11468
intro 11469
mp 11369 2221 11470
intro 11471
dne 11472
mp 5891 11467 11473
refl 786
law 11475
subst 11450 5 1 11474 11476
subst 11442 789 17 11449 11477
mp 11458 2221 2221
intro 11479
intro 11480
mp 11460 2221 11481
intro 11482
dne 11483
subst 5930 786 17 11478 11484
mp 4372 2221 11485
intro 11486
gen 11487
mp 11372 11441 11488
intro 11489
dne 11490
mp 37 2221 11491
intro 11492
gen 11493
mp 11321 11366 11494
intro 11495
dne 11496
intro 11497
intro 11498
gen 11499
gen 11500
intro 11501
gen 11502
mp 11302 11315 11503
mp 1442 11272 11504
intro 11505
imp 11321 89
= 112 789
imp 11508 89
imp 5891 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
s 8336
= 7 11515
imp 11516 89
all 11517
imp 11518 89
* 1 11515
+ 11520 5
= 112 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11519 11526
imp 11527 89
imp 11528 89
all 11529
= 234 265
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 263 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
all 11540
spec 559 5 2221
spec 11541 1 11542
spec 557 112 11543
= 127 7209
imp 11545 89
imp 5836 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
spec 11549 1 2221
= 127 245
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 243 11557
imp 11558 89
= 375 265
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 263 11564
imp 11565 89
= 375 284
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 282 11571
imp 11572 89
imp 11566 11573
imp 369 11574
all 11575
all 11576
= 169 378
imp 11578 89
all 11579
imp 11580 89
+ 383 17
= 127 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 11577 11590
imp 11591 89
imp 11592 89
imp 11559 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
spec 5889 17 2221
s 8361
= 237 11600
imp 11601 89
all 11602
imp 11603 89
* 1 11600
+ 11605 51
= 112 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11604 11611
imp 11612 89
* 276 127
s 11614
= 275 11615
imp 11616 89
all 11617
imp 11618 89
* 1 11615
+ 11620 273
= 234 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 11619 11626
imp 11627 89
imp 962 11628
imp 1372 11629
all 11630
all 11631
imp 11632 11529
imp 11633 89
imp 11634 89
imp 11613 11635
imp 11636 89
spec 11596 5 2221
mp 11613 2221 2221
= 7 607
imp 11640 89
all 11641
imp 11642 89
* 1 607
+ 11644 5
= 375 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11643 11650
imp 11651 89
+ 11112 1
* 3183 234
s 11654
= 11653 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 11111
= 375 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
imp 11652 11668
imp 4167 11669
* 276 375
s 11671
= 275 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 273
= 337 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 749 11685
imp 11400 11686
all 11687
spec 11688 5 2221
spec 11670 1 11689
= 2410 338
imp 11691 89
all 11692
imp 11693 89
= 2584 5
imp 11695 89
all 11696
imp 11697 89
= 374 5
imp 11699 89
all 11700
imp 11701 89
imp 11698 11702
imp 4134 11703
imp 108 4381
imp 3428 11705
all 11706
spec 125 6 2221
spec 11707 375 11708
spec 11704 376 11709
mp 1372 11710 2221
spec 102 375 2221
mp 11694 11711 11712
mp 7023 11690 11713
mp 962 11714 2221
intro 11715
intro 11716
gen 11717
gen 11718
mp 11632 2221 11719
mp 11528 11720 2221
intro 11721
mp 11634 11639 11722
intro 11723
mp 11637 11638 11724
intro 11725
mp 11598 11599 11726
intro 11727
mp 5891 2221 11728
+ 1377 1
* 1643 17
s 11731
= 11730 11732
imp 11733 89
all 11734
imp 11735 89
* 1 11732
+ 11737 1376
= 112 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11736 11743
imp 11744 89
= 336 11732
imp 11746 89
all 11747
imp 11748 89
+ 11737 127
= 112 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
* 3622 112
s 11758
= 297 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 234
= 127 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
= 7 11759
imp 11773 89
all 11774
imp 11775 89
+ 11764 5
= 127 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 5930
imp 11772 11785
* 3996 127
s 11787
= 169 11788
imp 11789 89
all 11790
imp 11791 89
* 1 11788
+ 11793 17
= 234 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11792 11799
imp 11800 89
= 7 11788
imp 11802 89
all 11803
imp 11804 89
+ 11793 5
= 234 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11805 11811
imp 11812 89
imp 11813 104
imp 11801 11814
all 11815
= 169 607
imp 11817 89
all 11818
imp 11819 89
+ 11644 17
= 375 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11820 11826
imp 11827 89
imp 11652 104
imp 11828 11829
all 11830
all 11831
= 337 685
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 683 11837
imp 11838 89
= 337 835
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 834 11844
imp 11845 89
imp 11846 104
imp 11839 11847
all 11848
all 11849
all 11850
spec 848 17 2221
spec 11851 5 11852
spec 11832 335 11853
spec 11816 112 11854
spec 11786 789 11855
mp 11757 11856 2221
= 297 296
imp 11858 89
all 11859
imp 11860 89
= 2237 376
imp 11862 89
all 11863
imp 11864 89
s 8339
= 7 11866
imp 11867 89
all 11868
imp 11869 89
* 1 11866
+ 11871 5
= 127 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11870 11877
imp 11878 89
+ 378 1
= 11880 11759
imp 11881 89
all 11882
imp 11883 89
+ 11764 377
= 127 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11884 11890
imp 11891 89
imp 11879 11892
imp 11865 11893
imp 7023 11629
all 11895
spec 11896 127 2221
spec 11894 1 11897
spec 92 335 2221
mp 11861 11898 11899
mp 11528 11900 2221
mp 11745 11857 11901
mp 11508 11729 11902
intro 11903
mp 11511 11552 11904
intro 11905
mp 11551 2221 11906
intro 11907
gen 11908
mp 11530 11544 11909
intro 11910
dne 11911
intro 11912
mp 1356 2221 2221
intro 11914
intro 11915
mp 1358 2221 11916
intro 11917
dne 11918
mp 1356 11913 11919
intro 11920
mp 994 2221 2221
intro 11922
intro 11923
mp 1358 2221 11924
intro 11925
dne 11926
mp 994 11921 11927
intro 11928
mp 1359 2221 2221
intro 11930
intro 11931
mp 1361 2221 11932
intro 11933
dne 11934
mp 1359 11929 11935
intro 11936
mp 252 2221 2221
intro 11938
intro 11939
mp 1361 2221 11940
intro 11941
dne 11942
mp 252 11937 11943
intro 11944
mp 1362 11945 2221
mp 11514 2221 11946
intro 11947
gen 11948
mp 1364 2221 11949
intro 11950
dne 11951
mp 11507 2221 11952
intro 11953
gen 11954
mp 1367 2221 11955
intro 11956
dne 11957
intro 11958
gen 11959
gen 11960
mp 1413 11506 11961
intro 11962
= 5 51
= 17 51
= 336 11600
imp 11966 89
all 11967
imp 11968 89
+ 11605 127
= 112 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 11969 11975
imp 11976 89
= 7 11600
imp 11978 89
all 11979
imp 11980 89
+ 11605 5
= 112 11982
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 11981 11987
imp 11988 89
imp 11989 4376
imp 11977 11990
s 8364
= 169 11992
imp 11993 89
all 11994
imp 11995 89
* 1 11992
+ 11997 17
= 127 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11996 12003
imp 12004 89
= 7 11992
imp 12006 89
all 12007
imp 12008 89
+ 11997 5
= 127 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12009 12015
imp 12016 89
imp 12017 104
imp 12005 12018
all 12019
= 375 685
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 683 12025
imp 12026 89
= 375 835
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 834 12032
imp 12033 89
imp 12034 104
imp 12027 12035
all 12036
all 12037
all 12038
spec 848 5 2221
spec 12039 1 12040
spec 846 0 12041
spec 12020 17 12042
spec 11991 51 12043
mp 1329 12044 2221
mp 252 12045 2221
intro 12046
mp 1329 2221 2221
intro 12048
intro 12049
mp 1331 2221 12050
intro 12051
dne 12052
mp 1329 12047 12053
intro 12054
mp 443 2221 2221
intro 12056
intro 12057
mp 1331 2221 12058
intro 12059
dne 12060
mp 443 12055 12061
intro 12062
mp 1332 2221 2221
intro 12064
intro 12065
mp 1334 2221 12066
intro 12067
dne 12068
mp 1332 12063 12069
intro 12070
mp 1334 2221 11940
intro 12072
dne 12073
mp 252 12071 12074
intro 12075
mp 1335 12076 2221
mp 11965 2221 12077
intro 12078
gen 12079
mp 1337 2221 12080
intro 12081
dne 12082
mp 11964 2221 12083
intro 12084
gen 12085
mp 1340 2221 12086
intro 12087
dne 12088
intro 12089
gen 12090
mp 1344 11963 12091
intro 12092
imp 204 89
spec 780 1 2221
spec 779 5 12095
mp 12094 12096 2221
mp 186 2221 12097
intro 12098
dne 12099
intro 12100
gen 12101
gen 12102
mp 1317 12093 12103
intro 12104
imp 440 1231
= 2 17
imp 12107 89
all 12108
imp 12109 89
= 1233 234
imp 326 1291
imp 12112 89
imp 12113 89
imp 12111 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12110 12128
imp 12129 89
imp 12106 12130
imp 12131 89
* 55 51
= 12133 1
+ 0 5
= 12135 5
+ 0 17
= 12137 17
= 12133 5
= 374 0
imp 12140 89
all 12141
imp 12142 89
imp 12143 1231
= 2 112
imp 12145 89
all 12146
imp 12147 89
= 1233 375
imp 1070 1291
imp 12150 89
imp 12151 89
imp 12149 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12148 12166
imp 12167 89
imp 12144 12168
imp 12169 89
imp 12139 12170
imp 1402 12171
imp 455 12172
imp 1437 12173
imp 12138 12174
= 1233 112
= 336 0
imp 12177 89
all 12178
imp 12179 89
imp 12180 1231
= 2 127
imp 12182 89
all 12183
imp 12184 89
= 1233 337
imp 1796 1291
imp 12187 89
imp 12188 89
imp 12186 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12185 12203
imp 12204 89
imp 12181 12205
imp 12206 89
imp 1284 12207
imp 403 12208
imp 1282 12209
imp 5565 12210
imp 12176 12211
all 12212
+ 0 127
= 12214 127
= 297 0
imp 12216 89
all 12217
imp 12218 89
imp 12219 1231
= 2 234
imp 12221 89
all 12222
imp 12223 89
= 1233 298
imp 1503 1291
imp 12226 89
imp 12227 89
imp 12225 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12224 12242
imp 12243 89
imp 12220 12244
imp 12245 89
imp 1284 12246
imp 5891 12247
imp 1282 12248
imp 1258 12249
imp 12215 12250
all 12251
all 12252
= 2237 0
imp 12254 89
all 12255
imp 12256 89
imp 12257 1231
= 2 375
imp 12259 89
all 12260
imp 12261 89
= 1233 327
imp 3596 1291
imp 12264 89
imp 12265 89
imp 12263 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12262 12280
imp 12281 89
imp 12258 12282
imp 12283 89
imp 1284 12284
imp 403 12285
imp 1282 12286
imp 326 12287
imp 12111 12288
all 12289
all 12290
all 12291
= 1097 0
imp 12293 89
all 12294
imp 12295 89
imp 12296 1102
= 2 337
imp 12298 89
all 12299
imp 12300 89
= 1233 253
imp 1282 1190
imp 12303 89
imp 12304 89
imp 1147 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12301 12322
imp 12323 89
imp 12297 12324
imp 12325 89
imp 1096 12326
imp 403 12327
imp 1282 12328
imp 1070 12329
imp 12149 12330
all 12331
all 12332
all 12333
all 12334
spec 5780 0 5781
spec 12335 51 12336
spec 12292 5 12337
spec 12253 1 12338
spec 12213 51 12339
spec 12175 1 12340
spec 3 5 2221
mp 12136 12341 12342
mp 987 12343 2221
mp 455 12344 2221
mp 987 12345 2221
* 238 51
= 12347 1
= 12347 52
refl 12133
law 12350
subst 12349 55 1 10205 12351
subst 12348 52 1 5797 12352
mp 12134 12346 12353
mp 12132 2221 12354
intro 12355
gen 12356
mp 1030 5493 12357
intro 12358
dne 12359
gen 12360
mp 1313 12105 12361
intro 12362
spec 181 375 2221
= 2410 5
imp 12365 89
all 12366
imp 12367 89
= 4070 5
imp 12369 89
all 12370
imp 12371 89
imp 12368 12372
imp 4717 12373
= 4847 17
imp 12375 89
all 12376
imp 12377 89
= 4847 5
imp 12379 89
all 12380
imp 12381 89
imp 108 12382
imp 12378 12383
all 12384
spec 125 376 2221
spec 12385 234 12386
spec 12374 375 12387
mp 1101 12388 2221
mp 1108 12389 10837
mp 5700 12364 12390
intro 12391
dne 12392
intro 12393
mp 1103 2221 12394
+ 298 375
= 12396 327
imp 2395 2665
imp 12398 89
imp 12399 89
imp 2119 12400
imp 12401 89
imp 12402 89
imp 3596 12403
imp 12404 89
imp 12405 89
imp 12397 12406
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
spec 1208 112 2221
+ 337 234
= 12419 298
= 1097 1478
imp 12421 89
all 12422
imp 12423 89
+ 1483 337
= 17 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 89
imp 1475 12433
imp 12434 89
imp 12435 89
imp 252 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 8618 89
imp 5836 12445
imp 12446 89
imp 12447 89
imp 1538 12448
imp 12449 89
imp 12450 89
imp 12444 12451
imp 12452 89
imp 12453 89
imp 12420 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
spec 12415 17 2221
= 3870 337
= 2237 1513
imp 12465 89
all 12466
imp 12467 89
+ 1518 375
= 17 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 89
imp 1510 12477
imp 12478 89
imp 12479 89
imp 252 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 8610 89
imp 5891 12489
imp 12490 89
imp 12491 89
imp 1070 12492
imp 12493 89
imp 12494 89
imp 12488 12495
imp 12496 89
imp 12497 89
imp 12464 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
spec 12460 5 2221
spec 12501 1 2221
mp 1034 2221 2221
mp 1070 2221 2221
mp 1094 2221 2221
mp 1096 11178 2221
intro 12509
mp 1617 12508 12510
intro 12511
mp 1734 12507 12512
intro 12513
mp 1737 12506 12514
intro 12515
mp 1740 12505 12516
intro 12517
mp 12503 12504 12518
intro 12519
mp 12462 12463 12520
intro 12521
mp 12417 12418 12522
intro 12523
intro 12524
mp 1211 12395 12525
intro 12526
intro 12527
intro 12528
intro 12529
intro 12530
intro 12531
gen 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 1226 12363 12539
intro 12540
imp 1368 89
all 12542
imp 12543 89
imp 1031 12544
all 12545
imp 1341 89
all 12547
imp 12548 89
ind 1031
spec 12547 51 2221
mp 455 12551 2221
intro 12552
mp 12549 12550 12553
imp 7053 89
all 12555
imp 12556 89
spec 12555 58 2221
* 296 112
s 12559
+ 12560 1
= 12561 7028
imp 12562 89
all 12563
imp 12564 89
+ 7033 12559
= 17 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12565 12571
imp 12572 89
imp 12573 89
imp 7026 12574
imp 12575 89
imp 12576 89
imp 252 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 1402 12585
spec 1027 5 2221
spec 12586 1 12587
mp 987 12588 2221
mp 1025 12558 12589
intro 12590
mp 12557 2221 12591
intro 12592
gen 12593
mp 1030 2221 12594
intro 12595
dne 12596
intro 12597
gen 12598
mp 12546 12554 12599
mp 1032 12541 12600
intro 12601
* 296 127
s 12603
+ 12604 1
= 12605 7028
imp 12606 89
all 12607
imp 12608 89
+ 7033 12603
= 17 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12609 12615
imp 12616 89
imp 12617 89
imp 7026 12618
imp 12619 89
imp 12620 89
imp 252 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
* 376 234
s 12630
+ 12631 1
= 12632 11330
imp 12633 89
all 12634
imp 12635 89
+ 11335 12630
= 17 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
imp 12644 89
imp 11328 12645
imp 12646 89
imp 12647 89
imp 252 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
= 7 604
imp 12657 89
all 12658
imp 12659 89
* 1 604
+ 12661 5
= 375 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12660 12667
imp 12668 89
imp 12669 272
imp 11325 12670
all 12671
all 12672
imp 12673 89
imp 12644 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 749 272
imp 11400 12682
all 12683
all 12684
imp 12685 89
imp 11418 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
* 373 17
= 327 908
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 906 12700
imp 12701 89
imp 12702 272
imp 900 12703
all 12704
all 12705
imp 12706 89
imp 896 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
all 12715
all 12716
spec 931 5 2221
spec 12717 1 12718
spec 929 373 12719
spec 12694 12695 12720
* 338 375
s 12722
+ 12723 1
= 12724 11405
imp 12725 89
all 12726
imp 12727 89
+ 11410 12722
= 17 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 12728 12734
imp 12735 89
imp 12736 89
imp 11403 12737
imp 12738 89
imp 12739 89
imp 252 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
* 299 337
s 12749
+ 12750 1
= 12751 4277
imp 12752 89
all 12753
imp 12754 89
+ 4282 12749
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 89
imp 4275 12764
imp 12765 89
imp 12766 89
imp 252 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
= 112 245
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 243 12780
imp 12781 89
= 234 284
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 282 12787
imp 12788 89
imp 11537 12789
imp 11400 12790
all 12791
all 12792
= 112 12729
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 12728 12798
imp 12799 89
imp 12800 89
imp 12793 12801
imp 12802 89
imp 12803 89
imp 12782 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
spec 12773 5 2221
spec 12807 1 2221
= 237 11992
imp 12812 89
all 12813
imp 12814 89
+ 11997 51
= 127 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12815 12821
imp 12822 89
= 456 376
imp 12824 89
all 12825
imp 12826 89
= 456 338
imp 12828 89
all 12829
imp 12830 89
* 51 127
s 12832
= 7 12833
imp 12834 89
all 12835
imp 12836 89
* 1 12833
+ 12838 5
= 234 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12837 12844
imp 12845 89
imp 12846 11989
imp 12831 12847
spec 12672 0 2221
spec 12848 51 12849
spec 460 234 2221
mp 12827 12850 12851
mp 12823 12852 2221
mp 252 2221 12853
= 5 337
imp 12855 89
* 276 234
s 12857
= 275 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 273
= 375 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
= 4258 299
imp 12872 89
all 12873
imp 12874 89
= 3184 1043
imp 12876 89
all 12877
imp 12878 89
* 3183 375
s 12880
= 7 12881
imp 12882 89
all 12883
imp 12884 89
* 1 12881
+ 12886 5
= 337 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12885 12892
imp 12893 89
* 3183 127
s 12895
= 7 12896
imp 12897 89
all 12898
imp 12899 89
* 1 12896
+ 12901 5
= 234 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12900 12907
imp 12908 89
imp 12894 12909
imp 12879 12910
imp 915 12669
imp 4272 12912
all 12913
spec 12914 6 2221
spec 12911 58 12915
= 3184 6
imp 12917 89
all 12918
imp 12919 89
imp 11702 12920
spec 175 6 2221
spec 12921 337 12922
mp 369 12923 2221
mp 12875 12916 12924
= 374 327
imp 12926 89
all 12927
imp 12928 89
* 373 375
s 12930
= 7 12931
imp 12932 89
all 12933
imp 12934 89
* 1 12931
+ 12936 5
= 337 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12935 12942
imp 12943 89
= 11653 12881
imp 12945 89
all 12946
imp 12947 89
+ 12886 11111
= 337 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
imp 12944 12956
imp 12929 12957
* 276 337
s 12959
= 275 12960
imp 12961 89
all 12962
imp 12963 89
* 1 12960
+ 12965 273
= 298 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12964 12971
imp 12972 89
imp 915 12973
imp 257 12974
all 12975
spec 12976 5 2221
spec 12958 1 12977
mp 369 12978 2221
all 12914
imp 1917 948
all 12981
all 12982
= 374 1043
imp 12984 89
all 12985
imp 12986 89
imp 842 12944
imp 12987 12988
imp 12983 12989
* 168 327
s 12991
= 7 12992
imp 12993 89
all 12994
imp 12995 89
* 1 12992
+ 12997 5
= 253 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12996 13003
imp 13004 89
imp 13005 915
imp 1583 13006
all 13007
all 13008
imp 12669 915
imp 4272 13010
imp 13009 13011
all 13012
* 168 253
s 13014
= 7 13015
imp 13016 89
all 13017
imp 13018 89
* 1 13015
+ 13020 5
= 1035 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13019 13026
imp 13027 89
imp 13028 947
imp 734 13029
all 13030
all 13031
imp 749 947
imp 955 13033
imp 13032 13034
all 13035
all 13036
* 168 1035
s 13038
= 7 13039
imp 13040 89
all 13041
imp 13042 89
* 1 13039
+ 13044 5
= 1156 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13043 13050
imp 13051 89
= 253 742
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 740 13057
imp 13058 89
imp 13052 13059
imp 734 13060
all 13061
all 13062
= 298 861
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 859 13068
imp 13069 89
imp 13070 13005
imp 955 13071
imp 13063 13072
all 13073
all 13074
all 13075
* 168 1156
s 13077
= 7 13078
imp 13079 89
all 13080
imp 13081 89
* 1 13078
+ 13083 5
= 1119 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13082 13089
imp 13090 89
imp 13091 749
imp 734 13092
all 13093
all 13094
imp 962 13028
imp 955 13096
imp 13095 13097
all 13098
all 13099
all 13100
all 13101
= 1148 940
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 938 13107
imp 13108 89
imp 13109 749
imp 734 13110
all 13111
all 13112
= 1156 742
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 740 13118
imp 13119 89
imp 962 13120
imp 955 13121
imp 13113 13122
all 13123
all 13124
all 13125
all 13126
all 13127
spec 971 234 2221
spec 13128 127 13129
spec 13102 112 13130
spec 13076 17 13131
spec 13037 338 13132
spec 13013 5 13133
spec 12990 1 13134
mp 12980 13135 2221
mp 11325 13136 2221
mp 272 13137 2221
mp 12669 12979 13138
mp 12871 12925 13139
intro 13140
= 25 298
imp 13142 89
all 13143
imp 13144 89
imp 5158 89
imp 13146 11702
imp 121 13147
spec 210 5 2221
spec 13148 337 13149
= 374 6
imp 13151 89
all 13152
imp 13153 89
imp 13154 121
spec 492 5 2221
spec 13155 337 13156
mp 11325 13157 2221
mp 13145 13150 13158
mp 12856 13159 2221
mp 369 13141 13160
mp 291 2221 13161
intro 13162
* 6 17
s 13164
+ 13165 1
s 6
* 13167 127
s 13168
= 13166 13169
imp 13170 89
all 13171
imp 13172 89
* 1 13169
+ 13174 13164
= 234 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13173 13180
imp 13181 89
subst 5048 5 337 2221 5310
+ 1045 1
* 1921 127
s 13185
= 13184 13186
imp 13187 89
all 13188
imp 13189 89
* 1 13186
+ 13191 1044
= 234 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13190 13197
imp 13198 89
= 7 7215
imp 13200 89
all 13201
imp 13202 89
* 1 7215
+ 13204 5
= 127 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13203 13210
imp 13211 89
= 1097 7215
imp 13213 89
all 13214
imp 13215 89
+ 13204 337
= 127 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
= 4070 7242
imp 13225 89
all 13226
imp 13227 89
* 1 7242
+ 13229 298
= 234 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13228 13235
imp 13236 89
= 7 7242
imp 13238 89
all 13239
imp 13240 89
+ 13229 5
= 234 13242
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 13241 13247
imp 13248 89
imp 13249 10920
imp 13237 13250
= 169 7269
imp 13252 89
all 13253
imp 13254 89
* 1 7269
+ 13256 17
= 375 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13255 13262
imp 13263 89
= 7 7269
imp 13265 89
all 13266
imp 13267 89
+ 13256 5
= 375 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13268 13274
imp 13275 89
imp 13276 104
imp 13264 13277
all 13278
= 169 12931
imp 13280 89
all 13281
imp 13282 89
+ 12936 17
= 337 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 13283 13289
imp 13290 89
imp 12944 104
imp 13291 13292
all 13293
all 13294
= 298 685
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 683 13300
imp 13301 89
= 298 835
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 834 13307
imp 13308 89
imp 13309 104
imp 13302 13310
all 13311
all 13312
all 13313
spec 848 112 2221
spec 13314 17 13315
spec 13295 337 13316
spec 13279 375 13317
spec 13251 1 13318
* 299 234
s 13320
= 1097 13321
imp 13322 89
all 13323
imp 13324 89
* 1 13321
+ 13326 337
= 375 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
= 4070 299
imp 13335 89
all 13336
imp 13337 89
= 4847 1043
imp 13339 89
all 13340
imp 13341 89
* 1043 375
s 13343
= 7 13344
imp 13345 89
all 13346
imp 13347 89
* 1 13344
+ 13349 5
= 337 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 13348 13355
imp 13356 89
imp 13357 13249
imp 13342 13358
spec 12914 337 2221
spec 13359 375 13360
spec 92 338 2221
mp 13338 13361 13362
mp 13334 13363 2221
mp 13224 13319 13364
= 169 648
imp 13366 89
all 13367
imp 13368 89
* 1 648
+ 13370 17
= 234 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 13369 13376
imp 13377 89
subst 13378 5 337 2221 2221
mp 13212 13365 13379
subst 13199 375 1 13380 2221
subst 13182 337 5 13183 13381
mp 291 2221 13382
intro 13383
mp 12856 13163 13384
intro 13385
dne 13386
intro 13387
intro 13388
gen 13389
gen 13390
mp 11328 2221 13391
mp 12644 13392 2221
intro 13393
mp 12647 12854 13394
intro 13395
mp 12650 12811 13396
intro 13397
mp 12809 12810 13398
intro 13399
intro 13400
mp 12673 2221 2221
intro 13402
intro 13403
mp 12675 2221 13404
intro 13405
dne 13406
mp 12673 13401 13407
intro 13408
mp 12644 2221 2221
intro 13410
intro 13411
mp 12675 2221 13412
intro 13413
dne 13414
mp 12644 13409 13415
intro 13416
mp 12676 13417 2221
mp 12775 2221 13418
intro 13419
gen 13420
mp 12678 2221 13421
intro 13422
dne 13423
mp 12748 2221 13424
intro 13425
gen 13426
mp 12681 12721 13427
intro 13428
dne 13429
intro 13430
mp 896 2221 2221
intro 13432
intro 13433
mp 977 2221 13434
intro 13435
dne 13436
mp 896 13431 13437
intro 13438
mp 975 2221 2221
intro 13440
intro 13441
mp 977 2221 13442
intro 13443
dne 13444
mp 975 13439 13445
intro 13446
mp 978 2221 2221
intro 13448
intro 13449
mp 980 2221 13450
intro 13451
dne 13452
mp 978 13447 13453
intro 13454
mp 980 2221 11940
intro 13456
dne 13457
mp 252 13455 13458
intro 13459
mp 981 13460 2221
mp 12656 2221 13461
intro 13462
gen 13463
mp 983 2221 13464
intro 13465
dne 13466
mp 12629 2221 13467
intro 13468
gen 13469
mp 986 2221 13470
intro 13471
dne 13472
intro 13473
gen 13474
gen 13475
mp 1028 12602 13476
intro 13477
* 373 337
s 13479
= 7 13480
imp 13481 89
all 13482
imp 13483 89
* 1 13480
+ 13485 5
= 298 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13484 13491
imp 13492 89
imp 13493 89
all 13494
imp 947 89
all 13496
imp 13497 89
= 253 265
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 263 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
all 13508
spec 559 375 2221
spec 13509 234 13510
spec 13498 5 13511
= 169 13480
imp 13513 89
all 13514
imp 13515 89
+ 13485 17
= 298 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 13516 13522
imp 13523 89
* 335 298
s 13525
= 7 13526
imp 13527 89
all 13528
imp 13529 89
* 1 13526
+ 13531 5
= 327 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
* 335 375
s 13540
= 169 13541
imp 13542 89
all 13543
imp 13544 89
* 1 13541
+ 13546 17
= 337 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13545 13552
imp 13553 89
= 7 13541
imp 13555 89
all 13556
imp 13557 89
+ 13546 5
= 337 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13558 13564
imp 13565 89
imp 13566 104
imp 13554 13567
* 296 337
s 13569
= 169 13570
imp 13571 89
all 13572
imp 13573 89
* 1 13570
+ 13575 17
= 298 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13574 13581
imp 13582 89
= 7 13570
imp 13584 89
all 13585
imp 13586 89
+ 13575 5
= 298 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 13595 104
imp 13583 13596
all 13597
* 373 298
s 13599
= 169 13600
imp 13601 89
all 13602
imp 13603 89
* 1 13600
+ 13605 17
= 327 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13604 13611
imp 13612 89
= 7 13600
imp 13614 89
all 13615
imp 13616 89
+ 13605 5
= 327 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
imp 13625 104
imp 13613 13626
all 13627
all 13628
= 253 685
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 683 13634
imp 13635 89
= 253 835
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 834 13641
imp 13642 89
imp 13643 104
imp 13636 13644
all 13645
all 13646
all 13647
spec 848 234 2221
spec 13648 127 13649
spec 13629 17 13650
spec 13598 1 13651
spec 13568 5 13652
imp 13539 13566
imp 1577 13654
imp 900 13006
all 13656
spec 13657 17 2221
spec 13655 1 13658
mp 1911 13659 2221
mp 13493 13660 2221
mp 11652 13653 13661
mp 11828 13662 2221
subst 13539 1 5 13663 2221
mp 13524 2221 13664
intro 13665
gen 13666
mp 13495 13512 13667
intro 13668
dne 13669
intro 13670
intro 13671
intro 13672
gen 13673
gen 13674
gen 13675
gen 13676
gen 13677
gen 13678
gen 13679
mp 972 13478 13680
intro 13681
imp 587 508
imp 469 13683
all 13684
+ 234 17
+ 13686 1
= 13687 5
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13685 13692
imp 13693 89
imp 13694 89
imp 469 13695
imp 13696 89
imp 13697 89
all 13698
+ 1771 1
= 13700 5
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 511 13705
imp 13706 89
imp 13707 89
imp 469 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
spec 521 113 2221
spec 13713 5 13714
imp 947 272
imp 1372 13716
all 13717
all 13718
imp 13719 89
imp 1425 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 915 868
imp 900 13729
all 13730
all 13731
imp 13732 89
all 13733
= 2051 5
imp 13735 89
all 13736
imp 13737 89
imp 4394 508
imp 469 13739
all 13740
= 1104 5
imp 13742 89
all 13743
imp 13744 89
imp 947 868
imp 1372 13746
all 13747
all 13748
imp 13749 89
all 13750
imp 13751 89
imp 13745 13752
imp 13741 13753
imp 469 13754
imp 13005 868
imp 734 13756
all 13757
all 13758
imp 13759 89
all 13760
imp 13761 89
imp 12368 13762
imp 511 13763
imp 469 13764
all 13765
= 1035 742
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 740 13771
imp 13772 89
imp 13773 868
imp 734 13774
all 13775
all 13776
imp 13777 89
all 13778
imp 13779 89
imp 11698 13780
imp 511 13781
imp 469 13782
all 13783
all 13784
spec 881 127 2221
spec 13785 112 13786
spec 13766 17 13787
spec 13755 1 13788
mp 469 13789 2221
mp 13685 13790 2221
= 2051 13686
imp 13792 89
all 13793
imp 13794 89
= 1104 1771
imp 13796 89
all 13797
imp 13798 89
imp 13704 13745
imp 13799 13800
= 2410 17
imp 13802 89
all 13803
imp 13804 89
imp 108 12368
imp 13805 13806
all 13807
spec 125 127 2221
spec 13808 8496 13809
spec 13801 1 13810
= 8496 8496
spec 13793 5 2221
refl 8496
law 13814
mp 13812 13813 13815
intro 13816
mp 13795 13811 13817
mp 13691 13818 2221
mp 13738 13791 13819
imp 13005 272
imp 369 13821
all 13822
all 13823
imp 13824 89
imp 5553 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
= 336 12560
imp 13834 89
all 13835
imp 13836 89
* 1 12560
+ 13838 127
= 5 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
= 127 12662
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 12660 13851
imp 13852 89
= 112 12662
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 12660 13858
imp 13859 89
imp 13853 13860
imp 1372 13861
all 13862
all 13863
imp 13864 89
imp 13846 13865
imp 13866 89
imp 13867 89
all 13868
imp 4394 639
imp 469 13870
all 13871
= 8 375
imp 13873 89
all 13874
imp 13875 89
imp 13876 720
imp 469 13877
all 13878
* 376 127
s 13880
= 169 13881
imp 13882 89
all 13883
imp 13884 89
* 1 13881
+ 13886 17
= 5 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13885 13892
imp 13893 89
= 234 742
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 740 13899
imp 13900 89
imp 13901 756
imp 369 13902
all 13903
all 13904
imp 13905 89
imp 13894 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 504 13911
imp 13879 13912
imp 716 13913
imp 504 591
imp 469 13915
all 13916
= 5 11821
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 11820 13922
imp 13923 89
= 375 908
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 906 13929
imp 13930 89
= 112 908
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 906 13936
imp 13937 89
imp 13931 13938
imp 734 13939
all 13940
all 13941
imp 13942 89
imp 13924 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 587 13948
imp 13917 13949
imp 583 13950
all 13951
spec 772 1 2221
spec 771 5 13953
spec 13952 112 13954
spec 13914 17 13955
mp 465 13956 2221
mp 13872 13957 2221
= 13700 17
imp 13959 89
all 13960
imp 13961 89
= 113 1771
imp 13963 89
all 13964
imp 13965 89
= 128 4557
imp 13967 89
all 13968
imp 13969 89
+ 4557 1
= 13971 5
imp 13972 89
all 13973
imp 13974 89
imp 13975 853
imp 13970 13976
= 2051 17
imp 13978 89
all 13979
imp 13980 89
imp 108 13738
imp 13981 13982
all 13983
spec 125 17 2221
spec 13984 13686 13985
spec 13977 5 13986
+ 17 234
= 13988 13686
spec 13964 234 2221
+ 1 112
= 113 13991
spec 15 17 2221
spec 13992 234 13993
mp 13989 13990 13994
intro 13995
mp 13966 13987 13996
mp 13962 13997 2221
mp 117 13958 13998
= 2237 340
imp 14000 89
all 14001
imp 14002 89
+ 345 375
= 17 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14003 14009
imp 14010 89
imp 13028 272
imp 331 14012
all 14013
all 14014
imp 14015 89
imp 14011 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
spec 14022 1 2221
imp 947 13860
imp 1372 14026
all 14027
all 14028
imp 14029 89
imp 13846 14030
imp 14031 89
spec 13828 17 2221
mp 13846 2221 2221
= 234 12937
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 12935 14039
imp 14040 89
= 127 12937
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 12935 14046
imp 14047 89
imp 14041 14048
imp 4134 14049
= 234 908
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 906 14055
imp 14056 89
imp 13931 14057
imp 331 14058
all 14059
spec 14060 5 2221
spec 14050 1 14061
mp 1372 14062 2221
* 373 327
s 14064
= 7 14065
imp 14066 89
all 14067
imp 14068 89
* 1 14065
+ 14070 5
= 253 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14069 14076
imp 14077 89
imp 14078 14041
imp 4134 14079
imp 13028 13931
imp 331 14081
all 14082
spec 14083 5 2221
spec 14080 1 14084
mp 1372 14085 2221
mp 947 14086 2221
mp 13853 14063 14087
intro 14088
intro 14089
gen 14090
gen 14091
mp 14029 14034 14092
intro 14093
mp 14032 14033 14094
intro 14095
mp 13830 14025 14096
intro 14097
intro 14098
mp 13864 2221 2221
intro 14100
intro 14101
mp 13866 2221 14102
intro 14103
dne 14104
mp 13864 14099 14105
intro 14106
intro 14034
intro 14108
mp 13866 2221 14109
intro 14110
dne 14111
mp 13846 14107 14112
intro 14113
mp 13867 14114 2221
mp 14024 2221 14115
intro 14116
gen 14117
mp 13869 13999 14118
intro 14119
dne 14120
mp 13833 2221 14121
intro 14122
gen 14123
mp 13734 13820 14124
intro 14125
dne 14126
intro 14127
mp 13691 2221 2221
intro 14129
intro 14130
mp 13693 2221 14131
intro 14132
dne 14133
mp 13691 14128 14134
intro 14135
mp 13685 2221 2221
intro 14137
intro 14138
mp 13693 2221 14139
intro 14140
dne 14141
mp 13685 14136 14142
intro 14143
mp 13694 2221 2221
intro 14145
intro 14146
mp 13696 2221 14147
intro 14148
dne 14149
mp 13694 14144 14150
intro 14151
mp 469 2221 2221
intro 14153
intro 14154
mp 13696 2221 14155
intro 14156
dne 14157
mp 469 14152 14158
intro 14159
mp 13697 14160 2221
mp 13728 2221 14161
intro 14162
gen 14163
mp 13699 13715 14164
intro 14165
dne 14166
gen 14167
gen 14168
gen 14169
gen 14170
mp 932 13682 14171
intro 14172
= 169 127
imp 14174 89
all 14175
imp 14176 89
imp 915 13860
imp 14177 14178
all 14179
all 14180
imp 14181 89
all 14182
imp 14183 89
imp 504 14184
all 14185
spec 14185 5 2221
spec 92 5 2221
mp 5502 14187 14188
intro 14189
= 169 335
imp 14191 89
all 14192
imp 14193 89
imp 14194 14178
all 14195
all 14196
imp 14197 89
all 14198
imp 14199 89
imp 646 14200
imp 14185 14201
all 14202
imp 440 869
all 14204
all 14205
imp 14206 89
all 14207
imp 14208 89
imp 12110 14209
ind 14185
= 0 265
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 263 14216
imp 14217 89
imp 12669 14218
imp 440 14219
all 14220
all 14221
spec 14207 0 2221
spec 181 5 2221
imp 97 11702
imp 12143 14225
spec 11707 0 11708
spec 14226 5 14227
mp 440 14228 2221
spec 97 5 2221
mp 12110 14229 14230
mp 5497 14224 14231
intro 14232
dne 14233
intro 14234
intro 14235
gen 14236
gen 14237
mp 14222 14223 14238
intro 14239
intro 14240
mp 14210 14211 14241
mp 504 2221 2221
= 169 296
imp 14244 89
all 14245
imp 14246 89
imp 947 756
imp 14247 14248
all 14249
all 14250
imp 14251 89
all 14252
imp 14253 89
imp 12944 89
all 14255
imp 915 89
all 14257
imp 14258 89
= 327 265
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 263 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
all 14269
spec 559 234 2221
spec 14270 127 14271
spec 14259 5 14272
imp 13005 13938
imp 991 14274
all 14275
all 14276
imp 14277 89
all 14278
imp 14279 89
* 335 234
s 14281
= 169 14282
imp 14283 89
all 14284
imp 14285 89
* 1 14282
+ 14287 17
= 5 14288
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 14286 14293
imp 14294 89
imp 14057 13938
imp 900 14296
all 14297
all 14298
imp 14299 89
imp 14295 14300
imp 14301 89
imp 14302 89
all 14303
= 456 234
imp 14305 89
all 14306
imp 14307 89
= 59 375
imp 14309 89
all 14310
imp 14311 89
imp 4394 14312
imp 469 14313
all 14314
* 296 375
s 14316
= 169 14317
imp 14318 89
all 14319
imp 14320 89
* 1 14317
+ 14322 17
= 5 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 14321 14328
imp 14329 89
= 375 940
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 938 14335
imp 14336 89
= 112 940
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 938 14342
imp 14343 89
imp 14337 14344
imp 1372 14345
all 14346
all 14347
imp 14348 89
imp 14330 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 4394 14354
imp 14315 14355
imp 14308 14356
= 456 375
imp 14358 89
all 14359
imp 14360 89
= 59 337
imp 14362 89
all 14363
imp 14364 89
imp 504 14365
imp 469 14366
all 14367
= 5 13517
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 13516 14373
imp 14374 89
= 337 12998
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 12996 14380
imp 14381 89
= 112 12998
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 12996 14387
imp 14388 89
imp 14382 14389
imp 734 14390
all 14391
all 14392
imp 14393 89
imp 14375 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 13876 14399
imp 14368 14400
imp 14361 14401
all 14402
= 298 742
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 740 14408
imp 14409 89
imp 14410 756
imp 734 14411
all 14412
all 14413
imp 14414 89
imp 730 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 504 14420
imp 723 14421
imp 716 14422
all 14423
all 14424
spec 772 5 2221
spec 14425 112 14426
spec 14403 17 14427
spec 14357 1 14428
mp 583 14429 2221
= 8 337
imp 14431 89
all 14432
imp 14433 89
imp 14434 14312
imp 469 14435
spec 14436 1 2221
mp 469 14437 2221
imp 13738 108
imp 3466 14439
spec 125 1 2221
spec 124 112 14441
spec 14440 234 14442
mp 587 14443 2221
mp 3803 14444 2221
mp 13876 14438 14445
intro 14446
intro 14447
gen 14448
mp 594 14430 14449
= 2410 127
imp 14451 89
all 14452
imp 14453 89
imp 11698 108
imp 13145 14455
spec 124 375 14441
spec 14456 112 14457
* 335 337
s 14459
= 7 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 5
= 298 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
= 8 298
imp 14474 89
all 14475
imp 14476 89
imp 14473 14477
= 8 327
imp 14479 89
all 14480
imp 14481 89
imp 947 14482
all 14483
= 8 253
imp 14485 89
all 14486
imp 14487 89
imp 13505 14488
all 14489
all 14490
spec 777 375 2221
spec 14491 234 14492
spec 14484 17 14493
spec 14478 1 14494
mp 12944 14495 2221
mp 14434 14458 14496
mp 14454 14497 2221
mp 587 14450 14498
imp 13028 14344
imp 7023 14500
all 14501
all 14502
imp 14503 89
all 14504
imp 14505 89
spec 14504 1 2221
= 5 234
imp 14508 89
= 374 337
imp 14510 89
all 14511
imp 14512 89
= 375 13618
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 13617 14518
imp 14519 89
= 127 13618
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 13617 14525
imp 14526 89
imp 14520 14527
imp 14513 14528
= 234 12998
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 12996 14534
imp 14535 89
imp 14382 14536
imp 369 14537
all 14538
spec 14539 5 2221
spec 14529 1 14540
mp 900 14541 2221
* 373 253
s 14543
= 7 14544
imp 14545 89
all 14546
imp 14547 89
* 1 14544
+ 14549 5
= 1035 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14548 14555
imp 14556 89
imp 14557 14520
imp 14513 14558
imp 13052 14382
imp 369 14560
all 14561
spec 14562 5 2221
spec 14559 1 14563
mp 900 14564 2221
mp 13005 14565 2221
mp 14057 14542 14566
intro 14567
spec 13148 234 13149
spec 13155 234 13156
mp 991 14570 2221
mp 3571 14569 14571
mp 14509 14572 2221
mp 900 14568 14573
mp 13938 2221 14574
intro 14575
* 6 298
s 14577
= 169 14578
imp 14579 89
all 14580
imp 14581 89
* 1 14578
+ 14583 17
= 127 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14582 14589
imp 14590 89
subst 5048 5 234 2221 5310
* 376 327
s 14593
= 7 14594
imp 14595 89
all 14596
imp 14597 89
* 1 14594
+ 14599 5
= 253 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14598 14605
imp 14606 89
* 338 298
s 14608
= 7 14609
imp 14610 89
all 14611
imp 14612 89
* 1 14609
+ 14614 5
= 127 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 14613 14620
imp 14621 89
= 336 14594
imp 14623 89
all 14624
imp 14625 89
+ 14599 127
= 253 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14626 14632
imp 14633 89
* 338 253
s 14635
= 297 14636
imp 14637 89
all 14638
imp 14639 89
* 1 14636
+ 14641 234
= 1035 14642
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 14640 14647
imp 14648 89
= 7 14636
imp 14650 89
all 14651
imp 14652 89
+ 14641 5
= 1035 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
imp 14661 5930
imp 14649 14662
* 299 1035
s 14664
= 169 14665
imp 14666 89
all 14667
imp 14668 89
* 1 14665
+ 14670 17
= 1156 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14669 14676
imp 14677 89
= 7 14665
imp 14679 89
all 14680
imp 14681 89
+ 14670 5
= 1156 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
imp 14690 104
imp 14678 14691
all 14692
* 373 1156
s 14694
= 169 14695
imp 14696 89
all 14697
imp 14698 89
* 1 14695
+ 14700 17
= 1119 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14699 14706
imp 14707 89
= 7 14695
imp 14709 89
all 14710
imp 14711 89
+ 14700 5
= 1119 14713
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 14712 14718
imp 14719 89
imp 14720 104
imp 14708 14721
all 14722
all 14723
= 1148 685
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 683 14729
imp 14730 89
= 1148 835
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 834 14736
imp 14737 89
imp 14738 104
imp 14731 14739
all 14740
all 14741
all 14742
spec 848 327 2221
spec 14743 298 14744
spec 14724 234 14745
spec 14693 112 14746
spec 14663 1 14747
mp 14634 14748 2221
mp 14607 14749 2221
subst 14622 112 1 14750 2221
intro 14751
* 6 253
s 14753
= 169 14754
imp 14755 89
all 14756
imp 14757 89
* 1 14754
+ 14759 17
= 1035 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14758 14765
imp 14766 89
subst 10960 234 5 14592 11021
subst 14767 5 234 14768 2221
mp 14607 14752 14769
subst 14591 234 5 14592 14770
mp 13938 2221 14771
intro 14772
mp 14509 14576 14773
intro 14774
dne 14775
intro 14776
intro 14777
gen 14778
gen 14779
mp 14277 14507 14780
intro 14781
intro 14782
mp 14299 2221 2221
intro 14784
intro 14785
mp 14301 2221 14786
intro 14787
dne 14788
mp 14299 14783 14789
intro 14790
mp 14295 2221 2221
intro 14792
intro 14793
mp 14301 2221 14794
intro 14795
dne 14796
mp 14295 14791 14797
intro 14798
mp 14302 14799 2221
mp 14506 2221 14800
intro 14801
gen 14802
mp 14304 14499 14803
intro 14804
dne 14805
mp 14280 2221 14806
intro 14807
gen 14808
mp 14256 14273 14809
intro 14810
dne 14811
mp 14254 2221 14812
intro 14813
gen 14814
mp 14183 14243 14815
intro 14816
dne 14817
intro 14818
= 25 168
imp 14820 89
all 14821
imp 14822 89
imp 186 108
imp 14823 14824
spec 124 193 14441
spec 14825 17 14826
spec 102 1 2221
mp 102 14827 14828
mp 646 14829 2221
mp 504 14819 14830
intro 14831
intro 14832
gen 14833
mp 14203 14242 14834
mp 14186 14190 14835
intro 14836
intro 14837
intro 14838
gen 14839
gen 14840
gen 14841
gen 14842
mp 882 14173 14843
intro 14844
+ 693 5
= 14846 234
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 834 14851
imp 14852 89
+ 693 17
= 14854 234
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 683 14859
imp 14860 89
= 374 14282
imp 14862 89
all 14863
imp 14864 89
* 14282 1
+ 14866 112
= 14867 375
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14865 14872
imp 14873 89
= 7 14282
imp 14875 89
all 14876
imp 14877 89
+ 14866 5
= 14879 375
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 5158
imp 14874 14887
* 14317 1
+ 14889 17
= 14890 337
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 14321 14895
imp 14896 89
= 7 14317
imp 14898 89
all 14899
imp 14900 89
+ 14889 5
= 14902 337
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14901 14907
imp 14908 89
imp 14909 104
imp 14897 14910
all 14911
= 805 298
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 804 14917
imp 14918 89
= 528 298
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 526 14924
imp 14925 89
imp 14926 104
imp 14919 14927
all 14928
all 14929
spec 824 127 2221
spec 14930 258 14931
spec 14912 5 14932
spec 14888 1 14933
+ 14287 5
= 375 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14878 14940
imp 14941 89
imp 14942 14886
* 736 1
+ 14944 5
= 14945 337
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 740 14950
imp 14951 89
imp 749 14952
all 14953
= 298 265
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 263 14959
imp 14960 89
= 542 298
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 263 14966
imp 14967 89
imp 14961 14968
all 14969
all 14970
spec 829 127 2221
spec 14971 112 14972
spec 14954 17 14973
spec 14943 5 14974
mp 692 14975 2221
mp 14861 14934 14976
spec 14943 1 14974
mp 842 14978 2221
mp 14853 14977 14979
intro 14980
intro 14981
gen 14982
gen 14983
gen 14984
gen 14985
gen 14986
mp 849 14845 14987
intro 14988
mp 263 2221 2221
intro 14990
intro 14991
mp 271 2221 14992
intro 14993
dne 14994
mp 263 2221 14995
mp 269 2221 2221
intro 14997
intro 14998
mp 271 2221 14999
intro 15000
dne 15001
spec 14856 1 2221
* 651 5
+ 15004 17
= 15005 1
subst 11025 127 265 2221 11164
= 15005 42
= 693 684
spec 66 259 2221
spec 15009 1 15010
refl 542
law 15012
subst 15008 541 264 15011 15013
subst 15006 265 127 15007 15014
mp 543 15003 15015
intro 15016
mp 14858 2221 15017
intro 15018
gen 15019
mp 268 15002 15020
intro 15021
dne 15022
mp 546 14996 15023
intro 15024
intro 15025
gen 15026
gen 15027
gen 15028
gen 15029
mp 830 14989 15030
intro 15031
imp 791 89
all 15033
+ 786 17
= 787 15035
= 11140 13991
imp 15037 5840
spec 11148 17 11149
spec 15038 786 15039
+ 8336 127
= 15041 1
+ 7209 112
+ 8336 112
= 15043 15044
imp 504 5158
imp 121 15046
spec 214 5 2221
spec 15047 1 15048
= 374 296
imp 15050 89
all 15051
imp 15052 89
+ 1376 112
= 15054 375
+ 7209 127
= 15056 375
imp 15057 204
imp 15055 15058
imp 3868 15059
+ 377 127
= 15061 337
+ 8739 234
= 15063 337
imp 15064 204
imp 15062 15065
imp 4006 15066
all 15067
= 2237 299
imp 15069 89
all 15070
imp 15071 89
+ 339 234
= 15073 298
+ 8579 17
= 15075 298
imp 15076 204
imp 15074 15077
imp 15072 15078
all 15079
all 15080
+ 300 112
= 15082 327
* 299 1
+ 15084 17
= 15085 327
imp 15086 204
imp 15083 15087
imp 4943 15088
all 15089
all 15090
all 15091
= 787 253
= 790 253
imp 15094 204
imp 15093 15095
imp 785 15096
all 15097
all 15098
all 15099
all 15100
spec 799 234 2221
spec 15101 127 15102
spec 15092 17 15103
spec 15081 112 15104
spec 15068 1 15105
spec 15060 5 15106
mp 15053 15107 2221
mp 791 15108 2221
mp 788 15109 2221
mp 108 15049 15110
= 15041 375
= 15043 375
imp 15113 504
imp 15112 15114
imp 4555 15115
+ 377 234
= 15117 337
+ 8739 127
= 15119 337
imp 15120 204
imp 15118 15121
imp 4682 15122
all 15123
+ 339 375
= 15125 298
imp 15126 15077
imp 4815 15127
all 15128
all 15129
spec 15092 112 15103
spec 15130 17 15131
spec 15124 5 15132
spec 15116 1 15133
mp 785 15134 2221
mp 788 15135 2221
mp 791 15136 2221
mp 204 15111 15137
subst 5048 5 1 15138 5310
subst 3374 1 5 15139 3376
refl 15035
law 15141
subst 15045 5 1 15140 15142
= 1 15054
refl 790
law 15145
subst 15144 790 234 2221 15146
subst 11009 790 15035 15143 15147
subst 15042 234 15035 15148 2221
mp 15036 15040 15149
mp 4372 2221 15150
intro 15151
gen 15152
mp 15034 2221 15153
intro 15154
dne 15155
mp 37 2221 15156
intro 15157
gen 15158
mp 808 2221 15159
intro 15160
dne 15161
intro 15162
mp 816 2221 2221
intro 15164
intro 15165
mp 818 2221 15166
intro 15167
dne 15168
mp 816 15163 15169
intro 15170
mp 526 2221 2221
intro 15172
intro 15173
mp 818 2221 15174
intro 15175
dne 15176
mp 526 15171 15177
intro 15178
mp 819 15179 2221
intro 15180
mp 809 2221 2221
intro 15182
intro 15183
mp 811 2221 15184
intro 15185
dne 15186
mp 809 15181 15187
intro 15188
mp 804 2221 2221
intro 15190
intro 15191
mp 811 2221 15192
intro 15193
dne 15194
mp 804 15189 15195
intro 15196
mp 812 15197 2221
intro 15198
intro 15199
gen 15200
gen 15201
gen 15202
gen 15203
mp 825 15032 15204
intro 15205
s 15041
+ 15207 1
= 15208 15041
imp 15209 89
all 15210
imp 15211 89
spec 181 787 2221
+ 15054 1
= 15214 15041
imp 15215 89
all 15216
imp 15217 89
= 15208 15054
imp 15219 89
all 15220
imp 15221 89
+ 8339 234
s 15223
+ 15224 1
+ 8335 127
= 15225 15226
imp 15227 89
all 15228
imp 15229 89
+ 15226 1
= 15231 5
imp 15232 89
all 15233
imp 15234 89
= 15225 5
imp 15236 89
all 15237
imp 15238 89
imp 15235 15239
imp 15230 15240
* 338 127
+ 15242 375
s 15243
+ 15244 1
= 15245 17
imp 15246 89
all 15247
imp 15248 89
= 15245 5
imp 15250 89
all 15251
imp 15252 89
imp 108 15253
imp 15249 15254
all 15255
s 787
spec 125 15257 2221
spec 15256 790 15258
spec 15241 787 15259
+ 8336 296
+ 15261 1
= 15262 15054
imp 15263 89
all 15264
imp 15265 89
= 15208 15261
imp 15267 89
all 15268
imp 15269 89
+ 8339 376
= 15225 15271
imp 15272 89
all 15273
imp 15274 89
+ 15271 1
= 15276 5
imp 15277 89
all 15278
imp 15279 89
imp 15280 15239
imp 15275 15281
+ 786 335
spec 15256 15283 15258
spec 15282 790 15284
+ 8336 335
+ 15286 1
= 15287 15261
imp 15288 89
all 15289
imp 15290 89
= 15208 15286
imp 15292 89
all 15293
imp 15294 89
+ 8339 296
= 15225 15296
imp 15297 89
all 15298
imp 15299 89
+ 15296 1
= 15301 5
imp 15302 89
all 15303
imp 15304 89
imp 15305 15239
imp 15300 15306
+ 786 373
spec 15256 15308 15258
spec 15307 15283 15309
= 15257 15308
= 15207 1
imp 15312 15239
spec 110 15257 2221
spec 15313 15308 15314
= 1 15286
addS 786 112
law 15317
refl 15308
law 15319
subst 15316 15308 15257 15318 15320
mp 15311 15315 15321
mp 15295 15310 15322
+ 8336 1
= 15324 8336
imp 15325 89
all 15326
imp 15327 89
+ 8339 1
= 15329 8339
imp 15330 89
all 15331
imp 15332 89
+ 8339 5
= 15301 15334
imp 15335 89
all 15336
imp 15337 89
imp 4389 15338
imp 15333 15339
+ 15242 1
= 15341 15242
imp 15342 89
all 15343
imp 15344 89
+ 15242 17
+ 15346 1
+ 15242 5
= 15347 15348
imp 15349 89
all 15350
imp 15351 89
imp 108 15352
imp 15345 15353
all 15354
+ 13320 1
= 15356 112
imp 15357 89
all 15358
imp 15359 89
+ 13320 17
+ 15361 1
= 15362 135
imp 15363 89
all 15364
imp 15365 89
imp 108 15366
imp 15360 15367
all 15368
all 15369
spec 144 786 2221
spec 15370 786 15371
spec 15355 373 15372
spec 15340 335 15373
spec 92 786 2221
mp 15328 15374 15375
mp 785 15376 2221
mp 15291 15323 15377
mp 15270 15285 15378
+ 1376 1
= 15380 15054
imp 15381 89
all 15382
imp 15383 89
= 15262 1376
imp 15385 89
all 15386
imp 15387 89
= 15276 8335
imp 15389 89
all 15390
imp 15391 89
+ 8335 1
= 15393 5
imp 15394 89
all 15395
imp 15396 89
imp 15397 15280
imp 15392 15398
+ 15242 338
+ 15400 1
= 15401 17
imp 15402 89
all 15403
imp 15404 89
= 15401 5
imp 15406 89
all 15407
imp 15408 89
imp 108 15409
imp 15405 15410
all 15411
spec 125 15283 2221
spec 15412 789 15413
spec 15399 790 15414
* 296 168
+ 15416 1
= 15417 1376
imp 15418 89
all 15419
imp 15420 89
= 15262 15416
imp 15422 89
all 15423
imp 15424 89
* 376 373
= 15276 15426
imp 15427 89
all 15428
imp 15429 89
+ 15426 1
= 15431 5
imp 15432 89
all 15433
imp 15434 89
imp 15435 15280
imp 15430 15436
* 335 6
spec 15412 15438 15413
spec 15437 789 15439
= 15283 15438
= 15261 1
imp 15442 15280
spec 110 15283 2221
spec 15443 15438 15444
= 1 15416
mulS 335 5
law 15447
refl 15438
law 15449
subst 15446 15438 15283 15448 15450
mp 15441 15445 15451
mp 15425 15440 15452
= 15431 377
imp 15454 89
all 15455
imp 15456 89
imp 11702 15457
imp 11865 15458
= 1097 338
imp 15460 89
all 15461
imp 15462 89
+ 7212 1
= 15464 339
imp 15465 89
all 15466
imp 15467 89
imp 108 15468
imp 15463 15469
all 15470
* 299 17
+ 15472 1
= 15473 148
imp 15474 89
all 15475
imp 15476 89
imp 108 15477
imp 4074 15478
all 15479
all 15480
spec 157 335 2221
spec 15481 335 15482
spec 15471 6 15483
spec 15459 1 15484
mp 11861 15485 11899
mp 186 15486 2221
mp 15421 15453 15487
mp 15388 15415 15488
= 790 790
spec 15382 17 2221
mp 15490 15491 15146
intro 15492
mp 15384 15489 15493
mp 15266 15379 15494
mp 15222 15260 15495
= 790 787
= 15054 1
imp 15498 15235
spec 110 790 2221
spec 15499 787 15500
= 1 15041
refl 787
law 15503
subst 15502 787 234 2221 15504
subst 15498 234 787 15505 2221
mp 15497 15501 15506
mp 15218 15496 15507
mp 15212 15213 15508
intro 15509
mp 186 15510 12097
intro 15511
dne 15512
intro 15513
intro 15514
intro 15515
gen 15516
gen 15517
gen 15518
gen 15519
gen 15520
gen 15521
mp 800 15206 15522
intro 15523
imp 3374 89
spec 210 1 2221
spec 209 5 15526
imp 512 504
spec 206 5 2221
spec 15528 1 15529
mp 200 15530 2221
mp 204 15527 15531
imp 5158 121
spec 110 5 2221
spec 15533 1 15534
subst 3374 1 5 2221 3376
mp 104 15535 15536
mp 108 2221 15537
intro 15538
mp 15525 15532 15539
intro 15540
gen 15541
gen 15542
mp 781 15524 15543
intro 15544
+ 5 264
= 15546 127
spec 3464 264 2221
* 5 651
+ 17 15549
= 15550 1
= 25 42
spec 15 5 2221
spec 15552 264 15553
subst 15551 265 127 15007 15554
mp 15547 15548 15555
intro 15556
mp 3466 2221 15557
intro 15558
gen 15559
mp 268 15002 15560
intro 15561
dne 15562
intro 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 778 15545 15568
intro 15569
* 6 234
s 15571
* 15572 1
* 14282 17
s 15574
= 15573 15575
imp 15576 89
all 15577
imp 15578 89
imp 5281 15579
all 15580
imp 15581 89
all 15582
imp 204 591
imp 469 15584
all 15585
* 6 375
s 15587
* 15588 1
* 12931 17
s 15590
= 15589 15591
imp 15592 89
all 15593
imp 15594 89
imp 646 15595
all 15596
imp 15597 89
all 15598
imp 15599 89
imp 15586 15600
imp 583 15601
spec 665 17 2221
spec 15602 5 15603
mp 716 15604 2221
mp 723 15605 2221
+ 14287 112
= 5 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 14865 15612
imp 15613 89
imp 915 13938
imp 900 15615
all 15616
all 15617
imp 15618 89
imp 15614 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
s 15004
* 650 234
+ 15626 17
* 15625 15627
+ 234 15628
= 15629 685
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 683 15634
imp 15635 89
* 14317 112
s 15637
* 14316 337
+ 15639 127
* 15638 15640
+ 337 15641
= 15642 742
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 740 15647
imp 15648 89
imp 749 15649
imp 734 15650
all 15651
all 15652
imp 15653 89
imp 15636 15654
imp 15655 89
s 541
* 258 127
+ 15658 5
* 15657 15659
+ 127 15660
spec 15622 15661 2221
= 25 650
imp 15663 89
all 15664
imp 15665 89
imp 121 13154
spec 175 5 2221
spec 15667 258 15668
= 128 650
imp 15670 89
all 15671
imp 15672 89
imp 13738 121
imp 3772 15674
= 128 17
imp 15676 89
all 15677
imp 15678 89
imp 108 853
imp 15679 15680
all 15681
spec 125 5 2221
spec 15682 112 15683
spec 15675 258 15684
mp 3433 15685 2221
+ 12832 1
= 15687 650
imp 15688 89
all 15689
imp 15690 89
= 128 12832
imp 15692 89
all 15693
imp 15694 89
* 51 234
= 2051 15696
imp 15697 89
all 15698
imp 15699 89
+ 15696 1
= 15701 5
imp 15702 89
all 15703
imp 15704 89
imp 15705 13738
imp 15700 15706
= 1104 17
imp 15708 89
all 15709
imp 15710 89
imp 108 13745
imp 15711 15712
all 15713
spec 125 112 2221
spec 15714 8364 15715
spec 15707 258 15716
= 112 8364
imp 5930 13738
spec 110 112 2221
spec 15719 8364 15720
= 1 12832
spec 56 112 2221
refl 8364
law 15724
subst 15722 8364 112 15723 15725
mp 15718 15721 15726
mp 15695 15717 15727
= 15701 786
imp 15729 89
all 15730
imp 15731 89
imp 13738 15732
imp 7073 15733
= 456 296
imp 15735 89
all 15736
imp 15737 89
+ 8361 1
= 15739 1376
imp 15740 89
all 15741
imp 15742 89
imp 108 15743
imp 15738 15744
all 15745
= 15739 148
imp 15747 89
all 15748
imp 15749 89
imp 108 15750
imp 716 15751
all 15752
all 15753
spec 157 51 2221
spec 15754 168 15755
spec 15746 112 15756
spec 15734 112 15757
mp 7069 15758 7082
spec 92 112 2221
mp 5113 15759 15760
mp 15691 15728 15761
mp 15673 15686 15762
mp 15666 15669 15763
mp 683 2221 15764
* 1 15659
+ 15766 127
* 15767 259
+ 15768 5
= 15661 15769
spec 15631 15767 2221
s 693
* 15772 15627
+ 234 15773
* 1 15627
+ 15775 234
* 15776 651
+ 15777 17
= 15774 15778
s 14866
* 14281 375
+ 15781 5
* 15780 15782
+ 375 15783
* 1 15782
+ 15785 375
* 15786 14282
+ 15787 5
= 15784 15788
all 15789
s 14889
* 14316 17
+ 15792 5
* 15791 15793
+ 17 15794
* 1 15793
+ 15796 17
* 15797 14317
+ 15798 5
= 15795 15799
all 15800
all 15801
spec 678 258 2221
spec 15802 127 15803
spec 15790 5 15804
spec 15779 1 15805
mp 15770 15771 15806
intro 15807
mp 15633 15765 15808
intro 15809
mp 15636 2221 15810
= 14944 15641
imp 15812 89
all 15813
imp 15814 89
* 13480 1
= 15816 5
imp 15817 89
all 15818
imp 15819 89
+ 298 5
= 15821 13517
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 13516 15826
imp 15827 89
imp 15820 15828
imp 13524 15829
+ 15781 112
* 15575 15831
= 169 13526
imp 15833 89
all 15834
imp 15835 89
+ 13531 17
= 327 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15836 15842
imp 15843 89
* 13526 1
= 15845 5
imp 15846 89
all 15847
imp 15848 89
+ 327 5
= 15850 15837
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 15836 15855
imp 15856 89
imp 15849 15857
imp 15844 15858
all 15859
= 169 14065
imp 15861 89
all 15862
imp 15863 89
+ 14070 17
= 253 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15864 15870
imp 15871 89
* 14065 1
= 15873 5
imp 15874 89
all 15875
imp 15876 89
+ 253 5
= 15878 15865
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15864 15883
imp 15884 89
imp 15877 15885
imp 15872 15886
all 15887
all 15888
= 1035 685
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 683 15894
imp 15895 89
+ 1035 5
= 15897 685
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 683 15902
imp 15903 89
imp 697 15904
imp 15896 15905
all 15906
all 15907
all 15908
spec 711 375 2221
spec 15909 234 15910
spec 15889 5 15911
spec 15860 1 15912
spec 15830 15832 15913
mp 749 15914 2221
= 14944 15638
imp 15916 89
all 15917
imp 15918 89
* 376 337
s 15920
* 15921 127
s 15922
= 15816 15923
imp 15924 89
all 15925
imp 15926 89
* 15923 5
= 15816 15928
imp 15929 89
all 15930
imp 15931 89
imp 15927 15932
= 15845 17
imp 15934 89
all 15935
imp 15936 89
= 15845 69
imp 15938 89
all 15939
imp 15940 89
imp 15937 15941
all 15942
spec 489 15572 2221
spec 15943 15575 15944
spec 15933 15831 15945
= 7 375
imp 15947 89
all 15948
imp 15949 89
* 6 337
s 15951
* 15952 1
= 15953 15923
imp 15954 89
all 15955
imp 15956 89
imp 15950 15957
spec 15958 5 2221
mp 734 15959 2221
mp 15919 15946 15960
mp 15815 15915 15961
intro 15962
intro 15963
gen 15964
gen 15965
mp 15653 15811 15966
intro 15967
mp 15656 15662 15968
intro 15969
mp 15624 2221 15970
intro 15971
gen 15972
mp 15583 15606 15973
intro 15974
dne 15975
intro 15976
intro 15977
intro 15978
gen 15979
gen 15980
gen 15981
gen 15982
mp 773 15570 15983
intro 15984
mp 683 2221 2221
intro 15986
intro 15987
mp 691 2221 15988
intro 15989
dne 15990
mp 683 2221 15991
mp 689 2221 2221
intro 15993
intro 15994
mp 691 2221 15995
intro 15996
dne 15997
+ 375 17
= 15999 15607
imp 16000 89
all 16001
imp 16002 89
= 14866 17
imp 16004 89
all 16005
+ 14322 127
= 1467 16007
imp 16008 89
all 16009
imp 16010 89
* 8 14282
+ 16012 112
= 15999 16013
spec 16009 8 2221
* 18 14317
+ 16016 127
= 13991 16017
* 5 14282
+ 16019 112
subst 10847 375 16020 2221 10956
* 17 14317
+ 16022 127
+ 16023 1
= 16024 16017
* 14317 5
= 1 16026
refl 14866
law 16028
subst 16027 14866 17 2221 16029
subst 4400 17 14866 16030 4402
+ 16023 16026
= 16032 1
* 1 9006
+ 5955 112
+ 9007 16035
+ 5 16036
+ 9534 16037
+ 16034 16038
+ 1 16039
= 1 16017
= 16017 1
+ 9007 5955
+ 5 16043
+ 9534 16044
+ 16034 16045
+ 1 16046
+ 16047 112
+ 9027 5957
+ 17 16049
+ 6898 16050
+ 10239 16051
+ 5 16052
+ 16053 127
= 16054 1
+ 16046 112
+ 1 16056
+ 16052 127
+ 5 16058
= 16059 8
= 16058 1
+ 16045 112
+ 16034 16062
+ 16051 127
+ 10239 16064
+ 10239 1
= 16065 16066
= 16064 1
+ 16044 112
+ 9534 16069
+ 16050 127
+ 6898 16071
+ 6898 1
= 16072 16073
= 16071 1
+ 16043 112
+ 5 16076
+ 16049 127
+ 17 16078
= 16079 25
+ 16049 1
+ 5957 1
+ 9027 16082
= 16081 16083
+ 9164 5
+ 16085 1
+ 9164 8
= 16086 16087
all 16088
spec 23 9007 2221
spec 16089 5955 16090
spec 16084 112 16091
refl 16077
law 16093
subst 16080 16076 16036 16092 16094
+ 16050 1
+ 17 16081
= 16096 16097
+ 112 8
= 159 16099
all 16100
spec 23 5 2221
spec 16101 16043 16102
spec 16098 112 16103
subst 16075 16077 16037 16095 16104
refl 16070
law 16106
subst 16074 16069 16037 16105 16107
+ 16051 1
+ 6898 16096
= 16109 16110
+ 6900 5
+ 16112 1
+ 6900 8
= 16113 16114
all 16115
spec 23 9534 2221
spec 16116 16044 16117
spec 16111 112 16118
subst 16068 16070 16038 16108 16119
refl 16063
law 16121
subst 16067 16062 16038 16120 16122
+ 16052 1
+ 10239 16109
= 16124 16125
+ 10246 5
+ 16127 1
+ 10246 8
= 16128 16129
all 16130
spec 23 16034 2221
spec 16131 16045 16132
spec 16126 112 16133
subst 16061 16063 16039 16123 16134
refl 16057
law 16136
subst 16060 16056 16039 16135 16137
+ 16053 1
+ 5 16124
= 16139 16140
spec 23 1 2221
spec 22 16046 16142
spec 16141 112 16143
subst 16055 16057 16040 16138 16144
= 16017 11140
= 16016 1
+ 9006 234
+ 51 16148
* 13 16149
+ 5 17
+ 8999 375
+ 51 16152
* 16151 16153
= 16154 1
+ 16034 9534
+ 1 16156
+ 16157 16044
+ 10239 6898
+ 5 16159
+ 16160 16050
= 16161 1
+ 16156 16044
+ 1 16163
+ 16159 16050
+ 5 16165
= 16166 8
+ 16159 1
+ 10239 16073
= 16168 16169
spec 16131 9534 16132
spec 16170 16044 16171
refl 16164
law 16173
subst 16167 16163 16046 16172 16174
+ 16160 1
+ 5 16168
= 16176 16177
spec 22 16156 16142
spec 16178 16044 16179
subst 16162 16164 16047 16175 16180
* 1 16149
* 5 16149
+ 16182 16183
* 5 16153
* 17 16153
+ 16185 16186
= 16187 1
+ 16157 16183
+ 16160 16186
= 16190 16176
= 16186 1
* 5 16148
+ 5794 16193
* 17 51
* 17 16152
+ 16195 16196
= 16197 1
+ 5 16193
+ 17 16196
= 16200 25
+ 8999 1
* 17 16202
+ 9027 70
= 16203 16204
spec 10187 9006 10188
spec 16205 234 16206
refl 16199
law 16208
subst 16201 16193 16043 16207 16209
+ 1 16196
= 16197 16211
spec 53 5 2221
refl 16194
law 16214
subst 16212 5794 5 16213 16215
subst 16198 16199 16044 16210 16216
* 17 456
+ 16195 70
= 16218 16219
spec 10187 51 10188
spec 16220 16148 16221
subst 16192 16194 16044 16217 16222
refl 16189
law 16224
subst 16191 16183 16044 16223 16225
+ 1 16186
= 16187 16227
= 16185 1
* 1 16148
+ 52 16230
* 5 16152
+ 5794 16232
= 16233 1
+ 1 16230
+ 5 16232
= 16236 8
* 5 16202
+ 10239 59
= 16238 16239
spec 74 1 2221
spec 73 9006 16241
spec 16240 234 16242
refl 16235
law 16244
subst 16237 16230 16156 16243 16245
+ 1 16232
= 16233 16247
refl 16231
law 16249
subst 16248 52 1 5797 16250
subst 16234 16235 16157 16246 16251
* 5 456
+ 5794 59
= 16253 16254
spec 73 51 16241
spec 16255 16148 16256
subst 16229 16231 16157 16252 16257
refl 16184
law 16259
subst 16228 16182 16157 16258 16260
subst 16188 16189 16158 16226 16261
* 16151 1
+ 59 70
= 16263 16264
spec 80 1 2221
spec 79 5 16266
spec 16265 16149 16267
subst 16155 16184 16158 16262 16268
subst 16155 16158 16047 16181 16269
* 13 14282
* 16151 14317
= 16272 16263
= 14317 1
+ 16148 51
+ 16152 51
= 16276 1
+ 9006 8160
+ 8999 456
+ 51 16202
= 16279 16280
+ 9029 8
+ 9029 1
+ 5 16283
= 16282 16284
all 16285
spec 34 9006 2221
spec 16286 51 16287
spec 16281 234 16288
+ 9006 8189
+ 8999 8056
= 16291 16202
refl 16290
law 16293
subst 16292 8189 8160 8190 16294
+ 16152 1
+ 8999 1104
= 16296 16297
+ 9029 5
+ 16299 1
= 16300 16282
all 16301
spec 23 9006 2221
spec 16302 234 16303
spec 16298 51 16304
subst 16277 16290 16278 16295 16305
subst 16277 16278 16149 16289 16306
s 16148
= 1 16276
+ 16148 0
s 16310
+ 16152 0
s 16312
= 16313 193
add0 16148
law 16315
refl 16311
law 16317
subst 16314 16310 16148 16316 16318
addS 16148 0
law 16320
subst 16277 16311 16308 16319 16321
refl 16275
law 16323
subst 16309 16275 16308 16322 16324
= 14317 193
= 14316 1
+ 51 127
* 16328 234
* 8160 375
= 16330 1
+ 234 9006
spec 3084 9006 3085
+ 15696 9006
* 51 375
+ 16335 8999
+ 1 8999
= 16336 16337
spec 56 234 2221
refl 16334
law 16340
subst 16338 15696 234 16339 16341
= 10194 10196
spec 8425 127 8426
spec 16343 234 16344
subst 16331 16334 16332 16342 16345
subst 16331 16332 16148 16333 16346
= 14316 5948
= 296 1
+ 127 51
spec 10647 51 10648
= 1 8189
= 8189 1
s 5621
= 8194 193
add0 127
law 16356
refl 16354
law 16358
subst 16355 5621 127 16357 16359
addS 127 0
law 16361
subst 16353 16354 335 16360 16362
refl 16350
law 16364
subst 16352 16350 335 16363 16365
subst 16349 16350 16328 16351 16366
refl 14281
law 16368
subst 16348 335 16328 16367 16369
subst 16327 16329 16148 16347 16370
refl 14282
law 16372
subst 16326 14281 16148 16371 16373
subst 16274 16308 16275 16325 16374
subst 16274 16275 16149 16307 16375
refl 16271
law 16377
subst 16273 14282 16149 16376 16378
= 16016 14322
spec 15552 1 15553
refl 16012
law 16382
subst 16380 8 13 16381 16383
subst 16147 16271 16150 16379 16384
subst 16147 16150 16047 16270 16385
refl 16013
law 16387
subst 16146 16012 16047 16386 16388
subst 16042 16048 16040 16145 16389
subst 16041 16013 16040 16390 16388
+ 16037 16157
+ 5957 127
+ 9027 16393
+ 17 16394
+ 16395 16160
= 16396 1
+ 9534 16036
+ 16034 16398
+ 1 16399
+ 5 16400
+ 6898 16394
+ 10239 16402
+ 5 16403
+ 17 16404
= 16405 1
+ 5 16399
+ 1 16407
+ 17 16403
+ 5 16409
= 16410 8
= 16409 1
+ 5 16398
+ 16034 16413
+ 17 16402
+ 10239 16415
= 16416 16066
+ 17 16073
+ 6898 25
= 16418 16419
+ 5 113
= 16099 16421
all 16422
spec 34 5 2221
spec 16423 9534 16424
spec 16420 16036 16425
refl 16414
law 16427
subst 16417 16413 16038 16426 16428
+ 17 16066
+ 10239 25
= 16430 16431
spec 16423 16034 16424
spec 16432 16398 16433
subst 16412 16414 16039 16429 16434
refl 16408
law 16436
subst 16411 16407 16039 16435 16437
spec 16423 1 16424
spec 32 16399 16439
subst 16406 16408 16040 16438 16440
+ 16036 16157
+ 5 16442
+ 16394 16160
+ 17 16444
= 16445 25
= 16444 1
+ 9534 16035
+ 16034 16448
+ 1 16449
+ 9007 16450
+ 6898 16393
+ 10239 16452
+ 5 16453
+ 9027 16454
= 16455 1
+ 9007 16449
+ 1 16457
+ 9027 16453
+ 5 16459
= 16460 8
= 16459 1
+ 9007 16448
+ 16034 16463
+ 9027 16452
+ 10239 16465
= 16466 16066
+ 9027 16073
+ 9027 1
+ 6898 16469
= 16468 16470
+ 9164 1
+ 5 16472
= 16087 16473
all 16474
spec 34 9007 2221
spec 16475 9534 16476
spec 16471 16035 16477
refl 16464
law 16479
subst 16467 16463 16398 16478 16480
+ 9027 16066
+ 10239 16469
= 16482 16483
spec 16475 16034 16476
spec 16484 16448 16485
subst 16462 16464 16399 16481 16486
refl 16458
law 16488
subst 16461 16457 16399 16487 16489
+ 9027 8
+ 5 16469
= 16491 16492
spec 16475 1 16476
spec 16493 16449 16494
subst 16456 16458 16400 16490 16495
+ 16035 16157
+ 9007 16497
+ 16393 16160
+ 9027 16499
= 16500 16469
= 16499 1
+ 9534 112
+ 16034 16503
+ 1 16504
+ 5955 16505
+ 6898 127
+ 10239 16507
+ 5 16508
+ 5957 16509
= 16510 1
+ 5955 16504
+ 1 16512
+ 5957 16508
+ 5 16514
= 16515 8
= 16514 1
+ 5955 16503
+ 16034 16518
+ 5957 16507
+ 10239 16520
= 16521 16066
+ 5957 16073
+ 6898 16082
= 16523 16524
+ 8454 8
+ 5 8470
= 16526 16527
all 16528
spec 34 5955 2221
spec 16529 9534 16530
spec 16525 112 16531
refl 16519
law 16533
subst 16522 16518 16448 16532 16534
+ 5957 16066
+ 10239 16082
= 16536 16537
spec 16529 16034 16530
spec 16538 16503 16539
subst 16517 16519 16449 16535 16540
refl 16513
law 16542
subst 16516 16512 16449 16541 16543
+ 5957 8
+ 5 16082
= 16545 16546
spec 16529 1 16530
spec 16547 16504 16548
subst 16511 16513 16450 16544 16549
+ 112 16157
+ 5955 16551
+ 127 16160
+ 5957 16553
= 16554 16082
= 16553 1
+ 112 16156
+ 1 16557
+ 127 16159
+ 5 16559
= 16560 8
= 16559 1
+ 112 9534
+ 16034 16563
+ 127 6898
+ 10239 16565
= 16566 16066
= 128 11140
spec 15 112 2221
spec 16568 9534 16569
refl 16564
law 16571
subst 16567 16563 16503 16570 16572
+ 127 16066
+ 10239 128
= 16574 16575
+ 234 8
+ 5 2051
= 16577 16578
all 16579
spec 34 112 2221
spec 16580 16034 16581
spec 16576 9534 16582
subst 16562 16564 16504 16573 16583
refl 16558
law 16585
subst 16561 16557 16504 16584 16586
+ 5 128
= 8498 16588
spec 16580 1 16581
spec 16589 16156 16590
subst 16556 16558 16505 16587 16591
refl 16552
law 16593
subst 16555 16551 16505 16592 16594
+ 16393 1
+ 5957 128
= 16596 16597
+ 8454 5
+ 16599 1
= 16600 16526
all 16601
spec 23 5955 2221
spec 16602 112 16603
spec 16598 16157 16604
subst 16502 16552 16506 16595 16605
subst 16502 16506 16450 16550 16606
refl 16498
law 16608
subst 16501 16497 16450 16607 16609
+ 16394 1
+ 9027 16596
= 16611 16612
spec 16089 16035 16090
spec 16613 16157 16614
subst 16447 16498 16451 16610 16615
subst 16447 16451 16400 16496 16616
refl 16443
law 16618
subst 16446 16442 16400 16617 16619
+ 16395 1
+ 17 16611
= 16621 16622
spec 16101 16036 16102
spec 16623 16157 16624
subst 16397 16443 16401 16620 16625
subst 16397 16401 16040 16441 16626
+ 16037 14866
+ 16395 16026
= 16629 16621
= 16026 1
* 16149 1
* 16153 5
= 16633 1
* 16148 1
+ 55 16635
* 16152 5
+ 238 16637
= 16638 1
+ 1 16635
+ 5 16637
= 16641 8
= 16637 1
* 9006 1
+ 16644 9541
* 8999 5
+ 16646 6906
= 16647 1
+ 16034 9541
+ 10239 6906
= 16650 16066
refl 16649
law 16652
subst 16651 9541 9534 9546 16653
= 16647 10203
= 16646 1
* 127 9534
* 234 6898
= 16658 1
* 3115 234
* 5955 1
* 5 9541
= 16661 16662
spec 85 127 3110
spec 16663 234 16664
* 3141 234
* 5965 375
= 16667 5948
= 9541 9534
spec 66 127 2221
spec 16669 1 16670
refl 16666
law 16672
subst 16668 3141 3115 16671 16673
= 1 16667
spec 9918 1 9919
spec 9490 234 16676
subst 16675 16666 16657 16677 16673
subst 16659 16666 16660 16674 16678
subst 16659 16660 16034 16665 16679
* 127 9541
* 234 6906
= 16682 9541
refl 16681
law 16684
subst 16683 9541 9534 9546 16685
spec 10412 1 10413
subst 16656 16681 16657 16686 16687
subst 16656 16657 16034 16680 16688
refl 16645
law 16690
subst 16655 16644 16034 16689 16691
subst 16648 16649 16156 16654 16692
* 16152 1
+ 10410 5922
= 16694 16695
* 16299 1
+ 10436 59
= 16697 16698
all 16699
spec 80 9006 2221
spec 16700 234 16701
spec 16696 1 16702
subst 16643 16645 16156 16693 16703
refl 16640
law 16705
subst 16642 16635 16156 16704 16706
+ 1 16637
= 16638 16708
refl 16636
law 16710
subst 16709 55 1 10205 16711
subst 16639 16640 16157 16707 16712
* 16153 1
+ 55 16694
= 16714 16715
spec 8425 16148 8426
spec 16716 1 16717
subst 16634 16636 16157 16713 16718
= 16026 64
subst 16720 14282 16149 16376 16029
subst 16631 16632 16157 16719 16721
refl 16628
law 16723
subst 16630 14866 16157 16722 16724
+ 1 16026
= 16032 16726
= 16023 1
= 16023 11140
= 16022 1
= 16022 70
refl 16019
law 16732
subst 16731 14282 16149 16376 16733
subst 16730 16183 16044 16223 16734
refl 16020
law 16736
subst 16729 16019 16044 16735 16737
subst 16728 16069 16037 16105 16738
+ 16020 14866
refl 16740
law 16741
subst 16727 16020 16037 16739 16742
subst 16033 16628 16392 16725 16743
subst 16033 16392 16040 16627 16744
subst 16033 16040 16013 16391 16745
subst 16025 14866 17 16031 16746
subst 16018 16020 375 16021 16747
mp 16014 16015 16748
intro 16749
mp 16011 2221 16750
intro 16751
gen 16752
mp 16006 2221 16753
intro 16754
dne 16755
mp 16003 2221 16756
intro 16757
gen 16758
mp 688 15998 16759
intro 16760
dne 16761
mp 702 15992 16762
intro 16763
intro 16764
intro 16765
gen 16766
gen 16767
gen 16768
gen 16769
gen 16770
mp 712 15985 16771
intro 16772
+ 2224 17
* 883 16774
+ 112 16775
= 16776 1
* 112 112
* 17 16778
* 1 16779
+ 17 2235
+ 5 16781
+ 16780 16782
+ 3094 16783
+ 8995 16784
+ 64 16785
* 5 16774
+ 16787 112
* 16788 335
+ 16789 17
= 1 16790
= 16790 1
+ 16780 16781
+ 3094 16793
+ 8995 16794
+ 64 16795
+ 16796 5
* 5 3095
* 127 127
* 112 16799
* 5 16800
+ 112 3095
+ 16801 16802
+ 16798 16803
+ 9040 16804
+ 5939 16805
+ 16806 17
= 16807 1
+ 16795 5
+ 64 16809
+ 16805 17
+ 5939 16811
= 16812 9756
= 16811 1
+ 16794 5
+ 8995 16815
+ 16804 17
+ 9040 16817
= 16818 9069
= 16817 1
+ 16793 5
+ 3094 16821
+ 16803 17
+ 16798 16823
+ 16798 1
= 16824 16825
= 16823 1
+ 16781 5
+ 16780 16828
+ 16802 17
+ 16801 16830
+ 16801 1
= 16831 16832
= 16830 1
+ 5 2235
+ 17 16835
+ 112 25
+ 17 113
= 16837 16838
all 16589
spec 34 17 2221
spec 16840 5 16841
spec 16839 2235 16842
+ 17 9734
+ 3095 17
+ 112 16845
= 16846 113
+ 3095 1
+ 1 3095
= 16848 16849
spec 15 2235 2221
spec 16850 5 16851
refl 16844
law 16853
subst 16847 9734 16835 16852 16854
+ 16802 1
+ 112 16848
= 16856 16857
spec 8500 2235 8501
spec 16858 5 16859
subst 16834 16844 16836 16855 16860
subst 16834 16836 16782 16843 16861
refl 16829
law 16863
subst 16833 16828 16782 16862 16864
+ 16803 1
+ 16801 16856
= 16866 16867
* 234 234
* 127 16869
* 17 16870
+ 16871 5
+ 16872 1
+ 16871 8
= 16873 16874
all 16875
spec 23 16780 2221
spec 16876 16781 16877
spec 16868 5 16878
subst 16827 16829 16783 16865 16879
refl 16822
law 16881
subst 16826 16821 16783 16880 16882
+ 16804 1
+ 16798 16866
= 16884 16885
* 17 9006
+ 16887 5
+ 16888 1
+ 16887 8
= 16889 16890
all 16891
spec 23 3094 2221
spec 16892 16793 16893
spec 16886 5 16894
subst 16820 16822 16784 16883 16895
refl 16816
law 16897
subst 16819 16815 16784 16896 16898
+ 16805 1
+ 9040 16884
= 16900 16901
spec 9445 16794 9446
spec 16902 5 16903
subst 16814 16816 16785 16899 16904
refl 16810
law 16906
subst 16813 16809 16785 16905 16907
+ 16806 1
+ 5939 16900
= 16909 16910
spec 10667 16795 10668
spec 16911 5 16912
subst 16808 16810 16786 16908 16913
= 16790 42
= 16789 1
+ 3094 17
+ 64 16917
+ 51 112
* 16918 16919
+ 16798 112
+ 5939 16921
* 16922 16328
= 16923 1
+ 64 8995
+ 16925 16794
+ 5939 9040
+ 16927 1
+ 5939 9069
= 16928 16929
spec 10667 8995 10668
spec 16930 16794 16931
* 64 16919
* 16917 16919
+ 16933 16934
* 5939 16328
* 16921 16328
+ 16936 16937
= 16938 1
+ 16925 16934
+ 16927 16937
= 16941 16928
= 16937 1
+ 3094 16780
+ 16944 16781
+ 16798 16801
+ 16946 1
+ 16798 16832
= 16947 16948
spec 16892 16780 16893
spec 16949 16781 16950
* 3094 16919
* 17 16919
+ 16952 16953
* 16798 16328
* 112 16328
+ 16955 16956
= 16957 1
+ 16944 16953
+ 16946 16956
= 16960 16947
= 16956 1
+ 16195 2235
* 112 51
+ 16964 3095
= 16965 16849
spec 53 17 2221
refl 16963
law 16968
subst 16966 16195 17 16967 16969
* 112 456
+ 16964 478
= 16971 16972
* 127 8
+ 3127 3141
= 16974 16975
all 16976
spec 74 17 2221
spec 16977 51 16978
spec 16973 112 16979
subst 16962 16963 16781 16970 16980
refl 16959
law 16982
subst 16961 16953 16781 16981 16983
+ 1 16956
= 16957 16985
= 16955 1
* 3094 51
* 3094 112
+ 16988 16989
* 16798 51
* 16798 127
+ 16991 16992
= 16993 1
+ 3094 16989
+ 16798 16992
= 16996 16825
= 16992 1
* 2235 112
* 1 16999
* 3095 127
* 5 17001
= 17002 59
spec 3150 112 3151
refl 17000
law 17005
subst 17003 16999 16779 17004 17006
* 16798 1
* 5 3148
= 17008 17009
spec 85 2235 3110
spec 17010 112 17011
subst 16998 17000 16780 17007 17012
refl 16995
law 17014
subst 16997 16989 16780 17013 17015
+ 1 16992
= 16993 17017
spec 53 3094 2221
refl 16990
law 17020
subst 17018 16988 3094 17019 17021
subst 16994 16995 16944 17016 17022
* 16798 456
+ 16991 17008
= 17024 17025
* 16887 8
* 16887 5
* 16887 1
+ 17028 17029
= 17027 17030
all 17031
spec 74 3094 2221
spec 17032 51 17033
spec 17026 112 17034
subst 16987 16990 16944 17023 17035
refl 16954
law 17037
subst 16986 16952 16944 17036 17038
subst 16958 16959 16945 16984 17039
* 16921 1
+ 17008 478
= 17041 17042
* 16888 1
+ 17029 59
= 17044 17045
all 17046
spec 80 3094 2221
spec 17047 17 17048
spec 17043 16919 17049
subst 16943 16954 16945 17040 17050
subst 16943 16945 16794 16951 17051
refl 16940
law 17053
subst 16942 16934 16794 17052 17054
+ 1 16937
= 16938 17056
= 16936 1
* 64 51
+ 17059 9681
* 5939 51
+ 17061 9684
= 17062 1
+ 64 9681
+ 5939 9684
= 17065 9756
refl 17064
law 17067
subst 17066 9681 8995 9726 17068
+ 1 9684
= 17062 17070
spec 53 64 2221
refl 17060
law 17073
subst 17071 17059 64 17072 17074
subst 17063 17064 16925 17069 17075
* 5939 456
+ 17061 9722
= 17077 17078
spec 10627 51 10628
spec 17079 112 17080
subst 17058 17060 16925 17076 17081
refl 16935
law 17083
subst 17057 16933 16925 17082 17084
subst 16939 16940 16926 17055 17085
* 16922 1
+ 9722 17041
= 17087 17088
spec 9738 16917 9739
spec 17089 16919 17090
subst 16924 16935 16926 17086 17091
subst 16924 16926 16796 16932 17092
* 16918 373
* 16922 335
= 17095 17087
= 335 1
+ 112 51
spec 16568 51 16569
= 1 16350
= 16350 1
s 5540
= 16354 193
add0 112
law 17104
refl 17102
law 17106
subst 17103 5540 112 17105 17107
addS 112 0
law 17109
subst 17101 17102 373 17108 17110
refl 17098
law 17112
subst 17100 17098 373 17111 17113
subst 17097 17098 16919 17099 17114
refl 17094
law 17116
subst 17096 373 16919 17115 17117
* 1 335
= 16789 17119
= 16788 1
+ 64 3094
+ 17122 17
+ 5939 16798
+ 17124 1
+ 5939 16825
= 17125 17126
spec 10667 3094 10668
spec 17127 17 17128
= 16788 13991
= 16787 1
* 1 16835
* 5 25
+ 5939 59
= 17133 17134
spec 73 5 16241
spec 17135 2235 17136
= 16787 59
= 16774 1
= 16774 42
refl 668
law 17141
subst 17140 572 2235 3159 17142
subst 17139 9734 16835 16852 17143
refl 671
law 17145
subst 17138 668 16835 17144 17146
subst 17131 17132 17122 17137 17147
refl 672
law 17149
subst 17130 671 17122 17148 17150
subst 17121 17123 16918 17129 17151
refl 673
law 17153
subst 17120 672 16918 17152 17154
subst 16916 17094 16920 17118 17155
subst 16916 16920 16796 17093 17156
refl 674
law 17158
subst 16915 673 16796 17157 17159
subst 16792 16797 16786 16914 17160
subst 16791 674 16786 17161 17159
+ 16780 16835
+ 3094 17163
+ 8995 17164
+ 64 17165
+ 17 17166
+ 17 3095
+ 16801 17168
+ 16798 17169
+ 9040 17170
+ 5939 17171
+ 112 17172
= 17173 1
+ 17 17165
+ 64 17175
+ 112 17171
+ 5939 17177
= 17178 9756
= 17177 1
+ 17 17164
+ 8995 17181
+ 112 17170
+ 9040 17183
= 17184 9069
= 17183 1
+ 17 17163
+ 3094 17187
+ 112 17169
+ 16798 17189
= 17190 16825
= 17189 1
+ 16780 16836
+ 112 17168
+ 16801 17194
= 17195 16832
refl 17193
law 17197
subst 17196 16836 16782 16843 17198
+ 112 16832
+ 16801 113
= 17200 17201
spec 16840 16780 16841
spec 17202 16835 17203
subst 17192 17193 16783 17199 17204
refl 17188
law 17206
subst 17191 17187 16783 17205 17207
+ 112 16825
+ 16798 113
= 17209 17210
spec 16840 3094 16841
spec 17211 17163 17212
subst 17186 17188 16784 17208 17213
refl 17182
law 17215
subst 17185 17181 16784 17214 17216
+ 112 9069
+ 9040 113
= 17218 17219
spec 16840 8995 16841
spec 17220 17164 17221
subst 17180 17182 16785 17217 17222
refl 17176
law 17224
subst 17179 17175 16785 17223 17225
+ 112 9756
+ 5939 113
= 17227 17228
spec 16840 64 16841
spec 17229 17165 17230
subst 17174 17176 16786 17226 17231
= 16776 113
= 16775 1
+ 1 3099
+ 51 17235
* 17236 16835
+ 5 3101
+ 51 17238
* 17239 17168
= 17240 1
+ 8995 16944
+ 64 17242
+ 16835 17243
+ 9040 16946
+ 5939 17245
+ 17168 17246
= 17247 1
+ 16780 2235
+ 3094 17249
+ 8995 17250
+ 64 17251
+ 5 17252
+ 16801 3095
+ 16798 17254
+ 9040 17255
+ 5939 17256
+ 17 17257
= 17258 1
+ 5 17251
+ 64 17260
+ 17 17256
+ 5939 17262
= 17263 9756
= 17262 1
+ 5 17250
+ 8995 17266
+ 17 17255
+ 9040 17268
= 17269 9069
= 17268 1
+ 5 17249
+ 3094 17272
+ 17 17254
+ 16798 17274
= 17275 16825
+ 17 16832
+ 16801 25
= 17277 17278
spec 16423 16780 16424
spec 17279 2235 17280
refl 17273
law 17282
subst 17276 17272 17163 17281 17283
+ 17 16825
+ 16798 25
= 17285 17286
spec 16423 3094 16424
spec 17287 17249 17288
subst 17271 17273 17164 17284 17289
refl 17267
law 17291
subst 17270 17266 17164 17290 17292
+ 17 9069
+ 9040 25
= 17294 17295
spec 16423 8995 16424
spec 17296 17250 17297
subst 17265 17267 17165 17293 17298
refl 17261
law 17300
subst 17264 17260 17165 17299 17301
+ 17 9756
+ 5939 25
= 17303 17304
spec 16423 64 16424
spec 17305 17251 17306
subst 17259 17261 17166 17302 17307
+ 2235 17243
+ 5 17309
+ 3095 17246
+ 17 17311
= 17312 25
= 17311 1
+ 2235 17242
+ 64 17315
+ 3095 17245
+ 5939 17317
= 17318 9756
= 17317 1
+ 2235 16944
+ 8995 17321
+ 3095 16946
+ 9040 17323
= 17324 9069
= 17323 1
+ 2235 16780
+ 3094 17327
+ 3095 16801
+ 16798 17329
= 17330 16825
spec 16850 16780 16851
refl 17328
law 17333
subst 17331 17327 17249 17332 17334
+ 3095 16825
+ 16798 16848
= 17336 17337
+ 9006 8
+ 9006 1
+ 5 17340
= 17339 17341
all 17342
spec 34 2235 2221
spec 17343 3094 17344
spec 17338 16780 17345
subst 17326 17328 17250 17335 17346
refl 17322
law 17348
subst 17325 17321 17250 17347 17349
+ 3095 9069
+ 9040 16848
= 17351 17352
spec 17343 8995 17344
spec 17353 16944 17354
subst 17320 17322 17251 17350 17355
refl 17316
law 17357
subst 17319 17315 17251 17356 17358
+ 3095 9756
+ 5939 16848
= 17360 17361
spec 17343 64 17344
spec 17362 17242 17363
subst 17314 17316 17252 17359 17364
refl 17310
law 17366
subst 17313 17309 17252 17365 17367
+ 17168 1
+ 17 16848
= 17369 17370
spec 16101 2235 16102
spec 17371 17243 17372
subst 17248 17310 17253 17368 17373
subst 17248 17253 17166 17308 17374
* 51 16835
* 17235 16835
+ 17376 17377
* 51 17168
* 17238 17168
+ 17379 17380
= 17381 1
+ 16835 17377
+ 17168 17380
= 17384 17369
= 17380 1
+ 8995 16780
+ 17122 17387
+ 9040 16801
+ 17124 17389
= 17390 1
+ 3094 17387
+ 64 17392
+ 16798 17389
+ 5939 17394
= 17395 9756
+ 16798 9069
+ 9040 16825
= 17397 17398
+ 16887 1
+ 5 17400
= 16890 17401
all 17402
spec 34 3094 2221
spec 17403 8995 17404
spec 17399 16780 17405
refl 17393
law 17407
subst 17396 17392 17242 17406 17408
spec 17127 17387 17128
subst 17391 17393 17243 17409 17410
* 3099 16835
+ 17132 17412
* 5 17168
* 3101 17168
+ 17414 17415
= 17416 1
+ 17122 17412
+ 17124 17415
= 17419 17125
= 17415 1
* 3099 5
* 3099 2235
+ 17422 17423
* 3101 17
* 3101 3095
+ 17425 17426
= 17427 1
+ 8995 17423
+ 9040 17426
= 17430 9069
= 17426 1
* 112 2235
* 1 17433
* 127 3095
* 5 17435
= 17436 59
= 17435 1
* 572 112
* 2224 127
= 17440 3115
refl 17439
law 17442
subst 17441 572 2235 3159 17443
= 1 17440
* 127 478
= 2225 17446
spec 9491 17 9492
spec 17447 112 17448
subst 17445 17439 17433 17449 17443
subst 17438 17439 16999 17444 17450
subst 17438 16999 16779 17004 17451
refl 17434
law 17453
subst 17437 17433 16779 17452 17454
* 3101 1
* 5 3141
= 17456 17457
spec 85 112 3110
spec 17458 2235 17459
subst 17432 17434 16780 17455 17460
refl 17429
law 17462
subst 17431 17423 16780 17461 17463
+ 1 17426
= 17427 17465
= 17425 1
* 1 148
* 5 146
= 17469 59
spec 3142 5 3143
refl 17468
law 17472
subst 17470 148 3106 17471 17473
spec 17458 5 17459
subst 17467 17468 8995 17474 17475
refl 17424
law 17477
subst 17466 17422 8995 17476 17478
subst 17428 17429 17387 17464 17479
* 3101 25
+ 17425 17456
= 17481 17482
* 5934 8
* 5934 5
* 5934 1
+ 17485 17486
= 17484 17487
all 17488
spec 74 3099 2221
spec 17489 5 17490
spec 17483 2235 17491
subst 17421 17424 17387 17480 17492
refl 17418
law 17494
subst 17420 17412 17387 17493 17495
+ 1 17415
= 17416 17497
refl 17413
law 17499
subst 17498 17132 17122 17137 17500
subst 17417 17418 17388 17496 17501
* 17238 1
+ 59 17456
= 17503 17504
spec 79 3099 16266
spec 17505 16835 17506
subst 17386 17413 17388 17502 17507
subst 17386 17388 17243 17411 17508
refl 17383
law 17510
subst 17385 17377 17243 17509 17511
+ 1 17380
= 17381 17513
= 17379 1
* 51 2235
+ 238 17516
* 51 3095
+ 8361 17518
= 17519 1
+ 5 17516
+ 17 17518
= 17522 25
spec 56 2235 2221
refl 17521
law 17525
subst 17523 17516 2235 17524 17526
+ 1 17518
= 17519 17528
refl 17517
law 17530
subst 17529 238 5 9824 17531
subst 17520 17521 16835 17527 17532
* 51 25
+ 8361 55
= 17534 17535
spec 9658 5 9659
spec 17536 2235 17537
subst 17515 17517 16835 17533 17538
refl 17378
law 17540
subst 17514 17376 16835 17539 17541
subst 17382 17383 17244 17512 17542
* 17239 1
+ 55 17503
= 17544 17545
spec 8425 17235 8426
spec 17546 16835 17547
subst 17241 17378 17244 17543 17548
subst 17241 17244 17166 17375 17549
* 17236 668
* 17239 16774
= 17552 17544
refl 17551
law 17554
subst 17553 668 16835 17144 17555
* 1 16774
= 16775 17557
= 883 1
+ 17235 51
+ 17238 51
= 17561 1
+ 51 3099
+ 1 17563
+ 5 456
= 17565 8088
spec 34 1 2221
spec 33 51 17567
spec 17566 3099 17568
+ 3099 51
+ 1 17570
+ 3101 51
+ 5 17572
= 17573 8
+ 3101 1
+ 1 3101
= 17575 17576
spec 15 3099 2221
spec 17577 51 17578
refl 17571
law 17580
subst 17574 17570 17563 17579 17581
+ 17238 1
+ 5 17575
= 17583 17584
spec 22 3099 16142
spec 17585 51 17586
subst 17562 17571 17564 17582 17587
subst 17562 17564 17236 17569 17588
s 17235
= 1 17561
+ 17235 0
s 17592
+ 17238 0
s 17594
= 17595 193
add0 17235
law 17597
refl 17593
law 17599
subst 17596 17592 17235 17598 17600
addS 17235 0
law 17602
subst 17562 17593 17590 17601 17603
refl 17560
law 17605
subst 17591 17560 17590 17604 17606
= 883 193
= 786 1
* 16919 1
* 16328 5
= 17611 1
+ 55 478
+ 238 3127
= 17614 1
+ 1 478
+ 5 3127
= 17617 8
refl 17616
law 17619
subst 17618 478 3099 3144 17620
+ 1 3127
= 17614 17622
refl 17613
law 17624
subst 17623 55 1 10205 17625
subst 17615 17616 17235 17621 17626
* 16328 1
+ 55 3141
= 17628 17629
spec 8425 112 8426
spec 17630 1 17631
subst 17612 17613 17235 17627 17632
= 786 64
refl 527
law 17635
subst 17634 373 16919 17115 17636
subst 17609 17610 17235 17633 17637
refl 667
law 17639
subst 17608 527 17235 17638 17640
subst 17559 17590 17560 17607 17641
subst 17559 17560 17236 17589 17642
refl 669
law 17644
subst 17558 667 17236 17643 17645
subst 17234 17551 17237 17556 17646
subst 17234 17237 17166 17550 17647
refl 670
law 17649
subst 17233 669 17166 17648 17650
subst 16777 17167 16786 17232 17651
subst 16777 16786 674 17162 17652
gen 17653
gen 17654
gen 17655
gen 17656
mp 679 16773 17657
intro 17658
imp 646 15579
all 17660
imp 17661 89
all 17662
imp 17663 89
imp 204 17664
all 17665
spec 17665 1 2221
spec 92 1 2221
mp 92 17667 17668
intro 17669
imp 526 15579
all 17671
imp 17672 89
all 17673
imp 17674 89
imp 602 17675
imp 17665 17676
all 17677
imp 1230 657
all 17679
imp 17680 89
all 17681
imp 17682 89
imp 97 17683
ind 17665
* 6 112
s 17686
* 17687 1
* 259 0
s 17689
= 17688 17690
imp 17691 89
all 17692
imp 17693 89
imp 1230 17694
all 17695
spec 17681 0 2221
spec 181 1 2221
imp 97 186
imp 440 17699
imp 108 11702
imp 1731 17701
all 17702
spec 125 193 2221
spec 17703 0 17704
spec 17700 1 17705
mp 1230 17706 2221
mp 97 17707 3338
mp 180 17698 17708
intro 17709
dne 17710
intro 17711
gen 17712
mp 17696 17697 17713
intro 17714
intro 17715
mp 17684 17685 17716
spec 14825 5 14826
mp 102 17718 14828
mp 602 17719 2221
mp 204 2221 17720
* 14317 17
s 17722
= 15589 17723
imp 17724 89
all 17725
imp 17726 89
imp 5324 17727
all 17728
imp 17729 89
all 17730
imp 17731 89
* 607 5
= 17733 15780
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
* 736 5
= 17740 15791
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 5281 17747
imp 5113 17748
imp 14315 17749
imp 14308 17750
imp 13876 14365
imp 469 17752
all 17753
* 902 5
s 15816
= 17755 17756
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 602 17763
imp 3466 17764
imp 17754 17765
imp 14361 17766
all 17767
= 456 337
imp 17769 89
all 17770
imp 17771 89
= 59 298
imp 17773 89
all 17774
imp 17775 89
imp 587 17776
imp 469 17777
all 17778
* 934 5
* 13600 1
s 17781
= 17780 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 602 17789
imp 598 17790
imp 17779 17791
imp 17772 17792
all 17793
all 17794
spec 623 112 2221
spec 17795 17 17796
spec 17768 17 17797
spec 17751 5 17798
mp 583 17799 2221
mp 594 17800 2221
spec 92 17 2221
mp 5057 17801 17802
mp 955 17803 2221
= 7 296
imp 17805 89
all 17806
imp 17807 89
* 15921 17
s 17809
= 15953 17810
imp 17811 89
all 17812
imp 17813 89
imp 17808 17814
all 17815
imp 17816 89
all 17817
imp 17818 89
= 7 376
imp 17820 89
all 17821
imp 17822 89
* 14578 1
* 14609 17
s 17825
= 17824 17826
imp 17827 89
all 17828
imp 17829 89
imp 17823 17830
all 17831
imp 17832 89
all 17833
imp 17834 89
* 127 17810
+ 17836 17
* 15921 17837
s 17838
= 15953 17839
imp 17840 89
all 17841
imp 17842 89
imp 17808 17843
all 17844
* 17 15780
+ 17846 1
spec 17833 17847 2221
* 934 1
= 17849 5
imp 17850 89
all 17851
imp 17852 89
s 16026
* 15638 17854
* 112 17854
+ 17856 5
* 14317 17857
s 17858
= 1 17839
* 15921 1
s 17861
* 127 17862
+ 17863 1
* 15921 17864
s 17865
* 15923 17862
= 17866 17867
* 14609 1
s 17869
* 5 17870
+ 17871 1
* 14609 17872
s 17873
* 14609 5
s 17875
* 17876 17870
= 17874 17877
all 17878
spec 634 14317 2221
spec 17879 112 17880
spec 17868 5 17881
refl 17859
law 17883
subst 17860 17859 17855 17882 17884
imp 3760 89
* 15923 17810
= 15953 17887
imp 17888 89
all 17889
imp 17890 89
* 14609 234
s 17892
= 17849 17893
imp 17894 89
all 17895
imp 17896 89
* 17893 5
= 17849 17898
imp 17899 89
all 17900
imp 17901 89
imp 17897 17902
= 15873 17
imp 17904 89
all 17905
imp 17906 89
= 15873 69
imp 17908 89
all 17909
imp 17910 89
imp 17907 17911
all 17912
* 193 375
s 17914
spec 489 17915 2221
spec 17913 15638 17916
spec 17903 17854 17917
= 7 234
imp 17919 89
all 17920
imp 17921 89
= 17824 17893
imp 17923 89
all 17924
imp 17925 89
imp 15950 17926
spec 17927 1 2221
spec 209 127 15526
spec 492 1 2221
spec 491 127 17930
mp 17808 17931 2221
mp 4394 17929 17932
mp 17886 17933 2221
mp 17922 17928 17934
mp 15957 17918 17935
mp 17891 2221 17936
intro 17937
* 14609 112
s 17939
* 17893 17940
= 17824 17941
imp 17942 89
all 17943
imp 17944 89
subst 3374 1 127 2221 3376
* 376 298
s 17947
* 17948 1
= 17949 5
imp 17950 89
all 17951
imp 17952 89
* 17854 15638
= 1 17887
* 15923 1
* 1 15923
= 17956 17957
spec 66 15638 2221
spec 17958 17854 17959
refl 17855
law 17961
subst 17955 17855 17954 17960 17962
* 13570 1
= 17964 17810
imp 17965 89
all 17966
imp 17967 89
= 17949 17940
imp 17969 89
all 17970
imp 17971 89
* 17940 5
= 17949 17973
imp 17974 89
all 17975
imp 17976 89
imp 17972 17977
* 338 327
s 17979
* 17980 1
= 17981 17
imp 17982 89
all 17983
imp 17984 89
= 17981 69
imp 17986 89
all 17987
imp 17988 89
imp 17985 17989
all 17990
spec 489 13541 2221
spec 17991 17854 17992
spec 17978 15638 17993
* 13541 17
= 17995 17854
spec 17966 17 2221
mp 17996 17997 2221
intro 17998
mp 17968 17994 17999
subst 17953 17954 17855 17963 18000
subst 17945 127 1 17946 18001
mp 17891 2221 18002
intro 18003
mp 17886 17938 18004
intro 18005
dne 18006
subst 17853 17855 17859 17885 18007
intro 18008
gen 18009
mp 17845 17848 18010
intro 18011
mp 17835 2221 18012
intro 18013
gen 18014
mp 17736 2221 18015
intro 18016
dne 18017
mp 17819 2221 18018
intro 18019
gen 18020
mp 17739 17804 18021
intro 18022
dne 18023
mp 17732 2221 18024
intro 18025
gen 18026
mp 17663 17721 18027
intro 18028
dne 18029
intro 18030
intro 18031
gen 18032
mp 17678 17717 18033
mp 17666 17670 18034
intro 18035
intro 18036
gen 18037
gen 18038
mp 666 17659 18039
intro 18040
s 148
* 17 18042
+ 18043 5
* 112 18044
s 18045
= 18046 1
* 17 17
* 5 18048
* 1 18049
+ 3104 5939
+ 18050 18051
+ 51 18052
s 572
* 18054 18042
= 1 18055
= 18055 1
+ 51 5939
+ 51 3104
* 18058 18059
+ 51 2235
+ 51 3106
* 18061 18062
= 18063 1
+ 18050 5939
+ 18059 18065
* 5 16779
+ 18067 2235
+ 18062 18068
= 18069 1
+ 3104 18065
+ 51 18071
+ 3106 18068
+ 51 18073
= 18074 456
+ 18067 1
+ 3106 18076
+ 3106 1
+ 18067 18078
= 18077 18079
+ 9039 8
+ 9039 1
+ 5 18082
= 18081 18083
all 18084
spec 34 3104 2221
spec 18085 18050 18086
spec 18080 5939 18087
refl 18072
law 18089
subst 18075 18071 18052 18088 18090
+ 18062 1
+ 51 18078
= 18092 18093
spec 8090 3104 8091
spec 18094 18065 18095
subst 18070 18072 18053 18091 18096
* 51 18059
* 5939 18059
+ 18098 18099
* 51 18062
* 2235 18062
+ 18101 18102
= 18103 1
+ 18059 18099
+ 18062 18102
= 18106 18092
= 18102 1
+ 5939 18050
+ 2235 1
+ 1 2235
= 18110 18111
spec 15 5939 2221
spec 18112 18050 18113
* 5939 3104
+ 17061 18115
* 2235 51
* 2235 3106
+ 18117 18118
= 18119 1
+ 5939 18115
+ 2235 18118
= 18122 18110
= 18118 1
* 1 18048
* 5 18125
* 5 16778
* 17 18127
= 18128 1
* 64 18048
spec 9724 18048 9725
* 59 18048
* 69 16778
* 1 16778
= 18133 18134
refl 18132
law 18136
subst 18135 59 64 9769 18137
= 1 18133
spec 84 18048 9774
subst 18139 18132 18126 18140 18137
subst 18129 18132 18130 18138 18141
subst 18129 18130 18050 18131 18142
* 17 3104
* 5 18144
* 112 3106
* 17 18146
= 18147 70
= 18146 1
* 3104 17
spec 3109 17 3111
* 70 17
* 148 112
= 18153 3099
refl 18152
law 18155
subst 18154 70 3104 3119 18156
= 1 18153
spec 3126 17 3133
subst 18158 18152 18144 18159 18156
subst 18149 18152 18150 18157 18160
subst 18149 18150 18125 18151 18161
refl 18145
law 18163
subst 18148 18144 18125 18162 18164
spec 5998 3104 5999
subst 18124 18145 18126 18165 18166
subst 18124 18126 18050 18143 18167
refl 18121
law 18169
subst 18123 18115 18050 18168 18170
+ 1 18118
= 18119 18172
spec 53 5939 2221
refl 18116
law 18175
subst 18173 17061 5939 18174 18176
subst 18120 18121 18109 18171 18177
* 2235 456
+ 18117 2236
= 18179 18180
* 3095 8
+ 3096 3148
= 18182 18183
all 18184
spec 74 5939 2221
spec 18185 51 18186
spec 18181 3104 18187
subst 18108 18116 18109 18178 18188
subst 18108 18109 18065 18114 18189
refl 18105
law 18191
subst 18107 18099 18065 18190 18192
+ 1 18102
= 18103 18194
= 18101 1
* 51 51
* 51 3104
+ 18197 18198
* 51 3106
+ 18197 18200
= 18201 1
+ 51 18198
+ 51 18200
= 18204 456
spec 56 3104 2221
refl 18203
law 18207
subst 18205 18198 3104 18206 18208
+ 1 18200
= 18201 18210
spec 56 51 2221
refl 18199
law 18213
subst 18211 18197 51 18212 18214
subst 18202 18203 18059 18209 18215
* 51 456
+ 18197 55
= 18217 18218
spec 9658 51 9659
spec 18219 3104 18220
subst 18196 18199 18059 18216 18221
refl 18100
law 18223
subst 18195 18098 18059 18222 18224
subst 18104 18105 18066 18193 18225
* 18061 1
+ 55 2236
= 18227 18228
spec 8425 5939 8426
spec 18229 18059 18230
subst 18064 18100 18066 18226 18231
subst 18064 18066 18053 18097 18232
* 18058 625
* 18061 18042
= 18235 18227
= 18042 1
+ 3104 51
+ 1 3106
= 18078 18239
spec 15 3104 2221
spec 18240 51 18241
s 3104
+ 3106 51
= 1 18244
= 18244 1
+ 3104 0
s 18247
+ 3106 0
s 18249
= 18250 193
add0 3104
law 18252
refl 18248
law 18254
subst 18251 18247 3104 18253 18255
addS 3104 0
law 18257
subst 18246 18248 18243 18256 18258
refl 18238
law 18260
subst 18245 18238 18243 18259 18261
= 18042 193
refl 625
law 18264
subst 18263 70 3104 3119 18265
subst 18237 18243 18238 18262 18266
subst 18237 18238 18059 18242 18267
refl 18234
law 18269
subst 18236 625 18059 18268 18270
* 1 18042
= 18055 18272
= 18054 1
+ 5939 51
spec 18112 51 18113
s 5939
+ 2235 51
= 1 18278
= 18278 1
+ 5939 0
s 18281
+ 2235 0
s 18283
= 18284 193
add0 5939
law 18286
refl 18282
law 18288
subst 18285 18281 5939 18287 18289
addS 5939 0
law 18291
subst 18280 18282 18277 18290 18292
refl 18275
law 18294
subst 18279 18275 18277 18293 18295
= 18054 193
refl 630
law 18298
subst 18297 69 5939 5991 18299
subst 18274 18277 18275 18296 18300
subst 18274 18275 18058 18276 18301
refl 631
law 18303
subst 18273 630 18058 18302 18304
subst 18057 18234 18060 18271 18305
subst 18057 18060 18053 18233 18306
subst 18056 631 18053 18307 18304
+ 18052 51
+ 3106 2235
+ 18067 18310
+ 18311 51
= 18312 1
+ 51 18051
+ 18050 18314
+ 18067 456
+ 51 18076
= 18316 18317
* 17 16800
+ 18319 8
+ 18319 1
+ 5 18321
= 18320 18322
all 18323
spec 34 18050 2221
spec 18324 51 18325
spec 18318 18051 18326
+ 18051 51
+ 18050 18328
+ 18310 51
+ 18067 18330
= 18331 18076
= 18330 1
+ 3104 18058
+ 3106 456
= 18335 18093
spec 18085 51 18086
spec 18336 5939 18337
+ 3104 18275
+ 3106 18278
= 18340 18078
refl 18339
law 18342
subst 18341 18275 18058 18276 18343
+ 18310 1
+ 3106 18110
= 18345 18346
+ 9039 5
+ 18348 1
= 18349 18081
all 18350
spec 23 3104 2221
spec 18351 5939 18352
spec 18347 51 18353
subst 18333 18339 18334 18344 18354
subst 18333 18334 18314 18338 18355
refl 18329
law 18357
subst 18332 18328 18314 18356 18358
+ 18311 1
+ 18067 18345
= 18360 18361
+ 18319 5
+ 18363 1
= 18364 18320
all 18365
spec 23 18050 2221
spec 18366 18051 18367
spec 18362 51 18368
subst 18313 18329 18315 18359 18369
subst 18313 18315 18053 18327 18370
s 18052
= 1 18312
+ 18052 0
s 18374
+ 18311 0
s 18376
= 18377 193
add0 18052
law 18379
refl 18375
law 18381
subst 18378 18374 18052 18380 18382
addS 18052 0
law 18384
subst 18313 18375 18372 18383 18385
refl 18309
law 18387
subst 18373 18309 18372 18386 18388
= 18046 193
= 18045 1
* 1 5939
+ 18392 5
+ 1 18393
* 17 18394
* 5 2235
+ 18396 17
+ 5 18397
* 112 18398
= 18399 1
* 17 18393
+ 70 18401
* 112 18397
+ 148 18403
= 18404 1
+ 3104 18401
+ 3106 18403
= 18407 18078
= 18403 1
* 17 18392
+ 18410 69
* 112 18396
+ 18412 572
= 18413 1
+ 18050 69
+ 18067 572
= 18416 18076
refl 18415
law 18418
subst 18417 69 5939 5991 18419
+ 1 572
= 18413 18421
= 18412 1
* 17 5939
* 1 18424
* 5 17433
= 18426 59
= 17433 1
* 5939 17
spec 5998 17 5999
* 69 17
= 17439 3099
refl 18431
law 18433
subst 18432 69 5939 5991 18434
= 1 17439
* 112 70
= 2230 18437
spec 3131 5 3132
spec 18438 17 18439
subst 18436 18431 18424 18440 18434
subst 18428 18431 18429 18435 18441
subst 18428 18429 18049 18430 18442
refl 18425
law 18444
subst 18427 18424 18049 18443 18445
* 3104 5939
spec 3109 5939 3111
* 70 5939
* 148 2235
= 18450 3094
refl 18449
law 18452
subst 18451 70 3104 3119 18453
= 1 18450
spec 3126 5939 3133
subst 18455 18449 18410 18456 18453
subst 18423 18449 18447 18454 18457
subst 18423 18447 18425 18448 18458
subst 18423 18425 18050 18446 18459
refl 18411
law 18461
subst 18422 18410 18050 18460 18462
subst 18414 18415 18065 18420 18463
+ 18396 1
* 112 18465
+ 18412 478
= 18466 18467
spec 16977 18392 16978
spec 18468 5 18469
subst 18409 18411 18065 18464 18470
refl 18406
law 18472
subst 18408 18401 18065 18471 18473
+ 1 18403
= 18404 18475
refl 18402
law 18477
subst 18476 70 3104 3119 18478
subst 18405 18406 18071 18474 18479
spec 16977 1 16978
spec 10186 18393 18481
subst 18400 18402 18071 18480 18482
subst 18400 18071 18052 18088 18483
= 18045 478
= 18044 1
+ 18393 1
+ 18397 5
= 18488 1
+ 18392 13
+ 18396 8
+ 5 18465
= 18491 18492
* 17 3095
+ 18494 8
+ 18494 1
+ 5 18496
= 18495 18497
all 18498
spec 34 18392 2221
spec 18499 1 18500
spec 18493 5 18501
+ 18392 8
+ 18396 18
= 18504 18465
refl 18503
law 18506
subst 18505 8 13 16381 18507
+ 18397 1
+ 18396 25
= 18509 18510
+ 18494 5
+ 18512 1
= 18513 18495
all 18514
spec 23 18392 2221
spec 18515 5 18516
spec 18511 1 18517
subst 18489 18503 18490 18508 18518
subst 18489 18490 18394 18502 18519
= 18044 13
= 18043 1
* 5 18059
* 17 18062
= 18524 1
+ 5 18392
spec 15552 18392 15553
* 5 3104
+ 5794 18528
* 17 3106
+ 16195 18530
= 18531 1
+ 5 18528
+ 17 18530
= 18534 25
= 18530 1
* 64 17
spec 9724 17 9725
* 69 112
= 18539 3099
refl 2569
law 18541
subst 18540 59 64 9769 18542
= 1 18539
spec 84 17 9774
subst 18544 2569 18528 18545 18542
subst 18536 2569 18537 18543 18546
subst 18536 18537 18392 18538 18547
refl 18533
law 18549
subst 18535 18528 18392 18548 18550
+ 1 18530
= 18531 18552
refl 18529
law 18554
subst 18553 5794 5 16213 18555
subst 18532 18533 18526 18551 18556
spec 16220 3104 16221
subst 18525 18529 18526 18557 18558
subst 18525 18526 18393 18527 18559
= 18043 70
refl 626
law 18562
subst 18561 625 18059 18268 18563
subst 18522 18523 18393 18560 18564
refl 627
law 18566
subst 18521 626 18393 18565 18567
subst 18486 18487 18394 18520 18568
refl 628
law 18570
subst 18485 627 18394 18569 18571
subst 18391 18395 18052 18484 18572
refl 629
law 18574
subst 18390 628 18052 18573 18575
subst 18047 18372 18309 18389 18576
subst 18047 18309 18053 18371 18577
subst 18047 18053 631 18308 18578
gen 18579
gen 18580
gen 18581
mp 635 18041 18582
intro 18583
* 12931 5
* 13541 1
s 18586
= 18585 18587
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
= 58 234
imp 18595 89
all 18596
spec 14314 193 2221
spec 460 1 2221
mp 460 18598 18599
imp 853 186
imp 14177 18601
spec 17703 17 17704
spec 18602 112 18603
+ 193 5
= 18605 17
spec 644 5 2221
+ 6 17
= 18608 1
+ 51 13
+ 168 5
= 1 18611
= 18611 1
+ 51 17
+ 18614 5
= 18615 1
+ 51 18
= 18617 456
refl 8088
law 18619
subst 18618 8 13 16381 18620
+ 18614 1
+ 51 25
= 18622 18623
spec 8090 5 8091
spec 18624 1 18625
subst 18616 8088 18610 18621 18626
= 18611 13
= 168 1
+ 5 51
spec 15552 51 15553
+ 17 51
= 1 18632
= 18632 1
s 5530
s 5532
= 18636 193
refl 18635
law 18638
subst 18637 5530 5 5789 18639
addS 5 0
law 18641
subst 18634 18635 6 18640 18642
refl 18630
law 18644
subst 18633 18630 6 18643 18645
subst 18629 18630 8086 18631 18646
refl 7
law 18648
subst 18628 6 8086 18647 18649
subst 18613 8087 18610 18627 18650
subst 18612 7 18610 18651 18649
+ 456 5
spec 8090 1 8091
spec 8089 5 18654
= 18608 42
= 6 1
+ 1 51
spec 15 1 2221
spec 14 51 18659
= 1 18630
= 18630 1
+ 1 0
s 18663
= 18635 193
add0 1
law 18666
refl 18664
law 18668
subst 18665 18663 1 18667 18669
addS 1 0
law 18671
subst 18662 18664 193 18670 18672
refl 18658
law 18674
subst 18661 18658 193 18673 18675
subst 18657 18658 456 18660 18676
refl 18605
law 18678
subst 18656 193 456 18677 18679
subst 18609 18653 18610 18655 18680
subst 18609 18610 7 18652 18681
subst 18609 7 17 2221 18682
mp 18606 18607 18683
intro 18684
mp 646 18604 18685
mp 1770 18686 2221
mp 5281 18600 18687
* 14460 5
s 17964
= 18689 18690
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
* 12931 1
* 12930 12930
* 12930 18699
s 18700
= 18698 18701
imp 18702 89
all 18703
= 456 12930
imp 18705 89
all 18706
imp 18707 89
spec 570 603 2221
spec 7079 234 7080
mp 7069 18710 7082
mp 14361 18711 2221
mp 18708 18709 18712
* 296 298
s 18714
* 18715 5
s 17949
= 18716 18717
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
* 335 17
* 335 14459
* 18725 18726
+ 18727 5
* 14460 18728
= 18729 18690
imp 18730 89
all 18731
imp 18732 89
* 373 12930
* 11111 18734
+ 18735 1
spec 18722 18736 2221
* 12931 18736
* 13541 18735
s 18739
= 18738 18740
spec 18731 18735 2221
= 18729 1
* 12931 18735
+ 18744 18698
* 14460 18727
+ 18746 18689
= 18747 1
+ 18744 18701
* 14459 14459
* 14459 18750
s 18751
+ 18746 18752
= 18753 1
* 735 18735
s 18755
+ 18744 18756
* 13479 18727
s 18758
+ 18746 18759
= 18760 1
+ 12931 735
* 18762 18735
s 18763
+ 14460 13479
* 18765 18727
s 18766
* 1 18727
s 18768
= 18767 18769
= 1 13570
= 13570 1
+ 373 168
* 18773 375
s 18774
+ 335 373
* 18776 337
s 18777
= 18778 1
+ 12930 735
s 18780
= 1 18765
+ 14460 1
+ 14459 1
s 18784
= 18783 18785
spec 11 12930 2221
spec 18786 735 18787
refl 18762
law 18789
subst 18782 18762 18781 18788 18790
= 18778 193
* 18776 1
+ 789 527
= 18793 18794
+ 296 5
* 18796 1
+ 7209 59
= 18797 18798
all 18799
spec 80 373 2221
spec 18800 168 18801
spec 18795 375 18802
refl 18775
law 18804
subst 18792 18774 18780 18803 18805
subst 18779 18781 18762 18791 18806
s 6878
= 13570 18808
s 1455
= 1 18776
addS 373 17
law 18812
refl 18773
law 18814
subst 18811 18773 18810 18813 18815
= 296 193
+ 335 112
= 1 18818
refl 1455
law 18820
subst 18819 1455 127 2221 18821
refl 335
law 18823
subst 18817 127 1455 18822 18824
subst 16349 18810 18773 18816 18825
refl 13541
law 18827
subst 18809 335 18773 18826 18828
subst 18772 18775 18762 18807 18829
subst 18771 13541 18762 18830 18828
refl 18764
law 18832
subst 18770 18762 13541 18831 18833
+ 18744 18755
s 18835
+ 18746 18758
s 18837
= 18838 193
= 1 18766
* 18765 1
* 14460 1
* 13479 1
+ 18842 18843
= 18841 18844
+ 18715 5
* 18846 1
* 18715 1
+ 18848 59
= 18847 18849
all 18850
spec 80 12931 2221
spec 18851 735 18852
spec 18845 18735 18853
refl 18763
law 18855
subst 18840 18763 18835 18854 18856
refl 18836
law 18858
subst 18839 18835 18763 18857 18859
addS 18744 18755
law 18861
subst 18761 18836 18764 18860 18862
subst 18761 18764 18740 18834 18863
+ 18746 193
= 18753 18865
= 1 18758
= 18758 1
* 168 11111
* 375 18734
* 18869 18870
* 337 18726
* 1 18872
= 18873 18751
* 373 18725
= 1 18875
= 18875 1
* 373 273
* 335 12695
= 18879 789
refl 18878
law 18881
subst 18880 273 375 2221 18882
+ 18396 3106
+ 5939 18884
+ 5 18885
= 1 18879
= 18879 1
+ 5 5939
* 16919 18889
* 16328 16781
= 18891 1
+ 18889 18884
+ 16781 1
+ 17 18110
= 18894 18895
spec 16101 5939 16102
spec 18896 18884 18897
* 51 18889
* 112 18889
+ 18899 18900
* 51 16781
* 127 16781
+ 18902 18903
= 18904 1
+ 18889 18900
+ 16781 18903
= 18907 18894
= 18903 1
+ 3106 18396
+ 1 9039
= 18082 18911
spec 15 3106 2221
spec 18912 18396 18913
* 112 5939
+ 148 18915
* 127 2235
+ 146 18917
= 18918 1
+ 3106 18915
+ 9039 18917
= 18921 18082
= 18917 1
* 5 572
* 17 2224
= 18925 70
refl 18924
law 18927
subst 18926 572 2235 3159 18928
* 3106 17
* 9039 1
* 17 3141
= 18931 18932
spec 5961 112 5962
spec 18933 17 18934
* 148 17
* 146 112
= 18937 3099
refl 18936
law 18939
subst 18938 148 3106 17471 18940
= 1 18937
* 146 1
* 127 70
= 18943 18944
spec 9491 5 9492
spec 18945 17 18946
subst 18942 18936 18915 18947 18940
subst 18923 18936 18930 18941 18948
subst 18923 18930 18924 18935 18949
subst 18923 18924 18396 18929 18950
refl 18920
law 18952
subst 18922 18915 18396 18951 18953
+ 1 18917
= 18918 18955
refl 18916
law 18957
subst 18956 148 3106 17471 18958
subst 18919 18920 18910 18954 18959
* 127 25
+ 146 3141
= 18961 18962
* 234 8
+ 5965 9541
= 18964 18965
all 18966
spec 74 112 2221
spec 18967 5 18968
spec 18963 5939 18969
subst 18909 18916 18910 18960 18970
subst 18909 18910 18884 18914 18971
refl 18906
law 18973
subst 18908 18900 18884 18972 18974
+ 1 18903
= 18904 18976
= 18902 1
* 51 5939
+ 238 18979
+ 8361 17516
= 18981 1
+ 5 18979
+ 17 17516
= 18984 25
spec 56 5939 2221
refl 18983
law 18987
subst 18985 18979 5939 18986 18988
+ 1 17516
= 18981 18990
refl 18980
law 18992
subst 18991 238 5 9824 18993
subst 18982 18983 18889 18989 18994
spec 17536 5939 17537
subst 18978 18980 18889 18995 18996
refl 18901
law 18998
subst 18977 18899 18889 18997 18999
subst 18905 18906 18893 18975 19000
spec 17630 18889 17631
subst 18892 18901 18893 19001 19002
subst 18892 18893 18886 18898 19003
* 16919 273
* 16328 12695
= 19006 17628
= 12695 1
* 18614 5
* 16919 17
= 19010 1
+ 238 69
+ 8361 572
= 19013 1
+ 5 69
+ 17 572
= 19016 25
refl 19015
law 19018
subst 19017 69 5939 5991 19019
= 19013 18421
refl 19012
law 19022
subst 19021 238 5 9824 19023
subst 19014 19015 18889 19020 19024
= 17610 17613
spec 8425 17 8426
spec 19026 5 19027
subst 19011 19012 18889 19025 19028
= 12695 3104
= 373 1
spec 13992 51 13993
= 1 17098
= 17098 1
= 17102 193
add0 17
law 19036
refl 18636
law 19038
subst 19035 5532 17 19037 19039
addS 17 0
law 19041
subst 19034 18636 168 19040 19042
refl 18632
law 19044
subst 19033 18632 168 19043 19045
subst 19031 18632 18614 19032 19046
refl 273
law 19048
subst 19030 168 18614 19047 19049
subst 19008 19009 18889 19029 19050
refl 19005
law 19052
subst 19007 273 18889 19051 19053
* 1 12695
= 18879 19055
subst 19056 373 16919 17115 18882
subst 18888 19005 18890 19054 19057
subst 18888 18890 18886 19004 19058
subst 18887 18878 18886 19059 18882
+ 5 3106
* 18614 19061
+ 17 9039
* 16919 19063
= 19064 1
+ 5939 18396
+ 19061 19066
+ 2235 18494
+ 19063 19068
= 19069 1
+ 3106 19066
+ 5 19071
+ 9039 19068
+ 17 19073
= 19074 25
= 19073 1
+ 5939 18910
+ 9039 18494
+ 2235 19078
= 19079 18110
refl 19077
law 19081
subst 19080 18910 18884 18914 19082
+ 9039 18110
+ 2235 18082
= 19084 19085
+ 8996 8
+ 8996 1
+ 5 19088
= 19087 19089
all 19090
spec 34 3106 2221
spec 19091 5939 19092
spec 19086 18396 19093
subst 19076 19077 18885 19083 19094
refl 19072
law 19096
subst 19075 19071 18885 19095 19097
+ 19063 1
+ 17 18082
= 19099 19100
spec 16101 3106 16102
spec 19101 19066 19102
subst 19070 19072 18886 19098 19103
* 51 19061
* 17 19061
+ 19105 19106
* 51 19063
* 112 19063
+ 19108 19109
= 19110 1
+ 19061 19106
+ 19063 19109
= 19113 19099
= 19109 1
+ 69 18530
* 112 9039
+ 572 19117
= 19118 1
+ 5939 18530
+ 2235 19117
= 19121 18110
= 19117 1
* 5939 112
spec 5998 112 5999
* 572 127
= 19126 3115
refl 18539
law 19128
subst 19127 69 5939 5991 19129
= 1 19126
spec 18438 112 18439
subst 19131 18539 18530 19132 19129
subst 19123 18539 19124 19130 19133
subst 19123 19124 18396 19125 19134
refl 19120
law 19136
subst 19122 18530 18396 19135 19137
+ 1 19117
= 19118 19139
refl 19116
law 19141
subst 19140 69 5939 5991 19142
subst 19119 19120 19066 19138 19143
* 112 25
+ 572 478
= 19145 19146
spec 16977 5 16978
spec 19147 3106 19148
subst 19115 19116 19066 19144 19149
refl 19112
law 19151
subst 19114 19106 19066 19150 19152
+ 1 19109
= 19110 19154
= 19108 1
+ 238 18200
* 51 9039
+ 8361 19158
= 19159 1
+ 5 18200
+ 17 19158
= 19162 25
spec 56 3106 2221
refl 19161
law 19165
subst 19163 18200 3106 19164 19166
+ 1 19158
= 19159 19168
refl 19157
law 19170
subst 19169 238 5 9824 19171
subst 19160 19161 19061 19167 19172
spec 17536 3106 17537
subst 19156 19157 19061 19173 19174
refl 19107
law 19176
subst 19155 19105 19061 19175 19177
subst 19111 19112 19067 19153 19178
spec 19026 19061 19027
subst 19065 19107 19067 19179 19180
subst 19065 19067 18886 19104 19181
* 18614 11111
* 16919 18725
= 19184 17610
= 18725 1
* 16919 5
* 16328 17
= 19188 1
+ 238 148
+ 8361 146
= 19191 1
+ 5 148
+ 17 146
= 19194 25
refl 19193
law 19196
subst 19195 148 3106 17471 19197
+ 1 146
= 19191 19199
refl 19190
law 19201
subst 19200 238 5 9824 19202
subst 19192 19193 19061 19198 19203
spec 17630 5 17631
subst 19189 19190 19061 19204 19205
= 18725 3104
refl 11111
law 19208
subst 19207 373 16919 17115 19209
subst 19186 19187 19061 19206 19210
refl 19183
law 19212
subst 19185 11111 19061 19211 19213
* 1 18725
= 18875 19215
refl 18869
law 19217
subst 19216 168 18614 19047 19218
subst 18877 19183 19062 19214 19219
subst 18877 19062 18886 19182 19220
subst 18877 18886 18878 19060 19221
subst 18877 18878 12930 18883 19222
subst 18876 18869 12930 19223 19218
* 14459 1
= 19225 18751
= 1 18872
= 18872 1
* 375 373
* 19229 12930
* 337 335
* 19231 14459
* 1 14459
= 19232 19233
spec 6892 373 6893
refl 19230
law 19236
subst 19234 19229 12930 19235 19237
= 1 19232
* 19231 1
* 337 789
= 19240 19241
spec 6923 373 6924
spec 19242 12930 19243
subst 19239 19230 18870 19244 19237
subst 19228 19230 18699 19238 19245
refl 18870
law 19247
subst 19227 18870 18699 19246 19248
refl 18700
law 19250
subst 19226 18699 18870 19249 19251
subst 18874 12930 18869 19224 19252
* 18725 1
* 13479 19254
* 18875 5921
= 19255 19256
* 13525 59
* 786 10039
= 19258 19259
all 19260
* 8336 59
* 1376 70
= 19262 19263
all 19264
all 19265
spec 578 168 2221
spec 19266 375 19267
spec 19261 11111 19268
spec 19257 18734 19269
subst 18868 18871 18700 19253 19270
refl 18755
law 19272
subst 18867 18755 18700 19271 19273
refl 18749
law 19275
subst 18866 18700 18755 19274 19276
subst 18754 18757 18740 18864 19277
+ 18746 1
= 18747 19279
refl 18745
law 19281
subst 19280 18698 18701 2221 19282
subst 18748 18749 18740 19278 19283
+ 18727 1
* 14460 19285
+ 18746 18842
= 19286 19287
* 18715 8
+ 18716 18848
= 19289 19290
all 19291
spec 74 12931 2221
spec 19292 18735 19293
spec 19288 1 19294
subst 18743 18745 18740 19284 19295
mp 18741 18742 19296
intro 19297
mp 18733 18737 19298
intro 19299
mp 18724 2221 19300
intro 19301
gen 19302
mp 18704 18713 19303
intro 19304
dne 19305
mp 18697 2221 19306
intro 19307
gen 19308
mp 18597 18688 19309
intro 19310
dne 19311
mp 18594 2221 19312
intro 19313
gen 19314
mp 601 2221 19315
intro 19316
dne 19317
intro 19318
intro 19319
intro 19320
intro 19321
gen 19322
gen 19323
gen 19324
gen 19325
mp 624 18584 19326
intro 19327
* 2224 69
= 19329 1
* 112 83
* 112 69
* 127 19332
= 19333 1
* 112 9723
* 146 148
= 1 19336
spec 18945 70 18946
refl 574
law 19339
subst 19337 574 19335 19338 19340
= 19333 3141
= 19332 1
* 17 148
= 1 19344
= 19344 1
= 19344 70
refl 9723
law 19348
subst 19347 70 3104 3119 19349
subst 19346 18528 18392 18548 19350
subst 19345 9723 18392 19351 19349
* 17 64
= 18915 1
* 1 69
= 18924 59
refl 19355
law 19357
subst 19356 69 5939 5991 19358
* 3104 5
spec 3109 5 3111
* 70 5
= 18936 3104
refl 19362
law 19364
subst 19363 70 3104 3119 19365
= 1 18936
spec 3126 5 3133
subst 19367 19362 19353 19368 19365
subst 19354 19362 19360 19366 19369
subst 19354 19360 19355 19361 19370
subst 19354 19355 18392 19359 19371
= 19332 478
refl 83
law 19374
subst 19373 59 64 9769 19375
subst 19343 19353 18392 19372 19376
subst 19343 18392 9723 19352 19377
refl 19331
law 19379
subst 19342 83 9723 19378 19380
subst 19334 19335 574 19341 19381
spec 17447 59 17448
subst 19330 19331 574 19382 19383
gen 19384
gen 19385
gen 19386
gen 19387
mp 579 19328 19388
intro 19389
spec 561 1 2221
mp 469 19391 2221
* 17 18048
s 19393
= 1403 19394
imp 19395 89
all 19396
imp 19397 89
s 59
* 6 19399
= 19400 565
spec 19396 19399 2221
s 64
* 193 19403
* 1 1
* 1 19405
s 19406
= 19404 19407
subst 5048 5 193 2221 5310
* 6 5
s 19410
* 13167 19411
= 19412 1
+ 19405 19406
+ 19405 19414
+ 19405 19415
+ 1 19416
+ 1 19417
+ 1 19418
+ 51 19419
+ 51 19420
* 193 193
* 193 19422
s 19423
* 6 6
* 6 19425
s 19426
= 1 19427
= 19427 1
+ 19420 51
+ 563 564
+ 563 19431
+ 563 19432
+ 5 19433
+ 5 19434
+ 5 19435
+ 51 19436
+ 19437 51
= 19438 1
+ 19419 51
+ 51 19440
+ 19436 51
+ 51 19442
= 19443 456
= 19442 1
+ 51 19418
+ 1 19446
spec 17566 19418 17568
+ 19418 51
+ 1 19449
+ 19435 51
+ 5 19451
= 19452 8
= 19451 1
+ 51 19417
+ 1 19455
spec 17566 19417 17568
+ 19417 51
+ 1 19458
+ 19434 51
+ 5 19460
= 19461 8
= 19460 1
+ 51 19416
+ 1 19464
spec 17566 19416 17568
+ 19416 51
+ 1 19467
+ 19433 51
+ 5 19469
= 19470 8
= 19469 1
+ 51 19415
+ 19405 19473
+ 563 456
+ 563 1
+ 51 19476
= 19475 19477
+ 18048 8
+ 18048 1
+ 5 19480
= 19479 19481
all 19482
spec 34 19405 2221
spec 19483 51 19484
spec 19478 19415 19485
+ 19415 51
+ 19405 19487
+ 19432 51
+ 563 19489
= 19490 19476
= 19489 1
+ 51 19414
+ 19405 19493
spec 19478 19414 19485
+ 19414 51
+ 19405 19496
+ 19431 51
+ 563 19498
= 19499 19476
= 19498 1
+ 51 19406
+ 19405 19502
spec 19478 19406 19485
+ 19406 51
+ 19405 19505
+ 564 51
+ 563 19507
= 19508 19476
+ 564 1
+ 1 564
= 19510 19511
spec 15 19406 2221
spec 19512 51 19513
refl 19506
law 19515
subst 19509 19505 19502 19514 19516
+ 19431 1
+ 563 19510
= 19518 19519
+ 18048 5
+ 19521 1
= 19522 19479
all 19523
spec 23 19405 2221
spec 19524 19406 19525
spec 19520 51 19526
subst 19501 19506 19503 19517 19527
subst 19501 19503 19493 19504 19528
refl 19497
law 19530
subst 19500 19496 19493 19529 19531
+ 19432 1
+ 563 19518
= 19533 19534
spec 19524 19414 19525
spec 19535 51 19536
subst 19492 19497 19494 19532 19537
subst 19492 19494 19473 19495 19538
refl 19488
law 19540
subst 19491 19487 19473 19539 19541
+ 19433 1
+ 563 19533
= 19543 19544
spec 19524 19415 19525
spec 19545 51 19546
subst 19472 19488 19474 19542 19547
subst 19472 19474 19464 19486 19548
refl 19468
law 19550
subst 19471 19467 19464 19549 19551
+ 19434 1
+ 5 19543
= 19553 19554
spec 22 19416 16142
spec 19555 51 19556
subst 19463 19468 19465 19552 19557
subst 19463 19465 19455 19466 19558
refl 19459
law 19560
subst 19462 19458 19455 19559 19561
+ 19435 1
+ 5 19553
= 19563 19564
spec 22 19417 16142
spec 19565 51 19566
subst 19454 19459 19456 19562 19567
subst 19454 19456 19446 19457 19568
refl 19450
law 19570
subst 19453 19449 19446 19569 19571
+ 19436 1
+ 5 19563
= 19573 19574
spec 22 19418 16142
spec 19575 51 19576
subst 19445 19450 19447 19572 19577
subst 19445 19447 19420 19448 19578
refl 19441
law 19580
subst 19444 19440 19420 19579 19581
+ 19437 1
+ 51 19573
= 19583 19584
spec 8090 19419 8091
spec 19585 51 19586
subst 19439 19441 19421 19582 19587
s 19420
= 1 19438
+ 19420 0
s 19591
+ 19437 0
s 19593
= 19594 193
add0 19420
law 19596
refl 19592
law 19598
subst 19595 19591 19420 19597 19599
addS 19420 0
law 19601
subst 19439 19592 19589 19600 19602
refl 19430
law 19604
subst 19590 19430 19589 19603 19605
= 19427 193
= 19426 1
+ 1 19405
+ 1 19609
+ 51 19610
* 456 19611
+ 5 563
+ 5 19613
+ 51 19614
* 8086 19615
= 19616 1
+ 1 19415
+ 19611 19618
+ 5 19432
+ 19615 19620
= 19621 1
+ 19610 19618
+ 51 19623
+ 19614 19620
+ 51 19625
= 19626 456
= 19625 1
+ 19609 19618
+ 1 19629
+ 19613 19620
+ 5 19631
= 19632 8
= 19631 1
+ 19405 19618
+ 1 19635
+ 563 19620
+ 5 19637
= 19638 8
+ 563 8
+ 5 19476
= 19640 19641
spec 19483 1 19484
spec 19642 19415 19643
refl 19636
law 19645
subst 19639 19635 19417 19644 19646
+ 19613 1
= 19648 19641
spec 22 19405 16142
spec 19649 19618 19650
subst 19634 19636 19418 19647 19651
refl 19630
law 19653
subst 19633 19629 19418 19652 19654
+ 19614 1
+ 5 19648
= 19656 19657
spec 22 19609 16142
spec 19658 19618 19659
subst 19628 19630 19419 19655 19660
refl 19624
law 19662
subst 19627 19623 19419 19661 19663
+ 19615 1
+ 51 19656
= 19665 19666
spec 8090 19610 8091
spec 19667 19618 19668
subst 19622 19624 19420 19664 19669
* 51 19611
* 1 19611
+ 19671 19672
* 51 19615
* 5 19615
+ 19674 19675
= 19676 1
+ 19611 19672
+ 19615 19675
= 19679 19665
= 19675 1
* 1 19610
+ 52 19682
* 5 19614
+ 5794 19684
= 19685 1
+ 1 19682
+ 5 19684
= 19688 8
= 19684 1
* 1 19609
+ 19405 19691
* 5 19613
+ 563 19693
= 19694 19476
* 5 8
+ 563 59
= 19696 19697
spec 73 1 16241
spec 19698 19405 19699
refl 19692
law 19701
subst 19695 19691 19414 19700 19702
spec 19698 19609 19699
subst 19690 19692 19415 19703 19704
refl 19687
law 19706
subst 19689 19682 19415 19705 19707
+ 1 19684
= 19685 19709
refl 19683
law 19711
subst 19710 52 1 5797 19712
subst 19686 19687 19618 19708 19713
spec 16255 19610 16256
subst 19681 19683 19618 19714 19715
refl 19678
law 19717
subst 19680 19672 19618 19716 19718
+ 1 19675
= 19676 19720
= 19674 1
* 51 19610
+ 18197 19723
* 51 19614
+ 18197 19725
= 19726 1
+ 51 19723
+ 51 19725
= 19729 456
= 19725 1
* 51 19609
+ 55 19732
* 51 19613
+ 238 19734
= 19735 1
+ 1 19732
+ 5 19734
= 19738 8
= 19734 1
* 51 19405
+ 55 19741
* 51 563
+ 238 19743
= 19744 1
+ 1 19741
+ 5 19743
= 19747 8
spec 56 19405 2221
refl 19746
law 19750
subst 19748 19741 19405 19749 19751
+ 1 19743
= 19744 19753
refl 19742
law 19755
subst 19754 55 1 10205 19756
subst 19745 19746 19609 19752 19757
spec 9658 1 9659
spec 9657 19405 19759
subst 19740 19742 19609 19758 19760
refl 19737
law 19762
subst 19739 19732 19609 19761 19763
+ 1 19734
= 19735 19765
refl 19733
law 19767
subst 19766 55 1 10205 19768
subst 19736 19737 19610 19764 19769
spec 9657 19609 19759
subst 19731 19733 19610 19770 19771
refl 19728
law 19773
subst 19730 19723 19610 19772 19774
+ 1 19725
= 19726 19776
refl 19724
law 19778
subst 19777 18197 51 18212 19779
subst 19727 19728 19611 19775 19780
spec 18219 19610 18220
subst 19722 19724 19611 19781 19782
refl 19673
law 19784
subst 19721 19671 19611 19783 19785
subst 19677 19678 19619 19719 19786
spec 8425 1 8426
spec 8424 19611 19788
subst 19617 19673 19619 19787 19789
subst 19617 19619 19420 19670 19790
* 456 19422
* 8086 19425
= 19793 8422
= 19425 1
* 456 456
* 8086 8086
= 19797 1
+ 456 19609
spec 8089 19609 18654
* 1 456
+ 18217 19801
* 51 8086
* 5 8086
+ 19803 19804
= 19805 1
+ 456 19801
+ 8086 19804
= 19808 8087
= 19804 1
+ 52 19405
+ 5794 563
+ 1 563
= 19812 19813
refl 19811
law 19815
subst 19814 52 1 5797 19816
spec 16255 1 16256
subst 19810 19811 19609 19817 19818
refl 19807
law 19820
subst 19809 19801 19609 19819 19821
+ 1 19804
= 19805 19823
= 19803 1
+ 18197 238
= 19826 1
+ 51 55
+ 51 238
= 19829 456
refl 19828
law 19831
subst 19830 55 1 10205 19832
+ 1 238
= 19826 19834
refl 18218
law 19836
subst 19835 18197 51 18212 19837
subst 19827 19828 456 19833 19838
spec 18219 1 18220
subst 19825 18218 456 19839 19840
refl 19802
law 19842
subst 19824 18217 456 19841 19843
subst 19806 19807 19799 19822 19844
spec 8424 456 19788
subst 19798 19802 19799 19845 19846
subst 19798 19799 19611 19800 19847
* 456 193
* 8086 6
= 19850 8422
refl 19849
law 19852
subst 19851 193 456 18677 19853
* 1 6
= 19425 19855
refl 19422
law 19857
subst 19856 193 456 18677 19858
subst 19795 19849 19796 19854 19859
subst 19795 19796 19611 19848 19860
refl 19792
law 19862
subst 19794 19422 19611 19861 19863
* 1 19425
= 19426 19865
refl 19423
law 19867
subst 19866 193 456 18677 19868
subst 19608 19792 19612 19864 19869
subst 19608 19612 19420 19791 19870
refl 19424
law 19872
subst 19607 19423 19420 19871 19873
subst 19429 19589 19430 19606 19874
subst 19429 19430 19421 19588 19875
subst 19428 19424 19421 19876 19873
+ 51 456
+ 51 19609
* 19878 19879
+ 51 8086
+ 51 19613
* 19881 19882
= 19883 1
+ 1 19618
+ 51 19885
+ 19879 19886
+ 5 19620
+ 51 19888
+ 19882 19889
= 19890 1
+ 19609 19886
+ 51 19892
+ 19613 19889
+ 51 19894
= 19895 456
= 19894 1
+ 19405 19886
+ 1 19898
+ 563 19889
+ 5 19900
= 19901 8
= 19900 1
+ 19405 19885
+ 51 19904
+ 563 19888
+ 51 19906
= 19907 456
= 19906 1
spec 19642 19618 19643
subst 19909 19636 19418 19647 19910
refl 19905
law 19912
subst 19908 19904 19418 19911 19913
spec 19478 19885 19485
subst 19903 19905 19446 19914 19915
refl 19899
law 19917
subst 19902 19898 19446 19916 19918
spec 19649 19886 19650
subst 19897 19899 19447 19919 19920
subst 19897 19447 19420 19448 19921
refl 19893
law 19923
subst 19896 19892 19420 19922 19924
+ 19882 1
+ 51 19648
= 19926 19927
spec 8090 19609 8091
spec 19928 19886 19929
subst 19891 19893 19421 19925 19930
* 51 19879
* 456 19879
+ 19932 19933
* 51 19882
* 8086 19882
+ 19935 19936
= 19937 1
+ 19879 19933
+ 19882 19936
= 19940 19926
= 19936 1
+ 1 19414
+ 19879 19943
+ 5 19431
+ 19882 19945
= 19946 1
+ 19609 19943
+ 51 19948
+ 19613 19945
+ 51 19950
= 19951 456
= 19950 1
+ 19405 19943
+ 1 19954
+ 563 19945
+ 5 19956
= 19957 8
spec 19642 19414 19643
refl 19955
law 19960
subst 19958 19954 19618 19959 19961
spec 19649 19943 19650
subst 19953 19955 19885 19962 19963
refl 19949
law 19965
subst 19952 19948 19885 19964 19966
spec 19928 19943 19929
subst 19947 19949 19886 19967 19968
* 1 19879
+ 19932 19970
* 5 19882
+ 19935 19972
= 19973 1
+ 19879 19970
+ 19882 19972
= 19976 19926
= 19972 1
+ 52 19691
+ 5794 19693
= 19980 1
+ 1 19691
+ 5 19693
= 19983 8
refl 19982
law 19985
subst 19984 19691 19414 19700 19986
+ 1 19693
= 19980 19988
refl 19979
law 19990
subst 19989 52 1 5797 19991
subst 19981 19982 19943 19987 19992
spec 16255 19609 16256
subst 19978 19979 19943 19993 19994
refl 19975
law 19996
subst 19977 19970 19943 19995 19997
+ 1 19972
= 19973 19999
= 19935 1
+ 18197 19732
+ 18197 19734
= 20003 1
+ 51 19732
+ 51 19734
= 20006 456
refl 20005
law 20008
subst 20007 19732 19609 19761 20009
= 20003 19765
refl 20002
law 20012
subst 20011 18197 51 18212 20013
subst 20004 20005 19879 20010 20014
spec 18219 19609 18220
subst 20001 20002 19879 20015 20016
refl 19971
law 20018
subst 20000 19932 19879 20017 20019
subst 19974 19975 19944 19998 20020
spec 8424 19879 19788
subst 19942 19971 19944 20021 20022
subst 19942 19944 19886 19969 20023
refl 19939
law 20025
subst 19941 19933 19886 20024 20026
+ 1 19936
= 19937 20028
refl 19934
law 20030
subst 20029 19932 19879 20017 20031
subst 19938 19939 19887 20027 20032
* 19881 1
+ 55 8422
= 20034 20035
spec 8425 456 8426
spec 20036 19879 20037
subst 19884 19934 19887 20033 20038
subst 19884 19887 19421 19931 20039
* 193 1
s 20041
* 19878 20042
* 19881 19411
= 20044 20034
= 19411 1
+ 19609 51
+ 19613 51
= 20048 1
+ 51 19405
+ 1 20050
spec 17566 19405 17568
+ 19405 51
+ 1 20053
+ 563 51
+ 5 20055
= 20056 8
= 19476 19813
spec 15 19405 2221
spec 20058 51 20059
refl 20054
law 20061
subst 20057 20053 20050 20060 20062
spec 19649 51 19650
subst 20049 20054 20051 20063 20064
subst 20049 20051 19879 20052 20065
s 19609
= 1 20048
+ 19609 0
s 20069
+ 19613 0
s 20071
= 20072 193
add0 19609
law 20074
refl 20070
law 20076
subst 20073 20069 19609 20075 20077
addS 19609 0
law 20079
subst 20049 20070 20067 20078 20080
refl 20047
law 20082
subst 20068 20047 20067 20081 20083
= 19411 193
= 19410 1
* 456 1
* 8086 5
= 20088 1
+ 55 19405
+ 238 563
= 20091 19813
refl 20090
law 20093
subst 20092 55 1 10205 20094
spec 8424 1 19788
subst 20089 20090 19609 20095 20096
= 19410 64
refl 20041
law 20099
subst 20098 193 456 18677 20100
subst 20086 20087 19609 20097 20101
refl 20042
law 20103
subst 20085 20041 19609 20102 20104
subst 20046 20067 20047 20084 20105
subst 20046 20047 19879 20066 20106
refl 20043
law 20108
subst 20045 20042 19879 20107 20109
* 1 19411
= 19412 20111
s 193
= 13167 1
+ 456 51
+ 8086 51
= 20116 1
+ 51 18658
+ 51 18630
= 20119 456
refl 20118
law 20121
subst 20120 18658 456 18660 20122
spec 8089 51 18654
subst 20117 20118 19878 20123 20124
s 456
= 1 20116
+ 456 0
s 20128
+ 8086 0
s 20130
= 20131 193
add0 456
law 20133
refl 20129
law 20135
subst 20132 20128 456 20134 20136
addS 456 0
law 20138
subst 20117 20129 20126 20137 20139
refl 20115
law 20141
subst 20127 20115 20126 20140 20142
= 13167 193
refl 20113
law 20145
subst 20144 193 456 18677 20146
subst 20114 20126 20115 20143 20147
subst 20114 20115 19878 20125 20148
* 20113 20042
refl 20150
law 20151
subst 20112 20113 19878 20149 20152
subst 19413 20043 19880 20110 20153
subst 19413 19880 19421 20040 20154
subst 19413 19421 19424 19877 20155
subst 19408 193 5 19409 20156
mp 19401 19402 20157
intro 20158
mp 19398 2221 20159
intro 20160
gen 20161
mp 196 19392 20162
intro 20163
dne 20164
intro 20165
gen 20166
mp 571 19390 20167
intro 20168
spec 5852 1 5853
mp 469 20170 2221
mp 3332 20171 3377
intro 20172
mp 192 3389 20173
intro 20174
gen 20175
mp 562 20169 20176
intro 20177
imp 549 89
all 20179
= 14846 17
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 834 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
* 193 5
spec 539 20191 2221
spec 20190 17 20192
imp 842 89
all 20194
imp 20195 89
spec 20194 1 2221
imp 14853 842
* 604 1
+ 20199 5
= 20200 375
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 12660 20205
imp 20206 89
imp 20207 12669
all 20208
= 542 337
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 263 20214
imp 20215 89
= 337 265
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 263 20221
imp 20222 89
imp 20216 20223
all 20224
all 20225
spec 553 112 2221
spec 20226 17 20227
spec 20209 5 20228
spec 20198 1 20229
mp 549 20230 2221
mp 272 20197 20231
intro 20232
mp 20196 2221 20233
intro 20234
gen 20235
mp 20180 20193 20236
intro 20237
dne 20238
gen 20239
gen 20240
gen 20241
mp 560 20178 20242
intro 20243
mp 548 2221 14992
intro 20245
dne 20246
mp 263 2221 20247
mp 546 2221 2221
intro 20249
intro 20250
mp 548 2221 20251
intro 20252
dne 20253
spec 687 1 2221
= 1 15005
subst 20256 542 127 2221 15013
subst 11074 542 265 15014 20257
mp 266 20255 20258
intro 20259
mp 689 2221 20260
intro 20261
gen 20262
mp 545 20254 20263
intro 20264
dne 20265
mp 269 20248 20266
intro 20267
intro 20268
gen 20269
gen 20270
gen 20271
gen 20272
mp 554 20244 20273
intro 20274
= 528 168
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 526 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 538 20285
all 20286
= 7 168
imp 20288 89
all 20289
imp 20290 89
+ 1403 5
= 20292 0
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
imp 20291 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
ind 538
+ 58 0
= 20304 0
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 460 20309
imp 20310 89
spec 20300 0 2221
mp 460 2221 18599
* 193 0
+ 20314 0
= 20315 0
spec 20306 0 2221
* 6 0
+ 20318 0
= 20319 1
mul0 193
law 20321
add0 20314
law 20323
subst 20320 20314 0 20322 20324
mp 20316 20317 20325
intro 20326
mp 20308 20313 20327
intro 20328
mp 20311 20312 20329
intro 20330
mp 20302 20303 20331
+ 789 5
= 20333 373
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 5324 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
mp 532 2221 2221
intro 20344
intro 20345
mp 534 2221 20346
intro 20347
dne 20348
+ 7209 5
= 20350 335
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 17808 20355
imp 20356 89
imp 20357 89
all 20358
imp 20359 89
= 6 373
imp 20361 89
= 4258 335
imp 20363 89
all 20364
imp 20365 89
+ 789 168
= 20367 373
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
imp 20366 20372
imp 20373 89
spec 20358 6 2221
imp 18629 89
imp 20376 4328
imp 11702 20377
spec 210 6 2221
spec 20378 373 20379
mp 14194 20380 2221
mp 20362 20381 2221
mp 20366 2221 20382
+ 527 6
= 20384 168
spec 20369 1 2221
+ 786 168
= 20387 1
s 528
s 15035
= 20390 193
refl 20389
law 20392
subst 20391 528 17 2221 20393
addS 527 5
law 20395
subst 20388 20389 168 20394 20396
mp 20385 20386 20397
intro 20398
mp 20371 20383 20399
intro 20400
mp 20374 20375 20401
intro 20402
mp 20360 2221 20403
intro 20404
+ 789 0
= 20406 373
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 7073 20411
imp 20412 89
spec 20358 0 2221
spec 460 112 2221
mp 7073 2221 20415
* 373 193
+ 20417 0
= 20418 168
spec 20408 193 2221
+ 15438 0
= 20421 1
+ 527 373
= 15283 1
+ 64 1
+ 64 168
= 20425 20426
= 1 335
= 1 168
refl 6
law 20430
subst 20429 6 373 2221 20431
refl 373
law 20433
subst 20428 373 6 20432 20434
+ 58 6
refl 20436
law 20437
subst 20427 6 373 20435 20438
subst 20424 20384 168 20397 20439
mulS 373 1
law 20441
add0 20417
law 20443
subst 20422 20417 20423 20442 20444
subst 20422 20423 168 20440 20445
mp 20419 20420 20446
intro 20447
mp 20410 20416 20448
intro 20449
mp 20413 20414 20450
intro 20451
mp 20360 2221 20452
intro 20453
mp 20362 20405 20454
intro 20455
dne 20456
mp 20360 2221 20457
intro 20458
gen 20459
mp 531 20349 20460
intro 20461
dne 20462
intro 20463
mp 534 2221 15174
intro 20465
dne 20466
mp 526 20464 20467
mp 20343 2221 20468
intro 20469
gen 20470
mp 537 2221 20471
intro 20472
dne 20473
intro 20474
gen 20475
mp 20287 20332 20476
gen 20477
mp 540 20275 20478
intro 20479
imp 4333 508
imp 469 20481
all 20482
imp 20483 512
imp 20484 89
imp 20485 89
imp 469 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 520 20491
all 20492
imp 3305 508
imp 469 20494
all 20495
imp 20496 200
imp 20497 89
imp 20498 89
imp 469 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
ind 520
= 59 168
imp 20506 89
all 20507
imp 20508 89
imp 3305 20509
imp 469 20510
all 20511
imp 102 89
imp 20512 20513
imp 20514 89
imp 20515 89
imp 460 20516
imp 20517 89
spec 20502 193 2221
= 456 0
imp 20520 89
all 20521
imp 20522 89
spec 181 0 2221
imp 108 469
imp 465 20525
all 20526
spec 125 51 2221
spec 20527 1 20528
spec 20526 0 20529
mp 469 20530 2221
mp 3305 20531 2221
mp 20523 20524 20532
intro 20533
dne 20534
intro 20535
intro 20536
gen 20537
mp 20512 2221 20538
mp 102 20539 14828
intro 20540
mp 20515 20313 20541
intro 20542
mp 20518 20519 20543
intro 20544
mp 20504 20505 20545
= 8 335
imp 20547 89
all 20548
imp 20549 89
imp 20550 508
imp 469 20551
all 20552
imp 853 89
imp 20553 20554
imp 20555 89
imp 20556 89
imp 469 20557
imp 20558 89
imp 20559 89
all 20560
imp 20561 89
* 5 168
= 456 20563
imp 20564 89
all 20565
imp 20566 89
* 17 373
= 59 20568
imp 20569 89
all 20570
imp 20571 89
imp 4333 20572
imp 469 20573
all 20574
= 113 20563
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 20575 20580
imp 20581 89
imp 20582 89
imp 20567 20583
imp 20584 89
spec 20560 19855 2221
= 456 168
imp 20587 89
all 20588
imp 20589 89
spec 476 1 2221
spec 475 6 20591
mp 469 20592 2221
spec 460 5 2221
mp 20590 20593 20594
mp 20567 2221 20595
imp 20429 89
= 70 112
imp 20598 89
all 20599
imp 20600 89
= 70 148
imp 20602 89
all 20603
imp 20604 89
imp 20601 20605
spec 489 1 2221
spec 488 5 20607
spec 20606 168 20608
imp 587 639
imp 469 20610
spec 20611 1 2221
mp 469 20612 2221
spec 491 17 17930
spec 209 168 15526
mp 4333 20615 2221
mp 20597 20616 2221
mp 526 20614 20617
mp 504 20613 20618
mp 508 20609 20619
mp 20572 2221 20620
intro 20621
= 64 20563
spec 20570 5 2221
= 3104 20568
subst 3374 1 168 2221 3376
* 1 373
= 527 20627
spec 66 168 2221
spec 20628 5 20629
subst 20625 168 1 20626 20630
mp 20623 20624 20631
intro 20632
mp 20572 2221 20633
intro 20634
mp 20597 20622 20635
intro 20636
dne 20637
intro 20638
intro 20639
gen 20640
mp 20575 2221 20641
= 8 20563
imp 20643 89
all 20644
imp 20645 89
spec 13984 1 13985
spec 15681 19855 20647
mp 121 20648 2221
spec 499 1 2221
spec 498 6 20650
mp 20590 20651 20594
mp 20646 20649 20652
mp 20579 20642 20653
intro 20654
mp 20582 20596 20655
intro 20656
mp 20585 20586 20657
intro 20658
intro 20659
mp 121 2221 2221
intro 20661
intro 20662
mp 513 2221 20663
intro 20664
dne 20665
mp 121 20660 20666
intro 20667
mp 511 2221 2221
intro 20669
intro 20670
mp 513 2221 20671
intro 20672
dne 20673
mp 511 20668 20674
intro 20675
mp 514 2221 2221
intro 20677
intro 20678
mp 516 2221 20679
intro 20680
dne 20681
mp 514 20676 20682
intro 20683
mp 516 2221 14155
intro 20685
dne 20686
mp 469 20684 20687
intro 20688
mp 517 20689 2221
mp 20562 2221 20690
intro 20691
gen 20692
mp 519 2221 20693
intro 20694
dne 20695
intro 20696
gen 20697
mp 20493 20546 20698
gen 20699
mp 522 20480 20700
intro 20701
+ 16195 1
= 20703 69
imp 20704 89
all 20705
imp 20706 89
= 25 16195
imp 20708 89
all 20709
imp 20710 89
= 113 16964
imp 20712 89
all 20713
imp 20714 89
+ 16964 1
= 20716 5
imp 20717 89
all 20718
imp 20719 89
imp 20720 121
imp 20715 20721
spec 15682 5794 15683
spec 20722 59 20723
= 5 5794
spec 15533 5794 15534
= 1 16195
refl 5794
law 20728
subst 20727 5794 5 16213 20729
mp 20725 20726 20730
mp 20711 20724 20731
= 20716 148
imp 20733 89
all 20734
imp 20735 89
imp 469 20736
imp 5057 20737
= 147 3127
imp 20739 89
all 20740
imp 20741 89
imp 108 20742
imp 5113 20743
all 20744
= 2051 112
imp 20746 89
all 20747
imp 20748 89
+ 5943 1
= 20750 148
imp 20751 89
all 20752
imp 20753 89
imp 108 20754
imp 20749 20755
all 20756
all 20757
spec 157 5 2221
spec 20758 5 20759
spec 20745 51 20760
spec 20738 1 20761
mp 5502 20762 14188
mp 469 20763 2221
mp 20707 20732 20764
intro 20765
gen 20766
gen 20767
mp 500 20702 20768
intro 20769
+ 18632 1
= 20771 18630
imp 20772 89
all 20773
imp 20774 89
= 8497 18
imp 20776 89
all 20777
imp 20778 89
imp 20779 15679
all 20780
spec 166 5 2221
spec 20781 1 20782
spec 164 51 20783
= 169 18630
imp 20785 89
all 20786
imp 20787 89
= 20771 168
imp 20789 89
all 20790
imp 20791 89
+ 17098 1
= 20793 373
imp 20794 89
all 20795
imp 20796 89
= 20793 5
imp 20798 89
all 20799
imp 20800 89
imp 11702 20801
imp 20797 20802
+ 16350 1
= 20804 17
imp 20805 89
all 20806
imp 20807 89
= 20804 5
imp 20809 89
all 20810
imp 20811 89
imp 108 20812
imp 20808 20813
all 20814
spec 125 18630 2221
spec 20815 6 20816
spec 20803 18658 20817
= 18630 6
imp 18634 20801
spec 110 18630 2221
spec 20820 6 20821
subst 20429 6 8086 18647 20431
subst 18634 8086 6 20823 18631
mp 20819 20822 20824
mp 20792 20818 20825
= 7 18630
imp 20827 89
all 20828
imp 20829 89
= 374 168
imp 20831 89
all 20832
imp 20833 89
imp 186 11702
imp 20834 20835
spec 11707 193 11708
spec 20836 18658 20837
mp 173 20838 2221
= 193 18658
imp 18657 186
spec 110 193 2221
spec 20841 18658 20842
subst 18661 18658 456 18660 18675
subst 18657 456 18658 20844 18677
mp 20840 20843 20845
mp 20830 20839 20846
mp 20788 20826 20847
mp 20775 20784 20848
intro 20849
gen 20850
gen 20851
mp 493 20770 20852
intro 20853
= 3141 572
imp 20855 89
all 20856
imp 20857 89
* 112 64
= 20859 69
spec 20856 64 2221
* 127 5939
= 20862 1
* 3127 17
= 20864 3104
refl 2396
law 20866
subst 20865 478 17 2221 20867
= 1 20864
spec 9491 1 9492
spec 3130 5 20870
subst 20869 2396 20859 20871 20867
subst 20863 2396 69 20868 20872
mp 20860 20861 20873
intro 20874
mp 20858 2221 20875
intro 20876
gen 20877
mp 481 2221 20878
intro 20879
dne 20880
intro 20881
gen 20882
gen 20883
gen 20884
mp 490 20854 20885
intro 20886
+ 18197 1
= 20888 69
imp 20889 89
all 20890
imp 20891 89
= 456 18197
imp 20893 89
all 20894
imp 20895 89
= 20888 5
imp 20897 89
all 20898
imp 20899 89
imp 20900 469
imp 20896 20901
spec 20527 18197 20528
spec 20902 59 20903
= 51 18197
= 51 1
imp 20906 469
spec 110 51 2221
spec 20907 18197 20908
= 1 18197
refl 18197
law 20911
subst 20910 18197 51 18212 20912
mp 20905 20909 20913
mp 20896 20904 20914
= 20888 148
imp 20916 89
all 20917
imp 20918 89
imp 469 20919
imp 716 20920
= 15739 3127
imp 20922 89
all 20923
imp 20924 89
imp 108 20925
imp 583 20926
all 20927
spec 15754 5 15755
spec 20928 51 20929
spec 20921 1 20930
mp 465 20931 2221
mp 469 20932 2221
mp 20892 20915 20933
intro 20934
intro 20935
gen 20936
gen 20937
mp 477 20887 20938
intro 20939
imp 97 460
spec 175 0 2221
spec 20941 1 20942
mp 97 20943 3338
gen 20944
mp 461 20940 20945
intro 20946
= 51 245
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 243 20952
imp 20953 89
= 51 265
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 263 20959
imp 20960 89
= 51 284
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
imp 282 20966
imp 20967 89
imp 20961 20968
imp 440 20969
all 20970
all 20971
imp 20954 89
imp 20972 20973
imp 20974 89
imp 20975 89
imp 20954 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
spec 453 51 2221
s 18197
= 237 20983
imp 20984 89
all 20985
imp 20986 89
* 1 20983
+ 20988 51
= 51 20989
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 20987 20994
imp 20995 89
* 168 51
s 20997
= 7 20998
imp 20999 89
all 21000
imp 21001 89
* 1 20998
+ 21003 5
= 51 21004
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 21002 21009
imp 21010 89
* 276 51
s 21012
= 275 21013
imp 21014 89
all 21015
imp 21016 89
* 1 21013
+ 21018 273
= 51 21019
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 21017 21024
imp 21025 89
imp 21011 21026
imp 440 21027
all 21028
all 21029
imp 20996 89
imp 21030 21031
imp 21032 89
imp 21033 89
imp 20996 21034
imp 21035 89
spec 20979 51 2221
+ 236 0
= 21038 20983
spec 20985 0 2221
= 21038 1
+ 51 51
= 1 20983
= 20983 1
= 1 21042
= 21042 1
+ 51 0
s 21047
= 21048 193
refl 21048
law 21050
subst 21049 21047 51 5332 21051
addS 51 0
law 21053
subst 21046 21048 236 21052 21054
refl 21042
law 21056
subst 21045 21042 236 21055 21057
= 20983 193
refl 20983
law 21060
subst 21059 18197 51 18212 21061
subst 21044 236 21042 21058 21062
subst 21043 20983 21042 21063 21061
+ 21042 0
add0 21042
law 21066
= 21038 18663
refl 21038
law 21069
subst 21068 236 21042 21058 21070
subst 21041 21065 21042 21067 21071
subst 21041 21042 20983 21064 21072
mp 21039 21040 21073
intro 21074
mp 20987 2221 21075
* 0 20983
+ 21077 51
= 51 21078
spec 20991 0 2221
= 1 21078
= 21078 1
+ 0 51
spec 3 51 2221
= 21078 18658
= 21077 1
* 0 21042
spec 49 21042 2221
= 21077 48
refl 21077
law 21090
subst 21089 20983 21042 21063 21091
subst 21086 21087 0 21088 21092
refl 21078
law 21094
subst 21085 21077 0 21093 21095
subst 21082 21083 51 21084 21096
subst 21081 21078 51 21097 21095
mp 21079 21080 21098
intro 21099
mp 20993 21076 21100
intro 21101
mp 20996 2221 21102
mp 21030 2221 14238
mp 20996 21104 21102
intro 21105
mp 21033 21103 21106
intro 21107
mp 21036 21037 21108
intro 21109
mp 20981 20982 21110
intro 21111
mp 455 20947 21112
intro 21113
intro 3341
mp 232 2221 21115
spec 11707 1 11708
spec 17702 5 21117
mp 186 21118 2221
mp 204 21119 2221
mp 5497 14224 21120
intro 21121
dne 21122
intro 21123
mp 430 21116 21124
intro 21125
intro 21126
gen 21127
gen 21128
mp 436 21114 21129
intro 21130
imp 117 89
= 221 220
* 112 193
= 220 21134
imp 21135 4374
imp 1770 21136
= 21134 221
= 112 5
imp 21138 21139
imp 15679 21140
all 21141
spec 226 5 2221
spec 21142 17 21143
spec 21137 1 21144
imp 20554 587
spec 206 17 2221
spec 21146 5 21147
mp 21132 21148 2221
mp 598 21145 21149
* 112 6
= 1 21151
refl 220
law 21153
subst 21152 220 221 2221 21154
mp 21133 21150 21155
subst 5048 5 17 21156 5310
mp 37 2221 21157
intro 21158
= 21134 220
imp 21160 4372
imp 132 21161
* 127 193
= 21163 221
= 127 5
imp 21164 21165
imp 13981 21166
all 21167
spec 226 17 2221
spec 21168 5 21169
spec 21162 1 21170
mp 117 21171 2221
mp 222 21172 2221
mp 37 2221 21173
intro 21174
mp 21132 21159 21175
intro 21176
dne 21177
intro 21178
gen 21179
gen 21180
gen 21181
mp 230 21131 21182
intro 21183
= 19855 0
= 127 128
= 1 5621
refl 5540
law 21188
subst 21187 5540 112 17105 21189
subst 21186 0 1 3377 21190
subst 5930 113 17 2221 21191
intro 21192
= 20425 0
= 9756 0
imp 21195 191
spec 218 64 2221
spec 21196 1 21197
+ 5939 5
= 21199 1
= 1 20563
mulS 1 5
law 21202
refl 19855
law 21204
subst 21201 19855 20425 21203 21205
subst 21200 19855 0 2221 21206
mp 21194 21198 21207
mp 191 21193 21208
intro 21209
+ 21151 19855
+ 21151 0
= 21211 21212
+ 1 20563
= 21214 18663
= 20563 0
imp 21215 21216
+ 1 20568
= 21218 13
= 20568 5
imp 21219 21220
all 21221
spec 46 19855 2221
spec 21222 0 21223
spec 21217 21151 21224
* 127 168
+ 21226 20563
= 21227 1
* 113 6
* 8496 168
= 21230 1
* 17 6
* 112 168
= 21233 1
+ 21226 0
= 1 21235
add0 21151
law 21237
refl 21212
law 21239
subst 21236 21212 21151 21238 21240
= 1 21226
refl 21151
law 21243
subst 21242 21151 21232 2221 21244
subst 21234 21151 21212 21241 21245
* 1 168
= 21230 21247
refl 21229
law 21249
subst 21248 113 17 2221 21250
subst 21231 21232 21212 21246 21251
+ 3106 112
+ 64 21253
+ 1 21254
= 1 21230
* 13991 8086
+ 5 127
* 21258 18614
= 21259 1
+ 1 64
+ 21261 21253
+ 18889 1
+ 5 9756
= 21263 21264
spec 22 64 16142
spec 21265 21253 21266
* 1 8086
* 112 8086
+ 21268 21269
* 5 18614
* 127 18614
+ 21271 21272
= 21273 1
+ 21261 21269
+ 18889 21272
= 21276 21263
= 21272 1
+ 112 3106
spec 16568 3106 16569
+ 16964 148
* 127 51
+ 21282 146
= 21283 1
+ 112 148
+ 127 146
= 21286 128
refl 21285
law 21288
subst 21287 148 3106 17471 21289
= 21283 19199
spec 53 112 2221
refl 21281
law 21293
subst 21291 16964 112 21292 21294
subst 21284 21285 21279 21290 21295
* 127 456
+ 21282 3141
= 21297 21298
spec 18967 51 18968
spec 21299 5 21300
subst 21278 21281 21279 21296 21301
subst 21278 21279 21253 21280 21302
refl 21275
law 21304
subst 21277 21269 21253 21303 21305
+ 1 21272
= 21273 21307
= 21271 1
+ 52 64
+ 5794 5939
+ 1 5939
= 21311 21312
refl 21310
law 21314
subst 21313 52 1 5797 21315
spec 16255 5 16256
subst 21309 21310 21261 21316 21317
refl 21270
law 21319
subst 21308 21268 21261 21318 21320
subst 21274 21275 21262 21306 21321
* 21258 1
+ 59 3141
= 21323 21324
spec 79 112 16266
spec 21325 8086 21326
subst 21260 21270 21262 21322 21327
subst 21260 21262 21255 21267 21328
* 13991 6
* 21258 168
= 21331 21323
refl 21330
law 21333
subst 21332 6 8086 18647 21334
spec 16568 1 16569
subst 21248 113 13991 21336 21250
subst 21231 21330 21257 21335 21337
subst 21231 21257 21255 21329 21338
subst 21256 21229 21255 21339 21250
+ 21253 21261
+ 9039 127
+ 21342 18889
= 21343 1
+ 64 112
+ 1 21345
+ 3106 21346
+ 5939 127
+ 5 21348
+ 9039 21349
= 21350 1
+ 3106 21345
+ 1 21352
+ 9039 21348
+ 5 21354
= 21355 8
+ 9039 9756
+ 5939 18082
= 21357 21358
spec 19091 64 19092
spec 21359 112 21360
refl 21353
law 21362
subst 21356 21352 21254 21361 21363
spec 19091 1 19092
spec 18084 21345 21365
subst 21351 21353 21255 21364 21366
+ 112 21261
+ 3106 21368
+ 127 18889
+ 9039 21370
= 21371 18082
= 21370 1
+ 112 64
+ 1 21374
+ 127 5939
+ 5 21376
= 21377 8
spec 16568 64 16569
refl 21375
law 21380
subst 21378 21374 21345 21379 21381
spec 16589 64 16590
subst 21373 21375 21346 21382 21383
refl 21369
law 21385
subst 21372 21368 21346 21384 21386
+ 21342 1
+ 9039 128
= 21388 21389
+ 8996 5
+ 21391 1
= 21392 19087
all 21393
spec 23 3106 2221
spec 21394 112 21395
spec 21390 21261 21396
subst 21344 21369 21347 21387 21397
subst 21344 21347 21255 21367 21398
+ 21253 19855
+ 21342 20563
= 21401 21388
= 20563 1
= 20563 59
subst 21404 6 8086 18647 21205
subst 21403 21268 21261 21318 21405
refl 21400
law 21407
subst 21402 19855 21261 21406 21408
= 21227 21214
= 21226 1
= 21226 3141
subst 21412 6 8086 18647 21244
subst 21411 21269 21253 21303 21413
refl 21211
law 21415
subst 21410 21151 21253 21414 21416
subst 21228 21400 21341 21409 21417
subst 21228 21341 21255 21399 21418
subst 21228 21255 21229 21340 21419
subst 21228 21229 21212 21252 21420
mp 21213 21225 21421
mp 21185 21210 21422
mp 4372 2221 21423
intro 21424
gen 21425
mp 116 2221 21426
intro 21427
dne 21428
intro 21429
intro 21430
gen 21431
gen 21432
gen 21433
mp 227 21184 21434
intro 21435
+ 5 193
= 21437 0
= 193 0
imp 21438 21439
imp 217 21440
all 21441
= 18663 0
imp 21443 231
ind 217
mp 21444 21445 21115
= 9 0
nz 8
law 21448
s 18
= 21450 1
+ 17 6
= 1 21452
addS 5 1
law 21454
refl 21437
law 21456
subst 21453 21437 9 21455 21457
subst 21451 21437 0 2221 21458
mp 21447 21449 21459
intro 21460
dne 21461
intro 21462
intro 21463
gen 21464
mp 21442 21446 21465
gen 21466
mp 219 21436 21467
intro 21468
spec 13148 1 13149
mp 108 21470 2221
mp 187 21471 2221
mp 186 21118 21472
mp 204 21473 2221
mp 5497 14224 21474
intro 21475
dne 21476
intro 21477
intro 21478
gen 21479
gen 21480
mp 215 21469 21481
intro 21482
spec 1763 1 2221
= 4479 1
= 1 133
refl 135
law 21487
subst 21486 135 17 2221 21488
subst 4400 17 135 21489 4402
= 4479 128
+ 51 13991
+ 112 193
+ 127 6
= 1 21494
= 21494 1
+ 112 456
+ 127 8086
= 21498 1
+ 51 113
+ 51 8496
= 21501 456
refl 21500
law 21503
subst 21502 113 13991 21336 21504
+ 127 456
+ 51 128
= 21506 21507
spec 16580 51 16581
spec 21508 1 21509
subst 21499 21500 21492 21505 21510
= 21494 128
refl 21493
law 21513
subst 21512 193 456 18677 21514
subst 21496 21497 21492 21511 21515
subst 21495 21493 21492 21516 21514
+ 16919 1
+ 16328 5
= 21519 1
+ 16328 1
= 21521 21507
spec 8090 112 8091
spec 21522 1 21523
subst 21520 21500 21492 21505 21524
= 4479 13
refl 374
law 21527
subst 21526 373 16919 17115 21528
subst 21485 21518 21492 21525 21529
subst 21485 21492 21493 21517 21530
subst 21491 193 5 19409 21531
subst 21485 135 17 21490 21532
mp 1728 21484 21533
intro 21534
mp 1765 2221 21535
intro 21536
gen 21537
mp 196 3390 21538
intro 21539
dne 21540
mp 1731 2221 21541
intro 21542
= 112 113
= 1 5540
refl 5532
law 21546
subst 21545 5532 17 19037 21547
subst 21544 0 1 3377 21548
subst 4376 25 5 2221 21549
mp 37 2221 21550
intro 21551
dne 21552
mp 1731 2221 21553
intro 21554
mp 192 21543 21555
intro 21556
dne 21557
mp 1731 2221 21558
intro 21559
gen 21560
mp 107 2221 21561
intro 21562
dne 21563
intro 21564
intro 21565
gen 21566
gen 21567
mp 211 21483 21568
intro 21569
imp 1314 4267
all 21571
imp 206 21572
all 21573
imp 97 89
imp 21575 3305
all 21576
ind 206
mp 97 2221 3338
intro 21579
dne 21580
intro 21581
gen 21582
mp 21577 21578 21583
spec 175 1 2221
spec 174 17 21585
spec 21146 1 2221
= 336 6
imp 21588 89
all 21589
imp 21590 89
imp 853 21591
spec 175 17 2221
spec 21592 1 21593
mp 121 21594 2221
subst 4381 193 5 19409 21595
mp 1731 2221 21596
intro 21597
mp 512 21587 21598
mp 504 21586 21599
subst 20550 193 5 19409 21600
mp 3193 2221 21601
intro 21602
gen 21603
mp 196 3390 21604
intro 21605
dne 21606
mp 4267 2221 21607
intro 21608
spec 97 6 2221
subst 4333 0 1 3377 21610
mp 4267 2221 21611
intro 21612
mp 192 21609 21613
intro 21614
dne 21615
intro 21616
gen 21617
intro 21618
gen 21619
mp 21574 21584 21620
mp 207 21570 21621
intro 21622
imp 21439 89
= 6 193
imp 21625 89
all 21626
imp 21627 89
imp 21624 21628
imp 198 21629
all 21630
imp 231 89
= 0 193
imp 21633 89
all 21634
imp 21635 89
imp 21632 21636
ind 198
mp 231 2221 3341
intro 21639
dne 21640
intro 21641
mp 21637 21638 21642
= 193 193
spec 21626 1 2221
refl 193
law 21646
mp 21644 21645 21647
intro 21648
intro 21649
intro 21650
gen 21651
mp 21631 21643 21652
mp 199 21623 21653
intro 21654
spec 110 1 2221
spec 109 5 21656
subst 5048 5 1 2221 5310
mp 3374 21657 21658
mp 204 21119 21659
mp 5497 14224 21660
intro 21661
intro 21662
gen 21663
gen 21664
mp 190 21655 21665
intro 21666
nz 1
law 21668
= 21437 5530
+ 1 6
= 21671 18663
= 6 0
imp 21672 21673
+ 1 168
= 21675 13
= 168 5
imp 21676 21677
all 21678
spec 46 193 2221
spec 21679 0 21680
spec 21674 5 21681
= 21452 1
= 1 5532
refl 5530
law 21685
subst 21684 5530 5 5789 21686
subst 18613 5 5530 21687 2221
+ 17 8086
= 21689 1
+ 17 456
= 21691 18623
spec 16423 51 16424
spec 21692 1 21693
subst 21690 8088 18610 18621 21694
= 21452 25
subst 21696 193 456 18677 21457
subst 21683 17565 18610 21695 21697
subst 21683 18610 7 18652 21698
subst 21683 7 5530 21688 21699
mp 21670 21682 21700
mp 21439 21669 21701
mp 89 2221 21702
intro 21703
gen 21704
mp 179 2221 21705
intro 21706
dne 21707
intro 21708
gen 21709
mp 182 21667 21710
intro 21711
spec 20832 1 2221
+ 373 5
= 21714 193
= 1 135
refl 25
law 21717
subst 21716 25 5 2221 21718
subst 5048 5 25 21719 5310
= 21714 1
+ 51 42
s 25
s 135
= 1 21724
= 21724 1
+ 42 51
+ 5 112
+ 21728 51
= 21729 1
+ 1 18614
spec 17566 17 17568
+ 1 18632
+ 5 17098
= 21734 8
refl 21733
law 21736
subst 21735 18632 18614 19032 21737
+ 21728 1
= 21739 16421
spec 22 17 16142
spec 21740 51 21741
subst 21730 21733 21731 21738 21742
subst 21730 21731 21722 21732 21743
s 42
= 1 21729
+ 42 0
s 21747
+ 21728 0
s 21749
= 21750 193
add0 42
law 21752
refl 21748
law 21754
subst 21751 21747 42 21753 21755
addS 42 0
law 21757
subst 21730 21748 21745 21756 21758
refl 21727
law 21760
subst 21746 21727 21745 21759 21761
= 21724 193
spec 13992 1 13993
refl 21723
law 21765
subst 21763 25 42 21764 21766
subst 21726 21745 21727 21762 21767
subst 21726 21727 21722 21744 21768
subst 21725 21723 21722 21769 21766
+ 16919 5
= 21771 1
+ 51 135
= 21773 456
refl 18623
law 21775
subst 21774 25 42 21764 21776
= 21518 21500
spec 8090 17 8091
spec 21778 1 21779
subst 21772 18623 21722 21777 21780
= 21714 13
refl 169
law 21783
subst 21782 168 18614 19047 21784
subst 21721 18622 21722 21781 21785
subst 21721 21722 21723 21770 21786
subst 21715 25 5 21720 21787
mp 170 21713 21788
intro 21789
mp 20834 2221 21790
intro 21791
gen 21792
mp 107 2221 21793
intro 21794
dne 21795
intro 21796
gen 21797
gen 21798
mp 176 21712 21799
intro 21800
spec 130 1 2221
+ 113 5
= 21803 18
= 8497 113
= 8496 112
imp 21805 21806
= 13687 8
= 13686 5
imp 21808 21809
all 21810
spec 40 113 2221
spec 21811 17 21812
spec 21807 5 21813
+ 8496 17
= 21815 1
+ 1 21728
+ 133 5
= 1 21818
= 21818 1
+ 17 127
+ 21821 5
= 21822 1
+ 5 13991
spec 32 112 16439
+ 17 8496
= 21826 25
refl 16421
law 21828
subst 21827 113 13991 21336 21829
+ 21821 1
+ 17 128
= 21831 21832
spec 16101 112 16102
spec 21833 1 21834
subst 21823 16421 21824 21830 21835
subst 21823 21824 21817 21825 21836
= 21818 13
spec 16568 5 16569
refl 159
law 21840
subst 21838 135 21728 21839 21841
subst 21820 21739 21817 21837 21842
subst 21819 159 21817 21843 21841
+ 13991 5
+ 21258 17
= 21846 1
+ 1 135
+ 5 133
= 21849 8
refl 21848
law 21851
subst 21850 135 21728 21839 21852
+ 21258 1
= 21854 16588
spec 22 112 16142
spec 21855 5 21856
subst 21847 21848 21817 21853 21857
= 21815 42
refl 21803
law 21860
subst 21859 113 13991 21336 21861
subst 21816 21845 21817 21858 21862
subst 21816 21817 159 21844 21863
subst 21816 159 18 2221 21864
mp 21804 21814 21865
mp 114 21802 21866
intro 21867
mp 132 2221 21868
intro 21869
gen 21870
mp 162 2221 21871
intro 21872
dne 21873
intro 21874
gen 21875
gen 21876
gen 21877
mp 167 21801 21878
intro 21879
+ 9495 1
= 21881 146
imp 21882 89
all 21883
imp 21884 89
+ 9497 1
= 21886 9495
imp 21887 89
all 21888
imp 21889 89
+ 3106 3141
+ 9495 21891
= 21892 146
spec 21888 21891 2221
+ 9039 64
+ 9497 21895
= 21896 3099
= 1 15999
refl 698
law 21899
subst 21898 698 127 2221 21900
subst 11025 127 698 21901 11164
* 15999 5
+ 9039 21903
+ 9497 21904
* 15999 1
= 21905 21906
= 1 8496
refl 113
law 21909
subst 21908 113 17 2221 21910
subst 4400 17 113 21911 4402
= 21905 1
+ 3106 8996
+ 9534 21914
+ 64 21915
* 698 113
* 15999 8496
= 1 21918
= 21918 1
+ 5 234
* 21921 13991
+ 17 375
* 21923 21258
= 21924 1
+ 64 3106
+ 9534 8996
+ 21926 21927
+ 5939 9039
+ 6898 9012
+ 21929 21930
= 21931 1
+ 3106 21927
+ 64 21933
+ 9039 21930
+ 5939 21935
= 21936 9756
+ 9039 16073
+ 6898 18082
= 21938 21939
spec 19091 9534 19092
spec 21940 8996 21941
refl 21934
law 21943
subst 21937 21933 21915 21942 21944
+ 21929 1
= 21946 21358
spec 10667 3106 10668
spec 21947 21927 21948
subst 21932 21934 21916 21945 21949
* 5 13991
* 234 13991
+ 21951 21952
* 17 21258
* 375 21258
+ 21954 21955
= 21956 1
+ 21926 21952
+ 21929 21955
= 21959 21946
= 21955 1
+ 9541 9495
+ 6906 9497
= 21963 1
+ 9534 9495
+ 6898 9497
= 21966 16073
refl 21965
law 21968
subst 21967 9495 8996 9500 21969
+ 1 9497
= 21963 21971
refl 21962
law 21973
subst 21972 9541 9534 9546 21974
subst 21964 21965 21927 21970 21975
* 375 8
+ 6906 5922
= 21977 21978
spec 9620 1 9621
spec 21979 112 21980
subst 21961 21962 21927 21976 21981
refl 21958
law 21983
subst 21960 21952 21927 21982 21984
+ 1 21955
= 21956 21986
= 21954 1
+ 59 3106
+ 69 9039
= 21990 18911
refl 21989
law 21992
subst 21991 59 64 9769 21993
spec 72 112 10189
subst 21988 21989 21926 21994 21995
refl 21953
law 21997
subst 21987 21951 21926 21996 21998
subst 21957 21958 21928 21985 21999
* 21923 1
+ 70 5922
= 22001 22002
spec 9803 234 9804
spec 22003 13991 22004
subst 21925 21953 21928 22000 22005
subst 21925 21928 21916 21950 22006
* 21921 113
* 21923 8496
= 22009 22001
refl 22008
law 22011
subst 22010 113 13991 21336 22012
* 1 8496
= 21918 22014
spec 3084 5 3085
refl 21917
law 22017
subst 22015 698 21921 22016 22018
subst 21920 22008 21922 22013 22019
subst 21920 21922 21916 22007 22020
subst 21919 21917 21916 22021 22018
+ 9534 3106
+ 64 22023
+ 8996 22024
+ 6898 9039
+ 5939 22026
+ 9012 22027
= 22028 1
+ 8996 22023
+ 64 22030
+ 9012 22026
+ 5939 22032
= 22033 9756
= 22032 1
+ 8996 3106
+ 9534 22036
+ 9012 9039
+ 6898 22038
= 22039 16073
+ 9012 1
+ 1 9012
= 22041 22042
spec 15 8996 2221
spec 22043 3106 22044
refl 22037
law 22046
subst 22040 22036 21914 22045 22047
+ 9012 16073
+ 6898 22041
= 22049 22050
+ 9033 8
+ 9033 1
+ 5 22053
= 22052 22054
all 22055
spec 34 8996 2221
spec 22056 9534 22057
spec 22051 3106 22058
subst 22035 22037 21915 22048 22059
refl 22031
law 22061
subst 22034 22030 21915 22060 22062
+ 9012 9756
+ 5939 22041
= 22064 22065
spec 22056 64 22057
spec 22066 22023 22067
subst 22029 22031 21916 22063 22068
* 698 1
+ 3106 22070
+ 8996 22071
+ 9012 21904
= 22073 22041
= 21904 1
+ 64 9534
+ 3106 22076
+ 5939 6898
+ 9039 22078
= 22079 1
+ 3106 9534
+ 64 22081
+ 9039 6898
+ 5939 22083
= 22084 9756
spec 18912 9534 18913
refl 22082
law 22087
subst 22085 22081 22023 22086 22088
spec 21359 9534 21360
subst 22080 22082 22024 22089 22090
= 21904 18082
= 21903 1
* 21921 1
* 21923 5
= 22095 1
+ 59 9541
+ 69 6906
= 22098 1
+ 64 9541
+ 5939 6906
= 22101 9756
refl 22100
law 22103
subst 22102 9541 9534 9546 22104
= 22098 10203
refl 22097
law 22107
subst 22106 59 64 9769 22108
subst 22099 22100 22076 22105 22109
spec 22003 1 22004
subst 22096 22097 22076 22110 22111
= 21903 64
refl 22070
law 22114
subst 22113 698 21921 22016 22115
subst 22093 22094 22076 22112 22116
refl 22071
law 22118
subst 22092 22070 22076 22117 22119
subst 22075 22077 22024 22091 22120
refl 22072
law 22122
subst 22074 22071 22024 22121 22123
+ 1 21904
= 21905 22125
+ 9495 22071
refl 22127
law 22128
subst 22126 9495 8996 9500 22129
subst 21913 22072 22025 22124 22130
subst 21913 22025 21916 22069 22131
subst 21913 21916 21917 22022 22132
subst 21907 113 17 21912 22133
subst 21897 698 127 21902 22134
mp 21893 21894 22135
intro 22136
mp 21890 2221 22137
intro 22138
gen 22139
mp 116 2221 22140
intro 22141
dne 22142
mp 21885 2221 22143
intro 22144
gen 22145
mp 131 2221 22146
intro 22147
dne 22148
intro 22149
intro 22150
gen 22151
gen 22152
gen 22153
gen 22154
mp 158 21880 22155
intro 22156
+ 1033 1
= 22158 133
imp 22159 89
all 22160
imp 22161 89
+ 3870 1
= 22163 1033
imp 22164 89
all 22165
imp 22166 89
+ 1033 8
= 22168 133
spec 22165 8 2221
+ 3870 18
= 22171 13991
+ 15999 1
= 22171 22173
= 22171 1
+ 112 234
+ 5 22176
+ 1 22177
+ 698 113
+ 15999 8496
= 1 22180
= 22180 1
+ 21921 13991
+ 21923 21258
= 22184 1
+ 1 22176
+ 5 22186
spec 32 22176 16439
+ 234 13991
+ 5 22189
+ 375 21258
+ 17 22191
= 22192 25
= 22191 1
+ 1 1033
+ 5 3870
= 22196 8
spec 3084 112 3085
refl 22195
law 22199
subst 22197 1033 22176 22198 22200
+ 375 8
+ 5 1104
= 22202 22203
spec 8052 1 8053
spec 22204 112 22205
subst 22194 22195 22186 22201 22206
refl 22190
law 22208
subst 22193 22189 22186 22207 22209
+ 21923 1
+ 17 1104
= 22211 22212
spec 16101 234 16102
spec 22213 13991 22214
subst 22185 22190 22187 22210 22215
subst 22185 22187 22178 22188 22216
+ 21921 113
+ 21923 8496
= 22219 22211
refl 22218
law 22221
subst 22220 113 13991 21336 22222
+ 1 8496
= 22180 22224
refl 22179
law 22226
subst 22225 698 21921 22016 22227
subst 22182 22218 22183 22223 22228
subst 22182 22183 22178 22217 22229
subst 22181 22179 22178 22230 22227
+ 22176 13
+ 127 375
+ 22233 16151
= 22234 1
+ 1 21921
+ 112 22236
+ 5 21923
+ 127 22238
= 22239 1
+ 112 21921
+ 1 22241
+ 127 21923
+ 5 22243
= 22244 8
+ 127 25
= 22246 21832
spec 16580 5 16581
spec 22247 234 22248
refl 22242
law 22250
subst 22245 22241 22177 22249 22251
spec 16589 21921 16590
subst 22240 22242 22178 22252 22253
+ 234 13
+ 112 22255
+ 375 16151
+ 127 22257
= 22258 128
= 22257 1
+ 1 698
+ 5 15999
= 22262 8
refl 22261
law 22264
subst 22263 698 21921 22016 22265
spec 22204 5 22205
subst 22260 22261 22236 22266 22267
refl 22256
law 22269
subst 22259 22255 22236 22268 22270
+ 22233 1
+ 127 1104
= 22272 22273
+ 698 1
= 22275 16577
all 22276
spec 23 112 2221
spec 22277 234 22278
spec 22274 13 22279
subst 22235 22256 22237 22271 22280
subst 22235 22237 22178 22254 22281
+ 22176 8
+ 22233 18
= 22284 22272
refl 22283
law 22286
subst 22285 8 13 16381 22287
+ 1 18
= 22171 22289
refl 22168
law 22291
subst 22290 1033 22176 22198 22292
subst 22175 22283 22232 22288 22293
subst 22175 22232 22178 22282 22294
subst 22175 22178 22179 22231 22295
subst 22174 113 17 21912 22296
subst 22172 698 127 21902 22297
mp 22169 22170 22298
intro 22299
mp 22167 2221 22300
intro 22301
gen 22302
mp 116 2221 22303
intro 22304
dne 22305
mp 22162 2221 22306
intro 22307
gen 22308
mp 131 2221 22309
intro 22310
dne 22311
intro 22312
intro 22313
gen 22314
gen 22315
gen 22316
gen 22317
mp 145 22157 22318
intro 22319
= 8498 17
spec 20747 8 2221
+ 234 18
= 22323 1
= 22323 13
= 1 13686
subst 22326 8496 112 2221 13815
subst 3760 112 8496 22327 3762
+ 1 21258
+ 13686 5
= 1 22330
= 22330 1
+ 13988 5
= 22333 1
+ 5 11140
spec 32 127 16439
+ 17 698
= 22337 25
spec 10647 1 10648
refl 16588
law 22340
subst 22338 128 11140 22339 22341
+ 13988 1
+ 17 2051
= 22343 22344
spec 16101 127 16102
spec 22345 1 22346
subst 22334 16588 22335 22342 22347
subst 22334 22335 22329 22336 22348
= 22330 13
spec 10647 5 10648
refl 8497
law 22352
subst 22350 8496 21258 22351 22353
subst 22332 21854 22329 22349 22354
subst 22331 8497 22329 22355 22353
+ 127 13
+ 234 16151
= 22358 1
+ 5 13686
= 22360 8
refl 22224
law 22362
subst 22361 8496 21258 22351 22363
all 22204
spec 34 127 2221
spec 22365 1 22366
spec 16579 5 22367
subst 22359 22224 22329 22364 22368
= 22323 2051
refl 8498
law 22371
subst 22370 8 13 16381 22372
subst 22324 22357 22329 22369 22373
subst 22324 22329 8497 22356 22374
subst 22325 8496 112 22328 22375
subst 22324 113 17 21912 22376
mp 22321 22322 22377
intro 22378
mp 20749 2221 22379
intro 22380
gen 22381
mp 116 2221 22382
intro 22383
dne 22384
mp 15679 2221 22385
intro 22386
gen 22387
mp 116 2221 22388
intro 22389
dne 22390
intro 22391
intro 22392
gen 22393
gen 22394
gen 22395
mp 126 22320 22396
intro 22397
= 5530 1
spec 106 0 2221
= 5532 1
subst 22401 5 1 2221 5789
mp 22399 22400 22402
intro 22403
intro 22404
gen 22405
gen 22406
mp 111 22398 22407
intro 22408
= 18658 193
spec 100 51 2221
= 1 6
subst 22412 193 456 18677 21647
subst 18662 456 193 22413 18660
mp 22410 22411 22414
intro 22415
gen 22416
mp 103 22409 22417
intro 22418
spec 95 1 2221
spec 3 1 2221
mp 3 22420 22421
intro 22422
gen 22423
mp 98 22419 22424
intro 22425
= 18663 1
spec 90 0 2221
mp 22427 22428 18667
intro 22429
gen 22430
mp 93 22426 22431
intro 22432
* 69 193
* 17 221
= 22434 22435
imp 84 22436
all 22437
* 1 0
* 5 22439
= 404 22440
ind 84
* 69 0
= 22443 1
* 5 0
* 17 0
= 22446 70
= 1 22445
mul0 1
law 22449
refl 22439
law 22451
subst 22448 22439 0 22450 22452
refl 22445
law 22454
subst 22447 0 22439 22453 22455
= 1 22446
mul0 5
law 22458
subst 22457 22445 0 22459 22455
subst 3332 22445 22440 22456 22460
mul0 59
law 22462
subst 22444 0 22440 22461 22463
mp 22441 22442 22464
* 572 6
= 22466 1
+ 82 69
* 572 5
+ 22469 572
= 22470 1
+ 83 69
+ 19332 572
= 22473 1
+ 59 5
* 17 22475
+ 69 17
* 112 22477
= 22478 478
= 1 21232
mulS 5 1
law 22481
refl 221
law 22483
subst 22480 221 22475 22482 22484
refl 22476
law 22486
subst 22479 22475 221 22485 22487
= 1 22478
+ 69 1
* 112 22490
+ 19332 478
= 22491 22492
spec 16977 59 16978
spec 22493 5 22494
subst 22489 22476 22472 22495 22487
subst 22474 22476 22435 22488 22496
= 22470 18421
refl 22468
law 22499
subst 22498 82 83 2221 22500
subst 22471 22472 22435 22497 22501
mulS 69 1
law 22503
subst 22467 22468 22435 22502 22504
intro 22505
gen 22506
mp 22438 22465 22507
gen 22508
gen 22509
mp 87 22433 22510
intro 22511
* 7145 5
= 22513 1
* 1 18
* 5 7145
= 22516 1
+ 3104 64
+ 3106 5939
= 22519 1
+ 70 64
+ 148 5939
+ 148 1
= 22522 22523
spec 66 1 2221
spec 65 5 22525
refl 22521
law 22527
subst 22524 64 59 22526 22528
= 22519 21312
spec 65 17 22525
refl 22518
law 22532
subst 22530 3104 70 22531 22533
subst 22520 22521 77 22529 22534
* 5 113
+ 3106 59
= 22536 22537
spec 73 17 16241
spec 22538 5 22539
subst 22517 22518 77 22535 22540
* 7145 1
* 1 7145
= 22542 22543
spec 66 18 2221
spec 22544 1 22545
subst 22514 22515 77 22541 22546
gen 22547
gen 22548
gen 22549
mp 81 22512 22550
intro 22551
* 17 21437
+ 69 220
= 22553 22554
imp 72 22555
all 22556
* 5 18663
+ 59 22445
= 22558 22559
ind 72
* 17 5530
= 22562 1
= 69 1
+ 59 0
+ 69 0
= 22566 22490
refl 22565
law 22568
subst 22567 0 22445 22460 22569
= 1 22566
add0 59
law 22572
subst 22571 22565 59 22573 22569
subst 22564 22565 22559 22570 22574
= 22562 70
refl 22558
law 22577
subst 22576 18663 1 18667 22578
subst 22563 59 22559 22575 22579
mp 22560 22561 22580
* 112 21452
= 22582 1
* 17 9
* 112 21450
= 22585 1
+ 68 17
* 112 18
+ 22588 112
= 22589 1
+ 71 17
+ 572 148
+ 22592 112
= 22593 1
+ 70 17
+ 69 22595
+ 148 112
+ 572 22597
+ 572 1
= 22598 22599
mulS 17 1
law 22601
subst 21152 220 22595 22602 21154
refl 22596
law 22604
subst 22600 22595 220 22603 22605
+ 22592 1
+ 572 22523
= 22607 22608
+ 2224 5
+ 22610 1
+ 2224 8
= 22611 22612
all 22613
spec 23 69 2221
spec 22614 70 22615
spec 22609 17 22616
subst 22594 22596 22554 22606 22617
= 22589 13991
refl 22587
law 22620
subst 22619 68 71 2221 22621
subst 22590 22591 22554 22618 22622
mulS 17 8
law 22624
subst 22586 22587 22554 22623 22625
= 22582 478
refl 22553
law 22628
subst 22627 21437 9 21455 22629
subst 22583 22584 22554 22626 22630
intro 22631
gen 22632
mp 22557 22581 22633
gen 22634
gen 22635
mp 75 22552 22636
intro 22637
= 221 20191
imp 65 22639
all 22640
= 22439 48
ind 65
= 22445 1
* 0 5
= 1 22645
spec 49 1 2221
refl 48
law 22648
subst 22646 48 0 22647 22649
subst 22644 0 48 22650 22450
mp 22642 22643 22651
= 21232 1
= 22477 1
+ 64 5
= 1 13164
spec 62 1 2221
spec 61 5 22657
refl 20191
law 22659
subst 22656 20191 22655 22658 22660
= 22477 42
refl 22475
law 22663
subst 22662 59 64 2221 22664
subst 22654 22655 20191 22661 22665
subst 22653 22475 20191 22666 22482
intro 22667
gen 22668
mp 22641 22652 22669
gen 22670
mp 67 22638 22671
intro 22672
* 6 193
+ 221 193
= 22674 22675
imp 61 22676
all 22677
+ 22439 0
= 20314 22679
ind 61
= 20318 1
+ 22445 0
= 1 22683
add0 22439
law 22685
refl 22679
law 22687
subst 22684 22679 22439 22686 22688
subst 3332 22439 22679 22689 22453
subst 22682 0 22679 22690 20322
mp 22680 22681 22691
* 168 6
= 22693 1
+ 273 168
= 22695 1
+ 60 6
+ 69 5
+ 22698 168
= 22699 1
+ 60 5
s 22701
+ 22698 17
s 22703
= 22704 1
+ 22475 1
s 22706
+ 22477 5
s 22708
= 22709 1
+ 22475 193
+ 22477 6
= 22712 21671
refl 22711
law 22714
subst 22713 22475 221 22485 22715
= 1 22712
addS 22475 1
law 22718
subst 22717 22711 22707 22719 22715
subst 22710 22711 22675 22716 22720
= 22704 193
+ 22698 1
+ 22490 5
= 22723 22724
+ 668 1
+ 22599 5
= 22726 22727
all 22728
spec 29 59 2221
spec 22729 1 22730
spec 22725 5 22731
refl 22702
law 22733
subst 22722 22701 22706 22732 22734
subst 22705 22707 22675 22721 22735
addS 60 5
law 22737
subst 22700 22702 22675 22736 22738
= 22695 21675
subst 22740 58 60 2221 20438
subst 22696 22697 22675 22739 22741
mulS 6 1
law 22743
subst 22694 20436 22675 22742 22744
intro 22745
gen 22746
mp 22678 22692 22747
gen 22748
mp 63 22673 22749
intro 22750
* 51 193
= 22752 193
imp 56 22753
all 22754
* 51 0
= 22756 0
ind 56
mul0 51
law 22759
mp 22757 22758 22760
* 51 6
= 22762 1
+ 55 51
+ 238 51
= 22765 1
+ 55 0
s 22767
+ 238 0
s 22769
= 22770 1
s 55
= 239 193
refl 22772
law 22774
subst 22773 55 1 2221 22775
= 22770 193
add0 55
law 22778
refl 22768
law 22780
subst 22777 22767 55 22779 22781
subst 22771 22772 193 22776 22782
addS 55 0
law 22784
subst 22766 22768 193 22783 22785
mulS 51 1
law 22787
subst 22763 22764 193 22786 22788
intro 22789
gen 22790
mp 22755 22761 22791
mp 57 22751 22792
intro 22793
= 5794 1
+ 22439 1
+ 22445 5
= 22797 1
= 22797 13
refl 22796
law 22800
subst 22799 22439 0 22450 22801
subst 22798 2 1 22421 22802
mulS 1 0
law 22804
subst 22795 22796 1 22803 22805
gen 22806
mp 54 22794 22807
intro 22808
* 0 193
= 22810 0
imp 49 22811
all 22812
* 0 0
= 22814 0
ind 49
mul0 0
law 22817
mp 22815 22816 22818
* 0 6
= 22820 1
+ 48 0
+ 22645 0
= 22823 1
add0 48
law 22825
subst 22824 48 0 2221 22826
mulS 0 1
law 22828
subst 22821 22822 0 22827 22829
intro 22830
gen 22831
mp 22813 22819 22832
mp 50 22809 22833
intro 22834
= 113 25
imp 22836 4372
= 128 8
imp 22838 21165
all 22839
spec 40 17 2221
spec 22840 5 22841
spec 22837 1 22842
= 135 1
= 21728 1
spec 14 5 18659
subst 22845 13 8 22846 2221
subst 22844 42 8 22847 21764
mp 36 22843 22848
intro 22849
gen 22850
gen 22851
gen 22852
mp 47 22835 22853
intro 22854
+ 17 193
= 22856 21437
imp 22857 37
imp 38 22858
all 22859
= 5530 18663
imp 22861 104
ind 38
subst 22401 18663 1 18667 2221
subst 5158 5530 1 22864 21687
intro 22865
mp 22862 22863 22866
= 21723 9
inj 25 8
law 22869
+ 112 6
= 22871 1
subst 22872 21437 9 21455 2221
= 1 22871
addS 17 1
law 22875
refl 22856
law 22877
subst 22874 22856 21723 22876 22878
subst 21726 22856 9 22873 22879
mp 22868 22870 22880
mp 36 2221 22881
intro 22882
intro 22883
gen 22884
mp 22860 22867 22885
gen 22886
gen 22887
mp 41 22855 22888
intro 22889
+ 112 18
= 22891 1
+ 7145 5
= 22893 1
+ 16151 1
+ 17 112
+ 22896 1
= 22897 16838
spec 16101 17 16102
spec 22898 1 22899
= 22893 13
spec 13992 5 13993
refl 19
law 22903
subst 22901 18 16151 22902 22904
subst 22894 22895 31 22900 22905
= 1 22893
+ 7145 1
= 22908 16837
spec 8500 5 8501
spec 22909 1 22910
subst 22907 19 20 22911 22904
subst 22892 19 31 22906 22912
gen 22913
gen 22914
gen 22915
mp 35 22890 22916
intro 22917
+ 17 13
+ 135 17
= 1 22920
spec 8500 1 8501
spec 16100 5 22922
refl 26
law 22924
subst 22921 26 22919 22923 22925
= 22891 113
refl 20
law 22928
subst 22927 8 13 16381 22929
subst 22892 22919 26 22926 22930
subst 22894 20 26 22931 22911
gen 22932
gen 22933
gen 22934
mp 30 22918 22935
intro 22936
+ 18 193
+ 17 21437
= 22938 22939
imp 21 22940
all 22941
+ 8 0
+ 5 18663
= 22943 22944
ind 21
+ 18 0
= 22947 1
= 18 25
= 1 5530
refl 18663
law 22951
subst 22950 18663 1 18667 22952
subst 22949 1 18663 22953 5336
add0 8
law 22955
subst 22948 8 22944 22954 22956
mp 22945 22946 22957
+ 7145 6
= 22959 1
s 19
s 22893
= 22962 1
s 20
s 22891
= 22965 1
+ 17 9
+ 112 21450
= 22968 113
refl 22967
law 22970
subst 22969 9 21437 21458 22971
= 1 22968
addS 17 8
law 22974
subst 22973 22967 22964 22975 22971
subst 22966 22967 22939 22972 22976
= 22962 193
refl 22961
law 22979
subst 22978 19 20 2221 22980
subst 22963 22964 22939 22977 22981
addS 18 1
law 22983
subst 22960 22961 22939 22982 22984
intro 22985
gen 22986
mp 22942 22958 22987
gen 22988
gen 22989
mp 24 22937 22990
intro 22991
= 21437 18605
imp 14 22993
all 22994
= 18663 2
ind 14
= 1 12135
refl 2
law 22999
subst 22998 2 1 22421 23000
subst 22399 1 2 23001 18667
mp 22996 22997 23002
s 13
= 1 18608
spec 11 1 2221
spec 10 5 23006
subst 23005 18605 23004 23007 18679
= 21450 193
refl 9
law 23010
subst 23009 8 13 2221 23011
subst 21451 23004 18605 23008 23012
subst 21683 9 18605 23013 21455
intro 23014
gen 23015
mp 22995 23003 23016
gen 23017
mp 16 22992 23018
intro 23019
+ 6 193
s 21437
= 23021 23022
imp 10 23023
all 23024
+ 193 0
= 23026 18664
ind 10
+ 6 0
= 23029 1
subst 21625 1 18663 22953 21647
add0 193
law 23032
subst 23030 193 18664 23031 23033
mp 23027 23028 23034
+ 168 6
= 23036 1
s 7
s 18611
= 23039 1
s 9
s 21450
= 23042 193
refl 23041
law 23044
subst 23043 9 21437 21458 23045
= 23039 193
refl 23038
law 23048
subst 23047 7 9 2221 23049
subst 23040 23041 23022 23046 23050
addS 6 1
law 23052
subst 23037 23038 23022 23051 23053
intro 23054
gen 23055
mp 23025 23035 23056
gen 23057
mp 12 23020 23058
intro 23059
+ 0 193
= 23061 193
imp 3 23062
all 23063
+ 0 0
= 23065 0
ind 3
mp 23066 23067 5432
+ 0 6
= 23069 1
s 2
s 12135
= 23072 193
refl 23071
law 23074
subst 23073 2 1 2221 23075
addS 0 1
law 23077
subst 23070 23071 193 23076 23078
intro 23079
gen 23080
mp 23064 23068 23081
mp 4 23060 23082"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 + n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((n2 * n3) * n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 + n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((n2 * n3) * n5) = n4)))))))))) :=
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
