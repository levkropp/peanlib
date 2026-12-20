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
+ 25 1
* 5 109
s 110
+ 111 3
= 112 54
imp 113 9
all 114
imp 115 9
+ 59 110
= 39 117
imp 118 9
all 119
imp 120 9
imp 121 9
imp 116 122
imp 123 9
imp 48 124
imp 108 125
all 126
all 127
s 39
+ 129 3
v n6
s 131
* 132 5
s 133
= 130 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 39
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 128 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
+ 25 104
= 24 160
imp 161 9
all 162
imp 163 9
imp 164 68
all 165
all 166
s 32
+ 168 3
+ 75 131
s 170
* 171 5
s 172
= 169 173
imp 174 9
all 175
imp 176 9
* 3 173
+ 178 32
= 13 179
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 186 9
imp 167 187
imp 188 9
imp 189 9
imp 22 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 195 9
all 196
imp 197 9
* 32 13
+ 199 3
= 200 5
imp 201 9
all 202
imp 203 9
imp 198 204
imp 159 205
imp 103 206
all 207
all 208
all 209
all 210
all 211"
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
+ 213 1
= 717 464
imp 718 89
all 719
imp 720 89
= 147 5
imp 722 89
all 723
imp 724 89
imp 721 725
imp 716 726
imp 678 727
all 728
all 729
all 730
imp 534 731
all 732
all 733
all 734
+ 213 51
+ 736 1
= 737 214
imp 738 89
all 739
imp 740 89
+ 648 605
= 160 742
imp 743 89
all 744
imp 745 89
imp 746 418
all 747
all 748
+ 500 350
s 750
* 751 5
s 752
= 374 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 112
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
imp 766 89
imp 749 767
imp 768 89
imp 769 89
imp 345 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
= 160 605
imp 779 89
all 780
imp 781 89
+ 648 51
* 5 783
s 784
+ 785 1
= 786 356
imp 787 89
all 788
imp 789 89
+ 361 784
= 127 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 790 796
imp 797 89
imp 280 798
imp 782 799
all 800
all 801
* 464 5
s 803
= 212 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 127
= 17 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 817 89
imp 802 818
imp 819 89
imp 820 89
imp 345 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 826 89
all 827
imp 828 89
= 160 648
imp 830 89
all 831
imp 832 89
+ 679 51
* 5 834
s 835
+ 836 1
= 837 356
imp 838 89
all 839
imp 840 89
+ 361 835
= 127 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 280 849
imp 833 850
all 851
all 852
+ 214 1
s 500
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 213
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 853 871
imp 872 89
imp 873 89
imp 345 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
+ 679 648
= 160 883
imp 884 89
all 885
imp 886 89
imp 887 418
all 888
all 889
+ 605 500
s 891
* 892 5
s 893
= 374 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 112
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 907 89
imp 890 908
imp 909 89
imp 910 89
imp 345 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
+ 350 51
+ 920 1
= 921 464
imp 922 89
all 923
imp 924 89
* 127 112
+ 926 1
= 927 5
imp 928 89
all 929
imp 930 89
imp 925 931
imp 919 932
imp 882 933
= 160 679
imp 935 89
all 936
imp 937 89
v n11
+ 939 51
* 5 940
s 941
+ 942 1
= 943 356
imp 944 89
all 945
imp 946 89
+ 361 941
= 127 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 947 953
imp 954 89
imp 280 955
imp 938 956
all 957
all 958
s 605
* 960 5
s 961
= 212 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 127
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 959 976
imp 977 89
imp 978 89
imp 345 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
+ 939 679
= 160 988
imp 989 89
all 990
imp 991 89
imp 992 418
all 993
all 994
s 742
* 996 5
s 997
= 374 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
imp 1011 89
imp 995 1012
imp 1013 89
imp 1014 89
imp 345 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
+ 500 51
+ 1024 1
= 1025 855
imp 1026 89
all 1027
imp 1028 89
* 213 17
+ 1030 1
= 1031 5
imp 1032 89
all 1033
imp 1034 89
imp 1029 1035
imp 1023 1036
imp 987 1037
all 1038
v n12
+ 1040 51
* 5 1041
s 1042
+ 1043 1
= 1044 356
imp 1045 89
all 1046
imp 1047 89
+ 361 1042
= 127 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1048 1054
imp 1055 89
imp 280 1056
imp 504 1057
all 1058
all 1059
imp 1060 558
imp 1061 89
imp 1062 89
imp 345 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
+ 1040 500
= 160 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 418
all 1077
all 1078
+ 679 213
s 1080
* 1081 5
s 1082
= 374 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1079 1097
imp 1098 89
imp 1099 89
imp 345 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
+ 605 51
+ 1109 1
= 1110 960
imp 1111 89
all 1112
imp 1113 89
* 350 17
+ 1115 1
= 1116 5
imp 1117 89
all 1118
imp 1119 89
imp 1114 1120
imp 1108 1121
imp 1071 1122
all 1123
all 1124
imp 833 418
all 1126
all 1127
imp 1128 871
imp 1129 89
imp 1130 89
imp 345 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 938 418
all 1140
all 1141
= 374 962
imp 1143 89
all 1144
imp 1145 89
+ 967 112
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1146 1152
imp 1153 89
imp 1154 89
imp 1142 1155
imp 1156 89
imp 1157 89
imp 345 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
v n13
+ 1167 51
* 5 1168
s 1169
+ 1170 1
= 1171 356
imp 1172 89
all 1173
imp 1174 89
+ 361 1169
= 127 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
imp 280 1183
imp 504 1184
all 1185
all 1186
imp 1187 558
imp 1188 89
imp 1189 89
imp 345 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
+ 1167 500
= 160 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 418
all 1204
all 1205
+ 939 213
s 1207
* 1208 5
s 1209
= 374 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 112
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1206 1224
imp 1225 89
imp 1226 89
imp 345 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
+ 783 1
s 648
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 725
imp 1235 1242
imp 1198 1243
all 1244
all 1245
all 1246
imp 1166 1247
= 160 939
imp 1249 89
all 1250
imp 1251 89
imp 1252 418
all 1253
all 1254
* 1237 5
s 1256
= 374 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 112
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1255 1271
imp 1272 89
imp 1273 89
imp 345 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
v n14
+ 1283 500
= 160 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 418
all 1289
all 1290
+ 1040 213
s 1292
* 1293 5
s 1294
= 374 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 112
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1291 1309
imp 1310 89
imp 1311 89
imp 345 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
s 679
= 717 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 725
imp 1320 1326
imp 678 1327
all 1328
all 1329
all 1330
imp 1282 1331
all 1332
+ 127 51
hyp
spec 734 127 1335
spec 1333 1334 1336
spec 1248 17 1337
mp 1139 1338 1335
spec 1125 112 1339
spec 1039 5 1340
spec 934 1 1341
mp 829 1342 1335
mp 778 1343 1335
= 1334 211
= 736 1
= 921 5
imp 1347 89
all 1348
imp 1349 89
imp 1346 1350
spec 110 1334 1335
spec 1351 211 1352
+ 51 127
= 1 214
= 214 1
+ 1 213
= 717 1357
spec 15 127 1335
spec 1358 51 1359
= 1 736
+ 127 0
s 1362
+ 213 0
s 1364
= 1365 176
add0 127
law 1367
refl 1363
law 1369
subst 1366 1362 127 1368 1370
addS 127 0
law 1372
subst 1346 1363 211 1371 1373
refl 1334
law 1375
subst 1361 1334 211 1374 1376
subst 1356 1334 1354 1360 1377
refl 211
law 1379
subst 1355 211 1354 1378 1380
subst 1346 1354 211 1381 1360
mp 1345 1353 1382
mp 741 1344 1383
intro 1384
intro 1385
intro 1386
gen 1387
gen 1388
gen 1389
gen 1390
gen 1391
intro 1392
= 160 855
imp 1394 89
all 1395
imp 1396 89
imp 1397 664
all 1398
all 1399
s 214
* 1401 5
s 1402
= 212 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 127
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
imp 1416 89
imp 1400 1417
imp 1418 89
imp 1419 89
imp 345 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
+ 679 855
= 160 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 418
all 1434
all 1435
+ 605 214
s 1437
* 1438 5
s 1439
= 374 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 112
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
imp 1436 1454
imp 1455 89
imp 1456 89
imp 345 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 726
imp 1428 1466
all 1467
all 1468
imp 730 1469
all 1470
imp 349 621
all 1472
all 1473
= 212 332
imp 1475 89
all 1476
imp 1477 89
+ 337 127
= 17 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1478 1484
imp 1485 89
imp 1486 89
imp 1474 1487
imp 1488 89
imp 1489 89
imp 345 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
+ 648 0
= 160 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 418
all 1504
all 1505
+ 500 0
s 1507
* 1508 5
s 1509
= 374 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 112
= 17 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1523 89
imp 1506 1524
imp 1525 89
imp 1526 89
imp 345 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
= 128 214
imp 1536 89
all 1537
imp 1538 89
* 112 17
+ 1540 1
= 1541 5
imp 1542 89
all 1543
imp 1544 89
imp 1539 1545
imp 1535 1546
imp 1498 1547
all 1548
all 1549
ind 730
= 69 1
= 1540 1
imp 1553 931
spec 110 69 1335
spec 1554 1 1555
* 17 51
* 112 51
= 1558 1
= 374 857
imp 1560 89
all 1561
imp 1562 89
+ 862 112
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 89
imp 1128 1572
imp 1573 89
imp 1574 89
imp 345 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
+ 464 1
= 1584 962
imp 1585 89
all 1586
imp 1587 89
+ 967 350
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1142 1597
imp 1598 89
imp 1599 89
imp 345 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
= 112 1
imp 1166 1609
imp 1608 1610
= 212 1257
imp 1612 89
all 1613
imp 1614 89
+ 1262 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 1623 89
imp 1255 1624
imp 1625 89
imp 1626 89
imp 345 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1282 104
imp 1635 1636
all 1637
spec 573 127 1335
spec 1638 17 1639
spec 1611 1 1640
mp 1139 1641 1335
= 160 213
imp 1643 89
all 1644
imp 1645 89
imp 1646 418
all 1647
all 1648
* 234 5
s 1650
= 212 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1649 1665
imp 1666 89
imp 1667 89
imp 345 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
subst 1676 1362 127 1368 1335
mp 1583 1642 1677
spec 53 17 1335
subst 1559 17 1 1678 1679
* 112 1
= 1540 1681
imp 349 664
all 1683
all 1684
imp 1685 387
imp 1686 89
imp 1687 89
imp 345 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 399
spec 401 112 1335
spec 1697 5 1698
mp 1498 1699 1335
refl 69
law 1701
subst 1682 5 51 1700 1702
subst 1553 1557 1 1680 1703
mp 1552 1556 1704
intro 1705
intro 1706
intro 1707
gen 1708
gen 1709
mp 1550 1551 1710
* 5 679
s 1712
+ 1713 1
= 1714 356
imp 1715 89
all 1716
imp 1717 89
+ 361 1712
= 127 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 280 1726
imp 782 1727
all 1728
all 1729
= 374 804
imp 1731 89
all 1732
imp 1733 89
+ 809 112
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 89
imp 1730 1743
imp 1744 89
imp 1745 89
imp 345 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
* 1 213
= 17 1755
imp 1756 89
imp 1754 1757
imp 1758 89
imp 1759 89
all 1760
= 160 960
imp 1762 89
all 1763
imp 1764 89
imp 1765 1727
all 1766
all 1767
s 464
* 1769 5
s 1770
= 374 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 112
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 89
imp 1768 1785
imp 1786 89
imp 1787 89
imp 345 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
* 5 939
s 1797
+ 1798 1
= 1799 356
imp 1800 89
all 1801
imp 1802 89
+ 361 1797
= 127 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 280 1811
imp 833 1812
all 1813
all 1814
imp 1815 1572
imp 1816 89
imp 1817 89
imp 345 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
* 1 350
= 5 1827
imp 1828 89
imp 1826 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1796 1834
imp 468 1812
all 1836
all 1837
imp 1838 488
imp 1839 89
imp 1840 89
imp 345 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
* 5 1040
s 1850
+ 1851 1
= 1852 356
imp 1853 89
all 1854
imp 1855 89
+ 361 1850
= 127 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 280 1864
imp 504 1865
all 1866
all 1867
imp 1868 523
imp 1869 89
imp 1870 89
imp 345 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
* 1 500
= 5 1880
imp 1881 89
imp 1879 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1849 1887
all 1888
spec 646 127 1335
spec 1889 17 1890
spec 1835 5 1891
mp 1428 1892 1335
* 213 112
+ 1894 1
= 1895 17
imp 1896 89
all 1897
imp 1898 89
+ 1040 648
= 160 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 418
all 1905
all 1906
s 680
* 1908 5
s 1909
= 374 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 112
= 17 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1923 89
imp 1907 1924
imp 1925 89
imp 1926 89
imp 345 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
+ 500 127
s 1936
* 1937 1
= 17 1938
imp 1939 89
imp 1935 1940
imp 1941 89
imp 1942 89
all 1943
+ 939 605
s 1945
= 160 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 418
all 1951
all 1952
+ 648 350
s 1954
s 1955
* 1956 5
s 1957
= 212 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 127
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
imp 1971 89
imp 1953 1972
imp 1973 89
imp 1974 89
imp 345 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
s 1900
= 160 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 418
all 1989
all 1990
s 1908
* 1992 5
s 1993
= 374 1994
imp 1995 89
all 1996
imp 1997 89
* 1 1994
+ 1999 112
= 17 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1998 2005
imp 2006 89
imp 2007 89
imp 1991 2008
imp 2009 89
imp 2010 89
imp 345 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
+ 1167 679
= 160 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 418
all 2025
all 2026
* 1946 5
s 2028
= 374 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 112
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2027 2043
imp 2044 89
imp 2045 89
imp 345 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
* 689 1
= 5 2055
imp 2056 89
imp 2054 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2019 2062
+ 350 112
spec 544 2064 1335
spec 2063 5 2065
= 854 1651
imp 2067 89
all 2068
imp 2069 89
+ 1656 213
= 17 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2070 2076
imp 2077 89
imp 2078 89
imp 1649 2079
imp 2080 89
imp 2081 89
imp 345 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
+ 350 234
s 2064
+ 500 211
= 2093 1
+ 112 350
+ 51 2095
= 1 1937
= 1937 1
+ 2095 51
+ 127 500
+ 2100 51
= 2101 1
+ 51 350
+ 112 2103
+ 127 435
+ 51 128
= 2105 2106
+ 213 8
+ 5 717
= 2108 2109
all 2110
spec 34 112 1335
spec 2111 51 2112
spec 2107 350 2113
+ 112 920
+ 127 1024
= 2116 128
+ 500 1
+ 1 500
= 2118 2119
spec 15 350 1335
spec 2120 51 2121
refl 2115
law 2123
subst 2117 920 2103 2122 2124
+ 2100 1
+ 127 2118
= 2126 2127
+ 213 5
+ 2129 1
= 2130 2108
all 2131
spec 23 112 1335
spec 2132 350 2133
spec 2128 51 2134
subst 2102 2115 2104 2125 2135
subst 2102 2104 2096 2114 2136
s 2095
= 1 2101
+ 2095 0
s 2140
+ 2100 0
s 2142
= 2143 176
add0 2095
law 2145
refl 2141
law 2147
subst 2144 2140 2095 2146 2148
addS 2095 0
law 2150
subst 2102 2141 2138 2149 2151
refl 2099
law 2153
subst 2139 2099 2138 2152 2154
= 1937 176
spec 2120 112 2121
refl 2092
law 2158
subst 2156 2064 2095 2157 2159
subst 2098 2138 2099 2155 2160
subst 2098 2099 2096 2137 2161
subst 2097 2092 2096 2162 2159
+ 51 112
+ 350 2164
+ 500 1354
= 2166 1
+ 51 2064
+ 51 1936
= 2169 435
refl 2168
law 2171
subst 2170 2064 2095 2157 2172
+ 500 435
+ 51 2118
= 2174 2175
+ 605 8
+ 605 1
+ 5 2178
= 2177 2179
all 2180
spec 34 350 1335
spec 2181 51 2182
spec 2176 112 2183
subst 2167 2168 2096 2173 2184
= 2093 2118
= 211 1
+ 112 51
+ 1 127
= 128 2189
spec 15 112 1335
spec 2190 51 2191
= 1 1334
= 1334 1
+ 112 0
s 2195
= 1363 176
add0 112
law 2198
refl 2196
law 2200
subst 2197 2195 112 2199 2201
addS 112 0
law 2203
subst 2194 2196 234 2202 2204
refl 2188
law 2206
subst 2193 2188 234 2205 2207
subst 2187 2188 2164 2192 2208
refl 2091
law 2210
subst 2186 234 2164 2209 2211
subst 2094 2165 2096 2185 2212
subst 2094 2096 2092 2163 2213
subst 2090 2091 2092 2214 1335
mp 1983 2066 2215
* 350 127
+ 2217 1
= 2218 112
imp 2219 89
all 2220
imp 2221 89
* 1115 500
+ 2223 1
= 2224 112
imp 2225 89
all 2226
imp 2227 89
= 2218 2223
imp 2229 89
all 2230
imp 2231 89
* 500 213
+ 2233 1
* 500 112
* 2235 605
= 2234 2236
imp 2237 89
all 2238
imp 2239 89
+ 2236 1
= 2241 5
imp 2242 89
all 2243
imp 2244 89
= 2234 5
imp 2246 89
all 2247
imp 2248 89
imp 2245 2249
imp 2240 2250
* 605 350
+ 2252 1
= 2253 17
imp 2254 89
all 2255
imp 2256 89
= 2253 5
imp 2258 89
all 2259
imp 2260 89
imp 108 2261
imp 2257 2262
all 2263
* 213 5
* 2265 350
spec 125 1894 1335
spec 2264 2266 2267
spec 2251 17 2268
= 1894 2266
= 2217 1
imp 2271 2249
spec 110 1894 1335
spec 2272 2266 2273
* 213 351
* 17 500
* 350 2276
= 2277 1
* 213 350
* 5 2279
= 1 2223
= 2223 1
* 5 213
* 2283 350
* 17 350
* 2285 1
* 350 1
* 17 2287
= 2286 2288
* 148 1
* 112 59
= 2290 2291
all 2292
spec 86 5 1335
spec 2293 213 2294
spec 2289 350 2295
= 2223 1880
= 2287 1827
spec 66 213 1335
spec 2298 5 2299
refl 2266
law 2301
subst 2297 2265 2283 2300 2302
subst 2282 2284 2280 2296 2303
subst 2281 2266 2280 2304 2302
* 1115 1
* 350 70
= 2306 2307
* 500 5
* 2309 1
* 500 59
= 2310 2311
all 2312
spec 86 213 1335
spec 2313 5 2314
spec 2308 350 2315
subst 2281 2266 2275 2316 2302
subst 2278 2266 2284 2303 2317
subst 2278 2284 2280 2296 2318
subst 2278 2280 2266 2305 2319
= 2217 2287
refl 1894
law 2322
subst 2321 112 351 1335 2323
subst 2271 2275 2266 2320 2324
mp 2270 2274 2325
mp 2232 2269 2326
* 5 689
+ 2328 1
= 2329 112
imp 2330 89
all 2331
imp 2332 89
= 2224 2328
imp 2334 89
all 2335
imp 2336 89
* 17 1955
= 2241 2338
imp 2339 89
all 2340
imp 2341 89
+ 2338 1
= 2343 5
imp 2344 89
all 2345
imp 2346 89
imp 2347 2245
imp 2342 2348
* 605 127
* 2350 648
+ 2351 1
= 2352 17
imp 2353 89
all 2354
imp 2355 89
= 2352 5
imp 2357 89
all 2358
imp 2359 89
imp 108 2360
imp 2356 2361
all 2362
* 1 1937
spec 125 2266 1335
spec 2363 2364 2365
spec 2349 17 2366
= 2118 689
imp 2368 89
all 2369
imp 2370 89
+ 2235 1
= 2372 17
imp 2373 89
all 2374
imp 2375 89
= 2178 5
imp 2377 89
all 2378
imp 2379 89
= 2241 69
imp 2381 89
all 2382
imp 2383 89
imp 2380 2384
imp 2376 2385
+ 2350 1
= 2387 112
imp 2388 89
all 2389
imp 2390 89
* 2350 17
+ 2392 1
= 2393 148
imp 2394 89
all 2395
imp 2396 89
imp 108 2397
imp 2391 2398
all 2399
* 648 213
+ 2401 1
= 2402 112
imp 2403 89
all 2404
imp 2405 89
* 2401 17
+ 2407 1
= 2408 148
imp 2409 89
all 2410
imp 2411 89
imp 108 2412
imp 2406 2413
all 2414
all 2415
spec 157 2265 1335
spec 2416 1 2417
spec 2400 350 2418
spec 2386 1937 2419
= 2118 960
imp 2421 89
all 2422
imp 2423 89
= 212 857
imp 2425 89
all 2426
imp 2427 89
+ 862 127
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 1815 2437
imp 2438 89
imp 2439 89
imp 345 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 938 1865
all 2449
all 2450
= 854 962
imp 2452 89
all 2453
imp 2454 89
+ 967 213
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 2451 2464
imp 2465 89
imp 2466 89
imp 345 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
= 2178 1237
imp 2476 89
all 2477
imp 2478 89
= 2372 5
imp 2480 89
all 2481
imp 2482 89
imp 2479 2483
imp 2054 2484
imp 2475 2485
* 5 1167
s 2487
+ 2488 1
= 2489 356
imp 2490 89
all 2491
imp 2492 89
+ 361 2487
= 127 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2493 2499
imp 2500 89
imp 280 2501
imp 1252 2502
all 2503
all 2504
imp 2505 1624
imp 2506 89
imp 2507 89
imp 345 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
+ 1283 939
= 160 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 418
all 2522
all 2523
* 1984 5
s 2525
= 374 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 112
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 89
imp 2524 2540
imp 2541 89
imp 2542 89
imp 345 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
+ 648 1
= 2552 1321
imp 2553 89
all 2554
imp 2555 89
* 605 17
+ 2557 1
= 2558 5
imp 2559 89
all 2560
imp 2561 89
imp 2556 2562
imp 2551 2563
imp 2516 2564
all 2565
spec 2566 5 1335
spec 2486 1 2567
mp 2448 2568 1335
mp 1935 2569 1335
mp 2424 2570 1335
mp 1120 2420 2571
+ 960 1
= 2573 689
imp 2574 89
all 2575
imp 2576 89
+ 1237 1
= 2578 5
imp 2579 89
all 2580
imp 2581 89
imp 2582 2380
imp 2479 2583
= 2552 17
imp 2585 89
all 2586
imp 2587 89
= 2552 5
imp 2589 89
all 2590
imp 2591 89
imp 108 2592
imp 2588 2593
all 2594
spec 125 350 1335
spec 2595 855 2596
spec 2584 1937 2597
mp 2424 2598 1335
= 2178 688
imp 2600 89
all 2601
imp 2602 89
= 2578 6
imp 2604 89
all 2605
imp 2606 89
imp 2592 2607
spec 166 500 1335
spec 2608 1936 2609
= 1936 1936
spec 2601 127 1335
refl 1936
law 2613
mp 2611 2612 2614
intro 2615
mp 2603 2610 2616
mp 2577 2599 2617
mp 2371 2572 2618
mp 2337 2367 2619
= 2364 17
= 2328 1
imp 2622 2347
spec 110 2364 1335
spec 2623 17 2624
= 1 112
= 690 1
* 1 127
+ 2628 1880
+ 1 2629
= 1 2328
+ 51 2100
* 1 2632
+ 213 605
+ 51 2634
* 5 2635
= 2636 1
* 1 2100
+ 52 2638
* 5 51
* 5 2634
+ 2640 2641
= 2642 1
+ 1 2638
+ 5 2641
= 2645 8
* 5 717
+ 2283 59
= 2647 2648
spec 74 1 1335
spec 73 127 2650
spec 2649 500 2651
refl 2644
law 2653
subst 2646 2638 2629 2652 2654
+ 1 2641
= 2642 2656
spec 53 1 1335
refl 2639
law 2659
subst 2657 52 1 2658 2660
subst 2643 2644 2630 2655 2661
* 5 435
+ 2640 59
= 2663 2664
spec 73 51 2650
spec 2665 2100 2666
subst 2637 2639 2630 2662 2667
= 2328 59
= 689 1
+ 2634 51
= 2671 1
+ 51 500
+ 127 2673
+ 213 435
+ 51 717
= 2675 2676
+ 350 8
+ 350 1
+ 5 2679
= 2678 2680
all 2681
spec 34 127 1335
spec 2682 51 2683
spec 2677 500 2684
+ 213 1109
= 2686 717
+ 1 605
= 2178 2688
spec 15 500 1335
spec 2689 51 2690
refl 2116
law 2692
subst 2687 1024 2673 2691 2693
+ 2634 1
+ 213 2178
= 2695 2696
+ 350 5
+ 2698 1
= 2699 2678
all 2700
spec 23 127 1335
spec 2701 500 2702
spec 2697 51 2703
subst 2672 2116 2674 2694 2704
subst 2672 2674 2632 2685 2705
s 2100
= 1 2671
+ 2634 0
s 2709
= 2710 176
add0 2100
law 2712
refl 2143
law 2714
subst 2711 2142 2100 2713 2715
addS 2100 0
law 2717
subst 2672 2143 2707 2716 2718
refl 2101
law 2720
subst 2708 2101 2707 2719 2721
= 689 176
spec 2689 127 2690
refl 1937
law 2725
subst 2723 1936 2100 2724 2726
subst 2670 2707 2101 2722 2727
subst 2670 2101 2632 2706 2728
refl 2364
law 2730
subst 2669 1937 2632 2729 2731
subst 2622 2633 2630 2668 2732
subst 2631 2364 2630 2733 2731
* 2632 1
* 2635 5
= 2736 1
* 2100 1
+ 55 2738
* 2634 5
+ 331 2740
= 2741 1
+ 1 2738
+ 5 2740
= 2744 8
= 2740 1
* 127 1
* 500 1
+ 2747 2748
* 605 5
+ 2265 2750
= 2751 1
+ 2628 2748
+ 2283 2750
+ 2283 1
= 2754 2755
* 605 1
* 1 605
= 2757 2758
spec 66 500 1335
spec 2759 1 2760
refl 2753
law 2762
subst 2756 2748 1880 2761 2763
+ 1 2750
= 2751 2765
* 213 1
= 2767 1755
spec 66 127 1335
spec 2768 1 2769
refl 2749
law 2771
subst 2766 2747 2628 2770 2772
subst 2752 2753 2629 2764 2773
* 2634 1
+ 2767 2757
= 2775 2776
* 2698 1
+ 2287 59
= 2778 2779
all 2780
spec 80 127 1335
spec 2781 500 2782
spec 2777 1 2783
subst 2746 2749 2629 2774 2784
refl 2743
law 2786
subst 2745 2738 2629 2785 2787
+ 1 2740
= 2741 2789
spec 56 1 1335
refl 2739
law 2792
subst 2790 55 1 2791 2793
subst 2742 2743 2630 2788 2794
* 2635 1
+ 55 2775
= 2796 2797
+ 51 5
* 2799 1
+ 55 59
= 2800 2801
all 2802
spec 80 51 1335
spec 2803 2100 2804
spec 2798 1 2805
subst 2737 2739 2630 2795 2806
= 690 64
refl 1938
law 2809
subst 2808 1937 2632 2729 2810
subst 2627 2735 2630 2807 2811
subst 2627 2630 2364 2734 2812
subst 1609 1938 2364 2813 1335
refl 17
law 2815
subst 2626 17 2364 2814 2816
mp 2621 2625 2817
mp 2333 2620 2818
mp 2228 2327 2819
intro 2820
mp 1939 1335 1335
intro 2822
intro 2823
mp 1941 1335 2824
intro 2825
dne 2826
mp 1939 2821 2827
intro 2828
mp 1935 1335 1335
intro 2830
intro 2831
mp 1941 1335 2832
intro 2833
dne 2834
mp 1935 2829 2835
intro 2836
mp 1942 2837 1335
mp 2222 1335 2838
intro 2839
gen 2840
mp 1944 2216 2841
intro 2842
dne 2843
intro 2844
mp 1756 1335 1335
intro 2846
intro 2847
mp 1758 1335 2848
intro 2849
dne 2850
mp 1756 2845 2851
intro 2852
mp 1754 1335 1335
intro 2854
intro 2855
mp 1758 1335 2856
intro 2857
dne 2858
mp 1754 2853 2859
intro 2860
mp 1759 2861 1335
mp 1899 1335 2862
intro 2863
gen 2864
mp 1761 1893 2865
intro 2866
dne 2867
intro 2868
intro 2869
intro 2870
gen 2871
gen 2872
intro 2873
gen 2874
mp 1471 1711 2875
intro 2876
gen 2877
gen 2878
gen 2879
mp 735 1393 2880
intro 2881
imp 782 664
all 2883
all 2884
imp 2885 1743
imp 2886 89
imp 2887 89
imp 345 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
= 17 2628
imp 2897 89
imp 2896 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 833 1727
all 2904
all 2905
imp 2906 1572
imp 2907 89
imp 2908 89
imp 345 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 112 1755
imp 2918 89
imp 2917 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
* 214 17
s 2925
= 7 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 5
= 112 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 89
all 2940
= 213 273
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 271 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
all 2951
spec 462 5 1335
spec 2952 1 2953
spec 460 112 2954
imp 938 1812
all 2956
all 2957
imp 2958 1155
imp 2959 89
imp 2960 89
imp 345 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
= 127 1827
imp 2970 89
imp 2969 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
spec 2974 1 1335
= 127 338
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 336 2982
imp 2983 89
= 350 273
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 271 2989
imp 2990 89
= 350 656
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 655 2996
imp 2997 89
imp 2991 2998
imp 782 2999
all 3000
all 3001
= 160 804
imp 3003 89
all 3004
imp 3005 89
+ 809 17
= 127 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 89
imp 3002 3015
imp 3016 89
imp 3017 89
imp 2984 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
spec 2915 17 1335
* 51 17
s 3025
= 330 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 51
= 112 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
* 159 127
s 3040
= 7 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 5
= 213 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
* 354 127
s 3055
= 608 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 606
= 213 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3054 3069
imp 504 3070
all 3071
all 3072
imp 3073 2940
imp 3074 89
imp 3075 89
imp 3039 3076
imp 3077 89
spec 3021 5 1335
mp 3039 1335 1335
= 374 960
imp 3081 89
all 3082
imp 3083 89
* 234 213
s 3085
= 7 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 5
= 350 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
s 234
* 3100 213
s 3101
= 651 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 649
= 350 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3099 3115
imp 3084 3116
= 160 1237
imp 3118 89
all 3119
imp 3120 89
* 159 350
s 3122
= 7 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 5
= 500 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
* 354 350
s 3137
= 1714 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 1712
= 500 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3136 3151
imp 3121 3152
all 3153
spec 3154 5 1335
spec 3117 1 3155
= 2118 855
imp 3157 89
all 3158
imp 3159 89
= 374 605
imp 3161 89
all 3162
imp 3163 89
= 374 5
imp 3165 89
all 3166
imp 3167 89
imp 2380 3168
imp 3164 3169
= 212 17
imp 3171 89
all 3172
imp 3173 89
= 212 5
imp 3175 89
all 3176
imp 3177 89
imp 108 3178
imp 3174 3179
all 3180
spec 125 6 1335
spec 3181 350 3182
spec 3170 464 3183
mp 504 3184 1335
spec 102 350 1335
mp 3160 3185 3186
mp 1397 3156 3187
mp 3054 3188 1335
intro 3189
intro 3190
gen 3191
gen 3192
mp 3073 1335 3193
mp 2939 3194 1335
intro 3195
mp 3075 3080 3196
intro 3197
mp 3078 3079 3198
intro 3199
mp 3023 3024 3200
intro 3201
mp 2917 1335 3202
* 1401 17
s 3204
= 353 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 351
= 112 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
= 212 3205
imp 3219 89
all 3220
imp 3221 89
+ 3210 127
= 112 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
* 1769 112
s 3231
= 854 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 213
= 127 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
= 7 3232
imp 3246 89
all 3247
imp 3248 89
+ 3237 5
= 127 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3249 3255
imp 3256 89
= 127 1
imp 3257 3258
imp 3245 3259
s 855
* 3261 127
s 3262
= 160 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 17
= 213 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
= 7 3263
imp 3277 89
all 3278
imp 3279 89
+ 3268 5
= 213 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3280 3286
imp 3287 89
imp 3288 104
imp 3276 3289
all 3290
= 160 3086
imp 3292 89
all 3293
imp 3294 89
+ 3091 17
= 350 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3099 104
imp 3303 3304
all 3305
all 3306
= 500 302
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 300 3312
imp 3313 89
= 500 314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 313 3319
imp 3320 89
imp 3321 104
imp 3314 3322
all 3323
all 3324
all 3325
spec 327 17 1335
spec 3326 5 3327
spec 3307 211 3328
spec 3291 112 3329
spec 3260 1755 3330
mp 3230 3331 1335
= 854 214
imp 3333 89
all 3334
imp 3335 89
= 1584 464
imp 3337 89
all 3338
imp 3339 89
* 464 112
s 3341
= 7 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 5
= 127 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
= 577 3232
imp 3356 89
all 3357
imp 3358 89
+ 3237 575
= 127 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
imp 3355 3367
imp 3340 3368
imp 1397 3070
all 3370
spec 3371 127 1335
spec 3369 1 3372
spec 92 211 1335
mp 3336 3373 3374
mp 2939 3375 1335
mp 3218 3332 3376
mp 2918 3203 3377
intro 3378
mp 2921 2977 3379
intro 3380
mp 2976 1335 3381
intro 3382
gen 3383
mp 2941 2955 3384
intro 3385
dne 3386
intro 3387
mp 487 1335 1335
intro 3389
intro 3390
mp 594 1335 3391
intro 3392
dne 3393
mp 487 3388 3394
intro 3395
mp 593 1335 1335
intro 3397
intro 3398
mp 594 1335 3399
intro 3400
dne 3401
mp 593 3396 3402
intro 3403
mp 595 1335 1335
intro 3405
intro 3406
mp 597 1335 3407
intro 3408
dne 3409
mp 595 3404 3410
intro 3411
mp 345 1335 1335
intro 3413
intro 3414
mp 597 1335 3415
intro 3416
dne 3417
mp 345 3412 3418
intro 3419
mp 598 3420 1335
mp 2924 1335 3421
intro 3422
gen 3423
mp 600 1335 3424
intro 3425
dne 3426
mp 2903 1335 3427
intro 3428
gen 3429
mp 603 1335 3430
intro 3431
dne 3432
intro 3433
gen 3434
gen 3435
gen 3436
mp 647 2882 3437
intro 3438
imp 1397 418
all 3440
all 3441
imp 3442 1417
imp 3443 89
imp 3444 89
imp 345 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 374 1403
imp 3454 89
all 3455
imp 3456 89
+ 1408 112
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 3465 89
imp 3442 3466
imp 3467 89
imp 3468 89
imp 345 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 104
imp 3453 3478
all 3479
all 3480
imp 573 3481
all 3482
imp 421 1487
imp 3484 89
imp 3485 89
imp 345 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 432 104
imp 3494 3495
all 3496
all 3497
ind 573
= 17 1
= 1 5
spec 433 1 1335
mp 432 3502 1335
refl 1
law 3504
subst 3501 1 51 3503 3505
spec 433 5 1335
mp 3494 3507 1335
subst 3500 51 1 3506 3508
intro 3509
intro 3510
gen 3511
gen 3512
mp 3498 3499 3513
imp 782 418
all 3515
all 3516
imp 3517 1743
imp 3518 89
imp 3519 89
imp 345 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 17 239
imp 3529 89
imp 3528 3530
imp 3531 89
imp 3532 89
all 3533
imp 1765 418
all 3535
all 3536
imp 3537 1785
imp 3538 89
imp 3539 89
imp 345 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
= 5 222
imp 3549 89
imp 1583 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3548 3555
spec 544 17 1335
spec 3556 5 3557
mp 3453 3558 1335
= 17 222
imp 3560 89
imp 1583 3561
imp 3562 89
imp 3563 89
all 3564
= 212 1771
imp 3566 89
all 3567
imp 3568 89
+ 1776 127
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3577 89
imp 3537 3578
imp 3579 89
imp 3580 89
imp 345 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3121 418
all 3590
all 3591
* 3261 5
s 3593
= 374 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 112
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3592 3608
imp 3609 89
imp 3610 89
imp 345 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
* 214 1
= 5 3620
imp 3621 89
imp 1166 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3619 3627
spec 544 112 1335
spec 3628 5 3629
mp 3589 3630 1335
= 112 17
= 2925 1
mp 3560 1335 1335
intro 3634
intro 3635
mp 3562 1335 3636
intro 3637
dne 3638
subst 2626 17 222 3639 2816
= 2925 3620
imp 1128 2437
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
imp 1142 2464
imp 3653 89
imp 3654 89
imp 345 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 1166 3500
imp 3663 3664
spec 1638 5 1335
spec 3665 1 3666
= 112 219
imp 3668 89
imp 3652 3669
mp 3652 1335 1335
intro 3671
intro 3672
mp 3670 1335 3673
intro 3674
dne 3675
mp 3652 3667 3676
mp 1583 1335 1335
intro 3678
intro 3679
mp 3562 1335 3680
intro 3681
dne 3682
mp 1583 3677 3683
refl 219
law 3685
subst 3641 5 1 3684 3686
subst 3633 222 17 3640 3687
mp 3668 1335 1335
intro 3689
intro 3690
mp 3670 1335 3691
intro 3692
dne 3693
subst 3258 219 17 3688 3694
mp 3632 1335 3695
intro 3696
gen 3697
mp 3565 3631 3698
intro 3699
dne 3700
mp 37 1335 3701
intro 3702
gen 3703
mp 3534 3559 3704
intro 3705
dne 3706
intro 3707
intro 3708
gen 3709
gen 3710
intro 3711
gen 3712
mp 3483 3514 3713
mp 574 3439 3714
intro 3715
imp 3534 89
= 112 222
imp 3718 89
imp 1583 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
= 127 3620
imp 3725 89
imp 1166 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
spec 3729 1 1335
= 350 410
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 409 3737
imp 3738 89
imp 2991 3739
imp 782 3740
all 3741
all 3742
imp 3743 3015
imp 3744 89
imp 3745 89
imp 2984 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
spec 1581 17 1335
= 405 3056
imp 3753 89
all 3754
imp 3755 89
+ 3061 403
= 213 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3054 3764
imp 504 3765
all 3766
all 3767
imp 3768 2940
imp 3769 89
imp 3770 89
imp 3039 3771
imp 3772 89
spec 3749 5 1335
+ 1651 1
= 3775 3102
imp 3776 89
all 3777
imp 3778 89
+ 3107 1650
= 350 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3099 3787
imp 3084 3788
= 405 3138
imp 3790 89
all 3791
imp 3792 89
+ 3143 403
= 500 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3136 3801
imp 3121 3802
all 3803
spec 3804 5 1335
spec 3789 1 3805
mp 1397 3806 3187
mp 3054 3807 1335
intro 3808
intro 3809
gen 3810
gen 3811
mp 3768 1335 3812
mp 2939 3813 1335
intro 3814
mp 3770 3080 3815
intro 3816
mp 3773 3774 3817
intro 3818
mp 3751 3752 3819
intro 3820
mp 1583 1335 3821
+ 509 1
= 3823 3205
imp 3824 89
all 3825
imp 3826 89
+ 3210 508
= 112 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3827 3833
imp 3834 89
spec 3260 222 3330
mp 3230 3836 1335
+ 804 1
= 3838 3232
imp 3839 89
all 3840
imp 3841 89
+ 3237 803
= 127 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3355 3850
imp 3340 3851
imp 1397 3765
all 3853
spec 3854 127 1335
spec 3852 1 3855
mp 3336 3856 3374
mp 2939 3857 1335
mp 3835 3837 3858
mp 3718 3822 3859
intro 3860
mp 3721 3732 3861
intro 3862
mp 3731 1335 3863
intro 3864
gen 3865
mp 2941 2955 3866
intro 3867
dne 3868
intro 3869
mp 489 1335 3391
intro 3871
dne 3872
mp 487 3870 3873
intro 3874
mp 471 1335 1335
intro 3876
intro 3877
mp 489 1335 3878
intro 3879
dne 3880
mp 471 3875 3881
intro 3882
mp 490 1335 1335
intro 3884
intro 3885
mp 492 1335 3886
intro 3887
dne 3888
mp 490 3883 3889
intro 3890
mp 492 1335 3415
intro 3892
dne 3893
mp 345 3891 3894
intro 3895
mp 493 3896 1335
mp 3724 1335 3897
intro 3898
gen 3899
mp 495 1335 3900
intro 3901
dne 3902
mp 3717 1335 3903
intro 3904
gen 3905
mp 498 1335 3906
intro 3907
dne 3908
intro 3909
gen 3910
gen 3911
mp 545 3716 3912
intro 3913
imp 289 89
all 3915
* 296 1
+ 3917 5
= 3918 17
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 313 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
* 176 5
spec 451 3929 1335
spec 3928 17 3930
imp 321 89
all 3932
imp 3933 89
spec 3932 1 1335
= 3918 213
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 313 3940
imp 3941 89
imp 3942 321
* 159 213
s 3944
= 7 3945
imp 3946 89
all 3947
imp 3948 89
* 3945 1
+ 3950 5
= 3951 350
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
* 1 3945
+ 3959 5
= 350 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3949 3965
imp 3966 89
imp 3958 3967
all 3968
= 282 500
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 271 3974
imp 3975 89
= 500 273
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 271 3981
imp 3982 89
imp 3976 3983
all 3984
all 3985
spec 456 112 1335
spec 3986 17 3987
spec 3969 5 3988
spec 3943 1 3989
mp 289 3990 1335
mp 280 3935 3991
intro 3992
mp 3934 1335 3993
intro 3994
gen 3995
mp 3916 3931 3996
intro 3997
dne 3998
gen 3999
gen 4000
gen 4001
mp 463 3914 4002
intro 4003
mp 271 1335 1335
intro 4005
intro 4006
mp 288 1335 4007
intro 4008
dne 4009
mp 271 1335 4010
mp 286 1335 1335
intro 4012
intro 4013
mp 288 1335 4014
intro 4015
dne 4016
spec 304 1 1335
= 213 1
* 296 5
+ 4020 17
= 4021 42
= 3917 301
spec 66 267 1335
spec 4023 1 4024
refl 282
law 4026
subst 4022 281 272 4025 4027
= 1 4021
subst 4029 282 127 1335 4027
subst 4019 282 273 4028 4030
mp 274 4018 4031
intro 4032
mp 306 1335 4033
intro 4034
gen 4035
mp 285 4017 4036
intro 4037
dne 4038
mp 277 4011 4039
intro 4040
intro 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 457 4004 4046
intro 4047
= 252 159
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 251 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 450 4058
all 4059
= 7 159
imp 4061 89
all 4062
imp 4063 89
+ 535 5
= 4065 0
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
ind 450
+ 58 0
= 4077 0
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 439 4082
imp 4083 89
spec 4073 0 1335
spec 439 1 1335
mp 439 1335 4086
* 176 0
+ 4088 0
= 4089 0
spec 4079 0 1335
* 6 0
+ 4092 0
= 4093 1
mul0 176
law 4095
add0 4088
law 4097
subst 4094 4088 0 4096 4098
mp 4090 4091 4099
intro 4100
mp 4081 4087 4101
intro 4102
mp 4084 4085 4103
intro 4104
mp 4075 4076 4105
= 7 211
imp 4107 89
all 4108
imp 4109 89
+ 222 5
= 4111 234
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
mp 444 1335 1335
intro 4122
intro 4123
mp 446 1335 4124
intro 4125
dne 4126
= 7 214
imp 4128 89
all 4129
imp 4130 89
+ 3620 5
= 4132 211
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4131 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 6 234
imp 4143 89
+ 354 1
= 4145 211
imp 4146 89
all 4147
imp 4148 89
+ 222 159
= 4150 234
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
spec 4140 6 1335
= 160 211
imp 4159 89
all 4160
imp 4161 89
= 159 1
imp 4163 89
+ 3100 1
= 4165 5
imp 4166 89
all 4167
imp 4168 89
imp 4164 4169
imp 3168 4170
spec 198 6 1335
spec 4171 234 4172
mp 4162 4173 1335
mp 4144 4174 1335
mp 4149 1335 4175
+ 239 6
= 4177 159
spec 4152 1 1335
+ 219 159
= 4180 1
s 252
+ 219 17
s 4183
= 4184 176
refl 4182
law 4186
subst 4185 252 17 1335 4187
addS 239 5
law 4189
subst 4181 4182 159 4188 4190
mp 4178 4179 4191
intro 4192
mp 4154 4176 4193
intro 4194
mp 4157 4158 4195
intro 4196
mp 4142 1335 4197
intro 4198
= 435 211
imp 4200 89
all 4201
imp 4202 89
+ 222 0
= 4204 234
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
spec 4140 0 1335
spec 439 112 1335
mp 4203 1335 4213
* 234 176
+ 4215 0
= 4216 159
spec 4206 176 1335
* 211 6
+ 4219 0
= 4220 1
+ 239 234
+ 219 211
= 4223 1
+ 64 1
+ 64 159
= 4225 4226
= 1 211
= 1 159
refl 6
law 4230
subst 4229 6 234 1335 4231
refl 234
law 4233
subst 4228 234 6 4232 4234
+ 58 6
refl 4236
law 4237
subst 4227 6 234 4235 4238
subst 4224 4177 159 4191 4239
mulS 234 1
law 4241
add0 4215
law 4243
subst 4221 4215 4222 4242 4244
subst 4221 4222 159 4240 4245
mp 4217 4218 4246
intro 4247
mp 4208 4214 4248
intro 4249
mp 4211 4212 4250
intro 4251
mp 4142 1335 4252
intro 4253
mp 4144 4199 4254
intro 4255
dne 4256
mp 4142 1335 4257
intro 4258
gen 4259
mp 443 4127 4260
intro 4261
dne 4262
intro 4263
mp 251 1335 1335
intro 4265
intro 4266
mp 446 1335 4267
intro 4268
dne 4269
mp 251 4264 4270
mp 4121 1335 4271
intro 4272
gen 4273
mp 449 1335 4274
intro 4275
dne 4276
intro 4277
gen 4278
mp 4060 4106 4279
gen 4280
mp 452 4048 4281
intro 4282
imp 97 439
spec 166 0 1335
spec 4284 1 4285
spec 97 1 1335
mp 97 4286 4287
gen 4288
mp 440 4283 4289
intro 4290
= 5 51
= 17 51
= 212 3026
imp 4294 89
all 4295
imp 4296 89
+ 3031 127
= 112 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
= 7 3026
imp 4306 89
all 4307
imp 4308 89
+ 3031 5
= 112 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 4317 1609
imp 4305 4318
* 51 112
s 4320
= 160 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 17
= 127 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
= 7 4321
imp 4335 89
all 4336
imp 4337 89
+ 4326 5
= 127 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 104
imp 4334 4347
all 4348
= 350 302
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 300 4354
imp 4355 89
= 350 314
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 313 4361
imp 4362 89
imp 4363 104
imp 4356 4364
all 4365
all 4366
all 4367
spec 327 5 1335
spec 4368 1 4369
spec 325 0 4370
spec 4349 17 4371
spec 4319 51 4372
mp 386 4373 1335
mp 345 4374 1335
intro 4375
mp 386 1335 1335
intro 4377
intro 4378
mp 422 1335 4379
intro 4380
dne 4381
mp 386 4376 4382
intro 4383
mp 421 1335 1335
intro 4385
intro 4386
mp 422 1335 4387
intro 4388
dne 4389
mp 421 4384 4390
intro 4391
mp 423 1335 1335
intro 4393
intro 4394
mp 425 1335 4395
intro 4396
dne 4397
mp 423 4392 4398
intro 4399
mp 425 1335 3415
intro 4401
dne 4402
mp 345 4400 4403
intro 4404
mp 426 4405 1335
mp 4293 1335 4406
intro 4407
gen 4408
mp 428 1335 4409
intro 4410
dne 4411
mp 4292 1335 4412
intro 4413
gen 4414
mp 431 1335 4415
intro 4416
dne 4417
intro 4418
gen 4419
mp 434 4291 4420
intro 4421
mp 388 1335 4379
intro 4423
dne 4424
mp 386 4376 4425
intro 4426
mp 373 1335 1335
intro 4428
intro 4429
mp 388 1335 4430
intro 4431
dne 4432
mp 373 4427 4433
intro 4434
mp 389 1335 1335
intro 4436
intro 4437
mp 391 1335 4438
intro 4439
dne 4440
mp 389 4435 4441
intro 4442
mp 391 1335 3415
intro 4444
dne 4445
mp 345 4443 4446
intro 4447
mp 392 4448 1335
mp 4293 1335 4449
intro 4450
gen 4451
mp 394 1335 4452
intro 4453
dne 4454
mp 4292 1335 4455
intro 4456
gen 4457
mp 397 1335 4458
intro 4459
dne 4460
intro 4461
gen 4462
gen 4463
mp 402 4422 4464
intro 4465
+ 3917 17
= 4467 213
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 300 4472
imp 4473 89
* 211 213
s 4475
= 374 4476
imp 4477 89
all 4478
imp 4479 89
* 4476 1
+ 4481 112
= 4482 350
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
= 7 4476
imp 4490 89
all 4491
imp 4492 89
+ 4481 5
= 4494 350
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 3500
imp 4489 4502
* 214 350
s 4504
= 160 4505
imp 4506 89
all 4507
imp 4508 89
* 4505 1
+ 4510 17
= 4511 500
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
= 7 4505
imp 4519 89
all 4520
imp 4521 89
+ 4510 5
= 4523 500
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4530 104
imp 4518 4531
all 4532
= 240 605
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 238 4538
imp 4539 89
= 252 605
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 251 4545
imp 4546 89
imp 4547 104
imp 4540 4548
all 4549
all 4550
spec 264 127 1335
spec 4551 266 4552
spec 4533 5 4553
spec 4503 1 4554
* 1 4476
+ 4556 5
= 350 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4493 4562
imp 4563 89
imp 4564 4501
* 3123 1
+ 4566 5
= 4567 500
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 3127 4572
imp 4573 89
imp 3136 4574
all 4575
= 605 273
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 271 4581
imp 4582 89
= 282 605
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 271 4588
imp 4589 89
imp 4583 4590
all 4591
all 4592
spec 293 127 1335
spec 4593 112 4594
spec 4576 17 4595
spec 4565 5 4596
mp 309 4597 1335
mp 4474 4555 4598
spec 4565 1 4596
mp 321 4600 1335
mp 3942 4599 4601
intro 4602
intro 4603
gen 4604
gen 4605
gen 4606
gen 4607
gen 4608
mp 328 4466 4609
intro 4610
mp 279 1335 4007
intro 4612
dne 4613
mp 271 1335 4614
mp 277 1335 1335
intro 4616
intro 4617
mp 279 1335 4618
intro 4619
dne 4620
spec 4469 1 1335
= 4021 1
= 1 213
refl 127
law 4625
subst 4624 127 273 1335 4626
subst 4623 273 127 4627 4028
mp 283 4622 4628
intro 4629
mp 4471 1335 4630
intro 4631
gen 4632
mp 276 4621 4633
intro 4634
dne 4635
mp 286 4615 4636
intro 4637
intro 4638
gen 4639
gen 4640
gen 4641
gen 4642
mp 294 4611 4643
intro 4644
imp 224 89
all 4646
= 220 4183
+ 1 112
= 2189 4649
= 127 112
imp 4650 4651
= 1357 13
= 213 5
imp 4653 4654
all 4655
spec 46 112 1335
spec 4656 17 4657
spec 4652 219 4658
+ 2925 127
= 4660 1
= 350 1
+ 3620 112
+ 2925 112
= 4663 4664
= 1 17
= 8 112
imp 4667 89
all 4668
imp 4669 89
imp 4670 3500
imp 121 4671
spec 202 5 1335
spec 4672 1 4673
= 374 214
imp 4675 89
all 4676
imp 4677 89
= 212 464
imp 4679 89
all 4680
imp 4681 89
+ 508 112
= 4683 350
+ 3620 127
= 4685 350
imp 4686 187
imp 4684 4687
imp 4682 4688
= 854 855
imp 4690 89
all 4691
imp 4692 89
+ 803 127
= 4694 500
* 464 1
+ 4696 213
= 4697 500
imp 4698 187
imp 4695 4699
imp 4693 4700
all 4701
= 1584 960
imp 4703 89
all 4704
imp 4705 89
+ 856 213
= 4707 605
* 855 1
+ 4709 17
= 4710 605
imp 4711 187
imp 4708 4712
imp 4706 4713
all 4714
all 4715
= 212 1237
imp 4717 89
all 4718
imp 4719 89
+ 961 112
= 4721 648
* 960 1
+ 4723 17
= 4724 648
imp 4725 187
imp 4722 4726
imp 4720 4727
all 4728
all 4729
all 4730
= 220 679
= 223 679
imp 4733 187
imp 4732 4734
imp 218 4735
all 4736
all 4737
all 4738
all 4739
spec 232 213 1335
spec 4740 127 4741
spec 4731 17 4742
spec 4716 112 4743
spec 4702 1 4744
spec 4689 5 4745
mp 4678 4746 1335
mp 224 4747 1335
mp 221 4748 1335
mp 108 4674 4749
= 854 464
imp 4751 89
all 4752
imp 4753 89
= 4660 350
= 4663 350
imp 4756 4670
imp 4755 4757
imp 4754 4758
= 1584 855
imp 4760 89
all 4761
imp 4762 89
+ 803 213
= 4764 500
+ 4696 127
= 4766 500
imp 4767 187
imp 4765 4768
imp 4763 4769
all 4770
+ 855 1
= 4772 960
imp 4773 89
all 4774
imp 4775 89
+ 856 350
= 4777 605
imp 4778 4712
imp 4776 4779
all 4780
all 4781
spec 4731 112 4742
spec 4782 17 4783
spec 4771 5 4784
spec 4759 1 4785
mp 218 4786 1335
mp 221 4787 1335
mp 224 4788 1335
mp 187 4750 4789
refl 5
law 4791
subst 4666 5 1 4790 4792
subst 3501 1 5 4793 3505
refl 4183
law 4795
subst 4665 5 1 4794 4796
= 1 4683
refl 223
law 4799
subst 4798 223 213 1335 4800
subst 4662 223 4183 4797 4801
subst 4661 213 4183 4802 1335
mp 4648 4659 4803
mp 3632 1335 4804
intro 4805
gen 4806
mp 4647 1335 4807
intro 4808
dne 4809
mp 37 1335 4810
intro 4811
gen 4812
mp 243 1335 4813
intro 4814
dne 4815
intro 4816
mp 256 1335 1335
intro 4818
intro 4819
mp 258 1335 4820
intro 4821
dne 4822
mp 256 4817 4823
intro 4824
mp 258 1335 4267
intro 4826
dne 4827
mp 251 4825 4828
intro 4829
mp 259 4830 1335
intro 4831
mp 244 1335 1335
intro 4833
intro 4834
mp 246 1335 4835
intro 4836
dne 4837
mp 244 4832 4838
intro 4839
mp 238 1335 1335
intro 4841
intro 4842
mp 246 1335 4843
intro 4844
dne 4845
mp 238 4840 4846
intro 4847
mp 247 4848 1335
intro 4849
intro 4850
gen 4851
gen 4852
gen 4853
gen 4854
mp 265 4645 4855
intro 4856
s 4660
+ 4858 1
= 4859 4660
imp 4860 89
all 4861
imp 4862 89
spec 172 220 1335
+ 4683 1
= 4865 4660
imp 4866 89
all 4867
imp 4868 89
= 4859 4683
imp 4870 89
all 4871
imp 4872 89
+ 3341 213
s 4874
+ 4875 1
* 464 17
+ 4877 127
= 4876 4878
imp 4879 89
all 4880
imp 4881 89
+ 4878 1
= 4883 5
imp 4884 89
all 4885
imp 4886 89
= 4876 5
imp 4888 89
all 4889
imp 4890 89
imp 4887 4891
imp 4882 4892
* 855 127
+ 4894 350
s 4895
+ 4896 1
= 4897 17
imp 4898 89
all 4899
imp 4900 89
= 4897 5
imp 4902 89
all 4903
imp 4904 89
imp 108 4905
imp 4901 4906
all 4907
s 220
spec 125 4909 1335
spec 4908 223 4910
spec 4893 220 4911
+ 2925 214
+ 4913 1
= 4914 4683
imp 4915 89
all 4916
imp 4917 89
= 4859 4913
imp 4919 89
all 4920
imp 4921 89
+ 3341 464
= 4876 4923
imp 4924 89
all 4925
imp 4926 89
+ 4923 1
= 4928 5
imp 4929 89
all 4930
imp 4931 89
imp 4932 4891
imp 4927 4933
spec 4908 4223 4910
spec 4934 223 4935
+ 2925 211
+ 4937 1
= 4938 4913
imp 4939 89
all 4940
imp 4941 89
= 4859 4937
imp 4943 89
all 4944
imp 4945 89
+ 3341 214
= 4876 4947
imp 4948 89
all 4949
imp 4950 89
+ 4947 1
= 4952 5
imp 4953 89
all 4954
imp 4955 89
imp 4956 4891
imp 4951 4957
+ 219 234
spec 4908 4959 4910
spec 4958 4223 4960
= 4909 4959
= 4858 1
imp 4963 4891
spec 110 4909 1335
spec 4964 4959 4965
= 1 4937
addS 219 112
law 4968
refl 4959
law 4970
subst 4967 4959 4909 4969 4971
mp 4962 4966 4972
mp 4946 4961 4973
+ 2925 1
= 4975 2925
imp 4976 89
all 4977
imp 4978 89
+ 3341 1
= 4980 3341
imp 4981 89
all 4982
imp 4983 89
= 854 5
imp 4985 89
all 4986
imp 4987 89
+ 3341 5
= 4952 4989
imp 4990 89
all 4991
imp 4992 89
imp 4988 4993
imp 4984 4994
+ 4894 1
= 4996 4894
imp 4997 89
all 4998
imp 4999 89
+ 4894 17
+ 5001 1
+ 4894 5
= 5002 5003
imp 5004 89
all 5005
imp 5006 89
imp 108 5007
imp 5000 5008
all 5009
* 960 213
+ 5011 1
= 5012 112
imp 5013 89
all 5014
imp 5015 89
+ 5011 17
+ 5017 1
= 5018 135
imp 5019 89
all 5020
imp 5021 89
imp 108 5022
imp 5016 5023
all 5024
all 5025
spec 144 219 1335
spec 5026 219 5027
spec 5010 234 5028
spec 4995 211 5029
spec 92 219 1335
mp 4979 5030 5031
mp 218 5032 1335
mp 4942 4974 5033
mp 4922 4936 5034
+ 508 1
= 5036 4683
imp 5037 89
all 5038
imp 5039 89
= 4914 508
imp 5041 89
all 5042
imp 5043 89
= 4928 4877
imp 5045 89
all 5046
imp 5047 89
+ 4877 1
= 5049 5
imp 5050 89
all 5051
imp 5052 89
imp 5053 4932
imp 5048 5054
+ 4894 855
+ 5056 1
= 5057 17
imp 5058 89
all 5059
imp 5060 89
= 5057 5
imp 5062 89
all 5063
imp 5064 89
imp 108 5065
imp 5061 5066
all 5067
spec 125 4223 1335
spec 5068 222 5069
spec 5055 223 5070
* 214 159
+ 5072 1
= 5073 508
imp 5074 89
all 5075
imp 5076 89
= 4914 5072
imp 5078 89
all 5079
imp 5080 89
* 464 234
= 4928 5082
imp 5083 89
all 5084
imp 5085 89
+ 5082 1
= 5087 5
imp 5088 89
all 5089
imp 5090 89
imp 5091 4932
imp 5086 5092
spec 5068 4219 5069
spec 5093 222 5094
= 4223 4219
= 4913 1
imp 5097 4932
spec 110 4223 1335
spec 5098 4219 5099
= 1 5072
mulS 211 5
law 5102
refl 4219
law 5104
subst 5101 4219 4223 5103 5105
mp 5096 5100 5106
mp 5081 5095 5107
= 5087 803
imp 5109 89
all 5110
imp 5111 89
imp 3168 5112
imp 3340 5113
= 4772 855
imp 5115 89
all 5116
imp 5117 89
* 855 17
+ 5119 1
= 5120 856
imp 5121 89
all 5122
imp 5123 89
imp 108 5124
imp 5118 5125
all 5126
= 2573 112
imp 5128 89
all 5129
imp 5130 89
* 960 17
+ 5132 1
= 5133 148
imp 5134 89
all 5135
imp 5136 89
imp 108 5137
imp 5131 5138
all 5139
all 5140
spec 157 211 1335
spec 5141 211 5142
spec 5127 6 5143
spec 5114 1 5144
mp 3336 5145 3374
mp 195 5146 1335
mp 5077 5108 5147
mp 5044 5071 5148
= 223 223
spec 5038 17 1335
mp 5150 5151 4800
intro 5152
mp 5040 5149 5153
mp 4918 5035 5154
mp 4873 4912 5155
= 223 220
= 4683 1
imp 5158 4887
spec 110 223 1335
spec 5159 220 5160
= 1 4660
refl 220
law 5163
subst 5162 220 213 1335 5164
subst 5158 213 220 5165 1335
mp 5157 5161 5166
mp 4869 5156 5167
mp 4863 4864 5168
intro 5169
imp 187 89
spec 209 1 1335
spec 208 5 5172
mp 5171 5173 1335
mp 195 5170 5174
intro 5175
dne 5176
intro 5177
intro 5178
intro 5179
gen 5180
gen 5181
gen 5182
gen 5183
gen 5184
gen 5185
mp 233 4857 5186
intro 5187
imp 3501 89
spec 198 1 1335
spec 197 5 5190
imp 121 89
imp 5192 4670
spec 189 5 1335
spec 5193 1 5194
mp 183 5195 1335
mp 187 5191 5196
imp 3500 121
spec 110 5 1335
spec 5198 1 5199
subst 3501 1 5 1335 3505
mp 104 5200 5201
mp 108 1335 5202
intro 5203
mp 5189 5197 5204
intro 5205
gen 5206
gen 5207
mp 210 5188 5208
intro 5209
= 160 17
imp 5211 89
all 5212
imp 5213 89
spec 172 5 1335
= 374 17
imp 5216 89
all 5217
imp 5218 89
imp 108 3168
imp 5219 5220
spec 3181 1 3182
spec 5221 5 5222
imp 3500 89
imp 5224 3168
imp 121 5225
spec 198 5 1335
spec 5226 1 5227
mp 108 5228 1335
mp 191 5229 1335
mp 195 5223 5230
mp 187 5231 1335
mp 5214 5215 5232
intro 5233
dne 5234
intro 5235
intro 5236
gen 5237
gen 5238
mp 203 5210 5239
intro 5240
spec 181 1 1335
mp 175 5242 1335
= 212 112
imp 5244 89
all 5245
imp 5246 89
spec 5245 1 1335
+ 211 5
= 5249 1
= 1 133
refl 135
law 5252
subst 5251 135 17 1335 5253
subst 2626 17 135 5254 2816
= 5249 128
subst 4666 5 176 1335 4792
+ 51 4649
+ 112 176
+ 127 6
= 1 5260
= 5260 1
+ 112 435
+ 127 2799
= 5264 1
+ 51 113
+ 127 5
+ 51 5267
= 5268 435
spec 2190 1 2191
refl 5266
law 5271
subst 5269 113 4649 5270 5272
spec 2107 1 2113
subst 5265 5266 5258 5273 5274
= 5260 128
= 6 1
+ 1 51
spec 15 1 1335
spec 14 51 5279
+ 5 51
= 1 5281
= 5281 1
+ 1 0
s 5284
+ 5 0
s 5286
= 5287 176
add0 1
law 5289
refl 5285
law 5291
subst 5288 5284 1 5290 5292
addS 1 0
law 5294
subst 5283 5285 176 5293 5295
refl 5278
law 5297
subst 5282 5278 176 5296 5298
subst 5277 5278 435 5280 5299
refl 5259
law 5301
subst 5276 176 435 5300 5302
subst 5262 5263 5258 5275 5303
subst 5261 5259 5258 5304 5302
+ 2164 1
+ 1354 5
= 5307 1
+ 1354 1
= 5309 2106
+ 2799 1
+ 51 8
= 5311 5312
all 5313
spec 23 51 1335
spec 5314 112 5315
spec 5310 1 5316
subst 5308 5266 5258 5273 5317
= 5249 13
refl 374
law 5320
subst 5319 234 2164 2209 5321
subst 5250 5306 5258 5318 5322
subst 5250 5258 5259 5305 5323
subst 5256 176 5 5257 5324
subst 5250 135 17 5255 5325
mp 5216 5248 5326
intro 5327
mp 5247 1335 5328
intro 5329
gen 5330
mp 179 5243 5331
intro 5332
dne 5333
mp 5219 1335 5334
intro 5335
= 112 113
subst 3501 1 0 1335 3505
= 1 2195
+ 17 0
add0 17
law 5341
refl 5340
law 5343
subst 5339 5340 17 5342 5344
subst 5337 0 1 5338 5345
subst 1609 25 5 1335 5346
mp 37 1335 5347
intro 5348
dne 5349
mp 5219 1335 5350
intro 5351
mp 175 5336 5352
intro 5353
dne 5354
mp 5219 1335 5355
intro 5356
gen 5357
mp 107 1335 5358
intro 5359
dne 5360
intro 5361
intro 5362
gen 5363
gen 5364
mp 199 5241 5365
intro 5366
imp 195 89
= 8 159
imp 5369 89
all 5370
imp 5371 89
imp 5368 5372
all 5373
imp 189 5374
all 5375
imp 97 89
= 8 0
imp 5378 89
all 5379
imp 5380 89
imp 5377 5381
all 5382
ind 189
mp 97 1335 4287
intro 5385
dne 5386
intro 5387
gen 5388
mp 5383 5384 5389
= 25 234
imp 5391 89
all 5392
imp 5393 89
= 8 211
imp 5395 89
all 5396
imp 5397 89
spec 166 1 1335
spec 165 17 5399
= 128 5
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
= 8 127
imp 5406 89
all 5407
imp 5408 89
imp 5405 5409
spec 5410 1 1335
= 212 6
imp 5412 89
all 5413
imp 5414 89
imp 5404 5415
spec 166 17 1335
spec 5416 1 5417
mp 121 5418 1335
subst 3178 176 5 5257 5419
mp 5219 1335 5420
intro 5421
mp 5192 5411 5422
mp 4670 5400 5423
subst 5398 176 5 5257 5424
mp 5394 1335 5425
intro 5426
gen 5427
mp 179 5243 5428
intro 5429
dne 5430
mp 5372 1335 5431
intro 5432
= 8 234
imp 5434 89
all 5435
imp 5436 89
spec 97 6 1335
subst 5437 0 1 5338 5438
mp 5372 1335 5439
intro 5440
mp 175 5433 5441
intro 5442
dne 5443
intro 5444
gen 5445
intro 5446
gen 5447
mp 5376 5390 5448
mp 190 5367 5449
intro 5450
= 176 0
imp 5452 89
= 6 176
imp 5454 89
all 5455
imp 5456 89
imp 5453 5457
imp 181 5458
all 5459
= 0 0
imp 5461 89
= 0 176
imp 5463 89
all 5464
imp 5465 89
imp 5462 5466
ind 181
refl 0
law 5469
mp 5461 1335 5470
intro 5471
dne 5472
intro 5473
mp 5467 5468 5474
= 176 176
spec 5455 1 1335
refl 176
law 5478
mp 5476 5477 5479
intro 5480
intro 5481
intro 5482
gen 5483
mp 5460 5475 5484
mp 182 5451 5485
intro 5486
nz 1
law 5488
+ 5 176
= 5490 5286
+ 1 6
= 5492 5284
= 6 0
imp 5493 5494
+ 1 159
= 5496 13
= 159 5
imp 5497 5498
all 5499
spec 46 176 1335
spec 5500 0 5501
spec 5495 5 5502
+ 17 6
= 5504 1
+ 159 5
= 5506 1
= 1 5340
add0 5
law 5509
refl 5286
law 5511
subst 5508 5286 5 5510 5512
subst 5507 5 5286 5513 1335
+ 51 13
= 1 5506
+ 51 17
+ 5517 5
= 5518 1
+ 51 18
= 5520 435
= 25 42
spec 15 5 1335
spec 5522 1 5523
refl 5312
law 5525
subst 5521 8 13 5524 5526
+ 5517 1
+ 51 25
= 5528 5529
spec 5314 5 5315
spec 5530 1 5531
subst 5519 5312 5515 5527 5532
= 5506 13
spec 5522 51 5523
+ 17 51
= 1 5536
= 5536 1
s 5340
= 5539 176
refl 5287
law 5541
subst 5540 5286 5 5510 5542
addS 5 0
law 5544
subst 5538 5287 6 5543 5545
refl 5281
law 5547
subst 5537 5281 6 5546 5548
subst 4163 5281 2799 5535 5549
refl 7
law 5551
subst 5534 6 2799 5550 5552
subst 5507 5311 5515 5533 5553
subst 5516 7 5515 5554 5552
+ 5 435
+ 17 2799
= 5557 1
+ 17 435
= 5559 5529
+ 112 8
+ 5 113
= 5561 5562
all 5563
spec 34 5 1335
spec 5564 51 5565
spec 5560 1 5566
subst 5558 5312 5515 5527 5567
= 5504 25
refl 5490
law 5570
subst 5569 176 435 5300 5571
subst 5505 5556 5515 5568 5572
subst 5505 5515 7 5555 5573
subst 5505 7 5286 5514 5574
mp 5491 5503 5575
mp 5452 5489 5576
mp 89 1335 5577
intro 5578
gen 5579
mp 170 1335 5580
intro 5581
dne 5582
intro 5583
gen 5584
mp 173 5487 5585
intro 5586
= 374 159
imp 5588 89
all 5589
imp 5590 89
spec 5589 1 1335
+ 234 5
= 5593 176
= 1 135
refl 25
law 5596
subst 5595 25 5 1335 5597
subst 4666 5 25 5598 4792
= 5593 1
+ 51 42
s 25
s 135
= 1 5603
= 5603 1
+ 42 51
+ 5 112
+ 5607 51
= 5608 1
+ 1 5517
= 5556 5312
spec 34 1 1335
spec 33 51 5612
spec 5611 17 5613
+ 1 5536
+ 5 2188
= 5616 8
= 113 4649
spec 15 17 1335
spec 5618 51 5619
refl 5615
law 5621
subst 5617 5536 5517 5620 5622
+ 5607 1
= 5624 5562
spec 23 1 1335
spec 22 17 5626
spec 5625 51 5627
subst 5609 5615 5610 5623 5628
subst 5609 5610 5601 5614 5629
s 42
= 1 5608
+ 42 0
s 5633
+ 5607 0
s 5635
= 5636 176
add0 42
law 5638
refl 5634
law 5640
subst 5637 5633 42 5639 5641
addS 42 0
law 5643
subst 5609 5634 5631 5642 5644
refl 5606
law 5646
subst 5632 5606 5631 5645 5647
= 5603 176
spec 5618 1 5619
refl 5602
law 5651
subst 5649 25 42 5650 5652
subst 5605 5631 5606 5648 5653
subst 5605 5606 5601 5630 5654
subst 5604 5602 5601 5655 5652
+ 2164 5
= 5657 1
+ 51 135
= 5659 435
refl 5529
law 5661
subst 5660 25 42 5650 5662
= 5306 5266
spec 5314 17 5315
spec 5664 1 5665
subst 5658 5529 5601 5663 5666
= 5593 13
= 234 1
= 1 2188
= 2188 1
= 2196 176
refl 5539
law 5673
subst 5672 5340 17 5342 5674
addS 17 0
law 5676
subst 5671 5539 159 5675 5677
refl 5536
law 5679
subst 5670 5536 159 5678 5680
subst 5669 5536 5517 5620 5681
refl 160
law 5683
subst 5668 159 5517 5682 5684
subst 5600 5528 5601 5667 5685
subst 5600 5601 5602 5656 5686
subst 5594 25 5 5599 5687
mp 161 5592 5688
intro 5689
mp 5591 1335 5690
intro 5691
gen 5692
mp 107 1335 5693
intro 5694
dne 5695
intro 5696
gen 5697
gen 5698
mp 167 5587 5699
intro 5700
= 1895 146
imp 5702 89
all 5703
imp 5704 89
= 2218 1894
imp 5706 89
all 5707
imp 5708 89
* 5 112
+ 5710 2747
+ 1894 5711
= 5712 146
spec 5707 5711 1335
* 17 127
+ 5715 64
+ 2217 5716
= 5717 636
+ 350 17
= 1 5719
refl 2129
law 5721
subst 5720 2129 127 1335 5722
subst 4624 127 2129 5723 4626
* 5719 5
+ 5715 5725
+ 2217 5726
* 5719 1
= 5727 5728
= 1 5267
refl 113
law 5731
subst 5730 113 17 1335 5732
subst 2626 17 113 5733 2816
= 5727 1
* 112 213
+ 5710 5736
+ 1755 5737
+ 64 5738
* 2129 113
* 5719 5267
= 1 5741
= 5741 1
+ 5 213
* 5744 4649
+ 17 350
+ 5 127
* 5746 5747
= 5748 1
+ 64 5710
+ 1755 5736
+ 5750 5751
* 5 17
+ 5753 5715
* 127 350
+ 351 5755
+ 5754 5756
= 5757 1
+ 5710 5751
+ 64 5759
+ 5715 5756
+ 5753 5761
+ 5753 1
= 5762 5763
+ 351 1
+ 5715 5765
+ 5715 1
+ 351 5767
= 5766 5768
+ 5736 8
+ 5736 1
+ 5 5771
= 5770 5772
all 5773
spec 34 5710 1335
spec 5774 1755 5775
spec 5769 5736 5776
refl 5760
law 5778
subst 5764 5759 5738 5777 5779
+ 5754 1
+ 5753 5767
= 5781 5782
* 17 112
+ 5784 5
+ 5785 1
+ 5784 8
= 5786 5787
all 5788
spec 23 64 1335
spec 5789 5710 5790
spec 5783 5751 5791
subst 5758 5760 5739 5780 5792
* 5 4649
* 213 4649
+ 5794 5795
* 17 5747
* 350 5747
+ 5797 5798
= 5799 1
+ 5750 5795
+ 5754 5798
= 5802 5781
= 5798 1
+ 2767 1894
* 350 5
+ 5806 2217
= 5807 1
+ 1755 1894
+ 351 2217
= 5810 5765
spec 2298 112 2299
refl 5809
law 5813
subst 5811 1894 5736 5812 5814
+ 1 2217
= 5807 5816
spec 2298 1 2299
refl 5805
law 5819
subst 5817 2767 1755 5818 5820
subst 5808 5809 5751 5815 5821
* 350 8
+ 5806 2287
= 5823 5824
* 500 8
+ 2309 2748
= 5826 5827
all 5828
spec 74 213 1335
spec 5829 1 5830
spec 5825 112 5831
subst 5804 5805 5751 5822 5832
refl 5801
law 5834
subst 5803 5795 5751 5833 5835
+ 1 5798
= 5799 5837
= 5797 1
+ 59 5710
+ 69 5715
+ 1 5715
= 5841 5842
* 1 17
= 70 5844
spec 66 5 1335
spec 5845 1 5846
refl 5840
law 5848
subst 5843 59 64 5847 5849
* 112 8
+ 148 1681
= 5851 5852
all 5853
spec 74 5 1335
spec 5854 1 5855
spec 72 112 5856
subst 5839 5840 5750 5850 5857
refl 5796
law 5859
subst 5838 5794 5750 5858 5860
subst 5800 5801 5752 5836 5861
* 5746 1
+ 70 2287
= 5863 5864
* 135 1
+ 1681 59
= 5866 5867
all 5868
spec 80 5 1335
spec 5869 213 5870
spec 5865 4649 5871
subst 5749 5796 5752 5862 5872
subst 5749 5752 5739 5793 5873
* 5744 113
* 5746 5267
= 5876 5863
refl 5875
law 5878
subst 5877 113 4649 5270 5879
* 1 5267
= 5741 5881
+ 1 350
= 2679 5883
spec 15 213 1335
spec 5884 5 5885
refl 5740
law 5887
subst 5882 2129 5744 5886 5888
subst 5743 5875 5745 5880 5889
subst 5743 5745 5739 5874 5890
subst 5742 5740 5739 5891 5888
+ 1755 5710
+ 64 5893
+ 5736 5894
+ 351 5715
+ 5753 5896
+ 5755 5897
= 5898 1
+ 5736 5893
+ 64 5900
+ 5755 5896
+ 5753 5902
= 5903 5763
= 5902 1
+ 5736 5710
+ 1755 5906
+ 5755 5715
+ 351 5908
= 5909 5765
+ 5755 1
+ 1 5755
= 5911 5912
spec 15 5736 1335
spec 5913 5710 5914
refl 5907
law 5916
subst 5910 5906 5737 5915 5917
+ 5755 5765
+ 351 5911
= 5919 5920
* 213 500
+ 5922 8
+ 5922 1
+ 5 5924
= 5923 5925
all 5926
spec 34 5736 1335
spec 5927 1755 5928
spec 5921 5710 5929
subst 5905 5907 5738 5918 5930
refl 5901
law 5932
subst 5904 5900 5738 5931 5933
+ 5755 5763
+ 5753 5911
= 5935 5936
spec 5927 64 5928
spec 5937 5893 5938
subst 5899 5901 5739 5934 5939
* 2129 1
+ 5710 5941
+ 5736 5942
+ 5755 5726
= 5944 5911
= 5726 1
+ 64 1755
+ 5710 5947
+ 5753 351
+ 5715 5949
= 5950 1
+ 5710 1755
+ 64 5952
+ 5715 351
+ 5753 5954
= 5955 5763
= 5767 5842
spec 15 5710 1335
spec 5957 1755 5958
refl 5953
law 5960
subst 5956 5952 5893 5959 5961
+ 5715 5763
= 5963 5782
spec 5774 64 5775
spec 5964 1755 5965
subst 5951 5953 5894 5962 5966
= 5726 5767
= 5725 1
* 5744 1
* 5746 5
= 5971 1
+ 59 2767
+ 69 5806
= 5974 1
+ 64 2767
+ 5753 5806
= 5977 5763
refl 5976
law 5979
subst 5978 2767 1755 5818 5980
+ 1 5806
= 5974 5982
refl 5973
law 5984
subst 5983 59 64 5847 5985
subst 5975 5976 5947 5981 5986
spec 5865 1 5871
subst 5972 5973 5947 5987 5988
= 5725 64
refl 5941
law 5991
subst 5990 2129 5744 5886 5992
subst 5969 5970 5947 5989 5993
refl 5942
law 5995
subst 5968 5941 5947 5994 5996
subst 5946 5948 5894 5967 5997
refl 5943
law 5999
subst 5945 5942 5894 5998 6000
+ 1 5726
= 5727 6002
+ 1894 5942
refl 6004
law 6005
subst 6003 1894 5736 5812 6006
subst 5735 5943 5895 6001 6007
subst 5735 5895 5739 5940 6008
subst 5735 5739 5740 5892 6009
subst 5729 113 17 5734 6010
subst 5718 2129 127 5724 6011
mp 5713 5714 6012
intro 6013
mp 5709 1335 6014
intro 6015
gen 6016
mp 116 1335 6017
intro 6018
dne 6019
mp 5705 1335 6020
intro 6021
gen 6022
mp 131 1335 6023
intro 6024
dne 6025
intro 6026
intro 6027
gen 6028
gen 6029
gen 6030
gen 6031
mp 158 5701 6032
intro 6033
+ 213 112
+ 6035 1
= 6036 133
imp 6037 89
all 6038
imp 6039 89
+ 350 127
+ 6041 1
= 6042 6035
imp 6043 89
all 6044
imp 6045 89
+ 6035 8
= 6047 133
spec 6044 8 1335
+ 6041 18
= 6050 4649
+ 5719 1
= 6050 6052
= 6050 1
+ 112 213
+ 5 6055
+ 1 6056
+ 2129 113
+ 5719 5267
= 1 6059
= 6059 1
+ 5744 4649
+ 5746 5747
= 6063 1
+ 1 6055
+ 5 6065
spec 5564 1 5565
spec 32 6055 6067
+ 213 4649
+ 5 6069
+ 350 5747
+ 17 6071
= 6072 25
= 6071 1
+ 1 6035
+ 5 6041
= 6076 8
spec 5884 112 5885
refl 6075
law 6079
subst 6077 6035 6055 6078 6080
+ 500 8
+ 5 2118
= 6082 6083
all 6084
spec 34 213 1335
spec 6085 1 6086
spec 2681 112 6087
subst 6074 6075 6065 6081 6088
refl 6070
law 6090
subst 6073 6069 6065 6089 6091
+ 5746 1
+ 17 2679
= 6093 6094
+ 135 1
= 6096 5561
all 6097
spec 23 5 1335
spec 6098 213 6099
spec 6095 4649 6100
subst 6064 6070 6066 6092 6101
subst 6064 6066 6057 6068 6102
+ 5744 113
+ 5746 5267
= 6105 6093
refl 6104
law 6107
subst 6106 113 4649 5270 6108
+ 1 5267
= 6059 6110
refl 6058
law 6112
subst 6111 2129 5744 5886 6113
subst 6061 6104 6062 6109 6114
subst 6061 6062 6057 6103 6115
subst 6060 6058 6057 6116 6113
+ 6055 13
+ 127 350
+ 5 17
+ 6119 6120
= 6121 1
+ 1 5744
+ 112 6123
+ 5 5746
+ 127 6125
= 6126 1
+ 112 5744
+ 1 6128
+ 127 5746
+ 5 6130
= 6131 8
+ 127 25
+ 17 128
= 6133 6134
spec 2111 5 2112
spec 6135 213 6136
refl 6129
law 6138
subst 6132 6128 6056 6137 6139
+ 127 8
+ 5 128
= 6141 6142
spec 2111 1 2112
spec 6143 5744 6144
subst 6127 6129 6057 6140 6145
+ 213 13
+ 112 6147
+ 350 6120
+ 127 6149
= 6150 128
= 6149 1
+ 1 2129
+ 5 5719
= 6154 8
refl 6153
law 6156
subst 6155 2129 5744 5886 6157
spec 2681 5 6087
subst 6152 6153 6123 6158 6159
refl 6148
law 6161
subst 6151 6147 6123 6160 6162
+ 6119 1
+ 127 2679
= 6164 6165
spec 2132 213 2133
spec 6166 13 6167
subst 6122 6148 6124 6163 6168
subst 6122 6124 6057 6146 6169
+ 6055 8
+ 6119 18
= 6172 6164
refl 6171
law 6174
subst 6173 8 13 5524 6175
+ 1 18
= 6050 6177
refl 6047
law 6179
subst 6178 6035 6055 6078 6180
subst 6054 6171 6118 6176 6181
subst 6054 6118 6057 6170 6182
subst 6054 6057 6058 6117 6183
subst 6053 113 17 5734 6184
subst 6051 2129 127 5724 6185
mp 6048 6049 6186
intro 6187
mp 6046 1335 6188
intro 6189
gen 6190
mp 116 1335 6191
intro 6192
dne 6193
mp 6040 1335 6194
intro 6195
gen 6196
mp 131 1335 6197
intro 6198
dne 6199
intro 6200
intro 6201
gen 6202
gen 6203
gen 6204
gen 6205
mp 145 6034 6206
intro 6207
= 128 17
imp 6209 89
all 6210
imp 6211 89
= 717 112
imp 6213 89
all 6214
imp 6215 89
= 6141 17
spec 6214 8 1335
+ 213 18
= 6219 1
= 6219 13
= 1 127
+ 213 17
= 1 6223
refl 5267
law 6225
subst 6224 5267 112 1335 6226
refl 112
law 6228
subst 6222 112 5267 6227 6229
+ 1 5747
+ 5267 1
+ 6223 5
= 1 6233
= 6233 1
+ 5747 1
+ 17 213
+ 6237 5
= 6238 1
+ 5 2189
spec 32 127 6067
+ 17 2129
= 6242 25
spec 1358 1 1359
refl 6142
law 6245
subst 6243 128 2189 6244 6246
+ 6237 1
+ 17 717
= 6248 6249
spec 6098 127 6099
spec 6250 1 6251
subst 6239 6142 6240 6247 6252
subst 6239 6240 6231 6241 6253
= 6233 13
spec 1358 5 1359
refl 6232
law 6257
subst 6255 5267 5747 6256 6258
subst 6235 6236 6231 6254 6259
subst 6234 6232 6231 6260 6258
+ 127 13
+ 213 6120
= 6263 1
+ 5 6223
= 6265 8
refl 6110
law 6267
subst 6266 5267 5747 6256 6268
spec 2682 1 2683
spec 2110 5 6270
subst 6264 6110 6231 6269 6271
= 6219 717
refl 6141
law 6274
subst 6273 8 13 5524 6275
subst 6220 6262 6231 6272 6276
subst 6220 6231 6232 6261 6277
subst 6221 5267 112 6230 6278
subst 6220 113 17 5734 6279
mp 6217 6218 6280
intro 6281
mp 6216 1335 6282
intro 6283
gen 6284
mp 116 1335 6285
intro 6286
dne 6287
mp 6212 1335 6288
intro 6289
gen 6290
mp 116 1335 6291
intro 6292
dne 6293
intro 6294
intro 6295
gen 6296
gen 6297
gen 6298
mp 126 6208 6299
intro 6300
= 5286 1
spec 106 0 1335
= 5340 1
subst 6304 5 1 1335 5510
mp 6302 6303 6305
intro 6306
intro 6307
gen 6308
gen 6309
mp 111 6301 6310
intro 6311
= 5278 176
spec 100 51 1335
= 1 6
subst 6315 176 435 5300 5479
subst 5283 435 176 6316 5280
mp 6313 6314 6317
intro 6318
gen 6319
mp 103 6312 6320
intro 6321
spec 95 1 1335
spec 3 1 1335
mp 3 6323 6324
intro 6325
gen 6326
mp 98 6322 6327
intro 6328
= 5284 1
spec 90 0 1335
mp 6330 6331 5290
intro 6332
gen 6333
mp 93 6329 6334
intro 6335
* 69 176
* 5 176
* 17 6338
= 6337 6339
imp 84 6340
all 6341
* 59 0
* 1 0
* 5 6344
= 6343 6345
ind 84
* 69 0
= 6348 1
= 0 1
* 5 0
* 17 0
= 6352 70
= 1 6351
mul0 1
law 6355
refl 6344
law 6357
subst 6354 6344 0 6356 6358
refl 6351
law 6360
subst 6353 0 6344 6359 6361
= 1 6352
mul0 5
law 6364
subst 6363 6351 0 6365 6361
subst 6350 6351 6345 6362 6366
mul0 59
law 6368
subst 6349 0 6345 6367 6369
mp 6346 6347 6370
* 1540 6
= 6372 1
+ 82 69
* 1540 5
+ 6375 1540
= 6376 1
+ 83 69
* 112 69
+ 6379 1540
= 6380 1
+ 59 5
* 17 6382
+ 69 17
* 112 6384
= 6385 1681
* 17 6
= 1 6387
mulS 5 1
law 6389
refl 6338
law 6391
subst 6388 6338 6382 6390 6392
refl 6383
law 6394
subst 6386 6382 6338 6393 6395
= 1 6385
+ 69 1
* 112 6398
+ 6379 1681
= 6399 6400
* 127 8
* 127 5
+ 6403 2747
= 6402 6404
all 6405
spec 74 17 1335
spec 6406 59 6407
spec 6401 5 6408
subst 6397 6383 6378 6409 6395
subst 6381 6383 6339 6396 6410
+ 1 1540
= 6376 6412
refl 6374
law 6414
subst 6413 82 83 1335 6415
subst 6377 6378 6339 6411 6416
mulS 69 1
law 6418
subst 6373 6374 6339 6417 6419
intro 6420
gen 6421
mp 6342 6371 6422
gen 6423
gen 6424
mp 87 6336 6425
intro 6426
+ 112 17
* 6428 5
= 6429 1
* 1 18
* 5 6428
= 6432 1
+ 5844 64
+ 5710 5753
= 6435 1
+ 70 64
+ 148 5753
+ 148 1
= 6438 6439
spec 66 1 1335
spec 65 5 6441
refl 6437
law 6443
subst 6440 64 59 6442 6444
+ 1 5753
= 6435 6446
spec 65 17 6441
refl 6434
law 6449
subst 6447 5844 70 6448 6450
subst 6436 6437 77 6445 6451
* 5 113
+ 5710 59
= 6453 6454
spec 73 17 2650
spec 6455 5 6456
subst 6433 6434 77 6452 6457
* 6428 1
* 1 6428
= 6459 6460
spec 66 18 1335
spec 6461 1 6462
subst 6430 6431 77 6458 6463
gen 6464
gen 6465
gen 6466
mp 81 6427 6467
intro 6468
* 17 5490
* 17 176
+ 69 6471
= 6470 6472
imp 72 6473
all 6474
* 5 5284
+ 59 6351
= 6476 6477
ind 72
* 17 5286
= 6480 1
+ 59 0
+ 69 0
= 6483 6398
refl 6482
law 6485
subst 6484 0 6351 6366 6486
= 1 6483
add0 59
law 6489
subst 6488 6482 59 6490 6486
subst 1552 6482 6477 6487 6491
= 6480 70
refl 6476
law 6494
subst 6493 5284 1 5290 6495
subst 6481 59 6477 6492 6496
mp 6478 6479 6497
* 112 5504
= 6499 1
* 17 9
s 18
* 112 6502
= 6503 1
+ 68 17
* 112 18
+ 6506 112
= 6507 1
+ 71 17
+ 1540 148
+ 6510 112
= 6511 1
+ 70 17
+ 69 6513
+ 148 112
+ 1540 6515
= 6516 1541
* 112 6
= 1 6518
mulS 17 1
law 6520
refl 6471
law 6522
subst 6519 6471 6513 6521 6523
refl 6514
law 6525
subst 6517 6513 6471 6524 6526
+ 6510 1
+ 1540 6439
= 6528 6529
+ 926 5
+ 6531 1
+ 926 8
= 6532 6533
all 6534
spec 23 69 1335
spec 6535 70 6536
spec 6530 17 6537
subst 6512 6514 6472 6527 6538
= 6507 4649
refl 6505
law 6541
subst 6540 68 71 1335 6542
subst 6508 6509 6472 6539 6543
mulS 17 8
law 6545
subst 6504 6505 6472 6544 6546
= 6499 1681
addS 5 1
law 6549
refl 6470
law 6551
subst 6548 5490 9 6550 6552
subst 6500 6501 6472 6547 6553
intro 6554
gen 6555
mp 6475 6498 6556
gen 6557
gen 6558
mp 75 6469 6559
intro 6560
= 6338 3929
imp 65 6562
all 6563
= 6344 48
ind 65
= 6351 1
* 0 5
= 1 6568
spec 49 1 1335
refl 48
law 6571
subst 6569 48 0 6570 6572
subst 6567 0 48 6573 6356
mp 6565 6566 6574
= 6387 1
= 6384 1
+ 64 5
* 6 17
= 1 6579
spec 62 1 1335
spec 61 5 6581
refl 3929
law 6583
subst 6580 3929 6578 6582 6584
= 6384 42
refl 6382
law 6587
subst 6586 59 64 1335 6588
subst 6577 6578 3929 6585 6589
subst 6576 6382 3929 6590 6390
intro 6591
gen 6592
mp 6564 6575 6593
gen 6594
mp 67 6561 6595
intro 6596
* 6 176
+ 6338 176
= 6598 6599
imp 61 6600
all 6601
+ 6344 0
= 4088 6603
ind 61
= 4092 1
+ 6351 0
= 1 6607
add0 6344
law 6609
refl 6603
law 6611
subst 6608 6603 6344 6610 6612
subst 6350 6344 6603 6613 6359
subst 6606 0 6603 6614 4096
mp 6604 6605 6615
* 159 6
= 6617 1
+ 403 159
= 6619 1
+ 60 6
+ 69 5
+ 6622 159
= 6623 1
+ 60 5
s 6625
+ 6622 17
s 6627
= 6628 1
+ 6382 1
s 6630
+ 6384 5
s 6632
= 6633 1
+ 6382 176
+ 6384 6
= 6636 5492
refl 6635
law 6638
subst 6637 6382 6338 6393 6639
= 1 6636
addS 6382 1
law 6642
subst 6641 6635 6631 6643 6639
subst 6634 6635 6599 6640 6644
= 6628 176
+ 6622 1
+ 6398 5
= 6647 6648
+ 1540 5
+ 6650 1
+ 1541 5
= 6651 6652
all 6653
spec 29 59 1335
spec 6654 1 6655
spec 6649 5 6656
refl 6626
law 6658
subst 6646 6625 6630 6657 6659
subst 6629 6631 6599 6645 6660
addS 60 5
law 6662
subst 6624 6626 6599 6661 6663
= 6619 5496
subst 6665 58 60 1335 4238
subst 6620 6621 6599 6664 6666
mulS 6 1
law 6668
subst 6618 4236 6599 6667 6669
intro 6670
gen 6671
mp 6602 6616 6672
gen 6673
mp 63 6597 6674
intro 6675
* 51 176
= 6677 176
imp 56 6678
all 6679
* 51 0
= 6681 0
ind 56
mul0 51
law 6684
mp 6682 6683 6685
* 51 6
= 6687 1
+ 55 51
+ 331 51
= 6690 1
+ 55 0
s 6692
+ 331 0
s 6694
= 6695 1
s 55
= 332 176
refl 6697
law 6699
subst 6698 55 1 1335 6700
= 6695 176
add0 55
law 6703
refl 6693
law 6705
subst 6702 6692 55 6704 6706
subst 6696 6697 176 6701 6707
addS 55 0
law 6709
subst 6691 6693 176 6708 6710
mulS 51 1
law 6712
subst 6688 6689 176 6711 6713
intro 6714
gen 6715
mp 6680 6686 6716
mp 57 6676 6717
intro 6718
= 2640 1
+ 6344 1
+ 6351 5
= 6722 1
= 6722 13
refl 6721
law 6725
subst 6724 6344 0 6356 6726
subst 6723 2 1 6324 6727
mulS 1 0
law 6729
subst 6720 6721 1 6728 6730
gen 6731
mp 54 6719 6732
intro 6733
* 0 176
= 6735 0
imp 49 6736
all 6737
* 0 0
= 6739 0
ind 49
mul0 0
law 6742
mp 6740 6741 6743
* 0 6
= 6745 1
+ 48 0
+ 6568 0
= 6748 1
add0 48
law 6750
subst 6749 48 0 1335 6751
mulS 0 1
law 6753
subst 6746 6747 0 6752 6754
intro 6755
gen 6756
mp 6738 6744 6757
mp 50 6734 6758
intro 6759
= 113 25
imp 6761 3632
= 128 8
= 127 5
imp 6763 6764
all 6765
spec 40 17 1335
spec 6766 5 6767
spec 6762 1 6768
= 135 1
= 5607 1
spec 14 5 5279
subst 6771 13 8 6772 1335
subst 6770 42 8 6773 5650
mp 36 6769 6774
intro 6775
gen 6776
gen 6777
gen 6778
mp 47 6760 6779
intro 6780
+ 17 176
= 6782 5490
imp 6783 37
imp 38 6784
all 6785
= 5286 5284
imp 6787 104
ind 38
subst 6304 5284 1 5290 1335
subst 3500 5286 1 6790 5513
intro 6791
mp 6788 6789 6792
= 5602 9
inj 25 8
law 6795
+ 112 6
= 6797 1
subst 6798 5490 9 6550 1335
= 1 6797
addS 17 1
law 6801
refl 6782
law 6803
subst 6800 6782 5602 6802 6804
subst 5605 6782 9 6799 6805
mp 6794 6796 6806
mp 36 1335 6807
intro 6808
intro 6809
gen 6810
mp 6786 6793 6811
gen 6812
gen 6813
mp 41 6781 6814
intro 6815
+ 112 18
= 6817 1
+ 6428 5
= 6819 1
+ 6120 1
+ 17 112
+ 6822 1
+ 17 113
= 6823 6824
spec 6098 17 6099
spec 6825 1 6826
= 6819 13
spec 5618 5 5619
refl 19
law 6830
subst 6828 18 6120 6829 6831
subst 6820 6821 31 6827 6832
= 1 6819
+ 6428 1
+ 112 25
= 6835 6836
= 6232 6141
all 6838
spec 23 17 1335
spec 6839 5 6840
spec 6837 1 6841
subst 6834 19 20 6842 6831
subst 6818 19 31 6833 6843
gen 6844
gen 6845
gen 6846
mp 35 6816 6847
intro 6848
+ 17 13
+ 135 17
= 1 6851
spec 6839 1 6840
spec 6097 5 6853
refl 26
law 6855
subst 6852 26 6850 6854 6856
= 6817 113
refl 20
law 6859
subst 6858 8 13 5524 6860
subst 6818 6850 26 6857 6861
subst 6820 20 26 6862 6842
gen 6863
gen 6864
gen 6865
mp 30 6849 6866
intro 6867
+ 18 176
+ 17 5490
= 6869 6870
imp 21 6871
all 6872
+ 8 0
+ 5 5284
= 6874 6875
ind 21
+ 18 0
= 6878 1
= 18 25
= 1 5286
refl 5284
law 6882
subst 6881 5284 1 5290 6883
refl 8
law 6885
subst 6880 1 5284 6884 6886
add0 8
law 6888
subst 6879 8 6875 6887 6889
mp 6876 6877 6890
+ 6428 6
= 6892 1
s 19
s 6819
= 6895 1
s 20
s 6817
= 6898 1
+ 17 9
+ 112 6502
= 6901 113
= 1 5504
subst 6903 5490 9 6550 5571
refl 6900
law 6905
subst 6902 9 5490 6904 6906
= 1 6901
addS 17 8
law 6909
subst 6908 6900 6897 6910 6906
subst 6899 6900 6870 6907 6911
= 6895 176
refl 6894
law 6914
subst 6913 19 20 1335 6915
subst 6896 6897 6870 6912 6916
addS 18 1
law 6918
subst 6893 6894 6870 6917 6919
intro 6920
gen 6921
mp 6873 6891 6922
gen 6923
gen 6924
mp 24 6868 6925
intro 6926
+ 176 5
= 5490 6928
imp 14 6929
all 6930
= 5284 2
ind 14
+ 0 5
= 1 6934
refl 2
law 6936
subst 6935 2 1 6324 6937
subst 6302 1 2 6938 5290
mp 6932 6933 6939
= 6502 1
s 13
+ 6 17
= 1 6943
spec 11 1 1335
spec 10 5 6945
refl 6928
law 6947
subst 6944 6928 6942 6946 6948
= 6502 176
refl 9
law 6951
subst 6950 8 13 1335 6952
subst 6941 6942 6928 6949 6953
subst 5505 9 6928 6954 6550
intro 6955
gen 6956
mp 6931 6940 6957
gen 6958
mp 16 6927 6959
intro 6960
+ 6 176
s 5490
= 6962 6963
imp 10 6964
all 6965
+ 176 0
= 6967 5285
ind 10
+ 6 0
= 6970 1
subst 5454 1 5284 6884 5479
add0 176
law 6973
subst 6971 176 5285 6972 6974
mp 6968 6969 6975
+ 159 6
= 6977 1
s 7
s 5506
= 6980 1
s 9
s 6502
= 6983 176
refl 6982
law 6985
subst 6984 9 5490 6904 6986
= 6980 176
refl 6979
law 6989
subst 6988 7 9 1335 6990
subst 6981 6982 6963 6987 6991
addS 6 1
law 6993
subst 6978 6979 6963 6992 6994
intro 6995
gen 6996
mp 6966 6976 6997
gen 6998
mp 12 6961 6999
intro 7000
+ 0 176
= 7002 176
imp 3 7003
all 7004
+ 0 0
= 7006 0
ind 3
add0 0
law 7009
mp 7007 7008 7010
+ 0 6
= 7012 1
s 2
s 6934
= 7015 176
refl 7014
law 7017
subst 7016 2 1 1335 7018
addS 0 1
law 7020
subst 7013 7014 176 7019 7021
intro 7022
gen 7023
mp 7005 7011 7024
mp 4 7001 7025"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (n0 + (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 + (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 + n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((n2 * n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (n0 + (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 + (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 + n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n0 + n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + n1)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((n2 * n3) + n5) = n4)))))))))) :=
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
