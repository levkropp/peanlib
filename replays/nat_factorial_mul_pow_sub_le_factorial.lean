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
v n10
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
v n6
s 77
+ 78 1
v n8
s 80
* 81 3
s 82
= 79 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 77
= 0 89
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
+ 77 1
v n5
= 109 110
imp 111 5
all 112
imp 113 5
+ 110 0
= 115 44
imp 114 116
+ 110 1
= 118 77
imp 119 5
all 120
imp 121 5
= 0 9
imp 122 123
imp 124 5
imp 117 125
imp 126 5
v n7
= 29 128
imp 129 5
all 130
imp 131 5
* 3 30
s 133
+ 134 1
= 135 59
imp 136 5
all 137
imp 138 5
+ 64 133
= 44 140
imp 141 5
all 142
imp 143 5
imp 144 5
imp 139 145
imp 146 5
imp 53 147
imp 132 148
all 149
all 150
s 44
+ 152 1
s 110
* 154 3
s 155
= 153 156
imp 157 5
all 158
imp 159 5
* 1 156
+ 161 44
= 0 162
imp 163 5
all 164
imp 165 5
imp 166 5
imp 160 167
imp 168 5
imp 169 5
imp 151 170
imp 171 5
imp 172 5
imp 27 173
imp 174 5
imp 175 5
all 176
imp 177 5
imp 178 5
all 179
imp 180 5
v n9
= 29 182
imp 183 5
all 184
imp 185 5
imp 186 73
all 187
all 188
s 37
+ 190 1
s 128
* 192 3
s 193
= 191 194
imp 195 5
all 196
imp 197 5
* 1 194
+ 199 37
= 0 200
imp 201 5
all 202
imp 203 5
imp 204 5
imp 198 205
imp 206 5
imp 207 5
imp 189 208
imp 209 5
imp 210 5
imp 27 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 216 5
all 217
imp 218 5
* 44 0
+ 220 1
= 221 3
imp 222 5
all 223
imp 224 5
imp 219 225
imp 181 226
imp 127 227
imp 108 228
all 229
all 230
all 231
all 232
imp 8 233
all 234
all 235"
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
+ 350 1
= 736 464
imp 737 89
all 738
imp 739 89
* 5 679
s 741
+ 742 1
= 743 356
imp 744 89
all 745
imp 746 89
+ 361 741
= 127 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 747 753
imp 754 89
imp 280 755
imp 504 756
all 757
all 758
imp 759 558
imp 760 89
imp 761 89
imp 345 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
= 160 605
imp 771 89
all 772
imp 773 89
v n11
* 5 775
s 776
+ 777 1
= 778 356
imp 779 89
all 780
imp 781 89
+ 361 776
= 127 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 782 788
imp 789 89
imp 280 790
imp 774 791
all 792
all 793
+ 214 1
* 464 5
s 796
= 795 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 213
= 17 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
imp 810 89
imp 794 811
imp 812 89
imp 813 89
imp 345 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
+ 775 605
= 160 823
imp 824 89
all 825
imp 826 89
imp 827 418
all 828
all 829
+ 648 350
s 831
* 832 5
s 833
= 374 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 112
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 847 89
imp 830 848
imp 849 89
imp 850 89
imp 345 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
+ 500 1
s 500
= 860 861
imp 862 89
all 863
imp 864 89
* 213 112
+ 866 1
= 867 5
imp 868 89
all 869
imp 870 89
imp 865 871
imp 859 872
imp 822 873
= 160 648
imp 875 89
all 876
imp 877 89
v n12
* 5 879
s 880
+ 881 1
= 882 356
imp 883 89
all 884
imp 885 89
+ 361 880
= 127 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 886 892
imp 893 89
imp 280 894
imp 878 895
all 896
all 897
* 861 5
s 899
= 212 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 127
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 89
imp 898 914
imp 915 89
imp 916 89
imp 345 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
+ 879 648
= 160 926
imp 927 89
all 928
imp 929 89
imp 930 418
all 931
all 932
s 680
* 934 5
s 935
= 374 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 112
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 933 950
imp 951 89
imp 952 89
imp 345 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
+ 605 1
s 605
= 962 963
imp 964 89
all 965
imp 966 89
* 350 17
+ 968 1
= 969 5
imp 970 89
all 971
imp 972 89
imp 967 973
imp 961 974
imp 925 975
all 976
v n13
* 5 978
s 979
+ 980 1
= 981 356
imp 982 89
all 983
imp 984 89
+ 361 979
= 127 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 280 993
imp 504 994
all 995
all 996
imp 997 558
imp 998 89
imp 999 89
imp 345 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
+ 978 500
= 160 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 418
all 1014
all 1015
+ 775 213
s 1017
* 1018 5
s 1019
= 374 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 112
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
imp 1033 89
imp 1016 1034
imp 1035 89
imp 1036 89
imp 345 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
+ 648 1
s 648
= 1046 1047
imp 1048 89
all 1049
imp 1050 89
* 500 17
+ 1052 1
= 1053 5
imp 1054 89
all 1055
imp 1056 89
imp 1051 1057
imp 1045 1058
imp 1008 1059
all 1060
all 1061
= 160 679
imp 1063 89
all 1064
imp 1065 89
imp 1066 418
all 1067
all 1068
+ 464 1
* 963 5
s 1071
= 1070 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 350
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1069 1086
imp 1087 89
imp 1088 89
imp 345 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 160 775
imp 1098 89
all 1099
imp 1100 89
imp 1101 418
all 1102
all 1103
* 1047 5
s 1105
= 374 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
imp 1119 89
imp 1104 1120
imp 1121 89
imp 1122 89
imp 345 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
v n14
* 5 1132
s 1133
+ 1134 1
= 1135 356
imp 1136 89
all 1137
imp 1138 89
+ 361 1133
= 127 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1139 1145
imp 1146 89
imp 280 1147
imp 504 1148
all 1149
all 1150
imp 1151 558
imp 1152 89
imp 1153 89
imp 345 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
+ 1132 500
= 160 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 418
all 1168
all 1169
+ 879 213
s 1171
* 1172 5
s 1173
= 374 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 112
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 345 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 679 1
s 679
= 1200 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 725
imp 1199 1206
imp 1162 1207
all 1208
all 1209
all 1210
imp 1131 1211
= 160 879
imp 1213 89
all 1214
imp 1215 89
imp 1216 418
all 1217
all 1218
* 1201 5
s 1220
= 374 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 112
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
imp 1219 1235
imp 1236 89
imp 1237 89
imp 345 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
v n15
+ 1247 500
= 160 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 418
all 1253
all 1254
+ 978 213
s 1256
* 1257 5
s 1258
= 374 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 112
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 345 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
s 775
= 717 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 725
imp 1284 1290
imp 678 1291
all 1292
all 1293
all 1294
imp 1246 1295
all 1296
hyp
spec 734 213 1298
spec 1297 213 1299
spec 1212 112 1300
mp 1097 1301 1298
spec 1062 17 1302
spec 977 5 1303
spec 874 1 1304
mp 770 1305 1298
= 160 213
imp 1307 89
all 1308
imp 1309 89
imp 1310 418
all 1311
all 1312
* 234 5
s 1314
= 212 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 127
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1328 89
imp 1313 1329
imp 1330 89
imp 1331 89
imp 345 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
+ 213 17
+ 350 112
= 1 1342
= 736 213
imp 1344 89
all 1345
imp 1346 89
= 1341 127
imp 1347 1348
= 717 350
imp 1350 89
all 1351
imp 1352 89
= 17 0
imp 1353 1354
imp 1355 89
imp 1349 1356
mp 1349 1298 1298
intro 1358
intro 1359
mp 1357 1298 1360
intro 1361
dne 1362
mp 1347 1363 1298
refl 1341
law 1365
subst 1343 1341 127 1364 1366
subst 1340 127 1341 1367 1298
mp 716 1306 1368
spec 102 213 1298
mp 740 1369 1370
intro 1371
intro 1372
intro 1373
intro 1374
gen 1375
gen 1376
gen 1377
gen 1378
intro 1379
gen 1380
gen 1381
intro 1382
= 160 861
imp 1384 89
all 1385
imp 1386 89
imp 1387 664
all 1388
all 1389
s 214
* 1391 5
s 1392
= 212 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 127
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1390 1407
imp 1408 89
imp 1409 89
imp 345 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
+ 679 861
= 160 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 418
all 1424
all 1425
+ 605 214
s 1427
* 1428 5
s 1429
= 374 1430
imp 1431 89
all 1432
imp 1433 89
* 1 1430
+ 1435 112
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1434 1441
imp 1442 89
imp 1443 89
imp 1426 1444
imp 1445 89
imp 1446 89
imp 345 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 726
imp 1418 1456
all 1457
all 1458
imp 730 1459
all 1460
imp 349 621
all 1462
all 1463
= 212 332
imp 1465 89
all 1466
imp 1467 89
+ 337 127
= 17 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 1476 89
imp 1464 1477
imp 1478 89
imp 1479 89
imp 345 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
+ 648 0
= 160 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 418
all 1494
all 1495
+ 500 0
s 1497
* 1498 5
s 1499
= 374 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 112
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 89
imp 1496 1514
imp 1515 89
imp 1516 89
imp 345 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
= 128 214
imp 1526 89
all 1527
imp 1528 89
* 112 17
+ 1530 1
= 1531 5
imp 1532 89
all 1533
imp 1534 89
imp 1529 1535
imp 1525 1536
imp 1488 1537
all 1538
all 1539
ind 730
= 69 1
= 1530 1
* 127 112
+ 1544 1
= 1545 5
imp 1546 89
all 1547
imp 1548 89
imp 1543 1549
spec 110 69 1298
spec 1550 1 1551
* 17 51
* 112 51
= 1554 1
imp 878 418
all 1556
all 1557
= 374 900
imp 1559 89
all 1560
imp 1561 89
+ 905 112
= 17 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 1570 89
imp 1558 1571
imp 1572 89
imp 1573 89
imp 345 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
= 795 900
imp 1583 89
all 1584
imp 1585 89
+ 905 213
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1594 89
imp 1558 1595
imp 1596 89
imp 1597 89
imp 345 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
= 374 1072
imp 1607 89
all 1608
imp 1609 89
+ 1077 112
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1618 89
imp 1069 1619
imp 1620 89
imp 1621 89
imp 345 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 112 1
imp 1630 1631
imp 1097 1632
= 212 1106
imp 1634 89
all 1635
imp 1636 89
+ 1111 127
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1645 89
imp 1104 1646
imp 1647 89
imp 1648 89
imp 345 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1131 104
imp 1657 1658
all 1659
spec 573 127 1298
spec 1660 17 1661
spec 1633 1 1662
mp 1606 1663 1298
+ 127 0
add0 127
law 1666
subst 1340 1665 127 1667 1298
mp 1582 1664 1668
spec 53 17 1298
subst 1555 17 1 1669 1670
* 112 1
= 1530 1672
imp 349 664
all 1674
all 1675
imp 1676 387
imp 1677 89
imp 1678 89
imp 345 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 399
spec 401 112 1298
spec 1688 5 1689
mp 1488 1690 1298
refl 69
law 1692
subst 1673 5 51 1691 1693
subst 1543 1553 1 1671 1694
mp 1542 1552 1695
intro 1696
intro 1697
intro 1698
gen 1699
gen 1700
mp 1540 1541 1701
imp 774 756
all 1703
all 1704
= 374 797
imp 1706 89
all 1707
imp 1708 89
+ 802 112
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 89
imp 1705 1718
imp 1719 89
imp 1720 89
imp 345 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
* 1 213
= 17 1730
imp 1731 89
imp 1729 1732
imp 1733 89
imp 1734 89
all 1735
= 160 963
imp 1737 89
all 1738
imp 1739 89
imp 1740 756
all 1741
all 1742
s 464
* 1744 5
s 1745
= 374 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 112
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1762 89
imp 345 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 878 791
all 1772
all 1773
imp 1774 1571
imp 1775 89
imp 1776 89
imp 345 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
* 1 350
= 5 1786
imp 1787 89
imp 1785 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1771 1793
imp 468 791
all 1795
all 1796
imp 1797 488
imp 1798 89
imp 1799 89
imp 345 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 504 895
all 1809
all 1810
imp 1811 523
imp 1812 89
imp 1813 89
imp 345 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
* 1 500
= 5 1823
imp 1824 89
imp 1822 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1808 1830
all 1831
spec 646 127 1298
spec 1832 17 1833
spec 1794 5 1834
mp 1418 1835 1298
= 867 17
imp 1837 89
all 1838
imp 1839 89
+ 500 127
s 1841
* 1842 1
= 17 1843
imp 1844 89
imp 961 1845
imp 1846 89
imp 1847 89
all 1848
s 823
= 160 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 418
all 1855
all 1856
s 832
* 1858 5
s 1859
= 212 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 127
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1857 1874
imp 1875 89
imp 1876 89
imp 345 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
s 926
= 160 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 418
all 1891
all 1892
s 934
* 1894 5
s 1895
= 374 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 112
= 17 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
imp 1909 89
imp 1893 1910
imp 1911 89
imp 1912 89
imp 345 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
+ 978 679
= 160 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 418
all 1927
all 1928
* 1850 5
s 1930
= 374 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 112
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
imp 1944 89
imp 1929 1945
imp 1946 89
imp 1947 89
imp 345 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
* 689 1
= 5 1957
imp 1958 89
imp 1956 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1921 1964
spec 544 1342 1298
spec 1965 5 1966
= 795 1315
imp 1968 89
all 1969
imp 1970 89
+ 1320 213
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1971 1977
imp 1978 89
imp 1979 89
imp 1313 1980
imp 1981 89
imp 1982 89
imp 345 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
+ 350 234
s 1342
+ 500 211
= 1994 1
+ 112 350
+ 51 1996
= 1 1842
= 1842 1
+ 1996 51
+ 127 500
+ 2001 51
= 2002 1
+ 51 350
+ 112 2004
+ 127 435
+ 51 128
= 2006 2007
+ 213 8
+ 5 717
= 2009 2010
all 2011
spec 34 112 1298
spec 2012 51 2013
spec 2008 350 2014
+ 350 51
+ 112 2016
+ 500 51
+ 127 2018
= 2019 128
+ 1 500
= 860 2021
spec 15 350 1298
spec 2022 51 2023
refl 2017
law 2025
subst 2020 2016 2004 2024 2026
+ 2001 1
+ 127 860
= 2028 2029
+ 213 5
+ 2031 1
= 2032 2009
all 2033
spec 23 112 1298
spec 2034 350 2035
spec 2030 51 2036
subst 2003 2017 2005 2027 2037
subst 2003 2005 1997 2015 2038
s 1996
= 1 2002
+ 1996 0
s 2042
+ 2001 0
s 2044
= 2045 176
add0 1996
law 2047
refl 2043
law 2049
subst 2046 2042 1996 2048 2050
addS 1996 0
law 2052
subst 2003 2043 2040 2051 2053
refl 2000
law 2055
subst 2041 2000 2040 2054 2056
= 1842 176
spec 2022 112 2023
refl 1993
law 2060
subst 2058 1342 1996 2059 2061
subst 1999 2040 2000 2057 2062
subst 1999 2000 1997 2039 2063
subst 1998 1993 1997 2064 2061
+ 51 112
+ 350 2066
+ 51 127
+ 500 2068
= 2069 1
+ 51 1342
+ 51 1841
= 2072 435
refl 2071
law 2074
subst 2073 1342 1996 2059 2075
+ 500 435
+ 51 860
= 2077 2078
+ 605 8
+ 5 962
= 2080 2081
all 2082
spec 34 350 1298
spec 2083 51 2084
spec 2079 112 2085
subst 2070 2071 1997 2076 2086
= 1994 860
= 211 1
+ 112 51
+ 1 127
= 128 2091
spec 15 112 1298
spec 2092 51 2093
+ 127 51
= 1 2095
= 2095 1
+ 112 0
s 2098
s 1665
= 2100 176
add0 112
law 2102
refl 2099
law 2104
subst 2101 2098 112 2103 2105
addS 112 0
law 2107
subst 2097 2099 234 2106 2108
refl 2090
law 2110
subst 2096 2090 234 2109 2111
subst 2089 2090 2066 2094 2112
refl 1992
law 2114
subst 2088 234 2066 2113 2115
subst 1995 2067 1997 2087 2116
subst 1995 1997 1993 2065 2117
subst 1991 1992 1993 2118 1298
mp 1885 1967 2119
* 350 127
+ 2121 1
= 2122 112
imp 2123 89
all 2124
imp 2125 89
* 968 500
+ 2127 1
= 2128 112
imp 2129 89
all 2130
imp 2131 89
= 2122 2127
imp 2133 89
all 2134
imp 2135 89
* 500 213
+ 2137 1
* 500 112
* 2139 605
= 2138 2140
imp 2141 89
all 2142
imp 2143 89
+ 2140 1
= 2145 5
imp 2146 89
all 2147
imp 2148 89
= 2138 5
imp 2150 89
all 2151
imp 2152 89
imp 2149 2153
imp 2144 2154
* 605 350
+ 2156 1
= 2157 17
imp 2158 89
all 2159
imp 2160 89
= 2157 5
imp 2162 89
all 2163
imp 2164 89
imp 108 2165
imp 2161 2166
all 2167
* 213 5
* 2169 350
spec 125 866 1298
spec 2168 2170 2171
spec 2155 17 2172
= 866 2170
= 2121 1
imp 2175 2153
spec 110 866 1298
spec 2176 2170 2177
* 213 351
* 17 500
* 350 2180
= 2181 1
* 213 350
* 5 2183
= 1 2127
= 2127 1
* 5 213
* 2187 350
* 17 350
* 2189 1
* 350 1
* 17 2191
= 2190 2192
* 148 1
* 112 59
= 2194 2195
all 2196
spec 86 5 1298
spec 2197 213 2198
spec 2193 350 2199
= 2127 1823
= 2191 1786
spec 66 213 1298
spec 2202 5 2203
refl 2170
law 2205
subst 2201 2169 2187 2204 2206
subst 2186 2188 2184 2200 2207
subst 2185 2170 2184 2208 2206
* 968 1
* 350 70
= 2210 2211
* 500 5
* 2213 1
* 500 59
= 2214 2215
all 2216
spec 86 213 1298
spec 2217 5 2218
spec 2212 350 2219
subst 2185 2170 2179 2220 2206
subst 2182 2170 2188 2207 2221
subst 2182 2188 2184 2200 2222
subst 2182 2184 2170 2209 2223
= 2121 2191
refl 866
law 2226
subst 2225 112 351 1298 2227
subst 2175 2179 2170 2224 2228
mp 2174 2178 2229
mp 2136 2173 2230
* 5 689
+ 2232 1
= 2233 112
imp 2234 89
all 2235
imp 2236 89
= 2128 2232
imp 2238 89
all 2239
imp 2240 89
* 17 832
= 2145 2242
imp 2243 89
all 2244
imp 2245 89
+ 2242 1
= 2247 5
imp 2248 89
all 2249
imp 2250 89
imp 2251 2149
imp 2246 2252
* 605 127
* 2254 648
+ 2255 1
= 2256 17
imp 2257 89
all 2258
imp 2259 89
= 2256 5
imp 2261 89
all 2262
imp 2263 89
imp 108 2264
imp 2260 2265
all 2266
* 1 1842
spec 125 2170 1298
spec 2267 2268 2269
spec 2253 17 2270
= 860 689
imp 2272 89
all 2273
imp 2274 89
+ 2139 1
= 2276 17
imp 2277 89
all 2278
imp 2279 89
= 962 5
imp 2281 89
all 2282
imp 2283 89
= 2145 69
imp 2285 89
all 2286
imp 2287 89
imp 2284 2288
imp 2280 2289
+ 2254 1
= 2291 112
imp 2292 89
all 2293
imp 2294 89
* 2254 17
+ 2296 1
= 2297 148
imp 2298 89
all 2299
imp 2300 89
imp 108 2301
imp 2295 2302
all 2303
* 648 213
+ 2305 1
= 2306 112
imp 2307 89
all 2308
imp 2309 89
* 2305 17
+ 2311 1
= 2312 148
imp 2313 89
all 2314
imp 2315 89
imp 108 2316
imp 2310 2317
all 2318
all 2319
spec 157 2169 1298
spec 2320 1 2321
spec 2304 350 2322
spec 2290 1842 2323
= 860 963
imp 2325 89
all 2326
imp 2327 89
imp 1774 914
imp 2329 89
imp 2330 89
imp 345 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 1066 895
all 2340
all 2341
= 795 1072
imp 2343 89
all 2344
imp 2345 89
+ 1077 213
= 17 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
imp 2354 89
imp 2342 2355
imp 2356 89
imp 2357 89
imp 345 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
= 962 1047
imp 2367 89
all 2368
imp 2369 89
= 2276 5
imp 2371 89
all 2372
imp 2373 89
imp 2370 2374
imp 1956 2375
imp 2366 2376
imp 1101 994
all 2378
all 2379
imp 2380 1646
imp 2381 89
imp 2382 89
imp 345 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
+ 1132 775
= 160 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 418
all 2397
all 2398
* 1886 5
s 2400
= 374 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 112
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2399 2415
imp 2416 89
imp 2417 89
imp 345 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
= 1046 1201
imp 2427 89
all 2428
imp 2429 89
* 605 17
+ 2431 1
= 2432 5
imp 2433 89
all 2434
imp 2435 89
imp 2430 2436
imp 2426 2437
imp 2391 2438
all 2439
spec 2440 5 1298
spec 2377 1 2441
mp 2339 2442 1298
mp 961 2443 1298
mp 2328 2444 1298
mp 973 2324 2445
+ 963 1
= 2447 689
imp 2448 89
all 2449
imp 2450 89
+ 1047 1
= 2452 5
imp 2453 89
all 2454
imp 2455 89
imp 2456 2284
imp 2370 2457
= 1046 17
imp 2459 89
all 2460
imp 2461 89
= 1046 5
imp 2463 89
all 2464
imp 2465 89
imp 108 2466
imp 2462 2467
all 2468
spec 125 350 1298
spec 2469 861 2470
spec 2458 1842 2471
mp 2328 2472 1298
= 962 688
imp 2474 89
all 2475
imp 2476 89
= 2452 6
imp 2478 89
all 2479
imp 2480 89
imp 2466 2481
spec 166 500 1298
spec 2482 1841 2483
= 1841 1841
spec 2475 127 1298
refl 1841
law 2487
mp 2485 2486 2488
intro 2489
mp 2477 2484 2490
mp 2451 2473 2491
mp 2275 2446 2492
mp 2241 2271 2493
= 2268 17
= 2232 1
imp 2496 2251
spec 110 2268 1298
spec 2497 17 2498
= 1 112
= 690 1
* 1 127
+ 2502 1823
+ 1 2503
= 1 2232
+ 51 2001
* 1 2506
+ 213 605
+ 51 2508
* 5 2509
= 2510 1
* 1 2001
+ 52 2512
* 5 51
* 5 2508
+ 2514 2515
= 2516 1
+ 1 2512
+ 5 2515
= 2519 8
* 5 717
+ 2187 59
= 2521 2522
spec 74 1 1298
spec 73 127 2524
spec 2523 500 2525
refl 2518
law 2527
subst 2520 2512 2503 2526 2528
+ 1 2515
= 2516 2530
spec 53 1 1298
refl 2513
law 2533
subst 2531 52 1 2532 2534
subst 2517 2518 2504 2529 2535
* 5 435
+ 2514 59
= 2537 2538
spec 73 51 2524
spec 2539 2001 2540
subst 2511 2513 2504 2536 2541
= 2232 59
= 689 1
+ 2508 51
= 2545 1
+ 51 500
+ 127 2547
+ 213 435
+ 51 717
= 2549 2550
+ 350 8
+ 5 736
= 2552 2553
all 2554
spec 34 127 1298
spec 2555 51 2556
spec 2551 500 2557
+ 605 51
+ 213 2559
= 2560 717
+ 1 605
= 962 2562
spec 15 500 1298
spec 2563 51 2564
refl 2019
law 2566
subst 2561 2018 2547 2565 2567
+ 2508 1
+ 213 962
= 2569 2570
+ 350 5
+ 2572 1
= 2573 2552
all 2574
spec 23 127 1298
spec 2575 500 2576
spec 2571 51 2577
subst 2546 2019 2548 2568 2578
subst 2546 2548 2506 2558 2579
s 2001
= 1 2545
+ 2508 0
s 2583
= 2584 176
add0 2001
law 2586
refl 2045
law 2588
subst 2585 2044 2001 2587 2589
addS 2001 0
law 2591
subst 2546 2045 2581 2590 2592
refl 2002
law 2594
subst 2582 2002 2581 2593 2595
= 689 176
spec 2563 127 2564
refl 1842
law 2599
subst 2597 1841 2001 2598 2600
subst 2544 2581 2002 2596 2601
subst 2544 2002 2506 2580 2602
refl 2268
law 2604
subst 2543 1842 2506 2603 2605
subst 2496 2507 2504 2542 2606
subst 2505 2268 2504 2607 2605
* 2506 1
* 2509 5
= 2610 1
* 2001 1
+ 55 2612
* 2508 5
+ 331 2614
= 2615 1
+ 1 2612
+ 5 2614
= 2618 8
= 2614 1
* 127 1
* 500 1
+ 2621 2622
* 605 5
+ 2169 2624
= 2625 1
+ 2502 2622
+ 2187 2624
+ 2187 1
= 2628 2629
* 605 1
* 1 605
= 2631 2632
spec 66 500 1298
spec 2633 1 2634
refl 2627
law 2636
subst 2630 2622 1823 2635 2637
+ 1 2624
= 2625 2639
* 213 1
= 2641 1730
spec 66 127 1298
spec 2642 1 2643
refl 2623
law 2645
subst 2640 2621 2502 2644 2646
subst 2626 2627 2503 2638 2647
* 2508 1
+ 2641 2631
= 2649 2650
* 2572 1
+ 2191 59
= 2652 2653
all 2654
spec 80 127 1298
spec 2655 500 2656
spec 2651 1 2657
subst 2620 2623 2503 2648 2658
refl 2617
law 2660
subst 2619 2612 2503 2659 2661
+ 1 2614
= 2615 2663
spec 56 1 1298
refl 2613
law 2666
subst 2664 55 1 2665 2667
subst 2616 2617 2504 2662 2668
* 2509 1
+ 55 2649
= 2670 2671
+ 51 5
* 2673 1
+ 55 59
= 2674 2675
all 2676
spec 80 51 1298
spec 2677 2001 2678
spec 2672 1 2679
subst 2611 2613 2504 2669 2680
= 690 64
refl 1843
law 2683
subst 2682 1842 2506 2603 2684
subst 2501 2609 2504 2681 2685
subst 2501 2504 2268 2608 2686
subst 1631 1843 2268 2687 1298
refl 17
law 2689
subst 2500 17 2268 2688 2690
mp 2495 2499 2691
mp 2237 2494 2692
mp 2132 2231 2693
intro 2694
mp 1844 1298 1298
intro 2696
intro 2697
mp 1846 1298 2698
intro 2699
dne 2700
mp 1844 2695 2701
intro 2702
mp 961 1298 1298
intro 2704
intro 2705
mp 1846 1298 2706
intro 2707
dne 2708
mp 961 2703 2709
intro 2710
mp 1847 2711 1298
mp 2126 1298 2712
intro 2713
gen 2714
mp 1849 2120 2715
intro 2716
dne 2717
intro 2718
mp 1731 1298 1298
intro 2720
intro 2721
mp 1733 1298 2722
intro 2723
dne 2724
mp 1731 2719 2725
intro 2726
mp 1729 1298 1298
intro 2728
intro 2729
mp 1733 1298 2730
intro 2731
dne 2732
mp 1729 2727 2733
intro 2734
mp 1734 2735 1298
mp 1840 1298 2736
intro 2737
gen 2738
mp 1736 1836 2739
intro 2740
dne 2741
intro 2742
intro 2743
intro 2744
gen 2745
gen 2746
intro 2747
gen 2748
mp 1461 1702 2749
intro 2750
gen 2751
gen 2752
gen 2753
mp 735 1383 2754
intro 2755
imp 774 664
all 2757
all 2758
imp 2759 1718
imp 2760 89
imp 2761 89
imp 345 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 17 2502
imp 2771 89
imp 2770 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 878 756
all 2778
all 2779
imp 2780 1571
imp 2781 89
imp 2782 89
imp 345 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
= 112 1730
imp 2792 89
imp 2791 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
* 214 17
s 2799
= 7 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 5
= 112 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2813 89
all 2814
= 213 273
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 271 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
all 2825
spec 462 5 1298
spec 2826 1 2827
spec 460 112 2828
imp 1066 791
all 2830
all 2831
imp 2832 1619
imp 2833 89
imp 2834 89
imp 345 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
= 127 1786
imp 2844 89
imp 2843 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
spec 2848 1 1298
= 127 338
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 336 2856
imp 2857 89
= 350 273
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 271 2863
imp 2864 89
= 350 656
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 655 2870
imp 2871 89
imp 2865 2872
imp 774 2873
all 2874
all 2875
= 160 797
imp 2877 89
all 2878
imp 2879 89
+ 802 17
= 127 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
imp 2888 89
imp 2876 2889
imp 2890 89
imp 2891 89
imp 2858 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
spec 2789 17 1298
* 51 17
s 2899
= 330 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 51
= 112 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
* 159 127
s 2914
= 7 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 5
= 213 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
* 354 127
s 2929
= 608 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 606
= 213 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2928 2943
imp 504 2944
all 2945
all 2946
imp 2947 2814
imp 2948 89
imp 2949 89
imp 2913 2950
imp 2951 89
spec 2895 5 1298
mp 2913 1298 1298
= 374 963
imp 2955 89
all 2956
imp 2957 89
* 234 213
s 2959
= 7 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 5
= 350 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
s 234
* 2974 213
s 2975
= 651 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 649
= 350 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2973 2989
imp 2958 2990
= 160 1047
imp 2992 89
all 2993
imp 2994 89
* 159 350
s 2996
= 7 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 5
= 500 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
* 354 350
s 3011
= 743 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 741
= 500 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
imp 3010 3025
imp 2995 3026
all 3027
spec 3028 5 1298
spec 2991 1 3029
= 374 605
imp 3031 89
all 3032
imp 3033 89
= 374 5
imp 3035 89
all 3036
imp 3037 89
imp 2284 3038
imp 3034 3039
= 212 17
imp 3041 89
all 3042
imp 3043 89
= 212 5
imp 3045 89
all 3046
imp 3047 89
imp 108 3048
imp 3044 3049
all 3050
spec 125 6 1298
spec 3051 350 3052
spec 3040 464 3053
mp 504 3054 1298
spec 102 350 1298
mp 865 3055 3056
mp 1387 3030 3057
mp 2928 3058 1298
intro 3059
intro 3060
gen 3061
gen 3062
mp 2947 1298 3063
mp 2813 3064 1298
intro 3065
mp 2949 2954 3066
intro 3067
mp 2952 2953 3068
intro 3069
mp 2897 2898 3070
intro 3071
mp 2791 1298 3072
* 1391 17
s 3074
= 353 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 351
= 112 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
= 212 3075
imp 3089 89
all 3090
imp 3091 89
+ 3080 127
= 112 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
* 1744 112
s 3101
= 795 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 213
= 127 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
= 7 3102
imp 3116 89
all 3117
imp 3118 89
+ 3107 5
= 127 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
= 127 1
imp 3127 3128
imp 3115 3129
s 861
* 3131 127
s 3132
= 160 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 17
= 213 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
= 7 3133
imp 3147 89
all 3148
imp 3149 89
+ 3138 5
= 213 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 104
imp 3146 3159
all 3160
= 160 2960
imp 3162 89
all 3163
imp 3164 89
+ 2965 17
= 350 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 2973 104
imp 3173 3174
all 3175
all 3176
= 500 302
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 300 3182
imp 3183 89
= 500 314
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 313 3189
imp 3190 89
imp 3191 104
imp 3184 3192
all 3193
all 3194
all 3195
spec 327 17 1298
spec 3196 5 3197
spec 3177 211 3198
spec 3161 112 3199
spec 3130 1730 3200
mp 3100 3201 1298
= 795 214
imp 3203 89
all 3204
imp 3205 89
= 1070 464
imp 3207 89
all 3208
imp 3209 89
* 464 112
s 3211
= 7 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 5
= 127 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
= 577 3102
imp 3226 89
all 3227
imp 3228 89
+ 3107 575
= 127 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3225 3237
imp 3210 3238
imp 1387 2944
all 3240
spec 3241 127 1298
spec 3239 1 3242
spec 92 211 1298
mp 3206 3243 3244
mp 2813 3245 1298
mp 3088 3202 3246
mp 2792 3073 3247
intro 3248
mp 2795 2851 3249
intro 3250
mp 2850 1298 3251
intro 3252
gen 3253
mp 2815 2829 3254
intro 3255
dne 3256
intro 3257
mp 487 1298 1298
intro 3259
intro 3260
mp 594 1298 3261
intro 3262
dne 3263
mp 487 3258 3264
intro 3265
mp 593 1298 1298
intro 3267
intro 3268
mp 594 1298 3269
intro 3270
dne 3271
mp 593 3266 3272
intro 3273
mp 595 1298 1298
intro 3275
intro 3276
mp 597 1298 3277
intro 3278
dne 3279
mp 595 3274 3280
intro 3281
mp 345 1298 1298
intro 3283
intro 3284
mp 597 1298 3285
intro 3286
dne 3287
mp 345 3282 3288
intro 3289
mp 598 3290 1298
mp 2798 1298 3291
intro 3292
gen 3293
mp 600 1298 3294
intro 3295
dne 3296
mp 2777 1298 3297
intro 3298
gen 3299
mp 603 1298 3300
intro 3301
dne 3302
intro 3303
gen 3304
gen 3305
gen 3306
mp 647 2756 3307
intro 3308
imp 1387 418
all 3310
all 3311
imp 3312 1407
imp 3313 89
imp 3314 89
imp 345 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
= 374 1393
imp 3324 89
all 3325
imp 3326 89
+ 1398 112
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3335 89
imp 3312 3336
imp 3337 89
imp 3338 89
imp 345 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 104
imp 3323 3348
all 3349
all 3350
imp 573 3351
all 3352
imp 421 1477
imp 3354 89
imp 3355 89
imp 345 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 432 104
imp 3364 3365
all 3366
all 3367
ind 573
= 17 1
= 1 5
spec 433 1 1298
mp 432 3372 1298
refl 1
law 3374
subst 3371 1 51 3373 3375
spec 433 5 1298
mp 3364 3377 1298
subst 3370 51 1 3376 3378
intro 3379
intro 3380
gen 3381
gen 3382
mp 3368 3369 3383
imp 774 418
all 3385
all 3386
imp 3387 1718
imp 3388 89
imp 3389 89
imp 345 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
= 17 239
imp 3399 89
imp 3398 3400
imp 3401 89
imp 3402 89
all 3403
imp 1740 418
all 3405
all 3406
imp 3407 1760
imp 3408 89
imp 3409 89
imp 345 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
= 5 222
imp 3419 89
imp 1582 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3418 3425
spec 544 17 1298
spec 3426 5 3427
mp 3323 3428 1298
= 17 222
imp 3430 89
imp 1582 3431
imp 3432 89
imp 3433 89
all 3434
= 212 1746
imp 3436 89
all 3437
imp 3438 89
+ 1751 127
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3439 3445
imp 3446 89
imp 3447 89
imp 3407 3448
imp 3449 89
imp 3450 89
imp 345 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 2995 418
all 3460
all 3461
* 3131 5
s 3463
= 374 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 112
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3462 3478
imp 3479 89
imp 3480 89
imp 345 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
* 214 1
= 5 3490
imp 3491 89
imp 1630 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3489 3497
spec 544 112 1298
spec 3498 5 3499
mp 3459 3500 1298
= 112 17
= 2799 1
mp 3430 1298 1298
intro 3504
intro 3505
mp 3432 1298 3506
intro 3507
dne 3508
subst 2500 17 222 3509 2690
= 2799 3490
imp 1558 914
imp 3512 89
imp 3513 89
imp 345 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 1069 2355
imp 3523 89
imp 3524 89
imp 345 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 1630 3370
imp 3533 3534
spec 1660 5 1298
spec 3535 1 3536
= 112 219
imp 3538 89
imp 3522 3539
mp 3522 1298 1298
intro 3541
intro 3542
mp 3540 1298 3543
intro 3544
dne 3545
mp 3522 3537 3546
mp 1582 1298 1298
intro 3548
intro 3549
mp 3432 1298 3550
intro 3551
dne 3552
mp 1582 3547 3553
refl 219
law 3555
subst 3511 5 1 3554 3556
subst 3503 222 17 3510 3557
mp 3538 1298 1298
intro 3559
intro 3560
mp 3540 1298 3561
intro 3562
dne 3563
subst 3128 219 17 3558 3564
mp 3502 1298 3565
intro 3566
gen 3567
mp 3435 3501 3568
intro 3569
dne 3570
mp 37 1298 3571
intro 3572
gen 3573
mp 3404 3429 3574
intro 3575
dne 3576
intro 3577
intro 3578
gen 3579
gen 3580
intro 3581
gen 3582
mp 3353 3384 3583
mp 574 3309 3584
intro 3585
imp 3404 89
= 112 222
imp 3588 89
imp 1582 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
= 127 3490
imp 3595 89
imp 1630 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
spec 3599 1 1298
= 350 410
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 409 3607
imp 3608 89
imp 2865 3609
imp 774 3610
all 3611
all 3612
imp 3613 2889
imp 3614 89
imp 3615 89
imp 2858 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
spec 1580 17 1298
= 405 2930
imp 3623 89
all 3624
imp 3625 89
+ 2935 403
= 213 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 2928 3634
imp 504 3635
all 3636
all 3637
imp 3638 2814
imp 3639 89
imp 3640 89
imp 2913 3641
imp 3642 89
spec 3619 5 1298
+ 1315 1
= 3645 2976
imp 3646 89
all 3647
imp 3648 89
+ 2981 1314
= 350 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 2973 3657
imp 2958 3658
= 405 3012
imp 3660 89
all 3661
imp 3662 89
+ 3017 403
= 500 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 3010 3671
imp 2995 3672
all 3673
spec 3674 5 1298
spec 3659 1 3675
mp 1387 3676 3057
mp 2928 3677 1298
intro 3678
intro 3679
gen 3680
gen 3681
mp 3638 1298 3682
mp 2813 3683 1298
intro 3684
mp 3640 2954 3685
intro 3686
mp 3643 3644 3687
intro 3688
mp 3621 3622 3689
intro 3690
mp 1582 1298 3691
+ 509 1
= 3693 3075
imp 3694 89
all 3695
imp 3696 89
+ 3080 508
= 112 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
spec 3130 222 3200
mp 3100 3706 1298
+ 797 1
= 3708 3102
imp 3709 89
all 3710
imp 3711 89
+ 3107 796
= 127 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3225 3720
imp 3210 3721
imp 1387 3635
all 3723
spec 3724 127 1298
spec 3722 1 3725
mp 3206 3726 3244
mp 2813 3727 1298
mp 3705 3707 3728
mp 3588 3692 3729
intro 3730
mp 3591 3602 3731
intro 3732
mp 3601 1298 3733
intro 3734
gen 3735
mp 2815 2829 3736
intro 3737
dne 3738
intro 3739
mp 489 1298 3261
intro 3741
dne 3742
mp 487 3740 3743
intro 3744
mp 471 1298 1298
intro 3746
intro 3747
mp 489 1298 3748
intro 3749
dne 3750
mp 471 3745 3751
intro 3752
mp 490 1298 1298
intro 3754
intro 3755
mp 492 1298 3756
intro 3757
dne 3758
mp 490 3753 3759
intro 3760
mp 492 1298 3285
intro 3762
dne 3763
mp 345 3761 3764
intro 3765
mp 493 3766 1298
mp 3594 1298 3767
intro 3768
gen 3769
mp 495 1298 3770
intro 3771
dne 3772
mp 3587 1298 3773
intro 3774
gen 3775
mp 498 1298 3776
intro 3777
dne 3778
intro 3779
gen 3780
gen 3781
mp 545 3586 3782
intro 3783
imp 289 89
all 3785
* 296 1
+ 3787 5
= 3788 17
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 313 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
* 176 5
spec 451 3799 1298
spec 3798 17 3800
imp 321 89
all 3802
imp 3803 89
spec 3802 1 1298
= 3788 213
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 313 3810
imp 3811 89
imp 3812 321
* 159 213
s 3814
= 7 3815
imp 3816 89
all 3817
imp 3818 89
* 3815 1
+ 3820 5
= 3821 350
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
* 1 3815
+ 3829 5
= 350 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3819 3835
imp 3836 89
imp 3828 3837
all 3838
= 282 500
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 271 3844
imp 3845 89
= 500 273
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 271 3851
imp 3852 89
imp 3846 3853
all 3854
all 3855
spec 456 112 1298
spec 3856 17 3857
spec 3839 5 3858
spec 3813 1 3859
mp 289 3860 1298
mp 280 3805 3861
intro 3862
mp 3804 1298 3863
intro 3864
gen 3865
mp 3786 3801 3866
intro 3867
dne 3868
gen 3869
gen 3870
gen 3871
mp 463 3784 3872
intro 3873
mp 271 1298 1298
intro 3875
intro 3876
mp 288 1298 3877
intro 3878
dne 3879
mp 271 1298 3880
mp 286 1298 1298
intro 3882
intro 3883
mp 288 1298 3884
intro 3885
dne 3886
spec 304 1 1298
= 213 1
* 296 5
+ 3890 17
= 3891 42
= 3787 301
spec 66 267 1298
spec 3893 1 3894
refl 282
law 3896
subst 3892 281 272 3895 3897
= 1 3891
subst 3899 282 127 1298 3897
subst 3889 282 273 3898 3900
mp 274 3888 3901
intro 3902
mp 306 1298 3903
intro 3904
gen 3905
mp 285 3887 3906
intro 3907
dne 3908
mp 277 3881 3909
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 457 3874 3916
intro 3917
= 252 159
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 251 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 450 3928
all 3929
= 7 159
imp 3931 89
all 3932
imp 3933 89
+ 535 5
= 3935 0
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
ind 450
+ 58 0
= 3947 0
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 439 3952
imp 3953 89
spec 3943 0 1298
spec 439 1 1298
mp 439 1298 3956
* 176 0
+ 3958 0
= 3959 0
spec 3949 0 1298
* 6 0
+ 3962 0
= 3963 1
mul0 176
law 3965
add0 3958
law 3967
subst 3964 3958 0 3966 3968
mp 3960 3961 3969
intro 3970
mp 3951 3957 3971
intro 3972
mp 3954 3955 3973
intro 3974
mp 3945 3946 3975
= 7 211
imp 3977 89
all 3978
imp 3979 89
+ 222 5
= 3981 234
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
mp 444 1298 1298
intro 3992
intro 3993
mp 446 1298 3994
intro 3995
dne 3996
= 7 214
imp 3998 89
all 3999
imp 4000 89
+ 3490 5
= 4002 211
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
= 6 234
imp 4013 89
+ 354 1
= 4015 211
imp 4016 89
all 4017
imp 4018 89
+ 222 159
= 4020 234
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
spec 4010 6 1298
= 160 211
imp 4029 89
all 4030
imp 4031 89
= 159 1
imp 4033 89
+ 2974 1
= 4035 5
imp 4036 89
all 4037
imp 4038 89
imp 4034 4039
imp 3038 4040
spec 198 6 1298
spec 4041 234 4042
mp 4032 4043 1298
mp 4014 4044 1298
mp 4019 1298 4045
+ 239 6
= 4047 159
spec 4022 1 1298
+ 219 159
= 4050 1
s 252
+ 219 17
s 4053
= 4054 176
refl 4052
law 4056
subst 4055 252 17 1298 4057
addS 239 5
law 4059
subst 4051 4052 159 4058 4060
mp 4048 4049 4061
intro 4062
mp 4024 4046 4063
intro 4064
mp 4027 4028 4065
intro 4066
mp 4012 1298 4067
intro 4068
= 435 211
imp 4070 89
all 4071
imp 4072 89
+ 222 0
= 4074 234
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
spec 4010 0 1298
spec 439 112 1298
mp 4073 1298 4083
* 234 176
+ 4085 0
= 4086 159
spec 4076 176 1298
* 211 6
+ 4089 0
= 4090 1
+ 239 234
+ 219 211
= 4093 1
+ 64 1
+ 64 159
= 4095 4096
= 1 211
= 1 159
refl 6
law 4100
subst 4099 6 234 1298 4101
refl 234
law 4103
subst 4098 234 6 4102 4104
+ 58 6
refl 4106
law 4107
subst 4097 6 234 4105 4108
subst 4094 4047 159 4061 4109
mulS 234 1
law 4111
add0 4085
law 4113
subst 4091 4085 4092 4112 4114
subst 4091 4092 159 4110 4115
mp 4087 4088 4116
intro 4117
mp 4078 4084 4118
intro 4119
mp 4081 4082 4120
intro 4121
mp 4012 1298 4122
intro 4123
mp 4014 4069 4124
intro 4125
dne 4126
mp 4012 1298 4127
intro 4128
gen 4129
mp 443 3997 4130
intro 4131
dne 4132
intro 4133
mp 251 1298 1298
intro 4135
intro 4136
mp 446 1298 4137
intro 4138
dne 4139
mp 251 4134 4140
mp 3991 1298 4141
intro 4142
gen 4143
mp 449 1298 4144
intro 4145
dne 4146
intro 4147
gen 4148
mp 3930 3976 4149
gen 4150
mp 452 3918 4151
intro 4152
imp 97 439
spec 166 0 1298
spec 4154 1 4155
spec 97 1 1298
mp 97 4156 4157
gen 4158
mp 440 4153 4159
intro 4160
= 5 51
= 17 51
= 212 2900
imp 4164 89
all 4165
imp 4166 89
+ 2905 127
= 112 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
= 7 2900
imp 4176 89
all 4177
imp 4178 89
+ 2905 5
= 112 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 1631
imp 4175 4188
* 51 112
s 4190
= 160 4191
imp 4192 89
all 4193
imp 4194 89
* 1 4191
+ 4196 17
= 127 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4195 4202
imp 4203 89
= 7 4191
imp 4205 89
all 4206
imp 4207 89
+ 4196 5
= 127 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 104
imp 4204 4217
all 4218
= 350 302
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 300 4224
imp 4225 89
= 350 314
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 313 4231
imp 4232 89
imp 4233 104
imp 4226 4234
all 4235
all 4236
all 4237
spec 327 5 1298
spec 4238 1 4239
spec 325 0 4240
spec 4219 17 4241
spec 4189 51 4242
mp 386 4243 1298
mp 345 4244 1298
intro 4245
mp 386 1298 1298
intro 4247
intro 4248
mp 422 1298 4249
intro 4250
dne 4251
mp 386 4246 4252
intro 4253
mp 421 1298 1298
intro 4255
intro 4256
mp 422 1298 4257
intro 4258
dne 4259
mp 421 4254 4260
intro 4261
mp 423 1298 1298
intro 4263
intro 4264
mp 425 1298 4265
intro 4266
dne 4267
mp 423 4262 4268
intro 4269
mp 425 1298 3285
intro 4271
dne 4272
mp 345 4270 4273
intro 4274
mp 426 4275 1298
mp 4163 1298 4276
intro 4277
gen 4278
mp 428 1298 4279
intro 4280
dne 4281
mp 4162 1298 4282
intro 4283
gen 4284
mp 431 1298 4285
intro 4286
dne 4287
intro 4288
gen 4289
mp 434 4161 4290
intro 4291
mp 388 1298 4249
intro 4293
dne 4294
mp 386 4246 4295
intro 4296
mp 373 1298 1298
intro 4298
intro 4299
mp 388 1298 4300
intro 4301
dne 4302
mp 373 4297 4303
intro 4304
mp 389 1298 1298
intro 4306
intro 4307
mp 391 1298 4308
intro 4309
dne 4310
mp 389 4305 4311
intro 4312
mp 391 1298 3285
intro 4314
dne 4315
mp 345 4313 4316
intro 4317
mp 392 4318 1298
mp 4163 1298 4319
intro 4320
gen 4321
mp 394 1298 4322
intro 4323
dne 4324
mp 4162 1298 4325
intro 4326
gen 4327
mp 397 1298 4328
intro 4329
dne 4330
intro 4331
gen 4332
gen 4333
mp 402 4292 4334
intro 4335
+ 3787 17
= 4337 213
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 300 4342
imp 4343 89
* 211 213
s 4345
= 374 4346
imp 4347 89
all 4348
imp 4349 89
* 4346 1
+ 4351 112
= 4352 350
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
= 7 4346
imp 4360 89
all 4361
imp 4362 89
+ 4351 5
= 4364 350
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 3370
imp 4359 4372
* 214 350
s 4374
= 160 4375
imp 4376 89
all 4377
imp 4378 89
* 4375 1
+ 4380 17
= 4381 500
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
= 7 4375
imp 4389 89
all 4390
imp 4391 89
+ 4380 5
= 4393 500
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
imp 4400 104
imp 4388 4401
all 4402
= 240 605
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 238 4408
imp 4409 89
= 252 605
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 251 4415
imp 4416 89
imp 4417 104
imp 4410 4418
all 4419
all 4420
spec 264 127 1298
spec 4421 266 4422
spec 4403 5 4423
spec 4373 1 4424
* 1 4346
+ 4426 5
= 350 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4363 4432
imp 4433 89
imp 4434 4371
* 2997 1
+ 4436 5
= 4437 500
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 3001 4442
imp 4443 89
imp 3010 4444
all 4445
= 605 273
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 271 4451
imp 4452 89
= 282 605
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 271 4458
imp 4459 89
imp 4453 4460
all 4461
all 4462
spec 293 127 1298
spec 4463 112 4464
spec 4446 17 4465
spec 4435 5 4466
mp 309 4467 1298
mp 4344 4425 4468
spec 4435 1 4466
mp 321 4470 1298
mp 3812 4469 4471
intro 4472
intro 4473
gen 4474
gen 4475
gen 4476
gen 4477
gen 4478
mp 328 4336 4479
intro 4480
mp 279 1298 3877
intro 4482
dne 4483
mp 271 1298 4484
mp 277 1298 1298
intro 4486
intro 4487
mp 279 1298 4488
intro 4489
dne 4490
spec 4339 1 1298
= 3891 1
= 1 213
refl 127
law 4495
subst 4494 127 273 1298 4496
subst 4493 273 127 4497 3898
mp 283 4492 4498
intro 4499
mp 4341 1298 4500
intro 4501
gen 4502
mp 276 4491 4503
intro 4504
dne 4505
mp 286 4485 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 294 4481 4513
intro 4514
imp 224 89
all 4516
= 220 4053
+ 1 112
= 2091 4519
= 127 112
imp 4520 4521
+ 1 213
= 4523 13
= 213 5
imp 4524 4525
all 4526
spec 46 112 1298
spec 4527 17 4528
spec 4522 219 4529
+ 2799 127
= 4531 1
= 350 1
+ 3490 112
+ 2799 112
= 4534 4535
= 1 17
= 8 112
imp 4538 89
all 4539
imp 4540 89
imp 4541 3370
imp 121 4542
spec 202 5 1298
spec 4543 1 4544
= 374 214
imp 4546 89
all 4547
imp 4548 89
= 212 464
imp 4550 89
all 4551
imp 4552 89
+ 508 112
= 4554 350
+ 3490 127
= 4556 350
imp 4557 187
imp 4555 4558
imp 4553 4559
= 795 861
imp 4561 89
all 4562
imp 4563 89
+ 796 127
= 4565 500
* 464 1
+ 4567 213
= 4568 500
imp 4569 187
imp 4566 4570
imp 4564 4571
all 4572
= 1070 963
imp 4574 89
all 4575
imp 4576 89
+ 899 213
= 4578 605
* 861 1
+ 4580 17
= 4581 605
imp 4582 187
imp 4579 4583
imp 4577 4584
all 4585
all 4586
= 212 1047
imp 4588 89
all 4589
imp 4590 89
+ 1071 112
= 4592 648
* 963 1
+ 4594 17
= 4595 648
imp 4596 187
imp 4593 4597
imp 4591 4598
all 4599
all 4600
all 4601
= 220 679
= 223 679
imp 4604 187
imp 4603 4605
imp 218 4606
all 4607
all 4608
all 4609
all 4610
spec 232 213 1298
spec 4611 127 4612
spec 4602 17 4613
spec 4587 112 4614
spec 4573 1 4615
spec 4560 5 4616
mp 4549 4617 1298
mp 224 4618 1298
mp 221 4619 1298
mp 108 4545 4620
= 795 464
imp 4622 89
all 4623
imp 4624 89
= 4531 350
= 4534 350
imp 4627 4541
imp 4626 4628
imp 4625 4629
= 1070 861
imp 4631 89
all 4632
imp 4633 89
+ 796 213
= 4635 500
+ 4567 127
= 4637 500
imp 4638 187
imp 4636 4639
imp 4634 4640
all 4641
+ 861 1
= 4643 963
imp 4644 89
all 4645
imp 4646 89
+ 899 350
= 4648 605
imp 4649 4583
imp 4647 4650
all 4651
all 4652
spec 4602 112 4613
spec 4653 17 4654
spec 4642 5 4655
spec 4630 1 4656
mp 218 4657 1298
mp 221 4658 1298
mp 224 4659 1298
mp 187 4621 4660
refl 5
law 4662
subst 4537 5 1 4661 4663
subst 3371 1 5 4664 3375
refl 4053
law 4666
subst 4536 5 1 4665 4667
= 1 4554
refl 223
law 4670
subst 4669 223 213 1298 4671
subst 4533 223 4053 4668 4672
subst 4532 213 4053 4673 1298
mp 4518 4530 4674
mp 3502 1298 4675
intro 4676
gen 4677
mp 4517 1298 4678
intro 4679
dne 4680
mp 37 1298 4681
intro 4682
gen 4683
mp 243 1298 4684
intro 4685
dne 4686
intro 4687
mp 256 1298 1298
intro 4689
intro 4690
mp 258 1298 4691
intro 4692
dne 4693
mp 256 4688 4694
intro 4695
mp 258 1298 4137
intro 4697
dne 4698
mp 251 4696 4699
intro 4700
mp 259 4701 1298
intro 4702
mp 244 1298 1298
intro 4704
intro 4705
mp 246 1298 4706
intro 4707
dne 4708
mp 244 4703 4709
intro 4710
mp 238 1298 1298
intro 4712
intro 4713
mp 246 1298 4714
intro 4715
dne 4716
mp 238 4711 4717
intro 4718
mp 247 4719 1298
intro 4720
intro 4721
gen 4722
gen 4723
gen 4724
gen 4725
mp 265 4515 4726
intro 4727
s 4531
+ 4729 1
= 4730 4531
imp 4731 89
all 4732
imp 4733 89
spec 172 220 1298
+ 4554 1
= 4736 4531
imp 4737 89
all 4738
imp 4739 89
= 4730 4554
imp 4741 89
all 4742
imp 4743 89
+ 3211 213
s 4745
+ 4746 1
* 464 17
+ 4748 127
= 4747 4749
imp 4750 89
all 4751
imp 4752 89
+ 4749 1
= 4754 5
imp 4755 89
all 4756
imp 4757 89
= 4747 5
imp 4759 89
all 4760
imp 4761 89
imp 4758 4762
imp 4753 4763
* 861 127
+ 4765 350
s 4766
+ 4767 1
= 4768 17
imp 4769 89
all 4770
imp 4771 89
= 4768 5
imp 4773 89
all 4774
imp 4775 89
imp 108 4776
imp 4772 4777
all 4778
s 220
spec 125 4780 1298
spec 4779 223 4781
spec 4764 220 4782
+ 2799 214
+ 4784 1
= 4785 4554
imp 4786 89
all 4787
imp 4788 89
= 4730 4784
imp 4790 89
all 4791
imp 4792 89
+ 3211 464
= 4747 4794
imp 4795 89
all 4796
imp 4797 89
+ 4794 1
= 4799 5
imp 4800 89
all 4801
imp 4802 89
imp 4803 4762
imp 4798 4804
spec 4779 4093 4781
spec 4805 223 4806
+ 2799 211
+ 4808 1
= 4809 4784
imp 4810 89
all 4811
imp 4812 89
= 4730 4808
imp 4814 89
all 4815
imp 4816 89
+ 3211 214
= 4747 4818
imp 4819 89
all 4820
imp 4821 89
+ 4818 1
= 4823 5
imp 4824 89
all 4825
imp 4826 89
imp 4827 4762
imp 4822 4828
+ 219 234
spec 4779 4830 4781
spec 4829 4093 4831
= 4780 4830
= 4729 1
imp 4834 4762
spec 110 4780 1298
spec 4835 4830 4836
= 1 4808
addS 219 112
law 4839
refl 4830
law 4841
subst 4838 4830 4780 4840 4842
mp 4833 4837 4843
mp 4817 4832 4844
+ 2799 1
= 4846 2799
imp 4847 89
all 4848
imp 4849 89
+ 3211 1
= 4851 3211
imp 4852 89
all 4853
imp 4854 89
= 795 5
imp 4856 89
all 4857
imp 4858 89
+ 3211 5
= 4823 4860
imp 4861 89
all 4862
imp 4863 89
imp 4859 4864
imp 4855 4865
+ 4765 1
= 4867 4765
imp 4868 89
all 4869
imp 4870 89
+ 4765 17
+ 4872 1
+ 4765 5
= 4873 4874
imp 4875 89
all 4876
imp 4877 89
imp 108 4878
imp 4871 4879
all 4880
* 963 213
+ 4882 1
= 4883 112
imp 4884 89
all 4885
imp 4886 89
+ 4882 17
+ 4888 1
= 4889 135
imp 4890 89
all 4891
imp 4892 89
imp 108 4893
imp 4887 4894
all 4895
all 4896
spec 144 219 1298
spec 4897 219 4898
spec 4881 234 4899
spec 4866 211 4900
spec 92 219 1298
mp 4850 4901 4902
mp 218 4903 1298
mp 4813 4845 4904
mp 4793 4807 4905
+ 508 1
= 4907 4554
imp 4908 89
all 4909
imp 4910 89
= 4785 508
imp 4912 89
all 4913
imp 4914 89
= 4799 4748
imp 4916 89
all 4917
imp 4918 89
+ 4748 1
= 4920 5
imp 4921 89
all 4922
imp 4923 89
imp 4924 4803
imp 4919 4925
+ 4765 861
+ 4927 1
= 4928 17
imp 4929 89
all 4930
imp 4931 89
= 4928 5
imp 4933 89
all 4934
imp 4935 89
imp 108 4936
imp 4932 4937
all 4938
spec 125 4093 1298
spec 4939 222 4940
spec 4926 223 4941
* 214 159
+ 4943 1
= 4944 508
imp 4945 89
all 4946
imp 4947 89
= 4785 4943
imp 4949 89
all 4950
imp 4951 89
* 464 234
= 4799 4953
imp 4954 89
all 4955
imp 4956 89
+ 4953 1
= 4958 5
imp 4959 89
all 4960
imp 4961 89
imp 4962 4803
imp 4957 4963
spec 4939 4089 4940
spec 4964 222 4965
= 4093 4089
= 4784 1
imp 4968 4803
spec 110 4093 1298
spec 4969 4089 4970
= 1 4943
mulS 211 5
law 4973
refl 4089
law 4975
subst 4972 4089 4093 4974 4976
mp 4967 4971 4977
mp 4952 4966 4978
= 4958 796
imp 4980 89
all 4981
imp 4982 89
imp 3038 4983
imp 3210 4984
= 4643 861
imp 4986 89
all 4987
imp 4988 89
* 861 17
+ 4990 1
= 4991 899
imp 4992 89
all 4993
imp 4994 89
imp 108 4995
imp 4989 4996
all 4997
= 2447 112
imp 4999 89
all 5000
imp 5001 89
* 963 17
+ 5003 1
= 5004 148
imp 5005 89
all 5006
imp 5007 89
imp 108 5008
imp 5002 5009
all 5010
all 5011
spec 157 211 1298
spec 5012 211 5013
spec 4998 6 5014
spec 4985 1 5015
mp 3206 5016 3244
mp 195 5017 1298
mp 4948 4979 5018
mp 4915 4942 5019
= 223 223
spec 4909 17 1298
mp 5021 5022 4671
intro 5023
mp 4911 5020 5024
mp 4789 4906 5025
mp 4744 4783 5026
= 223 220
= 4554 1
imp 5029 4758
spec 110 223 1298
spec 5030 220 5031
= 1 4531
refl 220
law 5034
subst 5033 220 213 1298 5035
subst 5029 213 220 5036 1298
mp 5028 5032 5037
mp 4740 5027 5038
mp 4734 4735 5039
intro 5040
imp 187 89
spec 209 1 1298
spec 208 5 5043
mp 5042 5044 1298
mp 195 5041 5045
intro 5046
dne 5047
intro 5048
intro 5049
intro 5050
gen 5051
gen 5052
gen 5053
gen 5054
gen 5055
gen 5056
mp 233 4728 5057
intro 5058
imp 3371 89
spec 198 1 1298
spec 197 5 5061
imp 121 89
imp 5063 4541
spec 189 5 1298
spec 5064 1 5065
mp 183 5066 1298
mp 187 5062 5067
imp 3370 121
spec 110 5 1298
spec 5069 1 5070
subst 3371 1 5 1298 3375
mp 104 5071 5072
mp 108 1298 5073
intro 5074
mp 5060 5068 5075
intro 5076
gen 5077
gen 5078
mp 210 5059 5079
intro 5080
= 160 17
imp 5082 89
all 5083
imp 5084 89
spec 172 5 1298
= 374 17
imp 5087 89
all 5088
imp 5089 89
imp 108 3038
imp 5090 5091
spec 3051 1 3052
spec 5092 5 5093
imp 3370 89
imp 5095 3038
imp 121 5096
spec 198 5 1298
spec 5097 1 5098
mp 108 5099 1298
mp 191 5100 1298
mp 195 5094 5101
mp 187 5102 1298
mp 5085 5086 5103
intro 5104
dne 5105
intro 5106
intro 5107
gen 5108
gen 5109
mp 203 5081 5110
intro 5111
spec 181 1 1298
mp 175 5113 1298
= 212 112
imp 5115 89
all 5116
imp 5117 89
spec 5116 1 1298
+ 211 5
= 5120 1
= 1 133
refl 135
law 5123
subst 5122 135 17 1298 5124
subst 2500 17 135 5125 2690
= 5120 128
subst 4537 5 176 1298 4663
+ 51 4519
+ 112 176
+ 127 6
= 1 5131
= 5131 1
+ 112 435
+ 127 2673
= 5135 1
+ 51 113
+ 127 5
+ 51 5138
= 5139 435
spec 2092 1 2093
refl 5137
law 5142
subst 5140 113 4519 5141 5143
spec 2008 1 2014
subst 5136 5137 5129 5144 5145
= 5131 128
= 6 1
+ 1 51
spec 15 1 1298
spec 14 51 5150
+ 5 51
= 1 5152
= 5152 1
+ 1 0
s 5155
+ 5 0
s 5157
= 5158 176
add0 1
law 5160
refl 5156
law 5162
subst 5159 5155 1 5161 5163
addS 1 0
law 5165
subst 5154 5156 176 5164 5166
refl 5149
law 5168
subst 5153 5149 176 5167 5169
subst 5148 5149 435 5151 5170
refl 5130
law 5172
subst 5147 176 435 5171 5173
subst 5133 5134 5129 5146 5174
subst 5132 5130 5129 5175 5173
+ 2066 1
+ 2068 5
= 5178 1
+ 2068 1
= 5180 2007
+ 2673 1
+ 51 8
= 5182 5183
all 5184
spec 23 51 1298
spec 5185 112 5186
spec 5181 1 5187
subst 5179 5137 5129 5144 5188
= 5120 13
refl 374
law 5191
subst 5190 234 2066 2113 5192
subst 5121 5177 5129 5189 5193
subst 5121 5129 5130 5176 5194
subst 5127 176 5 5128 5195
subst 5121 135 17 5126 5196
mp 5087 5119 5197
intro 5198
mp 5118 1298 5199
intro 5200
gen 5201
mp 179 5114 5202
intro 5203
dne 5204
mp 5090 1298 5205
intro 5206
= 112 113
subst 3371 1 0 1298 3375
= 1 2098
+ 17 0
add0 17
law 5212
refl 5211
law 5214
subst 5210 5211 17 5213 5215
subst 5208 0 1 5209 5216
subst 1631 25 5 1298 5217
mp 37 1298 5218
intro 5219
dne 5220
mp 5090 1298 5221
intro 5222
mp 175 5207 5223
intro 5224
dne 5225
mp 5090 1298 5226
intro 5227
gen 5228
mp 107 1298 5229
intro 5230
dne 5231
intro 5232
intro 5233
gen 5234
gen 5235
mp 199 5112 5236
intro 5237
imp 195 89
= 8 159
imp 5240 89
all 5241
imp 5242 89
imp 5239 5243
all 5244
imp 189 5245
all 5246
imp 97 89
= 8 0
imp 5249 89
all 5250
imp 5251 89
imp 5248 5252
all 5253
ind 189
mp 97 1298 4157
intro 5256
dne 5257
intro 5258
gen 5259
mp 5254 5255 5260
= 25 234
imp 5262 89
all 5263
imp 5264 89
= 8 211
imp 5266 89
all 5267
imp 5268 89
spec 166 1 1298
spec 165 17 5270
= 128 5
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
= 8 127
imp 5277 89
all 5278
imp 5279 89
imp 5276 5280
spec 5281 1 1298
= 212 6
imp 5283 89
all 5284
imp 5285 89
imp 5275 5286
spec 166 17 1298
spec 5287 1 5288
mp 121 5289 1298
subst 3048 176 5 5128 5290
mp 5090 1298 5291
intro 5292
mp 5063 5282 5293
mp 4541 5271 5294
subst 5269 176 5 5128 5295
mp 5265 1298 5296
intro 5297
gen 5298
mp 179 5114 5299
intro 5300
dne 5301
mp 5243 1298 5302
intro 5303
= 8 234
imp 5305 89
all 5306
imp 5307 89
spec 97 6 1298
subst 5308 0 1 5209 5309
mp 5243 1298 5310
intro 5311
mp 175 5304 5312
intro 5313
dne 5314
intro 5315
gen 5316
intro 5317
gen 5318
mp 5247 5261 5319
mp 190 5238 5320
intro 5321
= 176 0
imp 5323 89
= 6 176
imp 5325 89
all 5326
imp 5327 89
imp 5324 5328
imp 181 5329
all 5330
= 0 0
imp 5332 89
= 0 176
imp 5334 89
all 5335
imp 5336 89
imp 5333 5337
ind 181
refl 0
law 5340
mp 5332 1298 5341
intro 5342
dne 5343
intro 5344
mp 5338 5339 5345
= 176 176
spec 5326 1 1298
refl 176
law 5349
mp 5347 5348 5350
intro 5351
intro 5352
intro 5353
gen 5354
mp 5331 5346 5355
mp 182 5322 5356
intro 5357
nz 1
law 5359
+ 5 176
= 5361 5157
+ 1 6
= 5363 5155
= 6 0
imp 5364 5365
+ 1 159
= 5367 13
= 159 5
imp 5368 5369
all 5370
spec 46 176 1298
spec 5371 0 5372
spec 5366 5 5373
+ 17 6
= 5375 1
+ 159 5
= 5377 1
= 1 5211
add0 5
law 5380
refl 5157
law 5382
subst 5379 5157 5 5381 5383
subst 5378 5 5157 5384 1298
+ 51 13
= 1 5377
+ 51 17
+ 5388 5
= 5389 1
+ 51 18
= 5391 435
= 25 42
spec 15 5 1298
spec 5393 1 5394
refl 5183
law 5396
subst 5392 8 13 5395 5397
+ 5388 1
+ 51 25
= 5399 5400
spec 5185 5 5186
spec 5401 1 5402
subst 5390 5183 5386 5398 5403
= 5377 13
spec 5393 51 5394
+ 17 51
= 1 5407
= 5407 1
s 5211
= 5410 176
refl 5158
law 5412
subst 5411 5157 5 5381 5413
addS 5 0
law 5415
subst 5409 5158 6 5414 5416
refl 5152
law 5418
subst 5408 5152 6 5417 5419
subst 4033 5152 2673 5406 5420
refl 7
law 5422
subst 5405 6 2673 5421 5423
subst 5378 5182 5386 5404 5424
subst 5387 7 5386 5425 5423
+ 5 435
+ 17 2673
= 5428 1
+ 17 435
= 5430 5400
+ 112 8
+ 5 113
= 5432 5433
all 5434
spec 34 5 1298
spec 5435 51 5436
spec 5431 1 5437
subst 5429 5183 5386 5398 5438
= 5375 25
refl 5361
law 5441
subst 5440 176 435 5171 5442
subst 5376 5427 5386 5439 5443
subst 5376 5386 7 5426 5444
subst 5376 7 5157 5385 5445
mp 5362 5374 5446
mp 5323 5360 5447
mp 89 1298 5448
intro 5449
gen 5450
mp 170 1298 5451
intro 5452
dne 5453
intro 5454
gen 5455
mp 173 5358 5456
intro 5457
= 374 159
imp 5459 89
all 5460
imp 5461 89
spec 5460 1 1298
+ 234 5
= 5464 176
= 1 135
refl 25
law 5467
subst 5466 25 5 1298 5468
subst 4537 5 25 5469 4663
= 5464 1
+ 51 42
s 25
s 135
= 1 5474
= 5474 1
+ 42 51
+ 5 112
+ 5478 51
= 5479 1
+ 1 5388
= 5427 5183
spec 34 1 1298
spec 33 51 5483
spec 5482 17 5484
+ 1 5407
+ 5 2090
= 5487 8
= 113 4519
spec 15 17 1298
spec 5489 51 5490
refl 5486
law 5492
subst 5488 5407 5388 5491 5493
+ 5478 1
= 5495 5433
spec 23 1 1298
spec 22 17 5497
spec 5496 51 5498
subst 5480 5486 5481 5494 5499
subst 5480 5481 5472 5485 5500
s 42
= 1 5479
+ 42 0
s 5504
+ 5478 0
s 5506
= 5507 176
add0 42
law 5509
refl 5505
law 5511
subst 5508 5504 42 5510 5512
addS 42 0
law 5514
subst 5480 5505 5502 5513 5515
refl 5477
law 5517
subst 5503 5477 5502 5516 5518
= 5474 176
spec 5489 1 5490
refl 5473
law 5522
subst 5520 25 42 5521 5523
subst 5476 5502 5477 5519 5524
subst 5476 5477 5472 5501 5525
subst 5475 5473 5472 5526 5523
+ 2066 5
= 5528 1
+ 51 135
= 5530 435
refl 5400
law 5532
subst 5531 25 42 5521 5533
= 5177 5137
spec 5185 17 5186
spec 5535 1 5536
subst 5529 5400 5472 5534 5537
= 5464 13
= 234 1
= 1 2090
= 2090 1
= 2099 176
refl 5410
law 5544
subst 5543 5211 17 5213 5545
addS 17 0
law 5547
subst 5542 5410 159 5546 5548
refl 5407
law 5550
subst 5541 5407 159 5549 5551
subst 5540 5407 5388 5491 5552
refl 160
law 5554
subst 5539 159 5388 5553 5555
subst 5471 5399 5472 5538 5556
subst 5471 5472 5473 5527 5557
subst 5465 25 5 5470 5558
mp 161 5463 5559
intro 5560
mp 5462 1298 5561
intro 5562
gen 5563
mp 107 1298 5564
intro 5565
dne 5566
intro 5567
gen 5568
gen 5569
mp 167 5458 5570
intro 5571
= 867 146
imp 5573 89
all 5574
imp 5575 89
= 2122 866
imp 5577 89
all 5578
imp 5579 89
* 5 112
+ 5581 2621
+ 866 5582
= 5583 146
spec 5578 5582 1298
* 17 127
+ 5586 64
+ 2121 5587
= 5588 636
+ 350 17
= 1 5590
refl 2031
law 5592
subst 5591 2031 127 1298 5593
subst 4494 127 2031 5594 4496
* 5590 5
+ 5586 5596
+ 2121 5597
* 5590 1
= 5598 5599
= 1 5138
refl 113
law 5602
subst 5601 113 17 1298 5603
subst 2500 17 113 5604 2690
= 5598 1
* 112 213
+ 5581 5607
+ 1730 5608
+ 64 5609
* 2031 113
* 5590 5138
= 1 5612
= 5612 1
+ 5 213
* 5615 4519
+ 17 350
+ 5 127
* 5617 5618
= 5619 1
+ 64 5581
+ 1730 5607
+ 5621 5622
* 5 17
+ 5624 5586
* 127 350
+ 351 5626
+ 5625 5627
= 5628 1
+ 5581 5622
+ 64 5630
+ 5586 5627
+ 5624 5632
+ 5624 1
= 5633 5634
+ 351 1
+ 5586 5636
+ 5586 1
+ 351 5638
= 5637 5639
+ 5607 8
+ 5607 1
+ 5 5642
= 5641 5643
all 5644
spec 34 5581 1298
spec 5645 1730 5646
spec 5640 5607 5647
refl 5631
law 5649
subst 5635 5630 5609 5648 5650
+ 5625 1
+ 5624 5638
= 5652 5653
* 17 112
+ 5655 5
+ 5656 1
+ 5655 8
= 5657 5658
all 5659
spec 23 64 1298
spec 5660 5581 5661
spec 5654 5622 5662
subst 5629 5631 5610 5651 5663
* 5 4519
* 213 4519
+ 5665 5666
* 17 5618
* 350 5618
+ 5668 5669
= 5670 1
+ 5621 5666
+ 5625 5669
= 5673 5652
= 5669 1
+ 2641 866
* 350 5
+ 5677 2121
= 5678 1
+ 1730 866
+ 351 2121
= 5681 5636
spec 2202 112 2203
refl 5680
law 5684
subst 5682 866 5607 5683 5685
+ 1 2121
= 5678 5687
spec 2202 1 2203
refl 5676
law 5690
subst 5688 2641 1730 5689 5691
subst 5679 5680 5622 5686 5692
* 350 8
+ 5677 2191
= 5694 5695
* 500 8
+ 2213 2622
= 5697 5698
all 5699
spec 74 213 1298
spec 5700 1 5701
spec 5696 112 5702
subst 5675 5676 5622 5693 5703
refl 5672
law 5705
subst 5674 5666 5622 5704 5706
+ 1 5669
= 5670 5708
= 5668 1
+ 59 5581
+ 69 5586
+ 1 5586
= 5712 5713
* 1 17
= 70 5715
spec 66 5 1298
spec 5716 1 5717
refl 5711
law 5719
subst 5714 59 64 5718 5720
* 112 8
+ 148 1672
= 5722 5723
all 5724
spec 74 5 1298
spec 5725 1 5726
spec 72 112 5727
subst 5710 5711 5621 5721 5728
refl 5667
law 5730
subst 5709 5665 5621 5729 5731
subst 5671 5672 5623 5707 5732
* 5617 1
+ 70 2191
= 5734 5735
* 135 1
+ 1672 59
= 5737 5738
all 5739
spec 80 5 1298
spec 5740 213 5741
spec 5736 4519 5742
subst 5620 5667 5623 5733 5743
subst 5620 5623 5610 5664 5744
* 5615 113
* 5617 5138
= 5747 5734
refl 5746
law 5749
subst 5748 113 4519 5141 5750
* 1 5138
= 5612 5752
+ 1 350
= 736 5754
spec 15 213 1298
spec 5755 5 5756
refl 5611
law 5758
subst 5753 2031 5615 5757 5759
subst 5614 5746 5616 5751 5760
subst 5614 5616 5610 5745 5761
subst 5613 5611 5610 5762 5759
+ 1730 5581
+ 64 5764
+ 5607 5765
+ 351 5586
+ 5624 5767
+ 5626 5768
= 5769 1
+ 5607 5764
+ 64 5771
+ 5626 5767
+ 5624 5773
= 5774 5634
= 5773 1
+ 5607 5581
+ 1730 5777
+ 5626 5586
+ 351 5779
= 5780 5636
+ 5626 1
+ 1 5626
= 5782 5783
spec 15 5607 1298
spec 5784 5581 5785
refl 5778
law 5787
subst 5781 5777 5608 5786 5788
+ 5626 5636
+ 351 5782
= 5790 5791
* 213 500
+ 5793 8
+ 5793 1
+ 5 5795
= 5794 5796
all 5797
spec 34 5607 1298
spec 5798 1730 5799
spec 5792 5581 5800
subst 5776 5778 5609 5789 5801
refl 5772
law 5803
subst 5775 5771 5609 5802 5804
+ 5626 5634
+ 5624 5782
= 5806 5807
spec 5798 64 5799
spec 5808 5764 5809
subst 5770 5772 5610 5805 5810
* 2031 1
+ 5581 5812
+ 5607 5813
+ 5626 5597
= 5815 5782
= 5597 1
+ 64 1730
+ 5581 5818
+ 5624 351
+ 5586 5820
= 5821 1
+ 5581 1730
+ 64 5823
+ 5586 351
+ 5624 5825
= 5826 5634
= 5638 5713
spec 15 5581 1298
spec 5828 1730 5829
refl 5824
law 5831
subst 5827 5823 5764 5830 5832
+ 5586 5634
= 5834 5653
spec 5645 64 5646
spec 5835 1730 5836
subst 5822 5824 5765 5833 5837
= 5597 5638
= 5596 1
* 5615 1
* 5617 5
= 5842 1
+ 59 2641
+ 69 5677
= 5845 1
+ 64 2641
+ 5624 5677
= 5848 5634
refl 5847
law 5850
subst 5849 2641 1730 5689 5851
+ 1 5677
= 5845 5853
refl 5844
law 5855
subst 5854 59 64 5718 5856
subst 5846 5847 5818 5852 5857
spec 5736 1 5742
subst 5843 5844 5818 5858 5859
= 5596 64
refl 5812
law 5862
subst 5861 2031 5615 5757 5863
subst 5840 5841 5818 5860 5864
refl 5813
law 5866
subst 5839 5812 5818 5865 5867
subst 5817 5819 5765 5838 5868
refl 5814
law 5870
subst 5816 5813 5765 5869 5871
+ 1 5597
= 5598 5873
+ 866 5813
refl 5875
law 5876
subst 5874 866 5607 5683 5877
subst 5606 5814 5766 5872 5878
subst 5606 5766 5610 5811 5879
subst 5606 5610 5611 5763 5880
subst 5600 113 17 5605 5881
subst 5589 2031 127 5595 5882
mp 5584 5585 5883
intro 5884
mp 5580 1298 5885
intro 5886
gen 5887
mp 116 1298 5888
intro 5889
dne 5890
mp 5576 1298 5891
intro 5892
gen 5893
mp 131 1298 5894
intro 5895
dne 5896
intro 5897
intro 5898
gen 5899
gen 5900
gen 5901
gen 5902
mp 158 5572 5903
intro 5904
+ 213 112
+ 5906 1
= 5907 133
imp 5908 89
all 5909
imp 5910 89
+ 350 127
+ 5912 1
= 5913 5906
imp 5914 89
all 5915
imp 5916 89
+ 5906 8
= 5918 133
spec 5915 8 1298
+ 5912 18
= 5921 4519
+ 5590 1
= 5921 5923
= 5921 1
+ 112 213
+ 5 5926
+ 1 5927
+ 2031 113
+ 5590 5138
= 1 5930
= 5930 1
+ 5615 4519
+ 5617 5618
= 5934 1
+ 1 5926
+ 5 5936
spec 5435 1 5436
spec 32 5926 5938
+ 213 4519
+ 5 5940
+ 350 5618
+ 17 5942
= 5943 25
= 5942 1
+ 1 5906
+ 5 5912
= 5947 8
spec 5755 112 5756
refl 5946
law 5950
subst 5948 5906 5926 5949 5951
+ 500 8
+ 5 860
= 5953 5954
all 5955
spec 34 213 1298
spec 5956 1 5957
spec 2554 112 5958
subst 5945 5946 5936 5952 5959
refl 5941
law 5961
subst 5944 5940 5936 5960 5962
+ 5617 1
+ 17 736
= 5964 5965
+ 135 1
= 5967 5432
all 5968
spec 23 5 1298
spec 5969 213 5970
spec 5966 4519 5971
subst 5935 5941 5937 5963 5972
subst 5935 5937 5928 5939 5973
+ 5615 113
+ 5617 5138
= 5976 5964
refl 5975
law 5978
subst 5977 113 4519 5141 5979
+ 1 5138
= 5930 5981
refl 5929
law 5983
subst 5982 2031 5615 5757 5984
subst 5932 5975 5933 5980 5985
subst 5932 5933 5928 5974 5986
subst 5931 5929 5928 5987 5984
+ 5926 13
+ 127 350
+ 5 17
+ 5990 5991
= 5992 1
+ 1 5615
+ 112 5994
+ 5 5617
+ 127 5996
= 5997 1
+ 112 5615
+ 1 5999
+ 127 5617
+ 5 6001
= 6002 8
+ 127 25
+ 17 128
= 6004 6005
spec 2012 5 2013
spec 6006 213 6007
refl 6000
law 6009
subst 6003 5999 5927 6008 6010
+ 127 8
+ 5 128
= 6012 6013
spec 2012 1 2013
spec 6014 5615 6015
subst 5998 6000 5928 6011 6016
+ 213 13
+ 112 6018
+ 350 5991
+ 127 6020
= 6021 128
= 6020 1
+ 1 2031
+ 5 5590
= 6025 8
refl 6024
law 6027
subst 6026 2031 5615 5757 6028
spec 2554 5 5958
subst 6023 6024 5994 6029 6030
refl 6019
law 6032
subst 6022 6018 5994 6031 6033
+ 5990 1
+ 127 736
= 6035 6036
spec 2034 213 2035
spec 6037 13 6038
subst 5993 6019 5995 6034 6039
subst 5993 5995 5928 6017 6040
+ 5926 8
+ 5990 18
= 6043 6035
refl 6042
law 6045
subst 6044 8 13 5395 6046
+ 1 18
= 5921 6048
refl 5918
law 6050
subst 6049 5906 5926 5949 6051
subst 5925 6042 5989 6047 6052
subst 5925 5989 5928 6041 6053
subst 5925 5928 5929 5988 6054
subst 5924 113 17 5605 6055
subst 5922 2031 127 5595 6056
mp 5919 5920 6057
intro 6058
mp 5917 1298 6059
intro 6060
gen 6061
mp 116 1298 6062
intro 6063
dne 6064
mp 5911 1298 6065
intro 6066
gen 6067
mp 131 1298 6068
intro 6069
dne 6070
intro 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
mp 145 5905 6077
intro 6078
= 128 17
imp 6080 89
all 6081
imp 6082 89
= 717 112
imp 6084 89
all 6085
imp 6086 89
= 6012 17
spec 6085 8 1298
+ 213 18
= 6090 1
= 6090 13
= 1 127
= 1 1341
refl 5138
law 6095
subst 6094 5138 112 1298 6096
refl 112
law 6098
subst 6093 112 5138 6097 6099
+ 1 5618
+ 5138 1
+ 1341 5
= 1 6103
= 6103 1
+ 5618 1
+ 17 213
+ 6107 5
= 6108 1
+ 5 2091
spec 32 127 5938
+ 17 2031
= 6112 25
= 717 4523
spec 15 127 1298
spec 6114 1 6115
refl 6013
law 6117
subst 6113 128 2091 6116 6118
+ 6107 1
+ 17 717
= 6120 6121
spec 5969 127 5970
spec 6122 1 6123
subst 6109 6013 6110 6119 6124
subst 6109 6110 6101 6111 6125
= 6103 13
spec 6114 5 6115
refl 6102
law 6129
subst 6127 5138 5618 6128 6130
subst 6105 6106 6101 6126 6131
subst 6104 6102 6101 6132 6130
+ 127 13
+ 213 5991
= 6135 1
+ 5 1341
= 6137 8
refl 5981
law 6139
subst 6138 5138 5618 6128 6140
spec 2555 1 2556
spec 2011 5 6142
subst 6136 5981 6101 6141 6143
= 6090 717
refl 6012
law 6146
subst 6145 8 13 5395 6147
subst 6091 6134 6101 6144 6148
subst 6091 6101 6102 6133 6149
subst 6092 5138 112 6100 6150
subst 6091 113 17 5605 6151
mp 6088 6089 6152
intro 6153
mp 6087 1298 6154
intro 6155
gen 6156
mp 116 1298 6157
intro 6158
dne 6159
mp 6083 1298 6160
intro 6161
gen 6162
mp 116 1298 6163
intro 6164
dne 6165
intro 6166
intro 6167
gen 6168
gen 6169
gen 6170
mp 126 6079 6171
intro 6172
= 5157 1
spec 106 0 1298
= 5211 1
subst 6176 5 1 1298 5381
mp 6174 6175 6177
intro 6178
intro 6179
gen 6180
gen 6181
mp 111 6173 6182
intro 6183
= 5149 176
spec 100 51 1298
= 1 6
subst 6187 176 435 5171 5350
subst 5154 435 176 6188 5151
mp 6185 6186 6189
intro 6190
gen 6191
mp 103 6184 6192
intro 6193
spec 95 1 1298
spec 3 1 1298
mp 3 6195 6196
intro 6197
gen 6198
mp 98 6194 6199
intro 6200
= 5155 1
spec 90 0 1298
mp 6202 6203 5161
intro 6204
gen 6205
mp 93 6201 6206
intro 6207
* 69 176
* 5 176
* 17 6210
= 6209 6211
imp 84 6212
all 6213
* 59 0
* 1 0
* 5 6216
= 6215 6217
ind 84
* 69 0
= 6220 1
= 0 1
* 5 0
* 17 0
= 6224 70
= 1 6223
mul0 1
law 6227
refl 6216
law 6229
subst 6226 6216 0 6228 6230
refl 6223
law 6232
subst 6225 0 6216 6231 6233
= 1 6224
mul0 5
law 6236
subst 6235 6223 0 6237 6233
subst 6222 6223 6217 6234 6238
mul0 59
law 6240
subst 6221 0 6217 6239 6241
mp 6218 6219 6242
* 1530 6
= 6244 1
+ 82 69
* 1530 5
+ 6247 1530
= 6248 1
+ 83 69
* 112 69
+ 6251 1530
= 6252 1
+ 59 5
* 17 6254
+ 69 17
* 112 6256
= 6257 1672
* 17 6
= 1 6259
mulS 5 1
law 6261
refl 6210
law 6263
subst 6260 6210 6254 6262 6264
refl 6255
law 6266
subst 6258 6254 6210 6265 6267
= 1 6257
+ 69 1
* 112 6270
+ 6251 1672
= 6271 6272
* 127 8
* 127 5
+ 6275 2621
= 6274 6276
all 6277
spec 74 17 1298
spec 6278 59 6279
spec 6273 5 6280
subst 6269 6255 6250 6281 6267
subst 6253 6255 6211 6268 6282
+ 1 1530
= 6248 6284
refl 6246
law 6286
subst 6285 82 83 1298 6287
subst 6249 6250 6211 6283 6288
mulS 69 1
law 6290
subst 6245 6246 6211 6289 6291
intro 6292
gen 6293
mp 6214 6243 6294
gen 6295
gen 6296
mp 87 6208 6297
intro 6298
+ 112 17
* 6300 5
= 6301 1
* 1 18
* 5 6300
= 6304 1
+ 5715 64
+ 5581 5624
= 6307 1
+ 70 64
+ 148 5624
+ 148 1
= 6310 6311
spec 66 1 1298
spec 65 5 6313
refl 6309
law 6315
subst 6312 64 59 6314 6316
+ 1 5624
= 6307 6318
spec 65 17 6313
refl 6306
law 6321
subst 6319 5715 70 6320 6322
subst 6308 6309 77 6317 6323
* 5 113
+ 5581 59
= 6325 6326
spec 73 17 2524
spec 6327 5 6328
subst 6305 6306 77 6324 6329
* 6300 1
* 1 6300
= 6331 6332
spec 66 18 1298
spec 6333 1 6334
subst 6302 6303 77 6330 6335
gen 6336
gen 6337
gen 6338
mp 81 6299 6339
intro 6340
* 17 5361
* 17 176
+ 69 6343
= 6342 6344
imp 72 6345
all 6346
* 5 5155
+ 59 6223
= 6348 6349
ind 72
* 17 5157
= 6352 1
+ 59 0
+ 69 0
= 6355 6270
refl 6354
law 6357
subst 6356 0 6223 6238 6358
= 1 6355
add0 59
law 6361
subst 6360 6354 59 6362 6358
subst 1542 6354 6349 6359 6363
= 6352 70
refl 6348
law 6366
subst 6365 5155 1 5161 6367
subst 6353 59 6349 6364 6368
mp 6350 6351 6369
* 112 5375
= 6371 1
* 17 9
s 18
* 112 6374
= 6375 1
+ 68 17
* 112 18
+ 6378 112
= 6379 1
+ 71 17
+ 1530 148
+ 6382 112
= 6383 1
+ 70 17
+ 69 6385
+ 148 112
+ 1530 6387
= 6388 1531
* 112 6
= 1 6390
mulS 17 1
law 6392
refl 6343
law 6394
subst 6391 6343 6385 6393 6395
refl 6386
law 6397
subst 6389 6385 6343 6396 6398
+ 6382 1
+ 1530 6311
= 6400 6401
+ 1544 5
+ 6403 1
+ 1544 8
= 6404 6405
all 6406
spec 23 69 1298
spec 6407 70 6408
spec 6402 17 6409
subst 6384 6386 6344 6399 6410
= 6379 4519
refl 6377
law 6413
subst 6412 68 71 1298 6414
subst 6380 6381 6344 6411 6415
mulS 17 8
law 6417
subst 6376 6377 6344 6416 6418
= 6371 1672
addS 5 1
law 6421
refl 6342
law 6423
subst 6420 5361 9 6422 6424
subst 6372 6373 6344 6419 6425
intro 6426
gen 6427
mp 6347 6370 6428
gen 6429
gen 6430
mp 75 6341 6431
intro 6432
= 6210 3799
imp 65 6434
all 6435
= 6216 48
ind 65
= 6223 1
* 0 5
= 1 6440
spec 49 1 1298
refl 48
law 6443
subst 6441 48 0 6442 6444
subst 6439 0 48 6445 6228
mp 6437 6438 6446
= 6259 1
= 6256 1
+ 64 5
* 6 17
= 1 6451
spec 62 1 1298
spec 61 5 6453
refl 3799
law 6455
subst 6452 3799 6450 6454 6456
= 6256 42
refl 6254
law 6459
subst 6458 59 64 1298 6460
subst 6449 6450 3799 6457 6461
subst 6448 6254 3799 6462 6262
intro 6463
gen 6464
mp 6436 6447 6465
gen 6466
mp 67 6433 6467
intro 6468
* 6 176
+ 6210 176
= 6470 6471
imp 61 6472
all 6473
+ 6216 0
= 3958 6475
ind 61
= 3962 1
+ 6223 0
= 1 6479
add0 6216
law 6481
refl 6475
law 6483
subst 6480 6475 6216 6482 6484
subst 6222 6216 6475 6485 6231
subst 6478 0 6475 6486 3966
mp 6476 6477 6487
* 159 6
= 6489 1
+ 403 159
= 6491 1
+ 60 6
+ 69 5
+ 6494 159
= 6495 1
+ 60 5
s 6497
+ 6494 17
s 6499
= 6500 1
+ 6254 1
s 6502
+ 6256 5
s 6504
= 6505 1
+ 6254 176
+ 6256 6
= 6508 5363
refl 6507
law 6510
subst 6509 6254 6210 6265 6511
= 1 6508
addS 6254 1
law 6514
subst 6513 6507 6503 6515 6511
subst 6506 6507 6471 6512 6516
= 6500 176
+ 6494 1
+ 6270 5
= 6519 6520
+ 1530 5
+ 6522 1
+ 1531 5
= 6523 6524
all 6525
spec 29 59 1298
spec 6526 1 6527
spec 6521 5 6528
refl 6498
law 6530
subst 6518 6497 6502 6529 6531
subst 6501 6503 6471 6517 6532
addS 60 5
law 6534
subst 6496 6498 6471 6533 6535
= 6491 5367
subst 6537 58 60 1298 4108
subst 6492 6493 6471 6536 6538
mulS 6 1
law 6540
subst 6490 4106 6471 6539 6541
intro 6542
gen 6543
mp 6474 6488 6544
gen 6545
mp 63 6469 6546
intro 6547
* 51 176
= 6549 176
imp 56 6550
all 6551
* 51 0
= 6553 0
ind 56
mul0 51
law 6556
mp 6554 6555 6557
* 51 6
= 6559 1
+ 55 51
+ 331 51
= 6562 1
+ 55 0
s 6564
+ 331 0
s 6566
= 6567 1
s 55
= 332 176
refl 6569
law 6571
subst 6570 55 1 1298 6572
= 6567 176
add0 55
law 6575
refl 6565
law 6577
subst 6574 6564 55 6576 6578
subst 6568 6569 176 6573 6579
addS 55 0
law 6581
subst 6563 6565 176 6580 6582
mulS 51 1
law 6584
subst 6560 6561 176 6583 6585
intro 6586
gen 6587
mp 6552 6558 6588
mp 57 6548 6589
intro 6590
= 2514 1
+ 6216 1
+ 6223 5
= 6594 1
= 6594 13
refl 6593
law 6597
subst 6596 6216 0 6228 6598
subst 6595 2 1 6196 6599
mulS 1 0
law 6601
subst 6592 6593 1 6600 6602
gen 6603
mp 54 6591 6604
intro 6605
* 0 176
= 6607 0
imp 49 6608
all 6609
* 0 0
= 6611 0
ind 49
mul0 0
law 6614
mp 6612 6613 6615
* 0 6
= 6617 1
+ 48 0
+ 6440 0
= 6620 1
add0 48
law 6622
subst 6621 48 0 1298 6623
mulS 0 1
law 6625
subst 6618 6619 0 6624 6626
intro 6627
gen 6628
mp 6610 6616 6629
mp 50 6606 6630
intro 6631
= 113 25
imp 6633 3502
= 128 8
= 127 5
imp 6635 6636
all 6637
spec 40 17 1298
spec 6638 5 6639
spec 6634 1 6640
= 135 1
= 5478 1
spec 14 5 5150
subst 6643 13 8 6644 1298
subst 6642 42 8 6645 5521
mp 36 6641 6646
intro 6647
gen 6648
gen 6649
gen 6650
mp 47 6632 6651
intro 6652
+ 17 176
= 6654 5361
imp 6655 37
imp 38 6656
all 6657
= 5157 5155
imp 6659 104
ind 38
subst 6176 5155 1 5161 1298
subst 3370 5157 1 6662 5384
intro 6663
mp 6660 6661 6664
= 5473 9
inj 25 8
law 6667
+ 112 6
= 6669 1
subst 6670 5361 9 6422 1298
= 1 6669
addS 17 1
law 6673
refl 6654
law 6675
subst 6672 6654 5473 6674 6676
subst 5476 6654 9 6671 6677
mp 6666 6668 6678
mp 36 1298 6679
intro 6680
intro 6681
gen 6682
mp 6658 6665 6683
gen 6684
gen 6685
mp 41 6653 6686
intro 6687
+ 112 18
= 6689 1
+ 6300 5
= 6691 1
+ 5991 1
+ 17 112
+ 6694 1
+ 17 113
= 6695 6696
spec 5969 17 5970
spec 6697 1 6698
= 6691 13
spec 5489 5 5490
refl 19
law 6702
subst 6700 18 5991 6701 6703
subst 6692 6693 31 6699 6704
= 1 6691
+ 6300 1
+ 112 25
= 6707 6708
= 6102 6012
all 6710
spec 23 17 1298
spec 6711 5 6712
spec 6709 1 6713
subst 6706 19 20 6714 6703
subst 6690 19 31 6705 6715
gen 6716
gen 6717
gen 6718
mp 35 6688 6719
intro 6720
+ 17 13
+ 135 17
= 1 6723
spec 6711 1 6712
spec 5968 5 6725
refl 26
law 6727
subst 6724 26 6722 6726 6728
= 6689 113
refl 20
law 6731
subst 6730 8 13 5395 6732
subst 6690 6722 26 6729 6733
subst 6692 20 26 6734 6714
gen 6735
gen 6736
gen 6737
mp 30 6721 6738
intro 6739
+ 18 176
+ 17 5361
= 6741 6742
imp 21 6743
all 6744
+ 8 0
+ 5 5155
= 6746 6747
ind 21
+ 18 0
= 6750 1
= 18 25
= 1 5157
refl 5155
law 6754
subst 6753 5155 1 5161 6755
refl 8
law 6757
subst 6752 1 5155 6756 6758
add0 8
law 6760
subst 6751 8 6747 6759 6761
mp 6748 6749 6762
+ 6300 6
= 6764 1
s 19
s 6691
= 6767 1
s 20
s 6689
= 6770 1
+ 17 9
+ 112 6374
= 6773 113
= 1 5375
subst 6775 5361 9 6422 5442
refl 6772
law 6777
subst 6774 9 5361 6776 6778
= 1 6773
addS 17 8
law 6781
subst 6780 6772 6769 6782 6778
subst 6771 6772 6742 6779 6783
= 6767 176
refl 6766
law 6786
subst 6785 19 20 1298 6787
subst 6768 6769 6742 6784 6788
addS 18 1
law 6790
subst 6765 6766 6742 6789 6791
intro 6792
gen 6793
mp 6745 6763 6794
gen 6795
gen 6796
mp 24 6740 6797
intro 6798
+ 176 5
= 5361 6800
imp 14 6801
all 6802
= 5155 2
ind 14
+ 0 5
= 1 6806
refl 2
law 6808
subst 6807 2 1 6196 6809
subst 6174 1 2 6810 5161
mp 6804 6805 6811
= 6374 1
s 13
+ 6 17
= 1 6815
spec 11 1 1298
spec 10 5 6817
refl 6800
law 6819
subst 6816 6800 6814 6818 6820
= 6374 176
refl 9
law 6823
subst 6822 8 13 1298 6824
subst 6813 6814 6800 6821 6825
subst 5376 9 6800 6826 6422
intro 6827
gen 6828
mp 6803 6812 6829
gen 6830
mp 16 6799 6831
intro 6832
+ 6 176
s 5361
= 6834 6835
imp 10 6836
all 6837
+ 176 0
= 6839 5156
ind 10
+ 6 0
= 6842 1
subst 5325 1 5155 6756 5350
add0 176
law 6845
subst 6843 176 5156 6844 6846
mp 6840 6841 6847
+ 159 6
= 6849 1
s 7
s 5377
= 6852 1
s 9
s 6374
= 6855 176
refl 6854
law 6857
subst 6856 9 5361 6776 6858
= 6852 176
refl 6851
law 6861
subst 6860 7 9 1298 6862
subst 6853 6854 6835 6859 6863
addS 6 1
law 6865
subst 6850 6851 6835 6864 6866
intro 6867
gen 6868
mp 6838 6848 6869
gen 6870
mp 12 6833 6871
intro 6872
+ 0 176
= 6874 176
imp 3 6875
all 6876
+ 0 0
= 6878 0
ind 3
add0 0
law 6881
mp 6879 6880 6882
+ 0 6
= 6884 1
s 2
s 6806
= 6887 176
refl 6886
law 6889
subst 6888 2 1 1298 6890
addS 0 1
law 6892
subst 6885 6886 176 6891 6893
intro 6894
gen 6895
mp 6877 6883 6896
mp 4 6873 6897"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n2 * n4) + n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)))))))) → ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (∃ n6 : Nat, (((n2 * n4) + n6) = n5))))))))))))) :=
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
