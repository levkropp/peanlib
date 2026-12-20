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
v n6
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
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 3 0
imp 101 102
all 103
imp 104 9
all 105"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
= 721 219
imp 875 89
all 876
imp 877 89
+ 224 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 886 89
imp 274 887
imp 888 89
imp 889 89
imp 232 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 1 51
imp 898 899
all 900
= 721 842
imp 902 89
all 903
imp 904 89
+ 847 112
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
imp 913 89
imp 836 914
imp 915 89
imp 916 89
imp 232 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
= 169 575
imp 926 89
all 927
imp 928 89
imp 929 271
all 930
all 931
* 619 5
s 933
= 721 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 112
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 89
imp 932 948
imp 949 89
imp 950 89
imp 232 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
* 168 1
= 5 960
imp 961 89
imp 959 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 925 967
all 968
all 969
imp 828 300
all 971
all 972
hyp
spec 873 1 974
= 0 1
imp 976 89
imp 300 977
spec 189 0 974
spec 978 1 979
imp 959 300
spec 972 5 974
spec 981 1 982
mp 828 983 974
mp 300 980 984
= 1 5
refl 1
law 987
subst 986 1 0 974 988
mp 976 985 989
intro 990
imp 959 191
spec 992 1 974
mp 828 993 974
mp 191 991 994
mp 89 974 995
intro 996
gen 997
mp 872 975 998
intro 999
dne 1000
intro 1001
gen 1002
intro 1003
imp 925 300
all 1005
imp 972 1006
all 1007
imp 898 300
all 1009
ind 972
spec 900 1 974
mp 898 1012 974
subst 986 1 51 1013 988
spec 291 0 974
subst 300 51 1 1014 1015
intro 1016
gen 1017
mp 1010 1011 1018
s 575
= 169 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 271
all 1025
all 1026
s 619
* 1028 5
s 1029
= 721 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 112
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 89
imp 1027 1044
imp 1045 89
imp 1046 89
imp 232 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
= 169 746
imp 1056 89
all 1057
imp 1058 89
imp 1059 271
all 1060
all 1061
* 829 5
s 1063
= 721 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1062 1078
imp 1079 89
imp 1080 89
imp 232 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 5 359
imp 1090 89
imp 1089 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1055 1096
spec 969 5 974
spec 1097 1 1098
mp 925 1099 974
= 1 17
refl 5
law 1102
subst 1101 5 960 974 1103
= 287 354
imp 1105 89
all 1106
imp 1107 89
= 287 617
imp 1109 89
all 1110
imp 1111 89
= 287 624
imp 1113 89
all 1114
imp 1115 89
imp 300 1116
imp 1112 1117
spec 307 168 974
spec 1118 1 1119
spec 291 17 974
mp 1108 1120 1121
imp 1089 300
spec 1123 1 974
mp 959 1124 974
mp 300 1122 1125
subst 300 960 5 1104 1126
intro 1127
mp 961 974 974
intro 1129
intro 1130
mp 963 974 1131
intro 1132
dne 1133
mp 961 1128 1134
intro 1135
mp 959 974 974
intro 1137
intro 1138
mp 963 974 1139
intro 1140
dne 1141
mp 959 1136 1142
intro 1143
mp 964 1144 974
mp 296 974 1145
intro 1146
gen 1147
mp 966 1100 1148
intro 1149
dne 1150
intro 1151
gen 1152
intro 1153
gen 1154
mp 1008 1019 1155
mp 973 1004 1156
intro 1157
= 17 359
imp 1159 89
imp 1089 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
= 169 779
imp 1166 89
all 1167
imp 1168 89
imp 1169 271
all 1170
all 1171
* 1020 5
s 1173
= 721 1174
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
imp 1172 1188
imp 1189 89
imp 1190 89
imp 232 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
= 112 627
imp 1200 89
imp 1199 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
* 619 17
s 1207
= 7 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 5
= 112 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
all 1222
= 420 244
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 242 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
all 1233
spec 391 5 974
spec 1234 1 1235
spec 389 112 1236
v n10
= 169 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 271
all 1243
all 1244
s 746
* 1246 5
s 1247
= 721 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 112
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1245 1262
imp 1263 89
imp 1264 89
imp 232 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
* 619 1
= 127 1274
imp 1275 89
imp 1273 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
spec 1279 1 974
= 127 225
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 223 1287
imp 1288 89
= 568 244
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 242 1294
imp 1295 89
= 568 263
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 261 1301
imp 1302 89
imp 1296 1303
imp 1059 1304
all 1305
all 1306
= 169 1064
imp 1308 89
all 1309
imp 1310 89
+ 1069 17
= 127 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 1319 89
imp 1307 1320
imp 1321 89
imp 1322 89
imp 1289 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
spec 1197 17 974
* 51 17
s 1330
= 217 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 51
= 112 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
* 255 127
s 1345
= 254 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 252
= 420 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
imp 803 1359
imp 929 1360
all 1361
all 1362
imp 1363 1222
imp 1364 89
imp 1365 89
imp 1344 1366
imp 1367 89
spec 1326 5 974
mp 1344 974 974
= 721 1246
imp 1371 89
all 1372
imp 1373 89
= 7 440
imp 1375 89
all 1376
imp 1377 89
* 1 440
+ 1379 5
= 568 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
* 354 5
s 1388
+ 1389 1
s 354
* 1391 420
s 1392
= 1390 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 1388
= 568 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1387 1406
imp 1374 1407
s 779
= 169 1409
imp 1410 89
all 1411
imp 1412 89
* 255 568
s 1414
= 254 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 252
= 575 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 584 1428
imp 1413 1429
all 1430
spec 1431 5 974
spec 1408 1 1432
+ 575 1
= 1434 1020
imp 1435 89
all 1436
imp 1437 89
= 721 746
imp 1439 89
all 1440
imp 1441 89
+ 746 1
= 1443 5
imp 1444 89
all 1445
imp 1446 89
= 721 5
imp 1448 89
all 1449
imp 1450 89
imp 1447 1451
imp 1442 1452
= 618 17
imp 1454 89
all 1455
imp 1456 89
= 618 5
imp 1458 89
all 1459
imp 1460 89
imp 108 1461
imp 1457 1462
all 1463
spec 125 6 974
spec 1464 568 1465
spec 1453 829 1466
mp 929 1467 974
spec 102 568 974
mp 1438 1468 1469
mp 1024 1433 1470
mp 803 1471 974
intro 1472
intro 1473
gen 1474
gen 1475
mp 1363 974 1476
mp 1221 1477 974
intro 1478
mp 1365 1370 1479
intro 1480
mp 1368 1369 1481
intro 1482
mp 1328 1329 1483
intro 1484
mp 1199 974 1485
+ 934 1
* 1028 17
s 1488
= 1487 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 933
= 112 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
= 618 1489
imp 1503 89
all 1504
imp 1505 89
+ 1494 127
= 112 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
+ 619 1
s 829
* 1516 112
s 1517
= 1515 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 420
= 127 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
= 7 1518
imp 1532 89
all 1533
imp 1534 89
+ 1523 5
= 127 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
= 127 1
imp 1543 1544
imp 1531 1545
s 1020
* 1547 127
s 1548
= 169 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 17
= 420 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
= 7 1549
imp 1563 89
all 1564
imp 1565 89
+ 1554 5
= 420 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 104
imp 1562 1575
all 1576
= 169 440
imp 1578 89
all 1579
imp 1580 89
+ 1379 17
= 568 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1387 104
imp 1589 1590
all 1591
all 1592
= 575 518
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 516 1598
imp 1599 89
= 575 673
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 672 1605
imp 1606 89
imp 1607 104
imp 1600 1608
all 1609
all 1610
all 1611
spec 686 17 974
spec 1612 5 1613
spec 1593 617 1614
spec 1577 112 1615
spec 1546 627 1616
mp 1514 1617 974
= 1515 619
imp 1619 89
all 1620
imp 1621 89
+ 829 1
= 1623 829
imp 1624 89
all 1625
imp 1626 89
* 829 112
s 1628
= 7 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 5
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
+ 1064 1
= 1643 1518
imp 1644 89
all 1645
imp 1646 89
+ 1523 1063
= 127 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1642 1655
imp 1627 1656
imp 1024 1360
all 1658
spec 1659 127 974
spec 1657 1 1660
spec 92 617 974
mp 1622 1661 1662
mp 1221 1663 974
mp 1502 1618 1664
mp 1200 1486 1665
intro 1666
mp 1203 1282 1667
intro 1668
mp 1281 974 1669
intro 1670
gen 1671
mp 1223 1237 1672
intro 1673
dne 1674
intro 1675
mp 913 974 974
intro 1677
intro 1678
mp 915 974 1679
intro 1680
dne 1681
mp 913 1676 1682
intro 1683
mp 836 974 974
intro 1685
intro 1686
mp 915 974 1687
intro 1688
dne 1689
mp 836 1684 1690
intro 1691
mp 916 974 974
intro 1693
intro 1694
mp 918 974 1695
intro 1696
dne 1697
mp 916 1692 1698
intro 1699
mp 232 974 974
intro 1701
intro 1702
mp 918 974 1703
intro 1704
dne 1705
mp 232 1700 1706
intro 1707
mp 919 1708 974
mp 1206 974 1709
intro 1710
gen 1711
mp 921 974 1712
intro 1713
dne 1714
mp 1165 974 1715
intro 1716
gen 1717
mp 924 974 1718
intro 1719
dne 1720
intro 1721
gen 1722
gen 1723
mp 970 1158 1724
intro 1725
= 5 51
= 17 51
= 618 1331
imp 1729 89
all 1730
imp 1731 89
+ 1336 127
= 112 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
= 7 1331
imp 1741 89
all 1742
imp 1743 89
+ 1336 5
= 112 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
= 112 1
imp 1752 1753
imp 1740 1754
* 51 112
s 1756
= 169 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 17
= 127 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
= 7 1757
imp 1771 89
all 1772
imp 1773 89
+ 1762 5
= 127 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 104
imp 1770 1783
all 1784
= 568 518
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 516 1790
imp 1791 89
= 568 673
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 672 1797
imp 1798 89
imp 1799 104
imp 1792 1800
all 1801
all 1802
all 1803
spec 686 5 974
spec 1804 1 1805
spec 684 0 1806
spec 1785 17 1807
spec 1755 51 1808
mp 886 1809 974
mp 232 1810 974
intro 1811
mp 886 974 974
intro 1813
intro 1814
mp 888 974 1815
intro 1816
dne 1817
mp 886 1812 1818
intro 1819
mp 274 974 974
intro 1821
intro 1822
mp 888 974 1823
intro 1824
dne 1825
mp 274 1820 1826
intro 1827
mp 889 974 974
intro 1829
intro 1830
mp 891 974 1831
intro 1832
dne 1833
mp 889 1828 1834
intro 1835
mp 891 974 1703
intro 1837
dne 1838
mp 232 1836 1839
intro 1840
mp 892 1841 974
mp 1728 974 1842
intro 1843
gen 1844
mp 894 974 1845
intro 1846
dne 1847
mp 1727 974 1848
intro 1849
gen 1850
mp 897 974 1851
intro 1852
dne 1853
intro 1854
gen 1855
mp 901 1726 1856
intro 1857
imp 925 89
all 1859
imp 1860 89
imp 873 1861
all 1862
imp 898 89
all 1864
imp 1865 89
ind 873
spec 1864 51 974
mp 286 1868 974
intro 1869
mp 1866 1867 1870
imp 1055 89
all 1872
imp 1873 89
spec 1872 58 974
* 619 112
s 1876
+ 1877 1
= 1878 1030
imp 1879 89
all 1880
imp 1881 89
+ 1035 1876
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 89
imp 1027 1891
imp 1892 89
imp 1893 89
imp 232 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 959 1902
spec 869 5 974
spec 1903 1 1904
mp 828 1905 974
mp 867 1875 1906
intro 1907
mp 1874 974 1908
intro 1909
gen 1910
mp 872 974 1911
intro 1912
dne 1913
intro 1914
gen 1915
mp 1863 1871 1916
mp 874 1858 1917
intro 1918
* 619 127
s 1920
+ 1921 1
= 1922 1030
imp 1923 89
all 1924
imp 1925 89
+ 1035 1920
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1926 1932
imp 1933 89
imp 1934 89
imp 1027 1935
imp 1936 89
imp 1937 89
imp 232 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
= 169 1246
imp 1947 89
all 1948
imp 1949 89
imp 1950 271
all 1951
all 1952
* 829 420
s 1954
+ 1955 1
* 1516 5
s 1957
= 1956 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 1954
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
imp 232 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
= 7 437
imp 1984 89
all 1985
imp 1986 89
* 1 437
+ 1988 5
= 568 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 251
imp 1950 1997
all 1998
all 1999
imp 2000 89
imp 1971 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
* 1547 5
s 2009
= 721 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 112
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
imp 584 251
imp 1413 2024
all 2025
all 2026
imp 2027 89
imp 2023 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
* 354 17
= 779 748
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 745 2042
imp 2043 89
imp 2044 251
imp 739 2045
all 2046
all 2047
imp 2048 89
imp 735 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
all 2057
all 2058
spec 771 5 974
spec 2059 1 2060
spec 769 354 2061
spec 2036 2037 2062
imp 1413 271
all 2064
all 2065
* 1020 568
s 2067
+ 2068 1
= 2069 2010
imp 2070 89
all 2071
imp 2072 89
+ 2015 2067
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2073 2079
imp 2080 89
imp 2081 89
imp 2066 2082
imp 2083 89
imp 2084 89
imp 232 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
s 1238
= 169 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 271
all 2099
all 2100
* 1246 575
s 2102
+ 2103 1
s 1246
* 2105 5
s 2106
= 2104 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 2102
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2120 89
imp 2101 2121
imp 2122 89
imp 2123 89
imp 232 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
= 112 225
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 223 2137
imp 2138 89
= 420 263
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 261 2144
imp 2145 89
imp 1230 2146
imp 1413 2147
all 2148
all 2149
= 112 2074
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2073 2155
imp 2156 89
imp 2157 89
imp 2150 2158
imp 2159 89
imp 2160 89
imp 2139 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
spec 2130 5 974
spec 2164 1 974
= 217 1757
imp 2169 89
all 2170
imp 2171 89
+ 1762 51
= 127 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
= 287 829
imp 2181 89
all 2182
imp 2183 89
= 287 1020
imp 2185 89
all 2186
imp 2187 89
* 51 127
s 2189
= 7 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 5
= 420 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
imp 2203 1752
imp 2188 2204
spec 1999 0 974
spec 2205 51 2206
spec 291 420 974
mp 2184 2207 2208
mp 2180 2209 974
mp 232 974 2210
= 5 575
imp 2212 89
* 255 420
s 2214
= 254 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 252
= 568 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
+ 255 1
= 2229 1246
imp 2230 89
all 2231
imp 2232 89
+ 1391 1
= 2234 1409
imp 2235 89
all 2236
imp 2237 89
* 1391 568
s 2239
= 7 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 5
= 575 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
* 1391 127
s 2254
= 7 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 5
= 420 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2253 2268
imp 2238 2269
imp 755 1996
imp 2098 2271
all 2272
spec 2273 6 974
spec 2270 58 2274
= 2234 6
imp 2276 89
all 2277
imp 2278 89
imp 1451 2279
spec 175 6 974
spec 2280 575 2281
mp 1059 2282 974
mp 2233 2275 2283
= 721 779
imp 2285 89
all 2286
imp 2287 89
* 354 568
s 2289
= 7 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 5
= 575 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 1390 2240
imp 2304 89
all 2305
imp 2306 89
+ 2245 1388
= 575 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2303 2315
imp 2288 2316
* 255 575
s 2318
= 254 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 252
= 746 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
imp 755 2332
imp 1242 2333
all 2334
spec 2335 5 974
spec 2317 1 2336
mp 1059 2337 974
all 2273
v n11
s 2340
= 169 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 789
all 2346
all 2347
= 721 1409
imp 2349 89
all 2350
imp 2351 89
imp 680 2303
imp 2352 2353
imp 2348 2354
v n12
s 2356
= 169 2357
imp 2358 89
all 2359
imp 2360 89
* 168 779
s 2362
= 7 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 5
= 1238 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
imp 2376 755
imp 2361 2377
all 2378
all 2379
imp 1996 755
imp 2098 2381
imp 2380 2382
all 2383
* 168 1238
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 5
= 2340 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 788
imp 567 2400
all 2401
all 2402
imp 584 788
imp 796 2404
imp 2403 2405
all 2406
all 2407
* 168 2340
s 2409
= 7 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 5
= 2356 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
= 1238 577
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 574 2428
imp 2429 89
imp 2423 2430
imp 567 2431
all 2432
all 2433
= 746 699
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 697 2439
imp 2440 89
imp 2441 2376
imp 796 2442
imp 2434 2443
all 2444
all 2445
all 2446
* 168 2356
s 2448
= 7 2449
imp 2450 89
all 2451
imp 2452 89
v n13
* 1 2449
+ 2455 5
= 2454 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2453 2461
imp 2462 89
imp 2463 584
imp 567 2464
all 2465
all 2466
imp 803 2399
imp 796 2468
imp 2467 2469
all 2470
all 2471
all 2472
all 2473
v n14
= 2475 781
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 778 2480
imp 2481 89
imp 2482 584
imp 567 2483
all 2484
all 2485
= 2356 577
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 574 2491
imp 2492 89
imp 803 2493
imp 796 2494
imp 2486 2495
all 2496
all 2497
all 2498
all 2499
all 2500
spec 812 420 974
spec 2501 127 2502
spec 2474 112 2503
spec 2447 17 2504
spec 2408 1020 2505
spec 2384 5 2506
spec 2355 1 2507
mp 2339 2508 974
mp 1950 2509 974
mp 251 2510 974
mp 1996 2338 2511
mp 2228 2284 2512
intro 2513
= 25 746
imp 2515 89
all 2516
imp 2517 89
= 17 1
imp 2519 89
imp 2520 1451
imp 121 2521
spec 210 5 974
spec 2522 575 2523
= 721 6
imp 2525 89
all 2526
imp 2527 89
imp 2528 121
spec 323 5 974
spec 2529 575 2530
mp 1950 2531 974
mp 2518 2524 2532
mp 2213 2533 974
mp 1059 2514 2534
mp 270 974 2535
intro 2536
* 6 17
s 2538
+ 2539 1
s 6
* 2541 127
s 2542
= 2540 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 2538
= 420 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
subst 1101 5 575 974 1103
* 1409 5
s 2558
+ 2559 1
s 1409
* 2561 127
s 2562
= 2560 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 2558
= 420 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
* 1246 112
s 2577
= 7 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 5
= 127 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
+ 1020 1
= 2592 2578
imp 2593 89
all 2594
imp 2595 89
+ 2583 575
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
+ 1246 1
* 1409 127
s 2606
= 2605 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 746
= 420 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
= 7 2607
imp 2621 89
all 2622
imp 2623 89
+ 2612 5
= 420 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
= 575 1
imp 2632 2633
imp 2620 2634
* 2094 420
s 2636
= 169 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 17
= 568 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 2637
imp 2651 89
all 2652
imp 2653 89
+ 2642 5
= 568 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 104
imp 2650 2663
all 2664
= 169 2290
imp 2666 89
all 2667
imp 2668 89
+ 2295 17
= 575 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2303 104
imp 2677 2678
all 2679
all 2680
= 746 518
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 516 2686
imp 2687 89
= 746 673
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 672 2693
imp 2694 89
imp 2695 104
imp 2688 2696
all 2697
all 2698
all 2699
spec 686 112 974
spec 2700 17 2701
spec 2681 575 2702
spec 2665 568 2703
spec 2635 1 2704
* 1246 420
s 2706
= 2592 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 575
= 568 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
= 2605 1246
imp 2721 89
all 2722
imp 2723 89
+ 1409 1
= 2725 1409
imp 2726 89
all 2727
imp 2728 89
* 1409 568
s 2730
= 7 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 5
= 575 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 2632
imp 2729 2745
spec 2273 575 974
spec 2746 568 2747
spec 92 1020 974
mp 2724 2748 2749
mp 2720 2750 974
mp 2604 2705 2751
= 169 481
imp 2753 89
all 2754
imp 2755 89
* 1 481
+ 2757 17
= 420 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
subst 2765 5 575 974 974
mp 2591 2752 2766
subst 2576 568 1 2767 974
subst 2556 575 5 2557 2768
mp 270 974 2769
intro 2770
mp 2213 2537 2771
intro 2772
dne 2773
intro 2774
intro 2775
gen 2776
gen 2777
mp 1953 974 2778
mp 1971 2779 974
intro 2780
mp 1974 2211 2781
intro 2782
mp 1977 2168 2783
intro 2784
mp 2166 2167 2785
intro 2786
intro 2787
mp 2000 974 974
intro 2789
intro 2790
mp 2002 974 2791
intro 2792
dne 2793
mp 2000 2788 2794
intro 2795
mp 1971 974 974
intro 2797
intro 2798
mp 2002 974 2799
intro 2800
dne 2801
mp 1971 2796 2802
intro 2803
mp 2003 2804 974
mp 2132 974 2805
intro 2806
gen 2807
mp 2005 974 2808
intro 2809
dne 2810
mp 2093 974 2811
intro 2812
gen 2813
mp 2008 2063 2814
intro 2815
dne 2816
intro 2817
mp 735 974 974
intro 2819
intro 2820
mp 818 974 2821
intro 2822
dne 2823
mp 735 2818 2824
intro 2825
mp 816 974 974
intro 2827
intro 2828
mp 818 974 2829
intro 2830
dne 2831
mp 816 2826 2832
intro 2833
mp 819 974 974
intro 2835
intro 2836
mp 821 974 2837
intro 2838
dne 2839
mp 819 2834 2840
intro 2841
mp 821 974 1703
intro 2843
dne 2844
mp 232 2842 2845
intro 2846
mp 822 2847 974
mp 1983 974 2848
intro 2849
gen 2850
mp 824 974 2851
intro 2852
dne 2853
mp 1946 974 2854
intro 2855
gen 2856
mp 827 974 2857
intro 2858
dne 2859
intro 2860
gen 2861
gen 2862
mp 870 1919 2863
intro 2864
* 354 575
s 2866
= 7 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 5
= 746 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
all 2881
imp 788 89
all 2883
imp 2884 89
= 1238 244
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 242 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
all 2895
spec 391 568 974
spec 2896 420 2897
spec 2885 5 2898
= 169 2867
imp 2900 89
all 2901
imp 2902 89
+ 2872 17
= 746 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
* 617 746
s 2912
= 7 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 5
= 779 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
* 617 568
s 2927
= 169 2928
imp 2929 89
all 2930
imp 2931 89
* 1 2928
+ 2933 17
= 575 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2932 2939
imp 2940 89
= 7 2928
imp 2942 89
all 2943
imp 2944 89
+ 2933 5
= 575 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2953 104
imp 2941 2954
* 619 575
s 2956
= 169 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 17
= 746 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
= 7 2957
imp 2971 89
all 2972
imp 2973 89
+ 2962 5
= 746 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 104
imp 2970 2983
all 2984
* 354 746
s 2986
= 169 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 17
= 779 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
= 7 2987
imp 3001 89
all 3002
imp 3003 89
+ 2992 5
= 779 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 104
imp 3000 3013
all 3014
all 3015
= 1238 518
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 516 3021
imp 3022 89
= 1238 673
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 672 3028
imp 3029 89
imp 3030 104
imp 3023 3031
all 3032
all 3033
all 3034
spec 686 420 974
spec 3035 127 3036
spec 3016 17 3037
spec 2985 1 3038
spec 2955 5 3039
= 721 127
imp 3041 89
all 3042
imp 3043 89
= 618 420
imp 3045 89
all 3046
imp 3047 89
imp 2926 2953
imp 3048 3049
imp 739 2377
all 3051
spec 3052 17 974
spec 3050 1 3053
mp 3044 3054 974
mp 2880 3055 974
mp 1387 3040 3056
mp 1589 3057 974
subst 2926 1 5 3058 974
mp 2911 974 3059
intro 3060
gen 3061
mp 2882 2899 3062
intro 3063
dne 3064
intro 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
gen 3073
gen 3074
mp 813 2865 3075
intro 3076
imp 419 339
imp 300 3078
all 3079
+ 420 17
+ 3081 1
= 3082 5
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 3089 89
imp 300 3090
imp 3091 89
imp 3092 89
all 3093
+ 568 112
+ 3095 1
= 3096 5
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 342 3101
imp 3102 89
imp 3103 89
imp 300 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
spec 352 113 974
spec 3109 5 3110
= 618 934
imp 3112 89
all 3113
imp 3114 89
+ 939 127
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 788 251
imp 929 3124
all 3125
all 3126
imp 3127 89
imp 3123 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 755 706
imp 739 3137
all 3138
all 3139
imp 3140 89
all 3141
+ 420 1
= 3143 5
imp 3144 89
all 3145
imp 3146 89
= 8 420
imp 3148 89
all 3149
imp 3150 89
imp 3151 339
imp 300 3152
all 3153
+ 568 1
= 3155 5
imp 3156 89
all 3157
imp 3158 89
imp 788 706
imp 929 3160
all 3161
all 3162
imp 3163 89
all 3164
imp 3165 89
imp 3159 3166
imp 3154 3167
imp 300 3168
= 1434 5
imp 3170 89
all 3171
imp 3172 89
imp 2376 706
imp 567 3174
all 3175
all 3176
imp 3177 89
all 3178
imp 3179 89
imp 3173 3180
imp 342 3181
imp 300 3182
all 3183
= 2340 577
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 574 3189
imp 3190 89
imp 3191 706
imp 567 3192
all 3193
all 3194
imp 3195 89
all 3196
imp 3197 89
imp 1447 3198
imp 342 3199
imp 300 3200
all 3201
all 3202
spec 719 127 974
spec 3203 112 3204
spec 3184 17 3205
spec 3169 1 3206
mp 300 3207 974
mp 3080 3208 974
= 3143 3081
imp 3210 89
all 3211
imp 3212 89
= 3155 3095
imp 3214 89
all 3215
imp 3216 89
imp 3100 3159
imp 3217 3218
= 1434 17
imp 3220 89
all 3221
imp 3222 89
imp 108 3173
imp 3223 3224
all 3225
+ 127 5
spec 125 127 974
spec 3226 3227 3228
spec 3219 1 3229
= 3227 3227
spec 3211 5 974
refl 3227
law 3233
mp 3231 3232 3234
intro 3235
mp 3213 3230 3236
mp 3086 3237 974
mp 3147 3209 3238
= 1515 1064
imp 3240 89
all 3241
imp 3242 89
+ 1069 420
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 2376 251
imp 1059 3252
all 3253
all 3254
imp 3255 89
imp 3251 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 618 1877
imp 3265 89
all 3266
imp 3267 89
* 1 1877
+ 3269 127
= 5 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
= 127 1989
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 1987 3282
imp 3283 89
= 112 1989
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 1987 3289
imp 3290 89
imp 3284 3291
imp 929 3292
all 3293
all 3294
imp 3295 89
imp 3277 3296
imp 3297 89
imp 3298 89
all 3299
imp 3151 472
imp 300 3301
all 3302
= 8 568
imp 3304 89
all 3305
imp 3306 89
imp 3307 553
imp 300 3308
all 3309
* 829 127
s 3311
= 169 3312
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
= 420 577
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 574 3330
imp 3331 89
imp 3332 591
imp 1059 3333
all 3334
all 3335
imp 3336 89
imp 3325 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 335 3342
imp 3310 3343
imp 549 3344
imp 335 424
imp 300 3346
all 3347
= 5 1582
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 1581 3353
imp 3354 89
= 568 748
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 745 3360
imp 3361 89
= 112 748
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 745 3367
imp 3368 89
imp 3362 3369
imp 567 3370
all 3371
all 3372
imp 3373 89
imp 3355 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 419 3379
imp 3348 3380
imp 415 3381
all 3382
spec 607 1 974
spec 606 5 3384
spec 3383 112 3385
spec 3345 17 3386
mp 296 3387 974
mp 3303 3388 974
= 3096 17
imp 3390 89
all 3391
imp 3392 89
= 113 3095
imp 3394 89
all 3395
imp 3396 89
+ 575 127
= 128 3398
imp 3399 89
all 3400
imp 3401 89
+ 3398 1
= 3403 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 691
imp 3402 3408
= 3143 17
imp 3410 89
all 3411
imp 3412 89
imp 108 3147
imp 3413 3414
all 3415
spec 125 17 974
spec 3416 3081 3417
spec 3409 5 3418
+ 17 420
= 3420 3081
spec 3395 420 974
+ 1 112
= 113 3423
spec 15 17 974
spec 3424 420 3425
mp 3421 3422 3426
intro 3427
mp 3397 3419 3428
mp 3393 3429 974
mp 117 3389 3430
= 1623 1174
imp 3432 89
all 3433
imp 3434 89
+ 1179 568
= 17 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3435 3441
imp 3442 89
imp 2399 251
imp 1169 3444
all 3445
all 3446
imp 3447 89
imp 3443 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
spec 3454 1 974
imp 788 3291
imp 929 3458
all 3459
all 3460
imp 3461 89
imp 3277 3462
imp 3463 89
spec 3259 17 974
mp 3277 974 974
= 420 2296
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 2294 3471
imp 3472 89
= 127 2296
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 2294 3478
imp 3479 89
imp 3473 3480
imp 1442 3481
= 420 748
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 745 3487
imp 3488 89
imp 3362 3489
imp 1169 3490
all 3491
spec 3492 5 974
spec 3482 1 3493
mp 929 3494 974
* 354 779
s 3496
= 7 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 5
= 1238 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3510 3473
imp 1442 3511
imp 2399 3362
imp 1169 3513
all 3514
spec 3515 5 974
spec 3512 1 3516
mp 929 3517 974
mp 788 3518 974
mp 3284 3495 3519
intro 3520
intro 3521
gen 3522
gen 3523
mp 3461 3466 3524
intro 3525
mp 3464 3465 3526
intro 3527
mp 3261 3457 3528
intro 3529
intro 3530
mp 3295 974 974
intro 3532
intro 3533
mp 3297 974 3534
intro 3535
dne 3536
mp 3295 3531 3537
intro 3538
intro 3466
intro 3540
mp 3297 974 3541
intro 3542
dne 3543
mp 3277 3539 3544
intro 3545
mp 3298 3546 974
mp 3456 974 3547
intro 3548
gen 3549
mp 3300 3431 3550
intro 3551
dne 3552
mp 3264 974 3553
intro 3554
gen 3555
mp 3142 3239 3556
intro 3557
dne 3558
intro 3559
mp 3086 974 974
intro 3561
intro 3562
mp 3088 974 3563
intro 3564
dne 3565
mp 3086 3560 3566
intro 3567
mp 3080 974 974
intro 3569
intro 3570
mp 3088 974 3571
intro 3572
dne 3573
mp 3080 3568 3574
intro 3575
mp 3089 974 974
intro 3577
intro 3578
mp 3091 974 3579
intro 3580
dne 3581
mp 3089 3576 3582
intro 3583
mp 300 974 974
intro 3585
intro 3586
mp 3091 974 3587
intro 3588
dne 3589
mp 300 3584 3590
intro 3591
mp 3092 3592 974
mp 3136 974 3593
intro 3594
gen 3595
mp 3094 3111 3596
intro 3597
dne 3598
gen 3599
gen 3600
gen 3601
gen 3602
mp 772 3077 3603
intro 3604
= 169 127
imp 3606 89
all 3607
imp 3608 89
imp 755 3291
imp 3609 3610
all 3611
all 3612
imp 3613 89
all 3614
imp 3615 89
imp 335 3616
all 3617
= 25 17
imp 3619 89
all 3620
imp 3621 89
spec 3617 5 974
spec 92 5 974
mp 3622 3623 3624
intro 3625
= 169 617
imp 3627 89
all 3628
imp 3629 89
imp 3630 3610
all 3631
all 3632
imp 3633 89
all 3634
imp 3635 89
imp 479 3636
imp 3617 3637
all 3638
= 2 17
imp 3640 89
all 3641
imp 3642 89
imp 236 707
all 3644
all 3645
imp 3646 89
all 3647
imp 3648 89
imp 3643 3649
ind 3617
= 0 244
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 242 3656
imp 3657 89
imp 1996 3658
imp 236 3659
all 3660
all 3661
spec 3647 0 974
= 169 17
imp 3664 89
all 3665
imp 3666 89
spec 181 5 974
= 721 0
imp 3669 89
all 3670
imp 3671 89
imp 97 1451
imp 3672 3673
spec 1464 0 1465
spec 3674 5 3675
mp 236 3676 974
spec 97 5 974
mp 3643 3677 3678
mp 3667 3668 3679
intro 3680
dne 3681
intro 3682
intro 3683
gen 3684
gen 3685
mp 3662 3663 3686
intro 3687
intro 3688
mp 3650 3651 3689
mp 335 974 974
= 169 619
imp 3692 89
all 3693
imp 3694 89
imp 788 591
imp 3695 3696
all 3697
all 3698
imp 3699 89
all 3700
imp 3701 89
imp 2303 89
all 3703
imp 755 89
all 3705
imp 3706 89
= 779 244
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 242 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
all 3717
spec 391 420 974
spec 3718 127 3719
spec 3707 5 3720
imp 2376 3369
imp 833 3722
all 3723
all 3724
imp 3725 89
all 3726
imp 3727 89
* 617 420
s 3729
= 169 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 17
= 5 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3489 3369
imp 739 3744
all 3745
all 3746
imp 3747 89
imp 3743 3748
imp 3749 89
imp 3750 89
all 3751
= 287 420
imp 3753 89
all 3754
imp 3755 89
= 59 568
imp 3757 89
all 3758
imp 3759 89
imp 3151 3760
imp 300 3761
all 3762
* 619 568
s 3764
= 169 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 17
= 5 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
= 568 781
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 778 3783
imp 3784 89
= 112 781
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 778 3790
imp 3791 89
imp 3785 3792
imp 929 3793
all 3794
all 3795
imp 3796 89
imp 3778 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3151 3802
imp 3763 3803
imp 3756 3804
= 287 568
imp 3806 89
all 3807
imp 3808 89
= 59 575
imp 3810 89
all 3811
imp 3812 89
imp 335 3813
imp 300 3814
all 3815
= 5 2904
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 2903 3821
imp 3822 89
= 575 2369
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 2367 3828
imp 3829 89
= 112 2369
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 2367 3835
imp 3836 89
imp 3830 3837
imp 567 3838
all 3839
all 3840
imp 3841 89
imp 3823 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3307 3847
imp 3816 3848
imp 3809 3849
all 3850
= 746 577
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 574 3856
imp 3857 89
imp 3858 591
imp 567 3859
all 3860
all 3861
imp 3862 89
imp 563 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 335 3868
imp 556 3869
imp 549 3870
all 3871
all 3872
spec 607 5 974
spec 3873 112 3874
spec 3851 17 3875
spec 3805 1 3876
mp 415 3877 974
= 8 575
imp 3879 89
all 3880
imp 3881 89
imp 3882 3760
imp 300 3883
spec 3884 1 974
mp 300 3885 974
= 128 568
imp 3887 89
all 3888
imp 3889 89
= 25 420
imp 3891 89
all 3892
imp 3893 89
imp 3147 108
imp 3894 3895
spec 125 1 974
spec 124 112 3897
spec 3896 420 3898
mp 419 3899 974
mp 3890 3900 974
mp 3307 3886 3901
intro 3902
intro 3903
gen 3904
mp 427 3878 3905
= 1434 127
imp 3907 89
all 3908
imp 3909 89
imp 1447 108
imp 2518 3911
spec 124 568 3897
spec 3912 112 3913
* 617 575
s 3915
= 7 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 5
= 746 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
= 8 746
imp 3930 89
all 3931
imp 3932 89
imp 3929 3933
= 8 779
imp 3935 89
all 3936
imp 3937 89
imp 788 3938
all 3939
= 8 1238
imp 3941 89
all 3942
imp 3943 89
imp 2892 3944
all 3945
all 3946
spec 612 568 974
spec 3947 420 3948
spec 3940 17 3949
spec 3934 1 3950
mp 2303 3951 974
mp 3882 3914 3952
mp 3910 3953 974
mp 419 3906 3954
imp 2399 3792
imp 1024 3956
all 3957
all 3958
imp 3959 89
all 3960
imp 3961 89
spec 3960 1 974
= 5 420
imp 3964 89
= 721 575
imp 3966 89
all 3967
imp 3968 89
= 568 3005
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3004 3974
imp 3975 89
= 127 3005
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3004 3981
imp 3982 89
imp 3976 3983
imp 3969 3984
= 420 2369
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 2367 3990
imp 3991 89
imp 3830 3992
imp 1059 3993
all 3994
spec 3995 5 974
spec 3985 1 3996
mp 739 3997 974
* 354 1238
s 3999
= 7 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 5
= 2340 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
imp 4013 3976
imp 3969 4014
imp 2423 3830
imp 1059 4016
all 4017
spec 4018 5 974
spec 4015 1 4019
mp 739 4020 974
mp 2376 4021 974
mp 3489 3998 4022
intro 4023
= 25 568
imp 4025 89
all 4026
imp 4027 89
spec 2522 420 2523
spec 2529 420 2530
mp 833 4030 974
mp 4028 4029 4031
mp 3965 4032 974
mp 739 4024 4033
mp 3369 974 4034
intro 4035
* 6 746
s 4037
= 169 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 17
= 127 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
subst 1101 5 420 974 1103
* 829 779
s 4053
= 7 4054
imp 4055 89
all 4056
imp 4057 89
* 1 4054
+ 4059 5
= 1238 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4058 4065
imp 4066 89
* 1020 746
s 4068
= 7 4069
imp 4070 89
all 4071
imp 4072 89
* 1 4069
+ 4074 5
= 127 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4073 4080
imp 4081 89
= 618 4054
imp 4083 89
all 4084
imp 4085 89
+ 4059 127
= 1238 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4086 4092
imp 4093 89
* 1020 1238
s 4095
= 1515 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 420
= 2340 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
= 7 4096
imp 4110 89
all 4111
imp 4112 89
+ 4101 5
= 2340 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 1544
imp 4109 4122
* 1246 2340
s 4124
= 169 4125
imp 4126 89
all 4127
imp 4128 89
* 1 4125
+ 4130 17
= 2356 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4129 4136
imp 4137 89
= 7 4125
imp 4139 89
all 4140
imp 4141 89
+ 4130 5
= 2356 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 104
imp 4138 4151
all 4152
* 354 2356
s 4154
= 169 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 17
= 2454 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
= 7 4155
imp 4169 89
all 4170
imp 4171 89
+ 4160 5
= 2454 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 104
imp 4168 4181
all 4182
all 4183
= 2475 518
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 516 4189
imp 4190 89
= 2475 673
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 672 4196
imp 4197 89
imp 4198 104
imp 4191 4199
all 4200
all 4201
all 4202
spec 686 779 974
spec 4203 746 4204
spec 4184 420 4205
spec 4153 112 4206
spec 4123 1 4207
mp 4094 4208 974
mp 4067 4209 974
subst 4082 112 1 4210 974
intro 4211
* 6 1238
s 4213
= 169 4214
imp 4215 89
all 4216
imp 4217 89
* 1 4214
+ 4219 17
= 2340 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4218 4225
imp 4226 89
= 1 568
refl 420
law 4229
subst 4228 420 5 4052 4230
subst 4227 5 420 4231 974
mp 4067 4212 4232
subst 4051 420 5 4052 4233
mp 3369 974 4234
intro 4235
mp 3965 4036 4236
intro 4237
dne 4238
intro 4239
intro 4240
gen 4241
gen 4242
mp 3725 3963 4243
intro 4244
intro 4245
mp 3747 974 974
intro 4247
intro 4248
mp 3749 974 4249
intro 4250
dne 4251
mp 3747 4246 4252
intro 4253
mp 3743 974 974
intro 4255
intro 4256
mp 3749 974 4257
intro 4258
dne 4259
mp 3743 4254 4260
intro 4261
mp 3750 4262 974
mp 3962 974 4263
intro 4264
gen 4265
mp 3752 3955 4266
intro 4267
dne 4268
mp 3728 974 4269
intro 4270
gen 4271
mp 3704 3721 4272
intro 4273
dne 4274
mp 3702 974 4275
intro 4276
gen 4277
mp 3615 3691 4278
intro 4279
dne 4280
intro 4281
= 25 168
imp 4283 89
all 4284
imp 4285 89
imp 186 108
imp 4286 4287
spec 124 193 3897
spec 4288 17 4289
spec 102 1 974
mp 102 4290 4291
mp 479 4292 974
mp 335 4282 4293
intro 4294
intro 4295
gen 4296
mp 3639 3690 4297
mp 3618 3626 4298
intro 4299
intro 4300
intro 4301
gen 4302
gen 4303
gen 4304
gen 4305
mp 720 3605 4306
intro 4307
+ 526 5
= 4309 420
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 672 4314
imp 4315 89
+ 526 17
= 4317 420
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 516 4322
imp 4323 89
= 721 3730
imp 4325 89
all 4326
imp 4327 89
* 3730 1
+ 4329 112
= 4330 568
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
= 7 3730
imp 4338 89
all 4339
imp 4340 89
+ 4329 5
= 4342 568
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4341 4347
imp 4348 89
imp 4349 2519
imp 4337 4350
* 3765 1
+ 4352 17
= 4353 575
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 3769 4358
imp 4359 89
= 7 3765
imp 4361 89
all 4362
imp 4363 89
+ 4352 5
= 4365 575
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 4372 104
imp 4360 4373
all 4374
= 643 746
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 642 4380
imp 4381 89
= 360 746
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 358 4387
imp 4388 89
imp 4389 104
imp 4382 4390
all 4391
all 4392
spec 662 127 974
spec 4393 237 4394
spec 4375 5 4395
spec 4351 1 4396
+ 3735 5
= 568 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4341 4403
imp 4404 89
imp 4405 4349
* 570 1
+ 4407 5
= 4408 575
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 574 4413
imp 4414 89
imp 584 4415
all 4416
= 746 244
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 242 4422
imp 4423 89
= 374 746
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 242 4429
imp 4430 89
imp 4424 4431
all 4432
all 4433
spec 667 127 974
spec 4434 112 4435
spec 4417 17 4436
spec 4406 5 4437
mp 525 4438 974
mp 4324 4397 4439
spec 4406 1 4437
mp 680 4441 974
mp 4316 4440 4442
intro 4443
intro 4444
gen 4445
gen 4446
gen 4447
gen 4448
gen 4449
mp 687 4308 4450
intro 4451
mp 242 974 974
intro 4453
intro 4454
mp 250 974 4455
intro 4456
dne 4457
mp 242 974 4458
mp 248 974 974
intro 4460
intro 4461
mp 250 974 4462
intro 4463
dne 4464
spec 4319 1 974
* 484 5
+ 4467 17
= 4468 1
= 1 420
refl 127
law 4471
subst 4470 127 244 974 4472
= 4468 42
= 526 517
spec 66 238 974
spec 4475 1 4476
refl 374
law 4478
subst 4474 373 243 4477 4479
subst 4469 244 127 4473 4480
mp 375 4466 4481
intro 4482
mp 4321 974 4483
intro 4484
gen 4485
mp 247 4465 4486
intro 4487
dne 4488
mp 378 4459 4489
intro 4490
intro 4491
gen 4492
gen 4493
gen 4494
gen 4495
mp 668 4452 4496
intro 4497
imp 629 89
all 4499
= 112 17
+ 624 17
= 625 4502
+ 1 127
= 4504 3423
= 127 112
imp 4505 4506
+ 1 420
= 4508 13
= 420 5
imp 4509 4510
all 4511
spec 46 112 974
spec 4512 17 4513
spec 4507 624 4514
+ 1207 127
= 4516 1
= 568 1
+ 1274 112
+ 1207 112
= 4519 4520
imp 335 2519
imp 121 4522
spec 214 5 974
spec 4523 1 4524
= 721 619
imp 4526 89
all 4527
imp 4528 89
= 618 829
imp 4530 89
all 4531
imp 4532 89
+ 933 112
= 4534 568
+ 1274 127
= 4536 568
imp 4537 204
imp 4535 4538
imp 4533 4539
= 1515 1020
imp 4541 89
all 4542
imp 4543 89
+ 1063 127
= 4545 575
* 829 1
+ 4547 420
= 4548 575
imp 4549 204
imp 4546 4550
imp 4544 4551
all 4552
= 1623 1246
imp 4554 89
all 4555
imp 4556 89
+ 1173 420
= 4558 746
* 1020 1
+ 4560 17
= 4561 746
imp 4562 204
imp 4559 4563
imp 4557 4564
all 4565
all 4566
= 618 1409
imp 4568 89
all 4569
imp 4570 89
+ 1247 112
= 4572 779
* 1246 1
+ 4574 17
= 4575 779
imp 4576 204
imp 4573 4577
imp 4571 4578
all 4579
all 4580
all 4581
= 625 1238
= 628 1238
imp 4584 204
imp 4583 4585
imp 623 4586
all 4587
all 4588
all 4589
all 4590
spec 637 420 974
spec 4591 127 4592
spec 4582 17 4593
spec 4567 112 4594
spec 4553 1 4595
spec 4540 5 4596
mp 4529 4597 974
mp 629 4598 974
mp 626 4599 974
mp 108 4525 4600
= 1515 829
imp 4602 89
all 4603
imp 4604 89
= 4516 568
= 4519 568
imp 4607 335
imp 4606 4608
imp 4605 4609
= 1623 1020
imp 4611 89
all 4612
imp 4613 89
+ 1063 420
= 4615 575
+ 4547 127
= 4617 575
imp 4618 204
imp 4616 4619
imp 4614 4620
all 4621
= 2592 1246
imp 4623 89
all 4624
imp 4625 89
+ 1173 568
= 4627 746
imp 4628 4563
imp 4626 4629
all 4630
all 4631
spec 4582 112 4593
spec 4632 17 4633
spec 4622 5 4634
spec 4610 1 4635
mp 623 4636 974
mp 626 4637 974
mp 629 4638 974
mp 204 4601 4639
subst 1101 5 1 4640 1103
subst 986 1 5 4641 988
refl 4502
law 4643
subst 4521 5 1 4642 4644
= 1 4534
refl 628
law 4647
subst 4646 628 420 974 4648
subst 4518 628 4502 4645 4649
subst 4517 420 4502 4650 974
mp 4503 4515 4651
mp 4501 974 4652
intro 4653
gen 4654
mp 4500 974 4655
intro 4656
dne 4657
mp 37 974 4658
intro 4659
gen 4660
mp 646 974 4661
intro 4662
dne 4663
intro 4664
mp 654 974 974
intro 4666
intro 4667
mp 656 974 4668
intro 4669
dne 4670
mp 654 4665 4671
intro 4672
mp 358 974 974
intro 4674
intro 4675
mp 656 974 4676
intro 4677
dne 4678
mp 358 4673 4679
intro 4680
mp 657 4681 974
intro 4682
mp 647 974 974
intro 4684
intro 4685
mp 649 974 4686
intro 4687
dne 4688
mp 647 4683 4689
intro 4690
mp 642 974 974
intro 4692
intro 4693
mp 649 974 4694
intro 4695
dne 4696
mp 642 4691 4697
intro 4698
mp 650 4699 974
intro 4700
intro 4701
gen 4702
gen 4703
gen 4704
gen 4705
mp 663 4498 4706
intro 4707
s 4516
+ 4709 1
= 4710 4516
imp 4711 89
all 4712
imp 4713 89
spec 181 625 974
+ 4534 1
= 4716 4516
imp 4717 89
all 4718
imp 4719 89
= 4710 4534
imp 4721 89
all 4722
imp 4723 89
+ 1628 420
s 4725
+ 4726 1
* 829 17
+ 4728 127
= 4727 4729
imp 4730 89
all 4731
imp 4732 89
+ 4729 1
= 4734 5
imp 4735 89
all 4736
imp 4737 89
= 4727 5
imp 4739 89
all 4740
imp 4741 89
imp 4738 4742
imp 4733 4743
* 1020 127
+ 4745 568
s 4746
+ 4747 1
= 4748 17
imp 4749 89
all 4750
imp 4751 89
= 4748 5
imp 4753 89
all 4754
imp 4755 89
imp 108 4756
imp 4752 4757
all 4758
s 625
spec 125 4760 974
spec 4759 628 4761
spec 4744 625 4762
+ 1207 619
+ 4764 1
= 4765 4534
imp 4766 89
all 4767
imp 4768 89
= 4710 4764
imp 4770 89
all 4771
imp 4772 89
+ 1628 829
= 4727 4774
imp 4775 89
all 4776
imp 4777 89
+ 4774 1
= 4779 5
imp 4780 89
all 4781
imp 4782 89
imp 4783 4742
imp 4778 4784
+ 624 617
spec 4759 4786 4761
spec 4785 628 4787
+ 1207 617
+ 4789 1
= 4790 4764
imp 4791 89
all 4792
imp 4793 89
= 4710 4789
imp 4795 89
all 4796
imp 4797 89
+ 1628 619
= 4727 4799
imp 4800 89
all 4801
imp 4802 89
+ 4799 1
= 4804 5
imp 4805 89
all 4806
imp 4807 89
imp 4808 4742
imp 4803 4809
+ 624 354
spec 4759 4811 4761
spec 4810 4786 4812
= 4760 4811
= 4709 1
imp 4815 4742
spec 110 4760 974
spec 4816 4811 4817
= 1 4789
addS 624 112
law 4820
refl 4811
law 4822
subst 4819 4811 4760 4821 4823
mp 4814 4818 4824
mp 4798 4813 4825
+ 1207 1
= 4827 1207
imp 4828 89
all 4829
imp 4830 89
+ 1628 1
= 4832 1628
imp 4833 89
all 4834
imp 4835 89
= 1515 5
imp 4837 89
all 4838
imp 4839 89
+ 1628 5
= 4804 4841
imp 4842 89
all 4843
imp 4844 89
imp 4840 4845
imp 4836 4846
+ 4745 1
= 4848 4745
imp 4849 89
all 4850
imp 4851 89
+ 4745 17
+ 4853 1
+ 4745 5
= 4854 4855
imp 4856 89
all 4857
imp 4858 89
imp 108 4859
imp 4852 4860
all 4861
+ 2706 1
= 4863 112
imp 4864 89
all 4865
imp 4866 89
+ 2706 17
+ 4868 1
= 4869 135
imp 4870 89
all 4871
imp 4872 89
imp 108 4873
imp 4867 4874
all 4875
all 4876
spec 144 624 974
spec 4877 624 4878
spec 4862 354 4879
spec 4847 617 4880
spec 92 624 974
mp 4831 4881 4882
mp 623 4883 974
mp 4794 4826 4884
mp 4773 4788 4885
+ 933 1
= 4887 4534
imp 4888 89
all 4889
imp 4890 89
= 4765 933
imp 4892 89
all 4893
imp 4894 89
= 4779 4728
imp 4896 89
all 4897
imp 4898 89
+ 4728 1
= 4900 5
imp 4901 89
all 4902
imp 4903 89
imp 4904 4783
imp 4899 4905
+ 4745 1020
+ 4907 1
= 4908 17
imp 4909 89
all 4910
imp 4911 89
= 4908 5
imp 4913 89
all 4914
imp 4915 89
imp 108 4916
imp 4912 4917
all 4918
spec 125 4786 974
spec 4919 627 4920
spec 4906 628 4921
* 619 168
+ 4923 1
= 4924 933
imp 4925 89
all 4926
imp 4927 89
= 4765 4923
imp 4929 89
all 4930
imp 4931 89
* 829 354
= 4779 4933
imp 4934 89
all 4935
imp 4936 89
+ 4933 1
= 4938 5
imp 4939 89
all 4940
imp 4941 89
imp 4942 4783
imp 4937 4943
* 617 6
spec 4919 4945 4920
spec 4944 627 4946
= 4786 4945
= 4764 1
imp 4949 4783
spec 110 4786 974
spec 4950 4945 4951
= 1 4923
mulS 617 5
law 4954
refl 4945
law 4956
subst 4953 4945 4786 4955 4957
mp 4948 4952 4958
mp 4932 4947 4959
= 4938 1063
imp 4961 89
all 4962
imp 4963 89
imp 1451 4964
imp 1627 4965
= 2592 1020
imp 4967 89
all 4968
imp 4969 89
* 1020 17
+ 4971 1
= 4972 1173
imp 4973 89
all 4974
imp 4975 89
imp 108 4976
imp 4970 4977
all 4978
= 2605 112
imp 4980 89
all 4981
imp 4982 89
* 1246 17
+ 4984 1
= 4985 148
imp 4986 89
all 4987
imp 4988 89
imp 108 4989
imp 4983 4990
all 4991
all 4992
spec 157 617 974
spec 4993 617 4994
spec 4979 6 4995
spec 4966 1 4996
mp 1622 4997 1662
mp 186 4998 974
mp 4928 4960 4999
mp 4895 4922 5000
= 628 628
spec 4889 17 974
mp 5002 5003 4648
intro 5004
mp 4891 5001 5005
mp 4769 4886 5006
mp 4724 4763 5007
= 628 625
= 4534 1
imp 5010 4738
spec 110 628 974
spec 5011 625 5012
= 1 4516
refl 625
law 5015
subst 5014 625 420 974 5016
subst 5010 420 625 5017 974
mp 5009 5013 5018
mp 4720 5008 5019
mp 4714 4715 5020
intro 5021
imp 204 89
spec 615 1 974
spec 614 5 5024
mp 5023 5025 974
mp 186 5022 5026
intro 5027
dne 5028
intro 5029
intro 5030
intro 5031
gen 5032
gen 5033
gen 5034
gen 5035
gen 5036
gen 5037
mp 638 4708 5038
intro 5039
imp 986 89
spec 210 1 974
spec 209 5 5042
imp 343 335
spec 206 5 974
spec 5044 1 5045
mp 200 5046 974
mp 204 5043 5047
imp 2519 121
spec 110 5 974
spec 5049 1 5050
subst 986 1 5 974 988
mp 104 5051 5052
mp 108 974 5053
intro 5054
mp 5041 5048 5055
intro 5056
gen 5057
gen 5058
mp 616 5040 5059
intro 5060
+ 5 243
= 5062 127
spec 3892 243 974
* 5 484
+ 17 5065
= 5066 1
= 25 42
spec 15 5 974
spec 5068 243 5069
subst 5067 244 127 4473 5070
mp 5063 5064 5071
intro 5072
mp 3894 974 5073
intro 5074
gen 5075
mp 247 4465 5076
intro 5077
dne 5078
intro 5079
gen 5080
gen 5081
gen 5082
gen 5083
mp 613 5061 5084
intro 5085
= 7 127
imp 5087 89
all 5088
imp 5089 89
* 6 420
s 5091
* 5092 1
* 3730 17
s 5094
= 5093 5095
imp 5096 89
all 5097
imp 5098 89
imp 5090 5099
all 5100
imp 5101 89
all 5102
imp 204 424
imp 300 5104
all 5105
* 6 568
s 5107
* 5108 1
* 2290 17
s 5110
= 5109 5111
imp 5112 89
all 5113
imp 5114 89
imp 479 5115
all 5116
imp 5117 89
all 5118
imp 5119 89
imp 5106 5120
imp 415 5121
spec 498 17 974
spec 5122 5 5123
mp 549 5124 974
mp 556 5125 974
+ 3735 112
= 5 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 4328 5132
imp 5133 89
imp 755 3369
imp 739 5135
all 5136
all 5137
imp 5138 89
imp 5134 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
s 4467
* 483 420
+ 5146 17
* 5145 5147
+ 420 5148
= 5149 518
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 516 5154
imp 5155 89
* 3765 112
s 5157
* 3764 575
+ 5159 127
* 5158 5160
+ 575 5161
= 5162 577
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 574 5167
imp 5168 89
imp 584 5169
imp 567 5170
all 5171
all 5172
imp 5173 89
imp 5156 5174
imp 5175 89
s 373
* 237 127
+ 5178 5
* 5177 5179
+ 127 5180
spec 5142 5181 974
= 25 483
imp 5183 89
all 5184
imp 5185 89
imp 121 2528
spec 175 5 974
spec 5187 237 5188
= 128 483
imp 5190 89
all 5191
imp 5192 89
= 25 127
imp 5194 89
all 5195
imp 5196 89
= 113 420
imp 5198 89
all 5199
imp 5200 89
imp 3147 121
imp 5201 5202
= 128 17
imp 5204 89
all 5205
imp 5206 89
imp 108 691
imp 5207 5208
all 5209
spec 125 5 974
spec 5210 112 5211
spec 5203 237 5212
mp 5197 5213 974
+ 2189 1
= 5215 483
imp 5216 89
all 5217
imp 5218 89
= 128 2189
imp 5220 89
all 5221
imp 5222 89
* 51 420
= 3143 5224
imp 5225 89
all 5226
imp 5227 89
+ 5224 1
= 5229 5
imp 5230 89
all 5231
imp 5232 89
imp 5233 3147
imp 5228 5234
= 3155 17
imp 5236 89
all 5237
imp 5238 89
imp 108 3159
imp 5239 5240
all 5241
spec 125 112 974
spec 5242 1756 5243
spec 5235 237 5244
= 112 1756
imp 1544 3147
spec 110 112 974
spec 5247 1756 5248
= 1 2189
spec 56 112 974
refl 1756
law 5252
subst 5250 1756 112 5251 5253
mp 5246 5249 5254
mp 5223 5245 5255
= 128 127
imp 5257 89
all 5258
imp 5259 89
= 5229 624
imp 5261 89
all 5262
imp 5263 89
imp 3147 5264
imp 1112 5265
= 287 619
imp 5267 89
all 5268
imp 5269 89
+ 1330 1
= 5271 933
imp 5272 89
all 5273
imp 5274 89
imp 108 5275
imp 5270 5276
all 5277
= 5271 148
imp 5279 89
all 5280
imp 5281 89
imp 108 5282
imp 549 5283
all 5284
all 5285
spec 157 51 974
spec 5286 168 5287
spec 5278 112 5288
spec 5266 112 5289
mp 1108 5290 1121
spec 92 112 974
mp 5260 5291 5292
mp 5219 5256 5293
mp 5193 5214 5294
mp 5186 5189 5295
mp 516 974 5296
* 1 5179
+ 5298 127
* 5299 238
+ 5300 5
= 5181 5301
spec 5151 5299 974
s 526
* 5304 5147
+ 420 5305
* 1 5147
+ 5307 420
* 5308 484
+ 5309 17
= 5306 5310
s 4329
* 3729 568
+ 5313 5
* 5312 5314
+ 568 5315
* 1 5314
+ 5317 568
* 5318 3730
+ 5319 5
= 5316 5320
all 5321
s 4352
* 3764 17
+ 5324 5
* 5323 5325
+ 17 5326
* 1 5325
+ 5328 17
* 5329 3765
+ 5330 5
= 5327 5331
all 5332
all 5333
spec 511 237 974
spec 5334 127 5335
spec 5322 5 5336
spec 5311 1 5337
mp 5302 5303 5338
intro 5339
mp 5153 5297 5340
intro 5341
mp 5156 974 5342
= 4407 5161
imp 5344 89
all 5345
imp 5346 89
* 2867 1
= 5348 5
imp 5349 89
all 5350
imp 5351 89
+ 746 5
= 5353 2904
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 2903 5358
imp 5359 89
imp 5352 5360
imp 2911 5361
+ 5313 112
* 5095 5363
= 169 2913
imp 5365 89
all 5366
imp 5367 89
+ 2918 17
= 779 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
* 2913 1
= 5377 5
imp 5378 89
all 5379
imp 5380 89
+ 779 5
= 5382 5369
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5368 5387
imp 5388 89
imp 5381 5389
imp 5376 5390
all 5391
= 169 3497
imp 5393 89
all 5394
imp 5395 89
+ 3502 17
= 1238 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
* 3497 1
= 5405 5
imp 5406 89
all 5407
imp 5408 89
+ 1238 5
= 5410 5397
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5396 5415
imp 5416 89
imp 5409 5417
imp 5404 5418
all 5419
all 5420
= 2340 518
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 516 5426
imp 5427 89
+ 2340 5
= 5429 518
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 516 5434
imp 5435 89
imp 530 5436
imp 5428 5437
all 5438
all 5439
all 5440
spec 544 568 974
spec 5441 420 5442
spec 5421 5 5443
spec 5392 1 5444
spec 5362 5364 5445
mp 584 5446 974
= 4407 5158
imp 5448 89
all 5449
imp 5450 89
* 829 575
s 5452
* 5453 127
s 5454
= 5348 5455
imp 5456 89
all 5457
imp 5458 89
* 5455 5
= 5348 5460
imp 5461 89
all 5462
imp 5463 89
imp 5459 5464
= 5377 17
imp 5466 89
all 5467
imp 5468 89
= 5377 69
imp 5470 89
all 5471
imp 5472 89
imp 5469 5473
all 5474
spec 320 5092 974
spec 5475 5095 5476
spec 5465 5363 5477
= 7 568
imp 5479 89
all 5480
imp 5481 89
* 6 575
s 5483
* 5484 1
= 5485 5455
imp 5486 89
all 5487
imp 5488 89
imp 5482 5489
spec 5490 5 974
mp 567 5491 974
mp 5451 5478 5492
mp 5347 5447 5493
intro 5494
intro 5495
gen 5496
gen 5497
mp 5173 5343 5498
intro 5499
mp 5176 5182 5500
intro 5501
mp 5144 974 5502
intro 5503
gen 5504
mp 5103 5126 5505
intro 5506
dne 5507
intro 5508
intro 5509
intro 5510
gen 5511
gen 5512
gen 5513
gen 5514
mp 608 5086 5515
intro 5516
mp 516 974 974
intro 5518
intro 5519
mp 524 974 5520
intro 5521
dne 5522
mp 516 974 5523
mp 522 974 974
intro 5525
intro 5526
mp 524 974 5527
intro 5528
dne 5529
+ 568 17
= 5531 5127
imp 5532 89
all 5533
imp 5534 89
= 4329 17
imp 5536 89
all 5537
+ 575 112
+ 3770 127
= 5539 5540
imp 5541 89
all 5542
imp 5543 89
* 8 3730
+ 5545 112
= 5531 5546
spec 5542 8 974
* 18 3765
+ 5549 127
= 3423 5550
* 5 3730
+ 5552 112
= 1 575
refl 568
law 5555
subst 5554 568 5553 974 5556
* 17 3765
+ 5558 127
+ 5559 1
= 5560 5550
= 1 112
* 3765 5
= 1 5563
refl 4329
law 5565
subst 5564 4329 17 974 5566
refl 17
law 5568
subst 5562 17 4329 5567 5569
+ 5559 5563
= 5571 1
* 127 420
* 1 5573
* 1 420
* 5 5573
* 5 420
+ 5577 112
+ 5576 5578
+ 5 5579
+ 5575 5580
+ 5574 5581
+ 1 5582
= 1 5550
= 5550 1
+ 5576 5577
+ 5 5586
+ 5575 5587
+ 5574 5588
+ 1 5589
+ 5590 112
* 420 568
* 5 5592
* 5 568
* 17 5592
* 17 568
+ 5595 5596
+ 17 5597
+ 5594 5598
+ 5593 5599
+ 5 5600
+ 5601 127
= 5602 1
+ 5589 112
+ 1 5604
+ 5600 127
+ 5 5606
= 5607 8
= 5606 1
+ 5588 112
+ 5574 5610
+ 5599 127
+ 5593 5612
+ 5593 1
= 5613 5614
= 5612 1
+ 5587 112
+ 5575 5617
+ 5598 127
+ 5594 5619
+ 5594 1
= 5620 5621
= 5619 1
+ 5586 112
+ 5 5624
+ 5597 127
+ 17 5626
= 5627 25
+ 5597 1
+ 5596 1
+ 5595 5630
= 5629 5631
* 568 575
* 112 5633
+ 5634 5
+ 5635 1
+ 5634 8
= 5636 5637
all 5638
spec 23 5576 974
spec 5639 5577 5640
spec 5632 112 5641
refl 5625
law 5643
subst 5628 5624 5579 5642 5644
+ 5598 1
+ 17 5629
= 5646 5647
+ 112 8
= 159 5649
all 5650
spec 23 5 974
spec 5651 5586 5652
spec 5648 112 5653
subst 5623 5625 5580 5645 5654
refl 5618
law 5656
subst 5622 5617 5580 5655 5657
+ 5599 1
+ 5594 5646
= 5659 5660
* 17 575
+ 5662 5
+ 5663 1
+ 5662 8
= 5664 5665
all 5666
spec 23 5575 974
spec 5667 5587 5668
spec 5661 112 5669
subst 5616 5618 5581 5658 5670
refl 5611
law 5672
subst 5615 5610 5581 5671 5673
+ 5600 1
+ 5593 5659
= 5675 5676
* 17 5633
+ 5678 5
+ 5679 1
+ 5678 8
= 5680 5681
all 5682
spec 23 5574 974
spec 5683 5588 5684
spec 5677 112 5685
subst 5609 5611 5582 5674 5686
refl 5605
law 5688
subst 5608 5604 5582 5687 5689
+ 5601 1
+ 5 5675
= 5691 5692
spec 23 1 974
spec 22 5589 5694
spec 5693 112 5695
subst 5603 5605 5583 5690 5696
= 5550 4504
= 5549 1
+ 5573 420
+ 51 5700
* 13 5701
+ 5 17
+ 5592 568
+ 51 5704
* 5703 5705
= 5706 1
+ 5574 5575
+ 1 5708
+ 5709 5587
+ 5593 5594
+ 5 5711
+ 5712 5598
= 5713 1
+ 5708 5587
+ 1 5715
+ 5711 5598
+ 5 5717
= 5718 8
+ 5711 1
+ 5593 5621
= 5720 5721
spec 5683 5575 5684
spec 5722 5587 5723
refl 5716
law 5725
subst 5719 5715 5589 5724 5726
+ 5712 1
+ 5 5720
= 5728 5729
spec 22 5708 5694
spec 5730 5587 5731
subst 5714 5716 5590 5727 5732
* 1 5701
* 5 5701
+ 5734 5735
* 5 5705
* 17 5705
+ 5737 5738
= 5739 1
+ 5709 5735
+ 5712 5738
= 5742 5728
= 5738 1
* 5 51
* 5 5700
+ 5745 5746
* 17 51
* 17 5704
+ 5748 5749
= 5750 1
+ 5 5746
+ 17 5749
= 5753 25
+ 5592 1
* 17 5755
+ 5595 70
= 5756 5757
* 112 8
+ 148 309
= 5759 5760
all 5761
spec 74 5 974
spec 5762 5573 5763
spec 5758 420 5764
refl 5752
law 5766
subst 5754 5746 5586 5765 5767
+ 1 5749
= 5750 5769
spec 53 5 974
refl 5747
law 5772
subst 5770 5745 5 5771 5773
subst 5751 5752 5587 5768 5774
* 17 287
+ 5748 70
= 5776 5777
spec 5762 51 5763
spec 5778 5700 5779
subst 5744 5747 5587 5775 5780
refl 5741
law 5782
subst 5743 5735 5587 5781 5783
+ 1 5738
= 5739 5785
= 5737 1
* 1 5700
+ 52 5788
* 5 5704
+ 5745 5790
= 5791 1
+ 1 5788
+ 5 5790
= 5794 8
* 5 5755
+ 5593 59
= 5796 5797
spec 74 1 974
spec 73 5573 5799
spec 5798 420 5800
refl 5793
law 5802
subst 5795 5788 5708 5801 5803
+ 1 5790
= 5791 5805
spec 53 1 974
refl 5789
law 5808
subst 5806 52 1 5807 5809
subst 5792 5793 5709 5804 5810
* 5 287
+ 5745 59
= 5812 5813
spec 73 51 5799
spec 5814 5700 5815
subst 5787 5789 5709 5811 5816
refl 5736
law 5818
subst 5786 5734 5709 5817 5819
subst 5740 5741 5710 5784 5820
* 5703 1
+ 59 70
= 5822 5823
spec 80 1 974
spec 79 5 5825
spec 5824 5701 5826
subst 5707 5736 5710 5821 5827
subst 5707 5710 5590 5733 5828
* 13 3730
* 5703 3765
= 5831 5822
= 3765 1
+ 5700 51
+ 5704 51
= 5835 1
+ 51 420
+ 5573 5837
+ 5592 287
+ 51 5755
= 5839 5840
+ 5633 8
+ 5633 1
+ 5 5843
= 5842 5844
all 5845
spec 34 5573 974
spec 5846 51 5847
spec 5841 420 5848
+ 420 51
+ 5573 5850
+ 568 51
+ 5592 5852
= 5853 5755
+ 1 568
= 3155 5855
spec 15 420 974
spec 5856 51 5857
refl 5851
law 5859
subst 5854 5850 5837 5858 5860
+ 5704 1
+ 5592 3155
= 5862 5863
+ 5633 5
+ 5865 1
= 5866 5842
all 5867
spec 23 5573 974
spec 5868 420 5869
spec 5864 51 5870
subst 5836 5851 5838 5861 5871
subst 5836 5838 5701 5849 5872
s 5700
= 1 5835
+ 5700 0
s 5876
+ 5704 0
s 5878
= 5879 193
add0 5700
law 5881
refl 5877
law 5883
subst 5880 5876 5700 5882 5884
addS 5700 0
law 5886
subst 5836 5877 5874 5885 5887
refl 5834
law 5889
subst 5875 5834 5874 5888 5890
= 3765 193
= 3764 1
+ 51 127
* 5894 420
* 5837 568
= 5896 1
+ 420 5573
spec 5856 5573 5857
+ 5224 5573
* 51 568
+ 5901 5592
+ 1 5592
= 5902 5903
spec 56 420 974
refl 5900
law 5906
subst 5904 5224 420 5905 5907
* 5837 1
* 420 1
+ 55 5910
= 5909 5911
+ 51 5
* 5913 1
+ 55 59
= 5914 5915
all 5916
spec 80 51 974
spec 5917 127 5918
spec 5912 420 5919
subst 5897 5900 5898 5908 5920
subst 5897 5898 5700 5899 5921
* 1 568
= 3764 5923
= 619 1
+ 127 51
= 3143 4508
spec 15 127 974
spec 5927 51 5928
= 1 5850
= 5850 1
+ 127 0
s 5932
+ 420 0
s 5934
= 5935 193
add0 127
law 5937
refl 5933
law 5939
subst 5936 5932 127 5938 5940
addS 127 0
law 5942
subst 5931 5933 617 5941 5943
refl 5926
law 5945
subst 5930 5926 617 5944 5946
subst 5925 5926 5894 5929 5947
refl 3729
law 5949
subst 5924 617 5894 5948 5950
subst 5893 5895 5700 5922 5951
refl 3730
law 5953
subst 5892 3729 5700 5952 5954
subst 5833 5874 5834 5891 5955
subst 5833 5834 5701 5873 5956
refl 5830
law 5958
subst 5832 3730 5701 5957 5959
= 5549 3770
spec 5068 1 5069
refl 5545
law 5963
subst 5961 8 13 5962 5964
subst 5699 5830 5702 5960 5965
subst 5699 5702 5590 5829 5966
refl 5546
law 5968
subst 5698 5545 5590 5967 5969
subst 5585 5591 5583 5697 5970
subst 5584 5546 5583 5971 5969
+ 5580 5709
+ 5596 127
+ 5595 5974
+ 17 5975
+ 5976 5712
= 5977 1
+ 5575 5579
+ 5574 5979
+ 1 5980
+ 5 5981
+ 5594 5975
+ 5593 5983
+ 5 5984
+ 17 5985
= 5986 1
+ 5 5980
+ 1 5988
+ 17 5984
+ 5 5990
= 5991 8
= 5990 1
+ 5 5979
+ 5574 5994
+ 17 5983
+ 5593 5996
= 5997 5614
+ 17 5621
+ 5594 25
= 5999 6000
+ 5 113
= 5649 6002
all 6003
spec 34 5 974
spec 6004 5575 6005
spec 6001 5579 6006
refl 5995
law 6008
subst 5998 5994 5581 6007 6009
+ 17 5614
+ 5593 25
= 6011 6012
spec 6004 5574 6005
spec 6013 5979 6014
subst 5993 5995 5582 6010 6015
refl 5989
law 6017
subst 5992 5988 5582 6016 6018
spec 6004 1 6005
spec 32 5980 6020
subst 5987 5989 5583 6019 6021
+ 5579 5709
+ 5 6023
+ 5975 5712
+ 17 6025
= 6026 25
= 6025 1
+ 5575 5578
+ 5574 6029
+ 1 6030
+ 5576 6031
+ 5594 5974
+ 5593 6033
+ 5 6034
+ 5595 6035
= 6036 1
+ 5576 6030
+ 1 6038
+ 5595 6034
+ 5 6040
= 6041 8
= 6040 1
+ 5576 6029
+ 5574 6044
+ 5595 6033
+ 5593 6046
= 6047 5614
+ 5595 5621
+ 5595 1
+ 5594 6050
= 6049 6051
+ 5634 1
+ 5 6053
= 5637 6054
all 6055
spec 34 5576 974
spec 6056 5575 6057
spec 6052 5578 6058
refl 6045
law 6060
subst 6048 6044 5979 6059 6061
+ 5595 5614
+ 5593 6050
= 6063 6064
spec 6056 5574 6057
spec 6065 6029 6066
subst 6043 6045 5980 6062 6067
refl 6039
law 6069
subst 6042 6038 5980 6068 6070
+ 5595 8
+ 5 6050
= 6072 6073
spec 6056 1 6057
spec 6074 6030 6075
subst 6037 6039 5981 6071 6076
+ 5578 5709
+ 5576 6078
+ 5974 5712
+ 5595 6080
= 6081 6050
= 6080 1
+ 5575 112
+ 5574 6084
+ 1 6085
+ 5577 6086
+ 5594 127
+ 5593 6088
+ 5 6089
+ 5596 6090
= 6091 1
+ 5577 6085
+ 1 6093
+ 5596 6089
+ 5 6095
= 6096 8
= 6095 1
+ 5577 6084
+ 5574 6099
+ 5596 6088
+ 5593 6101
= 6102 5614
+ 5596 5621
+ 5594 5630
= 6104 6105
* 112 575
+ 6107 8
+ 6107 1
+ 5 6109
= 6108 6110
all 6111
spec 34 5577 974
spec 6112 5575 6113
spec 6106 112 6114
refl 6100
law 6116
subst 6103 6099 6029 6115 6117
+ 5596 5614
+ 5593 5630
= 6119 6120
spec 6112 5574 6113
spec 6121 6084 6122
subst 6098 6100 6030 6118 6123
refl 6094
law 6125
subst 6097 6093 6030 6124 6126
+ 5596 8
+ 5 5630
= 6128 6129
spec 6112 1 6113
spec 6130 6085 6131
subst 6092 6094 6031 6127 6132
+ 112 5709
+ 5577 6134
+ 127 5712
+ 5596 6136
= 6137 5630
= 6136 1
+ 112 5708
+ 1 6140
+ 127 5711
+ 5 6142
= 6143 8
= 6142 1
+ 112 5575
+ 5574 6146
+ 127 5594
+ 5593 6148
= 6149 5614
= 128 4504
spec 15 112 974
spec 6151 5575 6152
refl 6147
law 6154
subst 6150 6146 6084 6153 6155
+ 127 5614
+ 5593 128
= 6157 6158
+ 420 8
+ 5 3143
= 6160 6161
all 6162
spec 34 112 974
spec 6163 5574 6164
spec 6159 5575 6165
subst 6145 6147 6085 6156 6166
refl 6141
law 6168
subst 6144 6140 6085 6167 6169
+ 127 8
+ 5 128
= 6171 6172
spec 6163 1 6164
spec 6173 5708 6174
subst 6139 6141 6086 6170 6175
refl 6135
law 6177
subst 6138 6134 6086 6176 6178
+ 5974 1
+ 5596 128
= 6180 6181
+ 6107 5
+ 6183 1
= 6184 6108
all 6185
spec 23 5577 974
spec 6186 112 6187
spec 6182 5709 6188
subst 6083 6135 6087 6179 6189
subst 6083 6087 6031 6133 6190
refl 6079
law 6192
subst 6082 6078 6031 6191 6193
+ 5975 1
+ 5595 6180
= 6195 6196
spec 5639 5578 5640
spec 6197 5709 6198
subst 6028 6079 6032 6194 6199
subst 6028 6032 5981 6077 6200
refl 6024
law 6202
subst 6027 6023 5981 6201 6203
+ 5976 1
+ 17 6195
= 6205 6206
spec 5651 5579 5652
spec 6207 5709 6208
subst 5978 6024 5982 6204 6209
subst 5978 5982 5583 6022 6210
+ 5580 4329
+ 5976 5563
= 6213 6205
= 5563 1
* 5701 1
* 5705 5
= 6217 1
* 5700 1
+ 55 6219
* 5704 5
+ 218 6221
= 6222 1
+ 1 6219
+ 5 6221
= 6225 8
= 6221 1
* 5573 1
+ 6228 5910
* 5592 5
* 568 5
+ 6230 6231
= 6232 1
+ 5574 5910
+ 5593 6231
= 6235 5614
* 568 1
= 6237 5923
spec 66 420 974
spec 6238 1 6239
refl 6234
law 6241
subst 6236 5910 5575 6240 6242
+ 1 6231
= 6232 6244
= 6230 1
* 127 5575
* 420 5594
= 6248 1
* 1 127
* 6250 420
* 5577 1
* 5 5910
= 6252 6253
spec 86 1 974
spec 85 127 6255
spec 6254 420 6256
* 127 1
* 6258 420
* 420 5
* 6260 568
= 6261 5923
= 5910 5575
spec 66 127 974
spec 6263 1 6264
refl 6259
law 6266
subst 6262 6258 6250 6265 6267
= 1 6261
* 6260 1
* 420 59
= 6270 6271
* 6231 1
* 568 59
= 6273 6274
all 6275
spec 86 127 974
spec 6276 1 6277
spec 6272 420 6278
subst 6269 6259 6247 6279 6267
subst 6249 6259 6251 6268 6280
subst 6249 6251 5574 6257 6281
* 127 5910
* 420 6231
= 6284 5910
refl 6283
law 6286
subst 6285 5910 5575 6240 6287
* 5592 1
* 420 6237
= 6289 6290
spec 6276 420 6277
spec 6291 1 6292
subst 6246 6283 6247 6288 6293
subst 6246 6247 5574 6282 6294
refl 6229
law 6296
subst 6245 6228 5574 6295 6297
subst 6233 6234 5708 6243 6298
* 5704 1
+ 6289 6237
= 6300 6301
* 5865 1
* 5633 1
+ 6304 59
= 6303 6305
all 6306
spec 80 5573 974
spec 6307 420 6308
spec 6302 1 6309
subst 6227 6229 5708 6299 6310
refl 6224
law 6312
subst 6226 6219 5708 6311 6313
+ 1 6221
= 6222 6315
spec 56 1 974
refl 6220
law 6318
subst 6316 55 1 6317 6319
subst 6223 6224 5709 6314 6320
* 5705 1
+ 55 6300
= 6322 6323
spec 5917 5700 5918
spec 6324 1 6325
subst 6218 6220 5709 6321 6326
= 5563 64
subst 6328 3730 5701 5957 5566
subst 6215 6216 5709 6327 6329
refl 6212
law 6331
subst 6214 4329 5709 6330 6332
+ 1 5563
= 5571 6334
= 5559 1
= 5559 4504
= 5558 1
= 5558 70
refl 5552
law 6340
subst 6339 3730 5701 5957 6341
subst 6338 5735 5587 5781 6342
refl 5553
law 6344
subst 6337 5552 5587 6343 6345
subst 6336 5617 5580 5655 6346
+ 5553 4329
refl 6348
law 6349
subst 6335 5553 5580 6347 6350
subst 5572 6212 5973 6333 6351
subst 5572 5973 5583 6211 6352
subst 5572 5583 5546 5972 6353
subst 5561 4329 17 5570 6354
subst 5551 5553 568 5557 6355
mp 5547 5548 6356
intro 6357
mp 5544 974 6358
intro 6359
gen 6360
mp 5538 974 6361
intro 6362
dne 6363
mp 5535 974 6364
intro 6365
gen 6366
mp 521 5530 6367
intro 6368
dne 6369
mp 535 5524 6370
intro 6371
intro 6372
intro 6373
gen 6374
gen 6375
gen 6376
gen 6377
gen 6378
mp 545 5517 6379
intro 6380
* 127 112
+ 6382 17
* 722 6383
+ 112 6384
= 6385 1
* 5 112
* 1 6387
* 17 112
* 1 6389
* 112 112
* 17 6391
* 1 6392
+ 17 6389
+ 5 6394
+ 6393 6395
+ 6390 6396
+ 6388 6397
+ 64 6398
* 5 6383
+ 6400 112
* 6401 617
+ 6402 17
= 1 6403
= 6403 1
+ 6393 6394
+ 6390 6406
+ 6388 6407
+ 64 6408
+ 6409 5
* 5 17
* 17 127
* 5 6412
* 112 127
* 5 6414
* 127 127
* 112 6416
* 5 6417
+ 112 6414
+ 6418 6419
+ 6415 6420
+ 6413 6421
+ 6411 6422
+ 6423 17
= 6424 1
+ 6408 5
+ 64 6426
+ 6422 17
+ 6411 6428
+ 6411 1
= 6429 6430
= 6428 1
+ 6407 5
+ 6388 6433
+ 6421 17
+ 6413 6435
+ 6413 1
= 6436 6437
= 6435 1
+ 6406 5
+ 6390 6440
+ 6420 17
+ 6415 6442
+ 6415 1
= 6443 6444
= 6442 1
+ 6394 5
+ 6393 6447
+ 6419 17
+ 6418 6449
+ 6418 1
= 6450 6451
= 6449 1
+ 5 6389
+ 17 6454
+ 112 25
+ 17 113
= 6456 6457
all 6173
spec 34 17 974
spec 6459 5 6460
spec 6458 6389 6461
+ 6389 5
+ 17 6463
+ 6414 17
+ 112 6465
= 6466 113
+ 6414 1
+ 1 6414
= 6468 6469
spec 15 6389 974
spec 6470 5 6471
refl 6464
law 6473
subst 6467 6463 6454 6472 6474
+ 6419 1
+ 112 6468
= 6476 6477
+ 3227 1
= 6479 6171
all 6480
spec 23 17 974
spec 6481 6389 6482
spec 6478 5 6483
subst 6453 6464 6455 6475 6484
subst 6453 6455 6395 6462 6485
refl 6448
law 6487
subst 6452 6447 6395 6486 6488
+ 6420 1
+ 6418 6476
= 6490 6491
* 420 420
* 127 6493
* 17 6494
+ 6495 5
+ 6496 1
+ 6495 8
= 6497 6498
all 6499
spec 23 6393 974
spec 6500 6394 6501
spec 6492 5 6502
subst 6446 6448 6396 6489 6503
refl 6441
law 6505
subst 6445 6440 6396 6504 6506
+ 6421 1
+ 6415 6490
= 6508 6509
* 17 5573
+ 6511 5
+ 6512 1
+ 6511 8
= 6513 6514
all 6515
spec 23 6390 974
spec 6516 6406 6517
spec 6510 5 6518
subst 6439 6441 6397 6507 6519
refl 6434
law 6521
subst 6438 6433 6397 6520 6522
+ 6422 1
+ 6413 6508
= 6524 6525
* 112 420
* 17 6527
+ 6528 5
+ 6529 1
+ 6528 8
= 6530 6531
all 6532
spec 23 6388 974
spec 6533 6407 6534
spec 6526 5 6535
subst 6432 6434 6398 6523 6536
refl 6427
law 6538
subst 6431 6426 6398 6537 6539
+ 6423 1
+ 6411 6524
= 6541 6542
+ 6463 1
+ 6389 8
= 6544 6545
all 6546
spec 23 64 974
spec 6547 6408 6548
spec 6543 5 6549
subst 6425 6427 6399 6540 6550
= 6403 42
= 6402 1
+ 6390 17
+ 64 6554
+ 51 112
* 6555 6556
+ 6415 112
+ 6411 6558
* 6559 5894
= 6560 1
+ 64 6388
+ 6562 6407
+ 6411 6413
+ 6564 1
+ 6411 6437
= 6565 6566
spec 6547 6388 6548
spec 6567 6407 6568
* 64 6556
* 6554 6556
+ 6570 6571
* 6411 5894
* 6558 5894
+ 6573 6574
= 6575 1
+ 6562 6571
+ 6564 6574
= 6578 6565
= 6574 1
+ 6390 6393
+ 6581 6394
+ 6415 6418
+ 6583 1
+ 6415 6451
= 6584 6585
spec 6516 6393 6517
spec 6586 6394 6587
* 6390 6556
* 17 6556
+ 6589 6590
* 6415 5894
* 112 5894
+ 6592 6593
= 6594 1
+ 6581 6590
+ 6583 6593
= 6597 6584
= 6593 1
+ 5748 6389
* 112 51
+ 6601 6414
= 6602 6469
spec 53 17 974
refl 6600
law 6605
subst 6603 5748 17 6604 6606
* 112 287
+ 6601 309
= 6608 6609
* 127 8
* 127 5
+ 6612 6258
= 6611 6613
all 6614
spec 74 17 974
spec 6615 51 6616
spec 6610 112 6617
subst 6599 6600 6394 6607 6618
refl 6596
law 6620
subst 6598 6590 6394 6619 6621
+ 1 6593
= 6594 6623
= 6592 1
* 6390 51
* 6390 112
+ 6626 6627
* 6415 51
* 6415 127
+ 6629 6630
= 6631 1
+ 6390 6627
+ 6415 6630
= 6634 6444
= 6630 1
* 6389 112
* 1 6637
* 6414 127
* 5 6639
= 6640 59
* 6414 1
* 112 6258
= 6642 6643
* 6612 1
* 127 59
= 6645 6646
all 6647
spec 86 17 974
spec 6648 112 6649
spec 6644 112 6650
refl 6638
law 6652
subst 6641 6637 6392 6651 6653
* 6415 1
* 5 6642
= 6655 6656
spec 85 6389 6255
spec 6657 112 6658
subst 6636 6638 6393 6654 6659
refl 6633
law 6661
subst 6635 6627 6393 6660 6662
+ 1 6630
= 6631 6664
spec 53 6390 974
refl 6628
law 6667
subst 6665 6626 6390 6666 6668
subst 6632 6633 6581 6663 6669
* 6415 287
+ 6629 6655
= 6671 6672
* 6511 8
* 6511 5
* 6511 1
+ 6675 6676
= 6674 6677
all 6678
spec 74 6390 974
spec 6679 51 6680
spec 6673 112 6681
subst 6625 6628 6581 6670 6682
refl 6591
law 6684
subst 6624 6589 6581 6683 6685
subst 6595 6596 6582 6622 6686
* 6558 1
+ 6655 309
= 6688 6689
* 6512 1
+ 6676 59
= 6691 6692
all 6693
spec 80 6390 974
spec 6694 17 6695
spec 6690 6556 6696
subst 6580 6591 6582 6687 6697
subst 6580 6582 6407 6588 6698
refl 6577
law 6700
subst 6579 6571 6407 6699 6701
+ 1 6574
= 6575 6703
= 6573 1
* 64 51
* 64 112
+ 6706 6707
* 6411 51
* 6411 127
+ 6709 6710
= 6711 1
+ 64 6707
+ 6411 6710
= 6714 6430
* 6411 1
* 5 70
= 6716 6717
spec 85 5 6255
spec 6718 112 6719
refl 6713
law 6721
subst 6715 6707 6388 6720 6722
+ 1 6710
= 6711 6724
spec 53 64 974
refl 6708
law 6727
subst 6725 6706 64 6726 6728
subst 6712 6713 6562 6723 6729
* 6411 287
+ 6709 6716
= 6731 6732
* 6389 8
* 6389 5
* 6389 1
+ 6735 6736
= 6734 6737
all 6738
spec 74 64 974
spec 6739 51 6740
spec 6733 112 6741
subst 6705 6708 6562 6730 6742
refl 6572
law 6744
subst 6704 6570 6562 6743 6745
subst 6576 6577 6563 6702 6746
* 6559 1
+ 6716 6688
= 6748 6749
* 6463 1
+ 6736 59
= 6751 6752
all 6753
spec 80 64 974
spec 6754 6554 6755
spec 6750 6556 6756
subst 6561 6572 6563 6747 6757
subst 6561 6563 6409 6569 6758
* 6555 354
* 6559 617
= 6761 6748
= 617 1
+ 112 51
spec 6151 51 6152
= 1 5926
= 5926 1
+ 112 0
s 6768
= 5933 193
add0 112
law 6771
refl 6769
law 6773
subst 6770 6768 112 6772 6774
addS 112 0
law 6776
subst 6767 6769 354 6775 6777
refl 6764
law 6779
subst 6766 6764 354 6778 6780
subst 6763 6764 6556 6765 6781
refl 6760
law 6783
subst 6762 354 6556 6782 6784
* 1 617
= 6402 6786
= 6401 1
+ 64 6390
+ 6789 17
+ 6411 6415
+ 6791 1
+ 6411 6444
= 6792 6793
spec 6547 6390 6548
spec 6794 17 6795
= 6401 3423
= 6400 1
* 1 6454
* 5 25
+ 6411 59
= 6800 6801
spec 73 5 5799
spec 6802 6389 6803
= 6400 59
= 6383 1
= 6383 42
= 6258 6250
spec 66 112 974
spec 6808 17 6809
refl 501
law 6811
subst 6807 404 6389 6810 6812
subst 6806 6463 6454 6472 6813
refl 504
law 6815
subst 6805 501 6454 6814 6816
subst 6798 6799 6789 6804 6817
refl 505
law 6819
subst 6797 504 6789 6818 6820
subst 6788 6790 6555 6796 6821
refl 506
law 6823
subst 6787 505 6555 6822 6824
subst 6553 6760 6557 6785 6825
subst 6553 6557 6409 6759 6826
refl 507
law 6828
subst 6552 506 6409 6827 6829
subst 6405 6410 6399 6551 6830
subst 6404 507 6399 6831 6829
+ 6393 6454
+ 6390 6833
+ 6388 6834
+ 64 6835
+ 17 6836
+ 17 6414
+ 6418 6838
+ 6415 6839
+ 6413 6840
+ 6411 6841
+ 112 6842
= 6843 1
+ 17 6835
+ 64 6845
+ 112 6841
+ 6411 6847
= 6848 6430
= 6847 1
+ 17 6834
+ 6388 6851
+ 112 6840
+ 6413 6853
= 6854 6437
= 6853 1
+ 17 6833
+ 6390 6857
+ 112 6839
+ 6415 6859
= 6860 6444
= 6859 1
+ 6393 6455
+ 112 6838
+ 6418 6864
= 6865 6451
refl 6863
law 6867
subst 6866 6455 6395 6462 6868
+ 112 6451
+ 6418 113
= 6870 6871
spec 6459 6393 6460
spec 6872 6454 6873
subst 6862 6863 6396 6869 6874
refl 6858
law 6876
subst 6861 6857 6396 6875 6877
+ 112 6444
+ 6415 113
= 6879 6880
spec 6459 6390 6460
spec 6881 6833 6882
subst 6856 6858 6397 6878 6883
refl 6852
law 6885
subst 6855 6851 6397 6884 6886
+ 112 6437
+ 6413 113
= 6888 6889
spec 6459 6388 6460
spec 6890 6834 6891
subst 6850 6852 6398 6887 6892
refl 6846
law 6894
subst 6849 6845 6398 6893 6895
+ 112 6430
+ 6411 113
= 6897 6898
spec 6459 64 6460
spec 6899 6835 6900
subst 6844 6846 6399 6896 6901
= 6385 113
= 6384 1
* 1 112
+ 1 6905
+ 51 6906
* 6907 6454
* 5 127
+ 5 6909
+ 51 6910
* 6911 6838
= 6912 1
+ 6388 6581
+ 64 6914
+ 6454 6915
+ 6413 6583
+ 6411 6917
+ 6838 6918
= 6919 1
+ 6393 6389
+ 6390 6921
+ 6388 6922
+ 64 6923
+ 5 6924
+ 6418 6414
+ 6415 6926
+ 6413 6927
+ 6411 6928
+ 17 6929
= 6930 1
+ 5 6923
+ 64 6932
+ 17 6928
+ 6411 6934
= 6935 6430
= 6934 1
+ 5 6922
+ 6388 6938
+ 17 6927
+ 6413 6940
= 6941 6437
= 6940 1
+ 5 6921
+ 6390 6944
+ 17 6926
+ 6415 6946
= 6947 6444
+ 17 6451
+ 6418 25
= 6949 6950
spec 6004 6393 6005
spec 6951 6389 6952
refl 6945
law 6954
subst 6948 6944 6833 6953 6955
+ 17 6444
+ 6415 25
= 6957 6958
spec 6004 6390 6005
spec 6959 6921 6960
subst 6943 6945 6834 6956 6961
refl 6939
law 6963
subst 6942 6938 6834 6962 6964
+ 17 6437
+ 6413 25
= 6966 6967
spec 6004 6388 6005
spec 6968 6922 6969
subst 6937 6939 6835 6965 6970
refl 6933
law 6972
subst 6936 6932 6835 6971 6973
+ 17 6430
+ 6411 25
= 6975 6976
spec 6004 64 6005
spec 6977 6923 6978
subst 6931 6933 6836 6974 6979
+ 6389 6915
+ 5 6981
+ 6414 6918
+ 17 6983
= 6984 25
= 6983 1
+ 6389 6914
+ 64 6987
+ 6414 6917
+ 6411 6989
= 6990 6430
= 6989 1
+ 6389 6581
+ 6388 6993
+ 6414 6583
+ 6413 6995
= 6996 6437
= 6995 1
+ 6389 6393
+ 6390 6999
+ 6414 6418
+ 6415 7001
= 7002 6444
spec 6470 6393 6471
refl 7000
law 7005
subst 7003 6999 6921 7004 7006
+ 6414 6444
+ 6415 6468
= 7008 7009
+ 5573 8
+ 5573 1
+ 5 7012
= 7011 7013
all 7014
spec 34 6389 974
spec 7015 6390 7016
spec 7010 6393 7017
subst 6998 7000 6922 7007 7018
refl 6994
law 7020
subst 6997 6993 6922 7019 7021
+ 6414 6437
+ 6413 6468
= 7023 7024
spec 7015 6388 7016
spec 7025 6581 7026
subst 6992 6994 6923 7022 7027
refl 6988
law 7029
subst 6991 6987 6923 7028 7030
+ 6414 6430
+ 6411 6468
= 7032 7033
spec 7015 64 7016
spec 7034 6914 7035
subst 6986 6988 6924 7031 7036
refl 6982
law 7038
subst 6985 6981 6924 7037 7039
+ 6838 1
+ 17 6468
= 7041 7042
spec 5651 6389 5652
spec 7043 6915 7044
subst 6920 6982 6925 7040 7045
subst 6920 6925 6836 6980 7046
* 51 6454
* 6906 6454
+ 7048 7049
* 51 6838
* 6910 6838
+ 7051 7052
= 7053 1
+ 6454 7049
+ 6838 7052
= 7056 7041
= 7052 1
+ 6388 6393
+ 6789 7059
+ 6413 6418
+ 6791 7061
= 7062 1
+ 6390 7059
+ 64 7064
+ 6415 7061
+ 6411 7066
= 7067 6430
+ 6415 6437
+ 6413 6444
= 7069 7070
+ 6511 1
+ 5 7072
= 6514 7073
all 7074
spec 34 6390 974
spec 7075 6388 7076
spec 7071 6393 7077
refl 7065
law 7079
subst 7068 7064 6914 7078 7080
spec 6794 7059 6795
subst 7063 7065 6915 7081 7082
* 6905 6454
+ 6799 7084
* 5 6838
* 6909 6838
+ 7086 7087
= 7088 1
+ 6789 7084
+ 6791 7087
= 7091 6792
= 7087 1
* 6905 5
* 6905 6389
+ 7094 7095
* 6909 17
* 6909 6414
+ 7097 7098
= 7099 1
+ 6388 7095
+ 6413 7098
= 7102 6437
= 7098 1
* 112 6389
* 1 7105
* 127 6414
* 5 7107
= 7108 59
= 7107 1
* 404 112
* 6382 127
= 7112 6250
refl 7111
law 7114
subst 7113 404 6389 6810 7115
= 1 7112
* 6382 1
* 127 309
= 7118 7119
all 6272
spec 86 112 974
spec 7121 17 7122
spec 7120 112 7123
subst 7117 7111 7105 7124 7115
subst 7110 7111 6637 7116 7125
subst 7110 6637 6392 6651 7126
refl 7106
law 7128
subst 7109 7105 6392 7127 7129
* 6909 1
* 5 6258
= 7131 7132
spec 85 112 6255
spec 7133 6389 7134
subst 7104 7106 6393 7130 7135
refl 7101
law 7137
subst 7103 7095 6393 7136 7138
+ 1 7098
= 7099 7140
= 7097 1
* 1 148
* 5 146
= 7144 59
spec 6808 5 6809
refl 7143
law 7147
subst 7145 148 6387 7146 7148
spec 7133 5 7134
subst 7142 7143 6388 7149 7150
refl 7096
law 7152
subst 7141 7094 6388 7151 7153
subst 7100 7101 7059 7139 7154
* 6909 25
+ 7097 7131
= 7156 7157
* 17 420
* 7159 8
* 7159 5
* 7159 1
+ 7161 7162
= 7160 7163
all 7164
spec 74 6905 974
spec 7165 5 7166
spec 7158 6389 7167
subst 7093 7096 7059 7155 7168
refl 7090
law 7170
subst 7092 7084 7059 7169 7171
+ 1 7087
= 7088 7173
refl 7085
law 7175
subst 7174 6799 6789 6804 7176
subst 7089 7090 7060 7172 7177
* 6910 1
+ 59 7131
= 7179 7180
spec 79 6905 5825
spec 7181 6454 7182
subst 7058 7085 7060 7178 7183
subst 7058 7060 6915 7083 7184
refl 7055
law 7186
subst 7057 7049 6915 7185 7187
+ 1 7052
= 7053 7189
= 7051 1
* 51 6389
+ 218 7192
* 51 6414
+ 1330 7194
= 7195 1
+ 5 7192
+ 17 7194
= 7198 25
spec 56 6389 974
refl 7197
law 7201
subst 7199 7192 6389 7200 7202
+ 1 7194
= 7195 7204
spec 56 5 974
refl 7193
law 7207
subst 7205 218 5 7206 7208
subst 7196 7197 6454 7203 7209
* 51 25
+ 1330 55
= 7211 7212
* 51 8
+ 218 55
= 7214 7215
all 7216
spec 74 51 974
spec 7217 5 7218
spec 7213 6389 7219
subst 7191 7193 6454 7210 7220
refl 7050
law 7222
subst 7190 7048 6454 7221 7223
subst 7054 7055 6916 7188 7224
* 6911 1
+ 55 7179
= 7226 7227
spec 5917 6906 5918
spec 7228 6454 7229
subst 6913 7050 6916 7225 7230
subst 6913 6916 6836 7047 7231
* 6907 501
* 6911 6383
= 7234 7226
refl 7233
law 7236
subst 7235 501 6454 6814 7237
* 1 6383
= 6384 7239
= 722 1
+ 6906 51
+ 6910 51
= 7243 1
+ 51 6905
+ 1 7245
+ 5 287
+ 51 8
= 7247 7248
spec 34 1 974
spec 33 51 7250
spec 7249 6905 7251
+ 6905 51
+ 1 7253
+ 6909 51
+ 5 7255
= 7256 8
+ 6909 1
+ 1 6909
= 7258 7259
spec 15 6905 974
spec 7260 51 7261
refl 7254
law 7263
subst 7257 7253 7245 7262 7264
+ 6910 1
+ 5 7258
= 7266 7267
spec 22 6905 5694
spec 7268 51 7269
subst 7244 7254 7246 7265 7270
subst 7244 7246 6907 7252 7271
s 6906
= 1 7243
+ 6906 0
s 7275
+ 6910 0
s 7277
= 7278 193
add0 6906
law 7280
refl 7276
law 7282
subst 7279 7275 6906 7281 7283
addS 6906 0
law 7285
subst 7244 7276 7273 7284 7286
refl 7242
law 7288
subst 7274 7242 7273 7287 7289
= 722 193
= 624 1
* 6556 1
* 5894 5
= 7294 1
+ 55 309
+ 218 6612
= 7297 1
+ 1 309
+ 5 6612
= 7300 8
spec 6808 1 6809
refl 7299
law 7303
subst 7301 309 6905 7302 7304
+ 1 6612
= 7297 7306
refl 7296
law 7308
subst 7307 55 1 6317 7309
subst 7298 7299 6906 7305 7310
* 5894 1
+ 55 6258
= 7312 7313
spec 5917 112 5918
spec 7314 1 7315
subst 7295 7296 6906 7311 7316
= 624 64
refl 359
law 7319
subst 7318 354 6556 6782 7320
subst 7292 7293 6906 7317 7321
refl 500
law 7323
subst 7291 359 6906 7322 7324
subst 7241 7273 7242 7290 7325
subst 7241 7242 6907 7272 7326
refl 502
law 7328
subst 7240 500 6907 7327 7329
subst 6904 7233 6908 7238 7330
subst 6904 6908 6836 7232 7331
refl 503
law 7333
subst 6903 502 6836 7332 7334
subst 6386 6837 6399 6902 7335
subst 6386 6399 507 6832 7336
gen 7337
gen 7338
gen 7339
gen 7340
mp 512 6381 7341
intro 7342
imp 479 5099
all 7344
imp 7345 89
all 7346
imp 7347 89
imp 204 7348
all 7349
spec 7349 1 974
spec 92 1 974
mp 92 7351 7352
intro 7353
imp 358 5099
all 7355
imp 7356 89
all 7357
imp 7358 89
imp 435 7359
imp 7349 7360
all 7361
= 7 0
imp 7363 89
all 7364
imp 7365 89
imp 7366 490
all 7367
imp 7368 89
all 7369
imp 7370 89
imp 97 7371
ind 7349
* 6 112
s 7374
* 7375 1
* 238 0
s 7377
= 7376 7378
imp 7379 89
all 7380
imp 7381 89
imp 7366 7382
all 7383
spec 7369 0 974
spec 181 1 974
imp 97 186
imp 236 7387
= 721 17
imp 7389 89
all 7390
imp 7391 89
imp 108 1451
imp 7392 7393
all 7394
spec 125 193 974
spec 7395 0 7396
spec 7388 1 7397
mp 7366 7398 974
spec 97 1 974
mp 97 7399 7400
mp 180 7386 7401
intro 7402
dne 7403
intro 7404
gen 7405
mp 7384 7385 7406
intro 7407
intro 7408
mp 7372 7373 7409
spec 4288 5 4289
mp 102 7411 4291
mp 435 7412 974
mp 204 974 7413
= 7 617
imp 7415 89
all 7416
imp 7417 89
* 3765 17
s 7419
= 5109 7420
imp 7421 89
all 7422
imp 7423 89
imp 7418 7424
all 7425
imp 7426 89
all 7427
imp 7428 89
* 440 5
= 7430 5312
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
= 113 112
imp 7437 89
all 7438
imp 7439 89
* 570 5
= 7441 5323
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 5090 7448
imp 5260 7449
imp 3763 7450
imp 3756 7451
imp 3307 3813
imp 300 7453
all 7454
* 741 5
s 5348
= 7456 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 435 7464
imp 3894 7465
imp 7455 7466
imp 3809 7467
all 7468
= 287 575
imp 7470 89
all 7471
imp 7472 89
= 59 746
imp 7474 89
all 7475
imp 7476 89
imp 419 7477
imp 300 7478
all 7479
* 774 5
* 2987 1
s 7482
= 7481 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 435 7490
imp 431 7491
imp 7480 7492
imp 7473 7493
all 7494
all 7495
spec 456 112 974
spec 7496 17 7497
spec 7469 17 7498
spec 7452 5 7499
mp 415 7500 974
mp 427 7501 974
spec 92 17 974
mp 7440 7502 7503
mp 796 7504 974
= 7 619
imp 7506 89
all 7507
imp 7508 89
* 5453 17
s 7510
= 5485 7511
imp 7512 89
all 7513
imp 7514 89
imp 7509 7515
all 7516
imp 7517 89
all 7518
imp 7519 89
= 7 829
imp 7521 89
all 7522
imp 7523 89
* 4038 1
* 4069 17
s 7526
= 7525 7527
imp 7528 89
all 7529
imp 7530 89
imp 7524 7531
all 7532
imp 7533 89
all 7534
imp 7535 89
* 127 7511
+ 7537 17
* 5453 7538
s 7539
= 5485 7540
imp 7541 89
all 7542
imp 7543 89
imp 7509 7544
all 7545
* 17 5312
+ 7547 1
spec 7534 7548 974
* 774 1
= 7550 5
imp 7551 89
all 7552
imp 7553 89
s 5563
* 5158 7555
* 112 7555
+ 7557 5
* 3765 7558
s 7559
= 1 7540
* 5453 1
s 7562
* 127 7563
+ 7564 1
* 5453 7565
s 7566
* 5455 7563
= 7567 7568
* 4069 1
s 7570
* 5 7571
+ 7572 1
* 4069 7573
s 7574
* 4069 5
s 7576
* 7577 7571
= 7575 7578
all 7579
spec 467 3765 974
spec 7580 112 7581
spec 7569 5 7582
refl 7560
law 7584
subst 7561 7560 7556 7583 7585
= 1 127
imp 7587 89
* 5455 7511
= 5485 7589
imp 7590 89
all 7591
imp 7592 89
* 4069 420
s 7594
= 7550 7595
imp 7596 89
all 7597
imp 7598 89
* 7595 5
= 7550 7600
imp 7601 89
all 7602
imp 7603 89
imp 7599 7604
= 5405 17
imp 7606 89
all 7607
imp 7608 89
= 5405 69
imp 7610 89
all 7611
imp 7612 89
imp 7609 7613
all 7614
* 193 568
s 7616
spec 320 7617 974
spec 7615 5158 7618
spec 7605 7555 7619
= 7 420
imp 7621 89
all 7622
imp 7623 89
= 7525 7595
imp 7625 89
all 7626
imp 7627 89
imp 5482 7628
spec 7629 1 974
spec 209 127 5042
spec 323 1 974
spec 322 127 7632
mp 7509 7633 974
mp 3151 7631 7634
mp 7588 7635 974
mp 7624 7630 7636
mp 5489 7620 7637
mp 7593 974 7638
intro 7639
* 4069 112
s 7641
* 7595 7642
= 7525 7643
imp 7644 89
all 7645
imp 7646 89
subst 986 1 127 974 988
* 829 746
s 7649
* 7650 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
* 7555 5158
= 1 7589
* 5455 1
* 1 5455
= 7658 7659
spec 66 5158 974
spec 7660 7555 7661
refl 7556
law 7663
subst 7657 7556 7656 7662 7664
* 2957 1
= 7666 7511
imp 7667 89
all 7668
imp 7669 89
= 7651 7642
imp 7671 89
all 7672
imp 7673 89
* 7642 5
= 7651 7675
imp 7676 89
all 7677
imp 7678 89
imp 7674 7679
* 1020 779
s 7681
* 7682 1
= 7683 17
imp 7684 89
all 7685
imp 7686 89
= 7683 69
imp 7688 89
all 7689
imp 7690 89
imp 7687 7691
all 7692
spec 320 2928 974
spec 7693 7555 7694
spec 7680 5158 7695
* 2928 17
= 7697 7555
spec 7668 17 974
mp 7698 7699 974
intro 7700
mp 7670 7696 7701
subst 7655 7656 7556 7665 7702
subst 7647 127 1 7648 7703
mp 7593 974 7704
intro 7705
mp 7588 7640 7706
intro 7707
dne 7708
subst 7554 7556 7560 7586 7709
intro 7710
gen 7711
mp 7546 7549 7712
intro 7713
mp 7536 974 7714
intro 7715
gen 7716
mp 7433 974 7717
intro 7718
dne 7719
mp 7520 974 7720
intro 7721
gen 7722
mp 7436 7505 7723
intro 7724
dne 7725
mp 7429 974 7726
intro 7727
gen 7728
mp 7347 7414 7729
intro 7730
dne 7731
intro 7732
intro 7733
gen 7734
mp 7362 7410 7735
mp 7350 7354 7736
intro 7737
intro 7738
gen 7739
gen 7740
mp 499 7343 7741
intro 7742
s 148
* 17 7744
+ 7745 5
* 112 7746
s 7747
= 7748 1
* 17 17
* 5 7750
* 1 7751
* 1 17
+ 7753 6411
+ 7752 7754
+ 51 7755
s 404
* 7757 7744
= 1 7758
= 7758 1
+ 51 6411
+ 51 7753
* 7761 7762
+ 51 6389
+ 51 6387
* 7764 7765
= 7766 1
+ 7752 6411
+ 7762 7768
* 5 6392
+ 7770 6389
+ 7765 7771
= 7772 1
+ 7753 7768
+ 51 7774
+ 6387 7771
+ 51 7776
= 7777 287
+ 7770 1
+ 6387 7779
+ 6387 1
+ 7770 7781
= 7780 7782
+ 6412 8
+ 6412 1
+ 5 7785
= 7784 7786
all 7787
spec 34 7753 974
spec 7788 7752 7789
spec 7783 6411 7790
refl 7775
law 7792
subst 7778 7774 7755 7791 7793
+ 7765 1
+ 51 7781
= 7795 7796
+ 5913 1
= 7798 7248
all 7799
spec 23 51 974
spec 7800 7753 7801
spec 7797 7768 7802
subst 7773 7775 7756 7794 7803
* 51 7762
* 6411 7762
+ 7805 7806
* 51 7765
* 6389 7765
+ 7808 7809
= 7810 1
+ 7762 7806
+ 7765 7809
= 7813 7795
= 7809 1
+ 6411 7752
+ 6389 1
+ 1 6389
= 7817 7818
spec 15 6411 974
spec 7819 7752 7820
* 6411 7753
+ 6709 7822
* 6389 51
* 6389 6387
+ 7824 7825
= 7826 1
+ 6411 7822
+ 6389 7825
= 7829 7817
= 7825 1
* 1 7750
* 5 7832
* 5 6391
* 17 7834
= 7835 1
* 64 7750
spec 6718 7750 6719
* 59 7750
* 69 6391
* 1 6391
= 7840 7841
= 70 7753
spec 66 5 974
spec 7843 1 7844
refl 7839
law 7846
subst 7842 59 64 7845 7847
= 1 7840
* 148 1
* 112 59
= 7850 7851
all 7852
spec 86 5 974
spec 7853 1 7854
spec 84 7750 7855
subst 7849 7839 7833 7856 7847
subst 7836 7839 7837 7848 7857
subst 7836 7837 7752 7838 7858
* 17 7753
* 5 7860
* 112 6387
* 17 7862
= 7863 70
= 7862 1
* 7753 17
* 6387 1
* 5 309
= 7867 7868
spec 85 17 6255
spec 7869 17 7870
* 70 17
* 148 112
= 7873 6905
= 309 6905
spec 66 17 974
spec 7875 1 7876
refl 7872
law 7878
subst 7874 70 7753 7877 7879
= 1 7873
spec 6648 1 6649
spec 7852 17 7882
subst 7881 7872 7860 7883 7879
subst 7865 7872 7866 7880 7884
subst 7865 7866 7832 7871 7885
refl 7861
law 7887
subst 7864 7860 7832 7886 7888
* 17 309
= 6736 7890
spec 7853 17 7854
spec 7891 7753 7892
subst 7831 7861 7833 7889 7893
subst 7831 7833 7752 7859 7894
refl 7828
law 7896
subst 7830 7822 7752 7895 7897
+ 1 7825
= 7826 7899
spec 53 6411 974
refl 7823
law 7902
subst 7900 6709 6411 7901 7903
subst 7827 7828 7816 7898 7904
* 6389 287
+ 7824 6736
= 7906 7907
* 6414 8
* 6414 5
+ 7910 6642
= 7909 7911
all 7912
spec 74 6411 974
spec 7913 51 7914
spec 7908 7753 7915
subst 7815 7823 7816 7905 7916
subst 7815 7816 7768 7821 7917
refl 7812
law 7919
subst 7814 7806 7768 7918 7920
+ 1 7809
= 7810 7922
= 7808 1
* 51 51
* 51 7753
+ 7925 7926
* 51 6387
+ 7925 7928
= 7929 1
+ 51 7926
+ 51 7928
= 7932 287
spec 56 7753 974
refl 7931
law 7935
subst 7933 7926 7753 7934 7936
+ 1 7928
= 7929 7938
spec 56 51 974
refl 7927
law 7941
subst 7939 7925 51 7940 7942
subst 7930 7931 7762 7937 7943
* 51 287
+ 7925 55
= 7945 7946
spec 7217 51 7218
spec 7947 7753 7948
subst 7924 7927 7762 7944 7949
refl 7807
law 7951
subst 7923 7805 7762 7950 7952
subst 7811 7812 7769 7921 7953
* 7764 1
+ 55 6736
= 7955 7956
spec 5917 6411 5918
spec 7957 7762 7958
subst 7767 7807 7769 7954 7959
subst 7767 7769 7756 7804 7960
* 7761 458
* 7764 7744
= 7963 7955
= 7744 1
+ 7753 51
+ 1 6387
= 7781 7967
spec 15 7753 974
spec 7968 51 7969
s 7753
+ 6387 51
= 1 7972
= 7972 1
+ 7753 0
s 7975
+ 6387 0
s 7977
= 7978 193
add0 7753
law 7980
refl 7976
law 7982
subst 7979 7975 7753 7981 7983
addS 7753 0
law 7985
subst 7974 7976 7971 7984 7986
refl 7966
law 7988
subst 7973 7966 7971 7987 7989
= 7744 193
refl 458
law 7992
subst 7991 70 7753 7877 7993
subst 7965 7971 7966 7990 7994
subst 7965 7966 7762 7970 7995
refl 7962
law 7997
subst 7964 458 7762 7996 7998
* 1 7744
= 7758 8000
= 7757 1
+ 6411 51
spec 7819 51 7820
s 6411
+ 6389 51
= 1 8006
= 8006 1
+ 6411 0
s 8009
+ 6389 0
s 8011
= 8012 193
add0 6411
law 8014
refl 8010
law 8016
subst 8013 8009 6411 8015 8017
addS 6411 0
law 8019
subst 8008 8010 8005 8018 8020
refl 8003
law 8022
subst 8007 8003 8005 8021 8023
= 7757 193
spec 7875 5 7876
refl 463
law 8027
subst 8025 69 6411 8026 8028
subst 8002 8005 8003 8024 8029
subst 8002 8003 7761 8004 8030
refl 464
law 8032
subst 8001 463 7761 8031 8033
subst 7760 7962 7763 7999 8034
subst 7760 7763 7756 7961 8035
subst 7759 464 7756 8036 8033
+ 7755 51
+ 6387 6389
+ 7770 8039
+ 8040 51
= 8041 1
+ 51 7754
+ 7752 8043
+ 7770 287
+ 51 7779
= 8045 8046
* 17 6417
+ 8048 8
+ 8048 1
+ 5 8050
= 8049 8051
all 8052
spec 34 7752 974
spec 8053 51 8054
spec 8047 7754 8055
+ 7754 51
+ 7752 8057
+ 8039 51
+ 7770 8059
= 8060 7779
= 8059 1
+ 7753 7761
+ 6387 287
= 8064 7796
spec 7788 51 7789
spec 8065 6411 8066
+ 7753 8003
+ 6387 8006
= 8069 7781
refl 8068
law 8071
subst 8070 8003 7761 8004 8072
+ 8039 1
+ 6387 7817
= 8074 8075
+ 6412 5
+ 8077 1
= 8078 7784
all 8079
spec 23 7753 974
spec 8080 6411 8081
spec 8076 51 8082
subst 8062 8068 8063 8073 8083
subst 8062 8063 8043 8067 8084
refl 8058
law 8086
subst 8061 8057 8043 8085 8087
+ 8040 1
+ 7770 8074
= 8089 8090
+ 8048 5
+ 8092 1
= 8093 8049
all 8094
spec 23 7752 974
spec 8095 7754 8096
spec 8091 51 8097
subst 8042 8058 8044 8088 8098
subst 8042 8044 7756 8056 8099
s 7755
= 1 8041
+ 7755 0
s 8103
+ 8040 0
s 8105
= 8106 193
add0 7755
law 8108
refl 8104
law 8110
subst 8107 8103 7755 8109 8111
addS 7755 0
law 8113
subst 8042 8104 8101 8112 8114
refl 8038
law 8116
subst 8102 8038 8101 8115 8117
= 7748 193
= 7747 1
* 1 6411
+ 8121 5
+ 1 8122
* 17 8123
* 5 6389
+ 8125 17
+ 5 8126
* 112 8127
= 8128 1
* 17 8122
+ 70 8130
* 112 8126
+ 148 8132
= 8133 1
+ 7753 8130
+ 6387 8132
= 8136 7781
= 8132 1
* 17 8121
+ 8139 69
* 112 8125
+ 8141 404
= 8142 1
+ 7752 69
+ 7770 404
= 8145 7779
refl 8144
law 8147
subst 8146 69 6411 8026 8148
+ 1 404
= 8142 8150
= 8141 1
* 17 6411
* 1 8153
* 5 7105
= 8155 59
= 7105 1
* 6411 17
spec 7891 17 7892
* 69 17
= 7111 6905
refl 8160
law 8162
subst 8161 69 6411 8026 8163
= 1 7111
* 404 1
* 112 70
= 8166 8167
spec 6648 5 6649
spec 8168 17 8169
subst 8165 8160 8153 8170 8163
subst 8157 8160 8158 8164 8171
subst 8157 8158 7751 8159 8172
refl 8154
law 8174
subst 8156 8153 7751 8173 8175
* 7753 6411
spec 7869 6411 7870
* 70 6411
* 148 6389
= 8180 6390
refl 8179
law 8182
subst 8181 70 7753 7877 8183
= 1 8180
spec 7852 6411 7882
subst 8185 8179 8139 8186 8183
subst 8152 8179 8177 8184 8187
subst 8152 8177 8154 8178 8188
subst 8152 8154 7752 8176 8189
refl 8140
law 8191
subst 8151 8139 7752 8190 8192
subst 8143 8144 7768 8149 8193
+ 8125 1
* 112 8195
+ 8141 309
= 8196 8197
spec 6615 8121 6616
spec 8198 5 8199
subst 8138 8140 7768 8194 8200
refl 8135
law 8202
subst 8137 8130 7768 8201 8203
+ 1 8132
= 8133 8205
refl 8131
law 8207
subst 8206 70 7753 7877 8208
subst 8134 8135 7774 8204 8209
spec 6615 1 6616
spec 5761 8122 8211
subst 8129 8131 7774 8210 8212
subst 8129 7774 7755 7791 8213
= 7747 309
= 7746 1
+ 8122 1
+ 8126 5
= 8218 1
+ 8121 13
+ 8125 8
+ 5 8195
= 8221 8222
* 17 6414
+ 8224 8
+ 8224 1
+ 5 8226
= 8225 8227
all 8228
spec 34 8121 974
spec 8229 1 8230
spec 8223 5 8231
+ 8121 8
+ 8125 18
= 8234 8195
refl 8233
law 8236
subst 8235 8 13 5962 8237
+ 8126 1
+ 8125 25
= 8239 8240
+ 8224 5
+ 8242 1
= 8243 8225
all 8244
spec 23 8121 974
spec 8245 5 8246
spec 8241 1 8247
subst 8219 8233 8220 8238 8248
subst 8219 8220 8123 8232 8249
= 7746 13
= 7745 1
* 5 7762
* 17 7765
= 8254 1
+ 5 8121
spec 5068 8121 5069
* 5 7753
+ 5745 8258
* 17 6387
+ 5748 8260
= 8261 1
+ 5 8258
+ 17 8260
= 8264 25
= 8260 1
* 64 17
spec 6718 17 6719
* 59 17
* 69 112
= 8270 6905
refl 8269
law 8272
subst 8271 59 64 7845 8273
= 1 8270
spec 84 17 7855
subst 8275 8269 8258 8276 8273
subst 8266 8269 8267 8274 8277
subst 8266 8267 8121 8268 8278
refl 8263
law 8280
subst 8265 8258 8121 8279 8281
+ 1 8260
= 8261 8283
refl 8259
law 8285
subst 8284 5745 5 5771 8286
subst 8262 8263 8256 8282 8287
spec 5778 7753 5779
subst 8255 8259 8256 8288 8289
subst 8255 8256 8122 8257 8290
= 7745 70
refl 459
law 8293
subst 8292 458 7762 7996 8294
subst 8252 8253 8122 8291 8295
refl 460
law 8297
subst 8251 459 8122 8296 8298
subst 8216 8217 8123 8250 8299
refl 461
law 8301
subst 8215 460 8123 8300 8302
subst 8120 8124 7755 8214 8303
refl 462
law 8305
subst 8119 461 7755 8304 8306
subst 7749 8101 8038 8118 8307
subst 7749 8038 7756 8100 8308
subst 7749 7756 464 8037 8309
gen 8310
gen 8311
gen 8312
mp 468 7743 8313
intro 8314
* 2290 5
* 2928 1
s 8317
= 8316 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
= 58 420
imp 8326 89
all 8327
spec 3762 193 974
spec 291 1 974
mp 291 8329 8330
= 113 127
imp 8332 89
all 8333
imp 8334 89
imp 691 186
imp 3609 8336
spec 7395 17 7396
spec 8337 112 8338
+ 193 5
= 8340 17
spec 477 5 974
+ 6 17
= 8343 1
+ 51 13
+ 168 5
= 1 8346
= 8346 1
+ 51 17
+ 8349 5
= 8350 1
+ 51 18
= 8352 287
refl 7248
law 8354
subst 8353 8 13 5962 8355
+ 8349 1
+ 51 25
= 8357 8358
spec 7800 5 7801
spec 8359 1 8360
subst 8351 7248 8345 8356 8361
= 8346 13
= 168 1
+ 5 51
spec 5068 51 5069
+ 17 51
= 1 8367
= 8367 1
+ 5 0
s 8370
+ 17 0
s 8372
= 8373 193
add0 5
law 8375
refl 8371
law 8377
subst 8374 8370 5 8376 8378
addS 5 0
law 8380
subst 8369 8371 6 8379 8381
refl 8365
law 8383
subst 8368 8365 6 8382 8384
subst 8364 8365 5913 8366 8385
refl 7
law 8387
subst 8363 6 5913 8386 8388
subst 8348 7798 8345 8362 8389
subst 8347 7 8345 8390 8388
+ 287 5
spec 7800 1 7801
spec 7799 5 8393
= 8343 42
= 6 1
+ 1 51
spec 15 1 974
spec 14 51 8398
= 1 8365
= 8365 1
+ 1 0
s 8402
= 8371 193
add0 1
law 8405
refl 8403
law 8407
subst 8404 8402 1 8406 8408
addS 1 0
law 8410
subst 8401 8403 193 8409 8411
refl 8397
law 8413
subst 8400 8397 193 8412 8414
subst 8396 8397 287 8399 8415
refl 8340
law 8417
subst 8395 193 287 8416 8418
subst 8344 8392 8345 8394 8419
subst 8344 8345 7 8391 8420
subst 8344 7 17 974 8421
mp 8341 8342 8422
intro 8423
mp 479 8339 8424
mp 8335 8425 974
mp 5090 8331 8426
* 3916 5
s 7666
= 8428 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
* 2290 1
* 2289 2289
* 2289 8438
s 8439
= 8437 8440
imp 8441 89
all 8442
= 287 2289
imp 8444 89
all 8445
imp 8446 89
spec 402 436 974
spec 1118 420 1119
mp 1108 8449 1121
mp 3809 8450 974
mp 8447 8448 8451
* 619 746
s 8453
* 8454 5
s 7651
= 8455 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
* 617 17
* 617 3915
* 8464 8465
+ 8466 5
* 3916 8467
= 8468 8429
imp 8469 89
all 8470
imp 8471 89
* 354 2289
* 1388 8473
+ 8474 1
spec 8461 8475 974
* 2290 8475
* 2928 8474
s 8478
= 8477 8479
spec 8470 8474 974
= 8468 1
* 2290 8474
+ 8483 8437
* 3916 8466
+ 8485 8428
= 8486 1
+ 8483 8440
* 3915 3915
* 3915 8489
s 8490
+ 8485 8491
= 8492 1
* 569 8474
s 8494
+ 8483 8495
* 2866 8466
s 8497
+ 8485 8498
= 8499 1
+ 2290 569
* 8501 8474
s 8502
+ 3916 2866
* 8504 8466
s 8505
* 1 8466
s 8507
= 8506 8508
= 1 2957
= 2957 1
+ 354 168
* 8512 568
s 8513
+ 617 354
* 8515 575
s 8516
= 8517 1
+ 2289 569
s 8519
= 1 8504
+ 3916 1
+ 3915 1
s 8523
= 8522 8524
spec 11 2289 974
spec 8525 569 8526
refl 8501
law 8528
subst 8521 8501 8520 8527 8529
= 8517 193
* 8515 1
+ 627 359
= 8532 8533
+ 619 5
* 8535 1
+ 1274 59
= 8536 8537
all 8538
spec 80 354 974
spec 8539 168 8540
spec 8534 568 8541
refl 8514
law 8543
subst 8531 8513 8519 8542 8544
subst 8518 8520 8501 8530 8545
* 1 575
s 8547
= 2957 8548
+ 354 17
s 8550
= 1 8515
addS 354 17
law 8553
refl 8512
law 8555
subst 8552 8512 8551 8554 8556
= 619 193
+ 617 112
= 1 8559
refl 8550
law 8561
subst 8560 8550 127 974 8562
refl 617
law 8564
subst 8558 127 8550 8563 8565
subst 5925 8551 8512 8557 8566
refl 2928
law 8568
subst 8549 617 8512 8567 8569
subst 8511 8514 8501 8546 8570
subst 8510 2928 8501 8571 8569
refl 8503
law 8573
subst 8509 8501 2928 8572 8574
+ 8483 8494
s 8576
+ 8485 8497
s 8578
= 8579 193
= 1 8505
* 8504 1
* 3916 1
* 2866 1
+ 8583 8584
= 8582 8585
+ 8454 5
* 8587 1
* 8454 1
+ 8589 59
= 8588 8590
all 8591
spec 80 2290 974
spec 8592 569 8593
spec 8586 8474 8594
refl 8502
law 8596
subst 8581 8502 8576 8595 8597
refl 8577
law 8599
subst 8580 8576 8502 8598 8600
addS 8483 8494
law 8602
subst 8500 8577 8503 8601 8603
subst 8500 8503 8479 8575 8604
+ 8485 193
= 8492 8606
= 1 8497
= 8497 1
* 168 1388
* 568 8473
* 8610 8611
* 575 8465
* 1 8613
= 8614 8490
* 354 8464
= 1 8616
= 8616 1
* 354 252
* 617 2037
= 8620 627
refl 8619
law 8622
subst 8621 252 568 974 8623
+ 8125 6387
+ 6411 8625
+ 5 8626
= 1 8620
= 8620 1
+ 5 6411
* 6556 8630
* 5894 6394
= 8632 1
+ 8630 8625
+ 6394 1
+ 17 7817
= 8635 8636
spec 5651 6411 5652
spec 8637 8625 8638
* 51 8630
* 112 8630
+ 8640 8641
* 51 6394
* 127 6394
+ 8643 8644
= 8645 1
+ 8630 8641
+ 6394 8644
= 8648 8635
= 8644 1
+ 6387 8125
+ 1 6412
= 7785 8652
spec 15 6387 974
spec 8653 8125 8654
* 112 6411
+ 148 8656
* 127 6389
+ 146 8658
= 8659 1
+ 6387 8656
+ 6412 8658
= 8662 7785
= 8658 1
* 5 404
* 17 6382
= 8666 70
refl 8665
law 8668
subst 8667 404 6389 6810 8669
* 6387 17
* 6412 1
* 17 6258
= 8672 8673
spec 7853 112 7854
spec 8674 17 8675
* 148 17
* 146 112
= 8678 6905
refl 8677
law 8680
subst 8679 148 6387 7146 8681
= 1 8678
* 146 1
* 127 70
= 8684 8685
spec 7121 5 7122
spec 8686 17 8687
subst 8683 8677 8656 8688 8681
subst 8664 8677 8671 8682 8689
subst 8664 8671 8665 8676 8690
subst 8664 8665 8125 8670 8691
refl 8661
law 8693
subst 8663 8656 8125 8692 8694
+ 1 8658
= 8659 8696
refl 8657
law 8698
subst 8697 148 6387 7146 8699
subst 8660 8661 8651 8695 8700
* 127 25
+ 146 6258
= 8702 8703
* 420 8
+ 6260 5910
= 8705 8706
all 8707
spec 74 112 974
spec 8708 5 8709
spec 8704 6411 8710
subst 8650 8657 8651 8701 8711
subst 8650 8651 8625 8655 8712
refl 8647
law 8714
subst 8649 8641 8625 8713 8715
+ 1 8644
= 8645 8717
= 8643 1
* 51 6411
+ 218 8720
+ 1330 7192
= 8722 1
+ 5 8720
+ 17 7192
= 8725 25
spec 56 6411 974
refl 8724
law 8728
subst 8726 8720 6411 8727 8729
+ 1 7192
= 8722 8731
refl 8721
law 8733
subst 8732 218 5 7206 8734
subst 8723 8724 8630 8730 8735
spec 7213 6411 7219
subst 8719 8721 8630 8736 8737
refl 8642
law 8739
subst 8718 8640 8630 8738 8740
subst 8646 8647 8634 8716 8741
spec 7314 8630 7315
subst 8633 8642 8634 8742 8743
subst 8633 8634 8627 8639 8744
* 6556 252
* 5894 2037
= 8747 7312
= 2037 1
* 8349 5
* 6556 17
= 8751 1
+ 218 69
+ 1330 404
= 8754 1
+ 5 69
+ 17 404
= 8757 25
refl 8756
law 8759
subst 8758 69 6411 8026 8760
= 8754 8150
refl 8753
law 8763
subst 8762 218 5 7206 8764
subst 8755 8756 8630 8761 8765
= 7293 7296
spec 5917 17 5918
spec 8767 5 8768
subst 8752 8753 8630 8766 8769
= 2037 7753
= 354 1
spec 3424 51 3425
= 1 6764
= 6764 1
= 6769 193
add0 17
law 8777
refl 8373
law 8779
subst 8776 8372 17 8778 8780
addS 17 0
law 8782
subst 8775 8373 168 8781 8783
refl 8367
law 8785
subst 8774 8367 168 8784 8786
subst 8772 8367 8349 8773 8787
refl 252
law 8789
subst 8771 168 8349 8788 8790
subst 8749 8750 8630 8770 8791
refl 8746
law 8793
subst 8748 252 8630 8792 8794
* 1 2037
= 8620 8796
subst 8797 354 6556 6782 8623
subst 8629 8746 8631 8795 8798
subst 8629 8631 8627 8745 8799
subst 8628 8619 8627 8800 8623
+ 5 6387
* 8349 8802
+ 17 6412
* 6556 8804
= 8805 1
+ 6411 8125
+ 8802 8807
+ 6389 8224
+ 8804 8809
= 8810 1
+ 6387 8807
+ 5 8812
+ 6412 8809
+ 17 8814
= 8815 25
= 8814 1
+ 6411 8651
+ 6412 8224
+ 6389 8819
= 8820 7817
refl 8818
law 8822
subst 8821 8651 8625 8655 8823
+ 6412 7817
+ 6389 7785
= 8825 8826
+ 6527 8
+ 6527 1
+ 5 8829
= 8828 8830
all 8831
spec 34 6387 974
spec 8832 6411 8833
spec 8827 8125 8834
subst 8817 8818 8626 8824 8835
refl 8813
law 8837
subst 8816 8812 8626 8836 8838
+ 8804 1
+ 17 7785
= 8840 8841
spec 5651 6387 5652
spec 8842 8807 8843
subst 8811 8813 8627 8839 8844
* 51 8802
* 17 8802
+ 8846 8847
* 51 8804
* 112 8804
+ 8849 8850
= 8851 1
+ 8802 8847
+ 8804 8850
= 8854 8840
= 8850 1
+ 69 8260
* 112 6412
+ 404 8858
= 8859 1
+ 6411 8260
+ 6389 8858
= 8862 7817
= 8858 1
* 6411 112
spec 7891 112 7892
* 404 127
= 8867 6250
refl 8270
law 8869
subst 8868 69 6411 8026 8870
= 1 8867
spec 8168 112 8169
subst 8872 8270 8260 8873 8870
subst 8864 8270 8865 8871 8874
subst 8864 8865 8125 8866 8875
refl 8861
law 8877
subst 8863 8260 8125 8876 8878
+ 1 8858
= 8859 8880
refl 8857
law 8882
subst 8881 69 6411 8026 8883
subst 8860 8861 8807 8879 8884
* 112 25
+ 404 309
= 8886 8887
spec 6615 5 6616
spec 8888 6387 8889
subst 8856 8857 8807 8885 8890
refl 8853
law 8892
subst 8855 8847 8807 8891 8893
+ 1 8850
= 8851 8895
= 8849 1
+ 218 7928
* 51 6412
+ 1330 8899
= 8900 1
+ 5 7928
+ 17 8899
= 8903 25
spec 56 6387 974
refl 8902
law 8906
subst 8904 7928 6387 8905 8907
+ 1 8899
= 8900 8909
refl 8898
law 8911
subst 8910 218 5 7206 8912
subst 8901 8902 8802 8908 8913
spec 7213 6387 7219
subst 8897 8898 8802 8914 8915
refl 8848
law 8917
subst 8896 8846 8802 8916 8918
subst 8852 8853 8808 8894 8919
spec 8767 8802 8768
subst 8806 8848 8808 8920 8921
subst 8806 8808 8627 8845 8922
* 8349 1388
* 6556 8464
= 8925 7293
= 8464 1
* 6556 5
* 5894 17
= 8929 1
+ 218 148
+ 1330 146
= 8932 1
+ 5 148
+ 17 146
= 8935 25
refl 8934
law 8937
subst 8936 148 6387 7146 8938
+ 1 146
= 8932 8940
refl 8931
law 8942
subst 8941 218 5 7206 8943
subst 8933 8934 8802 8939 8944
spec 7314 5 7315
subst 8930 8931 8802 8945 8946
= 8464 7753
refl 1388
law 8949
subst 8948 354 6556 6782 8950
subst 8927 8928 8802 8947 8951
refl 8924
law 8953
subst 8926 1388 8802 8952 8954
* 1 8464
= 8616 8956
refl 8610
law 8958
subst 8957 168 8349 8788 8959
subst 8618 8924 8803 8955 8960
subst 8618 8803 8627 8923 8961
subst 8618 8627 8619 8801 8962
subst 8618 8619 2289 8624 8963
subst 8617 8610 2289 8964 8959
* 3915 1
= 8966 8490
= 1 8613
= 8613 1
* 568 354
* 8970 2289
* 575 617
* 8972 3915
* 1 3915
= 8973 8974
* 575 1
= 8976 8547
spec 66 568 974
spec 8977 354 8978
refl 8971
law 8980
subst 8975 8970 2289 8979 8981
= 1 8973
* 8972 1
* 575 627
= 8984 8985
* 746 5
* 8987 1
* 746 59
= 8988 8989
all 8990
spec 86 568 974
spec 8991 354 8992
spec 8986 2289 8993
subst 8983 8971 8611 8994 8981
subst 8969 8971 8438 8982 8995
refl 8611
law 8997
subst 8968 8611 8438 8996 8998
refl 8439
law 9000
subst 8967 8438 8611 8999 9001
subst 8615 2289 8610 8965 9002
* 8464 1
* 2866 9004
* 8616 8976
= 9005 9006
* 2912 59
* 746 1
* 624 9009
= 9008 9010
all 9011
* 1207 59
* 933 70
= 9013 9014
all 9015
all 9016
spec 410 168 974
spec 9017 568 9018
spec 9012 1388 9019
spec 9007 8473 9020
subst 8609 8612 8439 9003 9021
refl 8494
law 9023
subst 8608 8494 8439 9022 9024
refl 8488
law 9026
subst 8607 8439 8494 9025 9027
subst 8493 8496 8479 8605 9028
+ 8485 1
= 8486 9030
refl 8484
law 9032
subst 9031 8437 8440 974 9033
subst 8487 8488 8479 9029 9034
+ 8466 1
* 3916 9036
+ 8485 8583
= 9037 9038
* 8454 8
+ 8455 8589
= 9040 9041
all 9042
spec 74 2290 974
spec 9043 8474 9044
spec 9039 1 9045
subst 8482 8484 8479 9035 9046
mp 8480 8481 9047
intro 9048
mp 8472 8476 9049
intro 9050
mp 8463 974 9051
intro 9052
gen 9053
mp 8443 8452 9054
intro 9055
dne 9056
mp 8436 974 9057
intro 9058
gen 9059
mp 8328 8427 9060
intro 9061
dne 9062
mp 8325 974 9063
intro 9064
gen 9065
mp 434 974 9066
intro 9067
dne 9068
intro 9069
intro 9070
intro 9071
intro 9072
gen 9073
gen 9074
gen 9075
gen 9076
mp 457 8315 9077
intro 9078
* 6382 69
= 9080 1
* 112 83
* 112 69
* 127 9083
= 9084 1
* 112 6717
* 146 148
= 1 9087
spec 8686 70 8687
refl 406
law 9090
subst 9088 406 9086 9089 9091
= 9084 6258
= 9083 1
* 17 148
= 1 9095
= 9095 1
= 9095 70
refl 6717
law 9099
subst 9098 70 7753 7877 9100
subst 9097 8258 8121 8279 9101
subst 9096 6717 8121 9102 9100
* 17 64
= 8656 1
* 1 69
= 8665 59
refl 9106
law 9108
subst 9107 69 6411 8026 9109
* 7753 5
spec 7869 5 7870
* 70 5
= 8677 7753
refl 9113
law 9115
subst 9114 70 7753 7877 9116
= 1 8677
spec 7852 5 7882
subst 9118 9113 9104 9119 9116
subst 9105 9113 9111 9117 9120
subst 9105 9111 9106 9112 9121
subst 9105 9106 8121 9110 9122
= 9083 309
refl 83
law 9125
subst 9124 59 64 7845 9126
subst 9094 9104 8121 9123 9127
subst 9094 8121 6717 9103 9128
refl 9082
law 9130
subst 9093 83 6717 9129 9131
subst 9085 9086 406 9092 9132
spec 7120 59 7123
subst 9081 9082 406 9133 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 411 9079 9139
intro 9140
spec 393 1 974
mp 300 9142 974
* 17 7750
s 9144
= 960 9145
imp 9146 89
all 9147
imp 9148 89
s 59
* 6 9150
= 9151 397
spec 9147 9150 974
s 64
* 193 9154
* 1 1
* 1 9156
s 9157
= 9155 9158
subst 1101 5 193 974 1103
* 6 5
s 9161
* 2541 9162
= 9163 1
+ 9156 9157
+ 9156 9165
+ 9156 9166
+ 1 9167
+ 1 9168
+ 1 9169
+ 51 9170
+ 51 9171
* 193 193
* 193 9173
s 9174
* 6 6
* 6 9176
s 9177
= 1 9178
= 9178 1
+ 9171 51
+ 395 396
+ 395 9182
+ 395 9183
+ 5 9184
+ 5 9185
+ 5 9186
+ 51 9187
+ 9188 51
= 9189 1
+ 9170 51
+ 51 9191
+ 9187 51
+ 51 9193
= 9194 287
= 9193 1
+ 51 9169
+ 1 9197
spec 7249 9169 7251
+ 9169 51
+ 1 9200
+ 9186 51
+ 5 9202
= 9203 8
= 9202 1
+ 51 9168
+ 1 9206
spec 7249 9168 7251
+ 9168 51
+ 1 9209
+ 9185 51
+ 5 9211
= 9212 8
= 9211 1
+ 51 9167
+ 1 9215
spec 7249 9167 7251
+ 9167 51
+ 1 9218
+ 9184 51
+ 5 9220
= 9221 8
= 9220 1
+ 51 9166
+ 9156 9224
+ 395 287
+ 395 1
+ 51 9227
= 9226 9228
+ 7750 8
+ 7750 1
+ 5 9231
= 9230 9232
all 9233
spec 34 9156 974
spec 9234 51 9235
spec 9229 9166 9236
+ 9166 51
+ 9156 9238
+ 9183 51
+ 395 9240
= 9241 9227
= 9240 1
+ 51 9165
+ 9156 9244
spec 9229 9165 9236
+ 9165 51
+ 9156 9247
+ 9182 51
+ 395 9249
= 9250 9227
= 9249 1
+ 51 9157
+ 9156 9253
spec 9229 9157 9236
+ 9157 51
+ 9156 9256
+ 396 51
+ 395 9258
= 9259 9227
+ 396 1
+ 1 396
= 9261 9262
spec 15 9157 974
spec 9263 51 9264
refl 9257
law 9266
subst 9260 9256 9253 9265 9267
+ 9182 1
+ 395 9261
= 9269 9270
+ 7750 5
+ 9272 1
= 9273 9230
all 9274
spec 23 9156 974
spec 9275 9157 9276
spec 9271 51 9277
subst 9252 9257 9254 9268 9278
subst 9252 9254 9244 9255 9279
refl 9248
law 9281
subst 9251 9247 9244 9280 9282
+ 9183 1
+ 395 9269
= 9284 9285
spec 9275 9165 9276
spec 9286 51 9287
subst 9243 9248 9245 9283 9288
subst 9243 9245 9224 9246 9289
refl 9239
law 9291
subst 9242 9238 9224 9290 9292
+ 9184 1
+ 395 9284
= 9294 9295
spec 9275 9166 9276
spec 9296 51 9297
subst 9223 9239 9225 9293 9298
subst 9223 9225 9215 9237 9299
refl 9219
law 9301
subst 9222 9218 9215 9300 9302
+ 9185 1
+ 5 9294
= 9304 9305
spec 22 9167 5694
spec 9306 51 9307
subst 9214 9219 9216 9303 9308
subst 9214 9216 9206 9217 9309
refl 9210
law 9311
subst 9213 9209 9206 9310 9312
+ 9186 1
+ 5 9304
= 9314 9315
spec 22 9168 5694
spec 9316 51 9317
subst 9205 9210 9207 9313 9318
subst 9205 9207 9197 9208 9319
refl 9201
law 9321
subst 9204 9200 9197 9320 9322
+ 9187 1
+ 5 9314
= 9324 9325
spec 22 9169 5694
spec 9326 51 9327
subst 9196 9201 9198 9323 9328
subst 9196 9198 9171 9199 9329
refl 9192
law 9331
subst 9195 9191 9171 9330 9332
+ 9188 1
+ 51 9324
= 9334 9335
spec 7800 9170 7801
spec 9336 51 9337
subst 9190 9192 9172 9333 9338
s 9171
= 1 9189
+ 9171 0
s 9342
+ 9188 0
s 9344
= 9345 193
add0 9171
law 9347
refl 9343
law 9349
subst 9346 9342 9171 9348 9350
addS 9171 0
law 9352
subst 9190 9343 9340 9351 9353
refl 9181
law 9355
subst 9341 9181 9340 9354 9356
= 9178 193
= 9177 1
+ 1 9156
+ 1 9360
+ 51 9361
* 287 9362
+ 5 395
+ 5 9364
+ 51 9365
* 5913 9366
= 9367 1
+ 1 9166
+ 9362 9369
+ 5 9183
+ 9366 9371
= 9372 1
+ 9361 9369
+ 51 9374
+ 9365 9371
+ 51 9376
= 9377 287
= 9376 1
+ 9360 9369
+ 1 9380
+ 9364 9371
+ 5 9382
= 9383 8
= 9382 1
+ 9156 9369
+ 1 9386
+ 395 9371
+ 5 9388
= 9389 8
+ 395 8
+ 5 9227
= 9391 9392
spec 9234 1 9235
spec 9393 9166 9394
refl 9387
law 9396
subst 9390 9386 9168 9395 9397
+ 9364 1
= 9399 9392
spec 22 9156 5694
spec 9400 9369 9401
subst 9385 9387 9169 9398 9402
refl 9381
law 9404
subst 9384 9380 9169 9403 9405
+ 9365 1
+ 5 9399
= 9407 9408
spec 22 9360 5694
spec 9409 9369 9410
subst 9379 9381 9170 9406 9411
refl 9375
law 9413
subst 9378 9374 9170 9412 9414
+ 9366 1
+ 51 9407
= 9416 9417
spec 7800 9361 7801
spec 9418 9369 9419
subst 9373 9375 9171 9415 9420
* 51 9362
* 1 9362
+ 9422 9423
* 51 9366
* 5 9366
+ 9425 9426
= 9427 1
+ 9362 9423
+ 9366 9426
= 9430 9416
= 9426 1
* 1 9361
+ 52 9433
* 5 9365
+ 5745 9435
= 9436 1
+ 1 9433
+ 5 9435
= 9439 8
= 9435 1
* 1 9360
+ 9156 9442
* 5 9364
+ 395 9444
= 9445 9227
* 5 8
+ 395 59
= 9447 9448
spec 73 1 5799
spec 9449 9156 9450
refl 9443
law 9452
subst 9446 9442 9165 9451 9453
spec 9449 9360 9450
subst 9441 9443 9166 9454 9455
refl 9438
law 9457
subst 9440 9433 9166 9456 9458
+ 1 9435
= 9436 9460
refl 9434
law 9462
subst 9461 52 1 5807 9463
subst 9437 9438 9369 9459 9464
spec 5814 9361 5815
subst 9432 9434 9369 9465 9466
refl 9429
law 9468
subst 9431 9423 9369 9467 9469
+ 1 9426
= 9427 9471
= 9425 1
* 51 9361
+ 7925 9474
* 51 9365
+ 7925 9476
= 9477 1
+ 51 9474
+ 51 9476
= 9480 287
= 9476 1
* 51 9360
+ 55 9483
* 51 9364
+ 218 9485
= 9486 1
+ 1 9483
+ 5 9485
= 9489 8
= 9485 1
* 51 9156
+ 55 9492
* 51 395
+ 218 9494
= 9495 1
+ 1 9492
+ 5 9494
= 9498 8
spec 56 9156 974
refl 9497
law 9501
subst 9499 9492 9156 9500 9502
+ 1 9494
= 9495 9504
refl 9493
law 9506
subst 9505 55 1 6317 9507
subst 9496 9497 9360 9503 9508
spec 7217 1 7218
spec 7216 9156 9510
subst 9491 9493 9360 9509 9511
refl 9488
law 9513
subst 9490 9483 9360 9512 9514
+ 1 9485
= 9486 9516
refl 9484
law 9518
subst 9517 55 1 6317 9519
subst 9487 9488 9361 9515 9520
spec 7216 9360 9510
subst 9482 9484 9361 9521 9522
refl 9479
law 9524
subst 9481 9474 9361 9523 9525
+ 1 9476
= 9477 9527
refl 9475
law 9529
subst 9528 7925 51 7940 9530
subst 9478 9479 9362 9526 9531
spec 7947 9361 7948
subst 9473 9475 9362 9532 9533
refl 9424
law 9535
subst 9472 9422 9362 9534 9536
subst 9428 9429 9370 9470 9537
spec 5917 1 5918
spec 5916 9362 9539
subst 9368 9424 9370 9538 9540
subst 9368 9370 9171 9421 9541
* 287 9173
* 5913 9176
= 9544 5914
= 9176 1
* 287 287
* 5913 5913
= 9548 1
+ 287 9360
spec 7799 9360 8393
* 1 287
+ 7945 9552
* 51 5913
* 5 5913
+ 9554 9555
= 9556 1
+ 287 9552
+ 5913 9555
= 9559 7798
= 9555 1
+ 52 9156
+ 5745 395
+ 1 395
= 9563 9564
refl 9562
law 9566
subst 9565 52 1 5807 9567
spec 5814 1 5815
subst 9561 9562 9360 9568 9569
refl 9558
law 9571
subst 9560 9552 9360 9570 9572
+ 1 9555
= 9556 9574
= 9554 1
+ 7925 218
= 9577 1
+ 51 55
+ 51 218
= 9580 287
refl 9579
law 9582
subst 9581 55 1 6317 9583
+ 1 218
= 9577 9585
refl 7946
law 9587
subst 9586 7925 51 7940 9588
subst 9578 9579 287 9584 9589
spec 7947 1 7948
subst 9576 7946 287 9590 9591
refl 9553
law 9593
subst 9575 7945 287 9592 9594
subst 9557 9558 9550 9573 9595
spec 5916 287 9539
subst 9549 9553 9550 9596 9597
subst 9549 9550 9362 9551 9598
* 287 193
* 5913 6
= 9601 5914
refl 9600
law 9603
subst 9602 193 287 8416 9604
* 1 6
= 9176 9606
refl 9173
law 9608
subst 9607 193 287 8416 9609
subst 9546 9600 9547 9605 9610
subst 9546 9547 9362 9599 9611
refl 9543
law 9613
subst 9545 9173 9362 9612 9614
* 1 9176
= 9177 9616
refl 9174
law 9618
subst 9617 193 287 8416 9619
subst 9359 9543 9363 9615 9620
subst 9359 9363 9171 9542 9621
refl 9175
law 9623
subst 9358 9174 9171 9622 9624
subst 9180 9340 9181 9357 9625
subst 9180 9181 9172 9339 9626
subst 9179 9175 9172 9627 9624
+ 51 287
+ 51 9360
* 9629 9630
+ 51 5913
+ 51 9364
* 9632 9633
= 9634 1
+ 1 9369
+ 51 9636
+ 9630 9637
+ 5 9371
+ 51 9639
+ 9633 9640
= 9641 1
+ 9360 9637
+ 51 9643
+ 9364 9640
+ 51 9645
= 9646 287
= 9645 1
+ 9156 9637
+ 1 9649
+ 395 9640
+ 5 9651
= 9652 8
= 9651 1
+ 9156 9636
+ 51 9655
+ 395 9639
+ 51 9657
= 9658 287
= 9657 1
spec 9393 9369 9394
subst 9660 9387 9169 9398 9661
refl 9656
law 9663
subst 9659 9655 9169 9662 9664
spec 9229 9636 9236
subst 9654 9656 9197 9665 9666
refl 9650
law 9668
subst 9653 9649 9197 9667 9669
spec 9400 9637 9401
subst 9648 9650 9198 9670 9671
subst 9648 9198 9171 9199 9672
refl 9644
law 9674
subst 9647 9643 9171 9673 9675
+ 9633 1
+ 51 9399
= 9677 9678
spec 7800 9360 7801
spec 9679 9637 9680
subst 9642 9644 9172 9676 9681
* 51 9630
* 287 9630
+ 9683 9684
* 51 9633
* 5913 9633
+ 9686 9687
= 9688 1
+ 9630 9684
+ 9633 9687
= 9691 9677
= 9687 1
+ 1 9165
+ 9630 9694
+ 5 9182
+ 9633 9696
= 9697 1
+ 9360 9694
+ 51 9699
+ 9364 9696
+ 51 9701
= 9702 287
= 9701 1
+ 9156 9694
+ 1 9705
+ 395 9696
+ 5 9707
= 9708 8
spec 9393 9165 9394
refl 9706
law 9711
subst 9709 9705 9369 9710 9712
spec 9400 9694 9401
subst 9704 9706 9636 9713 9714
refl 9700
law 9716
subst 9703 9699 9636 9715 9717
spec 9679 9694 9680
subst 9698 9700 9637 9718 9719
* 1 9630
+ 9683 9721
* 5 9633
+ 9686 9723
= 9724 1
+ 9630 9721
+ 9633 9723
= 9727 9677
= 9723 1
+ 52 9442
+ 5745 9444
= 9731 1
+ 1 9442
+ 5 9444
= 9734 8
refl 9733
law 9736
subst 9735 9442 9165 9451 9737
+ 1 9444
= 9731 9739
refl 9730
law 9741
subst 9740 52 1 5807 9742
subst 9732 9733 9694 9738 9743
spec 5814 9360 5815
subst 9729 9730 9694 9744 9745
refl 9726
law 9747
subst 9728 9721 9694 9746 9748
+ 1 9723
= 9724 9750
= 9686 1
+ 7925 9483
+ 7925 9485
= 9754 1
+ 51 9483
+ 51 9485
= 9757 287
refl 9756
law 9759
subst 9758 9483 9360 9512 9760
= 9754 9516
refl 9753
law 9763
subst 9762 7925 51 7940 9764
subst 9755 9756 9630 9761 9765
spec 7947 9360 7948
subst 9752 9753 9630 9766 9767
refl 9722
law 9769
subst 9751 9683 9630 9768 9770
subst 9725 9726 9695 9749 9771
spec 5916 9630 9539
subst 9693 9722 9695 9772 9773
subst 9693 9695 9637 9720 9774
refl 9690
law 9776
subst 9692 9684 9637 9775 9777
+ 1 9687
= 9688 9779
refl 9685
law 9781
subst 9780 9683 9630 9768 9782
subst 9689 9690 9638 9778 9783
* 9632 1
+ 55 5914
= 9785 9786
spec 5917 287 5918
spec 9787 9630 9788
subst 9635 9685 9638 9784 9789
subst 9635 9638 9172 9682 9790
* 193 1
s 9792
* 9629 9793
* 9632 9162
= 9795 9785
= 9162 1
+ 9360 51
+ 9364 51
= 9799 1
+ 51 9156
+ 1 9801
spec 7249 9156 7251
+ 9156 51
+ 1 9804
+ 395 51
+ 5 9806
= 9807 8
= 9227 9564
spec 15 9156 974
spec 9809 51 9810
refl 9805
law 9812
subst 9808 9804 9801 9811 9813
spec 9400 51 9401
subst 9800 9805 9802 9814 9815
subst 9800 9802 9630 9803 9816
s 9360
= 1 9799
+ 9360 0
s 9820
+ 9364 0
s 9822
= 9823 193
add0 9360
law 9825
refl 9821
law 9827
subst 9824 9820 9360 9826 9828
addS 9360 0
law 9830
subst 9800 9821 9818 9829 9831
refl 9798
law 9833
subst 9819 9798 9818 9832 9834
= 9162 193
= 9161 1
* 287 1
* 5913 5
= 9839 1
+ 55 9156
+ 218 395
= 9842 9564
refl 9841
law 9844
subst 9843 55 1 6317 9845
spec 5916 1 9539
subst 9840 9841 9360 9846 9847
= 9161 64
refl 9792
law 9850
subst 9849 193 287 8416 9851
subst 9837 9838 9360 9848 9852
refl 9793
law 9854
subst 9836 9792 9360 9853 9855
subst 9797 9818 9798 9835 9856
subst 9797 9798 9630 9817 9857
refl 9794
law 9859
subst 9796 9793 9630 9858 9860
* 1 9162
= 9163 9862
s 193
= 2541 1
+ 287 51
+ 5913 51
= 9867 1
+ 51 8397
+ 51 8365
= 9870 287
refl 9869
law 9872
subst 9871 8397 287 8399 9873
spec 7799 51 8393
subst 9868 9869 9629 9874 9875
s 287
= 1 9867
+ 287 0
s 9879
+ 5913 0
s 9881
= 9882 193
add0 287
law 9884
refl 9880
law 9886
subst 9883 9879 287 9885 9887
addS 287 0
law 9889
subst 9868 9880 9877 9888 9890
refl 9866
law 9892
subst 9878 9866 9877 9891 9893
= 2541 193
refl 9864
law 9896
subst 9895 193 287 8416 9897
subst 9865 9877 9866 9894 9898
subst 9865 9866 9629 9876 9899
* 9864 9793
refl 9901
law 9902
subst 9863 9864 9629 9900 9903
subst 9164 9794 9631 9861 9904
subst 9164 9631 9172 9791 9905
subst 9164 9172 9175 9628 9906
subst 9159 193 5 9160 9907
mp 9152 9153 9908
intro 9909
mp 9149 974 9910
intro 9911
gen 9912
mp 196 9143 9913
intro 9914
dne 9915
intro 9916
gen 9917
mp 403 9141 9918
intro 9919
spec 198 1 974
mp 300 980 974
mp 976 9922 989
intro 9923
mp 192 9921 9924
intro 9925
gen 9926
mp 394 9920 9927
intro 9928
imp 381 89
all 9930
= 4309 17
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 672 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
* 193 5
spec 371 9942 974
spec 9941 17 9943
imp 680 89
all 9945
imp 9946 89
spec 9945 1 974
imp 4316 680
* 437 1
+ 9950 5
= 9951 568
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 1987 9956
imp 9957 89
imp 9958 1996
all 9959
= 374 575
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 242 9965
imp 9966 89
= 575 244
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 242 9972
imp 9973 89
imp 9967 9974
all 9975
all 9976
spec 385 112 974
spec 9977 17 9978
spec 9960 5 9979
spec 9949 1 9980
mp 381 9981 974
mp 251 9948 9982
intro 9983
mp 9947 974 9984
intro 9985
gen 9986
mp 9931 9944 9987
intro 9988
dne 9989
gen 9990
gen 9991
gen 9992
mp 392 9929 9993
intro 9994
mp 380 974 4455
intro 9996
dne 9997
mp 242 974 9998
mp 378 974 974
intro 10000
intro 10001
mp 380 974 10002
intro 10003
dne 10004
spec 520 1 974
= 420 1
= 1 4468
subst 10008 374 127 974 4479
subst 10007 374 244 4480 10009
mp 245 10006 10010
intro 10011
mp 522 974 10012
intro 10013
gen 10014
mp 377 10005 10015
intro 10016
dne 10017
mp 248 9999 10018
intro 10019
intro 10020
gen 10021
gen 10022
gen 10023
gen 10024
mp 386 9995 10025
intro 10026
= 360 168
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 358 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 370 10037
all 10038
= 7 168
imp 10040 89
all 10041
imp 10042 89
+ 960 5
= 10044 0
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10043 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
ind 370
+ 58 0
= 10056 0
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 291 10061
imp 10062 89
spec 10052 0 974
mp 291 974 8330
* 193 0
+ 10066 0
= 10067 0
spec 10058 0 974
* 6 0
+ 10070 0
= 10071 1
mul0 193
law 10073
add0 10066
law 10075
subst 10072 10066 0 10074 10076
mp 10068 10069 10077
intro 10078
mp 10060 10065 10079
intro 10080
mp 10063 10064 10081
intro 10082
mp 10054 10055 10083
+ 627 5
= 10085 354
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 7418 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
mp 364 974 974
intro 10096
intro 10097
mp 366 974 10098
intro 10099
dne 10100
+ 1274 5
= 10102 617
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 7509 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
= 6 354
imp 10113 89
= 2229 617
imp 10115 89
all 10116
imp 10117 89
+ 627 168
= 10119 354
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
spec 10110 6 974
imp 8364 89
= 2234 5
imp 10129 89
all 10130
imp 10131 89
imp 10128 10132
imp 1451 10133
spec 210 6 974
spec 10134 354 10135
mp 3630 10136 974
mp 10114 10137 974
mp 10118 974 10138
+ 359 6
= 10140 168
spec 10121 1 974
+ 624 168
= 10143 1
s 360
s 4502
= 10146 193
refl 10145
law 10148
subst 10147 360 17 974 10149
addS 359 5
law 10151
subst 10144 10145 168 10150 10152
mp 10141 10142 10153
intro 10154
mp 10123 10139 10155
intro 10156
mp 10126 10127 10157
intro 10158
mp 10112 974 10159
intro 10160
+ 627 0
= 10162 354
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 1112 10167
imp 10168 89
spec 10110 0 974
spec 291 112 974
mp 1112 974 10171
* 354 193
+ 10173 0
= 10174 168
spec 10164 193 974
+ 4945 0
= 10177 1
+ 359 354
= 4786 1
+ 64 1
+ 64 168
= 10181 10182
= 1 617
= 1 168
refl 6
law 10186
subst 10185 6 354 974 10187
refl 354
law 10189
subst 10184 354 6 10188 10190
+ 58 6
refl 10192
law 10193
subst 10183 6 354 10191 10194
subst 10180 10140 168 10153 10195
mulS 354 1
law 10197
add0 10173
law 10199
subst 10178 10173 10179 10198 10200
subst 10178 10179 168 10196 10201
mp 10175 10176 10202
intro 10203
mp 10166 10172 10204
intro 10205
mp 10169 10170 10206
intro 10207
mp 10112 974 10208
intro 10209
mp 10114 10161 10210
intro 10211
dne 10212
mp 10112 974 10213
intro 10214
gen 10215
mp 363 10101 10216
intro 10217
dne 10218
intro 10219
mp 366 974 4676
intro 10221
dne 10222
mp 358 10220 10223
mp 10095 974 10224
intro 10225
gen 10226
mp 369 974 10227
intro 10228
dne 10229
intro 10230
gen 10231
mp 10039 10084 10232
gen 10233
mp 372 10027 10234
intro 10235
= 8 354
imp 10237 89
all 10238
imp 10239 89
imp 10240 339
imp 300 10241
all 10242
imp 10243 343
imp 10244 89
imp 10245 89
imp 300 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 351 10251
all 10252
= 8 0
imp 10254 89
all 10255
imp 10256 89
imp 10257 339
imp 300 10258
all 10259
imp 10260 200
imp 10261 89
imp 10262 89
imp 300 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
ind 351
= 59 168
imp 10270 89
all 10271
imp 10272 89
imp 10257 10273
imp 300 10274
all 10275
imp 102 89
imp 10276 10277
imp 10278 89
imp 10279 89
imp 291 10280
imp 10281 89
spec 10266 193 974
= 287 0
imp 10284 89
all 10285
imp 10286 89
spec 181 0 974
imp 108 300
imp 296 10289
all 10290
spec 125 51 974
spec 10291 1 10292
spec 10290 0 10293
mp 300 10294 974
mp 10257 10295 974
mp 10287 10288 10296
intro 10297
dne 10298
intro 10299
intro 10300
gen 10301
mp 10276 974 10302
mp 102 10303 4291
intro 10304
mp 10279 10065 10305
intro 10306
mp 10282 10283 10307
intro 10308
mp 10268 10269 10309
= 8 617
imp 10311 89
all 10312
imp 10313 89
imp 10314 339
imp 300 10315
all 10316
imp 691 89
imp 10317 10318
imp 10319 89
imp 10320 89
imp 300 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
* 5 168
= 287 10327
imp 10328 89
all 10329
imp 10330 89
* 17 354
= 59 10332
imp 10333 89
all 10334
imp 10335 89
imp 10240 10336
imp 300 10337
all 10338
= 113 10327
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10339 10344
imp 10345 89
imp 10346 89
imp 10331 10347
imp 10348 89
spec 10324 9606 974
= 287 168
imp 10351 89
all 10352
imp 10353 89
spec 307 1 974
spec 306 6 10355
mp 300 10356 974
spec 291 5 974
mp 10354 10357 10358
mp 10331 974 10359
imp 10185 89
= 70 112
imp 10362 89
all 10363
imp 10364 89
= 70 148
imp 10366 89
all 10367
imp 10368 89
imp 10365 10369
spec 320 1 974
spec 319 5 10371
spec 10370 168 10372
imp 419 472
imp 300 10374
spec 10375 1 974
mp 300 10376 974
spec 322 17 7632
spec 209 168 5042
mp 10240 10379 974
mp 10361 10380 974
mp 358 10378 10381
mp 335 10377 10382
mp 339 10373 10383
mp 10336 974 10384
intro 10385
= 64 10327
spec 10334 5 974
= 7753 10332
subst 986 1 168 974 988
* 1 354
= 359 10391
spec 66 168 974
spec 10392 5 10393
subst 10389 168 1 10390 10394
mp 10387 10388 10395
intro 10396
mp 10336 974 10397
intro 10398
mp 10361 10386 10399
intro 10400
dne 10401
intro 10402
intro 10403
gen 10404
mp 10339 974 10405
= 8 10327
imp 10407 89
all 10408
imp 10409 89
spec 3416 1 3417
spec 5209 9606 10411
mp 121 10412 974
spec 330 1 974
spec 329 6 10414
mp 10354 10415 10358
mp 10410 10413 10416
mp 10343 10406 10417
intro 10418
mp 10346 10360 10419
intro 10420
mp 10349 10350 10421
intro 10422
intro 10423
mp 121 974 974
intro 10425
intro 10426
mp 344 974 10427
intro 10428
dne 10429
mp 121 10424 10430
intro 10431
mp 342 974 974
intro 10433
intro 10434
mp 344 974 10435
intro 10436
dne 10437
mp 342 10432 10438
intro 10439
mp 345 974 974
intro 10441
intro 10442
mp 347 974 10443
intro 10444
dne 10445
mp 345 10440 10446
intro 10447
mp 347 974 3587
intro 10449
dne 10450
mp 300 10448 10451
intro 10452
mp 348 10453 974
mp 10326 974 10454
intro 10455
gen 10456
mp 350 974 10457
intro 10458
dne 10459
intro 10460
gen 10461
mp 10253 10310 10462
gen 10463
mp 353 10236 10464
intro 10465
+ 5748 1
= 10467 69
imp 10468 89
all 10469
imp 10470 89
= 25 5748
imp 10472 89
all 10473
imp 10474 89
= 113 6601
imp 10476 89
all 10477
imp 10478 89
+ 6601 1
= 10480 5
imp 10481 89
all 10482
imp 10483 89
imp 10484 121
imp 10479 10485
spec 5210 5745 5211
spec 10486 59 10487
= 5 5745
spec 5049 5745 5050
= 1 5748
refl 5745
law 10492
subst 10491 5745 5 5771 10493
mp 10489 10490 10494
mp 10475 10488 10495
= 10480 148
imp 10497 89
all 10498
imp 10499 89
imp 300 10500
imp 7440 10501
= 147 6612
imp 10503 89
all 10504
imp 10505 89
imp 108 10506
imp 5260 10507
all 10508
= 3143 112
imp 10510 89
all 10511
imp 10512 89
* 420 17
+ 10514 1
= 10515 148
imp 10516 89
all 10517
imp 10518 89
imp 108 10519
imp 10513 10520
all 10521
all 10522
spec 157 5 974
spec 10523 5 10524
spec 10509 51 10525
spec 10502 1 10526
mp 3622 10527 3624
mp 300 10528 974
mp 10471 10496 10529
intro 10530
gen 10531
gen 10532
mp 331 10466 10533
intro 10534
+ 8367 1
= 10536 8365
imp 10537 89
all 10538
imp 10539 89
= 6479 18
imp 10541 89
all 10542
imp 10543 89
imp 10544 5207
all 10545
spec 166 5 974
spec 10546 1 10547
spec 164 51 10548
= 169 8365
imp 10550 89
all 10551
imp 10552 89
= 10536 168
imp 10554 89
all 10555
imp 10556 89
+ 6764 1
= 10558 354
imp 10559 89
all 10560
imp 10561 89
= 10558 5
imp 10563 89
all 10564
imp 10565 89
imp 1451 10566
imp 10562 10567
+ 5926 1
= 10569 17
imp 10570 89
all 10571
imp 10572 89
= 10569 5
imp 10574 89
all 10575
imp 10576 89
imp 108 10577
imp 10573 10578
all 10579
spec 125 8365 974
spec 10580 6 10581
spec 10568 8397 10582
= 8365 6
imp 8369 10566
spec 110 8365 974
spec 10585 6 10586
subst 10185 6 5913 8386 10187
subst 8369 5913 6 10588 8366
mp 10584 10587 10589
mp 10557 10583 10590
= 7 8365
imp 10592 89
all 10593
imp 10594 89
= 721 168
imp 10596 89
all 10597
imp 10598 89
imp 186 1451
imp 10599 10600
spec 1464 193 1465
spec 10601 8397 10602
mp 173 10603 974
= 193 8397
imp 8396 186
spec 110 193 974
spec 10606 8397 10607
subst 8400 8397 287 8399 8414
subst 8396 287 8397 10609 8416
mp 10605 10608 10610
mp 10595 10604 10611
mp 10553 10591 10612
mp 10540 10549 10613
intro 10614
gen 10615
gen 10616
mp 324 10535 10617
intro 10618
= 6258 404
imp 10620 89
all 10621
imp 10622 89
* 112 64
= 10624 69
spec 10621 64 974
* 127 6411
= 10627 1
* 309 5
* 6612 17
= 10630 7753
refl 10629
law 10632
subst 10631 309 17 974 10633
= 1 10630
spec 7121 1 7122
spec 6647 5 10636
subst 10635 10629 10624 10637 10633
subst 10628 10629 69 10634 10638
mp 10625 10626 10639
intro 10640
mp 10623 974 10641
intro 10642
gen 10643
mp 312 974 10644
intro 10645
dne 10646
intro 10647
gen 10648
gen 10649
gen 10650
mp 321 10619 10651
intro 10652
+ 7925 1
= 10654 69
imp 10655 89
all 10656
imp 10657 89
= 287 7925
imp 10659 89
all 10660
imp 10661 89
= 10654 5
imp 10663 89
all 10664
imp 10665 89
imp 10666 300
imp 10662 10667
spec 10291 7925 10292
spec 10668 59 10669
= 51 7925
= 51 1
imp 10672 300
spec 110 51 974
spec 10673 7925 10674
= 1 7925
refl 7925
law 10677
subst 10676 7925 51 7940 10678
mp 10671 10675 10679
mp 10662 10670 10680
= 10654 148
imp 10682 89
all 10683
imp 10684 89
imp 300 10685
imp 549 10686
= 5271 6612
imp 10688 89
all 10689
imp 10690 89
imp 108 10691
imp 415 10692
all 10693
spec 5286 5 5287
spec 10694 51 10695
spec 10687 1 10696
mp 296 10697 974
mp 300 10698 974
mp 10658 10681 10699
intro 10700
intro 10701
gen 10702
gen 10703
mp 308 10653 10704
intro 10705
imp 97 291
spec 175 0 974
spec 10707 1 10708
mp 97 10709 7400
gen 10710
mp 292 10706 10711
intro 10712
= 51 225
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 223 10718
imp 10719 89
= 51 244
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 242 10725
imp 10726 89
= 51 263
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 261 10732
imp 10733 89
imp 10727 10734
imp 236 10735
all 10736
all 10737
imp 10720 89
imp 10738 10739
imp 10740 89
imp 10741 89
imp 10720 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
spec 284 51 974
s 7925
= 217 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 51
= 51 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
* 168 51
s 10763
= 7 10764
imp 10765 89
all 10766
imp 10767 89
* 1 10764
+ 10769 5
= 51 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10768 10775
imp 10776 89
* 255 51
s 10778
= 254 10779
imp 10780 89
all 10781
imp 10782 89
* 1 10779
+ 10784 252
= 51 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10783 10790
imp 10791 89
imp 10777 10792
imp 236 10793
all 10794
all 10795
imp 10762 89
imp 10796 10797
imp 10798 89
imp 10799 89
imp 10762 10800
imp 10801 89
spec 10745 51 974
+ 216 0
= 10804 10749
spec 10751 0 974
= 10804 1
+ 51 51
= 1 10749
= 10749 1
= 1 10808
= 10808 1
+ 51 0
s 10813
= 10814 193
add0 51
law 10816
refl 10814
law 10818
subst 10815 10813 51 10817 10819
addS 51 0
law 10821
subst 10812 10814 216 10820 10822
refl 10808
law 10824
subst 10811 10808 216 10823 10825
= 10749 193
refl 10749
law 10828
subst 10827 7925 51 7940 10829
subst 10810 216 10808 10826 10830
subst 10809 10749 10808 10831 10829
+ 10808 0
add0 10808
law 10834
= 10804 8402
refl 10804
law 10837
subst 10836 216 10808 10826 10838
subst 10807 10833 10808 10835 10839
subst 10807 10808 10749 10832 10840
mp 10805 10806 10841
intro 10842
mp 10753 974 10843
* 0 10749
+ 10845 51
= 51 10846
spec 10757 0 974
= 1 10846
= 10846 1
+ 0 51
spec 3 51 974
= 10846 8397
= 10845 1
* 0 10808
spec 49 10808 974
= 10845 48
refl 10845
law 10858
subst 10857 10749 10808 10831 10859
subst 10854 10855 0 10856 10860
refl 10846
law 10862
subst 10853 10845 0 10861 10863
subst 10850 10851 51 10852 10864
subst 10849 10846 51 10865 10863
mp 10847 10848 10866
intro 10867
mp 10759 10844 10868
intro 10869
mp 10762 974 10870
mp 10796 974 3686
mp 10762 10872 10870
intro 10873
mp 10799 10871 10874
intro 10875
mp 10802 10803 10876
intro 10877
mp 10747 10748 10878
intro 10879
mp 286 10713 10880
intro 10881
spec 1464 1 1465
spec 7394 5 10883
spec 2522 1 2523
mp 108 10885 974
mp 187 10886 974
mp 186 10884 10887
mp 204 10888 974
mp 3667 3668 10889
intro 10890
dne 10891
intro 10892
intro 10893
gen 10894
gen 10895
mp 215 10882 10896
intro 10897
mp 192 9921 974
= 618 112
imp 10900 89
all 10901
imp 10902 89
spec 10901 1 974
+ 617 5
= 10905 1
= 1 133
refl 135
law 10908
subst 10907 135 17 974 10909
subst 5562 17 135 10910 5569
= 10905 128
+ 51 3423
+ 112 193
+ 127 6
= 1 10915
= 10915 1
+ 112 287
+ 127 5913
= 10919 1
+ 51 113
+ 51 3227
= 10922 287
spec 6151 1 6152
refl 10921
law 10925
subst 10923 113 3423 10924 10926
+ 127 287
+ 51 128
= 10928 10929
spec 6163 51 6164
spec 10930 1 10931
subst 10920 10921 10913 10927 10932
= 10915 128
refl 10914
law 10935
subst 10934 193 287 8416 10936
subst 10917 10918 10913 10933 10937
subst 10916 10914 10913 10938 10936
+ 6556 1
+ 5894 5
= 10941 1
+ 5894 1
= 10943 10929
spec 7800 112 7801
spec 10944 1 10945
subst 10942 10921 10913 10927 10946
= 10905 13
refl 721
law 10949
subst 10948 354 6556 6782 10950
subst 10906 10940 10913 10947 10951
subst 10906 10913 10914 10939 10952
subst 10912 193 5 9160 10953
subst 10906 135 17 10911 10954
mp 7389 10904 10955
intro 10956
mp 10903 974 10957
intro 10958
gen 10959
mp 196 10899 10960
intro 10961
dne 10962
mp 7392 974 10963
intro 10964
= 112 113
= 1 6768
refl 8372
law 10968
subst 10967 8372 17 8778 10969
subst 10966 0 1 989 10970
subst 1753 25 5 974 10971
mp 37 974 10972
intro 10973
dne 10974
mp 7392 974 10975
intro 10976
mp 192 10965 10977
intro 10978
dne 10979
mp 7392 974 10980
intro 10981
gen 10982
mp 107 974 10983
intro 10984
dne 10985
intro 10986
intro 10987
gen 10988
gen 10989
mp 211 10898 10990
intro 10991
imp 186 89
= 8 168
imp 10994 89
all 10995
imp 10996 89
imp 10993 10997
all 10998
imp 206 10999
all 11000
imp 97 89
imp 11002 10257
all 11003
ind 206
mp 97 974 7400
intro 11006
dne 11007
intro 11008
gen 11009
mp 11004 11005 11010
= 25 354
imp 11012 89
all 11013
imp 11014 89
spec 175 1 974
spec 174 17 11016
imp 10318 419
spec 11018 1 974
= 618 6
imp 11020 89
all 11021
imp 11022 89
imp 691 11023
spec 175 17 974
spec 11024 1 11025
mp 121 11026 974
subst 1461 193 5 9160 11027
mp 7392 974 11028
intro 11029
mp 343 11019 11030
mp 335 11017 11031
subst 10314 193 5 9160 11032
mp 11015 974 11033
intro 11034
gen 11035
mp 196 10899 11036
intro 11037
dne 11038
mp 10997 974 11039
intro 11040
spec 97 6 974
subst 10240 0 1 989 11042
mp 10997 974 11043
intro 11044
mp 192 11041 11045
intro 11046
dne 11047
intro 11048
gen 11049
intro 11050
gen 11051
mp 11001 11011 11052
mp 207 10992 11053
intro 11054
= 193 0
imp 11056 89
= 6 193
imp 11058 89
all 11059
imp 11060 89
imp 11057 11061
imp 198 11062
all 11063
= 0 0
imp 11065 89
= 0 193
imp 11067 89
all 11068
imp 11069 89
imp 11066 11070
ind 198
refl 0
law 11073
mp 11065 974 11074
intro 11075
dne 11076
intro 11077
mp 11071 11072 11078
= 193 193
spec 11059 1 974
refl 193
law 11082
mp 11080 11081 11083
intro 11084
intro 11085
intro 11086
gen 11087
mp 11064 11079 11088
mp 199 11055 11089
intro 11090
mp 186 10884 974
spec 110 1 974
spec 109 5 11093
subst 1101 5 1 974 1103
mp 986 11094 11095
mp 204 11092 11096
mp 3667 3668 11097
intro 11098
intro 11099
gen 11100
gen 11101
mp 190 11091 11102
intro 11103
nz 1
law 11105
+ 5 193
= 11107 8370
+ 1 6
= 11109 8402
= 6 0
imp 11110 11111
+ 1 168
= 11113 13
= 168 5
imp 11114 11115
all 11116
spec 46 193 974
spec 11117 0 11118
spec 11112 5 11119
+ 17 6
= 11121 1
= 1 8372
refl 8370
law 11124
subst 11123 8370 5 8376 11125
subst 8348 5 8370 11126 974
+ 17 5913
= 11128 1
+ 17 287
= 11130 8358
spec 6004 51 6005
spec 11131 1 11132
subst 11129 7248 8345 8356 11133
= 11121 25
refl 11107
law 11136
subst 11135 193 287 8416 11137
subst 11122 7247 8345 11134 11138
subst 11122 8345 7 8391 11139
subst 11122 7 8370 11127 11140
mp 11108 11120 11141
mp 11056 11106 11142
mp 89 974 11143
intro 11144
gen 11145
mp 179 974 11146
intro 11147
dne 11148
intro 11149
gen 11150
mp 182 11104 11151
intro 11152
spec 10597 1 974
+ 354 5
= 11155 193
= 1 135
refl 25
law 11158
subst 11157 25 5 974 11159
subst 1101 5 25 11160 1103
= 11155 1
+ 51 42
s 25
s 135
= 1 11165
= 11165 1
+ 42 51
+ 5 112
+ 11169 51
= 11170 1
+ 1 8349
spec 7249 17 7251
+ 1 8367
+ 5 6764
= 11175 8
refl 11174
law 11177
subst 11176 8367 8349 8773 11178
+ 11169 1
= 11180 6002
spec 22 17 5694
spec 11181 51 11182
subst 11171 11174 11172 11179 11183
subst 11171 11172 11163 11173 11184
s 42
= 1 11170
+ 42 0
s 11188
+ 11169 0
s 11190
= 11191 193
add0 42
law 11193
refl 11189
law 11195
subst 11192 11188 42 11194 11196
addS 42 0
law 11198
subst 11171 11189 11186 11197 11199
refl 11168
law 11201
subst 11187 11168 11186 11200 11202
= 11165 193
spec 3424 1 3425
refl 11164
law 11206
subst 11204 25 42 11205 11207
subst 11167 11186 11168 11203 11208
subst 11167 11168 11163 11185 11209
subst 11166 11164 11163 11210 11207
+ 6556 5
= 11212 1
+ 51 135
= 11214 287
refl 8358
law 11216
subst 11215 25 42 11205 11217
= 10940 10921
spec 7800 17 7801
spec 11219 1 11220
subst 11213 8358 11163 11218 11221
= 11155 13
refl 169
law 11224
subst 11223 168 8349 8788 11225
subst 11162 8357 11163 11222 11226
subst 11162 11163 11164 11211 11227
subst 11156 25 5 11161 11228
mp 170 11154 11229
intro 11230
mp 10599 974 11231
intro 11232
gen 11233
mp 107 974 11234
intro 11235
dne 11236
intro 11237
gen 11238
gen 11239
mp 176 11153 11240
intro 11241
spec 130 1 974
+ 113 5
= 11244 18
= 6479 113
= 3227 112
imp 11246 11247
= 3082 8
= 3081 5
imp 11249 11250
all 11251
spec 40 113 974
spec 11252 17 11253
spec 11248 5 11254
+ 3227 17
= 11256 1
+ 1 11169
+ 133 5
= 1 11259
= 11259 1
+ 17 127
+ 11262 5
= 11263 1
+ 5 3423
spec 32 112 6020
+ 17 3227
= 11267 25
refl 6002
law 11269
subst 11268 113 3423 10924 11270
+ 11262 1
+ 17 128
= 11272 11273
spec 5651 112 5652
spec 11274 1 11275
subst 11264 6002 11265 11271 11276
subst 11264 11265 11258 11266 11277
= 11259 13
spec 6151 5 6152
refl 159
law 11281
subst 11279 135 11169 11280 11282
subst 11261 11180 11258 11278 11283
subst 11260 159 11258 11284 11282
+ 3423 5
+ 5 127
+ 11287 17
= 11288 1
+ 1 135
+ 5 133
= 11291 8
refl 11290
law 11293
subst 11292 135 11169 11280 11294
+ 11287 1
= 11296 6172
spec 22 112 5694
spec 11297 5 11298
subst 11289 11290 11258 11295 11299
= 11256 42
refl 11244
law 11302
subst 11301 113 3423 10924 11303
subst 11257 11286 11258 11300 11304
subst 11257 11258 159 11285 11305
subst 11257 159 18 974 11306
mp 11245 11255 11307
mp 114 11243 11308
intro 11309
mp 132 974 11310
intro 11311
gen 11312
mp 162 974 11313
intro 11314
dne 11315
intro 11316
gen 11317
gen 11318
gen 11319
mp 167 11242 11320
intro 11321
* 420 112
+ 11323 1
= 11324 146
imp 11325 89
all 11326
imp 11327 89
* 568 127
+ 11329 1
= 11330 11323
imp 11331 89
all 11332
imp 11333 89
+ 6387 6258
+ 11323 11335
= 11336 146
spec 11332 11335 974
+ 6412 64
+ 11329 11339
= 11340 6905
= 1 5531
refl 531
law 11343
subst 11342 531 127 974 11344
subst 4470 127 531 11345 4472
* 5531 5
+ 6412 11347
+ 11329 11348
* 5531 1
= 11349 11350
= 1 3227
refl 113
law 11353
subst 11352 113 17 974 11354
subst 5562 17 113 11355 5569
= 11349 1
+ 6387 6527
+ 5575 11358
+ 64 11359
* 531 113
* 5531 3227
= 1 11362
= 11362 1
+ 5 420
* 11365 3423
+ 17 568
* 11367 11287
= 11368 1
+ 64 6387
+ 5575 6527
+ 11370 11371
+ 6411 6412
* 127 568
+ 5594 11374
+ 11373 11375
= 11376 1
+ 6387 11371
+ 64 11378
+ 6412 11375
+ 6411 11380
= 11381 6430
+ 6412 5621
+ 5594 7785
= 11383 11384
spec 8832 5575 8833
spec 11385 6527 11386
refl 11379
law 11388
subst 11382 11378 11359 11387 11389
+ 11373 1
+ 6411 7785
= 11391 11392
spec 6547 6387 6548
spec 11393 11371 11394
subst 11377 11379 11360 11390 11395
* 5 3423
* 420 3423
+ 11397 11398
* 17 11287
* 568 11287
+ 11400 11401
= 11402 1
+ 11370 11398
+ 11373 11401
= 11405 11391
= 11401 1
+ 5910 11323
+ 6231 11329
= 11409 1
+ 5575 11323
+ 5594 11329
= 11412 5621
spec 6238 112 6239
refl 11411
law 11415
subst 11413 11323 6527 11414 11416
+ 1 11329
= 11409 11418
refl 11408
law 11420
subst 11419 5910 5575 6240 11421
subst 11410 11411 11371 11417 11422
* 568 8
+ 6231 6237
= 11424 11425
* 575 8
* 575 5
+ 11428 8976
= 11427 11429
all 11430
spec 74 420 974
spec 11431 1 11432
spec 11426 112 11433
subst 11407 11408 11371 11423 11434
refl 11404
law 11436
subst 11406 11398 11371 11435 11437
+ 1 11401
= 11402 11439
= 11400 1
+ 59 6387
+ 69 6412
= 11443 8652
refl 11442
law 11445
subst 11444 59 64 7845 11446
spec 5762 1 5763
spec 72 112 11448
subst 11441 11442 11370 11447 11449
refl 11399
law 11451
subst 11440 11397 11370 11450 11452
subst 11403 11404 11372 11438 11453
* 11367 1
+ 70 6237
= 11455 11456
* 135 1
+ 309 59
= 11458 11459
all 11460
spec 80 5 974
spec 11461 420 11462
spec 11457 3423 11463
subst 11369 11399 11372 11454 11464
subst 11369 11372 11360 11396 11465
* 11365 113
* 11367 3227
= 11468 11455
refl 11467
law 11470
subst 11469 113 3423 10924 11471
* 1 3227
= 11362 11473
spec 5856 5 5857
refl 11361
law 11476
subst 11474 531 11365 11475 11477
subst 11364 11467 11366 11472 11478
subst 11364 11366 11360 11466 11479
subst 11363 11361 11360 11480 11477
+ 5575 6387
+ 64 11482
+ 6527 11483
+ 5594 6412
+ 6411 11485
+ 11374 11486
= 11487 1
+ 6527 11482
+ 64 11489
+ 11374 11485
+ 6411 11491
= 11492 6430
= 11491 1
+ 6527 6387
+ 5575 11495
+ 11374 6412
+ 5594 11497
= 11498 5621
+ 11374 1
+ 1 11374
= 11500 11501
spec 15 6527 974
spec 11502 6387 11503
refl 11496
law 11505
subst 11499 11495 11358 11504 11506
+ 11374 5621
+ 5594 11500
= 11508 11509
* 420 575
+ 11511 8
+ 11511 1
+ 5 11513
= 11512 11514
all 11515
spec 34 6527 974
spec 11516 5575 11517
spec 11510 6387 11518
subst 11494 11496 11359 11507 11519
refl 11490
law 11521
subst 11493 11489 11359 11520 11522
+ 11374 6430
+ 6411 11500
= 11524 11525
spec 11516 64 11517
spec 11526 11482 11527
subst 11488 11490 11360 11523 11528
* 531 1
+ 6387 11530
+ 6527 11531
+ 11374 11348
= 11533 11500
= 11348 1
+ 64 5575
+ 6387 11536
+ 6411 5594
+ 6412 11538
= 11539 1
+ 6387 5575
+ 64 11541
+ 6412 5594
+ 6411 11543
= 11544 6430
spec 8653 5575 8654
refl 11542
law 11547
subst 11545 11541 11482 11546 11548
+ 6412 6430
= 11550 11392
spec 8832 64 8833
spec 11551 5575 11552
subst 11540 11542 11483 11549 11553
= 11348 7785
= 11347 1
* 11365 1
* 11367 5
= 11558 1
+ 59 5910
+ 69 6231
= 11561 1
+ 64 5910
+ 6411 6231
= 11564 6430
refl 11563
law 11566
subst 11565 5910 5575 6240 11567
= 11561 6244
refl 11560
law 11570
subst 11569 59 64 7845 11571
subst 11562 11563 11536 11568 11572
spec 11457 1 11463
subst 11559 11560 11536 11573 11574
= 11347 64
refl 11530
law 11577
subst 11576 531 11365 11475 11578
subst 11556 11557 11536 11575 11579
refl 11531
law 11581
subst 11555 11530 11536 11580 11582
subst 11535 11537 11483 11554 11583
refl 11532
law 11585
subst 11534 11531 11483 11584 11586
+ 1 11348
= 11349 11588
+ 11323 11531
refl 11590
law 11591
subst 11589 11323 6527 11414 11592
subst 11357 11532 11484 11587 11593
subst 11357 11484 11360 11529 11594
subst 11357 11360 11361 11481 11595
subst 11351 113 17 11356 11596
subst 11341 531 127 11346 11597
mp 11337 11338 11598
intro 11599
mp 11334 974 11600
intro 11601
gen 11602
mp 116 974 11603
intro 11604
dne 11605
mp 11328 974 11606
intro 11607
gen 11608
mp 131 974 11609
intro 11610
dne 11611
intro 11612
intro 11613
gen 11614
gen 11615
gen 11616
gen 11617
mp 158 11322 11618
intro 11619
+ 420 112
+ 11621 1
= 11622 133
imp 11623 89
all 11624
imp 11625 89
+ 568 127
+ 11627 1
= 11628 11621
imp 11629 89
all 11630
imp 11631 89
+ 11621 8
= 11633 133
spec 11630 8 974
+ 11627 18
= 11636 3423
+ 5531 1
= 11636 11638
= 11636 1
+ 112 420
+ 5 11641
+ 1 11642
+ 531 113
+ 5531 3227
= 1 11645
= 11645 1
+ 11365 3423
+ 11367 11287
= 11649 1
+ 1 11641
+ 5 11651
spec 32 11641 6020
+ 420 3423
+ 5 11654
+ 568 11287
+ 17 11656
= 11657 25
= 11656 1
+ 1 11621
+ 5 11627
= 11661 8
spec 5856 112 5857
refl 11660
law 11664
subst 11662 11621 11641 11663 11665
+ 568 8
+ 5 3155
= 11667 11668
+ 575 8
+ 5 1434
= 11670 11671
all 11672
spec 34 420 974
spec 11673 1 11674
spec 11669 112 11675
subst 11659 11660 11651 11666 11676
refl 11655
law 11678
subst 11658 11654 11651 11677 11679
+ 11367 1
+ 17 3155
= 11681 11682
spec 5651 420 5652
spec 11683 3423 11684
subst 11650 11655 11652 11680 11685
subst 11650 11652 11643 11653 11686
+ 11365 113
+ 11367 3227
= 11689 11681
refl 11688
law 11691
subst 11690 113 3423 10924 11692
+ 1 3227
= 11645 11694
refl 11644
law 11696
subst 11695 531 11365 11475 11697
subst 11647 11688 11648 11693 11698
subst 11647 11648 11643 11687 11699
subst 11646 11644 11643 11700 11697
+ 11641 13
+ 127 568
+ 11703 5703
= 11704 1
+ 1 11365
+ 112 11706
+ 5 11367
+ 127 11708
= 11709 1
+ 112 11365
+ 1 11711
+ 127 11367
+ 5 11713
= 11714 8
+ 127 25
= 11716 11273
spec 6163 5 6164
spec 11717 420 11718
refl 11712
law 11720
subst 11715 11711 11642 11719 11721
spec 6173 11365 6174
subst 11710 11712 11643 11722 11723
+ 420 13
+ 112 11725
+ 568 5703
+ 127 11727
= 11728 128
= 11727 1
+ 1 531
+ 5 5531
= 11732 8
refl 11731
law 11734
subst 11733 531 11365 11475 11735
spec 11669 5 11675
subst 11730 11731 11706 11736 11737
refl 11726
law 11739
subst 11729 11725 11706 11738 11740
+ 11703 1
+ 127 3155
= 11742 11743
+ 531 1
= 11745 6160
all 11746
spec 23 112 974
spec 11747 420 11748
spec 11744 13 11749
subst 11705 11726 11707 11741 11750
subst 11705 11707 11643 11724 11751
+ 11641 8
+ 11703 18
= 11754 11742
refl 11753
law 11756
subst 11755 8 13 5962 11757
+ 1 18
= 11636 11759
refl 11633
law 11761
subst 11760 11621 11641 11663 11762
subst 11640 11753 11702 11758 11763
subst 11640 11702 11643 11752 11764
subst 11640 11643 11644 11701 11765
subst 11639 113 17 11356 11766
subst 11637 531 127 11346 11767
mp 11634 11635 11768
intro 11769
mp 11632 974 11770
intro 11771
gen 11772
mp 116 974 11773
intro 11774
dne 11775
mp 11626 974 11776
intro 11777
gen 11778
mp 131 974 11779
intro 11780
dne 11781
intro 11782
intro 11783
gen 11784
gen 11785
gen 11786
gen 11787
mp 145 11620 11788
intro 11789
= 6171 17
spec 10511 8 974
+ 420 18
= 11793 1
= 11793 13
= 1 3081
subst 11796 3227 112 974 3234
refl 112
law 11798
subst 7587 112 3227 11797 11799
+ 1 11287
+ 3081 5
= 1 11802
= 11802 1
+ 3420 5
= 11805 1
+ 5 4504
spec 32 127 6020
+ 17 531
= 11809 25
spec 5927 1 5928
refl 6172
law 11812
subst 11810 128 4504 11811 11813
+ 3420 1
+ 17 3143
= 11815 11816
spec 5651 127 5652
spec 11817 1 11818
subst 11806 6172 11807 11814 11819
subst 11806 11807 11801 11808 11820
= 11802 13
spec 5927 5 5928
refl 6479
law 11824
subst 11822 3227 11287 11823 11825
subst 11804 11296 11801 11821 11826
subst 11803 6479 11801 11827 11825
+ 127 13
+ 420 5703
= 11830 1
+ 5 3081
= 11832 8
refl 11694
law 11834
subst 11833 3227 11287 11823 11835
all 11669
spec 34 127 974
spec 11837 1 11838
spec 6162 5 11839
subst 11831 11694 11801 11836 11840
= 11793 3143
refl 6171
law 11843
subst 11842 8 13 5962 11844
subst 11794 11829 11801 11841 11845
subst 11794 11801 6479 11828 11846
subst 11795 3227 112 11800 11847
subst 11794 113 17 11356 11848
mp 11791 11792 11849
intro 11850
mp 10513 974 11851
intro 11852
gen 11853
mp 116 974 11854
intro 11855
dne 11856
mp 5207 974 11857
intro 11858
gen 11859
mp 116 974 11860
intro 11861
dne 11862
intro 11863
intro 11864
gen 11865
gen 11866
gen 11867
mp 126 11790 11868
intro 11869
= 8370 1
spec 106 0 974
= 8372 1
subst 11873 5 1 974 8376
mp 11871 11872 11874
intro 11875
intro 11876
gen 11877
gen 11878
mp 111 11870 11879
intro 11880
= 8397 193
spec 100 51 974
= 1 6
subst 11884 193 287 8416 11083
subst 8401 287 193 11885 8399
mp 11882 11883 11886
intro 11887
gen 11888
mp 103 11881 11889
intro 11890
spec 95 1 974
spec 3 1 974
mp 3 11892 11893
intro 11894
gen 11895
mp 98 11891 11896
intro 11897
= 8402 1
spec 90 0 974
mp 11899 11900 8406
intro 11901
gen 11902
mp 93 11898 11903
intro 11904
* 69 193
* 5 193
* 17 11907
= 11906 11908
imp 84 11909
all 11910
* 59 0
* 1 0
* 5 11913
= 11912 11914
ind 84
* 69 0
= 11917 1
* 5 0
* 17 0
= 11920 70
= 1 11919
mul0 1
law 11923
refl 11913
law 11925
subst 11922 11913 0 11924 11926
refl 11919
law 11928
subst 11921 0 11913 11927 11929
= 1 11920
mul0 5
law 11932
subst 11931 11919 0 11933 11929
subst 976 11919 11914 11930 11934
mul0 59
law 11936
subst 11918 0 11914 11935 11937
mp 11915 11916 11938
* 404 6
= 11940 1
+ 82 69
* 404 5
+ 11943 404
= 11944 1
+ 83 69
+ 9083 404
= 11947 1
+ 59 5
* 17 11949
+ 69 17
* 112 11951
= 11952 309
* 17 6
= 1 11954
mulS 5 1
law 11956
refl 11907
law 11958
subst 11955 11907 11949 11957 11959
refl 11950
law 11961
subst 11953 11949 11907 11960 11962
= 1 11952
+ 69 1
* 112 11965
+ 9083 309
= 11966 11967
spec 6615 59 6616
spec 11968 5 11969
subst 11964 11950 11946 11970 11962
subst 11948 11950 11908 11963 11971
= 11944 8150
refl 11942
law 11974
subst 11973 82 83 974 11975
subst 11945 11946 11908 11972 11976
mulS 69 1
law 11978
subst 11941 11942 11908 11977 11979
intro 11980
gen 11981
mp 11911 11939 11982
gen 11983
gen 11984
mp 87 11905 11985
intro 11986
+ 112 17
* 11988 5
= 11989 1
* 1 18
* 5 11988
= 11992 1
+ 7753 64
+ 6387 6411
= 11995 1
+ 70 64
+ 148 6411
+ 148 1
= 11998 11999
spec 66 1 974
spec 65 5 12001
refl 11997
law 12003
subst 12000 64 59 12002 12004
+ 1 6411
= 11995 12006
spec 65 17 12001
refl 11994
law 12009
subst 12007 7753 70 12008 12010
subst 11996 11997 77 12005 12011
* 5 113
+ 6387 59
= 12013 12014
spec 73 17 5799
spec 12015 5 12016
subst 11993 11994 77 12012 12017
* 11988 1
* 1 11988
= 12019 12020
spec 66 18 974
spec 12021 1 12022
subst 11990 11991 77 12018 12023
gen 12024
gen 12025
gen 12026
mp 81 11987 12027
intro 12028
* 17 11107
* 17 193
+ 69 12031
= 12030 12032
imp 72 12033
all 12034
* 5 8402
+ 59 11919
= 12036 12037
ind 72
* 17 8370
= 12040 1
= 69 1
+ 59 0
+ 69 0
= 12044 11965
refl 12043
law 12046
subst 12045 0 11919 11934 12047
= 1 12044
add0 59
law 12050
subst 12049 12043 59 12051 12047
subst 12042 12043 12037 12048 12052
= 12040 70
refl 12036
law 12055
subst 12054 8402 1 8406 12056
subst 12041 59 12037 12053 12057
mp 12038 12039 12058
* 112 11121
= 12060 1
* 17 9
s 18
* 112 12063
= 12064 1
+ 68 17
* 112 18
+ 12067 112
= 12068 1
+ 71 17
+ 404 148
+ 12071 112
= 12072 1
+ 70 17
+ 69 12074
+ 148 112
+ 404 12076
+ 404 1
= 12077 12078
* 112 6
= 1 12080
mulS 17 1
law 12082
refl 12031
law 12084
subst 12081 12031 12074 12083 12085
refl 12075
law 12087
subst 12079 12074 12031 12086 12088
+ 12071 1
+ 404 11999
= 12090 12091
+ 6382 5
+ 12093 1
+ 6382 8
= 12094 12095
all 12096
spec 23 69 974
spec 12097 70 12098
spec 12092 17 12099
subst 12073 12075 12032 12089 12100
= 12068 3423
refl 12066
law 12103
subst 12102 68 71 974 12104
subst 12069 12070 12032 12101 12105
mulS 17 8
law 12107
subst 12065 12066 12032 12106 12108
= 12060 309
addS 5 1
law 12111
refl 12030
law 12113
subst 12110 11107 9 12112 12114
subst 12061 12062 12032 12109 12115
intro 12116
gen 12117
mp 12035 12059 12118
gen 12119
gen 12120
mp 75 12029 12121
intro 12122
= 11907 9942
imp 65 12124
all 12125
= 11913 48
ind 65
= 11919 1
* 0 5
= 1 12130
spec 49 1 974
refl 48
law 12133
subst 12131 48 0 12132 12134
subst 12129 0 48 12135 11924
mp 12127 12128 12136
= 11954 1
= 11951 1
+ 64 5
= 1 2538
spec 62 1 974
spec 61 5 12142
refl 9942
law 12144
subst 12141 9942 12140 12143 12145
= 11951 42
refl 11949
law 12148
subst 12147 59 64 974 12149
subst 12139 12140 9942 12146 12150
subst 12138 11949 9942 12151 11957
intro 12152
gen 12153
mp 12126 12137 12154
gen 12155
mp 67 12123 12156
intro 12157
* 6 193
+ 11907 193
= 12159 12160
imp 61 12161
all 12162
+ 11913 0
= 10066 12164
ind 61
= 10070 1
+ 11919 0
= 1 12168
add0 11913
law 12170
refl 12164
law 12172
subst 12169 12164 11913 12171 12173
subst 976 11913 12164 12174 11927
subst 12167 0 12164 12175 10074
mp 12165 12166 12176
* 168 6
= 12178 1
+ 252 168
= 12180 1
+ 60 6
+ 69 5
+ 12183 168
= 12184 1
+ 60 5
s 12186
+ 12183 17
s 12188
= 12189 1
+ 11949 1
s 12191
+ 11951 5
s 12193
= 12194 1
+ 11949 193
+ 11951 6
= 12197 11109
refl 12196
law 12199
subst 12198 11949 11907 11960 12200
= 1 12197
addS 11949 1
law 12203
subst 12202 12196 12192 12204 12200
subst 12195 12196 12160 12201 12205
= 12189 193
+ 12183 1
+ 11965 5
= 12208 12209
+ 501 1
+ 12078 5
= 12211 12212
all 12213
spec 29 59 974
spec 12214 1 12215
spec 12210 5 12216
refl 12187
law 12218
subst 12207 12186 12191 12217 12219
subst 12190 12192 12160 12206 12220
addS 60 5
law 12222
subst 12185 12187 12160 12221 12223
= 12180 11113
subst 12225 58 60 974 10194
subst 12181 12182 12160 12224 12226
mulS 6 1
law 12228
subst 12179 10192 12160 12227 12229
intro 12230
gen 12231
mp 12163 12177 12232
gen 12233
mp 63 12158 12234
intro 12235
* 51 193
= 12237 193
imp 56 12238
all 12239
* 51 0
= 12241 0
ind 56
mul0 51
law 12244
mp 12242 12243 12245
* 51 6
= 12247 1
+ 55 51
+ 218 51
= 12250 1
+ 55 0
s 12252
+ 218 0
s 12254
= 12255 1
s 55
= 219 193
refl 12257
law 12259
subst 12258 55 1 974 12260
= 12255 193
add0 55
law 12263
refl 12253
law 12265
subst 12262 12252 55 12264 12266
subst 12256 12257 193 12261 12267
addS 55 0
law 12269
subst 12251 12253 193 12268 12270
mulS 51 1
law 12272
subst 12248 12249 193 12271 12273
intro 12274
gen 12275
mp 12240 12246 12276
mp 57 12236 12277
intro 12278
= 5745 1
+ 11913 1
+ 11919 5
= 12282 1
= 12282 13
refl 12281
law 12285
subst 12284 11913 0 11924 12286
subst 12283 2 1 11893 12287
mulS 1 0
law 12289
subst 12280 12281 1 12288 12290
gen 12291
mp 54 12279 12292
intro 12293
* 0 193
= 12295 0
imp 49 12296
all 12297
* 0 0
= 12299 0
ind 49
mul0 0
law 12302
mp 12300 12301 12303
* 0 6
= 12305 1
+ 48 0
+ 12130 0
= 12308 1
add0 48
law 12310
subst 12309 48 0 974 12311
mulS 0 1
law 12313
subst 12306 12307 0 12312 12314
intro 12315
gen 12316
mp 12298 12304 12317
mp 50 12294 12318
intro 12319
= 113 25
imp 12321 4501
= 128 8
= 127 5
imp 12323 12324
all 12325
spec 40 17 974
spec 12326 5 12327
spec 12322 1 12328
= 135 1
= 11169 1
spec 14 5 8398
subst 12331 13 8 12332 974
subst 12330 42 8 12333 11205
mp 36 12329 12334
intro 12335
gen 12336
gen 12337
gen 12338
mp 47 12320 12339
intro 12340
+ 17 193
= 12342 11107
imp 12343 37
imp 38 12344
all 12345
= 8370 8402
imp 12347 104
ind 38
subst 11873 8402 1 8406 974
subst 2519 8370 1 12350 11126
intro 12351
mp 12348 12349 12352
= 11164 9
inj 25 8
law 12355
+ 112 6
= 12357 1
subst 12358 11107 9 12112 974
= 1 12357
addS 17 1
law 12361
refl 12342
law 12363
subst 12360 12342 11164 12362 12364
subst 11167 12342 9 12359 12365
mp 12354 12356 12366
mp 36 974 12367
intro 12368
intro 12369
gen 12370
mp 12346 12353 12371
gen 12372
gen 12373
mp 41 12341 12374
intro 12375
+ 112 18
= 12377 1
+ 11988 5
= 12379 1
+ 5703 1
+ 17 112
+ 12382 1
= 12383 6457
spec 5651 17 5652
spec 12384 1 12385
= 12379 13
spec 3424 5 3425
refl 19
law 12389
subst 12387 18 5703 12388 12390
subst 12380 12381 31 12386 12391
= 1 12379
+ 11988 1
= 12394 6456
spec 6481 5 6482
spec 12395 1 12396
subst 12393 19 20 12397 12390
subst 12378 19 31 12392 12398
gen 12399
gen 12400
gen 12401
mp 35 12376 12402
intro 12403
+ 17 13
+ 135 17
= 1 12406
spec 6481 1 6482
spec 5650 5 12408
refl 26
law 12410
subst 12407 26 12405 12409 12411
= 12377 113
refl 20
law 12414
subst 12413 8 13 5962 12415
subst 12378 12405 26 12412 12416
subst 12380 20 26 12417 12397
gen 12418
gen 12419
gen 12420
mp 30 12404 12421
intro 12422
+ 18 193
+ 17 11107
= 12424 12425
imp 21 12426
all 12427
+ 8 0
+ 5 8402
= 12429 12430
ind 21
+ 18 0
= 12433 1
= 18 25
= 1 8370
refl 8402
law 12437
subst 12436 8402 1 8406 12438
refl 8
law 12440
subst 12435 1 8402 12439 12441
add0 8
law 12443
subst 12434 8 12430 12442 12444
mp 12431 12432 12445
+ 11988 6
= 12447 1
s 19
s 12379
= 12450 1
s 20
s 12377
= 12453 1
+ 17 9
+ 112 12063
= 12456 113
= 1 11121
subst 12458 11107 9 12112 11137
refl 12455
law 12460
subst 12457 9 11107 12459 12461
= 1 12456
addS 17 8
law 12464
subst 12463 12455 12452 12465 12461
subst 12454 12455 12425 12462 12466
= 12450 193
refl 12449
law 12469
subst 12468 19 20 974 12470
subst 12451 12452 12425 12467 12471
addS 18 1
law 12473
subst 12448 12449 12425 12472 12474
intro 12475
gen 12476
mp 12428 12446 12477
gen 12478
gen 12479
mp 24 12423 12480
intro 12481
= 11107 8340
imp 14 12483
all 12484
= 8402 2
ind 14
+ 0 5
= 1 12488
refl 2
law 12490
subst 12489 2 1 11893 12491
subst 11871 1 2 12492 8406
mp 12486 12487 12493
= 12063 1
s 13
= 1 8343
spec 11 1 974
spec 10 5 12498
subst 12497 8340 12496 12499 8418
= 12063 193
refl 9
law 12502
subst 12501 8 13 974 12503
subst 12495 12496 8340 12500 12504
subst 11122 9 8340 12505 12112
intro 12506
gen 12507
mp 12485 12494 12508
gen 12509
mp 16 12482 12510
intro 12511
+ 6 193
s 11107
= 12513 12514
imp 10 12515
all 12516
+ 193 0
= 12518 8403
ind 10
+ 6 0
= 12521 1
subst 11058 1 8402 12439 11083
add0 193
law 12524
subst 12522 193 8403 12523 12525
mp 12519 12520 12526
+ 168 6
= 12528 1
s 7
s 8346
= 12531 1
s 9
s 12063
= 12534 193
refl 12533
law 12536
subst 12535 9 11107 12459 12537
= 12531 193
refl 12530
law 12540
subst 12539 7 9 974 12541
subst 12532 12533 12514 12538 12542
addS 6 1
law 12544
subst 12529 12530 12514 12543 12545
intro 12546
gen 12547
mp 12517 12527 12548
gen 12549
mp 12 12512 12550
intro 12551
+ 0 193
= 12553 193
imp 3 12554
all 12555
+ 0 0
= 12557 0
ind 3
add0 0
law 12560
mp 12558 12559 12561
+ 0 6
= 12563 1
s 2
s 12488
= 12566 193
refl 12565
law 12568
subst 12567 2 1 974 12569
addS 0 1
law 12571
subst 12564 12565 193 12570 12572
intro 12573
gen 12574
mp 12556 12562 12575
mp 4 12552 12576"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = 0))) → False)) :=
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
