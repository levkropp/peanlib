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
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 23 5
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
s 31
+ 71 3
* 2 5
s 73
= 72 74
imp 75 9
all 76
imp 77 9
* 3 74
+ 79 31
= 13 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 87 9
imp 70 88
imp 89 9
imp 90 9
imp 22 91
imp 92 9
imp 93 9
all 94
imp 95 9
imp 96 9
all 97
imp 98 9
= 3 1
imp 99 100
all 101"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
* 168 5
s 362
+ 363 1
s 168
* 365 112
s 366
= 364 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 362
= 127 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 292 380
imp 361 381
all 382
all 383
+ 246 1
= 385 344
imp 386 89
all 387
imp 388 89
+ 349 112
= 17 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 389 395
imp 396 89
imp 397 89
imp 384 398
imp 399 89
imp 400 89
imp 357 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
= 1 51
imp 409 410
all 411
+ 51 1
= 413 6
imp 414 89
all 415
imp 416 89
all 417
= 264 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 263 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 301 292
all 431
all 432
all 433
all 434
imp 292 89
all 436
imp 437 89
all 438
all 439
all 440
v n6
s 442
= 169 443
imp 444 89
all 445
imp 446 89
imp 447 381
all 448
all 449
s 223
* 451 5
s 452
= 385 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 112
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 466 89
imp 450 467
imp 468 89
imp 469 89
imp 357 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
v n7
= 169 479
imp 480 89
all 481
imp 482 89
imp 483 381
all 484
all 485
* 226 5
s 487
= 385 488
imp 489 89
all 490
imp 491 89
* 1 488
+ 493 112
= 17 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 501 89
imp 486 502
imp 503 89
imp 504 89
imp 357 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
* 168 1
= 5 514
imp 515 89
imp 513 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 478 521
all 522
all 523
= 224 488
imp 525 89
all 526
imp 527 89
+ 493 127
= 17 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 536 89
imp 486 537
imp 538 89
imp 539 89
imp 357 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 513 104
imp 548 549
all 550
all 551
all 552
= 413 17
imp 554 89
all 555
imp 556 89
= 413 5
imp 558 89
all 559
imp 560 89
= 413 69
imp 562 89
all 563
imp 564 89
imp 561 565
imp 557 566
all 567
all 568
* 112 1
= 570 17
imp 571 89
all 572
imp 573 89
= 570 69
imp 575 89
all 576
imp 577 89
imp 574 578
all 579
all 580
all 581
imp 173 108
all 583
all 584
= 25 69
imp 586 89
all 587
imp 588 89
imp 561 589
all 590
all 591
= 8 112
imp 593 89
all 594
imp 595 89
= 59 17
imp 597 89
all 598
imp 599 89
imp 596 600
imp 561 601
all 602
imp 121 89
imp 603 604
imp 605 89
imp 606 89
imp 561 607
imp 608 89
imp 609 89
all 610
imp 611 89
all 612
all 613
imp 561 197
all 615
* 5 5
* 5 617
s 618
= 58 619
imp 620 89
all 621
imp 622 89
imp 561 623
all 624
* 112 17
* 626 59
* 148 70
= 627 628
all 629
all 630
all 631
all 632
= 413 127
imp 634 89
all 635
imp 636 89
= 8 127
imp 638 89
all 639
imp 640 89
= 59 225
imp 642 89
all 643
imp 644 89
imp 641 645
imp 561 646
all 647
= 25 112
imp 649 89
all 650
imp 651 89
* 168 225
s 653
* 654 5
* 246 225
s 656
* 657 1
s 658
= 655 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 219 666
imp 652 667
imp 648 668
imp 637 669
all 670
all 671
all 672
all 673
s 70
* 5 675
+ 676 1
* 17 677
s 678
s 69
* 680 675
= 679 681
all 682
all 683
all 684
= 59 112
imp 686 89
all 687
imp 688 89
imp 204 689
imp 561 690
all 691
= 7 112
imp 693 89
all 694
imp 695 89
* 6 127
s 697
* 698 1
* 308 17
s 700
= 699 701
imp 702 89
all 703
imp 704 89
imp 696 705
all 706
imp 707 89
all 708
imp 709 89
imp 692 710
imp 557 711
all 712
all 713
s 251
+ 626 5
* 715 716
+ 17 717
* 1 716
+ 719 17
* 720 246
+ 721 5
= 718 722
all 723
all 724
all 725
all 726
* 308 1
= 728 5
imp 729 89
all 730
imp 731 89
+ 225 5
= 733 314
imp 734 89
all 735
imp 736 89
imp 737 89
imp 312 738
imp 739 89
imp 732 740
imp 321 741
all 742
all 743
all 744
all 745
all 746
= 413 112
imp 748 89
all 749
imp 750 89
= 59 127
imp 752 89
all 753
imp 754 89
imp 596 755
imp 561 756
all 757
= 5 314
imp 759 89
all 760
imp 761 89
imp 762 89
imp 312 763
imp 764 89
= 169 225
imp 766 89
all 767
imp 768 89
* 168 442
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 479 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
= 112 777
imp 785 89
all 786
imp 787 89
imp 788 89
imp 775 789
imp 790 89
imp 784 791
imp 769 792
all 793
all 794
imp 795 89
imp 765 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 596 801
imp 758 802
imp 751 803
all 804
all 805
all 806
all 807
imp 292 641
all 809
all 810
all 811
all 812
= 128 5
imp 814 89
all 815
imp 816 89
* 168 127
s 818
= 7 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 5
= 112 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 784 832
imp 769 833
all 834
all 835
imp 836 89
all 837
imp 838 89
imp 817 839
imp 603 840
imp 561 841
all 842
all 843
all 844
all 845
s 231
= 385 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 112
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 169 442
imp 861 89
all 862
imp 863 89
* 168 479
s 865
= 7 866
imp 867 89
all 868
imp 869 89
v n8
* 1 866
+ 872 5
= 871 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 870 878
imp 879 89
imp 880 292
imp 864 881
all 882
all 883
imp 884 89
imp 860 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
all 893
all 894
all 895
all 896
* 168 871
s 898
= 7 899
imp 900 89
all 901
imp 902 89
v n9
* 1 899
+ 905 5
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 903 911
imp 912 89
imp 913 784
imp 769 914
all 915
all 916
= 169 112
imp 918 89
all 919
imp 920 89
= 225 825
imp 922 89
all 923
imp 924 89
imp 925 89
imp 823 926
imp 927 89
imp 928 784
imp 921 929
imp 917 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
imp 864 381
all 939
all 940
imp 860 89
imp 941 942
imp 943 89
imp 944 89
imp 357 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
* 223 112
s 954
+ 955 1
= 956 453
imp 957 89
all 958
imp 959 89
+ 458 954
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 960 966
imp 967 89
imp 968 89
imp 450 969
imp 970 89
imp 971 89
imp 357 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 953 980
all 981
all 982
imp 357 89
imp 384 984
imp 985 89
imp 986 89
imp 357 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
= 169 51
imp 996 89
all 997
imp 998 89
imp 999 381
all 1000
all 1001
* 341 5
s 1003
= 342 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 51
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 357 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
= 385 1004
imp 1030 89
all 1031
imp 1032 89
+ 1009 112
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 1041 89
imp 1002 1042
imp 1043 89
imp 1044 89
imp 357 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
= 224 1004
imp 1054 89
all 1055
imp 1056 89
+ 1009 127
= 17 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 1065 89
imp 1002 1066
imp 1067 89
imp 1068 89
imp 357 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1053 104
imp 1077 1078
all 1079
hyp
spec 552 51 1081
spec 1080 1 1082
spec 1079 51 1083
mp 1053 1084 1081
mp 1029 1085 1081
intro 1086
gen 1087
intro 1088
* 51 51
spec 56 51 1081
* 51 112
s 1092
+ 1093 1
= 1094 1004
imp 1095 89
all 1096
imp 1097 89
+ 1009 1092
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 1106 89
imp 1002 1107
imp 1108 89
imp 1109 89
imp 357 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 409 1118
spec 982 0 1081
spec 1119 51 1120
mp 995 1121 1081
subst 1053 1090 51 1091 1122
mp 1029 1089 1123
intro 1124
= 51 350
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 348 1130
imp 1131 89
= 51 285
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 283 1137
imp 1138 89
= 51 373
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 371 1144
imp 1145 89
imp 1139 1146
imp 361 1147
all 1148
all 1149
imp 1132 89
imp 1150 1151
imp 1152 89
imp 1153 89
imp 1132 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
spec 993 51 1081
s 1090
= 342 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 51
= 51 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
* 168 51
s 1175
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 5
= 51 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
* 365 51
s 1190
= 364 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 362
= 51 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1189 1204
imp 361 1205
all 1206
all 1207
imp 1174 89
imp 1208 1209
imp 1210 89
imp 1211 89
imp 1174 1212
imp 1213 89
spec 1157 51 1081
+ 341 0
= 1216 1161
spec 1163 0 1081
= 1216 1
+ 51 51
= 1 1161
= 1161 1
= 1 1220
= 1220 1
+ 51 0
s 1225
= 1226 193
add0 51
law 1228
refl 1226
law 1230
subst 1227 1225 51 1229 1231
addS 51 0
law 1233
subst 1224 1226 341 1232 1234
refl 1220
law 1236
subst 1223 1220 341 1235 1237
= 1161 193
refl 1161
law 1240
subst 1239 1090 51 1091 1241
subst 1222 341 1220 1238 1242
subst 1221 1161 1220 1243 1241
+ 1220 0
add0 1220
law 1246
+ 1 0
= 1216 1248
refl 1216
law 1250
subst 1249 341 1220 1238 1251
subst 1219 1245 1220 1247 1252
subst 1219 1220 1161 1244 1253
mp 1217 1218 1254
intro 1255
mp 1165 1081 1256
* 0 1161
+ 1258 51
= 51 1259
spec 1169 0 1081
= 1 1259
= 1259 1
+ 0 51
spec 3 51 1081
+ 1 51
= 1259 1266
= 1258 1
* 0 1220
spec 49 1220 1081
= 1258 48
refl 1258
law 1272
subst 1271 1161 1220 1243 1273
subst 1268 1269 0 1270 1274
refl 1259
law 1276
subst 1267 1258 0 1275 1277
subst 1263 1264 51 1265 1278
subst 1262 1259 51 1279 1277
mp 1260 1261 1280
intro 1281
mp 1171 1257 1282
intro 1283
mp 1174 1081 1284
= 169 17
imp 1286 89
all 1287
imp 1288 89
spec 181 5 1081
= 2 17
imp 1291 89
all 1292
imp 1293 89
= 385 0
imp 1295 89
all 1296
imp 1297 89
= 385 5
imp 1299 89
all 1300
imp 1301 89
imp 97 1302
imp 1298 1303
= 224 17
imp 1305 89
all 1306
imp 1307 89
= 224 5
imp 1309 89
all 1310
imp 1311 89
imp 108 1312
imp 1308 1313
all 1314
spec 125 6 1081
spec 1315 0 1316
spec 1304 5 1317
mp 361 1318 1081
spec 97 5 1081
mp 1294 1319 1320
mp 1289 1290 1321
intro 1322
dne 1323
intro 1324
intro 1325
gen 1326
gen 1327
mp 1208 1081 1328
mp 1174 1329 1284
intro 1330
mp 1211 1285 1331
intro 1332
mp 1214 1215 1333
intro 1334
mp 1159 1160 1335
intro 1336
mp 995 1125 1337
intro 1338
s 479
= 169 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 381
all 1345
all 1346
* 226 127
s 1348
+ 1349 1
s 226
* 1351 5
s 1352
= 1350 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 1348
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1347 1367
imp 1368 89
imp 1369 89
imp 357 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
s 871
= 169 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 381
all 1384
all 1385
* 443 225
s 1387
+ 1388 1
s 443
* 1390 5
s 1391
= 1389 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 1387
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1386 1406
imp 1407 89
imp 1408 89
imp 357 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 7 654
imp 1418 89
all 1419
imp 1420 89
* 1 654
+ 1422 5
= 442 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
imp 1430 292
imp 1383 1431
all 1432
all 1433
imp 1434 89
imp 1405 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
s 1340
* 1443 5
s 1444
= 385 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 112
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
s 904
= 169 1459
imp 1460 89
all 1461
imp 1462 89
imp 784 292
imp 1463 1464
all 1465
all 1466
imp 1467 89
imp 1458 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
* 246 17
= 904 873
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 870 1482
imp 1483 89
imp 1484 292
imp 864 1485
all 1486
all 1487
imp 1488 89
imp 860 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
all 1497
all 1498
spec 896 5 1081
spec 1499 1 1500
spec 894 246 1501
spec 1476 1477 1502
imp 1463 381
all 1504
all 1505
* 1340 442
s 1507
+ 1508 1
= 1509 1445
imp 1510 89
all 1511
imp 1512 89
+ 1450 1507
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1506 1522
imp 1523 89
imp 1524 89
imp 357 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
v n10
s 1534
= 169 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 381
all 1540
all 1541
* 1379 479
s 1543
+ 1544 1
s 1379
* 1546 5
s 1547
= 1545 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 1543
= 17 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 89
imp 1542 1562
imp 1563 89
imp 1564 89
imp 357 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 112 350
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 348 1578
imp 1579 89
= 225 285
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 283 1585
imp 1586 89
= 225 373
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 371 1592
imp 1593 89
imp 1587 1594
imp 1463 1595
all 1596
all 1597
= 112 1514
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1513 1603
imp 1604 89
imp 1605 89
imp 1598 1606
imp 1607 89
imp 1608 89
imp 1580 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
spec 1571 5 1081
spec 1612 1 1081
= 342 1093
imp 1617 89
all 1618
imp 1619 89
* 1 1093
+ 1621 51
= 127 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
= 413 443
imp 1630 89
all 1631
imp 1632 89
= 413 1340
imp 1634 89
all 1635
imp 1636 89
* 51 127
s 1638
= 7 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 5
= 225 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
* 51 17
s 1653
= 7 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 5
= 112 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
imp 1652 1667
imp 1637 1668
spec 1433 0 1081
spec 1669 51 1670
spec 417 225 1081
mp 1633 1671 1672
mp 1629 1673 1081
mp 357 1081 1674
= 5 479
imp 1676 89
= 169 871
imp 1678 89
all 1679
imp 1680 89
* 365 225
s 1682
= 364 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 362
= 442 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
+ 365 1
= 1697 1379
imp 1698 89
all 1699
imp 1700 89
s 246
+ 1702 1
= 1703 1459
imp 1704 89
all 1705
imp 1706 89
* 1702 442
s 1708
= 7 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 5
= 479 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
* 1702 127
s 1723
= 7 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 5
= 225 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1722 1737
imp 1707 1738
imp 880 1430
imp 1539 1740
all 1741
spec 1742 6 1081
spec 1739 58 1743
= 1703 6
imp 1745 89
all 1746
imp 1747 89
imp 1302 1748
spec 175 6 1081
spec 1749 479 1750
mp 1681 1751 1081
mp 1701 1744 1752
= 385 904
imp 1754 89
all 1755
imp 1756 89
* 246 442
s 1758
= 7 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 5
= 479 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
* 246 5
s 1773
+ 1774 1
= 1775 1709
imp 1776 89
all 1777
imp 1778 89
+ 1714 1773
= 479 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1772 1787
imp 1757 1788
= 169 1534
imp 1790 89
all 1791
imp 1792 89
* 365 479
s 1794
= 364 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 362
= 871 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 880 1808
imp 1793 1809
all 1810
spec 1811 5 1081
spec 1789 1 1812
mp 1681 1813 1081
all 1742
v n11
s 1816
= 169 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 914
all 1822
all 1823
= 385 1459
imp 1825 89
all 1826
imp 1827 89
imp 333 1772
imp 1828 1829
imp 1824 1830
v n12
s 1832
= 169 1833
imp 1834 89
all 1835
imp 1836 89
* 168 904
s 1838
= 7 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 5
= 1534 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1852 880
imp 1837 1853
all 1854
all 1855
imp 1430 880
imp 1539 1857
imp 1856 1858
all 1859
* 168 1534
s 1861
= 7 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 5
= 1816 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
imp 1875 913
imp 769 1876
all 1877
all 1878
imp 784 913
imp 921 1880
imp 1879 1881
all 1882
all 1883
* 168 1816
s 1885
= 7 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 5
= 1832 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
= 1534 777
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 775 1904
imp 1905 89
imp 1899 1906
imp 769 1907
all 1908
all 1909
= 871 825
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 823 1915
imp 1916 89
imp 1917 1852
imp 921 1918
imp 1910 1919
all 1920
all 1921
all 1922
* 168 1832
s 1924
= 7 1925
imp 1926 89
all 1927
imp 1928 89
v n13
* 1 1925
+ 1931 5
= 1930 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1929 1937
imp 1938 89
imp 1939 784
imp 769 1940
all 1941
all 1942
imp 928 1875
imp 921 1944
imp 1943 1945
all 1946
all 1947
all 1948
all 1949
v n14
= 1951 906
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 903 1956
imp 1957 89
imp 1958 784
imp 769 1959
all 1960
all 1961
= 1832 777
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 775 1967
imp 1968 89
imp 928 1969
imp 921 1970
imp 1962 1971
all 1972
all 1973
all 1974
all 1975
all 1976
spec 937 225 1081
spec 1977 127 1978
spec 1950 112 1979
spec 1923 17 1980
spec 1884 1340 1981
spec 1860 5 1982
spec 1831 1 1983
mp 1815 1984 1081
mp 1383 1985 1081
mp 292 1986 1081
mp 1430 1814 1987
mp 1696 1753 1988
intro 1989
= 25 871
imp 1991 89
all 1992
imp 1993 89
= 17 1
imp 1995 89
imp 1996 1302
imp 121 1997
spec 210 5 1081
spec 1998 479 1999
= 385 6
imp 2001 89
all 2002
imp 2003 89
imp 2004 121
spec 584 5 1081
spec 2005 479 2006
mp 1383 2007 1081
mp 1994 2000 2008
mp 1677 2009 1081
mp 1681 1990 2010
mp 380 1081 2011
intro 2012
* 6 17
s 2014
+ 2015 1
s 6
* 2017 127
s 2018
= 2016 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 2014
= 225 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
= 1 17
refl 5
law 2034
subst 2033 5 479 1081 2035
* 1459 5
s 2037
+ 2038 1
s 1459
* 2040 127
s 2041
= 2039 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 2037
= 225 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
* 1379 112
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 127 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
+ 1340 1
= 2071 2057
imp 2072 89
all 2073
imp 2074 89
+ 2062 479
= 127 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
+ 1379 1
* 1459 127
s 2085
= 2084 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 871
= 225 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
= 7 2086
imp 2100 89
all 2101
imp 2102 89
+ 2091 5
= 225 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
= 479 1
imp 2111 2112
imp 2099 2113
* 1535 225
s 2115
= 169 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 17
= 442 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
= 7 2116
imp 2130 89
all 2131
imp 2132 89
+ 2121 5
= 442 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2141 104
imp 2129 2142
all 2143
= 169 1759
imp 2145 89
all 2146
imp 2147 89
+ 1764 17
= 479 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 1772 104
imp 2156 2157
all 2158
all 2159
= 871 314
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 312 2165
imp 2166 89
= 871 326
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 325 2172
imp 2173 89
imp 2174 104
imp 2167 2175
all 2176
all 2177
all 2178
spec 339 112 1081
spec 2179 17 2180
spec 2160 479 2181
spec 2144 442 2182
spec 2114 1 2183
* 1379 225
s 2185
= 2071 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 479
= 442 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
= 2084 1379
imp 2200 89
all 2201
imp 2202 89
+ 1459 1
= 2204 1459
imp 2205 89
all 2206
imp 2207 89
* 1459 442
s 2209
= 7 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 5
= 479 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 2111
imp 2208 2224
spec 1742 479 1081
spec 2225 442 2226
spec 92 1340 1081
mp 2203 2227 2228
mp 2199 2229 1081
mp 2083 2184 2230
= 169 698
imp 2232 89
all 2233
imp 2234 89
* 1 698
+ 2236 17
= 225 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
subst 2244 5 479 1081 1081
mp 2070 2231 2245
subst 2055 442 1 2246 1081
subst 2032 479 5 2036 2247
mp 380 1081 2248
intro 2249
mp 1677 2013 2250
intro 2251
dne 2252
intro 2253
intro 2254
gen 2255
gen 2256
mp 1386 1081 2257
mp 1405 2258 1081
intro 2259
mp 1408 1675 2260
intro 2261
mp 1411 1616 2262
intro 2263
mp 1614 1615 2264
intro 2265
intro 2266
mp 1434 1081 1081
intro 2268
intro 2269
mp 1436 1081 2270
intro 2271
dne 2272
mp 1434 2267 2273
intro 2274
mp 1405 1081 1081
intro 2276
intro 2277
mp 1436 1081 2278
intro 2279
dne 2280
mp 1405 2275 2281
intro 2282
mp 1437 2283 1081
mp 1573 1081 2284
intro 2285
gen 2286
mp 1439 1081 2287
intro 2288
dne 2289
mp 1533 1081 2290
intro 2291
gen 2292
mp 1442 1503 2293
intro 2294
dne 2295
intro 2296
mp 860 1081 1081
intro 2298
intro 2299
mp 943 1081 2300
intro 2301
dne 2302
mp 860 2297 2303
intro 2304
mp 941 1081 1081
intro 2306
intro 2307
mp 943 1081 2308
intro 2309
dne 2310
mp 941 2305 2311
intro 2312
mp 944 1081 1081
intro 2314
intro 2315
mp 946 1081 2316
intro 2317
dne 2318
mp 944 2313 2319
intro 2320
mp 357 1081 1081
intro 2322
intro 2323
mp 946 1081 2324
intro 2325
dne 2326
mp 357 2321 2327
intro 2328
mp 947 2329 1081
mp 1417 1081 2330
intro 2331
gen 2332
mp 949 1081 2333
intro 2334
dne 2335
mp 1378 1081 2336
intro 2337
gen 2338
mp 952 1081 2339
intro 2340
dne 2341
intro 2342
gen 2343
gen 2344
mp 983 1339 2345
intro 2346
* 246 479
s 2348
= 7 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 5
= 871 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
imp 2362 89
all 2363
imp 913 89
all 2365
imp 2366 89
= 1534 285
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 283 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
all 2377
spec 440 442 1081
spec 2378 225 2379
spec 2367 5 2380
= 169 2349
imp 2382 89
all 2383
imp 2384 89
+ 2354 17
= 871 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2385 2391
imp 2392 89
* 223 871
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 904 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
= 169 657
imp 2409 89
all 2410
imp 2411 89
* 1 657
+ 2413 17
= 442 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
= 7 657
imp 2422 89
all 2423
imp 2424 89
+ 2413 5
= 442 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
* 223 442
s 2434
= 169 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 17
= 479 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
= 7 2435
imp 2449 89
all 2450
imp 2451 89
+ 2440 5
= 479 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 104
imp 2448 2461
* 226 479
s 2463
= 169 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 17
= 871 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
= 7 2464
imp 2478 89
all 2479
imp 2480 89
+ 2469 5
= 871 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 104
imp 2477 2490
all 2491
* 246 871
s 2493
= 169 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 17
= 904 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
= 7 2494
imp 2508 89
all 2509
imp 2510 89
+ 2499 5
= 904 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 104
imp 2507 2520
all 2521
all 2522
= 1534 314
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 312 2528
imp 2529 89
= 1534 326
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 325 2535
imp 2536 89
imp 2537 104
imp 2530 2538
all 2539
all 2540
all 2541
spec 339 225 1081
spec 2542 127 2543
spec 2523 17 2544
spec 2492 1 2545
spec 2462 5 2546
= 385 127
imp 2548 89
all 2549
imp 2550 89
= 224 225
imp 2552 89
all 2553
imp 2554 89
imp 2408 2460
imp 2555 2556
imp 864 1853
all 2558
spec 2559 17 1081
spec 2557 1 2560
mp 2551 2561 1081
mp 2362 2562 1081
mp 2433 2547 2563
mp 2421 2564 1081
subst 2408 1 5 2565 1081
mp 2393 1081 2566
intro 2567
gen 2568
mp 2364 2381 2569
intro 2570
dne 2571
intro 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
gen 2578
gen 2579
gen 2580
gen 2581
mp 938 2347 2582
intro 2583
imp 641 600
imp 561 2585
all 2586
+ 225 17
+ 2588 1
= 2589 5
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 561 2597
imp 2598 89
imp 2599 89
all 2600
+ 442 112
+ 2602 1
= 2603 5
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 603 2608
imp 2609 89
imp 2610 89
imp 561 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
spec 613 113 1081
spec 2616 5 2617
imp 913 292
imp 483 2619
all 2620
all 2621
imp 2622 89
imp 536 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 880 832
imp 864 2632
all 2633
all 2634
imp 2635 89
all 2636
+ 225 1
= 2638 5
imp 2639 89
all 2640
imp 2641 89
= 8 225
imp 2643 89
all 2644
imp 2645 89
imp 2646 600
imp 561 2647
all 2648
+ 442 1
= 2650 5
imp 2651 89
all 2652
imp 2653 89
imp 913 832
imp 483 2655
all 2656
all 2657
imp 2658 89
all 2659
imp 2660 89
imp 2654 2661
imp 2649 2662
imp 561 2663
+ 479 1
= 2665 5
imp 2666 89
all 2667
imp 2668 89
imp 1852 832
imp 769 2670
all 2671
all 2672
imp 2673 89
all 2674
imp 2675 89
imp 2669 2676
imp 603 2677
imp 561 2678
all 2679
+ 871 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
= 1816 777
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 775 2690
imp 2691 89
imp 2692 832
imp 769 2693
all 2694
all 2695
imp 2696 89
all 2697
imp 2698 89
imp 2685 2699
imp 603 2700
imp 561 2701
all 2702
all 2703
spec 845 127 1081
spec 2704 112 2705
spec 2680 17 2706
spec 2664 1 2707
mp 561 2708 1081
mp 2587 2709 1081
= 2638 2588
imp 2711 89
all 2712
imp 2713 89
= 2650 2602
imp 2715 89
all 2716
imp 2717 89
imp 2607 2654
imp 2718 2719
= 2665 17
imp 2721 89
all 2722
imp 2723 89
imp 108 2669
imp 2724 2725
all 2726
+ 127 5
spec 125 127 1081
spec 2727 2728 2729
spec 2720 1 2730
= 2728 2728
spec 2712 5 1081
refl 2728
law 2734
mp 2732 2733 2735
intro 2736
mp 2714 2731 2737
mp 2593 2738 1081
mp 2642 2710 2739
+ 226 1
* 443 5
s 2742
= 2741 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 225
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 1852 292
imp 1681 2757
all 2758
all 2759
imp 2760 89
imp 2756 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
* 226 112
s 2770
= 224 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 127
= 5 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
= 127 1423
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 1421 2789
imp 2790 89
= 112 1423
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 1421 2796
imp 2797 89
imp 2791 2798
imp 483 2799
all 2800
all 2801
imp 2802 89
imp 2784 2803
imp 2804 89
imp 2805 89
all 2806
imp 2646 689
imp 561 2808
all 2809
= 8 442
imp 2811 89
all 2812
imp 2813 89
imp 2814 755
imp 561 2815
all 2816
* 443 127
s 2818
= 169 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 17
= 5 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
= 225 777
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 775 2837
imp 2838 89
imp 2839 791
imp 1681 2840
all 2841
all 2842
imp 2843 89
imp 2832 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 596 2849
imp 2817 2850
imp 751 2851
imp 596 645
imp 561 2853
all 2854
= 5 2414
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2412 2860
imp 2861 89
= 442 873
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 870 2867
imp 2868 89
= 112 873
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 870 2874
imp 2875 89
imp 2869 2876
imp 769 2877
all 2878
all 2879
imp 2880 89
imp 2862 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 641 2886
imp 2855 2887
imp 637 2888
all 2889
spec 807 1 1081
spec 806 5 2891
spec 2890 112 2892
spec 2852 17 2893
mp 557 2894 1081
mp 2810 2895 1081
= 2603 17
imp 2897 89
all 2898
imp 2899 89
= 113 2602
imp 2901 89
all 2902
imp 2903 89
+ 479 127
= 128 2905
imp 2906 89
all 2907
imp 2908 89
+ 2905 1
= 2910 5
imp 2911 89
all 2912
imp 2913 89
imp 2914 817
imp 2909 2915
= 2638 17
imp 2917 89
all 2918
imp 2919 89
imp 108 2642
imp 2920 2921
all 2922
spec 125 17 1081
spec 2923 2588 2924
spec 2916 5 2925
+ 17 225
= 2927 2588
spec 2902 225 1081
+ 1 112
= 113 2930
spec 15 17 1081
spec 2931 225 2932
mp 2928 2929 2933
intro 2934
mp 2904 2926 2935
mp 2900 2936 1081
mp 117 2896 2937
+ 443 1
* 1340 5
s 2940
= 2939 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 442
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
= 169 904
imp 2955 89
all 2956
imp 2957 89
imp 1875 292
imp 2958 2959
all 2960
all 2961
imp 2962 89
imp 2954 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
spec 2969 1 1081
imp 913 2798
imp 483 2973
all 2974
all 2975
imp 2976 89
imp 2784 2977
imp 2978 89
spec 2764 17 1081
mp 2784 1081 1081
= 385 871
imp 2982 89
all 2983
imp 2984 89
= 225 1765
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 1763 2990
imp 2991 89
= 127 1765
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 1763 2997
imp 2998 89
imp 2992 2999
imp 2985 3000
= 225 873
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 870 3006
imp 3007 89
imp 2869 3008
imp 2958 3009
all 3010
spec 3011 5 1081
spec 3001 1 3012
mp 483 3013 1081
* 246 904
s 3015
= 7 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 5
= 1534 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 2992
imp 2985 3030
imp 1875 2869
imp 2958 3032
all 3033
spec 3034 5 1081
spec 3031 1 3035
mp 483 3036 1081
mp 913 3037 1081
mp 2791 3014 3038
intro 3039
intro 3040
gen 3041
gen 3042
mp 2976 2981 3043
intro 3044
mp 2979 2980 3045
intro 3046
mp 2766 2972 3047
intro 3048
intro 3049
mp 2802 1081 1081
intro 3051
intro 3052
mp 2804 1081 3053
intro 3054
dne 3055
mp 2802 3050 3056
intro 3057
intro 2981
intro 3059
mp 2804 1081 3060
intro 3061
dne 3062
mp 2784 3058 3063
intro 3064
mp 2805 3065 1081
mp 2971 1081 3066
intro 3067
gen 3068
mp 2807 2938 3069
intro 3070
dne 3071
mp 2769 1081 3072
intro 3073
gen 3074
mp 2637 2740 3075
intro 3076
dne 3077
intro 3078
mp 2593 1081 1081
intro 3080
intro 3081
mp 2595 1081 3082
intro 3083
dne 3084
mp 2593 3079 3085
intro 3086
mp 2587 1081 1081
intro 3088
intro 3089
mp 2595 1081 3090
intro 3091
dne 3092
mp 2587 3087 3093
intro 3094
mp 2596 1081 1081
intro 3096
intro 3097
mp 2598 1081 3098
intro 3099
dne 3100
mp 2596 3095 3101
intro 3102
mp 561 1081 1081
intro 3104
intro 3105
mp 2598 1081 3106
intro 3107
dne 3108
mp 561 3103 3109
intro 3110
mp 2599 3111 1081
mp 2631 1081 3112
intro 3113
gen 3114
mp 2601 2618 3115
intro 3116
dne 3117
gen 3118
gen 3119
gen 3120
gen 3121
mp 897 2584 3122
intro 3123
= 169 127
imp 3125 89
all 3126
imp 3127 89
imp 880 2798
imp 3128 3129
all 3130
all 3131
imp 3132 89
all 3133
imp 3134 89
imp 596 3135
all 3136
= 25 17
imp 3138 89
all 3139
imp 3140 89
spec 3136 5 1081
spec 92 5 1081
mp 3141 3142 3143
intro 3144
= 169 223
imp 3146 89
all 3147
imp 3148 89
imp 3149 3129
all 3150
all 3151
imp 3152 89
all 3153
imp 3154 89
imp 696 3155
imp 3136 3156
all 3157
imp 361 833
all 3159
all 3160
imp 3161 89
all 3162
imp 3163 89
imp 1294 3164
ind 3136
= 0 285
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 283 3171
imp 3172 89
imp 1430 3173
imp 361 3174
all 3175
all 3176
spec 3162 0 1081
mp 3177 3178 1328
intro 3179
intro 3180
mp 3165 3166 3181
mp 596 1081 1081
= 169 226
imp 3184 89
all 3185
imp 3186 89
imp 913 791
imp 3187 3188
all 3189
all 3190
imp 3191 89
all 3192
imp 3193 89
imp 1772 89
all 3195
imp 880 89
all 3197
imp 3198 89
= 904 285
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 283 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
all 3209
spec 440 225 1081
spec 3210 127 3211
spec 3199 5 3212
imp 1852 2876
imp 447 3214
all 3215
all 3216
imp 3217 89
all 3218
imp 3219 89
* 223 225
s 3221
= 169 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 17
= 5 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3008 2876
imp 864 3236
all 3237
all 3238
imp 3239 89
imp 3235 3240
imp 3241 89
imp 3242 89
all 3243
= 413 225
imp 3245 89
all 3246
imp 3247 89
= 59 442
imp 3249 89
all 3250
imp 3251 89
imp 2646 3252
imp 561 3253
all 3254
* 226 442
s 3256
= 169 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 17
= 5 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
= 442 906
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 903 3275
imp 3276 89
= 112 906
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 903 3282
imp 3283 89
imp 3277 3284
imp 483 3285
all 3286
all 3287
imp 3288 89
imp 3270 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 2646 3294
imp 3255 3295
imp 3248 3296
= 413 442
imp 3298 89
all 3299
imp 3300 89
= 59 479
imp 3302 89
all 3303
imp 3304 89
imp 596 3305
imp 561 3306
all 3307
= 5 2386
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 2385 3313
imp 3314 89
= 479 1845
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 1843 3320
imp 3321 89
= 112 1845
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 1843 3327
imp 3328 89
imp 3322 3329
imp 769 3330
all 3331
all 3332
imp 3333 89
imp 3315 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 2814 3339
imp 3308 3340
imp 3301 3341
all 3342
= 871 777
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 775 3348
imp 3349 89
imp 3350 791
imp 769 3351
all 3352
all 3353
imp 3354 89
imp 765 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 596 3360
imp 758 3361
imp 751 3362
all 3363
all 3364
spec 807 5 1081
spec 3365 112 3366
spec 3343 17 3367
spec 3297 1 3368
mp 637 3369 1081
= 8 479
imp 3371 89
all 3372
imp 3373 89
imp 3374 3252
imp 561 3375
spec 3376 1 1081
mp 561 3377 1081
= 128 442
imp 3379 89
all 3380
imp 3381 89
= 25 225
imp 3383 89
all 3384
imp 3385 89
imp 2642 108
imp 3386 3387
spec 125 1 1081
spec 124 112 3389
spec 3388 225 3390
mp 641 3391 1081
mp 3382 3392 1081
mp 2814 3378 3393
intro 3394
intro 3395
gen 3396
mp 648 3370 3397
= 2665 127
imp 3399 89
all 3400
imp 3401 89
imp 2685 108
imp 1994 3403
spec 124 442 3389
spec 3404 112 3405
* 223 479
s 3407
= 7 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 5
= 871 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
= 8 871
imp 3422 89
all 3423
imp 3424 89
imp 3421 3425
= 8 904
imp 3427 89
all 3428
imp 3429 89
imp 913 3430
all 3431
= 8 1534
imp 3433 89
all 3434
imp 3435 89
imp 2374 3436
all 3437
all 3438
spec 812 442 1081
spec 3439 225 3440
spec 3432 17 3441
spec 3426 1 3442
mp 1772 3443 1081
mp 3374 3406 3444
mp 3402 3445 1081
mp 641 3398 3446
imp 1875 3284
imp 1344 3448
all 3449
all 3450
imp 3451 89
all 3452
imp 3453 89
spec 3452 1 1081
= 5 225
imp 3456 89
= 385 479
imp 3458 89
all 3459
imp 3460 89
= 442 2512
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 2511 3466
imp 3467 89
= 127 2512
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 2511 3473
imp 3474 89
imp 3468 3475
imp 3461 3476
= 225 1845
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 1843 3482
imp 3483 89
imp 3322 3484
imp 1681 3485
all 3486
spec 3487 5 1081
spec 3477 1 3488
mp 864 3489 1081
* 246 1534
s 3491
= 7 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 5
= 1816 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 3468
imp 3461 3506
imp 1899 3322
imp 1681 3508
all 3509
spec 3510 5 1081
spec 3507 1 3511
mp 864 3512 1081
mp 1852 3513 1081
mp 3008 3490 3514
intro 3515
= 25 442
imp 3517 89
all 3518
imp 3519 89
spec 1998 225 1999
spec 2005 225 2006
mp 447 3522 1081
mp 3520 3521 3523
mp 3457 3524 1081
mp 864 3516 3525
mp 2876 1081 3526
intro 3527
* 6 871
s 3529
= 169 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 17
= 127 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
subst 2033 5 225 1081 2035
* 443 904
s 3545
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 1534 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
* 1340 871
s 3560
= 7 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 5
= 127 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
= 224 3546
imp 3575 89
all 3576
imp 3577 89
+ 3551 127
= 1534 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
* 1340 1534
s 3587
= 2741 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 225
= 1816 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
= 7 3588
imp 3602 89
all 3603
imp 3604 89
+ 3593 5
= 1816 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
= 127 1
imp 3613 3614
imp 3601 3615
* 1379 1816
s 3617
= 169 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 17
= 1832 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
= 7 3618
imp 3632 89
all 3633
imp 3634 89
+ 3623 5
= 1832 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3643 104
imp 3631 3644
all 3645
* 246 1832
s 3647
= 169 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 17
= 1930 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 7 3648
imp 3662 89
all 3663
imp 3664 89
+ 3653 5
= 1930 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 104
imp 3661 3674
all 3675
all 3676
= 1951 314
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 312 3682
imp 3683 89
= 1951 326
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 325 3689
imp 3690 89
imp 3691 104
imp 3684 3692
all 3693
all 3694
all 3695
spec 339 904 1081
spec 3696 871 3697
spec 3677 225 3698
spec 3646 112 3699
spec 3616 1 3700
mp 3586 3701 1081
mp 3559 3702 1081
subst 3574 112 1 3703 1081
intro 3704
* 6 1534
s 3706
= 169 3707
imp 3708 89
all 3709
imp 3710 89
* 1 3707
+ 3712 17
= 1816 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
= 1 442
refl 225
law 3722
subst 3721 225 5 3544 3723
subst 3720 5 225 3724 1081
mp 3559 3705 3725
subst 3543 225 5 3544 3726
mp 2876 1081 3727
intro 3728
mp 3457 3528 3729
intro 3730
dne 3731
intro 3732
intro 3733
gen 3734
gen 3735
mp 3217 3455 3736
intro 3737
intro 3738
mp 3239 1081 1081
intro 3740
intro 3741
mp 3241 1081 3742
intro 3743
dne 3744
mp 3239 3739 3745
intro 3746
mp 3235 1081 1081
intro 3748
intro 3749
mp 3241 1081 3750
intro 3751
dne 3752
mp 3235 3747 3753
intro 3754
mp 3242 3755 1081
mp 3454 1081 3756
intro 3757
gen 3758
mp 3244 3447 3759
intro 3760
dne 3761
mp 3220 1081 3762
intro 3763
gen 3764
mp 3196 3213 3765
intro 3766
dne 3767
mp 3194 1081 3768
intro 3769
gen 3770
mp 3134 3183 3771
intro 3772
dne 3773
intro 3774
= 25 168
imp 3776 89
all 3777
imp 3778 89
imp 186 108
imp 3779 3780
spec 124 193 3389
spec 3781 17 3782
spec 102 1 1081
mp 102 3783 3784
mp 696 3785 1081
mp 596 3775 3786
intro 3787
intro 3788
gen 3789
mp 3158 3182 3790
mp 3137 3145 3791
intro 3792
intro 3793
intro 3794
gen 3795
gen 3796
gen 3797
gen 3798
mp 846 3124 3799
intro 3800
mp 289 1081 1081
intro 3802
intro 3803
mp 291 1081 3804
intro 3805
dne 3806
+ 5 284
= 3808 127
spec 3384 284 1081
* 5 308
+ 17 3811
= 3812 1
= 1 225
refl 127
law 3815
subst 3814 127 285 1081 3816
= 25 42
spec 15 5 1081
spec 3818 284 3819
subst 3813 285 127 3817 3820
mp 3809 3810 3821
intro 3822
mp 3386 1081 3823
intro 3824
gen 3825
mp 288 3807 3826
intro 3827
dne 3828
intro 3829
gen 3830
gen 3831
gen 3832
gen 3833
mp 813 3801 3834
intro 3835
= 7 127
imp 3837 89
all 3838
imp 3839 89
* 6 225
s 3841
* 3842 1
* 3222 17
s 3844
= 3843 3845
imp 3846 89
all 3847
imp 3848 89
imp 3840 3849
all 3850
imp 3851 89
all 3852
imp 204 645
imp 561 3854
all 3855
* 6 442
s 3857
* 3858 1
* 1759 17
s 3860
= 3859 3861
imp 3862 89
all 3863
imp 3864 89
imp 696 3865
all 3866
imp 3867 89
all 3868
imp 3869 89
imp 3856 3870
imp 637 3871
spec 713 17 1081
spec 3872 5 3873
mp 751 3874 1081
mp 758 3875 1081
= 385 3222
imp 3877 89
all 3878
imp 3879 89
+ 3227 112
= 5 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 880 2876
imp 864 3889
all 3890
all 3891
imp 3892 89
imp 3888 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
* 308 5
s 3899
* 307 225
+ 3901 17
* 3900 3902
+ 225 3903
= 3904 314
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 312 3909
imp 3910 89
* 3257 112
s 3912
* 3256 479
+ 3914 127
* 3913 3915
+ 479 3916
= 3917 777
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 775 3922
imp 3923 89
imp 784 3924
imp 769 3925
all 3926
all 3927
imp 3928 89
imp 3911 3929
imp 3930 89
s 293
* 278 127
+ 3933 5
* 3932 3934
+ 127 3935
spec 3896 3936 1081
= 25 307
imp 3938 89
all 3939
imp 3940 89
imp 121 2004
spec 175 5 1081
spec 3942 278 3943
= 128 307
imp 3945 89
all 3946
imp 3947 89
= 25 127
imp 3949 89
all 3950
imp 3951 89
= 113 225
imp 3953 89
all 3954
imp 3955 89
imp 2642 121
imp 3956 3957
= 128 17
imp 3959 89
all 3960
imp 3961 89
imp 108 817
imp 3962 3963
all 3964
spec 125 5 1081
spec 3965 112 3966
spec 3958 278 3967
mp 3952 3968 1081
+ 1638 1
= 3970 307
imp 3971 89
all 3972
imp 3973 89
= 128 1638
imp 3975 89
all 3976
imp 3977 89
* 51 225
= 2638 3979
imp 3980 89
all 3981
imp 3982 89
+ 3979 1
= 3984 5
imp 3985 89
all 3986
imp 3987 89
imp 3988 2642
imp 3983 3989
= 2650 17
imp 3991 89
all 3992
imp 3993 89
imp 108 2654
imp 3994 3995
all 3996
spec 125 112 1081
spec 3997 1092 3998
spec 3990 278 3999
= 112 1092
imp 3614 2642
spec 110 112 1081
spec 4002 1092 4003
= 1 1638
spec 56 112 1081
refl 1092
law 4007
subst 4005 1092 112 4006 4008
mp 4001 4004 4009
mp 3978 4000 4010
= 128 127
imp 4012 89
all 4013
imp 4014 89
= 413 246
imp 4016 89
all 4017
imp 4018 89
= 413 223
imp 4020 89
all 4021
imp 4022 89
= 3984 231
imp 4024 89
all 4025
imp 4026 89
imp 2642 4027
imp 4023 4028
= 413 226
imp 4030 89
all 4031
imp 4032 89
+ 1653 1
= 4034 487
imp 4035 89
all 4036
imp 4037 89
imp 108 4038
imp 4033 4039
all 4040
= 4034 148
imp 4042 89
all 4043
imp 4044 89
imp 108 4045
imp 751 4046
all 4047
all 4048
spec 157 51 1081
spec 4049 168 4050
spec 4041 112 4051
spec 4029 112 4052
spec 417 17 1081
mp 4019 4053 4054
spec 92 112 1081
mp 4015 4055 4056
mp 3974 4011 4057
mp 3948 3969 4058
mp 3941 3944 4059
mp 312 1081 4060
* 1 3934
+ 4062 127
* 4063 279
+ 4064 5
= 3936 4065
spec 3906 4063 1081
s 728
* 4068 3902
+ 225 4069
* 1 3902
+ 4071 225
* 4072 308
+ 4073 17
= 4070 4074
* 3222 1
s 4076
* 3221 442
+ 4078 5
* 4077 4079
+ 442 4080
* 1 4079
+ 4082 442
* 4083 3222
+ 4084 5
= 4081 4085
all 4086
* 3257 1
s 4088
* 3256 17
+ 4090 5
* 4089 4091
+ 17 4092
* 1 4091
+ 4094 17
* 4095 3257
+ 4096 5
= 4093 4097
all 4098
all 4099
spec 726 278 1081
spec 4100 127 4101
spec 4087 5 4102
spec 4075 1 4103
mp 4066 4067 4104
intro 4105
mp 3908 4061 4106
intro 4107
mp 3911 1081 4108
* 771 1
= 4110 3916
imp 4111 89
all 4112
imp 4113 89
* 2349 1
= 4115 5
imp 4116 89
all 4117
imp 4118 89
+ 871 5
= 4120 2386
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 2385 4125
imp 4126 89
imp 4119 4127
imp 2393 4128
+ 4078 112
* 3845 4130
= 169 2395
imp 4132 89
all 4133
imp 4134 89
+ 2400 17
= 904 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
* 2395 1
= 4144 5
imp 4145 89
all 4146
imp 4147 89
+ 904 5
= 4149 4136
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4135 4154
imp 4155 89
imp 4148 4156
imp 4143 4157
all 4158
= 169 3016
imp 4160 89
all 4161
imp 4162 89
+ 3021 17
= 1534 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
* 3016 1
= 4172 5
imp 4173 89
all 4174
imp 4175 89
+ 1534 5
= 4177 4164
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4163 4182
imp 4183 89
imp 4176 4184
imp 4171 4185
all 4186
all 4187
= 1816 314
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 312 4193
imp 4194 89
+ 1816 5
= 4196 314
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 312 4201
imp 4202 89
imp 732 4203
imp 4195 4204
all 4205
all 4206
all 4207
spec 746 442 1081
spec 4208 225 4209
spec 4188 5 4210
spec 4159 1 4211
spec 4129 4131 4212
mp 784 4213 1081
= 4110 3913
imp 4215 89
all 4216
imp 4217 89
* 443 479
s 4219
* 4220 127
s 4221
= 4115 4222
imp 4223 89
all 4224
imp 4225 89
* 4222 5
= 4115 4227
imp 4228 89
all 4229
imp 4230 89
imp 4226 4231
= 4144 17
imp 4233 89
all 4234
imp 4235 89
= 4144 69
imp 4237 89
all 4238
imp 4239 89
imp 4236 4240
all 4241
spec 581 3842 1081
spec 4242 3845 4243
spec 4232 4130 4244
= 7 442
imp 4246 89
all 4247
imp 4248 89
* 6 479
s 4250
* 4251 1
= 4252 4222
imp 4253 89
all 4254
imp 4255 89
imp 4249 4256
spec 4257 5 1081
mp 769 4258 1081
mp 4218 4245 4259
mp 4114 4214 4260
intro 4261
intro 4262
gen 4263
gen 4264
mp 3928 4109 4265
intro 4266
mp 3931 3937 4267
intro 4268
mp 3898 1081 4269
intro 4270
gen 4271
mp 3853 3876 4272
intro 4273
dne 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
mp 808 3836 4282
intro 4283
mp 312 1081 1081
intro 4285
intro 4286
mp 320 1081 4287
intro 4288
dne 4289
mp 312 1081 4290
mp 318 1081 1081
intro 4292
intro 4293
mp 320 1081 4294
intro 4295
dne 4296
+ 442 17
= 4298 3881
imp 4299 89
all 4300
imp 4301 89
= 4076 17
imp 4303 89
all 4304
+ 479 112
+ 3262 127
= 4306 4307
imp 4308 89
all 4309
imp 4310 89
* 8 3222
+ 4312 112
= 4298 4313
spec 4309 8 1081
* 18 3257
+ 4316 127
= 2930 4317
* 5 3222
+ 4319 112
= 1 479
refl 442
law 4322
subst 4321 442 4320 1081 4323
* 17 3257
+ 4325 127
+ 4326 1
= 4327 4317
= 1 112
* 3257 5
= 1 4330
refl 4076
law 4332
subst 4331 4076 17 1081 4333
refl 17
law 4335
subst 4329 17 4076 4334 4336
+ 4326 4330
= 4338 1
* 127 225
* 1 4340
* 1 225
* 5 4340
* 5 225
+ 4344 112
+ 4343 4345
+ 5 4346
+ 4342 4347
+ 4341 4348
+ 1 4349
= 1 4317
= 4317 1
+ 4343 4344
+ 5 4353
+ 4342 4354
+ 4341 4355
+ 1 4356
+ 4357 112
* 225 442
* 5 4359
* 5 442
* 17 4359
* 17 442
+ 4362 4363
+ 17 4364
+ 4361 4365
+ 4360 4366
+ 5 4367
+ 4368 127
= 4369 1
+ 4356 112
+ 1 4371
+ 4367 127
+ 5 4373
= 4374 8
= 4373 1
+ 4355 112
+ 4341 4377
+ 4366 127
+ 4360 4379
+ 4360 1
= 4380 4381
= 4379 1
+ 4354 112
+ 4342 4384
+ 4365 127
+ 4361 4386
+ 4361 1
= 4387 4388
= 4386 1
+ 4353 112
+ 5 4391
+ 4364 127
+ 17 4393
= 4394 25
+ 4364 1
+ 4363 1
+ 4362 4397
= 4396 4398
* 442 479
* 112 4400
+ 4401 5
+ 4402 1
+ 4401 8
= 4403 4404
all 4405
spec 23 4343 1081
spec 4406 4344 4407
spec 4399 112 4408
refl 4392
law 4410
subst 4395 4391 4346 4409 4411
+ 4365 1
+ 17 4396
= 4413 4414
+ 112 8
= 159 4416
all 4417
spec 23 5 1081
spec 4418 4353 4419
spec 4415 112 4420
subst 4390 4392 4347 4412 4421
refl 4385
law 4423
subst 4389 4384 4347 4422 4424
+ 4366 1
+ 4361 4413
= 4426 4427
* 17 479
+ 4429 5
+ 4430 1
+ 4429 8
= 4431 4432
all 4433
spec 23 4342 1081
spec 4434 4354 4435
spec 4428 112 4436
subst 4383 4385 4348 4425 4437
refl 4378
law 4439
subst 4382 4377 4348 4438 4440
+ 4367 1
+ 4360 4426
= 4442 4443
* 17 4400
+ 4445 5
+ 4446 1
+ 4445 8
= 4447 4448
all 4449
spec 23 4341 1081
spec 4450 4355 4451
spec 4444 112 4452
subst 4376 4378 4349 4441 4453
refl 4372
law 4455
subst 4375 4371 4349 4454 4456
+ 4368 1
+ 5 4442
= 4458 4459
spec 23 1 1081
spec 22 4356 4461
spec 4460 112 4462
subst 4370 4372 4350 4457 4463
+ 1 127
= 4317 4465
= 4316 1
+ 4340 225
+ 51 4468
* 13 4469
+ 5 17
+ 4359 442
+ 51 4472
* 4471 4473
= 4474 1
+ 4341 4342
+ 1 4476
+ 4477 4354
+ 4360 4361
+ 5 4479
+ 4480 4365
= 4481 1
+ 4476 4354
+ 1 4483
+ 4479 4365
+ 5 4485
= 4486 8
+ 4479 1
+ 4360 4388
= 4488 4489
spec 4450 4342 4451
spec 4490 4354 4491
refl 4484
law 4493
subst 4487 4483 4356 4492 4494
+ 4480 1
+ 5 4488
= 4496 4497
spec 22 4476 4461
spec 4498 4354 4499
subst 4482 4484 4357 4495 4500
* 1 4469
* 5 4469
+ 4502 4503
* 5 4473
* 17 4473
+ 4505 4506
= 4507 1
+ 4477 4503
+ 4480 4506
= 4510 4496
= 4506 1
* 5 51
* 5 4468
+ 4513 4514
* 17 51
* 17 4472
+ 4516 4517
= 4518 1
+ 5 4514
+ 17 4517
= 4521 25
+ 4359 1
* 17 4523
+ 4362 70
= 4524 4525
* 112 8
+ 148 570
= 4527 4528
all 4529
spec 74 5 1081
spec 4530 4340 4531
spec 4526 225 4532
refl 4520
law 4534
subst 4522 4514 4353 4533 4535
+ 1 4517
= 4518 4537
spec 53 5 1081
refl 4515
law 4540
subst 4538 4513 5 4539 4541
subst 4519 4520 4354 4536 4542
* 17 413
+ 4516 70
= 4544 4545
spec 4530 51 4531
spec 4546 4468 4547
subst 4512 4515 4354 4543 4548
refl 4509
law 4550
subst 4511 4503 4354 4549 4551
+ 1 4506
= 4507 4553
= 4505 1
* 1 4468
+ 52 4556
* 5 4472
+ 4513 4558
= 4559 1
+ 1 4556
+ 5 4558
= 4562 8
* 5 4523
+ 4360 59
= 4564 4565
spec 74 1 1081
spec 73 4340 4567
spec 4566 225 4568
refl 4561
law 4570
subst 4563 4556 4476 4569 4571
+ 1 4558
= 4559 4573
spec 53 1 1081
refl 4557
law 4576
subst 4574 52 1 4575 4577
subst 4560 4561 4477 4572 4578
* 5 413
+ 4513 59
= 4580 4581
spec 73 51 4567
spec 4582 4468 4583
subst 4555 4557 4477 4579 4584
refl 4504
law 4586
subst 4554 4502 4477 4585 4587
subst 4508 4509 4478 4552 4588
* 4471 1
+ 59 70
= 4590 4591
spec 80 1 1081
spec 79 5 4593
spec 4592 4469 4594
subst 4475 4504 4478 4589 4595
subst 4475 4478 4357 4501 4596
* 13 3222
* 4471 3257
= 4599 4590
= 3257 1
+ 4468 51
+ 4472 51
= 4603 1
+ 51 225
+ 4340 4605
+ 4359 413
+ 51 4523
= 4607 4608
+ 4400 8
+ 4400 1
+ 5 4611
= 4610 4612
all 4613
spec 34 4340 1081
spec 4614 51 4615
spec 4609 225 4616
+ 225 51
+ 4340 4618
+ 442 51
+ 4359 4620
= 4621 4523
+ 1 442
= 2650 4623
spec 15 225 1081
spec 4624 51 4625
refl 4619
law 4627
subst 4622 4618 4605 4626 4628
+ 4472 1
+ 4359 2650
= 4630 4631
+ 4400 5
+ 4633 1
= 4634 4610
all 4635
spec 23 4340 1081
spec 4636 225 4637
spec 4632 51 4638
subst 4604 4619 4606 4629 4639
subst 4604 4606 4469 4617 4640
s 4468
= 1 4603
+ 4468 0
s 4644
+ 4472 0
s 4646
= 4647 193
add0 4468
law 4649
refl 4645
law 4651
subst 4648 4644 4468 4650 4652
addS 4468 0
law 4654
subst 4604 4645 4642 4653 4655
refl 4602
law 4657
subst 4643 4602 4642 4656 4658
= 3257 193
= 3256 1
+ 51 127
* 4662 225
* 4605 442
= 4664 1
+ 225 4340
spec 4624 4340 4625
+ 3979 4340
* 51 442
+ 4669 4359
+ 1 4359
= 4670 4671
spec 56 225 1081
refl 4668
law 4674
subst 4672 3979 225 4673 4675
* 4605 1
* 225 1
+ 55 4678
= 4677 4679
+ 51 5
* 4681 1
+ 55 59
= 4682 4683
all 4684
spec 80 51 1081
spec 4685 127 4686
spec 4680 225 4687
subst 4665 4668 4666 4676 4688
subst 4665 4666 4468 4667 4689
* 1 442
= 3256 4691
= 226 1
+ 127 51
+ 1 225
= 2638 4695
spec 15 127 1081
spec 4696 51 4697
= 1 4618
= 4618 1
+ 127 0
s 4701
+ 225 0
s 4703
= 4704 193
add0 127
law 4706
refl 4702
law 4708
subst 4705 4701 127 4707 4709
addS 127 0
law 4711
subst 4700 4702 223 4710 4712
refl 4694
law 4714
subst 4699 4694 223 4713 4715
subst 4693 4694 4662 4698 4716
refl 3221
law 4718
subst 4692 223 4662 4717 4719
subst 4661 4663 4468 4690 4720
refl 3222
law 4722
subst 4660 3221 4468 4721 4723
subst 4601 4642 4602 4659 4724
subst 4601 4602 4469 4641 4725
refl 4598
law 4727
subst 4600 3222 4469 4726 4728
= 4316 3262
spec 3818 1 3819
refl 4312
law 4732
subst 4730 8 13 4731 4733
subst 4467 4598 4470 4729 4734
subst 4467 4470 4357 4597 4735
refl 4313
law 4737
subst 4466 4312 4357 4736 4738
subst 4352 4358 4350 4464 4739
subst 4351 4313 4350 4740 4738
+ 4347 4477
+ 4363 127
+ 4362 4743
+ 17 4744
+ 4745 4480
= 4746 1
+ 4342 4346
+ 4341 4748
+ 1 4749
+ 5 4750
+ 4361 4744
+ 4360 4752
+ 5 4753
+ 17 4754
= 4755 1
+ 5 4749
+ 1 4757
+ 17 4753
+ 5 4759
= 4760 8
= 4759 1
+ 5 4748
+ 4341 4763
+ 17 4752
+ 4360 4765
= 4766 4381
+ 17 4388
+ 4361 25
= 4768 4769
+ 5 113
= 4416 4771
all 4772
spec 34 5 1081
spec 4773 4342 4774
spec 4770 4346 4775
refl 4764
law 4777
subst 4767 4763 4348 4776 4778
+ 17 4381
+ 4360 25
= 4780 4781
spec 4773 4341 4774
spec 4782 4748 4783
subst 4762 4764 4349 4779 4784
refl 4758
law 4786
subst 4761 4757 4349 4785 4787
spec 4773 1 4774
spec 32 4749 4789
subst 4756 4758 4350 4788 4790
+ 4346 4477
+ 5 4792
+ 4744 4480
+ 17 4794
= 4795 25
= 4794 1
+ 4342 4345
+ 4341 4798
+ 1 4799
+ 4343 4800
+ 4361 4743
+ 4360 4802
+ 5 4803
+ 4362 4804
= 4805 1
+ 4343 4799
+ 1 4807
+ 4362 4803
+ 5 4809
= 4810 8
= 4809 1
+ 4343 4798
+ 4341 4813
+ 4362 4802
+ 4360 4815
= 4816 4381
+ 4362 4388
+ 4362 1
+ 4361 4819
= 4818 4820
+ 4401 1
+ 5 4822
= 4404 4823
all 4824
spec 34 4343 1081
spec 4825 4342 4826
spec 4821 4345 4827
refl 4814
law 4829
subst 4817 4813 4748 4828 4830
+ 4362 4381
+ 4360 4819
= 4832 4833
spec 4825 4341 4826
spec 4834 4798 4835
subst 4812 4814 4749 4831 4836
refl 4808
law 4838
subst 4811 4807 4749 4837 4839
+ 4362 8
+ 5 4819
= 4841 4842
spec 4825 1 4826
spec 4843 4799 4844
subst 4806 4808 4750 4840 4845
+ 4345 4477
+ 4343 4847
+ 4743 4480
+ 4362 4849
= 4850 4819
= 4849 1
+ 4342 112
+ 4341 4853
+ 1 4854
+ 4344 4855
+ 4361 127
+ 4360 4857
+ 5 4858
+ 4363 4859
= 4860 1
+ 4344 4854
+ 1 4862
+ 4363 4858
+ 5 4864
= 4865 8
= 4864 1
+ 4344 4853
+ 4341 4868
+ 4363 4857
+ 4360 4870
= 4871 4381
+ 4363 4388
+ 4361 4397
= 4873 4874
* 112 479
+ 4876 8
+ 4876 1
+ 5 4878
= 4877 4879
all 4880
spec 34 4344 1081
spec 4881 4342 4882
spec 4875 112 4883
refl 4869
law 4885
subst 4872 4868 4798 4884 4886
+ 4363 4381
+ 4360 4397
= 4888 4889
spec 4881 4341 4882
spec 4890 4853 4891
subst 4867 4869 4799 4887 4892
refl 4863
law 4894
subst 4866 4862 4799 4893 4895
+ 4363 8
+ 5 4397
= 4897 4898
spec 4881 1 4882
spec 4899 4854 4900
subst 4861 4863 4800 4896 4901
+ 112 4477
+ 4344 4903
+ 127 4480
+ 4363 4905
= 4906 4397
= 4905 1
+ 112 4476
+ 1 4909
+ 127 4479
+ 5 4911
= 4912 8
= 4911 1
+ 112 4342
+ 4341 4915
+ 127 4361
+ 4360 4917
= 4918 4381
= 128 4465
spec 15 112 1081
spec 4920 4342 4921
refl 4916
law 4923
subst 4919 4915 4853 4922 4924
+ 127 4381
+ 4360 128
= 4926 4927
+ 225 8
+ 5 2638
= 4929 4930
all 4931
spec 34 112 1081
spec 4932 4341 4933
spec 4928 4342 4934
subst 4914 4916 4854 4925 4935
refl 4910
law 4937
subst 4913 4909 4854 4936 4938
+ 127 8
+ 5 128
= 4940 4941
spec 4932 1 4933
spec 4942 4476 4943
subst 4908 4910 4855 4939 4944
refl 4904
law 4946
subst 4907 4903 4855 4945 4947
+ 4743 1
+ 4363 128
= 4949 4950
+ 4876 5
+ 4952 1
= 4953 4877
all 4954
spec 23 4344 1081
spec 4955 112 4956
spec 4951 4477 4957
subst 4852 4904 4856 4948 4958
subst 4852 4856 4800 4902 4959
refl 4848
law 4961
subst 4851 4847 4800 4960 4962
+ 4744 1
+ 4362 4949
= 4964 4965
spec 4406 4345 4407
spec 4966 4477 4967
subst 4797 4848 4801 4963 4968
subst 4797 4801 4750 4846 4969
refl 4793
law 4971
subst 4796 4792 4750 4970 4972
+ 4745 1
+ 17 4964
= 4974 4975
spec 4418 4346 4419
spec 4976 4477 4977
subst 4747 4793 4751 4973 4978
subst 4747 4751 4350 4791 4979
+ 4347 4076
+ 4745 4330
= 4982 4974
= 4330 1
* 4469 1
* 4473 5
= 4986 1
* 4468 1
+ 55 4988
* 4472 5
+ 343 4990
= 4991 1
+ 1 4988
+ 5 4990
= 4994 8
= 4990 1
* 4340 1
+ 4997 4678
* 4359 5
* 442 5
+ 4999 5000
= 5001 1
+ 4341 4678
+ 4360 5000
= 5004 4381
* 442 1
= 5006 4691
spec 66 225 1081
spec 5007 1 5008
refl 5003
law 5010
subst 5005 4678 4342 5009 5011
+ 1 5000
= 5001 5013
= 4999 1
* 127 4342
* 225 4361
= 5017 1
* 1 127
* 5019 225
* 4344 1
* 5 4678
= 5021 5022
spec 86 1 1081
spec 85 127 5024
spec 5023 225 5025
* 127 1
* 5027 225
* 225 5
* 5029 442
= 5030 4691
= 4678 4342
spec 66 127 1081
spec 5032 1 5033
refl 5028
law 5035
subst 5031 5027 5019 5034 5036
= 1 5030
* 5029 1
* 225 59
= 5039 5040
* 5000 1
* 442 59
= 5042 5043
all 5044
spec 86 127 1081
spec 5045 1 5046
spec 5041 225 5047
subst 5038 5028 5016 5048 5036
subst 5018 5028 5020 5037 5049
subst 5018 5020 4341 5026 5050
* 127 4678
* 225 5000
= 5053 4678
refl 5052
law 5055
subst 5054 4678 4342 5009 5056
* 4359 1
* 225 5006
= 5058 5059
spec 5045 225 5046
spec 5060 1 5061
subst 5015 5052 5016 5057 5062
subst 5015 5016 4341 5051 5063
refl 4998
law 5065
subst 5014 4997 4341 5064 5066
subst 5002 5003 4476 5012 5067
* 4472 1
+ 5058 5006
= 5069 5070
* 4633 1
* 4400 1
+ 5073 59
= 5072 5074
all 5075
spec 80 4340 1081
spec 5076 225 5077
spec 5071 1 5078
subst 4996 4998 4476 5068 5079
refl 4993
law 5081
subst 4995 4988 4476 5080 5082
+ 1 4990
= 4991 5084
spec 56 1 1081
refl 4989
law 5087
subst 5085 55 1 5086 5088
subst 4992 4993 4477 5083 5089
* 4473 1
+ 55 5069
= 5091 5092
spec 4685 4468 4686
spec 5093 1 5094
subst 4987 4989 4477 5090 5095
= 4330 64
subst 5097 3222 4469 4726 4333
subst 4984 4985 4477 5096 5098
refl 4981
law 5100
subst 4983 4076 4477 5099 5101
+ 1 4330
= 4338 5103
= 4326 1
= 4326 4465
= 4325 1
= 4325 70
refl 4319
law 5109
subst 5108 3222 4469 4726 5110
subst 5107 4503 4354 4549 5111
refl 4320
law 5113
subst 5106 4319 4354 5112 5114
subst 5105 4384 4347 4422 5115
+ 4320 4076
refl 5117
law 5118
subst 5104 4320 4347 5116 5119
subst 4339 4981 4742 5102 5120
subst 4339 4742 4350 4980 5121
subst 4339 4350 4313 4741 5122
subst 4328 4076 17 4337 5123
subst 4318 4320 442 4324 5124
mp 4314 4315 5125
intro 5126
mp 4311 1081 5127
intro 5128
gen 5129
mp 4305 1081 5130
intro 5131
dne 5132
mp 4302 1081 5133
intro 5134
gen 5135
mp 317 4297 5136
intro 5137
dne 5138
mp 737 4291 5139
intro 5140
intro 5141
intro 5142
gen 5143
gen 5144
gen 5145
gen 5146
gen 5147
mp 747 4284 5148
intro 5149
* 127 112
+ 5151 17
* 847 5152
+ 112 5153
= 5154 1
* 5 112
* 1 5156
* 17 112
* 1 5158
* 112 112
* 17 5160
* 1 5161
+ 17 5158
+ 5 5163
+ 5162 5164
+ 5159 5165
+ 5157 5166
+ 64 5167
* 5 5152
+ 5169 112
* 5170 223
+ 5171 17
= 1 5172
= 5172 1
+ 5162 5163
+ 5159 5175
+ 5157 5176
+ 64 5177
+ 5178 5
* 5 17
* 17 127
* 5 5181
* 112 127
* 5 5183
* 127 127
* 112 5185
* 5 5186
+ 112 5183
+ 5187 5188
+ 5184 5189
+ 5182 5190
+ 5180 5191
+ 5192 17
= 5193 1
+ 5177 5
+ 64 5195
+ 5191 17
+ 5180 5197
+ 5180 1
= 5198 5199
= 5197 1
+ 5176 5
+ 5157 5202
+ 5190 17
+ 5182 5204
+ 5182 1
= 5205 5206
= 5204 1
+ 5175 5
+ 5159 5209
+ 5189 17
+ 5184 5211
+ 5184 1
= 5212 5213
= 5211 1
+ 5163 5
+ 5162 5216
+ 5188 17
+ 5187 5218
+ 5187 1
= 5219 5220
= 5218 1
+ 5 5158
+ 17 5223
+ 112 25
+ 17 113
= 5225 5226
all 4942
spec 34 17 1081
spec 5228 5 5229
spec 5227 5158 5230
+ 5158 5
+ 17 5232
+ 5183 17
+ 112 5234
= 5235 113
+ 5183 1
+ 1 5183
= 5237 5238
spec 15 5158 1081
spec 5239 5 5240
refl 5233
law 5242
subst 5236 5232 5223 5241 5243
+ 5188 1
+ 112 5237
= 5245 5246
+ 2728 1
= 5248 4940
all 5249
spec 23 17 1081
spec 5250 5158 5251
spec 5247 5 5252
subst 5222 5233 5224 5244 5253
subst 5222 5224 5164 5231 5254
refl 5217
law 5256
subst 5221 5216 5164 5255 5257
+ 5189 1
+ 5187 5245
= 5259 5260
* 225 225
* 127 5262
* 17 5263
+ 5264 5
+ 5265 1
+ 5264 8
= 5266 5267
all 5268
spec 23 5162 1081
spec 5269 5163 5270
spec 5261 5 5271
subst 5215 5217 5165 5258 5272
refl 5210
law 5274
subst 5214 5209 5165 5273 5275
+ 5190 1
+ 5184 5259
= 5277 5278
* 17 4340
+ 5280 5
+ 5281 1
+ 5280 8
= 5282 5283
all 5284
spec 23 5159 1081
spec 5285 5175 5286
spec 5279 5 5287
subst 5208 5210 5166 5276 5288
refl 5203
law 5290
subst 5207 5202 5166 5289 5291
+ 5191 1
+ 5182 5277
= 5293 5294
* 112 225
* 17 5296
+ 5297 5
+ 5298 1
+ 5297 8
= 5299 5300
all 5301
spec 23 5157 1081
spec 5302 5176 5303
spec 5295 5 5304
subst 5201 5203 5167 5292 5305
refl 5196
law 5307
subst 5200 5195 5167 5306 5308
+ 5192 1
+ 5180 5293
= 5310 5311
+ 5232 1
+ 5158 8
= 5313 5314
all 5315
spec 23 64 1081
spec 5316 5177 5317
spec 5312 5 5318
subst 5194 5196 5168 5309 5319
= 5172 42
= 5171 1
+ 5159 17
+ 64 5323
+ 51 112
* 5324 5325
+ 5184 112
+ 5180 5327
* 5328 4662
= 5329 1
+ 64 5157
+ 5331 5176
+ 5180 5182
+ 5333 1
+ 5180 5206
= 5334 5335
spec 5316 5157 5317
spec 5336 5176 5337
* 64 5325
* 5323 5325
+ 5339 5340
* 5180 4662
* 5327 4662
+ 5342 5343
= 5344 1
+ 5331 5340
+ 5333 5343
= 5347 5334
= 5343 1
+ 5159 5162
+ 5350 5163
+ 5184 5187
+ 5352 1
+ 5184 5220
= 5353 5354
spec 5285 5162 5286
spec 5355 5163 5356
* 5159 5325
* 17 5325
+ 5358 5359
* 5184 4662
* 112 4662
+ 5361 5362
= 5363 1
+ 5350 5359
+ 5352 5362
= 5366 5353
= 5362 1
+ 4516 5158
* 112 51
+ 5370 5183
= 5371 5238
spec 53 17 1081
refl 5369
law 5374
subst 5372 4516 17 5373 5375
* 112 413
+ 5370 570
= 5377 5378
* 127 8
* 127 5
+ 5381 5027
= 5380 5382
all 5383
spec 74 17 1081
spec 5384 51 5385
spec 5379 112 5386
subst 5368 5369 5163 5376 5387
refl 5365
law 5389
subst 5367 5359 5163 5388 5390
+ 1 5362
= 5363 5392
= 5361 1
* 5159 51
* 5159 112
+ 5395 5396
* 5184 51
* 5184 127
+ 5398 5399
= 5400 1
+ 5159 5396
+ 5184 5399
= 5403 5213
= 5399 1
* 5158 112
* 1 5406
* 5183 127
* 5 5408
= 5409 59
* 5183 1
* 112 5027
= 5411 5412
* 5381 1
* 127 59
= 5414 5415
all 5416
spec 86 17 1081
spec 5417 112 5418
spec 5413 112 5419
refl 5407
law 5421
subst 5410 5406 5161 5420 5422
* 5184 1
* 5 5411
= 5424 5425
spec 85 5158 5024
spec 5426 112 5427
subst 5405 5407 5162 5423 5428
refl 5402
law 5430
subst 5404 5396 5162 5429 5431
+ 1 5399
= 5400 5433
spec 53 5159 1081
refl 5397
law 5436
subst 5434 5395 5159 5435 5437
subst 5401 5402 5350 5432 5438
* 5184 413
+ 5398 5424
= 5440 5441
* 5280 8
* 5280 5
* 5280 1
+ 5444 5445
= 5443 5446
all 5447
spec 74 5159 1081
spec 5448 51 5449
spec 5442 112 5450
subst 5394 5397 5350 5439 5451
refl 5360
law 5453
subst 5393 5358 5350 5452 5454
subst 5364 5365 5351 5391 5455
* 5327 1
+ 5424 570
= 5457 5458
* 5281 1
+ 5445 59
= 5460 5461
all 5462
spec 80 5159 1081
spec 5463 17 5464
spec 5459 5325 5465
subst 5349 5360 5351 5456 5466
subst 5349 5351 5176 5357 5467
refl 5346
law 5469
subst 5348 5340 5176 5468 5470
+ 1 5343
= 5344 5472
= 5342 1
* 64 51
* 64 112
+ 5475 5476
* 5180 51
* 5180 127
+ 5478 5479
= 5480 1
+ 64 5476
+ 5180 5479
= 5483 5199
* 5180 1
* 5 70
= 5485 5486
spec 85 5 5024
spec 5487 112 5488
refl 5482
law 5490
subst 5484 5476 5157 5489 5491
+ 1 5479
= 5480 5493
spec 53 64 1081
refl 5477
law 5496
subst 5494 5475 64 5495 5497
subst 5481 5482 5331 5492 5498
* 5180 413
+ 5478 5485
= 5500 5501
* 5158 8
* 5158 5
* 5158 1
+ 5504 5505
= 5503 5506
all 5507
spec 74 64 1081
spec 5508 51 5509
spec 5502 112 5510
subst 5474 5477 5331 5499 5511
refl 5341
law 5513
subst 5473 5339 5331 5512 5514
subst 5345 5346 5332 5471 5515
* 5328 1
+ 5485 5457
= 5517 5518
* 5232 1
+ 5505 59
= 5520 5521
all 5522
spec 80 64 1081
spec 5523 5323 5524
spec 5519 5325 5525
subst 5330 5341 5332 5516 5526
subst 5330 5332 5178 5338 5527
* 5324 246
* 5328 223
= 5530 5517
= 223 1
+ 112 51
spec 4920 51 4921
= 1 4694
= 4694 1
+ 112 0
s 5537
= 4702 193
add0 112
law 5540
refl 5538
law 5542
subst 5539 5537 112 5541 5543
addS 112 0
law 5545
subst 5536 5538 246 5544 5546
refl 5533
law 5548
subst 5535 5533 246 5547 5549
subst 5532 5533 5325 5534 5550
refl 5529
law 5552
subst 5531 246 5325 5551 5553
* 1 223
= 5171 5555
= 5170 1
+ 64 5159
+ 5558 17
+ 5180 5184
+ 5560 1
+ 5180 5213
= 5561 5562
spec 5316 5159 5317
spec 5563 17 5564
= 5170 2930
= 5169 1
* 1 5223
* 5 25
+ 5180 59
= 5569 5570
spec 73 5 4567
spec 5571 5158 5572
= 5169 59
= 5152 1
= 5152 42
= 5027 5019
spec 66 112 1081
spec 5577 17 5578
refl 716
law 5580
subst 5576 626 5158 5579 5581
subst 5575 5232 5223 5241 5582
refl 719
law 5584
subst 5574 716 5223 5583 5585
subst 5567 5568 5558 5573 5586
refl 720
law 5588
subst 5566 719 5558 5587 5589
subst 5557 5559 5324 5565 5590
refl 721
law 5592
subst 5556 720 5324 5591 5593
subst 5322 5529 5326 5554 5594
subst 5322 5326 5178 5528 5595
refl 722
law 5597
subst 5321 721 5178 5596 5598
subst 5174 5179 5168 5320 5599
subst 5173 722 5168 5600 5598
+ 5162 5223
+ 5159 5602
+ 5157 5603
+ 64 5604
+ 17 5605
+ 17 5183
+ 5187 5607
+ 5184 5608
+ 5182 5609
+ 5180 5610
+ 112 5611
= 5612 1
+ 17 5604
+ 64 5614
+ 112 5610
+ 5180 5616
= 5617 5199
= 5616 1
+ 17 5603
+ 5157 5620
+ 112 5609
+ 5182 5622
= 5623 5206
= 5622 1
+ 17 5602
+ 5159 5626
+ 112 5608
+ 5184 5628
= 5629 5213
= 5628 1
+ 5162 5224
+ 112 5607
+ 5187 5633
= 5634 5220
refl 5632
law 5636
subst 5635 5224 5164 5231 5637
+ 112 5220
+ 5187 113
= 5639 5640
spec 5228 5162 5229
spec 5641 5223 5642
subst 5631 5632 5165 5638 5643
refl 5627
law 5645
subst 5630 5626 5165 5644 5646
+ 112 5213
+ 5184 113
= 5648 5649
spec 5228 5159 5229
spec 5650 5602 5651
subst 5625 5627 5166 5647 5652
refl 5621
law 5654
subst 5624 5620 5166 5653 5655
+ 112 5206
+ 5182 113
= 5657 5658
spec 5228 5157 5229
spec 5659 5603 5660
subst 5619 5621 5167 5656 5661
refl 5615
law 5663
subst 5618 5614 5167 5662 5664
+ 112 5199
+ 5180 113
= 5666 5667
spec 5228 64 5229
spec 5668 5604 5669
subst 5613 5615 5168 5665 5670
= 5154 113
= 5153 1
* 1 112
+ 1 5674
+ 51 5675
* 5676 5223
* 5 127
+ 5 5678
+ 51 5679
* 5680 5607
= 5681 1
+ 5157 5350
+ 64 5683
+ 5223 5684
+ 5182 5352
+ 5180 5686
+ 5607 5687
= 5688 1
+ 5162 5158
+ 5159 5690
+ 5157 5691
+ 64 5692
+ 5 5693
+ 5187 5183
+ 5184 5695
+ 5182 5696
+ 5180 5697
+ 17 5698
= 5699 1
+ 5 5692
+ 64 5701
+ 17 5697
+ 5180 5703
= 5704 5199
= 5703 1
+ 5 5691
+ 5157 5707
+ 17 5696
+ 5182 5709
= 5710 5206
= 5709 1
+ 5 5690
+ 5159 5713
+ 17 5695
+ 5184 5715
= 5716 5213
+ 17 5220
+ 5187 25
= 5718 5719
spec 4773 5162 4774
spec 5720 5158 5721
refl 5714
law 5723
subst 5717 5713 5602 5722 5724
+ 17 5213
+ 5184 25
= 5726 5727
spec 4773 5159 4774
spec 5728 5690 5729
subst 5712 5714 5603 5725 5730
refl 5708
law 5732
subst 5711 5707 5603 5731 5733
+ 17 5206
+ 5182 25
= 5735 5736
spec 4773 5157 4774
spec 5737 5691 5738
subst 5706 5708 5604 5734 5739
refl 5702
law 5741
subst 5705 5701 5604 5740 5742
+ 17 5199
+ 5180 25
= 5744 5745
spec 4773 64 4774
spec 5746 5692 5747
subst 5700 5702 5605 5743 5748
+ 5158 5684
+ 5 5750
+ 5183 5687
+ 17 5752
= 5753 25
= 5752 1
+ 5158 5683
+ 64 5756
+ 5183 5686
+ 5180 5758
= 5759 5199
= 5758 1
+ 5158 5350
+ 5157 5762
+ 5183 5352
+ 5182 5764
= 5765 5206
= 5764 1
+ 5158 5162
+ 5159 5768
+ 5183 5187
+ 5184 5770
= 5771 5213
spec 5239 5162 5240
refl 5769
law 5774
subst 5772 5768 5690 5773 5775
+ 5183 5213
+ 5184 5237
= 5777 5778
+ 4340 8
+ 4340 1
+ 5 5781
= 5780 5782
all 5783
spec 34 5158 1081
spec 5784 5159 5785
spec 5779 5162 5786
subst 5767 5769 5691 5776 5787
refl 5763
law 5789
subst 5766 5762 5691 5788 5790
+ 5183 5206
+ 5182 5237
= 5792 5793
spec 5784 5157 5785
spec 5794 5350 5795
subst 5761 5763 5692 5791 5796
refl 5757
law 5798
subst 5760 5756 5692 5797 5799
+ 5183 5199
+ 5180 5237
= 5801 5802
spec 5784 64 5785
spec 5803 5683 5804
subst 5755 5757 5693 5800 5805
refl 5751
law 5807
subst 5754 5750 5693 5806 5808
+ 5607 1
+ 17 5237
= 5810 5811
spec 4418 5158 4419
spec 5812 5684 5813
subst 5689 5751 5694 5809 5814
subst 5689 5694 5605 5749 5815
* 51 5223
* 5675 5223
+ 5817 5818
* 51 5607
* 5679 5607
+ 5820 5821
= 5822 1
+ 5223 5818
+ 5607 5821
= 5825 5810
= 5821 1
+ 5157 5162
+ 5558 5828
+ 5182 5187
+ 5560 5830
= 5831 1
+ 5159 5828
+ 64 5833
+ 5184 5830
+ 5180 5835
= 5836 5199
+ 5184 5206
+ 5182 5213
= 5838 5839
+ 5280 1
+ 5 5841
= 5283 5842
all 5843
spec 34 5159 1081
spec 5844 5157 5845
spec 5840 5162 5846
refl 5834
law 5848
subst 5837 5833 5683 5847 5849
spec 5563 5828 5564
subst 5832 5834 5684 5850 5851
* 5674 5223
+ 5568 5853
* 5 5607
* 5678 5607
+ 5855 5856
= 5857 1
+ 5558 5853
+ 5560 5856
= 5860 5561
= 5856 1
* 5674 5
* 5674 5158
+ 5863 5864
* 5678 17
* 5678 5183
+ 5866 5867
= 5868 1
+ 5157 5864
+ 5182 5867
= 5871 5206
= 5867 1
* 112 5158
* 1 5874
* 127 5183
* 5 5876
= 5877 59
= 5876 1
* 626 112
* 5151 127
= 5881 5019
refl 5880
law 5883
subst 5882 626 5158 5579 5884
= 1 5881
* 5151 1
* 127 570
= 5887 5888
all 5041
spec 86 112 1081
spec 5890 17 5891
spec 5889 112 5892
subst 5886 5880 5874 5893 5884
subst 5879 5880 5406 5885 5894
subst 5879 5406 5161 5420 5895
refl 5875
law 5897
subst 5878 5874 5161 5896 5898
* 5678 1
* 5 5027
= 5900 5901
spec 85 112 5024
spec 5902 5158 5903
subst 5873 5875 5162 5899 5904
refl 5870
law 5906
subst 5872 5864 5162 5905 5907
+ 1 5867
= 5868 5909
= 5866 1
* 1 148
* 5 146
= 5913 59
spec 5577 5 5578
refl 5912
law 5916
subst 5914 148 5156 5915 5917
spec 5902 5 5903
subst 5911 5912 5157 5918 5919
refl 5865
law 5921
subst 5910 5863 5157 5920 5922
subst 5869 5870 5828 5908 5923
* 5678 25
+ 5866 5900
= 5925 5926
* 17 225
* 5928 8
* 5928 5
* 5928 1
+ 5930 5931
= 5929 5932
all 5933
spec 74 5674 1081
spec 5934 5 5935
spec 5927 5158 5936
subst 5862 5865 5828 5924 5937
refl 5859
law 5939
subst 5861 5853 5828 5938 5940
+ 1 5856
= 5857 5942
refl 5854
law 5944
subst 5943 5568 5558 5573 5945
subst 5858 5859 5829 5941 5946
* 5679 1
+ 59 5900
= 5948 5949
spec 79 5674 4593
spec 5950 5223 5951
subst 5827 5854 5829 5947 5952
subst 5827 5829 5684 5852 5953
refl 5824
law 5955
subst 5826 5818 5684 5954 5956
+ 1 5821
= 5822 5958
= 5820 1
* 51 5158
+ 343 5961
* 51 5183
+ 1653 5963
= 5964 1
+ 5 5961
+ 17 5963
= 5967 25
spec 56 5158 1081
refl 5966
law 5970
subst 5968 5961 5158 5969 5971
+ 1 5963
= 5964 5973
spec 56 5 1081
refl 5962
law 5976
subst 5974 343 5 5975 5977
subst 5965 5966 5223 5972 5978
* 51 25
+ 1653 55
= 5980 5981
* 51 8
+ 343 55
= 5983 5984
all 5985
spec 74 51 1081
spec 5986 5 5987
spec 5982 5158 5988
subst 5960 5962 5223 5979 5989
refl 5819
law 5991
subst 5959 5817 5223 5990 5992
subst 5823 5824 5685 5957 5993
* 5680 1
+ 55 5948
= 5995 5996
spec 4685 5675 4686
spec 5997 5223 5998
subst 5682 5819 5685 5994 5999
subst 5682 5685 5605 5816 6000
* 5676 716
* 5680 5152
= 6003 5995
refl 6002
law 6005
subst 6004 716 5223 5583 6006
* 1 5152
= 5153 6008
= 847 1
+ 5675 51
+ 5679 51
= 6012 1
+ 51 5674
+ 1 6014
+ 5 413
+ 51 8
= 6016 6017
spec 34 1 1081
spec 33 51 6019
spec 6018 5674 6020
+ 5674 51
+ 1 6022
+ 5678 51
+ 5 6024
= 6025 8
+ 5678 1
+ 1 5678
= 6027 6028
spec 15 5674 1081
spec 6029 51 6030
refl 6023
law 6032
subst 6026 6022 6014 6031 6033
+ 5679 1
+ 5 6027
= 6035 6036
spec 22 5674 4461
spec 6037 51 6038
subst 6013 6023 6015 6034 6039
subst 6013 6015 5676 6021 6040
s 5675
= 1 6012
+ 5675 0
s 6044
+ 5679 0
s 6046
= 6047 193
add0 5675
law 6049
refl 6045
law 6051
subst 6048 6044 5675 6050 6052
addS 5675 0
law 6054
subst 6013 6045 6042 6053 6055
refl 6011
law 6057
subst 6043 6011 6042 6056 6058
= 847 193
= 231 1
* 5325 1
* 4662 5
= 6063 1
+ 55 570
+ 343 5381
= 6066 1
+ 1 570
+ 5 5381
= 6069 8
spec 5577 1 5578
refl 6068
law 6072
subst 6070 570 5674 6071 6073
+ 1 5381
= 6066 6075
refl 6065
law 6077
subst 6076 55 1 5086 6078
subst 6067 6068 5675 6074 6079
* 4662 1
+ 55 5027
= 6081 6082
spec 4685 112 4686
spec 6083 1 6084
subst 6064 6065 5675 6080 6085
= 231 64
refl 251
law 6088
subst 6087 246 5325 5551 6089
subst 6061 6062 5675 6086 6090
refl 715
law 6092
subst 6060 251 5675 6091 6093
subst 6010 6042 6011 6059 6094
subst 6010 6011 5676 6041 6095
refl 717
law 6097
subst 6009 715 5676 6096 6098
subst 5673 6002 5677 6007 6099
subst 5673 5677 5605 6001 6100
refl 718
law 6102
subst 5672 717 5605 6101 6103
subst 5155 5606 5168 5671 6104
subst 5155 5168 722 5601 6105
gen 6106
gen 6107
gen 6108
gen 6109
mp 727 5150 6110
intro 6111
imp 696 3849
all 6113
imp 6114 89
all 6115
imp 6116 89
imp 204 6117
all 6118
spec 6118 1 1081
spec 92 1 1081
mp 92 6120 6121
intro 6122
imp 263 3849
all 6124
imp 6125 89
all 6126
imp 6127 89
imp 219 6128
imp 6118 6129
all 6130
= 7 0
imp 6132 89
all 6133
imp 6134 89
imp 6135 705
all 6136
imp 6137 89
all 6138
imp 6139 89
imp 97 6140
ind 6118
* 6 112
s 6143
* 6144 1
* 279 0
s 6146
= 6145 6147
imp 6148 89
all 6149
imp 6150 89
imp 6135 6151
all 6152
spec 6138 0 1081
spec 181 1 1081
imp 97 186
imp 361 6156
= 385 17
imp 6158 89
all 6159
imp 6160 89
imp 108 1302
imp 6161 6162
all 6163
spec 125 193 1081
spec 6164 0 6165
spec 6157 1 6166
mp 6135 6167 1081
spec 97 1 1081
mp 97 6168 6169
mp 180 6155 6170
intro 6171
dne 6172
intro 6173
gen 6174
mp 6153 6154 6175
intro 6176
intro 6177
mp 6141 6142 6178
spec 3781 5 3782
mp 102 6180 3784
mp 219 6181 1081
mp 204 1081 6182
= 7 223
imp 6184 89
all 6185
imp 6186 89
* 3257 17
s 6188
= 3859 6189
imp 6190 89
all 6191
imp 6192 89
imp 6187 6193
all 6194
imp 6195 89
all 6196
imp 6197 89
* 657 5
= 6199 4077
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
= 113 112
imp 6206 89
all 6207
imp 6208 89
* 771 5
= 6210 4089
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 3840 6217
imp 4015 6218
imp 3255 6219
imp 3248 6220
imp 2814 3305
imp 561 6222
all 6223
* 866 5
s 4115
= 6225 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 219 6233
imp 3386 6234
imp 6224 6235
imp 3301 6236
all 6237
= 413 479
imp 6239 89
all 6240
imp 6241 89
= 59 871
imp 6243 89
all 6244
imp 6245 89
imp 641 6246
imp 561 6247
all 6248
* 899 5
* 2494 1
s 6251
= 6250 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 219 6259
imp 652 6260
imp 6249 6261
imp 6242 6262
all 6263
all 6264
spec 673 112 1081
spec 6265 17 6266
spec 6238 17 6267
spec 6221 5 6268
mp 637 6269 1081
mp 648 6270 1081
spec 92 17 1081
mp 6209 6271 6272
mp 921 6273 1081
= 7 226
imp 6275 89
all 6276
imp 6277 89
* 4220 17
s 6279
= 4252 6280
imp 6281 89
all 6282
imp 6283 89
imp 6278 6284
all 6285
imp 6286 89
all 6287
imp 6288 89
= 7 443
imp 6290 89
all 6291
imp 6292 89
* 3530 1
* 3561 17
s 6295
= 6294 6296
imp 6297 89
all 6298
imp 6299 89
imp 6293 6300
all 6301
imp 6302 89
all 6303
imp 6304 89
* 127 6280
+ 6306 17
* 4220 6307
s 6308
= 4252 6309
imp 6310 89
all 6311
imp 6312 89
imp 6278 6313
all 6314
* 17 4077
+ 6316 1
spec 6303 6317 1081
* 899 1
= 6319 5
imp 6320 89
all 6321
imp 6322 89
s 4330
* 3913 6324
* 112 6324
+ 6326 5
* 3257 6327
s 6328
= 1 6309
* 4220 1
s 6331
* 127 6332
+ 6333 1
* 4220 6334
s 6335
* 4222 6332
= 6336 6337
* 3561 1
s 6339
* 5 6340
+ 6341 1
* 3561 6342
s 6343
* 3561 5
s 6345
* 6346 6340
= 6344 6347
all 6348
spec 684 3257 1081
spec 6349 112 6350
spec 6338 5 6351
refl 6329
law 6353
subst 6330 6329 6325 6352 6354
= 1 127
imp 6356 89
* 4222 6280
= 4252 6358
imp 6359 89
all 6360
imp 6361 89
* 3561 225
s 6363
= 6319 6364
imp 6365 89
all 6366
imp 6367 89
* 6364 5
= 6319 6369
imp 6370 89
all 6371
imp 6372 89
imp 6368 6373
= 4172 17
imp 6375 89
all 6376
imp 6377 89
= 4172 69
imp 6379 89
all 6380
imp 6381 89
imp 6378 6382
all 6383
* 193 442
s 6385
spec 581 6386 1081
spec 6384 3913 6387
spec 6374 6324 6388
= 7 225
imp 6390 89
all 6391
imp 6392 89
= 6294 6364
imp 6394 89
all 6395
imp 6396 89
imp 4249 6397
spec 6398 1 1081
spec 210 1 1081
spec 209 127 6400
spec 584 1 1081
spec 583 127 6402
mp 6278 6403 1081
mp 2646 6401 6404
mp 6357 6405 1081
mp 6393 6399 6406
mp 4256 6389 6407
mp 6362 1081 6408
intro 6409
* 3561 112
s 6411
* 6364 6412
= 6294 6413
imp 6414 89
all 6415
imp 6416 89
= 1 5
refl 1
law 6419
subst 6418 1 127 1081 6420
* 443 871
s 6422
* 6423 1
= 6424 5
imp 6425 89
all 6426
imp 6427 89
* 6324 3913
= 1 6358
* 4222 1
* 1 4222
= 6431 6432
spec 66 3913 1081
spec 6433 6324 6434
refl 6325
law 6436
subst 6430 6325 6429 6435 6437
* 2464 1
= 6439 6280
imp 6440 89
all 6441
imp 6442 89
= 6424 6412
imp 6444 89
all 6445
imp 6446 89
* 6412 5
= 6424 6448
imp 6449 89
all 6450
imp 6451 89
imp 6447 6452
* 1340 904
s 6454
* 6455 1
= 6456 17
imp 6457 89
all 6458
imp 6459 89
= 6456 69
imp 6461 89
all 6462
imp 6463 89
imp 6460 6464
all 6465
spec 581 2435 1081
spec 6466 6324 6467
spec 6453 3913 6468
* 2435 17
= 6470 6324
spec 6441 17 1081
mp 6471 6472 1081
intro 6473
mp 6443 6469 6474
subst 6428 6429 6325 6438 6475
subst 6417 127 1 6421 6476
mp 6362 1081 6477
intro 6478
mp 6357 6410 6479
intro 6480
dne 6481
subst 6323 6325 6329 6355 6482
intro 6483
gen 6484
mp 6315 6318 6485
intro 6486
mp 6305 1081 6487
intro 6488
gen 6489
mp 6202 1081 6490
intro 6491
dne 6492
mp 6289 1081 6493
intro 6494
gen 6495
mp 6205 6274 6496
intro 6497
dne 6498
mp 6198 1081 6499
intro 6500
gen 6501
mp 6116 6183 6502
intro 6503
dne 6504
intro 6505
intro 6506
gen 6507
mp 6131 6179 6508
mp 6119 6123 6509
intro 6510
intro 6511
gen 6512
gen 6513
mp 714 6112 6514
intro 6515
s 148
* 17 6517
+ 6518 5
* 112 6519
s 6520
= 6521 1
* 17 17
* 5 6523
* 1 6524
* 1 17
+ 6526 5180
+ 6525 6527
+ 51 6528
s 626
* 6530 6517
= 1 6531
= 6531 1
+ 51 5180
+ 51 6526
* 6534 6535
+ 51 5158
+ 51 5156
* 6537 6538
= 6539 1
+ 6525 5180
+ 6535 6541
* 5 5161
+ 6543 5158
+ 6538 6544
= 6545 1
+ 6526 6541
+ 51 6547
+ 5156 6544
+ 51 6549
= 6550 413
+ 6543 1
+ 5156 6552
+ 5156 1
+ 6543 6554
= 6553 6555
+ 5181 8
+ 5181 1
+ 5 6558
= 6557 6559
all 6560
spec 34 6526 1081
spec 6561 6525 6562
spec 6556 5180 6563
refl 6548
law 6565
subst 6551 6547 6528 6564 6566
+ 6538 1
+ 51 6554
= 6568 6569
+ 4681 1
= 6571 6017
all 6572
spec 23 51 1081
spec 6573 6526 6574
spec 6570 6541 6575
subst 6546 6548 6529 6567 6576
* 51 6535
* 5180 6535
+ 6578 6579
* 51 6538
* 5158 6538
+ 6581 6582
= 6583 1
+ 6535 6579
+ 6538 6582
= 6586 6568
= 6582 1
+ 5180 6525
+ 5158 1
+ 1 5158
= 6590 6591
spec 15 5180 1081
spec 6592 6525 6593
* 5180 6526
+ 5478 6595
* 5158 51
* 5158 5156
+ 6597 6598
= 6599 1
+ 5180 6595
+ 5158 6598
= 6602 6590
= 6598 1
* 1 6523
* 5 6605
* 5 5160
* 17 6607
= 6608 1
* 64 6523
spec 5487 6523 5488
* 59 6523
* 69 5160
* 1 5160
= 6613 6614
= 70 6526
spec 66 5 1081
spec 6616 1 6617
refl 6612
law 6619
subst 6615 59 64 6618 6620
= 1 6613
* 148 1
* 112 59
= 6623 6624
all 6625
spec 86 5 1081
spec 6626 1 6627
spec 84 6523 6628
subst 6622 6612 6606 6629 6620
subst 6609 6612 6610 6621 6630
subst 6609 6610 6525 6611 6631
* 17 6526
* 5 6633
* 112 5156
* 17 6635
= 6636 70
= 6635 1
* 6526 17
* 5156 1
* 5 570
= 6640 6641
spec 85 17 5024
spec 6642 17 6643
* 70 17
* 148 112
= 6646 5674
= 570 5674
spec 66 17 1081
spec 6648 1 6649
refl 6645
law 6651
subst 6647 70 6526 6650 6652
= 1 6646
spec 5417 1 5418
spec 6625 17 6655
subst 6654 6645 6633 6656 6652
subst 6638 6645 6639 6653 6657
subst 6638 6639 6605 6644 6658
refl 6634
law 6660
subst 6637 6633 6605 6659 6661
* 17 570
= 5505 6663
spec 6626 17 6627
spec 6664 6526 6665
subst 6604 6634 6606 6662 6666
subst 6604 6606 6525 6632 6667
refl 6601
law 6669
subst 6603 6595 6525 6668 6670
+ 1 6598
= 6599 6672
spec 53 5180 1081
refl 6596
law 6675
subst 6673 5478 5180 6674 6676
subst 6600 6601 6589 6671 6677
* 5158 413
+ 6597 5505
= 6679 6680
* 5183 8
* 5183 5
+ 6683 5411
= 6682 6684
all 6685
spec 74 5180 1081
spec 6686 51 6687
spec 6681 6526 6688
subst 6588 6596 6589 6678 6689
subst 6588 6589 6541 6594 6690
refl 6585
law 6692
subst 6587 6579 6541 6691 6693
+ 1 6582
= 6583 6695
= 6581 1
* 51 6526
+ 1090 6698
* 51 5156
+ 1090 6700
= 6701 1
+ 51 6698
+ 51 6700
= 6704 413
spec 56 6526 1081
refl 6703
law 6707
subst 6705 6698 6526 6706 6708
+ 1 6700
= 6701 6710
refl 6699
law 6712
subst 6711 1090 51 1091 6713
subst 6702 6703 6535 6709 6714
* 51 413
+ 1090 55
= 6716 6717
spec 5986 51 5987
spec 6718 6526 6719
subst 6697 6699 6535 6715 6720
refl 6580
law 6722
subst 6696 6578 6535 6721 6723
subst 6584 6585 6542 6694 6724
* 6537 1
+ 55 5505
= 6726 6727
spec 4685 5180 4686
spec 6728 6535 6729
subst 6540 6580 6542 6725 6730
subst 6540 6542 6529 6577 6731
* 6534 675
* 6537 6517
= 6734 6726
= 6517 1
+ 6526 51
+ 1 5156
= 6554 6738
spec 15 6526 1081
spec 6739 51 6740
s 6526
+ 5156 51
= 1 6743
= 6743 1
+ 6526 0
s 6746
+ 5156 0
s 6748
= 6749 193
add0 6526
law 6751
refl 6747
law 6753
subst 6750 6746 6526 6752 6754
addS 6526 0
law 6756
subst 6745 6747 6742 6755 6757
refl 6737
law 6759
subst 6744 6737 6742 6758 6760
= 6517 193
refl 675
law 6763
subst 6762 70 6526 6650 6764
subst 6736 6742 6737 6761 6765
subst 6736 6737 6535 6741 6766
refl 6733
law 6768
subst 6735 675 6535 6767 6769
* 1 6517
= 6531 6771
= 6530 1
+ 5180 51
spec 6592 51 6593
s 5180
+ 5158 51
= 1 6777
= 6777 1
+ 5180 0
s 6780
+ 5158 0
s 6782
= 6783 193
add0 5180
law 6785
refl 6781
law 6787
subst 6784 6780 5180 6786 6788
addS 5180 0
law 6790
subst 6779 6781 6776 6789 6791
refl 6774
law 6793
subst 6778 6774 6776 6792 6794
= 6530 193
spec 6648 5 6649
refl 680
law 6798
subst 6796 69 5180 6797 6799
subst 6773 6776 6774 6795 6800
subst 6773 6774 6534 6775 6801
refl 681
law 6803
subst 6772 680 6534 6802 6804
subst 6533 6733 6536 6770 6805
subst 6533 6536 6529 6732 6806
subst 6532 681 6529 6807 6804
+ 6528 51
+ 5156 5158
+ 6543 6810
+ 6811 51
= 6812 1
+ 51 6527
+ 6525 6814
+ 6543 413
+ 51 6552
= 6816 6817
* 17 5186
+ 6819 8
+ 6819 1
+ 5 6821
= 6820 6822
all 6823
spec 34 6525 1081
spec 6824 51 6825
spec 6818 6527 6826
+ 6527 51
+ 6525 6828
+ 6810 51
+ 6543 6830
= 6831 6552
= 6830 1
+ 6526 6534
+ 5156 413
= 6835 6569
spec 6561 51 6562
spec 6836 5180 6837
+ 6526 6774
+ 5156 6777
= 6840 6554
refl 6839
law 6842
subst 6841 6774 6534 6775 6843
+ 6810 1
+ 5156 6590
= 6845 6846
+ 5181 5
+ 6848 1
= 6849 6557
all 6850
spec 23 6526 1081
spec 6851 5180 6852
spec 6847 51 6853
subst 6833 6839 6834 6844 6854
subst 6833 6834 6814 6838 6855
refl 6829
law 6857
subst 6832 6828 6814 6856 6858
+ 6811 1
+ 6543 6845
= 6860 6861
+ 6819 5
+ 6863 1
= 6864 6820
all 6865
spec 23 6525 1081
spec 6866 6527 6867
spec 6862 51 6868
subst 6813 6829 6815 6859 6869
subst 6813 6815 6529 6827 6870
s 6528
= 1 6812
+ 6528 0
s 6874
+ 6811 0
s 6876
= 6877 193
add0 6528
law 6879
refl 6875
law 6881
subst 6878 6874 6528 6880 6882
addS 6528 0
law 6884
subst 6813 6875 6872 6883 6885
refl 6809
law 6887
subst 6873 6809 6872 6886 6888
= 6521 193
= 6520 1
* 1 5180
+ 6892 5
+ 1 6893
* 17 6894
* 5 5158
+ 6896 17
+ 5 6897
* 112 6898
= 6899 1
* 17 6893
+ 70 6901
* 112 6897
+ 148 6903
= 6904 1
+ 6526 6901
+ 5156 6903
= 6907 6554
= 6903 1
* 17 6892
+ 6910 69
* 112 6896
+ 6912 626
= 6913 1
+ 6525 69
+ 6543 626
= 6916 6552
refl 6915
law 6918
subst 6917 69 5180 6797 6919
+ 1 626
= 6913 6921
= 6912 1
* 17 5180
* 1 6924
* 5 5874
= 6926 59
= 5874 1
* 5180 17
spec 6664 17 6665
* 69 17
= 5880 5674
refl 6931
law 6933
subst 6932 69 5180 6797 6934
= 1 5880
* 626 1
* 112 70
= 6937 6938
spec 5417 5 5418
spec 6939 17 6940
subst 6936 6931 6924 6941 6934
subst 6928 6931 6929 6935 6942
subst 6928 6929 6524 6930 6943
refl 6925
law 6945
subst 6927 6924 6524 6944 6946
* 6526 5180
spec 6642 5180 6643
* 70 5180
* 148 5158
= 6951 5159
refl 6950
law 6953
subst 6952 70 6526 6650 6954
= 1 6951
spec 6625 5180 6655
subst 6956 6950 6910 6957 6954
subst 6923 6950 6948 6955 6958
subst 6923 6948 6925 6949 6959
subst 6923 6925 6525 6947 6960
refl 6911
law 6962
subst 6922 6910 6525 6961 6963
subst 6914 6915 6541 6920 6964
+ 6896 1
* 112 6966
+ 6912 570
= 6967 6968
spec 5384 6892 5385
spec 6969 5 6970
subst 6909 6911 6541 6965 6971
refl 6906
law 6973
subst 6908 6901 6541 6972 6974
+ 1 6903
= 6904 6976
refl 6902
law 6978
subst 6977 70 6526 6650 6979
subst 6905 6906 6547 6975 6980
spec 5384 1 5385
spec 4529 6893 6982
subst 6900 6902 6547 6981 6983
subst 6900 6547 6528 6564 6984
= 6520 570
= 6519 1
+ 6893 1
+ 6897 5
= 6989 1
+ 6892 13
+ 6896 8
+ 5 6966
= 6992 6993
* 17 5183
+ 6995 8
+ 6995 1
+ 5 6997
= 6996 6998
all 6999
spec 34 6892 1081
spec 7000 1 7001
spec 6994 5 7002
+ 6892 8
+ 6896 18
= 7005 6966
refl 7004
law 7007
subst 7006 8 13 4731 7008
+ 6897 1
+ 6896 25
= 7010 7011
+ 6995 5
+ 7013 1
= 7014 6996
all 7015
spec 23 6892 1081
spec 7016 5 7017
spec 7012 1 7018
subst 6990 7004 6991 7009 7019
subst 6990 6991 6894 7003 7020
= 6519 13
= 6518 1
* 5 6535
* 17 6538
= 7025 1
+ 5 6892
spec 3818 6892 3819
* 5 6526
+ 4513 7029
* 17 5156
+ 4516 7031
= 7032 1
+ 5 7029
+ 17 7031
= 7035 25
= 7031 1
* 64 17
spec 5487 17 5488
* 59 17
* 69 112
= 7041 5674
refl 7040
law 7043
subst 7042 59 64 6618 7044
= 1 7041
spec 84 17 6628
subst 7046 7040 7029 7047 7044
subst 7037 7040 7038 7045 7048
subst 7037 7038 6892 7039 7049
refl 7034
law 7051
subst 7036 7029 6892 7050 7052
+ 1 7031
= 7032 7054
refl 7030
law 7056
subst 7055 4513 5 4539 7057
subst 7033 7034 7027 7053 7058
spec 4546 6526 4547
subst 7026 7030 7027 7059 7060
subst 7026 7027 6893 7028 7061
= 6518 70
refl 676
law 7064
subst 7063 675 6535 6767 7065
subst 7023 7024 6893 7062 7066
refl 677
law 7068
subst 7022 676 6893 7067 7069
subst 6987 6988 6894 7021 7070
refl 678
law 7072
subst 6986 677 6894 7071 7073
subst 6891 6895 6528 6985 7074
refl 679
law 7076
subst 6890 678 6528 7075 7077
subst 6522 6872 6809 6889 7078
subst 6522 6809 6529 6871 7079
subst 6522 6529 681 6808 7080
gen 7081
gen 7082
gen 7083
mp 685 6516 7084
intro 7085
* 1759 5
* 2435 1
s 7088
= 7087 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
= 58 225
imp 7097 89
all 7098
spec 3254 193 1081
spec 417 1 1081
mp 417 7100 7101
= 113 127
imp 7103 89
all 7104
imp 7105 89
imp 817 186
imp 3128 7107
spec 6164 17 6165
spec 7108 112 7109
+ 193 5
= 7111 17
spec 694 5 1081
+ 6 17
= 7114 1
+ 51 13
+ 168 5
= 1 7117
= 7117 1
+ 51 17
+ 7120 5
= 7121 1
+ 51 18
= 7123 413
refl 6017
law 7125
subst 7124 8 13 4731 7126
+ 7120 1
+ 51 25
= 7128 7129
spec 6573 5 6574
spec 7130 1 7131
subst 7122 6017 7116 7127 7132
= 7117 13
= 168 1
+ 5 51
spec 3818 51 3819
+ 17 51
= 1 7138
= 7138 1
+ 5 0
s 7141
+ 17 0
s 7143
= 7144 193
add0 5
law 7146
refl 7142
law 7148
subst 7145 7141 5 7147 7149
addS 5 0
law 7151
subst 7140 7142 6 7150 7152
refl 7136
law 7154
subst 7139 7136 6 7153 7155
subst 7135 7136 4681 7137 7156
refl 7
law 7158
subst 7134 6 4681 7157 7159
subst 7119 6571 7116 7133 7160
subst 7118 7 7116 7161 7159
+ 413 5
spec 6573 1 6574
spec 6572 5 7164
= 7114 42
= 6 1
spec 15 1 1081
spec 14 51 7168
= 1 7136
= 7136 1
s 1248
= 7142 193
add0 1
law 7174
refl 7172
law 7176
subst 7173 1248 1 7175 7177
addS 1 0
law 7179
subst 7171 7172 193 7178 7180
refl 1266
law 7182
subst 7170 1266 193 7181 7183
subst 7167 1266 413 7169 7184
refl 7111
law 7186
subst 7166 193 413 7185 7187
subst 7115 7163 7116 7165 7188
subst 7115 7116 7 7162 7189
subst 7115 7 17 1081 7190
mp 7112 7113 7191
intro 7192
mp 696 7110 7193
mp 7106 7194 1081
mp 3840 7102 7195
* 3408 5
s 6439
= 7197 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
* 1759 1
* 1758 1758
* 1758 7207
s 7208
= 7206 7209
imp 7210 89
all 7211
= 413 1758
imp 7213 89
all 7214
imp 7215 89
spec 624 653 1081
= 413 231
imp 7218 89
all 7219
imp 7220 89
imp 561 7221
imp 4023 7222
spec 568 168 1081
spec 7223 225 7224
mp 4019 7225 4054
mp 3301 7226 1081
mp 7216 7217 7227
* 226 871
s 7229
* 7230 5
s 6424
= 7231 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
* 223 17
* 223 3407
* 7240 7241
+ 7242 5
* 3408 7243
= 7244 7198
imp 7245 89
all 7246
imp 7247 89
* 246 1758
* 1773 7249
+ 7250 1
spec 7237 7251 1081
* 1759 7251
* 2435 7250
s 7254
= 7253 7255
spec 7246 7250 1081
= 7244 1
* 1759 7250
+ 7259 7206
* 3408 7242
+ 7261 7197
= 7262 1
+ 7259 7209
* 3407 3407
* 3407 7265
s 7266
+ 7261 7267
= 7268 1
* 770 7250
s 7270
+ 7259 7271
* 2348 7242
s 7273
+ 7261 7274
= 7275 1
+ 1759 770
* 7277 7250
s 7278
+ 3408 2348
* 7280 7242
s 7281
* 1 7242
s 7283
= 7282 7284
= 1 2464
= 2464 1
+ 246 168
* 7288 442
s 7289
+ 223 246
* 7291 479
s 7292
= 7293 1
+ 1758 770
s 7295
= 1 7280
+ 3408 1
+ 3407 1
s 7299
= 7298 7300
spec 11 1758 1081
spec 7301 770 7302
refl 7277
law 7304
subst 7297 7277 7296 7303 7305
= 7293 193
* 7291 1
+ 234 251
= 7308 7309
+ 226 5
* 7311 1
* 226 1
+ 7313 59
= 7312 7314
all 7315
spec 80 246 1081
spec 7316 168 7317
spec 7310 442 7318
refl 7290
law 7320
subst 7307 7289 7295 7319 7321
subst 7294 7296 7277 7306 7322
* 1 479
s 7324
= 2464 7325
+ 246 17
s 7327
= 1 7291
addS 246 17
law 7330
refl 7288
law 7332
subst 7329 7288 7328 7331 7333
= 226 193
+ 223 112
= 1 7336
refl 7327
law 7338
subst 7337 7327 127 1081 7339
refl 223
law 7341
subst 7335 127 7327 7340 7342
subst 4693 7328 7288 7334 7343
refl 2435
law 7345
subst 7326 223 7288 7344 7346
subst 7287 7290 7277 7323 7347
subst 7286 2435 7277 7348 7346
refl 7279
law 7350
subst 7285 7277 2435 7349 7351
+ 7259 7270
s 7353
+ 7261 7273
s 7355
= 7356 193
= 1 7281
* 7280 1
* 3408 1
* 2348 1
+ 7360 7361
= 7359 7362
+ 7230 5
* 7364 1
* 7230 1
+ 7366 59
= 7365 7367
all 7368
spec 80 1759 1081
spec 7369 770 7370
spec 7363 7250 7371
refl 7278
law 7373
subst 7358 7278 7353 7372 7374
refl 7354
law 7376
subst 7357 7353 7278 7375 7377
addS 7259 7270
law 7379
subst 7276 7354 7279 7378 7380
subst 7276 7279 7255 7352 7381
+ 7261 193
= 7268 7383
= 1 7273
= 7273 1
* 168 1773
* 442 7249
* 7387 7388
* 479 7241
* 1 7390
= 7391 7266
* 246 7240
= 1 7393
= 7393 1
* 246 362
* 223 1477
= 7397 234
refl 7396
law 7399
subst 7398 362 442 1081 7400
+ 6896 5156
+ 5180 7402
+ 5 7403
= 1 7397
= 7397 1
+ 5 5180
* 5325 7407
* 4662 5163
= 7409 1
+ 7407 7402
+ 5163 1
+ 17 6590
= 7412 7413
spec 4418 5180 4419
spec 7414 7402 7415
* 51 7407
* 112 7407
+ 7417 7418
* 51 5163
* 127 5163
+ 7420 7421
= 7422 1
+ 7407 7418
+ 5163 7421
= 7425 7412
= 7421 1
+ 5156 6896
+ 1 5181
= 6558 7429
spec 15 5156 1081
spec 7430 6896 7431
* 112 5180
+ 148 7433
* 127 5158
+ 146 7435
= 7436 1
+ 5156 7433
+ 5181 7435
= 7439 6558
= 7435 1
* 5 626
* 17 5151
= 7443 70
refl 7442
law 7445
subst 7444 626 5158 5579 7446
* 5156 17
* 5181 1
* 17 5027
= 7449 7450
spec 6626 112 6627
spec 7451 17 7452
* 148 17
* 146 112
= 7455 5674
refl 7454
law 7457
subst 7456 148 5156 5915 7458
= 1 7455
* 146 1
* 127 70
= 7461 7462
spec 5890 5 5891
spec 7463 17 7464
subst 7460 7454 7433 7465 7458
subst 7441 7454 7448 7459 7466
subst 7441 7448 7442 7453 7467
subst 7441 7442 6896 7447 7468
refl 7438
law 7470
subst 7440 7433 6896 7469 7471
+ 1 7435
= 7436 7473
refl 7434
law 7475
subst 7474 148 5156 5915 7476
subst 7437 7438 7428 7472 7477
* 127 25
+ 146 5027
= 7479 7480
* 225 8
+ 5029 4678
= 7482 7483
all 7484
spec 74 112 1081
spec 7485 5 7486
spec 7481 5180 7487
subst 7427 7434 7428 7478 7488
subst 7427 7428 7402 7432 7489
refl 7424
law 7491
subst 7426 7418 7402 7490 7492
+ 1 7421
= 7422 7494
= 7420 1
* 51 5180
+ 343 7497
+ 1653 5961
= 7499 1
+ 5 7497
+ 17 5961
= 7502 25
spec 56 5180 1081
refl 7501
law 7505
subst 7503 7497 5180 7504 7506
+ 1 5961
= 7499 7508
refl 7498
law 7510
subst 7509 343 5 5975 7511
subst 7500 7501 7407 7507 7512
spec 5982 5180 5988
subst 7496 7498 7407 7513 7514
refl 7419
law 7516
subst 7495 7417 7407 7515 7517
subst 7423 7424 7411 7493 7518
spec 6083 7407 6084
subst 7410 7419 7411 7519 7520
subst 7410 7411 7404 7416 7521
* 5325 362
* 4662 1477
= 7524 6081
= 1477 1
* 7120 5
* 5325 17
= 7528 1
+ 343 69
+ 1653 626
= 7531 1
+ 5 69
+ 17 626
= 7534 25
refl 7533
law 7536
subst 7535 69 5180 6797 7537
= 7531 6921
refl 7530
law 7540
subst 7539 343 5 5975 7541
subst 7532 7533 7407 7538 7542
= 6062 6065
spec 4685 17 4686
spec 7544 5 7545
subst 7529 7530 7407 7543 7546
= 1477 6526
= 246 1
spec 2931 51 2932
= 1 5533
= 5533 1
= 5538 193
add0 17
law 7554
refl 7144
law 7556
subst 7553 7143 17 7555 7557
addS 17 0
law 7559
subst 7552 7144 168 7558 7560
refl 7138
law 7562
subst 7551 7138 168 7561 7563
subst 7549 7138 7120 7550 7564
refl 362
law 7566
subst 7548 168 7120 7565 7567
subst 7526 7527 7407 7547 7568
refl 7523
law 7570
subst 7525 362 7407 7569 7571
* 1 1477
= 7397 7573
subst 7574 246 5325 5551 7400
subst 7406 7523 7408 7572 7575
subst 7406 7408 7404 7522 7576
subst 7405 7396 7404 7577 7400
+ 5 5156
* 7120 7579
+ 17 5181
* 5325 7581
= 7582 1
+ 5180 6896
+ 7579 7584
+ 5158 6995
+ 7581 7586
= 7587 1
+ 5156 7584
+ 5 7589
+ 5181 7586
+ 17 7591
= 7592 25
= 7591 1
+ 5180 7428
+ 5181 6995
+ 5158 7596
= 7597 6590
refl 7595
law 7599
subst 7598 7428 7402 7432 7600
+ 5181 6590
+ 5158 6558
= 7602 7603
+ 5296 8
+ 5296 1
+ 5 7606
= 7605 7607
all 7608
spec 34 5156 1081
spec 7609 5180 7610
spec 7604 6896 7611
subst 7594 7595 7403 7601 7612
refl 7590
law 7614
subst 7593 7589 7403 7613 7615
+ 7581 1
+ 17 6558
= 7617 7618
spec 4418 5156 4419
spec 7619 7584 7620
subst 7588 7590 7404 7616 7621
* 51 7579
* 17 7579
+ 7623 7624
* 51 7581
* 112 7581
+ 7626 7627
= 7628 1
+ 7579 7624
+ 7581 7627
= 7631 7617
= 7627 1
+ 69 7031
* 112 5181
+ 626 7635
= 7636 1
+ 5180 7031
+ 5158 7635
= 7639 6590
= 7635 1
* 5180 112
spec 6664 112 6665
* 626 127
= 7644 5019
refl 7041
law 7646
subst 7645 69 5180 6797 7647
= 1 7644
spec 6939 112 6940
subst 7649 7041 7031 7650 7647
subst 7641 7041 7642 7648 7651
subst 7641 7642 6896 7643 7652
refl 7638
law 7654
subst 7640 7031 6896 7653 7655
+ 1 7635
= 7636 7657
refl 7634
law 7659
subst 7658 69 5180 6797 7660
subst 7637 7638 7584 7656 7661
* 112 25
+ 626 570
= 7663 7664
spec 5384 5 5385
spec 7665 5156 7666
subst 7633 7634 7584 7662 7667
refl 7630
law 7669
subst 7632 7624 7584 7668 7670
+ 1 7627
= 7628 7672
= 7626 1
+ 343 6700
* 51 5181
+ 1653 7676
= 7677 1
+ 5 6700
+ 17 7676
= 7680 25
spec 56 5156 1081
refl 7679
law 7683
subst 7681 6700 5156 7682 7684
+ 1 7676
= 7677 7686
refl 7675
law 7688
subst 7687 343 5 5975 7689
subst 7678 7679 7579 7685 7690
spec 5982 5156 5988
subst 7674 7675 7579 7691 7692
refl 7625
law 7694
subst 7673 7623 7579 7693 7695
subst 7629 7630 7585 7671 7696
spec 7544 7579 7545
subst 7583 7625 7585 7697 7698
subst 7583 7585 7404 7622 7699
* 7120 1773
* 5325 7240
= 7702 6062
= 7240 1
* 5325 5
* 4662 17
= 7706 1
+ 343 148
+ 1653 146
= 7709 1
+ 5 148
+ 17 146
= 7712 25
refl 7711
law 7714
subst 7713 148 5156 5915 7715
+ 1 146
= 7709 7717
refl 7708
law 7719
subst 7718 343 5 5975 7720
subst 7710 7711 7579 7716 7721
spec 6083 5 6084
subst 7707 7708 7579 7722 7723
= 7240 6526
refl 1773
law 7726
subst 7725 246 5325 5551 7727
subst 7704 7705 7579 7724 7728
refl 7701
law 7730
subst 7703 1773 7579 7729 7731
* 1 7240
= 7393 7733
refl 7387
law 7735
subst 7734 168 7120 7565 7736
subst 7395 7701 7580 7732 7737
subst 7395 7580 7404 7700 7738
subst 7395 7404 7396 7578 7739
subst 7395 7396 1758 7401 7740
subst 7394 7387 1758 7741 7736
* 3407 1
= 7743 7266
= 1 7390
= 7390 1
* 442 246
* 7747 1758
* 479 223
* 7749 3407
* 1 3407
= 7750 7751
* 479 1
= 7753 7324
spec 66 442 1081
spec 7754 246 7755
refl 7748
law 7757
subst 7752 7747 1758 7756 7758
= 1 7750
* 7749 1
* 479 234
= 7761 7762
* 871 5
* 7764 1
* 871 59
= 7765 7766
all 7767
spec 86 442 1081
spec 7768 246 7769
spec 7763 1758 7770
subst 7760 7748 7388 7771 7758
subst 7746 7748 7207 7759 7772
refl 7388
law 7774
subst 7745 7388 7207 7773 7775
refl 7208
law 7777
subst 7744 7207 7388 7776 7778
subst 7392 1758 7387 7742 7779
* 7240 1
* 2348 7781
* 7393 7753
= 7782 7783
* 2394 59
* 871 1
* 231 7786
= 7785 7787
all 7788
* 226 17
* 7790 59
* 487 70
= 7791 7792
all 7793
all 7794
spec 632 168 1081
spec 7795 442 7796
spec 7789 1773 7797
spec 7784 7249 7798
subst 7386 7389 7208 7780 7799
refl 7270
law 7801
subst 7385 7270 7208 7800 7802
refl 7264
law 7804
subst 7384 7208 7270 7803 7805
subst 7269 7272 7255 7382 7806
+ 7261 1
= 7262 7808
refl 7260
law 7810
subst 7809 7206 7209 1081 7811
subst 7263 7264 7255 7807 7812
+ 7242 1
* 3408 7814
+ 7261 7360
= 7815 7816
* 7230 8
+ 7231 7366
= 7818 7819
all 7820
spec 74 1759 1081
spec 7821 7250 7822
spec 7817 1 7823
subst 7258 7260 7255 7813 7824
mp 7256 7257 7825
intro 7826
mp 7248 7252 7827
intro 7828
mp 7239 1081 7829
intro 7830
gen 7831
mp 7212 7228 7832
intro 7833
dne 7834
mp 7205 1081 7835
intro 7836
gen 7837
mp 7099 7196 7838
intro 7839
dne 7840
mp 7096 1081 7841
intro 7842
gen 7843
mp 218 1081 7844
intro 7845
dne 7846
intro 7847
intro 7848
intro 7849
intro 7850
gen 7851
gen 7852
gen 7853
gen 7854
mp 674 7086 7855
intro 7856
* 5151 69
= 7858 1
* 112 83
* 112 69
* 127 7861
= 7862 1
* 112 5486
* 146 148
= 1 7865
spec 7463 70 7464
refl 628
law 7868
subst 7866 628 7864 7867 7869
= 7862 5027
= 7861 1
* 17 148
= 1 7873
= 7873 1
= 7873 70
refl 5486
law 7877
subst 7876 70 6526 6650 7878
subst 7875 7029 6892 7050 7879
subst 7874 5486 6892 7880 7878
* 17 64
= 7433 1
* 1 69
= 7442 59
refl 7884
law 7886
subst 7885 69 5180 6797 7887
* 6526 5
spec 6642 5 6643
* 70 5
= 7454 6526
refl 7891
law 7893
subst 7892 70 6526 6650 7894
= 1 7454
spec 6625 5 6655
subst 7896 7891 7882 7897 7894
subst 7883 7891 7889 7895 7898
subst 7883 7889 7884 7890 7899
subst 7883 7884 6892 7888 7900
= 7861 570
refl 83
law 7903
subst 7902 59 64 6618 7904
subst 7872 7882 6892 7901 7905
subst 7872 6892 5486 7881 7906
refl 7860
law 7908
subst 7871 83 5486 7907 7909
subst 7863 7864 628 7870 7910
spec 5889 59 5892
subst 7859 7860 628 7911 7912
gen 7913
gen 7914
gen 7915
gen 7916
mp 633 7857 7917
intro 7918
spec 615 1 1081
mp 561 7920 1081
* 17 6523
s 7922
= 514 7923
imp 7924 89
all 7925
imp 7926 89
s 59
* 6 7928
= 7929 619
spec 7925 7928 1081
s 64
* 193 7932
* 1 1
* 1 7934
s 7935
= 7933 7936
subst 2033 5 193 1081 2035
* 6 5
s 7939
* 2017 7940
= 7941 1
+ 7934 7935
+ 7934 7943
+ 7934 7944
+ 1 7945
+ 1 7946
+ 1 7947
+ 51 7948
+ 51 7949
* 193 193
* 193 7951
s 7952
* 6 6
* 6 7954
s 7955
= 1 7956
= 7956 1
+ 7949 51
+ 617 618
+ 617 7960
+ 617 7961
+ 5 7962
+ 5 7963
+ 5 7964
+ 51 7965
+ 7966 51
= 7967 1
+ 7948 51
+ 51 7969
+ 7965 51
+ 51 7971
= 7972 413
= 7971 1
+ 51 7947
+ 1 7975
spec 6018 7947 6020
+ 7947 51
+ 1 7978
+ 7964 51
+ 5 7980
= 7981 8
= 7980 1
+ 51 7946
+ 1 7984
spec 6018 7946 6020
+ 7946 51
+ 1 7987
+ 7963 51
+ 5 7989
= 7990 8
= 7989 1
+ 51 7945
+ 1 7993
spec 6018 7945 6020
+ 7945 51
+ 1 7996
+ 7962 51
+ 5 7998
= 7999 8
= 7998 1
+ 51 7944
+ 7934 8002
+ 617 413
+ 617 1
+ 51 8005
= 8004 8006
+ 6523 8
+ 6523 1
+ 5 8009
= 8008 8010
all 8011
spec 34 7934 1081
spec 8012 51 8013
spec 8007 7944 8014
+ 7944 51
+ 7934 8016
+ 7961 51
+ 617 8018
= 8019 8005
= 8018 1
+ 51 7943
+ 7934 8022
spec 8007 7943 8014
+ 7943 51
+ 7934 8025
+ 7960 51
+ 617 8027
= 8028 8005
= 8027 1
+ 51 7935
+ 7934 8031
spec 8007 7935 8014
+ 7935 51
+ 7934 8034
+ 618 51
+ 617 8036
= 8037 8005
+ 618 1
+ 1 618
= 8039 8040
spec 15 7935 1081
spec 8041 51 8042
refl 8035
law 8044
subst 8038 8034 8031 8043 8045
+ 7960 1
+ 617 8039
= 8047 8048
+ 6523 5
+ 8050 1
= 8051 8008
all 8052
spec 23 7934 1081
spec 8053 7935 8054
spec 8049 51 8055
subst 8030 8035 8032 8046 8056
subst 8030 8032 8022 8033 8057
refl 8026
law 8059
subst 8029 8025 8022 8058 8060
+ 7961 1
+ 617 8047
= 8062 8063
spec 8053 7943 8054
spec 8064 51 8065
subst 8021 8026 8023 8061 8066
subst 8021 8023 8002 8024 8067
refl 8017
law 8069
subst 8020 8016 8002 8068 8070
+ 7962 1
+ 617 8062
= 8072 8073
spec 8053 7944 8054
spec 8074 51 8075
subst 8001 8017 8003 8071 8076
subst 8001 8003 7993 8015 8077
refl 7997
law 8079
subst 8000 7996 7993 8078 8080
+ 7963 1
+ 5 8072
= 8082 8083
spec 22 7945 4461
spec 8084 51 8085
subst 7992 7997 7994 8081 8086
subst 7992 7994 7984 7995 8087
refl 7988
law 8089
subst 7991 7987 7984 8088 8090
+ 7964 1
+ 5 8082
= 8092 8093
spec 22 7946 4461
spec 8094 51 8095
subst 7983 7988 7985 8091 8096
subst 7983 7985 7975 7986 8097
refl 7979
law 8099
subst 7982 7978 7975 8098 8100
+ 7965 1
+ 5 8092
= 8102 8103
spec 22 7947 4461
spec 8104 51 8105
subst 7974 7979 7976 8101 8106
subst 7974 7976 7949 7977 8107
refl 7970
law 8109
subst 7973 7969 7949 8108 8110
+ 7966 1
+ 51 8102
= 8112 8113
spec 6573 7948 6574
spec 8114 51 8115
subst 7968 7970 7950 8111 8116
s 7949
= 1 7967
+ 7949 0
s 8120
+ 7966 0
s 8122
= 8123 193
add0 7949
law 8125
refl 8121
law 8127
subst 8124 8120 7949 8126 8128
addS 7949 0
law 8130
subst 7968 8121 8118 8129 8131
refl 7959
law 8133
subst 8119 7959 8118 8132 8134
= 7956 193
= 7955 1
+ 1 7934
+ 1 8138
+ 51 8139
* 413 8140
+ 5 617
+ 5 8142
+ 51 8143
* 4681 8144
= 8145 1
+ 1 7944
+ 8140 8147
+ 5 7961
+ 8144 8149
= 8150 1
+ 8139 8147
+ 51 8152
+ 8143 8149
+ 51 8154
= 8155 413
= 8154 1
+ 8138 8147
+ 1 8158
+ 8142 8149
+ 5 8160
= 8161 8
= 8160 1
+ 7934 8147
+ 1 8164
+ 617 8149
+ 5 8166
= 8167 8
+ 617 8
+ 5 8005
= 8169 8170
spec 8012 1 8013
spec 8171 7944 8172
refl 8165
law 8174
subst 8168 8164 7946 8173 8175
+ 8142 1
= 8177 8170
spec 22 7934 4461
spec 8178 8147 8179
subst 8163 8165 7947 8176 8180
refl 8159
law 8182
subst 8162 8158 7947 8181 8183
+ 8143 1
+ 5 8177
= 8185 8186
spec 22 8138 4461
spec 8187 8147 8188
subst 8157 8159 7948 8184 8189
refl 8153
law 8191
subst 8156 8152 7948 8190 8192
+ 8144 1
+ 51 8185
= 8194 8195
spec 6573 8139 6574
spec 8196 8147 8197
subst 8151 8153 7949 8193 8198
* 51 8140
* 1 8140
+ 8200 8201
* 51 8144
* 5 8144
+ 8203 8204
= 8205 1
+ 8140 8201
+ 8144 8204
= 8208 8194
= 8204 1
* 1 8139
+ 52 8211
* 5 8143
+ 4513 8213
= 8214 1
+ 1 8211
+ 5 8213
= 8217 8
= 8213 1
* 1 8138
+ 7934 8220
* 5 8142
+ 617 8222
= 8223 8005
* 5 8
+ 617 59
= 8225 8226
spec 73 1 4567
spec 8227 7934 8228
refl 8221
law 8230
subst 8224 8220 7943 8229 8231
spec 8227 8138 8228
subst 8219 8221 7944 8232 8233
refl 8216
law 8235
subst 8218 8211 7944 8234 8236
+ 1 8213
= 8214 8238
refl 8212
law 8240
subst 8239 52 1 4575 8241
subst 8215 8216 8147 8237 8242
spec 4582 8139 4583
subst 8210 8212 8147 8243 8244
refl 8207
law 8246
subst 8209 8201 8147 8245 8247
+ 1 8204
= 8205 8249
= 8203 1
* 51 8139
+ 1090 8252
* 51 8143
+ 1090 8254
= 8255 1
+ 51 8252
+ 51 8254
= 8258 413
= 8254 1
* 51 8138
+ 55 8261
* 51 8142
+ 343 8263
= 8264 1
+ 1 8261
+ 5 8263
= 8267 8
= 8263 1
* 51 7934
+ 55 8270
* 51 617
+ 343 8272
= 8273 1
+ 1 8270
+ 5 8272
= 8276 8
spec 56 7934 1081
refl 8275
law 8279
subst 8277 8270 7934 8278 8280
+ 1 8272
= 8273 8282
refl 8271
law 8284
subst 8283 55 1 5086 8285
subst 8274 8275 8138 8281 8286
spec 5986 1 5987
spec 5985 7934 8288
subst 8269 8271 8138 8287 8289
refl 8266
law 8291
subst 8268 8261 8138 8290 8292
+ 1 8263
= 8264 8294
refl 8262
law 8296
subst 8295 55 1 5086 8297
subst 8265 8266 8139 8293 8298
spec 5985 8138 8288
subst 8260 8262 8139 8299 8300
refl 8257
law 8302
subst 8259 8252 8139 8301 8303
+ 1 8254
= 8255 8305
refl 8253
law 8307
subst 8306 1090 51 1091 8308
subst 8256 8257 8140 8304 8309
spec 6718 8139 6719
subst 8251 8253 8140 8310 8311
refl 8202
law 8313
subst 8250 8200 8140 8312 8314
subst 8206 8207 8148 8248 8315
spec 4685 1 4686
spec 4684 8140 8317
subst 8146 8202 8148 8316 8318
subst 8146 8148 7949 8199 8319
* 413 7951
* 4681 7954
= 8322 4682
= 7954 1
* 413 413
* 4681 4681
= 8326 1
+ 413 8138
spec 6572 8138 7164
* 1 413
+ 6716 8330
* 51 4681
* 5 4681
+ 8332 8333
= 8334 1
+ 413 8330
+ 4681 8333
= 8337 6571
= 8333 1
+ 52 7934
+ 4513 617
+ 1 617
= 8341 8342
refl 8340
law 8344
subst 8343 52 1 4575 8345
spec 4582 1 4583
subst 8339 8340 8138 8346 8347
refl 8336
law 8349
subst 8338 8330 8138 8348 8350
+ 1 8333
= 8334 8352
= 8332 1
+ 1090 343
= 8355 1
+ 51 55
+ 51 343
= 8358 413
refl 8357
law 8360
subst 8359 55 1 5086 8361
+ 1 343
= 8355 8363
refl 6717
law 8365
subst 8364 1090 51 1091 8366
subst 8356 8357 413 8362 8367
spec 6718 1 6719
subst 8354 6717 413 8368 8369
refl 8331
law 8371
subst 8353 6716 413 8370 8372
subst 8335 8336 8328 8351 8373
spec 4684 413 8317
subst 8327 8331 8328 8374 8375
subst 8327 8328 8140 8329 8376
* 413 193
* 4681 6
= 8379 4682
refl 8378
law 8381
subst 8380 193 413 7185 8382
* 1 6
= 7954 8384
refl 7951
law 8386
subst 8385 193 413 7185 8387
subst 8324 8378 8325 8383 8388
subst 8324 8325 8140 8377 8389
refl 8321
law 8391
subst 8323 7951 8140 8390 8392
* 1 7954
= 7955 8394
refl 7952
law 8396
subst 8395 193 413 7185 8397
subst 8137 8321 8141 8393 8398
subst 8137 8141 7949 8320 8399
refl 7953
law 8401
subst 8136 7952 7949 8400 8402
subst 7958 8118 7959 8135 8403
subst 7958 7959 7950 8117 8404
subst 7957 7953 7950 8405 8402
+ 51 413
+ 51 8138
* 8407 8408
+ 51 4681
+ 51 8142
* 8410 8411
= 8412 1
+ 1 8147
+ 51 8414
+ 8408 8415
+ 5 8149
+ 51 8417
+ 8411 8418
= 8419 1
+ 8138 8415
+ 51 8421
+ 8142 8418
+ 51 8423
= 8424 413
= 8423 1
+ 7934 8415
+ 1 8427
+ 617 8418
+ 5 8429
= 8430 8
= 8429 1
+ 7934 8414
+ 51 8433
+ 617 8417
+ 51 8435
= 8436 413
= 8435 1
spec 8171 8147 8172
subst 8438 8165 7947 8176 8439
refl 8434
law 8441
subst 8437 8433 7947 8440 8442
spec 8007 8414 8014
subst 8432 8434 7975 8443 8444
refl 8428
law 8446
subst 8431 8427 7975 8445 8447
spec 8178 8415 8179
subst 8426 8428 7976 8448 8449
subst 8426 7976 7949 7977 8450
refl 8422
law 8452
subst 8425 8421 7949 8451 8453
+ 8411 1
+ 51 8177
= 8455 8456
spec 6573 8138 6574
spec 8457 8415 8458
subst 8420 8422 7950 8454 8459
* 51 8408
* 413 8408
+ 8461 8462
* 51 8411
* 4681 8411
+ 8464 8465
= 8466 1
+ 8408 8462
+ 8411 8465
= 8469 8455
= 8465 1
+ 1 7943
+ 8408 8472
+ 5 7960
+ 8411 8474
= 8475 1
+ 8138 8472
+ 51 8477
+ 8142 8474
+ 51 8479
= 8480 413
= 8479 1
+ 7934 8472
+ 1 8483
+ 617 8474
+ 5 8485
= 8486 8
spec 8171 7943 8172
refl 8484
law 8489
subst 8487 8483 8147 8488 8490
spec 8178 8472 8179
subst 8482 8484 8414 8491 8492
refl 8478
law 8494
subst 8481 8477 8414 8493 8495
spec 8457 8472 8458
subst 8476 8478 8415 8496 8497
* 1 8408
+ 8461 8499
* 5 8411
+ 8464 8501
= 8502 1
+ 8408 8499
+ 8411 8501
= 8505 8455
= 8501 1
+ 52 8220
+ 4513 8222
= 8509 1
+ 1 8220
+ 5 8222
= 8512 8
refl 8511
law 8514
subst 8513 8220 7943 8229 8515
+ 1 8222
= 8509 8517
refl 8508
law 8519
subst 8518 52 1 4575 8520
subst 8510 8511 8472 8516 8521
spec 4582 8138 4583
subst 8507 8508 8472 8522 8523
refl 8504
law 8525
subst 8506 8499 8472 8524 8526
+ 1 8501
= 8502 8528
= 8464 1
+ 1090 8261
+ 1090 8263
= 8532 1
+ 51 8261
+ 51 8263
= 8535 413
refl 8534
law 8537
subst 8536 8261 8138 8290 8538
= 8532 8294
refl 8531
law 8541
subst 8540 1090 51 1091 8542
subst 8533 8534 8408 8539 8543
spec 6718 8138 6719
subst 8530 8531 8408 8544 8545
refl 8500
law 8547
subst 8529 8461 8408 8546 8548
subst 8503 8504 8473 8527 8549
spec 4684 8408 8317
subst 8471 8500 8473 8550 8551
subst 8471 8473 8415 8498 8552
refl 8468
law 8554
subst 8470 8462 8415 8553 8555
+ 1 8465
= 8466 8557
refl 8463
law 8559
subst 8558 8461 8408 8546 8560
subst 8467 8468 8416 8556 8561
* 8410 1
+ 55 4682
= 8563 8564
spec 4685 413 4686
spec 8565 8408 8566
subst 8413 8463 8416 8562 8567
subst 8413 8416 7950 8460 8568
* 193 1
s 8570
* 8407 8571
* 8410 7940
= 8573 8563
= 7940 1
+ 8138 51
+ 8142 51
= 8577 1
+ 51 7934
+ 1 8579
spec 6018 7934 6020
+ 7934 51
+ 1 8582
+ 617 51
+ 5 8584
= 8585 8
= 8005 8342
spec 15 7934 1081
spec 8587 51 8588
refl 8583
law 8590
subst 8586 8582 8579 8589 8591
spec 8178 51 8179
subst 8578 8583 8580 8592 8593
subst 8578 8580 8408 8581 8594
s 8138
= 1 8577
+ 8138 0
s 8598
+ 8142 0
s 8600
= 8601 193
add0 8138
law 8603
refl 8599
law 8605
subst 8602 8598 8138 8604 8606
addS 8138 0
law 8608
subst 8578 8599 8596 8607 8609
refl 8576
law 8611
subst 8597 8576 8596 8610 8612
= 7940 193
= 7939 1
* 413 1
* 4681 5
= 8617 1
+ 55 7934
+ 343 617
= 8620 8342
refl 8619
law 8622
subst 8621 55 1 5086 8623
spec 4684 1 8317
subst 8618 8619 8138 8624 8625
= 7939 64
refl 8570
law 8628
subst 8627 193 413 7185 8629
subst 8615 8616 8138 8626 8630
refl 8571
law 8632
subst 8614 8570 8138 8631 8633
subst 8575 8596 8576 8613 8634
subst 8575 8576 8408 8595 8635
refl 8572
law 8637
subst 8574 8571 8408 8636 8638
* 1 7940
= 7941 8640
s 193
= 2017 1
+ 413 51
+ 4681 51
= 8645 1
+ 51 1266
+ 51 7136
= 8648 413
refl 8647
law 8650
subst 8649 1266 413 7169 8651
spec 6572 51 7164
subst 8646 8647 8407 8652 8653
s 413
= 1 8645
+ 413 0
s 8657
+ 4681 0
s 8659
= 8660 193
add0 413
law 8662
refl 8658
law 8664
subst 8661 8657 413 8663 8665
addS 413 0
law 8667
subst 8646 8658 8655 8666 8668
refl 8644
law 8670
subst 8656 8644 8655 8669 8671
= 2017 193
refl 8642
law 8674
subst 8673 193 413 7185 8675
subst 8643 8655 8644 8672 8676
subst 8643 8644 8407 8654 8677
* 8642 8571
refl 8679
law 8680
subst 8641 8642 8407 8678 8681
subst 7942 8572 8409 8639 8682
subst 7942 8409 7950 8569 8683
subst 7942 7950 7953 8406 8684
subst 7937 193 5 7938 8685
mp 7930 7931 8686
intro 8687
mp 7927 1081 8688
intro 8689
gen 8690
mp 196 7921 8691
intro 8692
dne 8693
intro 8694
gen 8695
mp 625 7919 8696
intro 8697
spec 198 1 1081
= 0 1
imp 8700 89
imp 561 8701
spec 189 0 1081
spec 8702 1 8703
mp 561 8704 1081
subst 6418 1 0 1081 6420
mp 8700 8705 8706
intro 8707
mp 192 8699 8708
intro 8709
gen 8710
mp 616 8698 8711
intro 8712
= 8 246
imp 8714 89
all 8715
imp 8716 89
imp 8717 600
imp 561 8718
all 8719
imp 8720 604
imp 8721 89
imp 8722 89
imp 561 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 612 8728
all 8729
= 8 0
imp 8731 89
all 8732
imp 8733 89
imp 8734 600
imp 561 8735
all 8736
imp 8737 200
imp 8738 89
imp 8739 89
imp 561 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
ind 612
= 59 168
imp 8747 89
all 8748
imp 8749 89
imp 8734 8750
imp 561 8751
all 8752
imp 102 89
imp 8753 8754
imp 8755 89
imp 8756 89
imp 417 8757
imp 8758 89
spec 8743 193 1081
mp 417 1081 7101
= 413 0
imp 8762 89
all 8763
imp 8764 89
spec 181 0 1081
imp 108 561
imp 557 8767
all 8768
spec 125 51 1081
spec 8769 1 8770
spec 8768 0 8771
mp 561 8772 1081
mp 8734 8773 1081
mp 8765 8766 8774
intro 8775
dne 8776
intro 8777
intro 8778
gen 8779
mp 8753 1081 8780
mp 102 8781 3784
intro 8782
mp 8756 8761 8783
intro 8784
mp 8759 8760 8785
intro 8786
mp 8745 8746 8787
= 8 223
imp 8789 89
all 8790
imp 8791 89
imp 8792 600
imp 561 8793
all 8794
imp 817 89
imp 8795 8796
imp 8797 89
imp 8798 89
imp 561 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
* 5 168
= 413 8805
imp 8806 89
all 8807
imp 8808 89
* 17 246
= 59 8810
imp 8811 89
all 8812
imp 8813 89
imp 8717 8814
imp 561 8815
all 8816
= 113 8805
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8817 8822
imp 8823 89
imp 8824 89
imp 8809 8825
imp 8826 89
spec 8802 8384 1081
= 413 168
imp 8829 89
all 8830
imp 8831 89
spec 568 1 1081
spec 567 6 8833
mp 561 8834 1081
spec 417 5 1081
mp 8832 8835 8836
mp 8809 1081 8837
= 1 168
imp 8839 89
= 70 112
imp 8841 89
all 8842
imp 8843 89
= 70 148
imp 8845 89
all 8846
imp 8847 89
imp 8844 8848
spec 581 1 1081
spec 580 5 8850
spec 8849 168 8851
imp 641 689
imp 561 8853
spec 8854 1 1081
mp 561 8855 1081
spec 583 17 6402
spec 209 168 6400
mp 8717 8858 1081
mp 8840 8859 1081
mp 263 8857 8860
mp 596 8856 8861
mp 600 8852 8862
mp 8814 1081 8863
intro 8864
= 64 8805
spec 8812 5 1081
= 6526 8810
subst 6418 1 168 1081 6420
* 1 246
= 251 8870
spec 66 168 1081
spec 8871 5 8872
subst 8868 168 1 8869 8873
mp 8866 8867 8874
intro 8875
mp 8814 1081 8876
intro 8877
mp 8840 8865 8878
intro 8879
dne 8880
intro 8881
intro 8882
gen 8883
mp 8817 1081 8884
= 8 8805
imp 8886 89
all 8887
imp 8888 89
spec 2923 1 2924
spec 3964 8384 8890
mp 121 8891 1081
spec 591 1 1081
spec 590 6 8893
mp 8832 8894 8836
mp 8889 8892 8895
mp 8821 8885 8896
intro 8897
mp 8824 8838 8898
intro 8899
mp 8827 8828 8900
intro 8901
intro 8902
mp 121 1081 1081
intro 8904
intro 8905
mp 605 1081 8906
intro 8907
dne 8908
mp 121 8903 8909
intro 8910
mp 603 1081 1081
intro 8912
intro 8913
mp 605 1081 8914
intro 8915
dne 8916
mp 603 8911 8917
intro 8918
mp 606 1081 1081
intro 8920
intro 8921
mp 608 1081 8922
intro 8923
dne 8924
mp 606 8919 8925
intro 8926
mp 608 1081 3106
intro 8928
dne 8929
mp 561 8927 8930
intro 8931
mp 609 8932 1081
mp 8804 1081 8933
intro 8934
gen 8935
mp 611 1081 8936
intro 8937
dne 8938
intro 8939
gen 8940
mp 8730 8788 8941
gen 8942
mp 614 8713 8943
intro 8944
+ 4516 1
= 8946 69
imp 8947 89
all 8948
imp 8949 89
= 25 4516
imp 8951 89
all 8952
imp 8953 89
= 113 5370
imp 8955 89
all 8956
imp 8957 89
+ 5370 1
= 8959 5
imp 8960 89
all 8961
imp 8962 89
imp 8963 121
imp 8958 8964
spec 3965 4513 3966
spec 8965 59 8966
= 5 4513
imp 1995 121
spec 110 5 1081
spec 8969 4513 8970
= 1 4516
refl 4513
law 8973
subst 8972 4513 5 4539 8974
mp 8968 8971 8975
mp 8954 8967 8976
= 8959 148
imp 8978 89
all 8979
imp 8980 89
imp 561 8981
imp 6209 8982
= 147 5381
imp 8984 89
all 8985
imp 8986 89
imp 108 8987
imp 4015 8988
all 8989
= 2638 112
imp 8991 89
all 8992
imp 8993 89
* 225 17
+ 8995 1
= 8996 148
imp 8997 89
all 8998
imp 8999 89
imp 108 9000
imp 8994 9001
all 9002
all 9003
spec 157 5 1081
spec 9004 5 9005
spec 8990 51 9006
spec 8983 1 9007
mp 3141 9008 3143
mp 561 9009 1081
mp 8950 8977 9010
intro 9011
gen 9012
gen 9013
mp 592 8945 9014
intro 9015
+ 7138 1
= 9017 7136
imp 9018 89
all 9019
imp 9020 89
= 5248 18
imp 9022 89
all 9023
imp 9024 89
imp 9025 3962
all 9026
spec 166 5 1081
spec 9027 1 9028
spec 164 51 9029
= 169 7136
imp 9031 89
all 9032
imp 9033 89
= 9017 168
imp 9035 89
all 9036
imp 9037 89
+ 5533 1
= 9039 246
imp 9040 89
all 9041
imp 9042 89
= 9039 5
imp 9044 89
all 9045
imp 9046 89
imp 1302 9047
imp 9043 9048
+ 4694 1
= 9050 17
imp 9051 89
all 9052
imp 9053 89
= 9050 5
imp 9055 89
all 9056
imp 9057 89
imp 108 9058
imp 9054 9059
all 9060
spec 125 7136 1081
spec 9061 6 9062
spec 9049 1266 9063
= 7136 6
imp 7140 9047
spec 110 7136 1081
spec 9066 6 9067
refl 6
law 9069
subst 8839 6 4681 7157 9070
subst 7140 4681 6 9071 7137
mp 9065 9068 9072
mp 9038 9064 9073
= 7 7136
imp 9075 89
all 9076
imp 9077 89
= 385 168
imp 9079 89
all 9080
imp 9081 89
imp 186 1302
imp 9082 9083
spec 1315 193 1316
spec 9084 1266 9085
mp 173 9086 1081
= 193 1266
imp 7167 186
spec 110 193 1081
spec 9089 1266 9090
subst 7170 1266 413 7169 7183
subst 7167 413 1266 9092 7185
mp 9088 9091 9093
mp 9078 9087 9094
mp 9034 9074 9095
mp 9021 9030 9096
intro 9097
gen 9098
gen 9099
mp 585 9016 9100
intro 9101
= 5027 626
imp 9103 89
all 9104
imp 9105 89
* 112 64
= 9107 69
spec 9104 64 1081
* 127 5180
= 9110 1
* 570 5
* 5381 17
= 9113 6526
refl 9112
law 9115
subst 9114 570 17 1081 9116
= 1 9113
spec 5890 1 5891
spec 5416 5 9119
subst 9118 9112 9107 9120 9116
subst 9111 9112 69 9117 9121
mp 9108 9109 9122
intro 9123
mp 9106 1081 9124
intro 9125
gen 9126
mp 573 1081 9127
intro 9128
dne 9129
intro 9130
gen 9131
gen 9132
gen 9133
mp 582 9102 9134
intro 9135
+ 1090 1
= 9137 69
imp 9138 89
all 9139
imp 9140 89
= 413 1090
imp 9142 89
all 9143
imp 9144 89
= 9137 5
imp 9146 89
all 9147
imp 9148 89
imp 9149 561
imp 9145 9150
spec 8769 1090 8770
spec 9151 59 9152
= 51 1090
= 51 1
imp 9155 561
spec 110 51 1081
spec 9156 1090 9157
= 1 1090
refl 1090
law 9160
subst 9159 1090 51 1091 9161
mp 9154 9158 9162
mp 9145 9153 9163
= 9137 148
imp 9165 89
all 9166
imp 9167 89
imp 561 9168
imp 751 9169
= 4034 5381
imp 9171 89
all 9172
imp 9173 89
imp 108 9174
imp 637 9175
all 9176
spec 4049 5 4050
spec 9177 51 9178
spec 9170 1 9179
mp 557 9180 1081
mp 561 9181 1081
mp 9141 9164 9182
intro 9183
intro 9184
gen 9185
gen 9186
mp 569 9136 9187
intro 9188
= 224 1353
imp 9190 89
all 9191
imp 9192 89
+ 1358 127
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 1347 9202
imp 9203 89
imp 9204 89
imp 357 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 385 1353
imp 9214 89
all 9215
imp 9216 89
+ 1358 112
= 17 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
imp 9225 89
imp 1347 9226
imp 9227 89
imp 9228 89
imp 357 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 104
imp 9213 9238
all 9239
all 9240
imp 552 9241
all 9242
= 224 344
imp 9244 89
all 9245
imp 9246 89
+ 349 127
= 17 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9247 9253
imp 9254 89
imp 9255 89
imp 384 9256
imp 9257 89
imp 9258 89
imp 357 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 409 104
imp 9267 9268
all 9269
all 9270
ind 552
spec 411 1 1081
mp 409 9273 1081
subst 6418 1 51 9274 6420
spec 411 5 1081
mp 9267 9276 1081
subst 1995 51 1 9275 9277
intro 9278
intro 9279
gen 9280
gen 9281
mp 9271 9272 9282
imp 1681 381
all 9284
all 9285
= 385 2743
imp 9287 89
all 9288
imp 9289 89
+ 2748 112
= 17 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
imp 9298 89
imp 9286 9299
imp 9300 89
imp 9301 89
imp 357 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
= 17 251
imp 9311 89
imp 9310 9312
imp 9313 89
imp 9314 89
all 9315
= 385 1392
imp 9317 89
all 9318
imp 9319 89
+ 1397 112
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
imp 1386 9329
imp 9330 89
imp 9331 89
imp 357 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 2958 381
all 9341
all 9342
= 385 2941
imp 9344 89
all 9345
imp 9346 89
+ 2946 112
= 17 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9347 9353
imp 9354 89
imp 9355 89
imp 9343 9356
imp 9357 89
imp 9358 89
imp 357 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
= 5 234
imp 9368 89
imp 9367 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9340 9374
spec 523 17 1081
spec 9375 5 9376
mp 9213 9377 1081
= 17 234
imp 9379 89
imp 9367 9380
imp 9381 89
imp 9382 89
all 9383
= 224 1392
imp 9385 89
all 9386
imp 9387 89
+ 1397 127
= 17 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9388 9394
imp 9395 89
imp 9396 89
imp 1386 9397
imp 9398 89
imp 9399 89
imp 357 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 1458 89
imp 1506 9409
imp 9410 89
imp 9411 89
imp 357 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 1793 381
all 9421
all 9422
* 1379 5
s 9424
= 385 9425
imp 9426 89
all 9427
imp 9428 89
* 1 9425
+ 9430 112
= 17 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9429 9436
imp 9437 89
imp 9438 89
imp 9423 9439
imp 9440 89
imp 9441 89
imp 357 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
= 5 7313
imp 9451 89
imp 9450 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9420 9457
spec 523 112 1081
spec 9458 5 9459
mp 9408 9460 1081
= 112 17
= 7790 1
mp 9379 1081 1081
intro 9464
intro 9465
mp 9381 1081 9466
intro 9467
dne 9468
subst 4329 17 234 9469 4336
= 7790 7313
= 224 2941
imp 9472 89
all 9473
imp 9474 89
+ 2946 127
= 17 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 9483 89
imp 9343 9484
imp 9485 89
imp 9486 89
imp 357 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
= 2741 9425
imp 9496 89
all 9497
imp 9498 89
+ 9430 225
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9507 89
imp 9423 9508
imp 9509 89
imp 9510 89
imp 357 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9450 1995
imp 9519 9520
= 169 1816
imp 9522 89
all 9523
imp 9524 89
imp 9525 381
all 9526
all 9527
= 224 2038
imp 9529 89
all 9530
imp 9531 89
* 1 2038
+ 9533 127
= 17 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9532 9539
imp 9540 89
imp 9541 89
imp 9528 9542
imp 9543 89
imp 9544 89
imp 357 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
= 385 2038
imp 9554 89
all 9555
imp 9556 89
+ 9533 112
= 17 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 89
imp 9528 9566
imp 9567 89
imp 9568 89
imp 357 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 104
imp 9553 9578
all 9579
spec 9580 5 1081
spec 9521 1 9581
= 112 231
imp 9583 89
imp 9495 9584
mp 9495 1081 1081
intro 9586
intro 9587
mp 9585 1081 9588
intro 9589
dne 9590
mp 9495 9582 9591
mp 9367 1081 1081
intro 9593
intro 9594
mp 9381 1081 9595
intro 9596
dne 9597
mp 9367 9592 9598
refl 231
law 9600
subst 9471 5 1 9599 9601
subst 9463 234 17 9470 9602
mp 9583 1081 1081
intro 9604
intro 9605
mp 9585 1081 9606
intro 9607
dne 9608
subst 3614 231 17 9603 9609
mp 9462 1081 9610
intro 9611
gen 9612
mp 9384 9461 9613
intro 9614
dne 9615
mp 37 1081 9616
intro 9617
gen 9618
mp 9316 9378 9619
intro 9620
dne 9621
intro 9622
intro 9623
gen 9624
gen 9625
intro 9626
gen 9627
mp 9243 9283 9628
mp 553 9189 9629
intro 9630
imp 9316 89
= 112 234
imp 9633 89
imp 9367 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
s 7790
= 7 9640
imp 9641 89
all 9642
imp 9643 89
* 1 9640
+ 9645 5
= 112 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9644 9651
imp 9652 89
imp 9653 89
all 9654
imp 1587 89
all 9656
imp 9657 89
all 9658
spec 440 5 1081
spec 9659 1 9660
spec 438 112 9661
= 127 7313
imp 9663 89
imp 9450 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
spec 9667 1 1081
= 127 350
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 348 9675
imp 9676 89
= 442 285
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 283 9682
imp 9683 89
= 442 373
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 371 9689
imp 9690 89
imp 9684 9691
imp 1681 9692
all 9693
all 9694
= 169 2743
imp 9696 89
all 9697
imp 9698 89
+ 2748 17
= 127 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9699 9705
imp 9706 89
imp 9707 89
imp 9695 9708
imp 9709 89
imp 9710 89
imp 9677 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
spec 9365 17 1081
= 342 1654
imp 9718 89
all 9719
imp 9720 89
+ 1659 51
= 112 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9721 9727
imp 9728 89
* 365 127
s 9730
= 364 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 362
= 225 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
imp 928 9744
imp 483 9745
all 9746
all 9747
imp 9748 9654
imp 9749 89
imp 9750 89
imp 9729 9751
imp 9752 89
spec 9714 5 1081
mp 9729 1081 1081
= 385 1379
imp 9756 89
all 9757
imp 9758 89
* 1702 225
s 9760
= 1775 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 1773
= 442 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
imp 2433 9774
imp 9759 9775
* 365 442
s 9777
= 364 9778
imp 9779 89
all 9780
imp 9781 89
* 1 9778
+ 9783 362
= 479 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9782 9789
imp 9790 89
imp 784 9791
imp 1463 9792
all 9793
spec 9794 5 1081
spec 9776 1 9795
= 2665 1340
imp 9797 89
all 9798
imp 9799 89
imp 2685 1302
imp 2985 9801
spec 1315 442 1316
spec 9802 443 9803
mp 483 9804 1081
spec 102 442 1081
mp 9800 9805 9806
mp 1344 9796 9807
mp 928 9808 1081
intro 9809
intro 9810
gen 9811
gen 9812
mp 9748 1081 9813
mp 9653 9814 1081
intro 9815
mp 9750 9755 9816
intro 9817
mp 9753 9754 9818
intro 9819
mp 9716 9717 9820
intro 9821
mp 9367 1081 9822
+ 488 1
* 1351 17
s 9825
= 9824 9826
imp 9827 89
all 9828
imp 9829 89
* 1 9826
+ 9831 487
= 112 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9830 9837
imp 9838 89
= 224 9826
imp 9840 89
all 9841
imp 9842 89
+ 9831 127
= 112 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9843 9849
imp 9850 89
* 1390 112
s 9852
= 2741 9853
imp 9854 89
all 9855
imp 9856 89
* 1 9853
+ 9858 225
= 127 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9857 9864
imp 9865 89
= 7 9853
imp 9867 89
all 9868
imp 9869 89
+ 9858 5
= 127 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 3614
imp 9866 9879
* 1443 127
s 9881
= 169 9882
imp 9883 89
all 9884
imp 9885 89
* 1 9882
+ 9887 17
= 225 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9886 9893
imp 9894 89
= 7 9882
imp 9896 89
all 9897
imp 9898 89
+ 9887 5
= 225 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 9899 9905
imp 9906 89
imp 9907 104
imp 9895 9908
all 9909
imp 2433 104
imp 2421 9911
all 9912
all 9913
= 479 314
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 312 9919
imp 9920 89
= 479 326
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 325 9926
imp 9927 89
imp 9928 104
imp 9921 9929
all 9930
all 9931
all 9932
spec 339 17 1081
spec 9933 5 9934
spec 9914 223 9935
spec 9910 112 9936
spec 9880 234 9937
mp 9851 9938 1081
= 2741 226
imp 9940 89
all 9941
imp 9942 89
= 2939 443
imp 9944 89
all 9945
imp 9946 89
* 443 112
s 9948
= 7 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 5
= 127 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
+ 2743 1
= 9963 9853
imp 9964 89
all 9965
imp 9966 89
+ 9858 2742
= 127 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
imp 9962 9975
imp 9947 9976
imp 1344 9745
all 9978
spec 9979 127 1081
spec 9977 1 9980
spec 92 223 1081
mp 9943 9981 9982
mp 9653 9983 1081
mp 9839 9939 9984
mp 9633 9823 9985
intro 9986
mp 9636 9670 9987
intro 9988
mp 9669 1081 9989
intro 9990
gen 9991
mp 9655 9662 9992
intro 9993
dne 9994
intro 9995
mp 466 1081 1081
intro 9997
intro 9998
mp 468 1081 9999
intro 10000
dne 10001
mp 466 9996 10002
intro 10003
mp 450 1081 1081
intro 10005
intro 10006
mp 468 1081 10007
intro 10008
dne 10009
mp 450 10004 10010
intro 10011
mp 469 1081 1081
intro 10013
intro 10014
mp 471 1081 10015
intro 10016
dne 10017
mp 469 10012 10018
intro 10019
mp 471 1081 2324
intro 10021
dne 10022
mp 357 10020 10023
intro 10024
mp 472 10025 1081
mp 9639 1081 10026
intro 10027
gen 10028
mp 474 1081 10029
intro 10030
dne 10031
mp 9632 1081 10032
intro 10033
gen 10034
mp 477 1081 10035
intro 10036
dne 10037
intro 10038
gen 10039
gen 10040
mp 524 9631 10041
intro 10042
imp 301 89
all 10044
+ 728 5
= 10046 17
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 325 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
* 193 5
spec 429 10057 1081
spec 10056 17 10058
imp 333 89
all 10060
imp 10061 89
spec 10060 1 1081
= 10046 225
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 325 10068
imp 10069 89
imp 10070 333
* 654 1
+ 10072 5
= 10073 442
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 1421 10078
imp 10079 89
imp 10080 1430
all 10081
= 294 479
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 283 10087
imp 10088 89
= 479 285
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 283 10094
imp 10095 89
imp 10089 10096
all 10097
all 10098
spec 434 112 1081
spec 10099 17 10100
spec 10082 5 10101
spec 10071 1 10102
mp 301 10103 1081
mp 292 10063 10104
intro 10105
mp 10062 1081 10106
intro 10107
gen 10108
mp 10045 10059 10109
intro 10110
dne 10111
gen 10112
gen 10113
gen 10114
mp 441 10043 10115
intro 10116
mp 283 1081 1081
intro 10118
intro 10119
mp 300 1081 10120
intro 10121
dne 10122
mp 283 1081 10123
mp 298 1081 1081
intro 10125
intro 10126
mp 300 1081 10127
intro 10128
dne 10129
spec 316 1 1081
= 225 1
+ 3899 17
= 10133 42
= 728 313
spec 66 279 1081
spec 10135 1 10136
refl 294
law 10138
subst 10134 293 284 10137 10139
= 1 10133
subst 10141 294 127 1081 10139
subst 10132 294 285 10140 10142
mp 286 10131 10143
intro 10144
mp 318 1081 10145
intro 10146
gen 10147
mp 297 10130 10148
intro 10149
dne 10150
mp 289 10124 10151
intro 10152
intro 10153
gen 10154
gen 10155
gen 10156
gen 10157
mp 435 10117 10158
intro 10159
= 264 168
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 263 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 428 10170
all 10171
= 7 168
imp 10173 89
all 10174
imp 10175 89
+ 514 5
= 10177 0
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10176 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
ind 428
+ 58 0
= 10189 0
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 417 10194
imp 10195 89
spec 10185 0 1081
* 193 0
+ 10198 0
= 10199 0
spec 10191 0 1081
* 6 0
+ 10202 0
= 10203 1
mul0 193
law 10205
add0 10198
law 10207
subst 10204 10198 0 10206 10208
mp 10200 10201 10209
intro 10210
mp 10193 8761 10211
intro 10212
mp 10196 10197 10213
intro 10214
mp 10187 10188 10215
+ 234 5
= 10217 246
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 6187 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
mp 422 1081 1081
intro 10228
intro 10229
mp 424 1081 10230
intro 10231
dne 10232
+ 7313 5
= 10234 223
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 6278 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
= 6 246
imp 10245 89
= 1697 223
imp 10247 89
all 10248
imp 10249 89
+ 234 168
= 10251 246
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
spec 10242 6 1081
imp 7135 89
= 1703 5
imp 10261 89
all 10262
imp 10263 89
imp 10260 10264
imp 1302 10265
spec 210 6 1081
spec 10266 246 10267
mp 3149 10268 1081
mp 10246 10269 1081
mp 10250 1081 10270
+ 251 6
= 10272 168
spec 10253 1 1081
+ 231 168
= 10275 1
s 264
+ 231 17
s 10278
= 10279 193
refl 10277
law 10281
subst 10280 264 17 1081 10282
addS 251 5
law 10284
subst 10276 10277 168 10283 10285
mp 10273 10274 10286
intro 10287
mp 10255 10271 10288
intro 10289
mp 10258 10259 10290
intro 10291
mp 10244 1081 10292
intro 10293
+ 234 0
= 10295 246
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 4023 10300
imp 10301 89
spec 10242 0 1081
spec 417 112 1081
mp 4023 1081 10304
* 246 193
+ 10306 0
= 10307 168
spec 10297 193 1081
* 223 6
+ 10310 0
= 10311 1
+ 251 246
+ 231 223
= 10314 1
+ 64 1
+ 64 168
= 10316 10317
= 1 223
subst 8839 6 246 1081 9070
refl 246
law 10321
subst 10319 246 6 10320 10322
+ 58 6
refl 10324
law 10325
subst 10318 6 246 10323 10326
subst 10315 10272 168 10286 10327
mulS 246 1
law 10329
add0 10306
law 10331
subst 10312 10306 10313 10330 10332
subst 10312 10313 168 10328 10333
mp 10308 10309 10334
intro 10335
mp 10299 10305 10336
intro 10337
mp 10302 10303 10338
intro 10339
mp 10244 1081 10340
intro 10341
mp 10246 10294 10342
intro 10343
dne 10344
mp 10244 1081 10345
intro 10346
gen 10347
mp 421 10233 10348
intro 10349
dne 10350
intro 10351
mp 263 1081 1081
intro 10353
intro 10354
mp 424 1081 10355
intro 10356
dne 10357
mp 263 10352 10358
mp 10227 1081 10359
intro 10360
gen 10361
mp 427 1081 10362
intro 10363
dne 10364
intro 10365
gen 10366
mp 10172 10216 10367
gen 10368
mp 430 10160 10369
intro 10370
imp 97 417
spec 175 0 1081
spec 10372 1 10373
mp 97 10374 6169
gen 10375
mp 418 10371 10376
intro 10377
= 5 51
= 17 51
= 224 1654
imp 10381 89
all 10382
imp 10383 89
+ 1659 127
= 112 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10384 10390
imp 10391 89
= 112 1
imp 1667 10393
imp 10392 10394
= 169 1093
imp 10396 89
all 10397
imp 10398 89
+ 1621 17
= 127 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10399 10405
imp 10406 89
= 7 1093
imp 10408 89
all 10409
imp 10410 89
+ 1621 5
= 127 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 104
imp 10407 10420
all 10421
= 442 314
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 312 10427
imp 10428 89
= 442 326
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 325 10434
imp 10435 89
imp 10436 104
imp 10429 10437
all 10438
all 10439
all 10440
spec 339 5 1081
spec 10441 1 10442
spec 337 0 10443
spec 10422 17 10444
spec 10395 51 10445
mp 397 10446 1081
mp 357 10447 1081
intro 10448
mp 397 1081 1081
intro 10450
intro 10451
mp 399 1081 10452
intro 10453
dne 10454
mp 397 10449 10455
intro 10456
mp 384 1081 1081
intro 10458
intro 10459
mp 399 1081 10460
intro 10461
dne 10462
mp 384 10457 10463
intro 10464
mp 400 1081 1081
intro 10466
intro 10467
mp 402 1081 10468
intro 10469
dne 10470
mp 400 10465 10471
intro 10472
mp 402 1081 2324
intro 10474
dne 10475
mp 357 10473 10476
intro 10477
mp 403 10478 1081
mp 10380 1081 10479
intro 10480
gen 10481
mp 405 1081 10482
intro 10483
dne 10484
mp 10379 1081 10485
intro 10486
gen 10487
mp 408 1081 10488
intro 10489
dne 10490
intro 10491
gen 10492
mp 412 10378 10493
intro 10494
+ 728 17
= 10496 225
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 312 10501
imp 10502 89
+ 4076 112
= 10504 442
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 3880 10509
imp 10510 89
= 7 3222
imp 10512 89
all 10513
imp 10514 89
+ 4076 5
= 10516 442
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
imp 10523 1995
imp 10511 10524
+ 4088 17
= 10526 479
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 3261 10531
imp 10532 89
= 7 3257
imp 10534 89
all 10535
imp 10536 89
+ 4088 5
= 10538 479
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10537 10543
imp 10544 89
imp 10545 104
imp 10533 10546
all 10547
= 252 871
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 250 10553
imp 10554 89
= 264 871
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 263 10560
imp 10561 89
imp 10562 104
imp 10555 10563
all 10564
all 10565
spec 276 127 1081
spec 10566 278 10567
spec 10548 5 10568
spec 10525 1 10569
+ 3227 5
= 442 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10515 10576
imp 10577 89
imp 10578 10523
+ 4110 5
= 10580 479
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 775 10585
imp 10586 89
imp 784 10587
all 10588
= 871 285
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 283 10594
imp 10595 89
= 294 871
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 283 10601
imp 10602 89
imp 10596 10603
all 10604
all 10605
spec 305 127 1081
spec 10606 112 10607
spec 10589 17 10608
spec 10579 5 10609
mp 321 10610 1081
mp 10503 10570 10611
spec 10579 1 10609
mp 333 10613 1081
mp 10070 10612 10614
intro 10615
intro 10616
gen 10617
gen 10618
gen 10619
gen 10620
gen 10621
mp 340 10495 10622
intro 10623
mp 291 1081 10120
intro 10625
dne 10626
mp 283 1081 10627
spec 10498 1 1081
= 10133 1
subst 10630 285 127 3817 10140
mp 295 10629 10631
intro 10632
mp 10500 1081 10633
intro 10634
gen 10635
mp 288 3807 10636
intro 10637
dne 10638
mp 298 10628 10639
intro 10640
intro 10641
gen 10642
gen 10643
gen 10644
gen 10645
mp 306 10624 10646
intro 10647
imp 236 89
all 10649
= 232 10278
= 4465 2930
= 127 112
imp 10652 10653
= 4695 13
= 225 5
imp 10655 10656
all 10657
spec 46 112 1081
spec 10658 17 10659
spec 10654 231 10660
+ 7790 127
= 10662 1
= 442 1
+ 7313 112
+ 7790 112
= 10665 10666
imp 596 1995
imp 121 10668
spec 214 5 1081
spec 10669 1 10670
= 385 226
imp 10672 89
all 10673
imp 10674 89
= 224 443
imp 10676 89
all 10677
imp 10678 89
+ 487 112
= 10680 442
+ 7313 127
= 10682 442
imp 10683 204
imp 10681 10684
imp 10679 10685
= 2741 1340
imp 10687 89
all 10688
imp 10689 89
+ 2742 127
= 10691 479
* 443 1
+ 10693 225
= 10694 479
imp 10695 204
imp 10692 10696
imp 10690 10697
all 10698
= 2939 1379
imp 10700 89
all 10701
imp 10702 89
+ 2940 225
= 10704 871
* 1340 1
+ 10706 17
= 10707 871
imp 10708 204
imp 10705 10709
imp 10703 10710
all 10711
all 10712
= 224 1459
imp 10714 89
all 10715
imp 10716 89
+ 9424 112
= 10718 904
* 1379 1
+ 10720 17
= 10721 904
imp 10722 204
imp 10719 10723
imp 10717 10724
all 10725
all 10726
all 10727
= 232 1534
= 235 1534
imp 10730 204
imp 10729 10731
imp 230 10732
all 10733
all 10734
all 10735
all 10736
spec 244 225 1081
spec 10737 127 10738
spec 10728 17 10739
spec 10713 112 10740
spec 10699 1 10741
spec 10686 5 10742
mp 10675 10743 1081
mp 236 10744 1081
mp 233 10745 1081
mp 108 10671 10746
= 2741 443
imp 10748 89
all 10749
imp 10750 89
= 10662 442
= 10665 442
imp 10753 596
imp 10752 10754
imp 10751 10755
= 2939 1340
imp 10757 89
all 10758
imp 10759 89
+ 2742 225
= 10761 479
+ 10693 127
= 10763 479
imp 10764 204
imp 10762 10765
imp 10760 10766
all 10767
= 2071 1379
imp 10769 89
all 10770
imp 10771 89
+ 2940 442
= 10773 871
imp 10774 10709
imp 10772 10775
all 10776
all 10777
spec 10728 112 10739
spec 10778 17 10779
spec 10768 5 10780
spec 10756 1 10781
mp 230 10782 1081
mp 233 10783 1081
mp 236 10784 1081
mp 204 10747 10785
subst 2033 5 1 10786 2035
subst 6418 1 5 10787 6420
refl 10278
law 10789
subst 10667 5 1 10788 10790
= 1 10680
refl 235
law 10793
subst 10792 235 225 1081 10794
subst 10664 235 10278 10791 10795
subst 10663 225 10278 10796 1081
mp 10651 10661 10797
mp 9462 1081 10798
intro 10799
gen 10800
mp 10650 1081 10801
intro 10802
dne 10803
mp 37 1081 10804
intro 10805
gen 10806
mp 255 1081 10807
intro 10808
dne 10809
intro 10810
mp 268 1081 1081
intro 10812
intro 10813
mp 270 1081 10814
intro 10815
dne 10816
mp 268 10811 10817
intro 10818
mp 270 1081 10355
intro 10820
dne 10821
mp 263 10819 10822
intro 10823
mp 271 10824 1081
intro 10825
mp 256 1081 1081
intro 10827
intro 10828
mp 258 1081 10829
intro 10830
dne 10831
mp 256 10826 10832
intro 10833
mp 250 1081 1081
intro 10835
intro 10836
mp 258 1081 10837
intro 10838
dne 10839
mp 250 10834 10840
intro 10841
mp 259 10842 1081
intro 10843
intro 10844
gen 10845
gen 10846
gen 10847
gen 10848
mp 277 10648 10849
intro 10850
s 10662
+ 10852 1
= 10853 10662
imp 10854 89
all 10855
imp 10856 89
spec 181 232 1081
+ 10680 1
= 10859 10662
imp 10860 89
all 10861
imp 10862 89
= 10853 10680
imp 10864 89
all 10865
imp 10866 89
+ 9948 225
s 10868
+ 10869 1
* 443 17
+ 10871 127
= 10870 10872
imp 10873 89
all 10874
imp 10875 89
+ 10872 1
= 10877 5
imp 10878 89
all 10879
imp 10880 89
= 10870 5
imp 10882 89
all 10883
imp 10884 89
imp 10881 10885
imp 10876 10886
* 1340 127
+ 10888 442
s 10889
+ 10890 1
= 10891 17
imp 10892 89
all 10893
imp 10894 89
= 10891 5
imp 10896 89
all 10897
imp 10898 89
imp 108 10899
imp 10895 10900
all 10901
s 232
spec 125 10903 1081
spec 10902 235 10904
spec 10887 232 10905
+ 7790 226
+ 10907 1
= 10908 10680
imp 10909 89
all 10910
imp 10911 89
= 10853 10907
imp 10913 89
all 10914
imp 10915 89
+ 9948 443
= 10870 10917
imp 10918 89
all 10919
imp 10920 89
+ 10917 1
= 10922 5
imp 10923 89
all 10924
imp 10925 89
imp 10926 10885
imp 10921 10927
spec 10902 10314 10904
spec 10928 235 10929
+ 7790 223
+ 10931 1
= 10932 10907
imp 10933 89
all 10934
imp 10935 89
= 10853 10931
imp 10937 89
all 10938
imp 10939 89
+ 9948 226
= 10870 10941
imp 10942 89
all 10943
imp 10944 89
+ 10941 1
= 10946 5
imp 10947 89
all 10948
imp 10949 89
imp 10950 10885
imp 10945 10951
+ 231 246
spec 10902 10953 10904
spec 10952 10314 10954
= 10903 10953
= 10852 1
imp 10957 10885
spec 110 10903 1081
spec 10958 10953 10959
= 1 10931
addS 231 112
law 10962
refl 10953
law 10964
subst 10961 10953 10903 10963 10965
mp 10956 10960 10966
mp 10940 10955 10967
+ 7790 1
= 10969 7790
imp 10970 89
all 10971
imp 10972 89
+ 9948 1
= 10974 9948
imp 10975 89
all 10976
imp 10977 89
= 2741 5
imp 10979 89
all 10980
imp 10981 89
+ 9948 5
= 10946 10983
imp 10984 89
all 10985
imp 10986 89
imp 10982 10987
imp 10978 10988
+ 10888 1
= 10990 10888
imp 10991 89
all 10992
imp 10993 89
+ 10888 17
+ 10995 1
+ 10888 5
= 10996 10997
imp 10998 89
all 10999
imp 11000 89
imp 108 11001
imp 10994 11002
all 11003
+ 2185 1
= 11005 112
imp 11006 89
all 11007
imp 11008 89
+ 2185 17
+ 11010 1
= 11011 135
imp 11012 89
all 11013
imp 11014 89
imp 108 11015
imp 11009 11016
all 11017
all 11018
spec 144 231 1081
spec 11019 231 11020
spec 11004 246 11021
spec 10989 223 11022
spec 92 231 1081
mp 10973 11023 11024
mp 230 11025 1081
mp 10936 10968 11026
mp 10916 10930 11027
+ 487 1
= 11029 10680
imp 11030 89
all 11031
imp 11032 89
= 10908 487
imp 11034 89
all 11035
imp 11036 89
= 10922 10871
imp 11038 89
all 11039
imp 11040 89
+ 10871 1
= 11042 5
imp 11043 89
all 11044
imp 11045 89
imp 11046 10926
imp 11041 11047
+ 10888 1340
+ 11049 1
= 11050 17
imp 11051 89
all 11052
imp 11053 89
= 11050 5
imp 11055 89
all 11056
imp 11057 89
imp 108 11058
imp 11054 11059
all 11060
spec 125 10314 1081
spec 11061 234 11062
spec 11048 235 11063
* 226 168
+ 11065 1
= 11066 487
imp 11067 89
all 11068
imp 11069 89
= 10908 11065
imp 11071 89
all 11072
imp 11073 89
* 443 246
= 10922 11075
imp 11076 89
all 11077
imp 11078 89
+ 11075 1
= 11080 5
imp 11081 89
all 11082
imp 11083 89
imp 11084 10926
imp 11079 11085
spec 11061 10310 11062
spec 11086 234 11087
= 10314 10310
= 10907 1
imp 11090 10926
spec 110 10314 1081
spec 11091 10310 11092
= 1 11065
mulS 223 5
law 11095
refl 10310
law 11097
subst 11094 10310 10314 11096 11098
mp 11089 11093 11099
mp 11074 11088 11100
= 11080 2742
imp 11102 89
all 11103
imp 11104 89
imp 1302 11105
imp 9947 11106
= 2071 1340
imp 11108 89
all 11109
imp 11110 89
* 1340 17
+ 11112 1
= 11113 2940
imp 11114 89
all 11115
imp 11116 89
imp 108 11117
imp 11111 11118
all 11119
= 2084 112
imp 11121 89
all 11122
imp 11123 89
* 1379 17
+ 11125 1
= 11126 148
imp 11127 89
all 11128
imp 11129 89
imp 108 11130
imp 11124 11131
all 11132
all 11133
spec 157 223 1081
spec 11134 223 11135
spec 11120 6 11136
spec 11107 1 11137
mp 9943 11138 9982
mp 186 11139 1081
mp 11070 11101 11140
mp 11037 11064 11141
= 235 235
spec 11031 17 1081
mp 11143 11144 10794
intro 11145
mp 11033 11142 11146
mp 10912 11028 11147
mp 10867 10906 11148
= 235 232
= 10680 1
imp 11151 10881
spec 110 235 1081
spec 11152 232 11153
= 1 10662
refl 232
law 11156
subst 11155 232 225 1081 11157
subst 11151 225 232 11158 1081
mp 11150 11154 11159
mp 10863 11149 11160
mp 10857 10858 11161
intro 11162
imp 204 89
spec 221 1 1081
spec 220 5 11165
mp 11164 11166 1081
mp 186 11163 11167
intro 11168
dne 11169
intro 11170
intro 11171
intro 11172
gen 11173
gen 11174
gen 11175
gen 11176
gen 11177
gen 11178
mp 245 10851 11179
intro 11180
imp 6418 89
spec 209 5 6400
imp 604 596
spec 206 5 1081
spec 11184 1 11185
mp 200 11186 1081
mp 204 11183 11187
spec 8969 1 8970
subst 6418 1 5 1081 6420
mp 104 11189 11190
mp 108 1081 11191
intro 11192
mp 11182 11188 11193
intro 11194
gen 11195
gen 11196
mp 222 11181 11197
intro 11198
spec 1315 1 1316
spec 6163 5 11200
spec 1998 1 1999
mp 108 11202 1081
mp 187 11203 1081
mp 186 11201 11204
mp 204 11205 1081
mp 1289 1290 11206
intro 11207
dne 11208
intro 11209
intro 11210
gen 11211
gen 11212
mp 215 11199 11213
intro 11214
mp 192 8699 1081
= 224 112
imp 11217 89
all 11218
imp 11219 89
spec 11218 1 1081
+ 223 5
= 11222 1
= 1 133
refl 135
law 11225
subst 11224 135 17 1081 11226
subst 4329 17 135 11227 4336
= 11222 128
+ 51 2930
+ 112 193
+ 127 6
= 1 11232
= 11232 1
+ 112 413
+ 127 4681
= 11236 1
+ 51 113
+ 51 2728
= 11239 413
spec 4920 1 4921
refl 11238
law 11242
subst 11240 113 2930 11241 11243
+ 127 413
+ 51 128
= 11245 11246
spec 4932 51 4933
spec 11247 1 11248
subst 11237 11238 11230 11244 11249
= 11232 128
refl 11231
law 11252
subst 11251 193 413 7185 11253
subst 11234 11235 11230 11250 11254
subst 11233 11231 11230 11255 11253
+ 5325 1
+ 4662 5
= 11258 1
+ 4662 1
= 11260 11246
spec 6573 112 6574
spec 11261 1 11262
subst 11259 11238 11230 11244 11263
= 11222 13
refl 385
law 11266
subst 11265 246 5325 5551 11267
subst 11223 11257 11230 11264 11268
subst 11223 11230 11231 11256 11269
subst 11229 193 5 7938 11270
subst 11223 135 17 11228 11271
mp 6158 11221 11272
intro 11273
mp 11220 1081 11274
intro 11275
gen 11276
mp 196 11216 11277
intro 11278
dne 11279
mp 6161 1081 11280
intro 11281
= 112 113
= 1 5537
refl 7143
law 11285
subst 11284 7143 17 7555 11286
subst 11283 0 1 8706 11287
subst 10393 25 5 1081 11288
mp 37 1081 11289
intro 11290
dne 11291
mp 6161 1081 11292
intro 11293
mp 192 11282 11294
intro 11295
dne 11296
mp 6161 1081 11297
intro 11298
gen 11299
mp 107 1081 11300
intro 11301
dne 11302
intro 11303
intro 11304
gen 11305
gen 11306
mp 211 11215 11307
intro 11308
imp 186 89
= 8 168
imp 11311 89
all 11312
imp 11313 89
imp 11310 11314
all 11315
imp 206 11316
all 11317
imp 97 89
imp 11319 8734
all 11320
ind 206
mp 97 1081 6169
intro 11323
dne 11324
intro 11325
gen 11326
mp 11321 11322 11327
= 25 246
imp 11329 89
all 11330
imp 11331 89
spec 175 1 1081
spec 174 17 11333
imp 8796 641
spec 11335 1 1081
= 224 6
imp 11337 89
all 11338
imp 11339 89
imp 817 11340
spec 175 17 1081
spec 11341 1 11342
mp 121 11343 1081
subst 1312 193 5 7938 11344
mp 6161 1081 11345
intro 11346
mp 604 11336 11347
mp 596 11334 11348
subst 8792 193 5 7938 11349
mp 11332 1081 11350
intro 11351
gen 11352
mp 196 11216 11353
intro 11354
dne 11355
mp 11314 1081 11356
intro 11357
spec 97 6 1081
subst 8717 0 1 8706 11359
mp 11314 1081 11360
intro 11361
mp 192 11358 11362
intro 11363
dne 11364
intro 11365
gen 11366
intro 11367
gen 11368
mp 11318 11328 11369
mp 207 11309 11370
intro 11371
= 193 0
imp 11373 89
= 6 193
imp 11375 89
all 11376
imp 11377 89
imp 11374 11378
imp 198 11379
all 11380
= 0 0
imp 11382 89
= 0 193
imp 11384 89
all 11385
imp 11386 89
imp 11383 11387
ind 198
refl 0
law 11390
mp 11382 1081 11391
intro 11392
dne 11393
intro 11394
mp 11388 11389 11395
= 193 193
spec 11376 1 1081
refl 193
law 11399
mp 11397 11398 11400
intro 11401
intro 11402
intro 11403
gen 11404
mp 11381 11396 11405
mp 199 11372 11406
intro 11407
mp 186 11201 1081
spec 110 1 1081
spec 109 5 11410
subst 2033 5 1 1081 2035
mp 6418 11411 11412
mp 204 11409 11413
mp 1289 1290 11414
intro 11415
intro 11416
gen 11417
gen 11418
mp 190 11408 11419
intro 11420
nz 1
law 11422
+ 5 193
= 11424 7141
+ 1 6
= 11426 1248
= 6 0
imp 11427 11428
+ 1 168
= 11430 13
= 168 5
imp 11431 11432
all 11433
spec 46 193 1081
spec 11434 0 11435
spec 11429 5 11436
+ 17 6
= 11438 1
= 1 7143
refl 7141
law 11441
subst 11440 7141 5 7147 11442
subst 7119 5 7141 11443 1081
+ 17 4681
= 11445 1
+ 17 413
= 11447 7129
spec 4773 51 4774
spec 11448 1 11449
subst 11446 6017 7116 7127 11450
= 11438 25
refl 11424
law 11453
subst 11452 193 413 7185 11454
subst 11439 6016 7116 11451 11455
subst 11439 7116 7 7162 11456
subst 11439 7 7141 11444 11457
mp 11425 11437 11458
mp 11373 11423 11459
mp 89 1081 11460
intro 11461
gen 11462
mp 179 1081 11463
intro 11464
dne 11465
intro 11466
gen 11467
mp 182 11421 11468
intro 11469
spec 9080 1 1081
+ 246 5
= 11472 193
= 1 135
refl 25
law 11475
subst 11474 25 5 1081 11476
subst 2033 5 25 11477 2035
= 11472 1
+ 51 42
s 25
s 135
= 1 11482
= 11482 1
+ 42 51
+ 5 112
+ 11486 51
= 11487 1
+ 1 7120
spec 6018 17 6020
+ 1 7138
+ 5 5533
= 11492 8
refl 11491
law 11494
subst 11493 7138 7120 7550 11495
+ 11486 1
= 11497 4771
spec 22 17 4461
spec 11498 51 11499
subst 11488 11491 11489 11496 11500
subst 11488 11489 11480 11490 11501
s 42
= 1 11487
+ 42 0
s 11505
+ 11486 0
s 11507
= 11508 193
add0 42
law 11510
refl 11506
law 11512
subst 11509 11505 42 11511 11513
addS 42 0
law 11515
subst 11488 11506 11503 11514 11516
refl 11485
law 11518
subst 11504 11485 11503 11517 11519
= 11482 193
spec 2931 1 2932
refl 11481
law 11523
subst 11521 25 42 11522 11524
subst 11484 11503 11485 11520 11525
subst 11484 11485 11480 11502 11526
subst 11483 11481 11480 11527 11524
+ 5325 5
= 11529 1
+ 51 135
= 11531 413
refl 7129
law 11533
subst 11532 25 42 11522 11534
= 11257 11238
spec 6573 17 6574
spec 11536 1 11537
subst 11530 7129 11480 11535 11538
= 11472 13
refl 169
law 11541
subst 11540 168 7120 7565 11542
subst 11479 7128 11480 11539 11543
subst 11479 11480 11481 11528 11544
subst 11473 25 5 11478 11545
mp 170 11471 11546
intro 11547
mp 9082 1081 11548
intro 11549
gen 11550
mp 107 1081 11551
intro 11552
dne 11553
intro 11554
gen 11555
gen 11556
mp 176 11470 11557
intro 11558
spec 130 1 1081
+ 113 5
= 11561 18
= 5248 113
= 2728 112
imp 11563 11564
= 2589 8
= 2588 5
imp 11566 11567
all 11568
spec 40 113 1081
spec 11569 17 11570
spec 11565 5 11571
+ 2728 17
= 11573 1
+ 1 11486
+ 133 5
= 1 11576
= 11576 1
+ 17 127
+ 11579 5
= 11580 1
+ 5 2930
spec 32 112 4789
+ 17 2728
= 11584 25
refl 4771
law 11586
subst 11585 113 2930 11241 11587
+ 11579 1
+ 17 128
= 11589 11590
spec 4418 112 4419
spec 11591 1 11592
subst 11581 4771 11582 11588 11593
subst 11581 11582 11575 11583 11594
= 11576 13
spec 4920 5 4921
refl 159
law 11598
subst 11596 135 11486 11597 11599
subst 11578 11497 11575 11595 11600
subst 11577 159 11575 11601 11599
+ 2930 5
+ 5 127
+ 11604 17
= 11605 1
+ 1 135
+ 5 133
= 11608 8
refl 11607
law 11610
subst 11609 135 11486 11597 11611
+ 11604 1
= 11613 4941
spec 22 112 4461
spec 11614 5 11615
subst 11606 11607 11575 11612 11616
= 11573 42
refl 11561
law 11619
subst 11618 113 2930 11241 11620
subst 11574 11603 11575 11617 11621
subst 11574 11575 159 11602 11622
subst 11574 159 18 1081 11623
mp 11562 11572 11624
mp 114 11560 11625
intro 11626
mp 132 1081 11627
intro 11628
gen 11629
mp 162 1081 11630
intro 11631
dne 11632
intro 11633
gen 11634
gen 11635
gen 11636
mp 167 11559 11637
intro 11638
* 225 112
+ 11640 1
= 11641 146
imp 11642 89
all 11643
imp 11644 89
* 442 127
+ 11646 1
= 11647 11640
imp 11648 89
all 11649
imp 11650 89
+ 5156 5027
+ 11640 11652
= 11653 146
spec 11649 11652 1081
+ 5181 64
+ 11646 11656
= 11657 5674
= 1 4298
refl 733
law 11660
subst 11659 733 127 1081 11661
subst 3814 127 733 11662 3816
* 4298 5
+ 5181 11664
+ 11646 11665
* 4298 1
= 11666 11667
= 1 2728
refl 113
law 11670
subst 11669 113 17 1081 11671
subst 4329 17 113 11672 4336
= 11666 1
+ 5156 5296
+ 4342 11675
+ 64 11676
* 733 113
* 4298 2728
= 1 11679
= 11679 1
+ 5 225
* 11682 2930
+ 17 442
* 11684 11604
= 11685 1
+ 64 5156
+ 4342 5296
+ 11687 11688
+ 5180 5181
* 127 442
+ 4361 11691
+ 11690 11692
= 11693 1
+ 5156 11688
+ 64 11695
+ 5181 11692
+ 5180 11697
= 11698 5199
+ 5181 4388
+ 4361 6558
= 11700 11701
spec 7609 4342 7610
spec 11702 5296 11703
refl 11696
law 11705
subst 11699 11695 11676 11704 11706
+ 11690 1
+ 5180 6558
= 11708 11709
spec 5316 5156 5317
spec 11710 11688 11711
subst 11694 11696 11677 11707 11712
* 5 2930
* 225 2930
+ 11714 11715
* 17 11604
* 442 11604
+ 11717 11718
= 11719 1
+ 11687 11715
+ 11690 11718
= 11722 11708
= 11718 1
+ 4678 11640
+ 5000 11646
= 11726 1
+ 4342 11640
+ 4361 11646
= 11729 4388
spec 5007 112 5008
refl 11728
law 11732
subst 11730 11640 5296 11731 11733
+ 1 11646
= 11726 11735
refl 11725
law 11737
subst 11736 4678 4342 5009 11738
subst 11727 11728 11688 11734 11739
* 442 8
+ 5000 5006
= 11741 11742
* 479 8
* 479 5
+ 11745 7753
= 11744 11746
all 11747
spec 74 225 1081
spec 11748 1 11749
spec 11743 112 11750
subst 11724 11725 11688 11740 11751
refl 11721
law 11753
subst 11723 11715 11688 11752 11754
+ 1 11718
= 11719 11756
= 11717 1
+ 59 5156
+ 69 5181
= 11760 7429
refl 11759
law 11762
subst 11761 59 64 6618 11763
spec 4530 1 4531
spec 72 112 11765
subst 11758 11759 11687 11764 11766
refl 11716
law 11768
subst 11757 11714 11687 11767 11769
subst 11720 11721 11689 11755 11770
* 11684 1
+ 70 5006
= 11772 11773
* 135 1
+ 570 59
= 11775 11776
all 11777
spec 80 5 1081
spec 11778 225 11779
spec 11774 2930 11780
subst 11686 11716 11689 11771 11781
subst 11686 11689 11677 11713 11782
* 11682 113
* 11684 2728
= 11785 11772
refl 11784
law 11787
subst 11786 113 2930 11241 11788
* 1 2728
= 11679 11790
spec 4624 5 4625
refl 11678
law 11793
subst 11791 733 11682 11792 11794
subst 11681 11784 11683 11789 11795
subst 11681 11683 11677 11783 11796
subst 11680 11678 11677 11797 11794
+ 4342 5156
+ 64 11799
+ 5296 11800
+ 4361 5181
+ 5180 11802
+ 11691 11803
= 11804 1
+ 5296 11799
+ 64 11806
+ 11691 11802
+ 5180 11808
= 11809 5199
= 11808 1
+ 5296 5156
+ 4342 11812
+ 11691 5181
+ 4361 11814
= 11815 4388
+ 11691 1
+ 1 11691
= 11817 11818
spec 15 5296 1081
spec 11819 5156 11820
refl 11813
law 11822
subst 11816 11812 11675 11821 11823
+ 11691 4388
+ 4361 11817
= 11825 11826
* 225 479
+ 11828 8
+ 11828 1
+ 5 11830
= 11829 11831
all 11832
spec 34 5296 1081
spec 11833 4342 11834
spec 11827 5156 11835
subst 11811 11813 11676 11824 11836
refl 11807
law 11838
subst 11810 11806 11676 11837 11839
+ 11691 5199
+ 5180 11817
= 11841 11842
spec 11833 64 11834
spec 11843 11799 11844
subst 11805 11807 11677 11840 11845
* 733 1
+ 5156 11847
+ 5296 11848
+ 11691 11665
= 11850 11817
= 11665 1
+ 64 4342
+ 5156 11853
+ 5180 4361
+ 5181 11855
= 11856 1
+ 5156 4342
+ 64 11858
+ 5181 4361
+ 5180 11860
= 11861 5199
spec 7430 4342 7431
refl 11859
law 11864
subst 11862 11858 11799 11863 11865
+ 5181 5199
= 11867 11709
spec 7609 64 7610
spec 11868 4342 11869
subst 11857 11859 11800 11866 11870
= 11665 6558
= 11664 1
* 11682 1
* 11684 5
= 11875 1
+ 59 4678
+ 69 5000
= 11878 1
+ 64 4678
+ 5180 5000
= 11881 5199
refl 11880
law 11883
subst 11882 4678 4342 5009 11884
= 11878 5013
refl 11877
law 11887
subst 11886 59 64 6618 11888
subst 11879 11880 11853 11885 11889
spec 11774 1 11780
subst 11876 11877 11853 11890 11891
= 11664 64
refl 11847
law 11894
subst 11893 733 11682 11792 11895
subst 11873 11874 11853 11892 11896
refl 11848
law 11898
subst 11872 11847 11853 11897 11899
subst 11852 11854 11800 11871 11900
refl 11849
law 11902
subst 11851 11848 11800 11901 11903
+ 1 11665
= 11666 11905
+ 11640 11848
refl 11907
law 11908
subst 11906 11640 5296 11731 11909
subst 11674 11849 11801 11904 11910
subst 11674 11801 11677 11846 11911
subst 11674 11677 11678 11798 11912
subst 11668 113 17 11673 11913
subst 11658 733 127 11663 11914
mp 11654 11655 11915
intro 11916
mp 11651 1081 11917
intro 11918
gen 11919
mp 116 1081 11920
intro 11921
dne 11922
mp 11645 1081 11923
intro 11924
gen 11925
mp 131 1081 11926
intro 11927
dne 11928
intro 11929
intro 11930
gen 11931
gen 11932
gen 11933
gen 11934
mp 158 11639 11935
intro 11936
+ 225 112
+ 11938 1
= 11939 133
imp 11940 89
all 11941
imp 11942 89
+ 442 127
+ 11944 1
= 11945 11938
imp 11946 89
all 11947
imp 11948 89
+ 11938 8
= 11950 133
spec 11947 8 1081
+ 11944 18
= 11953 2930
+ 4298 1
= 11953 11955
= 11953 1
+ 112 225
+ 5 11958
+ 1 11959
+ 733 113
+ 4298 2728
= 1 11962
= 11962 1
+ 11682 2930
+ 11684 11604
= 11966 1
+ 1 11958
+ 5 11968
spec 32 11958 4789
+ 225 2930
+ 5 11971
+ 442 11604
+ 17 11973
= 11974 25
= 11973 1
+ 1 11938
+ 5 11944
= 11978 8
spec 4624 112 4625
refl 11977
law 11981
subst 11979 11938 11958 11980 11982
+ 442 8
+ 5 2650
= 11984 11985
+ 479 8
+ 5 2665
= 11987 11988
all 11989
spec 34 225 1081
spec 11990 1 11991
spec 11986 112 11992
subst 11976 11977 11968 11983 11993
refl 11972
law 11995
subst 11975 11971 11968 11994 11996
+ 11684 1
+ 17 2650
= 11998 11999
spec 4418 225 4419
spec 12000 2930 12001
subst 11967 11972 11969 11997 12002
subst 11967 11969 11960 11970 12003
+ 11682 113
+ 11684 2728
= 12006 11998
refl 12005
law 12008
subst 12007 113 2930 11241 12009
+ 1 2728
= 11962 12011
refl 11961
law 12013
subst 12012 733 11682 11792 12014
subst 11964 12005 11965 12010 12015
subst 11964 11965 11960 12004 12016
subst 11963 11961 11960 12017 12014
+ 11958 13
+ 127 442
+ 12020 4471
= 12021 1
+ 1 11682
+ 112 12023
+ 5 11684
+ 127 12025
= 12026 1
+ 112 11682
+ 1 12028
+ 127 11684
+ 5 12030
= 12031 8
+ 127 25
= 12033 11590
spec 4932 5 4933
spec 12034 225 12035
refl 12029
law 12037
subst 12032 12028 11959 12036 12038
spec 4942 11682 4943
subst 12027 12029 11960 12039 12040
+ 225 13
+ 112 12042
+ 442 4471
+ 127 12044
= 12045 128
= 12044 1
+ 1 733
+ 5 4298
= 12049 8
refl 12048
law 12051
subst 12050 733 11682 11792 12052
spec 11986 5 11992
subst 12047 12048 12023 12053 12054
refl 12043
law 12056
subst 12046 12042 12023 12055 12057
+ 12020 1
+ 127 2650
= 12059 12060
+ 733 1
= 12062 4929
all 12063
spec 23 112 1081
spec 12064 225 12065
spec 12061 13 12066
subst 12022 12043 12024 12058 12067
subst 12022 12024 11960 12041 12068
+ 11958 8
+ 12020 18
= 12071 12059
refl 12070
law 12073
subst 12072 8 13 4731 12074
+ 1 18
= 11953 12076
refl 11950
law 12078
subst 12077 11938 11958 11980 12079
subst 11957 12070 12019 12075 12080
subst 11957 12019 11960 12069 12081
subst 11957 11960 11961 12018 12082
subst 11956 113 17 11673 12083
subst 11954 733 127 11663 12084
mp 11951 11952 12085
intro 12086
mp 11949 1081 12087
intro 12088
gen 12089
mp 116 1081 12090
intro 12091
dne 12092
mp 11943 1081 12093
intro 12094
gen 12095
mp 131 1081 12096
intro 12097
dne 12098
intro 12099
intro 12100
gen 12101
gen 12102
gen 12103
gen 12104
mp 145 11937 12105
intro 12106
= 4940 17
spec 8992 8 1081
+ 225 18
= 12110 1
= 12110 13
= 1 2588
subst 12113 2728 112 1081 2735
refl 112
law 12115
subst 6356 112 2728 12114 12116
+ 1 11604
+ 2588 5
= 1 12119
= 12119 1
+ 2927 5
= 12122 1
+ 5 4465
spec 32 127 4789
+ 17 733
= 12126 25
spec 4696 1 4697
refl 4941
law 12129
subst 12127 128 4465 12128 12130
+ 2927 1
+ 17 2638
= 12132 12133
spec 4418 127 4419
spec 12134 1 12135
subst 12123 4941 12124 12131 12136
subst 12123 12124 12118 12125 12137
= 12119 13
spec 4696 5 4697
refl 5248
law 12141
subst 12139 2728 11604 12140 12142
subst 12121 11613 12118 12138 12143
subst 12120 5248 12118 12144 12142
+ 127 13
+ 225 4471
= 12147 1
+ 5 2588
= 12149 8
refl 12011
law 12151
subst 12150 2728 11604 12140 12152
all 11986
spec 34 127 1081
spec 12154 1 12155
spec 4931 5 12156
subst 12148 12011 12118 12153 12157
= 12110 2638
refl 4940
law 12160
subst 12159 8 13 4731 12161
subst 12111 12146 12118 12158 12162
subst 12111 12118 5248 12145 12163
subst 12112 2728 112 12117 12164
subst 12111 113 17 11673 12165
mp 12108 12109 12166
intro 12167
mp 8994 1081 12168
intro 12169
gen 12170
mp 116 1081 12171
intro 12172
dne 12173
mp 3962 1081 12174
intro 12175
gen 12176
mp 116 1081 12177
intro 12178
dne 12179
intro 12180
intro 12181
gen 12182
gen 12183
gen 12184
mp 126 12107 12185
intro 12186
= 7141 1
spec 106 0 1081
= 7143 1
subst 12190 5 1 1081 7147
mp 12188 12189 12191
intro 12192
intro 12193
gen 12194
gen 12195
mp 111 12187 12196
intro 12197
= 1266 193
spec 100 51 1081
= 1 6
subst 12201 193 413 7185 11400
subst 7171 413 193 12202 7169
mp 12199 12200 12203
intro 12204
gen 12205
mp 103 12198 12206
intro 12207
spec 95 1 1081
spec 3 1 1081
mp 3 12209 12210
intro 12211
gen 12212
mp 98 12208 12213
intro 12214
= 1248 1
spec 90 0 1081
mp 12216 12217 7175
intro 12218
gen 12219
mp 93 12215 12220
intro 12221
* 69 193
* 5 193
* 17 12224
= 12223 12225
imp 84 12226
all 12227
* 59 0
* 1 0
* 5 12230
= 12229 12231
ind 84
* 69 0
= 12234 1
* 5 0
* 17 0
= 12237 70
= 1 12236
mul0 1
law 12240
refl 12230
law 12242
subst 12239 12230 0 12241 12243
refl 12236
law 12245
subst 12238 0 12230 12244 12246
= 1 12237
mul0 5
law 12249
subst 12248 12236 0 12250 12246
subst 8700 12236 12231 12247 12251
mul0 59
law 12253
subst 12235 0 12231 12252 12254
mp 12232 12233 12255
* 626 6
= 12257 1
+ 82 69
* 626 5
+ 12260 626
= 12261 1
+ 83 69
+ 7861 626
= 12264 1
+ 59 5
* 17 12266
+ 69 17
* 112 12268
= 12269 570
* 17 6
= 1 12271
mulS 5 1
law 12273
refl 12224
law 12275
subst 12272 12224 12266 12274 12276
refl 12267
law 12278
subst 12270 12266 12224 12277 12279
= 1 12269
+ 69 1
* 112 12282
+ 7861 570
= 12283 12284
spec 5384 59 5385
spec 12285 5 12286
subst 12281 12267 12263 12287 12279
subst 12265 12267 12225 12280 12288
= 12261 6921
refl 12259
law 12291
subst 12290 82 83 1081 12292
subst 12262 12263 12225 12289 12293
mulS 69 1
law 12295
subst 12258 12259 12225 12294 12296
intro 12297
gen 12298
mp 12228 12256 12299
gen 12300
gen 12301
mp 87 12222 12302
intro 12303
+ 112 17
* 12305 5
= 12306 1
* 1 18
* 5 12305
= 12309 1
+ 6526 64
+ 5156 5180
= 12312 1
+ 70 64
+ 148 5180
+ 148 1
= 12315 12316
spec 66 1 1081
spec 65 5 12318
refl 12314
law 12320
subst 12317 64 59 12319 12321
+ 1 5180
= 12312 12323
spec 65 17 12318
refl 12311
law 12326
subst 12324 6526 70 12325 12327
subst 12313 12314 77 12322 12328
* 5 113
+ 5156 59
= 12330 12331
spec 73 17 4567
spec 12332 5 12333
subst 12310 12311 77 12329 12334
* 12305 1
* 1 12305
= 12336 12337
spec 66 18 1081
spec 12338 1 12339
subst 12307 12308 77 12335 12340
gen 12341
gen 12342
gen 12343
mp 81 12304 12344
intro 12345
* 17 11424
* 17 193
+ 69 12348
= 12347 12349
imp 72 12350
all 12351
* 5 1248
+ 59 12236
= 12353 12354
ind 72
* 17 7141
= 12357 1
= 69 1
+ 59 0
+ 69 0
= 12361 12282
refl 12360
law 12363
subst 12362 0 12236 12251 12364
= 1 12361
add0 59
law 12367
subst 12366 12360 59 12368 12364
subst 12359 12360 12354 12365 12369
= 12357 70
refl 12353
law 12372
subst 12371 1248 1 7175 12373
subst 12358 59 12354 12370 12374
mp 12355 12356 12375
* 112 11438
= 12377 1
* 17 9
s 18
* 112 12380
= 12381 1
+ 68 17
* 112 18
+ 12384 112
= 12385 1
+ 71 17
+ 626 148
+ 12388 112
= 12389 1
+ 70 17
+ 69 12391
+ 148 112
+ 626 12393
+ 626 1
= 12394 12395
* 112 6
= 1 12397
mulS 17 1
law 12399
refl 12348
law 12401
subst 12398 12348 12391 12400 12402
refl 12392
law 12404
subst 12396 12391 12348 12403 12405
+ 12388 1
+ 626 12316
= 12407 12408
+ 5151 5
+ 12410 1
+ 5151 8
= 12411 12412
all 12413
spec 23 69 1081
spec 12414 70 12415
spec 12409 17 12416
subst 12390 12392 12349 12406 12417
= 12385 2930
refl 12383
law 12420
subst 12419 68 71 1081 12421
subst 12386 12387 12349 12418 12422
mulS 17 8
law 12424
subst 12382 12383 12349 12423 12425
= 12377 570
addS 5 1
law 12428
refl 12347
law 12430
subst 12427 11424 9 12429 12431
subst 12378 12379 12349 12426 12432
intro 12433
gen 12434
mp 12352 12376 12435
gen 12436
gen 12437
mp 75 12346 12438
intro 12439
= 12224 10057
imp 65 12441
all 12442
= 12230 48
ind 65
= 12236 1
* 0 5
= 1 12447
spec 49 1 1081
refl 48
law 12450
subst 12448 48 0 12449 12451
subst 12446 0 48 12452 12241
mp 12444 12445 12453
= 12271 1
= 12268 1
+ 64 5
= 1 2014
spec 62 1 1081
spec 61 5 12459
refl 10057
law 12461
subst 12458 10057 12457 12460 12462
= 12268 42
refl 12266
law 12465
subst 12464 59 64 1081 12466
subst 12456 12457 10057 12463 12467
subst 12455 12266 10057 12468 12274
intro 12469
gen 12470
mp 12443 12454 12471
gen 12472
mp 67 12440 12473
intro 12474
* 6 193
+ 12224 193
= 12476 12477
imp 61 12478
all 12479
+ 12230 0
= 10198 12481
ind 61
= 10202 1
+ 12236 0
= 1 12485
add0 12230
law 12487
refl 12481
law 12489
subst 12486 12481 12230 12488 12490
subst 8700 12230 12481 12491 12244
subst 12484 0 12481 12492 10206
mp 12482 12483 12493
* 168 6
= 12495 1
+ 362 168
= 12497 1
+ 60 6
+ 69 5
+ 12500 168
= 12501 1
+ 60 5
s 12503
+ 12500 17
s 12505
= 12506 1
+ 12266 1
s 12508
+ 12268 5
s 12510
= 12511 1
+ 12266 193
+ 12268 6
= 12514 11426
refl 12513
law 12516
subst 12515 12266 12224 12277 12517
= 1 12514
addS 12266 1
law 12520
subst 12519 12513 12509 12521 12517
subst 12512 12513 12477 12518 12522
= 12506 193
+ 12500 1
+ 12282 5
= 12525 12526
+ 716 1
+ 12395 5
= 12528 12529
all 12530
spec 29 59 1081
spec 12531 1 12532
spec 12527 5 12533
refl 12504
law 12535
subst 12524 12503 12508 12534 12536
subst 12507 12509 12477 12523 12537
addS 60 5
law 12539
subst 12502 12504 12477 12538 12540
= 12497 11430
subst 12542 58 60 1081 10326
subst 12498 12499 12477 12541 12543
mulS 6 1
law 12545
subst 12496 10324 12477 12544 12546
intro 12547
gen 12548
mp 12480 12494 12549
gen 12550
mp 63 12475 12551
intro 12552
* 51 193
= 12554 193
imp 56 12555
all 12556
* 51 0
= 12558 0
ind 56
mul0 51
law 12561
mp 12559 12560 12562
* 51 6
= 12564 1
+ 55 51
+ 343 51
= 12567 1
+ 55 0
s 12569
+ 343 0
s 12571
= 12572 1
s 55
= 344 193
refl 12574
law 12576
subst 12575 55 1 1081 12577
= 12572 193
add0 55
law 12580
refl 12570
law 12582
subst 12579 12569 55 12581 12583
subst 12573 12574 193 12578 12584
addS 55 0
law 12586
subst 12568 12570 193 12585 12587
mulS 51 1
law 12589
subst 12565 12566 193 12588 12590
intro 12591
gen 12592
mp 12557 12563 12593
mp 57 12553 12594
intro 12595
= 4513 1
+ 12230 1
+ 12236 5
= 12599 1
= 12599 13
refl 12598
law 12602
subst 12601 12230 0 12241 12603
subst 12600 2 1 12210 12604
mulS 1 0
law 12606
subst 12597 12598 1 12605 12607
gen 12608
mp 54 12596 12609
intro 12610
* 0 193
= 12612 0
imp 49 12613
all 12614
* 0 0
= 12616 0
ind 49
mul0 0
law 12619
mp 12617 12618 12620
* 0 6
= 12622 1
+ 48 0
+ 12447 0
= 12625 1
add0 48
law 12627
subst 12626 48 0 1081 12628
mulS 0 1
law 12630
subst 12623 12624 0 12629 12631
intro 12632
gen 12633
mp 12615 12621 12634
mp 50 12611 12635
intro 12636
= 113 25
imp 12638 9462
= 128 8
= 127 5
imp 12640 12641
all 12642
spec 40 17 1081
spec 12643 5 12644
spec 12639 1 12645
= 135 1
= 11486 1
spec 14 5 7168
subst 12648 13 8 12649 1081
subst 12647 42 8 12650 11522
mp 36 12646 12651
intro 12652
gen 12653
gen 12654
gen 12655
mp 47 12637 12656
intro 12657
+ 17 193
= 12659 11424
imp 12660 37
imp 38 12661
all 12662
= 7141 1248
imp 12664 104
ind 38
subst 12190 1248 1 7175 1081
subst 1995 7141 1 12667 11443
intro 12668
mp 12665 12666 12669
= 11481 9
inj 25 8
law 12672
+ 112 6
= 12674 1
subst 12675 11424 9 12429 1081
= 1 12674
addS 17 1
law 12678
refl 12659
law 12680
subst 12677 12659 11481 12679 12681
subst 11484 12659 9 12676 12682
mp 12671 12673 12683
mp 36 1081 12684
intro 12685
intro 12686
gen 12687
mp 12663 12670 12688
gen 12689
gen 12690
mp 41 12658 12691
intro 12692
+ 112 18
= 12694 1
+ 12305 5
= 12696 1
+ 4471 1
+ 17 112
+ 12699 1
= 12700 5226
spec 4418 17 4419
spec 12701 1 12702
= 12696 13
spec 2931 5 2932
refl 19
law 12706
subst 12704 18 4471 12705 12707
subst 12697 12698 31 12703 12708
= 1 12696
+ 12305 1
= 12711 5225
spec 5250 5 5251
spec 12712 1 12713
subst 12710 19 20 12714 12707
subst 12695 19 31 12709 12715
gen 12716
gen 12717
gen 12718
mp 35 12693 12719
intro 12720
+ 17 13
+ 135 17
= 1 12723
spec 5250 1 5251
spec 4417 5 12725
refl 26
law 12727
subst 12724 26 12722 12726 12728
= 12694 113
refl 20
law 12731
subst 12730 8 13 4731 12732
subst 12695 12722 26 12729 12733
subst 12697 20 26 12734 12714
gen 12735
gen 12736
gen 12737
mp 30 12721 12738
intro 12739
+ 18 193
+ 17 11424
= 12741 12742
imp 21 12743
all 12744
+ 8 0
+ 5 1248
= 12746 12747
ind 21
+ 18 0
= 12750 1
= 18 25
= 1 7141
refl 1248
law 12754
subst 12753 1248 1 7175 12755
refl 8
law 12757
subst 12752 1 1248 12756 12758
add0 8
law 12760
subst 12751 8 12747 12759 12761
mp 12748 12749 12762
+ 12305 6
= 12764 1
s 19
s 12696
= 12767 1
s 20
s 12694
= 12770 1
+ 17 9
+ 112 12380
= 12773 113
= 1 11438
subst 12775 11424 9 12429 11454
refl 12772
law 12777
subst 12774 9 11424 12776 12778
= 1 12773
addS 17 8
law 12781
subst 12780 12772 12769 12782 12778
subst 12771 12772 12742 12779 12783
= 12767 193
refl 12766
law 12786
subst 12785 19 20 1081 12787
subst 12768 12769 12742 12784 12788
addS 18 1
law 12790
subst 12765 12766 12742 12789 12791
intro 12792
gen 12793
mp 12745 12763 12794
gen 12795
gen 12796
mp 24 12740 12797
intro 12798
= 11424 7111
imp 14 12800
all 12801
= 1248 2
ind 14
+ 0 5
= 1 12805
refl 2
law 12807
subst 12806 2 1 12210 12808
subst 12188 1 2 12809 7175
mp 12803 12804 12810
= 12380 1
s 13
= 1 7114
spec 11 1 1081
spec 10 5 12815
subst 12814 7111 12813 12816 7187
= 12380 193
refl 9
law 12819
subst 12818 8 13 1081 12820
subst 12812 12813 7111 12817 12821
subst 11439 9 7111 12822 12429
intro 12823
gen 12824
mp 12802 12811 12825
gen 12826
mp 16 12799 12827
intro 12828
+ 6 193
s 11424
= 12830 12831
imp 10 12832
all 12833
+ 193 0
= 12835 7172
ind 10
+ 6 0
= 12838 1
subst 11375 1 1248 12756 11400
add0 193
law 12841
subst 12839 193 7172 12840 12842
mp 12836 12837 12843
+ 168 6
= 12845 1
s 7
s 7117
= 12848 1
s 9
s 12380
= 12851 193
refl 12850
law 12853
subst 12852 9 11424 12776 12854
= 12848 193
refl 12847
law 12857
subst 12856 7 9 1081 12858
subst 12849 12850 12831 12855 12859
addS 6 1
law 12861
subst 12846 12847 12831 12860 12862
intro 12863
gen 12864
mp 12834 12844 12865
gen 12866
mp 12 12829 12867
intro 12868
+ 0 193
= 12870 193
imp 3 12871
all 12872
+ 0 0
= 12874 0
ind 3
add0 0
law 12877
mp 12875 12876 12878
+ 0 6
= 12880 1
s 2
s 12805
= 12883 193
refl 12882
law 12885
subst 12884 2 1 1081 12886
addS 0 1
law 12888
subst 12881 12882 193 12887 12889
intro 12890
gen 12891
mp 12873 12879 12892
mp 4 12869 12893"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) :=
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
