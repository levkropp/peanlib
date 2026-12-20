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
+ 1 3
= 102 5
imp 103 9
all 104
imp 105 9
imp 101 106
all 107
all 108"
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
* 159 5
s 350
+ 351 1
s 159
* 353 112
s 354
= 352 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 350
= 127 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 280 368
imp 349 369
all 370
all 371
+ 234 1
= 373 332
imp 374 89
all 375
imp 376 89
+ 337 112
= 17 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 377 383
imp 384 89
imp 385 89
imp 372 386
imp 387 89
imp 388 89
imp 345 389
imp 390 89
imp 391 89
all 392
imp 393 89
imp 394 89
all 395
imp 396 89
= 1 51
imp 397 398
all 399
+ 51 1
= 401 6
imp 402 89
all 403
imp 404 89
all 405
= 252 17
imp 407 89
all 408
imp 409 89
imp 410 89
imp 251 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
imp 289 280
all 419
all 420
all 421
all 422
imp 280 89
all 424
imp 425 89
all 426
all 427
all 428
v n6
s 430
= 160 431
imp 432 89
all 433
imp 434 89
imp 435 369
all 436
all 437
s 211
* 439 5
s 440
= 373 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 112
= 17 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 454 89
imp 438 455
imp 456 89
imp 457 89
imp 345 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
v n7
= 160 467
imp 468 89
all 469
imp 470 89
imp 471 369
all 472
all 473
* 214 5
s 475
= 373 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 112
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 474 490
imp 491 89
imp 492 89
imp 345 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
* 159 1
= 5 502
imp 503 89
imp 501 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 466 509
all 510
all 511
= 401 17
imp 513 89
all 514
imp 515 89
= 401 5
imp 517 89
all 518
imp 519 89
= 401 69
imp 521 89
all 522
imp 523 89
imp 520 524
imp 516 525
all 526
all 527
= 160 430
imp 529 89
all 530
imp 531 89
imp 532 369
all 533
all 534
s 219
= 373 536
imp 537 89
all 538
imp 539 89
* 1 536
+ 541 112
= 17 542
imp 543 89
all 544
imp 545 89
imp 546 89
imp 540 547
imp 548 89
imp 549 89
imp 535 550
imp 551 89
imp 552 89
imp 345 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 520
all 562
imp 466 520
all 564
imp 563 565
all 566
imp 397 520
all 568
ind 563
= 1 5
hyp
spec 399 1 572
mp 397 573 572
refl 1
law 575
subst 571 1 51 574 576
spec 405 0 572
subst 520 51 1 577 578
intro 579
gen 580
mp 569 570 581
s 467
= 160 583
imp 584 89
all 585
imp 586 89
imp 587 369
all 588
all 589
s 214
* 591 5
s 592
= 373 593
imp 594 89
all 595
imp 596 89
* 1 593
+ 598 112
= 17 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
imp 606 89
imp 590 607
imp 608 89
imp 609 89
imp 345 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
v n8
= 160 619
imp 620 89
all 621
imp 622 89
imp 623 369
all 624
all 625
* 431 5
s 627
= 373 628
imp 629 89
all 630
imp 631 89
* 1 628
+ 633 112
= 17 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 632 639
imp 640 89
imp 641 89
imp 626 642
imp 643 89
imp 644 89
imp 345 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
= 5 239
imp 654 89
imp 653 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 618 660
spec 511 5 572
spec 661 1 662
mp 466 663 572
= 1 17
refl 5
law 666
subst 665 5 502 572 667
= 401 234
imp 669 89
all 670
imp 671 89
= 401 211
imp 673 89
all 674
imp 675 89
= 401 219
imp 677 89
all 678
imp 679 89
imp 520 680
imp 676 681
spec 527 159 572
spec 682 1 683
spec 405 17 572
mp 672 684 685
imp 653 520
spec 687 1 572
mp 501 688 572
mp 520 686 689
subst 520 502 5 668 690
intro 691
mp 503 572 572
intro 693
intro 694
mp 505 572 695
intro 696
dne 697
mp 503 692 698
intro 699
mp 501 572 572
intro 701
intro 702
mp 505 572 703
intro 704
dne 705
mp 501 700 706
intro 707
mp 506 708 572
mp 516 572 709
intro 710
gen 711
mp 508 664 712
intro 713
dne 714
intro 715
gen 716
intro 717
gen 718
mp 567 582 719
intro 720
* 51 51
+ 722 1
= 723 69
imp 724 89
all 725
imp 726 89
= 401 722
imp 728 89
all 729
imp 730 89
= 723 5
imp 732 89
all 733
imp 734 89
imp 735 520
imp 731 736
imp 108 520
imp 516 738
all 739
spec 125 51 572
spec 740 722 741
spec 737 59 742
= 51 722
= 51 1
imp 745 520
spec 110 51 572
spec 746 722 747
= 1 722
spec 56 51 572
refl 722
law 751
subst 749 722 51 750 752
mp 744 748 753
mp 731 743 754
= 401 112
imp 756 89
all 757
imp 758 89
= 723 148
imp 760 89
all 761
imp 762 89
imp 520 763
imp 759 764
= 401 127
imp 766 89
all 767
imp 768 89
* 51 17
+ 770 1
* 127 5
= 771 772
imp 773 89
all 774
imp 775 89
imp 108 776
imp 769 777
all 778
= 771 148
imp 780 89
all 781
imp 782 89
imp 108 783
imp 759 784
all 785
all 786
spec 157 51 572
spec 787 5 788
spec 779 51 789
spec 765 1 790
mp 516 791 572
mp 520 792 572
mp 727 755 793
intro 794
intro 795
gen 796
gen 797
mp 528 721 798
intro 799
= 17 239
imp 801 89
imp 653 802
imp 803 89
imp 804 89
all 805
imp 806 89
v n9
= 160 808
imp 809 89
all 810
imp 811 89
imp 812 369
all 813
all 814
* 583 5
s 816
= 373 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 112
= 17 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 830 89
imp 815 831
imp 832 89
imp 833 89
imp 345 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
= 112 222
imp 843 89
imp 842 844
imp 845 89
imp 846 89
all 847
imp 848 89
* 214 17
s 850
= 7 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 5
= 112 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 89
all 865
= 213 273
imp 867 89
all 868
imp 869 89
imp 870 89
imp 271 871
imp 872 89
imp 873 89
all 874
imp 875 89
all 876
spec 428 5 572
spec 877 1 878
spec 426 112 879
v n10
= 160 881
imp 882 89
all 883
imp 884 89
imp 885 369
all 886
all 887
s 619
* 889 5
s 890
= 373 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 112
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 904 89
imp 888 905
imp 906 89
imp 907 89
imp 345 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
* 214 1
= 127 917
imp 918 89
imp 916 919
imp 920 89
imp 921 89
all 922
imp 923 89
spec 922 1 572
= 127 338
imp 926 89
all 927
imp 928 89
imp 929 89
imp 336 930
imp 931 89
= 430 273
imp 933 89
all 934
imp 935 89
imp 936 89
imp 271 937
imp 938 89
= 430 361
imp 940 89
all 941
imp 942 89
imp 943 89
imp 359 944
imp 945 89
imp 939 946
imp 623 947
all 948
all 949
= 160 628
imp 951 89
all 952
imp 953 89
+ 633 17
= 127 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 962 89
imp 950 963
imp 964 89
imp 965 89
imp 932 966
imp 967 89
imp 968 89
all 969
imp 970 89
spec 840 17 572
s 770
= 330 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 51
= 112 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
* 159 127
s 987
= 7 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 5
= 213 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
* 353 127
s 1002
= 352 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 350
= 213 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1001 1016
imp 471 1017
all 1018
all 1019
imp 1020 865
imp 1021 89
imp 1022 89
imp 986 1023
imp 1024 89
spec 969 5 572
mp 986 572 572
= 373 889
imp 1028 89
all 1029
imp 1030 89
* 234 213
s 1032
= 7 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 5
= 430 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
* 234 5
s 1047
+ 1048 1
s 234
* 1050 213
s 1051
= 1049 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 1047
= 430 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
imp 1046 1065
imp 1031 1066
s 808
= 160 1068
imp 1069 89
all 1070
imp 1071 89
* 159 430
s 1073
= 7 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 5
= 467 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
* 353 430
s 1088
= 352 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 350
= 467 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1087 1102
imp 1072 1103
all 1104
spec 1105 5 572
spec 1067 1 1106
+ 467 1
= 1108 583
imp 1109 89
all 1110
imp 1111 89
= 373 619
imp 1113 89
all 1114
imp 1115 89
+ 619 1
= 1117 5
imp 1118 89
all 1119
imp 1120 89
= 373 5
imp 1122 89
all 1123
imp 1124 89
imp 1121 1125
imp 1116 1126
= 212 17
imp 1128 89
all 1129
imp 1130 89
= 212 5
imp 1132 89
all 1133
imp 1134 89
imp 108 1135
imp 1131 1136
all 1137
spec 125 6 572
spec 1138 430 1139
spec 1127 431 1140
mp 471 1141 572
spec 102 430 572
mp 1112 1142 1143
mp 587 1107 1144
mp 1001 1145 572
intro 1146
intro 1147
gen 1148
gen 1149
mp 1020 572 1150
mp 864 1151 572
intro 1152
mp 1022 1027 1153
intro 1154
mp 1025 1026 1155
intro 1156
mp 971 972 1157
intro 1158
mp 842 572 1159
+ 476 1
* 591 17
s 1162
= 1161 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 475
= 112 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
= 212 1163
imp 1177 89
all 1178
imp 1179 89
+ 1168 127
= 112 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
+ 214 1
s 431
* 1190 112
s 1191
= 1189 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 213
= 127 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
= 7 1192
imp 1206 89
all 1207
imp 1208 89
+ 1197 5
= 127 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
= 127 1
imp 1217 1218
imp 1205 1219
s 583
* 1221 127
s 1222
= 160 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 17
= 213 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
= 7 1223
imp 1237 89
all 1238
imp 1239 89
+ 1228 5
= 213 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
imp 1248 104
imp 1236 1249
all 1250
= 160 1033
imp 1252 89
all 1253
imp 1254 89
+ 1038 17
= 430 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1046 104
imp 1263 1264
all 1265
all 1266
= 467 302
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 300 1272
imp 1273 89
= 467 314
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 313 1279
imp 1280 89
imp 1281 104
imp 1274 1282
all 1283
all 1284
all 1285
spec 327 17 572
spec 1286 5 1287
spec 1267 211 1288
spec 1251 112 1289
spec 1220 222 1290
mp 1188 1291 572
= 1189 214
imp 1293 89
all 1294
imp 1295 89
+ 431 1
= 1297 431
imp 1298 89
all 1299
imp 1300 89
* 431 112
s 1302
= 7 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 5
= 127 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
+ 628 1
= 1317 1192
imp 1318 89
all 1319
imp 1320 89
+ 1197 627
= 127 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1316 1329
imp 1301 1330
imp 587 1017
all 1332
spec 1333 127 572
spec 1331 1 1334
spec 92 211 572
mp 1296 1335 1336
mp 864 1337 572
mp 1176 1292 1338
mp 843 1160 1339
intro 1340
mp 846 925 1341
intro 1342
mp 924 572 1343
intro 1344
gen 1345
mp 866 880 1346
intro 1347
dne 1348
intro 1349
mp 454 572 572
intro 1351
intro 1352
mp 456 572 1353
intro 1354
dne 1355
mp 454 1350 1356
intro 1357
mp 438 572 572
intro 1359
intro 1360
mp 456 572 1361
intro 1362
dne 1363
mp 438 1358 1364
intro 1365
mp 457 572 572
intro 1367
intro 1368
mp 459 572 1369
intro 1370
dne 1371
mp 457 1366 1372
intro 1373
mp 345 572 572
intro 1375
intro 1376
mp 459 572 1377
intro 1378
dne 1379
mp 345 1374 1380
intro 1381
mp 460 1382 572
mp 849 572 1383
intro 1384
gen 1385
mp 462 572 1386
intro 1387
dne 1388
mp 807 572 1389
intro 1390
gen 1391
mp 465 572 1392
intro 1393
dne 1394
intro 1395
gen 1396
gen 1397
mp 512 800 1398
intro 1399
imp 289 89
all 1401
* 296 1
+ 1403 5
= 1404 17
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
* 176 5
spec 417 1415 572
spec 1414 17 1416
imp 321 89
all 1418
imp 1419 89
spec 1418 1 572
= 1404 213
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 313 1426
imp 1427 89
imp 1428 321
* 159 213
s 1430
= 7 1431
imp 1432 89
all 1433
imp 1434 89
* 1431 1
+ 1436 5
= 1437 430
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
* 1 1431
+ 1445 5
= 430 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1435 1451
imp 1452 89
imp 1444 1453
all 1454
= 282 467
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 271 1460
imp 1461 89
= 467 273
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 271 1467
imp 1468 89
imp 1462 1469
all 1470
all 1471
spec 422 112 572
spec 1472 17 1473
spec 1455 5 1474
spec 1429 1 1475
mp 289 1476 572
mp 280 1421 1477
intro 1478
mp 1420 572 1479
intro 1480
gen 1481
mp 1402 1417 1482
intro 1483
dne 1484
gen 1485
gen 1486
gen 1487
mp 429 1400 1488
intro 1489
mp 271 572 572
intro 1491
intro 1492
mp 288 572 1493
intro 1494
dne 1495
mp 271 572 1496
mp 286 572 572
intro 1498
intro 1499
mp 288 572 1500
intro 1501
dne 1502
spec 304 1 572
= 213 1
* 296 5
+ 1506 17
= 1507 42
= 1403 301
spec 66 267 572
spec 1509 1 1510
refl 282
law 1512
subst 1508 281 272 1511 1513
= 1 1507
subst 1515 282 127 572 1513
subst 1505 282 273 1514 1516
mp 274 1504 1517
intro 1518
mp 306 572 1519
intro 1520
gen 1521
mp 285 1503 1522
intro 1523
dne 1524
mp 277 1497 1525
intro 1526
intro 1527
gen 1528
gen 1529
gen 1530
gen 1531
mp 423 1490 1532
intro 1533
= 252 159
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 251 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 416 1544
all 1545
= 7 159
imp 1547 89
all 1548
imp 1549 89
+ 502 5
= 1551 0
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
ind 416
+ 58 0
= 1563 0
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 405 1568
imp 1569 89
spec 1559 0 572
spec 405 1 572
mp 405 572 1572
* 176 0
+ 1574 0
= 1575 0
spec 1565 0 572
* 6 0
+ 1578 0
= 1579 1
mul0 176
law 1581
add0 1574
law 1583
subst 1580 1574 0 1582 1584
mp 1576 1577 1585
intro 1586
mp 1567 1573 1587
intro 1588
mp 1570 1571 1589
intro 1590
mp 1561 1562 1591
= 7 211
imp 1593 89
all 1594
imp 1595 89
+ 222 5
= 1597 234
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
mp 410 572 572
intro 1608
intro 1609
mp 412 572 1610
intro 1611
dne 1612
= 7 214
imp 1614 89
all 1615
imp 1616 89
+ 917 5
= 1618 211
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 6 234
imp 1629 89
+ 353 1
= 1631 211
imp 1632 89
all 1633
imp 1634 89
+ 222 159
= 1636 234
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
spec 1626 6 572
= 160 211
imp 1645 89
all 1646
imp 1647 89
= 159 1
imp 1649 89
+ 1050 1
= 1651 5
imp 1652 89
all 1653
imp 1654 89
imp 1650 1655
imp 1125 1656
spec 198 6 572
spec 1657 234 1658
mp 1648 1659 572
mp 1630 1660 572
mp 1635 572 1661
+ 239 6
= 1663 159
spec 1638 1 572
+ 219 159
= 1666 1
s 252
+ 219 17
s 1669
= 1670 176
refl 1668
law 1672
subst 1671 252 17 572 1673
addS 239 5
law 1675
subst 1667 1668 159 1674 1676
mp 1664 1665 1677
intro 1678
mp 1640 1662 1679
intro 1680
mp 1643 1644 1681
intro 1682
mp 1628 572 1683
intro 1684
+ 222 0
= 1686 234
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 676 1691
imp 1692 89
spec 1626 0 572
spec 405 112 572
mp 676 572 1695
* 234 176
+ 1697 0
= 1698 159
spec 1688 176 572
* 211 6
+ 1701 0
= 1702 1
+ 239 234
+ 219 211
= 1705 1
+ 64 1
+ 64 159
= 1707 1708
= 1 211
= 1 159
refl 6
law 1712
subst 1711 6 234 572 1713
refl 234
law 1715
subst 1710 234 6 1714 1716
+ 58 6
refl 1718
law 1719
subst 1709 6 234 1717 1720
subst 1706 1663 159 1677 1721
mulS 234 1
law 1723
add0 1697
law 1725
subst 1703 1697 1704 1724 1726
subst 1703 1704 159 1722 1727
mp 1699 1700 1728
intro 1729
mp 1690 1696 1730
intro 1731
mp 1693 1694 1732
intro 1733
mp 1628 572 1734
intro 1735
mp 1630 1685 1736
intro 1737
dne 1738
mp 1628 572 1739
intro 1740
gen 1741
mp 409 1613 1742
intro 1743
dne 1744
intro 1745
mp 251 572 572
intro 1747
intro 1748
mp 412 572 1749
intro 1750
dne 1751
mp 251 1746 1752
mp 1607 572 1753
intro 1754
gen 1755
mp 415 572 1756
intro 1757
dne 1758
intro 1759
gen 1760
mp 1546 1592 1761
gen 1762
mp 418 1534 1763
intro 1764
imp 97 405
spec 166 0 572
spec 1766 1 1767
spec 97 1 572
mp 97 1768 1769
gen 1770
mp 406 1765 1771
intro 1772
= 5 51
= 17 51
= 212 973
imp 1776 89
all 1777
imp 1778 89
+ 978 127
= 112 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
= 7 973
imp 1788 89
all 1789
imp 1790 89
+ 978 5
= 112 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
= 112 1
imp 1799 1800
imp 1787 1801
* 51 112
s 1803
= 160 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 17
= 127 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
= 7 1804
imp 1818 89
all 1819
imp 1820 89
+ 1809 5
= 127 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1821 1827
imp 1828 89
imp 1829 104
imp 1817 1830
all 1831
= 430 302
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 300 1837
imp 1838 89
= 430 314
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 313 1844
imp 1845 89
imp 1846 104
imp 1839 1847
all 1848
all 1849
all 1850
spec 327 5 572
spec 1851 1 1852
spec 325 0 1853
spec 1832 17 1854
spec 1802 51 1855
mp 385 1856 572
mp 345 1857 572
intro 1858
mp 385 572 572
intro 1860
intro 1861
mp 387 572 1862
intro 1863
dne 1864
mp 385 1859 1865
intro 1866
mp 372 572 572
intro 1868
intro 1869
mp 387 572 1870
intro 1871
dne 1872
mp 372 1867 1873
intro 1874
mp 388 572 572
intro 1876
intro 1877
mp 390 572 1878
intro 1879
dne 1880
mp 388 1875 1881
intro 1882
mp 390 572 1377
intro 1884
dne 1885
mp 345 1883 1886
intro 1887
mp 391 1888 572
mp 1775 572 1889
intro 1890
gen 1891
mp 393 572 1892
intro 1893
dne 1894
mp 1774 572 1895
intro 1896
gen 1897
mp 396 572 1898
intro 1899
dne 1900
intro 1901
gen 1902
mp 400 1773 1903
intro 1904
+ 1403 17
= 1906 213
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 300 1911
imp 1912 89
* 211 213
s 1914
= 373 1915
imp 1916 89
all 1917
imp 1918 89
* 1915 1
+ 1920 112
= 1921 430
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
= 7 1915
imp 1929 89
all 1930
imp 1931 89
+ 1920 5
= 1933 430
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
= 17 1
imp 1940 1941
imp 1928 1942
* 214 430
s 1944
= 160 1945
imp 1946 89
all 1947
imp 1948 89
* 1945 1
+ 1950 17
= 1951 467
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
= 7 1945
imp 1959 89
all 1960
imp 1961 89
+ 1950 5
= 1963 467
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1970 104
imp 1958 1971
all 1972
= 240 619
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 238 1978
imp 1979 89
= 252 619
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 251 1985
imp 1986 89
imp 1987 104
imp 1980 1988
all 1989
all 1990
spec 264 127 572
spec 1991 266 1992
spec 1973 5 1993
spec 1943 1 1994
* 1 1915
+ 1996 5
= 430 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1932 2002
imp 2003 89
imp 2004 1940
* 1074 1
+ 2006 5
= 2007 467
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 1078 2012
imp 2013 89
imp 1087 2014
all 2015
= 619 273
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 271 2021
imp 2022 89
= 282 619
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 271 2028
imp 2029 89
imp 2023 2030
all 2031
all 2032
spec 293 127 572
spec 2033 112 2034
spec 2016 17 2035
spec 2005 5 2036
mp 309 2037 572
mp 1913 1995 2038
spec 2005 1 2036
mp 321 2040 572
mp 1428 2039 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
gen 2047
gen 2048
mp 328 1905 2049
intro 2050
mp 279 572 1493
intro 2052
dne 2053
mp 271 572 2054
mp 277 572 572
intro 2056
intro 2057
mp 279 572 2058
intro 2059
dne 2060
spec 1908 1 572
= 1507 1
= 1 213
refl 127
law 2065
subst 2064 127 273 572 2066
subst 2063 273 127 2067 1514
mp 283 2062 2068
intro 2069
mp 1910 572 2070
intro 2071
gen 2072
mp 276 2061 2073
intro 2074
dne 2075
mp 286 2055 2076
intro 2077
intro 2078
gen 2079
gen 2080
gen 2081
gen 2082
mp 294 2051 2083
intro 2084
imp 224 89
all 2086
= 112 17
= 220 1669
+ 1 127
+ 1 112
= 2090 2091
= 127 112
imp 2092 2093
+ 1 213
= 2095 13
= 213 5
imp 2096 2097
all 2098
spec 46 112 572
spec 2099 17 2100
spec 2094 219 2101
+ 850 127
= 2103 1
= 430 1
+ 917 112
+ 850 112
= 2106 2107
= 8 112
imp 2109 89
all 2110
imp 2111 89
imp 2112 1941
imp 121 2113
spec 202 5 572
spec 2114 1 2115
= 373 214
imp 2117 89
all 2118
imp 2119 89
= 212 431
imp 2121 89
all 2122
imp 2123 89
+ 475 112
= 2125 430
+ 917 127
= 2127 430
imp 2128 187
imp 2126 2129
imp 2124 2130
= 1189 583
imp 2132 89
all 2133
imp 2134 89
+ 627 127
= 2136 467
* 431 1
+ 2138 213
= 2139 467
imp 2140 187
imp 2137 2141
imp 2135 2142
all 2143
= 1297 889
imp 2145 89
all 2146
imp 2147 89
+ 816 213
= 2149 619
* 583 1
+ 2151 17
= 2152 619
imp 2153 187
imp 2150 2154
imp 2148 2155
all 2156
all 2157
= 212 1068
imp 2159 89
all 2160
imp 2161 89
+ 890 112
= 2163 808
* 889 1
+ 2165 17
= 2166 808
imp 2167 187
imp 2164 2168
imp 2162 2169
all 2170
all 2171
all 2172
= 220 881
= 223 881
imp 2175 187
imp 2174 2176
imp 218 2177
all 2178
all 2179
all 2180
all 2181
spec 232 213 572
spec 2182 127 2183
spec 2173 17 2184
spec 2158 112 2185
spec 2144 1 2186
spec 2131 5 2187
mp 2120 2188 572
mp 224 2189 572
mp 221 2190 572
mp 108 2116 2191
= 1189 431
imp 2193 89
all 2194
imp 2195 89
= 2103 430
= 2106 430
imp 2198 2112
imp 2197 2199
imp 2196 2200
= 1297 583
imp 2202 89
all 2203
imp 2204 89
+ 627 213
= 2206 467
+ 2138 127
= 2208 467
imp 2209 187
imp 2207 2210
imp 2205 2211
all 2212
+ 583 1
= 2214 889
imp 2215 89
all 2216
imp 2217 89
+ 816 430
= 2219 619
imp 2220 2154
imp 2218 2221
all 2222
all 2223
spec 2173 112 2184
spec 2224 17 2225
spec 2213 5 2226
spec 2201 1 2227
mp 218 2228 572
mp 221 2229 572
mp 224 2230 572
mp 187 2192 2231
subst 665 5 1 2232 667
subst 571 1 5 2233 576
refl 1669
law 2235
subst 2108 5 1 2234 2236
= 1 2125
refl 223
law 2239
subst 2238 223 213 572 2240
subst 2105 223 1669 2237 2241
subst 2104 213 1669 2242 572
mp 2089 2102 2243
mp 2088 572 2244
intro 2245
gen 2246
mp 2087 572 2247
intro 2248
dne 2249
mp 37 572 2250
intro 2251
gen 2252
mp 243 572 2253
intro 2254
dne 2255
intro 2256
mp 256 572 572
intro 2258
intro 2259
mp 258 572 2260
intro 2261
dne 2262
mp 256 2257 2263
intro 2264
mp 258 572 1749
intro 2266
dne 2267
mp 251 2265 2268
intro 2269
mp 259 2270 572
intro 2271
mp 244 572 572
intro 2273
intro 2274
mp 246 572 2275
intro 2276
dne 2277
mp 244 2272 2278
intro 2279
mp 238 572 572
intro 2281
intro 2282
mp 246 572 2283
intro 2284
dne 2285
mp 238 2280 2286
intro 2287
mp 247 2288 572
intro 2289
intro 2290
gen 2291
gen 2292
gen 2293
gen 2294
mp 265 2085 2295
intro 2296
s 2103
+ 2298 1
= 2299 2103
imp 2300 89
all 2301
imp 2302 89
spec 172 220 572
+ 2125 1
= 2305 2103
imp 2306 89
all 2307
imp 2308 89
= 2299 2125
imp 2310 89
all 2311
imp 2312 89
+ 1302 213
s 2314
+ 2315 1
* 431 17
+ 2317 127
= 2316 2318
imp 2319 89
all 2320
imp 2321 89
+ 2318 1
= 2323 5
imp 2324 89
all 2325
imp 2326 89
= 2316 5
imp 2328 89
all 2329
imp 2330 89
imp 2327 2331
imp 2322 2332
* 583 127
+ 2334 430
s 2335
+ 2336 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
= 2337 5
imp 2342 89
all 2343
imp 2344 89
imp 108 2345
imp 2341 2346
all 2347
s 220
spec 125 2349 572
spec 2348 223 2350
spec 2333 220 2351
+ 850 214
+ 2353 1
= 2354 2125
imp 2355 89
all 2356
imp 2357 89
= 2299 2353
imp 2359 89
all 2360
imp 2361 89
+ 1302 431
= 2316 2363
imp 2364 89
all 2365
imp 2366 89
+ 2363 1
= 2368 5
imp 2369 89
all 2370
imp 2371 89
imp 2372 2331
imp 2367 2373
spec 2348 1705 2350
spec 2374 223 2375
+ 850 211
+ 2377 1
= 2378 2353
imp 2379 89
all 2380
imp 2381 89
= 2299 2377
imp 2383 89
all 2384
imp 2385 89
+ 1302 214
= 2316 2387
imp 2388 89
all 2389
imp 2390 89
+ 2387 1
= 2392 5
imp 2393 89
all 2394
imp 2395 89
imp 2396 2331
imp 2391 2397
+ 219 234
spec 2348 2399 2350
spec 2398 1705 2400
= 2349 2399
= 2298 1
imp 2403 2331
spec 110 2349 572
spec 2404 2399 2405
= 1 2377
addS 219 112
law 2408
refl 2399
law 2410
subst 2407 2399 2349 2409 2411
mp 2402 2406 2412
mp 2386 2401 2413
+ 850 1
= 2415 850
imp 2416 89
all 2417
imp 2418 89
+ 1302 1
= 2420 1302
imp 2421 89
all 2422
imp 2423 89
= 1189 5
imp 2425 89
all 2426
imp 2427 89
+ 1302 5
= 2392 2429
imp 2430 89
all 2431
imp 2432 89
imp 2428 2433
imp 2424 2434
+ 2334 1
= 2436 2334
imp 2437 89
all 2438
imp 2439 89
+ 2334 17
+ 2441 1
+ 2334 5
= 2442 2443
imp 2444 89
all 2445
imp 2446 89
imp 108 2447
imp 2440 2448
all 2449
* 889 213
+ 2451 1
= 2452 112
imp 2453 89
all 2454
imp 2455 89
+ 2451 17
+ 2457 1
= 2458 135
imp 2459 89
all 2460
imp 2461 89
imp 108 2462
imp 2456 2463
all 2464
all 2465
spec 144 219 572
spec 2466 219 2467
spec 2450 234 2468
spec 2435 211 2469
spec 92 219 572
mp 2419 2470 2471
mp 218 2472 572
mp 2382 2414 2473
mp 2362 2376 2474
+ 475 1
= 2476 2125
imp 2477 89
all 2478
imp 2479 89
= 2354 475
imp 2481 89
all 2482
imp 2483 89
= 2368 2317
imp 2485 89
all 2486
imp 2487 89
+ 2317 1
= 2489 5
imp 2490 89
all 2491
imp 2492 89
imp 2493 2372
imp 2488 2494
+ 2334 583
+ 2496 1
= 2497 17
imp 2498 89
all 2499
imp 2500 89
= 2497 5
imp 2502 89
all 2503
imp 2504 89
imp 108 2505
imp 2501 2506
all 2507
spec 125 1705 572
spec 2508 222 2509
spec 2495 223 2510
* 214 159
+ 2512 1
= 2513 475
imp 2514 89
all 2515
imp 2516 89
= 2354 2512
imp 2518 89
all 2519
imp 2520 89
* 431 234
= 2368 2522
imp 2523 89
all 2524
imp 2525 89
+ 2522 1
= 2527 5
imp 2528 89
all 2529
imp 2530 89
imp 2531 2372
imp 2526 2532
spec 2508 1701 2509
spec 2533 222 2534
= 1705 1701
= 2353 1
imp 2537 2372
spec 110 1705 572
spec 2538 1701 2539
= 1 2512
mulS 211 5
law 2542
refl 1701
law 2544
subst 2541 1701 1705 2543 2545
mp 2536 2540 2546
mp 2521 2535 2547
= 2527 627
imp 2549 89
all 2550
imp 2551 89
imp 1125 2552
imp 1301 2553
= 2214 583
imp 2555 89
all 2556
imp 2557 89
* 583 17
+ 2559 1
= 2560 816
imp 2561 89
all 2562
imp 2563 89
imp 108 2564
imp 2558 2565
all 2566
+ 889 1
= 2568 112
imp 2569 89
all 2570
imp 2571 89
* 889 17
+ 2573 1
= 2574 148
imp 2575 89
all 2576
imp 2577 89
imp 108 2578
imp 2572 2579
all 2580
all 2581
spec 157 211 572
spec 2582 211 2583
spec 2567 6 2584
spec 2554 1 2585
mp 1296 2586 1336
mp 195 2587 572
mp 2517 2548 2588
mp 2484 2511 2589
= 223 223
spec 2478 17 572
mp 2591 2592 2240
intro 2593
mp 2480 2590 2594
mp 2358 2475 2595
mp 2313 2352 2596
= 223 220
= 2125 1
imp 2599 2327
spec 110 223 572
spec 2600 220 2601
= 1 2103
refl 220
law 2604
subst 2603 220 213 572 2605
subst 2599 213 220 2606 572
mp 2598 2602 2607
mp 2309 2597 2608
mp 2303 2304 2609
intro 2610
imp 187 89
spec 209 1 572
spec 208 5 2613
mp 2612 2614 572
mp 195 2611 2615
intro 2616
dne 2617
intro 2618
intro 2619
intro 2620
gen 2621
gen 2622
gen 2623
gen 2624
gen 2625
gen 2626
mp 233 2297 2627
intro 2628
imp 571 89
spec 198 1 572
spec 197 5 2631
imp 121 89
imp 2633 2112
spec 189 5 572
spec 2634 1 2635
mp 183 2636 572
mp 187 2632 2637
imp 1941 121
spec 110 5 572
spec 2639 1 2640
subst 571 1 5 572 576
mp 104 2641 2642
mp 108 572 2643
intro 2644
mp 2630 2638 2645
intro 2646
gen 2647
gen 2648
mp 210 2629 2649
intro 2650
= 160 17
imp 2652 89
all 2653
imp 2654 89
spec 172 5 572
= 373 17
imp 2657 89
all 2658
imp 2659 89
imp 108 1125
imp 2660 2661
spec 1138 1 1139
spec 2662 5 2663
imp 1941 89
imp 2665 1125
imp 121 2666
spec 198 5 572
spec 2667 1 2668
mp 108 2669 572
mp 191 2670 572
mp 195 2664 2671
mp 187 2672 572
mp 2655 2656 2673
intro 2674
dne 2675
intro 2676
intro 2677
gen 2678
gen 2679
mp 203 2651 2680
intro 2681
spec 181 1 572
mp 175 2683 572
= 212 112
imp 2685 89
all 2686
imp 2687 89
spec 2686 1 572
+ 211 5
= 2690 1
= 1 112
= 1 133
refl 135
law 2694
subst 2693 135 17 572 2695
refl 17
law 2697
subst 2692 17 135 2696 2698
= 2690 128
subst 665 5 176 572 667
+ 51 2091
+ 112 176
+ 127 6
= 1 2704
= 2704 1
+ 112 401
+ 51 5
+ 127 2708
= 2709 1
+ 51 113
+ 127 5
+ 51 2712
= 2713 401
= 128 2090
spec 15 112 572
spec 2715 1 2716
refl 2711
law 2718
subst 2714 113 2091 2717 2719
+ 127 401
+ 51 128
= 2721 2722
+ 213 8
+ 213 1
+ 5 2725
= 2724 2726
all 2727
spec 34 112 572
spec 2728 51 2729
spec 2723 1 2730
subst 2710 2711 2702 2720 2731
= 2704 128
= 6 1
+ 1 51
spec 15 1 572
spec 14 51 2736
+ 5 51
= 1 2738
= 2738 1
+ 1 0
s 2741
+ 5 0
s 2743
= 2744 176
add0 1
law 2746
refl 2742
law 2748
subst 2745 2741 1 2747 2749
addS 1 0
law 2751
subst 2740 2742 176 2750 2752
refl 2735
law 2754
subst 2739 2735 176 2753 2755
subst 2734 2735 401 2737 2756
refl 2703
law 2758
subst 2733 176 401 2757 2759
subst 2706 2707 2702 2732 2760
subst 2705 2703 2702 2761 2759
+ 51 112
+ 2763 1
+ 51 127
+ 2765 5
= 2766 1
+ 2765 1
= 2768 2722
+ 2708 1
+ 51 8
= 2770 2771
all 2772
spec 23 51 572
spec 2773 112 2774
spec 2769 1 2775
subst 2767 2711 2702 2720 2776
= 2690 13
= 211 1
+ 112 51
spec 2715 51 2716
+ 127 51
= 1 2782
= 2782 1
+ 112 0
s 2785
+ 127 0
s 2787
= 2788 176
add0 112
law 2790
refl 2786
law 2792
subst 2789 2785 112 2791 2793
addS 112 0
law 2795
subst 2784 2786 234 2794 2796
refl 2780
law 2798
subst 2783 2780 234 2797 2799
subst 2779 2780 2763 2781 2800
refl 373
law 2802
subst 2778 234 2763 2801 2803
subst 2691 2764 2702 2777 2804
subst 2691 2702 2703 2762 2805
subst 2700 176 5 2701 2806
subst 2691 135 17 2699 2807
mp 2657 2689 2808
intro 2809
mp 2688 572 2810
intro 2811
gen 2812
mp 179 2684 2813
intro 2814
dne 2815
mp 2660 572 2816
intro 2817
= 112 113
subst 571 1 0 572 576
= 1 2785
+ 17 0
add0 17
law 2823
refl 2822
law 2825
subst 2821 2822 17 2824 2826
subst 2819 0 1 2820 2827
subst 1800 25 5 572 2828
mp 37 572 2829
intro 2830
dne 2831
mp 2660 572 2832
intro 2833
mp 175 2818 2834
intro 2835
dne 2836
mp 2660 572 2837
intro 2838
gen 2839
mp 107 572 2840
intro 2841
dne 2842
intro 2843
intro 2844
gen 2845
gen 2846
mp 199 2682 2847
intro 2848
imp 195 89
= 8 159
imp 2851 89
all 2852
imp 2853 89
imp 2850 2854
all 2855
imp 189 2856
all 2857
imp 97 89
= 8 0
imp 2860 89
all 2861
imp 2862 89
imp 2859 2863
all 2864
ind 189
mp 97 572 1769
intro 2867
dne 2868
intro 2869
gen 2870
mp 2865 2866 2871
= 25 234
imp 2873 89
all 2874
imp 2875 89
= 8 211
imp 2877 89
all 2878
imp 2879 89
spec 166 1 572
spec 165 17 2881
= 128 5
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
= 8 127
imp 2888 89
all 2889
imp 2890 89
imp 2887 2891
spec 2892 1 572
= 212 6
imp 2894 89
all 2895
imp 2896 89
imp 2886 2897
spec 166 17 572
spec 2898 1 2899
mp 121 2900 572
subst 1135 176 5 2701 2901
mp 2660 572 2902
intro 2903
mp 2633 2893 2904
mp 2112 2882 2905
subst 2880 176 5 2701 2906
mp 2876 572 2907
intro 2908
gen 2909
mp 179 2684 2910
intro 2911
dne 2912
mp 2854 572 2913
intro 2914
= 8 234
imp 2916 89
all 2917
imp 2918 89
spec 97 6 572
subst 2919 0 1 2820 2920
mp 2854 572 2921
intro 2922
mp 175 2915 2923
intro 2924
dne 2925
intro 2926
gen 2927
intro 2928
gen 2929
mp 2858 2872 2930
mp 190 2849 2931
intro 2932
= 176 0
imp 2934 89
= 6 176
imp 2936 89
all 2937
imp 2938 89
imp 2935 2939
imp 181 2940
all 2941
= 0 0
imp 2943 89
= 0 176
imp 2945 89
all 2946
imp 2947 89
imp 2944 2948
ind 181
refl 0
law 2951
mp 2943 572 2952
intro 2953
dne 2954
intro 2955
mp 2949 2950 2956
= 176 176
spec 2937 1 572
refl 176
law 2960
mp 2958 2959 2961
intro 2962
intro 2963
intro 2964
gen 2965
mp 2942 2957 2966
mp 182 2933 2967
intro 2968
nz 1
law 2970
+ 5 176
= 2972 2743
+ 1 6
= 2974 2741
= 6 0
imp 2975 2976
+ 1 159
= 2978 13
= 159 5
imp 2979 2980
all 2981
spec 46 176 572
spec 2982 0 2983
spec 2977 5 2984
+ 17 6
= 2986 1
+ 159 5
= 2988 1
= 1 2822
add0 5
law 2991
refl 2743
law 2993
subst 2990 2743 5 2992 2994
subst 2989 5 2743 2995 572
+ 51 13
= 1 2988
+ 51 17
+ 2999 5
= 3000 1
+ 51 18
= 3002 401
= 25 42
spec 15 5 572
spec 3004 1 3005
refl 2771
law 3007
subst 3003 8 13 3006 3008
+ 2999 1
+ 51 25
= 3010 3011
spec 2773 5 2774
spec 3012 1 3013
subst 3001 2771 2997 3009 3014
= 2988 13
spec 3004 51 3005
+ 17 51
= 1 3018
= 3018 1
s 2822
= 3021 176
refl 2744
law 3023
subst 3022 2743 5 2992 3024
addS 5 0
law 3026
subst 3020 2744 6 3025 3027
refl 2738
law 3029
subst 3019 2738 6 3028 3030
subst 1649 2738 2708 3017 3031
refl 7
law 3033
subst 3016 6 2708 3032 3034
subst 2989 2770 2997 3015 3035
subst 2998 7 2997 3036 3034
+ 5 401
+ 17 2708
= 3039 1
+ 17 401
= 3041 3011
+ 112 8
+ 5 113
= 3043 3044
all 3045
spec 34 5 572
spec 3046 51 3047
spec 3042 1 3048
subst 3040 2771 2997 3009 3049
= 2986 25
refl 2972
law 3052
subst 3051 176 401 2757 3053
subst 2987 3038 2997 3050 3054
subst 2987 2997 7 3037 3055
subst 2987 7 2743 2996 3056
mp 2973 2985 3057
mp 2934 2971 3058
mp 89 572 3059
intro 3060
gen 3061
mp 170 572 3062
intro 3063
dne 3064
intro 3065
gen 3066
mp 173 2969 3067
intro 3068
= 373 159
imp 3070 89
all 3071
imp 3072 89
spec 3071 1 572
+ 234 5
= 3075 176
= 1 135
refl 25
law 3078
subst 3077 25 5 572 3079
subst 665 5 25 3080 667
= 3075 1
+ 51 42
s 25
s 135
= 1 3085
= 3085 1
+ 42 51
+ 5 112
+ 3089 51
= 3090 1
+ 1 2999
= 3038 2771
spec 34 1 572
spec 33 51 3094
spec 3093 17 3095
+ 1 3018
+ 5 2780
= 3098 8
= 113 2091
spec 15 17 572
spec 3100 51 3101
refl 3097
law 3103
subst 3099 3018 2999 3102 3104
+ 3089 1
= 3106 3044
spec 23 1 572
spec 22 17 3108
spec 3107 51 3109
subst 3091 3097 3092 3105 3110
subst 3091 3092 3083 3096 3111
s 42
= 1 3090
+ 42 0
s 3115
+ 3089 0
s 3117
= 3118 176
add0 42
law 3120
refl 3116
law 3122
subst 3119 3115 42 3121 3123
addS 42 0
law 3125
subst 3091 3116 3113 3124 3126
refl 3088
law 3128
subst 3114 3088 3113 3127 3129
= 3085 176
spec 3100 1 3101
refl 3084
law 3133
subst 3131 25 42 3132 3134
subst 3087 3113 3088 3130 3135
subst 3087 3088 3083 3112 3136
subst 3086 3084 3083 3137 3134
+ 2763 5
= 3139 1
+ 51 135
= 3141 401
refl 3011
law 3143
subst 3142 25 42 3132 3144
= 2764 2711
spec 2773 17 2774
spec 3146 1 3147
subst 3140 3011 3083 3145 3148
= 3075 13
= 234 1
= 1 2780
= 2780 1
= 2786 176
refl 3021
law 3155
subst 3154 2822 17 2824 3156
addS 17 0
law 3158
subst 3153 3021 159 3157 3159
refl 3018
law 3161
subst 3152 3018 159 3160 3162
subst 3151 3018 2999 3102 3163
refl 160
law 3165
subst 3150 159 2999 3164 3166
subst 3082 3010 3083 3149 3167
subst 3082 3083 3084 3138 3168
subst 3076 25 5 3081 3169
mp 161 3074 3170
intro 3171
mp 3073 572 3172
intro 3173
gen 3174
mp 107 572 3175
intro 3176
dne 3177
intro 3178
gen 3179
gen 3180
mp 167 3069 3181
intro 3182
* 213 112
+ 3184 1
= 3185 146
imp 3186 89
all 3187
imp 3188 89
* 430 127
+ 3190 1
= 3191 3184
imp 3192 89
all 3193
imp 3194 89
* 5 112
* 127 1
+ 3196 3197
+ 3184 3198
= 3199 146
spec 3193 3198 572
* 17 127
+ 3202 64
+ 3190 3203
* 1 112
= 3204 3205
+ 213 5
+ 430 17
= 1 3208
refl 3207
law 3210
subst 3209 3207 127 572 3211
subst 2064 127 3207 3212 2066
* 3208 5
+ 3202 3214
+ 3190 3215
* 3208 1
= 3216 3217
= 1 2712
refl 113
law 3220
subst 3219 113 17 572 3221
subst 2692 17 113 3222 2698
= 3216 1
* 1 213
* 112 213
+ 3196 3226
+ 3225 3227
+ 64 3228
* 3207 113
* 3208 2712
= 1 3231
= 3231 1
+ 5 213
* 3234 2091
+ 17 430
+ 5 127
* 3236 3237
= 3238 1
+ 64 3196
+ 3225 3226
+ 3240 3241
* 5 17
+ 3243 3202
* 5 430
* 127 430
+ 3245 3246
+ 3244 3247
= 3248 1
+ 3196 3241
+ 64 3250
+ 3202 3247
+ 3243 3252
+ 3243 1
= 3253 3254
+ 3245 1
+ 3202 3256
+ 3202 1
+ 3245 3258
= 3257 3259
+ 3226 8
+ 3226 1
+ 5 3262
= 3261 3263
all 3264
spec 34 3196 572
spec 3265 3225 3266
spec 3260 3226 3267
refl 3251
law 3269
subst 3255 3250 3228 3268 3270
+ 3244 1
+ 3243 3258
= 3272 3273
* 17 112
+ 3275 5
+ 3276 1
+ 3275 8
= 3277 3278
all 3279
spec 23 64 572
spec 3280 3196 3281
spec 3274 3241 3282
subst 3249 3251 3229 3271 3283
* 5 2091
* 213 2091
+ 3285 3286
* 17 3237
* 430 3237
+ 3288 3289
= 3290 1
+ 3240 3286
+ 3244 3289
= 3293 3272
= 3289 1
* 213 1
+ 3296 3184
* 430 5
+ 3298 3190
= 3299 1
+ 3225 3184
+ 3245 3190
= 3302 3256
* 430 1
* 1 430
= 3304 3305
spec 66 213 572
spec 3306 112 3307
refl 3301
law 3309
subst 3303 3184 3226 3308 3310
+ 1 3190
= 3299 3312
spec 3306 1 3307
refl 3297
law 3315
subst 3313 3296 3225 3314 3316
subst 3300 3301 3241 3311 3317
* 430 8
+ 3298 3304
= 3319 3320
* 467 8
* 467 5
* 467 1
+ 3323 3324
= 3322 3325
all 3326
spec 74 213 572
spec 3327 1 3328
spec 3321 112 3329
subst 3295 3297 3241 3318 3330
refl 3292
law 3332
subst 3294 3286 3241 3331 3333
+ 1 3289
= 3290 3335
= 3288 1
+ 59 3196
+ 69 3202
+ 1 3202
= 3339 3340
* 1 17
= 70 3342
spec 66 5 572
spec 3343 1 3344
refl 3338
law 3346
subst 3341 59 64 3345 3347
* 112 8
* 112 1
+ 148 3350
= 3349 3351
all 3352
spec 74 5 572
spec 3353 1 3354
spec 72 112 3355
subst 3337 3338 3240 3348 3356
refl 3287
law 3358
subst 3336 3285 3240 3357 3359
subst 3291 3292 3242 3334 3360
* 3236 1
+ 70 3304
= 3362 3363
* 135 1
+ 3350 59
= 3365 3366
all 3367
spec 80 5 572
spec 3368 213 3369
spec 3364 2091 3370
subst 3239 3287 3242 3361 3371
subst 3239 3242 3229 3284 3372
* 3234 113
* 3236 2712
= 3375 3362
refl 3374
law 3377
subst 3376 113 2091 2717 3378
* 1 2712
= 3231 3380
+ 430 1
+ 1 430
= 3382 3383
spec 15 213 572
spec 3384 5 3385
refl 3230
law 3387
subst 3381 3207 3234 3386 3388
subst 3233 3374 3235 3379 3389
subst 3233 3235 3229 3373 3390
subst 3232 3230 3229 3391 3388
+ 3225 3196
+ 64 3393
+ 3226 3394
+ 3245 3202
+ 3243 3396
+ 3246 3397
= 3398 1
+ 3226 3393
+ 64 3400
+ 3246 3396
+ 3243 3402
= 3403 3254
= 3402 1
+ 3226 3196
+ 3225 3406
+ 3246 3202
+ 3245 3408
= 3409 3256
+ 3246 1
+ 1 3246
= 3411 3412
spec 15 3226 572
spec 3413 3196 3414
refl 3407
law 3416
subst 3410 3406 3227 3415 3417
+ 3246 3256
+ 3245 3411
= 3419 3420
* 213 467
+ 3422 8
+ 3422 1
+ 5 3424
= 3423 3425
all 3426
spec 34 3226 572
spec 3427 3225 3428
spec 3421 3196 3429
subst 3405 3407 3228 3418 3430
refl 3401
law 3432
subst 3404 3400 3228 3431 3433
+ 3246 3254
+ 3243 3411
= 3435 3436
spec 3427 64 3428
spec 3437 3393 3438
subst 3399 3401 3229 3434 3439
* 3207 1
+ 3196 3441
+ 3226 3442
+ 3246 3215
= 3444 3411
= 3215 1
+ 64 3225
+ 3196 3447
+ 3243 3245
+ 3202 3449
= 3450 1
+ 3196 3225
+ 64 3452
+ 3202 3245
+ 3243 3454
= 3455 3254
= 3258 3340
spec 15 3196 572
spec 3457 3225 3458
refl 3453
law 3460
subst 3456 3452 3393 3459 3461
+ 3202 3254
= 3463 3273
spec 3265 64 3266
spec 3464 3225 3465
subst 3451 3453 3394 3462 3466
= 3215 3258
= 3214 1
* 3234 1
* 3236 5
= 3471 1
+ 59 3296
+ 69 3298
= 3474 1
+ 64 3296
+ 3243 3298
= 3477 3254
refl 3476
law 3479
subst 3478 3296 3225 3314 3480
+ 1 3298
= 3474 3482
refl 3473
law 3484
subst 3483 59 64 3345 3485
subst 3475 3476 3447 3481 3486
spec 3364 1 3370
subst 3472 3473 3447 3487 3488
= 3214 64
refl 3441
law 3491
subst 3490 3207 3234 3386 3492
subst 3469 3470 3447 3489 3493
refl 3442
law 3495
subst 3468 3441 3447 3494 3496
subst 3446 3448 3394 3467 3497
refl 3443
law 3499
subst 3445 3442 3394 3498 3500
+ 1 3215
= 3216 3502
+ 3184 3442
refl 3504
law 3505
subst 3503 3184 3226 3308 3506
subst 3224 3443 3395 3501 3507
subst 3224 3395 3229 3440 3508
subst 3224 3229 3230 3392 3509
subst 3218 113 17 3223 3510
subst 3206 3207 127 3213 3511
mp 3200 3201 3512
intro 3513
mp 3195 572 3514
intro 3515
gen 3516
mp 116 572 3517
intro 3518
dne 3519
mp 3189 572 3520
intro 3521
gen 3522
mp 131 572 3523
intro 3524
dne 3525
intro 3526
intro 3527
gen 3528
gen 3529
gen 3530
gen 3531
mp 158 3183 3532
intro 3533
+ 213 112
+ 3535 1
= 3536 133
imp 3537 89
all 3538
imp 3539 89
+ 430 127
+ 3541 1
= 3542 3535
imp 3543 89
all 3544
imp 3545 89
+ 3535 8
= 3547 133
spec 3544 8 572
+ 3541 18
= 3550 2091
+ 3208 1
= 3550 3552
= 3550 1
+ 112 213
+ 5 3555
+ 1 3556
+ 3207 113
+ 3208 2712
= 1 3559
= 3559 1
+ 3234 2091
+ 3236 3237
= 3563 1
+ 1 3555
+ 5 3565
spec 3046 1 3047
spec 32 3555 3567
+ 213 2091
+ 5 3569
+ 430 3237
+ 17 3571
= 3572 25
= 3571 1
+ 1 3535
+ 5 3541
= 3576 8
spec 3384 112 3385
refl 3575
law 3579
subst 3577 3535 3555 3578 3580
+ 430 8
+ 5 3382
= 3582 3583
+ 467 8
+ 5 1108
= 3585 3586
all 3587
spec 34 213 572
spec 3588 1 3589
spec 3584 112 3590
subst 3574 3575 3565 3581 3591
refl 3570
law 3593
subst 3573 3569 3565 3592 3594
+ 3236 1
+ 17 3382
= 3596 3597
+ 135 1
= 3599 3043
all 3600
spec 23 5 572
spec 3601 213 3602
spec 3598 2091 3603
subst 3564 3570 3566 3595 3604
subst 3564 3566 3557 3568 3605
+ 3234 113
+ 3236 2712
= 3608 3596
refl 3607
law 3610
subst 3609 113 2091 2717 3611
+ 1 2712
= 3559 3613
refl 3558
law 3615
subst 3614 3207 3234 3386 3616
subst 3561 3607 3562 3612 3617
subst 3561 3562 3557 3606 3618
subst 3560 3558 3557 3619 3616
+ 3555 13
+ 127 430
+ 5 17
+ 3622 3623
= 3624 1
+ 1 3234
+ 112 3626
+ 5 3236
+ 127 3628
= 3629 1
+ 112 3234
+ 1 3631
+ 127 3236
+ 5 3633
= 3634 8
+ 127 25
+ 17 128
= 3636 3637
spec 2728 5 2729
spec 3638 213 3639
refl 3632
law 3641
subst 3635 3631 3556 3640 3642
+ 127 8
+ 5 128
= 3644 3645
spec 2728 1 2729
spec 3646 3234 3647
subst 3630 3632 3557 3643 3648
+ 213 13
+ 112 3650
+ 430 3623
+ 127 3652
= 3653 128
= 3652 1
+ 1 3207
+ 5 3208
= 3657 8
refl 3656
law 3659
subst 3658 3207 3234 3386 3660
spec 3584 5 3590
subst 3655 3656 3626 3661 3662
refl 3651
law 3664
subst 3654 3650 3626 3663 3665
+ 3622 1
+ 127 3382
= 3667 3668
+ 3207 1
= 3670 2724
all 3671
spec 23 112 572
spec 3672 213 3673
spec 3669 13 3674
subst 3625 3651 3627 3666 3675
subst 3625 3627 3557 3649 3676
+ 3555 8
+ 3622 18
= 3679 3667
refl 3678
law 3681
subst 3680 8 13 3006 3682
+ 1 18
= 3550 3684
refl 3547
law 3686
subst 3685 3535 3555 3578 3687
subst 3554 3678 3621 3683 3688
subst 3554 3621 3557 3677 3689
subst 3554 3557 3558 3620 3690
subst 3553 113 17 3223 3691
subst 3551 3207 127 3213 3692
mp 3548 3549 3693
intro 3694
mp 3546 572 3695
intro 3696
gen 3697
mp 116 572 3698
intro 3699
dne 3700
mp 3540 572 3701
intro 3702
gen 3703
mp 131 572 3704
intro 3705
dne 3706
intro 3707
intro 3708
gen 3709
gen 3710
gen 3711
gen 3712
mp 145 3534 3713
intro 3714
= 128 17
imp 3716 89
all 3717
imp 3718 89
= 2725 112
imp 3720 89
all 3721
imp 3722 89
= 3644 17
spec 3721 8 572
+ 213 18
= 3726 1
= 3726 13
= 1 127
+ 213 17
= 1 3730
refl 2712
law 3732
subst 3731 2712 112 572 3733
refl 112
law 3735
subst 3729 112 2712 3734 3736
+ 1 3237
+ 2712 1
+ 3730 5
= 1 3740
= 3740 1
+ 3237 1
+ 17 213
+ 3744 5
= 3745 1
+ 5 2090
spec 32 127 3567
+ 17 3207
= 3749 25
= 2725 2095
spec 15 127 572
spec 3751 1 3752
refl 3645
law 3754
subst 3750 128 2090 3753 3755
+ 3744 1
+ 17 2725
= 3757 3758
spec 3601 127 3602
spec 3759 1 3760
subst 3746 3645 3747 3756 3761
subst 3746 3747 3738 3748 3762
= 3740 13
spec 3751 5 3752
refl 3739
law 3766
subst 3764 2712 3237 3765 3767
subst 3742 3743 3738 3763 3768
subst 3741 3739 3738 3769 3767
+ 127 13
+ 213 3623
= 3772 1
+ 5 3730
= 3774 8
refl 3613
law 3776
subst 3775 2712 3237 3765 3777
all 3584
spec 34 127 572
spec 3779 1 3780
spec 2727 5 3781
subst 3773 3613 3738 3778 3782
= 3726 2725
refl 3644
law 3785
subst 3784 8 13 3006 3786
subst 3727 3771 3738 3783 3787
subst 3727 3738 3739 3770 3788
subst 3728 2712 112 3737 3789
subst 3727 113 17 3223 3790
mp 3724 3725 3791
intro 3792
mp 3723 572 3793
intro 3794
gen 3795
mp 116 572 3796
intro 3797
dne 3798
mp 3719 572 3799
intro 3800
gen 3801
mp 116 572 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
mp 126 3715 3810
intro 3811
= 2743 1
spec 106 0 572
= 2822 1
subst 3815 5 1 572 2992
mp 3813 3814 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 111 3812 3821
intro 3822
= 2735 176
spec 100 51 572
= 1 6
subst 3826 176 401 2757 2961
subst 2740 401 176 3827 2737
mp 3824 3825 3828
intro 3829
gen 3830
mp 103 3823 3831
intro 3832
spec 95 1 572
spec 3 1 572
mp 3 3834 3835
intro 3836
gen 3837
mp 98 3833 3838
intro 3839
= 2741 1
spec 90 0 572
mp 3841 3842 2747
intro 3843
gen 3844
mp 93 3840 3845
intro 3846
* 69 176
* 5 176
* 17 3849
= 3848 3850
imp 84 3851
all 3852
* 59 0
* 1 0
* 5 3855
= 3854 3856
ind 84
* 69 0
= 3859 1
= 0 1
* 5 0
* 17 0
= 3863 70
= 1 3862
mul0 1
law 3866
refl 3855
law 3868
subst 3865 3855 0 3867 3869
refl 3862
law 3871
subst 3864 0 3855 3870 3872
= 1 3863
mul0 5
law 3875
subst 3874 3862 0 3876 3872
subst 3861 3862 3856 3873 3877
mul0 59
law 3879
subst 3860 0 3856 3878 3880
mp 3857 3858 3881
* 112 17
* 3883 6
= 3884 1
+ 82 69
* 3883 5
+ 3887 3883
= 3888 1
+ 83 69
* 112 69
+ 3891 3883
= 3892 1
+ 59 5
* 17 3894
+ 69 17
* 112 3896
= 3897 3350
* 17 6
= 1 3899
mulS 5 1
law 3901
refl 3849
law 3903
subst 3900 3849 3894 3902 3904
refl 3895
law 3906
subst 3898 3894 3849 3905 3907
= 1 3897
+ 69 1
* 112 3910
+ 3891 3350
= 3911 3912
* 127 8
+ 772 3197
= 3914 3915
all 3916
spec 74 17 572
spec 3917 59 3918
spec 3913 5 3919
subst 3909 3895 3890 3920 3907
subst 3893 3895 3850 3908 3921
+ 1 3883
= 3888 3923
refl 3886
law 3925
subst 3924 82 83 572 3926
subst 3889 3890 3850 3922 3927
mulS 69 1
law 3929
subst 3885 3886 3850 3928 3930
intro 3931
gen 3932
mp 3853 3882 3933
gen 3934
gen 3935
mp 87 3847 3936
intro 3937
+ 112 17
* 3939 5
= 3940 1
* 1 18
* 5 3939
= 3943 1
+ 3342 64
+ 3196 3243
= 3946 1
+ 70 64
+ 148 3243
+ 148 1
= 3949 3950
spec 66 1 572
spec 65 5 3952
refl 3948
law 3954
subst 3951 64 59 3953 3955
+ 1 3243
= 3946 3957
spec 65 17 3952
refl 3945
law 3960
subst 3958 3342 70 3959 3961
subst 3947 3948 77 3956 3962
* 5 113
+ 3196 59
= 3964 3965
spec 74 1 572
spec 73 17 3967
spec 3966 5 3968
subst 3944 3945 77 3963 3969
* 3939 1
* 1 3939
= 3971 3972
spec 66 18 572
spec 3973 1 3974
subst 3941 3942 77 3970 3975
gen 3976
gen 3977
gen 3978
mp 81 3938 3979
intro 3980
* 17 2972
* 17 176
+ 69 3983
= 3982 3984
imp 72 3985
all 3986
* 5 2741
+ 59 3862
= 3988 3989
ind 72
* 17 2743
= 3992 1
= 69 1
+ 59 0
+ 69 0
= 3996 3910
refl 3995
law 3998
subst 3997 0 3862 3877 3999
= 1 3996
add0 59
law 4002
subst 4001 3995 59 4003 3999
subst 3994 3995 3989 4000 4004
= 3992 70
refl 3988
law 4007
subst 4006 2741 1 2747 4008
subst 3993 59 3989 4005 4009
mp 3990 3991 4010
* 112 2986
= 4012 1
* 17 9
s 18
* 112 4015
= 4016 1
+ 68 17
* 112 18
+ 4019 112
= 4020 1
+ 71 17
+ 3883 148
+ 4023 112
= 4024 1
+ 70 17
+ 69 4026
+ 148 112
+ 3883 4028
+ 3883 1
= 4029 4030
* 112 6
= 1 4032
mulS 17 1
law 4034
refl 3983
law 4036
subst 4033 3983 4026 4035 4037
refl 4027
law 4039
subst 4031 4026 3983 4038 4040
+ 4023 1
+ 3883 3950
= 4042 4043
* 127 112
+ 4045 5
+ 4046 1
+ 4045 8
= 4047 4048
all 4049
spec 23 69 572
spec 4050 70 4051
spec 4044 17 4052
subst 4025 4027 3984 4041 4053
= 4020 2091
refl 4018
law 4056
subst 4055 68 71 572 4057
subst 4021 4022 3984 4054 4058
mulS 17 8
law 4060
subst 4017 4018 3984 4059 4061
= 4012 3350
addS 5 1
law 4064
refl 3982
law 4066
subst 4063 2972 9 4065 4067
subst 4013 4014 3984 4062 4068
intro 4069
gen 4070
mp 3987 4011 4071
gen 4072
gen 4073
mp 75 3981 4074
intro 4075
= 3849 1415
imp 65 4077
all 4078
= 3855 48
ind 65
= 3862 1
* 0 5
= 1 4083
spec 49 1 572
refl 48
law 4086
subst 4084 48 0 4085 4087
subst 4082 0 48 4088 3867
mp 4080 4081 4089
= 3899 1
= 3896 1
+ 64 5
* 6 17
= 1 4094
spec 62 1 572
spec 61 5 4096
refl 1415
law 4098
subst 4095 1415 4093 4097 4099
= 3896 42
refl 3894
law 4102
subst 4101 59 64 572 4103
subst 4092 4093 1415 4100 4104
subst 4091 3894 1415 4105 3902
intro 4106
gen 4107
mp 4079 4090 4108
gen 4109
mp 67 4076 4110
intro 4111
* 6 176
+ 3849 176
= 4113 4114
imp 61 4115
all 4116
+ 3855 0
= 1574 4118
ind 61
= 1578 1
+ 3862 0
= 1 4122
add0 3855
law 4124
refl 4118
law 4126
subst 4123 4118 3855 4125 4127
subst 3861 3855 4118 4128 3870
subst 4121 0 4118 4129 1582
mp 4119 4120 4130
* 159 6
= 4132 1
+ 350 159
= 4134 1
+ 60 6
+ 69 5
+ 4137 159
= 4138 1
+ 60 5
s 4140
+ 4137 17
s 4142
= 4143 1
+ 3894 1
s 4145
+ 3896 5
s 4147
= 4148 1
+ 3894 176
+ 3896 6
= 4151 2974
refl 4150
law 4153
subst 4152 3894 3849 3905 4154
= 1 4151
addS 3894 1
law 4157
subst 4156 4150 4146 4158 4154
subst 4149 4150 4114 4155 4159
= 4143 176
+ 4137 1
+ 3910 5
= 4162 4163
+ 3883 5
+ 4165 1
+ 4030 5
= 4166 4167
all 4168
spec 29 59 572
spec 4169 1 4170
spec 4164 5 4171
refl 4141
law 4173
subst 4161 4140 4145 4172 4174
subst 4144 4146 4114 4160 4175
addS 60 5
law 4177
subst 4139 4141 4114 4176 4178
= 4134 2978
subst 4180 58 60 572 1720
subst 4135 4136 4114 4179 4181
mulS 6 1
law 4183
subst 4133 1718 4114 4182 4184
intro 4185
gen 4186
mp 4117 4131 4187
gen 4188
mp 63 4112 4189
intro 4190
* 51 176
= 4192 176
imp 56 4193
all 4194
* 51 0
= 4196 0
ind 56
mul0 51
law 4199
mp 4197 4198 4200
* 51 6
= 4202 1
+ 55 51
+ 331 51
= 4205 1
+ 55 0
s 4207
+ 331 0
s 4209
= 4210 1
s 55
= 332 176
refl 4212
law 4214
subst 4213 55 1 572 4215
= 4210 176
add0 55
law 4218
refl 4208
law 4220
subst 4217 4207 55 4219 4221
subst 4211 4212 176 4216 4222
addS 55 0
law 4224
subst 4206 4208 176 4223 4225
mulS 51 1
law 4227
subst 4203 4204 176 4226 4228
intro 4229
gen 4230
mp 4195 4201 4231
mp 57 4191 4232
intro 4233
* 5 51
= 4235 1
+ 3855 1
+ 3862 5
= 4238 1
= 4238 13
refl 4237
law 4241
subst 4240 3855 0 3867 4242
subst 4239 2 1 3835 4243
mulS 1 0
law 4245
subst 4236 4237 1 4244 4246
gen 4247
mp 54 4234 4248
intro 4249
* 0 176
= 4251 0
imp 49 4252
all 4253
* 0 0
= 4255 0
ind 49
mul0 0
law 4258
mp 4256 4257 4259
* 0 6
= 4261 1
+ 48 0
+ 4083 0
= 4264 1
add0 48
law 4266
subst 4265 48 0 572 4267
mulS 0 1
law 4269
subst 4262 4263 0 4268 4270
intro 4271
gen 4272
mp 4254 4260 4273
mp 50 4250 4274
intro 4275
= 113 25
imp 4277 2088
= 128 8
= 127 5
imp 4279 4280
all 4281
spec 40 17 572
spec 4282 5 4283
spec 4278 1 4284
= 135 1
= 3089 1
spec 14 5 2736
subst 4287 13 8 4288 572
subst 4286 42 8 4289 3132
mp 36 4285 4290
intro 4291
gen 4292
gen 4293
gen 4294
mp 47 4276 4295
intro 4296
+ 17 176
= 4298 2972
imp 4299 37
imp 38 4300
all 4301
= 2743 2741
imp 4303 104
ind 38
subst 3815 2741 1 2747 572
subst 1941 2743 1 4306 2995
intro 4307
mp 4304 4305 4308
= 3084 9
inj 25 8
law 4311
+ 112 6
= 4313 1
subst 4314 2972 9 4065 572
= 1 4313
addS 17 1
law 4317
refl 4298
law 4319
subst 4316 4298 3084 4318 4320
subst 3087 4298 9 4315 4321
mp 4310 4312 4322
mp 36 572 4323
intro 4324
intro 4325
gen 4326
mp 4302 4309 4327
gen 4328
gen 4329
mp 41 4297 4330
intro 4331
+ 112 18
= 4333 1
+ 3939 5
= 4335 1
+ 3623 1
+ 17 112
+ 4338 1
+ 17 113
= 4339 4340
spec 3601 17 3602
spec 4341 1 4342
= 4335 13
spec 3100 5 3101
refl 19
law 4346
subst 4344 18 3623 4345 4347
subst 4336 4337 31 4343 4348
= 1 4335
+ 3939 1
+ 112 25
= 4351 4352
= 3739 3644
all 4354
spec 23 17 572
spec 4355 5 4356
spec 4353 1 4357
subst 4350 19 20 4358 4347
subst 4334 19 31 4349 4359
gen 4360
gen 4361
gen 4362
mp 35 4332 4363
intro 4364
+ 17 13
+ 135 17
= 1 4367
spec 4355 1 4356
spec 3600 5 4369
refl 26
law 4371
subst 4368 26 4366 4370 4372
= 4333 113
refl 20
law 4375
subst 4374 8 13 3006 4376
subst 4334 4366 26 4373 4377
subst 4336 20 26 4378 4358
gen 4379
gen 4380
gen 4381
mp 30 4365 4382
intro 4383
+ 18 176
+ 17 2972
= 4385 4386
imp 21 4387
all 4388
+ 8 0
+ 5 2741
= 4390 4391
ind 21
+ 18 0
= 4394 1
= 18 25
= 1 2743
refl 2741
law 4398
subst 4397 2741 1 2747 4399
refl 8
law 4401
subst 4396 1 2741 4400 4402
add0 8
law 4404
subst 4395 8 4391 4403 4405
mp 4392 4393 4406
+ 3939 6
= 4408 1
s 19
s 4335
= 4411 1
s 20
s 4333
= 4414 1
+ 17 9
+ 112 4015
= 4417 113
= 1 2986
subst 4419 2972 9 4065 3053
refl 4416
law 4421
subst 4418 9 2972 4420 4422
= 1 4417
addS 17 8
law 4425
subst 4424 4416 4413 4426 4422
subst 4415 4416 4386 4423 4427
= 4411 176
refl 4410
law 4430
subst 4429 19 20 572 4431
subst 4412 4413 4386 4428 4432
addS 18 1
law 4434
subst 4409 4410 4386 4433 4435
intro 4436
gen 4437
mp 4389 4407 4438
gen 4439
gen 4440
mp 24 4384 4441
intro 4442
+ 176 5
= 2972 4444
imp 14 4445
all 4446
= 2741 2
ind 14
+ 0 5
= 1 4450
refl 2
law 4452
subst 4451 2 1 3835 4453
subst 3813 1 2 4454 2747
mp 4448 4449 4455
= 4015 1
s 13
+ 6 17
= 1 4459
spec 11 1 572
spec 10 5 4461
refl 4444
law 4463
subst 4460 4444 4458 4462 4464
= 4015 176
refl 9
law 4467
subst 4466 8 13 572 4468
subst 4457 4458 4444 4465 4469
subst 2987 9 4444 4470 4065
intro 4471
gen 4472
mp 4447 4456 4473
gen 4474
mp 16 4443 4475
intro 4476
+ 6 176
s 2972
= 4478 4479
imp 10 4480
all 4481
+ 176 0
= 4483 2742
ind 10
+ 6 0
= 4486 1
subst 2936 1 2741 4400 2961
add0 176
law 4489
subst 4487 176 2742 4488 4490
mp 4484 4485 4491
+ 159 6
= 4493 1
s 7
s 2988
= 4496 1
s 9
s 4015
= 4499 176
refl 4498
law 4501
subst 4500 9 2972 4420 4502
= 4496 176
refl 4495
law 4505
subst 4504 7 9 572 4506
subst 4497 4498 4479 4503 4507
addS 6 1
law 4509
subst 4494 4495 4479 4508 4510
intro 4511
gen 4512
mp 4482 4492 4513
gen 4514
mp 12 4477 4515
intro 4516
+ 0 176
= 4518 176
imp 3 4519
all 4520
+ 0 0
= 4522 0
ind 3
add0 0
law 4525
mp 4523 4524 4526
+ 0 6
= 4528 1
s 2
s 4450
= 4531 176
refl 4530
law 4533
subst 4532 2 1 572 4534
addS 0 1
law 4536
subst 4529 4530 176 4535 4537
intro 4538
gen 4539
mp 4521 4527 4540
mp 4 4517 4541"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) :=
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
