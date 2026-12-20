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
v n7
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n5
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
= 24 25
imp 105 9
all 106
imp 107 9
imp 108 69
all 109
all 110
s 33
+ 112 3
s 75
* 114 5
s 115
= 113 116
imp 117 9
all 118
imp 119 9
* 3 116
+ 121 33
= 13 122
imp 123 9
all 124
imp 125 9
imp 126 9
imp 120 127
imp 128 9
imp 129 9
imp 111 130
imp 131 9
imp 132 9
imp 22 133
imp 134 9
imp 135 9
all 136
imp 137 9
imp 138 9
all 139
imp 140 9
+ 13 1
* 142 3
= 5 143
imp 141 144
imp 104 145
all 146
all 147
all 148"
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
s 479
= 169 984
imp 985 89
all 986
imp 987 89
imp 988 381
all 989
all 990
s 226
* 992 5
s 993
= 385 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 112
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 89
imp 991 1008
imp 1009 89
imp 1010 89
imp 357 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
= 1 362
imp 1019 1020
imp 548 1021
all 1022
all 1023
all 1024
= 17 1
+ 17 51
* 1027 1
* 246 5
= 1029 1
* 1 17
+ 1 1031
+ 112 51
* 1033 5
= 1 1034
= 1034 1
+ 51 17
* 1037 1
+ 51 112
* 1039 5
= 1040 1
+ 55 70
+ 343 148
= 1043 1
+ 1 70
+ 5 148
= 1046 8
* 1 112
= 570 1048
hyp
spec 66 17 1050
spec 1049 1 1051
refl 1045
law 1053
subst 1047 70 1031 1052 1054
+ 1 148
= 1043 1056
spec 56 1 1050
refl 1042
law 1059
subst 1057 55 1 1058 1060
subst 1044 1045 1032 1055 1061
* 1039 1
+ 55 570
= 1063 1064
+ 51 5
* 1066 1
+ 55 59
= 1067 1068
all 1069
spec 80 51 1050
spec 1070 17 1071
spec 1065 1 1072
subst 1041 1042 1032 1062 1073
= 1034 64
+ 1 112
= 113 1076
spec 15 17 1050
spec 1077 51 1078
refl 1028
law 1080
subst 1075 1027 1037 1079 1081
subst 1036 1038 1032 1074 1082
subst 1035 1028 1032 1083 1081
= 1029 64
= 246 1
= 1 1033
= 1033 1
+ 17 0
s 1089
+ 112 0
s 1091
= 1092 193
add0 17
law 1094
refl 1090
law 1096
subst 1093 1089 17 1095 1097
addS 17 0
law 1099
subst 1088 1090 168 1098 1100
refl 1027
law 1102
subst 1087 1027 168 1101 1103
subst 1086 1027 1037 1079 1104
refl 514
law 1106
subst 1085 168 1037 1105 1107
subst 1030 1038 1032 1074 1108
subst 1030 1032 1028 1084 1109
= 224 994
imp 1111 89
all 1112
imp 1113 89
+ 999 127
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 1122 89
imp 991 1123
imp 1124 89
imp 1125 89
imp 357 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 169 871
imp 1135 89
all 1136
imp 1137 89
imp 1138 381
all 1139
all 1140
* 443 5
s 1142
= 224 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 127
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 1156 89
imp 1141 1157
imp 1158 89
imp 1159 89
imp 357 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
s 871
= 169 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 381
all 1174
all 1175
s 443
* 1177 5
s 1178
= 385 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 112
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1176 1193
imp 1194 89
imp 1195 89
imp 357 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
= 1 1029
imp 1204 1205
imp 1168 1206
= 169 904
imp 1208 89
all 1209
imp 1210 89
imp 1211 381
all 1212
all 1213
* 984 5
s 1215
= 224 1216
imp 1217 89
all 1218
imp 1219 89
* 1 1216
+ 1221 127
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1220 1227
imp 1228 89
imp 1229 89
imp 1214 1230
imp 1231 89
imp 1232 89
imp 357 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
s 904
= 169 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 381
all 1247
all 1248
s 984
* 1250 5
s 1251
= 385 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 112
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1249 1266
imp 1267 89
imp 1268 89
imp 357 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
= 1 231
imp 1277 1278
imp 1241 1279
all 1280
spec 1024 17 1050
spec 1281 1 1282
spec 1207 5 1283
mp 513 1284 1050
imp 769 381
all 1286
all 1287
+ 226 1
s 1029
= 1289 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 225
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1288 1304
imp 1305 89
imp 1306 89
imp 357 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 1 246
refl 168
law 1317
subst 1316 168 1037 1105 1318
subst 1088 1037 168 1319 1079
subst 1315 1027 168 1320 1050
mp 1134 1285 1321
subst 1026 514 1028 1110 1322
intro 1323
intro 1324
gen 1325
gen 1326
gen 1327
intro 1328
* 226 127
s 1330
+ 1331 1
= 1332 994
imp 1333 89
all 1334
imp 1335 89
+ 999 1330
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
imp 1344 89
imp 991 1345
imp 1346 89
imp 1347 89
imp 357 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 224 1179
imp 1357 89
all 1358
imp 1359 89
+ 1184 127
= 17 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1360 1366
imp 1367 89
imp 1368 89
imp 1176 1369
imp 1370 89
imp 1371 89
imp 357 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1204 104
imp 1380 1381
= 224 1252
imp 1383 89
all 1384
imp 1385 89
+ 1257 127
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1386 1392
imp 1393 89
imp 1394 89
imp 1249 1395
imp 1396 89
imp 1397 89
imp 357 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1277 104
imp 1406 1407
all 1408
spec 552 168 1050
spec 1409 1 1410
spec 1382 362 1411
mp 1019 1412 1050
= 385 1143
imp 1414 89
all 1415
imp 1416 89
+ 1148 112
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1141 1426
imp 1427 89
imp 1428 89
imp 357 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 443 112
s 1438
+ 1439 1
= 1440 1179
imp 1441 89
all 1442
imp 1443 89
+ 1184 1438
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1176 1453
imp 1454 89
imp 1455 89
imp 357 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1437 1464
spec 982 17 1050
spec 1465 5 1466
mp 548 1467 1050
mp 1356 1413 1468
intro 1469
intro 1470
gen 1471
gen 1472
gen 1473
mp 1025 1329 1474
intro 1475
* 443 225
s 1477
+ 1478 1
= 1479 1179
imp 1480 89
all 1481
imp 1482 89
+ 1184 1477
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 1491 89
imp 1176 1492
imp 1493 89
imp 1494 89
imp 357 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 7 654
imp 1504 89
all 1505
imp 1506 89
* 1 654
+ 1508 5
= 442 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
imp 1516 292
imp 1173 1517
all 1518
all 1519
imp 1520 89
imp 1491 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 784 292
imp 1246 1529
all 1530
all 1531
imp 1532 89
imp 1265 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
* 246 17
= 904 873
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 870 1547
imp 1548 89
imp 1549 292
imp 864 1550
all 1551
all 1552
imp 1553 89
imp 860 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
all 1562
all 1563
spec 896 5 1050
spec 1564 1 1565
spec 894 246 1566
spec 1541 1542 1567
* 984 442
s 1569
+ 1570 1
= 1571 1252
imp 1572 89
all 1573
imp 1574 89
+ 1257 1569
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 1249 1584
imp 1585 89
imp 1586 89
imp 357 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
v n10
s 1596
= 169 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 381
all 1602
all 1603
* 1169 479
s 1605
+ 1606 1
s 1169
* 1608 5
s 1609
= 1607 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 1605
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1604 1624
imp 1625 89
imp 1626 89
imp 357 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
= 112 350
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 348 1640
imp 1641 89
= 225 285
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 283 1647
imp 1648 89
= 225 373
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 371 1654
imp 1655 89
imp 1649 1656
imp 1246 1657
all 1658
all 1659
= 112 1576
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1575 1665
imp 1666 89
imp 1667 89
imp 1660 1668
imp 1669 89
imp 1670 89
imp 1642 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
spec 1633 5 1050
spec 1674 1 1050
* 51 112
s 1679
= 342 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 51
= 127 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
= 413 443
imp 1694 89
all 1695
imp 1696 89
= 413 984
imp 1698 89
all 1699
imp 1700 89
* 51 127
s 1702
= 7 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 5
= 225 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
* 51 17
s 1717
= 7 1718
imp 1719 89
all 1720
imp 1721 89
* 1 1718
+ 1723 5
= 112 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1716 1731
imp 1701 1732
spec 1519 0 1050
spec 1733 51 1734
spec 417 225 1050
mp 1697 1735 1736
mp 1693 1737 1050
mp 357 1050 1738
= 5 479
imp 1740 89
* 365 225
s 1742
= 364 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 362
= 442 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
+ 365 1
= 1757 1169
imp 1758 89
all 1759
imp 1760 89
s 246
+ 1762 1
= 1763 1242
imp 1764 89
all 1765
imp 1766 89
* 1762 442
s 1768
= 7 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 5
= 479 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
* 1762 127
s 1783
= 7 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 5
= 225 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1782 1797
imp 1767 1798
imp 880 1516
imp 1601 1800
all 1801
spec 1802 6 1050
spec 1799 58 1803
= 385 5
imp 1805 89
all 1806
imp 1807 89
= 1763 6
imp 1809 89
all 1810
imp 1811 89
imp 1808 1812
spec 175 6 1050
spec 1813 479 1814
mp 1138 1815 1050
mp 1761 1804 1816
= 385 904
imp 1818 89
all 1819
imp 1820 89
* 246 442
s 1822
= 7 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 5
= 479 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
+ 1290 1
= 1837 1769
imp 1838 89
all 1839
imp 1840 89
+ 1774 1029
= 479 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1836 1849
imp 1821 1850
= 169 1596
imp 1852 89
all 1853
imp 1854 89
* 365 479
s 1856
= 364 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 362
= 871 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 880 1870
imp 1855 1871
all 1872
spec 1873 5 1050
spec 1851 1 1874
mp 1138 1875 1050
all 1802
v n11
s 1878
= 169 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 914
all 1884
all 1885
= 385 1242
imp 1887 89
all 1888
imp 1889 89
imp 333 1836
imp 1890 1891
imp 1886 1892
v n12
s 1894
= 169 1895
imp 1896 89
all 1897
imp 1898 89
* 168 904
s 1900
= 7 1901
imp 1902 89
all 1903
imp 1904 89
* 1 1901
+ 1906 5
= 1596 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 880
imp 1899 1915
all 1916
all 1917
imp 1516 880
imp 1601 1919
imp 1918 1920
all 1921
* 168 1596
s 1923
= 7 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 5
= 1878 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 913
imp 769 1938
all 1939
all 1940
imp 784 913
imp 921 1942
imp 1941 1943
all 1944
all 1945
* 168 1878
s 1947
= 7 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 5
= 1894 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
= 1596 777
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 775 1966
imp 1967 89
imp 1961 1968
imp 769 1969
all 1970
all 1971
= 871 825
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 823 1977
imp 1978 89
imp 1979 1914
imp 921 1980
imp 1972 1981
all 1982
all 1983
all 1984
* 168 1894
s 1986
= 7 1987
imp 1988 89
all 1989
imp 1990 89
v n13
* 1 1987
+ 1993 5
= 1992 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1991 1999
imp 2000 89
imp 2001 784
imp 769 2002
all 2003
all 2004
imp 928 1937
imp 921 2006
imp 2005 2007
all 2008
all 2009
all 2010
all 2011
v n14
= 2013 906
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 903 2018
imp 2019 89
imp 2020 784
imp 769 2021
all 2022
all 2023
= 1894 777
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 775 2029
imp 2030 89
imp 928 2031
imp 921 2032
imp 2024 2033
all 2034
all 2035
all 2036
all 2037
all 2038
spec 937 225 1050
spec 2039 127 2040
spec 2012 112 2041
spec 1985 17 2042
spec 1946 984 2043
spec 1922 5 2044
spec 1893 1 2045
mp 1877 2046 1050
mp 1173 2047 1050
mp 292 2048 1050
mp 1516 1876 2049
mp 1756 1817 2050
intro 2051
= 25 871
imp 2053 89
all 2054
imp 2055 89
imp 1026 89
imp 2057 1808
imp 121 2058
spec 210 5 1050
spec 2059 479 2060
= 385 6
imp 2062 89
all 2063
imp 2064 89
imp 2065 121
spec 584 5 1050
spec 2066 479 2067
mp 1173 2068 1050
mp 2056 2061 2069
mp 1741 2070 1050
mp 1138 2052 2071
mp 380 1050 2072
intro 2073
* 6 17
s 2075
+ 2076 1
s 6
* 2078 127
s 2079
= 2077 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 2075
= 225 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
= 1 17
refl 5
law 2095
subst 2094 5 479 1050 2096
* 1242 5
s 2098
+ 2099 1
s 1242
* 2101 127
s 2102
= 2100 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 2098
= 225 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
* 1169 112
s 2117
= 7 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 5
= 127 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
+ 984 1
= 2132 2118
imp 2133 89
all 2134
imp 2135 89
+ 2123 479
= 127 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
+ 1169 1
* 1242 127
s 2146
= 2145 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 871
= 225 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
= 7 2147
imp 2161 89
all 2162
imp 2163 89
+ 2152 5
= 225 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
= 479 1
imp 2172 2173
imp 2160 2174
* 1597 225
s 2176
= 169 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 17
= 442 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
= 7 2177
imp 2191 89
all 2192
imp 2193 89
+ 2182 5
= 442 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 104
imp 2190 2203
all 2204
= 169 1823
imp 2206 89
all 2207
imp 2208 89
+ 1828 17
= 479 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 1836 104
imp 2217 2218
all 2219
all 2220
= 871 314
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 312 2226
imp 2227 89
= 871 326
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 325 2233
imp 2234 89
imp 2235 104
imp 2228 2236
all 2237
all 2238
all 2239
spec 339 112 1050
spec 2240 17 2241
spec 2221 479 2242
spec 2205 442 2243
spec 2175 1 2244
* 1169 225
s 2246
= 2132 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 479
= 442 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
= 2145 1169
imp 2261 89
all 2262
imp 2263 89
+ 1242 1
= 2265 1242
imp 2266 89
all 2267
imp 2268 89
* 1242 442
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 479 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 2172
imp 2269 2285
spec 1802 479 1050
spec 2286 442 2287
spec 92 984 1050
mp 2264 2288 2289
mp 2260 2290 1050
mp 2144 2245 2291
= 169 698
imp 2293 89
all 2294
imp 2295 89
* 1 698
+ 2297 17
= 225 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
subst 2305 5 479 1050 1050
mp 2131 2292 2306
subst 2116 442 1 2307 1050
subst 2093 479 5 2097 2308
mp 380 1050 2309
intro 2310
mp 1741 2074 2311
intro 2312
dne 2313
intro 2314
intro 2315
gen 2316
gen 2317
mp 1176 1050 2318
mp 1491 2319 1050
intro 2320
mp 1494 1739 2321
intro 2322
mp 1497 1678 2323
intro 2324
mp 1676 1677 2325
intro 2326
intro 2327
mp 1520 1050 1050
intro 2329
intro 2330
mp 1522 1050 2331
intro 2332
dne 2333
mp 1520 2328 2334
intro 2335
mp 1491 1050 1050
intro 2337
intro 2338
mp 1522 1050 2339
intro 2340
dne 2341
mp 1491 2336 2342
intro 2343
mp 1523 2344 1050
mp 1635 1050 2345
intro 2346
gen 2347
mp 1525 1050 2348
intro 2349
dne 2350
mp 1595 1050 2351
intro 2352
gen 2353
mp 1528 1568 2354
intro 2355
dne 2356
intro 2357
mp 860 1050 1050
intro 2359
intro 2360
mp 943 1050 2361
intro 2362
dne 2363
mp 860 2358 2364
intro 2365
mp 941 1050 1050
intro 2367
intro 2368
mp 943 1050 2369
intro 2370
dne 2371
mp 941 2366 2372
intro 2373
mp 944 1050 1050
intro 2375
intro 2376
mp 946 1050 2377
intro 2378
dne 2379
mp 944 2374 2380
intro 2381
mp 357 1050 1050
intro 2383
intro 2384
mp 946 1050 2385
intro 2386
dne 2387
mp 357 2382 2388
intro 2389
mp 947 2390 1050
mp 1503 1050 2391
intro 2392
gen 2393
mp 949 1050 2394
intro 2395
dne 2396
mp 1356 1050 2397
intro 2398
gen 2399
mp 952 1050 2400
intro 2401
dne 2402
intro 2403
gen 2404
gen 2405
mp 983 1476 2406
intro 2407
* 246 479
s 2409
= 7 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 5
= 871 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
imp 2423 89
all 2424
imp 913 89
all 2426
imp 2427 89
= 1596 285
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 283 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
all 2438
spec 440 442 1050
spec 2439 225 2440
spec 2428 5 2441
= 169 2410
imp 2443 89
all 2444
imp 2445 89
+ 2415 17
= 871 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
* 223 871
s 2455
= 7 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 5
= 904 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
= 169 657
imp 2470 89
all 2471
imp 2472 89
* 1 657
+ 2474 17
= 442 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
= 7 657
imp 2483 89
all 2484
imp 2485 89
+ 2474 5
= 442 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
* 223 442
s 2495
= 169 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 17
= 479 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
= 7 2496
imp 2510 89
all 2511
imp 2512 89
+ 2501 5
= 479 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2521 104
imp 2509 2522
* 226 479
s 2524
= 169 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 17
= 871 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
= 7 2525
imp 2539 89
all 2540
imp 2541 89
+ 2530 5
= 871 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 2550 104
imp 2538 2551
all 2552
* 246 871
s 2554
= 169 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 17
= 904 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
= 7 2555
imp 2569 89
all 2570
imp 2571 89
+ 2560 5
= 904 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 104
imp 2568 2581
all 2582
all 2583
= 1596 314
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 312 2589
imp 2590 89
= 1596 326
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 325 2596
imp 2597 89
imp 2598 104
imp 2591 2599
all 2600
all 2601
all 2602
spec 339 225 1050
spec 2603 127 2604
spec 2584 17 2605
spec 2553 1 2606
spec 2523 5 2607
= 385 127
imp 2609 89
all 2610
imp 2611 89
= 224 225
imp 2613 89
all 2614
imp 2615 89
imp 2469 2521
imp 2616 2617
imp 864 1915
all 2619
spec 2620 17 1050
spec 2618 1 2621
mp 2612 2622 1050
mp 2423 2623 1050
mp 2494 2608 2624
mp 2482 2625 1050
subst 2469 1 5 2626 1050
mp 2454 1050 2627
intro 2628
gen 2629
mp 2425 2442 2630
intro 2631
dne 2632
intro 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
gen 2639
gen 2640
gen 2641
gen 2642
mp 938 2408 2643
intro 2644
imp 641 600
imp 561 2646
all 2647
+ 225 17
+ 2649 1
= 2650 5
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 89
imp 561 2658
imp 2659 89
imp 2660 89
all 2661
+ 442 112
+ 2663 1
= 2664 5
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 603 2669
imp 2670 89
imp 2671 89
imp 561 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
spec 613 113 1050
spec 2677 5 2678
imp 913 292
imp 483 2680
all 2681
all 2682
imp 2683 89
imp 536 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 880 832
imp 864 2693
all 2694
all 2695
imp 2696 89
all 2697
+ 225 1
= 2699 5
imp 2700 89
all 2701
imp 2702 89
= 8 225
imp 2704 89
all 2705
imp 2706 89
imp 2707 600
imp 561 2708
all 2709
+ 442 1
= 2711 5
imp 2712 89
all 2713
imp 2714 89
imp 913 832
imp 483 2716
all 2717
all 2718
imp 2719 89
all 2720
imp 2721 89
imp 2715 2722
imp 2710 2723
imp 561 2724
+ 479 1
= 2726 5
imp 2727 89
all 2728
imp 2729 89
imp 1914 832
imp 769 2731
all 2732
all 2733
imp 2734 89
all 2735
imp 2736 89
imp 2730 2737
imp 603 2738
imp 561 2739
all 2740
+ 871 1
= 2742 5
imp 2743 89
all 2744
imp 2745 89
= 1878 777
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 775 2751
imp 2752 89
imp 2753 832
imp 769 2754
all 2755
all 2756
imp 2757 89
all 2758
imp 2759 89
imp 2746 2760
imp 603 2761
imp 561 2762
all 2763
all 2764
spec 845 127 1050
spec 2765 112 2766
spec 2741 17 2767
spec 2725 1 2768
mp 561 2769 1050
mp 2648 2770 1050
= 2699 2649
imp 2772 89
all 2773
imp 2774 89
= 2711 2663
imp 2776 89
all 2777
imp 2778 89
imp 2668 2715
imp 2779 2780
= 2726 17
imp 2782 89
all 2783
imp 2784 89
imp 108 2730
imp 2785 2786
all 2787
+ 127 5
spec 125 127 1050
spec 2788 2789 2790
spec 2781 1 2791
= 2789 2789
spec 2773 5 1050
refl 2789
law 2795
mp 2793 2794 2796
intro 2797
mp 2775 2792 2798
mp 2654 2799 1050
mp 2703 2771 2800
= 1289 1143
imp 2802 89
all 2803
imp 2804 89
+ 1148 225
= 17 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2805 2811
imp 2812 89
imp 1914 292
imp 1138 2814
all 2815
all 2816
imp 2817 89
imp 2813 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
* 226 112
s 2827
= 224 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 127
= 5 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
= 127 1509
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 1507 2846
imp 2847 89
= 112 1509
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 1507 2853
imp 2854 89
imp 2848 2855
imp 483 2856
all 2857
all 2858
imp 2859 89
imp 2841 2860
imp 2861 89
imp 2862 89
all 2863
imp 2707 689
imp 561 2865
all 2866
= 8 442
imp 2868 89
all 2869
imp 2870 89
imp 2871 755
imp 561 2872
all 2873
* 443 127
s 2875
= 169 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 17
= 5 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 225 777
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 775 2894
imp 2895 89
imp 2896 791
imp 1138 2897
all 2898
all 2899
imp 2900 89
imp 2889 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 596 2906
imp 2874 2907
imp 751 2908
imp 596 645
imp 561 2910
all 2911
= 5 2475
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2473 2917
imp 2918 89
= 442 873
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 870 2924
imp 2925 89
= 112 873
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 870 2931
imp 2932 89
imp 2926 2933
imp 769 2934
all 2935
all 2936
imp 2937 89
imp 2919 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 641 2943
imp 2912 2944
imp 637 2945
all 2946
spec 807 1 1050
spec 806 5 2948
spec 2947 112 2949
spec 2909 17 2950
mp 557 2951 1050
mp 2867 2952 1050
= 2664 17
imp 2954 89
all 2955
imp 2956 89
= 113 2663
imp 2958 89
all 2959
imp 2960 89
+ 479 127
= 128 2962
imp 2963 89
all 2964
imp 2965 89
+ 2962 1
= 2967 5
imp 2968 89
all 2969
imp 2970 89
imp 2971 817
imp 2966 2972
= 2699 17
imp 2974 89
all 2975
imp 2976 89
imp 108 2703
imp 2977 2978
all 2979
spec 125 17 1050
spec 2980 2649 2981
spec 2973 5 2982
+ 17 225
= 2984 2649
spec 2959 225 1050
spec 1077 225 1078
mp 2985 2986 2987
intro 2988
mp 2961 2983 2989
mp 2957 2990 1050
mp 117 2953 2991
+ 443 1
= 2993 1216
imp 2994 89
all 2995
imp 2996 89
+ 1221 442
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 1937 292
imp 1211 3006
all 3007
all 3008
imp 3009 89
imp 3005 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
spec 3016 1 1050
imp 913 2855
imp 483 3020
all 3021
all 3022
imp 3023 89
imp 2841 3024
imp 3025 89
spec 2821 17 1050
mp 2841 1050 1050
= 385 871
imp 3029 89
all 3030
imp 3031 89
= 225 1829
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 1827 3037
imp 3038 89
= 127 1829
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 1827 3044
imp 3045 89
imp 3039 3046
imp 3032 3047
= 225 873
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 870 3053
imp 3054 89
imp 2926 3055
imp 1211 3056
all 3057
spec 3058 5 1050
spec 3048 1 3059
mp 483 3060 1050
* 246 904
s 3062
= 7 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 5
= 1596 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3076 3039
imp 3032 3077
imp 1937 2926
imp 1211 3079
all 3080
spec 3081 5 1050
spec 3078 1 3082
mp 483 3083 1050
mp 913 3084 1050
mp 2848 3061 3085
intro 3086
intro 3087
gen 3088
gen 3089
mp 3023 3028 3090
intro 3091
mp 3026 3027 3092
intro 3093
mp 2823 3019 3094
intro 3095
intro 3096
mp 2859 1050 1050
intro 3098
intro 3099
mp 2861 1050 3100
intro 3101
dne 3102
mp 2859 3097 3103
intro 3104
intro 3028
intro 3106
mp 2861 1050 3107
intro 3108
dne 3109
mp 2841 3105 3110
intro 3111
mp 2862 3112 1050
mp 3018 1050 3113
intro 3114
gen 3115
mp 2864 2992 3116
intro 3117
dne 3118
mp 2826 1050 3119
intro 3120
gen 3121
mp 2698 2801 3122
intro 3123
dne 3124
intro 3125
mp 2654 1050 1050
intro 3127
intro 3128
mp 2656 1050 3129
intro 3130
dne 3131
mp 2654 3126 3132
intro 3133
mp 2648 1050 1050
intro 3135
intro 3136
mp 2656 1050 3137
intro 3138
dne 3139
mp 2648 3134 3140
intro 3141
mp 2657 1050 1050
intro 3143
intro 3144
mp 2659 1050 3145
intro 3146
dne 3147
mp 2657 3142 3148
intro 3149
mp 561 1050 1050
intro 3151
intro 3152
mp 2659 1050 3153
intro 3154
dne 3155
mp 561 3150 3156
intro 3157
mp 2660 3158 1050
mp 2692 1050 3159
intro 3160
gen 3161
mp 2662 2679 3162
intro 3163
dne 3164
gen 3165
gen 3166
gen 3167
gen 3168
mp 897 2645 3169
intro 3170
= 169 127
imp 3172 89
all 3173
imp 3174 89
imp 880 2855
imp 3175 3176
all 3177
all 3178
imp 3179 89
all 3180
imp 3181 89
imp 596 3182
all 3183
= 25 17
imp 3185 89
all 3186
imp 3187 89
spec 3183 5 1050
spec 92 5 1050
mp 3188 3189 3190
intro 3191
= 169 223
imp 3193 89
all 3194
imp 3195 89
imp 3196 3176
all 3197
all 3198
imp 3199 89
all 3200
imp 3201 89
imp 696 3202
imp 3183 3203
all 3204
= 2 17
imp 3206 89
all 3207
imp 3208 89
imp 361 833
all 3210
all 3211
imp 3212 89
all 3213
imp 3214 89
imp 3209 3215
ind 3183
= 0 285
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 283 3222
imp 3223 89
imp 1516 3224
imp 361 3225
all 3226
all 3227
spec 3213 0 1050
= 169 17
imp 3230 89
all 3231
imp 3232 89
spec 181 5 1050
= 385 0
imp 3235 89
all 3236
imp 3237 89
imp 97 1808
imp 3238 3239
= 224 17
imp 3241 89
all 3242
imp 3243 89
= 224 5
imp 3245 89
all 3246
imp 3247 89
imp 108 3248
imp 3244 3249
all 3250
spec 125 6 1050
spec 3251 0 3252
spec 3240 5 3253
mp 361 3254 1050
spec 97 5 1050
mp 3209 3255 3256
mp 3233 3234 3257
intro 3258
dne 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 3228 3229 3264
intro 3265
intro 3266
mp 3216 3217 3267
mp 596 1050 1050
= 169 226
imp 3270 89
all 3271
imp 3272 89
imp 913 791
imp 3273 3274
all 3275
all 3276
imp 3277 89
all 3278
imp 3279 89
imp 1836 89
all 3281
imp 880 89
all 3283
imp 3284 89
= 904 285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 283 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
all 3295
spec 440 225 1050
spec 3296 127 3297
spec 3285 5 3298
imp 1914 2933
imp 447 3300
all 3301
all 3302
imp 3303 89
all 3304
imp 3305 89
* 223 225
s 3307
= 169 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 17
= 5 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3055 2933
imp 864 3322
all 3323
all 3324
imp 3325 89
imp 3321 3326
imp 3327 89
imp 3328 89
all 3329
= 413 225
imp 3331 89
all 3332
imp 3333 89
= 59 442
imp 3335 89
all 3336
imp 3337 89
imp 2707 3338
imp 561 3339
all 3340
* 226 442
s 3342
= 169 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 17
= 5 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
= 442 906
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 903 3361
imp 3362 89
= 112 906
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 903 3368
imp 3369 89
imp 3363 3370
imp 483 3371
all 3372
all 3373
imp 3374 89
imp 3356 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 2707 3380
imp 3341 3381
imp 3334 3382
= 413 442
imp 3384 89
all 3385
imp 3386 89
= 59 479
imp 3388 89
all 3389
imp 3390 89
imp 596 3391
imp 561 3392
all 3393
= 5 2447
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 2446 3399
imp 3400 89
= 479 1907
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 1905 3406
imp 3407 89
= 112 1907
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 1905 3413
imp 3414 89
imp 3408 3415
imp 769 3416
all 3417
all 3418
imp 3419 89
imp 3401 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2871 3425
imp 3394 3426
imp 3387 3427
all 3428
= 871 777
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 775 3434
imp 3435 89
imp 3436 791
imp 769 3437
all 3438
all 3439
imp 3440 89
imp 765 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 596 3446
imp 758 3447
imp 751 3448
all 3449
all 3450
spec 807 5 1050
spec 3451 112 3452
spec 3429 17 3453
spec 3383 1 3454
mp 637 3455 1050
= 8 479
imp 3457 89
all 3458
imp 3459 89
imp 3460 3338
imp 561 3461
spec 3462 1 1050
mp 561 3463 1050
= 128 442
imp 3465 89
all 3466
imp 3467 89
= 25 225
imp 3469 89
all 3470
imp 3471 89
imp 2703 108
imp 3472 3473
spec 125 1 1050
spec 124 112 3475
spec 3474 225 3476
mp 641 3477 1050
mp 3468 3478 1050
mp 2871 3464 3479
intro 3480
intro 3481
gen 3482
mp 648 3456 3483
= 2726 127
imp 3485 89
all 3486
imp 3487 89
imp 2746 108
imp 2056 3489
spec 124 442 3475
spec 3490 112 3491
* 223 479
s 3493
= 7 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 5
= 871 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
= 8 871
imp 3508 89
all 3509
imp 3510 89
imp 3507 3511
= 8 904
imp 3513 89
all 3514
imp 3515 89
imp 913 3516
all 3517
= 8 1596
imp 3519 89
all 3520
imp 3521 89
imp 2435 3522
all 3523
all 3524
spec 812 442 1050
spec 3525 225 3526
spec 3518 17 3527
spec 3512 1 3528
mp 1836 3529 1050
mp 3460 3492 3530
mp 3488 3531 1050
mp 641 3484 3532
imp 1937 3370
imp 988 3534
all 3535
all 3536
imp 3537 89
all 3538
imp 3539 89
spec 3538 1 1050
= 5 225
imp 3542 89
= 385 479
imp 3544 89
all 3545
imp 3546 89
= 442 2573
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 2572 3552
imp 3553 89
= 127 2573
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 2572 3559
imp 3560 89
imp 3554 3561
imp 3547 3562
= 225 1907
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 1905 3568
imp 3569 89
imp 3408 3570
imp 1138 3571
all 3572
spec 3573 5 1050
spec 3563 1 3574
mp 864 3575 1050
* 246 1596
s 3577
= 7 3578
imp 3579 89
all 3580
imp 3581 89
* 1 3578
+ 3583 5
= 1878 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3582 3589
imp 3590 89
imp 3591 3554
imp 3547 3592
imp 1961 3408
imp 1138 3594
all 3595
spec 3596 5 1050
spec 3593 1 3597
mp 864 3598 1050
mp 1914 3599 1050
mp 3055 3576 3600
intro 3601
= 25 442
imp 3603 89
all 3604
imp 3605 89
spec 2059 225 2060
spec 2066 225 2067
mp 447 3608 1050
mp 3606 3607 3609
mp 3543 3610 1050
mp 864 3602 3611
mp 2933 1050 3612
intro 3613
* 6 871
s 3615
= 169 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 17
= 127 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
subst 2094 5 225 1050 2096
* 443 904
s 3631
= 7 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 5
= 1596 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
* 984 871
s 3646
= 7 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 5
= 127 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
= 224 3632
imp 3661 89
all 3662
imp 3663 89
+ 3637 127
= 1596 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
* 984 1596
s 3673
= 1289 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 225
= 1878 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
= 7 3674
imp 3688 89
all 3689
imp 3690 89
+ 3679 5
= 1878 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
= 127 1
imp 3699 3700
imp 3687 3701
* 1169 1878
s 3703
= 169 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 17
= 1894 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
= 7 3704
imp 3718 89
all 3719
imp 3720 89
+ 3709 5
= 1894 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 104
imp 3717 3730
all 3731
* 246 1894
s 3733
= 169 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 17
= 1992 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
= 7 3734
imp 3748 89
all 3749
imp 3750 89
+ 3739 5
= 1992 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 104
imp 3747 3760
all 3761
all 3762
= 2013 314
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 312 3768
imp 3769 89
= 2013 326
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 325 3775
imp 3776 89
imp 3777 104
imp 3770 3778
all 3779
all 3780
all 3781
spec 339 904 1050
spec 3782 871 3783
spec 3763 225 3784
spec 3732 112 3785
spec 3702 1 3786
mp 3672 3787 1050
mp 3645 3788 1050
subst 3660 112 1 3789 1050
intro 3790
* 6 1596
s 3792
= 169 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 17
= 1878 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
= 1 442
refl 225
law 3808
subst 3807 225 5 3630 3809
subst 3806 5 225 3810 1050
mp 3645 3791 3811
subst 3629 225 5 3630 3812
mp 2933 1050 3813
intro 3814
mp 3543 3614 3815
intro 3816
dne 3817
intro 3818
intro 3819
gen 3820
gen 3821
mp 3303 3541 3822
intro 3823
intro 3824
mp 3325 1050 1050
intro 3826
intro 3827
mp 3327 1050 3828
intro 3829
dne 3830
mp 3325 3825 3831
intro 3832
mp 3321 1050 1050
intro 3834
intro 3835
mp 3327 1050 3836
intro 3837
dne 3838
mp 3321 3833 3839
intro 3840
mp 3328 3841 1050
mp 3540 1050 3842
intro 3843
gen 3844
mp 3330 3533 3845
intro 3846
dne 3847
mp 3306 1050 3848
intro 3849
gen 3850
mp 3282 3299 3851
intro 3852
dne 3853
mp 3280 1050 3854
intro 3855
gen 3856
mp 3181 3269 3857
intro 3858
dne 3859
intro 3860
= 25 168
imp 3862 89
all 3863
imp 3864 89
imp 186 108
imp 3865 3866
spec 124 193 3475
spec 3867 17 3868
spec 102 1 1050
mp 102 3869 3870
mp 696 3871 1050
mp 596 3861 3872
intro 3873
intro 3874
gen 3875
mp 3205 3268 3876
mp 3184 3192 3877
intro 3878
intro 3879
intro 3880
gen 3881
gen 3882
gen 3883
gen 3884
mp 846 3171 3885
intro 3886
mp 289 1050 1050
intro 3888
intro 3889
mp 291 1050 3890
intro 3891
dne 3892
+ 5 284
= 3894 127
spec 3470 284 1050
* 5 308
+ 17 3897
= 3898 1
= 1 225
refl 127
law 3901
subst 3900 127 285 1050 3902
= 25 42
spec 15 5 1050
spec 3904 284 3905
subst 3899 285 127 3903 3906
mp 3895 3896 3907
intro 3908
mp 3472 1050 3909
intro 3910
gen 3911
mp 288 3893 3912
intro 3913
dne 3914
intro 3915
gen 3916
gen 3917
gen 3918
gen 3919
mp 813 3887 3920
intro 3921
= 7 127
imp 3923 89
all 3924
imp 3925 89
* 6 225
s 3927
* 3928 1
* 3308 17
s 3930
= 3929 3931
imp 3932 89
all 3933
imp 3934 89
imp 3926 3935
all 3936
imp 3937 89
all 3938
imp 204 645
imp 561 3940
all 3941
* 6 442
s 3943
* 3944 1
* 1823 17
s 3946
= 3945 3947
imp 3948 89
all 3949
imp 3950 89
imp 696 3951
all 3952
imp 3953 89
all 3954
imp 3955 89
imp 3942 3956
imp 637 3957
spec 713 17 1050
spec 3958 5 3959
mp 751 3960 1050
mp 758 3961 1050
= 385 3308
imp 3963 89
all 3964
imp 3965 89
+ 3313 112
= 5 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 880 2933
imp 864 3975
all 3976
all 3977
imp 3978 89
imp 3974 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
* 308 5
s 3985
* 307 225
+ 3987 17
* 3986 3988
+ 225 3989
= 3990 314
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 312 3995
imp 3996 89
* 3343 112
s 3998
* 3342 479
+ 4000 127
* 3999 4001
+ 479 4002
= 4003 777
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 775 4008
imp 4009 89
imp 784 4010
imp 769 4011
all 4012
all 4013
imp 4014 89
imp 3997 4015
imp 4016 89
s 293
* 278 127
+ 4019 5
* 4018 4020
+ 127 4021
spec 3982 4022 1050
= 25 307
imp 4024 89
all 4025
imp 4026 89
imp 121 2065
spec 175 5 1050
spec 4028 278 4029
= 128 307
imp 4031 89
all 4032
imp 4033 89
= 25 127
imp 4035 89
all 4036
imp 4037 89
= 113 225
imp 4039 89
all 4040
imp 4041 89
imp 2703 121
imp 4042 4043
= 128 17
imp 4045 89
all 4046
imp 4047 89
imp 108 817
imp 4048 4049
all 4050
spec 125 5 1050
spec 4051 112 4052
spec 4044 278 4053
mp 4038 4054 1050
+ 1702 1
= 4056 307
imp 4057 89
all 4058
imp 4059 89
= 128 1702
imp 4061 89
all 4062
imp 4063 89
* 51 225
= 2699 4065
imp 4066 89
all 4067
imp 4068 89
+ 4065 1
= 4070 5
imp 4071 89
all 4072
imp 4073 89
imp 4074 2703
imp 4069 4075
= 2711 17
imp 4077 89
all 4078
imp 4079 89
imp 108 2715
imp 4080 4081
all 4082
spec 125 112 1050
spec 4083 1679 4084
spec 4076 278 4085
= 112 1679
imp 3700 2703
spec 110 112 1050
spec 4088 1679 4089
= 1 1702
spec 56 112 1050
refl 1679
law 4093
subst 4091 1679 112 4092 4094
mp 4087 4090 4095
mp 4064 4086 4096
= 128 127
imp 4098 89
all 4099
imp 4100 89
= 413 246
imp 4102 89
all 4103
imp 4104 89
= 413 223
imp 4106 89
all 4107
imp 4108 89
= 4070 231
imp 4110 89
all 4111
imp 4112 89
imp 2703 4113
imp 4109 4114
= 413 226
imp 4116 89
all 4117
imp 4118 89
+ 1717 1
= 4120 487
imp 4121 89
all 4122
imp 4123 89
imp 108 4124
imp 4119 4125
all 4126
= 4120 148
imp 4128 89
all 4129
imp 4130 89
imp 108 4131
imp 751 4132
all 4133
all 4134
spec 157 51 1050
spec 4135 168 4136
spec 4127 112 4137
spec 4115 112 4138
spec 417 17 1050
mp 4105 4139 4140
spec 92 112 1050
mp 4101 4141 4142
mp 4060 4097 4143
mp 4034 4055 4144
mp 4027 4030 4145
mp 312 1050 4146
* 1 4020
+ 4148 127
* 4149 279
+ 4150 5
= 4022 4151
spec 3992 4149 1050
s 728
* 4154 3988
+ 225 4155
* 1 3988
+ 4157 225
* 4158 308
+ 4159 17
= 4156 4160
* 3308 1
s 4162
* 3307 442
+ 4164 5
* 4163 4165
+ 442 4166
* 1 4165
+ 4168 442
* 4169 3308
+ 4170 5
= 4167 4171
all 4172
* 3343 1
s 4174
* 3342 17
+ 4176 5
* 4175 4177
+ 17 4178
* 1 4177
+ 4180 17
* 4181 3343
+ 4182 5
= 4179 4183
all 4184
all 4185
spec 726 278 1050
spec 4186 127 4187
spec 4173 5 4188
spec 4161 1 4189
mp 4152 4153 4190
intro 4191
mp 3994 4147 4192
intro 4193
mp 3997 1050 4194
* 771 1
= 4196 4002
imp 4197 89
all 4198
imp 4199 89
* 2410 1
= 4201 5
imp 4202 89
all 4203
imp 4204 89
+ 871 5
= 4206 2447
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 2446 4211
imp 4212 89
imp 4205 4213
imp 2454 4214
+ 4164 112
* 3931 4216
= 169 2456
imp 4218 89
all 4219
imp 4220 89
+ 2461 17
= 904 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
* 2456 1
= 4230 5
imp 4231 89
all 4232
imp 4233 89
+ 904 5
= 4235 4222
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4221 4240
imp 4241 89
imp 4234 4242
imp 4229 4243
all 4244
= 169 3063
imp 4246 89
all 4247
imp 4248 89
+ 3068 17
= 1596 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
* 3063 1
= 4258 5
imp 4259 89
all 4260
imp 4261 89
+ 1596 5
= 4263 4250
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4249 4268
imp 4269 89
imp 4262 4270
imp 4257 4271
all 4272
all 4273
= 1878 314
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 312 4279
imp 4280 89
+ 1878 5
= 4282 314
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 312 4287
imp 4288 89
imp 732 4289
imp 4281 4290
all 4291
all 4292
all 4293
spec 746 442 1050
spec 4294 225 4295
spec 4274 5 4296
spec 4245 1 4297
spec 4215 4217 4298
mp 784 4299 1050
= 4196 3999
imp 4301 89
all 4302
imp 4303 89
* 443 479
s 4305
* 4306 127
s 4307
= 4201 4308
imp 4309 89
all 4310
imp 4311 89
* 4308 5
= 4201 4313
imp 4314 89
all 4315
imp 4316 89
imp 4312 4317
= 4230 17
imp 4319 89
all 4320
imp 4321 89
= 4230 69
imp 4323 89
all 4324
imp 4325 89
imp 4322 4326
all 4327
spec 581 3928 1050
spec 4328 3931 4329
spec 4318 4216 4330
= 7 442
imp 4332 89
all 4333
imp 4334 89
* 6 479
s 4336
* 4337 1
= 4338 4308
imp 4339 89
all 4340
imp 4341 89
imp 4335 4342
spec 4343 5 1050
mp 769 4344 1050
mp 4304 4331 4345
mp 4200 4300 4346
intro 4347
intro 4348
gen 4349
gen 4350
mp 4014 4195 4351
intro 4352
mp 4017 4023 4353
intro 4354
mp 3984 1050 4355
intro 4356
gen 4357
mp 3939 3962 4358
intro 4359
dne 4360
intro 4361
intro 4362
intro 4363
gen 4364
gen 4365
gen 4366
gen 4367
mp 808 3922 4368
intro 4369
mp 312 1050 1050
intro 4371
intro 4372
mp 320 1050 4373
intro 4374
dne 4375
mp 312 1050 4376
mp 318 1050 1050
intro 4378
intro 4379
mp 320 1050 4380
intro 4381
dne 4382
+ 442 17
= 4384 3967
imp 4385 89
all 4386
imp 4387 89
= 4162 17
imp 4389 89
all 4390
+ 479 112
+ 3348 127
= 4392 4393
imp 4394 89
all 4395
imp 4396 89
* 8 3308
+ 4398 112
= 4384 4399
spec 4395 8 1050
* 18 3343
+ 4402 127
= 1076 4403
* 5 3308
+ 4405 112
= 1 479
refl 442
law 4408
subst 4407 442 4406 1050 4409
* 17 3343
+ 4411 127
+ 4412 1
= 4413 4403
= 1 112
* 3343 5
= 1 4416
refl 4162
law 4418
subst 4417 4162 17 1050 4419
refl 17
law 4421
subst 4415 17 4162 4420 4422
+ 4412 4416
= 4424 1
* 127 225
* 1 4426
* 1 225
* 5 4426
* 5 225
+ 4430 112
+ 4429 4431
+ 5 4432
+ 4428 4433
+ 4427 4434
+ 1 4435
= 1 4403
= 4403 1
+ 4429 4430
+ 5 4439
+ 4428 4440
+ 4427 4441
+ 1 4442
+ 4443 112
* 225 442
* 5 4445
* 5 442
* 17 4445
* 17 442
+ 4448 4449
+ 17 4450
+ 4447 4451
+ 4446 4452
+ 5 4453
+ 4454 127
= 4455 1
+ 4442 112
+ 1 4457
+ 4453 127
+ 5 4459
= 4460 8
= 4459 1
+ 4441 112
+ 4427 4463
+ 4452 127
+ 4446 4465
+ 4446 1
= 4466 4467
= 4465 1
+ 4440 112
+ 4428 4470
+ 4451 127
+ 4447 4472
+ 4447 1
= 4473 4474
= 4472 1
+ 4439 112
+ 5 4477
+ 4450 127
+ 17 4479
= 4480 25
+ 4450 1
+ 4449 1
+ 4448 4483
= 4482 4484
* 442 479
* 112 4486
+ 4487 5
+ 4488 1
+ 4487 8
= 4489 4490
all 4491
spec 23 4429 1050
spec 4492 4430 4493
spec 4485 112 4494
refl 4478
law 4496
subst 4481 4477 4432 4495 4497
+ 4451 1
+ 17 4482
= 4499 4500
+ 112 8
= 159 4502
all 4503
spec 23 5 1050
spec 4504 4439 4505
spec 4501 112 4506
subst 4476 4478 4433 4498 4507
refl 4471
law 4509
subst 4475 4470 4433 4508 4510
+ 4452 1
+ 4447 4499
= 4512 4513
* 17 479
+ 4515 5
+ 4516 1
+ 4515 8
= 4517 4518
all 4519
spec 23 4428 1050
spec 4520 4440 4521
spec 4514 112 4522
subst 4469 4471 4434 4511 4523
refl 4464
law 4525
subst 4468 4463 4434 4524 4526
+ 4453 1
+ 4446 4512
= 4528 4529
* 17 4486
+ 4531 5
+ 4532 1
+ 4531 8
= 4533 4534
all 4535
spec 23 4427 1050
spec 4536 4441 4537
spec 4530 112 4538
subst 4462 4464 4435 4527 4539
refl 4458
law 4541
subst 4461 4457 4435 4540 4542
+ 4454 1
+ 5 4528
= 4544 4545
spec 23 1 1050
spec 22 4442 4547
spec 4546 112 4548
subst 4456 4458 4436 4543 4549
+ 1 127
= 4403 4551
= 4402 1
+ 4426 225
+ 51 4554
* 13 4555
+ 5 17
+ 4445 442
+ 51 4558
* 4557 4559
= 4560 1
+ 4427 4428
+ 1 4562
+ 4563 4440
+ 4446 4447
+ 5 4565
+ 4566 4451
= 4567 1
+ 4562 4440
+ 1 4569
+ 4565 4451
+ 5 4571
= 4572 8
+ 4565 1
+ 4446 4474
= 4574 4575
spec 4536 4428 4537
spec 4576 4440 4577
refl 4570
law 4579
subst 4573 4569 4442 4578 4580
+ 4566 1
+ 5 4574
= 4582 4583
spec 22 4562 4547
spec 4584 4440 4585
subst 4568 4570 4443 4581 4586
* 1 4555
* 5 4555
+ 4588 4589
* 5 4559
* 17 4559
+ 4591 4592
= 4593 1
+ 4563 4589
+ 4566 4592
= 4596 4582
= 4592 1
* 5 51
* 5 4554
+ 4599 4600
* 17 51
* 17 4558
+ 4602 4603
= 4604 1
+ 5 4600
+ 17 4603
= 4607 25
+ 4445 1
* 17 4609
+ 4448 70
= 4610 4611
* 112 8
+ 148 570
= 4613 4614
all 4615
spec 74 5 1050
spec 4616 4426 4617
spec 4612 225 4618
refl 4606
law 4620
subst 4608 4600 4439 4619 4621
+ 1 4603
= 4604 4623
spec 53 5 1050
refl 4601
law 4626
subst 4624 4599 5 4625 4627
subst 4605 4606 4440 4622 4628
* 17 413
+ 4602 70
= 4630 4631
spec 4616 51 4617
spec 4632 4554 4633
subst 4598 4601 4440 4629 4634
refl 4595
law 4636
subst 4597 4589 4440 4635 4637
+ 1 4592
= 4593 4639
= 4591 1
* 1 4554
+ 52 4642
* 5 4558
+ 4599 4644
= 4645 1
+ 1 4642
+ 5 4644
= 4648 8
* 5 4609
+ 4446 59
= 4650 4651
spec 74 1 1050
spec 73 4426 4653
spec 4652 225 4654
refl 4647
law 4656
subst 4649 4642 4562 4655 4657
+ 1 4644
= 4645 4659
spec 53 1 1050
refl 4643
law 4662
subst 4660 52 1 4661 4663
subst 4646 4647 4563 4658 4664
* 5 413
+ 4599 59
= 4666 4667
spec 73 51 4653
spec 4668 4554 4669
subst 4641 4643 4563 4665 4670
refl 4590
law 4672
subst 4640 4588 4563 4671 4673
subst 4594 4595 4564 4638 4674
* 4557 1
+ 59 70
= 4676 4677
spec 80 1 1050
spec 79 5 4679
spec 4678 4555 4680
subst 4561 4590 4564 4675 4681
subst 4561 4564 4443 4587 4682
* 13 3308
* 4557 3343
= 4685 4676
= 3343 1
+ 4554 51
+ 4558 51
= 4689 1
+ 51 225
+ 4426 4691
+ 4445 413
+ 51 4609
= 4693 4694
+ 4486 8
+ 4486 1
+ 5 4697
= 4696 4698
all 4699
spec 34 4426 1050
spec 4700 51 4701
spec 4695 225 4702
+ 225 51
+ 4426 4704
+ 442 51
+ 4445 4706
= 4707 4609
+ 1 442
= 2711 4709
spec 15 225 1050
spec 4710 51 4711
refl 4705
law 4713
subst 4708 4704 4691 4712 4714
+ 4558 1
+ 4445 2711
= 4716 4717
+ 4486 5
+ 4719 1
= 4720 4696
all 4721
spec 23 4426 1050
spec 4722 225 4723
spec 4718 51 4724
subst 4690 4705 4692 4715 4725
subst 4690 4692 4555 4703 4726
s 4554
= 1 4689
+ 4554 0
s 4730
+ 4558 0
s 4732
= 4733 193
add0 4554
law 4735
refl 4731
law 4737
subst 4734 4730 4554 4736 4738
addS 4554 0
law 4740
subst 4690 4731 4728 4739 4741
refl 4688
law 4743
subst 4729 4688 4728 4742 4744
= 3343 193
= 3342 1
+ 51 127
* 4748 225
* 4691 442
= 4750 1
+ 225 4426
spec 4710 4426 4711
+ 4065 4426
* 51 442
+ 4755 4445
+ 1 4445
= 4756 4757
spec 56 225 1050
refl 4754
law 4760
subst 4758 4065 225 4759 4761
* 4691 1
* 225 1
+ 55 4764
= 4763 4765
spec 1070 127 1071
spec 4766 225 4767
subst 4751 4754 4752 4762 4768
subst 4751 4752 4554 4753 4769
* 1 442
= 3342 4771
= 226 1
+ 127 51
+ 1 225
= 2699 4775
spec 15 127 1050
spec 4776 51 4777
= 1 4704
= 4704 1
+ 127 0
s 4781
+ 225 0
s 4783
= 4784 193
add0 127
law 4786
refl 4782
law 4788
subst 4785 4781 127 4787 4789
addS 127 0
law 4791
subst 4780 4782 223 4790 4792
refl 4774
law 4794
subst 4779 4774 223 4793 4795
subst 4773 4774 4748 4778 4796
refl 3307
law 4798
subst 4772 223 4748 4797 4799
subst 4747 4749 4554 4770 4800
refl 3308
law 4802
subst 4746 3307 4554 4801 4803
subst 4687 4728 4688 4745 4804
subst 4687 4688 4555 4727 4805
refl 4684
law 4807
subst 4686 3308 4555 4806 4808
= 4402 3348
spec 3904 1 3905
refl 4398
law 4812
subst 4810 8 13 4811 4813
subst 4553 4684 4556 4809 4814
subst 4553 4556 4443 4683 4815
refl 4399
law 4817
subst 4552 4398 4443 4816 4818
subst 4438 4444 4436 4550 4819
subst 4437 4399 4436 4820 4818
+ 4433 4563
+ 4449 127
+ 4448 4823
+ 17 4824
+ 4825 4566
= 4826 1
+ 4428 4432
+ 4427 4828
+ 1 4829
+ 5 4830
+ 4447 4824
+ 4446 4832
+ 5 4833
+ 17 4834
= 4835 1
+ 5 4829
+ 1 4837
+ 17 4833
+ 5 4839
= 4840 8
= 4839 1
+ 5 4828
+ 4427 4843
+ 17 4832
+ 4446 4845
= 4846 4467
+ 17 4474
+ 4447 25
= 4848 4849
+ 5 113
= 4502 4851
all 4852
spec 34 5 1050
spec 4853 4428 4854
spec 4850 4432 4855
refl 4844
law 4857
subst 4847 4843 4434 4856 4858
+ 17 4467
+ 4446 25
= 4860 4861
spec 4853 4427 4854
spec 4862 4828 4863
subst 4842 4844 4435 4859 4864
refl 4838
law 4866
subst 4841 4837 4435 4865 4867
spec 4853 1 4854
spec 32 4829 4869
subst 4836 4838 4436 4868 4870
+ 4432 4563
+ 5 4872
+ 4824 4566
+ 17 4874
= 4875 25
= 4874 1
+ 4428 4431
+ 4427 4878
+ 1 4879
+ 4429 4880
+ 4447 4823
+ 4446 4882
+ 5 4883
+ 4448 4884
= 4885 1
+ 4429 4879
+ 1 4887
+ 4448 4883
+ 5 4889
= 4890 8
= 4889 1
+ 4429 4878
+ 4427 4893
+ 4448 4882
+ 4446 4895
= 4896 4467
+ 4448 4474
+ 4448 1
+ 4447 4899
= 4898 4900
+ 4487 1
+ 5 4902
= 4490 4903
all 4904
spec 34 4429 1050
spec 4905 4428 4906
spec 4901 4431 4907
refl 4894
law 4909
subst 4897 4893 4828 4908 4910
+ 4448 4467
+ 4446 4899
= 4912 4913
spec 4905 4427 4906
spec 4914 4878 4915
subst 4892 4894 4829 4911 4916
refl 4888
law 4918
subst 4891 4887 4829 4917 4919
+ 4448 8
+ 5 4899
= 4921 4922
spec 4905 1 4906
spec 4923 4879 4924
subst 4886 4888 4830 4920 4925
+ 4431 4563
+ 4429 4927
+ 4823 4566
+ 4448 4929
= 4930 4899
= 4929 1
+ 4428 112
+ 4427 4933
+ 1 4934
+ 4430 4935
+ 4447 127
+ 4446 4937
+ 5 4938
+ 4449 4939
= 4940 1
+ 4430 4934
+ 1 4942
+ 4449 4938
+ 5 4944
= 4945 8
= 4944 1
+ 4430 4933
+ 4427 4948
+ 4449 4937
+ 4446 4950
= 4951 4467
+ 4449 4474
+ 4447 4483
= 4953 4954
* 112 479
+ 4956 8
+ 4956 1
+ 5 4958
= 4957 4959
all 4960
spec 34 4430 1050
spec 4961 4428 4962
spec 4955 112 4963
refl 4949
law 4965
subst 4952 4948 4878 4964 4966
+ 4449 4467
+ 4446 4483
= 4968 4969
spec 4961 4427 4962
spec 4970 4933 4971
subst 4947 4949 4879 4967 4972
refl 4943
law 4974
subst 4946 4942 4879 4973 4975
+ 4449 8
+ 5 4483
= 4977 4978
spec 4961 1 4962
spec 4979 4934 4980
subst 4941 4943 4880 4976 4981
+ 112 4563
+ 4430 4983
+ 127 4566
+ 4449 4985
= 4986 4483
= 4985 1
+ 112 4562
+ 1 4989
+ 127 4565
+ 5 4991
= 4992 8
= 4991 1
+ 112 4428
+ 4427 4995
+ 127 4447
+ 4446 4997
= 4998 4467
= 128 4551
spec 15 112 1050
spec 5000 4428 5001
refl 4996
law 5003
subst 4999 4995 4933 5002 5004
+ 127 4467
+ 4446 128
= 5006 5007
+ 225 8
+ 5 2699
= 5009 5010
all 5011
spec 34 112 1050
spec 5012 4427 5013
spec 5008 4428 5014
subst 4994 4996 4934 5005 5015
refl 4990
law 5017
subst 4993 4989 4934 5016 5018
+ 127 8
+ 5 128
= 5020 5021
spec 5012 1 5013
spec 5022 4562 5023
subst 4988 4990 4935 5019 5024
refl 4984
law 5026
subst 4987 4983 4935 5025 5027
+ 4823 1
+ 4449 128
= 5029 5030
+ 4956 5
+ 5032 1
= 5033 4957
all 5034
spec 23 4430 1050
spec 5035 112 5036
spec 5031 4563 5037
subst 4932 4984 4936 5028 5038
subst 4932 4936 4880 4982 5039
refl 4928
law 5041
subst 4931 4927 4880 5040 5042
+ 4824 1
+ 4448 5029
= 5044 5045
spec 4492 4431 4493
spec 5046 4563 5047
subst 4877 4928 4881 5043 5048
subst 4877 4881 4830 4926 5049
refl 4873
law 5051
subst 4876 4872 4830 5050 5052
+ 4825 1
+ 17 5044
= 5054 5055
spec 4504 4432 4505
spec 5056 4563 5057
subst 4827 4873 4831 5053 5058
subst 4827 4831 4436 4871 5059
+ 4433 4162
+ 4825 4416
= 5062 5054
= 4416 1
* 4555 1
* 4559 5
= 5066 1
* 4554 1
+ 55 5068
* 4558 5
+ 343 5070
= 5071 1
+ 1 5068
+ 5 5070
= 5074 8
= 5070 1
* 4426 1
+ 5077 4764
* 4445 5
* 442 5
+ 5079 5080
= 5081 1
+ 4427 4764
+ 4446 5080
= 5084 4467
* 442 1
= 5086 4771
spec 66 225 1050
spec 5087 1 5088
refl 5083
law 5090
subst 5085 4764 4428 5089 5091
+ 1 5080
= 5081 5093
= 5079 1
* 127 4428
* 225 4447
= 5097 1
* 1 127
* 5099 225
* 4430 1
* 5 4764
= 5101 5102
spec 86 1 1050
spec 85 127 5104
spec 5103 225 5105
* 127 1
* 5107 225
* 225 5
* 5109 442
= 5110 4771
= 4764 4428
spec 66 127 1050
spec 5112 1 5113
refl 5108
law 5115
subst 5111 5107 5099 5114 5116
= 1 5110
* 5109 1
* 225 59
= 5119 5120
* 5080 1
* 442 59
= 5122 5123
all 5124
spec 86 127 1050
spec 5125 1 5126
spec 5121 225 5127
subst 5118 5108 5096 5128 5116
subst 5098 5108 5100 5117 5129
subst 5098 5100 4427 5106 5130
* 127 4764
* 225 5080
= 5133 4764
refl 5132
law 5135
subst 5134 4764 4428 5089 5136
* 4445 1
* 225 5086
= 5138 5139
spec 5125 225 5126
spec 5140 1 5141
subst 5095 5132 5096 5137 5142
subst 5095 5096 4427 5131 5143
refl 5078
law 5145
subst 5094 5077 4427 5144 5146
subst 5082 5083 4562 5092 5147
* 4558 1
+ 5138 5086
= 5149 5150
* 4719 1
* 4486 1
+ 5153 59
= 5152 5154
all 5155
spec 80 4426 1050
spec 5156 225 5157
spec 5151 1 5158
subst 5076 5078 4562 5148 5159
refl 5073
law 5161
subst 5075 5068 4562 5160 5162
+ 1 5070
= 5071 5164
refl 5069
law 5166
subst 5165 55 1 1058 5167
subst 5072 5073 4563 5163 5168
* 4559 1
+ 55 5149
= 5170 5171
spec 1070 4554 1071
spec 5172 1 5173
subst 5067 5069 4563 5169 5174
= 4416 64
subst 5176 3308 4555 4806 4419
subst 5064 5065 4563 5175 5177
refl 5061
law 5179
subst 5063 4162 4563 5178 5180
+ 1 4416
= 4424 5182
= 4412 1
= 4412 4551
= 4411 1
= 4411 70
refl 4405
law 5188
subst 5187 3308 4555 4806 5189
subst 5186 4589 4440 4635 5190
refl 4406
law 5192
subst 5185 4405 4440 5191 5193
subst 5184 4470 4433 4508 5194
+ 4406 4162
refl 5196
law 5197
subst 5183 4406 4433 5195 5198
subst 4425 5061 4822 5181 5199
subst 4425 4822 4436 5060 5200
subst 4425 4436 4399 4821 5201
subst 4414 4162 17 4423 5202
subst 4404 4406 442 4410 5203
mp 4400 4401 5204
intro 5205
mp 4397 1050 5206
intro 5207
gen 5208
mp 4391 1050 5209
intro 5210
dne 5211
mp 4388 1050 5212
intro 5213
gen 5214
mp 317 4383 5215
intro 5216
dne 5217
mp 737 4377 5218
intro 5219
intro 5220
intro 5221
gen 5222
gen 5223
gen 5224
gen 5225
gen 5226
mp 747 4370 5227
intro 5228
* 127 112
+ 5230 17
* 847 5231
+ 112 5232
= 5233 1
* 5 112
* 1 5235
* 17 112
* 1 5237
* 112 112
* 17 5239
* 1 5240
+ 17 5237
+ 5 5242
+ 5241 5243
+ 5238 5244
+ 5236 5245
+ 64 5246
* 5 5231
+ 5248 112
* 5249 223
+ 5250 17
= 1 5251
= 5251 1
+ 5241 5242
+ 5238 5254
+ 5236 5255
+ 64 5256
+ 5257 5
* 5 17
* 17 127
* 5 5260
* 112 127
* 5 5262
* 127 127
* 112 5264
* 5 5265
+ 112 5262
+ 5266 5267
+ 5263 5268
+ 5261 5269
+ 5259 5270
+ 5271 17
= 5272 1
+ 5256 5
+ 64 5274
+ 5270 17
+ 5259 5276
+ 5259 1
= 5277 5278
= 5276 1
+ 5255 5
+ 5236 5281
+ 5269 17
+ 5261 5283
+ 5261 1
= 5284 5285
= 5283 1
+ 5254 5
+ 5238 5288
+ 5268 17
+ 5263 5290
+ 5263 1
= 5291 5292
= 5290 1
+ 5242 5
+ 5241 5295
+ 5267 17
+ 5266 5297
+ 5266 1
= 5298 5299
= 5297 1
+ 5 5237
+ 17 5302
+ 112 25
+ 17 113
= 5304 5305
all 5022
spec 34 17 1050
spec 5307 5 5308
spec 5306 5237 5309
+ 5237 5
+ 17 5311
+ 5262 17
+ 112 5313
= 5314 113
+ 5262 1
+ 1 5262
= 5316 5317
spec 15 5237 1050
spec 5318 5 5319
refl 5312
law 5321
subst 5315 5311 5302 5320 5322
+ 5267 1
+ 112 5316
= 5324 5325
+ 2789 1
= 5327 5020
all 5328
spec 23 17 1050
spec 5329 5237 5330
spec 5326 5 5331
subst 5301 5312 5303 5323 5332
subst 5301 5303 5243 5310 5333
refl 5296
law 5335
subst 5300 5295 5243 5334 5336
+ 5268 1
+ 5266 5324
= 5338 5339
* 225 225
* 127 5341
* 17 5342
+ 5343 5
+ 5344 1
+ 5343 8
= 5345 5346
all 5347
spec 23 5241 1050
spec 5348 5242 5349
spec 5340 5 5350
subst 5294 5296 5244 5337 5351
refl 5289
law 5353
subst 5293 5288 5244 5352 5354
+ 5269 1
+ 5263 5338
= 5356 5357
* 17 4426
+ 5359 5
+ 5360 1
+ 5359 8
= 5361 5362
all 5363
spec 23 5238 1050
spec 5364 5254 5365
spec 5358 5 5366
subst 5287 5289 5245 5355 5367
refl 5282
law 5369
subst 5286 5281 5245 5368 5370
+ 5270 1
+ 5261 5356
= 5372 5373
* 112 225
* 17 5375
+ 5376 5
+ 5377 1
+ 5376 8
= 5378 5379
all 5380
spec 23 5236 1050
spec 5381 5255 5382
spec 5374 5 5383
subst 5280 5282 5246 5371 5384
refl 5275
law 5386
subst 5279 5274 5246 5385 5387
+ 5271 1
+ 5259 5372
= 5389 5390
+ 5311 1
+ 5237 8
= 5392 5393
all 5394
spec 23 64 1050
spec 5395 5256 5396
spec 5391 5 5397
subst 5273 5275 5247 5388 5398
= 5251 42
= 5250 1
+ 5238 17
+ 64 5402
* 5403 1039
+ 5263 112
+ 5259 5405
* 5406 4748
= 5407 1
+ 64 5236
+ 5409 5255
+ 5259 5261
+ 5411 1
+ 5259 5285
= 5412 5413
spec 5395 5236 5396
spec 5414 5255 5415
* 64 1039
* 5402 1039
+ 5417 5418
* 5259 4748
* 5405 4748
+ 5420 5421
= 5422 1
+ 5409 5418
+ 5411 5421
= 5425 5412
= 5421 1
+ 5238 5241
+ 5428 5242
+ 5263 5266
+ 5430 1
+ 5263 5299
= 5431 5432
spec 5364 5241 5365
spec 5433 5242 5434
* 5238 1039
* 17 1039
+ 5436 5437
* 5263 4748
* 112 4748
+ 5439 5440
= 5441 1
+ 5428 5437
+ 5430 5440
= 5444 5431
= 5440 1
+ 4602 5237
* 112 51
+ 5448 5262
= 5449 5317
spec 53 17 1050
refl 5447
law 5452
subst 5450 4602 17 5451 5453
* 112 413
+ 5448 570
= 5455 5456
* 127 8
* 127 5
+ 5459 5107
= 5458 5460
all 5461
spec 74 17 1050
spec 5462 51 5463
spec 5457 112 5464
subst 5446 5447 5242 5454 5465
refl 5443
law 5467
subst 5445 5437 5242 5466 5468
+ 1 5440
= 5441 5470
= 5439 1
* 5238 51
* 5238 112
+ 5473 5474
* 5263 51
* 5263 127
+ 5476 5477
= 5478 1
+ 5238 5474
+ 5263 5477
= 5481 5292
= 5477 1
* 5237 112
* 1 5484
* 5262 127
* 5 5486
= 5487 59
* 5262 1
* 112 5107
= 5489 5490
* 5459 1
* 127 59
= 5492 5493
all 5494
spec 86 17 1050
spec 5495 112 5496
spec 5491 112 5497
refl 5485
law 5499
subst 5488 5484 5240 5498 5500
* 5263 1
* 5 5489
= 5502 5503
spec 85 5237 5104
spec 5504 112 5505
subst 5483 5485 5241 5501 5506
refl 5480
law 5508
subst 5482 5474 5241 5507 5509
+ 1 5477
= 5478 5511
spec 53 5238 1050
refl 5475
law 5514
subst 5512 5473 5238 5513 5515
subst 5479 5480 5428 5510 5516
* 5263 413
+ 5476 5502
= 5518 5519
* 5359 8
* 5359 5
* 5359 1
+ 5522 5523
= 5521 5524
all 5525
spec 74 5238 1050
spec 5526 51 5527
spec 5520 112 5528
subst 5472 5475 5428 5517 5529
refl 5438
law 5531
subst 5471 5436 5428 5530 5532
subst 5442 5443 5429 5469 5533
* 5405 1
+ 5502 570
= 5535 5536
* 5360 1
+ 5523 59
= 5538 5539
all 5540
spec 80 5238 1050
spec 5541 17 5542
spec 5537 1039 5543
subst 5427 5438 5429 5534 5544
subst 5427 5429 5255 5435 5545
refl 5424
law 5547
subst 5426 5418 5255 5546 5548
+ 1 5421
= 5422 5550
= 5420 1
* 64 51
* 64 112
+ 5553 5554
* 5259 51
* 5259 127
+ 5556 5557
= 5558 1
+ 64 5554
+ 5259 5557
= 5561 5278
* 5259 1
* 5 70
= 5563 5564
spec 85 5 5104
spec 5565 112 5566
refl 5560
law 5568
subst 5562 5554 5236 5567 5569
+ 1 5557
= 5558 5571
spec 53 64 1050
refl 5555
law 5574
subst 5572 5553 64 5573 5575
subst 5559 5560 5409 5570 5576
* 5259 413
+ 5556 5563
= 5578 5579
* 5237 8
* 5237 5
* 5237 1
+ 5582 5583
= 5581 5584
all 5585
spec 74 64 1050
spec 5586 51 5587
spec 5580 112 5588
subst 5552 5555 5409 5577 5589
refl 5419
law 5591
subst 5551 5417 5409 5590 5592
subst 5423 5424 5410 5549 5593
* 5406 1
+ 5563 5535
= 5595 5596
* 5311 1
+ 5583 59
= 5598 5599
all 5600
spec 80 64 1050
spec 5601 5402 5602
spec 5597 1039 5603
subst 5408 5419 5410 5594 5604
subst 5408 5410 5257 5416 5605
* 5403 246
* 5406 223
= 5608 5595
= 223 1
spec 5000 51 5001
= 1 4774
= 4774 1
= 4782 193
add0 112
law 5615
refl 1092
law 5617
subst 5614 1091 112 5616 5618
addS 112 0
law 5620
subst 5613 1092 246 5619 5621
refl 1033
law 5623
subst 5612 1033 246 5622 5624
subst 5610 1033 1039 5611 5625
refl 5607
law 5627
subst 5609 246 1039 5626 5628
* 1 223
= 5250 5630
= 5249 1
+ 64 5238
+ 5633 17
+ 5259 5263
+ 5635 1
+ 5259 5292
= 5636 5637
spec 5395 5238 5396
spec 5638 17 5639
= 5249 1076
= 5248 1
* 1 5302
* 5 25
+ 5259 59
= 5644 5645
spec 73 5 4653
spec 5646 5237 5647
= 5248 59
= 5231 1
= 5231 42
= 5107 5099
spec 66 112 1050
spec 5652 17 5653
refl 716
law 5655
subst 5651 626 5237 5654 5656
subst 5650 5311 5302 5320 5657
refl 719
law 5659
subst 5649 716 5302 5658 5660
subst 5642 5643 5633 5648 5661
refl 720
law 5663
subst 5641 719 5633 5662 5664
subst 5632 5634 5403 5640 5665
refl 721
law 5667
subst 5631 720 5403 5666 5668
subst 5401 5607 5404 5629 5669
subst 5401 5404 5257 5606 5670
refl 722
law 5672
subst 5400 721 5257 5671 5673
subst 5253 5258 5247 5399 5674
subst 5252 722 5247 5675 5673
+ 5241 5302
+ 5238 5677
+ 5236 5678
+ 64 5679
+ 17 5680
+ 17 5262
+ 5266 5682
+ 5263 5683
+ 5261 5684
+ 5259 5685
+ 112 5686
= 5687 1
+ 17 5679
+ 64 5689
+ 112 5685
+ 5259 5691
= 5692 5278
= 5691 1
+ 17 5678
+ 5236 5695
+ 112 5684
+ 5261 5697
= 5698 5285
= 5697 1
+ 17 5677
+ 5238 5701
+ 112 5683
+ 5263 5703
= 5704 5292
= 5703 1
+ 5241 5303
+ 112 5682
+ 5266 5708
= 5709 5299
refl 5707
law 5711
subst 5710 5303 5243 5310 5712
+ 112 5299
+ 5266 113
= 5714 5715
spec 5307 5241 5308
spec 5716 5302 5717
subst 5706 5707 5244 5713 5718
refl 5702
law 5720
subst 5705 5701 5244 5719 5721
+ 112 5292
+ 5263 113
= 5723 5724
spec 5307 5238 5308
spec 5725 5677 5726
subst 5700 5702 5245 5722 5727
refl 5696
law 5729
subst 5699 5695 5245 5728 5730
+ 112 5285
+ 5261 113
= 5732 5733
spec 5307 5236 5308
spec 5734 5678 5735
subst 5694 5696 5246 5731 5736
refl 5690
law 5738
subst 5693 5689 5246 5737 5739
+ 112 5278
+ 5259 113
= 5741 5742
spec 5307 64 5308
spec 5743 5679 5744
subst 5688 5690 5247 5740 5745
= 5233 113
= 5232 1
+ 1 1048
+ 51 5749
* 5750 5302
* 5 127
+ 5 5752
+ 51 5753
* 5754 5682
= 5755 1
+ 5236 5428
+ 64 5757
+ 5302 5758
+ 5261 5430
+ 5259 5760
+ 5682 5761
= 5762 1
+ 5241 5237
+ 5238 5764
+ 5236 5765
+ 64 5766
+ 5 5767
+ 5266 5262
+ 5263 5769
+ 5261 5770
+ 5259 5771
+ 17 5772
= 5773 1
+ 5 5766
+ 64 5775
+ 17 5771
+ 5259 5777
= 5778 5278
= 5777 1
+ 5 5765
+ 5236 5781
+ 17 5770
+ 5261 5783
= 5784 5285
= 5783 1
+ 5 5764
+ 5238 5787
+ 17 5769
+ 5263 5789
= 5790 5292
+ 17 5299
+ 5266 25
= 5792 5793
spec 4853 5241 4854
spec 5794 5237 5795
refl 5788
law 5797
subst 5791 5787 5677 5796 5798
+ 17 5292
+ 5263 25
= 5800 5801
spec 4853 5238 4854
spec 5802 5764 5803
subst 5786 5788 5678 5799 5804
refl 5782
law 5806
subst 5785 5781 5678 5805 5807
+ 17 5285
+ 5261 25
= 5809 5810
spec 4853 5236 4854
spec 5811 5765 5812
subst 5780 5782 5679 5808 5813
refl 5776
law 5815
subst 5779 5775 5679 5814 5816
+ 17 5278
+ 5259 25
= 5818 5819
spec 4853 64 4854
spec 5820 5766 5821
subst 5774 5776 5680 5817 5822
+ 5237 5758
+ 5 5824
+ 5262 5761
+ 17 5826
= 5827 25
= 5826 1
+ 5237 5757
+ 64 5830
+ 5262 5760
+ 5259 5832
= 5833 5278
= 5832 1
+ 5237 5428
+ 5236 5836
+ 5262 5430
+ 5261 5838
= 5839 5285
= 5838 1
+ 5237 5241
+ 5238 5842
+ 5262 5266
+ 5263 5844
= 5845 5292
spec 5318 5241 5319
refl 5843
law 5848
subst 5846 5842 5764 5847 5849
+ 5262 5292
+ 5263 5316
= 5851 5852
+ 4426 8
+ 4426 1
+ 5 5855
= 5854 5856
all 5857
spec 34 5237 1050
spec 5858 5238 5859
spec 5853 5241 5860
subst 5841 5843 5765 5850 5861
refl 5837
law 5863
subst 5840 5836 5765 5862 5864
+ 5262 5285
+ 5261 5316
= 5866 5867
spec 5858 5236 5859
spec 5868 5428 5869
subst 5835 5837 5766 5865 5870
refl 5831
law 5872
subst 5834 5830 5766 5871 5873
+ 5262 5278
+ 5259 5316
= 5875 5876
spec 5858 64 5859
spec 5877 5757 5878
subst 5829 5831 5767 5874 5879
refl 5825
law 5881
subst 5828 5824 5767 5880 5882
+ 5682 1
+ 17 5316
= 5884 5885
spec 4504 5237 4505
spec 5886 5758 5887
subst 5763 5825 5768 5883 5888
subst 5763 5768 5680 5823 5889
* 51 5302
* 5749 5302
+ 5891 5892
* 51 5682
* 5753 5682
+ 5894 5895
= 5896 1
+ 5302 5892
+ 5682 5895
= 5899 5884
= 5895 1
+ 5236 5241
+ 5633 5902
+ 5261 5266
+ 5635 5904
= 5905 1
+ 5238 5902
+ 64 5907
+ 5263 5904
+ 5259 5909
= 5910 5278
+ 5263 5285
+ 5261 5292
= 5912 5913
+ 5359 1
+ 5 5915
= 5362 5916
all 5917
spec 34 5238 1050
spec 5918 5236 5919
spec 5914 5241 5920
refl 5908
law 5922
subst 5911 5907 5757 5921 5923
spec 5638 5902 5639
subst 5906 5908 5758 5924 5925
* 1048 5302
+ 5643 5927
* 5 5682
* 5752 5682
+ 5929 5930
= 5931 1
+ 5633 5927
+ 5635 5930
= 5934 5636
= 5930 1
* 1048 5
* 1048 5237
+ 5937 5938
* 5752 17
* 5752 5262
+ 5940 5941
= 5942 1
+ 5236 5938
+ 5261 5941
= 5945 5285
= 5941 1
* 112 5237
* 1 5948
* 127 5262
* 5 5950
= 5951 59
= 5950 1
* 626 112
* 5230 127
= 5955 5099
refl 5954
law 5957
subst 5956 626 5237 5654 5958
= 1 5955
* 5230 1
* 127 570
= 5961 5962
all 5121
spec 86 112 1050
spec 5964 17 5965
spec 5963 112 5966
subst 5960 5954 5948 5967 5958
subst 5953 5954 5484 5959 5968
subst 5953 5484 5240 5498 5969
refl 5949
law 5971
subst 5952 5948 5240 5970 5972
* 5752 1
* 5 5107
= 5974 5975
spec 85 112 5104
spec 5976 5237 5977
subst 5947 5949 5241 5973 5978
refl 5944
law 5980
subst 5946 5938 5241 5979 5981
+ 1 5941
= 5942 5983
= 5940 1
* 1 148
* 5 146
= 5987 59
spec 5652 5 5653
refl 5986
law 5990
subst 5988 148 5235 5989 5991
spec 5976 5 5977
subst 5985 5986 5236 5992 5993
refl 5939
law 5995
subst 5984 5937 5236 5994 5996
subst 5943 5944 5902 5982 5997
* 5752 25
+ 5940 5974
= 5999 6000
* 17 225
* 6002 8
* 6002 5
* 6002 1
+ 6004 6005
= 6003 6006
all 6007
spec 74 1048 1050
spec 6008 5 6009
spec 6001 5237 6010
subst 5936 5939 5902 5998 6011
refl 5933
law 6013
subst 5935 5927 5902 6012 6014
+ 1 5930
= 5931 6016
refl 5928
law 6018
subst 6017 5643 5633 5648 6019
subst 5932 5933 5903 6015 6020
* 5753 1
+ 59 5974
= 6022 6023
spec 79 1048 4679
spec 6024 5302 6025
subst 5901 5928 5903 6021 6026
subst 5901 5903 5758 5926 6027
refl 5898
law 6029
subst 5900 5892 5758 6028 6030
+ 1 5895
= 5896 6032
= 5894 1
* 51 5237
+ 343 6035
* 51 5262
+ 1717 6037
= 6038 1
+ 5 6035
+ 17 6037
= 6041 25
spec 56 5237 1050
refl 6040
law 6044
subst 6042 6035 5237 6043 6045
+ 1 6037
= 6038 6047
spec 56 5 1050
refl 6036
law 6050
subst 6048 343 5 6049 6051
subst 6039 6040 5302 6046 6052
* 51 25
+ 1717 55
= 6054 6055
* 51 8
+ 343 55
= 6057 6058
all 6059
spec 74 51 1050
spec 6060 5 6061
spec 6056 5237 6062
subst 6034 6036 5302 6053 6063
refl 5893
law 6065
subst 6033 5891 5302 6064 6066
subst 5897 5898 5759 6031 6067
* 5754 1
+ 55 6022
= 6069 6070
spec 1070 5749 1071
spec 6071 5302 6072
subst 5756 5893 5759 6068 6073
subst 5756 5759 5680 5890 6074
* 5750 716
* 5754 5231
= 6077 6069
refl 6076
law 6079
subst 6078 716 5302 5658 6080
* 1 5231
= 5232 6082
= 847 1
+ 5749 51
+ 5753 51
= 6086 1
+ 51 1048
+ 1 6088
+ 5 413
+ 51 8
= 6090 6091
spec 34 1 1050
spec 33 51 6093
spec 6092 1048 6094
+ 1048 51
+ 1 6096
+ 5752 51
+ 5 6098
= 6099 8
+ 5752 1
+ 1 5752
= 6101 6102
spec 15 1048 1050
spec 6103 51 6104
refl 6097
law 6106
subst 6100 6096 6088 6105 6107
+ 5753 1
+ 5 6101
= 6109 6110
spec 22 1048 4547
spec 6111 51 6112
subst 6087 6097 6089 6108 6113
subst 6087 6089 5750 6095 6114
s 5749
= 1 6086
+ 5749 0
s 6118
+ 5753 0
s 6120
= 6121 193
add0 5749
law 6123
refl 6119
law 6125
subst 6122 6118 5749 6124 6126
addS 5749 0
law 6128
subst 6087 6119 6116 6127 6129
refl 6085
law 6131
subst 6117 6085 6116 6130 6132
= 847 193
= 231 1
* 4748 5
= 6136 1
+ 343 5459
= 6138 1
+ 1 570
+ 5 5459
= 6141 8
spec 5652 1 5653
refl 6140
law 6144
subst 6142 570 1048 6143 6145
+ 1 5459
= 6138 6147
refl 1064
law 6149
subst 6148 55 1 1058 6150
subst 6139 6140 5749 6146 6151
* 4748 1
+ 55 5107
= 6153 6154
spec 1070 112 1071
spec 6155 1 6156
subst 6137 1064 5749 6152 6157
= 231 64
refl 251
law 6160
subst 6159 246 1039 5626 6161
subst 6135 1063 5749 6158 6162
refl 715
law 6164
subst 6134 251 5749 6163 6165
subst 6084 6116 6085 6133 6166
subst 6084 6085 5750 6115 6167
refl 717
law 6169
subst 6083 715 5750 6168 6170
subst 5748 6076 5751 6081 6171
subst 5748 5751 5680 6075 6172
refl 718
law 6174
subst 5747 717 5680 6173 6175
subst 5234 5681 5247 5746 6176
subst 5234 5247 722 5676 6177
gen 6178
gen 6179
gen 6180
gen 6181
mp 727 5229 6182
intro 6183
imp 696 3935
all 6185
imp 6186 89
all 6187
imp 6188 89
imp 204 6189
all 6190
spec 6190 1 1050
spec 92 1 1050
mp 92 6192 6193
intro 6194
imp 263 3935
all 6196
imp 6197 89
all 6198
imp 6199 89
imp 219 6200
imp 6190 6201
all 6202
= 7 0
imp 6204 89
all 6205
imp 6206 89
imp 6207 705
all 6208
imp 6209 89
all 6210
imp 6211 89
imp 97 6212
ind 6190
* 6 112
s 6215
* 6216 1
* 279 0
s 6218
= 6217 6219
imp 6220 89
all 6221
imp 6222 89
imp 6207 6223
all 6224
spec 6210 0 1050
spec 181 1 1050
imp 97 186
imp 361 6228
= 385 17
imp 6230 89
all 6231
imp 6232 89
imp 108 1808
imp 6233 6234
all 6235
spec 125 193 1050
spec 6236 0 6237
spec 6229 1 6238
mp 6207 6239 1050
spec 97 1 1050
mp 97 6240 6241
mp 180 6227 6242
intro 6243
dne 6244
intro 6245
gen 6246
mp 6225 6226 6247
intro 6248
intro 6249
mp 6213 6214 6250
spec 3867 5 3868
mp 102 6252 3870
mp 219 6253 1050
mp 204 1050 6254
= 7 223
imp 6256 89
all 6257
imp 6258 89
* 3343 17
s 6260
= 3945 6261
imp 6262 89
all 6263
imp 6264 89
imp 6259 6265
all 6266
imp 6267 89
all 6268
imp 6269 89
* 657 5
= 6271 4163
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
= 113 112
imp 6278 89
all 6279
imp 6280 89
* 771 5
= 6282 4175
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 3926 6289
imp 4101 6290
imp 3341 6291
imp 3334 6292
imp 2871 3391
imp 561 6294
all 6295
* 866 5
s 4201
= 6297 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 219 6305
imp 3472 6306
imp 6296 6307
imp 3387 6308
all 6309
= 413 479
imp 6311 89
all 6312
imp 6313 89
= 59 871
imp 6315 89
all 6316
imp 6317 89
imp 641 6318
imp 561 6319
all 6320
* 899 5
* 2555 1
s 6323
= 6322 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 219 6331
imp 652 6332
imp 6321 6333
imp 6314 6334
all 6335
all 6336
spec 673 112 1050
spec 6337 17 6338
spec 6310 17 6339
spec 6293 5 6340
mp 637 6341 1050
mp 648 6342 1050
spec 92 17 1050
mp 6281 6343 6344
mp 921 6345 1050
= 7 226
imp 6347 89
all 6348
imp 6349 89
* 4306 17
s 6351
= 4338 6352
imp 6353 89
all 6354
imp 6355 89
imp 6350 6356
all 6357
imp 6358 89
all 6359
imp 6360 89
= 7 443
imp 6362 89
all 6363
imp 6364 89
* 3616 1
* 3647 17
s 6367
= 6366 6368
imp 6369 89
all 6370
imp 6371 89
imp 6365 6372
all 6373
imp 6374 89
all 6375
imp 6376 89
* 127 6352
+ 6378 17
* 4306 6379
s 6380
= 4338 6381
imp 6382 89
all 6383
imp 6384 89
imp 6350 6385
all 6386
* 17 4163
+ 6388 1
spec 6375 6389 1050
* 899 1
= 6391 5
imp 6392 89
all 6393
imp 6394 89
s 4416
* 3999 6396
* 112 6396
+ 6398 5
* 3343 6399
s 6400
= 1 6381
* 4306 1
s 6403
* 127 6404
+ 6405 1
* 4306 6406
s 6407
* 4308 6404
= 6408 6409
* 3647 1
s 6411
* 5 6412
+ 6413 1
* 3647 6414
s 6415
* 3647 5
s 6417
* 6418 6412
= 6416 6419
all 6420
spec 684 3343 1050
spec 6421 112 6422
spec 6410 5 6423
refl 6401
law 6425
subst 6402 6401 6397 6424 6426
= 1 127
imp 6428 89
* 4308 6352
= 4338 6430
imp 6431 89
all 6432
imp 6433 89
* 3647 225
s 6435
= 6391 6436
imp 6437 89
all 6438
imp 6439 89
* 6436 5
= 6391 6441
imp 6442 89
all 6443
imp 6444 89
imp 6440 6445
= 4258 17
imp 6447 89
all 6448
imp 6449 89
= 4258 69
imp 6451 89
all 6452
imp 6453 89
imp 6450 6454
all 6455
* 193 442
s 6457
spec 581 6458 1050
spec 6456 3999 6459
spec 6446 6396 6460
= 7 225
imp 6462 89
all 6463
imp 6464 89
= 6366 6436
imp 6466 89
all 6467
imp 6468 89
imp 4335 6469
spec 6470 1 1050
spec 210 1 1050
spec 209 127 6472
spec 584 1 1050
spec 583 127 6474
mp 6350 6475 1050
mp 2707 6473 6476
mp 6429 6477 1050
mp 6465 6471 6478
mp 4342 6461 6479
mp 6434 1050 6480
intro 6481
* 3647 112
s 6483
* 6436 6484
= 6366 6485
imp 6486 89
all 6487
imp 6488 89
= 1 5
refl 1
law 6491
subst 6490 1 127 1050 6492
* 443 871
s 6494
* 6495 1
= 6496 5
imp 6497 89
all 6498
imp 6499 89
* 6396 3999
= 1 6430
* 4308 1
* 1 4308
= 6503 6504
spec 66 3999 1050
spec 6505 6396 6506
refl 6397
law 6508
subst 6502 6397 6501 6507 6509
* 2525 1
= 6511 6352
imp 6512 89
all 6513
imp 6514 89
= 6496 6484
imp 6516 89
all 6517
imp 6518 89
* 6484 5
= 6496 6520
imp 6521 89
all 6522
imp 6523 89
imp 6519 6524
* 984 904
s 6526
* 6527 1
= 6528 17
imp 6529 89
all 6530
imp 6531 89
= 6528 69
imp 6533 89
all 6534
imp 6535 89
imp 6532 6536
all 6537
spec 581 2496 1050
spec 6538 6396 6539
spec 6525 3999 6540
* 2496 17
= 6542 6396
spec 6513 17 1050
mp 6543 6544 1050
intro 6545
mp 6515 6541 6546
subst 6500 6501 6397 6510 6547
subst 6489 127 1 6493 6548
mp 6434 1050 6549
intro 6550
mp 6429 6482 6551
intro 6552
dne 6553
subst 6395 6397 6401 6427 6554
intro 6555
gen 6556
mp 6387 6390 6557
intro 6558
mp 6377 1050 6559
intro 6560
gen 6561
mp 6274 1050 6562
intro 6563
dne 6564
mp 6361 1050 6565
intro 6566
gen 6567
mp 6277 6346 6568
intro 6569
dne 6570
mp 6270 1050 6571
intro 6572
gen 6573
mp 6188 6255 6574
intro 6575
dne 6576
intro 6577
intro 6578
gen 6579
mp 6203 6251 6580
mp 6191 6195 6581
intro 6582
intro 6583
gen 6584
gen 6585
mp 714 6184 6586
intro 6587
s 148
* 17 6589
+ 6590 5
* 112 6591
s 6592
= 6593 1
* 17 17
* 5 6595
* 1 6596
+ 1031 5259
+ 6597 6598
+ 51 6599
s 626
* 6601 6589
= 1 6602
= 6602 1
+ 51 5259
+ 51 1031
* 6605 6606
+ 51 5237
+ 51 5235
* 6608 6609
= 6610 1
+ 6597 5259
+ 6606 6612
* 5 5240
+ 6614 5237
+ 6609 6615
= 6616 1
+ 1031 6612
+ 51 6618
+ 5235 6615
+ 51 6620
= 6621 413
+ 6614 1
+ 5235 6623
+ 5235 1
+ 6614 6625
= 6624 6626
+ 5260 8
+ 5260 1
+ 5 6629
= 6628 6630
all 6631
spec 34 1031 1050
spec 6632 6597 6633
spec 6627 5259 6634
refl 6619
law 6636
subst 6622 6618 6599 6635 6637
+ 6609 1
+ 51 6625
= 6639 6640
+ 1066 1
= 6642 6091
all 6643
spec 23 51 1050
spec 6644 1031 6645
spec 6641 6612 6646
subst 6617 6619 6600 6638 6647
* 51 6606
* 5259 6606
+ 6649 6650
* 51 6609
* 5237 6609
+ 6652 6653
= 6654 1
+ 6606 6650
+ 6609 6653
= 6657 6639
= 6653 1
+ 5259 6597
+ 5237 1
+ 1 5237
= 6661 6662
spec 15 5259 1050
spec 6663 6597 6664
* 5259 1031
+ 5556 6666
* 5237 51
* 5237 5235
+ 6668 6669
= 6670 1
+ 5259 6666
+ 5237 6669
= 6673 6661
= 6669 1
* 1 6595
* 5 6676
* 5 5239
* 17 6678
= 6679 1
* 64 6595
spec 5565 6595 5566
* 59 6595
* 69 5239
* 1 5239
= 6684 6685
= 70 1031
spec 66 5 1050
spec 6687 1 6688
refl 6683
law 6690
subst 6686 59 64 6689 6691
= 1 6684
* 148 1
* 112 59
= 6694 6695
all 6696
spec 86 5 1050
spec 6697 1 6698
spec 84 6595 6699
subst 6693 6683 6677 6700 6691
subst 6680 6683 6681 6692 6701
subst 6680 6681 6597 6682 6702
* 17 1031
* 5 6704
* 112 5235
* 17 6706
= 6707 70
= 6706 1
* 1031 17
* 5235 1
* 5 570
= 6711 6712
spec 85 17 5104
spec 6713 17 6714
* 70 17
* 148 112
= 6717 1048
refl 6716
law 6719
subst 6718 70 1031 1052 6720
= 1 6717
spec 5495 1 5496
spec 6696 17 6723
subst 6722 6716 6704 6724 6720
subst 6709 6716 6710 6721 6725
subst 6709 6710 6676 6715 6726
refl 6705
law 6728
subst 6708 6704 6676 6727 6729
* 17 570
= 5583 6731
spec 6697 17 6698
spec 6732 1031 6733
subst 6675 6705 6677 6730 6734
subst 6675 6677 6597 6703 6735
refl 6672
law 6737
subst 6674 6666 6597 6736 6738
+ 1 6669
= 6670 6740
spec 53 5259 1050
refl 6667
law 6743
subst 6741 5556 5259 6742 6744
subst 6671 6672 6660 6739 6745
* 5237 413
+ 6668 5583
= 6747 6748
* 5262 8
* 5262 5
+ 6751 5489
= 6750 6752
all 6753
spec 74 5259 1050
spec 6754 51 6755
spec 6749 1031 6756
subst 6659 6667 6660 6746 6757
subst 6659 6660 6612 6665 6758
refl 6656
law 6760
subst 6658 6650 6612 6759 6761
+ 1 6653
= 6654 6763
= 6652 1
* 51 51
* 51 1031
+ 6766 6767
* 51 5235
+ 6766 6769
= 6770 1
+ 51 6767
+ 51 6769
= 6773 413
spec 56 1031 1050
refl 6772
law 6776
subst 6774 6767 1031 6775 6777
+ 1 6769
= 6770 6779
spec 56 51 1050
refl 6768
law 6782
subst 6780 6766 51 6781 6783
subst 6771 6772 6606 6778 6784
* 51 413
+ 6766 55
= 6786 6787
spec 6060 51 6061
spec 6788 1031 6789
subst 6765 6768 6606 6785 6790
refl 6651
law 6792
subst 6764 6649 6606 6791 6793
subst 6655 6656 6613 6762 6794
* 6608 1
+ 55 5583
= 6796 6797
spec 1070 5259 1071
spec 6798 6606 6799
subst 6611 6651 6613 6795 6800
subst 6611 6613 6600 6648 6801
* 6605 675
* 6608 6589
= 6804 6796
= 6589 1
+ 1031 51
+ 1 5235
= 6625 6808
spec 15 1031 1050
spec 6809 51 6810
s 1031
+ 5235 51
= 1 6813
= 6813 1
+ 1031 0
s 6816
+ 5235 0
s 6818
= 6819 193
add0 1031
law 6821
refl 6817
law 6823
subst 6820 6816 1031 6822 6824
addS 1031 0
law 6826
subst 6815 6817 6812 6825 6827
refl 6807
law 6829
subst 6814 6807 6812 6828 6830
= 6589 193
refl 675
law 6833
subst 6832 70 1031 1052 6834
subst 6806 6812 6807 6831 6835
subst 6806 6807 6606 6811 6836
refl 6803
law 6838
subst 6805 675 6606 6837 6839
* 1 6589
= 6602 6841
= 6601 1
+ 5259 51
spec 6663 51 6664
s 5259
+ 5237 51
= 1 6847
= 6847 1
+ 5259 0
s 6850
+ 5237 0
s 6852
= 6853 193
add0 5259
law 6855
refl 6851
law 6857
subst 6854 6850 5259 6856 6858
addS 5259 0
law 6860
subst 6849 6851 6846 6859 6861
refl 6844
law 6863
subst 6848 6844 6846 6862 6864
= 6601 193
spec 1049 5 1051
refl 680
law 6868
subst 6866 69 5259 6867 6869
subst 6843 6846 6844 6865 6870
subst 6843 6844 6605 6845 6871
refl 681
law 6873
subst 6842 680 6605 6872 6874
subst 6604 6803 6607 6840 6875
subst 6604 6607 6600 6802 6876
subst 6603 681 6600 6877 6874
+ 6599 51
+ 5235 5237
+ 6614 6880
+ 6881 51
= 6882 1
+ 51 6598
+ 6597 6884
+ 6614 413
+ 51 6623
= 6886 6887
* 17 5265
+ 6889 8
+ 6889 1
+ 5 6891
= 6890 6892
all 6893
spec 34 6597 1050
spec 6894 51 6895
spec 6888 6598 6896
+ 6598 51
+ 6597 6898
+ 6880 51
+ 6614 6900
= 6901 6623
= 6900 1
+ 1031 6605
+ 5235 413
= 6905 6640
spec 6632 51 6633
spec 6906 5259 6907
+ 1031 6844
+ 5235 6847
= 6910 6625
refl 6909
law 6912
subst 6911 6844 6605 6845 6913
+ 6880 1
+ 5235 6661
= 6915 6916
+ 5260 5
+ 6918 1
= 6919 6628
all 6920
spec 23 1031 1050
spec 6921 5259 6922
spec 6917 51 6923
subst 6903 6909 6904 6914 6924
subst 6903 6904 6884 6908 6925
refl 6899
law 6927
subst 6902 6898 6884 6926 6928
+ 6881 1
+ 6614 6915
= 6930 6931
+ 6889 5
+ 6933 1
= 6934 6890
all 6935
spec 23 6597 1050
spec 6936 6598 6937
spec 6932 51 6938
subst 6883 6899 6885 6929 6939
subst 6883 6885 6600 6897 6940
s 6599
= 1 6882
+ 6599 0
s 6944
+ 6881 0
s 6946
= 6947 193
add0 6599
law 6949
refl 6945
law 6951
subst 6948 6944 6599 6950 6952
addS 6599 0
law 6954
subst 6883 6945 6942 6953 6955
refl 6879
law 6957
subst 6943 6879 6942 6956 6958
= 6593 193
= 6592 1
* 1 5259
+ 6962 5
+ 1 6963
* 17 6964
* 5 5237
+ 6966 17
+ 5 6967
* 112 6968
= 6969 1
* 17 6963
+ 70 6971
* 112 6967
+ 148 6973
= 6974 1
+ 1031 6971
+ 5235 6973
= 6977 6625
= 6973 1
* 17 6962
+ 6980 69
* 112 6966
+ 6982 626
= 6983 1
+ 6597 69
+ 6614 626
= 6986 6623
refl 6985
law 6988
subst 6987 69 5259 6867 6989
+ 1 626
= 6983 6991
= 6982 1
* 17 5259
* 1 6994
* 5 5948
= 6996 59
= 5948 1
* 5259 17
spec 6732 17 6733
* 69 17
= 5954 1048
refl 7001
law 7003
subst 7002 69 5259 6867 7004
= 1 5954
* 626 1
* 112 70
= 7007 7008
spec 5495 5 5496
spec 7009 17 7010
subst 7006 7001 6994 7011 7004
subst 6998 7001 6999 7005 7012
subst 6998 6999 6596 7000 7013
refl 6995
law 7015
subst 6997 6994 6596 7014 7016
* 1031 5259
spec 6713 5259 6714
* 70 5259
* 148 5237
= 7021 5238
refl 7020
law 7023
subst 7022 70 1031 1052 7024
= 1 7021
spec 6696 5259 6723
subst 7026 7020 6980 7027 7024
subst 6993 7020 7018 7025 7028
subst 6993 7018 6995 7019 7029
subst 6993 6995 6597 7017 7030
refl 6981
law 7032
subst 6992 6980 6597 7031 7033
subst 6984 6985 6612 6990 7034
+ 6966 1
* 112 7036
+ 6982 570
= 7037 7038
spec 5462 6962 5463
spec 7039 5 7040
subst 6979 6981 6612 7035 7041
refl 6976
law 7043
subst 6978 6971 6612 7042 7044
+ 1 6973
= 6974 7046
refl 6972
law 7048
subst 7047 70 1031 1052 7049
subst 6975 6976 6618 7045 7050
spec 5462 1 5463
spec 4615 6963 7052
subst 6970 6972 6618 7051 7053
subst 6970 6618 6599 6635 7054
= 6592 570
= 6591 1
+ 6963 1
+ 6967 5
= 7059 1
+ 6962 13
+ 6966 8
+ 5 7036
= 7062 7063
* 17 5262
+ 7065 8
+ 7065 1
+ 5 7067
= 7066 7068
all 7069
spec 34 6962 1050
spec 7070 1 7071
spec 7064 5 7072
+ 6962 8
+ 6966 18
= 7075 7036
refl 7074
law 7077
subst 7076 8 13 4811 7078
+ 6967 1
+ 6966 25
= 7080 7081
+ 7065 5
+ 7083 1
= 7084 7066
all 7085
spec 23 6962 1050
spec 7086 5 7087
spec 7082 1 7088
subst 7060 7074 7061 7079 7089
subst 7060 7061 6964 7073 7090
= 6591 13
= 6590 1
* 5 6606
* 17 6609
= 7095 1
+ 5 6962
spec 3904 6962 3905
* 5 1031
+ 4599 7099
* 17 5235
+ 4602 7101
= 7102 1
+ 5 7099
+ 17 7101
= 7105 25
= 7101 1
* 64 17
spec 5565 17 5566
* 59 17
* 69 112
= 7111 1048
refl 7110
law 7113
subst 7112 59 64 6689 7114
= 1 7111
spec 84 17 6699
subst 7116 7110 7099 7117 7114
subst 7107 7110 7108 7115 7118
subst 7107 7108 6962 7109 7119
refl 7104
law 7121
subst 7106 7099 6962 7120 7122
+ 1 7101
= 7102 7124
refl 7100
law 7126
subst 7125 4599 5 4625 7127
subst 7103 7104 7097 7123 7128
spec 4632 1031 4633
subst 7096 7100 7097 7129 7130
subst 7096 7097 6963 7098 7131
= 6590 70
refl 676
law 7134
subst 7133 675 6606 6837 7135
subst 7093 7094 6963 7132 7136
refl 677
law 7138
subst 7092 676 6963 7137 7139
subst 7057 7058 6964 7091 7140
refl 678
law 7142
subst 7056 677 6964 7141 7143
subst 6961 6965 6599 7055 7144
refl 679
law 7146
subst 6960 678 6599 7145 7147
subst 6594 6942 6879 6959 7148
subst 6594 6879 6600 6941 7149
subst 6594 6600 681 6878 7150
gen 7151
gen 7152
gen 7153
mp 685 6588 7154
intro 7155
* 1823 5
* 2496 1
s 7158
= 7157 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
= 58 225
imp 7167 89
all 7168
spec 3340 193 1050
spec 417 1 1050
mp 417 7170 7171
= 113 127
imp 7173 89
all 7174
imp 7175 89
imp 817 186
imp 3175 7177
spec 6236 17 6237
spec 7178 112 7179
+ 193 5
= 7181 17
spec 694 5 1050
+ 6 17
= 7184 1
+ 51 13
+ 168 5
= 1 7187
= 7187 1
+ 1037 5
= 7190 1
+ 51 18
= 7192 413
refl 6091
law 7194
subst 7193 8 13 4811 7195
+ 1037 1
+ 51 25
= 7197 7198
spec 6644 5 6645
spec 7199 1 7200
subst 7191 6091 7186 7196 7201
= 7187 13
= 168 1
+ 5 51
spec 3904 51 3905
= 1 1027
= 1027 1
+ 5 0
s 7209
= 1090 193
add0 5
law 7212
refl 7210
law 7214
subst 7211 7209 5 7213 7215
addS 5 0
law 7217
subst 7208 7210 6 7216 7218
refl 7205
law 7220
subst 7207 7205 6 7219 7221
subst 7204 7205 1066 7206 7222
refl 7
law 7224
subst 7203 6 1066 7223 7225
subst 7189 6642 7186 7202 7226
subst 7188 7 7186 7227 7225
+ 413 5
spec 6644 1 6645
spec 6643 5 7230
= 7184 42
= 6 1
+ 1 51
spec 15 1 1050
spec 14 51 7235
= 1 7205
= 7205 1
+ 1 0
s 7239
= 7210 193
add0 1
law 7242
refl 7240
law 7244
subst 7241 7239 1 7243 7245
addS 1 0
law 7247
subst 7238 7240 193 7246 7248
refl 7234
law 7250
subst 7237 7234 193 7249 7251
subst 7233 7234 413 7236 7252
refl 7181
law 7254
subst 7232 193 413 7253 7255
subst 7185 7229 7186 7231 7256
subst 7185 7186 7 7228 7257
subst 7185 7 17 1050 7258
mp 7182 7183 7259
intro 7260
mp 696 7180 7261
mp 7176 7262 1050
mp 3926 7172 7263
* 3494 5
s 6511
= 7265 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
* 1823 1
* 1822 1822
* 1822 7275
s 7276
= 7274 7277
imp 7278 89
all 7279
= 413 1822
imp 7281 89
all 7282
imp 7283 89
spec 624 653 1050
= 413 231
imp 7286 89
all 7287
imp 7288 89
imp 561 7289
imp 4109 7290
spec 568 168 1050
spec 7291 225 7292
mp 4105 7293 4140
mp 3387 7294 1050
mp 7284 7285 7295
* 226 871
s 7297
* 7298 5
s 6496
= 7299 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
* 223 17
* 223 3493
* 7308 7309
+ 7310 5
* 3494 7311
= 7312 7266
imp 7313 89
all 7314
imp 7315 89
* 246 1822
* 1029 7317
+ 7318 1
spec 7305 7319 1050
* 1823 7319
* 2496 7318
s 7322
= 7321 7323
spec 7314 7318 1050
= 7312 1
* 1823 7318
+ 7327 7274
* 3494 7310
+ 7329 7265
= 7330 1
+ 7327 7277
* 3493 3493
* 3493 7333
s 7334
+ 7329 7335
= 7336 1
* 770 7318
s 7338
+ 7327 7339
* 2409 7310
s 7341
+ 7329 7342
= 7343 1
+ 1823 770
* 7345 7318
s 7346
+ 3494 2409
* 7348 7310
s 7349
* 1 7310
s 7351
= 7350 7352
= 1 2525
= 2525 1
+ 246 168
* 7356 442
s 7357
+ 223 246
* 7359 479
s 7360
= 7361 1
+ 1822 770
s 7363
= 1 7348
+ 3494 1
+ 3493 1
s 7367
= 7366 7368
spec 11 1822 1050
spec 7369 770 7370
refl 7345
law 7372
subst 7365 7345 7364 7371 7373
= 7361 193
* 7359 1
+ 234 251
= 7376 7377
+ 226 5
* 7379 1
* 226 1
+ 7381 59
= 7380 7382
all 7383
spec 80 246 1050
spec 7384 168 7385
spec 7378 442 7386
refl 7358
law 7388
subst 7375 7357 7363 7387 7389
subst 7362 7364 7345 7374 7390
* 1 479
s 7392
= 2525 7393
+ 246 17
s 7395
= 1 7359
addS 246 17
law 7398
refl 7356
law 7400
subst 7397 7356 7396 7399 7401
= 226 193
+ 223 112
= 1 7404
refl 7395
law 7406
subst 7405 7395 127 1050 7407
refl 223
law 7409
subst 7403 127 7395 7408 7410
subst 4773 7396 7356 7402 7411
refl 2496
law 7413
subst 7394 223 7356 7412 7414
subst 7355 7358 7345 7391 7415
subst 7354 2496 7345 7416 7414
refl 7347
law 7418
subst 7353 7345 2496 7417 7419
+ 7327 7338
s 7421
+ 7329 7341
s 7423
= 7424 193
= 1 7349
* 7348 1
* 3494 1
* 2409 1
+ 7428 7429
= 7427 7430
+ 7298 5
* 7432 1
* 7298 1
+ 7434 59
= 7433 7435
all 7436
spec 80 1823 1050
spec 7437 770 7438
spec 7431 7318 7439
refl 7346
law 7441
subst 7426 7346 7421 7440 7442
refl 7422
law 7444
subst 7425 7421 7346 7443 7445
addS 7327 7338
law 7447
subst 7344 7422 7347 7446 7448
subst 7344 7347 7323 7420 7449
+ 7329 193
= 7336 7451
= 1 7341
= 7341 1
* 168 1029
* 442 7317
* 7455 7456
* 479 7309
* 1 7458
= 7459 7334
* 246 7308
= 1 7461
= 7461 1
* 246 362
* 223 1542
= 7465 234
refl 7464
law 7467
subst 7466 362 442 1050 7468
+ 6966 5235
+ 5259 7470
+ 5 7471
= 1 7465
= 7465 1
+ 5 5259
* 1039 7475
* 4748 5242
= 7477 1
+ 7475 7470
+ 5242 1
+ 17 6661
= 7480 7481
spec 4504 5259 4505
spec 7482 7470 7483
* 51 7475
* 112 7475
+ 7485 7486
* 51 5242
* 127 5242
+ 7488 7489
= 7490 1
+ 7475 7486
+ 5242 7489
= 7493 7480
= 7489 1
+ 5235 6966
+ 1 5260
= 6629 7497
spec 15 5235 1050
spec 7498 6966 7499
* 112 5259
+ 148 7501
* 127 5237
+ 146 7503
= 7504 1
+ 5235 7501
+ 5260 7503
= 7507 6629
= 7503 1
* 5 626
* 17 5230
= 7511 70
refl 7510
law 7513
subst 7512 626 5237 5654 7514
* 5235 17
* 5260 1
* 17 5107
= 7517 7518
spec 6697 112 6698
spec 7519 17 7520
* 148 17
* 146 112
= 7523 1048
refl 7522
law 7525
subst 7524 148 5235 5989 7526
= 1 7523
* 146 1
* 127 70
= 7529 7530
spec 5964 5 5965
spec 7531 17 7532
subst 7528 7522 7501 7533 7526
subst 7509 7522 7516 7527 7534
subst 7509 7516 7510 7521 7535
subst 7509 7510 6966 7515 7536
refl 7506
law 7538
subst 7508 7501 6966 7537 7539
+ 1 7503
= 7504 7541
refl 7502
law 7543
subst 7542 148 5235 5989 7544
subst 7505 7506 7496 7540 7545
* 127 25
+ 146 5107
= 7547 7548
* 225 8
+ 5109 4764
= 7550 7551
all 7552
spec 74 112 1050
spec 7553 5 7554
spec 7549 5259 7555
subst 7495 7502 7496 7546 7556
subst 7495 7496 7470 7500 7557
refl 7492
law 7559
subst 7494 7486 7470 7558 7560
+ 1 7489
= 7490 7562
= 7488 1
* 51 5259
+ 343 7565
+ 1717 6035
= 7567 1
+ 5 7565
+ 17 6035
= 7570 25
spec 56 5259 1050
refl 7569
law 7573
subst 7571 7565 5259 7572 7574
+ 1 6035
= 7567 7576
refl 7566
law 7578
subst 7577 343 5 6049 7579
subst 7568 7569 7475 7575 7580
spec 6056 5259 6062
subst 7564 7566 7475 7581 7582
refl 7487
law 7584
subst 7563 7485 7475 7583 7585
subst 7491 7492 7479 7561 7586
spec 6155 7475 6156
subst 7478 7487 7479 7587 7588
subst 7478 7479 7472 7484 7589
* 1039 362
* 4748 1542
= 7592 6153
= 1542 1
* 1037 5
* 1039 17
= 7596 1
+ 343 69
+ 1717 626
= 7599 1
+ 5 69
+ 17 626
= 7602 25
refl 7601
law 7604
subst 7603 69 5259 6867 7605
= 7599 6991
refl 7598
law 7608
subst 7607 343 5 6049 7609
subst 7600 7601 7475 7606 7610
spec 1065 5 1072
subst 7597 7598 7475 7611 7612
= 1542 1031
refl 362
law 7615
subst 7614 168 1037 1105 7616
subst 7594 7595 7475 7613 7617
refl 7591
law 7619
subst 7593 362 7475 7618 7620
* 1 1542
= 7465 7622
subst 7623 246 1039 5626 7468
subst 7474 7591 7476 7621 7624
subst 7474 7476 7472 7590 7625
subst 7473 7464 7472 7626 7468
+ 5 5235
* 1037 7628
+ 17 5260
* 1039 7630
= 7631 1
+ 5259 6966
+ 7628 7633
+ 5237 7065
+ 7630 7635
= 7636 1
+ 5235 7633
+ 5 7638
+ 5260 7635
+ 17 7640
= 7641 25
= 7640 1
+ 5259 7496
+ 5260 7065
+ 5237 7645
= 7646 6661
refl 7644
law 7648
subst 7647 7496 7470 7500 7649
+ 5260 6661
+ 5237 6629
= 7651 7652
+ 5375 8
+ 5375 1
+ 5 7655
= 7654 7656
all 7657
spec 34 5235 1050
spec 7658 5259 7659
spec 7653 6966 7660
subst 7643 7644 7471 7650 7661
refl 7639
law 7663
subst 7642 7638 7471 7662 7664
+ 7630 1
+ 17 6629
= 7666 7667
spec 4504 5235 4505
spec 7668 7633 7669
subst 7637 7639 7472 7665 7670
* 51 7628
* 17 7628
+ 7672 7673
* 51 7630
* 112 7630
+ 7675 7676
= 7677 1
+ 7628 7673
+ 7630 7676
= 7680 7666
= 7676 1
+ 69 7101
* 112 5260
+ 626 7684
= 7685 1
+ 5259 7101
+ 5237 7684
= 7688 6661
= 7684 1
* 5259 112
spec 6732 112 6733
* 626 127
= 7693 5099
refl 7111
law 7695
subst 7694 69 5259 6867 7696
= 1 7693
spec 7009 112 7010
subst 7698 7111 7101 7699 7696
subst 7690 7111 7691 7697 7700
subst 7690 7691 6966 7692 7701
refl 7687
law 7703
subst 7689 7101 6966 7702 7704
+ 1 7684
= 7685 7706
refl 7683
law 7708
subst 7707 69 5259 6867 7709
subst 7686 7687 7633 7705 7710
* 112 25
+ 626 570
= 7712 7713
spec 5462 5 5463
spec 7714 5235 7715
subst 7682 7683 7633 7711 7716
refl 7679
law 7718
subst 7681 7673 7633 7717 7719
+ 1 7676
= 7677 7721
= 7675 1
+ 343 6769
* 51 5260
+ 1717 7725
= 7726 1
+ 5 6769
+ 17 7725
= 7729 25
spec 56 5235 1050
refl 7728
law 7732
subst 7730 6769 5235 7731 7733
+ 1 7725
= 7726 7735
refl 7724
law 7737
subst 7736 343 5 6049 7738
subst 7727 7728 7628 7734 7739
spec 6056 5235 6062
subst 7723 7724 7628 7740 7741
refl 7674
law 7743
subst 7722 7672 7628 7742 7744
subst 7678 7679 7634 7720 7745
spec 1065 7628 1072
subst 7632 7674 7634 7746 7747
subst 7632 7634 7472 7671 7748
* 1037 1029
* 1039 7308
= 7751 1063
= 7308 1
* 4748 17
= 7754 1
+ 1717 146
= 7756 1
+ 17 146
= 7758 25
refl 1046
law 7760
subst 7759 148 5235 5989 7761
+ 1 146
= 7756 7763
refl 1043
law 7765
subst 7764 343 5 6049 7766
subst 7757 1046 7628 7762 7767
spec 6155 5 6156
subst 7755 1043 7628 7768 7769
= 7308 1031
refl 1029
law 7772
subst 7771 246 1039 5626 7773
subst 7753 1040 7628 7770 7774
refl 7750
law 7776
subst 7752 1029 7628 7775 7777
* 1 7308
= 7461 7779
refl 7455
law 7781
subst 7780 168 1037 1105 7782
subst 7463 7750 7629 7778 7783
subst 7463 7629 7472 7749 7784
subst 7463 7472 7464 7627 7785
subst 7463 7464 1822 7469 7786
subst 7462 7455 1822 7787 7782
* 3493 1
= 7789 7334
= 1 7458
= 7458 1
* 442 246
* 7793 1822
* 479 223
* 7795 3493
* 1 3493
= 7796 7797
* 479 1
= 7799 7392
spec 66 442 1050
spec 7800 246 7801
refl 7794
law 7803
subst 7798 7793 1822 7802 7804
= 1 7796
* 7795 1
* 479 234
= 7807 7808
* 871 5
* 7810 1
* 871 59
= 7811 7812
all 7813
spec 86 442 1050
spec 7814 246 7815
spec 7809 1822 7816
subst 7806 7794 7456 7817 7804
subst 7792 7794 7275 7805 7818
refl 7456
law 7820
subst 7791 7456 7275 7819 7821
refl 7276
law 7823
subst 7790 7275 7456 7822 7824
subst 7460 1822 7455 7788 7825
* 7308 1
* 2409 7827
* 7461 7799
= 7828 7829
* 2455 59
* 871 1
* 231 7832
= 7831 7833
all 7834
* 226 17
* 7836 59
* 487 70
= 7837 7838
all 7839
all 7840
spec 632 168 1050
spec 7841 442 7842
spec 7835 1029 7843
spec 7830 7317 7844
subst 7454 7457 7276 7826 7845
refl 7338
law 7847
subst 7453 7338 7276 7846 7848
refl 7332
law 7850
subst 7452 7276 7338 7849 7851
subst 7337 7340 7323 7450 7852
+ 7329 1
= 7330 7854
refl 7328
law 7856
subst 7855 7274 7277 1050 7857
subst 7331 7332 7323 7853 7858
+ 7310 1
* 3494 7860
+ 7329 7428
= 7861 7862
* 7298 8
+ 7299 7434
= 7864 7865
all 7866
spec 74 1823 1050
spec 7867 7318 7868
spec 7863 1 7869
subst 7326 7328 7323 7859 7870
mp 7324 7325 7871
intro 7872
mp 7316 7320 7873
intro 7874
mp 7307 1050 7875
intro 7876
gen 7877
mp 7280 7296 7878
intro 7879
dne 7880
mp 7273 1050 7881
intro 7882
gen 7883
mp 7169 7264 7884
intro 7885
dne 7886
mp 7166 1050 7887
intro 7888
gen 7889
mp 218 1050 7890
intro 7891
dne 7892
intro 7893
intro 7894
intro 7895
intro 7896
gen 7897
gen 7898
gen 7899
gen 7900
mp 674 7156 7901
intro 7902
* 5230 69
= 7904 1
* 112 83
* 112 69
* 127 7907
= 7908 1
* 112 5564
* 146 148
= 1 7911
spec 7531 70 7532
refl 628
law 7914
subst 7912 628 7910 7913 7915
= 7908 5107
= 7907 1
* 17 148
= 1 7919
= 7919 1
= 7919 70
refl 5564
law 7923
subst 7922 70 1031 1052 7924
subst 7921 7099 6962 7120 7925
subst 7920 5564 6962 7926 7924
* 17 64
= 7501 1
* 1 69
= 7510 59
refl 7930
law 7932
subst 7931 69 5259 6867 7933
* 1031 5
spec 6713 5 6714
* 70 5
= 7522 1031
refl 7937
law 7939
subst 7938 70 1031 1052 7940
= 1 7522
spec 6696 5 6723
subst 7942 7937 7928 7943 7940
subst 7929 7937 7935 7941 7944
subst 7929 7935 7930 7936 7945
subst 7929 7930 6962 7934 7946
= 7907 570
refl 83
law 7949
subst 7948 59 64 6689 7950
subst 7918 7928 6962 7947 7951
subst 7918 6962 5564 7927 7952
refl 7906
law 7954
subst 7917 83 5564 7953 7955
subst 7909 7910 628 7916 7956
spec 5963 59 5966
subst 7905 7906 628 7957 7958
gen 7959
gen 7960
gen 7961
gen 7962
mp 633 7903 7963
intro 7964
spec 615 1 1050
mp 561 7966 1050
* 17 6595
s 7968
= 514 7969
imp 7970 89
all 7971
imp 7972 89
s 59
* 6 7974
= 7975 619
spec 7971 7974 1050
s 64
* 193 7978
* 1 1
* 1 7980
s 7981
= 7979 7982
subst 2094 5 193 1050 2096
* 6 5
s 7985
* 2078 7986
= 7987 1
+ 7980 7981
+ 7980 7989
+ 7980 7990
+ 1 7991
+ 1 7992
+ 1 7993
+ 51 7994
+ 51 7995
* 193 193
* 193 7997
s 7998
* 6 6
* 6 8000
s 8001
= 1 8002
= 8002 1
+ 7995 51
+ 617 618
+ 617 8006
+ 617 8007
+ 5 8008
+ 5 8009
+ 5 8010
+ 51 8011
+ 8012 51
= 8013 1
+ 7994 51
+ 51 8015
+ 8011 51
+ 51 8017
= 8018 413
= 8017 1
+ 51 7993
+ 1 8021
spec 6092 7993 6094
+ 7993 51
+ 1 8024
+ 8010 51
+ 5 8026
= 8027 8
= 8026 1
+ 51 7992
+ 1 8030
spec 6092 7992 6094
+ 7992 51
+ 1 8033
+ 8009 51
+ 5 8035
= 8036 8
= 8035 1
+ 51 7991
+ 1 8039
spec 6092 7991 6094
+ 7991 51
+ 1 8042
+ 8008 51
+ 5 8044
= 8045 8
= 8044 1
+ 51 7990
+ 7980 8048
+ 617 413
+ 617 1
+ 51 8051
= 8050 8052
+ 6595 8
+ 6595 1
+ 5 8055
= 8054 8056
all 8057
spec 34 7980 1050
spec 8058 51 8059
spec 8053 7990 8060
+ 7990 51
+ 7980 8062
+ 8007 51
+ 617 8064
= 8065 8051
= 8064 1
+ 51 7989
+ 7980 8068
spec 8053 7989 8060
+ 7989 51
+ 7980 8071
+ 8006 51
+ 617 8073
= 8074 8051
= 8073 1
+ 51 7981
+ 7980 8077
spec 8053 7981 8060
+ 7981 51
+ 7980 8080
+ 618 51
+ 617 8082
= 8083 8051
+ 618 1
+ 1 618
= 8085 8086
spec 15 7981 1050
spec 8087 51 8088
refl 8081
law 8090
subst 8084 8080 8077 8089 8091
+ 8006 1
+ 617 8085
= 8093 8094
+ 6595 5
+ 8096 1
= 8097 8054
all 8098
spec 23 7980 1050
spec 8099 7981 8100
spec 8095 51 8101
subst 8076 8081 8078 8092 8102
subst 8076 8078 8068 8079 8103
refl 8072
law 8105
subst 8075 8071 8068 8104 8106
+ 8007 1
+ 617 8093
= 8108 8109
spec 8099 7989 8100
spec 8110 51 8111
subst 8067 8072 8069 8107 8112
subst 8067 8069 8048 8070 8113
refl 8063
law 8115
subst 8066 8062 8048 8114 8116
+ 8008 1
+ 617 8108
= 8118 8119
spec 8099 7990 8100
spec 8120 51 8121
subst 8047 8063 8049 8117 8122
subst 8047 8049 8039 8061 8123
refl 8043
law 8125
subst 8046 8042 8039 8124 8126
+ 8009 1
+ 5 8118
= 8128 8129
spec 22 7991 4547
spec 8130 51 8131
subst 8038 8043 8040 8127 8132
subst 8038 8040 8030 8041 8133
refl 8034
law 8135
subst 8037 8033 8030 8134 8136
+ 8010 1
+ 5 8128
= 8138 8139
spec 22 7992 4547
spec 8140 51 8141
subst 8029 8034 8031 8137 8142
subst 8029 8031 8021 8032 8143
refl 8025
law 8145
subst 8028 8024 8021 8144 8146
+ 8011 1
+ 5 8138
= 8148 8149
spec 22 7993 4547
spec 8150 51 8151
subst 8020 8025 8022 8147 8152
subst 8020 8022 7995 8023 8153
refl 8016
law 8155
subst 8019 8015 7995 8154 8156
+ 8012 1
+ 51 8148
= 8158 8159
spec 6644 7994 6645
spec 8160 51 8161
subst 8014 8016 7996 8157 8162
s 7995
= 1 8013
+ 7995 0
s 8166
+ 8012 0
s 8168
= 8169 193
add0 7995
law 8171
refl 8167
law 8173
subst 8170 8166 7995 8172 8174
addS 7995 0
law 8176
subst 8014 8167 8164 8175 8177
refl 8005
law 8179
subst 8165 8005 8164 8178 8180
= 8002 193
= 8001 1
+ 1 7980
+ 1 8184
+ 51 8185
* 413 8186
+ 5 617
+ 5 8188
+ 51 8189
* 1066 8190
= 8191 1
+ 1 7990
+ 8186 8193
+ 5 8007
+ 8190 8195
= 8196 1
+ 8185 8193
+ 51 8198
+ 8189 8195
+ 51 8200
= 8201 413
= 8200 1
+ 8184 8193
+ 1 8204
+ 8188 8195
+ 5 8206
= 8207 8
= 8206 1
+ 7980 8193
+ 1 8210
+ 617 8195
+ 5 8212
= 8213 8
+ 617 8
+ 5 8051
= 8215 8216
spec 8058 1 8059
spec 8217 7990 8218
refl 8211
law 8220
subst 8214 8210 7992 8219 8221
+ 8188 1
= 8223 8216
spec 22 7980 4547
spec 8224 8193 8225
subst 8209 8211 7993 8222 8226
refl 8205
law 8228
subst 8208 8204 7993 8227 8229
+ 8189 1
+ 5 8223
= 8231 8232
spec 22 8184 4547
spec 8233 8193 8234
subst 8203 8205 7994 8230 8235
refl 8199
law 8237
subst 8202 8198 7994 8236 8238
+ 8190 1
+ 51 8231
= 8240 8241
spec 6644 8185 6645
spec 8242 8193 8243
subst 8197 8199 7995 8239 8244
* 51 8186
* 1 8186
+ 8246 8247
* 51 8190
* 5 8190
+ 8249 8250
= 8251 1
+ 8186 8247
+ 8190 8250
= 8254 8240
= 8250 1
* 1 8185
+ 52 8257
* 5 8189
+ 4599 8259
= 8260 1
+ 1 8257
+ 5 8259
= 8263 8
= 8259 1
* 1 8184
+ 7980 8266
* 5 8188
+ 617 8268
= 8269 8051
* 5 8
+ 617 59
= 8271 8272
spec 73 1 4653
spec 8273 7980 8274
refl 8267
law 8276
subst 8270 8266 7989 8275 8277
spec 8273 8184 8274
subst 8265 8267 7990 8278 8279
refl 8262
law 8281
subst 8264 8257 7990 8280 8282
+ 1 8259
= 8260 8284
refl 8258
law 8286
subst 8285 52 1 4661 8287
subst 8261 8262 8193 8283 8288
spec 4668 8185 4669
subst 8256 8258 8193 8289 8290
refl 8253
law 8292
subst 8255 8247 8193 8291 8293
+ 1 8250
= 8251 8295
= 8249 1
* 51 8185
+ 6766 8298
* 51 8189
+ 6766 8300
= 8301 1
+ 51 8298
+ 51 8300
= 8304 413
= 8300 1
* 51 8184
+ 55 8307
* 51 8188
+ 343 8309
= 8310 1
+ 1 8307
+ 5 8309
= 8313 8
= 8309 1
* 51 7980
+ 55 8316
* 51 617
+ 343 8318
= 8319 1
+ 1 8316
+ 5 8318
= 8322 8
spec 56 7980 1050
refl 8321
law 8325
subst 8323 8316 7980 8324 8326
+ 1 8318
= 8319 8328
refl 8317
law 8330
subst 8329 55 1 1058 8331
subst 8320 8321 8184 8327 8332
spec 6060 1 6061
spec 6059 7980 8334
subst 8315 8317 8184 8333 8335
refl 8312
law 8337
subst 8314 8307 8184 8336 8338
+ 1 8309
= 8310 8340
refl 8308
law 8342
subst 8341 55 1 1058 8343
subst 8311 8312 8185 8339 8344
spec 6059 8184 8334
subst 8306 8308 8185 8345 8346
refl 8303
law 8348
subst 8305 8298 8185 8347 8349
+ 1 8300
= 8301 8351
refl 8299
law 8353
subst 8352 6766 51 6781 8354
subst 8302 8303 8186 8350 8355
spec 6788 8185 6789
subst 8297 8299 8186 8356 8357
refl 8248
law 8359
subst 8296 8246 8186 8358 8360
subst 8252 8253 8194 8294 8361
spec 1070 1 1071
spec 1069 8186 8363
subst 8192 8248 8194 8362 8364
subst 8192 8194 7995 8245 8365
* 413 7997
* 1066 8000
= 8368 1067
= 8000 1
* 413 413
* 1066 1066
= 8372 1
+ 413 8184
spec 6643 8184 7230
* 1 413
+ 6786 8376
* 51 1066
* 5 1066
+ 8378 8379
= 8380 1
+ 413 8376
+ 1066 8379
= 8383 6642
= 8379 1
+ 52 7980
+ 4599 617
+ 1 617
= 8387 8388
refl 8386
law 8390
subst 8389 52 1 4661 8391
spec 4668 1 4669
subst 8385 8386 8184 8392 8393
refl 8382
law 8395
subst 8384 8376 8184 8394 8396
+ 1 8379
= 8380 8398
= 8378 1
+ 6766 343
= 8401 1
+ 51 55
+ 51 343
= 8404 413
refl 8403
law 8406
subst 8405 55 1 1058 8407
+ 1 343
= 8401 8409
refl 6787
law 8411
subst 8410 6766 51 6781 8412
subst 8402 8403 413 8408 8413
spec 6788 1 6789
subst 8400 6787 413 8414 8415
refl 8377
law 8417
subst 8399 6786 413 8416 8418
subst 8381 8382 8374 8397 8419
spec 1069 413 8363
subst 8373 8377 8374 8420 8421
subst 8373 8374 8186 8375 8422
* 413 193
* 1066 6
= 8425 1067
refl 8424
law 8427
subst 8426 193 413 7253 8428
* 1 6
= 8000 8430
refl 7997
law 8432
subst 8431 193 413 7253 8433
subst 8370 8424 8371 8429 8434
subst 8370 8371 8186 8423 8435
refl 8367
law 8437
subst 8369 7997 8186 8436 8438
* 1 8000
= 8001 8440
refl 7998
law 8442
subst 8441 193 413 7253 8443
subst 8183 8367 8187 8439 8444
subst 8183 8187 7995 8366 8445
refl 7999
law 8447
subst 8182 7998 7995 8446 8448
subst 8004 8164 8005 8181 8449
subst 8004 8005 7996 8163 8450
subst 8003 7999 7996 8451 8448
+ 51 413
+ 51 8184
* 8453 8454
+ 51 1066
+ 51 8188
* 8456 8457
= 8458 1
+ 1 8193
+ 51 8460
+ 8454 8461
+ 5 8195
+ 51 8463
+ 8457 8464
= 8465 1
+ 8184 8461
+ 51 8467
+ 8188 8464
+ 51 8469
= 8470 413
= 8469 1
+ 7980 8461
+ 1 8473
+ 617 8464
+ 5 8475
= 8476 8
= 8475 1
+ 7980 8460
+ 51 8479
+ 617 8463
+ 51 8481
= 8482 413
= 8481 1
spec 8217 8193 8218
subst 8484 8211 7993 8222 8485
refl 8480
law 8487
subst 8483 8479 7993 8486 8488
spec 8053 8460 8060
subst 8478 8480 8021 8489 8490
refl 8474
law 8492
subst 8477 8473 8021 8491 8493
spec 8224 8461 8225
subst 8472 8474 8022 8494 8495
subst 8472 8022 7995 8023 8496
refl 8468
law 8498
subst 8471 8467 7995 8497 8499
+ 8457 1
+ 51 8223
= 8501 8502
spec 6644 8184 6645
spec 8503 8461 8504
subst 8466 8468 7996 8500 8505
* 51 8454
* 413 8454
+ 8507 8508
* 51 8457
* 1066 8457
+ 8510 8511
= 8512 1
+ 8454 8508
+ 8457 8511
= 8515 8501
= 8511 1
+ 1 7989
+ 8454 8518
+ 5 8006
+ 8457 8520
= 8521 1
+ 8184 8518
+ 51 8523
+ 8188 8520
+ 51 8525
= 8526 413
= 8525 1
+ 7980 8518
+ 1 8529
+ 617 8520
+ 5 8531
= 8532 8
spec 8217 7989 8218
refl 8530
law 8535
subst 8533 8529 8193 8534 8536
spec 8224 8518 8225
subst 8528 8530 8460 8537 8538
refl 8524
law 8540
subst 8527 8523 8460 8539 8541
spec 8503 8518 8504
subst 8522 8524 8461 8542 8543
* 1 8454
+ 8507 8545
* 5 8457
+ 8510 8547
= 8548 1
+ 8454 8545
+ 8457 8547
= 8551 8501
= 8547 1
+ 52 8266
+ 4599 8268
= 8555 1
+ 1 8266
+ 5 8268
= 8558 8
refl 8557
law 8560
subst 8559 8266 7989 8275 8561
+ 1 8268
= 8555 8563
refl 8554
law 8565
subst 8564 52 1 4661 8566
subst 8556 8557 8518 8562 8567
spec 4668 8184 4669
subst 8553 8554 8518 8568 8569
refl 8550
law 8571
subst 8552 8545 8518 8570 8572
+ 1 8547
= 8548 8574
= 8510 1
+ 6766 8307
+ 6766 8309
= 8578 1
+ 51 8307
+ 51 8309
= 8581 413
refl 8580
law 8583
subst 8582 8307 8184 8336 8584
= 8578 8340
refl 8577
law 8587
subst 8586 6766 51 6781 8588
subst 8579 8580 8454 8585 8589
spec 6788 8184 6789
subst 8576 8577 8454 8590 8591
refl 8546
law 8593
subst 8575 8507 8454 8592 8594
subst 8549 8550 8519 8573 8595
spec 1069 8454 8363
subst 8517 8546 8519 8596 8597
subst 8517 8519 8461 8544 8598
refl 8514
law 8600
subst 8516 8508 8461 8599 8601
+ 1 8511
= 8512 8603
refl 8509
law 8605
subst 8604 8507 8454 8592 8606
subst 8513 8514 8462 8602 8607
* 8456 1
+ 55 1067
= 8609 8610
spec 1070 413 1071
spec 8611 8454 8612
subst 8459 8509 8462 8608 8613
subst 8459 8462 7996 8506 8614
* 193 1
s 8616
* 8453 8617
* 8456 7986
= 8619 8609
= 7986 1
+ 8184 51
+ 8188 51
= 8623 1
+ 51 7980
+ 1 8625
spec 6092 7980 6094
+ 7980 51
+ 1 8628
+ 617 51
+ 5 8630
= 8631 8
= 8051 8388
spec 15 7980 1050
spec 8633 51 8634
refl 8629
law 8636
subst 8632 8628 8625 8635 8637
spec 8224 51 8225
subst 8624 8629 8626 8638 8639
subst 8624 8626 8454 8627 8640
s 8184
= 1 8623
+ 8184 0
s 8644
+ 8188 0
s 8646
= 8647 193
add0 8184
law 8649
refl 8645
law 8651
subst 8648 8644 8184 8650 8652
addS 8184 0
law 8654
subst 8624 8645 8642 8653 8655
refl 8622
law 8657
subst 8643 8622 8642 8656 8658
= 7986 193
= 7985 1
* 413 1
* 1066 5
= 8663 1
+ 55 7980
+ 343 617
= 8666 8388
refl 8665
law 8668
subst 8667 55 1 1058 8669
spec 1069 1 8363
subst 8664 8665 8184 8670 8671
= 7985 64
refl 8616
law 8674
subst 8673 193 413 7253 8675
subst 8661 8662 8184 8672 8676
refl 8617
law 8678
subst 8660 8616 8184 8677 8679
subst 8621 8642 8622 8659 8680
subst 8621 8622 8454 8641 8681
refl 8618
law 8683
subst 8620 8617 8454 8682 8684
* 1 7986
= 7987 8686
s 193
= 2078 1
+ 413 51
+ 1066 51
= 8691 1
+ 51 7234
+ 51 7205
= 8694 413
refl 8693
law 8696
subst 8695 7234 413 7236 8697
spec 6643 51 7230
subst 8692 8693 8453 8698 8699
s 413
= 1 8691
+ 413 0
s 8703
+ 1066 0
s 8705
= 8706 193
add0 413
law 8708
refl 8704
law 8710
subst 8707 8703 413 8709 8711
addS 413 0
law 8713
subst 8692 8704 8701 8712 8714
refl 8690
law 8716
subst 8702 8690 8701 8715 8717
= 2078 193
refl 8688
law 8720
subst 8719 193 413 7253 8721
subst 8689 8701 8690 8718 8722
subst 8689 8690 8453 8700 8723
* 8688 8617
refl 8725
law 8726
subst 8687 8688 8453 8724 8727
subst 7988 8618 8455 8685 8728
subst 7988 8455 7996 8615 8729
subst 7988 7996 7999 8452 8730
subst 7983 193 5 7984 8731
mp 7976 7977 8732
intro 8733
mp 7973 1050 8734
intro 8735
gen 8736
mp 196 7967 8737
intro 8738
dne 8739
intro 8740
gen 8741
mp 625 7965 8742
intro 8743
spec 198 1 1050
= 0 1
imp 8746 89
imp 561 8747
spec 189 0 1050
spec 8748 1 8749
mp 561 8750 1050
subst 6490 1 0 1050 6492
mp 8746 8751 8752
intro 8753
mp 192 8745 8754
intro 8755
gen 8756
mp 616 8744 8757
intro 8758
= 8 246
imp 8760 89
all 8761
imp 8762 89
imp 8763 600
imp 561 8764
all 8765
imp 8766 604
imp 8767 89
imp 8768 89
imp 561 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 612 8774
all 8775
= 8 0
imp 8777 89
all 8778
imp 8779 89
imp 8780 600
imp 561 8781
all 8782
imp 8783 200
imp 8784 89
imp 8785 89
imp 561 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
ind 612
= 59 168
imp 8793 89
all 8794
imp 8795 89
imp 8780 8796
imp 561 8797
all 8798
imp 102 89
imp 8799 8800
imp 8801 89
imp 8802 89
imp 417 8803
imp 8804 89
spec 8789 193 1050
mp 417 1050 7171
= 413 0
imp 8808 89
all 8809
imp 8810 89
spec 181 0 1050
imp 108 561
imp 557 8813
all 8814
spec 125 51 1050
spec 8815 1 8816
spec 8814 0 8817
mp 561 8818 1050
mp 8780 8819 1050
mp 8811 8812 8820
intro 8821
dne 8822
intro 8823
intro 8824
gen 8825
mp 8799 1050 8826
mp 102 8827 3870
intro 8828
mp 8802 8807 8829
intro 8830
mp 8805 8806 8831
intro 8832
mp 8791 8792 8833
= 8 223
imp 8835 89
all 8836
imp 8837 89
imp 8838 600
imp 561 8839
all 8840
imp 817 89
imp 8841 8842
imp 8843 89
imp 8844 89
imp 561 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
* 5 168
= 413 8851
imp 8852 89
all 8853
imp 8854 89
* 17 246
= 59 8856
imp 8857 89
all 8858
imp 8859 89
imp 8763 8860
imp 561 8861
all 8862
= 113 8851
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8863 8868
imp 8869 89
imp 8870 89
imp 8855 8871
imp 8872 89
spec 8848 8430 1050
= 413 168
imp 8875 89
all 8876
imp 8877 89
spec 568 1 1050
spec 567 6 8879
mp 561 8880 1050
spec 417 5 1050
mp 8878 8881 8882
mp 8855 1050 8883
= 1 168
imp 8885 89
= 70 112
imp 8887 89
all 8888
imp 8889 89
= 70 148
imp 8891 89
all 8892
imp 8893 89
imp 8890 8894
spec 581 1 1050
spec 580 5 8896
spec 8895 168 8897
imp 641 689
imp 561 8899
spec 8900 1 1050
mp 561 8901 1050
spec 583 17 6474
spec 209 168 6472
mp 8763 8904 1050
mp 8886 8905 1050
mp 263 8903 8906
mp 596 8902 8907
mp 600 8898 8908
mp 8860 1050 8909
intro 8910
= 64 8851
spec 8858 5 1050
= 1031 8856
subst 6490 1 168 1050 6492
* 1 246
= 251 8916
spec 66 168 1050
spec 8917 5 8918
subst 8914 168 1 8915 8919
mp 8912 8913 8920
intro 8921
mp 8860 1050 8922
intro 8923
mp 8886 8911 8924
intro 8925
dne 8926
intro 8927
intro 8928
gen 8929
mp 8863 1050 8930
= 8 8851
imp 8932 89
all 8933
imp 8934 89
spec 2980 1 2981
spec 4050 8430 8936
mp 121 8937 1050
spec 591 1 1050
spec 590 6 8939
mp 8878 8940 8882
mp 8935 8938 8941
mp 8867 8931 8942
intro 8943
mp 8870 8884 8944
intro 8945
mp 8873 8874 8946
intro 8947
intro 8948
mp 121 1050 1050
intro 8950
intro 8951
mp 605 1050 8952
intro 8953
dne 8954
mp 121 8949 8955
intro 8956
mp 603 1050 1050
intro 8958
intro 8959
mp 605 1050 8960
intro 8961
dne 8962
mp 603 8957 8963
intro 8964
mp 606 1050 1050
intro 8966
intro 8967
mp 608 1050 8968
intro 8969
dne 8970
mp 606 8965 8971
intro 8972
mp 608 1050 3153
intro 8974
dne 8975
mp 561 8973 8976
intro 8977
mp 609 8978 1050
mp 8850 1050 8979
intro 8980
gen 8981
mp 611 1050 8982
intro 8983
dne 8984
intro 8985
gen 8986
mp 8776 8834 8987
gen 8988
mp 614 8759 8989
intro 8990
+ 4602 1
= 8992 69
imp 8993 89
all 8994
imp 8995 89
= 25 4602
imp 8997 89
all 8998
imp 8999 89
= 113 5448
imp 9001 89
all 9002
imp 9003 89
+ 5448 1
= 9005 5
imp 9006 89
all 9007
imp 9008 89
imp 9009 121
imp 9004 9010
spec 4051 4599 4052
spec 9011 59 9012
= 5 4599
imp 1026 121
spec 110 5 1050
spec 9015 4599 9016
= 1 4602
refl 4599
law 9019
subst 9018 4599 5 4625 9020
mp 9014 9017 9021
mp 9000 9013 9022
= 9005 148
imp 9024 89
all 9025
imp 9026 89
imp 561 9027
imp 6281 9028
= 147 5459
imp 9030 89
all 9031
imp 9032 89
imp 108 9033
imp 4101 9034
all 9035
= 2699 112
imp 9037 89
all 9038
imp 9039 89
* 225 17
+ 9041 1
= 9042 148
imp 9043 89
all 9044
imp 9045 89
imp 108 9046
imp 9040 9047
all 9048
all 9049
spec 157 5 1050
spec 9050 5 9051
spec 9036 51 9052
spec 9029 1 9053
mp 3188 9054 3190
mp 561 9055 1050
mp 8996 9023 9056
intro 9057
gen 9058
gen 9059
mp 592 8991 9060
intro 9061
+ 1027 1
= 9063 7205
imp 9064 89
all 9065
imp 9066 89
= 5327 18
imp 9068 89
all 9069
imp 9070 89
imp 9071 4048
all 9072
spec 166 5 1050
spec 9073 1 9074
spec 164 51 9075
= 169 7205
imp 9077 89
all 9078
imp 9079 89
= 9063 168
imp 9081 89
all 9082
imp 9083 89
+ 1033 1
= 9085 246
imp 9086 89
all 9087
imp 9088 89
= 9085 5
imp 9090 89
all 9091
imp 9092 89
imp 1808 9093
imp 9089 9094
+ 4774 1
= 9096 17
imp 9097 89
all 9098
imp 9099 89
= 9096 5
imp 9101 89
all 9102
imp 9103 89
imp 108 9104
imp 9100 9105
all 9106
spec 125 7205 1050
spec 9107 6 9108
spec 9095 7234 9109
= 7205 6
imp 7208 9093
spec 110 7205 1050
spec 9112 6 9113
refl 6
law 9115
subst 8885 6 1066 7223 9116
subst 7208 1066 6 9117 7206
mp 9111 9114 9118
mp 9084 9110 9119
= 7 7205
imp 9121 89
all 9122
imp 9123 89
= 385 168
imp 9125 89
all 9126
imp 9127 89
imp 186 1808
imp 9128 9129
spec 3251 193 3252
spec 9130 7234 9131
mp 173 9132 1050
= 193 7234
imp 7233 186
spec 110 193 1050
spec 9135 7234 9136
subst 7237 7234 413 7236 7251
subst 7233 413 7234 9138 7253
mp 9134 9137 9139
mp 9124 9133 9140
mp 9080 9120 9141
mp 9067 9076 9142
intro 9143
gen 9144
gen 9145
mp 585 9062 9146
intro 9147
= 5107 626
imp 9149 89
all 9150
imp 9151 89
* 112 64
= 9153 69
spec 9150 64 1050
* 127 5259
= 9156 1
* 570 5
* 5459 17
= 9159 1031
refl 9158
law 9161
subst 9160 570 17 1050 9162
= 1 9159
spec 5964 1 5965
spec 5494 5 9165
subst 9164 9158 9153 9166 9162
subst 9157 9158 69 9163 9167
mp 9154 9155 9168
intro 9169
mp 9152 1050 9170
intro 9171
gen 9172
mp 573 1050 9173
intro 9174
dne 9175
intro 9176
gen 9177
gen 9178
gen 9179
mp 582 9148 9180
intro 9181
+ 6766 1
= 9183 69
imp 9184 89
all 9185
imp 9186 89
= 413 6766
imp 9188 89
all 9189
imp 9190 89
= 9183 5
imp 9192 89
all 9193
imp 9194 89
imp 9195 561
imp 9191 9196
spec 8815 6766 8816
spec 9197 59 9198
= 51 6766
= 51 1
imp 9201 561
spec 110 51 1050
spec 9202 6766 9203
= 1 6766
refl 6766
law 9206
subst 9205 6766 51 6781 9207
mp 9200 9204 9208
mp 9191 9199 9209
= 9183 148
imp 9211 89
all 9212
imp 9213 89
imp 561 9214
imp 751 9215
= 4120 5459
imp 9217 89
all 9218
imp 9219 89
imp 108 9220
imp 637 9221
all 9222
spec 4135 5 4136
spec 9223 51 9224
spec 9216 1 9225
mp 557 9226 1050
mp 561 9227 1050
mp 9187 9210 9228
intro 9229
intro 9230
gen 9231
gen 9232
mp 569 9182 9233
intro 9234
imp 1019 104
imp 1134 9236
all 9237
all 9238
imp 552 9239
all 9240
= 224 344
imp 9242 89
all 9243
imp 9244 89
+ 349 127
= 17 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9245 9251
imp 9252 89
imp 9253 89
imp 384 9254
imp 9255 89
imp 9256 89
imp 357 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 409 104
imp 9265 9266
all 9267
all 9268
ind 552
spec 411 1 1050
mp 409 9271 1050
subst 6490 1 51 9272 6492
spec 411 5 1050
mp 9265 9274 1050
subst 1026 51 1 9273 9275
intro 9276
intro 9277
gen 9278
gen 9279
mp 9269 9270 9280
= 17 251
imp 9282 89
imp 1437 9283
imp 9284 89
imp 9285 89
all 9286
= 385 1216
imp 9288 89
all 9289
imp 9290 89
+ 1221 112
= 17 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9291 9297
imp 9298 89
imp 9299 89
imp 1214 9300
imp 9301 89
imp 9302 89
imp 357 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
= 5 234
imp 9312 89
imp 9311 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 1204 9318
spec 523 17 1050
spec 9319 5 9320
mp 1134 9321 1050
= 17 234
imp 9323 89
imp 9311 9324
imp 9325 89
imp 9326 89
all 9327
imp 1855 381
all 9329
all 9330
* 1169 5
s 9332
= 385 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 112
= 17 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 89
imp 9331 9347
imp 9348 89
imp 9349 89
imp 357 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
= 5 7381
imp 9359 89
imp 9358 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 1277 9365
spec 523 112 1050
spec 9366 5 9367
mp 1380 9368 1050
= 112 17
= 7836 1
mp 9323 1050 1050
intro 9372
intro 9373
mp 9325 1050 9374
intro 9375
dne 9376
subst 4415 17 234 9377 4422
= 7836 7381
= 1289 9333
imp 9380 89
all 9381
imp 9382 89
+ 9338 225
= 17 9384
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 9383 9389
imp 9390 89
imp 9391 89
imp 9331 9392
imp 9393 89
imp 9394 89
imp 357 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9358 1026
imp 9403 9404
= 169 1878
imp 9406 89
all 9407
imp 9408 89
imp 9409 381
all 9410
all 9411
= 224 2099
imp 9413 89
all 9414
imp 9415 89
* 1 2099
+ 9417 127
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9416 9423
imp 9424 89
imp 9425 89
imp 9412 9426
imp 9427 89
imp 9428 89
imp 357 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
= 385 2099
imp 9438 89
all 9439
imp 9440 89
+ 9417 112
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 89
imp 9412 9450
imp 9451 89
imp 9452 89
imp 357 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 104
imp 9437 9462
all 9463
spec 9464 5 1050
spec 9405 1 9465
= 112 231
imp 9467 89
imp 1241 9468
mp 1241 1050 1050
intro 9470
intro 9471
mp 9469 1050 9472
intro 9473
dne 9474
mp 1241 9466 9475
mp 9311 1050 1050
intro 9477
intro 9478
mp 9325 1050 9479
intro 9480
dne 9481
mp 9311 9476 9482
refl 231
law 9484
subst 9379 5 1 9483 9485
subst 9371 234 17 9378 9486
mp 9467 1050 1050
intro 9488
intro 9489
mp 9469 1050 9490
intro 9491
dne 9492
subst 3700 231 17 9487 9493
mp 9370 1050 9494
intro 9495
gen 9496
mp 9328 9369 9497
intro 9498
dne 9499
mp 37 1050 9500
intro 9501
gen 9502
mp 9287 9322 9503
intro 9504
dne 9505
intro 9506
intro 9507
gen 9508
gen 9509
intro 9510
gen 9511
mp 9241 9281 9512
mp 553 9235 9513
intro 9514
imp 9287 89
= 112 234
imp 9517 89
imp 9311 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
s 7836
= 7 9524
imp 9525 89
all 9526
imp 9527 89
* 1 9524
+ 9529 5
= 112 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9528 9535
imp 9536 89
imp 9537 89
all 9538
imp 1649 89
all 9540
imp 9541 89
all 9542
spec 440 5 1050
spec 9543 1 9544
spec 438 112 9545
= 127 7381
imp 9547 89
imp 9358 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
spec 9551 1 1050
= 127 350
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 348 9559
imp 9560 89
= 442 285
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 283 9566
imp 9567 89
= 442 373
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 371 9573
imp 9574 89
imp 9568 9575
imp 1138 9576
all 9577
all 9578
= 169 1143
imp 9580 89
all 9581
imp 9582 89
+ 1148 17
= 127 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
imp 9591 89
imp 9579 9592
imp 9593 89
imp 9594 89
imp 9561 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
spec 9309 17 1050
= 342 1718
imp 9602 89
all 9603
imp 9604 89
+ 1723 51
= 112 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
* 365 127
s 9614
= 364 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 362
= 225 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
imp 928 9628
imp 483 9629
all 9630
all 9631
imp 9632 9538
imp 9633 89
imp 9634 89
imp 9613 9635
imp 9636 89
spec 9598 5 1050
mp 9613 1050 1050
= 385 1169
imp 9640 89
all 9641
imp 9642 89
* 1762 225
s 9644
= 1837 9645
imp 9646 89
all 9647
imp 9648 89
* 1 9645
+ 9650 1029
= 442 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9649 9656
imp 9657 89
imp 2494 9658
imp 9643 9659
* 365 442
s 9661
= 364 9662
imp 9663 89
all 9664
imp 9665 89
* 1 9662
+ 9667 362
= 479 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9666 9673
imp 9674 89
imp 784 9675
imp 1246 9676
all 9677
spec 9678 5 1050
spec 9660 1 9679
= 2726 984
imp 9681 89
all 9682
imp 9683 89
imp 2746 1808
imp 3032 9685
spec 3251 442 3252
spec 9686 443 9687
mp 483 9688 1050
spec 102 442 1050
mp 9684 9689 9690
mp 988 9680 9691
mp 928 9692 1050
intro 9693
intro 9694
gen 9695
gen 9696
mp 9632 1050 9697
mp 9537 9698 1050
intro 9699
mp 9634 9639 9700
intro 9701
mp 9637 9638 9702
intro 9703
mp 9600 9601 9704
intro 9705
mp 9311 1050 9706
+ 488 1
* 992 17
s 9709
= 9708 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 487
= 112 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
= 224 9710
imp 9724 89
all 9725
imp 9726 89
+ 9715 127
= 112 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
* 1177 112
s 9736
= 1289 9737
imp 9738 89
all 9739
imp 9740 89
* 1 9737
+ 9742 225
= 127 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9741 9748
imp 9749 89
= 7 9737
imp 9751 89
all 9752
imp 9753 89
+ 9742 5
= 127 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9754 9760
imp 9761 89
imp 9762 3700
imp 9750 9763
* 1250 127
s 9765
= 169 9766
imp 9767 89
all 9768
imp 9769 89
* 1 9766
+ 9771 17
= 225 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9770 9777
imp 9778 89
= 7 9766
imp 9780 89
all 9781
imp 9782 89
+ 9771 5
= 225 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 104
imp 9779 9792
all 9793
imp 2494 104
imp 2482 9795
all 9796
all 9797
= 479 314
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 312 9803
imp 9804 89
= 479 326
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 325 9810
imp 9811 89
imp 9812 104
imp 9805 9813
all 9814
all 9815
all 9816
spec 339 17 1050
spec 9817 5 9818
spec 9798 223 9819
spec 9794 112 9820
spec 9764 234 9821
mp 9735 9822 1050
= 1289 226
imp 9824 89
all 9825
imp 9826 89
= 2993 443
imp 9828 89
all 9829
imp 9830 89
= 7 1439
imp 9832 89
all 9833
imp 9834 89
* 1 1439
+ 9836 5
= 127 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9835 9842
imp 9843 89
+ 1143 1
= 9845 9737
imp 9846 89
all 9847
imp 9848 89
+ 9742 1142
= 127 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9849 9855
imp 9856 89
imp 9844 9857
imp 9831 9858
imp 988 9629
all 9860
spec 9861 127 1050
spec 9859 1 9862
spec 92 223 1050
mp 9827 9863 9864
mp 9537 9865 1050
mp 9723 9823 9866
mp 9517 9707 9867
intro 9868
mp 9520 9554 9869
intro 9870
mp 9553 1050 9871
intro 9872
gen 9873
mp 9539 9546 9874
intro 9875
dne 9876
intro 9877
mp 466 1050 1050
intro 9879
intro 9880
mp 468 1050 9881
intro 9882
dne 9883
mp 466 9878 9884
intro 9885
mp 450 1050 1050
intro 9887
intro 9888
mp 468 1050 9889
intro 9890
dne 9891
mp 450 9886 9892
intro 9893
mp 469 1050 1050
intro 9895
intro 9896
mp 471 1050 9897
intro 9898
dne 9899
mp 469 9894 9900
intro 9901
mp 471 1050 2385
intro 9903
dne 9904
mp 357 9902 9905
intro 9906
mp 472 9907 1050
mp 9523 1050 9908
intro 9909
gen 9910
mp 474 1050 9911
intro 9912
dne 9913
mp 9516 1050 9914
intro 9915
gen 9916
mp 477 1050 9917
intro 9918
dne 9919
intro 9920
gen 9921
gen 9922
mp 524 9515 9923
intro 9924
imp 301 89
all 9926
+ 728 5
= 9928 17
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 325 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
* 193 5
spec 429 9939 1050
spec 9938 17 9940
imp 333 89
all 9942
imp 9943 89
spec 9942 1 1050
= 9928 225
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 325 9950
imp 9951 89
imp 9952 333
* 654 1
+ 9954 5
= 9955 442
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 1507 9960
imp 9961 89
imp 9962 1516
all 9963
= 294 479
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 283 9969
imp 9970 89
= 479 285
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 283 9976
imp 9977 89
imp 9971 9978
all 9979
all 9980
spec 434 112 1050
spec 9981 17 9982
spec 9964 5 9983
spec 9953 1 9984
mp 301 9985 1050
mp 292 9945 9986
intro 9987
mp 9944 1050 9988
intro 9989
gen 9990
mp 9927 9941 9991
intro 9992
dne 9993
gen 9994
gen 9995
gen 9996
mp 441 9925 9997
intro 9998
mp 283 1050 1050
intro 10000
intro 10001
mp 300 1050 10002
intro 10003
dne 10004
mp 283 1050 10005
mp 298 1050 1050
intro 10007
intro 10008
mp 300 1050 10009
intro 10010
dne 10011
spec 316 1 1050
= 225 1
+ 3985 17
= 10015 42
= 728 313
spec 66 279 1050
spec 10017 1 10018
refl 294
law 10020
subst 10016 293 284 10019 10021
= 1 10015
subst 10023 294 127 1050 10021
subst 10014 294 285 10022 10024
mp 286 10013 10025
intro 10026
mp 318 1050 10027
intro 10028
gen 10029
mp 297 10012 10030
intro 10031
dne 10032
mp 289 10006 10033
intro 10034
intro 10035
gen 10036
gen 10037
gen 10038
gen 10039
mp 435 9999 10040
intro 10041
= 264 168
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 263 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 428 10052
all 10053
= 7 168
imp 10055 89
all 10056
imp 10057 89
+ 514 5
= 10059 0
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
ind 428
+ 58 0
= 10071 0
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 417 10076
imp 10077 89
spec 10067 0 1050
* 193 0
+ 10080 0
= 10081 0
spec 10073 0 1050
* 6 0
+ 10084 0
= 10085 1
mul0 193
law 10087
add0 10080
law 10089
subst 10086 10080 0 10088 10090
mp 10082 10083 10091
intro 10092
mp 10075 8807 10093
intro 10094
mp 10078 10079 10095
intro 10096
mp 10069 10070 10097
+ 234 5
= 10099 246
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 6259 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
mp 422 1050 1050
intro 10110
intro 10111
mp 424 1050 10112
intro 10113
dne 10114
+ 7381 5
= 10116 223
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 6350 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
= 6 246
imp 10127 89
= 1757 223
imp 10129 89
all 10130
imp 10131 89
+ 234 168
= 10133 246
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
spec 10124 6 1050
imp 7204 89
= 1763 5
imp 10143 89
all 10144
imp 10145 89
imp 10142 10146
imp 1808 10147
spec 210 6 1050
spec 10148 246 10149
mp 3196 10150 1050
mp 10128 10151 1050
mp 10132 1050 10152
+ 251 6
= 10154 168
spec 10135 1 1050
+ 231 168
= 10157 1
s 264
+ 231 17
s 10160
= 10161 193
refl 10159
law 10163
subst 10162 264 17 1050 10164
addS 251 5
law 10166
subst 10158 10159 168 10165 10167
mp 10155 10156 10168
intro 10169
mp 10137 10153 10170
intro 10171
mp 10140 10141 10172
intro 10173
mp 10126 1050 10174
intro 10175
+ 234 0
= 10177 246
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 4109 10182
imp 10183 89
spec 10124 0 1050
spec 417 112 1050
mp 4109 1050 10186
* 246 193
+ 10188 0
= 10189 168
spec 10179 193 1050
* 223 6
+ 10192 0
= 10193 1
+ 251 246
+ 231 223
= 10196 1
+ 64 1
+ 64 168
= 10198 10199
= 1 223
subst 8885 6 246 1050 9116
refl 246
law 10203
subst 10201 246 6 10202 10204
+ 58 6
refl 10206
law 10207
subst 10200 6 246 10205 10208
subst 10197 10154 168 10168 10209
mulS 246 1
law 10211
add0 10188
law 10213
subst 10194 10188 10195 10212 10214
subst 10194 10195 168 10210 10215
mp 10190 10191 10216
intro 10217
mp 10181 10187 10218
intro 10219
mp 10184 10185 10220
intro 10221
mp 10126 1050 10222
intro 10223
mp 10128 10176 10224
intro 10225
dne 10226
mp 10126 1050 10227
intro 10228
gen 10229
mp 421 10115 10230
intro 10231
dne 10232
intro 10233
mp 263 1050 1050
intro 10235
intro 10236
mp 424 1050 10237
intro 10238
dne 10239
mp 263 10234 10240
mp 10109 1050 10241
intro 10242
gen 10243
mp 427 1050 10244
intro 10245
dne 10246
intro 10247
gen 10248
mp 10054 10098 10249
gen 10250
mp 430 10042 10251
intro 10252
imp 97 417
spec 175 0 1050
spec 10254 1 10255
mp 97 10256 6241
gen 10257
mp 418 10253 10258
intro 10259
= 5 51
= 17 51
= 224 1718
imp 10263 89
all 10264
imp 10265 89
+ 1723 127
= 112 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
= 112 1
imp 1731 10275
imp 10274 10276
= 169 1680
imp 10278 89
all 10279
imp 10280 89
+ 1685 17
= 127 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
= 7 1680
imp 10290 89
all 10291
imp 10292 89
+ 1685 5
= 127 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10293 10299
imp 10300 89
imp 10301 104
imp 10289 10302
all 10303
= 442 314
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 312 10309
imp 10310 89
= 442 326
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 325 10316
imp 10317 89
imp 10318 104
imp 10311 10319
all 10320
all 10321
all 10322
spec 339 5 1050
spec 10323 1 10324
spec 337 0 10325
spec 10304 17 10326
spec 10277 51 10327
mp 397 10328 1050
mp 357 10329 1050
intro 10330
mp 397 1050 1050
intro 10332
intro 10333
mp 399 1050 10334
intro 10335
dne 10336
mp 397 10331 10337
intro 10338
mp 384 1050 1050
intro 10340
intro 10341
mp 399 1050 10342
intro 10343
dne 10344
mp 384 10339 10345
intro 10346
mp 400 1050 1050
intro 10348
intro 10349
mp 402 1050 10350
intro 10351
dne 10352
mp 400 10347 10353
intro 10354
mp 402 1050 2385
intro 10356
dne 10357
mp 357 10355 10358
intro 10359
mp 403 10360 1050
mp 10262 1050 10361
intro 10362
gen 10363
mp 405 1050 10364
intro 10365
dne 10366
mp 10261 1050 10367
intro 10368
gen 10369
mp 408 1050 10370
intro 10371
dne 10372
intro 10373
gen 10374
mp 412 10260 10375
intro 10376
+ 728 17
= 10378 225
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 312 10383
imp 10384 89
+ 4162 112
= 10386 442
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 3966 10391
imp 10392 89
= 7 3308
imp 10394 89
all 10395
imp 10396 89
+ 4162 5
= 10398 442
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10397 10403
imp 10404 89
imp 10405 1026
imp 10393 10406
+ 4174 17
= 10408 479
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 3347 10413
imp 10414 89
= 7 3343
imp 10416 89
all 10417
imp 10418 89
+ 4174 5
= 10420 479
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 10419 10425
imp 10426 89
imp 10427 104
imp 10415 10428
all 10429
= 252 871
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 250 10435
imp 10436 89
= 264 871
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 263 10442
imp 10443 89
imp 10444 104
imp 10437 10445
all 10446
all 10447
spec 276 127 1050
spec 10448 278 10449
spec 10430 5 10450
spec 10407 1 10451
+ 3313 5
= 442 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10397 10458
imp 10459 89
imp 10460 10405
+ 4196 5
= 10462 479
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 775 10467
imp 10468 89
imp 784 10469
all 10470
= 871 285
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 283 10476
imp 10477 89
= 294 871
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 283 10483
imp 10484 89
imp 10478 10485
all 10486
all 10487
spec 305 127 1050
spec 10488 112 10489
spec 10471 17 10490
spec 10461 5 10491
mp 321 10492 1050
mp 10385 10452 10493
spec 10461 1 10491
mp 333 10495 1050
mp 9952 10494 10496
intro 10497
intro 10498
gen 10499
gen 10500
gen 10501
gen 10502
gen 10503
mp 340 10377 10504
intro 10505
mp 291 1050 10002
intro 10507
dne 10508
mp 283 1050 10509
spec 10380 1 1050
= 10015 1
subst 10512 285 127 3903 10022
mp 295 10511 10513
intro 10514
mp 10382 1050 10515
intro 10516
gen 10517
mp 288 3893 10518
intro 10519
dne 10520
mp 298 10510 10521
intro 10522
intro 10523
gen 10524
gen 10525
gen 10526
gen 10527
mp 306 10506 10528
intro 10529
imp 236 89
all 10531
= 232 10160
= 4551 1076
= 127 112
imp 10534 10535
= 4775 13
= 225 5
imp 10537 10538
all 10539
spec 46 112 1050
spec 10540 17 10541
spec 10536 231 10542
+ 7836 127
= 10544 1
= 442 1
+ 7381 112
+ 7836 112
= 10547 10548
imp 596 1026
imp 121 10550
spec 214 5 1050
spec 10551 1 10552
= 385 226
imp 10554 89
all 10555
imp 10556 89
= 224 443
imp 10558 89
all 10559
imp 10560 89
+ 487 112
= 10562 442
+ 7381 127
= 10564 442
imp 10565 204
imp 10563 10566
imp 10561 10567
= 1289 984
imp 10569 89
all 10570
imp 10571 89
+ 1142 127
= 10573 479
* 443 1
+ 10575 225
= 10576 479
imp 10577 204
imp 10574 10578
imp 10572 10579
all 10580
= 2993 1169
imp 10582 89
all 10583
imp 10584 89
+ 1215 225
= 10586 871
* 984 1
+ 10588 17
= 10589 871
imp 10590 204
imp 10587 10591
imp 10585 10592
all 10593
all 10594
= 224 1242
imp 10596 89
all 10597
imp 10598 89
+ 9332 112
= 10600 904
* 1169 1
+ 10602 17
= 10603 904
imp 10604 204
imp 10601 10605
imp 10599 10606
all 10607
all 10608
all 10609
= 232 1596
= 235 1596
imp 10612 204
imp 10611 10613
imp 230 10614
all 10615
all 10616
all 10617
all 10618
spec 244 225 1050
spec 10619 127 10620
spec 10610 17 10621
spec 10595 112 10622
spec 10581 1 10623
spec 10568 5 10624
mp 10557 10625 1050
mp 236 10626 1050
mp 233 10627 1050
mp 108 10553 10628
= 1289 443
imp 10630 89
all 10631
imp 10632 89
= 10544 442
= 10547 442
imp 10635 596
imp 10634 10636
imp 10633 10637
= 2993 984
imp 10639 89
all 10640
imp 10641 89
+ 1142 225
= 10643 479
+ 10575 127
= 10645 479
imp 10646 204
imp 10644 10647
imp 10642 10648
all 10649
= 2132 1169
imp 10651 89
all 10652
imp 10653 89
+ 1215 442
= 10655 871
imp 10656 10591
imp 10654 10657
all 10658
all 10659
spec 10610 112 10621
spec 10660 17 10661
spec 10650 5 10662
spec 10638 1 10663
mp 230 10664 1050
mp 233 10665 1050
mp 236 10666 1050
mp 204 10629 10667
subst 2094 5 1 10668 2096
subst 6490 1 5 10669 6492
refl 10160
law 10671
subst 10549 5 1 10670 10672
= 1 10562
refl 235
law 10675
subst 10674 235 225 1050 10676
subst 10546 235 10160 10673 10677
subst 10545 225 10160 10678 1050
mp 10533 10543 10679
mp 9370 1050 10680
intro 10681
gen 10682
mp 10532 1050 10683
intro 10684
dne 10685
mp 37 1050 10686
intro 10687
gen 10688
mp 255 1050 10689
intro 10690
dne 10691
intro 10692
mp 268 1050 1050
intro 10694
intro 10695
mp 270 1050 10696
intro 10697
dne 10698
mp 268 10693 10699
intro 10700
mp 270 1050 10237
intro 10702
dne 10703
mp 263 10701 10704
intro 10705
mp 271 10706 1050
intro 10707
mp 256 1050 1050
intro 10709
intro 10710
mp 258 1050 10711
intro 10712
dne 10713
mp 256 10708 10714
intro 10715
mp 250 1050 1050
intro 10717
intro 10718
mp 258 1050 10719
intro 10720
dne 10721
mp 250 10716 10722
intro 10723
mp 259 10724 1050
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
mp 277 10530 10731
intro 10732
s 10544
+ 10734 1
= 10735 10544
imp 10736 89
all 10737
imp 10738 89
spec 181 232 1050
+ 10562 1
= 10741 10544
imp 10742 89
all 10743
imp 10744 89
= 10735 10562
imp 10746 89
all 10747
imp 10748 89
+ 1438 225
s 10750
+ 10751 1
* 443 17
+ 10753 127
= 10752 10754
imp 10755 89
all 10756
imp 10757 89
+ 10754 1
= 10759 5
imp 10760 89
all 10761
imp 10762 89
= 10752 5
imp 10764 89
all 10765
imp 10766 89
imp 10763 10767
imp 10758 10768
* 984 127
+ 10770 442
s 10771
+ 10772 1
= 10773 17
imp 10774 89
all 10775
imp 10776 89
= 10773 5
imp 10778 89
all 10779
imp 10780 89
imp 108 10781
imp 10777 10782
all 10783
s 232
spec 125 10785 1050
spec 10784 235 10786
spec 10769 232 10787
+ 7836 226
+ 10789 1
= 10790 10562
imp 10791 89
all 10792
imp 10793 89
= 10735 10789
imp 10795 89
all 10796
imp 10797 89
+ 1438 443
= 10752 10799
imp 10800 89
all 10801
imp 10802 89
+ 10799 1
= 10804 5
imp 10805 89
all 10806
imp 10807 89
imp 10808 10767
imp 10803 10809
spec 10784 10196 10786
spec 10810 235 10811
+ 7836 223
+ 10813 1
= 10814 10789
imp 10815 89
all 10816
imp 10817 89
= 10735 10813
imp 10819 89
all 10820
imp 10821 89
+ 1438 226
= 10752 10823
imp 10824 89
all 10825
imp 10826 89
+ 10823 1
= 10828 5
imp 10829 89
all 10830
imp 10831 89
imp 10832 10767
imp 10827 10833
+ 231 246
spec 10784 10835 10786
spec 10834 10196 10836
= 10785 10835
= 10734 1
imp 10839 10767
spec 110 10785 1050
spec 10840 10835 10841
= 1 10813
addS 231 112
law 10844
refl 10835
law 10846
subst 10843 10835 10785 10845 10847
mp 10838 10842 10848
mp 10822 10837 10849
+ 7836 1
= 10851 7836
imp 10852 89
all 10853
imp 10854 89
+ 1438 1
= 10856 1438
imp 10857 89
all 10858
imp 10859 89
= 1289 5
imp 10861 89
all 10862
imp 10863 89
+ 1438 5
= 10828 10865
imp 10866 89
all 10867
imp 10868 89
imp 10864 10869
imp 10860 10870
+ 10770 1
= 10872 10770
imp 10873 89
all 10874
imp 10875 89
+ 10770 17
+ 10877 1
+ 10770 5
= 10878 10879
imp 10880 89
all 10881
imp 10882 89
imp 108 10883
imp 10876 10884
all 10885
+ 2246 1
= 10887 112
imp 10888 89
all 10889
imp 10890 89
+ 2246 17
+ 10892 1
= 10893 135
imp 10894 89
all 10895
imp 10896 89
imp 108 10897
imp 10891 10898
all 10899
all 10900
spec 144 231 1050
spec 10901 231 10902
spec 10886 246 10903
spec 10871 223 10904
spec 92 231 1050
mp 10855 10905 10906
mp 230 10907 1050
mp 10818 10850 10908
mp 10798 10812 10909
+ 487 1
= 10911 10562
imp 10912 89
all 10913
imp 10914 89
= 10790 487
imp 10916 89
all 10917
imp 10918 89
= 10804 10753
imp 10920 89
all 10921
imp 10922 89
+ 10753 1
= 10924 5
imp 10925 89
all 10926
imp 10927 89
imp 10928 10808
imp 10923 10929
+ 10770 984
+ 10931 1
= 10932 17
imp 10933 89
all 10934
imp 10935 89
= 10932 5
imp 10937 89
all 10938
imp 10939 89
imp 108 10940
imp 10936 10941
all 10942
spec 125 10196 1050
spec 10943 234 10944
spec 10930 235 10945
* 226 168
+ 10947 1
= 10948 487
imp 10949 89
all 10950
imp 10951 89
= 10790 10947
imp 10953 89
all 10954
imp 10955 89
* 443 246
= 10804 10957
imp 10958 89
all 10959
imp 10960 89
+ 10957 1
= 10962 5
imp 10963 89
all 10964
imp 10965 89
imp 10966 10808
imp 10961 10967
spec 10943 10192 10944
spec 10968 234 10969
= 10196 10192
= 10789 1
imp 10972 10808
spec 110 10196 1050
spec 10973 10192 10974
= 1 10947
mulS 223 5
law 10977
refl 10192
law 10979
subst 10976 10192 10196 10978 10980
mp 10971 10975 10981
mp 10956 10970 10982
= 10962 1142
imp 10984 89
all 10985
imp 10986 89
imp 1808 10987
imp 9831 10988
= 2132 984
imp 10990 89
all 10991
imp 10992 89
* 984 17
+ 10994 1
= 10995 1215
imp 10996 89
all 10997
imp 10998 89
imp 108 10999
imp 10993 11000
all 11001
= 2145 112
imp 11003 89
all 11004
imp 11005 89
* 1169 17
+ 11007 1
= 11008 148
imp 11009 89
all 11010
imp 11011 89
imp 108 11012
imp 11006 11013
all 11014
all 11015
spec 157 223 1050
spec 11016 223 11017
spec 11002 6 11018
spec 10989 1 11019
mp 9827 11020 9864
mp 186 11021 1050
mp 10952 10983 11022
mp 10919 10946 11023
= 235 235
spec 10913 17 1050
mp 11025 11026 10676
intro 11027
mp 10915 11024 11028
mp 10794 10910 11029
mp 10749 10788 11030
= 235 232
= 10562 1
imp 11033 10763
spec 110 235 1050
spec 11034 232 11035
= 1 10544
refl 232
law 11038
subst 11037 232 225 1050 11039
subst 11033 225 232 11040 1050
mp 11032 11036 11041
mp 10745 11031 11042
mp 10739 10740 11043
intro 11044
imp 204 89
spec 221 1 1050
spec 220 5 11047
mp 11046 11048 1050
mp 186 11045 11049
intro 11050
dne 11051
intro 11052
intro 11053
intro 11054
gen 11055
gen 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 245 10733 11061
intro 11062
imp 6490 89
spec 209 5 6472
imp 604 596
spec 206 5 1050
spec 11066 1 11067
mp 200 11068 1050
mp 204 11065 11069
spec 9015 1 9016
subst 6490 1 5 1050 6492
mp 104 11071 11072
mp 108 1050 11073
intro 11074
mp 11064 11070 11075
intro 11076
gen 11077
gen 11078
mp 222 11063 11079
intro 11080
spec 3251 1 3252
spec 6235 5 11082
spec 2059 1 2060
mp 108 11084 1050
mp 187 11085 1050
mp 186 11083 11086
mp 204 11087 1050
mp 3233 3234 11088
intro 11089
dne 11090
intro 11091
intro 11092
gen 11093
gen 11094
mp 215 11081 11095
intro 11096
mp 192 8745 1050
= 224 112
imp 11099 89
all 11100
imp 11101 89
spec 11100 1 1050
+ 223 5
= 11104 1
= 1 133
refl 135
law 11107
subst 11106 135 17 1050 11108
subst 4415 17 135 11109 4422
= 11104 128
+ 51 1076
+ 112 193
+ 127 6
= 1 11114
= 11114 1
+ 112 413
+ 127 1066
= 11118 1
+ 51 113
+ 51 2789
= 11121 413
spec 5000 1 5001
refl 11120
law 11124
subst 11122 113 1076 11123 11125
+ 127 413
+ 51 128
= 11127 11128
spec 5012 51 5013
spec 11129 1 11130
subst 11119 11120 11112 11126 11131
= 11114 128
refl 11113
law 11134
subst 11133 193 413 7253 11135
subst 11116 11117 11112 11132 11136
subst 11115 11113 11112 11137 11135
+ 1039 1
+ 4748 5
= 11140 1
+ 4748 1
= 11142 11128
spec 6644 112 6645
spec 11143 1 11144
subst 11141 11120 11112 11126 11145
= 11104 13
refl 385
law 11148
subst 11147 246 1039 5626 11149
subst 11105 11139 11112 11146 11150
subst 11105 11112 11113 11138 11151
subst 11111 193 5 7984 11152
subst 11105 135 17 11110 11153
mp 6230 11103 11154
intro 11155
mp 11102 1050 11156
intro 11157
gen 11158
mp 196 11098 11159
intro 11160
dne 11161
mp 6233 1050 11162
intro 11163
= 112 113
= 1 1091
refl 1089
law 11167
subst 11166 1089 17 1095 11168
subst 11165 0 1 8752 11169
subst 10275 25 5 1050 11170
mp 37 1050 11171
intro 11172
dne 11173
mp 6233 1050 11174
intro 11175
mp 192 11164 11176
intro 11177
dne 11178
mp 6233 1050 11179
intro 11180
gen 11181
mp 107 1050 11182
intro 11183
dne 11184
intro 11185
intro 11186
gen 11187
gen 11188
mp 211 11097 11189
intro 11190
imp 186 89
= 8 168
imp 11193 89
all 11194
imp 11195 89
imp 11192 11196
all 11197
imp 206 11198
all 11199
imp 97 89
imp 11201 8780
all 11202
ind 206
mp 97 1050 6241
intro 11205
dne 11206
intro 11207
gen 11208
mp 11203 11204 11209
= 25 246
imp 11211 89
all 11212
imp 11213 89
spec 175 1 1050
spec 174 17 11215
imp 8842 641
spec 11217 1 1050
= 224 6
imp 11219 89
all 11220
imp 11221 89
imp 817 11222
spec 175 17 1050
spec 11223 1 11224
mp 121 11225 1050
subst 3248 193 5 7984 11226
mp 6233 1050 11227
intro 11228
mp 604 11218 11229
mp 596 11216 11230
subst 8838 193 5 7984 11231
mp 11214 1050 11232
intro 11233
gen 11234
mp 196 11098 11235
intro 11236
dne 11237
mp 11196 1050 11238
intro 11239
spec 97 6 1050
subst 8763 0 1 8752 11241
mp 11196 1050 11242
intro 11243
mp 192 11240 11244
intro 11245
dne 11246
intro 11247
gen 11248
intro 11249
gen 11250
mp 11200 11210 11251
mp 207 11191 11252
intro 11253
= 193 0
imp 11255 89
= 6 193
imp 11257 89
all 11258
imp 11259 89
imp 11256 11260
imp 198 11261
all 11262
= 0 0
imp 11264 89
= 0 193
imp 11266 89
all 11267
imp 11268 89
imp 11265 11269
ind 198
refl 0
law 11272
mp 11264 1050 11273
intro 11274
dne 11275
intro 11276
mp 11270 11271 11277
= 193 193
spec 11258 1 1050
refl 193
law 11281
mp 11279 11280 11282
intro 11283
intro 11284
intro 11285
gen 11286
mp 11263 11278 11287
mp 199 11254 11288
intro 11289
mp 186 11083 1050
spec 110 1 1050
spec 109 5 11292
subst 2094 5 1 1050 2096
mp 6490 11293 11294
mp 204 11291 11295
mp 3233 3234 11296
intro 11297
intro 11298
gen 11299
gen 11300
mp 190 11290 11301
intro 11302
nz 1
law 11304
+ 5 193
= 11306 7209
+ 1 6
= 11308 7239
= 6 0
imp 11309 11310
+ 1 168
= 11312 13
= 168 5
imp 11313 11314
all 11315
spec 46 193 1050
spec 11316 0 11317
spec 11311 5 11318
+ 17 6
= 11320 1
= 1 1089
refl 7209
law 11323
subst 11322 7209 5 7213 11324
subst 7189 5 7209 11325 1050
+ 17 1066
= 11327 1
+ 17 413
= 11329 7198
spec 4853 51 4854
spec 11330 1 11331
subst 11328 6091 7186 7196 11332
= 11320 25
refl 11306
law 11335
subst 11334 193 413 7253 11336
subst 11321 6090 7186 11333 11337
subst 11321 7186 7 7228 11338
subst 11321 7 7209 11326 11339
mp 11307 11319 11340
mp 11255 11305 11341
mp 89 1050 11342
intro 11343
gen 11344
mp 179 1050 11345
intro 11346
dne 11347
intro 11348
gen 11349
mp 182 11303 11350
intro 11351
spec 9126 1 1050
+ 246 5
= 11354 193
= 1 135
refl 25
law 11357
subst 11356 25 5 1050 11358
subst 2094 5 25 11359 2096
= 11354 1
+ 51 42
s 25
s 135
= 1 11364
= 11364 1
+ 42 51
+ 5 112
+ 11368 51
= 11369 1
+ 1 1037
spec 6092 17 6094
+ 1 1027
+ 5 1033
= 11374 8
refl 11373
law 11376
subst 11375 1027 1037 1079 11377
+ 11368 1
= 11379 4851
spec 22 17 4547
spec 11380 51 11381
subst 11370 11373 11371 11378 11382
subst 11370 11371 11362 11372 11383
s 42
= 1 11369
+ 42 0
s 11387
+ 11368 0
s 11389
= 11390 193
add0 42
law 11392
refl 11388
law 11394
subst 11391 11387 42 11393 11395
addS 42 0
law 11397
subst 11370 11388 11385 11396 11398
refl 11367
law 11400
subst 11386 11367 11385 11399 11401
= 11364 193
spec 1077 1 1078
refl 11363
law 11405
subst 11403 25 42 11404 11406
subst 11366 11385 11367 11402 11407
subst 11366 11367 11362 11384 11408
subst 11365 11363 11362 11409 11406
+ 1039 5
= 11411 1
+ 51 135
= 11413 413
refl 7198
law 11415
subst 11414 25 42 11404 11416
= 11139 11120
spec 6644 17 6645
spec 11418 1 11419
subst 11412 7198 11362 11417 11420
= 11354 13
refl 169
law 11423
subst 11422 168 1037 1105 11424
subst 11361 7197 11362 11421 11425
subst 11361 11362 11363 11410 11426
subst 11355 25 5 11360 11427
mp 170 11353 11428
intro 11429
mp 9128 1050 11430
intro 11431
gen 11432
mp 107 1050 11433
intro 11434
dne 11435
intro 11436
gen 11437
gen 11438
mp 176 11352 11439
intro 11440
spec 130 1 1050
+ 113 5
= 11443 18
= 5327 113
= 2789 112
imp 11445 11446
= 2650 8
= 2649 5
imp 11448 11449
all 11450
spec 40 113 1050
spec 11451 17 11452
spec 11447 5 11453
+ 2789 17
= 11455 1
+ 1 11368
+ 133 5
= 1 11458
= 11458 1
+ 17 127
+ 11461 5
= 11462 1
+ 5 1076
spec 32 112 4869
+ 17 2789
= 11466 25
refl 4851
law 11468
subst 11467 113 1076 11123 11469
+ 11461 1
+ 17 128
= 11471 11472
spec 4504 112 4505
spec 11473 1 11474
subst 11463 4851 11464 11470 11475
subst 11463 11464 11457 11465 11476
= 11458 13
spec 5000 5 5001
refl 159
law 11480
subst 11478 135 11368 11479 11481
subst 11460 11379 11457 11477 11482
subst 11459 159 11457 11483 11481
+ 1076 5
+ 5 127
+ 11486 17
= 11487 1
+ 1 135
+ 5 133
= 11490 8
refl 11489
law 11492
subst 11491 135 11368 11479 11493
+ 11486 1
= 11495 5021
spec 22 112 4547
spec 11496 5 11497
subst 11488 11489 11457 11494 11498
= 11455 42
refl 11443
law 11501
subst 11500 113 1076 11123 11502
subst 11456 11485 11457 11499 11503
subst 11456 11457 159 11484 11504
subst 11456 159 18 1050 11505
mp 11444 11454 11506
mp 114 11442 11507
intro 11508
mp 132 1050 11509
intro 11510
gen 11511
mp 162 1050 11512
intro 11513
dne 11514
intro 11515
gen 11516
gen 11517
gen 11518
mp 167 11441 11519
intro 11520
* 225 112
+ 11522 1
= 11523 146
imp 11524 89
all 11525
imp 11526 89
* 442 127
+ 11528 1
= 11529 11522
imp 11530 89
all 11531
imp 11532 89
+ 5235 5107
+ 11522 11534
= 11535 146
spec 11531 11534 1050
+ 5260 64
+ 11528 11538
= 11539 1048
= 1 4384
refl 733
law 11542
subst 11541 733 127 1050 11543
subst 3900 127 733 11544 3902
* 4384 5
+ 5260 11546
+ 11528 11547
* 4384 1
= 11548 11549
= 1 2789
refl 113
law 11552
subst 11551 113 17 1050 11553
subst 4415 17 113 11554 4422
= 11548 1
+ 5235 5375
+ 4428 11557
+ 64 11558
* 733 113
* 4384 2789
= 1 11561
= 11561 1
+ 5 225
* 11564 1076
+ 17 442
* 11566 11486
= 11567 1
+ 64 5235
+ 4428 5375
+ 11569 11570
+ 5259 5260
* 127 442
+ 4447 11573
+ 11572 11574
= 11575 1
+ 5235 11570
+ 64 11577
+ 5260 11574
+ 5259 11579
= 11580 5278
+ 5260 4474
+ 4447 6629
= 11582 11583
spec 7658 4428 7659
spec 11584 5375 11585
refl 11578
law 11587
subst 11581 11577 11558 11586 11588
+ 11572 1
+ 5259 6629
= 11590 11591
spec 5395 5235 5396
spec 11592 11570 11593
subst 11576 11578 11559 11589 11594
* 5 1076
* 225 1076
+ 11596 11597
* 17 11486
* 442 11486
+ 11599 11600
= 11601 1
+ 11569 11597
+ 11572 11600
= 11604 11590
= 11600 1
+ 4764 11522
+ 5080 11528
= 11608 1
+ 4428 11522
+ 4447 11528
= 11611 4474
spec 5087 112 5088
refl 11610
law 11614
subst 11612 11522 5375 11613 11615
+ 1 11528
= 11608 11617
refl 11607
law 11619
subst 11618 4764 4428 5089 11620
subst 11609 11610 11570 11616 11621
* 442 8
+ 5080 5086
= 11623 11624
* 479 8
* 479 5
+ 11627 7799
= 11626 11628
all 11629
spec 74 225 1050
spec 11630 1 11631
spec 11625 112 11632
subst 11606 11607 11570 11622 11633
refl 11603
law 11635
subst 11605 11597 11570 11634 11636
+ 1 11600
= 11601 11638
= 11599 1
+ 59 5235
+ 69 5260
= 11642 7497
refl 11641
law 11644
subst 11643 59 64 6689 11645
spec 4616 1 4617
spec 72 112 11647
subst 11640 11641 11569 11646 11648
refl 11598
law 11650
subst 11639 11596 11569 11649 11651
subst 11602 11603 11571 11637 11652
* 11566 1
+ 70 5086
= 11654 11655
* 135 1
+ 570 59
= 11657 11658
all 11659
spec 80 5 1050
spec 11660 225 11661
spec 11656 1076 11662
subst 11568 11598 11571 11653 11663
subst 11568 11571 11559 11595 11664
* 11564 113
* 11566 2789
= 11667 11654
refl 11666
law 11669
subst 11668 113 1076 11123 11670
* 1 2789
= 11561 11672
spec 4710 5 4711
refl 11560
law 11675
subst 11673 733 11564 11674 11676
subst 11563 11666 11565 11671 11677
subst 11563 11565 11559 11665 11678
subst 11562 11560 11559 11679 11676
+ 4428 5235
+ 64 11681
+ 5375 11682
+ 4447 5260
+ 5259 11684
+ 11573 11685
= 11686 1
+ 5375 11681
+ 64 11688
+ 11573 11684
+ 5259 11690
= 11691 5278
= 11690 1
+ 5375 5235
+ 4428 11694
+ 11573 5260
+ 4447 11696
= 11697 4474
+ 11573 1
+ 1 11573
= 11699 11700
spec 15 5375 1050
spec 11701 5235 11702
refl 11695
law 11704
subst 11698 11694 11557 11703 11705
+ 11573 4474
+ 4447 11699
= 11707 11708
* 225 479
+ 11710 8
+ 11710 1
+ 5 11712
= 11711 11713
all 11714
spec 34 5375 1050
spec 11715 4428 11716
spec 11709 5235 11717
subst 11693 11695 11558 11706 11718
refl 11689
law 11720
subst 11692 11688 11558 11719 11721
+ 11573 5278
+ 5259 11699
= 11723 11724
spec 11715 64 11716
spec 11725 11681 11726
subst 11687 11689 11559 11722 11727
* 733 1
+ 5235 11729
+ 5375 11730
+ 11573 11547
= 11732 11699
= 11547 1
+ 64 4428
+ 5235 11735
+ 5259 4447
+ 5260 11737
= 11738 1
+ 5235 4428
+ 64 11740
+ 5260 4447
+ 5259 11742
= 11743 5278
spec 7498 4428 7499
refl 11741
law 11746
subst 11744 11740 11681 11745 11747
+ 5260 5278
= 11749 11591
spec 7658 64 7659
spec 11750 4428 11751
subst 11739 11741 11682 11748 11752
= 11547 6629
= 11546 1
* 11564 1
* 11566 5
= 11757 1
+ 59 4764
+ 69 5080
= 11760 1
+ 64 4764
+ 5259 5080
= 11763 5278
refl 11762
law 11765
subst 11764 4764 4428 5089 11766
= 11760 5093
refl 11759
law 11769
subst 11768 59 64 6689 11770
subst 11761 11762 11735 11767 11771
spec 11656 1 11662
subst 11758 11759 11735 11772 11773
= 11546 64
refl 11729
law 11776
subst 11775 733 11564 11674 11777
subst 11755 11756 11735 11774 11778
refl 11730
law 11780
subst 11754 11729 11735 11779 11781
subst 11734 11736 11682 11753 11782
refl 11731
law 11784
subst 11733 11730 11682 11783 11785
+ 1 11547
= 11548 11787
+ 11522 11730
refl 11789
law 11790
subst 11788 11522 5375 11613 11791
subst 11556 11731 11683 11786 11792
subst 11556 11683 11559 11728 11793
subst 11556 11559 11560 11680 11794
subst 11550 113 17 11555 11795
subst 11540 733 127 11545 11796
mp 11536 11537 11797
intro 11798
mp 11533 1050 11799
intro 11800
gen 11801
mp 116 1050 11802
intro 11803
dne 11804
mp 11527 1050 11805
intro 11806
gen 11807
mp 131 1050 11808
intro 11809
dne 11810
intro 11811
intro 11812
gen 11813
gen 11814
gen 11815
gen 11816
mp 158 11521 11817
intro 11818
+ 225 112
+ 11820 1
= 11821 133
imp 11822 89
all 11823
imp 11824 89
+ 442 127
+ 11826 1
= 11827 11820
imp 11828 89
all 11829
imp 11830 89
+ 11820 8
= 11832 133
spec 11829 8 1050
+ 11826 18
= 11835 1076
+ 4384 1
= 11835 11837
= 11835 1
+ 112 225
+ 5 11840
+ 1 11841
+ 733 113
+ 4384 2789
= 1 11844
= 11844 1
+ 11564 1076
+ 11566 11486
= 11848 1
+ 1 11840
+ 5 11850
spec 32 11840 4869
+ 225 1076
+ 5 11853
+ 442 11486
+ 17 11855
= 11856 25
= 11855 1
+ 1 11820
+ 5 11826
= 11860 8
spec 4710 112 4711
refl 11859
law 11863
subst 11861 11820 11840 11862 11864
+ 442 8
+ 5 2711
= 11866 11867
+ 479 8
+ 5 2726
= 11869 11870
all 11871
spec 34 225 1050
spec 11872 1 11873
spec 11868 112 11874
subst 11858 11859 11850 11865 11875
refl 11854
law 11877
subst 11857 11853 11850 11876 11878
+ 11566 1
+ 17 2711
= 11880 11881
spec 4504 225 4505
spec 11882 1076 11883
subst 11849 11854 11851 11879 11884
subst 11849 11851 11842 11852 11885
+ 11564 113
+ 11566 2789
= 11888 11880
refl 11887
law 11890
subst 11889 113 1076 11123 11891
+ 1 2789
= 11844 11893
refl 11843
law 11895
subst 11894 733 11564 11674 11896
subst 11846 11887 11847 11892 11897
subst 11846 11847 11842 11886 11898
subst 11845 11843 11842 11899 11896
+ 11840 13
+ 127 442
+ 11902 4557
= 11903 1
+ 1 11564
+ 112 11905
+ 5 11566
+ 127 11907
= 11908 1
+ 112 11564
+ 1 11910
+ 127 11566
+ 5 11912
= 11913 8
+ 127 25
= 11915 11472
spec 5012 5 5013
spec 11916 225 11917
refl 11911
law 11919
subst 11914 11910 11841 11918 11920
spec 5022 11564 5023
subst 11909 11911 11842 11921 11922
+ 225 13
+ 112 11924
+ 442 4557
+ 127 11926
= 11927 128
= 11926 1
+ 1 733
+ 5 4384
= 11931 8
refl 11930
law 11933
subst 11932 733 11564 11674 11934
spec 11868 5 11874
subst 11929 11930 11905 11935 11936
refl 11925
law 11938
subst 11928 11924 11905 11937 11939
+ 11902 1
+ 127 2711
= 11941 11942
+ 733 1
= 11944 5009
all 11945
spec 23 112 1050
spec 11946 225 11947
spec 11943 13 11948
subst 11904 11925 11906 11940 11949
subst 11904 11906 11842 11923 11950
+ 11840 8
+ 11902 18
= 11953 11941
refl 11952
law 11955
subst 11954 8 13 4811 11956
+ 1 18
= 11835 11958
refl 11832
law 11960
subst 11959 11820 11840 11862 11961
subst 11839 11952 11901 11957 11962
subst 11839 11901 11842 11951 11963
subst 11839 11842 11843 11900 11964
subst 11838 113 17 11555 11965
subst 11836 733 127 11545 11966
mp 11833 11834 11967
intro 11968
mp 11831 1050 11969
intro 11970
gen 11971
mp 116 1050 11972
intro 11973
dne 11974
mp 11825 1050 11975
intro 11976
gen 11977
mp 131 1050 11978
intro 11979
dne 11980
intro 11981
intro 11982
gen 11983
gen 11984
gen 11985
gen 11986
mp 145 11819 11987
intro 11988
= 5020 17
spec 9038 8 1050
+ 225 18
= 11992 1
= 11992 13
= 1 2649
subst 11995 2789 112 1050 2796
refl 112
law 11997
subst 6428 112 2789 11996 11998
+ 1 11486
+ 2649 5
= 1 12001
= 12001 1
+ 2984 5
= 12004 1
+ 5 4551
spec 32 127 4869
+ 17 733
= 12008 25
spec 4776 1 4777
refl 5021
law 12011
subst 12009 128 4551 12010 12012
+ 2984 1
+ 17 2699
= 12014 12015
spec 4504 127 4505
spec 12016 1 12017
subst 12005 5021 12006 12013 12018
subst 12005 12006 12000 12007 12019
= 12001 13
spec 4776 5 4777
refl 5327
law 12023
subst 12021 2789 11486 12022 12024
subst 12003 11495 12000 12020 12025
subst 12002 5327 12000 12026 12024
+ 127 13
+ 225 4557
= 12029 1
+ 5 2649
= 12031 8
refl 11893
law 12033
subst 12032 2789 11486 12022 12034
all 11868
spec 34 127 1050
spec 12036 1 12037
spec 5011 5 12038
subst 12030 11893 12000 12035 12039
= 11992 2699
refl 5020
law 12042
subst 12041 8 13 4811 12043
subst 11993 12028 12000 12040 12044
subst 11993 12000 5327 12027 12045
subst 11994 2789 112 11999 12046
subst 11993 113 17 11555 12047
mp 11990 11991 12048
intro 12049
mp 9040 1050 12050
intro 12051
gen 12052
mp 116 1050 12053
intro 12054
dne 12055
mp 4048 1050 12056
intro 12057
gen 12058
mp 116 1050 12059
intro 12060
dne 12061
intro 12062
intro 12063
gen 12064
gen 12065
gen 12066
mp 126 11989 12067
intro 12068
= 7209 1
spec 106 0 1050
= 1089 1
subst 12072 5 1 1050 7213
mp 12070 12071 12073
intro 12074
intro 12075
gen 12076
gen 12077
mp 111 12069 12078
intro 12079
= 7234 193
spec 100 51 1050
= 1 6
subst 12083 193 413 7253 11282
subst 7238 413 193 12084 7236
mp 12081 12082 12085
intro 12086
gen 12087
mp 103 12080 12088
intro 12089
spec 95 1 1050
spec 3 1 1050
mp 3 12091 12092
intro 12093
gen 12094
mp 98 12090 12095
intro 12096
= 7239 1
spec 90 0 1050
mp 12098 12099 7243
intro 12100
gen 12101
mp 93 12097 12102
intro 12103
* 69 193
* 5 193
* 17 12106
= 12105 12107
imp 84 12108
all 12109
* 59 0
* 1 0
* 5 12112
= 12111 12113
ind 84
* 69 0
= 12116 1
* 5 0
* 17 0
= 12119 70
= 1 12118
mul0 1
law 12122
refl 12112
law 12124
subst 12121 12112 0 12123 12125
refl 12118
law 12127
subst 12120 0 12112 12126 12128
= 1 12119
mul0 5
law 12131
subst 12130 12118 0 12132 12128
subst 8746 12118 12113 12129 12133
mul0 59
law 12135
subst 12117 0 12113 12134 12136
mp 12114 12115 12137
* 626 6
= 12139 1
+ 82 69
* 626 5
+ 12142 626
= 12143 1
+ 83 69
+ 7907 626
= 12146 1
+ 59 5
* 17 12148
+ 69 17
* 112 12150
= 12151 570
* 17 6
= 1 12153
mulS 5 1
law 12155
refl 12106
law 12157
subst 12154 12106 12148 12156 12158
refl 12149
law 12160
subst 12152 12148 12106 12159 12161
= 1 12151
+ 69 1
* 112 12164
+ 7907 570
= 12165 12166
spec 5462 59 5463
spec 12167 5 12168
subst 12163 12149 12145 12169 12161
subst 12147 12149 12107 12162 12170
= 12143 6991
refl 12141
law 12173
subst 12172 82 83 1050 12174
subst 12144 12145 12107 12171 12175
mulS 69 1
law 12177
subst 12140 12141 12107 12176 12178
intro 12179
gen 12180
mp 12110 12138 12181
gen 12182
gen 12183
mp 87 12104 12184
intro 12185
+ 112 17
* 12187 5
= 12188 1
* 1 18
* 5 12187
= 12191 1
+ 1031 64
+ 5235 5259
= 12194 1
+ 70 64
+ 148 5259
+ 148 1
= 12197 12198
spec 66 1 1050
spec 65 5 12200
refl 12196
law 12202
subst 12199 64 59 12201 12203
+ 1 5259
= 12194 12205
spec 65 17 12200
refl 12193
law 12208
subst 12206 1031 70 12207 12209
subst 12195 12196 77 12204 12210
* 5 113
+ 5235 59
= 12212 12213
spec 73 17 4653
spec 12214 5 12215
subst 12192 12193 77 12211 12216
* 12187 1
* 1 12187
= 12218 12219
spec 66 18 1050
spec 12220 1 12221
subst 12189 12190 77 12217 12222
gen 12223
gen 12224
gen 12225
mp 81 12186 12226
intro 12227
* 17 11306
* 17 193
+ 69 12230
= 12229 12231
imp 72 12232
all 12233
* 5 7239
+ 59 12118
= 12235 12236
ind 72
* 17 7209
= 12239 1
= 69 1
+ 59 0
+ 69 0
= 12243 12164
refl 12242
law 12245
subst 12244 0 12118 12133 12246
= 1 12243
add0 59
law 12249
subst 12248 12242 59 12250 12246
subst 12241 12242 12236 12247 12251
= 12239 70
refl 12235
law 12254
subst 12253 7239 1 7243 12255
subst 12240 59 12236 12252 12256
mp 12237 12238 12257
* 112 11320
= 12259 1
* 17 9
s 18
* 112 12262
= 12263 1
+ 68 17
* 112 18
+ 12266 112
= 12267 1
+ 71 17
+ 626 148
+ 12270 112
= 12271 1
+ 70 17
+ 69 12273
+ 148 112
+ 626 12275
+ 626 1
= 12276 12277
* 112 6
= 1 12279
mulS 17 1
law 12281
refl 12230
law 12283
subst 12280 12230 12273 12282 12284
refl 12274
law 12286
subst 12278 12273 12230 12285 12287
+ 12270 1
+ 626 12198
= 12289 12290
+ 5230 5
+ 12292 1
+ 5230 8
= 12293 12294
all 12295
spec 23 69 1050
spec 12296 70 12297
spec 12291 17 12298
subst 12272 12274 12231 12288 12299
= 12267 1076
refl 12265
law 12302
subst 12301 68 71 1050 12303
subst 12268 12269 12231 12300 12304
mulS 17 8
law 12306
subst 12264 12265 12231 12305 12307
= 12259 570
addS 5 1
law 12310
refl 12229
law 12312
subst 12309 11306 9 12311 12313
subst 12260 12261 12231 12308 12314
intro 12315
gen 12316
mp 12234 12258 12317
gen 12318
gen 12319
mp 75 12228 12320
intro 12321
= 12106 9939
imp 65 12323
all 12324
= 12112 48
ind 65
= 12118 1
* 0 5
= 1 12329
spec 49 1 1050
refl 48
law 12332
subst 12330 48 0 12331 12333
subst 12328 0 48 12334 12123
mp 12326 12327 12335
= 12153 1
= 12150 1
+ 64 5
= 1 2075
spec 62 1 1050
spec 61 5 12341
refl 9939
law 12343
subst 12340 9939 12339 12342 12344
= 12150 42
refl 12148
law 12347
subst 12346 59 64 1050 12348
subst 12338 12339 9939 12345 12349
subst 12337 12148 9939 12350 12156
intro 12351
gen 12352
mp 12325 12336 12353
gen 12354
mp 67 12322 12355
intro 12356
* 6 193
+ 12106 193
= 12358 12359
imp 61 12360
all 12361
+ 12112 0
= 10080 12363
ind 61
= 10084 1
+ 12118 0
= 1 12367
add0 12112
law 12369
refl 12363
law 12371
subst 12368 12363 12112 12370 12372
subst 8746 12112 12363 12373 12126
subst 12366 0 12363 12374 10088
mp 12364 12365 12375
* 168 6
= 12377 1
+ 362 168
= 12379 1
+ 60 6
+ 69 5
+ 12382 168
= 12383 1
+ 60 5
s 12385
+ 12382 17
s 12387
= 12388 1
+ 12148 1
s 12390
+ 12150 5
s 12392
= 12393 1
+ 12148 193
+ 12150 6
= 12396 11308
refl 12395
law 12398
subst 12397 12148 12106 12159 12399
= 1 12396
addS 12148 1
law 12402
subst 12401 12395 12391 12403 12399
subst 12394 12395 12359 12400 12404
= 12388 193
+ 12382 1
+ 12164 5
= 12407 12408
+ 716 1
+ 12277 5
= 12410 12411
all 12412
spec 29 59 1050
spec 12413 1 12414
spec 12409 5 12415
refl 12386
law 12417
subst 12406 12385 12390 12416 12418
subst 12389 12391 12359 12405 12419
addS 60 5
law 12421
subst 12384 12386 12359 12420 12422
= 12379 11312
subst 12424 58 60 1050 10208
subst 12380 12381 12359 12423 12425
mulS 6 1
law 12427
subst 12378 10206 12359 12426 12428
intro 12429
gen 12430
mp 12362 12376 12431
gen 12432
mp 63 12357 12433
intro 12434
* 51 193
= 12436 193
imp 56 12437
all 12438
* 51 0
= 12440 0
ind 56
mul0 51
law 12443
mp 12441 12442 12444
* 51 6
= 12446 1
+ 55 51
+ 343 51
= 12449 1
+ 55 0
s 12451
+ 343 0
s 12453
= 12454 1
s 55
= 344 193
refl 12456
law 12458
subst 12457 55 1 1050 12459
= 12454 193
add0 55
law 12462
refl 12452
law 12464
subst 12461 12451 55 12463 12465
subst 12455 12456 193 12460 12466
addS 55 0
law 12468
subst 12450 12452 193 12467 12469
mulS 51 1
law 12471
subst 12447 12448 193 12470 12472
intro 12473
gen 12474
mp 12439 12445 12475
mp 57 12435 12476
intro 12477
= 4599 1
+ 12112 1
+ 12118 5
= 12481 1
= 12481 13
refl 12480
law 12484
subst 12483 12112 0 12123 12485
subst 12482 2 1 12092 12486
mulS 1 0
law 12488
subst 12479 12480 1 12487 12489
gen 12490
mp 54 12478 12491
intro 12492
* 0 193
= 12494 0
imp 49 12495
all 12496
* 0 0
= 12498 0
ind 49
mul0 0
law 12501
mp 12499 12500 12502
* 0 6
= 12504 1
+ 48 0
+ 12329 0
= 12507 1
add0 48
law 12509
subst 12508 48 0 1050 12510
mulS 0 1
law 12512
subst 12505 12506 0 12511 12513
intro 12514
gen 12515
mp 12497 12503 12516
mp 50 12493 12517
intro 12518
= 113 25
imp 12520 9370
= 128 8
= 127 5
imp 12522 12523
all 12524
spec 40 17 1050
spec 12525 5 12526
spec 12521 1 12527
= 135 1
= 11368 1
spec 14 5 7235
subst 12530 13 8 12531 1050
subst 12529 42 8 12532 11404
mp 36 12528 12533
intro 12534
gen 12535
gen 12536
gen 12537
mp 47 12519 12538
intro 12539
+ 17 193
= 12541 11306
imp 12542 37
imp 38 12543
all 12544
= 7209 7239
imp 12546 104
ind 38
subst 12072 7239 1 7243 1050
subst 1026 7209 1 12549 11325
intro 12550
mp 12547 12548 12551
= 11363 9
inj 25 8
law 12554
+ 112 6
= 12556 1
subst 12557 11306 9 12311 1050
= 1 12556
addS 17 1
law 12560
refl 12541
law 12562
subst 12559 12541 11363 12561 12563
subst 11366 12541 9 12558 12564
mp 12553 12555 12565
mp 36 1050 12566
intro 12567
intro 12568
gen 12569
mp 12545 12552 12570
gen 12571
gen 12572
mp 41 12540 12573
intro 12574
+ 112 18
= 12576 1
+ 12187 5
= 12578 1
+ 4557 1
+ 17 112
+ 12581 1
= 12582 5305
spec 4504 17 4505
spec 12583 1 12584
= 12578 13
spec 1077 5 1078
refl 19
law 12588
subst 12586 18 4557 12587 12589
subst 12579 12580 31 12585 12590
= 1 12578
+ 12187 1
= 12593 5304
spec 5329 5 5330
spec 12594 1 12595
subst 12592 19 20 12596 12589
subst 12577 19 31 12591 12597
gen 12598
gen 12599
gen 12600
mp 35 12575 12601
intro 12602
+ 17 13
+ 135 17
= 1 12605
spec 5329 1 5330
spec 4503 5 12607
refl 26
law 12609
subst 12606 26 12604 12608 12610
= 12576 113
refl 20
law 12613
subst 12612 8 13 4811 12614
subst 12577 12604 26 12611 12615
subst 12579 20 26 12616 12596
gen 12617
gen 12618
gen 12619
mp 30 12603 12620
intro 12621
+ 18 193
+ 17 11306
= 12623 12624
imp 21 12625
all 12626
+ 8 0
+ 5 7239
= 12628 12629
ind 21
+ 18 0
= 12632 1
= 18 25
= 1 7209
refl 7239
law 12636
subst 12635 7239 1 7243 12637
refl 8
law 12639
subst 12634 1 7239 12638 12640
add0 8
law 12642
subst 12633 8 12629 12641 12643
mp 12630 12631 12644
+ 12187 6
= 12646 1
s 19
s 12578
= 12649 1
s 20
s 12576
= 12652 1
+ 17 9
+ 112 12262
= 12655 113
= 1 11320
subst 12657 11306 9 12311 11336
refl 12654
law 12659
subst 12656 9 11306 12658 12660
= 1 12655
addS 17 8
law 12663
subst 12662 12654 12651 12664 12660
subst 12653 12654 12624 12661 12665
= 12649 193
refl 12648
law 12668
subst 12667 19 20 1050 12669
subst 12650 12651 12624 12666 12670
addS 18 1
law 12672
subst 12647 12648 12624 12671 12673
intro 12674
gen 12675
mp 12627 12645 12676
gen 12677
gen 12678
mp 24 12622 12679
intro 12680
= 11306 7181
imp 14 12682
all 12683
= 7239 2
ind 14
+ 0 5
= 1 12687
refl 2
law 12689
subst 12688 2 1 12092 12690
subst 12070 1 2 12691 7243
mp 12685 12686 12692
= 12262 1
s 13
= 1 7184
spec 11 1 1050
spec 10 5 12697
subst 12696 7181 12695 12698 7255
= 12262 193
refl 9
law 12701
subst 12700 8 13 1050 12702
subst 12694 12695 7181 12699 12703
subst 11321 9 7181 12704 12311
intro 12705
gen 12706
mp 12684 12693 12707
gen 12708
mp 16 12681 12709
intro 12710
+ 6 193
s 11306
= 12712 12713
imp 10 12714
all 12715
+ 193 0
= 12717 7240
ind 10
+ 6 0
= 12720 1
subst 11257 1 7239 12638 11282
add0 193
law 12723
subst 12721 193 7240 12722 12724
mp 12718 12719 12725
+ 168 6
= 12727 1
s 7
s 7187
= 12730 1
s 9
s 12262
= 12733 193
refl 12732
law 12735
subst 12734 9 11306 12658 12736
= 12730 193
refl 12729
law 12739
subst 12738 7 9 1050 12740
subst 12731 12732 12713 12737 12741
addS 6 1
law 12743
subst 12728 12729 12713 12742 12744
intro 12745
gen 12746
mp 12716 12726 12747
gen 12748
mp 12 12711 12749
intro 12750
+ 0 193
= 12752 193
imp 3 12753
all 12754
+ 0 0
= 12756 0
ind 3
add0 0
law 12759
mp 12757 12758 12760
+ 0 6
= 12762 1
s 2
s 12687
= 12765 193
refl 12764
law 12767
subst 12766 2 1 1050 12768
addS 0 1
law 12770
subst 12763 12764 193 12769 12771
intro 12772
gen 12773
mp 12755 12761 12774
mp 4 12751 12775"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = ((n0 + (Nat.succ 0)) * n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 + (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = ((n0 + (Nat.succ 0)) * n2))))))) :=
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
