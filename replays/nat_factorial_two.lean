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
= 24 2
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
s 2
* 73 5
s 74
= 72 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 31
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 70 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
= 3 2
imp 100 101
all 102"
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
= 169 341
imp 1030 89
all 1031
imp 1032 89
imp 1033 381
all 1034
all 1035
s 341
+ 1037 1
* 1037 5
s 1039
= 1038 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 341
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1036 1054
imp 1055 89
imp 1056 89
imp 357 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 385 1040
imp 1066 89
all 1067
imp 1068 89
+ 1045 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 1036 1078
imp 1079 89
imp 1080 89
imp 357 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
= 224 1040
imp 1090 89
all 1091
imp 1092 89
+ 1045 127
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 1036 1102
imp 1103 89
imp 1104 89
imp 357 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1089 104
imp 1113 1114
all 1115
hyp
spec 552 341 1117
spec 1116 1 1118
spec 1115 341 1119
mp 1089 1120 1117
mp 1065 1121 1117
intro 1122
gen 1123
intro 1124
* 341 51
= 1126 1
+ 51 51
= 1 341
= 1 1128
= 1128 1
+ 51 0
s 1132
= 1133 193
add0 51
law 1135
refl 1133
law 1137
subst 1134 1132 51 1136 1138
addS 51 0
law 1140
subst 1131 1133 341 1139 1141
refl 1128
law 1143
subst 1130 1128 341 1142 1144
refl 341
law 1146
subst 1129 341 1128 1145 1147
* 1128 51
= 1149 1
* 51 51
+ 1151 1151
= 1152 1
+ 51 1151
= 1154 413
spec 56 51 1117
refl 1154
law 1157
subst 1155 1151 51 1156 1158
+ 1 1151
= 1152 1160
refl 1152
law 1162
subst 1161 1151 51 1156 1163
subst 1153 1154 1128 1159 1164
* 1128 1
+ 55 55
= 1166 1167
+ 51 5
* 1169 1
+ 55 59
= 1170 1171
all 1172
spec 80 51 1117
spec 1173 51 1174
spec 1168 51 1175
subst 1150 1152 1128 1165 1176
= 1126 52
refl 1126
law 1179
subst 1178 341 1128 1145 1180
subst 1127 1149 1128 1177 1181
subst 1127 1128 341 1148 1182
= 385 1004
imp 1184 89
all 1185
imp 1186 89
+ 1009 112
= 17 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 1195 89
imp 1002 1196
imp 1197 89
imp 1198 89
imp 357 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
* 341 112
s 1208
+ 1209 1
= 1210 1040
imp 1211 89
all 1212
imp 1213 89
+ 1045 1208
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1036 1223
imp 1224 89
imp 1225 89
imp 357 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1207 1234
spec 982 51 1117
spec 1235 51 1236
mp 1029 1237 1117
subst 1089 1126 341 1183 1238
mp 1065 1125 1239
intro 1240
* 51 112
s 1242
+ 1243 1
= 1244 1004
imp 1245 89
all 1246
imp 1247 89
+ 1009 1242
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 1002 1257
imp 1258 89
imp 1259 89
imp 357 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 409 1268
spec 982 0 1117
spec 1269 51 1270
mp 995 1271 1117
subst 1207 1151 51 1156 1272
mp 1029 1241 1273
intro 1274
= 51 350
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 348 1280
imp 1281 89
= 51 285
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 283 1287
imp 1288 89
= 51 373
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 371 1294
imp 1295 89
imp 1289 1296
imp 361 1297
all 1298
all 1299
imp 1282 89
imp 1300 1301
imp 1302 89
imp 1303 89
imp 1282 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
spec 993 51 1117
s 1151
= 342 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 51
= 51 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
* 168 51
s 1325
= 7 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 5
= 51 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
* 365 51
s 1340
= 364 1341
imp 1342 89
all 1343
imp 1344 89
* 1 1341
+ 1346 362
= 51 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
imp 1339 1354
imp 361 1355
all 1356
all 1357
imp 1324 89
imp 1358 1359
imp 1360 89
imp 1361 89
imp 1324 1362
imp 1363 89
spec 1307 51 1117
+ 341 0
= 1366 1311
spec 1313 0 1117
= 1366 1
= 1 1311
= 1311 1
= 1311 193
refl 1311
law 1373
subst 1372 1151 51 1156 1374
subst 1371 341 1128 1145 1375
subst 1370 1311 1128 1376 1374
+ 1128 0
add0 1128
law 1379
+ 1 0
= 1366 1381
refl 1366
law 1383
subst 1382 341 1128 1145 1384
subst 1369 1378 1128 1380 1385
subst 1369 1128 1311 1377 1386
mp 1367 1368 1387
intro 1388
mp 1315 1117 1389
* 0 1311
+ 1391 51
= 51 1392
spec 1319 0 1117
= 1 1392
= 1392 1
+ 0 51
spec 3 51 1117
+ 1 51
= 1392 1399
= 1391 1
* 0 1128
spec 49 1128 1117
= 1391 48
refl 1391
law 1405
subst 1404 1311 1128 1376 1406
subst 1401 1402 0 1403 1407
refl 1392
law 1409
subst 1400 1391 0 1408 1410
subst 1396 1397 51 1398 1411
subst 1395 1392 51 1412 1410
mp 1393 1394 1413
intro 1414
mp 1321 1390 1415
intro 1416
mp 1324 1117 1417
= 169 17
imp 1419 89
all 1420
imp 1421 89
spec 181 5 1117
= 2 17
imp 1424 89
all 1425
imp 1426 89
= 385 0
imp 1428 89
all 1429
imp 1430 89
= 385 5
imp 1432 89
all 1433
imp 1434 89
imp 97 1435
imp 1431 1436
= 224 17
imp 1438 89
all 1439
imp 1440 89
= 224 5
imp 1442 89
all 1443
imp 1444 89
imp 108 1445
imp 1441 1446
all 1447
spec 125 6 1117
spec 1448 0 1449
spec 1437 5 1450
mp 361 1451 1117
spec 97 5 1117
mp 1427 1452 1453
mp 1422 1423 1454
intro 1455
dne 1456
intro 1457
intro 1458
gen 1459
gen 1460
mp 1358 1117 1461
mp 1324 1462 1417
intro 1463
mp 1361 1418 1464
intro 1465
mp 1364 1365 1466
intro 1467
mp 1309 1310 1468
intro 1469
mp 995 1275 1470
intro 1471
s 479
= 169 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 381
all 1478
all 1479
* 226 127
s 1481
+ 1482 1
s 226
* 1484 5
s 1485
= 1483 1486
imp 1487 89
all 1488
imp 1489 89
* 1 1486
+ 1491 1481
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1490 1497
imp 1498 89
imp 1499 89
imp 1480 1500
imp 1501 89
imp 1502 89
imp 357 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
s 871
= 169 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 381
all 1517
all 1518
* 443 225
s 1520
+ 1521 1
s 443
* 1523 5
s 1524
= 1522 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 1520
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1519 1539
imp 1540 89
imp 1541 89
imp 357 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
= 7 654
imp 1551 89
all 1552
imp 1553 89
* 1 654
+ 1555 5
= 442 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
imp 1563 292
imp 1516 1564
all 1565
all 1566
imp 1567 89
imp 1538 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
s 1473
* 1576 5
s 1577
= 385 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 112
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
s 904
= 169 1592
imp 1593 89
all 1594
imp 1595 89
imp 784 292
imp 1596 1597
all 1598
all 1599
imp 1600 89
imp 1591 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
* 246 17
= 904 873
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 870 1615
imp 1616 89
imp 1617 292
imp 864 1618
all 1619
all 1620
imp 1621 89
imp 860 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
all 1630
all 1631
spec 896 5 1117
spec 1632 1 1633
spec 894 246 1634
spec 1609 1610 1635
imp 1596 381
all 1637
all 1638
* 1473 442
s 1640
+ 1641 1
= 1642 1578
imp 1643 89
all 1644
imp 1645 89
+ 1583 1640
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1639 1655
imp 1656 89
imp 1657 89
imp 357 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
v n10
s 1667
= 169 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 381
all 1673
all 1674
* 1512 479
s 1676
+ 1677 1
s 1512
* 1679 5
s 1680
= 1678 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 1676
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1675 1695
imp 1696 89
imp 1697 89
imp 357 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
= 112 350
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 348 1711
imp 1712 89
= 225 285
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 283 1718
imp 1719 89
= 225 373
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 371 1725
imp 1726 89
imp 1720 1727
imp 1596 1728
all 1729
all 1730
= 112 1647
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1646 1736
imp 1737 89
imp 1738 89
imp 1731 1739
imp 1740 89
imp 1741 89
imp 1713 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
spec 1704 5 1117
spec 1745 1 1117
= 342 1243
imp 1750 89
all 1751
imp 1752 89
* 1 1243
+ 1754 51
= 127 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
= 413 443
imp 1763 89
all 1764
imp 1765 89
= 413 1473
imp 1767 89
all 1768
imp 1769 89
* 51 127
s 1771
= 7 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 5
= 225 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
* 51 17
s 1786
= 7 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 5
= 112 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1785 1800
imp 1770 1801
spec 1566 0 1117
spec 1802 51 1803
spec 417 225 1117
mp 1766 1804 1805
mp 1762 1806 1117
mp 357 1117 1807
= 5 479
imp 1809 89
= 169 871
imp 1811 89
all 1812
imp 1813 89
* 365 225
s 1815
= 364 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 362
= 442 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
+ 365 1
= 1830 1512
imp 1831 89
all 1832
imp 1833 89
s 246
+ 1835 1
= 1836 1592
imp 1837 89
all 1838
imp 1839 89
* 1835 442
s 1841
= 7 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 5
= 479 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
* 1835 127
s 1856
= 7 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 5
= 225 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1855 1870
imp 1840 1871
imp 880 1563
imp 1672 1873
all 1874
spec 1875 6 1117
spec 1872 58 1876
= 1836 6
imp 1878 89
all 1879
imp 1880 89
imp 1435 1881
spec 175 6 1117
spec 1882 479 1883
mp 1814 1884 1117
mp 1834 1877 1885
= 385 904
imp 1887 89
all 1888
imp 1889 89
* 246 442
s 1891
= 7 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 5
= 479 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
* 246 5
s 1906
+ 1907 1
= 1908 1842
imp 1909 89
all 1910
imp 1911 89
+ 1847 1906
= 479 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1905 1920
imp 1890 1921
= 169 1667
imp 1923 89
all 1924
imp 1925 89
* 365 479
s 1927
= 364 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 362
= 871 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 880 1941
imp 1926 1942
all 1943
spec 1944 5 1117
spec 1922 1 1945
mp 1814 1946 1117
all 1875
v n11
s 1949
= 169 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 914
all 1955
all 1956
= 385 1592
imp 1958 89
all 1959
imp 1960 89
imp 333 1905
imp 1961 1962
imp 1957 1963
v n12
s 1965
= 169 1966
imp 1967 89
all 1968
imp 1969 89
* 168 904
s 1971
= 7 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 5
= 1667 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
imp 1985 880
imp 1970 1986
all 1987
all 1988
imp 1563 880
imp 1672 1990
imp 1989 1991
all 1992
* 168 1667
s 1994
= 7 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 5
= 1949 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
imp 2008 913
imp 769 2009
all 2010
all 2011
imp 784 913
imp 921 2013
imp 2012 2014
all 2015
all 2016
* 168 1949
s 2018
= 7 2019
imp 2020 89
all 2021
imp 2022 89
* 1 2019
+ 2024 5
= 1965 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2023 2030
imp 2031 89
= 1667 777
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 775 2037
imp 2038 89
imp 2032 2039
imp 769 2040
all 2041
all 2042
= 871 825
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 823 2048
imp 2049 89
imp 2050 1985
imp 921 2051
imp 2043 2052
all 2053
all 2054
all 2055
* 168 1965
s 2057
= 7 2058
imp 2059 89
all 2060
imp 2061 89
v n13
* 1 2058
+ 2064 5
= 2063 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2062 2070
imp 2071 89
imp 2072 784
imp 769 2073
all 2074
all 2075
imp 928 2008
imp 921 2077
imp 2076 2078
all 2079
all 2080
all 2081
all 2082
v n14
= 2084 906
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 903 2089
imp 2090 89
imp 2091 784
imp 769 2092
all 2093
all 2094
= 1965 777
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 775 2100
imp 2101 89
imp 928 2102
imp 921 2103
imp 2095 2104
all 2105
all 2106
all 2107
all 2108
all 2109
spec 937 225 1117
spec 2110 127 2111
spec 2083 112 2112
spec 2056 17 2113
spec 2017 1473 2114
spec 1993 5 2115
spec 1964 1 2116
mp 1948 2117 1117
mp 1516 2118 1117
mp 292 2119 1117
mp 1563 1947 2120
mp 1829 1886 2121
intro 2122
= 25 871
imp 2124 89
all 2125
imp 2126 89
= 17 1
imp 2128 89
imp 2129 1435
imp 121 2130
spec 210 5 1117
spec 2131 479 2132
= 385 6
imp 2134 89
all 2135
imp 2136 89
imp 2137 121
spec 584 5 1117
spec 2138 479 2139
mp 1516 2140 1117
mp 2127 2133 2141
mp 1810 2142 1117
mp 1814 2123 2143
mp 380 1117 2144
intro 2145
* 6 17
s 2147
+ 2148 1
s 6
* 2150 127
s 2151
= 2149 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 2147
= 225 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
= 1 17
refl 5
law 2167
subst 2166 5 479 1117 2168
* 1592 5
s 2170
+ 2171 1
s 1592
* 2173 127
s 2174
= 2172 2175
imp 2176 89
all 2177
imp 2178 89
* 1 2175
+ 2180 2170
= 225 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2179 2186
imp 2187 89
* 1512 112
s 2189
= 7 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 5
= 127 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
+ 1473 1
= 2204 2190
imp 2205 89
all 2206
imp 2207 89
+ 2195 479
= 127 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
+ 1512 1
* 1592 127
s 2218
= 2217 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 871
= 225 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
= 7 2219
imp 2233 89
all 2234
imp 2235 89
+ 2224 5
= 225 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
= 479 1
imp 2244 2245
imp 2232 2246
* 1668 225
s 2248
= 169 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 17
= 442 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
= 7 2249
imp 2263 89
all 2264
imp 2265 89
+ 2254 5
= 442 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 2274 104
imp 2262 2275
all 2276
= 169 1892
imp 2278 89
all 2279
imp 2280 89
+ 1897 17
= 479 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 1905 104
imp 2289 2290
all 2291
all 2292
= 871 314
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 312 2298
imp 2299 89
= 871 326
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 325 2305
imp 2306 89
imp 2307 104
imp 2300 2308
all 2309
all 2310
all 2311
spec 339 112 1117
spec 2312 17 2313
spec 2293 479 2314
spec 2277 442 2315
spec 2247 1 2316
* 1512 225
s 2318
= 2204 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 479
= 442 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 2217 1512
imp 2333 89
all 2334
imp 2335 89
+ 1592 1
= 2337 1592
imp 2338 89
all 2339
imp 2340 89
* 1592 442
s 2342
= 7 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 5
= 479 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 2244
imp 2341 2357
spec 1875 479 1117
spec 2358 442 2359
spec 92 1473 1117
mp 2336 2360 2361
mp 2332 2362 1117
mp 2216 2317 2363
= 169 698
imp 2365 89
all 2366
imp 2367 89
* 1 698
+ 2369 17
= 225 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
subst 2377 5 479 1117 1117
mp 2203 2364 2378
subst 2188 442 1 2379 1117
subst 2165 479 5 2169 2380
mp 380 1117 2381
intro 2382
mp 1810 2146 2383
intro 2384
dne 2385
intro 2386
intro 2387
gen 2388
gen 2389
mp 1519 1117 2390
mp 1538 2391 1117
intro 2392
mp 1541 1808 2393
intro 2394
mp 1544 1749 2395
intro 2396
mp 1747 1748 2397
intro 2398
intro 2399
mp 1567 1117 1117
intro 2401
intro 2402
mp 1569 1117 2403
intro 2404
dne 2405
mp 1567 2400 2406
intro 2407
mp 1538 1117 1117
intro 2409
intro 2410
mp 1569 1117 2411
intro 2412
dne 2413
mp 1538 2408 2414
intro 2415
mp 1570 2416 1117
mp 1706 1117 2417
intro 2418
gen 2419
mp 1572 1117 2420
intro 2421
dne 2422
mp 1666 1117 2423
intro 2424
gen 2425
mp 1575 1636 2426
intro 2427
dne 2428
intro 2429
mp 860 1117 1117
intro 2431
intro 2432
mp 943 1117 2433
intro 2434
dne 2435
mp 860 2430 2436
intro 2437
mp 941 1117 1117
intro 2439
intro 2440
mp 943 1117 2441
intro 2442
dne 2443
mp 941 2438 2444
intro 2445
mp 944 1117 1117
intro 2447
intro 2448
mp 946 1117 2449
intro 2450
dne 2451
mp 944 2446 2452
intro 2453
mp 357 1117 1117
intro 2455
intro 2456
mp 946 1117 2457
intro 2458
dne 2459
mp 357 2454 2460
intro 2461
mp 947 2462 1117
mp 1550 1117 2463
intro 2464
gen 2465
mp 949 1117 2466
intro 2467
dne 2468
mp 1511 1117 2469
intro 2470
gen 2471
mp 952 1117 2472
intro 2473
dne 2474
intro 2475
gen 2476
gen 2477
mp 983 1472 2478
intro 2479
* 246 479
s 2481
= 7 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 5
= 871 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2495 89
all 2496
imp 913 89
all 2498
imp 2499 89
= 1667 285
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 283 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
all 2510
spec 440 442 1117
spec 2511 225 2512
spec 2500 5 2513
= 169 2482
imp 2515 89
all 2516
imp 2517 89
+ 2487 17
= 871 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
* 223 871
s 2527
= 7 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 5
= 904 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
= 169 657
imp 2542 89
all 2543
imp 2544 89
* 1 657
+ 2546 17
= 442 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
= 7 657
imp 2555 89
all 2556
imp 2557 89
+ 2546 5
= 442 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2558 2564
imp 2565 89
* 223 442
s 2567
= 169 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 17
= 479 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 7 2568
imp 2582 89
all 2583
imp 2584 89
+ 2573 5
= 479 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 104
imp 2581 2594
* 226 479
s 2596
= 169 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 17
= 871 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
= 7 2597
imp 2611 89
all 2612
imp 2613 89
+ 2602 5
= 871 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 104
imp 2610 2623
all 2624
* 246 871
s 2626
= 169 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 17
= 904 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
= 7 2627
imp 2641 89
all 2642
imp 2643 89
+ 2632 5
= 904 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 2652 104
imp 2640 2653
all 2654
all 2655
= 1667 314
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 312 2661
imp 2662 89
= 1667 326
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 325 2668
imp 2669 89
imp 2670 104
imp 2663 2671
all 2672
all 2673
all 2674
spec 339 225 1117
spec 2675 127 2676
spec 2656 17 2677
spec 2625 1 2678
spec 2595 5 2679
= 385 127
imp 2681 89
all 2682
imp 2683 89
= 224 225
imp 2685 89
all 2686
imp 2687 89
imp 2541 2593
imp 2688 2689
imp 864 1986
all 2691
spec 2692 17 1117
spec 2690 1 2693
mp 2684 2694 1117
mp 2495 2695 1117
mp 2566 2680 2696
mp 2554 2697 1117
subst 2541 1 5 2698 1117
mp 2526 1117 2699
intro 2700
gen 2701
mp 2497 2514 2702
intro 2703
dne 2704
intro 2705
intro 2706
intro 2707
gen 2708
gen 2709
gen 2710
gen 2711
gen 2712
gen 2713
gen 2714
mp 938 2480 2715
intro 2716
imp 641 600
imp 561 2718
all 2719
+ 225 17
+ 2721 1
= 2722 5
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 561 2730
imp 2731 89
imp 2732 89
all 2733
+ 442 112
+ 2735 1
= 2736 5
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 603 2741
imp 2742 89
imp 2743 89
imp 561 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
spec 613 113 1117
spec 2749 5 2750
imp 913 292
imp 483 2752
all 2753
all 2754
imp 2755 89
imp 536 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 880 832
imp 864 2765
all 2766
all 2767
imp 2768 89
all 2769
+ 225 1
= 2771 5
imp 2772 89
all 2773
imp 2774 89
= 8 225
imp 2776 89
all 2777
imp 2778 89
imp 2779 600
imp 561 2780
all 2781
+ 442 1
= 2783 5
imp 2784 89
all 2785
imp 2786 89
imp 913 832
imp 483 2788
all 2789
all 2790
imp 2791 89
all 2792
imp 2793 89
imp 2787 2794
imp 2782 2795
imp 561 2796
+ 479 1
= 2798 5
imp 2799 89
all 2800
imp 2801 89
imp 1985 832
imp 769 2803
all 2804
all 2805
imp 2806 89
all 2807
imp 2808 89
imp 2802 2809
imp 603 2810
imp 561 2811
all 2812
+ 871 1
= 2814 5
imp 2815 89
all 2816
imp 2817 89
= 1949 777
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 775 2823
imp 2824 89
imp 2825 832
imp 769 2826
all 2827
all 2828
imp 2829 89
all 2830
imp 2831 89
imp 2818 2832
imp 603 2833
imp 561 2834
all 2835
all 2836
spec 845 127 1117
spec 2837 112 2838
spec 2813 17 2839
spec 2797 1 2840
mp 561 2841 1117
mp 2720 2842 1117
= 2771 2721
imp 2844 89
all 2845
imp 2846 89
= 2783 2735
imp 2848 89
all 2849
imp 2850 89
imp 2740 2787
imp 2851 2852
= 2798 17
imp 2854 89
all 2855
imp 2856 89
imp 108 2802
imp 2857 2858
all 2859
+ 127 5
spec 125 127 1117
spec 2860 2861 2862
spec 2853 1 2863
= 2861 2861
spec 2845 5 1117
refl 2861
law 2867
mp 2865 2866 2868
intro 2869
mp 2847 2864 2870
mp 2726 2871 1117
mp 2775 2843 2872
+ 226 1
* 443 5
s 2875
= 2874 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 225
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 1985 292
imp 1814 2890
all 2891
all 2892
imp 2893 89
imp 2889 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
* 226 112
s 2903
= 224 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 127
= 5 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
= 127 1556
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 1554 2922
imp 2923 89
= 112 1556
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 1554 2929
imp 2930 89
imp 2924 2931
imp 483 2932
all 2933
all 2934
imp 2935 89
imp 2917 2936
imp 2937 89
imp 2938 89
all 2939
imp 2779 689
imp 561 2941
all 2942
= 8 442
imp 2944 89
all 2945
imp 2946 89
imp 2947 755
imp 561 2948
all 2949
* 443 127
s 2951
= 169 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 17
= 5 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
= 225 777
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 775 2970
imp 2971 89
imp 2972 791
imp 1814 2973
all 2974
all 2975
imp 2976 89
imp 2965 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 596 2982
imp 2950 2983
imp 751 2984
imp 596 645
imp 561 2986
all 2987
= 5 2547
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2545 2993
imp 2994 89
= 442 873
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 870 3000
imp 3001 89
= 112 873
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 870 3007
imp 3008 89
imp 3002 3009
imp 769 3010
all 3011
all 3012
imp 3013 89
imp 2995 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 641 3019
imp 2988 3020
imp 637 3021
all 3022
spec 807 1 1117
spec 806 5 3024
spec 3023 112 3025
spec 2985 17 3026
mp 557 3027 1117
mp 2943 3028 1117
= 2736 17
imp 3030 89
all 3031
imp 3032 89
= 113 2735
imp 3034 89
all 3035
imp 3036 89
+ 479 127
= 128 3038
imp 3039 89
all 3040
imp 3041 89
+ 3038 1
= 3043 5
imp 3044 89
all 3045
imp 3046 89
imp 3047 817
imp 3042 3048
= 2771 17
imp 3050 89
all 3051
imp 3052 89
imp 108 2775
imp 3053 3054
all 3055
spec 125 17 1117
spec 3056 2721 3057
spec 3049 5 3058
+ 17 225
= 3060 2721
spec 3035 225 1117
+ 1 112
= 113 3063
spec 15 17 1117
spec 3064 225 3065
mp 3061 3062 3066
intro 3067
mp 3037 3059 3068
mp 3033 3069 1117
mp 117 3029 3070
+ 443 1
* 1473 5
s 3073
= 3072 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 442
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
= 169 904
imp 3088 89
all 3089
imp 3090 89
imp 2008 292
imp 3091 3092
all 3093
all 3094
imp 3095 89
imp 3087 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
spec 3102 1 1117
imp 913 2931
imp 483 3106
all 3107
all 3108
imp 3109 89
imp 2917 3110
imp 3111 89
spec 2897 17 1117
mp 2917 1117 1117
= 385 871
imp 3115 89
all 3116
imp 3117 89
= 225 1898
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 1896 3123
imp 3124 89
= 127 1898
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 1896 3130
imp 3131 89
imp 3125 3132
imp 3118 3133
= 225 873
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 870 3139
imp 3140 89
imp 3002 3141
imp 3091 3142
all 3143
spec 3144 5 1117
spec 3134 1 3145
mp 483 3146 1117
* 246 904
s 3148
= 7 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 5
= 1667 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 3125
imp 3118 3163
imp 2008 3002
imp 3091 3165
all 3166
spec 3167 5 1117
spec 3164 1 3168
mp 483 3169 1117
mp 913 3170 1117
mp 2924 3147 3171
intro 3172
intro 3173
gen 3174
gen 3175
mp 3109 3114 3176
intro 3177
mp 3112 3113 3178
intro 3179
mp 2899 3105 3180
intro 3181
intro 3182
mp 2935 1117 1117
intro 3184
intro 3185
mp 2937 1117 3186
intro 3187
dne 3188
mp 2935 3183 3189
intro 3190
intro 3114
intro 3192
mp 2937 1117 3193
intro 3194
dne 3195
mp 2917 3191 3196
intro 3197
mp 2938 3198 1117
mp 3104 1117 3199
intro 3200
gen 3201
mp 2940 3071 3202
intro 3203
dne 3204
mp 2902 1117 3205
intro 3206
gen 3207
mp 2770 2873 3208
intro 3209
dne 3210
intro 3211
mp 2726 1117 1117
intro 3213
intro 3214
mp 2728 1117 3215
intro 3216
dne 3217
mp 2726 3212 3218
intro 3219
mp 2720 1117 1117
intro 3221
intro 3222
mp 2728 1117 3223
intro 3224
dne 3225
mp 2720 3220 3226
intro 3227
mp 2729 1117 1117
intro 3229
intro 3230
mp 2731 1117 3231
intro 3232
dne 3233
mp 2729 3228 3234
intro 3235
mp 561 1117 1117
intro 3237
intro 3238
mp 2731 1117 3239
intro 3240
dne 3241
mp 561 3236 3242
intro 3243
mp 2732 3244 1117
mp 2764 1117 3245
intro 3246
gen 3247
mp 2734 2751 3248
intro 3249
dne 3250
gen 3251
gen 3252
gen 3253
gen 3254
mp 897 2717 3255
intro 3256
= 169 127
imp 3258 89
all 3259
imp 3260 89
imp 880 2931
imp 3261 3262
all 3263
all 3264
imp 3265 89
all 3266
imp 3267 89
imp 596 3268
all 3269
= 25 17
imp 3271 89
all 3272
imp 3273 89
spec 3269 5 1117
spec 92 5 1117
mp 3274 3275 3276
intro 3277
= 169 223
imp 3279 89
all 3280
imp 3281 89
imp 3282 3262
all 3283
all 3284
imp 3285 89
all 3286
imp 3287 89
imp 696 3288
imp 3269 3289
all 3290
imp 361 833
all 3292
all 3293
imp 3294 89
all 3295
imp 3296 89
imp 1427 3297
ind 3269
= 0 285
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 283 3304
imp 3305 89
imp 1563 3306
imp 361 3307
all 3308
all 3309
spec 3295 0 1117
mp 3310 3311 1461
intro 3312
intro 3313
mp 3298 3299 3314
mp 596 1117 1117
= 169 226
imp 3317 89
all 3318
imp 3319 89
imp 913 791
imp 3320 3321
all 3322
all 3323
imp 3324 89
all 3325
imp 3326 89
imp 1905 89
all 3328
imp 880 89
all 3330
imp 3331 89
= 904 285
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 283 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
all 3342
spec 440 225 1117
spec 3343 127 3344
spec 3332 5 3345
imp 1985 3009
imp 447 3347
all 3348
all 3349
imp 3350 89
all 3351
imp 3352 89
* 223 225
s 3354
= 169 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 17
= 5 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3141 3009
imp 864 3369
all 3370
all 3371
imp 3372 89
imp 3368 3373
imp 3374 89
imp 3375 89
all 3376
= 413 225
imp 3378 89
all 3379
imp 3380 89
= 59 442
imp 3382 89
all 3383
imp 3384 89
imp 2779 3385
imp 561 3386
all 3387
* 226 442
s 3389
= 169 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 17
= 5 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
= 442 906
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 903 3408
imp 3409 89
= 112 906
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 903 3415
imp 3416 89
imp 3410 3417
imp 483 3418
all 3419
all 3420
imp 3421 89
imp 3403 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 2779 3427
imp 3388 3428
imp 3381 3429
= 413 442
imp 3431 89
all 3432
imp 3433 89
= 59 479
imp 3435 89
all 3436
imp 3437 89
imp 596 3438
imp 561 3439
all 3440
= 5 2519
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 2518 3446
imp 3447 89
= 479 1978
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 1976 3453
imp 3454 89
= 112 1978
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 1976 3460
imp 3461 89
imp 3455 3462
imp 769 3463
all 3464
all 3465
imp 3466 89
imp 3448 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 2947 3472
imp 3441 3473
imp 3434 3474
all 3475
= 871 777
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 775 3481
imp 3482 89
imp 3483 791
imp 769 3484
all 3485
all 3486
imp 3487 89
imp 765 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 596 3493
imp 758 3494
imp 751 3495
all 3496
all 3497
spec 807 5 1117
spec 3498 112 3499
spec 3476 17 3500
spec 3430 1 3501
mp 637 3502 1117
= 8 479
imp 3504 89
all 3505
imp 3506 89
imp 3507 3385
imp 561 3508
spec 3509 1 1117
mp 561 3510 1117
= 128 442
imp 3512 89
all 3513
imp 3514 89
= 25 225
imp 3516 89
all 3517
imp 3518 89
imp 2775 108
imp 3519 3520
spec 125 1 1117
spec 124 112 3522
spec 3521 225 3523
mp 641 3524 1117
mp 3515 3525 1117
mp 2947 3511 3526
intro 3527
intro 3528
gen 3529
mp 648 3503 3530
= 2798 127
imp 3532 89
all 3533
imp 3534 89
imp 2818 108
imp 2127 3536
spec 124 442 3522
spec 3537 112 3538
* 223 479
s 3540
= 7 3541
imp 3542 89
all 3543
imp 3544 89
* 1 3541
+ 3546 5
= 871 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3545 3552
imp 3553 89
= 8 871
imp 3555 89
all 3556
imp 3557 89
imp 3554 3558
= 8 904
imp 3560 89
all 3561
imp 3562 89
imp 913 3563
all 3564
= 8 1667
imp 3566 89
all 3567
imp 3568 89
imp 2507 3569
all 3570
all 3571
spec 812 442 1117
spec 3572 225 3573
spec 3565 17 3574
spec 3559 1 3575
mp 1905 3576 1117
mp 3507 3539 3577
mp 3535 3578 1117
mp 641 3531 3579
imp 2008 3417
imp 1477 3581
all 3582
all 3583
imp 3584 89
all 3585
imp 3586 89
spec 3585 1 1117
= 5 225
imp 3589 89
= 385 479
imp 3591 89
all 3592
imp 3593 89
= 442 2645
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 2644 3599
imp 3600 89
= 127 2645
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 2644 3606
imp 3607 89
imp 3601 3608
imp 3594 3609
= 225 1978
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 1976 3615
imp 3616 89
imp 3455 3617
imp 1814 3618
all 3619
spec 3620 5 1117
spec 3610 1 3621
mp 864 3622 1117
* 246 1667
s 3624
= 7 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 5
= 1949 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 3601
imp 3594 3639
imp 2032 3455
imp 1814 3641
all 3642
spec 3643 5 1117
spec 3640 1 3644
mp 864 3645 1117
mp 1985 3646 1117
mp 3141 3623 3647
intro 3648
= 25 442
imp 3650 89
all 3651
imp 3652 89
spec 2131 225 2132
spec 2138 225 2139
mp 447 3655 1117
mp 3653 3654 3656
mp 3590 3657 1117
mp 864 3649 3658
mp 3009 1117 3659
intro 3660
* 6 871
s 3662
= 169 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 17
= 127 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
subst 2166 5 225 1117 2168
* 443 904
s 3678
= 7 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 5
= 1667 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
* 1473 871
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 127 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
= 224 3679
imp 3708 89
all 3709
imp 3710 89
+ 3684 127
= 1667 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
* 1473 1667
s 3720
= 2874 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 225
= 1949 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
= 7 3721
imp 3735 89
all 3736
imp 3737 89
+ 3726 5
= 1949 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
= 127 1
imp 3746 3747
imp 3734 3748
* 1512 1949
s 3750
= 169 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 17
= 1965 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
= 7 3751
imp 3765 89
all 3766
imp 3767 89
+ 3756 5
= 1965 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 104
imp 3764 3777
all 3778
* 246 1965
s 3780
= 169 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 17
= 2063 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
= 7 3781
imp 3795 89
all 3796
imp 3797 89
+ 3786 5
= 2063 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 104
imp 3794 3807
all 3808
all 3809
= 2084 314
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 312 3815
imp 3816 89
= 2084 326
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 325 3822
imp 3823 89
imp 3824 104
imp 3817 3825
all 3826
all 3827
all 3828
spec 339 904 1117
spec 3829 871 3830
spec 3810 225 3831
spec 3779 112 3832
spec 3749 1 3833
mp 3719 3834 1117
mp 3692 3835 1117
subst 3707 112 1 3836 1117
intro 3837
* 6 1667
s 3839
= 169 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 17
= 1949 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
= 1 442
refl 225
law 3855
subst 3854 225 5 3677 3856
subst 3853 5 225 3857 1117
mp 3692 3838 3858
subst 3676 225 5 3677 3859
mp 3009 1117 3860
intro 3861
mp 3590 3661 3862
intro 3863
dne 3864
intro 3865
intro 3866
gen 3867
gen 3868
mp 3350 3588 3869
intro 3870
intro 3871
mp 3372 1117 1117
intro 3873
intro 3874
mp 3374 1117 3875
intro 3876
dne 3877
mp 3372 3872 3878
intro 3879
mp 3368 1117 1117
intro 3881
intro 3882
mp 3374 1117 3883
intro 3884
dne 3885
mp 3368 3880 3886
intro 3887
mp 3375 3888 1117
mp 3587 1117 3889
intro 3890
gen 3891
mp 3377 3580 3892
intro 3893
dne 3894
mp 3353 1117 3895
intro 3896
gen 3897
mp 3329 3346 3898
intro 3899
dne 3900
mp 3327 1117 3901
intro 3902
gen 3903
mp 3267 3316 3904
intro 3905
dne 3906
intro 3907
= 25 168
imp 3909 89
all 3910
imp 3911 89
imp 186 108
imp 3912 3913
spec 124 193 3522
spec 3914 17 3915
spec 102 1 1117
mp 102 3916 3917
mp 696 3918 1117
mp 596 3908 3919
intro 3920
intro 3921
gen 3922
mp 3291 3315 3923
mp 3270 3278 3924
intro 3925
intro 3926
intro 3927
gen 3928
gen 3929
gen 3930
gen 3931
mp 846 3257 3932
intro 3933
mp 289 1117 1117
intro 3935
intro 3936
mp 291 1117 3937
intro 3938
dne 3939
+ 5 284
= 3941 127
spec 3517 284 1117
* 5 308
+ 17 3944
= 3945 1
= 1 225
refl 127
law 3948
subst 3947 127 285 1117 3949
= 25 42
spec 15 5 1117
spec 3951 284 3952
subst 3946 285 127 3950 3953
mp 3942 3943 3954
intro 3955
mp 3519 1117 3956
intro 3957
gen 3958
mp 288 3940 3959
intro 3960
dne 3961
intro 3962
gen 3963
gen 3964
gen 3965
gen 3966
mp 813 3934 3967
intro 3968
= 7 127
imp 3970 89
all 3971
imp 3972 89
* 6 225
s 3974
* 3975 1
* 3355 17
s 3977
= 3976 3978
imp 3979 89
all 3980
imp 3981 89
imp 3973 3982
all 3983
imp 3984 89
all 3985
imp 204 645
imp 561 3987
all 3988
* 6 442
s 3990
* 3991 1
* 1892 17
s 3993
= 3992 3994
imp 3995 89
all 3996
imp 3997 89
imp 696 3998
all 3999
imp 4000 89
all 4001
imp 4002 89
imp 3989 4003
imp 637 4004
spec 713 17 1117
spec 4005 5 4006
mp 751 4007 1117
mp 758 4008 1117
= 385 3355
imp 4010 89
all 4011
imp 4012 89
+ 3360 112
= 5 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 880 3009
imp 864 4022
all 4023
all 4024
imp 4025 89
imp 4021 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
* 308 5
s 4032
* 307 225
+ 4034 17
* 4033 4035
+ 225 4036
= 4037 314
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 312 4042
imp 4043 89
* 3390 112
s 4045
* 3389 479
+ 4047 127
* 4046 4048
+ 479 4049
= 4050 777
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 775 4055
imp 4056 89
imp 784 4057
imp 769 4058
all 4059
all 4060
imp 4061 89
imp 4044 4062
imp 4063 89
s 293
* 278 127
+ 4066 5
* 4065 4067
+ 127 4068
spec 4029 4069 1117
= 25 307
imp 4071 89
all 4072
imp 4073 89
imp 121 2137
spec 175 5 1117
spec 4075 278 4076
= 128 307
imp 4078 89
all 4079
imp 4080 89
= 25 127
imp 4082 89
all 4083
imp 4084 89
= 113 225
imp 4086 89
all 4087
imp 4088 89
imp 2775 121
imp 4089 4090
= 128 17
imp 4092 89
all 4093
imp 4094 89
imp 108 817
imp 4095 4096
all 4097
spec 125 5 1117
spec 4098 112 4099
spec 4091 278 4100
mp 4085 4101 1117
+ 1771 1
= 4103 307
imp 4104 89
all 4105
imp 4106 89
= 128 1771
imp 4108 89
all 4109
imp 4110 89
* 51 225
= 2771 4112
imp 4113 89
all 4114
imp 4115 89
+ 4112 1
= 4117 5
imp 4118 89
all 4119
imp 4120 89
imp 4121 2775
imp 4116 4122
= 2783 17
imp 4124 89
all 4125
imp 4126 89
imp 108 2787
imp 4127 4128
all 4129
spec 125 112 1117
spec 4130 1242 4131
spec 4123 278 4132
= 112 1242
imp 3747 2775
spec 110 112 1117
spec 4135 1242 4136
= 1 1771
spec 56 112 1117
refl 1242
law 4140
subst 4138 1242 112 4139 4141
mp 4134 4137 4142
mp 4111 4133 4143
= 128 127
imp 4145 89
all 4146
imp 4147 89
= 413 246
imp 4149 89
all 4150
imp 4151 89
= 413 223
imp 4153 89
all 4154
imp 4155 89
= 4117 231
imp 4157 89
all 4158
imp 4159 89
imp 2775 4160
imp 4156 4161
= 413 226
imp 4163 89
all 4164
imp 4165 89
+ 1786 1
= 4167 487
imp 4168 89
all 4169
imp 4170 89
imp 108 4171
imp 4166 4172
all 4173
= 4167 148
imp 4175 89
all 4176
imp 4177 89
imp 108 4178
imp 751 4179
all 4180
all 4181
spec 157 51 1117
spec 4182 168 4183
spec 4174 112 4184
spec 4162 112 4185
spec 417 17 1117
mp 4152 4186 4187
spec 92 112 1117
mp 4148 4188 4189
mp 4107 4144 4190
mp 4081 4102 4191
mp 4074 4077 4192
mp 312 1117 4193
* 1 4067
+ 4195 127
* 4196 279
+ 4197 5
= 4069 4198
spec 4039 4196 1117
s 728
* 4201 4035
+ 225 4202
* 1 4035
+ 4204 225
* 4205 308
+ 4206 17
= 4203 4207
* 3355 1
s 4209
* 3354 442
+ 4211 5
* 4210 4212
+ 442 4213
* 1 4212
+ 4215 442
* 4216 3355
+ 4217 5
= 4214 4218
all 4219
* 3390 1
s 4221
* 3389 17
+ 4223 5
* 4222 4224
+ 17 4225
* 1 4224
+ 4227 17
* 4228 3390
+ 4229 5
= 4226 4230
all 4231
all 4232
spec 726 278 1117
spec 4233 127 4234
spec 4220 5 4235
spec 4208 1 4236
mp 4199 4200 4237
intro 4238
mp 4041 4194 4239
intro 4240
mp 4044 1117 4241
* 771 1
= 4243 4049
imp 4244 89
all 4245
imp 4246 89
* 2482 1
= 4248 5
imp 4249 89
all 4250
imp 4251 89
+ 871 5
= 4253 2519
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 2518 4258
imp 4259 89
imp 4252 4260
imp 2526 4261
+ 4211 112
* 3978 4263
= 169 2528
imp 4265 89
all 4266
imp 4267 89
+ 2533 17
= 904 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
* 2528 1
= 4277 5
imp 4278 89
all 4279
imp 4280 89
+ 904 5
= 4282 4269
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4268 4287
imp 4288 89
imp 4281 4289
imp 4276 4290
all 4291
= 169 3149
imp 4293 89
all 4294
imp 4295 89
+ 3154 17
= 1667 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
* 3149 1
= 4305 5
imp 4306 89
all 4307
imp 4308 89
+ 1667 5
= 4310 4297
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4296 4315
imp 4316 89
imp 4309 4317
imp 4304 4318
all 4319
all 4320
= 1949 314
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 312 4326
imp 4327 89
+ 1949 5
= 4329 314
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 312 4334
imp 4335 89
imp 732 4336
imp 4328 4337
all 4338
all 4339
all 4340
spec 746 442 1117
spec 4341 225 4342
spec 4321 5 4343
spec 4292 1 4344
spec 4262 4264 4345
mp 784 4346 1117
= 4243 4046
imp 4348 89
all 4349
imp 4350 89
* 443 479
s 4352
* 4353 127
s 4354
= 4248 4355
imp 4356 89
all 4357
imp 4358 89
* 4355 5
= 4248 4360
imp 4361 89
all 4362
imp 4363 89
imp 4359 4364
= 4277 17
imp 4366 89
all 4367
imp 4368 89
= 4277 69
imp 4370 89
all 4371
imp 4372 89
imp 4369 4373
all 4374
spec 581 3975 1117
spec 4375 3978 4376
spec 4365 4263 4377
= 7 442
imp 4379 89
all 4380
imp 4381 89
* 6 479
s 4383
* 4384 1
= 4385 4355
imp 4386 89
all 4387
imp 4388 89
imp 4382 4389
spec 4390 5 1117
mp 769 4391 1117
mp 4351 4378 4392
mp 4247 4347 4393
intro 4394
intro 4395
gen 4396
gen 4397
mp 4061 4242 4398
intro 4399
mp 4064 4070 4400
intro 4401
mp 4031 1117 4402
intro 4403
gen 4404
mp 3986 4009 4405
intro 4406
dne 4407
intro 4408
intro 4409
intro 4410
gen 4411
gen 4412
gen 4413
gen 4414
mp 808 3969 4415
intro 4416
mp 312 1117 1117
intro 4418
intro 4419
mp 320 1117 4420
intro 4421
dne 4422
mp 312 1117 4423
mp 318 1117 1117
intro 4425
intro 4426
mp 320 1117 4427
intro 4428
dne 4429
+ 442 17
= 4431 4014
imp 4432 89
all 4433
imp 4434 89
= 4209 17
imp 4436 89
all 4437
+ 479 112
+ 3395 127
= 4439 4440
imp 4441 89
all 4442
imp 4443 89
* 8 3355
+ 4445 112
= 4431 4446
spec 4442 8 1117
* 18 3390
+ 4449 127
= 3063 4450
* 5 3355
+ 4452 112
= 1 479
refl 442
law 4455
subst 4454 442 4453 1117 4456
* 17 3390
+ 4458 127
+ 4459 1
= 4460 4450
= 1 112
* 3390 5
= 1 4463
refl 4209
law 4465
subst 4464 4209 17 1117 4466
refl 17
law 4468
subst 4462 17 4209 4467 4469
+ 4459 4463
= 4471 1
* 127 225
* 1 4473
* 1 225
* 5 4473
* 5 225
+ 4477 112
+ 4476 4478
+ 5 4479
+ 4475 4480
+ 4474 4481
+ 1 4482
= 1 4450
= 4450 1
+ 4476 4477
+ 5 4486
+ 4475 4487
+ 4474 4488
+ 1 4489
+ 4490 112
* 225 442
* 5 4492
* 5 442
* 17 4492
* 17 442
+ 4495 4496
+ 17 4497
+ 4494 4498
+ 4493 4499
+ 5 4500
+ 4501 127
= 4502 1
+ 4489 112
+ 1 4504
+ 4500 127
+ 5 4506
= 4507 8
= 4506 1
+ 4488 112
+ 4474 4510
+ 4499 127
+ 4493 4512
+ 4493 1
= 4513 4514
= 4512 1
+ 4487 112
+ 4475 4517
+ 4498 127
+ 4494 4519
+ 4494 1
= 4520 4521
= 4519 1
+ 4486 112
+ 5 4524
+ 4497 127
+ 17 4526
= 4527 25
+ 4497 1
+ 4496 1
+ 4495 4530
= 4529 4531
* 442 479
* 112 4533
+ 4534 5
+ 4535 1
+ 4534 8
= 4536 4537
all 4538
spec 23 4476 1117
spec 4539 4477 4540
spec 4532 112 4541
refl 4525
law 4543
subst 4528 4524 4479 4542 4544
+ 4498 1
+ 17 4529
= 4546 4547
+ 112 8
= 159 4549
all 4550
spec 23 5 1117
spec 4551 4486 4552
spec 4548 112 4553
subst 4523 4525 4480 4545 4554
refl 4518
law 4556
subst 4522 4517 4480 4555 4557
+ 4499 1
+ 4494 4546
= 4559 4560
* 17 479
+ 4562 5
+ 4563 1
+ 4562 8
= 4564 4565
all 4566
spec 23 4475 1117
spec 4567 4487 4568
spec 4561 112 4569
subst 4516 4518 4481 4558 4570
refl 4511
law 4572
subst 4515 4510 4481 4571 4573
+ 4500 1
+ 4493 4559
= 4575 4576
* 17 4533
+ 4578 5
+ 4579 1
+ 4578 8
= 4580 4581
all 4582
spec 23 4474 1117
spec 4583 4488 4584
spec 4577 112 4585
subst 4509 4511 4482 4574 4586
refl 4505
law 4588
subst 4508 4504 4482 4587 4589
+ 4501 1
+ 5 4575
= 4591 4592
spec 23 1 1117
spec 22 4489 4594
spec 4593 112 4595
subst 4503 4505 4483 4590 4596
+ 1 127
= 4450 4598
= 4449 1
+ 4473 225
+ 51 4601
* 13 4602
+ 5 17
+ 4492 442
+ 51 4605
* 4604 4606
= 4607 1
+ 4474 4475
+ 1 4609
+ 4610 4487
+ 4493 4494
+ 5 4612
+ 4613 4498
= 4614 1
+ 4609 4487
+ 1 4616
+ 4612 4498
+ 5 4618
= 4619 8
+ 4612 1
+ 4493 4521
= 4621 4622
spec 4583 4475 4584
spec 4623 4487 4624
refl 4617
law 4626
subst 4620 4616 4489 4625 4627
+ 4613 1
+ 5 4621
= 4629 4630
spec 22 4609 4594
spec 4631 4487 4632
subst 4615 4617 4490 4628 4633
* 1 4602
* 5 4602
+ 4635 4636
* 5 4606
* 17 4606
+ 4638 4639
= 4640 1
+ 4610 4636
+ 4613 4639
= 4643 4629
= 4639 1
* 5 51
* 5 4601
+ 4646 4647
* 17 51
* 17 4605
+ 4649 4650
= 4651 1
+ 5 4647
+ 17 4650
= 4654 25
+ 4492 1
* 17 4656
+ 4495 70
= 4657 4658
* 112 8
+ 148 570
= 4660 4661
all 4662
spec 74 5 1117
spec 4663 4473 4664
spec 4659 225 4665
refl 4653
law 4667
subst 4655 4647 4486 4666 4668
+ 1 4650
= 4651 4670
spec 53 5 1117
refl 4648
law 4673
subst 4671 4646 5 4672 4674
subst 4652 4653 4487 4669 4675
* 17 413
+ 4649 70
= 4677 4678
spec 4663 51 4664
spec 4679 4601 4680
subst 4645 4648 4487 4676 4681
refl 4642
law 4683
subst 4644 4636 4487 4682 4684
+ 1 4639
= 4640 4686
= 4638 1
* 1 4601
+ 52 4689
* 5 4605
+ 4646 4691
= 4692 1
+ 1 4689
+ 5 4691
= 4695 8
* 5 4656
+ 4493 59
= 4697 4698
spec 74 1 1117
spec 73 4473 4700
spec 4699 225 4701
refl 4694
law 4703
subst 4696 4689 4609 4702 4704
+ 1 4691
= 4692 4706
spec 53 1 1117
refl 4690
law 4709
subst 4707 52 1 4708 4710
subst 4693 4694 4610 4705 4711
* 5 413
+ 4646 59
= 4713 4714
spec 73 51 4700
spec 4715 4601 4716
subst 4688 4690 4610 4712 4717
refl 4637
law 4719
subst 4687 4635 4610 4718 4720
subst 4641 4642 4611 4685 4721
* 4604 1
+ 59 70
= 4723 4724
spec 80 1 1117
spec 79 5 4726
spec 4725 4602 4727
subst 4608 4637 4611 4722 4728
subst 4608 4611 4490 4634 4729
* 13 3355
* 4604 3390
= 4732 4723
= 3390 1
+ 4601 51
+ 4605 51
= 4736 1
+ 51 225
+ 4473 4738
+ 4492 413
+ 51 4656
= 4740 4741
+ 4533 8
+ 4533 1
+ 5 4744
= 4743 4745
all 4746
spec 34 4473 1117
spec 4747 51 4748
spec 4742 225 4749
+ 225 51
+ 4473 4751
+ 442 51
+ 4492 4753
= 4754 4656
+ 1 442
= 2783 4756
spec 15 225 1117
spec 4757 51 4758
refl 4752
law 4760
subst 4755 4751 4738 4759 4761
+ 4605 1
+ 4492 2783
= 4763 4764
+ 4533 5
+ 4766 1
= 4767 4743
all 4768
spec 23 4473 1117
spec 4769 225 4770
spec 4765 51 4771
subst 4737 4752 4739 4762 4772
subst 4737 4739 4602 4750 4773
s 4601
= 1 4736
+ 4601 0
s 4777
+ 4605 0
s 4779
= 4780 193
add0 4601
law 4782
refl 4778
law 4784
subst 4781 4777 4601 4783 4785
addS 4601 0
law 4787
subst 4737 4778 4775 4786 4788
refl 4735
law 4790
subst 4776 4735 4775 4789 4791
= 3390 193
= 3389 1
+ 51 127
* 4795 225
* 4738 442
= 4797 1
+ 225 4473
spec 4757 4473 4758
+ 4112 4473
* 51 442
+ 4802 4492
+ 1 4492
= 4803 4804
spec 56 225 1117
refl 4801
law 4807
subst 4805 4112 225 4806 4808
* 4738 1
* 225 1
+ 55 4811
= 4810 4812
spec 1173 127 1174
spec 4813 225 4814
subst 4798 4801 4799 4809 4815
subst 4798 4799 4601 4800 4816
* 1 442
= 3389 4818
= 226 1
+ 127 51
+ 1 225
= 2771 4822
spec 15 127 1117
spec 4823 51 4824
= 1 4751
= 4751 1
+ 127 0
s 4828
+ 225 0
s 4830
= 4831 193
add0 127
law 4833
refl 4829
law 4835
subst 4832 4828 127 4834 4836
addS 127 0
law 4838
subst 4827 4829 223 4837 4839
refl 4821
law 4841
subst 4826 4821 223 4840 4842
subst 4820 4821 4795 4825 4843
refl 3354
law 4845
subst 4819 223 4795 4844 4846
subst 4794 4796 4601 4817 4847
refl 3355
law 4849
subst 4793 3354 4601 4848 4850
subst 4734 4775 4735 4792 4851
subst 4734 4735 4602 4774 4852
refl 4731
law 4854
subst 4733 3355 4602 4853 4855
= 4449 3395
spec 3951 1 3952
refl 4445
law 4859
subst 4857 8 13 4858 4860
subst 4600 4731 4603 4856 4861
subst 4600 4603 4490 4730 4862
refl 4446
law 4864
subst 4599 4445 4490 4863 4865
subst 4485 4491 4483 4597 4866
subst 4484 4446 4483 4867 4865
+ 4480 4610
+ 4496 127
+ 4495 4870
+ 17 4871
+ 4872 4613
= 4873 1
+ 4475 4479
+ 4474 4875
+ 1 4876
+ 5 4877
+ 4494 4871
+ 4493 4879
+ 5 4880
+ 17 4881
= 4882 1
+ 5 4876
+ 1 4884
+ 17 4880
+ 5 4886
= 4887 8
= 4886 1
+ 5 4875
+ 4474 4890
+ 17 4879
+ 4493 4892
= 4893 4514
+ 17 4521
+ 4494 25
= 4895 4896
+ 5 113
= 4549 4898
all 4899
spec 34 5 1117
spec 4900 4475 4901
spec 4897 4479 4902
refl 4891
law 4904
subst 4894 4890 4481 4903 4905
+ 17 4514
+ 4493 25
= 4907 4908
spec 4900 4474 4901
spec 4909 4875 4910
subst 4889 4891 4482 4906 4911
refl 4885
law 4913
subst 4888 4884 4482 4912 4914
spec 4900 1 4901
spec 32 4876 4916
subst 4883 4885 4483 4915 4917
+ 4479 4610
+ 5 4919
+ 4871 4613
+ 17 4921
= 4922 25
= 4921 1
+ 4475 4478
+ 4474 4925
+ 1 4926
+ 4476 4927
+ 4494 4870
+ 4493 4929
+ 5 4930
+ 4495 4931
= 4932 1
+ 4476 4926
+ 1 4934
+ 4495 4930
+ 5 4936
= 4937 8
= 4936 1
+ 4476 4925
+ 4474 4940
+ 4495 4929
+ 4493 4942
= 4943 4514
+ 4495 4521
+ 4495 1
+ 4494 4946
= 4945 4947
+ 4534 1
+ 5 4949
= 4537 4950
all 4951
spec 34 4476 1117
spec 4952 4475 4953
spec 4948 4478 4954
refl 4941
law 4956
subst 4944 4940 4875 4955 4957
+ 4495 4514
+ 4493 4946
= 4959 4960
spec 4952 4474 4953
spec 4961 4925 4962
subst 4939 4941 4876 4958 4963
refl 4935
law 4965
subst 4938 4934 4876 4964 4966
+ 4495 8
+ 5 4946
= 4968 4969
spec 4952 1 4953
spec 4970 4926 4971
subst 4933 4935 4877 4967 4972
+ 4478 4610
+ 4476 4974
+ 4870 4613
+ 4495 4976
= 4977 4946
= 4976 1
+ 4475 112
+ 4474 4980
+ 1 4981
+ 4477 4982
+ 4494 127
+ 4493 4984
+ 5 4985
+ 4496 4986
= 4987 1
+ 4477 4981
+ 1 4989
+ 4496 4985
+ 5 4991
= 4992 8
= 4991 1
+ 4477 4980
+ 4474 4995
+ 4496 4984
+ 4493 4997
= 4998 4514
+ 4496 4521
+ 4494 4530
= 5000 5001
* 112 479
+ 5003 8
+ 5003 1
+ 5 5005
= 5004 5006
all 5007
spec 34 4477 1117
spec 5008 4475 5009
spec 5002 112 5010
refl 4996
law 5012
subst 4999 4995 4925 5011 5013
+ 4496 4514
+ 4493 4530
= 5015 5016
spec 5008 4474 5009
spec 5017 4980 5018
subst 4994 4996 4926 5014 5019
refl 4990
law 5021
subst 4993 4989 4926 5020 5022
+ 4496 8
+ 5 4530
= 5024 5025
spec 5008 1 5009
spec 5026 4981 5027
subst 4988 4990 4927 5023 5028
+ 112 4610
+ 4477 5030
+ 127 4613
+ 4496 5032
= 5033 4530
= 5032 1
+ 112 4609
+ 1 5036
+ 127 4612
+ 5 5038
= 5039 8
= 5038 1
+ 112 4475
+ 4474 5042
+ 127 4494
+ 4493 5044
= 5045 4514
= 128 4598
spec 15 112 1117
spec 5047 4475 5048
refl 5043
law 5050
subst 5046 5042 4980 5049 5051
+ 127 4514
+ 4493 128
= 5053 5054
+ 225 8
+ 5 2771
= 5056 5057
all 5058
spec 34 112 1117
spec 5059 4474 5060
spec 5055 4475 5061
subst 5041 5043 4981 5052 5062
refl 5037
law 5064
subst 5040 5036 4981 5063 5065
+ 127 8
+ 5 128
= 5067 5068
spec 5059 1 5060
spec 5069 4609 5070
subst 5035 5037 4982 5066 5071
refl 5031
law 5073
subst 5034 5030 4982 5072 5074
+ 4870 1
+ 4496 128
= 5076 5077
+ 5003 5
+ 5079 1
= 5080 5004
all 5081
spec 23 4477 1117
spec 5082 112 5083
spec 5078 4610 5084
subst 4979 5031 4983 5075 5085
subst 4979 4983 4927 5029 5086
refl 4975
law 5088
subst 4978 4974 4927 5087 5089
+ 4871 1
+ 4495 5076
= 5091 5092
spec 4539 4478 4540
spec 5093 4610 5094
subst 4924 4975 4928 5090 5095
subst 4924 4928 4877 4973 5096
refl 4920
law 5098
subst 4923 4919 4877 5097 5099
+ 4872 1
+ 17 5091
= 5101 5102
spec 4551 4479 4552
spec 5103 4610 5104
subst 4874 4920 4878 5100 5105
subst 4874 4878 4483 4918 5106
+ 4480 4209
+ 4872 4463
= 5109 5101
= 4463 1
* 4602 1
* 4606 5
= 5113 1
* 4601 1
+ 55 5115
* 4605 5
+ 343 5117
= 5118 1
+ 1 5115
+ 5 5117
= 5121 8
= 5117 1
* 4473 1
+ 5124 4811
* 4492 5
* 442 5
+ 5126 5127
= 5128 1
+ 4474 4811
+ 4493 5127
= 5131 4514
* 442 1
= 5133 4818
spec 66 225 1117
spec 5134 1 5135
refl 5130
law 5137
subst 5132 4811 4475 5136 5138
+ 1 5127
= 5128 5140
= 5126 1
* 127 4475
* 225 4494
= 5144 1
* 1 127
* 5146 225
* 4477 1
* 5 4811
= 5148 5149
spec 86 1 1117
spec 85 127 5151
spec 5150 225 5152
* 127 1
* 5154 225
* 225 5
* 5156 442
= 5157 4818
= 4811 4475
spec 66 127 1117
spec 5159 1 5160
refl 5155
law 5162
subst 5158 5154 5146 5161 5163
= 1 5157
* 5156 1
* 225 59
= 5166 5167
* 5127 1
* 442 59
= 5169 5170
all 5171
spec 86 127 1117
spec 5172 1 5173
spec 5168 225 5174
subst 5165 5155 5143 5175 5163
subst 5145 5155 5147 5164 5176
subst 5145 5147 4474 5153 5177
* 127 4811
* 225 5127
= 5180 4811
refl 5179
law 5182
subst 5181 4811 4475 5136 5183
* 4492 1
* 225 5133
= 5185 5186
spec 5172 225 5173
spec 5187 1 5188
subst 5142 5179 5143 5184 5189
subst 5142 5143 4474 5178 5190
refl 5125
law 5192
subst 5141 5124 4474 5191 5193
subst 5129 5130 4609 5139 5194
* 4605 1
+ 5185 5133
= 5196 5197
* 4766 1
* 4533 1
+ 5200 59
= 5199 5201
all 5202
spec 80 4473 1117
spec 5203 225 5204
spec 5198 1 5205
subst 5123 5125 4609 5195 5206
refl 5120
law 5208
subst 5122 5115 4609 5207 5209
+ 1 5117
= 5118 5211
spec 56 1 1117
refl 5116
law 5214
subst 5212 55 1 5213 5215
subst 5119 5120 4610 5210 5216
* 4606 1
+ 55 5196
= 5218 5219
spec 1173 4601 1174
spec 5220 1 5221
subst 5114 5116 4610 5217 5222
= 4463 64
subst 5224 3355 4602 4853 4466
subst 5111 5112 4610 5223 5225
refl 5108
law 5227
subst 5110 4209 4610 5226 5228
+ 1 4463
= 4471 5230
= 4459 1
= 4459 4598
= 4458 1
= 4458 70
refl 4452
law 5236
subst 5235 3355 4602 4853 5237
subst 5234 4636 4487 4682 5238
refl 4453
law 5240
subst 5233 4452 4487 5239 5241
subst 5232 4517 4480 4555 5242
+ 4453 4209
refl 5244
law 5245
subst 5231 4453 4480 5243 5246
subst 4472 5108 4869 5229 5247
subst 4472 4869 4483 5107 5248
subst 4472 4483 4446 4868 5249
subst 4461 4209 17 4470 5250
subst 4451 4453 442 4457 5251
mp 4447 4448 5252
intro 5253
mp 4444 1117 5254
intro 5255
gen 5256
mp 4438 1117 5257
intro 5258
dne 5259
mp 4435 1117 5260
intro 5261
gen 5262
mp 317 4430 5263
intro 5264
dne 5265
mp 737 4424 5266
intro 5267
intro 5268
intro 5269
gen 5270
gen 5271
gen 5272
gen 5273
gen 5274
mp 747 4417 5275
intro 5276
* 127 112
+ 5278 17
* 847 5279
+ 112 5280
= 5281 1
* 5 112
* 1 5283
* 17 112
* 1 5285
* 112 112
* 17 5287
* 1 5288
+ 17 5285
+ 5 5290
+ 5289 5291
+ 5286 5292
+ 5284 5293
+ 64 5294
* 5 5279
+ 5296 112
* 5297 223
+ 5298 17
= 1 5299
= 5299 1
+ 5289 5290
+ 5286 5302
+ 5284 5303
+ 64 5304
+ 5305 5
* 5 17
* 17 127
* 5 5308
* 112 127
* 5 5310
* 127 127
* 112 5312
* 5 5313
+ 112 5310
+ 5314 5315
+ 5311 5316
+ 5309 5317
+ 5307 5318
+ 5319 17
= 5320 1
+ 5304 5
+ 64 5322
+ 5318 17
+ 5307 5324
+ 5307 1
= 5325 5326
= 5324 1
+ 5303 5
+ 5284 5329
+ 5317 17
+ 5309 5331
+ 5309 1
= 5332 5333
= 5331 1
+ 5302 5
+ 5286 5336
+ 5316 17
+ 5311 5338
+ 5311 1
= 5339 5340
= 5338 1
+ 5290 5
+ 5289 5343
+ 5315 17
+ 5314 5345
+ 5314 1
= 5346 5347
= 5345 1
+ 5 5285
+ 17 5350
+ 112 25
+ 17 113
= 5352 5353
all 5069
spec 34 17 1117
spec 5355 5 5356
spec 5354 5285 5357
+ 5285 5
+ 17 5359
+ 5310 17
+ 112 5361
= 5362 113
+ 5310 1
+ 1 5310
= 5364 5365
spec 15 5285 1117
spec 5366 5 5367
refl 5360
law 5369
subst 5363 5359 5350 5368 5370
+ 5315 1
+ 112 5364
= 5372 5373
+ 2861 1
= 5375 5067
all 5376
spec 23 17 1117
spec 5377 5285 5378
spec 5374 5 5379
subst 5349 5360 5351 5371 5380
subst 5349 5351 5291 5358 5381
refl 5344
law 5383
subst 5348 5343 5291 5382 5384
+ 5316 1
+ 5314 5372
= 5386 5387
* 225 225
* 127 5389
* 17 5390
+ 5391 5
+ 5392 1
+ 5391 8
= 5393 5394
all 5395
spec 23 5289 1117
spec 5396 5290 5397
spec 5388 5 5398
subst 5342 5344 5292 5385 5399
refl 5337
law 5401
subst 5341 5336 5292 5400 5402
+ 5317 1
+ 5311 5386
= 5404 5405
* 17 4473
+ 5407 5
+ 5408 1
+ 5407 8
= 5409 5410
all 5411
spec 23 5286 1117
spec 5412 5302 5413
spec 5406 5 5414
subst 5335 5337 5293 5403 5415
refl 5330
law 5417
subst 5334 5329 5293 5416 5418
+ 5318 1
+ 5309 5404
= 5420 5421
* 112 225
* 17 5423
+ 5424 5
+ 5425 1
+ 5424 8
= 5426 5427
all 5428
spec 23 5284 1117
spec 5429 5303 5430
spec 5422 5 5431
subst 5328 5330 5294 5419 5432
refl 5323
law 5434
subst 5327 5322 5294 5433 5435
+ 5319 1
+ 5307 5420
= 5437 5438
+ 5359 1
+ 5285 8
= 5440 5441
all 5442
spec 23 64 1117
spec 5443 5304 5444
spec 5439 5 5445
subst 5321 5323 5295 5436 5446
= 5299 42
= 5298 1
+ 5286 17
+ 64 5450
+ 51 112
* 5451 5452
+ 5311 112
+ 5307 5454
* 5455 4795
= 5456 1
+ 64 5284
+ 5458 5303
+ 5307 5309
+ 5460 1
+ 5307 5333
= 5461 5462
spec 5443 5284 5444
spec 5463 5303 5464
* 64 5452
* 5450 5452
+ 5466 5467
* 5307 4795
* 5454 4795
+ 5469 5470
= 5471 1
+ 5458 5467
+ 5460 5470
= 5474 5461
= 5470 1
+ 5286 5289
+ 5477 5290
+ 5311 5314
+ 5479 1
+ 5311 5347
= 5480 5481
spec 5412 5289 5413
spec 5482 5290 5483
* 5286 5452
* 17 5452
+ 5485 5486
* 5311 4795
* 112 4795
+ 5488 5489
= 5490 1
+ 5477 5486
+ 5479 5489
= 5493 5480
= 5489 1
+ 4649 5285
* 112 51
+ 5497 5310
= 5498 5365
spec 53 17 1117
refl 5496
law 5501
subst 5499 4649 17 5500 5502
* 112 413
+ 5497 570
= 5504 5505
* 127 8
* 127 5
+ 5508 5154
= 5507 5509
all 5510
spec 74 17 1117
spec 5511 51 5512
spec 5506 112 5513
subst 5495 5496 5290 5503 5514
refl 5492
law 5516
subst 5494 5486 5290 5515 5517
+ 1 5489
= 5490 5519
= 5488 1
* 5286 51
* 5286 112
+ 5522 5523
* 5311 51
* 5311 127
+ 5525 5526
= 5527 1
+ 5286 5523
+ 5311 5526
= 5530 5340
= 5526 1
* 5285 112
* 1 5533
* 5310 127
* 5 5535
= 5536 59
* 5310 1
* 112 5154
= 5538 5539
* 5508 1
* 127 59
= 5541 5542
all 5543
spec 86 17 1117
spec 5544 112 5545
spec 5540 112 5546
refl 5534
law 5548
subst 5537 5533 5288 5547 5549
* 5311 1
* 5 5538
= 5551 5552
spec 85 5285 5151
spec 5553 112 5554
subst 5532 5534 5289 5550 5555
refl 5529
law 5557
subst 5531 5523 5289 5556 5558
+ 1 5526
= 5527 5560
spec 53 5286 1117
refl 5524
law 5563
subst 5561 5522 5286 5562 5564
subst 5528 5529 5477 5559 5565
* 5311 413
+ 5525 5551
= 5567 5568
* 5407 8
* 5407 5
* 5407 1
+ 5571 5572
= 5570 5573
all 5574
spec 74 5286 1117
spec 5575 51 5576
spec 5569 112 5577
subst 5521 5524 5477 5566 5578
refl 5487
law 5580
subst 5520 5485 5477 5579 5581
subst 5491 5492 5478 5518 5582
* 5454 1
+ 5551 570
= 5584 5585
* 5408 1
+ 5572 59
= 5587 5588
all 5589
spec 80 5286 1117
spec 5590 17 5591
spec 5586 5452 5592
subst 5476 5487 5478 5583 5593
subst 5476 5478 5303 5484 5594
refl 5473
law 5596
subst 5475 5467 5303 5595 5597
+ 1 5470
= 5471 5599
= 5469 1
* 64 51
* 64 112
+ 5602 5603
* 5307 51
* 5307 127
+ 5605 5606
= 5607 1
+ 64 5603
+ 5307 5606
= 5610 5326
* 5307 1
* 5 70
= 5612 5613
spec 85 5 5151
spec 5614 112 5615
refl 5609
law 5617
subst 5611 5603 5284 5616 5618
+ 1 5606
= 5607 5620
spec 53 64 1117
refl 5604
law 5623
subst 5621 5602 64 5622 5624
subst 5608 5609 5458 5619 5625
* 5307 413
+ 5605 5612
= 5627 5628
* 5285 8
* 5285 5
* 5285 1
+ 5631 5632
= 5630 5633
all 5634
spec 74 64 1117
spec 5635 51 5636
spec 5629 112 5637
subst 5601 5604 5458 5626 5638
refl 5468
law 5640
subst 5600 5466 5458 5639 5641
subst 5472 5473 5459 5598 5642
* 5455 1
+ 5612 5584
= 5644 5645
* 5359 1
+ 5632 59
= 5647 5648
all 5649
spec 80 64 1117
spec 5650 5450 5651
spec 5646 5452 5652
subst 5457 5468 5459 5643 5653
subst 5457 5459 5305 5465 5654
* 5451 246
* 5455 223
= 5657 5644
= 223 1
+ 112 51
spec 5047 51 5048
= 1 4821
= 4821 1
+ 112 0
s 5664
= 4829 193
add0 112
law 5667
refl 5665
law 5669
subst 5666 5664 112 5668 5670
addS 112 0
law 5672
subst 5663 5665 246 5671 5673
refl 5660
law 5675
subst 5662 5660 246 5674 5676
subst 5659 5660 5452 5661 5677
refl 5656
law 5679
subst 5658 246 5452 5678 5680
* 1 223
= 5298 5682
= 5297 1
+ 64 5286
+ 5685 17
+ 5307 5311
+ 5687 1
+ 5307 5340
= 5688 5689
spec 5443 5286 5444
spec 5690 17 5691
= 5297 3063
= 5296 1
* 1 5350
* 5 25
+ 5307 59
= 5696 5697
spec 73 5 4700
spec 5698 5285 5699
= 5296 59
= 5279 1
= 5279 42
= 5154 5146
spec 66 112 1117
spec 5704 17 5705
refl 716
law 5707
subst 5703 626 5285 5706 5708
subst 5702 5359 5350 5368 5709
refl 719
law 5711
subst 5701 716 5350 5710 5712
subst 5694 5695 5685 5700 5713
refl 720
law 5715
subst 5693 719 5685 5714 5716
subst 5684 5686 5451 5692 5717
refl 721
law 5719
subst 5683 720 5451 5718 5720
subst 5449 5656 5453 5681 5721
subst 5449 5453 5305 5655 5722
refl 722
law 5724
subst 5448 721 5305 5723 5725
subst 5301 5306 5295 5447 5726
subst 5300 722 5295 5727 5725
+ 5289 5350
+ 5286 5729
+ 5284 5730
+ 64 5731
+ 17 5732
+ 17 5310
+ 5314 5734
+ 5311 5735
+ 5309 5736
+ 5307 5737
+ 112 5738
= 5739 1
+ 17 5731
+ 64 5741
+ 112 5737
+ 5307 5743
= 5744 5326
= 5743 1
+ 17 5730
+ 5284 5747
+ 112 5736
+ 5309 5749
= 5750 5333
= 5749 1
+ 17 5729
+ 5286 5753
+ 112 5735
+ 5311 5755
= 5756 5340
= 5755 1
+ 5289 5351
+ 112 5734
+ 5314 5760
= 5761 5347
refl 5759
law 5763
subst 5762 5351 5291 5358 5764
+ 112 5347
+ 5314 113
= 5766 5767
spec 5355 5289 5356
spec 5768 5350 5769
subst 5758 5759 5292 5765 5770
refl 5754
law 5772
subst 5757 5753 5292 5771 5773
+ 112 5340
+ 5311 113
= 5775 5776
spec 5355 5286 5356
spec 5777 5729 5778
subst 5752 5754 5293 5774 5779
refl 5748
law 5781
subst 5751 5747 5293 5780 5782
+ 112 5333
+ 5309 113
= 5784 5785
spec 5355 5284 5356
spec 5786 5730 5787
subst 5746 5748 5294 5783 5788
refl 5742
law 5790
subst 5745 5741 5294 5789 5791
+ 112 5326
+ 5307 113
= 5793 5794
spec 5355 64 5356
spec 5795 5731 5796
subst 5740 5742 5295 5792 5797
= 5281 113
= 5280 1
* 1 112
+ 1 5801
+ 51 5802
* 5803 5350
* 5 127
+ 5 5805
+ 51 5806
* 5807 5734
= 5808 1
+ 5284 5477
+ 64 5810
+ 5350 5811
+ 5309 5479
+ 5307 5813
+ 5734 5814
= 5815 1
+ 5289 5285
+ 5286 5817
+ 5284 5818
+ 64 5819
+ 5 5820
+ 5314 5310
+ 5311 5822
+ 5309 5823
+ 5307 5824
+ 17 5825
= 5826 1
+ 5 5819
+ 64 5828
+ 17 5824
+ 5307 5830
= 5831 5326
= 5830 1
+ 5 5818
+ 5284 5834
+ 17 5823
+ 5309 5836
= 5837 5333
= 5836 1
+ 5 5817
+ 5286 5840
+ 17 5822
+ 5311 5842
= 5843 5340
+ 17 5347
+ 5314 25
= 5845 5846
spec 4900 5289 4901
spec 5847 5285 5848
refl 5841
law 5850
subst 5844 5840 5729 5849 5851
+ 17 5340
+ 5311 25
= 5853 5854
spec 4900 5286 4901
spec 5855 5817 5856
subst 5839 5841 5730 5852 5857
refl 5835
law 5859
subst 5838 5834 5730 5858 5860
+ 17 5333
+ 5309 25
= 5862 5863
spec 4900 5284 4901
spec 5864 5818 5865
subst 5833 5835 5731 5861 5866
refl 5829
law 5868
subst 5832 5828 5731 5867 5869
+ 17 5326
+ 5307 25
= 5871 5872
spec 4900 64 4901
spec 5873 5819 5874
subst 5827 5829 5732 5870 5875
+ 5285 5811
+ 5 5877
+ 5310 5814
+ 17 5879
= 5880 25
= 5879 1
+ 5285 5810
+ 64 5883
+ 5310 5813
+ 5307 5885
= 5886 5326
= 5885 1
+ 5285 5477
+ 5284 5889
+ 5310 5479
+ 5309 5891
= 5892 5333
= 5891 1
+ 5285 5289
+ 5286 5895
+ 5310 5314
+ 5311 5897
= 5898 5340
spec 5366 5289 5367
refl 5896
law 5901
subst 5899 5895 5817 5900 5902
+ 5310 5340
+ 5311 5364
= 5904 5905
+ 4473 8
+ 4473 1
+ 5 5908
= 5907 5909
all 5910
spec 34 5285 1117
spec 5911 5286 5912
spec 5906 5289 5913
subst 5894 5896 5818 5903 5914
refl 5890
law 5916
subst 5893 5889 5818 5915 5917
+ 5310 5333
+ 5309 5364
= 5919 5920
spec 5911 5284 5912
spec 5921 5477 5922
subst 5888 5890 5819 5918 5923
refl 5884
law 5925
subst 5887 5883 5819 5924 5926
+ 5310 5326
+ 5307 5364
= 5928 5929
spec 5911 64 5912
spec 5930 5810 5931
subst 5882 5884 5820 5927 5932
refl 5878
law 5934
subst 5881 5877 5820 5933 5935
+ 5734 1
+ 17 5364
= 5937 5938
spec 4551 5285 4552
spec 5939 5811 5940
subst 5816 5878 5821 5936 5941
subst 5816 5821 5732 5876 5942
* 51 5350
* 5802 5350
+ 5944 5945
* 51 5734
* 5806 5734
+ 5947 5948
= 5949 1
+ 5350 5945
+ 5734 5948
= 5952 5937
= 5948 1
+ 5284 5289
+ 5685 5955
+ 5309 5314
+ 5687 5957
= 5958 1
+ 5286 5955
+ 64 5960
+ 5311 5957
+ 5307 5962
= 5963 5326
+ 5311 5333
+ 5309 5340
= 5965 5966
+ 5407 1
+ 5 5968
= 5410 5969
all 5970
spec 34 5286 1117
spec 5971 5284 5972
spec 5967 5289 5973
refl 5961
law 5975
subst 5964 5960 5810 5974 5976
spec 5690 5955 5691
subst 5959 5961 5811 5977 5978
* 5801 5350
+ 5695 5980
* 5 5734
* 5805 5734
+ 5982 5983
= 5984 1
+ 5685 5980
+ 5687 5983
= 5987 5688
= 5983 1
* 5801 5
* 5801 5285
+ 5990 5991
* 5805 17
* 5805 5310
+ 5993 5994
= 5995 1
+ 5284 5991
+ 5309 5994
= 5998 5333
= 5994 1
* 112 5285
* 1 6001
* 127 5310
* 5 6003
= 6004 59
= 6003 1
* 626 112
* 5278 127
= 6008 5146
refl 6007
law 6010
subst 6009 626 5285 5706 6011
= 1 6008
* 5278 1
* 127 570
= 6014 6015
all 5168
spec 86 112 1117
spec 6017 17 6018
spec 6016 112 6019
subst 6013 6007 6001 6020 6011
subst 6006 6007 5533 6012 6021
subst 6006 5533 5288 5547 6022
refl 6002
law 6024
subst 6005 6001 5288 6023 6025
* 5805 1
* 5 5154
= 6027 6028
spec 85 112 5151
spec 6029 5285 6030
subst 6000 6002 5289 6026 6031
refl 5997
law 6033
subst 5999 5991 5289 6032 6034
+ 1 5994
= 5995 6036
= 5993 1
* 1 148
* 5 146
= 6040 59
spec 5704 5 5705
refl 6039
law 6043
subst 6041 148 5283 6042 6044
spec 6029 5 6030
subst 6038 6039 5284 6045 6046
refl 5992
law 6048
subst 6037 5990 5284 6047 6049
subst 5996 5997 5955 6035 6050
* 5805 25
+ 5993 6027
= 6052 6053
* 17 225
* 6055 8
* 6055 5
* 6055 1
+ 6057 6058
= 6056 6059
all 6060
spec 74 5801 1117
spec 6061 5 6062
spec 6054 5285 6063
subst 5989 5992 5955 6051 6064
refl 5986
law 6066
subst 5988 5980 5955 6065 6067
+ 1 5983
= 5984 6069
refl 5981
law 6071
subst 6070 5695 5685 5700 6072
subst 5985 5986 5956 6068 6073
* 5806 1
+ 59 6027
= 6075 6076
spec 79 5801 4726
spec 6077 5350 6078
subst 5954 5981 5956 6074 6079
subst 5954 5956 5811 5979 6080
refl 5951
law 6082
subst 5953 5945 5811 6081 6083
+ 1 5948
= 5949 6085
= 5947 1
* 51 5285
+ 343 6088
* 51 5310
+ 1786 6090
= 6091 1
+ 5 6088
+ 17 6090
= 6094 25
spec 56 5285 1117
refl 6093
law 6097
subst 6095 6088 5285 6096 6098
+ 1 6090
= 6091 6100
spec 56 5 1117
refl 6089
law 6103
subst 6101 343 5 6102 6104
subst 6092 6093 5350 6099 6105
* 51 25
+ 1786 55
= 6107 6108
* 51 8
+ 343 55
= 6110 6111
all 6112
spec 74 51 1117
spec 6113 5 6114
spec 6109 5285 6115
subst 6087 6089 5350 6106 6116
refl 5946
law 6118
subst 6086 5944 5350 6117 6119
subst 5950 5951 5812 6084 6120
* 5807 1
+ 55 6075
= 6122 6123
spec 1173 5802 1174
spec 6124 5350 6125
subst 5809 5946 5812 6121 6126
subst 5809 5812 5732 5943 6127
* 5803 716
* 5807 5279
= 6130 6122
refl 6129
law 6132
subst 6131 716 5350 5710 6133
* 1 5279
= 5280 6135
= 847 1
+ 5802 51
+ 5806 51
= 6139 1
+ 51 5801
+ 1 6141
+ 5 413
+ 51 8
= 6143 6144
spec 34 1 1117
spec 33 51 6146
spec 6145 5801 6147
+ 5801 51
+ 1 6149
+ 5805 51
+ 5 6151
= 6152 8
+ 5805 1
+ 1 5805
= 6154 6155
spec 15 5801 1117
spec 6156 51 6157
refl 6150
law 6159
subst 6153 6149 6141 6158 6160
+ 5806 1
+ 5 6154
= 6162 6163
spec 22 5801 4594
spec 6164 51 6165
subst 6140 6150 6142 6161 6166
subst 6140 6142 5803 6148 6167
s 5802
= 1 6139
+ 5802 0
s 6171
+ 5806 0
s 6173
= 6174 193
add0 5802
law 6176
refl 6172
law 6178
subst 6175 6171 5802 6177 6179
addS 5802 0
law 6181
subst 6140 6172 6169 6180 6182
refl 6138
law 6184
subst 6170 6138 6169 6183 6185
= 847 193
= 231 1
* 5452 1
* 4795 5
= 6190 1
+ 55 570
+ 343 5508
= 6193 1
+ 1 570
+ 5 5508
= 6196 8
spec 5704 1 5705
refl 6195
law 6199
subst 6197 570 5801 6198 6200
+ 1 5508
= 6193 6202
refl 6192
law 6204
subst 6203 55 1 5213 6205
subst 6194 6195 5802 6201 6206
* 4795 1
+ 55 5154
= 6208 6209
spec 1173 112 1174
spec 6210 1 6211
subst 6191 6192 5802 6207 6212
= 231 64
refl 251
law 6215
subst 6214 246 5452 5678 6216
subst 6188 6189 5802 6213 6217
refl 715
law 6219
subst 6187 251 5802 6218 6220
subst 6137 6169 6138 6186 6221
subst 6137 6138 5803 6168 6222
refl 717
law 6224
subst 6136 715 5803 6223 6225
subst 5800 6129 5804 6134 6226
subst 5800 5804 5732 6128 6227
refl 718
law 6229
subst 5799 717 5732 6228 6230
subst 5282 5733 5295 5798 6231
subst 5282 5295 722 5728 6232
gen 6233
gen 6234
gen 6235
gen 6236
mp 727 5277 6237
intro 6238
imp 696 3982
all 6240
imp 6241 89
all 6242
imp 6243 89
imp 204 6244
all 6245
spec 6245 1 1117
spec 92 1 1117
mp 92 6247 6248
intro 6249
imp 263 3982
all 6251
imp 6252 89
all 6253
imp 6254 89
imp 219 6255
imp 6245 6256
all 6257
= 7 0
imp 6259 89
all 6260
imp 6261 89
imp 6262 705
all 6263
imp 6264 89
all 6265
imp 6266 89
imp 97 6267
ind 6245
* 6 112
s 6270
* 6271 1
* 279 0
s 6273
= 6272 6274
imp 6275 89
all 6276
imp 6277 89
imp 6262 6278
all 6279
spec 6265 0 1117
spec 181 1 1117
imp 97 186
imp 361 6283
= 385 17
imp 6285 89
all 6286
imp 6287 89
imp 108 1435
imp 6288 6289
all 6290
spec 125 193 1117
spec 6291 0 6292
spec 6284 1 6293
mp 6262 6294 1117
spec 97 1 1117
mp 97 6295 6296
mp 180 6282 6297
intro 6298
dne 6299
intro 6300
gen 6301
mp 6280 6281 6302
intro 6303
intro 6304
mp 6268 6269 6305
spec 3914 5 3915
mp 102 6307 3917
mp 219 6308 1117
mp 204 1117 6309
= 7 223
imp 6311 89
all 6312
imp 6313 89
* 3390 17
s 6315
= 3992 6316
imp 6317 89
all 6318
imp 6319 89
imp 6314 6320
all 6321
imp 6322 89
all 6323
imp 6324 89
* 657 5
= 6326 4210
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
= 113 112
imp 6333 89
all 6334
imp 6335 89
* 771 5
= 6337 4222
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 3973 6344
imp 4148 6345
imp 3388 6346
imp 3381 6347
imp 2947 3438
imp 561 6349
all 6350
* 866 5
s 4248
= 6352 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 219 6360
imp 3519 6361
imp 6351 6362
imp 3434 6363
all 6364
= 413 479
imp 6366 89
all 6367
imp 6368 89
= 59 871
imp 6370 89
all 6371
imp 6372 89
imp 641 6373
imp 561 6374
all 6375
* 899 5
* 2627 1
s 6378
= 6377 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 219 6386
imp 652 6387
imp 6376 6388
imp 6369 6389
all 6390
all 6391
spec 673 112 1117
spec 6392 17 6393
spec 6365 17 6394
spec 6348 5 6395
mp 637 6396 1117
mp 648 6397 1117
spec 92 17 1117
mp 6336 6398 6399
mp 921 6400 1117
= 7 226
imp 6402 89
all 6403
imp 6404 89
* 4353 17
s 6406
= 4385 6407
imp 6408 89
all 6409
imp 6410 89
imp 6405 6411
all 6412
imp 6413 89
all 6414
imp 6415 89
= 7 443
imp 6417 89
all 6418
imp 6419 89
* 3663 1
* 3694 17
s 6422
= 6421 6423
imp 6424 89
all 6425
imp 6426 89
imp 6420 6427
all 6428
imp 6429 89
all 6430
imp 6431 89
* 127 6407
+ 6433 17
* 4353 6434
s 6435
= 4385 6436
imp 6437 89
all 6438
imp 6439 89
imp 6405 6440
all 6441
* 17 4210
+ 6443 1
spec 6430 6444 1117
* 899 1
= 6446 5
imp 6447 89
all 6448
imp 6449 89
s 4463
* 4046 6451
* 112 6451
+ 6453 5
* 3390 6454
s 6455
= 1 6436
* 4353 1
s 6458
* 127 6459
+ 6460 1
* 4353 6461
s 6462
* 4355 6459
= 6463 6464
* 3694 1
s 6466
* 5 6467
+ 6468 1
* 3694 6469
s 6470
* 3694 5
s 6472
* 6473 6467
= 6471 6474
all 6475
spec 684 3390 1117
spec 6476 112 6477
spec 6465 5 6478
refl 6456
law 6480
subst 6457 6456 6452 6479 6481
= 1 127
imp 6483 89
* 4355 6407
= 4385 6485
imp 6486 89
all 6487
imp 6488 89
* 3694 225
s 6490
= 6446 6491
imp 6492 89
all 6493
imp 6494 89
* 6491 5
= 6446 6496
imp 6497 89
all 6498
imp 6499 89
imp 6495 6500
= 4305 17
imp 6502 89
all 6503
imp 6504 89
= 4305 69
imp 6506 89
all 6507
imp 6508 89
imp 6505 6509
all 6510
* 193 442
s 6512
spec 581 6513 1117
spec 6511 4046 6514
spec 6501 6451 6515
= 7 225
imp 6517 89
all 6518
imp 6519 89
= 6421 6491
imp 6521 89
all 6522
imp 6523 89
imp 4382 6524
spec 6525 1 1117
spec 210 1 1117
spec 209 127 6527
spec 584 1 1117
spec 583 127 6529
mp 6405 6530 1117
mp 2779 6528 6531
mp 6484 6532 1117
mp 6520 6526 6533
mp 4389 6516 6534
mp 6489 1117 6535
intro 6536
* 3694 112
s 6538
* 6491 6539
= 6421 6540
imp 6541 89
all 6542
imp 6543 89
= 1 5
refl 1
law 6546
subst 6545 1 127 1117 6547
* 443 871
s 6549
* 6550 1
= 6551 5
imp 6552 89
all 6553
imp 6554 89
* 6451 4046
= 1 6485
* 4355 1
* 1 4355
= 6558 6559
spec 66 4046 1117
spec 6560 6451 6561
refl 6452
law 6563
subst 6557 6452 6556 6562 6564
* 2597 1
= 6566 6407
imp 6567 89
all 6568
imp 6569 89
= 6551 6539
imp 6571 89
all 6572
imp 6573 89
* 6539 5
= 6551 6575
imp 6576 89
all 6577
imp 6578 89
imp 6574 6579
* 1473 904
s 6581
* 6582 1
= 6583 17
imp 6584 89
all 6585
imp 6586 89
= 6583 69
imp 6588 89
all 6589
imp 6590 89
imp 6587 6591
all 6592
spec 581 2568 1117
spec 6593 6451 6594
spec 6580 4046 6595
* 2568 17
= 6597 6451
spec 6568 17 1117
mp 6598 6599 1117
intro 6600
mp 6570 6596 6601
subst 6555 6556 6452 6565 6602
subst 6544 127 1 6548 6603
mp 6489 1117 6604
intro 6605
mp 6484 6537 6606
intro 6607
dne 6608
subst 6450 6452 6456 6482 6609
intro 6610
gen 6611
mp 6442 6445 6612
intro 6613
mp 6432 1117 6614
intro 6615
gen 6616
mp 6329 1117 6617
intro 6618
dne 6619
mp 6416 1117 6620
intro 6621
gen 6622
mp 6332 6401 6623
intro 6624
dne 6625
mp 6325 1117 6626
intro 6627
gen 6628
mp 6243 6310 6629
intro 6630
dne 6631
intro 6632
intro 6633
gen 6634
mp 6258 6306 6635
mp 6246 6250 6636
intro 6637
intro 6638
gen 6639
gen 6640
mp 714 6239 6641
intro 6642
s 148
* 17 6644
+ 6645 5
* 112 6646
s 6647
= 6648 1
* 17 17
* 5 6650
* 1 6651
* 1 17
+ 6653 5307
+ 6652 6654
+ 51 6655
s 626
* 6657 6644
= 1 6658
= 6658 1
+ 51 5307
+ 51 6653
* 6661 6662
+ 51 5285
+ 51 5283
* 6664 6665
= 6666 1
+ 6652 5307
+ 6662 6668
* 5 5288
+ 6670 5285
+ 6665 6671
= 6672 1
+ 6653 6668
+ 51 6674
+ 5283 6671
+ 51 6676
= 6677 413
+ 6670 1
+ 5283 6679
+ 5283 1
+ 6670 6681
= 6680 6682
+ 5308 8
+ 5308 1
+ 5 6685
= 6684 6686
all 6687
spec 34 6653 1117
spec 6688 6652 6689
spec 6683 5307 6690
refl 6675
law 6692
subst 6678 6674 6655 6691 6693
+ 6665 1
+ 51 6681
= 6695 6696
+ 1169 1
= 6698 6144
all 6699
spec 23 51 1117
spec 6700 6653 6701
spec 6697 6668 6702
subst 6673 6675 6656 6694 6703
* 51 6662
* 5307 6662
+ 6705 6706
* 51 6665
* 5285 6665
+ 6708 6709
= 6710 1
+ 6662 6706
+ 6665 6709
= 6713 6695
= 6709 1
+ 5307 6652
+ 5285 1
+ 1 5285
= 6717 6718
spec 15 5307 1117
spec 6719 6652 6720
* 5307 6653
+ 5605 6722
* 5285 51
* 5285 5283
+ 6724 6725
= 6726 1
+ 5307 6722
+ 5285 6725
= 6729 6717
= 6725 1
* 1 6650
* 5 6732
* 5 5287
* 17 6734
= 6735 1
* 64 6650
spec 5614 6650 5615
* 59 6650
* 69 5287
* 1 5287
= 6740 6741
= 70 6653
spec 66 5 1117
spec 6743 1 6744
refl 6739
law 6746
subst 6742 59 64 6745 6747
= 1 6740
* 148 1
* 112 59
= 6750 6751
all 6752
spec 86 5 1117
spec 6753 1 6754
spec 84 6650 6755
subst 6749 6739 6733 6756 6747
subst 6736 6739 6737 6748 6757
subst 6736 6737 6652 6738 6758
* 17 6653
* 5 6760
* 112 5283
* 17 6762
= 6763 70
= 6762 1
* 6653 17
* 5283 1
* 5 570
= 6767 6768
spec 85 17 5151
spec 6769 17 6770
* 70 17
* 148 112
= 6773 5801
= 570 5801
spec 66 17 1117
spec 6775 1 6776
refl 6772
law 6778
subst 6774 70 6653 6777 6779
= 1 6773
spec 5544 1 5545
spec 6752 17 6782
subst 6781 6772 6760 6783 6779
subst 6765 6772 6766 6780 6784
subst 6765 6766 6732 6771 6785
refl 6761
law 6787
subst 6764 6760 6732 6786 6788
* 17 570
= 5632 6790
spec 6753 17 6754
spec 6791 6653 6792
subst 6731 6761 6733 6789 6793
subst 6731 6733 6652 6759 6794
refl 6728
law 6796
subst 6730 6722 6652 6795 6797
+ 1 6725
= 6726 6799
spec 53 5307 1117
refl 6723
law 6802
subst 6800 5605 5307 6801 6803
subst 6727 6728 6716 6798 6804
* 5285 413
+ 6724 5632
= 6806 6807
* 5310 8
* 5310 5
+ 6810 5538
= 6809 6811
all 6812
spec 74 5307 1117
spec 6813 51 6814
spec 6808 6653 6815
subst 6715 6723 6716 6805 6816
subst 6715 6716 6668 6721 6817
refl 6712
law 6819
subst 6714 6706 6668 6818 6820
+ 1 6709
= 6710 6822
= 6708 1
* 51 6653
+ 1151 6825
* 51 5283
+ 1151 6827
= 6828 1
+ 51 6825
+ 51 6827
= 6831 413
spec 56 6653 1117
refl 6830
law 6834
subst 6832 6825 6653 6833 6835
+ 1 6827
= 6828 6837
refl 6826
law 6839
subst 6838 1151 51 1156 6840
subst 6829 6830 6662 6836 6841
* 51 413
+ 1151 55
= 6843 6844
spec 6113 51 6114
spec 6845 6653 6846
subst 6824 6826 6662 6842 6847
refl 6707
law 6849
subst 6823 6705 6662 6848 6850
subst 6711 6712 6669 6821 6851
* 6664 1
+ 55 5632
= 6853 6854
spec 1173 5307 1174
spec 6855 6662 6856
subst 6667 6707 6669 6852 6857
subst 6667 6669 6656 6704 6858
* 6661 675
* 6664 6644
= 6861 6853
= 6644 1
+ 6653 51
+ 1 5283
= 6681 6865
spec 15 6653 1117
spec 6866 51 6867
s 6653
+ 5283 51
= 1 6870
= 6870 1
+ 6653 0
s 6873
+ 5283 0
s 6875
= 6876 193
add0 6653
law 6878
refl 6874
law 6880
subst 6877 6873 6653 6879 6881
addS 6653 0
law 6883
subst 6872 6874 6869 6882 6884
refl 6864
law 6886
subst 6871 6864 6869 6885 6887
= 6644 193
refl 675
law 6890
subst 6889 70 6653 6777 6891
subst 6863 6869 6864 6888 6892
subst 6863 6864 6662 6868 6893
refl 6860
law 6895
subst 6862 675 6662 6894 6896
* 1 6644
= 6658 6898
= 6657 1
+ 5307 51
spec 6719 51 6720
s 5307
+ 5285 51
= 1 6904
= 6904 1
+ 5307 0
s 6907
+ 5285 0
s 6909
= 6910 193
add0 5307
law 6912
refl 6908
law 6914
subst 6911 6907 5307 6913 6915
addS 5307 0
law 6917
subst 6906 6908 6903 6916 6918
refl 6901
law 6920
subst 6905 6901 6903 6919 6921
= 6657 193
spec 6775 5 6776
refl 680
law 6925
subst 6923 69 5307 6924 6926
subst 6900 6903 6901 6922 6927
subst 6900 6901 6661 6902 6928
refl 681
law 6930
subst 6899 680 6661 6929 6931
subst 6660 6860 6663 6897 6932
subst 6660 6663 6656 6859 6933
subst 6659 681 6656 6934 6931
+ 6655 51
+ 5283 5285
+ 6670 6937
+ 6938 51
= 6939 1
+ 51 6654
+ 6652 6941
+ 6670 413
+ 51 6679
= 6943 6944
* 17 5313
+ 6946 8
+ 6946 1
+ 5 6948
= 6947 6949
all 6950
spec 34 6652 1117
spec 6951 51 6952
spec 6945 6654 6953
+ 6654 51
+ 6652 6955
+ 6937 51
+ 6670 6957
= 6958 6679
= 6957 1
+ 6653 6661
+ 5283 413
= 6962 6696
spec 6688 51 6689
spec 6963 5307 6964
+ 6653 6901
+ 5283 6904
= 6967 6681
refl 6966
law 6969
subst 6968 6901 6661 6902 6970
+ 6937 1
+ 5283 6717
= 6972 6973
+ 5308 5
+ 6975 1
= 6976 6684
all 6977
spec 23 6653 1117
spec 6978 5307 6979
spec 6974 51 6980
subst 6960 6966 6961 6971 6981
subst 6960 6961 6941 6965 6982
refl 6956
law 6984
subst 6959 6955 6941 6983 6985
+ 6938 1
+ 6670 6972
= 6987 6988
+ 6946 5
+ 6990 1
= 6991 6947
all 6992
spec 23 6652 1117
spec 6993 6654 6994
spec 6989 51 6995
subst 6940 6956 6942 6986 6996
subst 6940 6942 6656 6954 6997
s 6655
= 1 6939
+ 6655 0
s 7001
+ 6938 0
s 7003
= 7004 193
add0 6655
law 7006
refl 7002
law 7008
subst 7005 7001 6655 7007 7009
addS 6655 0
law 7011
subst 6940 7002 6999 7010 7012
refl 6936
law 7014
subst 7000 6936 6999 7013 7015
= 6648 193
= 6647 1
* 1 5307
+ 7019 5
+ 1 7020
* 17 7021
* 5 5285
+ 7023 17
+ 5 7024
* 112 7025
= 7026 1
* 17 7020
+ 70 7028
* 112 7024
+ 148 7030
= 7031 1
+ 6653 7028
+ 5283 7030
= 7034 6681
= 7030 1
* 17 7019
+ 7037 69
* 112 7023
+ 7039 626
= 7040 1
+ 6652 69
+ 6670 626
= 7043 6679
refl 7042
law 7045
subst 7044 69 5307 6924 7046
+ 1 626
= 7040 7048
= 7039 1
* 17 5307
* 1 7051
* 5 6001
= 7053 59
= 6001 1
* 5307 17
spec 6791 17 6792
* 69 17
= 6007 5801
refl 7058
law 7060
subst 7059 69 5307 6924 7061
= 1 6007
* 626 1
* 112 70
= 7064 7065
spec 5544 5 5545
spec 7066 17 7067
subst 7063 7058 7051 7068 7061
subst 7055 7058 7056 7062 7069
subst 7055 7056 6651 7057 7070
refl 7052
law 7072
subst 7054 7051 6651 7071 7073
* 6653 5307
spec 6769 5307 6770
* 70 5307
* 148 5285
= 7078 5286
refl 7077
law 7080
subst 7079 70 6653 6777 7081
= 1 7078
spec 6752 5307 6782
subst 7083 7077 7037 7084 7081
subst 7050 7077 7075 7082 7085
subst 7050 7075 7052 7076 7086
subst 7050 7052 6652 7074 7087
refl 7038
law 7089
subst 7049 7037 6652 7088 7090
subst 7041 7042 6668 7047 7091
+ 7023 1
* 112 7093
+ 7039 570
= 7094 7095
spec 5511 7019 5512
spec 7096 5 7097
subst 7036 7038 6668 7092 7098
refl 7033
law 7100
subst 7035 7028 6668 7099 7101
+ 1 7030
= 7031 7103
refl 7029
law 7105
subst 7104 70 6653 6777 7106
subst 7032 7033 6674 7102 7107
spec 5511 1 5512
spec 4662 7020 7109
subst 7027 7029 6674 7108 7110
subst 7027 6674 6655 6691 7111
= 6647 570
= 6646 1
+ 7020 1
+ 7024 5
= 7116 1
+ 7019 13
+ 7023 8
+ 5 7093
= 7119 7120
* 17 5310
+ 7122 8
+ 7122 1
+ 5 7124
= 7123 7125
all 7126
spec 34 7019 1117
spec 7127 1 7128
spec 7121 5 7129
+ 7019 8
+ 7023 18
= 7132 7093
refl 7131
law 7134
subst 7133 8 13 4858 7135
+ 7024 1
+ 7023 25
= 7137 7138
+ 7122 5
+ 7140 1
= 7141 7123
all 7142
spec 23 7019 1117
spec 7143 5 7144
spec 7139 1 7145
subst 7117 7131 7118 7136 7146
subst 7117 7118 7021 7130 7147
= 6646 13
= 6645 1
* 5 6662
* 17 6665
= 7152 1
+ 5 7019
spec 3951 7019 3952
* 5 6653
+ 4646 7156
* 17 5283
+ 4649 7158
= 7159 1
+ 5 7156
+ 17 7158
= 7162 25
= 7158 1
* 64 17
spec 5614 17 5615
* 59 17
* 69 112
= 7168 5801
refl 7167
law 7170
subst 7169 59 64 6745 7171
= 1 7168
spec 84 17 6755
subst 7173 7167 7156 7174 7171
subst 7164 7167 7165 7172 7175
subst 7164 7165 7019 7166 7176
refl 7161
law 7178
subst 7163 7156 7019 7177 7179
+ 1 7158
= 7159 7181
refl 7157
law 7183
subst 7182 4646 5 4672 7184
subst 7160 7161 7154 7180 7185
spec 4679 6653 4680
subst 7153 7157 7154 7186 7187
subst 7153 7154 7020 7155 7188
= 6645 70
refl 676
law 7191
subst 7190 675 6662 6894 7192
subst 7150 7151 7020 7189 7193
refl 677
law 7195
subst 7149 676 7020 7194 7196
subst 7114 7115 7021 7148 7197
refl 678
law 7199
subst 7113 677 7021 7198 7200
subst 7018 7022 6655 7112 7201
refl 679
law 7203
subst 7017 678 6655 7202 7204
subst 6649 6999 6936 7016 7205
subst 6649 6936 6656 6998 7206
subst 6649 6656 681 6935 7207
gen 7208
gen 7209
gen 7210
mp 685 6643 7211
intro 7212
* 1892 5
* 2568 1
s 7215
= 7214 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
= 58 225
imp 7224 89
all 7225
spec 3387 193 1117
spec 417 1 1117
mp 417 7227 7228
= 113 127
imp 7230 89
all 7231
imp 7232 89
imp 817 186
imp 3261 7234
spec 6291 17 6292
spec 7235 112 7236
+ 193 5
= 7238 17
spec 694 5 1117
+ 6 17
= 7241 1
+ 51 13
+ 168 5
= 1 7244
= 7244 1
+ 51 17
+ 7247 5
= 7248 1
+ 51 18
= 7250 413
refl 6144
law 7252
subst 7251 8 13 4858 7253
+ 7247 1
+ 51 25
= 7255 7256
spec 6700 5 6701
spec 7257 1 7258
subst 7249 6144 7243 7254 7259
= 7244 13
= 168 1
+ 5 51
spec 3951 51 3952
+ 17 51
= 1 7265
= 7265 1
+ 5 0
s 7268
+ 17 0
s 7270
= 7271 193
add0 5
law 7273
refl 7269
law 7275
subst 7272 7268 5 7274 7276
addS 5 0
law 7278
subst 7267 7269 6 7277 7279
refl 7263
law 7281
subst 7266 7263 6 7280 7282
subst 7262 7263 1169 7264 7283
refl 7
law 7285
subst 7261 6 1169 7284 7286
subst 7246 6698 7243 7260 7287
subst 7245 7 7243 7288 7286
+ 413 5
spec 6700 1 6701
spec 6699 5 7291
= 7241 42
= 6 1
spec 15 1 1117
spec 14 51 7295
= 1 7263
= 7263 1
s 1381
= 7269 193
add0 1
law 7301
refl 7299
law 7303
subst 7300 1381 1 7302 7304
addS 1 0
law 7306
subst 7298 7299 193 7305 7307
refl 1399
law 7309
subst 7297 1399 193 7308 7310
subst 7294 1399 413 7296 7311
refl 7238
law 7313
subst 7293 193 413 7312 7314
subst 7242 7290 7243 7292 7315
subst 7242 7243 7 7289 7316
subst 7242 7 17 1117 7317
mp 7239 7240 7318
intro 7319
mp 696 7237 7320
mp 7233 7321 1117
mp 3973 7229 7322
* 3541 5
s 6566
= 7324 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
* 1892 1
* 1891 1891
* 1891 7334
s 7335
= 7333 7336
imp 7337 89
all 7338
= 413 1891
imp 7340 89
all 7341
imp 7342 89
spec 624 653 1117
= 413 231
imp 7345 89
all 7346
imp 7347 89
imp 561 7348
imp 4156 7349
spec 568 168 1117
spec 7350 225 7351
mp 4152 7352 4187
mp 3434 7353 1117
mp 7343 7344 7354
* 226 871
s 7356
* 7357 5
s 6551
= 7358 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 223 17
* 223 3540
* 7367 7368
+ 7369 5
* 3541 7370
= 7371 7325
imp 7372 89
all 7373
imp 7374 89
* 246 1891
* 1906 7376
+ 7377 1
spec 7364 7378 1117
* 1892 7378
* 2568 7377
s 7381
= 7380 7382
spec 7373 7377 1117
= 7371 1
* 1892 7377
+ 7386 7333
* 3541 7369
+ 7388 7324
= 7389 1
+ 7386 7336
* 3540 3540
* 3540 7392
s 7393
+ 7388 7394
= 7395 1
* 770 7377
s 7397
+ 7386 7398
* 2481 7369
s 7400
+ 7388 7401
= 7402 1
+ 1892 770
* 7404 7377
s 7405
+ 3541 2481
* 7407 7369
s 7408
* 1 7369
s 7410
= 7409 7411
= 1 2597
= 2597 1
+ 246 168
* 7415 442
s 7416
+ 223 246
* 7418 479
s 7419
= 7420 1
+ 1891 770
s 7422
= 1 7407
+ 3541 1
+ 3540 1
s 7426
= 7425 7427
spec 11 1891 1117
spec 7428 770 7429
refl 7404
law 7431
subst 7424 7404 7423 7430 7432
= 7420 193
* 7418 1
+ 234 251
= 7435 7436
+ 226 5
* 7438 1
* 226 1
+ 7440 59
= 7439 7441
all 7442
spec 80 246 1117
spec 7443 168 7444
spec 7437 442 7445
refl 7417
law 7447
subst 7434 7416 7422 7446 7448
subst 7421 7423 7404 7433 7449
* 1 479
s 7451
= 2597 7452
+ 246 17
s 7454
= 1 7418
addS 246 17
law 7457
refl 7415
law 7459
subst 7456 7415 7455 7458 7460
= 226 193
+ 223 112
= 1 7463
refl 7454
law 7465
subst 7464 7454 127 1117 7466
refl 223
law 7468
subst 7462 127 7454 7467 7469
subst 4820 7455 7415 7461 7470
refl 2568
law 7472
subst 7453 223 7415 7471 7473
subst 7414 7417 7404 7450 7474
subst 7413 2568 7404 7475 7473
refl 7406
law 7477
subst 7412 7404 2568 7476 7478
+ 7386 7397
s 7480
+ 7388 7400
s 7482
= 7483 193
= 1 7408
* 7407 1
* 3541 1
* 2481 1
+ 7487 7488
= 7486 7489
+ 7357 5
* 7491 1
* 7357 1
+ 7493 59
= 7492 7494
all 7495
spec 80 1892 1117
spec 7496 770 7497
spec 7490 7377 7498
refl 7405
law 7500
subst 7485 7405 7480 7499 7501
refl 7481
law 7503
subst 7484 7480 7405 7502 7504
addS 7386 7397
law 7506
subst 7403 7481 7406 7505 7507
subst 7403 7406 7382 7479 7508
+ 7388 193
= 7395 7510
= 1 7400
= 7400 1
* 168 1906
* 442 7376
* 7514 7515
* 479 7368
* 1 7517
= 7518 7393
* 246 7367
= 1 7520
= 7520 1
* 246 362
* 223 1610
= 7524 234
refl 7523
law 7526
subst 7525 362 442 1117 7527
+ 7023 5283
+ 5307 7529
+ 5 7530
= 1 7524
= 7524 1
+ 5 5307
* 5452 7534
* 4795 5290
= 7536 1
+ 7534 7529
+ 5290 1
+ 17 6717
= 7539 7540
spec 4551 5307 4552
spec 7541 7529 7542
* 51 7534
* 112 7534
+ 7544 7545
* 51 5290
* 127 5290
+ 7547 7548
= 7549 1
+ 7534 7545
+ 5290 7548
= 7552 7539
= 7548 1
+ 5283 7023
+ 1 5308
= 6685 7556
spec 15 5283 1117
spec 7557 7023 7558
* 112 5307
+ 148 7560
* 127 5285
+ 146 7562
= 7563 1
+ 5283 7560
+ 5308 7562
= 7566 6685
= 7562 1
* 5 626
* 17 5278
= 7570 70
refl 7569
law 7572
subst 7571 626 5285 5706 7573
* 5283 17
* 5308 1
* 17 5154
= 7576 7577
spec 6753 112 6754
spec 7578 17 7579
* 148 17
* 146 112
= 7582 5801
refl 7581
law 7584
subst 7583 148 5283 6042 7585
= 1 7582
* 146 1
* 127 70
= 7588 7589
spec 6017 5 6018
spec 7590 17 7591
subst 7587 7581 7560 7592 7585
subst 7568 7581 7575 7586 7593
subst 7568 7575 7569 7580 7594
subst 7568 7569 7023 7574 7595
refl 7565
law 7597
subst 7567 7560 7023 7596 7598
+ 1 7562
= 7563 7600
refl 7561
law 7602
subst 7601 148 5283 6042 7603
subst 7564 7565 7555 7599 7604
* 127 25
+ 146 5154
= 7606 7607
* 225 8
+ 5156 4811
= 7609 7610
all 7611
spec 74 112 1117
spec 7612 5 7613
spec 7608 5307 7614
subst 7554 7561 7555 7605 7615
subst 7554 7555 7529 7559 7616
refl 7551
law 7618
subst 7553 7545 7529 7617 7619
+ 1 7548
= 7549 7621
= 7547 1
* 51 5307
+ 343 7624
+ 1786 6088
= 7626 1
+ 5 7624
+ 17 6088
= 7629 25
spec 56 5307 1117
refl 7628
law 7632
subst 7630 7624 5307 7631 7633
+ 1 6088
= 7626 7635
refl 7625
law 7637
subst 7636 343 5 6102 7638
subst 7627 7628 7534 7634 7639
spec 6109 5307 6115
subst 7623 7625 7534 7640 7641
refl 7546
law 7643
subst 7622 7544 7534 7642 7644
subst 7550 7551 7538 7620 7645
spec 6210 7534 6211
subst 7537 7546 7538 7646 7647
subst 7537 7538 7531 7543 7648
* 5452 362
* 4795 1610
= 7651 6208
= 1610 1
* 7247 5
* 5452 17
= 7655 1
+ 343 69
+ 1786 626
= 7658 1
+ 5 69
+ 17 626
= 7661 25
refl 7660
law 7663
subst 7662 69 5307 6924 7664
= 7658 7048
refl 7657
law 7667
subst 7666 343 5 6102 7668
subst 7659 7660 7534 7665 7669
= 6189 6192
spec 1173 17 1174
spec 7671 5 7672
subst 7656 7657 7534 7670 7673
= 1610 6653
= 246 1
spec 3064 51 3065
= 1 5660
= 5660 1
= 5665 193
add0 17
law 7681
refl 7271
law 7683
subst 7680 7270 17 7682 7684
addS 17 0
law 7686
subst 7679 7271 168 7685 7687
refl 7265
law 7689
subst 7678 7265 168 7688 7690
subst 7676 7265 7247 7677 7691
refl 362
law 7693
subst 7675 168 7247 7692 7694
subst 7653 7654 7534 7674 7695
refl 7650
law 7697
subst 7652 362 7534 7696 7698
* 1 1610
= 7524 7700
subst 7701 246 5452 5678 7527
subst 7533 7650 7535 7699 7702
subst 7533 7535 7531 7649 7703
subst 7532 7523 7531 7704 7527
+ 5 5283
* 7247 7706
+ 17 5308
* 5452 7708
= 7709 1
+ 5307 7023
+ 7706 7711
+ 5285 7122
+ 7708 7713
= 7714 1
+ 5283 7711
+ 5 7716
+ 5308 7713
+ 17 7718
= 7719 25
= 7718 1
+ 5307 7555
+ 5308 7122
+ 5285 7723
= 7724 6717
refl 7722
law 7726
subst 7725 7555 7529 7559 7727
+ 5308 6717
+ 5285 6685
= 7729 7730
+ 5423 8
+ 5423 1
+ 5 7733
= 7732 7734
all 7735
spec 34 5283 1117
spec 7736 5307 7737
spec 7731 7023 7738
subst 7721 7722 7530 7728 7739
refl 7717
law 7741
subst 7720 7716 7530 7740 7742
+ 7708 1
+ 17 6685
= 7744 7745
spec 4551 5283 4552
spec 7746 7711 7747
subst 7715 7717 7531 7743 7748
* 51 7706
* 17 7706
+ 7750 7751
* 51 7708
* 112 7708
+ 7753 7754
= 7755 1
+ 7706 7751
+ 7708 7754
= 7758 7744
= 7754 1
+ 69 7158
* 112 5308
+ 626 7762
= 7763 1
+ 5307 7158
+ 5285 7762
= 7766 6717
= 7762 1
* 5307 112
spec 6791 112 6792
* 626 127
= 7771 5146
refl 7168
law 7773
subst 7772 69 5307 6924 7774
= 1 7771
spec 7066 112 7067
subst 7776 7168 7158 7777 7774
subst 7768 7168 7769 7775 7778
subst 7768 7769 7023 7770 7779
refl 7765
law 7781
subst 7767 7158 7023 7780 7782
+ 1 7762
= 7763 7784
refl 7761
law 7786
subst 7785 69 5307 6924 7787
subst 7764 7765 7711 7783 7788
* 112 25
+ 626 570
= 7790 7791
spec 5511 5 5512
spec 7792 5283 7793
subst 7760 7761 7711 7789 7794
refl 7757
law 7796
subst 7759 7751 7711 7795 7797
+ 1 7754
= 7755 7799
= 7753 1
+ 343 6827
* 51 5308
+ 1786 7803
= 7804 1
+ 5 6827
+ 17 7803
= 7807 25
spec 56 5283 1117
refl 7806
law 7810
subst 7808 6827 5283 7809 7811
+ 1 7803
= 7804 7813
refl 7802
law 7815
subst 7814 343 5 6102 7816
subst 7805 7806 7706 7812 7817
spec 6109 5283 6115
subst 7801 7802 7706 7818 7819
refl 7752
law 7821
subst 7800 7750 7706 7820 7822
subst 7756 7757 7712 7798 7823
spec 7671 7706 7672
subst 7710 7752 7712 7824 7825
subst 7710 7712 7531 7749 7826
* 7247 1906
* 5452 7367
= 7829 6189
= 7367 1
* 5452 5
* 4795 17
= 7833 1
+ 343 148
+ 1786 146
= 7836 1
+ 5 148
+ 17 146
= 7839 25
refl 7838
law 7841
subst 7840 148 5283 6042 7842
+ 1 146
= 7836 7844
refl 7835
law 7846
subst 7845 343 5 6102 7847
subst 7837 7838 7706 7843 7848
spec 6210 5 6211
subst 7834 7835 7706 7849 7850
= 7367 6653
refl 1906
law 7853
subst 7852 246 5452 5678 7854
subst 7831 7832 7706 7851 7855
refl 7828
law 7857
subst 7830 1906 7706 7856 7858
* 1 7367
= 7520 7860
refl 7514
law 7862
subst 7861 168 7247 7692 7863
subst 7522 7828 7707 7859 7864
subst 7522 7707 7531 7827 7865
subst 7522 7531 7523 7705 7866
subst 7522 7523 1891 7528 7867
subst 7521 7514 1891 7868 7863
* 3540 1
= 7870 7393
= 1 7517
= 7517 1
* 442 246
* 7874 1891
* 479 223
* 7876 3540
* 1 3540
= 7877 7878
* 479 1
= 7880 7451
spec 66 442 1117
spec 7881 246 7882
refl 7875
law 7884
subst 7879 7874 1891 7883 7885
= 1 7877
* 7876 1
* 479 234
= 7888 7889
* 871 5
* 7891 1
* 871 59
= 7892 7893
all 7894
spec 86 442 1117
spec 7895 246 7896
spec 7890 1891 7897
subst 7887 7875 7515 7898 7885
subst 7873 7875 7334 7886 7899
refl 7515
law 7901
subst 7872 7515 7334 7900 7902
refl 7335
law 7904
subst 7871 7334 7515 7903 7905
subst 7519 1891 7514 7869 7906
* 7367 1
* 2481 7908
* 7520 7880
= 7909 7910
* 2527 59
* 871 1
* 231 7913
= 7912 7914
all 7915
* 226 17
* 7917 59
* 487 70
= 7918 7919
all 7920
all 7921
spec 632 168 1117
spec 7922 442 7923
spec 7916 1906 7924
spec 7911 7376 7925
subst 7513 7516 7335 7907 7926
refl 7397
law 7928
subst 7512 7397 7335 7927 7929
refl 7391
law 7931
subst 7511 7335 7397 7930 7932
subst 7396 7399 7382 7509 7933
+ 7388 1
= 7389 7935
refl 7387
law 7937
subst 7936 7333 7336 1117 7938
subst 7390 7391 7382 7934 7939
+ 7369 1
* 3541 7941
+ 7388 7487
= 7942 7943
* 7357 8
+ 7358 7493
= 7945 7946
all 7947
spec 74 1892 1117
spec 7948 7377 7949
spec 7944 1 7950
subst 7385 7387 7382 7940 7951
mp 7383 7384 7952
intro 7953
mp 7375 7379 7954
intro 7955
mp 7366 1117 7956
intro 7957
gen 7958
mp 7339 7355 7959
intro 7960
dne 7961
mp 7332 1117 7962
intro 7963
gen 7964
mp 7226 7323 7965
intro 7966
dne 7967
mp 7223 1117 7968
intro 7969
gen 7970
mp 218 1117 7971
intro 7972
dne 7973
intro 7974
intro 7975
intro 7976
intro 7977
gen 7978
gen 7979
gen 7980
gen 7981
mp 674 7213 7982
intro 7983
* 5278 69
= 7985 1
* 112 83
* 112 69
* 127 7988
= 7989 1
* 112 5613
* 146 148
= 1 7992
spec 7590 70 7591
refl 628
law 7995
subst 7993 628 7991 7994 7996
= 7989 5154
= 7988 1
* 17 148
= 1 8000
= 8000 1
= 8000 70
refl 5613
law 8004
subst 8003 70 6653 6777 8005
subst 8002 7156 7019 7177 8006
subst 8001 5613 7019 8007 8005
* 17 64
= 7560 1
* 1 69
= 7569 59
refl 8011
law 8013
subst 8012 69 5307 6924 8014
* 6653 5
spec 6769 5 6770
* 70 5
= 7581 6653
refl 8018
law 8020
subst 8019 70 6653 6777 8021
= 1 7581
spec 6752 5 6782
subst 8023 8018 8009 8024 8021
subst 8010 8018 8016 8022 8025
subst 8010 8016 8011 8017 8026
subst 8010 8011 7019 8015 8027
= 7988 570
refl 83
law 8030
subst 8029 59 64 6745 8031
subst 7999 8009 7019 8028 8032
subst 7999 7019 5613 8008 8033
refl 7987
law 8035
subst 7998 83 5613 8034 8036
subst 7990 7991 628 7997 8037
spec 6016 59 6019
subst 7986 7987 628 8038 8039
gen 8040
gen 8041
gen 8042
gen 8043
mp 633 7984 8044
intro 8045
spec 615 1 1117
mp 561 8047 1117
* 17 6650
s 8049
= 514 8050
imp 8051 89
all 8052
imp 8053 89
s 59
* 6 8055
= 8056 619
spec 8052 8055 1117
s 64
* 193 8059
* 1 1
* 1 8061
s 8062
= 8060 8063
subst 2166 5 193 1117 2168
* 6 5
s 8066
* 2150 8067
= 8068 1
+ 8061 8062
+ 8061 8070
+ 8061 8071
+ 1 8072
+ 1 8073
+ 1 8074
+ 51 8075
+ 51 8076
* 193 193
* 193 8078
s 8079
* 6 6
* 6 8081
s 8082
= 1 8083
= 8083 1
+ 8076 51
+ 617 618
+ 617 8087
+ 617 8088
+ 5 8089
+ 5 8090
+ 5 8091
+ 51 8092
+ 8093 51
= 8094 1
+ 8075 51
+ 51 8096
+ 8092 51
+ 51 8098
= 8099 413
= 8098 1
+ 51 8074
+ 1 8102
spec 6145 8074 6147
+ 8074 51
+ 1 8105
+ 8091 51
+ 5 8107
= 8108 8
= 8107 1
+ 51 8073
+ 1 8111
spec 6145 8073 6147
+ 8073 51
+ 1 8114
+ 8090 51
+ 5 8116
= 8117 8
= 8116 1
+ 51 8072
+ 1 8120
spec 6145 8072 6147
+ 8072 51
+ 1 8123
+ 8089 51
+ 5 8125
= 8126 8
= 8125 1
+ 51 8071
+ 8061 8129
+ 617 413
+ 617 1
+ 51 8132
= 8131 8133
+ 6650 8
+ 6650 1
+ 5 8136
= 8135 8137
all 8138
spec 34 8061 1117
spec 8139 51 8140
spec 8134 8071 8141
+ 8071 51
+ 8061 8143
+ 8088 51
+ 617 8145
= 8146 8132
= 8145 1
+ 51 8070
+ 8061 8149
spec 8134 8070 8141
+ 8070 51
+ 8061 8152
+ 8087 51
+ 617 8154
= 8155 8132
= 8154 1
+ 51 8062
+ 8061 8158
spec 8134 8062 8141
+ 8062 51
+ 8061 8161
+ 618 51
+ 617 8163
= 8164 8132
+ 618 1
+ 1 618
= 8166 8167
spec 15 8062 1117
spec 8168 51 8169
refl 8162
law 8171
subst 8165 8161 8158 8170 8172
+ 8087 1
+ 617 8166
= 8174 8175
+ 6650 5
+ 8177 1
= 8178 8135
all 8179
spec 23 8061 1117
spec 8180 8062 8181
spec 8176 51 8182
subst 8157 8162 8159 8173 8183
subst 8157 8159 8149 8160 8184
refl 8153
law 8186
subst 8156 8152 8149 8185 8187
+ 8088 1
+ 617 8174
= 8189 8190
spec 8180 8070 8181
spec 8191 51 8192
subst 8148 8153 8150 8188 8193
subst 8148 8150 8129 8151 8194
refl 8144
law 8196
subst 8147 8143 8129 8195 8197
+ 8089 1
+ 617 8189
= 8199 8200
spec 8180 8071 8181
spec 8201 51 8202
subst 8128 8144 8130 8198 8203
subst 8128 8130 8120 8142 8204
refl 8124
law 8206
subst 8127 8123 8120 8205 8207
+ 8090 1
+ 5 8199
= 8209 8210
spec 22 8072 4594
spec 8211 51 8212
subst 8119 8124 8121 8208 8213
subst 8119 8121 8111 8122 8214
refl 8115
law 8216
subst 8118 8114 8111 8215 8217
+ 8091 1
+ 5 8209
= 8219 8220
spec 22 8073 4594
spec 8221 51 8222
subst 8110 8115 8112 8218 8223
subst 8110 8112 8102 8113 8224
refl 8106
law 8226
subst 8109 8105 8102 8225 8227
+ 8092 1
+ 5 8219
= 8229 8230
spec 22 8074 4594
spec 8231 51 8232
subst 8101 8106 8103 8228 8233
subst 8101 8103 8076 8104 8234
refl 8097
law 8236
subst 8100 8096 8076 8235 8237
+ 8093 1
+ 51 8229
= 8239 8240
spec 6700 8075 6701
spec 8241 51 8242
subst 8095 8097 8077 8238 8243
s 8076
= 1 8094
+ 8076 0
s 8247
+ 8093 0
s 8249
= 8250 193
add0 8076
law 8252
refl 8248
law 8254
subst 8251 8247 8076 8253 8255
addS 8076 0
law 8257
subst 8095 8248 8245 8256 8258
refl 8086
law 8260
subst 8246 8086 8245 8259 8261
= 8083 193
= 8082 1
+ 1 8061
+ 1 8265
+ 51 8266
* 413 8267
+ 5 617
+ 5 8269
+ 51 8270
* 1169 8271
= 8272 1
+ 1 8071
+ 8267 8274
+ 5 8088
+ 8271 8276
= 8277 1
+ 8266 8274
+ 51 8279
+ 8270 8276
+ 51 8281
= 8282 413
= 8281 1
+ 8265 8274
+ 1 8285
+ 8269 8276
+ 5 8287
= 8288 8
= 8287 1
+ 8061 8274
+ 1 8291
+ 617 8276
+ 5 8293
= 8294 8
+ 617 8
+ 5 8132
= 8296 8297
spec 8139 1 8140
spec 8298 8071 8299
refl 8292
law 8301
subst 8295 8291 8073 8300 8302
+ 8269 1
= 8304 8297
spec 22 8061 4594
spec 8305 8274 8306
subst 8290 8292 8074 8303 8307
refl 8286
law 8309
subst 8289 8285 8074 8308 8310
+ 8270 1
+ 5 8304
= 8312 8313
spec 22 8265 4594
spec 8314 8274 8315
subst 8284 8286 8075 8311 8316
refl 8280
law 8318
subst 8283 8279 8075 8317 8319
+ 8271 1
+ 51 8312
= 8321 8322
spec 6700 8266 6701
spec 8323 8274 8324
subst 8278 8280 8076 8320 8325
* 51 8267
* 1 8267
+ 8327 8328
* 51 8271
* 5 8271
+ 8330 8331
= 8332 1
+ 8267 8328
+ 8271 8331
= 8335 8321
= 8331 1
* 1 8266
+ 52 8338
* 5 8270
+ 4646 8340
= 8341 1
+ 1 8338
+ 5 8340
= 8344 8
= 8340 1
* 1 8265
+ 8061 8347
* 5 8269
+ 617 8349
= 8350 8132
* 5 8
+ 617 59
= 8352 8353
spec 73 1 4700
spec 8354 8061 8355
refl 8348
law 8357
subst 8351 8347 8070 8356 8358
spec 8354 8265 8355
subst 8346 8348 8071 8359 8360
refl 8343
law 8362
subst 8345 8338 8071 8361 8363
+ 1 8340
= 8341 8365
refl 8339
law 8367
subst 8366 52 1 4708 8368
subst 8342 8343 8274 8364 8369
spec 4715 8266 4716
subst 8337 8339 8274 8370 8371
refl 8334
law 8373
subst 8336 8328 8274 8372 8374
+ 1 8331
= 8332 8376
= 8330 1
* 51 8266
+ 1151 8379
* 51 8270
+ 1151 8381
= 8382 1
+ 51 8379
+ 51 8381
= 8385 413
= 8381 1
* 51 8265
+ 55 8388
* 51 8269
+ 343 8390
= 8391 1
+ 1 8388
+ 5 8390
= 8394 8
= 8390 1
* 51 8061
+ 55 8397
* 51 617
+ 343 8399
= 8400 1
+ 1 8397
+ 5 8399
= 8403 8
spec 56 8061 1117
refl 8402
law 8406
subst 8404 8397 8061 8405 8407
+ 1 8399
= 8400 8409
refl 8398
law 8411
subst 8410 55 1 5213 8412
subst 8401 8402 8265 8408 8413
spec 6113 1 6114
spec 6112 8061 8415
subst 8396 8398 8265 8414 8416
refl 8393
law 8418
subst 8395 8388 8265 8417 8419
+ 1 8390
= 8391 8421
refl 8389
law 8423
subst 8422 55 1 5213 8424
subst 8392 8393 8266 8420 8425
spec 6112 8265 8415
subst 8387 8389 8266 8426 8427
refl 8384
law 8429
subst 8386 8379 8266 8428 8430
+ 1 8381
= 8382 8432
refl 8380
law 8434
subst 8433 1151 51 1156 8435
subst 8383 8384 8267 8431 8436
spec 6845 8266 6846
subst 8378 8380 8267 8437 8438
refl 8329
law 8440
subst 8377 8327 8267 8439 8441
subst 8333 8334 8275 8375 8442
spec 1173 1 1174
spec 1172 8267 8444
subst 8273 8329 8275 8443 8445
subst 8273 8275 8076 8326 8446
* 413 8078
* 1169 8081
= 8449 1170
= 8081 1
* 413 413
* 1169 1169
= 8453 1
+ 413 8265
spec 6699 8265 7291
* 1 413
+ 6843 8457
* 51 1169
* 5 1169
+ 8459 8460
= 8461 1
+ 413 8457
+ 1169 8460
= 8464 6698
= 8460 1
+ 52 8061
+ 4646 617
+ 1 617
= 8468 8469
refl 8467
law 8471
subst 8470 52 1 4708 8472
spec 4715 1 4716
subst 8466 8467 8265 8473 8474
refl 8463
law 8476
subst 8465 8457 8265 8475 8477
+ 1 8460
= 8461 8479
= 8459 1
+ 1151 343
= 8482 1
+ 51 55
+ 51 343
= 8485 413
refl 8484
law 8487
subst 8486 55 1 5213 8488
+ 1 343
= 8482 8490
refl 6844
law 8492
subst 8491 1151 51 1156 8493
subst 8483 8484 413 8489 8494
spec 6845 1 6846
subst 8481 6844 413 8495 8496
refl 8458
law 8498
subst 8480 6843 413 8497 8499
subst 8462 8463 8455 8478 8500
spec 1172 413 8444
subst 8454 8458 8455 8501 8502
subst 8454 8455 8267 8456 8503
* 413 193
* 1169 6
= 8506 1170
refl 8505
law 8508
subst 8507 193 413 7312 8509
* 1 6
= 8081 8511
refl 8078
law 8513
subst 8512 193 413 7312 8514
subst 8451 8505 8452 8510 8515
subst 8451 8452 8267 8504 8516
refl 8448
law 8518
subst 8450 8078 8267 8517 8519
* 1 8081
= 8082 8521
refl 8079
law 8523
subst 8522 193 413 7312 8524
subst 8264 8448 8268 8520 8525
subst 8264 8268 8076 8447 8526
refl 8080
law 8528
subst 8263 8079 8076 8527 8529
subst 8085 8245 8086 8262 8530
subst 8085 8086 8077 8244 8531
subst 8084 8080 8077 8532 8529
+ 51 413
+ 51 8265
* 8534 8535
+ 51 1169
+ 51 8269
* 8537 8538
= 8539 1
+ 1 8274
+ 51 8541
+ 8535 8542
+ 5 8276
+ 51 8544
+ 8538 8545
= 8546 1
+ 8265 8542
+ 51 8548
+ 8269 8545
+ 51 8550
= 8551 413
= 8550 1
+ 8061 8542
+ 1 8554
+ 617 8545
+ 5 8556
= 8557 8
= 8556 1
+ 8061 8541
+ 51 8560
+ 617 8544
+ 51 8562
= 8563 413
= 8562 1
spec 8298 8274 8299
subst 8565 8292 8074 8303 8566
refl 8561
law 8568
subst 8564 8560 8074 8567 8569
spec 8134 8541 8141
subst 8559 8561 8102 8570 8571
refl 8555
law 8573
subst 8558 8554 8102 8572 8574
spec 8305 8542 8306
subst 8553 8555 8103 8575 8576
subst 8553 8103 8076 8104 8577
refl 8549
law 8579
subst 8552 8548 8076 8578 8580
+ 8538 1
+ 51 8304
= 8582 8583
spec 6700 8265 6701
spec 8584 8542 8585
subst 8547 8549 8077 8581 8586
* 51 8535
* 413 8535
+ 8588 8589
* 51 8538
* 1169 8538
+ 8591 8592
= 8593 1
+ 8535 8589
+ 8538 8592
= 8596 8582
= 8592 1
+ 1 8070
+ 8535 8599
+ 5 8087
+ 8538 8601
= 8602 1
+ 8265 8599
+ 51 8604
+ 8269 8601
+ 51 8606
= 8607 413
= 8606 1
+ 8061 8599
+ 1 8610
+ 617 8601
+ 5 8612
= 8613 8
spec 8298 8070 8299
refl 8611
law 8616
subst 8614 8610 8274 8615 8617
spec 8305 8599 8306
subst 8609 8611 8541 8618 8619
refl 8605
law 8621
subst 8608 8604 8541 8620 8622
spec 8584 8599 8585
subst 8603 8605 8542 8623 8624
* 1 8535
+ 8588 8626
* 5 8538
+ 8591 8628
= 8629 1
+ 8535 8626
+ 8538 8628
= 8632 8582
= 8628 1
+ 52 8347
+ 4646 8349
= 8636 1
+ 1 8347
+ 5 8349
= 8639 8
refl 8638
law 8641
subst 8640 8347 8070 8356 8642
+ 1 8349
= 8636 8644
refl 8635
law 8646
subst 8645 52 1 4708 8647
subst 8637 8638 8599 8643 8648
spec 4715 8265 4716
subst 8634 8635 8599 8649 8650
refl 8631
law 8652
subst 8633 8626 8599 8651 8653
+ 1 8628
= 8629 8655
= 8591 1
+ 1151 8388
+ 1151 8390
= 8659 1
+ 51 8388
+ 51 8390
= 8662 413
refl 8661
law 8664
subst 8663 8388 8265 8417 8665
= 8659 8421
refl 8658
law 8668
subst 8667 1151 51 1156 8669
subst 8660 8661 8535 8666 8670
spec 6845 8265 6846
subst 8657 8658 8535 8671 8672
refl 8627
law 8674
subst 8656 8588 8535 8673 8675
subst 8630 8631 8600 8654 8676
spec 1172 8535 8444
subst 8598 8627 8600 8677 8678
subst 8598 8600 8542 8625 8679
refl 8595
law 8681
subst 8597 8589 8542 8680 8682
+ 1 8592
= 8593 8684
refl 8590
law 8686
subst 8685 8588 8535 8673 8687
subst 8594 8595 8543 8683 8688
* 8537 1
+ 55 1170
= 8690 8691
spec 1173 413 1174
spec 8692 8535 8693
subst 8540 8590 8543 8689 8694
subst 8540 8543 8077 8587 8695
* 193 1
s 8697
* 8534 8698
* 8537 8067
= 8700 8690
= 8067 1
+ 8265 51
+ 8269 51
= 8704 1
+ 51 8061
+ 1 8706
spec 6145 8061 6147
+ 8061 51
+ 1 8709
+ 617 51
+ 5 8711
= 8712 8
= 8132 8469
spec 15 8061 1117
spec 8714 51 8715
refl 8710
law 8717
subst 8713 8709 8706 8716 8718
spec 8305 51 8306
subst 8705 8710 8707 8719 8720
subst 8705 8707 8535 8708 8721
s 8265
= 1 8704
+ 8265 0
s 8725
+ 8269 0
s 8727
= 8728 193
add0 8265
law 8730
refl 8726
law 8732
subst 8729 8725 8265 8731 8733
addS 8265 0
law 8735
subst 8705 8726 8723 8734 8736
refl 8703
law 8738
subst 8724 8703 8723 8737 8739
= 8067 193
= 8066 1
* 413 1
* 1169 5
= 8744 1
+ 55 8061
+ 343 617
= 8747 8469
refl 8746
law 8749
subst 8748 55 1 5213 8750
spec 1172 1 8444
subst 8745 8746 8265 8751 8752
= 8066 64
refl 8697
law 8755
subst 8754 193 413 7312 8756
subst 8742 8743 8265 8753 8757
refl 8698
law 8759
subst 8741 8697 8265 8758 8760
subst 8702 8723 8703 8740 8761
subst 8702 8703 8535 8722 8762
refl 8699
law 8764
subst 8701 8698 8535 8763 8765
* 1 8067
= 8068 8767
s 193
= 2150 1
+ 413 51
+ 1169 51
= 8772 1
+ 51 1399
+ 51 7263
= 8775 413
refl 8774
law 8777
subst 8776 1399 413 7296 8778
spec 6699 51 7291
subst 8773 8774 8534 8779 8780
s 413
= 1 8772
+ 413 0
s 8784
+ 1169 0
s 8786
= 8787 193
add0 413
law 8789
refl 8785
law 8791
subst 8788 8784 413 8790 8792
addS 413 0
law 8794
subst 8773 8785 8782 8793 8795
refl 8771
law 8797
subst 8783 8771 8782 8796 8798
= 2150 193
refl 8769
law 8801
subst 8800 193 413 7312 8802
subst 8770 8782 8771 8799 8803
subst 8770 8771 8534 8781 8804
* 8769 8698
refl 8806
law 8807
subst 8768 8769 8534 8805 8808
subst 8069 8699 8536 8766 8809
subst 8069 8536 8077 8696 8810
subst 8069 8077 8080 8533 8811
subst 8064 193 5 8065 8812
mp 8057 8058 8813
intro 8814
mp 8054 1117 8815
intro 8816
gen 8817
mp 196 8048 8818
intro 8819
dne 8820
intro 8821
gen 8822
mp 625 8046 8823
intro 8824
spec 198 1 1117
= 0 1
imp 8827 89
imp 561 8828
spec 189 0 1117
spec 8829 1 8830
mp 561 8831 1117
subst 6545 1 0 1117 6547
mp 8827 8832 8833
intro 8834
mp 192 8826 8835
intro 8836
gen 8837
mp 616 8825 8838
intro 8839
= 8 246
imp 8841 89
all 8842
imp 8843 89
imp 8844 600
imp 561 8845
all 8846
imp 8847 604
imp 8848 89
imp 8849 89
imp 561 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 612 8855
all 8856
= 8 0
imp 8858 89
all 8859
imp 8860 89
imp 8861 600
imp 561 8862
all 8863
imp 8864 200
imp 8865 89
imp 8866 89
imp 561 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
ind 612
= 59 168
imp 8874 89
all 8875
imp 8876 89
imp 8861 8877
imp 561 8878
all 8879
imp 102 89
imp 8880 8881
imp 8882 89
imp 8883 89
imp 417 8884
imp 8885 89
spec 8870 193 1117
mp 417 1117 7228
= 413 0
imp 8889 89
all 8890
imp 8891 89
spec 181 0 1117
imp 108 561
imp 557 8894
all 8895
spec 125 51 1117
spec 8896 1 8897
spec 8895 0 8898
mp 561 8899 1117
mp 8861 8900 1117
mp 8892 8893 8901
intro 8902
dne 8903
intro 8904
intro 8905
gen 8906
mp 8880 1117 8907
mp 102 8908 3917
intro 8909
mp 8883 8888 8910
intro 8911
mp 8886 8887 8912
intro 8913
mp 8872 8873 8914
= 8 223
imp 8916 89
all 8917
imp 8918 89
imp 8919 600
imp 561 8920
all 8921
imp 817 89
imp 8922 8923
imp 8924 89
imp 8925 89
imp 561 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
* 5 168
= 413 8932
imp 8933 89
all 8934
imp 8935 89
* 17 246
= 59 8937
imp 8938 89
all 8939
imp 8940 89
imp 8844 8941
imp 561 8942
all 8943
= 113 8932
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8944 8949
imp 8950 89
imp 8951 89
imp 8936 8952
imp 8953 89
spec 8929 8511 1117
= 413 168
imp 8956 89
all 8957
imp 8958 89
spec 568 1 1117
spec 567 6 8960
mp 561 8961 1117
spec 417 5 1117
mp 8959 8962 8963
mp 8936 1117 8964
= 1 168
imp 8966 89
= 70 112
imp 8968 89
all 8969
imp 8970 89
= 70 148
imp 8972 89
all 8973
imp 8974 89
imp 8971 8975
spec 581 1 1117
spec 580 5 8977
spec 8976 168 8978
imp 641 689
imp 561 8980
spec 8981 1 1117
mp 561 8982 1117
spec 583 17 6529
spec 209 168 6527
mp 8844 8985 1117
mp 8967 8986 1117
mp 263 8984 8987
mp 596 8983 8988
mp 600 8979 8989
mp 8941 1117 8990
intro 8991
= 64 8932
spec 8939 5 1117
= 6653 8937
subst 6545 1 168 1117 6547
* 1 246
= 251 8997
spec 66 168 1117
spec 8998 5 8999
subst 8995 168 1 8996 9000
mp 8993 8994 9001
intro 9002
mp 8941 1117 9003
intro 9004
mp 8967 8992 9005
intro 9006
dne 9007
intro 9008
intro 9009
gen 9010
mp 8944 1117 9011
= 8 8932
imp 9013 89
all 9014
imp 9015 89
spec 3056 1 3057
spec 4097 8511 9017
mp 121 9018 1117
spec 591 1 1117
spec 590 6 9020
mp 8959 9021 8963
mp 9016 9019 9022
mp 8948 9012 9023
intro 9024
mp 8951 8965 9025
intro 9026
mp 8954 8955 9027
intro 9028
intro 9029
mp 121 1117 1117
intro 9031
intro 9032
mp 605 1117 9033
intro 9034
dne 9035
mp 121 9030 9036
intro 9037
mp 603 1117 1117
intro 9039
intro 9040
mp 605 1117 9041
intro 9042
dne 9043
mp 603 9038 9044
intro 9045
mp 606 1117 1117
intro 9047
intro 9048
mp 608 1117 9049
intro 9050
dne 9051
mp 606 9046 9052
intro 9053
mp 608 1117 3239
intro 9055
dne 9056
mp 561 9054 9057
intro 9058
mp 609 9059 1117
mp 8931 1117 9060
intro 9061
gen 9062
mp 611 1117 9063
intro 9064
dne 9065
intro 9066
gen 9067
mp 8857 8915 9068
gen 9069
mp 614 8840 9070
intro 9071
+ 4649 1
= 9073 69
imp 9074 89
all 9075
imp 9076 89
= 25 4649
imp 9078 89
all 9079
imp 9080 89
= 113 5497
imp 9082 89
all 9083
imp 9084 89
+ 5497 1
= 9086 5
imp 9087 89
all 9088
imp 9089 89
imp 9090 121
imp 9085 9091
spec 4098 4646 4099
spec 9092 59 9093
= 5 4646
imp 2128 121
spec 110 5 1117
spec 9096 4646 9097
= 1 4649
refl 4646
law 9100
subst 9099 4646 5 4672 9101
mp 9095 9098 9102
mp 9081 9094 9103
= 9086 148
imp 9105 89
all 9106
imp 9107 89
imp 561 9108
imp 6336 9109
= 147 5508
imp 9111 89
all 9112
imp 9113 89
imp 108 9114
imp 4148 9115
all 9116
= 2771 112
imp 9118 89
all 9119
imp 9120 89
* 225 17
+ 9122 1
= 9123 148
imp 9124 89
all 9125
imp 9126 89
imp 108 9127
imp 9121 9128
all 9129
all 9130
spec 157 5 1117
spec 9131 5 9132
spec 9117 51 9133
spec 9110 1 9134
mp 3274 9135 3276
mp 561 9136 1117
mp 9077 9104 9137
intro 9138
gen 9139
gen 9140
mp 592 9072 9141
intro 9142
+ 7265 1
= 9144 7263
imp 9145 89
all 9146
imp 9147 89
= 5375 18
imp 9149 89
all 9150
imp 9151 89
imp 9152 4095
all 9153
spec 166 5 1117
spec 9154 1 9155
spec 164 51 9156
= 169 7263
imp 9158 89
all 9159
imp 9160 89
= 9144 168
imp 9162 89
all 9163
imp 9164 89
+ 5660 1
= 9166 246
imp 9167 89
all 9168
imp 9169 89
= 9166 5
imp 9171 89
all 9172
imp 9173 89
imp 1435 9174
imp 9170 9175
+ 4821 1
= 9177 17
imp 9178 89
all 9179
imp 9180 89
= 9177 5
imp 9182 89
all 9183
imp 9184 89
imp 108 9185
imp 9181 9186
all 9187
spec 125 7263 1117
spec 9188 6 9189
spec 9176 1399 9190
= 7263 6
imp 7267 9174
spec 110 7263 1117
spec 9193 6 9194
refl 6
law 9196
subst 8966 6 1169 7284 9197
subst 7267 1169 6 9198 7264
mp 9192 9195 9199
mp 9165 9191 9200
= 7 7263
imp 9202 89
all 9203
imp 9204 89
= 385 168
imp 9206 89
all 9207
imp 9208 89
imp 186 1435
imp 9209 9210
spec 1448 193 1449
spec 9211 1399 9212
mp 173 9213 1117
= 193 1399
imp 7294 186
spec 110 193 1117
spec 9216 1399 9217
subst 7297 1399 413 7296 7310
subst 7294 413 1399 9219 7312
mp 9215 9218 9220
mp 9205 9214 9221
mp 9161 9201 9222
mp 9148 9157 9223
intro 9224
gen 9225
gen 9226
mp 585 9143 9227
intro 9228
= 5154 626
imp 9230 89
all 9231
imp 9232 89
* 112 64
= 9234 69
spec 9231 64 1117
* 127 5307
= 9237 1
* 570 5
* 5508 17
= 9240 6653
refl 9239
law 9242
subst 9241 570 17 1117 9243
= 1 9240
spec 6017 1 6018
spec 5543 5 9246
subst 9245 9239 9234 9247 9243
subst 9238 9239 69 9244 9248
mp 9235 9236 9249
intro 9250
mp 9233 1117 9251
intro 9252
gen 9253
mp 573 1117 9254
intro 9255
dne 9256
intro 9257
gen 9258
gen 9259
gen 9260
mp 582 9229 9261
intro 9262
+ 1151 1
= 9264 69
imp 9265 89
all 9266
imp 9267 89
= 413 1151
imp 9269 89
all 9270
imp 9271 89
= 9264 5
imp 9273 89
all 9274
imp 9275 89
imp 9276 561
imp 9272 9277
spec 8896 1151 8897
spec 9278 59 9279
= 51 1151
= 51 1
imp 9282 561
spec 110 51 1117
spec 9283 1151 9284
= 1 1151
refl 1151
law 9287
subst 9286 1151 51 1156 9288
mp 9281 9285 9289
mp 9272 9280 9290
= 9264 148
imp 9292 89
all 9293
imp 9294 89
imp 561 9295
imp 751 9296
= 4167 5508
imp 9298 89
all 9299
imp 9300 89
imp 108 9301
imp 637 9302
all 9303
spec 4182 5 4183
spec 9304 51 9305
spec 9297 1 9306
mp 557 9307 1117
mp 561 9308 1117
mp 9268 9291 9309
intro 9310
intro 9311
gen 9312
gen 9313
mp 569 9263 9314
intro 9315
= 224 1486
imp 9317 89
all 9318
imp 9319 89
+ 1491 127
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
imp 1480 9329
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
= 385 1486
imp 9341 89
all 9342
imp 9343 89
+ 1491 112
= 17 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
imp 9352 89
imp 1480 9353
imp 9354 89
imp 9355 89
imp 357 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 104
imp 9340 9365
all 9366
all 9367
imp 552 9368
all 9369
= 224 344
imp 9371 89
all 9372
imp 9373 89
+ 349 127
= 17 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
imp 9382 89
imp 384 9383
imp 9384 89
imp 9385 89
imp 357 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 409 104
imp 9394 9395
all 9396
all 9397
ind 552
spec 411 1 1117
mp 409 9400 1117
subst 6545 1 51 9401 6547
spec 411 5 1117
mp 9394 9403 1117
subst 2128 51 1 9402 9404
intro 9405
intro 9406
gen 9407
gen 9408
mp 9398 9399 9409
imp 1814 381
all 9411
all 9412
= 385 2876
imp 9414 89
all 9415
imp 9416 89
+ 2881 112
= 17 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 89
imp 9413 9426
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
= 17 251
imp 9438 89
imp 9437 9439
imp 9440 89
imp 9441 89
all 9442
= 385 1525
imp 9444 89
all 9445
imp 9446 89
+ 1530 112
= 17 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9447 9453
imp 9454 89
imp 9455 89
imp 1519 9456
imp 9457 89
imp 9458 89
imp 357 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 3091 381
all 9468
all 9469
= 385 3074
imp 9471 89
all 9472
imp 9473 89
+ 3079 112
= 17 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9474 9480
imp 9481 89
imp 9482 89
imp 9470 9483
imp 9484 89
imp 9485 89
imp 357 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
= 5 234
imp 9495 89
imp 9494 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9467 9501
spec 523 17 1117
spec 9502 5 9503
mp 9340 9504 1117
= 17 234
imp 9506 89
imp 9494 9507
imp 9508 89
imp 9509 89
all 9510
= 224 1525
imp 9512 89
all 9513
imp 9514 89
+ 1530 127
= 17 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 9523 89
imp 1519 9524
imp 9525 89
imp 9526 89
imp 357 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 1591 89
imp 1639 9536
imp 9537 89
imp 9538 89
imp 357 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 1926 381
all 9548
all 9549
* 1512 5
s 9551
= 385 9552
imp 9553 89
all 9554
imp 9555 89
* 1 9552
+ 9557 112
= 17 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9556 9563
imp 9564 89
imp 9565 89
imp 9550 9566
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
= 5 7440
imp 9578 89
imp 9577 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9547 9584
spec 523 112 1117
spec 9585 5 9586
mp 9535 9587 1117
= 112 17
= 7917 1
mp 9506 1117 1117
intro 9591
intro 9592
mp 9508 1117 9593
intro 9594
dne 9595
subst 4462 17 234 9596 4469
= 7917 7440
= 224 3074
imp 9599 89
all 9600
imp 9601 89
+ 3079 127
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 9470 9611
imp 9612 89
imp 9613 89
imp 357 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
= 2874 9552
imp 9623 89
all 9624
imp 9625 89
+ 9557 225
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9626 9632
imp 9633 89
imp 9634 89
imp 9550 9635
imp 9636 89
imp 9637 89
imp 357 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9577 2128
imp 9646 9647
= 169 1949
imp 9649 89
all 9650
imp 9651 89
imp 9652 381
all 9653
all 9654
= 224 2171
imp 9656 89
all 9657
imp 9658 89
* 1 2171
+ 9660 127
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9659 9666
imp 9667 89
imp 9668 89
imp 9655 9669
imp 9670 89
imp 9671 89
imp 357 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
= 385 2171
imp 9681 89
all 9682
imp 9683 89
+ 9660 112
= 17 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
imp 9692 89
imp 9655 9693
imp 9694 89
imp 9695 89
imp 357 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 104
imp 9680 9705
all 9706
spec 9707 5 1117
spec 9648 1 9708
= 112 231
imp 9710 89
imp 9622 9711
mp 9622 1117 1117
intro 9713
intro 9714
mp 9712 1117 9715
intro 9716
dne 9717
mp 9622 9709 9718
mp 9494 1117 1117
intro 9720
intro 9721
mp 9508 1117 9722
intro 9723
dne 9724
mp 9494 9719 9725
refl 231
law 9727
subst 9598 5 1 9726 9728
subst 9590 234 17 9597 9729
mp 9710 1117 1117
intro 9731
intro 9732
mp 9712 1117 9733
intro 9734
dne 9735
subst 3747 231 17 9730 9736
mp 9589 1117 9737
intro 9738
gen 9739
mp 9511 9588 9740
intro 9741
dne 9742
mp 37 1117 9743
intro 9744
gen 9745
mp 9443 9505 9746
intro 9747
dne 9748
intro 9749
intro 9750
gen 9751
gen 9752
intro 9753
gen 9754
mp 9370 9410 9755
mp 553 9316 9756
intro 9757
imp 9443 89
= 112 234
imp 9760 89
imp 9494 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
s 7917
= 7 9767
imp 9768 89
all 9769
imp 9770 89
* 1 9767
+ 9772 5
= 112 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9771 9778
imp 9779 89
imp 9780 89
all 9781
imp 1720 89
all 9783
imp 9784 89
all 9785
spec 440 5 1117
spec 9786 1 9787
spec 438 112 9788
= 127 7440
imp 9790 89
imp 9577 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
spec 9794 1 1117
= 127 350
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 348 9802
imp 9803 89
= 442 285
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 283 9809
imp 9810 89
= 442 373
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 371 9816
imp 9817 89
imp 9811 9818
imp 1814 9819
all 9820
all 9821
= 169 2876
imp 9823 89
all 9824
imp 9825 89
+ 2881 17
= 127 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9826 9832
imp 9833 89
imp 9834 89
imp 9822 9835
imp 9836 89
imp 9837 89
imp 9804 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
spec 9492 17 1117
= 342 1787
imp 9845 89
all 9846
imp 9847 89
+ 1792 51
= 112 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9848 9854
imp 9855 89
* 365 127
s 9857
= 364 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 362
= 225 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
imp 928 9871
imp 483 9872
all 9873
all 9874
imp 9875 9781
imp 9876 89
imp 9877 89
imp 9856 9878
imp 9879 89
spec 9841 5 1117
mp 9856 1117 1117
= 385 1512
imp 9883 89
all 9884
imp 9885 89
* 1835 225
s 9887
= 1908 9888
imp 9889 89
all 9890
imp 9891 89
* 1 9888
+ 9893 1906
= 442 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9892 9899
imp 9900 89
imp 2566 9901
imp 9886 9902
* 365 442
s 9904
= 364 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 362
= 479 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
imp 784 9918
imp 1596 9919
all 9920
spec 9921 5 1117
spec 9903 1 9922
= 2798 1473
imp 9924 89
all 9925
imp 9926 89
imp 2818 1435
imp 3118 9928
spec 1448 442 1449
spec 9929 443 9930
mp 483 9931 1117
spec 102 442 1117
mp 9927 9932 9933
mp 1477 9923 9934
mp 928 9935 1117
intro 9936
intro 9937
gen 9938
gen 9939
mp 9875 1117 9940
mp 9780 9941 1117
intro 9942
mp 9877 9882 9943
intro 9944
mp 9880 9881 9945
intro 9946
mp 9843 9844 9947
intro 9948
mp 9494 1117 9949
+ 488 1
* 1484 17
s 9952
= 9951 9953
imp 9954 89
all 9955
imp 9956 89
* 1 9953
+ 9958 487
= 112 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
= 224 9953
imp 9967 89
all 9968
imp 9969 89
+ 9958 127
= 112 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
* 1523 112
s 9979
= 2874 9980
imp 9981 89
all 9982
imp 9983 89
* 1 9980
+ 9985 225
= 127 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9984 9991
imp 9992 89
= 7 9980
imp 9994 89
all 9995
imp 9996 89
+ 9985 5
= 127 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9997 10003
imp 10004 89
imp 10005 3747
imp 9993 10006
* 1576 127
s 10008
= 169 10009
imp 10010 89
all 10011
imp 10012 89
* 1 10009
+ 10014 17
= 225 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10013 10020
imp 10021 89
= 7 10009
imp 10023 89
all 10024
imp 10025 89
+ 10014 5
= 225 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10026 10032
imp 10033 89
imp 10034 104
imp 10022 10035
all 10036
imp 2566 104
imp 2554 10038
all 10039
all 10040
= 479 314
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 312 10046
imp 10047 89
= 479 326
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 325 10053
imp 10054 89
imp 10055 104
imp 10048 10056
all 10057
all 10058
all 10059
spec 339 17 1117
spec 10060 5 10061
spec 10041 223 10062
spec 10037 112 10063
spec 10007 234 10064
mp 9978 10065 1117
= 2874 226
imp 10067 89
all 10068
imp 10069 89
= 3072 443
imp 10071 89
all 10072
imp 10073 89
* 443 112
s 10075
= 7 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 5
= 127 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
+ 2876 1
= 10090 9980
imp 10091 89
all 10092
imp 10093 89
+ 9985 2875
= 127 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10089 10102
imp 10074 10103
imp 1477 9872
all 10105
spec 10106 127 1117
spec 10104 1 10107
spec 92 223 1117
mp 10070 10108 10109
mp 9780 10110 1117
mp 9966 10066 10111
mp 9760 9950 10112
intro 10113
mp 9763 9797 10114
intro 10115
mp 9796 1117 10116
intro 10117
gen 10118
mp 9782 9789 10119
intro 10120
dne 10121
intro 10122
mp 466 1117 1117
intro 10124
intro 10125
mp 468 1117 10126
intro 10127
dne 10128
mp 466 10123 10129
intro 10130
mp 450 1117 1117
intro 10132
intro 10133
mp 468 1117 10134
intro 10135
dne 10136
mp 450 10131 10137
intro 10138
mp 469 1117 1117
intro 10140
intro 10141
mp 471 1117 10142
intro 10143
dne 10144
mp 469 10139 10145
intro 10146
mp 471 1117 2457
intro 10148
dne 10149
mp 357 10147 10150
intro 10151
mp 472 10152 1117
mp 9766 1117 10153
intro 10154
gen 10155
mp 474 1117 10156
intro 10157
dne 10158
mp 9759 1117 10159
intro 10160
gen 10161
mp 477 1117 10162
intro 10163
dne 10164
intro 10165
gen 10166
gen 10167
mp 524 9758 10168
intro 10169
imp 301 89
all 10171
+ 728 5
= 10173 17
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 325 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
* 193 5
spec 429 10184 1117
spec 10183 17 10185
imp 333 89
all 10187
imp 10188 89
spec 10187 1 1117
= 10173 225
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 325 10195
imp 10196 89
imp 10197 333
* 654 1
+ 10199 5
= 10200 442
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 1554 10205
imp 10206 89
imp 10207 1563
all 10208
= 294 479
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 283 10214
imp 10215 89
= 479 285
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 283 10221
imp 10222 89
imp 10216 10223
all 10224
all 10225
spec 434 112 1117
spec 10226 17 10227
spec 10209 5 10228
spec 10198 1 10229
mp 301 10230 1117
mp 292 10190 10231
intro 10232
mp 10189 1117 10233
intro 10234
gen 10235
mp 10172 10186 10236
intro 10237
dne 10238
gen 10239
gen 10240
gen 10241
mp 441 10170 10242
intro 10243
mp 283 1117 1117
intro 10245
intro 10246
mp 300 1117 10247
intro 10248
dne 10249
mp 283 1117 10250
mp 298 1117 1117
intro 10252
intro 10253
mp 300 1117 10254
intro 10255
dne 10256
spec 316 1 1117
= 225 1
+ 4032 17
= 10260 42
= 728 313
spec 66 279 1117
spec 10262 1 10263
refl 294
law 10265
subst 10261 293 284 10264 10266
= 1 10260
subst 10268 294 127 1117 10266
subst 10259 294 285 10267 10269
mp 286 10258 10270
intro 10271
mp 318 1117 10272
intro 10273
gen 10274
mp 297 10257 10275
intro 10276
dne 10277
mp 289 10251 10278
intro 10279
intro 10280
gen 10281
gen 10282
gen 10283
gen 10284
mp 435 10244 10285
intro 10286
= 264 168
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 263 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 428 10297
all 10298
= 7 168
imp 10300 89
all 10301
imp 10302 89
+ 514 5
= 10304 0
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
ind 428
+ 58 0
= 10316 0
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 417 10321
imp 10322 89
spec 10312 0 1117
* 193 0
+ 10325 0
= 10326 0
spec 10318 0 1117
* 6 0
+ 10329 0
= 10330 1
mul0 193
law 10332
add0 10325
law 10334
subst 10331 10325 0 10333 10335
mp 10327 10328 10336
intro 10337
mp 10320 8888 10338
intro 10339
mp 10323 10324 10340
intro 10341
mp 10314 10315 10342
+ 234 5
= 10344 246
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 6314 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
mp 422 1117 1117
intro 10355
intro 10356
mp 424 1117 10357
intro 10358
dne 10359
+ 7440 5
= 10361 223
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 6405 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
= 6 246
imp 10372 89
= 1830 223
imp 10374 89
all 10375
imp 10376 89
+ 234 168
= 10378 246
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
spec 10369 6 1117
imp 7262 89
= 1836 5
imp 10388 89
all 10389
imp 10390 89
imp 10387 10391
imp 1435 10392
spec 210 6 1117
spec 10393 246 10394
mp 3282 10395 1117
mp 10373 10396 1117
mp 10377 1117 10397
+ 251 6
= 10399 168
spec 10380 1 1117
+ 231 168
= 10402 1
s 264
+ 231 17
s 10405
= 10406 193
refl 10404
law 10408
subst 10407 264 17 1117 10409
addS 251 5
law 10411
subst 10403 10404 168 10410 10412
mp 10400 10401 10413
intro 10414
mp 10382 10398 10415
intro 10416
mp 10385 10386 10417
intro 10418
mp 10371 1117 10419
intro 10420
+ 234 0
= 10422 246
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 4156 10427
imp 10428 89
spec 10369 0 1117
spec 417 112 1117
mp 4156 1117 10431
* 246 193
+ 10433 0
= 10434 168
spec 10424 193 1117
* 223 6
+ 10437 0
= 10438 1
+ 251 246
+ 231 223
= 10441 1
+ 64 1
+ 64 168
= 10443 10444
= 1 223
subst 8966 6 246 1117 9197
refl 246
law 10448
subst 10446 246 6 10447 10449
+ 58 6
refl 10451
law 10452
subst 10445 6 246 10450 10453
subst 10442 10399 168 10413 10454
mulS 246 1
law 10456
add0 10433
law 10458
subst 10439 10433 10440 10457 10459
subst 10439 10440 168 10455 10460
mp 10435 10436 10461
intro 10462
mp 10426 10432 10463
intro 10464
mp 10429 10430 10465
intro 10466
mp 10371 1117 10467
intro 10468
mp 10373 10421 10469
intro 10470
dne 10471
mp 10371 1117 10472
intro 10473
gen 10474
mp 421 10360 10475
intro 10476
dne 10477
intro 10478
mp 263 1117 1117
intro 10480
intro 10481
mp 424 1117 10482
intro 10483
dne 10484
mp 263 10479 10485
mp 10354 1117 10486
intro 10487
gen 10488
mp 427 1117 10489
intro 10490
dne 10491
intro 10492
gen 10493
mp 10299 10343 10494
gen 10495
mp 430 10287 10496
intro 10497
imp 97 417
spec 175 0 1117
spec 10499 1 10500
mp 97 10501 6296
gen 10502
mp 418 10498 10503
intro 10504
= 5 51
= 17 51
= 224 1787
imp 10508 89
all 10509
imp 10510 89
+ 1792 127
= 112 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
= 112 1
imp 1800 10520
imp 10519 10521
= 169 1243
imp 10523 89
all 10524
imp 10525 89
+ 1754 17
= 127 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10526 10532
imp 10533 89
= 7 1243
imp 10535 89
all 10536
imp 10537 89
+ 1754 5
= 127 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 104
imp 10534 10547
all 10548
= 442 314
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 312 10554
imp 10555 89
= 442 326
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
imp 325 10561
imp 10562 89
imp 10563 104
imp 10556 10564
all 10565
all 10566
all 10567
spec 339 5 1117
spec 10568 1 10569
spec 337 0 10570
spec 10549 17 10571
spec 10522 51 10572
mp 397 10573 1117
mp 357 10574 1117
intro 10575
mp 397 1117 1117
intro 10577
intro 10578
mp 399 1117 10579
intro 10580
dne 10581
mp 397 10576 10582
intro 10583
mp 384 1117 1117
intro 10585
intro 10586
mp 399 1117 10587
intro 10588
dne 10589
mp 384 10584 10590
intro 10591
mp 400 1117 1117
intro 10593
intro 10594
mp 402 1117 10595
intro 10596
dne 10597
mp 400 10592 10598
intro 10599
mp 402 1117 2457
intro 10601
dne 10602
mp 357 10600 10603
intro 10604
mp 403 10605 1117
mp 10507 1117 10606
intro 10607
gen 10608
mp 405 1117 10609
intro 10610
dne 10611
mp 10506 1117 10612
intro 10613
gen 10614
mp 408 1117 10615
intro 10616
dne 10617
intro 10618
gen 10619
mp 412 10505 10620
intro 10621
+ 728 17
= 10623 225
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 312 10628
imp 10629 89
+ 4209 112
= 10631 442
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 4013 10636
imp 10637 89
= 7 3355
imp 10639 89
all 10640
imp 10641 89
+ 4209 5
= 10643 442
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10642 10648
imp 10649 89
imp 10650 2128
imp 10638 10651
+ 4221 17
= 10653 479
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 3394 10658
imp 10659 89
= 7 3390
imp 10661 89
all 10662
imp 10663 89
+ 4221 5
= 10665 479
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 104
imp 10660 10673
all 10674
= 252 871
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 250 10680
imp 10681 89
= 264 871
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 263 10687
imp 10688 89
imp 10689 104
imp 10682 10690
all 10691
all 10692
spec 276 127 1117
spec 10693 278 10694
spec 10675 5 10695
spec 10652 1 10696
+ 3360 5
= 442 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10642 10703
imp 10704 89
imp 10705 10650
+ 4243 5
= 10707 479
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 775 10712
imp 10713 89
imp 784 10714
all 10715
= 871 285
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 283 10721
imp 10722 89
= 294 871
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 283 10728
imp 10729 89
imp 10723 10730
all 10731
all 10732
spec 305 127 1117
spec 10733 112 10734
spec 10716 17 10735
spec 10706 5 10736
mp 321 10737 1117
mp 10630 10697 10738
spec 10706 1 10736
mp 333 10740 1117
mp 10197 10739 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
gen 10747
gen 10748
mp 340 10622 10749
intro 10750
mp 291 1117 10247
intro 10752
dne 10753
mp 283 1117 10754
spec 10625 1 1117
= 10260 1
subst 10757 285 127 3950 10267
mp 295 10756 10758
intro 10759
mp 10627 1117 10760
intro 10761
gen 10762
mp 288 3940 10763
intro 10764
dne 10765
mp 298 10755 10766
intro 10767
intro 10768
gen 10769
gen 10770
gen 10771
gen 10772
mp 306 10751 10773
intro 10774
imp 236 89
all 10776
= 232 10405
= 4598 3063
= 127 112
imp 10779 10780
= 4822 13
= 225 5
imp 10782 10783
all 10784
spec 46 112 1117
spec 10785 17 10786
spec 10781 231 10787
+ 7917 127
= 10789 1
= 442 1
+ 7440 112
+ 7917 112
= 10792 10793
imp 596 2128
imp 121 10795
spec 214 5 1117
spec 10796 1 10797
= 385 226
imp 10799 89
all 10800
imp 10801 89
= 224 443
imp 10803 89
all 10804
imp 10805 89
+ 487 112
= 10807 442
+ 7440 127
= 10809 442
imp 10810 204
imp 10808 10811
imp 10806 10812
= 2874 1473
imp 10814 89
all 10815
imp 10816 89
+ 2875 127
= 10818 479
* 443 1
+ 10820 225
= 10821 479
imp 10822 204
imp 10819 10823
imp 10817 10824
all 10825
= 3072 1512
imp 10827 89
all 10828
imp 10829 89
+ 3073 225
= 10831 871
* 1473 1
+ 10833 17
= 10834 871
imp 10835 204
imp 10832 10836
imp 10830 10837
all 10838
all 10839
= 224 1592
imp 10841 89
all 10842
imp 10843 89
+ 9551 112
= 10845 904
* 1512 1
+ 10847 17
= 10848 904
imp 10849 204
imp 10846 10850
imp 10844 10851
all 10852
all 10853
all 10854
= 232 1667
= 235 1667
imp 10857 204
imp 10856 10858
imp 230 10859
all 10860
all 10861
all 10862
all 10863
spec 244 225 1117
spec 10864 127 10865
spec 10855 17 10866
spec 10840 112 10867
spec 10826 1 10868
spec 10813 5 10869
mp 10802 10870 1117
mp 236 10871 1117
mp 233 10872 1117
mp 108 10798 10873
= 2874 443
imp 10875 89
all 10876
imp 10877 89
= 10789 442
= 10792 442
imp 10880 596
imp 10879 10881
imp 10878 10882
= 3072 1473
imp 10884 89
all 10885
imp 10886 89
+ 2875 225
= 10888 479
+ 10820 127
= 10890 479
imp 10891 204
imp 10889 10892
imp 10887 10893
all 10894
= 2204 1512
imp 10896 89
all 10897
imp 10898 89
+ 3073 442
= 10900 871
imp 10901 10836
imp 10899 10902
all 10903
all 10904
spec 10855 112 10866
spec 10905 17 10906
spec 10895 5 10907
spec 10883 1 10908
mp 230 10909 1117
mp 233 10910 1117
mp 236 10911 1117
mp 204 10874 10912
subst 2166 5 1 10913 2168
subst 6545 1 5 10914 6547
refl 10405
law 10916
subst 10794 5 1 10915 10917
= 1 10807
refl 235
law 10920
subst 10919 235 225 1117 10921
subst 10791 235 10405 10918 10922
subst 10790 225 10405 10923 1117
mp 10778 10788 10924
mp 9589 1117 10925
intro 10926
gen 10927
mp 10777 1117 10928
intro 10929
dne 10930
mp 37 1117 10931
intro 10932
gen 10933
mp 255 1117 10934
intro 10935
dne 10936
intro 10937
mp 268 1117 1117
intro 10939
intro 10940
mp 270 1117 10941
intro 10942
dne 10943
mp 268 10938 10944
intro 10945
mp 270 1117 10482
intro 10947
dne 10948
mp 263 10946 10949
intro 10950
mp 271 10951 1117
intro 10952
mp 256 1117 1117
intro 10954
intro 10955
mp 258 1117 10956
intro 10957
dne 10958
mp 256 10953 10959
intro 10960
mp 250 1117 1117
intro 10962
intro 10963
mp 258 1117 10964
intro 10965
dne 10966
mp 250 10961 10967
intro 10968
mp 259 10969 1117
intro 10970
intro 10971
gen 10972
gen 10973
gen 10974
gen 10975
mp 277 10775 10976
intro 10977
s 10789
+ 10979 1
= 10980 10789
imp 10981 89
all 10982
imp 10983 89
spec 181 232 1117
+ 10807 1
= 10986 10789
imp 10987 89
all 10988
imp 10989 89
= 10980 10807
imp 10991 89
all 10992
imp 10993 89
+ 10075 225
s 10995
+ 10996 1
* 443 17
+ 10998 127
= 10997 10999
imp 11000 89
all 11001
imp 11002 89
+ 10999 1
= 11004 5
imp 11005 89
all 11006
imp 11007 89
= 10997 5
imp 11009 89
all 11010
imp 11011 89
imp 11008 11012
imp 11003 11013
* 1473 127
+ 11015 442
s 11016
+ 11017 1
= 11018 17
imp 11019 89
all 11020
imp 11021 89
= 11018 5
imp 11023 89
all 11024
imp 11025 89
imp 108 11026
imp 11022 11027
all 11028
s 232
spec 125 11030 1117
spec 11029 235 11031
spec 11014 232 11032
+ 7917 226
+ 11034 1
= 11035 10807
imp 11036 89
all 11037
imp 11038 89
= 10980 11034
imp 11040 89
all 11041
imp 11042 89
+ 10075 443
= 10997 11044
imp 11045 89
all 11046
imp 11047 89
+ 11044 1
= 11049 5
imp 11050 89
all 11051
imp 11052 89
imp 11053 11012
imp 11048 11054
spec 11029 10441 11031
spec 11055 235 11056
+ 7917 223
+ 11058 1
= 11059 11034
imp 11060 89
all 11061
imp 11062 89
= 10980 11058
imp 11064 89
all 11065
imp 11066 89
+ 10075 226
= 10997 11068
imp 11069 89
all 11070
imp 11071 89
+ 11068 1
= 11073 5
imp 11074 89
all 11075
imp 11076 89
imp 11077 11012
imp 11072 11078
+ 231 246
spec 11029 11080 11031
spec 11079 10441 11081
= 11030 11080
= 10979 1
imp 11084 11012
spec 110 11030 1117
spec 11085 11080 11086
= 1 11058
addS 231 112
law 11089
refl 11080
law 11091
subst 11088 11080 11030 11090 11092
mp 11083 11087 11093
mp 11067 11082 11094
+ 7917 1
= 11096 7917
imp 11097 89
all 11098
imp 11099 89
+ 10075 1
= 11101 10075
imp 11102 89
all 11103
imp 11104 89
= 2874 5
imp 11106 89
all 11107
imp 11108 89
+ 10075 5
= 11073 11110
imp 11111 89
all 11112
imp 11113 89
imp 11109 11114
imp 11105 11115
+ 11015 1
= 11117 11015
imp 11118 89
all 11119
imp 11120 89
+ 11015 17
+ 11122 1
+ 11015 5
= 11123 11124
imp 11125 89
all 11126
imp 11127 89
imp 108 11128
imp 11121 11129
all 11130
+ 2318 1
= 11132 112
imp 11133 89
all 11134
imp 11135 89
+ 2318 17
+ 11137 1
= 11138 135
imp 11139 89
all 11140
imp 11141 89
imp 108 11142
imp 11136 11143
all 11144
all 11145
spec 144 231 1117
spec 11146 231 11147
spec 11131 246 11148
spec 11116 223 11149
spec 92 231 1117
mp 11100 11150 11151
mp 230 11152 1117
mp 11063 11095 11153
mp 11043 11057 11154
+ 487 1
= 11156 10807
imp 11157 89
all 11158
imp 11159 89
= 11035 487
imp 11161 89
all 11162
imp 11163 89
= 11049 10998
imp 11165 89
all 11166
imp 11167 89
+ 10998 1
= 11169 5
imp 11170 89
all 11171
imp 11172 89
imp 11173 11053
imp 11168 11174
+ 11015 1473
+ 11176 1
= 11177 17
imp 11178 89
all 11179
imp 11180 89
= 11177 5
imp 11182 89
all 11183
imp 11184 89
imp 108 11185
imp 11181 11186
all 11187
spec 125 10441 1117
spec 11188 234 11189
spec 11175 235 11190
* 226 168
+ 11192 1
= 11193 487
imp 11194 89
all 11195
imp 11196 89
= 11035 11192
imp 11198 89
all 11199
imp 11200 89
* 443 246
= 11049 11202
imp 11203 89
all 11204
imp 11205 89
+ 11202 1
= 11207 5
imp 11208 89
all 11209
imp 11210 89
imp 11211 11053
imp 11206 11212
spec 11188 10437 11189
spec 11213 234 11214
= 10441 10437
= 11034 1
imp 11217 11053
spec 110 10441 1117
spec 11218 10437 11219
= 1 11192
mulS 223 5
law 11222
refl 10437
law 11224
subst 11221 10437 10441 11223 11225
mp 11216 11220 11226
mp 11201 11215 11227
= 11207 2875
imp 11229 89
all 11230
imp 11231 89
imp 1435 11232
imp 10074 11233
= 2204 1473
imp 11235 89
all 11236
imp 11237 89
* 1473 17
+ 11239 1
= 11240 3073
imp 11241 89
all 11242
imp 11243 89
imp 108 11244
imp 11238 11245
all 11246
= 2217 112
imp 11248 89
all 11249
imp 11250 89
* 1512 17
+ 11252 1
= 11253 148
imp 11254 89
all 11255
imp 11256 89
imp 108 11257
imp 11251 11258
all 11259
all 11260
spec 157 223 1117
spec 11261 223 11262
spec 11247 6 11263
spec 11234 1 11264
mp 10070 11265 10109
mp 186 11266 1117
mp 11197 11228 11267
mp 11164 11191 11268
= 235 235
spec 11158 17 1117
mp 11270 11271 10921
intro 11272
mp 11160 11269 11273
mp 11039 11155 11274
mp 10994 11033 11275
= 235 232
= 10807 1
imp 11278 11008
spec 110 235 1117
spec 11279 232 11280
= 1 10789
refl 232
law 11283
subst 11282 232 225 1117 11284
subst 11278 225 232 11285 1117
mp 11277 11281 11286
mp 10990 11276 11287
mp 10984 10985 11288
intro 11289
imp 204 89
spec 221 1 1117
spec 220 5 11292
mp 11291 11293 1117
mp 186 11290 11294
intro 11295
dne 11296
intro 11297
intro 11298
intro 11299
gen 11300
gen 11301
gen 11302
gen 11303
gen 11304
gen 11305
mp 245 10978 11306
intro 11307
imp 6545 89
spec 209 5 6527
imp 604 596
spec 206 5 1117
spec 11311 1 11312
mp 200 11313 1117
mp 204 11310 11314
spec 9096 1 9097
subst 6545 1 5 1117 6547
mp 104 11316 11317
mp 108 1117 11318
intro 11319
mp 11309 11315 11320
intro 11321
gen 11322
gen 11323
mp 222 11308 11324
intro 11325
spec 1448 1 1449
spec 6290 5 11327
spec 2131 1 2132
mp 108 11329 1117
mp 187 11330 1117
mp 186 11328 11331
mp 204 11332 1117
mp 1422 1423 11333
intro 11334
dne 11335
intro 11336
intro 11337
gen 11338
gen 11339
mp 215 11326 11340
intro 11341
mp 192 8826 1117
= 224 112
imp 11344 89
all 11345
imp 11346 89
spec 11345 1 1117
+ 223 5
= 11349 1
= 1 133
refl 135
law 11352
subst 11351 135 17 1117 11353
subst 4462 17 135 11354 4469
= 11349 128
+ 51 3063
+ 112 193
+ 127 6
= 1 11359
= 11359 1
+ 112 413
+ 127 1169
= 11363 1
+ 51 113
+ 51 2861
= 11366 413
spec 5047 1 5048
refl 11365
law 11369
subst 11367 113 3063 11368 11370
+ 127 413
+ 51 128
= 11372 11373
spec 5059 51 5060
spec 11374 1 11375
subst 11364 11365 11357 11371 11376
= 11359 128
refl 11358
law 11379
subst 11378 193 413 7312 11380
subst 11361 11362 11357 11377 11381
subst 11360 11358 11357 11382 11380
+ 5452 1
+ 4795 5
= 11385 1
+ 4795 1
= 11387 11373
spec 6700 112 6701
spec 11388 1 11389
subst 11386 11365 11357 11371 11390
= 11349 13
refl 385
law 11393
subst 11392 246 5452 5678 11394
subst 11350 11384 11357 11391 11395
subst 11350 11357 11358 11383 11396
subst 11356 193 5 8065 11397
subst 11350 135 17 11355 11398
mp 6285 11348 11399
intro 11400
mp 11347 1117 11401
intro 11402
gen 11403
mp 196 11343 11404
intro 11405
dne 11406
mp 6288 1117 11407
intro 11408
= 112 113
= 1 5664
refl 7270
law 11412
subst 11411 7270 17 7682 11413
subst 11410 0 1 8833 11414
subst 10520 25 5 1117 11415
mp 37 1117 11416
intro 11417
dne 11418
mp 6288 1117 11419
intro 11420
mp 192 11409 11421
intro 11422
dne 11423
mp 6288 1117 11424
intro 11425
gen 11426
mp 107 1117 11427
intro 11428
dne 11429
intro 11430
intro 11431
gen 11432
gen 11433
mp 211 11342 11434
intro 11435
imp 186 89
= 8 168
imp 11438 89
all 11439
imp 11440 89
imp 11437 11441
all 11442
imp 206 11443
all 11444
imp 97 89
imp 11446 8861
all 11447
ind 206
mp 97 1117 6296
intro 11450
dne 11451
intro 11452
gen 11453
mp 11448 11449 11454
= 25 246
imp 11456 89
all 11457
imp 11458 89
spec 175 1 1117
spec 174 17 11460
imp 8923 641
spec 11462 1 1117
= 224 6
imp 11464 89
all 11465
imp 11466 89
imp 817 11467
spec 175 17 1117
spec 11468 1 11469
mp 121 11470 1117
subst 1445 193 5 8065 11471
mp 6288 1117 11472
intro 11473
mp 604 11463 11474
mp 596 11461 11475
subst 8919 193 5 8065 11476
mp 11459 1117 11477
intro 11478
gen 11479
mp 196 11343 11480
intro 11481
dne 11482
mp 11441 1117 11483
intro 11484
spec 97 6 1117
subst 8844 0 1 8833 11486
mp 11441 1117 11487
intro 11488
mp 192 11485 11489
intro 11490
dne 11491
intro 11492
gen 11493
intro 11494
gen 11495
mp 11445 11455 11496
mp 207 11436 11497
intro 11498
= 193 0
imp 11500 89
= 6 193
imp 11502 89
all 11503
imp 11504 89
imp 11501 11505
imp 198 11506
all 11507
= 0 0
imp 11509 89
= 0 193
imp 11511 89
all 11512
imp 11513 89
imp 11510 11514
ind 198
refl 0
law 11517
mp 11509 1117 11518
intro 11519
dne 11520
intro 11521
mp 11515 11516 11522
= 193 193
spec 11503 1 1117
refl 193
law 11526
mp 11524 11525 11527
intro 11528
intro 11529
intro 11530
gen 11531
mp 11508 11523 11532
mp 199 11499 11533
intro 11534
mp 186 11328 1117
spec 110 1 1117
spec 109 5 11537
subst 2166 5 1 1117 2168
mp 6545 11538 11539
mp 204 11536 11540
mp 1422 1423 11541
intro 11542
intro 11543
gen 11544
gen 11545
mp 190 11535 11546
intro 11547
nz 1
law 11549
+ 5 193
= 11551 7268
+ 1 6
= 11553 1381
= 6 0
imp 11554 11555
+ 1 168
= 11557 13
= 168 5
imp 11558 11559
all 11560
spec 46 193 1117
spec 11561 0 11562
spec 11556 5 11563
+ 17 6
= 11565 1
= 1 7270
refl 7268
law 11568
subst 11567 7268 5 7274 11569
subst 7246 5 7268 11570 1117
+ 17 1169
= 11572 1
+ 17 413
= 11574 7256
spec 4900 51 4901
spec 11575 1 11576
subst 11573 6144 7243 7254 11577
= 11565 25
refl 11551
law 11580
subst 11579 193 413 7312 11581
subst 11566 6143 7243 11578 11582
subst 11566 7243 7 7289 11583
subst 11566 7 7268 11571 11584
mp 11552 11564 11585
mp 11500 11550 11586
mp 89 1117 11587
intro 11588
gen 11589
mp 179 1117 11590
intro 11591
dne 11592
intro 11593
gen 11594
mp 182 11548 11595
intro 11596
spec 9207 1 1117
+ 246 5
= 11599 193
= 1 135
refl 25
law 11602
subst 11601 25 5 1117 11603
subst 2166 5 25 11604 2168
= 11599 1
+ 51 42
s 25
s 135
= 1 11609
= 11609 1
+ 42 51
+ 5 112
+ 11613 51
= 11614 1
+ 1 7247
spec 6145 17 6147
+ 1 7265
+ 5 5660
= 11619 8
refl 11618
law 11621
subst 11620 7265 7247 7677 11622
+ 11613 1
= 11624 4898
spec 22 17 4594
spec 11625 51 11626
subst 11615 11618 11616 11623 11627
subst 11615 11616 11607 11617 11628
s 42
= 1 11614
+ 42 0
s 11632
+ 11613 0
s 11634
= 11635 193
add0 42
law 11637
refl 11633
law 11639
subst 11636 11632 42 11638 11640
addS 42 0
law 11642
subst 11615 11633 11630 11641 11643
refl 11612
law 11645
subst 11631 11612 11630 11644 11646
= 11609 193
spec 3064 1 3065
refl 11608
law 11650
subst 11648 25 42 11649 11651
subst 11611 11630 11612 11647 11652
subst 11611 11612 11607 11629 11653
subst 11610 11608 11607 11654 11651
+ 5452 5
= 11656 1
+ 51 135
= 11658 413
refl 7256
law 11660
subst 11659 25 42 11649 11661
= 11384 11365
spec 6700 17 6701
spec 11663 1 11664
subst 11657 7256 11607 11662 11665
= 11599 13
refl 169
law 11668
subst 11667 168 7247 7692 11669
subst 11606 7255 11607 11666 11670
subst 11606 11607 11608 11655 11671
subst 11600 25 5 11605 11672
mp 170 11598 11673
intro 11674
mp 9209 1117 11675
intro 11676
gen 11677
mp 107 1117 11678
intro 11679
dne 11680
intro 11681
gen 11682
gen 11683
mp 176 11597 11684
intro 11685
spec 130 1 1117
+ 113 5
= 11688 18
= 5375 113
= 2861 112
imp 11690 11691
= 2722 8
= 2721 5
imp 11693 11694
all 11695
spec 40 113 1117
spec 11696 17 11697
spec 11692 5 11698
+ 2861 17
= 11700 1
+ 1 11613
+ 133 5
= 1 11703
= 11703 1
+ 17 127
+ 11706 5
= 11707 1
+ 5 3063
spec 32 112 4916
+ 17 2861
= 11711 25
refl 4898
law 11713
subst 11712 113 3063 11368 11714
+ 11706 1
+ 17 128
= 11716 11717
spec 4551 112 4552
spec 11718 1 11719
subst 11708 4898 11709 11715 11720
subst 11708 11709 11702 11710 11721
= 11703 13
spec 5047 5 5048
refl 159
law 11725
subst 11723 135 11613 11724 11726
subst 11705 11624 11702 11722 11727
subst 11704 159 11702 11728 11726
+ 3063 5
+ 5 127
+ 11731 17
= 11732 1
+ 1 135
+ 5 133
= 11735 8
refl 11734
law 11737
subst 11736 135 11613 11724 11738
+ 11731 1
= 11740 5068
spec 22 112 4594
spec 11741 5 11742
subst 11733 11734 11702 11739 11743
= 11700 42
refl 11688
law 11746
subst 11745 113 3063 11368 11747
subst 11701 11730 11702 11744 11748
subst 11701 11702 159 11729 11749
subst 11701 159 18 1117 11750
mp 11689 11699 11751
mp 114 11687 11752
intro 11753
mp 132 1117 11754
intro 11755
gen 11756
mp 162 1117 11757
intro 11758
dne 11759
intro 11760
gen 11761
gen 11762
gen 11763
mp 167 11686 11764
intro 11765
* 225 112
+ 11767 1
= 11768 146
imp 11769 89
all 11770
imp 11771 89
* 442 127
+ 11773 1
= 11774 11767
imp 11775 89
all 11776
imp 11777 89
+ 5283 5154
+ 11767 11779
= 11780 146
spec 11776 11779 1117
+ 5308 64
+ 11773 11783
= 11784 5801
= 1 4431
refl 733
law 11787
subst 11786 733 127 1117 11788
subst 3947 127 733 11789 3949
* 4431 5
+ 5308 11791
+ 11773 11792
* 4431 1
= 11793 11794
= 1 2861
refl 113
law 11797
subst 11796 113 17 1117 11798
subst 4462 17 113 11799 4469
= 11793 1
+ 5283 5423
+ 4475 11802
+ 64 11803
* 733 113
* 4431 2861
= 1 11806
= 11806 1
+ 5 225
* 11809 3063
+ 17 442
* 11811 11731
= 11812 1
+ 64 5283
+ 4475 5423
+ 11814 11815
+ 5307 5308
* 127 442
+ 4494 11818
+ 11817 11819
= 11820 1
+ 5283 11815
+ 64 11822
+ 5308 11819
+ 5307 11824
= 11825 5326
+ 5308 4521
+ 4494 6685
= 11827 11828
spec 7736 4475 7737
spec 11829 5423 11830
refl 11823
law 11832
subst 11826 11822 11803 11831 11833
+ 11817 1
+ 5307 6685
= 11835 11836
spec 5443 5283 5444
spec 11837 11815 11838
subst 11821 11823 11804 11834 11839
* 5 3063
* 225 3063
+ 11841 11842
* 17 11731
* 442 11731
+ 11844 11845
= 11846 1
+ 11814 11842
+ 11817 11845
= 11849 11835
= 11845 1
+ 4811 11767
+ 5127 11773
= 11853 1
+ 4475 11767
+ 4494 11773
= 11856 4521
spec 5134 112 5135
refl 11855
law 11859
subst 11857 11767 5423 11858 11860
+ 1 11773
= 11853 11862
refl 11852
law 11864
subst 11863 4811 4475 5136 11865
subst 11854 11855 11815 11861 11866
* 442 8
+ 5127 5133
= 11868 11869
* 479 8
* 479 5
+ 11872 7880
= 11871 11873
all 11874
spec 74 225 1117
spec 11875 1 11876
spec 11870 112 11877
subst 11851 11852 11815 11867 11878
refl 11848
law 11880
subst 11850 11842 11815 11879 11881
+ 1 11845
= 11846 11883
= 11844 1
+ 59 5283
+ 69 5308
= 11887 7556
refl 11886
law 11889
subst 11888 59 64 6745 11890
spec 4663 1 4664
spec 72 112 11892
subst 11885 11886 11814 11891 11893
refl 11843
law 11895
subst 11884 11841 11814 11894 11896
subst 11847 11848 11816 11882 11897
* 11811 1
+ 70 5133
= 11899 11900
* 135 1
+ 570 59
= 11902 11903
all 11904
spec 80 5 1117
spec 11905 225 11906
spec 11901 3063 11907
subst 11813 11843 11816 11898 11908
subst 11813 11816 11804 11840 11909
* 11809 113
* 11811 2861
= 11912 11899
refl 11911
law 11914
subst 11913 113 3063 11368 11915
* 1 2861
= 11806 11917
spec 4757 5 4758
refl 11805
law 11920
subst 11918 733 11809 11919 11921
subst 11808 11911 11810 11916 11922
subst 11808 11810 11804 11910 11923
subst 11807 11805 11804 11924 11921
+ 4475 5283
+ 64 11926
+ 5423 11927
+ 4494 5308
+ 5307 11929
+ 11818 11930
= 11931 1
+ 5423 11926
+ 64 11933
+ 11818 11929
+ 5307 11935
= 11936 5326
= 11935 1
+ 5423 5283
+ 4475 11939
+ 11818 5308
+ 4494 11941
= 11942 4521
+ 11818 1
+ 1 11818
= 11944 11945
spec 15 5423 1117
spec 11946 5283 11947
refl 11940
law 11949
subst 11943 11939 11802 11948 11950
+ 11818 4521
+ 4494 11944
= 11952 11953
* 225 479
+ 11955 8
+ 11955 1
+ 5 11957
= 11956 11958
all 11959
spec 34 5423 1117
spec 11960 4475 11961
spec 11954 5283 11962
subst 11938 11940 11803 11951 11963
refl 11934
law 11965
subst 11937 11933 11803 11964 11966
+ 11818 5326
+ 5307 11944
= 11968 11969
spec 11960 64 11961
spec 11970 11926 11971
subst 11932 11934 11804 11967 11972
* 733 1
+ 5283 11974
+ 5423 11975
+ 11818 11792
= 11977 11944
= 11792 1
+ 64 4475
+ 5283 11980
+ 5307 4494
+ 5308 11982
= 11983 1
+ 5283 4475
+ 64 11985
+ 5308 4494
+ 5307 11987
= 11988 5326
spec 7557 4475 7558
refl 11986
law 11991
subst 11989 11985 11926 11990 11992
+ 5308 5326
= 11994 11836
spec 7736 64 7737
spec 11995 4475 11996
subst 11984 11986 11927 11993 11997
= 11792 6685
= 11791 1
* 11809 1
* 11811 5
= 12002 1
+ 59 4811
+ 69 5127
= 12005 1
+ 64 4811
+ 5307 5127
= 12008 5326
refl 12007
law 12010
subst 12009 4811 4475 5136 12011
= 12005 5140
refl 12004
law 12014
subst 12013 59 64 6745 12015
subst 12006 12007 11980 12012 12016
spec 11901 1 11907
subst 12003 12004 11980 12017 12018
= 11791 64
refl 11974
law 12021
subst 12020 733 11809 11919 12022
subst 12000 12001 11980 12019 12023
refl 11975
law 12025
subst 11999 11974 11980 12024 12026
subst 11979 11981 11927 11998 12027
refl 11976
law 12029
subst 11978 11975 11927 12028 12030
+ 1 11792
= 11793 12032
+ 11767 11975
refl 12034
law 12035
subst 12033 11767 5423 11858 12036
subst 11801 11976 11928 12031 12037
subst 11801 11928 11804 11973 12038
subst 11801 11804 11805 11925 12039
subst 11795 113 17 11800 12040
subst 11785 733 127 11790 12041
mp 11781 11782 12042
intro 12043
mp 11778 1117 12044
intro 12045
gen 12046
mp 116 1117 12047
intro 12048
dne 12049
mp 11772 1117 12050
intro 12051
gen 12052
mp 131 1117 12053
intro 12054
dne 12055
intro 12056
intro 12057
gen 12058
gen 12059
gen 12060
gen 12061
mp 158 11766 12062
intro 12063
+ 225 112
+ 12065 1
= 12066 133
imp 12067 89
all 12068
imp 12069 89
+ 442 127
+ 12071 1
= 12072 12065
imp 12073 89
all 12074
imp 12075 89
+ 12065 8
= 12077 133
spec 12074 8 1117
+ 12071 18
= 12080 3063
+ 4431 1
= 12080 12082
= 12080 1
+ 112 225
+ 5 12085
+ 1 12086
+ 733 113
+ 4431 2861
= 1 12089
= 12089 1
+ 11809 3063
+ 11811 11731
= 12093 1
+ 1 12085
+ 5 12095
spec 32 12085 4916
+ 225 3063
+ 5 12098
+ 442 11731
+ 17 12100
= 12101 25
= 12100 1
+ 1 12065
+ 5 12071
= 12105 8
spec 4757 112 4758
refl 12104
law 12108
subst 12106 12065 12085 12107 12109
+ 442 8
+ 5 2783
= 12111 12112
+ 479 8
+ 5 2798
= 12114 12115
all 12116
spec 34 225 1117
spec 12117 1 12118
spec 12113 112 12119
subst 12103 12104 12095 12110 12120
refl 12099
law 12122
subst 12102 12098 12095 12121 12123
+ 11811 1
+ 17 2783
= 12125 12126
spec 4551 225 4552
spec 12127 3063 12128
subst 12094 12099 12096 12124 12129
subst 12094 12096 12087 12097 12130
+ 11809 113
+ 11811 2861
= 12133 12125
refl 12132
law 12135
subst 12134 113 3063 11368 12136
+ 1 2861
= 12089 12138
refl 12088
law 12140
subst 12139 733 11809 11919 12141
subst 12091 12132 12092 12137 12142
subst 12091 12092 12087 12131 12143
subst 12090 12088 12087 12144 12141
+ 12085 13
+ 127 442
+ 12147 4604
= 12148 1
+ 1 11809
+ 112 12150
+ 5 11811
+ 127 12152
= 12153 1
+ 112 11809
+ 1 12155
+ 127 11811
+ 5 12157
= 12158 8
+ 127 25
= 12160 11717
spec 5059 5 5060
spec 12161 225 12162
refl 12156
law 12164
subst 12159 12155 12086 12163 12165
spec 5069 11809 5070
subst 12154 12156 12087 12166 12167
+ 225 13
+ 112 12169
+ 442 4604
+ 127 12171
= 12172 128
= 12171 1
+ 1 733
+ 5 4431
= 12176 8
refl 12175
law 12178
subst 12177 733 11809 11919 12179
spec 12113 5 12119
subst 12174 12175 12150 12180 12181
refl 12170
law 12183
subst 12173 12169 12150 12182 12184
+ 12147 1
+ 127 2783
= 12186 12187
+ 733 1
= 12189 5056
all 12190
spec 23 112 1117
spec 12191 225 12192
spec 12188 13 12193
subst 12149 12170 12151 12185 12194
subst 12149 12151 12087 12168 12195
+ 12085 8
+ 12147 18
= 12198 12186
refl 12197
law 12200
subst 12199 8 13 4858 12201
+ 1 18
= 12080 12203
refl 12077
law 12205
subst 12204 12065 12085 12107 12206
subst 12084 12197 12146 12202 12207
subst 12084 12146 12087 12196 12208
subst 12084 12087 12088 12145 12209
subst 12083 113 17 11800 12210
subst 12081 733 127 11790 12211
mp 12078 12079 12212
intro 12213
mp 12076 1117 12214
intro 12215
gen 12216
mp 116 1117 12217
intro 12218
dne 12219
mp 12070 1117 12220
intro 12221
gen 12222
mp 131 1117 12223
intro 12224
dne 12225
intro 12226
intro 12227
gen 12228
gen 12229
gen 12230
gen 12231
mp 145 12064 12232
intro 12233
= 5067 17
spec 9119 8 1117
+ 225 18
= 12237 1
= 12237 13
= 1 2721
subst 12240 2861 112 1117 2868
refl 112
law 12242
subst 6483 112 2861 12241 12243
+ 1 11731
+ 2721 5
= 1 12246
= 12246 1
+ 3060 5
= 12249 1
+ 5 4598
spec 32 127 4916
+ 17 733
= 12253 25
spec 4823 1 4824
refl 5068
law 12256
subst 12254 128 4598 12255 12257
+ 3060 1
+ 17 2771
= 12259 12260
spec 4551 127 4552
spec 12261 1 12262
subst 12250 5068 12251 12258 12263
subst 12250 12251 12245 12252 12264
= 12246 13
spec 4823 5 4824
refl 5375
law 12268
subst 12266 2861 11731 12267 12269
subst 12248 11740 12245 12265 12270
subst 12247 5375 12245 12271 12269
+ 127 13
+ 225 4604
= 12274 1
+ 5 2721
= 12276 8
refl 12138
law 12278
subst 12277 2861 11731 12267 12279
all 12113
spec 34 127 1117
spec 12281 1 12282
spec 5058 5 12283
subst 12275 12138 12245 12280 12284
= 12237 2771
refl 5067
law 12287
subst 12286 8 13 4858 12288
subst 12238 12273 12245 12285 12289
subst 12238 12245 5375 12272 12290
subst 12239 2861 112 12244 12291
subst 12238 113 17 11800 12292
mp 12235 12236 12293
intro 12294
mp 9121 1117 12295
intro 12296
gen 12297
mp 116 1117 12298
intro 12299
dne 12300
mp 4095 1117 12301
intro 12302
gen 12303
mp 116 1117 12304
intro 12305
dne 12306
intro 12307
intro 12308
gen 12309
gen 12310
gen 12311
mp 126 12234 12312
intro 12313
= 7268 1
spec 106 0 1117
= 7270 1
subst 12317 5 1 1117 7274
mp 12315 12316 12318
intro 12319
intro 12320
gen 12321
gen 12322
mp 111 12314 12323
intro 12324
= 1399 193
spec 100 51 1117
= 1 6
subst 12328 193 413 7312 11527
subst 7298 413 193 12329 7296
mp 12326 12327 12330
intro 12331
gen 12332
mp 103 12325 12333
intro 12334
spec 95 1 1117
spec 3 1 1117
mp 3 12336 12337
intro 12338
gen 12339
mp 98 12335 12340
intro 12341
= 1381 1
spec 90 0 1117
mp 12343 12344 7302
intro 12345
gen 12346
mp 93 12342 12347
intro 12348
* 69 193
* 5 193
* 17 12351
= 12350 12352
imp 84 12353
all 12354
* 59 0
* 1 0
* 5 12357
= 12356 12358
ind 84
* 69 0
= 12361 1
* 5 0
* 17 0
= 12364 70
= 1 12363
mul0 1
law 12367
refl 12357
law 12369
subst 12366 12357 0 12368 12370
refl 12363
law 12372
subst 12365 0 12357 12371 12373
= 1 12364
mul0 5
law 12376
subst 12375 12363 0 12377 12373
subst 8827 12363 12358 12374 12378
mul0 59
law 12380
subst 12362 0 12358 12379 12381
mp 12359 12360 12382
* 626 6
= 12384 1
+ 82 69
* 626 5
+ 12387 626
= 12388 1
+ 83 69
+ 7988 626
= 12391 1
+ 59 5
* 17 12393
+ 69 17
* 112 12395
= 12396 570
* 17 6
= 1 12398
mulS 5 1
law 12400
refl 12351
law 12402
subst 12399 12351 12393 12401 12403
refl 12394
law 12405
subst 12397 12393 12351 12404 12406
= 1 12396
+ 69 1
* 112 12409
+ 7988 570
= 12410 12411
spec 5511 59 5512
spec 12412 5 12413
subst 12408 12394 12390 12414 12406
subst 12392 12394 12352 12407 12415
= 12388 7048
refl 12386
law 12418
subst 12417 82 83 1117 12419
subst 12389 12390 12352 12416 12420
mulS 69 1
law 12422
subst 12385 12386 12352 12421 12423
intro 12424
gen 12425
mp 12355 12383 12426
gen 12427
gen 12428
mp 87 12349 12429
intro 12430
+ 112 17
* 12432 5
= 12433 1
* 1 18
* 5 12432
= 12436 1
+ 6653 64
+ 5283 5307
= 12439 1
+ 70 64
+ 148 5307
+ 148 1
= 12442 12443
spec 66 1 1117
spec 65 5 12445
refl 12441
law 12447
subst 12444 64 59 12446 12448
+ 1 5307
= 12439 12450
spec 65 17 12445
refl 12438
law 12453
subst 12451 6653 70 12452 12454
subst 12440 12441 77 12449 12455
* 5 113
+ 5283 59
= 12457 12458
spec 73 17 4700
spec 12459 5 12460
subst 12437 12438 77 12456 12461
* 12432 1
* 1 12432
= 12463 12464
spec 66 18 1117
spec 12465 1 12466
subst 12434 12435 77 12462 12467
gen 12468
gen 12469
gen 12470
mp 81 12431 12471
intro 12472
* 17 11551
* 17 193
+ 69 12475
= 12474 12476
imp 72 12477
all 12478
* 5 1381
+ 59 12363
= 12480 12481
ind 72
* 17 7268
= 12484 1
= 69 1
+ 59 0
+ 69 0
= 12488 12409
refl 12487
law 12490
subst 12489 0 12363 12378 12491
= 1 12488
add0 59
law 12494
subst 12493 12487 59 12495 12491
subst 12486 12487 12481 12492 12496
= 12484 70
refl 12480
law 12499
subst 12498 1381 1 7302 12500
subst 12485 59 12481 12497 12501
mp 12482 12483 12502
* 112 11565
= 12504 1
* 17 9
s 18
* 112 12507
= 12508 1
+ 68 17
* 112 18
+ 12511 112
= 12512 1
+ 71 17
+ 626 148
+ 12515 112
= 12516 1
+ 70 17
+ 69 12518
+ 148 112
+ 626 12520
+ 626 1
= 12521 12522
* 112 6
= 1 12524
mulS 17 1
law 12526
refl 12475
law 12528
subst 12525 12475 12518 12527 12529
refl 12519
law 12531
subst 12523 12518 12475 12530 12532
+ 12515 1
+ 626 12443
= 12534 12535
+ 5278 5
+ 12537 1
+ 5278 8
= 12538 12539
all 12540
spec 23 69 1117
spec 12541 70 12542
spec 12536 17 12543
subst 12517 12519 12476 12533 12544
= 12512 3063
refl 12510
law 12547
subst 12546 68 71 1117 12548
subst 12513 12514 12476 12545 12549
mulS 17 8
law 12551
subst 12509 12510 12476 12550 12552
= 12504 570
addS 5 1
law 12555
refl 12474
law 12557
subst 12554 11551 9 12556 12558
subst 12505 12506 12476 12553 12559
intro 12560
gen 12561
mp 12479 12503 12562
gen 12563
gen 12564
mp 75 12473 12565
intro 12566
= 12351 10184
imp 65 12568
all 12569
= 12357 48
ind 65
= 12363 1
* 0 5
= 1 12574
spec 49 1 1117
refl 48
law 12577
subst 12575 48 0 12576 12578
subst 12573 0 48 12579 12368
mp 12571 12572 12580
= 12398 1
= 12395 1
+ 64 5
= 1 2147
spec 62 1 1117
spec 61 5 12586
refl 10184
law 12588
subst 12585 10184 12584 12587 12589
= 12395 42
refl 12393
law 12592
subst 12591 59 64 1117 12593
subst 12583 12584 10184 12590 12594
subst 12582 12393 10184 12595 12401
intro 12596
gen 12597
mp 12570 12581 12598
gen 12599
mp 67 12567 12600
intro 12601
* 6 193
+ 12351 193
= 12603 12604
imp 61 12605
all 12606
+ 12357 0
= 10325 12608
ind 61
= 10329 1
+ 12363 0
= 1 12612
add0 12357
law 12614
refl 12608
law 12616
subst 12613 12608 12357 12615 12617
subst 8827 12357 12608 12618 12371
subst 12611 0 12608 12619 10333
mp 12609 12610 12620
* 168 6
= 12622 1
+ 362 168
= 12624 1
+ 60 6
+ 69 5
+ 12627 168
= 12628 1
+ 60 5
s 12630
+ 12627 17
s 12632
= 12633 1
+ 12393 1
s 12635
+ 12395 5
s 12637
= 12638 1
+ 12393 193
+ 12395 6
= 12641 11553
refl 12640
law 12643
subst 12642 12393 12351 12404 12644
= 1 12641
addS 12393 1
law 12647
subst 12646 12640 12636 12648 12644
subst 12639 12640 12604 12645 12649
= 12633 193
+ 12627 1
+ 12409 5
= 12652 12653
+ 716 1
+ 12522 5
= 12655 12656
all 12657
spec 29 59 1117
spec 12658 1 12659
spec 12654 5 12660
refl 12631
law 12662
subst 12651 12630 12635 12661 12663
subst 12634 12636 12604 12650 12664
addS 60 5
law 12666
subst 12629 12631 12604 12665 12667
= 12624 11557
subst 12669 58 60 1117 10453
subst 12625 12626 12604 12668 12670
mulS 6 1
law 12672
subst 12623 10451 12604 12671 12673
intro 12674
gen 12675
mp 12607 12621 12676
gen 12677
mp 63 12602 12678
intro 12679
* 51 193
= 12681 193
imp 56 12682
all 12683
* 51 0
= 12685 0
ind 56
mul0 51
law 12688
mp 12686 12687 12689
* 51 6
= 12691 1
+ 55 51
+ 343 51
= 12694 1
+ 55 0
s 12696
+ 343 0
s 12698
= 12699 1
s 55
= 344 193
refl 12701
law 12703
subst 12702 55 1 1117 12704
= 12699 193
add0 55
law 12707
refl 12697
law 12709
subst 12706 12696 55 12708 12710
subst 12700 12701 193 12705 12711
addS 55 0
law 12713
subst 12695 12697 193 12712 12714
mulS 51 1
law 12716
subst 12692 12693 193 12715 12717
intro 12718
gen 12719
mp 12684 12690 12720
mp 57 12680 12721
intro 12722
= 4646 1
+ 12357 1
+ 12363 5
= 12726 1
= 12726 13
refl 12725
law 12729
subst 12728 12357 0 12368 12730
subst 12727 2 1 12337 12731
mulS 1 0
law 12733
subst 12724 12725 1 12732 12734
gen 12735
mp 54 12723 12736
intro 12737
* 0 193
= 12739 0
imp 49 12740
all 12741
* 0 0
= 12743 0
ind 49
mul0 0
law 12746
mp 12744 12745 12747
* 0 6
= 12749 1
+ 48 0
+ 12574 0
= 12752 1
add0 48
law 12754
subst 12753 48 0 1117 12755
mulS 0 1
law 12757
subst 12750 12751 0 12756 12758
intro 12759
gen 12760
mp 12742 12748 12761
mp 50 12738 12762
intro 12763
= 113 25
imp 12765 9589
= 128 8
= 127 5
imp 12767 12768
all 12769
spec 40 17 1117
spec 12770 5 12771
spec 12766 1 12772
= 135 1
= 11613 1
spec 14 5 7295
subst 12775 13 8 12776 1117
subst 12774 42 8 12777 11649
mp 36 12773 12778
intro 12779
gen 12780
gen 12781
gen 12782
mp 47 12764 12783
intro 12784
+ 17 193
= 12786 11551
imp 12787 37
imp 38 12788
all 12789
= 7268 1381
imp 12791 104
ind 38
subst 12317 1381 1 7302 1117
subst 2128 7268 1 12794 11570
intro 12795
mp 12792 12793 12796
= 11608 9
inj 25 8
law 12799
+ 112 6
= 12801 1
subst 12802 11551 9 12556 1117
= 1 12801
addS 17 1
law 12805
refl 12786
law 12807
subst 12804 12786 11608 12806 12808
subst 11611 12786 9 12803 12809
mp 12798 12800 12810
mp 36 1117 12811
intro 12812
intro 12813
gen 12814
mp 12790 12797 12815
gen 12816
gen 12817
mp 41 12785 12818
intro 12819
+ 112 18
= 12821 1
+ 12432 5
= 12823 1
+ 4604 1
+ 17 112
+ 12826 1
= 12827 5353
spec 4551 17 4552
spec 12828 1 12829
= 12823 13
spec 3064 5 3065
refl 19
law 12833
subst 12831 18 4604 12832 12834
subst 12824 12825 31 12830 12835
= 1 12823
+ 12432 1
= 12838 5352
spec 5377 5 5378
spec 12839 1 12840
subst 12837 19 20 12841 12834
subst 12822 19 31 12836 12842
gen 12843
gen 12844
gen 12845
mp 35 12820 12846
intro 12847
+ 17 13
+ 135 17
= 1 12850
spec 5377 1 5378
spec 4550 5 12852
refl 26
law 12854
subst 12851 26 12849 12853 12855
= 12821 113
refl 20
law 12858
subst 12857 8 13 4858 12859
subst 12822 12849 26 12856 12860
subst 12824 20 26 12861 12841
gen 12862
gen 12863
gen 12864
mp 30 12848 12865
intro 12866
+ 18 193
+ 17 11551
= 12868 12869
imp 21 12870
all 12871
+ 8 0
+ 5 1381
= 12873 12874
ind 21
+ 18 0
= 12877 1
= 18 25
= 1 7268
refl 1381
law 12881
subst 12880 1381 1 7302 12882
refl 8
law 12884
subst 12879 1 1381 12883 12885
add0 8
law 12887
subst 12878 8 12874 12886 12888
mp 12875 12876 12889
+ 12432 6
= 12891 1
s 19
s 12823
= 12894 1
s 20
s 12821
= 12897 1
+ 17 9
+ 112 12507
= 12900 113
= 1 11565
subst 12902 11551 9 12556 11581
refl 12899
law 12904
subst 12901 9 11551 12903 12905
= 1 12900
addS 17 8
law 12908
subst 12907 12899 12896 12909 12905
subst 12898 12899 12869 12906 12910
= 12894 193
refl 12893
law 12913
subst 12912 19 20 1117 12914
subst 12895 12896 12869 12911 12915
addS 18 1
law 12917
subst 12892 12893 12869 12916 12918
intro 12919
gen 12920
mp 12872 12890 12921
gen 12922
gen 12923
mp 24 12867 12924
intro 12925
= 11551 7238
imp 14 12927
all 12928
= 1381 2
ind 14
+ 0 5
= 1 12932
refl 2
law 12934
subst 12933 2 1 12337 12935
subst 12315 1 2 12936 7302
mp 12930 12931 12937
= 12507 1
s 13
= 1 7241
spec 11 1 1117
spec 10 5 12942
subst 12941 7238 12940 12943 7314
= 12507 193
refl 9
law 12946
subst 12945 8 13 1117 12947
subst 12939 12940 7238 12944 12948
subst 11566 9 7238 12949 12556
intro 12950
gen 12951
mp 12929 12938 12952
gen 12953
mp 16 12926 12954
intro 12955
+ 6 193
s 11551
= 12957 12958
imp 10 12959
all 12960
+ 193 0
= 12962 7299
ind 10
+ 6 0
= 12965 1
subst 11502 1 1381 12883 11527
add0 193
law 12968
subst 12966 193 7299 12967 12969
mp 12963 12964 12970
+ 168 6
= 12972 1
s 7
s 7244
= 12975 1
s 9
s 12507
= 12978 193
refl 12977
law 12980
subst 12979 9 11551 12903 12981
= 12975 193
refl 12974
law 12984
subst 12983 7 9 1117 12985
subst 12976 12977 12958 12982 12986
addS 6 1
law 12988
subst 12973 12974 12958 12987 12989
intro 12990
gen 12991
mp 12961 12971 12992
gen 12993
mp 12 12956 12994
intro 12995
+ 0 193
= 12997 193
imp 3 12998
all 12999
+ 0 0
= 13001 0
ind 3
add0 0
law 13004
mp 13002 13003 13005
+ 0 6
= 13007 1
s 2
s 12932
= 13010 193
refl 13009
law 13012
subst 13011 2 1 1117 13013
addS 0 1
law 13015
subst 13008 13009 193 13014 13016
intro 13017
gen 13018
mp 13000 13006 13019
mp 4 12996 13020"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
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
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)))))))) → (n0 = (Nat.succ (Nat.succ 0))))) :=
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
