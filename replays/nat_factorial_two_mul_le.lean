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
v n8
* 2 25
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
v n5
s 73
+ 74 3
v n6
* 2 76
s 77
* 78 5
s 79
= 75 80
imp 81 9
all 82
imp 83 9
* 3 80
+ 85 73
= 13 86
imp 87 9
all 88
imp 89 9
imp 90 9
imp 84 91
imp 92 9
imp 93 9
imp 72 94
imp 95 9
imp 96 9
imp 22 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
= 24 25
imp 106 9
all 107
imp 108 9
* 5 26
s 110
+ 111 3
= 112 55
imp 113 9
all 114
imp 115 9
+ 60 110
= 40 117
imp 118 9
all 119
imp 120 9
imp 121 9
imp 116 122
imp 123 9
imp 49 124
imp 109 125
all 126
all 127
s 40
+ 129 3
s 76
* 131 5
s 132
= 130 133
imp 134 9
all 135
imp 136 9
* 3 133
+ 138 40
= 13 139
imp 140 9
all 141
imp 142 9
imp 143 9
imp 137 144
imp 145 9
imp 146 9
imp 128 147
imp 148 9
imp 149 9
imp 22 150
imp 151 9
imp 152 9
all 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 109 69
all 159
all 160
s 33
+ 162 3
= 163 133
imp 164 9
all 165
imp 166 9
+ 138 33
= 13 168
imp 169 9
all 170
imp 171 9
imp 172 9
imp 167 173
imp 174 9
imp 175 9
imp 161 176
imp 177 9
imp 178 9
imp 22 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
+ 33 3
* 13 5
= 188 189
imp 190 9
all 191
imp 192 9
imp 187 193
imp 158 194
imp 105 195
all 196
all 197
all 198
all 199"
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
+ 350 112
+ 717 1
= 718 213
imp 719 89
all 720
imp 721 89
= 8 146
imp 723 89
all 724
imp 725 89
imp 722 726
imp 716 727
imp 678 728
all 729
all 730
all 731
imp 534 732
all 733
all 734
all 735
= 113 69
imp 737 89
all 738
imp 739 89
= 113 112
imp 741 89
all 742
imp 743 89
= 128 127
imp 745 89
all 746
imp 747 89
= 128 5
imp 749 89
all 750
imp 751 89
imp 752 752
imp 748 753
+ 213 1
= 755 17
imp 756 89
all 757
imp 758 89
= 755 5
imp 760 89
all 761
imp 762 89
imp 108 763
imp 759 764
all 765
hyp
spec 125 17 767
spec 766 17 768
spec 754 59 769
= 17 17
= 112 1
imp 772 752
spec 110 17 767
spec 773 17 774
refl 17
law 776
mp 771 775 777
mp 744 770 778
* 5 17
+ 780 1
= 781 69
imp 782 89
all 783
imp 784 89
= 113 780
imp 786 89
all 787
imp 788 89
* 17 112
= 128 790
imp 791 89
all 792
imp 793 89
+ 790 1
= 795 5
imp 796 89
all 797
imp 798 89
imp 799 752
imp 794 800
spec 766 64 768
spec 801 59 802
+ 127 127
+ 804 1
* 329 127
= 805 806
imp 807 89
all 808
imp 809 89
+ 605 605
= 160 811
imp 812 89
all 813
imp 814 89
imp 815 418
all 816
all 817
+ 214 1
+ 350 350
s 820
* 821 5
s 822
= 819 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 213
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 818 837
imp 838 89
imp 839 89
imp 345 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
= 160 605
imp 849 89
all 850
imp 851 89
* 329 605
* 5 853
s 854
+ 855 1
= 856 356
imp 857 89
all 858
imp 859 89
+ 361 854
= 127 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 860 866
imp 867 89
imp 280 868
imp 852 869
all 870
all 871
* 464 5
s 873
= 212 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 127
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 872 888
imp 889 89
imp 890 89
imp 345 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
= 160 648
imp 900 89
all 901
imp 902 89
* 329 648
* 5 904
s 905
+ 906 1
= 907 356
imp 908 89
all 909
imp 910 89
+ 361 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 280 919
imp 903 920
all 921
all 922
s 500
* 924 5
s 925
= 819 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 213
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 89
imp 923 940
imp 941 89
imp 942 89
imp 345 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
+ 648 648
= 160 952
imp 953 89
all 954
imp 955 89
imp 956 418
all 957
all 958
+ 500 500
s 960
* 961 5
s 962
= 374 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 112
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 89
imp 959 977
imp 978 89
imp 979 89
imp 345 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
+ 213 213
+ 989 1
* 329 213
= 990 991
imp 992 89
all 993
imp 994 89
= 8 790
imp 996 89
all 997
imp 998 89
imp 995 999
imp 988 1000
imp 951 1001
= 160 679
imp 1003 89
all 1004
imp 1005 89
* 329 679
* 5 1007
s 1008
+ 1009 1
= 1010 356
imp 1011 89
all 1012
imp 1013 89
+ 361 1008
= 127 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 280 1022
imp 1006 1023
all 1024
all 1025
s 605
* 1027 5
s 1028
= 212 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 127
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
imp 1042 89
imp 1026 1043
imp 1044 89
imp 1045 89
imp 345 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
+ 679 679
= 160 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 418
all 1060
all 1061
s 811
* 1063 5
s 1064
= 374 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 112
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1062 1079
imp 1080 89
imp 1081 89
imp 345 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
+ 820 1
* 329 350
= 1091 1092
imp 1093 89
all 1094
imp 1095 89
* 112 17
= 8 1097
imp 1098 89
all 1099
imp 1100 89
imp 1096 1101
imp 1090 1102
imp 1054 1103
all 1104
v n11
* 329 1106
* 5 1107
s 1108
+ 1109 1
= 1110 356
imp 1111 89
all 1112
imp 1113 89
+ 361 1108
= 127 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
imp 280 1122
imp 504 1123
all 1124
all 1125
imp 1126 558
imp 1127 89
imp 1128 89
imp 345 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
+ 1106 500
= 160 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 418
all 1143
all 1144
+ 648 213
s 1146
* 1147 5
s 1148
= 374 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 112
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1145 1163
imp 1164 89
imp 1165 89
imp 345 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
+ 500 112
+ 1175 1
* 329 500
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 726
imp 1174 1182
imp 1137 1183
all 1184
all 1185
imp 852 418
all 1187
all 1188
= 374 874
imp 1190 89
all 1191
imp 1192 89
+ 879 112
= 17 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
imp 1201 89
imp 1189 1202
imp 1203 89
imp 1204 89
imp 345 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 903 418
all 1214
all 1215
= 374 926
imp 1217 89
all 1218
imp 1219 89
+ 931 112
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1220 1226
imp 1227 89
imp 1228 89
imp 1216 1229
imp 1230 89
imp 1231 89
imp 345 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
v n12
* 329 1241
* 5 1242
s 1243
+ 1244 1
= 1245 356
imp 1246 89
all 1247
imp 1248 89
+ 361 1243
= 127 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 280 1257
imp 504 1258
all 1259
all 1260
imp 1261 558
imp 1262 89
imp 1263 89
imp 345 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
+ 1241 500
= 160 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 418
all 1278
all 1279
+ 679 213
s 1281
* 1282 5
s 1283
= 374 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 112
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
imp 1297 89
imp 1280 1298
imp 1299 89
imp 1300 89
imp 345 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
+ 605 112
+ 1310 1
= 1311 853
imp 1312 89
all 1313
imp 1314 89
imp 1315 726
imp 1309 1316
imp 1272 1317
all 1318
all 1319
all 1320
imp 1240 1321
imp 1006 418
all 1323
all 1324
= 374 1029
imp 1326 89
all 1327
imp 1328 89
+ 1034 112
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 345 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
v n13
+ 1350 500
= 160 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 418
all 1356
all 1357
+ 1106 213
s 1359
* 1360 5
s 1361
= 374 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 112
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1358 1376
imp 1377 89
imp 1378 89
imp 345 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
+ 648 112
+ 1388 1
= 1389 213
imp 1390 89
all 1391
imp 1392 89
imp 1393 726
imp 1387 1394
imp 678 1395
all 1396
all 1397
all 1398
imp 1349 1399
all 1400
* 329 112
spec 735 112 767
spec 1401 1402 1403
spec 1322 1 1404
mp 1213 1405 767
spec 1186 112 1406
spec 1105 5 1407
spec 1002 17 1408
mp 899 1409 767
= 160 213
imp 1411 89
all 1412
imp 1413 89
imp 1414 418
all 1415
all 1416
+ 464 1
* 234 5
s 1419
= 1418 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 350
= 17 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 89
imp 1417 1434
imp 1435 89
imp 1436 89
imp 345 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
+ 112 112
= 806 1
+ 51 51
* 1448 112
* 1448 127
= 1450 1
* 51 112
+ 1452 1452
* 51 127
+ 1454 1454
= 1455 1
+ 112 1452
+ 127 1454
= 1458 128
spec 56 112 767
refl 1457
law 1461
subst 1459 1452 112 1460 1462
+ 1 1454
= 1455 1464
refl 1453
law 1466
subst 1465 1452 112 1460 1467
subst 1456 1457 1446 1463 1468
* 1448 1
+ 55 55
= 1470 1471
+ 51 5
* 1473 1
+ 55 59
= 1474 1475
all 1476
spec 80 51 767
spec 1477 51 1478
spec 1472 112 1479
subst 1451 1453 1446 1469 1480
* 1 127
= 806 1482
= 1 1448
= 1448 1
+ 51 0
s 1486
= 1487 176
add0 51
law 1489
refl 1487
law 1491
subst 1488 1486 51 1490 1492
addS 51 0
law 1494
subst 1485 1487 329 1493 1495
refl 1448
law 1497
subst 1484 1448 329 1496 1498
refl 1402
law 1500
subst 1483 329 1448 1499 1501
subst 1447 1449 1446 1481 1502
subst 1445 1402 1446 1503 767
mp 848 1410 1504
= 1446 1402
= 804 1
= 990 5
imp 1508 89
all 1509
imp 1510 89
imp 1507 1511
spec 110 1446 767
spec 1512 1402 1513
= 1 806
subst 1515 1402 1446 1503 1501
mp 1506 1514 1516
mp 810 1505 1517
mp 789 803 1518
= 64 59
= 780 1
imp 1521 799
spec 110 64 767
spec 1522 59 1523
= 1 69
* 1 17
= 70 1526
spec 66 5 767
spec 1527 1 1528
refl 59
law 1530
subst 1525 59 64 1529 1531
mp 1520 1524 1532
mp 785 1519 1533
mp 740 779 1534
intro 1535
intro 1536
intro 1537
gen 1538
gen 1539
gen 1540
gen 1541
intro 1542
= 160 924
imp 1544 89
all 1545
imp 1546 89
imp 1547 664
all 1548
all 1549
s 214
* 1551 5
s 1552
= 212 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 127
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 1569 89
imp 345 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
+ 679 924
= 160 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 418
all 1584
all 1585
+ 605 214
s 1587
* 1588 5
s 1589
= 374 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 112
= 17 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
imp 1603 89
imp 1586 1604
imp 1605 89
imp 1606 89
imp 345 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
+ 350 234
+ 1616 1
= 1617 213
imp 1618 89
all 1619
imp 1620 89
imp 1621 726
imp 1615 1622
imp 1578 1623
all 1624
all 1625
imp 731 1626
all 1627
imp 349 621
all 1629
all 1630
= 212 332
imp 1632 89
all 1633
imp 1634 89
+ 337 127
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 1643 89
imp 1631 1644
imp 1645 89
imp 1646 89
imp 345 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
+ 648 0
= 160 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 418
all 1661
all 1662
+ 500 0
s 1664
* 1665 5
s 1666
= 374 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 112
= 17 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
imp 1680 89
imp 1663 1681
imp 1682 89
imp 1683 89
imp 345 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
+ 213 0
+ 1693 1
= 1694 127
imp 1695 89
all 1696
imp 1697 89
imp 1698 1101
imp 1692 1699
imp 1655 1700
all 1701
all 1702
ind 731
spec 110 1 767
spec 109 69 1705
= 1 1097
= 1097 1
* 17 51
* 112 51
= 1710 1
imp 1216 940
imp 1712 89
imp 1713 89
imp 345 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
= 1418 1029
imp 1723 89
all 1724
imp 1725 89
+ 1034 350
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1325 1735
imp 1736 89
imp 1737 89
imp 345 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1349 772
imp 1746 1747
= 160 1106
imp 1749 89
all 1750
imp 1751 89
imp 1752 418
all 1753
all 1754
s 648
* 1756 5
s 1757
= 212 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 127
= 17 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1755 1772
imp 1773 89
imp 1774 89
imp 345 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
= 374 1758
imp 1784 89
all 1785
imp 1786 89
+ 1763 112
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
imp 1795 89
imp 1755 1796
imp 1797 89
imp 1798 89
imp 345 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 104
imp 1783 1808
all 1809
spec 573 127 767
spec 1810 17 1811
spec 1748 1 1812
mp 1722 1813 767
= 212 1420
imp 1815 89
all 1816
imp 1817 89
+ 1425 127
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 89
imp 1417 1827
imp 1828 89
imp 1829 89
imp 345 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
+ 127 0
add0 127
law 1840
subst 1838 1839 127 1841 767
mp 1240 1814 1842
spec 53 17 767
subst 1711 17 1 1843 1844
* 112 1
= 1097 1846
imp 349 664
all 1848
all 1849
imp 1850 387
imp 1851 89
imp 1852 89
imp 345 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 399
spec 401 112 767
spec 1862 5 1863
mp 1655 1864 767
refl 69
law 1866
subst 1847 5 51 1865 1867
subst 1708 1709 1 1845 1868
subst 1707 69 1 1869 1867
mp 1525 1706 1870
intro 1871
intro 1872
intro 1873
gen 1874
gen 1875
mp 1703 1704 1876
* 5 679
s 1878
+ 1879 1
= 1880 356
imp 1881 89
all 1882
imp 1883 89
+ 361 1878
= 127 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 280 1892
imp 852 1893
all 1894
all 1895
imp 1896 1202
imp 1897 89
imp 1898 89
imp 345 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
* 1 213
= 17 1908
imp 1909 89
imp 1907 1910
imp 1911 89
imp 1912 89
all 1913
= 160 1027
imp 1915 89
all 1916
imp 1917 89
imp 1918 1893
all 1919
all 1920
s 464
* 1922 5
s 1923
= 374 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 112
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1937 89
imp 1921 1938
imp 1939 89
imp 1940 89
imp 345 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
* 5 1106
s 1950
+ 1951 1
= 1952 356
imp 1953 89
all 1954
imp 1955 89
+ 361 1950
= 127 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 280 1964
imp 903 1965
all 1966
all 1967
imp 1968 1229
imp 1969 89
imp 1970 89
imp 345 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
* 1 350
= 5 1980
imp 1981 89
imp 1979 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1949 1987
imp 468 1965
all 1989
all 1990
imp 1991 488
imp 1992 89
imp 1993 89
imp 345 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
* 5 1241
s 2003
+ 2004 1
= 2005 356
imp 2006 89
all 2007
imp 2008 89
+ 361 2003
= 127 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 280 2017
imp 504 2018
all 2019
all 2020
imp 2021 523
imp 2022 89
imp 2023 89
imp 345 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
* 1 500
= 5 2033
imp 2034 89
imp 2032 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2002 2040
all 2041
spec 646 127 767
spec 2042 17 2043
spec 1988 5 2044
mp 1578 2045 767
* 213 112
= 25 2047
imp 2048 89
all 2049
imp 2050 89
+ 1241 648
= 160 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 418
all 2057
all 2058
s 680
* 2060 5
s 2061
= 374 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 112
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2059 2076
imp 2077 89
imp 2078 89
imp 345 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
+ 500 127
s 2088
* 2089 1
= 17 2090
imp 2091 89
imp 2087 2092
imp 2093 89
imp 2094 89
all 2095
+ 1106 605
s 2097
= 160 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 418
all 2103
all 2104
+ 648 350
s 2106
s 2107
* 2108 5
s 2109
= 212 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 127
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 2105 2124
imp 2125 89
imp 2126 89
imp 345 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
s 2052
= 160 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 418
all 2141
all 2142
s 2060
* 2144 5
s 2145
= 374 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 112
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2143 2160
imp 2161 89
imp 2162 89
imp 345 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
+ 1350 679
= 160 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 418
all 2177
all 2178
* 2098 5
s 2180
= 374 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 112
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 89
imp 2179 2195
imp 2196 89
imp 2197 89
imp 345 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
* 689 1
= 5 2207
imp 2208 89
imp 2206 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2171 2214
spec 544 717 767
spec 2215 5 2216
= 819 1420
imp 2218 89
all 2219
imp 2220 89
+ 1425 213
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 1417 2230
imp 2231 89
imp 2232 89
imp 345 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
s 717
+ 500 211
= 2243 1
+ 112 350
+ 51 2245
= 1 2089
= 2089 1
+ 2245 51
+ 127 500
+ 2250 51
= 2251 1
+ 51 350
+ 112 2253
+ 127 435
+ 51 128
= 2255 2256
+ 213 8
+ 5 755
= 2258 2259
all 2260
spec 34 112 767
spec 2261 51 2262
spec 2257 350 2263
+ 350 51
+ 112 2265
+ 500 51
+ 127 2267
= 2268 128
+ 500 1
+ 1 500
= 2270 2271
spec 15 350 767
spec 2272 51 2273
refl 2266
law 2275
subst 2269 2265 2253 2274 2276
+ 2250 1
+ 127 2270
= 2278 2279
+ 213 5
+ 2281 1
= 2282 2258
all 2283
spec 23 112 767
spec 2284 350 2285
spec 2280 51 2286
subst 2252 2266 2254 2277 2287
subst 2252 2254 2246 2264 2288
s 2245
= 1 2251
+ 2245 0
s 2292
+ 2250 0
s 2294
= 2295 176
add0 2245
law 2297
refl 2293
law 2299
subst 2296 2292 2245 2298 2300
addS 2245 0
law 2302
subst 2252 2293 2290 2301 2303
refl 2249
law 2305
subst 2291 2249 2290 2304 2306
= 2089 176
spec 2272 112 2273
refl 2242
law 2310
subst 2308 717 2245 2309 2311
subst 2248 2290 2249 2307 2312
subst 2248 2249 2246 2289 2313
subst 2247 2242 2246 2314 2311
+ 51 112
+ 350 2316
+ 51 127
+ 500 2318
= 2319 1
+ 51 717
+ 51 2088
= 2322 435
refl 2321
law 2324
subst 2323 717 2245 2309 2325
+ 500 435
+ 51 2270
= 2327 2328
+ 605 8
+ 605 1
+ 5 2331
= 2330 2332
all 2333
spec 34 350 767
spec 2334 51 2335
spec 2329 112 2336
subst 2320 2321 2246 2326 2337
= 2243 2270
= 211 1
+ 112 51
+ 1 127
= 128 2342
spec 15 112 767
spec 2343 51 2344
+ 127 51
= 1 2346
= 2346 1
+ 112 0
s 2349
s 1839
= 2351 176
add0 112
law 2353
refl 2350
law 2355
subst 2352 2349 112 2354 2356
addS 112 0
law 2358
subst 2348 2350 234 2357 2359
refl 2341
law 2361
subst 2347 2341 234 2360 2362
subst 2340 2341 2316 2345 2363
refl 1616
law 2365
subst 2339 234 2316 2364 2366
subst 2244 2317 2246 2338 2367
subst 2244 2246 2242 2315 2368
subst 2241 1616 2242 2369 767
mp 2135 2217 2370
* 350 127
= 113 2372
imp 2373 89
all 2374
imp 2375 89
* 5 689
+ 2377 1
= 2378 2372
imp 2379 89
all 2380
imp 2381 89
= 113 2377
imp 2383 89
all 2384
imp 2385 89
* 17 2107
= 128 2387
imp 2388 89
all 2389
imp 2390 89
+ 2387 1
= 2392 5
imp 2393 89
all 2394
imp 2395 89
imp 2396 752
imp 2391 2397
* 1 2089
spec 766 2399 768
spec 2398 2047 2400
= 17 2399
spec 773 2399 774
= 690 1
+ 1482 2033
+ 1 2405
= 1 2377
= 2377 1
+ 51 2250
* 1 2409
+ 213 605
+ 51 2411
* 5 2412
= 2413 1
* 1 2250
+ 52 2415
* 5 51
* 5 2411
+ 2417 2418
= 2419 1
+ 1 2415
+ 5 2418
= 2422 8
* 5 755
* 5 213
+ 2425 59
= 2424 2426
spec 74 1 767
spec 73 127 2428
spec 2427 500 2429
refl 2421
law 2431
subst 2423 2415 2405 2430 2432
+ 1 2418
= 2419 2434
spec 53 1 767
refl 2416
law 2437
subst 2435 52 1 2436 2438
subst 2420 2421 2406 2433 2439
* 5 435
+ 2417 59
= 2441 2442
spec 73 51 2428
spec 2443 2250 2444
subst 2414 2416 2406 2440 2445
= 2377 59
= 689 1
+ 2411 51
= 2449 1
+ 51 500
+ 127 2451
+ 213 435
+ 51 755
= 2453 2454
+ 350 8
+ 350 1
+ 5 2457
= 2456 2458
all 2459
spec 34 127 767
spec 2460 51 2461
spec 2455 500 2462
+ 605 51
+ 213 2464
= 2465 755
+ 1 605
= 2331 2467
spec 15 500 767
spec 2468 51 2469
refl 2268
law 2471
subst 2466 2267 2451 2470 2472
+ 2411 1
+ 213 2331
= 2474 2475
+ 350 5
+ 2477 1
= 2478 2456
all 2479
spec 23 127 767
spec 2480 500 2481
spec 2476 51 2482
subst 2450 2268 2452 2473 2483
subst 2450 2452 2409 2463 2484
s 2250
= 1 2449
+ 2411 0
s 2488
= 2489 176
add0 2250
law 2491
refl 2295
law 2493
subst 2490 2294 2250 2492 2494
addS 2250 0
law 2496
subst 2450 2295 2486 2495 2497
refl 2251
law 2499
subst 2487 2251 2486 2498 2500
= 689 176
spec 2468 127 2469
refl 2089
law 2504
subst 2502 2088 2250 2503 2505
subst 2448 2486 2251 2501 2506
subst 2448 2251 2409 2485 2507
refl 2399
law 2509
subst 2447 2089 2409 2508 2510
subst 2408 2410 2406 2446 2511
subst 2407 2399 2406 2512 2510
* 2409 1
* 2412 5
= 2515 1
* 2250 1
+ 55 2517
* 2411 5
+ 331 2519
= 2520 1
+ 1 2517
+ 5 2519
= 2523 8
= 2519 1
* 127 1
* 500 1
+ 2526 2527
* 213 5
* 605 5
+ 2529 2530
= 2531 1
+ 1482 2527
+ 2425 2530
+ 2425 1
= 2534 2535
* 605 1
* 1 605
= 2537 2538
spec 66 500 767
spec 2539 1 2540
refl 2533
law 2542
subst 2536 2527 2033 2541 2543
+ 1 2530
= 2531 2545
* 213 1
= 2547 1908
spec 66 127 767
spec 2548 1 2549
refl 2528
law 2551
subst 2546 2526 1482 2550 2552
subst 2532 2533 2405 2544 2553
* 2411 1
+ 2547 2537
= 2555 2556
* 2477 1
* 350 1
+ 2559 59
= 2558 2560
all 2561
spec 80 127 767
spec 2562 500 2563
spec 2557 1 2564
subst 2525 2528 2405 2554 2565
refl 2522
law 2567
subst 2524 2517 2405 2566 2568
+ 1 2519
= 2520 2570
spec 56 1 767
refl 2518
law 2573
subst 2571 55 1 2572 2574
subst 2521 2522 2406 2569 2575
* 2412 1
+ 55 2555
= 2577 2578
spec 1477 2250 1478
spec 2579 1 2580
subst 2516 2518 2406 2576 2581
= 690 64
refl 2090
law 2584
subst 2583 2089 2409 2508 2585
subst 2404 2514 2406 2582 2586
subst 2404 2406 2399 2513 2587
subst 772 2090 2399 2588 767
mp 2402 2403 2589
mp 2386 2401 2590
* 350 17
* 2592 500
+ 2593 1
= 2594 2372
imp 2595 89
all 2596
imp 2597 89
= 2378 2593
imp 2599 89
all 2600
imp 2601 89
* 500 112
* 2603 605
= 2392 2604
imp 2605 89
all 2606
imp 2607 89
+ 2604 1
= 2609 5
imp 2610 89
all 2611
imp 2612 89
imp 2613 2396
imp 2608 2614
* 112 2060
+ 2616 1
= 2617 17
imp 2618 89
all 2619
imp 2620 89
= 2617 5
imp 2622 89
all 2623
imp 2624 89
imp 108 2625
imp 2621 2626
all 2627
* 2529 350
spec 125 2399 767
spec 2628 2629 2630
spec 2615 2047 2631
+ 689 1
= 2633 500
imp 2634 89
all 2635
imp 2636 89
= 8 2592
imp 2638 89
all 2639
imp 2640 89
= 25 2603
imp 2642 89
all 2643
imp 2644 89
+ 2107 1
= 2646 5
imp 2647 89
all 2648
imp 2649 89
* 2603 5
= 2392 2651
imp 2652 89
all 2653
imp 2654 89
imp 2650 2655
imp 2645 2656
* 605 127
= 113 2658
imp 2659 89
all 2660
imp 2661 89
+ 1097 1
* 2658 5
= 2663 2664
imp 2665 89
all 2666
imp 2667 89
imp 108 2668
imp 2662 2669
all 2670
spec 157 1 767
spec 156 2529 2672
spec 2671 2089 2673
spec 2657 350 2674
+ 688 1
= 2676 500
imp 2677 89
all 2678
imp 2679 89
= 212 926
imp 2681 89
all 2682
imp 2683 89
+ 931 127
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 1968 2693
imp 2694 89
imp 2695 89
imp 345 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1006 2018
all 2705
all 2706
= 819 1029
imp 2708 89
all 2709
imp 2710 89
+ 1034 213
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2707 2720
imp 2721 89
imp 2722 89
imp 345 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
+ 2106 1
= 2732 605
imp 2733 89
all 2734
imp 2735 89
= 8 2603
imp 2737 89
all 2738
imp 2739 89
imp 2736 2740
imp 2206 2741
imp 2731 2742
* 5 1350
s 2744
+ 2745 1
= 2746 356
imp 2747 89
all 2748
imp 2749 89
+ 361 2744
= 127 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 280 2758
imp 1752 2759
all 2760
all 2761
imp 2762 1772
imp 2763 89
imp 2764 89
imp 345 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
v n14
+ 2774 1106
= 160 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 418
all 2780
all 2781
* 2136 5
s 2783
= 374 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 112
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2782 2798
imp 2799 89
imp 2800 89
imp 345 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
+ 680 1
= 2810 648
imp 2811 89
all 2812
imp 2813 89
* 605 17
= 8 2815
imp 2816 89
all 2817
imp 2818 89
imp 2814 2819
imp 2809 2820
imp 2773 2821
all 2822
spec 2823 5 767
spec 2743 1 2824
mp 2704 2825 767
mp 2087 2826 767
= 2676 689
imp 2828 89
all 2829
imp 2830 89
= 2732 2107
imp 2832 89
all 2833
imp 2834 89
= 2732 5
imp 2836 89
all 2837
imp 2838 89
imp 2650 2839
imp 2835 2840
= 2810 17
imp 2842 89
all 2843
imp 2844 89
= 2810 5
imp 2846 89
all 2847
imp 2848 89
imp 108 2849
imp 2845 2850
all 2851
spec 125 2088 767
spec 2852 2089 2853
spec 2841 350 2854
spec 102 2088 767
mp 2831 2855 2856
+ 1587 1
= 2858 500
imp 2859 89
all 2860
imp 2861 89
= 2633 1587
imp 2863 89
all 2864
imp 2865 89
+ 648 464
= 2646 2867
imp 2868 89
all 2869
imp 2870 89
+ 2867 1
= 2872 5
imp 2873 89
all 2874
imp 2875 89
imp 2876 2650
imp 2871 2877
+ 2060 1
= 2879 17
imp 2880 89
all 2881
imp 2882 89
= 2879 5
imp 2884 89
all 2885
imp 2886 89
imp 108 2887
imp 2883 2888
all 2889
spec 125 2089 767
spec 2890 2243 2891
spec 2878 350 2892
= 2089 2243
imp 2448 2650
spec 110 2089 767
spec 2895 2243 2896
= 1 1587
= 1587 1
+ 51 213
+ 605 2900
= 2901 1
+ 51 688
= 2903 435
refl 2322
law 2905
subst 2904 2088 2250 2503 2906
+ 605 435
+ 51 2331
= 2908 2909
+ 648 8
+ 648 1
+ 5 2912
= 2911 2913
all 2914
spec 34 500 767
spec 2915 51 2916
spec 2910 127 2917
subst 2902 2322 2409 2907 2918
= 1587 2331
= 214 1
+ 1 213
= 755 2922
spec 15 127 767
spec 2923 51 2924
+ 213 51
= 1 2926
= 2926 1
s 1693
= 2929 176
refl 2351
law 2931
subst 2930 1839 127 1841 2932
addS 127 0
law 2934
subst 2928 2351 211 2933 2935
refl 2346
law 2937
subst 2927 2346 211 2936 2938
subst 2921 2346 2318 2925 2939
refl 2243
law 2941
subst 2920 211 2318 2940 2942
subst 2899 2319 2409 2919 2943
subst 2898 2243 2409 2944 2942
subst 2448 2409 2243 2945 2508
mp 2894 2897 2946
mp 2866 2893 2947
= 2270 500
imp 2949 89
all 2950
imp 2951 89
= 2872 605
imp 2953 89
all 2954
imp 2955 89
= 2331 5
imp 2957 89
all 2958
imp 2959 89
imp 2960 2876
imp 2956 2961
+ 1579 1
= 2963 17
imp 2964 89
all 2965
imp 2966 89
= 2963 5
imp 2968 89
all 2969
imp 2970 89
imp 108 2971
imp 2967 2972
all 2973
spec 125 2243 767
spec 2974 350 2975
spec 2962 350 2976
mp 2862 2977 767
= 350 350
= 500 1
imp 2980 2960
spec 110 350 767
spec 2981 350 2982
refl 350
law 2984
mp 2979 2983 2985
mp 2952 2978 2986
mp 2862 2948 2987
mp 2637 2857 2988
mp 2680 2827 2989
mp 2641 2675 2990
mp 2637 2991 2988
mp 2602 2632 2992
= 2629 2047
= 2593 1
imp 2995 2613
spec 110 2629 767
spec 2996 2047 2997
= 1 2372
= 2372 1
* 213 351
* 17 500
* 350 3002
= 3003 1
* 213 350
* 5 3005
= 1 2593
* 2425 350
* 17 350
* 3009 1
* 17 2559
= 3010 3011
* 148 1
* 112 59
= 3013 3014
all 3015
spec 86 5 767
spec 3016 213 3017
spec 3012 350 3018
= 2593 2033
= 2559 1980
spec 66 213 767
spec 3021 5 3022
refl 2629
law 3024
subst 3020 2529 2425 3023 3025
subst 2995 3008 3006 3019 3026
subst 3007 2629 3006 3027 3025
* 2592 1
* 350 70
= 3029 3030
* 500 5
* 3032 1
* 500 59
= 3033 3034
all 3035
spec 86 213 767
spec 3036 5 3037
spec 3031 350 3038
subst 3007 2629 3001 3039 3025
subst 3004 2629 3008 3026 3040
subst 3004 3008 3006 3019 3041
subst 3004 3006 2629 3028 3042
= 2372 2559
refl 2047
law 3045
subst 3044 112 351 767 3046
subst 3000 3001 2629 3043 3047
subst 2999 2047 2629 3048 3046
mp 2994 2998 3049
mp 2598 2993 3050
mp 2382 2591 3051
intro 3052
mp 2091 767 767
intro 3054
intro 3055
mp 2093 767 3056
intro 3057
dne 3058
mp 2091 3053 3059
intro 3060
mp 2087 767 767
intro 3062
intro 3063
mp 2093 767 3064
intro 3065
dne 3066
mp 2087 3061 3067
intro 3068
mp 2094 3069 767
mp 2376 767 3070
intro 3071
gen 3072
mp 2096 2371 3073
intro 3074
dne 3075
intro 3076
mp 1909 767 767
intro 3078
intro 3079
mp 1911 767 3080
intro 3081
dne 3082
mp 1909 3077 3083
intro 3084
mp 1907 767 767
intro 3086
intro 3087
mp 1911 767 3088
intro 3089
dne 3090
mp 1907 3085 3091
intro 3092
mp 1912 3093 767
mp 2051 767 3094
intro 3095
gen 3096
mp 1914 2046 3097
intro 3098
dne 3099
intro 3100
intro 3101
intro 3102
gen 3103
gen 3104
intro 3105
gen 3106
mp 1628 1877 3107
intro 3108
gen 3109
gen 3110
gen 3111
mp 736 1543 3112
intro 3113
imp 852 664
all 3115
all 3116
imp 3117 1202
imp 3118 89
imp 3119 89
imp 345 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 17 1482
imp 3129 89
imp 3128 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 903 1893
all 3136
all 3137
imp 3138 1229
imp 3139 89
imp 3140 89
imp 345 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 112 1908
imp 3150 89
imp 3149 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
* 214 17
s 3157
= 7 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 5
= 112 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
all 3172
= 213 273
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 271 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
all 3183
spec 462 5 767
spec 3184 1 3185
spec 460 112 3186
imp 1006 1965
all 3188
all 3189
imp 3190 1338
imp 3191 89
imp 3192 89
imp 345 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
= 127 1980
imp 3202 89
imp 3201 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
spec 3206 1 767
= 127 338
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 336 3214
imp 3215 89
= 350 273
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 271 3221
imp 3222 89
= 350 656
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 655 3228
imp 3229 89
imp 3223 3230
imp 852 3231
all 3232
all 3233
= 160 874
imp 3235 89
all 3236
imp 3237 89
+ 879 17
= 127 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 3246 89
imp 3234 3247
imp 3248 89
imp 3249 89
imp 3216 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
spec 3147 17 767
* 51 17
s 3257
= 330 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 51
= 112 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
* 159 127
s 3272
= 7 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 5
= 213 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
* 354 127
s 3287
= 608 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 606
= 213 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3286 3301
imp 504 3302
all 3303
all 3304
imp 3305 3172
imp 3306 89
imp 3307 89
imp 3271 3308
imp 3309 89
spec 3253 5 767
mp 3271 767 767
= 374 1027
imp 3313 89
all 3314
imp 3315 89
* 234 213
s 3317
= 7 3318
imp 3319 89
all 3320
imp 3321 89
* 1 3318
+ 3323 5
= 350 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3322 3329
imp 3330 89
s 234
* 3332 213
s 3333
= 651 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 649
= 350 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3331 3347
imp 3316 3348
= 160 1756
imp 3350 89
all 3351
imp 3352 89
* 159 350
s 3354
= 7 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 5
= 500 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
* 354 350
s 3369
= 1880 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 1878
= 500 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3368 3383
imp 3353 3384
all 3385
spec 3386 5 767
spec 3349 1 3387
= 2270 924
imp 3389 89
all 3390
imp 3391 89
= 374 605
imp 3393 89
all 3394
imp 3395 89
= 374 5
imp 3397 89
all 3398
imp 3399 89
imp 2960 3400
imp 3396 3401
= 212 17
imp 3403 89
all 3404
imp 3405 89
= 212 5
imp 3407 89
all 3408
imp 3409 89
imp 108 3410
imp 3406 3411
all 3412
spec 125 6 767
spec 3413 350 3414
spec 3402 464 3415
mp 504 3416 767
spec 102 350 767
mp 3392 3417 3418
mp 1547 3388 3419
mp 3286 3420 767
intro 3421
intro 3422
gen 3423
gen 3424
mp 3305 767 3425
mp 3171 3426 767
intro 3427
mp 3307 3312 3428
intro 3429
mp 3310 3311 3430
intro 3431
mp 3255 3256 3432
intro 3433
mp 3149 767 3434
* 1551 17
s 3436
= 353 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 351
= 112 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
= 212 3437
imp 3451 89
all 3452
imp 3453 89
+ 3442 127
= 112 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
* 1922 112
s 3463
= 819 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 213
= 127 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
= 7 3464
imp 3478 89
all 3479
imp 3480 89
+ 3469 5
= 127 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3481 3487
imp 3488 89
= 127 1
imp 3489 3490
imp 3477 3491
s 924
* 3493 127
s 3494
= 160 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 17
= 213 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
= 7 3495
imp 3509 89
all 3510
imp 3511 89
+ 3500 5
= 213 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 104
imp 3508 3521
all 3522
= 160 3318
imp 3524 89
all 3525
imp 3526 89
+ 3323 17
= 350 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3331 104
imp 3535 3536
all 3537
all 3538
= 500 302
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 300 3544
imp 3545 89
= 500 314
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 313 3551
imp 3552 89
imp 3553 104
imp 3546 3554
all 3555
all 3556
all 3557
spec 327 17 767
spec 3558 5 3559
spec 3539 211 3560
spec 3523 112 3561
spec 3492 1908 3562
mp 3462 3563 767
= 819 214
imp 3565 89
all 3566
imp 3567 89
= 1418 464
imp 3569 89
all 3570
imp 3571 89
* 464 112
s 3573
= 7 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 5
= 127 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
= 577 3464
imp 3588 89
all 3589
imp 3590 89
+ 3469 575
= 127 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3587 3599
imp 3572 3600
imp 1547 3302
all 3602
spec 3603 127 767
spec 3601 1 3604
spec 92 211 767
mp 3568 3605 3606
mp 3171 3607 767
mp 3450 3564 3608
mp 3150 3435 3609
intro 3610
mp 3153 3209 3611
intro 3612
mp 3208 767 3613
intro 3614
gen 3615
mp 3173 3187 3616
intro 3617
dne 3618
intro 3619
mp 487 767 767
intro 3621
intro 3622
mp 594 767 3623
intro 3624
dne 3625
mp 487 3620 3626
intro 3627
mp 593 767 767
intro 3629
intro 3630
mp 594 767 3631
intro 3632
dne 3633
mp 593 3628 3634
intro 3635
mp 595 767 767
intro 3637
intro 3638
mp 597 767 3639
intro 3640
dne 3641
mp 595 3636 3642
intro 3643
mp 345 767 767
intro 3645
intro 3646
mp 597 767 3647
intro 3648
dne 3649
mp 345 3644 3650
intro 3651
mp 598 3652 767
mp 3156 767 3653
intro 3654
gen 3655
mp 600 767 3656
intro 3657
dne 3658
mp 3135 767 3659
intro 3660
gen 3661
mp 603 767 3662
intro 3663
dne 3664
intro 3665
gen 3666
gen 3667
gen 3668
mp 647 3114 3669
intro 3670
imp 1547 418
all 3672
all 3673
imp 3674 1567
imp 3675 89
imp 3676 89
imp 345 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 374 1553
imp 3686 89
all 3687
imp 3688 89
+ 1558 112
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 3674 3698
imp 3699 89
imp 3700 89
imp 345 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 104
imp 3685 3710
all 3711
all 3712
imp 573 3713
all 3714
imp 421 1644
imp 3716 89
imp 3717 89
imp 345 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 432 104
imp 3726 3727
all 3728
all 3729
ind 573
= 17 1
= 1 5
spec 433 1 767
mp 432 3734 767
refl 1
law 3736
subst 3733 1 51 3735 3737
spec 433 5 767
mp 3726 3739 767
subst 3732 51 1 3738 3740
intro 3741
intro 3742
gen 3743
gen 3744
mp 3730 3731 3745
= 17 239
imp 3747 89
imp 1213 3748
imp 3749 89
imp 3750 89
all 3751
imp 1918 418
all 3753
all 3754
imp 3755 1938
imp 3756 89
imp 3757 89
imp 345 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
= 5 222
imp 3767 89
imp 1240 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3766 3773
spec 544 17 767
spec 3774 5 3775
mp 3685 3776 767
= 17 222
imp 3778 89
imp 1240 3779
imp 3780 89
imp 3781 89
all 3782
= 212 1924
imp 3784 89
all 3785
imp 3786 89
+ 1929 127
= 17 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
imp 3795 89
imp 3755 3796
imp 3797 89
imp 3798 89
imp 345 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3353 418
all 3808
all 3809
* 3493 5
s 3811
= 374 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 112
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3810 3826
imp 3827 89
imp 3828 89
imp 345 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
* 214 1
= 5 3838
imp 3839 89
imp 1349 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3837 3845
spec 544 112 767
spec 3846 5 3847
mp 3807 3848 767
= 112 17
= 3157 1
= 1 112
mp 3778 767 767
intro 3853
intro 3854
mp 3780 767 3855
intro 3856
dne 3857
subst 3852 17 222 3858 777
= 3157 3838
imp 1216 2693
imp 3861 89
imp 3862 89
imp 345 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 1325 2720
imp 3872 89
imp 3873 89
imp 345 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 1349 3732
imp 3882 3883
spec 1810 5 767
spec 3884 1 3885
= 112 219
imp 3887 89
imp 3871 3888
mp 3871 767 767
intro 3890
intro 3891
mp 3889 767 3892
intro 3893
dne 3894
mp 3871 3886 3895
mp 1240 767 767
intro 3897
intro 3898
mp 3780 767 3899
intro 3900
dne 3901
mp 1240 3896 3902
refl 219
law 3904
subst 3860 5 1 3903 3905
subst 3851 222 17 3859 3906
mp 3887 767 767
intro 3908
intro 3909
mp 3889 767 3910
intro 3911
dne 3912
subst 3490 219 17 3907 3913
mp 3850 767 3914
intro 3915
gen 3916
mp 3783 3849 3917
intro 3918
dne 3919
mp 37 767 3920
intro 3921
gen 3922
mp 3752 3777 3923
intro 3924
dne 3925
intro 3926
intro 3927
gen 3928
gen 3929
intro 3930
gen 3931
mp 3715 3746 3932
mp 574 3671 3933
intro 3934
imp 3752 89
= 112 222
imp 3937 89
imp 1240 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
= 127 3838
imp 3944 89
imp 1349 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
spec 3948 1 767
= 350 410
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 409 3956
imp 3957 89
imp 3223 3958
imp 852 3959
all 3960
all 3961
imp 3962 3247
imp 3963 89
imp 3964 89
imp 3216 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
spec 1238 17 767
= 405 3288
imp 3972 89
all 3973
imp 3974 89
+ 3293 403
= 213 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3286 3983
imp 504 3984
all 3985
all 3986
imp 3987 3172
imp 3988 89
imp 3989 89
imp 3271 3990
imp 3991 89
spec 3968 5 767
+ 1420 1
= 3994 3334
imp 3995 89
all 3996
imp 3997 89
+ 3339 1419
= 350 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 3331 4006
imp 3316 4007
= 405 3370
imp 4009 89
all 4010
imp 4011 89
+ 3375 403
= 500 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 3368 4020
imp 3353 4021
all 4022
spec 4023 5 767
spec 4008 1 4024
mp 1547 4025 3419
mp 3286 4026 767
intro 4027
intro 4028
gen 4029
gen 4030
mp 3987 767 4031
mp 3171 4032 767
intro 4033
mp 3989 3312 4034
intro 4035
mp 3992 3993 4036
intro 4037
mp 3970 3971 4038
intro 4039
mp 1240 767 4040
+ 509 1
= 4042 3437
imp 4043 89
all 4044
imp 4045 89
+ 3442 508
= 112 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
spec 3492 222 3562
mp 3462 4055 767
+ 874 1
= 4057 3464
imp 4058 89
all 4059
imp 4060 89
+ 3469 873
= 127 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 3587 4069
imp 3572 4070
imp 1547 3984
all 4072
spec 4073 127 767
spec 4071 1 4074
mp 3568 4075 3606
mp 3171 4076 767
mp 4054 4056 4077
mp 3937 4041 4078
intro 4079
mp 3940 3951 4080
intro 4081
mp 3950 767 4082
intro 4083
gen 4084
mp 3173 3187 4085
intro 4086
dne 4087
intro 4088
mp 489 767 3623
intro 4090
dne 4091
mp 487 4089 4092
intro 4093
mp 471 767 767
intro 4095
intro 4096
mp 489 767 4097
intro 4098
dne 4099
mp 471 4094 4100
intro 4101
mp 490 767 767
intro 4103
intro 4104
mp 492 767 4105
intro 4106
dne 4107
mp 490 4102 4108
intro 4109
mp 492 767 3647
intro 4111
dne 4112
mp 345 4110 4113
intro 4114
mp 493 4115 767
mp 3943 767 4116
intro 4117
gen 4118
mp 495 767 4119
intro 4120
dne 4121
mp 3936 767 4122
intro 4123
gen 4124
mp 498 767 4125
intro 4126
dne 4127
intro 4128
gen 4129
gen 4130
mp 545 3935 4131
intro 4132
imp 289 89
all 4134
* 296 1
+ 4136 5
= 4137 17
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 313 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
* 176 5
spec 451 4148 767
spec 4147 17 4149
imp 321 89
all 4151
imp 4152 89
spec 4151 1 767
= 4137 213
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 313 4159
imp 4160 89
imp 4161 321
* 159 213
s 4163
= 7 4164
imp 4165 89
all 4166
imp 4167 89
* 4164 1
+ 4169 5
= 4170 350
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
* 1 4164
+ 4178 5
= 350 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4168 4184
imp 4185 89
imp 4177 4186
all 4187
= 282 500
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 271 4193
imp 4194 89
= 500 273
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 271 4200
imp 4201 89
imp 4195 4202
all 4203
all 4204
spec 456 112 767
spec 4205 17 4206
spec 4188 5 4207
spec 4162 1 4208
mp 289 4209 767
mp 280 4154 4210
intro 4211
mp 4153 767 4212
intro 4213
gen 4214
mp 4135 4150 4215
intro 4216
dne 4217
gen 4218
gen 4219
gen 4220
mp 463 4133 4221
intro 4222
mp 271 767 767
intro 4224
intro 4225
mp 288 767 4226
intro 4227
dne 4228
mp 271 767 4229
mp 286 767 767
intro 4231
intro 4232
mp 288 767 4233
intro 4234
dne 4235
spec 304 1 767
= 213 1
* 296 5
+ 4239 17
= 4240 42
= 4136 301
spec 66 267 767
spec 4242 1 4243
refl 282
law 4245
subst 4241 281 272 4244 4246
= 1 4240
subst 4248 282 127 767 4246
subst 4238 282 273 4247 4249
mp 274 4237 4250
intro 4251
mp 306 767 4252
intro 4253
gen 4254
mp 285 4236 4255
intro 4256
dne 4257
mp 277 4230 4258
intro 4259
intro 4260
gen 4261
gen 4262
gen 4263
gen 4264
mp 457 4223 4265
intro 4266
= 252 159
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 251 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 450 4277
all 4278
= 7 159
imp 4280 89
all 4281
imp 4282 89
+ 535 5
= 4284 0
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
ind 450
+ 58 0
= 4296 0
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 439 4301
imp 4302 89
spec 4292 0 767
spec 439 1 767
mp 439 767 4305
* 176 0
+ 4307 0
= 4308 0
spec 4298 0 767
* 6 0
+ 4311 0
= 4312 1
mul0 176
law 4314
add0 4307
law 4316
subst 4313 4307 0 4315 4317
mp 4309 4310 4318
intro 4319
mp 4300 4306 4320
intro 4321
mp 4303 4304 4322
intro 4323
mp 4294 4295 4324
= 7 211
imp 4326 89
all 4327
imp 4328 89
+ 222 5
= 4330 234
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
mp 444 767 767
intro 4341
intro 4342
mp 446 767 4343
intro 4344
dne 4345
= 7 214
imp 4347 89
all 4348
imp 4349 89
+ 3838 5
= 4351 211
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
= 6 234
imp 4362 89
+ 354 1
= 4364 211
imp 4365 89
all 4366
imp 4367 89
+ 222 159
= 4369 234
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
spec 4359 6 767
= 160 211
imp 4378 89
all 4379
imp 4380 89
= 159 1
imp 4382 89
+ 3332 1
= 4384 5
imp 4385 89
all 4386
imp 4387 89
imp 4383 4388
imp 3400 4389
spec 198 6 767
spec 4390 234 4391
mp 4381 4392 767
mp 4363 4393 767
mp 4368 767 4394
+ 239 6
= 4396 159
spec 4371 1 767
+ 219 159
= 4399 1
s 252
+ 219 17
s 4402
= 4403 176
refl 4401
law 4405
subst 4404 252 17 767 4406
addS 239 5
law 4408
subst 4400 4401 159 4407 4409
mp 4397 4398 4410
intro 4411
mp 4373 4395 4412
intro 4413
mp 4376 4377 4414
intro 4415
mp 4361 767 4416
intro 4417
= 435 211
imp 4419 89
all 4420
imp 4421 89
+ 222 0
= 4423 234
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
spec 4359 0 767
spec 439 112 767
mp 4422 767 4432
* 234 176
+ 4434 0
= 4435 159
spec 4425 176 767
* 211 6
+ 4438 0
= 4439 1
+ 239 234
+ 219 211
= 4442 1
+ 64 1
+ 64 159
= 4444 4445
= 1 211
= 1 159
refl 6
law 4449
subst 4448 6 234 767 4450
refl 234
law 4452
subst 4447 234 6 4451 4453
+ 58 6
refl 4455
law 4456
subst 4446 6 234 4454 4457
subst 4443 4396 159 4410 4458
mulS 234 1
law 4460
add0 4434
law 4462
subst 4440 4434 4441 4461 4463
subst 4440 4441 159 4459 4464
mp 4436 4437 4465
intro 4466
mp 4427 4433 4467
intro 4468
mp 4430 4431 4469
intro 4470
mp 4361 767 4471
intro 4472
mp 4363 4418 4473
intro 4474
dne 4475
mp 4361 767 4476
intro 4477
gen 4478
mp 443 4346 4479
intro 4480
dne 4481
intro 4482
mp 251 767 767
intro 4484
intro 4485
mp 446 767 4486
intro 4487
dne 4488
mp 251 4483 4489
mp 4340 767 4490
intro 4491
gen 4492
mp 449 767 4493
intro 4494
dne 4495
intro 4496
gen 4497
mp 4279 4325 4498
gen 4499
mp 452 4267 4500
intro 4501
imp 97 439
spec 166 0 767
spec 4503 1 4504
spec 97 1 767
mp 97 4505 4506
gen 4507
mp 440 4502 4508
intro 4509
= 5 51
= 17 51
= 212 3258
imp 4513 89
all 4514
imp 4515 89
+ 3263 127
= 112 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
= 7 3258
imp 4525 89
all 4526
imp 4527 89
+ 3263 5
= 112 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 772
imp 4524 4537
s 1452
= 160 4539
imp 4540 89
all 4541
imp 4542 89
* 1 4539
+ 4544 17
= 127 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4543 4550
imp 4551 89
= 7 4539
imp 4553 89
all 4554
imp 4555 89
+ 4544 5
= 127 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 104
imp 4552 4565
all 4566
= 350 302
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 300 4572
imp 4573 89
= 350 314
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 313 4579
imp 4580 89
imp 4581 104
imp 4574 4582
all 4583
all 4584
all 4585
spec 327 5 767
spec 4586 1 4587
spec 325 0 4588
spec 4567 17 4589
spec 4538 51 4590
mp 386 4591 767
mp 345 4592 767
intro 4593
mp 386 767 767
intro 4595
intro 4596
mp 422 767 4597
intro 4598
dne 4599
mp 386 4594 4600
intro 4601
mp 421 767 767
intro 4603
intro 4604
mp 422 767 4605
intro 4606
dne 4607
mp 421 4602 4608
intro 4609
mp 423 767 767
intro 4611
intro 4612
mp 425 767 4613
intro 4614
dne 4615
mp 423 4610 4616
intro 4617
mp 425 767 3647
intro 4619
dne 4620
mp 345 4618 4621
intro 4622
mp 426 4623 767
mp 4512 767 4624
intro 4625
gen 4626
mp 428 767 4627
intro 4628
dne 4629
mp 4511 767 4630
intro 4631
gen 4632
mp 431 767 4633
intro 4634
dne 4635
intro 4636
gen 4637
mp 434 4510 4638
intro 4639
mp 388 767 4597
intro 4641
dne 4642
mp 386 4594 4643
intro 4644
mp 373 767 767
intro 4646
intro 4647
mp 388 767 4648
intro 4649
dne 4650
mp 373 4645 4651
intro 4652
mp 389 767 767
intro 4654
intro 4655
mp 391 767 4656
intro 4657
dne 4658
mp 389 4653 4659
intro 4660
mp 391 767 3647
intro 4662
dne 4663
mp 345 4661 4664
intro 4665
mp 392 4666 767
mp 4512 767 4667
intro 4668
gen 4669
mp 394 767 4670
intro 4671
dne 4672
mp 4511 767 4673
intro 4674
gen 4675
mp 397 767 4676
intro 4677
dne 4678
intro 4679
gen 4680
gen 4681
mp 402 4640 4682
intro 4683
+ 4136 17
= 4685 213
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 300 4690
imp 4691 89
* 211 213
s 4693
= 374 4694
imp 4695 89
all 4696
imp 4697 89
* 4694 1
+ 4699 112
= 4700 350
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
= 7 4694
imp 4708 89
all 4709
imp 4710 89
+ 4699 5
= 4712 350
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 3732
imp 4707 4720
* 214 350
s 4722
= 160 4723
imp 4724 89
all 4725
imp 4726 89
* 4723 1
+ 4728 17
= 4729 500
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
= 7 4723
imp 4737 89
all 4738
imp 4739 89
+ 4728 5
= 4741 500
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 104
imp 4736 4749
all 4750
= 240 605
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 238 4756
imp 4757 89
= 252 605
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 251 4763
imp 4764 89
imp 4765 104
imp 4758 4766
all 4767
all 4768
spec 264 127 767
spec 4769 266 4770
spec 4751 5 4771
spec 4721 1 4772
* 1 4694
+ 4774 5
= 350 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4711 4780
imp 4781 89
imp 4782 4719
* 3355 1
+ 4784 5
= 4785 500
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 3359 4790
imp 4791 89
imp 3368 4792
all 4793
= 605 273
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 271 4799
imp 4800 89
= 282 605
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 271 4806
imp 4807 89
imp 4801 4808
all 4809
all 4810
spec 293 127 767
spec 4811 112 4812
spec 4794 17 4813
spec 4783 5 4814
mp 309 4815 767
mp 4692 4773 4816
spec 4783 1 4814
mp 321 4818 767
mp 4161 4817 4819
intro 4820
intro 4821
gen 4822
gen 4823
gen 4824
gen 4825
gen 4826
mp 328 4684 4827
intro 4828
mp 279 767 4226
intro 4830
dne 4831
mp 271 767 4832
mp 277 767 767
intro 4834
intro 4835
mp 279 767 4836
intro 4837
dne 4838
spec 4687 1 767
= 4240 1
= 1 213
refl 127
law 4843
subst 4842 127 273 767 4844
subst 4841 273 127 4845 4247
mp 283 4840 4846
intro 4847
mp 4689 767 4848
intro 4849
gen 4850
mp 276 4839 4851
intro 4852
dne 4853
mp 286 4833 4854
intro 4855
intro 4856
gen 4857
gen 4858
gen 4859
gen 4860
mp 294 4829 4861
intro 4862
imp 224 89
all 4864
= 220 4402
+ 1 112
= 2342 4867
= 127 112
imp 4868 4869
= 2922 13
= 213 5
imp 4871 4872
all 4873
spec 46 112 767
spec 4874 17 4875
spec 4870 219 4876
+ 3157 127
= 4878 1
= 350 1
+ 3838 112
+ 3157 112
= 4881 4882
= 1 17
= 8 112
imp 4885 89
all 4886
imp 4887 89
imp 4888 3732
imp 121 4889
spec 202 5 767
spec 4890 1 4891
= 374 214
imp 4893 89
all 4894
imp 4895 89
= 212 464
imp 4897 89
all 4898
imp 4899 89
+ 508 112
= 4901 350
+ 3838 127
= 4903 350
imp 4904 187
imp 4902 4905
imp 4900 4906
= 819 924
imp 4908 89
all 4909
imp 4910 89
+ 873 127
= 4912 500
* 464 1
+ 4914 213
= 4915 500
imp 4916 187
imp 4913 4917
imp 4911 4918
all 4919
= 1418 1027
imp 4921 89
all 4922
imp 4923 89
+ 925 213
= 4925 605
* 924 1
+ 4927 17
= 4928 605
imp 4929 187
imp 4926 4930
imp 4924 4931
all 4932
all 4933
= 212 1756
imp 4935 89
all 4936
imp 4937 89
+ 1028 112
= 4939 648
* 1027 1
+ 4941 17
= 4942 648
imp 4943 187
imp 4940 4944
imp 4938 4945
all 4946
all 4947
all 4948
= 220 679
= 223 679
imp 4951 187
imp 4950 4952
imp 218 4953
all 4954
all 4955
all 4956
all 4957
spec 232 213 767
spec 4958 127 4959
spec 4949 17 4960
spec 4934 112 4961
spec 4920 1 4962
spec 4907 5 4963
mp 4896 4964 767
mp 224 4965 767
mp 221 4966 767
mp 108 4892 4967
= 819 464
imp 4969 89
all 4970
imp 4971 89
= 4878 350
= 4881 350
imp 4974 4888
imp 4973 4975
imp 4972 4976
= 1418 924
imp 4978 89
all 4979
imp 4980 89
+ 873 213
= 4982 500
+ 4914 127
= 4984 500
imp 4985 187
imp 4983 4986
imp 4981 4987
all 4988
+ 924 1
= 4990 1027
imp 4991 89
all 4992
imp 4993 89
+ 925 350
= 4995 605
imp 4996 4930
imp 4994 4997
all 4998
all 4999
spec 4949 112 4960
spec 5000 17 5001
spec 4989 5 5002
spec 4977 1 5003
mp 218 5004 767
mp 221 5005 767
mp 224 5006 767
mp 187 4968 5007
refl 5
law 5009
subst 4884 5 1 5008 5010
subst 3733 1 5 5011 3737
refl 4402
law 5013
subst 4883 5 1 5012 5014
= 1 4901
refl 223
law 5017
subst 5016 223 213 767 5018
subst 4880 223 4402 5015 5019
subst 4879 213 4402 5020 767
mp 4866 4877 5021
mp 3850 767 5022
intro 5023
gen 5024
mp 4865 767 5025
intro 5026
dne 5027
mp 37 767 5028
intro 5029
gen 5030
mp 243 767 5031
intro 5032
dne 5033
intro 5034
mp 256 767 767
intro 5036
intro 5037
mp 258 767 5038
intro 5039
dne 5040
mp 256 5035 5041
intro 5042
mp 258 767 4486
intro 5044
dne 5045
mp 251 5043 5046
intro 5047
mp 259 5048 767
intro 5049
mp 244 767 767
intro 5051
intro 5052
mp 246 767 5053
intro 5054
dne 5055
mp 244 5050 5056
intro 5057
mp 238 767 767
intro 5059
intro 5060
mp 246 767 5061
intro 5062
dne 5063
mp 238 5058 5064
intro 5065
mp 247 5066 767
intro 5067
intro 5068
gen 5069
gen 5070
gen 5071
gen 5072
mp 265 4863 5073
intro 5074
s 4878
+ 5076 1
= 5077 4878
imp 5078 89
all 5079
imp 5080 89
spec 172 220 767
+ 4901 1
= 5083 4878
imp 5084 89
all 5085
imp 5086 89
= 5077 4901
imp 5088 89
all 5089
imp 5090 89
+ 3573 213
s 5092
+ 5093 1
* 464 17
+ 5095 127
= 5094 5096
imp 5097 89
all 5098
imp 5099 89
+ 5096 1
= 5101 5
imp 5102 89
all 5103
imp 5104 89
= 5094 5
imp 5106 89
all 5107
imp 5108 89
imp 5105 5109
imp 5100 5110
* 924 127
+ 5112 350
s 5113
+ 5114 1
= 5115 17
imp 5116 89
all 5117
imp 5118 89
= 5115 5
imp 5120 89
all 5121
imp 5122 89
imp 108 5123
imp 5119 5124
all 5125
s 220
spec 125 5127 767
spec 5126 223 5128
spec 5111 220 5129
+ 3157 214
+ 5131 1
= 5132 4901
imp 5133 89
all 5134
imp 5135 89
= 5077 5131
imp 5137 89
all 5138
imp 5139 89
+ 3573 464
= 5094 5141
imp 5142 89
all 5143
imp 5144 89
+ 5141 1
= 5146 5
imp 5147 89
all 5148
imp 5149 89
imp 5150 5109
imp 5145 5151
spec 5126 4442 5128
spec 5152 223 5153
+ 3157 211
+ 5155 1
= 5156 5131
imp 5157 89
all 5158
imp 5159 89
= 5077 5155
imp 5161 89
all 5162
imp 5163 89
+ 3573 214
= 5094 5165
imp 5166 89
all 5167
imp 5168 89
+ 5165 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
imp 5174 5109
imp 5169 5175
+ 219 234
spec 5126 5177 5128
spec 5176 4442 5178
= 5127 5177
= 5076 1
imp 5181 5109
spec 110 5127 767
spec 5182 5177 5183
= 1 5155
addS 219 112
law 5186
refl 5177
law 5188
subst 5185 5177 5127 5187 5189
mp 5180 5184 5190
mp 5164 5179 5191
+ 3157 1
= 5193 3157
imp 5194 89
all 5195
imp 5196 89
+ 3573 1
= 5198 3573
imp 5199 89
all 5200
imp 5201 89
= 819 5
imp 5203 89
all 5204
imp 5205 89
+ 3573 5
= 5170 5207
imp 5208 89
all 5209
imp 5210 89
imp 5206 5211
imp 5202 5212
+ 5112 1
= 5214 5112
imp 5215 89
all 5216
imp 5217 89
+ 5112 17
+ 5219 1
+ 5112 5
= 5220 5221
imp 5222 89
all 5223
imp 5224 89
imp 108 5225
imp 5218 5226
all 5227
* 1027 213
+ 5229 1
= 5230 112
imp 5231 89
all 5232
imp 5233 89
+ 5229 17
+ 5235 1
= 5236 135
imp 5237 89
all 5238
imp 5239 89
imp 108 5240
imp 5234 5241
all 5242
all 5243
spec 144 219 767
spec 5244 219 5245
spec 5228 234 5246
spec 5213 211 5247
spec 92 219 767
mp 5197 5248 5249
mp 218 5250 767
mp 5160 5192 5251
mp 5140 5154 5252
+ 508 1
= 5254 4901
imp 5255 89
all 5256
imp 5257 89
= 5132 508
imp 5259 89
all 5260
imp 5261 89
= 5146 5095
imp 5263 89
all 5264
imp 5265 89
+ 5095 1
= 5267 5
imp 5268 89
all 5269
imp 5270 89
imp 5271 5150
imp 5266 5272
+ 5112 924
+ 5274 1
= 5275 17
imp 5276 89
all 5277
imp 5278 89
= 5275 5
imp 5280 89
all 5281
imp 5282 89
imp 108 5283
imp 5279 5284
all 5285
spec 125 4442 767
spec 5286 222 5287
spec 5273 223 5288
* 214 159
+ 5290 1
= 5291 508
imp 5292 89
all 5293
imp 5294 89
= 5132 5290
imp 5296 89
all 5297
imp 5298 89
* 464 234
= 5146 5300
imp 5301 89
all 5302
imp 5303 89
+ 5300 1
= 5305 5
imp 5306 89
all 5307
imp 5308 89
imp 5309 5150
imp 5304 5310
spec 5286 4438 5287
spec 5311 222 5312
= 4442 4438
= 5131 1
imp 5315 5150
spec 110 4442 767
spec 5316 4438 5317
= 1 5290
mulS 211 5
law 5320
refl 4438
law 5322
subst 5319 4438 4442 5321 5323
mp 5314 5318 5324
mp 5299 5313 5325
= 5305 873
imp 5327 89
all 5328
imp 5329 89
imp 3400 5330
imp 3572 5331
= 4990 924
imp 5333 89
all 5334
imp 5335 89
* 924 17
+ 5337 1
= 5338 925
imp 5339 89
all 5340
imp 5341 89
imp 108 5342
imp 5336 5343
all 5344
+ 1027 1
= 5346 112
imp 5347 89
all 5348
imp 5349 89
* 1027 17
+ 5351 1
= 5352 148
imp 5353 89
all 5354
imp 5355 89
imp 108 5356
imp 5350 5357
all 5358
all 5359
spec 157 211 767
spec 5360 211 5361
spec 5345 6 5362
spec 5332 1 5363
mp 3568 5364 3606
mp 195 5365 767
mp 5295 5326 5366
mp 5262 5289 5367
= 223 223
spec 5256 17 767
mp 5369 5370 5018
intro 5371
mp 5258 5368 5372
mp 5136 5253 5373
mp 5091 5130 5374
= 223 220
= 4901 1
imp 5377 5105
spec 110 223 767
spec 5378 220 5379
= 1 4878
refl 220
law 5382
subst 5381 220 213 767 5383
subst 5377 213 220 5384 767
mp 5376 5380 5385
mp 5087 5375 5386
mp 5081 5082 5387
intro 5388
imp 187 89
spec 209 1 767
spec 208 5 5391
mp 5390 5392 767
mp 195 5389 5393
intro 5394
dne 5395
intro 5396
intro 5397
intro 5398
gen 5399
gen 5400
gen 5401
gen 5402
gen 5403
gen 5404
mp 233 5075 5405
intro 5406
imp 3733 89
spec 198 1 767
spec 197 5 5409
imp 121 89
imp 5411 4888
spec 189 5 767
spec 5412 1 5413
mp 183 5414 767
mp 187 5410 5415
imp 3732 121
spec 110 5 767
spec 5417 1 5418
subst 3733 1 5 767 3737
mp 104 5419 5420
mp 108 767 5421
intro 5422
mp 5408 5416 5423
intro 5424
gen 5425
gen 5426
mp 210 5407 5427
intro 5428
= 160 17
imp 5430 89
all 5431
imp 5432 89
spec 172 5 767
= 374 17
imp 5435 89
all 5436
imp 5437 89
imp 108 3400
imp 5438 5439
spec 3413 1 3414
spec 5440 5 5441
imp 3732 89
imp 5443 3400
imp 121 5444
spec 198 5 767
spec 5445 1 5446
mp 108 5447 767
mp 191 5448 767
mp 195 5442 5449
mp 187 5450 767
mp 5433 5434 5451
intro 5452
dne 5453
intro 5454
intro 5455
gen 5456
gen 5457
mp 203 5429 5458
intro 5459
spec 181 1 767
mp 175 5461 767
= 212 112
imp 5463 89
all 5464
imp 5465 89
spec 5464 1 767
+ 211 5
= 5468 1
= 1 133
refl 135
law 5471
subst 5470 135 17 767 5472
subst 3852 17 135 5473 777
= 5468 128
subst 4884 5 176 767 5010
+ 51 4867
+ 112 176
+ 127 6
= 1 5479
= 5479 1
+ 112 435
+ 127 1473
= 5483 1
+ 51 113
+ 127 5
+ 51 5486
= 5487 435
spec 2343 1 2344
refl 5485
law 5490
subst 5488 113 4867 5489 5491
spec 2257 1 2263
subst 5484 5485 5477 5492 5493
= 5479 128
= 6 1
+ 1 51
spec 15 1 767
spec 14 51 5498
+ 5 51
= 1 5500
= 5500 1
+ 1 0
s 5503
+ 5 0
s 5505
= 5506 176
add0 1
law 5508
refl 5504
law 5510
subst 5507 5503 1 5509 5511
addS 1 0
law 5513
subst 5502 5504 176 5512 5514
refl 5497
law 5516
subst 5501 5497 176 5515 5517
subst 5496 5497 435 5499 5518
refl 5478
law 5520
subst 5495 176 435 5519 5521
subst 5481 5482 5477 5494 5522
subst 5480 5478 5477 5523 5521
+ 2316 1
+ 2318 5
= 5526 1
+ 2318 1
= 5528 2256
+ 1473 1
+ 51 8
= 5530 5531
all 5532
spec 23 51 767
spec 5533 112 5534
spec 5529 1 5535
subst 5527 5485 5477 5492 5536
= 5468 13
refl 374
law 5539
subst 5538 234 2316 2364 5540
subst 5469 5525 5477 5537 5541
subst 5469 5477 5478 5524 5542
subst 5475 176 5 5476 5543
subst 5469 135 17 5474 5544
mp 5435 5467 5545
intro 5546
mp 5466 767 5547
intro 5548
gen 5549
mp 179 5462 5550
intro 5551
dne 5552
mp 5438 767 5553
intro 5554
= 112 113
subst 3733 1 0 767 3737
= 1 2349
+ 17 0
add0 17
law 5560
refl 5559
law 5562
subst 5558 5559 17 5561 5563
subst 5556 0 1 5557 5564
subst 772 25 5 767 5565
mp 37 767 5566
intro 5567
dne 5568
mp 5438 767 5569
intro 5570
mp 175 5555 5571
intro 5572
dne 5573
mp 5438 767 5574
intro 5575
gen 5576
mp 107 767 5577
intro 5578
dne 5579
intro 5580
intro 5581
gen 5582
gen 5583
mp 199 5460 5584
intro 5585
imp 195 89
= 8 159
imp 5588 89
all 5589
imp 5590 89
imp 5587 5591
all 5592
imp 189 5593
all 5594
imp 97 89
= 8 0
imp 5597 89
all 5598
imp 5599 89
imp 5596 5600
all 5601
ind 189
mp 97 767 4506
intro 5604
dne 5605
intro 5606
gen 5607
mp 5602 5603 5608
= 25 234
imp 5610 89
all 5611
imp 5612 89
= 8 211
imp 5614 89
all 5615
imp 5616 89
spec 166 1 767
spec 165 17 5618
imp 752 89
= 8 127
imp 5621 89
all 5622
imp 5623 89
imp 5620 5624
spec 5625 1 767
= 212 6
imp 5627 89
all 5628
imp 5629 89
imp 752 5630
spec 166 17 767
spec 5631 1 5632
mp 121 5633 767
subst 3410 176 5 5476 5634
mp 5438 767 5635
intro 5636
mp 5411 5626 5637
mp 4888 5619 5638
subst 5617 176 5 5476 5639
mp 5613 767 5640
intro 5641
gen 5642
mp 179 5462 5643
intro 5644
dne 5645
mp 5591 767 5646
intro 5647
= 8 234
imp 5649 89
all 5650
imp 5651 89
spec 97 6 767
subst 5652 0 1 5557 5653
mp 5591 767 5654
intro 5655
mp 175 5648 5656
intro 5657
dne 5658
intro 5659
gen 5660
intro 5661
gen 5662
mp 5595 5609 5663
mp 190 5586 5664
intro 5665
= 176 0
imp 5667 89
= 6 176
imp 5669 89
all 5670
imp 5671 89
imp 5668 5672
imp 181 5673
all 5674
= 0 0
imp 5676 89
= 0 176
imp 5678 89
all 5679
imp 5680 89
imp 5677 5681
ind 181
refl 0
law 5684
mp 5676 767 5685
intro 5686
dne 5687
intro 5688
mp 5682 5683 5689
= 176 176
spec 5670 1 767
refl 176
law 5693
mp 5691 5692 5694
intro 5695
intro 5696
intro 5697
gen 5698
mp 5675 5690 5699
mp 182 5666 5700
intro 5701
nz 1
law 5703
+ 5 176
= 5705 5505
+ 1 6
= 5707 5503
= 6 0
imp 5708 5709
+ 1 159
= 5711 13
= 159 5
imp 5712 5713
all 5714
spec 46 176 767
spec 5715 0 5716
spec 5710 5 5717
+ 17 6
= 5719 1
+ 159 5
= 5721 1
= 1 5559
add0 5
law 5724
refl 5505
law 5726
subst 5723 5505 5 5725 5727
subst 5722 5 5505 5728 767
+ 51 13
= 1 5721
+ 51 17
+ 5732 5
= 5733 1
+ 51 18
= 5735 435
= 25 42
spec 15 5 767
spec 5737 1 5738
refl 5531
law 5740
subst 5736 8 13 5739 5741
+ 5732 1
+ 51 25
= 5743 5744
spec 5533 5 5534
spec 5745 1 5746
subst 5734 5531 5730 5742 5747
= 5721 13
spec 5737 51 5738
+ 17 51
= 1 5751
= 5751 1
s 5559
= 5754 176
refl 5506
law 5756
subst 5755 5505 5 5725 5757
addS 5 0
law 5759
subst 5753 5506 6 5758 5760
refl 5500
law 5762
subst 5752 5500 6 5761 5763
subst 4382 5500 1473 5750 5764
refl 7
law 5766
subst 5749 6 1473 5765 5767
subst 5722 5530 5730 5748 5768
subst 5731 7 5730 5769 5767
+ 5 435
+ 17 1473
= 5772 1
+ 17 435
= 5774 5744
+ 112 8
+ 5 113
= 5776 5777
all 5778
spec 34 5 767
spec 5779 51 5780
spec 5775 1 5781
subst 5773 5531 5730 5742 5782
= 5719 25
refl 5705
law 5785
subst 5784 176 435 5519 5786
subst 5720 5771 5730 5783 5787
subst 5720 5730 7 5770 5788
subst 5720 7 5505 5729 5789
mp 5706 5718 5790
mp 5667 5704 5791
mp 89 767 5792
intro 5793
gen 5794
mp 170 767 5795
intro 5796
dne 5797
intro 5798
gen 5799
mp 173 5702 5800
intro 5801
= 374 159
imp 5803 89
all 5804
imp 5805 89
spec 5804 1 767
+ 234 5
= 5808 176
= 1 135
refl 25
law 5811
subst 5810 25 5 767 5812
subst 4884 5 25 5813 5010
= 5808 1
+ 51 42
s 25
s 135
= 1 5818
= 5818 1
+ 42 51
+ 5 112
+ 5822 51
= 5823 1
+ 1 5732
= 5771 5531
spec 34 1 767
spec 33 51 5827
spec 5826 17 5828
+ 1 5751
+ 5 2341
= 5831 8
= 113 4867
spec 15 17 767
spec 5833 51 5834
refl 5830
law 5836
subst 5832 5751 5732 5835 5837
+ 5822 1
= 5839 5777
spec 23 1 767
spec 22 17 5841
spec 5840 51 5842
subst 5824 5830 5825 5838 5843
subst 5824 5825 5816 5829 5844
s 42
= 1 5823
+ 42 0
s 5848
+ 5822 0
s 5850
= 5851 176
add0 42
law 5853
refl 5849
law 5855
subst 5852 5848 42 5854 5856
addS 42 0
law 5858
subst 5824 5849 5846 5857 5859
refl 5821
law 5861
subst 5847 5821 5846 5860 5862
= 5818 176
spec 5833 1 5834
refl 5817
law 5866
subst 5864 25 42 5865 5867
subst 5820 5846 5821 5863 5868
subst 5820 5821 5816 5845 5869
subst 5819 5817 5816 5870 5867
+ 2316 5
= 5872 1
+ 51 135
= 5874 435
refl 5744
law 5876
subst 5875 25 42 5865 5877
= 5525 5485
spec 5533 17 5534
spec 5879 1 5880
subst 5873 5744 5816 5878 5881
= 5808 13
= 234 1
= 1 2341
= 2341 1
= 2350 176
refl 5754
law 5888
subst 5887 5559 17 5561 5889
addS 17 0
law 5891
subst 5886 5754 159 5890 5892
refl 5751
law 5894
subst 5885 5751 159 5893 5895
subst 5884 5751 5732 5835 5896
refl 160
law 5898
subst 5883 159 5732 5897 5899
subst 5815 5743 5816 5882 5900
subst 5815 5816 5817 5871 5901
subst 5809 25 5 5814 5902
mp 161 5807 5903
intro 5904
mp 5806 767 5905
intro 5906
gen 5907
mp 107 767 5908
intro 5909
dne 5910
intro 5911
gen 5912
gen 5913
mp 167 5802 5914
intro 5915
+ 2047 1
= 5917 146
imp 5918 89
all 5919
imp 5920 89
+ 2372 1
= 5922 2047
imp 5923 89
all 5924
imp 5925 89
* 5 112
+ 5927 2526
+ 2047 5928
= 5929 146
spec 5924 5928 767
* 17 127
+ 5932 64
+ 2372 5933
= 5934 636
+ 350 17
= 1 5936
refl 2281
law 5938
subst 5937 2281 127 767 5939
subst 4842 127 2281 5940 4844
* 5936 5
+ 5932 5942
+ 2372 5943
* 5936 1
= 5944 5945
= 1 5486
refl 113
law 5948
subst 5947 113 17 767 5949
subst 3852 17 113 5950 777
= 5944 1
* 112 213
+ 5927 5953
+ 1908 5954
+ 64 5955
* 2281 113
* 5936 5486
= 1 5958
= 5958 1
+ 5 213
* 5961 4867
+ 17 350
+ 5 127
* 5963 5964
= 5965 1
+ 64 5927
+ 1908 5953
+ 5967 5968
+ 780 5932
* 127 350
+ 351 5971
+ 5970 5972
= 5973 1
+ 5927 5968
+ 64 5975
+ 5932 5972
+ 780 5977
= 5978 781
+ 351 1
+ 5932 5980
+ 5932 1
+ 351 5982
= 5981 5983
+ 5953 8
+ 5953 1
+ 5 5986
= 5985 5987
all 5988
spec 34 5927 767
spec 5989 1908 5990
spec 5984 5953 5991
refl 5976
law 5993
subst 5979 5975 5955 5992 5994
+ 5970 1
+ 780 5982
= 5996 5997
+ 790 5
+ 5999 1
+ 790 8
= 6000 6001
all 6002
spec 23 64 767
spec 6003 5927 6004
spec 5998 5968 6005
subst 5974 5976 5956 5995 6006
* 5 4867
* 213 4867
+ 6008 6009
* 17 5964
* 350 5964
+ 6011 6012
= 6013 1
+ 5967 6009
+ 5970 6012
= 6016 5996
= 6012 1
+ 2547 2047
* 350 5
+ 6020 2372
= 6021 1
+ 1908 2047
+ 351 2372
= 6024 5980
spec 3021 112 3022
refl 6023
law 6027
subst 6025 2047 5953 6026 6028
+ 1 2372
= 6021 6030
spec 3021 1 3022
refl 6019
law 6033
subst 6031 2547 1908 6032 6034
subst 6022 6023 5968 6029 6035
* 350 8
+ 6020 2559
= 6037 6038
* 500 8
+ 3032 2527
= 6040 6041
all 6042
spec 74 213 767
spec 6043 1 6044
spec 6039 112 6045
subst 6018 6019 5968 6036 6046
refl 6015
law 6048
subst 6017 6009 5968 6047 6049
+ 1 6012
= 6013 6051
= 6011 1
+ 59 5927
+ 69 5932
+ 1 5932
= 6055 6056
refl 6054
law 6058
subst 6057 59 64 1529 6059
* 112 8
+ 148 1846
= 6061 6062
all 6063
spec 74 5 767
spec 6064 1 6065
spec 72 112 6066
subst 6053 6054 5967 6060 6067
refl 6010
law 6069
subst 6052 6008 5967 6068 6070
subst 6014 6015 5969 6050 6071
* 5963 1
+ 70 2559
= 6073 6074
* 135 1
+ 1846 59
= 6076 6077
all 6078
spec 80 5 767
spec 6079 213 6080
spec 6075 4867 6081
subst 5966 6010 5969 6072 6082
subst 5966 5969 5956 6007 6083
* 5961 113
* 5963 5486
= 6086 6073
refl 6085
law 6088
subst 6087 113 4867 5489 6089
* 1 5486
= 5958 6091
+ 1 350
= 2457 6093
spec 15 213 767
spec 6094 5 6095
refl 5957
law 6097
subst 6092 2281 5961 6096 6098
subst 5960 6085 5962 6090 6099
subst 5960 5962 5956 6084 6100
subst 5959 5957 5956 6101 6098
+ 1908 5927
+ 64 6103
+ 5953 6104
+ 351 5932
+ 780 6106
+ 5971 6107
= 6108 1
+ 5953 6103
+ 64 6110
+ 5971 6106
+ 780 6112
= 6113 781
= 6112 1
+ 5953 5927
+ 1908 6116
+ 5971 5932
+ 351 6118
= 6119 5980
+ 5971 1
+ 1 5971
= 6121 6122
spec 15 5953 767
spec 6123 5927 6124
refl 6117
law 6126
subst 6120 6116 5954 6125 6127
+ 5971 5980
+ 351 6121
= 6129 6130
* 213 500
+ 6132 8
+ 6132 1
+ 5 6134
= 6133 6135
all 6136
spec 34 5953 767
spec 6137 1908 6138
spec 6131 5927 6139
subst 6115 6117 5955 6128 6140
refl 6111
law 6142
subst 6114 6110 5955 6141 6143
+ 5971 781
+ 780 6121
= 6145 6146
spec 6137 64 6138
spec 6147 6103 6148
subst 6109 6111 5956 6144 6149
* 2281 1
+ 5927 6151
+ 5953 6152
+ 5971 5943
= 6154 6121
= 5943 1
+ 64 1908
+ 5927 6157
+ 780 351
+ 5932 6159
= 6160 1
+ 5927 1908
+ 64 6162
+ 5932 351
+ 780 6164
= 6165 781
= 5982 6056
spec 15 5927 767
spec 6167 1908 6168
refl 6163
law 6170
subst 6166 6162 6103 6169 6171
+ 5932 781
= 6173 5997
spec 5989 64 5990
spec 6174 1908 6175
subst 6161 6163 6104 6172 6176
= 5943 5982
= 5942 1
* 5961 1
* 5963 5
= 6181 1
+ 59 2547
+ 69 6020
= 6184 1
+ 64 2547
+ 780 6020
= 6187 781
refl 6186
law 6189
subst 6188 2547 1908 6032 6190
+ 1 6020
= 6184 6192
refl 6183
law 6194
subst 6193 59 64 1529 6195
subst 6185 6186 6157 6191 6196
spec 6075 1 6081
subst 6182 6183 6157 6197 6198
= 5942 64
refl 6151
law 6201
subst 6200 2281 5961 6096 6202
subst 6179 6180 6157 6199 6203
refl 6152
law 6205
subst 6178 6151 6157 6204 6206
subst 6156 6158 6104 6177 6207
refl 6153
law 6209
subst 6155 6152 6104 6208 6210
+ 1 5943
= 5944 6212
+ 2047 6152
refl 6214
law 6215
subst 6213 2047 5953 6026 6216
subst 5952 6153 6105 6211 6217
subst 5952 6105 5956 6150 6218
subst 5952 5956 5957 6102 6219
subst 5946 113 17 5951 6220
subst 5935 2281 127 5941 6221
mp 5930 5931 6222
intro 6223
mp 5926 767 6224
intro 6225
gen 6226
mp 116 767 6227
intro 6228
dne 6229
mp 5921 767 6230
intro 6231
gen 6232
mp 131 767 6233
intro 6234
dne 6235
intro 6236
intro 6237
gen 6238
gen 6239
gen 6240
gen 6241
mp 158 5916 6242
intro 6243
+ 213 112
+ 6245 1
= 6246 133
imp 6247 89
all 6248
imp 6249 89
+ 350 127
+ 6251 1
= 6252 6245
imp 6253 89
all 6254
imp 6255 89
+ 6245 8
= 6257 133
spec 6254 8 767
+ 6251 18
= 6260 4867
+ 5936 1
= 6260 6262
= 6260 1
+ 112 213
+ 5 6265
+ 1 6266
+ 2281 113
+ 5936 5486
= 1 6269
= 6269 1
+ 5961 4867
+ 5963 5964
= 6273 1
+ 1 6265
+ 5 6275
spec 5779 1 5780
spec 32 6265 6277
+ 213 4867
+ 5 6279
+ 350 5964
+ 17 6281
= 6282 25
= 6281 1
+ 1 6245
+ 5 6251
= 6286 8
spec 6094 112 6095
refl 6285
law 6289
subst 6287 6245 6265 6288 6290
+ 500 8
+ 5 2270
= 6292 6293
all 6294
spec 34 213 767
spec 6295 1 6296
spec 2459 112 6297
subst 6284 6285 6275 6291 6298
refl 6280
law 6300
subst 6283 6279 6275 6299 6301
+ 5963 1
+ 17 2457
= 6303 6304
+ 135 1
= 6306 5776
all 6307
spec 23 5 767
spec 6308 213 6309
spec 6305 4867 6310
subst 6274 6280 6276 6302 6311
subst 6274 6276 6267 6278 6312
+ 5961 113
+ 5963 5486
= 6315 6303
refl 6314
law 6317
subst 6316 113 4867 5489 6318
+ 1 5486
= 6269 6320
refl 6268
law 6322
subst 6321 2281 5961 6096 6323
subst 6271 6314 6272 6319 6324
subst 6271 6272 6267 6313 6325
subst 6270 6268 6267 6326 6323
+ 6265 13
+ 127 350
+ 5 17
+ 6329 6330
= 6331 1
+ 1 5961
+ 112 6333
+ 5 5963
+ 127 6335
= 6336 1
+ 112 5961
+ 1 6338
+ 127 5963
+ 5 6340
= 6341 8
+ 127 25
+ 17 128
= 6343 6344
spec 2261 5 2262
spec 6345 213 6346
refl 6339
law 6348
subst 6342 6338 6266 6347 6349
+ 127 8
+ 5 128
= 6351 6352
spec 2261 1 2262
spec 6353 5961 6354
subst 6337 6339 6267 6350 6355
+ 213 13
+ 112 6357
+ 350 6330
+ 127 6359
= 6360 128
= 6359 1
+ 1 2281
+ 5 5936
= 6364 8
refl 6363
law 6366
subst 6365 2281 5961 6096 6367
spec 2459 5 6297
subst 6362 6363 6333 6368 6369
refl 6358
law 6371
subst 6361 6357 6333 6370 6372
+ 6329 1
+ 127 2457
= 6374 6375
spec 2284 213 2285
spec 6376 13 6377
subst 6332 6358 6334 6373 6378
subst 6332 6334 6267 6356 6379
+ 6265 8
+ 6329 18
= 6382 6374
refl 6381
law 6384
subst 6383 8 13 5739 6385
+ 1 18
= 6260 6387
refl 6257
law 6389
subst 6388 6245 6265 6288 6390
subst 6264 6381 6328 6386 6391
subst 6264 6328 6267 6380 6392
subst 6264 6267 6268 6327 6393
subst 6263 113 17 5951 6394
subst 6261 2281 127 5941 6395
mp 6258 6259 6396
intro 6397
mp 6256 767 6398
intro 6399
gen 6400
mp 116 767 6401
intro 6402
dne 6403
mp 6250 767 6404
intro 6405
gen 6406
mp 131 767 6407
intro 6408
dne 6409
intro 6410
intro 6411
gen 6412
gen 6413
gen 6414
gen 6415
mp 145 6244 6416
intro 6417
= 128 17
imp 6419 89
all 6420
imp 6421 89
= 755 112
imp 6423 89
all 6424
imp 6425 89
= 6351 17
spec 6424 8 767
+ 213 18
= 6429 1
= 6429 13
= 1 127
+ 213 17
= 1 6433
refl 5486
law 6435
subst 6434 5486 112 767 6436
refl 112
law 6438
subst 6432 112 5486 6437 6439
+ 1 5964
+ 5486 1
+ 6433 5
= 1 6443
= 6443 1
+ 5964 1
+ 17 213
+ 6447 5
= 6448 1
+ 5 2342
spec 32 127 6277
+ 17 2281
= 6452 25
spec 2923 1 2924
refl 6352
law 6455
subst 6453 128 2342 6454 6456
+ 6447 1
+ 17 755
= 6458 6459
spec 6308 127 6309
spec 6460 1 6461
subst 6449 6352 6450 6457 6462
subst 6449 6450 6441 6451 6463
= 6443 13
spec 2923 5 2924
refl 6442
law 6467
subst 6465 5486 5964 6466 6468
subst 6445 6446 6441 6464 6469
subst 6444 6442 6441 6470 6468
+ 127 13
+ 213 6330
= 6473 1
+ 5 6433
= 6475 8
refl 6320
law 6477
subst 6476 5486 5964 6466 6478
spec 2460 1 2461
spec 2260 5 6480
subst 6474 6320 6441 6479 6481
= 6429 755
refl 6351
law 6484
subst 6483 8 13 5739 6485
subst 6430 6472 6441 6482 6486
subst 6430 6441 6442 6471 6487
subst 6431 5486 112 6440 6488
subst 6430 113 17 5951 6489
mp 6427 6428 6490
intro 6491
mp 6426 767 6492
intro 6493
gen 6494
mp 116 767 6495
intro 6496
dne 6497
mp 6422 767 6498
intro 6499
gen 6500
mp 116 767 6501
intro 6502
dne 6503
intro 6504
intro 6505
gen 6506
gen 6507
gen 6508
mp 126 6418 6509
intro 6510
= 5505 1
spec 106 0 767
= 5559 1
subst 6514 5 1 767 5725
mp 6512 6513 6515
intro 6516
intro 6517
gen 6518
gen 6519
mp 111 6511 6520
intro 6521
= 5497 176
spec 100 51 767
= 1 6
subst 6525 176 435 5519 5694
subst 5502 435 176 6526 5499
mp 6523 6524 6527
intro 6528
gen 6529
mp 103 6522 6530
intro 6531
spec 95 1 767
spec 3 1 767
mp 3 6533 6534
intro 6535
gen 6536
mp 98 6532 6537
intro 6538
= 5503 1
spec 90 0 767
mp 6540 6541 5509
intro 6542
gen 6543
mp 93 6539 6544
intro 6545
* 69 176
* 5 176
* 17 6548
= 6547 6549
imp 84 6550
all 6551
* 59 0
* 1 0
* 5 6554
= 6553 6555
ind 84
* 69 0
= 6558 1
= 0 1
* 5 0
* 17 0
= 6562 70
= 1 6561
mul0 1
law 6565
refl 6554
law 6567
subst 6564 6554 0 6566 6568
refl 6561
law 6570
subst 6563 0 6554 6569 6571
= 1 6562
mul0 5
law 6574
subst 6573 6561 0 6575 6571
subst 6560 6561 6555 6572 6576
mul0 59
law 6578
subst 6559 0 6555 6577 6579
mp 6556 6557 6580
* 1097 6
= 6582 1
+ 82 69
* 1097 5
+ 6585 1097
= 6586 1
+ 83 69
* 112 69
+ 6589 1097
= 6590 1
+ 59 5
* 17 6592
+ 69 17
* 112 6594
= 6595 1846
* 17 6
= 1 6597
mulS 5 1
law 6599
refl 6548
law 6601
subst 6598 6548 6592 6600 6602
refl 6593
law 6604
subst 6596 6592 6548 6603 6605
= 1 6595
+ 69 1
* 112 6608
+ 6589 1846
= 6609 6610
* 127 8
* 127 5
+ 6613 2526
= 6612 6614
all 6615
spec 74 17 767
spec 6616 59 6617
spec 6611 5 6618
subst 6607 6593 6588 6619 6605
subst 6591 6593 6549 6606 6620
+ 1 1097
= 6586 6622
refl 6584
law 6624
subst 6623 82 83 767 6625
subst 6587 6588 6549 6621 6626
mulS 69 1
law 6628
subst 6583 6584 6549 6627 6629
intro 6630
gen 6631
mp 6552 6581 6632
gen 6633
gen 6634
mp 87 6546 6635
intro 6636
+ 112 17
* 6638 5
= 6639 1
* 1 18
* 5 6638
= 6642 1
+ 1526 64
+ 5927 780
= 6645 1
+ 70 64
+ 148 780
+ 148 1
= 6648 6649
spec 66 1 767
spec 65 5 6651
refl 6647
law 6653
subst 6650 64 59 6652 6654
+ 1 780
= 6645 6656
spec 65 17 6651
refl 6644
law 6659
subst 6657 1526 70 6658 6660
subst 6646 6647 77 6655 6661
* 5 113
+ 5927 59
= 6663 6664
spec 73 17 2428
spec 6665 5 6666
subst 6643 6644 77 6662 6667
* 6638 1
* 1 6638
= 6669 6670
spec 66 18 767
spec 6671 1 6672
subst 6640 6641 77 6668 6673
gen 6674
gen 6675
gen 6676
mp 81 6637 6677
intro 6678
* 17 5705
* 17 176
+ 69 6681
= 6680 6682
imp 72 6683
all 6684
* 5 5503
+ 59 6561
= 6686 6687
ind 72
* 17 5505
= 6690 1
= 69 1
+ 59 0
+ 69 0
= 6694 6608
refl 6693
law 6696
subst 6695 0 6561 6576 6697
= 1 6694
add0 59
law 6700
subst 6699 6693 59 6701 6697
subst 6692 6693 6687 6698 6702
= 6690 70
refl 6686
law 6705
subst 6704 5503 1 5509 6706
subst 6691 59 6687 6703 6707
mp 6688 6689 6708
* 112 5719
= 6710 1
* 17 9
s 18
* 112 6713
= 6714 1
+ 68 17
* 112 18
+ 6717 112
= 6718 1
+ 71 17
+ 1097 148
+ 6721 112
= 6722 1
+ 70 17
+ 69 6724
+ 148 112
+ 1097 6726
= 6727 2663
* 112 6
= 1 6729
mulS 17 1
law 6731
refl 6681
law 6733
subst 6730 6681 6724 6732 6734
refl 6725
law 6736
subst 6728 6724 6681 6735 6737
+ 6721 1
+ 1097 6649
= 6739 6740
* 127 112
+ 6742 5
+ 6743 1
+ 6742 8
= 6744 6745
all 6746
spec 23 69 767
spec 6747 70 6748
spec 6741 17 6749
subst 6723 6725 6682 6738 6750
= 6718 4867
refl 6716
law 6753
subst 6752 68 71 767 6754
subst 6719 6720 6682 6751 6755
mulS 17 8
law 6757
subst 6715 6716 6682 6756 6758
= 6710 1846
addS 5 1
law 6761
refl 6680
law 6763
subst 6760 5705 9 6762 6764
subst 6711 6712 6682 6759 6765
intro 6766
gen 6767
mp 6685 6709 6768
gen 6769
gen 6770
mp 75 6679 6771
intro 6772
= 6548 4148
imp 65 6774
all 6775
= 6554 48
ind 65
= 6561 1
* 0 5
= 1 6780
spec 49 1 767
refl 48
law 6783
subst 6781 48 0 6782 6784
subst 6779 0 48 6785 6566
mp 6777 6778 6786
= 6597 1
= 6594 1
+ 64 5
* 6 17
= 1 6791
spec 62 1 767
spec 61 5 6793
refl 4148
law 6795
subst 6792 4148 6790 6794 6796
= 6594 42
refl 6592
law 6799
subst 6798 59 64 767 6800
subst 6789 6790 4148 6797 6801
subst 6788 6592 4148 6802 6600
intro 6803
gen 6804
mp 6776 6787 6805
gen 6806
mp 67 6773 6807
intro 6808
* 6 176
+ 6548 176
= 6810 6811
imp 61 6812
all 6813
+ 6554 0
= 4307 6815
ind 61
= 4311 1
+ 6561 0
= 1 6819
add0 6554
law 6821
refl 6815
law 6823
subst 6820 6815 6554 6822 6824
subst 6560 6554 6815 6825 6569
subst 6818 0 6815 6826 4315
mp 6816 6817 6827
* 159 6
= 6829 1
+ 403 159
= 6831 1
+ 60 6
+ 69 5
+ 6834 159
= 6835 1
+ 60 5
s 6837
+ 6834 17
s 6839
= 6840 1
+ 6592 1
s 6842
+ 6594 5
s 6844
= 6845 1
+ 6592 176
+ 6594 6
= 6848 5707
refl 6847
law 6850
subst 6849 6592 6548 6603 6851
= 1 6848
addS 6592 1
law 6854
subst 6853 6847 6843 6855 6851
subst 6846 6847 6811 6852 6856
= 6840 176
+ 6834 1
+ 6608 5
= 6859 6860
+ 1097 5
+ 6862 1
+ 2663 5
= 6863 6864
all 6865
spec 29 59 767
spec 6866 1 6867
spec 6861 5 6868
refl 6838
law 6870
subst 6858 6837 6842 6869 6871
subst 6841 6843 6811 6857 6872
addS 60 5
law 6874
subst 6836 6838 6811 6873 6875
= 6831 5711
subst 6877 58 60 767 4457
subst 6832 6833 6811 6876 6878
mulS 6 1
law 6880
subst 6830 4455 6811 6879 6881
intro 6882
gen 6883
mp 6814 6828 6884
gen 6885
mp 63 6809 6886
intro 6887
* 51 176
= 6889 176
imp 56 6890
all 6891
* 51 0
= 6893 0
ind 56
mul0 51
law 6896
mp 6894 6895 6897
* 51 6
= 6899 1
+ 55 51
+ 331 51
= 6902 1
+ 55 0
s 6904
+ 331 0
s 6906
= 6907 1
s 55
= 332 176
refl 6909
law 6911
subst 6910 55 1 767 6912
= 6907 176
add0 55
law 6915
refl 6905
law 6917
subst 6914 6904 55 6916 6918
subst 6908 6909 176 6913 6919
addS 55 0
law 6921
subst 6903 6905 176 6920 6922
mulS 51 1
law 6924
subst 6900 6901 176 6923 6925
intro 6926
gen 6927
mp 6892 6898 6928
mp 57 6888 6929
intro 6930
= 2417 1
+ 6554 1
+ 6561 5
= 6934 1
= 6934 13
refl 6933
law 6937
subst 6936 6554 0 6566 6938
subst 6935 2 1 6534 6939
mulS 1 0
law 6941
subst 6932 6933 1 6940 6942
gen 6943
mp 54 6931 6944
intro 6945
* 0 176
= 6947 0
imp 49 6948
all 6949
* 0 0
= 6951 0
ind 49
mul0 0
law 6954
mp 6952 6953 6955
* 0 6
= 6957 1
+ 48 0
+ 6780 0
= 6960 1
add0 48
law 6962
subst 6961 48 0 767 6963
mulS 0 1
law 6965
subst 6958 6959 0 6964 6966
intro 6967
gen 6968
mp 6950 6956 6969
mp 50 6946 6970
intro 6971
= 113 25
imp 6973 3850
= 128 8
= 127 5
imp 6975 6976
all 6977
spec 40 17 767
spec 6978 5 6979
spec 6974 1 6980
= 135 1
= 5822 1
spec 14 5 5498
subst 6983 13 8 6984 767
subst 6982 42 8 6985 5865
mp 36 6981 6986
intro 6987
gen 6988
gen 6989
gen 6990
mp 47 6972 6991
intro 6992
+ 17 176
= 6994 5705
imp 6995 37
imp 38 6996
all 6997
= 5505 5503
imp 6999 104
ind 38
subst 6514 5503 1 5509 767
subst 3732 5505 1 7002 5728
intro 7003
mp 7000 7001 7004
= 5817 9
inj 25 8
law 7007
+ 112 6
= 7009 1
subst 7010 5705 9 6762 767
= 1 7009
addS 17 1
law 7013
refl 6994
law 7015
subst 7012 6994 5817 7014 7016
subst 5820 6994 9 7011 7017
mp 7006 7008 7018
mp 36 767 7019
intro 7020
intro 7021
gen 7022
mp 6998 7005 7023
gen 7024
gen 7025
mp 41 6993 7026
intro 7027
+ 112 18
= 7029 1
+ 6638 5
= 7031 1
+ 6330 1
+ 17 112
+ 7034 1
+ 17 113
= 7035 7036
spec 6308 17 6309
spec 7037 1 7038
= 7031 13
spec 5833 5 5834
refl 19
law 7042
subst 7040 18 6330 7041 7043
subst 7032 7033 31 7039 7044
= 1 7031
+ 6638 1
+ 112 25
= 7047 7048
= 6442 6351
all 7050
spec 23 17 767
spec 7051 5 7052
spec 7049 1 7053
subst 7046 19 20 7054 7043
subst 7030 19 31 7045 7055
gen 7056
gen 7057
gen 7058
mp 35 7028 7059
intro 7060
+ 17 13
+ 135 17
= 1 7063
spec 7051 1 7052
spec 6307 5 7065
refl 26
law 7067
subst 7064 26 7062 7066 7068
= 7029 113
refl 20
law 7071
subst 7070 8 13 5739 7072
subst 7030 7062 26 7069 7073
subst 7032 20 26 7074 7054
gen 7075
gen 7076
gen 7077
mp 30 7061 7078
intro 7079
+ 18 176
+ 17 5705
= 7081 7082
imp 21 7083
all 7084
+ 8 0
+ 5 5503
= 7086 7087
ind 21
+ 18 0
= 7090 1
= 18 25
= 1 5505
refl 5503
law 7094
subst 7093 5503 1 5509 7095
refl 8
law 7097
subst 7092 1 5503 7096 7098
add0 8
law 7100
subst 7091 8 7087 7099 7101
mp 7088 7089 7102
+ 6638 6
= 7104 1
s 19
s 7031
= 7107 1
s 20
s 7029
= 7110 1
+ 17 9
+ 112 6713
= 7113 113
= 1 5719
subst 7115 5705 9 6762 5786
refl 7112
law 7117
subst 7114 9 5705 7116 7118
= 1 7113
addS 17 8
law 7121
subst 7120 7112 7109 7122 7118
subst 7111 7112 7082 7119 7123
= 7107 176
refl 7106
law 7126
subst 7125 19 20 767 7127
subst 7108 7109 7082 7124 7128
addS 18 1
law 7130
subst 7105 7106 7082 7129 7131
intro 7132
gen 7133
mp 7085 7103 7134
gen 7135
gen 7136
mp 24 7080 7137
intro 7138
+ 176 5
= 5705 7140
imp 14 7141
all 7142
= 5503 2
ind 14
+ 0 5
= 1 7146
refl 2
law 7148
subst 7147 2 1 6534 7149
subst 6512 1 2 7150 5509
mp 7144 7145 7151
= 6713 1
s 13
+ 6 17
= 1 7155
spec 11 1 767
spec 10 5 7157
refl 7140
law 7159
subst 7156 7140 7154 7158 7160
= 6713 176
refl 9
law 7163
subst 7162 8 13 767 7164
subst 7153 7154 7140 7161 7165
subst 5720 9 7140 7166 6762
intro 7167
gen 7168
mp 7143 7152 7169
gen 7170
mp 16 7139 7171
intro 7172
+ 6 176
s 5705
= 7174 7175
imp 10 7176
all 7177
+ 176 0
= 7179 5504
ind 10
+ 6 0
= 7182 1
subst 5669 1 5503 7096 5694
add0 176
law 7185
subst 7183 176 5504 7184 7186
mp 7180 7181 7187
+ 159 6
= 7189 1
s 7
s 5721
= 7192 1
s 9
s 6713
= 7195 176
refl 7194
law 7197
subst 7196 9 5705 7116 7198
= 7192 176
refl 7191
law 7201
subst 7200 7 9 767 7202
subst 7193 7194 7175 7199 7203
addS 6 1
law 7205
subst 7190 7191 7175 7204 7206
intro 7207
gen 7208
mp 7178 7188 7209
gen 7210
mp 12 7173 7211
intro 7212
+ 0 176
= 7214 176
imp 3 7215
all 7216
+ 0 0
= 7218 0
ind 3
add0 0
law 7221
mp 7219 7220 7222
+ 0 6
= 7224 1
s 2
s 7146
= 7227 176
refl 7226
law 7229
subst 7228 2 1 767 7230
addS 0 1
law 7232
subst 7225 7226 176 7231 7233
intro 7234
gen 7235
mp 7217 7223 7236
mp 4 7213 7237"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * ((Nat.succ (Nat.succ 0)) * n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = (n2 * n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n1)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * ((Nat.succ (Nat.succ 0)) * n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 + n4) = (n2 * n3)))))))))) :=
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
