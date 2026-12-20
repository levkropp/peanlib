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
= 24 0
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
= 72 7
imp 73 9
all 74
imp 75 9
+ 14 31
= 13 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 76 82
imp 83 9
imp 84 9
imp 70 85
imp 86 9
imp 87 9
imp 22 88
imp 89 9
imp 90 9
all 91
imp 92 9
imp 93 9
all 94
imp 95 9
= 3 1
imp 96 97
all 98"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
* 154 5
s 345
+ 346 1
s 154
* 348 107
s 349
= 347 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 345
= 122 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 275 363
imp 344 364
all 365
all 366
+ 229 1
= 368 327
imp 369 89
all 370
imp 371 89
+ 332 107
= 17 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 372 378
imp 379 89
imp 380 89
imp 367 381
imp 382 89
imp 383 89
imp 340 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 389 89
all 390
imp 391 89
= 1 51
imp 392 393
all 394
hyp
spec 394 1 396
mp 392 397 396
intro 398
gen 399
intro 400
= 5 51
= 17 51
* 51 17
s 404
= 207 405
imp 406 89
all 407
imp 408 89
* 1 405
+ 410 122
= 107 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 409 416
imp 417 89
= 7 405
imp 419 89
all 420
imp 421 89
+ 410 5
= 107 423
imp 424 89
all 425
imp 426 89
imp 427 89
imp 422 428
imp 429 89
= 107 1
imp 430 431
imp 418 432
* 51 107
s 434
= 155 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 17
= 122 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
= 7 435
imp 449 89
all 450
imp 451 89
+ 440 5
= 122 453
imp 454 89
all 455
imp 456 89
imp 457 89
imp 452 458
imp 459 89
imp 460 99
imp 448 461
all 462
v n6
= 464 297
imp 465 89
all 466
imp 467 89
imp 468 89
imp 295 469
imp 470 89
= 464 309
imp 472 89
all 473
imp 474 89
imp 475 89
imp 308 476
imp 477 89
imp 478 99
imp 471 479
all 480
all 481
all 482
spec 322 5 396
spec 483 1 484
spec 320 0 485
spec 463 17 486
spec 433 51 487
mp 380 488 396
mp 340 489 396
intro 490
mp 380 396 396
intro 492
intro 493
mp 382 396 494
intro 495
dne 496
mp 380 491 497
intro 498
mp 367 396 396
intro 500
intro 501
mp 382 396 502
intro 503
dne 504
mp 367 499 505
intro 506
mp 383 396 396
intro 508
intro 509
mp 385 396 510
intro 511
dne 512
mp 383 507 513
intro 514
mp 340 396 396
intro 516
intro 517
mp 385 396 518
intro 519
dne 520
mp 340 515 521
intro 522
mp 386 523 396
mp 403 396 524
intro 525
gen 526
mp 388 396 527
intro 528
dne 529
mp 402 396 530
intro 531
gen 532
mp 391 396 533
intro 534
dne 535
intro 536
gen 537
mp 395 401 538
intro 539
* 291 1
+ 541 5
= 542 208
imp 543 89
all 544
imp 545 89
imp 546 89
imp 308 547
imp 548 89
+ 541 17
= 550 208
imp 551 89
all 552
imp 553 89
imp 554 89
imp 295 555
imp 556 89
* 206 208
s 558
= 368 559
imp 560 89
all 561
imp 562 89
* 559 1
+ 564 107
= 565 464
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
= 7 559
imp 573 89
all 574
imp 575 89
+ 564 5
= 577 464
imp 578 89
all 579
imp 580 89
imp 581 89
imp 576 582
imp 583 89
= 17 1
imp 584 585
imp 572 586
* 209 464
s 588
= 155 589
imp 590 89
all 591
imp 592 89
* 589 1
+ 594 17
v n7
= 595 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 593 601
imp 602 89
= 7 589
imp 604 89
all 605
imp 606 89
+ 594 5
= 608 596
imp 609 89
all 610
imp 611 89
imp 612 89
imp 607 613
imp 614 89
imp 615 99
imp 603 616
all 617
v n8
= 235 619
imp 620 89
all 621
imp 622 89
imp 623 89
imp 233 624
imp 625 89
= 247 619
imp 627 89
all 628
imp 629 89
imp 630 89
imp 246 631
imp 632 89
imp 633 99
imp 626 634
all 635
all 636
spec 259 122 396
spec 637 261 638
spec 618 5 639
spec 587 1 640
* 1 559
+ 642 5
= 464 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 576 648
imp 649 89
imp 650 584
* 154 464
s 652
= 7 653
imp 654 89
all 655
imp 656 89
* 1 653
+ 658 5
= 596 659
imp 660 89
all 661
imp 662 89
imp 663 89
imp 657 664
imp 665 89
* 653 1
+ 667 5
= 668 596
imp 669 89
all 670
imp 671 89
imp 672 89
imp 657 673
imp 674 89
imp 666 675
all 676
= 619 268
imp 678 89
all 679
imp 680 89
imp 681 89
imp 266 682
imp 683 89
= 277 619
imp 685 89
all 686
imp 687 89
imp 688 89
imp 266 689
imp 690 89
imp 684 691
all 692
all 693
spec 288 122 396
spec 694 107 695
spec 677 17 696
spec 651 5 697
mp 304 698 396
mp 557 641 699
spec 651 1 697
mp 316 701 396
mp 549 700 702
intro 703
intro 704
gen 705
gen 706
gen 707
gen 708
gen 709
mp 323 540 710
intro 711
mp 266 396 396
intro 713
intro 714
mp 274 396 715
intro 716
dne 717
mp 266 396 718
mp 272 396 396
intro 720
intro 721
mp 274 396 722
intro 723
dne 724
spec 552 1 396
* 291 5
+ 727 17
= 728 1
= 1 208
refl 122
law 731
subst 730 122 268 396 732
= 728 42
= 541 296
spec 66 262 396
spec 735 1 736
refl 277
law 738
subst 734 276 267 737 739
subst 729 268 122 733 740
mp 278 726 741
intro 742
mp 554 396 743
intro 744
gen 745
mp 271 725 746
intro 747
dne 748
mp 281 719 749
intro 750
intro 751
gen 752
gen 753
gen 754
gen 755
mp 289 712 756
intro 757
imp 219 89
all 759
= 107 17
+ 214 17
= 215 762
+ 1 122
+ 1 107
= 764 765
= 122 107
imp 766 767
+ 1 208
= 769 13
= 208 5
imp 770 771
all 772
spec 46 107 396
spec 773 17 774
spec 768 214 775
* 209 17
+ 777 122
= 778 1
= 464 1
* 209 1
+ 781 107
+ 777 107
= 782 783
= 1 5
= 1 17
= 8 107
imp 787 89
all 788
imp 789 89
imp 790 585
imp 116 791
spec 197 5 396
spec 792 1 793
= 368 209
imp 795 89
all 796
imp 797 89
s 464
= 207 799
imp 800 89
all 801
imp 802 89
* 209 5
+ 804 107
= 805 464
+ 781 122
= 807 464
imp 808 182
imp 806 809
imp 803 810
+ 209 1
s 596
= 812 813
imp 814 89
all 815
imp 816 89
* 799 5
+ 818 122
= 819 596
* 799 1
+ 821 208
= 822 596
imp 823 182
imp 820 824
imp 817 825
all 826
+ 799 1
s 619
= 828 829
imp 830 89
all 831
imp 832 89
* 813 5
+ 834 208
= 835 619
* 813 1
+ 837 17
= 838 619
imp 839 182
imp 836 840
imp 833 841
all 842
all 843
v n9
s 845
= 207 846
imp 847 89
all 848
imp 849 89
* 829 5
+ 851 107
= 852 845
* 829 1
+ 854 17
= 855 845
imp 856 182
imp 853 857
imp 850 858
all 859
all 860
all 861
v n10
= 215 863
= 218 863
imp 865 182
imp 864 866
imp 213 867
all 868
all 869
all 870
all 871
spec 227 208 396
spec 872 122 873
spec 862 17 874
spec 844 107 875
spec 827 1 876
spec 811 5 877
mp 798 878 396
mp 219 879 396
mp 216 880 396
mp 103 794 881
= 812 799
imp 883 89
all 884
imp 885 89
= 778 464
= 782 464
imp 888 790
imp 887 889
imp 886 890
= 828 813
imp 892 89
all 893
imp 894 89
+ 818 208
= 896 596
+ 821 122
= 898 596
imp 899 182
imp 897 900
imp 895 901
all 902
+ 813 1
= 904 829
imp 905 89
all 906
imp 907 89
+ 834 464
= 909 619
imp 910 840
imp 908 911
all 912
all 913
spec 862 107 874
spec 914 17 915
spec 903 5 916
spec 891 1 917
mp 213 918 396
mp 216 919 396
mp 219 920 396
mp 182 882 921
refl 5
law 923
subst 786 5 1 922 924
refl 1
law 926
subst 785 1 5 925 927
refl 762
law 929
subst 784 5 1 928 930
= 1 805
refl 218
law 933
subst 932 218 208 396 934
subst 780 218 762 931 935
subst 779 208 762 936 396
mp 763 776 937
mp 761 396 938
intro 939
gen 940
mp 760 396 941
intro 942
dne 943
mp 37 396 944
intro 945
gen 946
mp 238 396 947
intro 948
dne 949
intro 950
mp 251 396 396
intro 952
intro 953
mp 253 396 954
intro 955
dne 956
mp 251 951 957
intro 958
mp 246 396 396
intro 960
intro 961
mp 253 396 962
intro 963
dne 964
mp 246 959 965
intro 966
mp 254 967 396
intro 968
mp 239 396 396
intro 970
intro 971
mp 241 396 972
intro 973
dne 974
mp 239 969 975
intro 976
mp 233 396 396
intro 978
intro 979
mp 241 396 980
intro 981
dne 982
mp 233 977 983
intro 984
mp 242 985 396
intro 986
intro 987
gen 988
gen 989
gen 990
gen 991
mp 260 758 992
intro 993
s 778
+ 995 1
= 996 778
imp 997 89
all 998
imp 999 89
spec 167 215 396
+ 805 1
= 1002 778
imp 1003 89
all 1004
imp 1005 89
= 996 805
imp 1007 89
all 1008
imp 1009 89
* 799 107
+ 1011 208
s 1012
+ 1013 1
* 799 17
+ 1015 122
= 1014 1016
imp 1017 89
all 1018
imp 1019 89
+ 1016 1
= 1021 5
imp 1022 89
all 1023
imp 1024 89
= 1014 5
imp 1026 89
all 1027
imp 1028 89
imp 1025 1029
imp 1020 1030
* 813 122
+ 1032 464
s 1033
+ 1034 1
= 1035 17
imp 1036 89
all 1037
imp 1038 89
= 1035 5
imp 1040 89
all 1041
imp 1042 89
imp 103 1043
imp 1039 1044
all 1045
s 215
spec 120 1047 396
spec 1046 218 1048
spec 1031 215 1049
+ 777 209
+ 1051 1
= 1052 805
imp 1053 89
all 1054
imp 1055 89
= 996 1051
imp 1057 89
all 1058
imp 1059 89
+ 1011 799
= 1014 1061
imp 1062 89
all 1063
imp 1064 89
+ 1061 1
= 1066 5
imp 1067 89
all 1068
imp 1069 89
imp 1070 1029
imp 1065 1071
+ 214 206
spec 1046 1073 1048
spec 1072 218 1074
+ 777 206
+ 1076 1
= 1077 1051
imp 1078 89
all 1079
imp 1080 89
= 996 1076
imp 1082 89
all 1083
imp 1084 89
+ 1011 209
= 1014 1086
imp 1087 89
all 1088
imp 1089 89
+ 1086 1
= 1091 5
imp 1092 89
all 1093
imp 1094 89
imp 1095 1029
imp 1090 1096
+ 214 229
spec 1046 1098 1048
spec 1097 1073 1099
= 1047 1098
= 995 1
imp 1102 1029
spec 105 1047 396
spec 1103 1098 1104
= 1 1076
addS 214 107
law 1107
refl 1098
law 1109
subst 1106 1098 1047 1108 1110
mp 1101 1105 1111
mp 1085 1100 1112
+ 777 1
= 1114 777
imp 1115 89
all 1116
imp 1117 89
+ 1011 1
= 1119 1011
imp 1120 89
all 1121
imp 1122 89
= 812 5
imp 1124 89
all 1125
imp 1126 89
+ 1011 5
= 1091 1128
imp 1129 89
all 1130
imp 1131 89
imp 1127 1132
imp 1123 1133
+ 1032 1
= 1135 1032
imp 1136 89
all 1137
imp 1138 89
+ 1032 17
+ 1140 1
+ 1032 5
= 1141 1142
imp 1143 89
all 1144
imp 1145 89
imp 103 1146
imp 1139 1147
all 1148
* 829 208
+ 1150 1
= 1151 107
imp 1152 89
all 1153
imp 1154 89
+ 1150 17
+ 1156 1
= 1157 130
imp 1158 89
all 1159
imp 1160 89
imp 103 1161
imp 1155 1162
all 1163
all 1164
spec 139 214 396
spec 1165 214 1166
spec 1149 229 1167
spec 1134 206 1168
spec 92 214 396
mp 1118 1169 1170
mp 213 1171 396
mp 1081 1113 1172
mp 1060 1075 1173
+ 804 1
= 1175 805
imp 1176 89
all 1177
imp 1178 89
= 1052 804
imp 1180 89
all 1181
imp 1182 89
= 1066 1015
imp 1184 89
all 1185
imp 1186 89
+ 1015 1
= 1188 5
imp 1189 89
all 1190
imp 1191 89
imp 1192 1070
imp 1187 1193
+ 1032 813
+ 1195 1
= 1196 17
imp 1197 89
all 1198
imp 1199 89
= 1196 5
imp 1201 89
all 1202
imp 1203 89
imp 103 1204
imp 1200 1205
all 1206
spec 120 1073 396
spec 1207 217 1208
spec 1194 218 1209
* 209 154
+ 1211 1
= 1212 804
imp 1213 89
all 1214
imp 1215 89
= 1052 1211
imp 1217 89
all 1218
imp 1219 89
* 799 229
= 1066 1221
imp 1222 89
all 1223
imp 1224 89
+ 1221 1
= 1226 5
imp 1227 89
all 1228
imp 1229 89
imp 1230 1070
imp 1225 1231
* 206 6
spec 1207 1233 1208
spec 1232 217 1234
= 1073 1233
= 1051 1
imp 1237 1070
spec 105 1073 396
spec 1238 1233 1239
= 1 1211
mulS 206 5
law 1242
refl 1233
law 1244
subst 1241 1233 1073 1243 1245
mp 1236 1240 1246
mp 1220 1235 1247
= 812 209
imp 1249 89
all 1250
imp 1251 89
= 828 799
imp 1253 89
all 1254
imp 1255 89
= 368 5
imp 1257 89
all 1258
imp 1259 89
= 1226 818
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 1256 1265
= 904 813
imp 1267 89
all 1268
imp 1269 89
* 813 17
+ 1271 1
= 1272 834
imp 1273 89
all 1274
imp 1275 89
imp 103 1276
imp 1270 1277
all 1278
+ 829 1
= 1280 107
imp 1281 89
all 1282
imp 1283 89
* 829 17
+ 1285 1
= 1286 143
imp 1287 89
all 1288
imp 1289 89
imp 103 1290
imp 1284 1291
all 1292
all 1293
spec 152 206 396
spec 1294 206 1295
spec 1279 6 1296
spec 1266 1 1297
spec 92 206 396
mp 1252 1298 1299
mp 190 1300 396
mp 1216 1248 1301
mp 1183 1210 1302
= 218 218
spec 1177 17 396
mp 1304 1305 934
intro 1306
mp 1179 1303 1307
mp 1056 1174 1308
mp 1010 1050 1309
= 218 215
= 805 1
imp 1312 1025
spec 105 218 396
spec 1313 215 1314
= 1 778
refl 215
law 1317
subst 1316 215 208 396 1318
subst 1312 208 215 1319 396
mp 1311 1315 1320
mp 1006 1310 1321
mp 1000 1001 1322
intro 1323
imp 182 89
spec 204 1 396
spec 203 5 1326
mp 1325 1327 396
mp 190 1324 1328
intro 1329
dne 1330
intro 1331
intro 1332
intro 1333
gen 1334
gen 1335
gen 1336
gen 1337
gen 1338
gen 1339
mp 228 994 1340
intro 1341
imp 785 89
spec 193 1 396
spec 192 5 1344
imp 116 89
imp 1346 790
spec 184 5 396
spec 1347 1 1348
mp 178 1349 396
mp 182 1345 1350
imp 585 116
spec 105 5 396
spec 1352 1 1353
subst 785 1 5 396 927
mp 99 1354 1355
mp 103 396 1356
intro 1357
mp 1343 1351 1358
intro 1359
gen 1360
gen 1361
mp 205 1342 1362
intro 1363
= 155 17
imp 1365 89
all 1366
imp 1367 89
spec 167 5 396
= 368 17
imp 1370 89
all 1371
imp 1372 89
imp 103 1260
imp 1373 1374
= 207 17
imp 1376 89
all 1377
imp 1378 89
= 207 5
imp 1380 89
all 1381
imp 1382 89
imp 103 1383
imp 1379 1384
all 1385
spec 120 6 396
spec 1386 1 1387
spec 1375 5 1388
imp 585 89
imp 1390 1260
imp 116 1391
spec 193 5 396
spec 1392 1 1393
mp 103 1394 396
mp 186 1395 396
mp 190 1389 1396
mp 182 1397 396
mp 1368 1369 1398
intro 1399
dne 1400
intro 1401
intro 1402
gen 1403
gen 1404
mp 198 1364 1405
intro 1406
spec 176 1 396
mp 170 1408 396
= 207 107
imp 1410 89
all 1411
imp 1412 89
spec 1411 1 396
+ 206 5
= 1415 1
= 1 107
= 1 128
refl 130
law 1419
subst 1418 130 17 396 1420
refl 17
law 1422
subst 1417 17 130 1421 1423
= 1415 123
subst 786 5 171 396 924
+ 51 765
+ 107 171
+ 122 6
= 1 1429
= 1429 1
+ 51 1
+ 107 1432
+ 51 5
+ 122 1434
= 1435 1
+ 51 108
+ 122 5
+ 51 1438
= 1439 1432
= 123 764
spec 15 107 396
spec 1441 1 1442
refl 1437
law 1444
subst 1440 108 765 1443 1445
+ 122 1432
+ 51 123
= 1447 1448
+ 208 8
+ 208 1
+ 5 1451
= 1450 1452
all 1453
spec 34 107 396
spec 1454 51 1455
spec 1449 1 1456
subst 1436 1437 1427 1446 1457
= 1429 123
= 6 1
+ 1 51
spec 15 1 396
spec 14 51 1462
+ 5 51
= 1 1464
= 1464 1
+ 1 0
s 1467
+ 5 0
s 1469
= 1470 171
add0 1
law 1472
refl 1468
law 1474
subst 1471 1467 1 1473 1475
addS 1 0
law 1477
subst 1466 1468 171 1476 1478
refl 1461
law 1480
subst 1465 1461 171 1479 1481
subst 1460 1461 1432 1463 1482
refl 1428
law 1484
subst 1459 171 1432 1483 1485
subst 1431 1433 1427 1458 1486
subst 1430 1428 1427 1487 1485
+ 51 107
+ 1489 1
+ 51 122
+ 1491 5
= 1492 1
+ 1491 1
= 1494 1448
+ 1434 1
+ 51 8
= 1496 1497
all 1498
spec 23 51 396
spec 1499 107 1500
spec 1495 1 1501
subst 1493 1437 1427 1446 1502
= 1415 13
= 206 1
+ 107 51
spec 1441 51 1442
+ 122 51
= 1 1508
= 1508 1
+ 107 0
s 1511
+ 122 0
s 1513
= 1514 171
add0 107
law 1516
refl 1512
law 1518
subst 1515 1511 107 1517 1519
addS 107 0
law 1521
subst 1510 1512 229 1520 1522
refl 1506
law 1524
subst 1509 1506 229 1523 1525
subst 1505 1506 1489 1507 1526
refl 368
law 1528
subst 1504 229 1489 1527 1529
subst 1416 1490 1427 1503 1530
subst 1416 1427 1428 1488 1531
subst 1425 171 5 1426 1532
subst 1416 130 17 1424 1533
mp 1370 1414 1534
intro 1535
mp 1413 396 1536
intro 1537
gen 1538
mp 174 1409 1539
intro 1540
dne 1541
mp 1373 396 1542
intro 1543
= 107 108
subst 785 1 0 396 927
= 1 1511
+ 17 0
add0 17
law 1549
refl 1548
law 1551
subst 1547 1548 17 1550 1552
subst 1545 0 1 1546 1553
subst 431 25 5 396 1554
mp 37 396 1555
intro 1556
dne 1557
mp 1373 396 1558
intro 1559
mp 170 1544 1560
intro 1561
dne 1562
mp 1373 396 1563
intro 1564
gen 1565
mp 102 396 1566
intro 1567
dne 1568
intro 1569
intro 1570
gen 1571
gen 1572
mp 194 1407 1573
intro 1574
imp 190 89
= 8 154
imp 1577 89
all 1578
imp 1579 89
imp 1576 1580
all 1581
imp 184 1582
all 1583
imp 97 89
= 8 0
imp 1586 89
all 1587
imp 1588 89
imp 1585 1589
all 1590
ind 184
spec 97 1 396
mp 97 396 1593
intro 1594
dne 1595
intro 1596
gen 1597
mp 1591 1592 1598
= 25 229
imp 1600 89
all 1601
imp 1602 89
= 8 206
imp 1604 89
all 1605
imp 1606 89
spec 161 1 396
spec 160 17 1608
= 123 5
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
= 8 122
imp 1615 89
all 1616
imp 1617 89
imp 1614 1618
spec 1619 1 396
= 207 6
imp 1621 89
all 1622
imp 1623 89
imp 1613 1624
spec 161 17 396
spec 1625 1 1626
mp 116 1627 396
subst 1383 171 5 1426 1628
mp 1373 396 1629
intro 1630
mp 1346 1620 1631
mp 790 1609 1632
subst 1607 171 5 1426 1633
mp 1603 396 1634
intro 1635
gen 1636
mp 174 1409 1637
intro 1638
dne 1639
mp 1580 396 1640
intro 1641
= 8 229
imp 1643 89
all 1644
imp 1645 89
spec 97 6 396
subst 1646 0 1 1546 1647
mp 1580 396 1648
intro 1649
mp 170 1642 1650
intro 1651
dne 1652
intro 1653
gen 1654
intro 1655
gen 1656
mp 1584 1599 1657
mp 185 1575 1658
intro 1659
= 171 0
imp 1661 89
= 6 171
imp 1663 89
all 1664
imp 1665 89
imp 1662 1666
imp 176 1667
all 1668
= 0 0
imp 1670 89
= 0 171
imp 1672 89
all 1673
imp 1674 89
imp 1671 1675
ind 176
refl 0
law 1678
mp 1670 396 1679
intro 1680
dne 1681
intro 1682
mp 1676 1677 1683
= 171 171
spec 1664 1 396
refl 171
law 1687
mp 1685 1686 1688
intro 1689
intro 1690
intro 1691
gen 1692
mp 1669 1684 1693
mp 177 1660 1694
intro 1695
nz 1
law 1697
+ 5 171
= 1699 1469
+ 1 6
= 1701 1467
= 6 0
imp 1702 1703
+ 1 154
= 1705 13
= 154 5
imp 1706 1707
all 1708
spec 46 171 396
spec 1709 0 1710
spec 1704 5 1711
+ 17 6
= 1713 1
+ 154 5
= 1715 1
= 1 1548
add0 5
law 1718
refl 1469
law 1720
subst 1717 1469 5 1719 1721
subst 1716 5 1469 1722 396
+ 51 13
= 1 1715
+ 51 17
+ 1726 5
= 1727 1
+ 51 18
= 1729 1432
= 25 42
spec 15 5 396
spec 1731 1 1732
refl 1497
law 1734
subst 1730 8 13 1733 1735
+ 1726 1
+ 51 25
= 1737 1738
spec 1499 5 1500
spec 1739 1 1740
subst 1728 1497 1724 1736 1741
= 1715 13
= 154 1
spec 1731 51 1732
+ 17 51
= 1 1746
= 1746 1
s 1548
= 1749 171
refl 1470
law 1751
subst 1750 1469 5 1719 1752
addS 5 0
law 1754
subst 1748 1470 6 1753 1755
refl 1464
law 1757
subst 1747 1464 6 1756 1758
subst 1744 1464 1434 1745 1759
refl 7
law 1761
subst 1743 6 1434 1760 1762
subst 1716 1496 1724 1742 1763
subst 1725 7 1724 1764 1762
+ 5 1432
+ 17 1434
= 1767 1
+ 17 1432
= 1769 1738
+ 107 8
+ 5 108
= 1771 1772
all 1773
spec 34 5 396
spec 1774 51 1775
spec 1770 1 1776
subst 1768 1497 1724 1736 1777
= 1713 25
refl 1699
law 1780
subst 1779 171 1432 1483 1781
subst 1714 1766 1724 1778 1782
subst 1714 1724 7 1765 1783
subst 1714 7 1469 1723 1784
mp 1700 1712 1785
mp 1661 1698 1786
mp 89 396 1787
intro 1788
gen 1789
mp 165 396 1790
intro 1791
dne 1792
intro 1793
gen 1794
mp 168 1696 1795
intro 1796
= 368 154
imp 1798 89
all 1799
imp 1800 89
spec 1799 1 396
+ 229 5
= 1803 171
= 1 130
refl 25
law 1806
subst 1805 25 5 396 1807
subst 786 5 25 1808 924
= 1803 1
+ 51 42
s 25
s 130
= 1 1813
= 1813 1
+ 42 51
+ 5 107
+ 1817 51
= 1818 1
+ 1 1726
= 1766 1497
spec 34 1 396
spec 33 51 1822
spec 1821 17 1823
+ 1 1746
+ 5 1506
= 1826 8
= 108 765
spec 15 17 396
spec 1828 51 1829
refl 1825
law 1831
subst 1827 1746 1726 1830 1832
+ 1817 1
= 1834 1772
spec 23 1 396
spec 22 17 1836
spec 1835 51 1837
subst 1819 1825 1820 1833 1838
subst 1819 1820 1811 1824 1839
s 42
= 1 1818
+ 42 0
s 1843
+ 1817 0
s 1845
= 1846 171
add0 42
law 1848
refl 1844
law 1850
subst 1847 1843 42 1849 1851
addS 42 0
law 1853
subst 1819 1844 1841 1852 1854
refl 1816
law 1856
subst 1842 1816 1841 1855 1857
= 1813 171
spec 1828 1 1829
refl 1812
law 1861
subst 1859 25 42 1860 1862
subst 1815 1841 1816 1858 1863
subst 1815 1816 1811 1840 1864
subst 1814 1812 1811 1865 1862
+ 1489 5
= 1867 1
+ 51 130
= 1869 1432
refl 1738
law 1871
subst 1870 25 42 1860 1872
= 1490 1437
spec 1499 17 1500
spec 1874 1 1875
subst 1868 1738 1811 1873 1876
= 1803 13
= 229 1
= 1 1506
= 1506 1
= 1512 171
refl 1749
law 1883
subst 1882 1548 17 1550 1884
addS 17 0
law 1886
subst 1881 1749 154 1885 1887
refl 1746
law 1889
subst 1880 1746 154 1888 1890
subst 1879 1746 1726 1830 1891
refl 155
law 1893
subst 1878 154 1726 1892 1894
subst 1810 1737 1811 1877 1895
subst 1810 1811 1812 1866 1896
subst 1804 25 5 1809 1897
mp 156 1802 1898
intro 1899
mp 1801 396 1900
intro 1901
gen 1902
mp 102 396 1903
intro 1904
dne 1905
intro 1906
gen 1907
gen 1908
mp 162 1797 1909
intro 1910
* 208 107
+ 1912 1
= 1913 141
imp 1914 89
all 1915
imp 1916 89
* 464 122
+ 1918 1
= 1919 1912
imp 1920 89
all 1921
imp 1922 89
* 5 107
* 122 1
+ 1924 1925
+ 1912 1926
= 1927 141
spec 1921 1926 396
* 17 122
+ 1930 64
+ 1918 1931
* 1 107
= 1932 1933
+ 208 5
+ 464 17
= 1 1936
refl 1935
law 1938
subst 1937 1935 122 396 1939
subst 730 122 1935 1940 732
* 1936 5
+ 1930 1942
+ 1918 1943
* 1936 1
= 1944 1945
= 1 1438
refl 108
law 1948
subst 1947 108 17 396 1949
subst 1417 17 108 1950 1423
= 1944 1
* 1 208
* 107 208
+ 1924 1954
+ 1953 1955
+ 64 1956
* 1935 108
* 1936 1438
= 1 1959
= 1959 1
+ 5 208
* 1962 765
+ 17 464
+ 5 122
* 1964 1965
= 1966 1
+ 64 1924
+ 1953 1954
+ 1968 1969
* 5 17
+ 1971 1930
* 5 464
* 122 464
+ 1973 1974
+ 1972 1975
= 1976 1
+ 1924 1969
+ 64 1978
+ 1930 1975
+ 1971 1980
+ 1971 1
= 1981 1982
+ 1973 1
+ 1930 1984
+ 1930 1
+ 1973 1986
= 1985 1987
+ 1954 8
+ 1954 1
+ 5 1990
= 1989 1991
all 1992
spec 34 1924 396
spec 1993 1953 1994
spec 1988 1954 1995
refl 1979
law 1997
subst 1983 1978 1956 1996 1998
+ 1972 1
+ 1971 1986
= 2000 2001
* 17 107
+ 2003 5
+ 2004 1
+ 2003 8
= 2005 2006
all 2007
spec 23 64 396
spec 2008 1924 2009
spec 2002 1969 2010
subst 1977 1979 1957 1999 2011
* 5 765
* 208 765
+ 2013 2014
* 17 1965
* 464 1965
+ 2016 2017
= 2018 1
+ 1968 2014
+ 1972 2017
= 2021 2000
= 2017 1
* 208 1
+ 2024 1912
* 464 5
+ 2026 1918
= 2027 1
+ 1953 1912
+ 1973 1918
= 2030 1984
* 464 1
* 1 464
= 2032 2033
spec 66 208 396
spec 2034 107 2035
refl 2029
law 2037
subst 2031 1912 1954 2036 2038
+ 1 1918
= 2027 2040
spec 2034 1 2035
refl 2025
law 2043
subst 2041 2024 1953 2042 2044
subst 2028 2029 1969 2039 2045
* 464 8
+ 2026 2032
= 2047 2048
* 596 8
* 596 5
* 596 1
+ 2051 2052
= 2050 2053
all 2054
spec 74 208 396
spec 2055 1 2056
spec 2049 107 2057
subst 2023 2025 1969 2046 2058
refl 2020
law 2060
subst 2022 2014 1969 2059 2061
+ 1 2017
= 2018 2063
= 2016 1
+ 59 1924
+ 69 1930
+ 1 1930
= 2067 2068
* 1 17
= 70 2070
spec 66 5 396
spec 2071 1 2072
refl 2066
law 2074
subst 2069 59 64 2073 2075
* 107 8
* 107 1
+ 143 2078
= 2077 2079
all 2080
spec 74 5 396
spec 2081 1 2082
spec 72 107 2083
subst 2065 2066 1968 2076 2084
refl 2015
law 2086
subst 2064 2013 1968 2085 2087
subst 2019 2020 1970 2062 2088
* 1964 1
+ 70 2032
= 2090 2091
* 130 1
+ 2078 59
= 2093 2094
all 2095
spec 80 5 396
spec 2096 208 2097
spec 2092 765 2098
subst 1967 2015 1970 2089 2099
subst 1967 1970 1957 2012 2100
* 1962 108
* 1964 1438
= 2103 2090
refl 2102
law 2105
subst 2104 108 765 1443 2106
* 1 1438
= 1959 2108
+ 464 1
+ 1 464
= 2110 2111
spec 15 208 396
spec 2112 5 2113
refl 1958
law 2115
subst 2109 1935 1962 2114 2116
subst 1961 2102 1963 2107 2117
subst 1961 1963 1957 2101 2118
subst 1960 1958 1957 2119 2116
+ 1953 1924
+ 64 2121
+ 1954 2122
+ 1973 1930
+ 1971 2124
+ 1974 2125
= 2126 1
+ 1954 2121
+ 64 2128
+ 1974 2124
+ 1971 2130
= 2131 1982
= 2130 1
+ 1954 1924
+ 1953 2134
+ 1974 1930
+ 1973 2136
= 2137 1984
+ 1974 1
+ 1 1974
= 2139 2140
spec 15 1954 396
spec 2141 1924 2142
refl 2135
law 2144
subst 2138 2134 1955 2143 2145
+ 1974 1984
+ 1973 2139
= 2147 2148
* 208 596
+ 2150 8
+ 2150 1
+ 5 2152
= 2151 2153
all 2154
spec 34 1954 396
spec 2155 1953 2156
spec 2149 1924 2157
subst 2133 2135 1956 2146 2158
refl 2129
law 2160
subst 2132 2128 1956 2159 2161
+ 1974 1982
+ 1971 2139
= 2163 2164
spec 2155 64 2156
spec 2165 2121 2166
subst 2127 2129 1957 2162 2167
* 1935 1
+ 1924 2169
+ 1954 2170
+ 1974 1943
= 2172 2139
= 1943 1
+ 64 1953
+ 1924 2175
+ 1971 1973
+ 1930 2177
= 2178 1
+ 1924 1953
+ 64 2180
+ 1930 1973
+ 1971 2182
= 2183 1982
= 1986 2068
spec 15 1924 396
spec 2185 1953 2186
refl 2181
law 2188
subst 2184 2180 2121 2187 2189
+ 1930 1982
= 2191 2001
spec 1993 64 1994
spec 2192 1953 2193
subst 2179 2181 2122 2190 2194
= 1943 1986
= 1942 1
* 1962 1
* 1964 5
= 2199 1
+ 59 2024
+ 69 2026
= 2202 1
+ 64 2024
+ 1971 2026
= 2205 1982
refl 2204
law 2207
subst 2206 2024 1953 2042 2208
+ 1 2026
= 2202 2210
refl 2201
law 2212
subst 2211 59 64 2073 2213
subst 2203 2204 2175 2209 2214
spec 2092 1 2098
subst 2200 2201 2175 2215 2216
= 1942 64
refl 2169
law 2219
subst 2218 1935 1962 2114 2220
subst 2197 2198 2175 2217 2221
refl 2170
law 2223
subst 2196 2169 2175 2222 2224
subst 2174 2176 2122 2195 2225
refl 2171
law 2227
subst 2173 2170 2122 2226 2228
+ 1 1943
= 1944 2230
+ 1912 2170
refl 2232
law 2233
subst 2231 1912 1954 2036 2234
subst 1952 2171 2123 2229 2235
subst 1952 2123 1957 2168 2236
subst 1952 1957 1958 2120 2237
subst 1946 108 17 1951 2238
subst 1934 1935 122 1941 2239
mp 1928 1929 2240
intro 2241
mp 1923 396 2242
intro 2243
gen 2244
mp 111 396 2245
intro 2246
dne 2247
mp 1917 396 2248
intro 2249
gen 2250
mp 126 396 2251
intro 2252
dne 2253
intro 2254
intro 2255
gen 2256
gen 2257
gen 2258
gen 2259
mp 153 1911 2260
intro 2261
+ 208 107
+ 2263 1
= 2264 128
imp 2265 89
all 2266
imp 2267 89
+ 464 122
+ 2269 1
= 2270 2263
imp 2271 89
all 2272
imp 2273 89
+ 2263 8
= 2275 128
spec 2272 8 396
+ 2269 18
= 2278 765
+ 1936 1
= 2278 2280
= 2278 1
+ 107 208
+ 5 2283
+ 1 2284
+ 1935 108
+ 1936 1438
= 1 2287
= 2287 1
+ 1962 765
+ 1964 1965
= 2291 1
+ 1 2283
+ 5 2293
spec 1774 1 1775
spec 32 2283 2295
+ 208 765
+ 5 2297
+ 464 1965
+ 17 2299
= 2300 25
= 2299 1
+ 1 2263
+ 5 2269
= 2304 8
spec 2112 107 2113
refl 2303
law 2307
subst 2305 2263 2283 2306 2308
+ 464 8
+ 5 2110
= 2310 2311
+ 596 8
+ 596 1
+ 5 2314
= 2313 2315
all 2316
spec 34 208 396
spec 2317 1 2318
spec 2312 107 2319
subst 2302 2303 2293 2309 2320
refl 2298
law 2322
subst 2301 2297 2293 2321 2323
+ 1964 1
+ 17 2110
= 2325 2326
+ 130 1
= 2328 1771
all 2329
spec 23 5 396
spec 2330 208 2331
spec 2327 765 2332
subst 2292 2298 2294 2324 2333
subst 2292 2294 2285 2296 2334
+ 1962 108
+ 1964 1438
= 2337 2325
refl 2336
law 2339
subst 2338 108 765 1443 2340
+ 1 1438
= 2287 2342
refl 2286
law 2344
subst 2343 1935 1962 2114 2345
subst 2289 2336 2290 2341 2346
subst 2289 2290 2285 2335 2347
subst 2288 2286 2285 2348 2345
+ 2283 13
+ 122 464
+ 5 17
+ 2351 2352
= 2353 1
+ 1 1962
+ 107 2355
+ 5 1964
+ 122 2357
= 2358 1
+ 107 1962
+ 1 2360
+ 122 1964
+ 5 2362
= 2363 8
+ 122 25
+ 17 123
= 2365 2366
spec 1454 5 1455
spec 2367 208 2368
refl 2361
law 2370
subst 2364 2360 2284 2369 2371
+ 122 8
+ 5 123
= 2373 2374
spec 1454 1 1455
spec 2375 1962 2376
subst 2359 2361 2285 2372 2377
+ 208 13
+ 107 2379
+ 464 2352
+ 122 2381
= 2382 123
= 2381 1
+ 1 1935
+ 5 1936
= 2386 8
refl 2385
law 2388
subst 2387 1935 1962 2114 2389
spec 2312 5 2319
subst 2384 2385 2355 2390 2391
refl 2380
law 2393
subst 2383 2379 2355 2392 2394
+ 2351 1
+ 122 2110
= 2396 2397
+ 1935 1
= 2399 1450
all 2400
spec 23 107 396
spec 2401 208 2402
spec 2398 13 2403
subst 2354 2380 2356 2395 2404
subst 2354 2356 2285 2378 2405
+ 2283 8
+ 2351 18
= 2408 2396
refl 2407
law 2410
subst 2409 8 13 1733 2411
+ 1 18
= 2278 2413
refl 2275
law 2415
subst 2414 2263 2283 2306 2416
subst 2282 2407 2350 2412 2417
subst 2282 2350 2285 2406 2418
subst 2282 2285 2286 2349 2419
subst 2281 108 17 1951 2420
subst 2279 1935 122 1941 2421
mp 2276 2277 2422
intro 2423
mp 2274 396 2424
intro 2425
gen 2426
mp 111 396 2427
intro 2428
dne 2429
mp 2268 396 2430
intro 2431
gen 2432
mp 126 396 2433
intro 2434
dne 2435
intro 2436
intro 2437
gen 2438
gen 2439
gen 2440
gen 2441
mp 140 2262 2442
intro 2443
= 123 17
imp 2445 89
all 2446
imp 2447 89
= 1451 107
imp 2449 89
all 2450
imp 2451 89
= 2373 17
spec 2450 8 396
+ 208 18
= 2455 1
= 2455 13
= 1 122
+ 208 17
= 1 2459
refl 1438
law 2461
subst 2460 1438 107 396 2462
refl 107
law 2464
subst 2458 107 1438 2463 2465
+ 1 1965
+ 1438 1
+ 2459 5
= 1 2469
= 2469 1
+ 1965 1
+ 17 208
+ 2473 5
= 2474 1
+ 5 764
spec 32 122 2295
+ 17 1935
= 2478 25
= 1451 769
spec 15 122 396
spec 2480 1 2481
refl 2374
law 2483
subst 2479 123 764 2482 2484
+ 2473 1
+ 17 1451
= 2486 2487
spec 2330 122 2331
spec 2488 1 2489
subst 2475 2374 2476 2485 2490
subst 2475 2476 2467 2477 2491
= 2469 13
spec 2480 5 2481
refl 2468
law 2495
subst 2493 1438 1965 2494 2496
subst 2471 2472 2467 2492 2497
subst 2470 2468 2467 2498 2496
+ 122 13
+ 208 2352
= 2501 1
+ 5 2459
= 2503 8
refl 2342
law 2505
subst 2504 1438 1965 2494 2506
all 2312
spec 34 122 396
spec 2508 1 2509
spec 1453 5 2510
subst 2502 2342 2467 2507 2511
= 2455 1451
refl 2373
law 2514
subst 2513 8 13 1733 2515
subst 2456 2500 2467 2512 2516
subst 2456 2467 2468 2499 2517
subst 2457 1438 107 2466 2518
subst 2456 108 17 1951 2519
mp 2453 2454 2520
intro 2521
mp 2452 396 2522
intro 2523
gen 2524
mp 111 396 2525
intro 2526
dne 2527
mp 2448 396 2528
intro 2529
gen 2530
mp 111 396 2531
intro 2532
dne 2533
intro 2534
intro 2535
gen 2536
gen 2537
gen 2538
mp 121 2444 2539
intro 2540
= 1469 1
spec 101 0 396
= 1548 1
subst 2544 5 1 396 1719
mp 2542 2543 2545
intro 2546
intro 2547
gen 2548
gen 2549
mp 106 2541 2550
intro 2551
spec 95 1 396
spec 3 1 396
mp 3 2553 2554
intro 2555
gen 2556
mp 98 2552 2557
intro 2558
= 1467 1
spec 90 0 396
mp 2560 2561 1473
intro 2562
gen 2563
mp 93 2559 2564
intro 2565
* 69 171
* 5 171
* 17 2568
= 2567 2569
imp 84 2570
all 2571
* 59 0
* 1 0
* 5 2574
= 2573 2575
ind 84
* 69 0
= 2578 1
= 0 1
* 5 0
* 17 0
= 2582 70
= 1 2581
mul0 1
law 2585
refl 2574
law 2587
subst 2584 2574 0 2586 2588
refl 2581
law 2590
subst 2583 0 2574 2589 2591
= 1 2582
mul0 5
law 2594
subst 2593 2581 0 2595 2591
subst 2580 2581 2575 2592 2596
mul0 59
law 2598
subst 2579 0 2575 2597 2599
mp 2576 2577 2600
* 107 17
* 2602 6
= 2603 1
+ 82 69
* 2602 5
+ 2606 2602
= 2607 1
+ 83 69
* 107 69
+ 2610 2602
= 2611 1
+ 59 5
* 17 2613
+ 69 17
* 107 2615
= 2616 2078
* 17 6
= 1 2618
mulS 5 1
law 2620
refl 2568
law 2622
subst 2619 2568 2613 2621 2623
refl 2614
law 2625
subst 2617 2613 2568 2624 2626
= 1 2616
+ 69 1
* 107 2629
+ 2610 2078
= 2630 2631
* 122 8
* 122 5
+ 2634 1925
= 2633 2635
all 2636
spec 74 17 396
spec 2637 59 2638
spec 2632 5 2639
subst 2628 2614 2609 2640 2626
subst 2612 2614 2569 2627 2641
+ 1 2602
= 2607 2643
refl 2605
law 2645
subst 2644 82 83 396 2646
subst 2608 2609 2569 2642 2647
mulS 69 1
law 2649
subst 2604 2605 2569 2648 2650
intro 2651
gen 2652
mp 2572 2601 2653
gen 2654
gen 2655
mp 87 2566 2656
intro 2657
+ 107 17
* 2659 5
= 2660 1
* 1 18
* 5 2659
= 2663 1
+ 2070 64
+ 1924 1971
= 2666 1
+ 70 64
+ 143 1971
+ 143 1
= 2669 2670
spec 66 1 396
spec 65 5 2672
refl 2668
law 2674
subst 2671 64 59 2673 2675
+ 1 1971
= 2666 2677
spec 65 17 2672
refl 2665
law 2680
subst 2678 2070 70 2679 2681
subst 2667 2668 77 2676 2682
* 5 108
+ 1924 59
= 2684 2685
spec 74 1 396
spec 73 17 2687
spec 2686 5 2688
subst 2664 2665 77 2683 2689
* 2659 1
* 1 2659
= 2691 2692
spec 66 18 396
spec 2693 1 2694
subst 2661 2662 77 2690 2695
gen 2696
gen 2697
gen 2698
mp 81 2658 2699
intro 2700
* 17 1699
* 17 171
+ 69 2703
= 2702 2704
imp 72 2705
all 2706
* 5 1467
+ 59 2581
= 2708 2709
ind 72
* 17 1469
= 2712 1
= 69 1
+ 59 0
+ 69 0
= 2716 2629
refl 2715
law 2718
subst 2717 0 2581 2596 2719
= 1 2716
add0 59
law 2722
subst 2721 2715 59 2723 2719
subst 2714 2715 2709 2720 2724
= 2712 70
refl 2708
law 2727
subst 2726 1467 1 1473 2728
subst 2713 59 2709 2725 2729
mp 2710 2711 2730
* 107 1713
= 2732 1
* 17 9
s 18
* 107 2735
= 2736 1
+ 68 17
* 107 18
+ 2739 107
= 2740 1
+ 71 17
+ 2602 143
+ 2743 107
= 2744 1
+ 70 17
+ 69 2746
+ 143 107
+ 2602 2748
+ 2602 1
= 2749 2750
* 107 6
= 1 2752
mulS 17 1
law 2754
refl 2703
law 2756
subst 2753 2703 2746 2755 2757
refl 2747
law 2759
subst 2751 2746 2703 2758 2760
+ 2743 1
+ 2602 2670
= 2762 2763
* 122 107
+ 2765 5
+ 2766 1
+ 2765 8
= 2767 2768
all 2769
spec 23 69 396
spec 2770 70 2771
spec 2764 17 2772
subst 2745 2747 2704 2761 2773
= 2740 765
refl 2738
law 2776
subst 2775 68 71 396 2777
subst 2741 2742 2704 2774 2778
mulS 17 8
law 2780
subst 2737 2738 2704 2779 2781
= 2732 2078
addS 5 1
law 2784
refl 2702
law 2786
subst 2783 1699 9 2785 2787
subst 2733 2734 2704 2782 2788
intro 2789
gen 2790
mp 2707 2731 2791
gen 2792
gen 2793
mp 75 2701 2794
intro 2795
* 171 5
= 2568 2797
imp 65 2798
all 2799
= 2574 48
ind 65
= 2581 1
* 0 5
= 1 2804
spec 49 1 396
refl 48
law 2807
subst 2805 48 0 2806 2808
subst 2803 0 48 2809 2586
mp 2801 2802 2810
= 2618 1
= 2615 1
+ 64 5
* 6 17
= 1 2815
spec 62 1 396
spec 61 5 2817
refl 2797
law 2819
subst 2816 2797 2814 2818 2820
= 2615 42
refl 2613
law 2823
subst 2822 59 64 396 2824
subst 2813 2814 2797 2821 2825
subst 2812 2613 2797 2826 2621
intro 2827
gen 2828
mp 2800 2811 2829
gen 2830
mp 67 2796 2831
intro 2832
* 6 171
+ 2568 171
= 2834 2835
imp 61 2836
all 2837
* 171 0
+ 2574 0
= 2839 2840
ind 61
* 6 0
= 2843 1
+ 2581 0
= 1 2845
add0 2574
law 2847
refl 2840
law 2849
subst 2846 2840 2574 2848 2850
subst 2580 2574 2840 2851 2589
mul0 171
law 2853
subst 2844 0 2840 2852 2854
mp 2841 2842 2855
* 154 6
= 2857 1
+ 58 6
+ 345 154
= 2860 1
+ 60 6
+ 69 5
+ 2863 154
= 2864 1
+ 60 5
s 2866
+ 2863 17
s 2868
= 2869 1
+ 2613 1
s 2871
+ 2615 5
s 2873
= 2874 1
+ 2613 171
+ 2615 6
= 2877 1701
refl 2876
law 2879
subst 2878 2613 2568 2624 2880
= 1 2877
addS 2613 1
law 2883
subst 2882 2876 2872 2884 2880
subst 2875 2876 2835 2881 2885
= 2869 171
+ 2863 1
+ 2629 5
= 2888 2889
+ 2602 5
+ 2891 1
+ 2750 5
= 2892 2893
all 2894
spec 29 59 396
spec 2895 1 2896
spec 2890 5 2897
refl 2867
law 2899
subst 2887 2866 2871 2898 2900
subst 2870 2872 2835 2886 2901
addS 60 5
law 2903
subst 2865 2867 2835 2902 2904
= 2860 1705
refl 2859
law 2907
subst 2906 58 60 396 2908
subst 2861 2862 2835 2905 2909
mulS 6 1
law 2911
subst 2858 2859 2835 2910 2912
intro 2913
gen 2914
mp 2838 2856 2915
gen 2916
mp 63 2833 2917
intro 2918
* 51 171
= 2920 171
imp 56 2921
all 2922
* 51 0
= 2924 0
ind 56
mul0 51
law 2927
mp 2925 2926 2928
* 51 6
= 2930 1
+ 55 51
+ 326 51
= 2933 1
+ 55 0
s 2935
+ 326 0
s 2937
= 2938 1
s 55
= 327 171
refl 2940
law 2942
subst 2941 55 1 396 2943
= 2938 171
add0 55
law 2946
refl 2936
law 2948
subst 2945 2935 55 2947 2949
subst 2939 2940 171 2944 2950
addS 55 0
law 2952
subst 2934 2936 171 2951 2953
mulS 51 1
law 2955
subst 2931 2932 171 2954 2956
intro 2957
gen 2958
mp 2923 2929 2959
mp 57 2919 2960
intro 2961
* 5 51
= 2963 1
+ 2574 1
+ 2581 5
= 2966 1
= 2966 13
refl 2965
law 2969
subst 2968 2574 0 2586 2970
subst 2967 2 1 2554 2971
mulS 1 0
law 2973
subst 2964 2965 1 2972 2974
gen 2975
mp 54 2962 2976
intro 2977
* 0 171
= 2979 0
imp 49 2980
all 2981
* 0 0
= 2983 0
ind 49
mul0 0
law 2986
mp 2984 2985 2987
* 0 6
= 2989 1
+ 48 0
+ 2804 0
= 2992 1
add0 48
law 2994
subst 2993 48 0 396 2995
mulS 0 1
law 2997
subst 2990 2991 0 2996 2998
intro 2999
gen 3000
mp 2982 2988 3001
mp 50 2978 3002
intro 3003
= 108 25
imp 3005 761
= 123 8
= 122 5
imp 3007 3008
all 3009
spec 40 17 396
spec 3010 5 3011
spec 3006 1 3012
= 130 1
= 1817 1
spec 14 5 1462
subst 3015 13 8 3016 396
subst 3014 42 8 3017 1860
mp 36 3013 3018
intro 3019
gen 3020
gen 3021
gen 3022
mp 47 3004 3023
intro 3024
+ 17 171
= 3026 1699
imp 3027 37
imp 38 3028
all 3029
= 1469 1467
imp 3031 99
ind 38
subst 2544 1467 1 1473 396
subst 585 1469 1 3034 1722
intro 3035
mp 3032 3033 3036
= 1812 9
inj 25 8
law 3039
+ 107 6
= 3041 1
subst 3042 1699 9 2785 396
= 1 3041
addS 17 1
law 3045
refl 3026
law 3047
subst 3044 3026 1812 3046 3048
subst 1815 3026 9 3043 3049
mp 3038 3040 3050
mp 36 396 3051
intro 3052
intro 3053
gen 3054
mp 3030 3037 3055
gen 3056
gen 3057
mp 41 3025 3058
intro 3059
+ 107 18
= 3061 1
+ 2659 5
= 3063 1
+ 2352 1
+ 17 107
+ 3066 1
+ 17 108
= 3067 3068
spec 2330 17 2331
spec 3069 1 3070
= 3063 13
spec 1828 5 1829
refl 19
law 3074
subst 3072 18 2352 3073 3075
subst 3064 3065 31 3071 3076
= 1 3063
+ 2659 1
+ 107 25
= 3079 3080
= 2468 2373
all 3082
spec 23 17 396
spec 3083 5 3084
spec 3081 1 3085
subst 3078 19 20 3086 3075
subst 3062 19 31 3077 3087
gen 3088
gen 3089
gen 3090
mp 35 3060 3091
intro 3092
+ 17 13
+ 130 17
= 1 3095
spec 3083 1 3084
spec 2329 5 3097
refl 26
law 3099
subst 3096 26 3094 3098 3100
= 3061 108
refl 20
law 3103
subst 3102 8 13 1733 3104
subst 3062 3094 26 3101 3105
subst 3064 20 26 3106 3086
gen 3107
gen 3108
gen 3109
mp 30 3093 3110
intro 3111
+ 18 171
+ 17 1699
= 3113 3114
imp 21 3115
all 3116
+ 8 0
+ 5 1467
= 3118 3119
ind 21
+ 18 0
= 3122 1
= 18 25
= 1 1469
refl 1467
law 3126
subst 3125 1467 1 1473 3127
refl 8
law 3129
subst 3124 1 1467 3128 3130
add0 8
law 3132
subst 3123 8 3119 3131 3133
mp 3120 3121 3134
+ 2659 6
= 3136 1
s 19
s 3063
= 3139 1
s 20
s 3061
= 3142 1
+ 17 9
+ 107 2735
= 3145 108
= 1 1713
subst 3147 1699 9 2785 1781
refl 3144
law 3149
subst 3146 9 1699 3148 3150
= 1 3145
addS 17 8
law 3153
subst 3152 3144 3141 3154 3150
subst 3143 3144 3114 3151 3155
= 3139 171
refl 3138
law 3158
subst 3157 19 20 396 3159
subst 3140 3141 3114 3156 3160
addS 18 1
law 3162
subst 3137 3138 3114 3161 3163
intro 3164
gen 3165
mp 3117 3135 3166
gen 3167
gen 3168
mp 24 3112 3169
intro 3170
+ 171 5
= 1699 3172
imp 14 3173
all 3174
= 1467 2
ind 14
+ 0 5
= 1 3178
refl 2
law 3180
subst 3179 2 1 2554 3181
subst 2542 1 2 3182 1473
mp 3176 3177 3183
= 2735 1
s 13
+ 6 17
= 1 3187
spec 11 1 396
spec 10 5 3189
refl 3172
law 3191
subst 3188 3172 3186 3190 3192
= 2735 171
refl 9
law 3195
subst 3194 8 13 396 3196
subst 3185 3186 3172 3193 3197
subst 1714 9 3172 3198 2785
intro 3199
gen 3200
mp 3175 3184 3201
gen 3202
mp 16 3171 3203
intro 3204
+ 6 171
s 1699
= 3206 3207
imp 10 3208
all 3209
+ 171 0
= 3211 1468
ind 10
+ 6 0
= 3214 1
subst 1663 1 1467 3128 1688
add0 171
law 3217
subst 3215 171 1468 3216 3218
mp 3212 3213 3219
+ 154 6
= 3221 1
s 7
s 1715
= 3224 1
s 9
s 2735
= 3227 171
refl 3226
law 3229
subst 3228 9 1699 3148 3230
= 3224 171
refl 3223
law 3233
subst 3232 7 9 396 3234
subst 3225 3226 3207 3231 3235
addS 6 1
law 3237
subst 3222 3223 3207 3236 3238
intro 3239
gen 3240
mp 3210 3220 3241
gen 3242
mp 12 3205 3243
intro 3244
+ 0 171
= 3246 171
imp 3 3247
all 3248
+ 0 0
= 3250 0
ind 3
add0 0
law 3253
mp 3251 3252 3254
+ 0 6
= 3256 1
s 2
s 3178
= 3259 171
refl 3258
law 3261
subst 3260 2 1 396 3262
addS 0 1
law 3264
subst 3257 3258 171 3263 3265
intro 3266
gen 3267
mp 3249 3255 3268
mp 4 3245 3269"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) :=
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
