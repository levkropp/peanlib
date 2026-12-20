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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n12
v n11
+ 43 44
+ 45 1
= 42 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n4
* 40 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
v n5
* 2 55
+ 61 12
= 60 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 59 67
imp 68 8
s 4
+ 70 2
* 41 53
s 72
= 71 73
imp 74 8
all 75
imp 76 8
* 2 73
+ 78 4
= 60 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 77 84
imp 85 8
+ 12 4
s 87
+ 88 2
s 41
* 90 53
s 91
= 89 92
imp 93 8
all 94
imp 95 8
* 2 92
+ 97 87
= 60 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 96 103
imp 104 8
imp 86 105
imp 69 106
imp 50 107
all 108
all 109
all 110
v n7
s 112
+ 113 2
v n9
v n8
+ 115 116
+ 117 1
s 118
* 119 4
s 120
= 114 121
imp 122 8
all 123
imp 124 8
* 2 121
+ 126 112
= 12 127
imp 128 8
all 129
imp 130 8
imp 131 8
imp 125 132
imp 133 8
imp 134 8
imp 111 135
imp 136 8
imp 137 8
imp 38 138
imp 139 8
imp 140 8
imp 21 141
imp 142 8
imp 143 8
all 144
imp 145 8
imp 146 8
all 147
imp 148 8
= 42 43
imp 150 8
all 151
imp 152 8
imp 153 107
all 154
all 155
all 156
v n6
s 158
+ 159 2
s 115
* 161 4
s 162
= 160 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 158
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 157 177
imp 178 8
imp 179 8
imp 38 180
imp 181 8
imp 182 8
imp 21 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
= 42 44
imp 192 8
all 193
imp 194 8
imp 195 107
all 196
all 197
all 198
s 60
+ 200 2
s 116
* 202 4
s 203
= 201 204
imp 205 8
all 206
imp 207 8
* 2 204
+ 209 60
= 12 210
imp 211 8
all 212
imp 213 8
imp 214 8
imp 208 215
imp 216 8
imp 217 8
imp 199 218
imp 219 8
imp 220 8
imp 38 221
imp 222 8
imp 223 8
imp 21 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 229 8
all 230
imp 231 8
+ 43 1
= 42 233
imp 234 8
all 235
imp 236 8
imp 237 107
all 238
all 239
all 240
s 53
+ 242 2
+ 115 1
s 244
* 245 4
s 246
= 243 247
imp 248 8
all 249
imp 250 8
* 2 247
+ 252 53
= 12 253
imp 254 8
all 255
imp 256 8
imp 257 8
imp 251 258
imp 259 8
imp 260 8
imp 241 261
imp 262 8
imp 263 8
imp 38 264
imp 265 8
imp 266 8
imp 21 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
+ 44 1
= 42 276
imp 277 8
all 278
imp 279 8
imp 280 107
all 281
all 282
all 283
+ 40 2
+ 116 1
s 286
* 287 4
s 288
= 285 289
imp 290 8
all 291
imp 292 8
* 2 289
+ 294 39
= 12 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 284 303
imp 304 8
imp 305 8
imp 38 306
imp 307 8
imp 308 8
imp 21 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 314 8
all 315
imp 316 8
* 39 12
* 4 2
+ 318 319
= 53 320
imp 317 321
imp 275 322
imp 232 323
imp 191 324
imp 149 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332"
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
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
imp 356 89
imp 418 1309
imp 1310 89
imp 1311 89
imp 373 1312
imp 1313 89
imp 1314 89
imp 356 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 373 89
imp 456 1324
imp 1325 89
imp 1326 89
imp 373 1327
imp 1328 89
imp 1329 89
imp 356 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1221 89
all 1339
imp 1340 89
all 1341
= 375 515
imp 1343 89
all 1344
imp 1345 89
imp 1346 414
all 1347
all 1348
all 1349
imp 1107 89
imp 1350 1351
imp 1352 89
imp 1353 89
imp 373 1354
imp 1355 89
imp 1356 89
imp 356 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
all 1368
+ 226 1
= 1370 570
imp 1371 89
all 1372
imp 1373 89
+ 575 225
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 566 1383
imp 1384 89
imp 1385 89
imp 373 1386
imp 1387 89
imp 1388 89
imp 356 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 224 610
imp 1398 89
all 1399
imp 1400 89
+ 615 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 607 1410
imp 1411 89
imp 1412 89
imp 373 1413
imp 1414 89
imp 1415 89
imp 356 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 599
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 608
* 1434 5
s 1435
= 419 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 373 1453
imp 1454 89
imp 1455 89
imp 356 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
v n11
+ 1473 655
s 1474
= 375 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 414
all 1480
all 1481
all 1482
* 515 127
* 567 112
+ 1484 1485
s 1486
+ 1487 1
+ 655 225
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 373 1510
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 375 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 414
all 1527
all 1528
all 1529
* 515 112
* 567 1274
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 373 1555
imp 1556 89
imp 1557 89
imp 356 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 791 1569
imp 693 1570
all 1571
all 1572
all 1573
imp 791 1574
imp 693 1575
all 1576
all 1577
all 1578
v n12
+ 1580 1473
s 1581
= 375 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 414
all 1587
all 1588
all 1589
* 567 225
* 127 112
+ 1591 1592
s 1593
+ 1594 1
+ 558 655
s 1596
s 1597
* 1598 5
s 1599
= 1595 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 1593
= 17 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
imp 1613 89
imp 1590 1614
imp 1615 89
imp 1616 89
imp 373 1617
imp 1618 89
imp 1619 89
imp 356 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 516 1
= 1629 1600
imp 1630 89
all 1631
imp 1632 89
+ 1605 515
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1590 1642
imp 1643 89
imp 1644 89
imp 373 1645
imp 1646 89
imp 1647 89
imp 356 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
v n13
+ 1657 1580
s 1658
= 375 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 414
all 1664
all 1665
all 1666
+ 725 1
v n10
+ 1669 558
s 1670
s 1671
* 1672 5
s 1673
= 1668 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 655
= 17 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
imp 1687 89
imp 1667 1688
imp 1689 89
imp 1690 89
imp 373 1691
imp 1692 89
imp 1693 89
imp 356 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
= 419 1674
imp 1703 89
all 1704
imp 1705 89
+ 1679 112
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 1714 89
imp 1667 1715
imp 1716 89
imp 1717 89
imp 373 1718
imp 1719 89
imp 1720 89
imp 356 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
= 225 1
imp 1729 1730
imp 1702 1731
+ 873 59
v n14
+ 1734 1657
s 1735
= 375 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 414
all 1741
all 1742
all 1743
+ 1473 1669
s 1745
s 1746
* 1747 5
s 1748
= 224 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 127
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
imp 1762 89
imp 1744 1763
imp 1764 89
imp 1765 89
imp 373 1766
imp 1767 89
imp 1768 89
imp 356 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 419 1749
imp 1778 89
all 1779
imp 1780 89
+ 1754 112
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1744 1790
imp 1791 89
imp 1792 89
imp 373 1793
imp 1794 89
imp 1795 89
imp 356 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 104
imp 1777 1805
all 1806
+ 567 225
s 1808
hyp
spec 724 1809 1810
spec 1807 127 1811
spec 1732 1733 1812
= 375 567
imp 1814 89
all 1815
imp 1816 89
imp 1817 414
all 1818
all 1819
all 1820
* 246 5
s 1822
= 1668 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 655
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1821 1837
imp 1838 89
imp 1839 89
imp 373 1840
imp 1841 89
imp 1842 89
imp 356 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
+ 1808 51
+ 515 567
+ 1853 51
= 1854 1
+ 225 567
+ 51 1856
s 1853
= 1 1858
= 1858 1
+ 1856 51
+ 567 515
+ 1862 51
= 1863 1
+ 51 567
+ 225 1865
+ 567 341
+ 567 1
+ 51 1868
= 1867 1869
+ 515 8
+ 515 1
+ 5 1872
= 1871 1873
all 1874
spec 34 225 1810
spec 1875 51 1876
spec 1870 567 1877
+ 567 51
+ 225 1879
+ 515 51
+ 567 1881
= 1882 1868
+ 1 515
= 1872 1884
spec 15 567 1810
spec 1885 51 1886
refl 1880
law 1888
subst 1883 1879 1865 1887 1889
+ 1862 1
+ 567 1872
= 1891 1892
+ 515 5
+ 1894 1
= 1895 1871
all 1896
spec 23 225 1810
spec 1897 567 1898
spec 1893 51 1899
subst 1864 1880 1866 1890 1900
subst 1864 1866 1857 1878 1901
s 1856
= 1 1863
+ 1856 0
s 1905
+ 1862 0
s 1907
= 1908 193
add0 1856
law 1910
refl 1906
law 1912
subst 1909 1905 1856 1911 1913
addS 1856 0
law 1915
subst 1864 1906 1903 1914 1916
refl 1861
law 1918
subst 1904 1861 1903 1917 1919
= 1858 193
spec 1885 225 1886
refl 1809
law 1923
subst 1921 1808 1856 1922 1924
subst 1860 1903 1861 1920 1925
subst 1860 1861 1857 1902 1926
subst 1859 1809 1857 1927 1924
+ 1 51
= 1854 1929
refl 1852
law 1931
subst 1930 1808 1856 1922 1932
subst 1855 1861 1857 1902 1933
subst 1855 1857 1809 1928 1934
subst 1851 1852 1809 1935 1810
mp 1656 1813 1936
s 1582
= 375 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 414
all 1943
all 1944
all 1945
+ 225 112
* 127 1947
+ 1485 1948
s 1949
+ 1950 1
s 1598
* 1952 5
s 1953
= 1951 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 1949
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 89
imp 1946 1968
imp 1969 89
imp 1970 89
imp 373 1971
imp 1972 89
imp 1973 89
imp 356 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1628 1983
s 1473
= 375 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 414
all 1990
all 1991
all 1992
* 1222 5
s 1994
= 419 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 112
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
imp 2008 89
imp 1993 2009
imp 2010 89
imp 2011 89
imp 373 2012
imp 2013 89
imp 2014 89
imp 356 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 375 1473
imp 2024 89
all 2025
imp 2026 89
imp 2027 414
all 2028
all 2029
all 2030
* 725 5
s 2032
= 1370 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 225
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2031 2047
imp 2048 89
imp 2049 89
imp 373 2050
imp 2051 89
imp 2052 89
imp 356 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
= 375 1580
imp 2062 89
all 2063
imp 2064 89
imp 2065 414
all 2066
all 2067
all 2068
+ 568 1
* 599 5
s 2071
= 2070 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 567
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
imp 373 2089
imp 2090 89
imp 2091 89
imp 356 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
s 1580
= 375 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 414
all 2106
all 2107
all 2108
* 1425 5
s 2110
= 419 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 112
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2109 2125
imp 2126 89
imp 2127 89
imp 373 2128
imp 2129 89
imp 2130 89
imp 356 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
* 515 567
* 225 112
+ 2140 2141
s 2142
+ 2143 1
= 2144 1674
imp 2145 89
all 2146
imp 2147 89
+ 1679 2142
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 1667 2157
imp 2158 89
imp 2159 89
imp 373 2160
imp 2161 89
imp 2162 89
imp 356 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
s 1659
= 375 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 414
all 2177
all 2178
all 2179
+ 567 112
* 225 2181
+ 1531 2182
s 2183
+ 2184 1
s 1672
* 2186 5
s 2187
= 2185 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 2183
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2201 89
imp 2180 2202
imp 2203 89
imp 2204 89
imp 373 2205
imp 2206 89
imp 2207 89
imp 356 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2171 2217
imp 2218 89
imp 2139 2219
imp 2100 2220
= 375 1657
imp 2222 89
all 2223
imp 2224 89
imp 2225 414
all 2226
all 2227
all 2228
s 1669
* 2230 5
s 2231
= 224 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 127
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2229 2246
imp 2247 89
imp 2248 89
imp 373 2249
imp 2250 89
imp 2251 89
imp 356 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
s 1657
= 375 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 414
all 2266
all 2267
all 2268
s 2230
* 2270 5
s 2271
= 419 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 112
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 2269 2286
imp 2287 89
imp 2288 89
imp 373 2289
imp 2290 89
imp 2291 89
imp 356 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
* 655 127
+ 2301 1485
s 2302
+ 2303 1
= 2304 1749
imp 2305 89
all 2306
imp 2307 89
+ 1754 2302
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 89
imp 1744 2317
imp 2318 89
imp 2319 89
imp 373 2320
imp 2321 89
imp 2322 89
imp 356 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
s 1736
= 375 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 414
all 2337
all 2338
all 2339
* 655 112
+ 2341 1532
s 2342
+ 2343 1
s 1747
* 2345 5
s 2346
= 2344 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 2342
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 89
imp 2340 2361
imp 2362 89
imp 2363 89
imp 373 2364
imp 2365 89
imp 2366 89
imp 356 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2331 2376
imp 2377 89
imp 2300 2378
imp 2260 2379
all 2380
v n15
+ 2382 655
s 2383
= 375 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 414
all 2389
all 2390
all 2391
* 558 127
+ 2393 1531
s 2394
+ 2395 1
+ 1580 225
s 2397
s 2398
* 2399 5
s 2400
= 2396 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 2394
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2392 2415
imp 2416 89
imp 2417 89
imp 373 2418
imp 2419 89
imp 2420 89
imp 356 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
s 2384
= 375 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 414
all 2435
all 2436
all 2437
* 558 112
* 515 1274
+ 2439 2440
s 2441
+ 2442 1
s 2399
* 2444 5
s 2445
= 2443 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 2441
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
imp 2459 89
imp 2438 2460
imp 2461 89
imp 2462 89
imp 373 2463
imp 2464 89
imp 2465 89
imp 356 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2429 2475
imp 2476 89
imp 791 2477
imp 693 2478
all 2479
all 2480
= 224 2111
imp 2482 89
all 2483
imp 2484 89
+ 2116 127
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 2109 2494
imp 2495 89
imp 2496 89
imp 373 2497
imp 2498 89
imp 2499 89
imp 356 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
= 1629 2232
imp 2509 89
all 2510
imp 2511 89
+ 2237 515
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 2520 89
imp 2229 2521
imp 2522 89
imp 2523 89
imp 373 2524
imp 2525 89
imp 2526 89
imp 356 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
v n16
+ 2536 655
s 2537
= 375 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 414
all 2543
all 2544
all 2545
* 1669 127
+ 2547 1485
s 2548
+ 2549 1
+ 1657 225
s 2551
s 2552
* 2553 5
s 2554
= 2550 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 2548
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
imp 2546 2569
imp 2570 89
imp 2571 89
imp 373 2572
imp 2573 89
imp 2574 89
imp 356 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
s 2538
= 375 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 414
all 2589
all 2590
all 2591
* 1669 112
+ 2593 1532
s 2594
+ 2595 1
s 2553
* 2597 5
s 2598
= 2596 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 2594
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
imp 2612 89
imp 2592 2613
imp 2614 89
imp 2615 89
imp 373 2616
imp 2617 89
imp 2618 89
imp 356 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2583 2628
imp 2629 89
imp 791 2630
imp 693 2631
all 2632
all 2633
all 2634
imp 2300 2635
imp 2535 2636
= 375 1734
imp 2638 89
all 2639
imp 2640 89
imp 2641 414
all 2642
all 2643
all 2644
* 1985 5
s 2646
= 224 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 127
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2645 2661
imp 2662 89
imp 2663 89
imp 373 2664
imp 2665 89
imp 2666 89
imp 356 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
s 1734
= 375 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 414
all 2681
all 2682
all 2683
s 1985
* 2685 5
s 2686
= 419 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 112
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2684 2701
imp 2702 89
imp 2703 89
imp 373 2704
imp 2705 89
imp 2706 89
imp 356 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
v n17
+ 2716 655
s 2717
= 375 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 414
all 2723
all 2724
all 2725
+ 1734 225
s 2727
s 2728
* 2729 5
s 2730
= 1488 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 1486
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2726 2745
imp 2746 89
imp 2747 89
imp 373 2748
imp 2749 89
imp 2750 89
imp 356 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
s 2718
= 375 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 414
all 2765
all 2766
all 2767
s 2729
* 2769 5
s 2770
= 1535 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 1533
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 373 2788
imp 2789 89
imp 2790 89
imp 356 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2759 2800
imp 2801 89
imp 791 2802
imp 693 2803
all 2804
all 2805
all 2806
imp 2715 2807
imp 2675 2808
all 2809
spec 1578 567 1810
spec 2810 112 2811
spec 2637 5 2812
mp 2100 2813 1810
= 1370 1823
imp 2815 89
all 2816
imp 2817 89
+ 1828 225
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
imp 2826 89
imp 1821 2827
imp 2828 89
imp 2829 89
imp 373 2830
imp 2831 89
imp 2832 89
imp 356 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
= 1881 1
= 1 516
= 516 1
= 1 1881
+ 567 0
s 2846
+ 515 0
s 2848
= 2849 193
add0 567
law 2851
refl 2847
law 2853
subst 2850 2846 567 2852 2854
addS 567 0
law 2856
subst 2842 2847 568 2855 2857
refl 1879
law 2859
subst 2845 1879 568 2858 2860
subst 2844 1879 1865 1887 2861
refl 568
law 2863
subst 2843 568 1865 2862 2864
subst 2842 1865 568 2865 1887
subst 2841 1879 568 2866 1810
mp 2508 2814 2867
spec 2481 225 2868
spec 2381 17 2869
spec 2221 1 2870
mp 2061 2871 1810
= 224 1823
imp 2873 89
all 2874
imp 2875 89
+ 1828 127
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1821 2885
imp 2886 89
imp 2887 89
imp 373 2888
imp 2889 89
imp 2890 89
imp 356 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
+ 225 51
= 1879 1
+ 51 225
= 1 568
= 568 1
+ 1 567
= 1868 2905
spec 15 225 1810
spec 2906 51 2907
= 1 1879
+ 225 0
s 2910
= 2847 193
add0 225
law 2913
refl 2911
law 2915
subst 2912 2910 225 2914 2916
addS 225 0
law 2918
subst 2901 2911 226 2917 2919
refl 2900
law 2921
subst 2909 2900 226 2920 2922
subst 2904 2900 2902 2908 2923
refl 226
law 2925
subst 2903 226 2902 2924 2926
subst 2901 2902 226 2927 2908
subst 2899 2900 226 2928 1810
mp 2023 2872 2929
mp 1628 1810 1810
intro 2931
intro 2932
mp 1984 2930 2933
intro 2934
dne 2935
mp 1628 1937 2936
intro 2937
intro 2938
intro 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
gen 2945
gen 2946
gen 2947
gen 2948
intro 2949
= 419 1236
imp 2951 89
all 2952
imp 2953 89
+ 1241 112
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 89
imp 1230 2963
imp 2964 89
imp 2965 89
imp 373 2966
imp 2967 89
imp 2968 89
imp 356 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
+ 1473 725
s 2978
= 375 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 414
all 2984
all 2985
all 2986
+ 655 226
s 2988
s 2989
* 2990 5
s 2991
= 1488 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 1486
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 89
imp 2987 3006
imp 3007 89
imp 3008 89
imp 373 3009
imp 3010 89
imp 3011 89
imp 356 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
s 2979
= 375 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 414
all 3026
all 3027
all 3028
s 2990
* 3030 5
s 3031
= 1535 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 1533
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3029 3046
imp 3047 89
imp 3048 89
imp 373 3049
imp 3050 89
imp 3051 89
imp 356 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3020 3061
imp 3062 89
imp 2977 3063
imp 764 3064
all 3065
all 3066
imp 1573 3067
all 3068
= 224 343
imp 3070 89
all 3071
imp 3072 89
+ 348 127
= 17 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
imp 3081 89
imp 418 3082
imp 3083 89
imp 3084 89
imp 373 3085
imp 3086 89
imp 3087 89
imp 356 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
+ 1669 0
s 3097
= 375 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 414
all 3103
all 3104
all 3105
* 567 127
+ 3107 2141
s 3108
+ 3109 1
s 2849
* 3111 5
s 3112
= 3110 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 3108
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
imp 3106 3127
imp 3128 89
imp 3129 89
imp 373 3130
imp 3131 89
imp 3132 89
imp 356 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
s 3098
= 375 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 414
all 3147
all 3148
all 3149
* 225 1274
+ 1485 3151
s 3152
+ 3153 1
s 3111
* 3155 5
s 3156
= 3154 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 3152
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3150 3171
imp 3172 89
imp 3173 89
imp 373 3174
imp 3175 89
imp 3176 89
imp 356 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3141 3186
imp 3187 89
imp 483 3188
imp 3096 3189
all 3190
all 3191
ind 1573
+ 1473 0
s 3194
= 375 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 414
all 3200
all 3201
all 3202
+ 655 0
s 3204
s 3205
* 3206 5
s 3207
= 419 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 112
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 3221 89
imp 3203 3222
imp 3223 89
imp 3224 89
imp 373 3225
imp 3226 89
imp 3227 89
imp 356 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
+ 148 70
+ 146 148
= 1 3238
* 127 1
+ 3240 148
= 3241 112
= 1 17
spec 447 5 1810
mp 3096 3244 1810
refl 5
law 3246
subst 3243 5 0 3245 3247
* 127 0
+ 3249 817
= 3250 112
= 1 5
spec 485 1 1810
mp 483 3253 1810
refl 1
law 3255
subst 3252 1 51 3254 3256
* 112 51
+ 3249 3258
= 3259 1
+ 0 17
spec 3 17 1810
* 17 51
+ 0 3263
+ 0 3258
= 3265 2
spec 53 17 1810
refl 3264
law 3268
subst 3266 3263 17 3267 3269
+ 1 3258
= 3259 3271
* 112 0
mul0 112
law 3274
+ 3273 3263
refl 3276
law 3277
subst 3272 3273 0 3275 3278
subst 3260 3264 3261 3270 3279
subst 3260 3261 17 3262 3280
subst 3251 51 1 3257 3281
subst 3242 0 5 3248 3282
refl 3237
law 3284
subst 3239 3237 17 3283 3285
= 2070 1823
imp 3287 89
all 3288
imp 3289 89
+ 1828 567
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 3298 89
imp 1821 3299
imp 3300 89
imp 3301 89
imp 373 3302
imp 3303 89
imp 3304 89
imp 356 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
+ 127 0
s 3314
= 226 1
+ 51 127
= 1 2911
= 2911 1
+ 127 51
+ 225 1
+ 1 225
= 3321 3322
spec 15 127 1810
spec 3323 51 3324
= 1 2900
= 2900 1
= 2911 193
add0 127
law 3329
refl 3315
law 3331
subst 3328 3314 127 3330 3332
addS 127 0
law 3334
subst 3327 3315 223 3333 3335
refl 3320
law 3337
subst 3326 3320 223 3336 3338
subst 3319 223 3320 3339 3333
subst 3319 3320 3317 3325 3340
subst 3318 3315 3317 3341 3332
subst 3316 3320 3317 3325 3339
subst 3316 3317 3315 3342 3343
subst 3313 223 3315 3344 1810
subst 3236 17 3237 3286 3345
mp 3141 1810 3346
s 3195
= 375 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 414
all 3353
all 3354
all 3355
s 3206
* 3357 5
s 3358
= 419 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 112
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 373 3376
imp 3377 89
imp 3378 89
imp 356 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
+ 112 17
+ 817 68
* 127 5
* 112 18
+ 3390 3391
= 1 3392
* 112 13
+ 3390 3394
= 3395 1274
* 112 2
+ 3240 3397
= 3398 1274
* 127 51
+ 0 51
* 112 3401
+ 3400 3402
= 3403 1
+ 17 112
= 1 1274
+ 1 127
= 128 3407
spec 15 112 1810
spec 3408 17 3409
refl 3388
law 3411
subst 3406 3388 3405 3410 3412
* 17 3401
+ 112 3414
+ 127 3402
= 3416 128
= 3402 1
= 3402 817
spec 3 51 1810
refl 3414
law 3421
subst 3419 3401 51 3420 3422
subst 3418 3263 17 3267 3423
refl 3415
law 3425
subst 3417 3414 17 3424 3426
+ 1 3402
= 3403 3428
spec 53 112 1810
+ 3258 3414
refl 3431
law 3432
subst 3429 3258 112 3430 3433
subst 3404 3415 3388 3427 3434
subst 3404 3388 3405 3410 3435
subst 3404 3405 3388 3413 3436
subst 3399 51 1 3257 3437
subst 3396 0 5 3248 3438
refl 3389
law 3440
subst 3393 3389 3388 3439 3441
+ 1858 1
= 3443 1823
imp 3444 89
all 3445
imp 3446 89
+ 1828 1853
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 1821 3456
imp 3457 89
imp 3458 89
imp 373 3459
imp 3460 89
imp 3461 89
imp 356 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
s 3315
= 734 1
+ 51 3317
s 2911
= 1 3474
= 3474 1
+ 3317 51
+ 2902 51
= 3478 1
+ 51 3320
+ 51 2900
= 3481 341
refl 3480
law 3483
subst 3482 3320 3317 3325 3484
+ 2902 1
+ 51 3321
= 3486 3487
+ 51 5
+ 3489 1
+ 51 8
= 3490 3491
all 3492
spec 23 51 1810
spec 3493 127 3494
spec 3488 51 3495
subst 3479 3480 3473 3485 3496
s 3317
= 1 3478
+ 3317 0
s 3500
+ 2902 0
s 3502
= 3503 193
add0 3317
law 3505
refl 3501
law 3507
subst 3504 3500 3317 3506 3508
addS 3317 0
law 3510
subst 3479 3501 3498 3509 3511
refl 3477
law 3513
subst 3499 3477 3498 3512 3514
= 3474 193
refl 3471
law 3517
subst 3516 3315 3317 3341 3518
subst 3476 3498 3477 3515 3519
subst 3476 3477 3473 3497 3520
subst 3475 3471 3473 3521 3518
= 734 193
refl 526
law 3524
subst 3523 223 3317 3343 3525
subst 3472 3498 3477 3515 3526
subst 3472 3477 3473 3497 3527
subst 3472 3473 3471 3522 3528
= 375 2230
imp 3530 89
all 3531
imp 3532 89
imp 3533 414
all 3534
all 3535
all 3536
* 517 5
s 3538
= 1370 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 225
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
imp 3552 89
imp 3537 3553
imp 3554 89
imp 3555 89
imp 373 3556
imp 3557 89
imp 3558 89
imp 356 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
= 375 1669
imp 3568 89
all 3569
imp 3570 89
imp 3571 414
all 3572
all 3573
all 3574
* 516 5
s 3576
= 2070 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 567
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3575 3591
imp 3592 89
imp 3593 89
imp 373 3594
imp 3595 89
imp 3596 89
imp 356 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 1629 2033
imp 3606 89
all 3607
imp 3608 89
+ 2038 515
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 2031 3618
imp 3619 89
imp 3620 89
imp 373 3621
imp 3622 89
imp 3623 89
imp 356 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
= 375 2685
imp 3633 89
all 3634
imp 3635 89
imp 3636 414
all 3637
all 3638
all 3639
+ 515 112
s 3641
+ 3642 1
s 1222
* 3644 5
s 3645
= 3643 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 3641
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3640 3660
imp 3661 89
imp 3662 89
imp 373 3663
imp 3664 89
imp 3665 89
imp 356 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 2023 3674
imp 3632 3675
= 224 2072
imp 3677 89
all 3678
imp 3679 89
+ 2077 127
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 89
imp 2069 3689
imp 3690 89
imp 3691 89
imp 373 3692
imp 3693 89
imp 3694 89
imp 356 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
s 2101
= 375 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 414
all 3709
all 3710
all 3711
s 1425
* 3713 5
s 3714
= 1276 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 1274
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
imp 3712 3729
imp 3730 89
imp 3731 89
imp 373 3732
imp 3733 89
imp 3734 89
imp 356 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 2139 3743
imp 3703 3744
all 3745
spec 1307 127 1810
spec 3746 112 3747
spec 3676 17 3748
mp 3605 3749 1810
mp 3567 3750 1810
subst 3470 526 3471 3529 3751
subst 3387 3388 3389 3442 3752
mp 3185 3347 3753
intro 3754
intro 3755
intro 3756
gen 3757
gen 3758
mp 3192 3193 3759
= 419 570
imp 3761 89
all 3762
imp 3763 89
+ 575 112
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
imp 3772 89
imp 566 3773
imp 3774 89
imp 3775 89
imp 373 3776
imp 3777 89
imp 3778 89
imp 356 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
spec 1368 17 1810
+ 1580 599
s 3791
= 375 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 414
all 3797
all 3798
all 3799
* 655 225
+ 3801 1484
s 3802
+ 3803 1
+ 558 568
s 3805
s 3806
* 3807 5
s 3808
= 3804 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 3802
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3800 3823
imp 3824 89
imp 3825 89
imp 373 3826
imp 3827 89
imp 3828 89
imp 356 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
s 3792
= 375 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 414
all 3843
all 3844
all 3845
+ 225 127
* 515 3847
+ 2301 3848
s 3849
+ 3850 1
s 3807
* 3852 5
s 3853
= 3851 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 3849
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
imp 3867 89
imp 3846 3868
imp 3869 89
imp 3870 89
imp 373 3871
imp 3872 89
imp 3873 89
imp 356 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3837 3883
imp 3884 89
+ 1580 558
s 3886
= 375 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 414
all 3892
all 3893
all 3894
* 515 225
+ 2341 3896
s 3897
+ 3898 1
+ 558 567
s 3900
s 3901
* 3902 5
s 3903
= 3899 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 3897
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3895 3918
imp 3919 89
imp 3920 89
imp 373 3921
imp 3922 89
imp 3923 89
imp 356 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
s 3887
= 375 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 414
all 3938
all 3939
all 3940
+ 112 225
* 515 3942
+ 3801 3943
s 3944
+ 3945 1
s 3902
* 3947 5
s 3948
= 3946 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 3944
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
imp 3941 3963
imp 3964 89
imp 3965 89
imp 373 3966
imp 3967 89
imp 3968 89
imp 356 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3932 3978
imp 3979 89
+ 1657 2230
s 3981
= 375 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 414
all 3987
all 3988
all 3989
+ 1669 516
s 3991
s 3992
* 3993 5
s 3994
= 419 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 112
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 89
imp 3990 4009
imp 4010 89
imp 4011 89
imp 373 4012
imp 4013 89
imp 4014 89
imp 356 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
* 225 17
* 127 42
+ 4024 4025
+ 4024 3390
+ 1485 4024
= 1 4028
* 225 1
+ 1485 4030
+ 5 112
* 225 4032
+ 1485 4033
= 4031 4034
= 224 1436
imp 4036 89
all 4037
imp 4038 89
+ 1441 127
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 1433 4048
imp 4049 89
imp 4050 89
imp 373 4051
imp 4052 89
imp 4053 89
imp 356 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
= 1370 610
imp 4063 89
all 4064
imp 4065 89
+ 615 225
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 607 4075
imp 4076 89
imp 4077 89
imp 373 4078
imp 4079 89
imp 4080 89
imp 356 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 224 3577
imp 4090 89
all 4091
imp 4092 89
+ 3582 127
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 3575 4102
imp 4103 89
imp 4104 89
imp 373 4105
imp 4106 89
imp 4107 89
imp 356 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
= 2070 3539
imp 4117 89
all 4118
imp 4119 89
+ 3544 567
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 3537 4129
imp 4130 89
imp 4131 89
imp 373 4132
imp 4133 89
imp 4134 89
imp 356 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
= 375 2270
imp 4144 89
all 4145
imp 4146 89
imp 4147 414
all 4148
all 4149
all 4150
s 517
* 4152 5
s 4153
= 419 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 112
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4167 89
imp 4151 4168
imp 4169 89
imp 4170 89
imp 373 4171
imp 4172 89
imp 4173 89
imp 356 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
= 1 4032
imp 4182 4183
imp 4143 4184
imp 4116 4185
= 224 1995
imp 4187 89
all 4188
imp 4189 89
+ 2000 127
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
imp 1993 4199
imp 4200 89
imp 4201 89
imp 373 4202
imp 4203 89
imp 4204 89
imp 356 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
= 419 3646
imp 4214 89
all 4215
imp 4216 89
+ 3651 112
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 89
imp 3640 4226
imp 4227 89
imp 4228 89
imp 373 4229
imp 4230 89
imp 4231 89
imp 356 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 1465
imp 4213 4241
imp 2061 4242
all 4243
= 1370 2072
imp 4245 89
all 4246
imp 4247 89
+ 2077 225
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
imp 4256 89
imp 2069 4257
imp 4258 89
imp 4259 89
imp 373 4260
imp 4261 89
imp 4262 89
imp 356 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
= 419 3715
imp 4272 89
all 4273
imp 4274 89
+ 3720 112
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
imp 4283 89
imp 3712 4284
imp 4285 89
imp 4286 89
imp 373 4287
imp 4288 89
imp 4289 89
imp 356 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 1465
imp 2508 4299
imp 4271 4300
all 4301
all 4302
spec 1471 112 1810
spec 4303 1 4304
spec 4244 17 4305
spec 4186 5 4306
mp 3787 4307 1810
mp 4089 4308 1810
mp 4062 4309 1810
subst 3243 5 42 4310 3247
refl 4026
law 4312
subst 4035 42 5 4311 4313
refl 4027
law 4315
subst 4029 4027 4026 4314 4316
* 558 567
+ 127 567
* 655 4319
+ 4318 4320
s 4321
+ 4322 1
= 4323 1823
imp 4324 89
all 4325
imp 4326 89
+ 1828 4321
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 1821 4336
imp 4337 89
imp 4338 89
imp 373 4339
imp 4340 89
imp 4341 89
imp 356 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
s 2181
s 4351
+ 567 246
s 4353
+ 515 127
s 4355
s 4356
= 4357 1
+ 112 567
+ 51 4359
+ 51 4360
+ 515 223
s 4362
= 1 4363
= 4363 1
+ 4360 51
+ 127 515
+ 51 4367
+ 4368 51
= 4369 1
+ 4359 51
+ 51 4371
+ 4367 51
+ 51 4373
= 4374 341
= 4373 1
+ 112 1865
+ 127 341
+ 51 128
= 4378 4379
+ 225 8
+ 5 3321
= 4381 4382
all 4383
spec 34 112 1810
spec 4384 51 4385
spec 4380 567 4386
+ 112 1879
+ 127 1881
= 4389 128
refl 4388
law 4391
subst 4390 1879 1865 1887 4392
+ 4367 1
+ 127 1872
= 4394 4395
+ 980 1
= 4397 4381
all 4398
spec 23 112 1810
spec 4399 567 4400
spec 4396 51 4401
subst 4376 4388 4377 4393 4402
subst 4376 4377 4360 4387 4403
refl 4372
law 4405
subst 4375 4371 4360 4404 4406
+ 4368 1
+ 51 4394
= 4408 4409
spec 3493 4359 3494
spec 4410 51 4411
subst 4370 4372 4361 4407 4412
s 4360
= 1 4369
+ 4360 0
s 4416
+ 4368 0
s 4418
= 4419 193
add0 4360
law 4421
refl 4417
law 4423
subst 4420 4416 4360 4422 4424
addS 4360 0
law 4426
subst 4370 4417 4414 4425 4427
refl 4366
law 4429
subst 4415 4366 4414 4428 4430
= 4363 193
= 4362 1
+ 51 112
+ 567 4434
+ 515 3317
= 4436 1
+ 51 2181
+ 51 4355
= 4439 341
spec 1885 112 1886
refl 4438
law 4442
subst 4440 2181 4359 4441 4443
+ 515 341
+ 51 1872
= 4445 4446
+ 655 8
+ 655 1
+ 5 4449
= 4448 4450
all 4451
spec 34 567 1810
spec 4452 51 4453
spec 4447 112 4454
subst 4437 4438 4360 4444 4455
= 4362 1872
= 223 1
+ 112 51
spec 3408 51 3409
= 1 3320
= 3320 1
+ 112 0
s 4463
= 3315 193
add0 112
law 4466
refl 4464
law 4468
subst 4465 4463 112 4467 4469
addS 112 0
law 4471
subst 4462 4464 246 4470 4472
refl 4459
law 4474
subst 4461 4459 246 4473 4475
subst 4458 4459 4434 4460 4476
refl 4353
law 4478
subst 4457 246 4434 4477 4479
subst 4433 4435 4360 4456 4480
refl 4354
law 4482
subst 4432 4353 4360 4481 4483
subst 4365 4414 4366 4431 4484
subst 4365 4366 4361 4413 4485
subst 4364 4354 4361 4486 4483
= 4357 193
= 4356 1
s 4359
= 1 4373
+ 4359 0
s 4492
+ 4367 0
s 4494
= 4495 193
add0 4359
law 4497
refl 4493
law 4499
subst 4496 4492 4359 4498 4500
addS 4359 0
law 4502
subst 4376 4493 4490 4501 4503
refl 4371
law 4505
subst 4491 4371 4490 4504 4506
= 4356 193
refl 4351
law 4509
subst 4508 2181 4359 4441 4510
subst 4489 4490 4371 4507 4511
subst 4489 4371 4360 4404 4512
refl 4352
law 4514
subst 4488 4351 4360 4513 4515
subst 4358 4414 4366 4431 4516
subst 4358 4366 4361 4413 4517
subst 4358 4361 4354 4487 4518
mp 3977 1810 1810
intro 4520
intro 4521
mp 3979 1810 4522
intro 4523
dne 4524
subst 4350 4352 4354 4519 4525
subst 4023 4026 4027 4317 4526
mp 3837 1810 4527
s 3982
= 375 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 414
all 4534
all 4535
all 4536
s 3993
* 4538 5
s 4539
= 419 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 112
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 89
imp 4537 4554
imp 4555 89
imp 4556 89
imp 373 4557
imp 4558 89
imp 4559 89
imp 356 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
+ 4030 146
+ 4569 4026
* 225 5
* 127 18
+ 4571 4572
* 567 17
* 225 3388
+ 4574 4575
= 1 4576
* 567 1
* 225 113
+ 4578 4579
* 567 5
+ 4581 2141
+ 4582 4034
= 4580 4583
* 567 4032
+ 112 4032
* 225 4586
+ 4585 4587
= 4588 1
* 1 127
* 1 225
* 17 127
* 17 225
+ 4592 4593
+ 4592 4594
+ 4591 4595
+ 4590 4596
= 1 4583
= 4583 1
+ 4591 4592
+ 4590 4594
+ 4600 4601
* 5 567
* 112 225
+ 4603 4604
* 5 225
* 112 567
+ 4604 4607
+ 4606 4608
+ 4605 4609
= 4610 1
+ 4590 4595
+ 4591 4612
+ 4606 1
+ 4603 4614
+ 4603 1
+ 4606 4616
= 4615 4617
* 17 515
+ 4619 8
+ 4619 1
+ 5 4621
= 4620 4622
all 4623
spec 34 4591 1810
spec 4624 4590 4625
spec 4618 4595 4626
+ 4592 4601
+ 4591 4628
+ 4604 4609
+ 4603 4630
= 4631 4616
+ 4604 4614
+ 4604 1
+ 4606 4634
= 4633 4635
* 127 567
+ 4637 8
+ 4637 1
+ 5 4639
= 4638 4640
all 4641
spec 34 4592 1810
spec 4642 4590 4643
spec 4636 4594 4644
refl 4629
law 4646
subst 4632 4628 4612 4645 4647
+ 4605 1
+ 4603 4634
= 4649 4650
+ 4619 5
+ 4652 1
= 4653 4620
all 4654
spec 23 4591 1810
spec 4655 4592 4656
spec 4651 4601 4657
subst 4611 4629 4613 4648 4658
subst 4611 4613 4597 4627 4659
+ 4600 4026
+ 4605 4034
= 4662 4649
= 4034 1
+ 4590 4592
+ 4593 4665
+ 4606 4604
+ 4607 4667
= 4668 1
+ 4593 4592
+ 4590 4670
+ 4607 4604
+ 4606 4672
= 4673 4614
+ 4607 1
+ 1 4607
= 4675 4676
spec 15 4593 1810
spec 4677 4592 4678
refl 4671
law 4680
subst 4674 4670 4594 4679 4681
+ 4607 4614
+ 4606 4675
= 4683 4684
* 127 515
+ 4686 8
+ 4686 1
+ 5 4688
= 4687 4689
all 4690
spec 34 4593 1810
spec 4691 4590 4692
spec 4685 4592 4693
subst 4669 4671 4601 4682 4694
+ 4593 4025
+ 4607 4033
= 4697 4675
= 4033 1
+ 3240 146
+ 4571 2141
= 4701 1
+ 4590 146
+ 4606 2141
= 4704 4614
= 4030 4591
spec 66 127 1810
spec 4706 17 4707
refl 4703
law 4709
subst 4705 146 4592 4708 4710
+ 1 2141
= 4701 4712
spec 4706 1 4707
refl 4700
law 4715
subst 4713 3240 4590 4714 4716
subst 4702 4703 4665 4711 4717
* 225 8
+ 4571 4030
= 4719 4720
* 567 8
+ 4581 4578
= 4722 4723
all 4724
spec 74 127 1810
spec 4725 1 4726
spec 4721 17 4727
subst 4699 4700 4665 4718 4728
refl 4696
law 4730
subst 4698 4025 4665 4729 4731
+ 1 4033
= 4034 4733
* 1 567
= 4578 4735
spec 66 225 1810
spec 4736 17 4737
subst 4734 4024 4593 4738 4313
subst 4664 4696 4666 4732 4739
subst 4664 4666 4601 4695 4740
refl 4661
law 4742
subst 4663 4026 4601 4741 4743
+ 1 4034
= 4583 4745
= 4582 1
+ 4591 146
+ 4603 2141
= 4749 4616
refl 4748
law 4751
subst 4750 146 4592 4708 4752
= 4582 4712
spec 4736 1 4737
refl 4569
law 4756
subst 4754 4030 4591 4755 4757
subst 4747 4748 4600 4753 4758
refl 4570
law 4760
subst 4746 4569 4600 4759 4761
subst 4599 4661 4602 4744 4762
subst 4599 4602 4597 4660 4763
subst 4598 4570 4597 4764 4761
+ 4591 4593
+ 4592 4592
+ 4590 4767
+ 4766 4768
+ 4603 4607
+ 4604 4604
+ 4606 4771
+ 4770 4772
= 4773 1
+ 4593 4768
+ 4591 4775
+ 4607 4772
+ 4603 4777
= 4778 4616
= 4777 1
+ 4593 4767
+ 4590 4781
+ 4607 4771
+ 4606 4783
= 4784 4614
= 4783 1
+ 4592 4670
+ 4604 4672
= 4788 4634
refl 4787
law 4790
subst 4789 4670 4594 4679 4791
+ 4607 4634
+ 4604 4675
= 4793 4794
spec 4691 4592 4692
spec 4795 4592 4796
subst 4786 4787 4595 4792 4797
refl 4782
law 4799
subst 4785 4781 4595 4798 4800
spec 4685 4767 4693
subst 4780 4782 4612 4801 4802
refl 4776
law 4804
subst 4779 4775 4612 4803 4805
+ 4770 1
+ 4603 4675
= 4807 4808
spec 4655 4593 4656
spec 4809 4768 4810
subst 4774 4776 4613 4806 4811
subst 4774 4613 4597 4627 4812
+ 17 42
* 127 4814
+ 4766 4815
+ 4770 4587
= 4817 4807
= 4587 1
+ 17 17
+ 1 4820
* 127 4821
+ 112 112
+ 5 4823
* 225 4824
= 4825 1
* 127 4820
+ 3240 4827
* 225 4823
+ 4571 4829
= 4830 1
+ 4590 4827
+ 4606 4829
= 4833 4614
= 4829 1
+ 146 146
+ 2141 2141
= 4837 1
+ 4592 146
+ 4604 2141
= 4840 4634
refl 4839
law 4842
subst 4841 146 4592 4708 4843
= 4837 4712
refl 4836
law 4846
subst 4845 146 4592 4708 4847
subst 4838 4839 4767 4844 4848
+ 2141 4030
= 4579 4850
spec 4725 17 4726
spec 4851 17 4852
subst 4835 4836 4767 4849 4853
refl 4832
law 4855
subst 4834 4827 4767 4854 4856
+ 1 4829
= 4830 4858
refl 4828
law 4860
subst 4859 3240 4590 4714 4861
subst 4831 4832 4768 4857 4862
spec 4721 4820 4727
subst 4826 4828 4768 4863 4864
= 4587 4030
+ 112 8
+ 5 113
= 4867 4868
+ 127 8
+ 5 128
= 4870 4871
all 4872
spec 34 17 1810
spec 4873 1 4874
spec 4869 17 4875
refl 4815
law 4877
subst 4866 4814 4821 4876 4878
subst 4819 4822 4768 4865 4879
refl 4816
law 4881
subst 4818 4815 4768 4880 4882
+ 1 4587
= 4588 4884
* 225 42
= 4585 1
+ 4030 4024
+ 4581 1485
= 4889 1
+ 4591 4024
+ 4603 1485
= 4892 4616
refl 4891
law 4894
subst 4893 4024 4593 4738 4895
+ 1 1485
= 4889 4897
refl 4888
law 4899
subst 4898 4030 4591 4755 4900
subst 4890 4891 4766 4896 4901
* 515 8
* 515 5
* 515 1
+ 4904 4905
= 4903 4906
all 4907
spec 74 225 1810
spec 4908 1 4909
spec 4724 17 4910
subst 4887 4888 4766 4902 4911
+ 4886 4815
refl 4913
law 4914
subst 4885 4886 4766 4912 4915
subst 4589 4816 4769 4883 4916
subst 4589 4769 4597 4813 4917
subst 4589 4597 4570 4765 4918
subst 4584 42 5 4311 4919
refl 4573
law 4921
subst 4577 4573 4570 4920 4922
* 655 567
+ 2393 4924
+ 4925 4321
s 4926
+ 4927 1
= 4928 1823
imp 4929 89
all 4930
imp 4931 89
+ 1828 4926
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
imp 1821 4941
imp 4942 89
imp 4943 89
imp 373 4944
imp 4945 89
imp 4946 89
imp 356 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
s 4352
s 4354
s 4357
= 4958 1
+ 51 4361
s 4363
= 1 4961
= 4961 1
+ 4361 51
+ 51 4368
+ 4965 51
= 4966 1
+ 51 4366
+ 51 4369
= 4969 341
refl 4968
law 4971
subst 4970 4366 4361 4413 4972
+ 4965 1
+ 51 4408
= 4974 4975
spec 3493 4360 3494
spec 4976 51 4977
subst 4967 4968 4960 4973 4978
s 4361
= 1 4966
+ 4361 0
s 4982
+ 4965 0
s 4984
= 4985 193
add0 4361
law 4987
refl 4983
law 4989
subst 4986 4982 4361 4988 4990
addS 4361 0
law 4992
subst 4967 4983 4980 4991 4993
refl 4964
law 4995
subst 4981 4964 4980 4994 4996
= 4961 193
refl 4957
law 4999
subst 4998 4354 4361 4486 5000
subst 4963 4980 4964 4997 5001
subst 4963 4964 4960 4979 5002
subst 4962 4957 4960 5003 5000
= 4958 193
refl 4956
law 5006
subst 5005 4352 4361 4518 5007
subst 4959 4980 4964 4997 5008
subst 4959 4964 4960 4979 5009
subst 4959 4960 4957 5004 5010
+ 1657 1669
s 5012
= 375 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 414
all 5018
all 5019
all 5020
s 4925
+ 5022 1
+ 1669 515
s 5024
s 5025
* 5026 5
s 5027
= 5023 5028
imp 5029 89
all 5030
imp 5031 89
* 1 5028
+ 5033 4925
= 17 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5032 5039
imp 5040 89
imp 5041 89
imp 5021 5042
imp 5043 89
imp 5044 89
imp 373 5045
imp 5046 89
imp 5047 89
imp 356 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
s 5013
= 375 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 414
all 5062
all 5063
all 5064
s 5026
* 5066 5
s 5067
= 419 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 112
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
imp 5081 89
imp 5065 5082
imp 5083 89
imp 5084 89
imp 373 5085
imp 5086 89
imp 5087 89
imp 356 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
s 5057
= 375 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 414
all 5102
all 5103
all 5104
+ 4925 112
s 5106
+ 5107 1
s 5066
* 5109 5
s 5110
= 5108 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 5106
= 17 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
imp 5124 89
imp 5105 5125
imp 5126 89
imp 5127 89
imp 373 5128
imp 5129 89
imp 5130 89
imp 356 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5096 5139
imp 5056 5140
+ 1734 1473
s 5142
= 375 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 414
all 5148
all 5149
all 5150
* 1522 5
s 5152
= 224 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 127
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
imp 5151 5167
imp 5168 89
imp 5169 89
imp 373 5170
imp 5171 89
imp 5172 89
imp 356 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
s 5143
= 375 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 414
all 5187
all 5188
all 5189
s 1522
* 5191 5
s 5192
= 419 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 112
= 17 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
imp 5206 89
imp 5190 5207
imp 5208 89
imp 5209 89
imp 373 5210
imp 5211 89
imp 5212 89
imp 356 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
s 5182
= 375 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 414
all 5227
all 5228
all 5229
s 5191
* 5231 5
s 5232
= 1276 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 1274
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 5246 89
imp 5230 5247
imp 5248 89
imp 5249 89
imp 373 5250
imp 5251 89
imp 5252 89
imp 356 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5221 5261
imp 5181 5262
all 5263
spec 1307 4351 1810
spec 5264 4569 5265
spec 5141 4026 5266
mp 3932 1810 1810
intro 5268
intro 5269
mp 3979 1810 5270
intro 5271
dne 5272
mp 3932 5267 5273
mp 3977 5274 4525
subst 4955 4956 4957 5011 5275
subst 4568 4570 4573 4923 5276
mp 3882 4528 5277
intro 5278
intro 5279
= 419 3539
imp 5281 89
all 5282
imp 5283 89
+ 3544 112
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5284 5290
imp 5291 89
imp 5292 89
imp 3537 5293
imp 5294 89
imp 5295 89
imp 373 5296
imp 5297 89
imp 5298 89
imp 356 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
+ 2393 2341
s 5308
+ 5309 1
= 5310 5028
imp 5311 89
all 5312
imp 5313 89
+ 5033 5308
= 17 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
imp 5322 89
imp 5021 5323
imp 5324 89
imp 5325 89
imp 373 5326
imp 5327 89
imp 5328 89
imp 356 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
* 655 1274
+ 2439 5338
s 5339
+ 5340 1
= 5341 5068
imp 5342 89
all 5343
imp 5344 89
+ 5073 5339
= 17 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5345 5351
imp 5352 89
imp 5353 89
imp 5065 5354
imp 5355 89
imp 5356 89
imp 373 5357
imp 5358 89
imp 5359 89
imp 356 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5337 5369
imp 5370 89
imp 5307 5371
imp 4116 5372
= 224 2033
imp 5374 89
all 5375
imp 5376 89
+ 2038 127
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 5385 89
imp 2031 5386
imp 5387 89
imp 5388 89
imp 373 5389
imp 5390 89
imp 5391 89
imp 356 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
+ 2547 2439
s 5401
+ 5402 1
= 5403 5153
imp 5404 89
all 5405
imp 5406 89
+ 5158 5401
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 5151 5416
imp 5417 89
imp 5418 89
imp 373 5419
imp 5420 89
imp 5421 89
imp 356 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
* 558 1274
+ 2593 5431
s 5432
+ 5433 1
= 5434 5193
imp 5435 89
all 5436
imp 5437 89
+ 5198 5432
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 5190 5447
imp 5448 89
imp 5449 89
imp 373 5450
imp 5451 89
imp 5452 89
imp 356 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5430 5462
imp 5463 89
imp 2023 5464
imp 5400 5465
all 5466
spec 5467 1 1810
spec 5373 17 5468
mp 3787 5469 1810
mp 4089 5470 1810
mp 3980 5280 5471
mp 3885 1810 5472
intro 5473
gen 5474
mp 3789 3790 5475
intro 5476
dne 5477
intro 5478
intro 5479
gen 5480
gen 5481
intro 5482
gen 5483
mp 3069 3760 5484
intro 5485
intro 5486
gen 5487
gen 5488
gen 5489
mp 1579 2950 5490
intro 5491
s 3847
+ 5493 1
= 5494 1436
imp 5495 89
all 5496
imp 5497 89
+ 1441 3847
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 1433 5507
imp 5508 89
imp 5509 89
imp 373 5510
imp 5511 89
imp 5512 89
imp 356 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
= 224 4154
imp 5522 89
all 5523
imp 5524 89
+ 4159 127
= 17 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
imp 5533 89
imp 4151 5534
imp 5535 89
imp 5536 89
imp 373 5537
imp 5538 89
imp 5539 89
imp 356 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 4182 104
imp 5548 5549
= 224 3646
imp 5551 89
all 5552
imp 5553 89
+ 3651 127
= 17 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
imp 5562 89
imp 3640 5563
imp 5564 89
imp 5565 89
imp 373 5566
imp 5567 89
imp 5568 89
imp 356 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 4240 104
imp 5577 5578
all 5579
spec 724 374 1810
spec 5580 1 5581
spec 5550 18 5582
mp 1464 5583 1810
+ 4351 1
= 5585 4154
imp 5586 89
all 5587
imp 5588 89
+ 4159 2181
= 17 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5589 5595
imp 5596 89
imp 5597 89
imp 4151 5598
imp 5599 89
imp 5600 89
imp 373 5601
imp 5602 89
imp 5603 89
imp 356 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5307 5612
imp 3605 5613
= 1276 3646
imp 5615 89
all 5616
imp 5617 89
+ 3651 1274
= 17 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5618 5624
imp 5625 89
imp 5626 89
imp 3640 5627
imp 5628 89
imp 5629 89
imp 373 5630
imp 5631 89
imp 5632 89
imp 356 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 2023 5641
imp 5400 5642
all 5643
spec 1307 112 1810
spec 5644 17 5645
spec 5614 5 5646
mp 1397 5647 1810
mp 1424 5648 1810
mp 5521 5584 5649
intro 5650
intro 5651
intro 5652
gen 5653
gen 5654
gen 5655
gen 5656
mp 1472 5492 5657
intro 5658
imp 1368 1341
all 5660
imp 446 89
all 5662
imp 5663 89
ind 1368
spec 5662 0 1810
mp 1323 5666 1810
intro 5667
mp 5664 5665 5668
spec 1341 1 1810
intro 5670
gen 5671
mp 5661 5669 5672
mp 1369 5659 5673
intro 5674
imp 557 89
all 5676
imp 5677 89
imp 1341 5678
all 5679
imp 483 89
all 5681
imp 5682 89
ind 1341
spec 5681 51 1810
mp 1338 5685 1810
intro 5686
mp 5683 5684 5687
imp 2977 89
all 5689
imp 5690 89
= 1233 1436
imp 5692 89
all 5693
imp 5694 89
+ 1441 1231
= 17 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
imp 5703 89
imp 1433 5704
imp 5705 89
imp 5706 89
imp 373 5707
imp 5708 89
imp 5709 89
imp 356 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 3787 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 791 5724
spec 1272 5 1810
spec 5725 1 5726
mp 1221 5727 1810
imp 1464 89
all 5729
imp 5730 89
spec 5729 13 1810
mp 1264 1810 1810
intro 5733
intro 5734
mp 1266 1810 5735
intro 5736
dne 5737
mp 1264 5732 5738
intro 5739
mp 5731 1810 5740
intro 5741
gen 5742
mp 1269 5728 5743
intro 5744
dne 5745
mp 5691 1810 5746
intro 5747
gen 5748
mp 1340 1810 5749
intro 5750
dne 5751
intro 5752
gen 5753
mp 5680 5688 5754
mp 1342 5675 5755
intro 5756
s 357
s 5758
= 5759 349
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 347 5764
imp 5765 89
= 5759 366
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 364 5771
imp 5772 89
= 5759 314
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 312 5778
imp 5779 89
= 5759 387
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 385 5785
imp 5786 89
= 5759 405
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 403 5792
imp 5793 89
imp 5787 5794
imp 5780 5795
imp 452 5796
all 5797
all 5798
all 5799
imp 5773 89
imp 5800 5801
imp 5802 89
imp 5803 89
imp 5773 5804
imp 5805 89
imp 5806 89
imp 5766 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
spec 1336 5759 1810
* 51 51
s 5814
= 341 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 0
= 5759 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
* 357 51
s 5829
= 358 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 51
= 5759 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
* 246 51
s 5844
= 169 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 17
= 5759 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
* 374 51
s 5859
= 7 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 5
= 5759 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
* 397 51
s 5874
= 396 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 18
= 5759 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 5873 5888
imp 5858 5889
imp 452 5890
all 5891
all 5892
all 5893
imp 5843 89
imp 5894 5895
imp 5896 89
imp 5897 89
imp 5843 5898
imp 5899 89
imp 5900 89
imp 5828 5901
imp 5902 89
spec 5810 51 1810
+ 51 51
= 5905 5815
spec 5817 51 1810
= 1 5815
= 5815 1
= 1 5905
= 5905 1
+ 51 0
s 5912
= 5913 193
add0 51
law 5915
refl 5913
law 5917
subst 5914 5912 51 5916 5918
addS 51 0
law 5920
subst 5911 5913 357 5919 5921
refl 5905
law 5923
subst 5910 5905 357 5922 5924
= 5815 193
spec 56 51 1810
refl 5815
law 5928
subst 5926 5814 51 5927 5929
subst 5909 357 5905 5925 5930
subst 5908 5815 5905 5931 5929
mp 5906 5907 5932
intro 5933
mp 5819 1810 5934
* 357 5815
+ 5936 0
= 5759 5937
spec 5823 357 1810
= 5759 1
+ 51 5905
+ 51 5941
= 1 5937
= 5937 1
+ 5942 0
add0 5942
law 5946
+ 1 0
= 5937 5948
= 5936 1
* 5905 5905
= 5951 1
+ 5905 5905
+ 5905 1
+ 51 341
= 5954 5955
spec 3493 51 3494
spec 5956 5905 5957
* 51 5905
+ 5959 5959
= 5960 1
+ 5905 5959
= 5962 5954
= 5959 1
+ 5814 5814
= 5965 1
+ 51 5814
= 5967 341
refl 5967
law 5969
subst 5968 5814 51 5927 5970
+ 1 5814
= 5965 5972
refl 5965
law 5974
subst 5973 5814 51 5927 5975
subst 5966 5967 5905 5971 5976
* 51 341
+ 5814 55
= 5978 5979
* 51 8
+ 342 55
= 5981 5982
all 5983
spec 74 51 1810
spec 5984 51 5985
spec 5980 51 5986
subst 5964 5965 5905 5977 5987
refl 5962
law 5989
subst 5963 5959 5905 5988 5990
+ 1 5959
= 5960 5992
refl 5960
law 5994
subst 5993 5959 5905 5988 5995
subst 5961 5962 5953 5991 5996
* 5905 1
+ 55 55
= 5998 5999
* 3489 1
+ 55 59
= 6001 6002
all 6003
spec 80 51 1810
spec 6004 51 6005
spec 6000 5905 6006
subst 5952 5960 5953 5997 6007
subst 5952 5953 5942 5958 6008
* 5905 5815
= 6010 5998
refl 6010
law 6012
subst 6011 5815 5905 5931 6013
= 5936 5820
refl 5936
law 6016
subst 6015 357 5905 5925 6017
subst 5950 6010 5951 6014 6018
subst 5950 5951 5942 6009 6019
refl 5937
law 6021
subst 5949 5936 5942 6020 6022
subst 5944 5945 5942 5947 6023
subst 5943 5937 5942 6024 6022
+ 5941 51
= 6026 1
+ 5905 51
+ 51 6028
= 6029 341
spec 5956 51 5957
refl 6029
law 6032
subst 6030 6028 5941 6031 6033
+ 5941 1
+ 51 5954
= 6035 6036
spec 3493 5905 3494
spec 6037 51 6038
subst 6027 6029 5942 6034 6039
s 5941
= 1 6026
+ 5941 0
s 6043
= 6044 193
add0 5941
law 6046
refl 6044
law 6048
subst 6045 6043 5941 6047 6049
addS 5941 0
law 6051
subst 6027 6044 6041 6050 6052
refl 6026
law 6054
subst 6042 6026 6041 6053 6055
= 5759 193
= 5758 1
s 5905
= 1 6028
= 6028 1
+ 5905 0
s 6062
= 6063 193
add0 5905
law 6065
refl 6063
law 6067
subst 6064 6062 5905 6066 6068
addS 5905 0
law 6070
subst 6061 6063 6059 6069 6071
refl 6028
law 6073
subst 6060 6028 6059 6072 6074
= 5758 193
refl 5758
law 6077
subst 6076 357 5905 5925 6078
subst 6058 6059 6028 6075 6079
subst 6058 6028 5941 6031 6080
refl 5759
law 6082
subst 6057 5758 5941 6081 6083
subst 5940 6041 6026 6056 6084
subst 5940 6026 5942 6040 6085
subst 5940 5942 5937 6025 6086
mp 5938 5939 6087
intro 6088
mp 5825 5935 6089
intro 6090
mp 5828 1810 6091
+ 357 51
= 6093 5830
spec 5832 51 1810
= 6093 1
= 1 5830
= 5830 1
= 5830 193
= 5829 1
* 5905 51
= 6101 1
spec 6000 51 6006
subst 6102 5965 5905 5977 6103
= 5829 52
refl 5829
law 6106
subst 6105 357 5905 5925 6107
subst 6100 6101 5905 6104 6108
refl 5830
law 6110
subst 6099 5829 5905 6109 6111
subst 6098 6059 6028 6075 6112
subst 6098 6028 5941 6031 6113
subst 6097 5830 5941 6114 6111
= 6093 1929
refl 6093
law 6117
subst 6116 357 5905 5925 6118
subst 6096 6028 5941 6031 6119
subst 6096 5941 5830 6115 6120
mp 6094 6095 6121
intro 6122
mp 5834 1810 6123
* 51 5830
+ 6125 51
= 5759 6126
spec 5838 51 1810
= 1 6126
= 6126 1
= 6126 1929
= 6125 1
* 51 5941
= 6133 1
+ 5814 5959
= 6135 1
+ 51 5959
= 6137 341
refl 6137
law 6139
subst 6138 5959 5905 5988 6140
= 6135 5992
refl 6135
law 6143
subst 6142 5814 51 5927 6144
subst 6136 6137 5941 6141 6145
spec 5980 5905 5986
subst 6134 6135 5941 6146 6147
= 6125 55
refl 6125
law 6150
subst 6149 5830 5941 6114 6151
subst 6132 6133 5941 6148 6152
refl 6126
law 6154
subst 6131 6125 5941 6153 6155
subst 6130 6026 5942 6040 6156
subst 6129 6126 5942 6157 6155
subst 5940 5942 6126 6158 6086
mp 6127 6128 6159
intro 6160
mp 5840 6124 6161
intro 6162
mp 5843 1810 6163
= 375 246
imp 6165 89
all 6166
imp 6167 89
spec 181 168 1810
= 341 246
imp 6170 89
all 6171
imp 6172 89
+ 526 1
= 6174 51
imp 6175 89
all 6176
imp 6177 89
= 6174 5
imp 6179 89
all 6180
imp 6181 89
imp 808 6182
imp 6178 6183
+ 734 1
= 6185 17
imp 6186 89
all 6187
imp 6188 89
= 6185 5
imp 6190 89
all 6191
imp 6192 89
imp 108 6193
imp 6189 6194
all 6195
s 168
spec 125 6197 1810
spec 6196 51 6198
spec 6184 168 6199
mp 452 6200 1810
spec 490 17 1810
mp 6173 6201 6202
mp 6168 6169 6203
intro 6204
dne 6205
intro 6206
intro 6207
intro 6208
gen 6209
gen 6210
gen 6211
mp 5894 1810 6212
mp 5843 6213 6163
intro 6214
mp 5897 6164 6215
intro 6216
mp 5900 6092 6217
intro 6218
mp 5903 5904 6219
intro 6220
mp 5812 5813 6221
intro 6222
mp 1338 5757 6223
intro 6224
imp 379 5796
all 6226
all 6227
all 6228
imp 5766 89
imp 6229 6230
imp 6231 89
imp 6232 89
imp 5773 6233
imp 6234 89
imp 6235 89
imp 5766 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
spec 1321 5759 1810
imp 379 5890
all 6243
all 6244
all 6245
imp 5828 89
imp 6246 6247
imp 6248 89
imp 6249 89
imp 5843 6250
imp 6251 89
imp 6252 89
imp 5828 6253
imp 6254 89
spec 6239 51 1810
= 2 246
imp 6257 89
all 6258
imp 6259 89
= 6174 0
imp 6261 89
all 6262
imp 6263 89
imp 97 6182
imp 6264 6265
spec 6196 0 6198
spec 6266 168 6267
mp 379 6268 1810
spec 97 168 1810
mp 6260 6269 6270
mp 6168 6169 6271
intro 6272
dne 6273
intro 6274
intro 6275
intro 6276
gen 6277
gen 6278
gen 6279
mp 6246 1810 6280
mp 5828 6281 6091
intro 6282
mp 6249 6164 6283
intro 6284
mp 6252 6092 6285
intro 6286
mp 6255 6256 6287
intro 6288
mp 6241 6242 6289
intro 6290
mp 1323 6225 6291
intro 6292
= 419 3577
imp 6294 89
all 6295
imp 6296 89
+ 3582 112
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 3575 6306
imp 6307 89
imp 6308 89
imp 373 6309
imp 6310 89
imp 6311 89
imp 356 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
= 1233 4154
imp 6321 89
all 6322
imp 6323 89
+ 4159 1231
= 17 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
imp 6332 89
imp 4151 6333
imp 6334 89
imp 6335 89
imp 373 6336
imp 6337 89
imp 6338 89
imp 356 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6320 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 638 6353
spec 1272 17 1810
spec 6354 1 6355
mp 791 6356 1810
s 3942
+ 6358 1
= 6359 4154
imp 6360 89
all 6361
imp 6362 89
+ 4159 3942
= 17 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 89
imp 4151 6372
imp 6373 89
imp 6374 89
imp 373 6375
imp 6376 89
imp 6377 89
imp 356 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6320 104
imp 4116 6387
= 419 2033
imp 6389 89
all 6390
imp 6391 89
+ 2038 112
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
imp 6400 89
imp 2031 6401
imp 6402 89
imp 6403 89
imp 373 6404
imp 6405 89
imp 6406 89
imp 356 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 104
imp 5400 6416
all 6417
spec 724 112 1810
spec 6418 1 6419
spec 6388 17 6420
mp 3787 1810 1810
intro 6422
intro 6423
mp 5720 1810 6424
intro 6425
dne 6426
mp 3787 6421 6427
mp 1397 6428 1810
mp 5718 1810 1810
intro 6430
intro 6431
mp 5720 1810 6432
intro 6433
dne 6434
subst 6386 1 17 6429 6435
mp 5521 1810 6436
intro 6437
gen 6438
mp 5723 6357 6439
intro 6440
dne 6441
intro 6442
intro 6443
gen 6444
gen 6445
gen 6446
mp 1308 6293 6447
intro 6448
= 6359 1436
imp 6450 89
all 6451
imp 6452 89
+ 1441 3942
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
imp 6461 89
imp 1433 6462
imp 6463 89
imp 6464 89
imp 373 6465
imp 6466 89
imp 6467 89
imp 356 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 3787 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
+ 4490 1
= 6483 4154
imp 6484 89
all 6485
imp 6486 89
+ 4159 4359
= 17 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
imp 6495 89
imp 4151 6496
imp 6497 89
imp 6498 89
imp 373 6499
imp 6500 89
imp 6501 89
imp 356 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6320 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
* 226 17
s 6517
= 7 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 5
= 112 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
imp 6531 89
all 6532
= 225 285
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 283 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
all 6543
spec 513 5 1810
spec 6544 1 6545
spec 511 112 6546
+ 112 515
s 6548
+ 6549 1
= 6550 3646
imp 6551 89
all 6552
imp 6553 89
+ 3651 6548
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
imp 3640 6563
imp 6564 89
imp 6565 89
imp 373 6566
imp 6567 89
imp 6568 89
imp 356 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6415 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
spec 6581 1 1810
= 127 349
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 347 6589
imp 6590 89
= 127 366
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 364 6596
imp 6597 89
= 515 314
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 312 6603
imp 6604 89
= 515 387
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 385 6610
imp 6611 89
= 515 405
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 403 6617
imp 6618 89
imp 6612 6619
imp 6605 6620
imp 562 6621
all 6622
all 6623
all 6624
= 169 570
imp 6626 89
all 6627
imp 6628 89
+ 575 17
= 127 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 6625 6638
imp 6639 89
imp 6640 89
imp 6598 6641
imp 6642 89
imp 6643 89
imp 6591 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
spec 6318 17 1810
* 51 17
s 6651
= 341 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 0
= 112 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
* 357 17
s 6666
= 358 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 51
= 112 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
= 169 904
imp 6681 89
all 6682
imp 6683 89
* 1 904
+ 6685 17
= 567 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6684 6691
imp 6692 89
* 374 225
s 6694
= 7 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 5
= 567 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
* 397 225
s 6709
= 396 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 18
= 567 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
imp 6708 6723
imp 6693 6724
imp 659 6725
all 6726
all 6727
all 6728
imp 6729 6532
imp 6730 89
imp 6731 89
imp 6680 6732
imp 6733 89
imp 6734 89
imp 6665 6735
imp 6736 89
spec 6647 5 1810
mp 6665 1810 1810
mp 6680 1810 1810
= 6174 599
imp 6741 89
all 6742
imp 6743 89
* 223 567
s 6745
= 419 6746
imp 6747 89
all 6748
imp 6749 89
* 1 6746
+ 6751 112
= 515 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6750 6757
imp 6758 89
* 526 567
s 6760
= 7 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 5
= 515 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
s 135
+ 6775 1
* 527 567
s 6777
= 6776 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 135
= 515 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6774 6791
imp 6759 6792
imp 6744 6793
= 6185 2230
imp 6795 89
all 6796
imp 6797 89
* 226 515
s 6799
= 169 6800
imp 6801 89
all 6802
imp 6803 89
* 1 6800
+ 6805 17
= 655 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6804 6811
imp 6812 89
* 734 515
s 6814
= 7 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 5
= 655 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
* 1234 515
s 6829
= 396 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 18
= 655 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
imp 6828 6843
imp 6813 6844
imp 6798 6845
all 6846
* 246 655
s 6848
= 169 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 17
= 558 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
* 374 655
s 6863
= 7 6864
imp 6865 89
all 6866
imp 6867 89
* 1 6864
+ 6869 5
= 558 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6868 6875
imp 6876 89
* 397 655
s 6878
= 396 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 18
= 558 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
imp 6877 6892
imp 6862 6893
imp 1989 6894
all 6895
all 6896
spec 6897 17 1810
spec 6847 5 6898
spec 6794 1 6899
= 4449 725
imp 6901 89
all 6902
imp 6903 89
= 6174 558
imp 6905 89
all 6906
imp 6907 89
+ 558 1
= 6909 5
imp 6910 89
all 6911
imp 6912 89
imp 6913 6182
imp 6908 6914
spec 6196 515 6198
spec 6915 516 6916
mp 659 6917 1810
spec 102 515 1810
mp 6904 6918 6919
mp 729 6900 6920
mp 6693 6921 1810
mp 6708 6922 1810
intro 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 6729 1810 6929
mp 6531 6930 1810
intro 6931
mp 6731 6740 6932
intro 6933
mp 6734 6739 6934
intro 6935
mp 6737 6738 6936
intro 6937
mp 6649 6650 6938
intro 6939
mp 6320 1810 6940
= 169 1425
imp 6942 89
all 6943
imp 6944 89
imp 1031 292
imp 6945 6946
all 6947
all 6948
imp 6949 89
imp 6495 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
= 169 2270
imp 6958 89
all 6959
imp 6960 89
imp 6961 1127
all 6962
all 6963
imp 6964 89
imp 4225 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
+ 1 112
imp 1158 292
imp 1111 6975
all 6976
all 6977
imp 6978 89
imp 1107 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
all 6987
= 1669 1119
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 1117 6993
imp 6994 89
imp 6995 292
imp 1111 6996
all 6997
all 6998
imp 6999 89
imp 1107 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
all 7008
all 7009
spec 1142 17 1810
spec 7010 5 7011
spec 6988 526 7012
spec 6973 6974 7013
s 4367
+ 7015 1
= 7016 3646
imp 7017 89
all 7018
imp 7019 89
+ 3651 4367
= 17 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7020 7026
imp 7027 89
imp 7028 89
imp 3640 7029
imp 7030 89
imp 7031 89
imp 373 7032
imp 7033 89
imp 7034 89
imp 356 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
+ 225 655
s 7044
+ 7045 1
= 7046 3715
imp 7047 89
all 7048
imp 7049 89
+ 3720 7044
= 17 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7050 7056
imp 7057 89
imp 7058 89
imp 3712 7059
imp 7060 89
imp 7061 89
imp 373 7062
imp 7063 89
imp 7064 89
imp 356 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 112 349
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 347 7078
imp 7079 89
= 112 366
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 364 7085
imp 7086 89
= 567 314
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 312 7092
imp 7093 89
= 567 387
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 385 7099
imp 7100 89
= 567 405
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 403 7106
imp 7107 89
imp 7101 7108
imp 7094 7109
imp 3636 7110
all 7111
all 7112
all 7113
= 112 7021
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7020 7119
imp 7120 89
imp 7121 89
imp 7114 7122
imp 7123 89
imp 7124 89
imp 7087 7125
imp 7126 89
imp 7127 89
imp 7080 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
spec 7071 5 1810
spec 7131 1 1810
* 51 127
s 7136
= 341 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 0
= 225 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
= 341 517
imp 7151 89
all 7152
imp 7153 89
= 341 1222
imp 7155 89
all 7156
imp 7157 89
* 51 225
s 7159
= 7 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 5
= 567 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
= 7 6652
imp 7174 89
all 7175
imp 7176 89
+ 6657 5
= 112 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7173 7185
imp 7158 7186
spec 6948 0 1810
spec 7187 0 7188
spec 490 568 1810
mp 7154 7189 7190
mp 7150 7191 1810
mp 356 1810 7192
* 357 127
s 7194
= 358 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 51
= 225 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
= 358 517
imp 7209 89
all 7210
imp 7211 89
= 358 1222
imp 7213 89
all 7214
imp 7215 89
* 357 225
s 7217
= 7 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 5
= 567 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
= 7 6667
imp 7232 89
all 7233
imp 7234 89
+ 6672 5
= 112 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7231 7243
imp 7216 7244
spec 6948 51 1810
spec 7245 51 7246
= 341 516
imp 7248 89
all 7249
imp 7250 89
= 358 6
imp 7252 89
all 7253
imp 7254 89
imp 808 7255
spec 175 51 1810
spec 7256 568 7257
spec 490 567 1810
mp 7251 7258 7259
mp 7212 7247 7260
mp 7208 7261 1810
mp 373 1810 7262
= 17 558
imp 7264 89
* 397 515
s 7266
= 396 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 18
= 655 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
+ 397 1
= 7281 2270
imp 7282 89
all 7283
imp 7284 89
+ 527 1
= 7286 2685
imp 7287 89
all 7288
imp 7289 89
* 527 655
s 7291
= 7 7292
imp 7293 89
all 7294
imp 7295 89
* 1 7292
+ 7297 5
= 558 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
* 527 225
s 7306
= 7 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 5
= 567 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
imp 7305 7320
imp 7290 7321
= 169 3704
imp 7323 89
all 7324
imp 7325 89
* 168 558
s 7327
= 7 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 5
= 1669 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
imp 7341 1031
imp 7326 7342
all 7343
spec 7344 6197 1810
spec 7322 8 7345
= 7286 6
imp 7347 89
all 7348
imp 7349 89
imp 6182 7350
spec 175 6197 1810
spec 7351 599 7352
mp 3533 7353 1810
mp 7285 7346 7354
* 374 515
s 7356
= 7 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 5
= 655 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
* 246 515
s 7371
= 169 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 17
= 655 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
= 6174 1985
imp 7386 89
all 7387
imp 7388 89
* 223 655
s 7390
= 419 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 112
= 558 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
* 526 655
s 7405
= 7 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 5
= 558 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
= 6776 7292
imp 7420 89
all 7421
imp 7422 89
+ 7297 135
= 558 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7419 7431
imp 7404 7432
imp 7389 7433
= 6185 2101
imp 7435 89
all 7436
imp 7437 89
* 226 558
s 7439
= 169 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 17
= 1669 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
* 734 558
s 7454
= 7 7455
imp 7456 89
all 7457
imp 7458 89
* 1 7455
+ 7460 5
= 1669 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7459 7466
imp 7467 89
* 1234 558
s 7469
= 396 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 18
= 1669 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
imp 7468 7483
imp 7453 7484
imp 7438 7485
all 7486
* 246 1669
s 7488
= 169 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 17
= 1473 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
* 374 1669
s 7503
= 7 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 5
= 1473 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
* 397 1669
s 7518
= 396 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 18
= 1473 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
imp 7517 7532
imp 7502 7533
imp 2265 7534
all 7535
all 7536
spec 7537 17 1810
spec 7487 5 7538
spec 7434 1 7539
mp 3533 7540 1810
= 419 2270
imp 7542 89
all 7543
imp 7544 89
all 7344
s 2261
= 169 7547
imp 7548 89
all 7549
imp 7550 89
* 168 1669
s 7552
= 7 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 5
= 1473 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
imp 7566 1126
imp 7551 7567
all 7568
all 7569
= 224 2685
imp 7571 89
all 7572
imp 7573 89
* 223 225
s 7575
= 7 7576
imp 7577 89
all 7578
imp 7579 89
* 1 7576
+ 7581 5
= 567 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7580 7587
imp 7588 89
= 7 7391
imp 7590 89
all 7591
imp 7592 89
+ 7396 5
= 558 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7589 7601
imp 7574 7602
imp 7570 7603
s 2676
= 169 7605
imp 7606 89
all 7607
imp 7608 89
* 168 1473
s 7610
= 7 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 5
= 1580 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
imp 7624 1158
imp 7609 7625
all 7626
all 7627
imp 1031 7341
imp 7326 7629
imp 7628 7630
all 7631
* 168 1580
s 7633
= 7 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 5
= 1657 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 7341
imp 1016 7648
all 7649
all 7650
imp 1126 7566
imp 1166 7652
imp 7651 7653
all 7654
all 7655
* 168 1657
s 7657
= 7 7658
imp 7659 89
all 7660
imp 7661 89
* 1 7658
+ 7663 5
= 1734 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7662 7669
imp 7670 89
= 1473 1024
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 1022 7676
imp 7677 89
imp 7671 7678
imp 1016 7679
all 7680
all 7681
= 558 1072
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 1070 7687
imp 7688 89
imp 7689 7624
imp 1166 7690
imp 7682 7691
all 7692
all 7693
all 7694
* 168 1734
s 7696
= 7 7697
imp 7698 89
all 7699
imp 7700 89
* 1 7697
+ 7702 5
= 2382 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
imp 7710 1031
imp 1016 7711
all 7712
all 7713
imp 1173 7647
imp 1166 7715
imp 7714 7716
all 7717
all 7718
all 7719
all 7720
= 2536 1151
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 1149 7726
imp 7727 89
imp 7728 1031
imp 1016 7729
all 7730
all 7731
= 1734 1024
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 1022 7737
imp 7738 89
imp 1173 7739
imp 1166 7740
imp 7732 7741
all 7742
all 7743
all 7744
all 7745
all 7746
spec 1182 515 1810
spec 7747 567 7748
spec 7721 127 7749
spec 7695 112 7750
spec 7656 1425 7751
spec 7632 17 7752
spec 7604 5 7753
mp 7546 7754 1810
= 419 374
imp 7756 89
all 7757
imp 7758 89
= 224 526
imp 7760 89
all 7761
imp 7762 89
= 224 5
imp 7764 89
all 7765
imp 7766 89
imp 6182 7767
imp 7763 7768
= 1370 17
imp 7770 89
all 7771
imp 7772 89
= 1370 5
imp 7774 89
all 7775
imp 7776 89
imp 108 7777
imp 7773 7778
all 7779
spec 125 168 1810
spec 7780 6197 7781
spec 7769 1425 7782
spec 102 168 1810
mp 7759 7783 7784
mp 4147 7785 1810
mp 7545 7755 7786
mp 321 7787 1810
mp 7385 7541 7788
= 6174 2685
imp 7790 89
all 7791
imp 7792 89
* 526 225
s 7794
= 7 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 5
= 567 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
imp 7808 7419
imp 7793 7809
imp 7570 7810
spec 7632 168 7752
spec 7811 1 7812
mp 7546 7813 1810
mp 4147 7814 1810
mp 394 7815 1810
mp 7370 7789 7816
mp 7280 7355 7817
intro 7818
= 419 1669
imp 7820 89
all 7821
imp 7822 89
= 6174 6
imp 7824 89
all 7825
imp 7826 89
imp 7767 7827
spec 175 168 1810
spec 7828 558 7829
= 113 1669
imp 7831 89
all 7832
imp 7833 89
= 112 1
imp 7835 89
imp 7836 7767
imp 1064 7837
spec 210 17 1810
spec 7838 558 7839
= 419 2230
imp 7841 89
all 7842
imp 7843 89
= 224 6
imp 7845 89
all 7846
imp 7847 89
imp 7848 1064
spec 831 17 1810
spec 7849 558 7850
imp 7827 7767
spec 831 168 1810
spec 7852 599 7853
mp 4147 7854 1810
mp 7844 7851 7855
mp 7834 7840 7856
mp 7265 7857 1810
mp 7823 7830 7858
mp 3533 7819 7859
mp 412 1810 7860
intro 7861
s 3388
+ 7863 1
s 6
s 7865
* 7866 225
s 7867
= 7864 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 3388
= 567 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
= 1 112
refl 17
law 7883
subst 7882 17 558 1810 7884
+ 5 17
s 7886
+ 7887 1
s 2685
* 7889 225
s 7890
= 7888 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 7886
= 567 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
* 2230 127
s 7905
= 169 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 17
= 225 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
= 2070 7906
imp 7920 89
all 7921
imp 7922 89
+ 7911 567
= 225 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
* 1985 225
s 7932
= 1629 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 515
= 567 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
= 7 7933
imp 7947 89
all 7948
imp 7949 89
+ 7938 5
= 567 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
= 567 1
imp 7958 7959
imp 7946 7960
* 2101 567
s 7962
= 169 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 17
= 515 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
= 7 7963
imp 7977 89
all 7978
imp 7979 89
+ 7968 5
= 515 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 104
imp 7976 7989
all 7990
= 7 7372
imp 7992 89
all 7993
imp 7994 89
+ 7377 5
= 655 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 104
imp 7385 8004
all 8005
all 8006
= 558 314
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 312 8012
imp 8013 89
= 558 326
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 325 8019
imp 8020 89
imp 8021 104
imp 8014 8022
all 8023
all 8024
all 8025
spec 339 127 1810
spec 8026 112 8027
spec 8007 558 8028
spec 7991 225 8029
spec 7961 5 8030
* 2230 515
s 8032
= 2070 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 567
= 655 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
+ 2230 1
= 8047 2270
imp 8048 89
all 8049
imp 8050 89
+ 1985 1
= 8052 2685
imp 8053 89
all 8054
imp 8055 89
* 1985 655
s 8057
= 7 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 5
= 558 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
imp 8071 7958
imp 8056 8072
spec 7344 558 1810
spec 8073 225 8074
= 8047 2230
imp 8076 89
all 8077
imp 8078 89
= 8052 1985
imp 8080 89
all 8081
imp 8082 89
= 8052 5
imp 8084 89
all 8085
imp 8086 89
imp 8087 8087
imp 8083 8088
+ 2101 1
= 8090 17
imp 8091 89
all 8092
imp 8093 89
= 8090 5
imp 8095 89
all 8096
imp 8097 89
imp 108 8098
imp 8094 8099
all 8100
spec 125 599 1810
spec 8101 599 8102
spec 8089 1425 8103
spec 92 599 1810
mp 8079 8104 8105
spec 102 599 1810
mp 8051 8106 8107
mp 8051 8075 8108
mp 8046 8109 1810
mp 7931 8031 8110
* 6 225
s 8112
= 419 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 112
= 567 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
subst 8126 17 558 1810 1810
mp 7919 8111 8127
s 1894
+ 8129 1
= 8130 7891
imp 8131 89
all 8132
imp 8133 89
+ 7896 1894
= 567 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
* 2270 127
s 8143
= 7 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 5
= 225 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
+ 599 1
= 8158 8144
imp 8159 89
all 8160
imp 8161 89
+ 8149 558
= 225 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8162 8168
imp 8169 89
* 2685 225
s 8171
= 8047 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 1669
= 567 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
= 7 8172
imp 8186 89
all 8187
imp 8188 89
+ 8177 5
= 567 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
= 558 1
imp 8197 8198
imp 8185 8199
* 3704 567
s 8201
= 169 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 17
= 515 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
= 7 8202
imp 8216 89
all 8217
imp 8218 89
+ 8207 5
= 515 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8219 8225
imp 8226 89
imp 8227 104
imp 8215 8228
all 8229
spec 8007 599 8028
spec 8230 655 8231
spec 8200 1 8232
* 2270 515
s 8234
= 8158 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 558
= 655 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
+ 2270 1
= 8249 2270
imp 8250 89
all 8251
imp 8252 89
+ 2685 1
= 8254 2685
imp 8255 89
all 8256
imp 8257 89
* 2685 655
s 8259
= 7 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 5
= 558 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
imp 8273 8197
imp 8258 8274
spec 7344 599 1810
spec 8275 655 8276
spec 92 1425 1810
mp 8253 8277 8278
mp 8248 8279 1810
mp 8170 8233 8280
* 7865 225
s 8282
= 169 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 17
= 567 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
subst 8296 17 558 1810 1810
mp 8157 8281 8297
subst 8142 655 1 8298 1810
subst 7904 225 5 8128 8299
subst 7881 558 17 7885 8300
mp 412 1810 8301
intro 8302
mp 7265 7862 8303
intro 8304
dne 8305
intro 8306
intro 8307
intro 8308
gen 8309
gen 8310
gen 8311
mp 4151 1810 8312
mp 6495 8313 1810
intro 8314
mp 6498 7263 8315
intro 8316
mp 6501 7193 8317
intro 8318
mp 6504 7135 8319
intro 8320
mp 7133 7134 8321
intro 8322
intro 8323
mp 6949 1810 1810
intro 8325
intro 8326
mp 6951 1810 8327
intro 8328
dne 8329
mp 6949 8324 8330
intro 8331
mp 6495 1810 1810
intro 8333
intro 8334
mp 6951 1810 8335
intro 8336
dne 8337
mp 6495 8332 8338
intro 8339
mp 6952 8340 1810
mp 7073 1810 8341
intro 8342
gen 8343
mp 6954 1810 8344
intro 8345
dne 8346
mp 7043 1810 8347
intro 8348
gen 8349
mp 6957 7014 8350
intro 8351
dne 8352
mp 6510 6941 8353
intro 8354
mp 6513 6584 8355
intro 8356
mp 6583 1810 8357
intro 8358
gen 8359
mp 6533 6547 8360
intro 8361
dne 8362
intro 8363
mp 1206 1810 1810
intro 8365
intro 8366
mp 1208 1810 8367
intro 8368
dne 8369
mp 1206 8364 8370
intro 8371
mp 1191 1810 1810
intro 8373
intro 8374
mp 1208 1810 8375
intro 8376
dne 8377
mp 1191 8372 8378
intro 8379
mp 1209 1810 1810
intro 8381
intro 8382
mp 1211 1810 8383
intro 8384
dne 8385
mp 1209 8380 8386
intro 8387
mp 373 1810 1810
intro 8389
intro 8390
mp 1211 1810 8391
intro 8392
dne 8393
mp 373 8388 8394
intro 8395
mp 1212 1810 1810
intro 8397
intro 8398
mp 1214 1810 8399
intro 8400
dne 8401
mp 1212 8396 8402
intro 8403
mp 356 1810 1810
intro 8405
intro 8406
mp 1214 1810 8407
intro 8408
dne 8409
mp 356 8404 8410
intro 8411
mp 1215 8412 1810
mp 6516 1810 8413
intro 8414
gen 8415
mp 1217 1810 8416
intro 8417
dne 8418
mp 6482 1810 8419
intro 8420
gen 8421
mp 1220 1810 8422
intro 8423
dne 8424
intro 8425
gen 8426
gen 8427
mp 1273 6449 8428
intro 8429
imp 8003 89
all 8431
imp 1158 89
all 8433
imp 8434 89
= 1669 285
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 283 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
all 8445
spec 513 567 1810
spec 8446 225 8447
spec 8435 5 8448
= 7 904
imp 8450 89
all 8451
imp 8452 89
+ 6685 5
= 567 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8453 8459
imp 8460 89
= 169 6746
imp 8462 89
all 8463
imp 8464 89
+ 6751 17
= 515 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8465 8471
imp 8472 89
= 7 6746
imp 8474 89
all 8475
imp 8476 89
+ 6751 5
= 515 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8477 8483
imp 8484 89
imp 8485 104
imp 8473 8486
= 7 6800
imp 8488 89
all 8489
imp 8490 89
+ 6805 5
= 655 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8491 8497
imp 8498 89
imp 8499 104
imp 6813 8500
all 8501
= 7 6849
imp 8503 89
all 8504
imp 8505 89
+ 6854 5
= 558 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
imp 8514 104
imp 6862 8515
all 8516
all 8517
= 1669 314
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 312 8523
imp 8524 89
= 1669 326
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 325 8530
imp 8531 89
imp 8532 104
imp 8525 8533
all 8534
all 8535
all 8536
spec 339 225 1810
spec 8537 127 8538
spec 8518 17 8539
spec 8502 1 8540
spec 8487 5 8541
= 419 127
imp 8543 89
all 8544
imp 8545 89
= 224 225
imp 8547 89
all 8548
imp 8549 89
imp 7601 8485
imp 8550 8551
imp 7341 1126
imp 1111 8553
all 8554
spec 8555 17 1810
spec 8552 1 8556
mp 8546 8557 1810
mp 8003 8558 1810
mp 8461 8542 8559
mp 6693 8560 1810
subst 7601 1 5 8561 1810
mp 7385 1810 8562
intro 8563
gen 8564
mp 8432 8449 8565
intro 8566
dne 8567
intro 8568
intro 8569
intro 8570
gen 8571
gen 8572
gen 8573
gen 8574
gen 8575
gen 8576
gen 8577
mp 1183 8430 8578
intro 8579
imp 888 847
imp 808 8581
all 8582
+ 225 17
+ 8584 1
= 8585 5
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
imp 8592 89
imp 808 8593
imp 8594 89
imp 8595 89
all 8596
+ 2181 1
= 8598 5
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 850 8603
imp 8604 89
imp 8605 89
imp 808 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
spec 860 113 1810
spec 8611 5 8612
= 169 515
imp 8614 89
all 8615
imp 8616 89
imp 8617 6975
all 8618
all 8619
imp 8620 89
imp 678 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 1126 1079
imp 1111 8630
all 8631
all 8632
imp 8633 89
all 8634
= 3321 5
imp 8636 89
all 8637
imp 8638 89
= 8 225
imp 8640 89
all 8641
imp 8642 89
imp 8643 847
imp 808 8644
all 8645
= 1868 5
imp 8647 89
all 8648
imp 8649 89
imp 1158 1079
imp 8617 8651
all 8652
all 8653
imp 8654 89
all 8655
imp 8656 89
imp 8650 8657
imp 8646 8658
imp 808 8659
= 1872 5
imp 8661 89
all 8662
imp 8663 89
imp 7341 1079
imp 1016 8665
all 8666
all 8667
imp 8668 89
all 8669
imp 8670 89
imp 8664 8671
imp 850 8672
imp 808 8673
all 8674
= 4449 5
imp 8676 89
all 8677
imp 8678 89
imp 7678 1079
imp 1016 8680
all 8681
all 8682
imp 8683 89
all 8684
imp 8685 89
imp 8679 8686
imp 850 8687
imp 808 8688
all 8689
all 8690
spec 1092 127 1810
spec 8691 112 8692
spec 8675 17 8693
spec 8660 1 8694
mp 808 8695 1810
mp 8583 8696 1810
= 3321 8584
imp 8698 89
all 8699
imp 8700 89
= 1868 2181
imp 8702 89
all 8703
imp 8704 89
imp 8602 8650
imp 8705 8706
= 1872 17
imp 8708 89
all 8709
imp 8710 89
imp 108 8664
imp 8711 8712
all 8713
+ 127 5
spec 125 127 1810
spec 8714 8715 8716
spec 8707 1 8717
= 8715 8715
spec 8699 5 1810
refl 8715
law 8721
mp 8719 8720 8722
intro 8723
mp 8701 8718 8724
mp 8589 8725 1810
mp 8639 8697 8726
= 169 655
imp 8728 89
all 8729
imp 8730 89
imp 7341 292
imp 8731 8732
all 8733
all 8734
imp 8735 89
imp 1382 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
* 226 112
s 8745
= 224 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 127
= 5 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
= 7 901
imp 8760 89
all 8761
imp 8762 89
* 1 901
+ 8764 5
= 127 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
= 112 8765
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8763 8777
imp 8778 89
imp 8772 8779
imp 8617 8780
all 8781
all 8782
imp 8783 89
imp 8759 8784
imp 8785 89
imp 8786 89
all 8787
imp 8643 936
imp 808 8789
all 8790
= 8 567
imp 8792 89
all 8793
imp 8794 89
imp 8795 1002
imp 808 8796
all 8797
* 568 127
s 8799
= 169 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 17
= 5 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
= 225 1024
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 1022 8818
imp 8819 89
imp 8820 1038
imp 8731 8821
all 8822
all 8823
imp 8824 89
imp 8813 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 843 8830
imp 8798 8831
imp 998 8832
imp 843 892
imp 808 8834
all 8835
= 5 6686
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 6684 8841
imp 8842 89
= 567 1119
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 1117 8848
imp 8849 89
= 112 1119
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 1117 8855
imp 8856 89
imp 8850 8857
imp 1016 8858
all 8859
all 8860
imp 8861 89
imp 8843 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 888 8867
imp 8836 8868
imp 884 8869
all 8870
spec 1054 1 1810
spec 1053 5 8872
spec 8871 112 8873
spec 8833 17 8874
mp 804 8875 1810
mp 8791 8876 1810
= 8598 17
imp 8878 89
all 8879
imp 8880 89
= 113 2181
imp 8882 89
all 8883
imp 8884 89
= 128 4355
imp 8886 89
all 8887
imp 8888 89
+ 4355 1
= 8890 5
imp 8891 89
all 8892
imp 8893 89
imp 8894 1064
imp 8889 8895
= 3321 17
imp 8897 89
all 8898
imp 8899 89
imp 108 8639
imp 8900 8901
all 8902
spec 125 17 1810
spec 8903 8584 8904
spec 8896 5 8905
+ 17 225
= 8907 8584
spec 8883 225 1810
= 113 6974
spec 15 17 1810
spec 8910 225 8911
mp 8908 8909 8912
intro 8913
mp 8885 8906 8914
mp 8881 8915 1810
mp 117 8877 8916
= 169 558
imp 8918 89
all 8919
imp 8920 89
imp 7566 292
imp 8921 8922
all 8923
all 8924
imp 8925 89
imp 3590 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
spec 8932 1 1810
imp 1158 8779
imp 8617 8936
all 8937
all 8938
imp 8939 89
imp 8759 8940
imp 8941 89
spec 8739 17 1810
mp 8759 1810 1810
= 419 655
imp 8945 89
all 8946
imp 8947 89
* 246 567
s 8949
= 7 8950
imp 8951 89
all 8952
imp 8953 89
* 1 8950
+ 8955 5
= 225 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8954 8961
imp 8962 89
= 127 8956
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8954 8968
imp 8969 89
imp 8963 8970
imp 8948 8971
= 225 1119
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 1117 8977
imp 8978 89
imp 8850 8979
imp 8921 8980
all 8981
spec 8982 5 1810
spec 8972 1 8983
mp 8617 8984 1810
* 246 558
s 8986
= 7 8987
imp 8988 89
all 8989
imp 8990 89
* 1 8987
+ 8992 5
= 1669 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 8991 8998
imp 8999 89
imp 9000 8963
imp 8948 9001
imp 7566 8850
imp 8921 9003
all 9004
spec 9005 5 1810
spec 9002 1 9006
mp 8617 9007 1810
mp 1158 9008 1810
mp 8772 8985 9009
intro 9010
intro 9011
gen 9012
gen 9013
mp 8939 8944 9014
intro 9015
mp 8942 8943 9016
intro 9017
mp 8741 8935 9018
intro 9019
intro 9020
mp 8783 1810 1810
intro 9022
intro 9023
mp 8785 1810 9024
intro 9025
dne 9026
mp 8783 9021 9027
intro 9028
intro 8944
intro 9030
mp 8785 1810 9031
intro 9032
dne 9033
mp 8759 9029 9034
intro 9035
mp 8786 9036 1810
mp 8934 1810 9037
intro 9038
gen 9039
mp 8788 8917 9040
intro 9041
dne 9042
mp 8744 1810 9043
intro 9044
gen 9045
mp 8635 8727 9046
intro 9047
dne 9048
intro 9049
mp 8589 1810 1810
intro 9051
intro 9052
mp 8591 1810 9053
intro 9054
dne 9055
mp 8589 9050 9056
intro 9057
mp 8583 1810 1810
intro 9059
intro 9060
mp 8591 1810 9061
intro 9062
dne 9063
mp 8583 9058 9064
intro 9065
mp 8592 1810 1810
intro 9067
intro 9068
mp 8594 1810 9069
intro 9070
dne 9071
mp 8592 9066 9072
intro 9073
mp 808 1810 1810
intro 9075
intro 9076
mp 8594 1810 9077
intro 9078
dne 9079
mp 808 9074 9080
intro 9081
mp 8595 9082 1810
mp 8629 1810 9083
intro 9084
gen 9085
mp 8597 8613 9086
intro 9087
dne 9088
gen 9089
gen 9090
gen 9091
gen 9092
mp 1143 8580 9093
intro 9094
= 169 127
imp 9096 89
all 9097
imp 9098 89
imp 1126 8779
imp 9099 9100
all 9101
all 9102
imp 9103 89
all 9104
imp 9105 89
imp 843 9106
all 9107
= 25 17
imp 9109 89
all 9110
imp 9111 89
spec 9107 5 1810
spec 92 5 1810
mp 9112 9113 9114
intro 9115
= 169 223
imp 9117 89
all 9118
imp 9119 89
imp 9120 9100
all 9121
all 9122
imp 9123 89
all 9124
imp 9125 89
imp 943 9126
imp 9107 9127
all 9128
= 2 17
imp 9130 89
all 9131
imp 9132 89
= 169 0
imp 9134 89
all 9135
imp 9136 89
imp 9137 1080
all 9138
all 9139
imp 9140 89
all 9141
imp 9142 89
imp 9133 9143
ind 9107
= 567 8765
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 8763 9150
imp 9151 89
= 0 285
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
imp 283 9157
imp 9158 89
imp 9152 9159
imp 9137 9160
all 9161
all 9162
spec 9141 0 1810
= 169 17
imp 9165 89
all 9166
imp 9167 89
spec 181 5 1810
= 419 0
imp 9170 89
all 9171
imp 9172 89
= 419 5
imp 9174 89
all 9175
imp 9176 89
imp 97 9177
imp 9173 9178
= 224 17
imp 9180 89
all 9181
imp 9182 89
imp 108 7767
imp 9183 9184
all 9185
spec 125 6 1810
spec 9186 0 9187
spec 9179 5 9188
mp 9137 9189 1810
spec 97 5 1810
mp 9133 9190 9191
mp 9168 9169 9192
intro 9193
dne 9194
intro 9195
intro 9196
gen 9197
gen 9198
mp 9163 9164 9199
intro 9200
intro 9201
mp 9144 9145 9202
mp 843 1810 1810
= 169 226
imp 9205 89
all 9206
imp 9207 89
imp 1158 1038
imp 9208 9209
all 9210
all 9211
imp 9212 89
all 9213
imp 9214 89
= 515 8956
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 8954 9220
imp 9221 89
imp 9222 89
all 9223
imp 1126 89
all 9225
imp 9226 89
= 558 285
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 283 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
all 9237
spec 513 225 1810
spec 9238 127 9239
spec 9227 5 9240
= 169 568
imp 9242 89
all 9243
imp 9244 89
imp 7341 8857
imp 9245 9246
all 9247
all 9248
imp 9249 89
all 9250
imp 9251 89
= 169 7576
imp 9253 89
all 9254
imp 9255 89
+ 7581 17
= 5 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9256 9262
imp 9263 89
imp 8979 8857
imp 1111 9265
all 9266
all 9267
imp 9268 89
imp 9264 9269
imp 9270 89
imp 9271 89
all 9272
= 341 225
imp 9274 89
all 9275
imp 9276 89
= 59 567
imp 9278 89
all 9279
imp 9280 89
imp 8643 9281
imp 808 9282
all 9283
* 226 567
s 9285
= 169 9286
imp 9287 89
all 9288
imp 9289 89
* 1 9286
+ 9291 17
= 5 9292
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 9290 9297
imp 9298 89
= 567 1151
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 1149 9304
imp 9305 89
= 112 1151
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 1149 9311
imp 9312 89
imp 9306 9313
imp 8617 9314
all 9315
all 9316
imp 9317 89
imp 9299 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 8643 9323
imp 9284 9324
imp 9277 9325
= 341 567
imp 9327 89
all 9328
imp 9329 89
= 59 515
imp 9331 89
all 9332
imp 9333 89
imp 843 9334
imp 808 9335
all 9336
= 5 7378
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 7376 9342
imp 9343 89
= 515 7334
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 7332 9349
imp 9350 89
= 112 7334
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 7332 9356
imp 9357 89
imp 9351 9358
imp 1016 9359
all 9360
all 9361
imp 9362 89
imp 9344 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 8795 9368
imp 9337 9369
imp 9330 9370
all 9371
= 655 1024
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 1022 9377
imp 9378 89
imp 9379 1038
imp 1016 9380
all 9381
all 9382
imp 9383 89
imp 1012 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 843 9389
imp 1005 9390
imp 998 9391
all 9392
all 9393
spec 1054 5 1810
spec 9394 112 9395
spec 9372 17 9396
spec 9326 1 9397
mp 884 9398 1810
= 8 515
imp 9400 89
all 9401
imp 9402 89
imp 9403 9281
imp 808 9404
spec 9405 1 1810
mp 808 9406 1810
= 128 567
imp 9408 89
all 9409
imp 9410 89
= 25 225
imp 9412 89
all 9413
imp 9414 89
imp 8639 108
imp 9415 9416
spec 125 1 1810
spec 124 112 9418
spec 9417 225 9419
mp 888 9420 1810
mp 9411 9421 1810
mp 8795 9407 9422
intro 9423
intro 9424
gen 9425
mp 895 9399 9426
= 1872 127
imp 9428 89
all 9429
imp 9430 89
= 25 655
imp 9432 89
all 9433
imp 9434 89
imp 8679 108
imp 9435 9436
spec 124 567 9418
spec 9437 112 9438
* 223 515
s 9440
= 7 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 5
= 655 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
= 8 655
imp 9455 89
all 9456
imp 9457 89
imp 9454 9458
= 8 558
imp 9460 89
all 9461
imp 9462 89
imp 1158 9463
all 9464
= 8 1669
imp 9466 89
all 9467
imp 9468 89
imp 8442 9469
all 9470
all 9471
spec 1059 567 1810
spec 9472 225 9473
spec 9465 17 9474
spec 9459 1 9475
mp 9222 9476 1810
mp 9403 9439 9477
mp 9431 9478 1810
mp 888 9427 9479
= 169 516
imp 9481 89
all 9482
imp 9483 89
imp 7566 9313
imp 9484 9485
all 9486
all 9487
imp 9488 89
all 9489
imp 9490 89
spec 9489 1 1810
= 5 225
imp 9493 89
= 419 515
imp 9495 89
all 9496
imp 9497 89
= 567 8507
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 8506 9503
imp 9504 89
= 127 8507
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 8506 9510
imp 9511 89
imp 9505 9512
imp 9498 9513
= 225 7334
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 7332 9519
imp 9520 89
imp 9351 9521
imp 8731 9522
all 9523
spec 9524 5 1810
spec 9514 1 9525
mp 1111 9526 1810
= 7 7489
imp 9528 89
all 9529
imp 9530 89
+ 7494 5
= 1473 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9539 9505
imp 9498 9540
imp 7624 9351
imp 8731 9542
all 9543
spec 9544 5 1810
spec 9541 1 9545
mp 1111 9546 1810
mp 7341 9547 1810
mp 8979 9527 9548
intro 9549
= 25 567
imp 9551 89
all 9552
imp 9553 89
= 17 1
imp 9555 89
imp 9556 9177
imp 121 9557
spec 210 5 1810
spec 9558 225 9559
= 419 6
imp 9561 89
all 9562
imp 9563 89
imp 9564 121
spec 831 5 1810
spec 9565 225 9566
mp 9245 9567 1810
mp 9554 9560 9568
mp 9494 9569 1810
mp 1111 9550 9570
mp 8857 1810 9571
intro 9572
* 6 655
s 9574
= 169 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 17
= 127 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
subst 3243 5 225 1810 3247
* 568 558
s 9590
= 7 9591
imp 9592 89
all 9593
imp 9594 89
* 1 9591
+ 9596 5
= 1669 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
* 516 655
s 9605
= 7 9606
imp 9607 89
all 9608
imp 9609 89
* 1 9606
+ 9611 5
= 127 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
= 224 9591
imp 9620 89
all 9621
imp 9622 89
+ 9596 127
= 1669 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9623 9629
imp 9630 89
* 516 1669
s 9632
= 1370 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 225
= 1473 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
= 7 9633
imp 9647 89
all 9648
imp 9649 89
+ 9638 5
= 1473 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9650 9656
imp 9657 89
= 127 1
imp 9658 9659
imp 9646 9660
* 725 1473
s 9662
= 169 9663
imp 9664 89
all 9665
imp 9666 89
* 1 9663
+ 9668 17
= 1580 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9667 9674
imp 9675 89
= 7 9663
imp 9677 89
all 9678
imp 9679 89
+ 9668 5
= 1580 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
imp 9688 104
imp 9676 9689
all 9690
* 246 1580
s 9692
= 169 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 17
= 1657 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
= 7 9693
imp 9707 89
all 9708
imp 9709 89
+ 9698 5
= 1657 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 104
imp 9706 9719
all 9720
all 9721
= 1734 314
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 312 9727
imp 9728 89
= 1734 326
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 325 9734
imp 9735 89
imp 9736 104
imp 9729 9737
all 9738
all 9739
all 9740
spec 339 558 1810
spec 9741 655 9742
spec 9722 225 9743
spec 9691 112 9744
spec 9661 1 9745
mp 9631 9746 1810
mp 9604 9747 1810
subst 9619 112 1 9748 1810
intro 9749
* 6 1669
s 9751
= 169 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 17
= 1473 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
= 1 567
refl 225
law 9767
subst 9766 225 5 9589 9768
subst 9765 5 225 9769 1810
mp 9604 9750 9770
subst 9588 225 5 9589 9771
mp 8857 1810 9772
intro 9773
mp 9494 9573 9774
intro 9775
dne 9776
intro 9777
intro 9778
gen 9779
gen 9780
mp 9249 9492 9781
intro 9782
intro 9783
mp 9268 1810 1810
intro 9785
intro 9786
mp 9270 1810 9787
intro 9788
dne 9789
mp 9268 9784 9790
intro 9791
mp 9264 1810 1810
intro 9793
intro 9794
mp 9270 1810 9795
intro 9796
dne 9797
mp 9264 9792 9798
intro 9799
mp 9271 9800 1810
mp 9491 1810 9801
intro 9802
gen 9803
mp 9273 9480 9804
intro 9805
dne 9806
mp 9252 1810 9807
intro 9808
gen 9809
mp 9224 9241 9810
intro 9811
dne 9812
mp 9215 1810 9813
intro 9814
gen 9815
mp 9105 9204 9816
intro 9817
dne 9818
intro 9819
= 25 168
imp 9821 89
all 9822
imp 9823 89
imp 186 108
imp 9824 9825
spec 124 193 9418
spec 9826 17 9827
spec 102 1 1810
mp 102 9828 9829
mp 943 9830 1810
mp 843 9820 9831
intro 9832
intro 9833
gen 9834
mp 9129 9203 9835
mp 9108 9116 9836
intro 9837
intro 9838
intro 9839
gen 9840
gen 9841
gen 9842
gen 9843
mp 1093 9095 9844
intro 9845
mp 289 1810 1810
intro 9847
intro 9848
mp 291 1810 9849
intro 9850
dne 9851
+ 5 284
= 9853 127
spec 9413 284 1810
* 5 308
+ 17 9856
= 9857 1
= 1 225
refl 127
law 9860
subst 9859 127 285 1810 9861
= 25 42
spec 15 5 1810
spec 9863 284 9864
subst 9858 285 127 9862 9865
mp 9854 9855 9866
intro 9867
mp 9415 1810 9868
intro 9869
gen 9870
mp 288 9852 9871
intro 9872
dne 9873
intro 9874
gen 9875
gen 9876
gen 9877
gen 9878
mp 1060 9846 9879
intro 9880
= 7 127
imp 9882 89
all 9883
imp 9884 89
* 8113 1
* 7576 17
s 9887
= 9886 9888
imp 9889 89
all 9890
imp 9891 89
imp 9885 9892
all 9893
imp 9894 89
all 9895
imp 204 892
imp 808 9897
all 9898
* 6 567
s 9900
* 9901 1
* 8950 17
s 9903
= 9902 9904
imp 9905 89
all 9906
imp 9907 89
imp 943 9908
all 9909
imp 9910 89
all 9911
imp 9912 89
imp 9899 9913
imp 884 9914
spec 960 17 1810
spec 9915 5 9916
mp 998 9917 1810
mp 1005 9918 1810
= 419 7576
imp 9920 89
all 9921
imp 9922 89
+ 7581 112
= 5 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9923 9929
imp 9930 89
imp 1126 8857
imp 1111 9932
all 9933
all 9934
imp 9935 89
imp 9931 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
* 308 5
s 9942
* 307 225
+ 9944 17
* 9943 9945
+ 225 9946
= 9947 314
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 312 9952
imp 9953 89
* 9286 112
s 9955
* 9285 515
+ 9957 127
* 9956 9958
+ 515 9959
= 9960 1024
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 1022 9965
imp 9966 89
imp 1031 9967
imp 1016 9968
all 9969
all 9970
imp 9971 89
imp 9954 9972
imp 9973 89
s 293
* 278 127
+ 9976 5
* 9975 9977
+ 127 9978
spec 9939 9979 1810
= 25 307
imp 9981 89
all 9982
imp 9983 89
imp 121 9564
spec 175 5 1810
spec 9985 278 9986
= 128 307
imp 9988 89
all 9989
imp 9990 89
= 25 127
imp 9992 89
all 9993
imp 9994 89
= 113 225
imp 9996 89
all 9997
imp 9998 89
imp 8639 121
imp 9999 10000
= 128 17
imp 10002 89
all 10003
imp 10004 89
imp 108 1064
imp 10005 10006
all 10007
spec 125 5 1810
spec 10008 112 10009
spec 10001 278 10010
mp 9995 10011 1810
+ 7136 1
= 10013 307
imp 10014 89
all 10015
imp 10016 89
= 128 7136
imp 10018 89
all 10019
imp 10020 89
= 3321 7159
imp 10022 89
all 10023
imp 10024 89
+ 7159 1
= 10026 5
imp 10027 89
all 10028
imp 10029 89
imp 10030 8639
imp 10025 10031
= 1868 17
imp 10033 89
all 10034
imp 10035 89
imp 108 8650
imp 10036 10037
all 10038
* 51 112
spec 125 112 1810
spec 10039 10040 10041
spec 10032 278 10042
= 112 10040
imp 9659 8639
spec 110 112 1810
spec 10045 10040 10046
= 1 7136
spec 56 112 1810
refl 10040
law 10050
subst 10048 10040 112 10049 10051
mp 10044 10047 10052
mp 10021 10043 10053
= 128 127
imp 10055 89
all 10056
imp 10057 89
= 341 223
imp 10059 89
all 10060
imp 10061 89
= 10026 231
imp 10063 89
all 10064
imp 10065 89
imp 8639 10066
imp 10062 10067
= 341 226
imp 10069 89
all 10070
imp 10071 89
+ 6651 1
= 10073 664
imp 10074 89
all 10075
imp 10076 89
imp 108 10077
imp 10072 10078
all 10079
= 10073 148
imp 10081 89
all 10082
imp 10083 89
imp 108 10084
imp 998 10085
all 10086
all 10087
spec 157 51 1810
spec 10088 168 10089
spec 10080 112 10090
spec 10068 112 10091
mp 6173 10092 6202
spec 92 112 1810
mp 10058 10093 10094
mp 10017 10054 10095
mp 9991 10012 10096
mp 9984 9987 10097
mp 312 1810 10098
* 1 9977
+ 10100 127
* 10101 279
+ 10102 5
= 9979 10103
spec 9949 10101 1810
s 975
* 10106 9945
+ 225 10107
* 1 9945
+ 10109 225
* 10110 308
+ 10111 17
= 10108 10112
* 7576 1
s 10114
* 7575 567
+ 10116 5
* 10115 10117
+ 567 10118
* 1 10117
+ 10120 567
* 10121 7576
+ 10122 5
= 10119 10123
all 10124
* 9286 1
s 10126
* 9285 17
+ 10128 5
* 10127 10129
+ 17 10130
* 1 10129
+ 10132 17
* 10133 9286
+ 10134 5
= 10131 10135
all 10136
all 10137
spec 973 278 1810
spec 10138 127 10139
spec 10125 5 10140
spec 10113 1 10141
mp 10104 10105 10142
intro 10143
mp 9951 10099 10144
intro 10145
mp 9954 1810 10146
* 1018 1
= 10148 9959
imp 10149 89
all 10150
imp 10151 89
* 7372 1
= 10153 5
imp 10154 89
all 10155
imp 10156 89
+ 655 5
= 10158 7378
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 7376 10163
imp 10164 89
imp 10157 10165
imp 7385 10166
+ 10116 112
* 9888 10168
= 169 7391
imp 10170 89
all 10171
imp 10172 89
+ 7396 17
= 558 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10173 10179
imp 10180 89
* 7391 1
= 10182 5
imp 10183 89
all 10184
imp 10185 89
+ 558 5
= 10187 10174
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10173 10192
imp 10193 89
imp 10186 10194
imp 10181 10195
all 10196
= 169 8987
imp 10198 89
all 10199
imp 10200 89
+ 8992 17
= 1669 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
* 8987 1
= 10210 5
imp 10211 89
all 10212
imp 10213 89
+ 1669 5
= 10215 10202
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10201 10220
imp 10221 89
imp 10214 10222
imp 10209 10223
all 10224
all 10225
= 1473 314
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 312 10231
imp 10232 89
+ 1473 5
= 10234 314
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 312 10239
imp 10240 89
imp 979 10241
imp 10233 10242
all 10243
all 10244
all 10245
spec 993 567 1810
spec 10246 225 10247
spec 10226 5 10248
spec 10197 1 10249
spec 10167 10169 10250
mp 1031 10251 1810
= 10148 9956
imp 10253 89
all 10254
imp 10255 89
* 568 515
s 10257
* 10258 127
s 10259
= 10153 10260
imp 10261 89
all 10262
imp 10263 89
* 10260 5
= 10153 10265
imp 10266 89
all 10267
imp 10268 89
imp 10264 10269
= 10182 17
imp 10271 89
all 10272
imp 10273 89
= 10182 69
imp 10275 89
all 10276
imp 10277 89
imp 10274 10278
all 10279
spec 828 8113 1810
spec 10280 9888 10281
spec 10270 10168 10282
= 7 567
imp 10284 89
all 10285
imp 10286 89
* 6 515
s 10288
* 10289 1
= 10290 10260
imp 10291 89
all 10292
imp 10293 89
imp 10287 10294
spec 10295 5 1810
mp 1016 10296 1810
mp 10256 10283 10297
mp 10152 10252 10298
intro 10299
intro 10300
gen 10301
gen 10302
mp 9971 10147 10303
intro 10304
mp 9974 9980 10305
intro 10306
mp 9941 1810 10307
intro 10308
gen 10309
mp 9896 9919 10310
intro 10311
dne 10312
intro 10313
intro 10314
intro 10315
gen 10316
gen 10317
gen 10318
gen 10319
mp 1055 9881 10320
intro 10321
mp 312 1810 1810
intro 10323
intro 10324
mp 320 1810 10325
intro 10326
dne 10327
mp 312 1810 10328
mp 318 1810 1810
intro 10330
intro 10331
mp 320 1810 10332
intro 10333
dne 10334
+ 567 17
= 10336 9924
imp 10337 89
all 10338
imp 10339 89
= 10114 17
imp 10341 89
all 10342
+ 9291 127
= 3641 10344
imp 10345 89
all 10346
imp 10347 89
* 8 7576
+ 10349 112
= 10336 10350
spec 10346 8 1810
* 18 9286
+ 10353 127
= 6974 10354
* 5 7576
+ 10356 112
= 1 515
refl 567
law 10359
subst 10358 567 10357 1810 10360
* 17 9286
+ 10362 127
+ 10363 1
= 10364 10354
* 9286 5
= 1 10366
refl 10114
law 10368
subst 10367 10114 17 1810 10369
subst 7882 17 10114 10370 7884
+ 10363 10366
= 10372 1
* 127 225
* 1 10374
* 5 10374
+ 4606 112
+ 10376 10377
+ 5 10378
+ 4591 10379
+ 10375 10380
+ 1 10381
= 1 10354
= 10354 1
+ 10376 4606
+ 5 10385
+ 4591 10386
+ 10375 10387
+ 1 10388
+ 10389 112
* 225 567
* 5 10391
* 17 10391
* 17 567
+ 10393 10394
+ 17 10395
+ 4603 10396
+ 10392 10397
+ 5 10398
+ 10399 127
= 10400 1
+ 10388 112
+ 1 10402
+ 10398 127
+ 5 10404
= 10405 8
= 10404 1
+ 10387 112
+ 10375 10408
+ 10397 127
+ 10392 10410
+ 10392 1
= 10411 10412
= 10410 1
+ 10386 112
+ 4591 10415
+ 10396 127
+ 4603 10417
= 10418 4616
= 10417 1
+ 10385 112
+ 5 10421
+ 10395 127
+ 17 10423
= 10424 25
+ 10395 1
+ 10394 1
+ 10393 10427
= 10426 10428
* 567 515
* 112 10430
+ 10431 5
+ 10432 1
+ 10431 8
= 10433 10434
all 10435
spec 23 10376 1810
spec 10436 4606 10437
spec 10429 112 10438
refl 10422
law 10440
subst 10425 10421 10378 10439 10441
+ 10396 1
+ 17 10426
= 10443 10444
= 159 4867
all 10446
spec 23 5 1810
spec 10447 10385 10448
spec 10445 112 10449
subst 10420 10422 10379 10442 10450
refl 10416
law 10452
subst 10419 10415 10379 10451 10453
+ 10397 1
+ 4603 10443
= 10455 10456
spec 4655 10386 4656
spec 10457 112 10458
subst 10414 10416 10380 10454 10459
refl 10409
law 10461
subst 10413 10408 10380 10460 10462
+ 10398 1
+ 10392 10455
= 10464 10465
* 17 10430
+ 10467 5
+ 10468 1
+ 10467 8
= 10469 10470
all 10471
spec 23 10375 1810
spec 10472 10387 10473
spec 10466 112 10474
subst 10407 10409 10381 10463 10475
refl 10403
law 10477
subst 10406 10402 10381 10476 10478
+ 10399 1
+ 5 10464
= 10480 10481
spec 23 1 1810
spec 22 10388 10483
spec 10482 112 10484
subst 10401 10403 10382 10479 10485
= 10354 3407
= 10353 1
+ 10374 225
+ 51 10489
* 13 10490
+ 10391 567
+ 51 10492
* 7886 10493
= 10494 1
+ 10375 4591
+ 1 10496
+ 10497 10386
+ 10392 4603
+ 5 10499
+ 10500 10396
= 10501 1
+ 10496 10386
+ 1 10503
+ 10499 10396
+ 5 10505
= 10506 8
+ 10499 1
+ 10392 4616
= 10508 10509
spec 10472 4591 10473
spec 10510 10386 10511
refl 10504
law 10513
subst 10507 10503 10388 10512 10514
+ 10500 1
+ 5 10508
= 10516 10517
spec 22 10496 10483
spec 10518 10386 10519
subst 10502 10504 10389 10515 10520
* 1 10490
* 5 10490
+ 10522 10523
* 5 10493
* 17 10493
+ 10525 10526
= 10527 1
+ 10497 10523
+ 10500 10526
= 10530 10516
= 10526 1
* 5 51
* 5 10489
+ 10533 10534
* 17 10492
+ 3263 10536
= 10537 1
+ 5 10534
+ 17 10536
= 10540 25
+ 10391 1
* 17 10542
+ 10393 70
= 10543 10544
* 112 8
+ 148 817
= 10546 10547
all 10548
spec 74 5 1810
spec 10549 10374 10550
spec 10545 225 10551
refl 10539
law 10553
subst 10541 10534 10385 10552 10554
+ 1 10536
= 10537 10556
spec 53 5 1810
refl 10535
law 10559
subst 10557 10533 5 10558 10560
subst 10538 10539 10386 10555 10561
* 17 341
+ 3263 70
= 10563 10564
spec 10549 51 10550
spec 10565 10489 10566
subst 10532 10535 10386 10562 10567
refl 10529
law 10569
subst 10531 10523 10386 10568 10570
+ 1 10526
= 10527 10572
= 10525 1
* 1 10489
+ 52 10575
* 5 10492
+ 10533 10577
= 10578 1
+ 1 10575
+ 5 10577
= 10581 8
* 5 10542
+ 10392 59
= 10583 10584
spec 74 1 1810
spec 73 10374 10586
spec 10585 225 10587
refl 10580
law 10589
subst 10582 10575 10496 10588 10590
+ 1 10577
= 10578 10592
spec 53 1 1810
refl 10576
law 10595
subst 10593 52 1 10594 10596
subst 10579 10580 10497 10591 10597
* 5 341
+ 10533 59
= 10599 10600
spec 73 51 10586
spec 10601 10489 10602
subst 10574 10576 10497 10598 10603
refl 10524
law 10605
subst 10573 10522 10497 10604 10606
subst 10528 10529 10498 10571 10607
* 7886 1
+ 59 70
= 10609 10610
spec 80 1 1810
spec 79 5 10612
spec 10611 10490 10613
subst 10495 10524 10498 10608 10614
subst 10495 10498 10389 10521 10615
* 13 7576
* 7886 9286
= 10618 10609
= 9286 1
+ 10489 51
+ 10492 51
= 10622 1
+ 10374 2902
+ 10391 341
+ 51 10542
= 10625 10626
+ 10430 8
+ 10430 1
+ 5 10629
= 10628 10630
all 10631
spec 34 10374 1810
spec 10632 51 10633
spec 10627 225 10634
+ 10374 2900
+ 10391 1879
= 10637 10542
refl 10636
law 10639
subst 10638 2900 2902 2908 10640
+ 10492 1
+ 10391 1868
= 10642 10643
+ 10430 5
+ 10645 1
= 10646 10628
all 10647
spec 23 10374 1810
spec 10648 225 10649
spec 10644 51 10650
subst 10623 10636 10624 10641 10651
subst 10623 10624 10490 10635 10652
s 10489
= 1 10622
+ 10489 0
s 10656
+ 10492 0
s 10658
= 10659 193
add0 10489
law 10661
refl 10657
law 10663
subst 10660 10656 10489 10662 10664
addS 10489 0
law 10666
subst 10623 10657 10654 10665 10667
refl 10621
law 10669
subst 10655 10621 10654 10668 10670
= 9286 193
= 9285 1
* 3317 225
* 2902 567
= 10675 1
+ 225 10374
spec 2906 10374 2907
+ 7159 10374
* 51 567
+ 10680 10391
+ 1 10391
= 10681 10682
spec 56 225 1810
refl 10679
law 10685
subst 10683 7159 225 10684 10686
* 2902 1
+ 55 4030
= 10688 10689
spec 6004 127 6005
spec 10690 225 10691
subst 10676 10679 10677 10687 10692
subst 10676 10677 10489 10678 10693
= 9285 4735
refl 7575
law 10696
subst 10695 223 3317 3343 10697
subst 10673 10674 10489 10694 10698
refl 7576
law 10700
subst 10672 7575 10489 10699 10701
subst 10620 10654 10621 10671 10702
subst 10620 10621 10490 10653 10703
refl 10617
law 10705
subst 10619 7576 10490 10704 10706
= 10353 9291
spec 9863 1 9864
refl 10349
law 10710
subst 10708 8 13 10709 10711
subst 10488 10617 10491 10707 10712
subst 10488 10491 10389 10616 10713
refl 10350
law 10715
subst 10487 10349 10389 10714 10716
subst 10384 10390 10382 10486 10717
subst 10383 10350 10382 10718 10716
+ 10379 10497
+ 10394 127
+ 10393 10721
+ 17 10722
+ 10723 10500
= 10724 1
+ 4591 10378
+ 10375 10726
+ 1 10727
+ 5 10728
+ 4603 10722
+ 10392 10730
+ 5 10731
+ 17 10732
= 10733 1
+ 5 10727
+ 1 10735
+ 17 10731
+ 5 10737
= 10738 8
= 10737 1
+ 5 10726
+ 10375 10741
+ 17 10730
+ 10392 10743
= 10744 10412
+ 17 4616
+ 4603 25
= 10746 10747
all 4869
spec 34 5 1810
spec 10749 4591 10750
spec 10748 10378 10751
refl 10742
law 10753
subst 10745 10741 10380 10752 10754
+ 17 10412
+ 10392 25
= 10756 10757
spec 10749 10375 10750
spec 10758 10726 10759
subst 10740 10742 10381 10755 10760
refl 10736
law 10762
subst 10739 10735 10381 10761 10763
spec 10749 1 10750
spec 32 10727 10765
subst 10734 10736 10382 10764 10766
+ 10378 10497
+ 5 10768
+ 10722 10500
+ 17 10770
= 10771 25
= 10770 1
+ 4591 10377
+ 10375 10774
+ 1 10775
+ 10376 10776
+ 4603 10721
+ 10392 10778
+ 5 10779
+ 10393 10780
= 10781 1
+ 10376 10775
+ 1 10783
+ 10393 10779
+ 5 10785
= 10786 8
= 10785 1
+ 10376 10774
+ 10375 10789
+ 10393 10778
+ 10392 10791
= 10792 10412
+ 10393 4616
+ 10393 1
+ 4603 10795
= 10794 10796
+ 10431 1
+ 5 10798
= 10434 10799
all 10800
spec 34 10376 1810
spec 10801 4591 10802
spec 10797 10377 10803
refl 10790
law 10805
subst 10793 10789 10726 10804 10806
+ 10393 10412
+ 10392 10795
= 10808 10809
spec 10801 10375 10802
spec 10810 10774 10811
subst 10788 10790 10727 10807 10812
refl 10784
law 10814
subst 10787 10783 10727 10813 10815
+ 10393 8
+ 5 10795
= 10817 10818
spec 10801 1 10802
spec 10819 10775 10820
subst 10782 10784 10728 10816 10821
+ 10377 10497
+ 10376 10823
+ 10721 10500
+ 10393 10825
= 10826 10795
= 10825 1
+ 4591 112
+ 10375 10829
+ 1 10830
+ 4606 10831
+ 4603 127
+ 10392 10833
+ 5 10834
+ 10394 10835
= 10836 1
+ 4606 10830
+ 1 10838
+ 10394 10834
+ 5 10840
= 10841 8
= 10840 1
+ 4606 10829
+ 10375 10844
+ 10394 10833
+ 10392 10846
= 10847 10412
+ 10394 4616
+ 4603 10427
= 10849 10850
* 112 515
+ 10852 8
+ 10852 1
+ 5 10854
= 10853 10855
all 10856
spec 34 4606 1810
spec 10857 4591 10858
spec 10851 112 10859
refl 10845
law 10861
subst 10848 10844 10774 10860 10862
+ 10394 10412
+ 10392 10427
= 10864 10865
spec 10857 10375 10858
spec 10866 10829 10867
subst 10843 10845 10775 10863 10868
refl 10839
law 10870
subst 10842 10838 10775 10869 10871
+ 10394 8
+ 5 10427
= 10873 10874
spec 10857 1 10858
spec 10875 10830 10876
subst 10837 10839 10776 10872 10877
+ 112 10497
+ 4606 10879
+ 127 10500
+ 10394 10881
= 10882 10427
= 10881 1
+ 112 10496
+ 1 10885
+ 127 10499
+ 5 10887
= 10888 8
= 10887 1
+ 112 4591
+ 10375 10891
+ 127 4603
+ 10392 10893
= 10894 10412
spec 3408 4591 3409
refl 10892
law 10897
subst 10895 10891 10829 10896 10898
+ 127 10412
+ 10392 128
= 10900 10901
spec 4384 10375 4385
spec 10902 4591 10903
subst 10890 10892 10830 10899 10904
refl 10886
law 10906
subst 10889 10885 10830 10905 10907
spec 4384 1 4385
spec 4872 10496 10909
subst 10884 10886 10831 10908 10910
refl 10880
law 10912
subst 10883 10879 10831 10911 10913
+ 10721 1
+ 10394 128
= 10915 10916
+ 10852 5
+ 10918 1
= 10919 10853
all 10920
spec 23 4606 1810
spec 10921 112 10922
spec 10917 10497 10923
subst 10828 10880 10832 10914 10924
subst 10828 10832 10776 10878 10925
refl 10824
law 10927
subst 10827 10823 10776 10926 10928
+ 10722 1
+ 10393 10915
= 10930 10931
spec 10436 10377 10437
spec 10932 10497 10933
subst 10773 10824 10777 10929 10934
subst 10773 10777 10728 10822 10935
refl 10769
law 10937
subst 10772 10768 10728 10936 10938
+ 10723 1
+ 17 10930
= 10940 10941
spec 10447 10378 10448
spec 10942 10497 10943
subst 10725 10769 10729 10939 10944
subst 10725 10729 10382 10767 10945
+ 10379 10114
+ 10723 10366
= 10948 10940
= 10366 1
* 10490 1
* 10493 5
= 10952 1
* 10489 1
+ 55 10954
* 10492 5
+ 342 10956
= 10957 1
+ 1 10954
+ 5 10956
= 10960 8
= 10956 1
* 10374 1
+ 10963 4030
* 10391 5
+ 10965 4581
= 10966 1
+ 10375 4030
+ 10392 4581
= 10969 10412
refl 10968
law 10971
subst 10970 4030 4591 4755 10972
+ 1 4581
= 10966 10974
= 10965 1
* 127 4591
* 225 4603
= 10978 1
* 4590 225
* 4606 1
* 5 4030
= 10981 10982
spec 86 1 1810
spec 85 127 10984
spec 10983 225 10985
* 3240 225
* 4571 567
= 10988 4735
refl 10987
law 10990
subst 10989 3240 4590 4714 10991
= 1 10988
* 4571 1
* 225 59
= 10994 10995
* 4581 1
* 567 59
= 10997 10998
all 10999
spec 86 127 1810
spec 11000 1 11001
spec 10996 225 11002
subst 10993 10987 10977 11003 10991
subst 10979 10987 10980 10992 11004
subst 10979 10980 10375 10986 11005
* 127 4030
* 225 4581
= 11008 4030
refl 11007
law 11010
subst 11009 4030 4591 4755 11011
* 10391 1
* 225 4578
= 11013 11014
spec 11000 225 11001
spec 11015 1 11016
subst 10976 11007 10977 11012 11017
subst 10976 10977 10375 11006 11018
refl 10964
law 11020
subst 10975 10963 10375 11019 11021
subst 10967 10968 10496 10973 11022
* 10492 1
+ 11013 4578
= 11024 11025
* 10645 1
* 10430 1
+ 11028 59
= 11027 11029
all 11030
spec 80 10374 1810
spec 11031 225 11032
spec 11026 1 11033
subst 10962 10964 10496 11023 11034
refl 10959
law 11036
subst 10961 10954 10496 11035 11037
+ 1 10956
= 10957 11039
spec 56 1 1810
refl 10955
law 11042
subst 11040 55 1 11041 11043
subst 10958 10959 10497 11038 11044
* 10493 1
+ 55 11024
= 11046 11047
spec 6004 10489 6005
spec 11048 1 11049
subst 10953 10955 10497 11045 11050
= 10366 64
subst 11052 7576 10490 10704 10369
subst 10950 10951 10497 11051 11053
refl 10947
law 11055
subst 10949 10114 10497 11054 11056
+ 1 10366
= 10372 11058
= 10363 1
= 10363 3407
= 10362 1
= 10362 70
refl 10356
law 11064
subst 11063 7576 10490 10704 11065
subst 11062 10523 10386 10568 11066
refl 10357
law 11068
subst 11061 10356 10386 11067 11069
subst 11060 10415 10379 10451 11070
+ 10357 10114
refl 11072
law 11073
subst 11059 10357 10379 11071 11074
subst 10373 10947 10720 11057 11075
subst 10373 10720 10382 10946 11076
subst 10373 10382 10350 10719 11077
subst 10365 10114 17 10371 11078
subst 10355 10357 567 10361 11079
mp 10351 10352 11080
intro 11081
mp 10348 1810 11082
intro 11083
gen 11084
mp 10343 1810 11085
intro 11086
dne 11087
mp 10340 1810 11088
intro 11089
gen 11090
mp 317 10335 11091
intro 11092
dne 11093
mp 984 10329 11094
intro 11095
intro 11096
intro 11097
gen 11098
gen 11099
gen 11100
gen 11101
gen 11102
mp 994 10322 11103
intro 11104
+ 1592 17
* 1094 11106
+ 112 11107
= 11108 1
* 5 112
* 1 11110
* 17 112
* 1 11112
* 112 112
* 17 11114
* 1 11115
+ 17 11112
+ 5 11117
+ 11116 11118
+ 11113 11119
+ 11111 11120
+ 64 11121
* 5 11106
+ 11123 112
* 11124 223
+ 11125 17
= 1 11126
= 11126 1
+ 11116 11117
+ 11113 11129
+ 11111 11130
+ 64 11131
+ 11132 5
* 5 17
* 5 4592
* 112 127
* 5 11136
* 127 127
* 112 11138
* 5 11139
+ 112 11136
+ 11140 11141
+ 11137 11142
+ 11135 11143
+ 11134 11144
+ 11145 17
= 11146 1
+ 11131 5
+ 64 11148
+ 11144 17
+ 11134 11150
+ 11134 1
= 11151 11152
= 11150 1
+ 11130 5
+ 11111 11155
+ 11143 17
+ 11135 11157
+ 11135 1
= 11158 11159
= 11157 1
+ 11129 5
+ 11113 11162
+ 11142 17
+ 11137 11164
+ 11137 1
= 11165 11166
= 11164 1
+ 11117 5
+ 11116 11169
+ 11141 17
+ 11140 11171
+ 11140 1
= 11172 11173
= 11171 1
+ 5 11112
+ 17 11176
+ 112 25
+ 17 113
= 11178 11179
spec 4873 5 4874
spec 11180 11112 11181
+ 11112 5
+ 17 11183
+ 11136 17
+ 112 11185
= 11186 113
+ 11136 1
+ 1 11136
= 11188 11189
spec 15 11112 1810
spec 11190 5 11191
refl 11184
law 11193
subst 11187 11183 11176 11192 11194
+ 11141 1
+ 112 11188
= 11196 11197
+ 8715 1
= 11199 4870
all 11200
spec 23 17 1810
spec 11201 11112 11202
spec 11198 5 11203
subst 11175 11184 11177 11195 11204
subst 11175 11177 11118 11182 11205
refl 11170
law 11207
subst 11174 11169 11118 11206 11208
+ 11142 1
+ 11140 11196
= 11210 11211
* 225 225
* 127 11213
* 17 11214
+ 11215 5
+ 11216 1
+ 11215 8
= 11217 11218
all 11219
spec 23 11116 1810
spec 11220 11117 11221
spec 11212 5 11222
subst 11168 11170 11119 11209 11223
refl 11163
law 11225
subst 11167 11162 11119 11224 11226
+ 11143 1
+ 11137 11210
= 11228 11229
* 17 10374
+ 11231 5
+ 11232 1
+ 11231 8
= 11233 11234
all 11235
spec 23 11113 1810
spec 11236 11129 11237
spec 11230 5 11238
subst 11161 11163 11120 11227 11239
refl 11156
law 11241
subst 11160 11155 11120 11240 11242
+ 11144 1
+ 11135 11228
= 11244 11245
* 17 4604
+ 11247 5
+ 11248 1
+ 11247 8
= 11249 11250
all 11251
spec 23 11111 1810
spec 11252 11130 11253
spec 11246 5 11254
subst 11154 11156 11121 11243 11255
refl 11149
law 11257
subst 11153 11148 11121 11256 11258
+ 11145 1
+ 11134 11244
= 11260 11261
+ 11183 1
+ 11112 8
= 11263 11264
all 11265
spec 23 64 1810
spec 11266 11131 11267
spec 11262 5 11268
subst 11147 11149 11122 11259 11269
= 11126 42
= 11125 1
+ 11113 17
+ 64 11273
* 11274 4434
+ 11137 112
+ 11134 11276
* 11277 3317
= 11278 1
+ 64 11111
+ 11280 11130
+ 11134 11135
+ 11282 1
+ 11134 11159
= 11283 11284
spec 11266 11111 11267
spec 11285 11130 11286
* 64 4434
* 11273 4434
+ 11288 11289
* 11134 3317
* 11276 3317
+ 11291 11292
= 11293 1
+ 11280 11289
+ 11282 11292
= 11296 11283
= 11292 1
+ 11113 11116
+ 11299 11117
+ 11137 11140
+ 11301 1
+ 11137 11173
= 11302 11303
spec 11236 11116 11237
spec 11304 11117 11305
* 11113 4434
* 17 4434
+ 11307 11308
* 11137 3317
* 112 3317
+ 11310 11311
= 11312 1
+ 11299 11308
+ 11301 11311
= 11315 11302
= 11311 1
+ 3263 11112
+ 3258 11136
= 11319 11189
refl 11318
law 11321
subst 11320 3263 17 3267 11322
* 112 341
+ 3258 817
= 11324 11325
* 127 8
+ 3390 3240
= 11327 11328
all 11329
spec 74 17 1810
spec 11330 51 11331
spec 11326 112 11332
subst 11317 11318 11117 11323 11333
refl 11314
law 11335
subst 11316 11308 11117 11334 11336
+ 1 11311
= 11312 11338
= 11310 1
* 11113 51
* 11113 112
+ 11341 11342
* 11137 51
* 11137 127
+ 11344 11345
= 11346 1
+ 11113 11342
+ 11137 11345
= 11349 11166
= 11345 1
* 11112 112
* 1 11352
* 11136 127
* 5 11354
= 11355 59
* 11136 1
* 112 3240
= 11357 11358
* 3390 1
* 127 59
= 11360 11361
all 11362
spec 86 17 1810
spec 11363 112 11364
spec 11359 112 11365
refl 11353
law 11367
subst 11356 11352 11115 11366 11368
* 11137 1
* 5 11357
= 11370 11371
spec 85 11112 10984
spec 11372 112 11373
subst 11351 11353 11116 11369 11374
refl 11348
law 11376
subst 11350 11342 11116 11375 11377
+ 1 11345
= 11346 11379
spec 53 11113 1810
refl 11343
law 11382
subst 11380 11341 11113 11381 11383
subst 11347 11348 11299 11378 11384
* 11137 341
+ 11344 11370
= 11386 11387
* 11231 8
* 11231 5
* 11231 1
+ 11390 11391
= 11389 11392
all 11393
spec 74 11113 1810
spec 11394 51 11395
spec 11388 112 11396
subst 11340 11343 11299 11385 11397
refl 11309
law 11399
subst 11339 11307 11299 11398 11400
subst 11313 11314 11300 11337 11401
* 11276 1
+ 11370 817
= 11403 11404
* 11232 1
+ 11391 59
= 11406 11407
all 11408
spec 80 11113 1810
spec 11409 17 11410
spec 11405 4434 11411
subst 11298 11309 11300 11402 11412
subst 11298 11300 11130 11306 11413
refl 11295
law 11415
subst 11297 11289 11130 11414 11416
+ 1 11292
= 11293 11418
= 11291 1
* 64 51
* 64 112
+ 11421 11422
* 11134 51
* 11134 127
+ 11424 11425
= 11426 1
+ 64 11422
+ 11134 11425
= 11429 11152
* 11134 1
* 5 70
= 11431 11432
spec 85 5 10984
spec 11433 112 11434
refl 11428
law 11436
subst 11430 11422 11111 11435 11437
+ 1 11425
= 11426 11439
spec 53 64 1810
refl 11423
law 11442
subst 11440 11421 64 11441 11443
subst 11427 11428 11280 11438 11444
* 11134 341
+ 11424 11431
= 11446 11447
* 11112 8
* 11112 5
* 11112 1
+ 11450 11451
= 11449 11452
all 11453
spec 74 64 1810
spec 11454 51 11455
spec 11448 112 11456
subst 11420 11423 11280 11445 11457
refl 11290
law 11459
subst 11419 11288 11280 11458 11460
subst 11294 11295 11281 11417 11461
* 11277 1
+ 11431 11403
= 11463 11464
* 11183 1
+ 11451 59
= 11466 11467
all 11468
spec 80 64 1810
spec 11469 11273 11470
spec 11465 4434 11471
subst 11279 11290 11281 11462 11472
subst 11279 11281 11132 11287 11473
* 11274 246
* 11277 223
= 11476 11463
refl 11475
law 11478
subst 11477 246 4434 4477 11479
* 1 223
= 11125 11481
= 11124 1
+ 64 11113
+ 11484 17
+ 11134 11137
+ 11486 1
+ 11134 11166
= 11487 11488
spec 11266 11113 11267
spec 11489 17 11490
= 11124 6974
= 11123 1
* 1 11176
* 5 25
+ 11134 59
= 11495 11496
spec 73 5 10586
spec 11497 11112 11498
= 11123 59
= 11106 1
= 11106 42
= 3240 4590
spec 66 112 1810
spec 11503 17 11504
refl 963
law 11506
subst 11502 873 11112 11505 11507
subst 11501 11183 11176 11192 11508
refl 966
law 11510
subst 11500 963 11176 11509 11511
subst 11493 11494 11484 11499 11512
refl 967
law 11514
subst 11492 966 11484 11513 11515
subst 11483 11485 11274 11491 11516
refl 968
law 11518
subst 11482 967 11274 11517 11519
subst 11272 11475 11275 11480 11520
subst 11272 11275 11132 11474 11521
refl 969
law 11523
subst 11271 968 11132 11522 11524
subst 11128 11133 11122 11270 11525
subst 11127 969 11122 11526 11524
+ 11116 11176
+ 11113 11528
+ 11111 11529
+ 64 11530
+ 17 11531
+ 17 11136
+ 11140 11533
+ 11137 11534
+ 11135 11535
+ 11134 11536
+ 112 11537
= 11538 1
+ 17 11530
+ 64 11540
+ 112 11536
+ 11134 11542
= 11543 11152
= 11542 1
+ 17 11529
+ 11111 11546
+ 112 11535
+ 11135 11548
= 11549 11159
= 11548 1
+ 17 11528
+ 11113 11552
+ 112 11534
+ 11137 11554
= 11555 11166
= 11554 1
+ 11116 11177
+ 112 11533
+ 11140 11559
= 11560 11173
refl 11558
law 11562
subst 11561 11177 11118 11182 11563
+ 112 11173
+ 11140 113
= 11565 11566
spec 4873 11116 4874
spec 11567 11176 11568
subst 11557 11558 11119 11564 11569
refl 11553
law 11571
subst 11556 11552 11119 11570 11572
+ 112 11166
+ 11137 113
= 11574 11575
spec 4873 11113 4874
spec 11576 11528 11577
subst 11551 11553 11120 11573 11578
refl 11547
law 11580
subst 11550 11546 11120 11579 11581
+ 112 11159
+ 11135 113
= 11583 11584
spec 4873 11111 4874
spec 11585 11529 11586
subst 11545 11547 11121 11582 11587
refl 11541
law 11589
subst 11544 11540 11121 11588 11590
+ 112 11152
+ 11134 113
= 11592 11593
spec 4873 64 4874
spec 11594 11530 11595
subst 11539 11541 11122 11591 11596
= 11108 113
= 11107 1
* 1 112
+ 1 11600
+ 51 11601
* 11602 11176
* 5 127
+ 5 11604
+ 51 11605
* 11606 11533
= 11607 1
+ 11111 11299
+ 64 11609
+ 11176 11610
+ 11135 11301
+ 11134 11612
+ 11533 11613
= 11614 1
+ 11116 11112
+ 11113 11616
+ 11111 11617
+ 64 11618
+ 5 11619
+ 11140 11136
+ 11137 11621
+ 11135 11622
+ 11134 11623
+ 17 11624
= 11625 1
+ 5 11618
+ 64 11627
+ 17 11623
+ 11134 11629
= 11630 11152
= 11629 1
+ 5 11617
+ 11111 11633
+ 17 11622
+ 11135 11635
= 11636 11159
= 11635 1
+ 5 11616
+ 11113 11639
+ 17 11621
+ 11137 11641
= 11642 11166
+ 17 11173
+ 11140 25
= 11644 11645
spec 10749 11116 10750
spec 11646 11112 11647
refl 11640
law 11649
subst 11643 11639 11528 11648 11650
+ 17 11166
+ 11137 25
= 11652 11653
spec 10749 11113 10750
spec 11654 11616 11655
subst 11638 11640 11529 11651 11656
refl 11634
law 11658
subst 11637 11633 11529 11657 11659
+ 17 11159
+ 11135 25
= 11661 11662
spec 10749 11111 10750
spec 11663 11617 11664
subst 11632 11634 11530 11660 11665
refl 11628
law 11667
subst 11631 11627 11530 11666 11668
+ 17 11152
+ 11134 25
= 11670 11671
spec 10749 64 10750
spec 11672 11618 11673
subst 11626 11628 11531 11669 11674
+ 11112 11610
+ 5 11676
+ 11136 11613
+ 17 11678
= 11679 25
= 11678 1
+ 11112 11609
+ 64 11682
+ 11136 11612
+ 11134 11684
= 11685 11152
= 11684 1
+ 11112 11299
+ 11111 11688
+ 11136 11301
+ 11135 11690
= 11691 11159
= 11690 1
+ 11112 11116
+ 11113 11694
+ 11136 11140
+ 11137 11696
= 11697 11166
spec 11190 11116 11191
refl 11695
law 11700
subst 11698 11694 11616 11699 11701
+ 11136 11166
+ 11137 11188
= 11703 11704
+ 10374 8
+ 10374 1
+ 5 11707
= 11706 11708
all 11709
spec 34 11112 1810
spec 11710 11113 11711
spec 11705 11116 11712
subst 11693 11695 11617 11702 11713
refl 11689
law 11715
subst 11692 11688 11617 11714 11716
+ 11136 11159
+ 11135 11188
= 11718 11719
spec 11710 11111 11711
spec 11720 11299 11721
subst 11687 11689 11618 11717 11722
refl 11683
law 11724
subst 11686 11682 11618 11723 11725
+ 11136 11152
+ 11134 11188
= 11727 11728
spec 11710 64 11711
spec 11729 11609 11730
subst 11681 11683 11619 11726 11731
refl 11677
law 11733
subst 11680 11676 11619 11732 11734
+ 11533 1
+ 17 11188
= 11736 11737
spec 10447 11112 10448
spec 11738 11610 11739
subst 11615 11677 11620 11735 11740
subst 11615 11620 11531 11675 11741
* 51 11176
* 11601 11176
+ 11743 11744
* 51 11533
* 11605 11533
+ 11746 11747
= 11748 1
+ 11176 11744
+ 11533 11747
= 11751 11736
= 11747 1
+ 11111 11116
+ 11484 11754
+ 11135 11140
+ 11486 11756
= 11757 1
+ 11113 11754
+ 64 11759
+ 11137 11756
+ 11134 11761
= 11762 11152
+ 11137 11159
+ 11135 11166
= 11764 11765
+ 11231 1
+ 5 11767
= 11234 11768
all 11769
spec 34 11113 1810
spec 11770 11111 11771
spec 11766 11116 11772
refl 11760
law 11774
subst 11763 11759 11609 11773 11775
spec 11489 11754 11490
subst 11758 11760 11610 11776 11777
* 11600 11176
+ 11494 11779
* 5 11533
* 11604 11533
+ 11781 11782
= 11783 1
+ 11484 11779
+ 11486 11782
= 11786 11487
= 11782 1
* 11600 5
* 11600 11112
+ 11789 11790
* 11604 17
* 11604 11136
+ 11792 11793
= 11794 1
+ 11111 11790
+ 11135 11793
= 11797 11159
= 11793 1
* 112 11112
* 1 11800
* 127 11136
* 5 11802
= 11803 59
= 11802 1
* 873 112
* 1592 127
= 11807 4590
refl 11806
law 11809
subst 11808 873 11112 11505 11810
= 1 11807
* 1592 1
* 127 817
= 11813 11814
all 10996
spec 86 112 1810
spec 11816 17 11817
spec 11815 112 11818
subst 11812 11806 11800 11819 11810
subst 11805 11806 11352 11811 11820
subst 11805 11352 11115 11366 11821
refl 11801
law 11823
subst 11804 11800 11115 11822 11824
* 11604 1
* 5 3240
= 11826 11827
spec 85 112 10984
spec 11828 11112 11829
subst 11799 11801 11116 11825 11830
refl 11796
law 11832
subst 11798 11790 11116 11831 11833
+ 1 11793
= 11794 11835
= 11792 1
* 1 148
* 5 146
= 11839 59
spec 11503 5 11504
refl 11838
law 11842
subst 11840 148 11110 11841 11843
spec 11828 5 11829
subst 11837 11838 11111 11844 11845
refl 11791
law 11847
subst 11836 11789 11111 11846 11848
subst 11795 11796 11754 11834 11849
* 11604 25
+ 11792 11826
= 11851 11852
* 4593 8
* 4593 5
* 4593 1
+ 11855 11856
= 11854 11857
all 11858
spec 74 11600 1810
spec 11859 5 11860
spec 11853 11112 11861
subst 11788 11791 11754 11850 11862
refl 11785
law 11864
subst 11787 11779 11754 11863 11865
+ 1 11782
= 11783 11867
refl 11780
law 11869
subst 11868 11494 11484 11499 11870
subst 11784 11785 11755 11866 11871
* 11605 1
+ 59 11826
= 11873 11874
spec 79 11600 10612
spec 11875 11176 11876
subst 11753 11780 11755 11872 11877
subst 11753 11755 11610 11778 11878
refl 11750
law 11880
subst 11752 11744 11610 11879 11881
+ 1 11747
= 11748 11883
= 11746 1
* 51 11112
+ 342 11886
* 51 11136
+ 6651 11888
= 11889 1
+ 5 11886
+ 17 11888
= 11892 25
spec 56 11112 1810
refl 11891
law 11895
subst 11893 11886 11112 11894 11896
+ 1 11888
= 11889 11898
spec 56 5 1810
refl 11887
law 11901
subst 11899 342 5 11900 11902
subst 11890 11891 11176 11897 11903
* 51 25
+ 6651 55
= 11905 11906
spec 5984 5 5985
spec 11907 11112 11908
subst 11885 11887 11176 11904 11909
refl 11745
law 11911
subst 11884 11743 11176 11910 11912
subst 11749 11750 11611 11882 11913
* 11606 1
+ 55 11873
= 11915 11916
spec 6004 11601 6005
spec 11917 11176 11918
subst 11608 11745 11611 11914 11919
subst 11608 11611 11531 11742 11920
* 11602 963
* 11606 11106
= 11923 11915
refl 11922
law 11925
subst 11924 963 11176 11509 11926
* 1 11106
= 11107 11928
= 1094 1
+ 11601 51
+ 11605 51
= 11932 1
+ 51 11600
+ 1 11934
+ 5 341
= 11936 3491
spec 34 1 1810
spec 33 51 11938
spec 11937 11600 11939
+ 11600 51
+ 1 11941
+ 11604 51
+ 5 11943
= 11944 8
+ 11604 1
+ 1 11604
= 11946 11947
spec 15 11600 1810
spec 11948 51 11949
refl 11942
law 11951
subst 11945 11941 11934 11950 11952
+ 11605 1
+ 5 11946
= 11954 11955
spec 22 11600 10483
spec 11956 51 11957
subst 11933 11942 11935 11953 11958
subst 11933 11935 11602 11940 11959
s 11601
= 1 11932
+ 11601 0
s 11963
+ 11605 0
s 11965
= 11966 193
add0 11601
law 11968
refl 11964
law 11970
subst 11967 11963 11601 11969 11971
addS 11601 0
law 11973
subst 11933 11964 11961 11972 11974
refl 11931
law 11976
subst 11962 11931 11961 11975 11977
= 1094 193
= 231 1
* 4434 1
* 3317 5
= 11982 1
+ 55 817
+ 342 3390
= 11985 1
+ 1 817
+ 5 3390
= 11988 8
spec 11503 1 11504
refl 11987
law 11991
subst 11989 817 11600 11990 11992
+ 1 3390
= 11985 11994
refl 11984
law 11996
subst 11995 55 1 11041 11997
subst 11986 11987 11601 11993 11998
* 3317 1
+ 55 3240
= 12000 12001
spec 6004 112 6005
spec 12002 1 12003
subst 11983 11984 11601 11999 12004
= 231 64
refl 251
law 12007
subst 12006 246 4434 4477 12008
subst 11980 11981 11601 12005 12009
refl 962
law 12011
subst 11979 251 11601 12010 12012
subst 11930 11961 11931 11978 12013
subst 11930 11931 11602 11960 12014
refl 964
law 12016
subst 11929 962 11602 12015 12017
subst 11599 11922 11603 11927 12018
subst 11599 11603 11531 11921 12019
refl 965
law 12021
subst 11598 964 11531 12020 12022
subst 11109 11532 11122 11597 12023
subst 11109 11122 969 11527 12024
gen 12025
gen 12026
gen 12027
gen 12028
mp 974 11105 12029
intro 12030
imp 943 9892
all 12032
imp 12033 89
all 12034
imp 12035 89
imp 204 12036
all 12037
spec 12037 1 1810
spec 92 1 1810
mp 92 12039 12040
intro 12041
imp 263 9892
all 12043
imp 12044 89
all 12045
imp 12046 89
imp 219 12047
imp 12037 12048
all 12049
= 7 0
imp 12051 89
all 12052
imp 12053 89
imp 12054 952
all 12055
imp 12056 89
all 12057
imp 12058 89
imp 97 12059
ind 12037
* 6 112
s 12062
* 12063 1
* 279 0
s 12065
= 12064 12066
imp 12067 89
all 12068
imp 12069 89
imp 12054 12070
all 12071
spec 12057 0 1810
spec 181 1 1810
imp 97 186
imp 9137 12075
= 419 17
imp 12077 89
all 12078
imp 12079 89
imp 108 9177
imp 12080 12081
all 12082
spec 125 193 1810
spec 12083 0 12084
spec 12076 1 12085
mp 12054 12086 1810
spec 97 1 1810
mp 97 12087 12088
mp 180 12074 12089
intro 12090
dne 12091
intro 12092
gen 12093
mp 12072 12073 12094
intro 12095
intro 12096
mp 12060 12061 12097
spec 9826 5 9827
mp 102 12099 9829
mp 219 12100 1810
mp 204 1810 12101
= 7 223
imp 12103 89
all 12104
imp 12105 89
* 9286 17
s 12107
= 9902 12108
imp 12109 89
all 12110
imp 12111 89
imp 12106 12112
all 12113
imp 12114 89
all 12115
imp 12116 89
* 904 5
= 12118 10115
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
= 113 112
imp 12125 89
all 12126
imp 12127 89
* 1018 5
= 12129 10127
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 9885 12136
imp 10058 12137
imp 9284 12138
imp 9277 12139
imp 8795 9334
imp 808 12141
all 12142
* 1113 5
s 10153
= 12144 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 219 12152
imp 9415 12153
imp 12143 12154
imp 9330 12155
all 12156
= 341 515
imp 12158 89
all 12159
imp 12160 89
= 59 655
imp 12162 89
all 12163
imp 12164 89
imp 888 12165
imp 808 12166
all 12167
* 1145 5
* 6849 1
s 12170
= 12169 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 219 12178
imp 899 12179
imp 12168 12180
imp 12161 12181
all 12182
all 12183
spec 920 112 1810
spec 12184 17 12185
spec 12157 17 12186
spec 12140 5 12187
mp 884 12188 1810
mp 895 12189 1810
spec 92 17 1810
mp 12128 12190 12191
mp 1166 12192 1810
= 7 226
imp 12194 89
all 12195
imp 12196 89
* 10258 17
s 12198
= 10290 12199
imp 12200 89
all 12201
imp 12202 89
imp 12197 12203
all 12204
imp 12205 89
all 12206
imp 12207 89
= 7 568
imp 12209 89
all 12210
imp 12211 89
* 9575 1
* 9606 17
s 12214
= 12213 12215
imp 12216 89
all 12217
imp 12218 89
imp 12212 12219
all 12220
imp 12221 89
all 12222
imp 12223 89
* 127 12199
+ 12225 17
* 10258 12226
s 12227
= 10290 12228
imp 12229 89
all 12230
imp 12231 89
imp 12197 12232
all 12233
* 17 10115
+ 12235 1
spec 12222 12236 1810
* 1145 1
= 12238 5
imp 12239 89
all 12240
imp 12241 89
s 10366
* 9956 12243
* 112 12243
+ 12245 5
* 9286 12246
s 12247
= 1 12228
* 10258 1
s 12250
* 127 12251
+ 12252 1
* 10258 12253
s 12254
* 10260 12251
= 12255 12256
* 9606 1
s 12258
* 5 12259
+ 12260 1
* 9606 12261
s 12262
* 9606 5
s 12264
* 12265 12259
= 12263 12266
all 12267
spec 931 9286 1810
spec 12268 112 12269
spec 12257 5 12270
refl 12248
law 12272
subst 12249 12248 12244 12271 12273
= 1 127
imp 12275 89
* 10260 12199
= 10290 12277
imp 12278 89
all 12279
imp 12280 89
* 9606 225
s 12282
= 12238 12283
imp 12284 89
all 12285
imp 12286 89
* 12283 5
= 12238 12288
imp 12289 89
all 12290
imp 12291 89
imp 12287 12292
= 10210 17
imp 12294 89
all 12295
imp 12296 89
= 10210 69
imp 12298 89
all 12299
imp 12300 89
imp 12297 12301
all 12302
* 193 567
s 12304
spec 828 12305 1810
spec 12303 9956 12306
spec 12293 12243 12307
= 7 225
imp 12309 89
all 12310
imp 12311 89
= 12213 12283
imp 12313 89
all 12314
imp 12315 89
imp 10287 12316
spec 12317 1 1810
spec 210 1 1810
spec 209 127 12319
spec 831 1 1810
spec 830 127 12321
mp 12197 12322 1810
mp 8643 12320 12323
mp 12276 12324 1810
mp 12312 12318 12325
mp 10294 12308 12326
mp 12281 1810 12327
intro 12328
* 9606 112
s 12330
* 12283 12331
= 12213 12332
imp 12333 89
all 12334
imp 12335 89
subst 3252 1 127 1810 3256
* 568 655
s 12338
* 12339 1
= 12340 5
imp 12341 89
all 12342
imp 12343 89
* 12243 9956
= 1 12277
* 10260 1
* 1 10260
= 12347 12348
spec 66 9956 1810
spec 12349 12243 12350
refl 12244
law 12352
subst 12346 12244 12345 12351 12353
* 6800 1
= 12355 12199
imp 12356 89
all 12357
imp 12358 89
= 12340 12331
imp 12360 89
all 12361
imp 12362 89
* 12331 5
= 12340 12364
imp 12365 89
all 12366
imp 12367 89
imp 12363 12368
* 516 558
s 12370
* 12371 1
= 12372 17
imp 12373 89
all 12374
imp 12375 89
= 12372 69
imp 12377 89
all 12378
imp 12379 89
imp 12376 12380
all 12381
spec 828 6746 1810
spec 12382 12243 12383
spec 12369 9956 12384
* 6746 17
= 12386 12243
spec 12357 17 1810
mp 12387 12388 1810
intro 12389
mp 12359 12385 12390
subst 12344 12345 12244 12354 12391
subst 12336 127 1 12337 12392
mp 12281 1810 12393
intro 12394
mp 12276 12329 12395
intro 12396
dne 12397
subst 12242 12244 12248 12274 12398
intro 12399
gen 12400
mp 12234 12237 12401
intro 12402
mp 12224 1810 12403
intro 12404
gen 12405
mp 12121 1810 12406
intro 12407
dne 12408
mp 12208 1810 12409
intro 12410
gen 12411
mp 12124 12193 12412
intro 12413
dne 12414
mp 12117 1810 12415
intro 12416
gen 12417
mp 12035 12102 12418
intro 12419
dne 12420
intro 12421
intro 12422
gen 12423
mp 12050 12098 12424
mp 12038 12042 12425
intro 12426
intro 12427
gen 12428
gen 12429
mp 961 12031 12430
intro 12431
s 148
* 17 12433
+ 12434 5
* 112 12435
s 12436
= 12437 1
* 17 17
* 5 12439
* 1 12440
* 1 17
+ 12442 11134
+ 12441 12443
+ 51 12444
s 873
* 12446 12433
= 1 12447
= 12447 1
+ 51 11134
+ 51 12442
* 12450 12451
+ 51 11112
+ 51 11110
* 12453 12454
= 12455 1
+ 12441 11134
+ 12451 12457
* 5 11115
+ 12459 11112
+ 12454 12460
= 12461 1
+ 12442 12457
+ 51 12463
+ 11110 12460
+ 51 12465
= 12466 341
+ 12459 1
+ 11110 12468
+ 11110 1
+ 12459 12470
= 12469 12471
+ 4592 8
+ 4592 1
+ 5 12474
= 12473 12475
all 12476
spec 34 12442 1810
spec 12477 12441 12478
spec 12472 11134 12479
refl 12464
law 12481
subst 12467 12463 12444 12480 12482
+ 12454 1
+ 51 12470
= 12484 12485
spec 3493 12442 3494
spec 12486 12457 12487
subst 12462 12464 12445 12483 12488
* 51 12451
* 11134 12451
+ 12490 12491
* 51 12454
* 11112 12454
+ 12493 12494
= 12495 1
+ 12451 12491
+ 12454 12494
= 12498 12484
= 12494 1
+ 11134 12441
+ 11112 1
+ 1 11112
= 12502 12503
spec 15 11134 1810
spec 12504 12441 12505
* 11134 12442
+ 11424 12507
* 11112 51
* 11112 11110
+ 12509 12510
= 12511 1
+ 11134 12507
+ 11112 12510
= 12514 12502
= 12510 1
* 1 12439
* 5 12517
* 5 11114
* 17 12519
= 12520 1
* 64 12439
spec 11433 12439 11434
* 59 12439
* 69 11114
* 1 11114
= 12525 12526
= 70 12442
spec 66 5 1810
spec 12528 1 12529
refl 12524
law 12531
subst 12527 59 64 12530 12532
= 1 12525
* 148 1
* 112 59
= 12535 12536
all 12537
spec 86 5 1810
spec 12538 1 12539
spec 84 12439 12540
subst 12534 12524 12518 12541 12532
subst 12521 12524 12522 12533 12542
subst 12521 12522 12441 12523 12543
* 17 12442
* 5 12545
* 112 11110
* 17 12547
= 12548 70
= 12547 1
* 12442 17
* 11110 1
* 5 817
= 12552 12553
spec 85 17 10984
spec 12554 17 12555
* 70 17
* 148 112
= 12558 11600
= 817 11600
spec 66 17 1810
spec 12560 1 12561
refl 12557
law 12563
subst 12559 70 12442 12562 12564
= 1 12558
spec 11363 1 11364
spec 12537 17 12567
subst 12566 12557 12545 12568 12564
subst 12550 12557 12551 12565 12569
subst 12550 12551 12517 12556 12570
refl 12546
law 12572
subst 12549 12545 12517 12571 12573
* 17 817
= 11451 12575
spec 12538 17 12539
spec 12576 12442 12577
subst 12516 12546 12518 12574 12578
subst 12516 12518 12441 12544 12579
refl 12513
law 12581
subst 12515 12507 12441 12580 12582
+ 1 12510
= 12511 12584
spec 53 11134 1810
refl 12508
law 12587
subst 12585 11424 11134 12586 12588
subst 12512 12513 12501 12583 12589
* 11112 341
+ 12509 11451
= 12591 12592
* 11136 8
* 11136 5
+ 12595 11357
= 12594 12596
all 12597
spec 74 11134 1810
spec 12598 51 12599
spec 12593 12442 12600
subst 12500 12508 12501 12590 12601
subst 12500 12501 12457 12506 12602
refl 12497
law 12604
subst 12499 12491 12457 12603 12605
+ 1 12494
= 12495 12607
= 12493 1
* 51 12442
+ 5814 12610
* 51 11110
+ 5814 12612
= 12613 1
+ 51 12610
+ 51 12612
= 12616 341
spec 56 12442 1810
refl 12615
law 12619
subst 12617 12610 12442 12618 12620
+ 1 12612
= 12613 12622
refl 12611
law 12624
subst 12623 5814 51 5927 12625
subst 12614 12615 12451 12621 12626
spec 5980 12442 5986
subst 12609 12611 12451 12627 12628
refl 12492
law 12630
subst 12608 12490 12451 12629 12631
subst 12496 12497 12458 12606 12632
* 12453 1
+ 55 11451
= 12634 12635
spec 6004 11134 6005
spec 12636 12451 12637
subst 12456 12492 12458 12633 12638
subst 12456 12458 12445 12489 12639
* 12450 922
* 12453 12433
= 12642 12634
= 12433 1
+ 12442 51
+ 1 11110
= 12470 12646
spec 15 12442 1810
spec 12647 51 12648
s 12442
+ 11110 51
= 1 12651
= 12651 1
+ 12442 0
s 12654
+ 11110 0
s 12656
= 12657 193
add0 12442
law 12659
refl 12655
law 12661
subst 12658 12654 12442 12660 12662
addS 12442 0
law 12664
subst 12653 12655 12650 12663 12665
refl 12645
law 12667
subst 12652 12645 12650 12666 12668
= 12433 193
refl 922
law 12671
subst 12670 70 12442 12562 12672
subst 12644 12650 12645 12669 12673
subst 12644 12645 12451 12649 12674
refl 12641
law 12676
subst 12643 922 12451 12675 12677
* 1 12433
= 12447 12679
= 12446 1
+ 11134 51
spec 12504 51 12505
s 11134
+ 11112 51
= 1 12685
= 12685 1
+ 11134 0
s 12688
+ 11112 0
s 12690
= 12691 193
add0 11134
law 12693
refl 12689
law 12695
subst 12692 12688 11134 12694 12696
addS 11134 0
law 12698
subst 12687 12689 12684 12697 12699
refl 12682
law 12701
subst 12686 12682 12684 12700 12702
= 12446 193
spec 12560 5 12561
refl 927
law 12706
subst 12704 69 11134 12705 12707
subst 12681 12684 12682 12703 12708
subst 12681 12682 12450 12683 12709
refl 928
law 12711
subst 12680 927 12450 12710 12712
subst 12449 12641 12452 12678 12713
subst 12449 12452 12445 12640 12714
subst 12448 928 12445 12715 12712
+ 12444 51
+ 11110 11112
+ 12459 12718
+ 12719 51
= 12720 1
+ 51 12443
+ 12441 12722
+ 12459 341
+ 51 12468
= 12724 12725
* 17 11139
+ 12727 8
+ 12727 1
+ 5 12729
= 12728 12730
all 12731
spec 34 12441 1810
spec 12732 51 12733
spec 12726 12443 12734
+ 12443 51
+ 12441 12736
+ 12718 51
+ 12459 12738
= 12739 12468
= 12738 1
+ 12442 12450
+ 11110 341
= 12743 12485
spec 12477 51 12478
spec 12744 11134 12745
+ 12442 12682
+ 11110 12685
= 12748 12470
refl 12747
law 12750
subst 12749 12682 12450 12683 12751
+ 12718 1
+ 11110 12502
= 12753 12754
+ 4592 5
+ 12756 1
= 12757 12473
all 12758
spec 23 12442 1810
spec 12759 11134 12760
spec 12755 51 12761
subst 12741 12747 12742 12752 12762
subst 12741 12742 12722 12746 12763
refl 12737
law 12765
subst 12740 12736 12722 12764 12766
+ 12719 1
+ 12459 12753
= 12768 12769
+ 12727 5
+ 12771 1
= 12772 12728
all 12773
spec 23 12441 1810
spec 12774 12443 12775
spec 12770 51 12776
subst 12721 12737 12723 12767 12777
subst 12721 12723 12445 12735 12778
s 12444
= 1 12720
+ 12444 0
s 12782
+ 12719 0
s 12784
= 12785 193
add0 12444
law 12787
refl 12783
law 12789
subst 12786 12782 12444 12788 12790
addS 12444 0
law 12792
subst 12721 12783 12780 12791 12793
refl 12717
law 12795
subst 12781 12717 12780 12794 12796
= 12437 193
= 12436 1
* 1 11134
+ 12800 5
+ 1 12801
* 17 12802
* 5 11112
+ 12804 17
+ 5 12805
* 112 12806
= 12807 1
* 17 12801
+ 70 12809
* 112 12805
+ 148 12811
= 12812 1
+ 12442 12809
+ 11110 12811
= 12815 12470
= 12811 1
* 17 12800
+ 12818 69
* 112 12804
+ 12820 873
= 12821 1
+ 12441 69
+ 12459 873
= 12824 12468
refl 12823
law 12826
subst 12825 69 11134 12705 12827
+ 1 873
= 12821 12829
= 12820 1
* 17 11134
* 1 12832
* 5 11800
= 12834 59
= 11800 1
* 11134 17
spec 12576 17 12577
* 69 17
= 11806 11600
refl 12839
law 12841
subst 12840 69 11134 12705 12842
= 1 11806
* 873 1
* 112 70
= 12845 12846
spec 11363 5 11364
spec 12847 17 12848
subst 12844 12839 12832 12849 12842
subst 12836 12839 12837 12843 12850
subst 12836 12837 12440 12838 12851
refl 12833
law 12853
subst 12835 12832 12440 12852 12854
* 12442 11134
spec 12554 11134 12555
* 70 11134
* 148 11112
= 12859 11113
refl 12858
law 12861
subst 12860 70 12442 12562 12862
= 1 12859
spec 12537 11134 12567
subst 12864 12858 12818 12865 12862
subst 12831 12858 12856 12863 12866
subst 12831 12856 12833 12857 12867
subst 12831 12833 12441 12855 12868
refl 12819
law 12870
subst 12830 12818 12441 12869 12871
subst 12822 12823 12457 12828 12872
+ 12804 1
* 112 12874
+ 12820 817
= 12875 12876
spec 11330 12800 11331
spec 12877 5 12878
subst 12817 12819 12457 12873 12879
refl 12814
law 12881
subst 12816 12809 12457 12880 12882
+ 1 12811
= 12812 12884
refl 12810
law 12886
subst 12885 70 12442 12562 12887
subst 12813 12814 12463 12883 12888
spec 11330 1 11331
spec 10548 12801 12890
subst 12808 12810 12463 12889 12891
subst 12808 12463 12444 12480 12892
= 12436 817
= 12435 1
+ 12801 1
+ 12805 5
= 12897 1
+ 12800 13
+ 12804 8
+ 5 12874
= 12900 12901
* 17 11136
+ 12903 8
+ 12903 1
+ 5 12905
= 12904 12906
all 12907
spec 34 12800 1810
spec 12908 1 12909
spec 12902 5 12910
+ 12800 8
+ 12804 18
= 12913 12874
refl 12912
law 12915
subst 12914 8 13 10709 12916
+ 12805 1
+ 12804 25
= 12918 12919
+ 12903 5
+ 12921 1
= 12922 12904
all 12923
spec 23 12800 1810
spec 12924 5 12925
spec 12920 1 12926
subst 12898 12912 12899 12917 12927
subst 12898 12899 12802 12911 12928
= 12435 13
= 12434 1
* 5 12451
* 17 12454
= 12933 1
+ 5 12800
spec 9863 12800 9864
* 5 12442
+ 10533 12937
* 17 11110
+ 3263 12939
= 12940 1
+ 5 12937
+ 17 12939
= 12943 25
= 12939 1
* 64 17
spec 11433 17 11434
* 59 17
* 69 112
= 12949 11600
refl 12948
law 12951
subst 12950 59 64 12530 12952
= 1 12949
spec 84 17 12540
subst 12954 12948 12937 12955 12952
subst 12945 12948 12946 12953 12956
subst 12945 12946 12800 12947 12957
refl 12942
law 12959
subst 12944 12937 12800 12958 12960
+ 1 12939
= 12940 12962
refl 12938
law 12964
subst 12963 10533 5 10558 12965
subst 12941 12942 12935 12961 12966
spec 10565 12442 10566
subst 12934 12938 12935 12967 12968
subst 12934 12935 12801 12936 12969
= 12434 70
refl 923
law 12972
subst 12971 922 12451 12675 12973
subst 12931 12932 12801 12970 12974
refl 924
law 12976
subst 12930 923 12801 12975 12977
subst 12895 12896 12802 12929 12978
refl 925
law 12980
subst 12894 924 12802 12979 12981
subst 12799 12803 12444 12893 12982
refl 926
law 12984
subst 12798 925 12444 12983 12985
subst 12438 12780 12717 12797 12986
subst 12438 12717 12445 12779 12987
subst 12438 12445 928 12716 12988
gen 12989
gen 12990
gen 12991
mp 932 12432 12992
intro 12993
* 8950 5
* 6746 1
s 12996
= 12995 12997
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
= 58 225
imp 13005 89
all 13006
spec 9283 193 1810
spec 490 1 1810
mp 490 13008 13009
= 113 127
imp 13011 89
all 13012
imp 13013 89
imp 1064 186
imp 9099 13015
spec 12083 17 12084
spec 13016 112 13017
+ 193 5
= 13019 17
spec 941 5 1810
+ 6 17
= 13022 1
+ 51 13
+ 168 5
= 1 13025
= 13025 1
+ 51 17
+ 13028 5
= 13029 1
+ 51 18
= 13031 341
refl 3491
law 13033
subst 13032 8 13 10709 13034
+ 13028 1
+ 51 25
= 13036 13037
spec 3493 5 3494
spec 13038 1 13039
subst 13030 3491 13024 13035 13040
= 13025 13
= 168 1
+ 5 51
spec 9863 51 9864
+ 17 51
= 1 13046
= 13046 1
+ 5 0
s 13049
+ 17 0
s 13051
= 13052 193
add0 5
law 13054
refl 13050
law 13056
subst 13053 13049 5 13055 13057
addS 5 0
law 13059
subst 13048 13050 6 13058 13060
refl 13044
law 13062
subst 13047 13044 6 13061 13063
subst 13043 13044 3489 13045 13064
refl 7
law 13066
subst 13042 6 3489 13065 13067
subst 13027 3490 13024 13041 13068
subst 13026 7 13024 13069 13067
+ 341 5
spec 3493 1 3494
spec 3492 5 13072
= 13022 42
= 6 1
spec 15 1 1810
spec 14 51 13076
= 1 13044
= 13044 1
s 5948
= 13050 193
add0 1
law 13082
refl 13080
law 13084
subst 13081 5948 1 13083 13085
addS 1 0
law 13087
subst 13079 13080 193 13086 13088
refl 1929
law 13090
subst 13078 1929 193 13089 13091
subst 13075 1929 341 13077 13092
refl 13019
law 13094
subst 13074 193 341 13093 13095
subst 13023 13071 13024 13073 13096
subst 13023 13024 7 13070 13097
subst 13023 7 17 1810 13098
mp 13020 13021 13099
intro 13100
mp 943 13018 13101
mp 13014 13102 1810
mp 9885 13010 13103
* 9441 5
s 12355
= 13105 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
* 8950 1
* 8949 8949
* 8949 13115
s 13116
= 13114 13117
imp 13118 89
all 13119
= 341 8949
imp 13121 89
all 13122
imp 13123 89
spec 871 900 1810
= 341 231
imp 13126 89
all 13127
imp 13128 89
imp 808 13129
imp 10062 13130
spec 815 168 1810
spec 13131 225 13132
mp 6173 13133 6202
mp 9330 13134 1810
mp 13124 13125 13135
* 226 655
s 13137
* 13138 5
s 12340
= 13139 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
* 223 17
* 223 9440
* 13148 13149
+ 13150 5
* 9441 13151
= 13152 13106
imp 13153 89
all 13154
imp 13155 89
* 246 8949
* 1822 13157
+ 13158 1
spec 13145 13159 1810
* 8950 13159
* 6746 13158
s 13162
= 13161 13163
spec 13154 13158 1810
= 13152 1
* 8950 13158
+ 13167 13114
* 9441 13150
+ 13169 13105
= 13170 1
+ 13167 13117
* 9440 9440
* 9440 13173
s 13174
+ 13169 13175
= 13176 1
* 1017 13158
s 13178
+ 13167 13179
* 7371 13150
s 13181
+ 13169 13182
= 13183 1
+ 8950 1017
* 13185 13158
s 13186
+ 9441 7371
* 13188 13150
s 13189
* 1 13150
s 13191
= 13190 13192
= 1 6800
= 6800 1
+ 246 168
* 13196 567
s 13197
+ 223 246
* 13199 515
s 13200
= 13201 1
+ 8949 1017
s 13203
= 1 13188
+ 9441 1
+ 9440 1
s 13207
= 13206 13208
spec 11 8949 1810
spec 13209 1017 13210
refl 13185
law 13212
subst 13205 13185 13204 13211 13213
= 13201 193
* 13199 1
+ 234 251
= 13216 13217
+ 226 5
* 13219 1
* 226 1
+ 13221 59
= 13220 13222
all 13223
spec 80 246 1810
spec 13224 168 13225
spec 13218 567 13226
refl 13198
law 13228
subst 13215 13197 13203 13227 13229
subst 13202 13204 13185 13214 13230
* 1 515
s 13232
= 6800 13233
+ 246 17
s 13235
= 1 13199
addS 246 17
law 13238
refl 13196
law 13240
subst 13237 13196 13236 13239 13241
= 226 193
+ 223 112
= 1 13244
refl 13235
law 13246
subst 13245 13235 127 1810 13247
refl 223
law 13249
subst 13243 127 13235 13248 13250
subst 3316 13236 13196 13242 13251
refl 6746
law 13253
subst 13234 223 13196 13252 13254
subst 13195 13198 13185 13231 13255
subst 13194 6746 13185 13256 13254
refl 13187
law 13258
subst 13193 13185 6746 13257 13259
+ 13167 13178
s 13261
+ 13169 13181
s 13263
= 13264 193
= 1 13189
* 13188 1
* 9441 1
* 7371 1
+ 13268 13269
= 13267 13270
+ 13138 5
* 13272 1
* 13138 1
+ 13274 59
= 13273 13275
all 13276
spec 80 8950 1810
spec 13277 1017 13278
spec 13271 13158 13279
refl 13186
law 13281
subst 13266 13186 13261 13280 13282
refl 13262
law 13284
subst 13265 13261 13186 13283 13285
addS 13167 13178
law 13287
subst 13184 13262 13187 13286 13288
subst 13184 13187 13163 13260 13289
+ 13169 193
= 13176 13291
= 1 13181
= 13181 1
* 168 1822
* 567 13157
* 13295 13296
* 515 13149
* 1 13298
= 13299 13174
* 246 13148
= 1 13301
= 13301 1
* 168 5
* 246 13304
* 246 17
* 223 13306
= 13307 234
refl 13305
law 13309
subst 13308 13304 567 1810 13310
+ 12804 11110
+ 11134 13312
+ 5 13313
= 1 13307
= 13307 1
+ 5 11134
* 4434 13317
* 3317 11117
= 13319 1
+ 13317 13312
+ 11117 1
+ 17 12502
= 13322 13323
spec 10447 11134 10448
spec 13324 13312 13325
* 51 13317
* 112 13317
+ 13327 13328
* 51 11117
* 127 11117
+ 13330 13331
= 13332 1
+ 13317 13328
+ 11117 13331
= 13335 13322
= 13331 1
+ 11110 12804
+ 1 4592
= 12474 13339
spec 15 11110 1810
spec 13340 12804 13341
* 112 11134
+ 148 13343
* 127 11112
+ 146 13345
= 13346 1
+ 11110 13343
+ 4592 13345
= 13349 12474
= 13345 1
* 5 873
* 17 1592
= 13353 70
refl 13352
law 13355
subst 13354 873 11112 11505 13356
* 11110 17
* 4592 1
* 17 3240
= 13359 13360
spec 12538 112 12539
spec 13361 17 13362
* 148 17
* 146 112
= 13365 11600
refl 13364
law 13367
subst 13366 148 11110 11841 13368
= 1 13365
* 146 1
* 127 70
= 13371 13372
spec 11816 5 11817
spec 13373 17 13374
subst 13370 13364 13343 13375 13368
subst 13351 13364 13358 13369 13376
subst 13351 13358 13352 13363 13377
subst 13351 13352 12804 13357 13378
refl 13348
law 13380
subst 13350 13343 12804 13379 13381
+ 1 13345
= 13346 13383
refl 13344
law 13385
subst 13384 148 11110 11841 13386
subst 13347 13348 13338 13382 13387
* 127 25
+ 146 3240
= 13389 13390
all 4721
spec 74 112 1810
spec 13392 5 13393
spec 13391 11134 13394
subst 13337 13344 13338 13388 13395
subst 13337 13338 13312 13342 13396
refl 13334
law 13398
subst 13336 13328 13312 13397 13399
+ 1 13331
= 13332 13401
= 13330 1
* 51 11134
+ 342 13404
+ 6651 11886
= 13406 1
+ 5 13404
+ 17 11886
= 13409 25
spec 56 11134 1810
refl 13408
law 13412
subst 13410 13404 11134 13411 13413
+ 1 11886
= 13406 13415
refl 13405
law 13417
subst 13416 342 5 11900 13418
subst 13407 13408 13317 13414 13419
spec 11907 11134 11908
subst 13403 13405 13317 13420 13421
refl 13329
law 13423
subst 13402 13327 13317 13422 13424
subst 13333 13334 13321 13400 13425
spec 12002 13317 12003
subst 13320 13329 13321 13426 13427
subst 13320 13321 13314 13326 13428
* 4434 13304
* 3317 13306
= 13431 12000
= 13306 1
* 13028 5
* 4434 17
= 13435 1
+ 342 69
+ 6651 873
= 13438 1
+ 5 69
+ 17 873
= 13441 25
refl 13440
law 13443
subst 13442 69 11134 12705 13444
= 13438 12829
refl 13437
law 13447
subst 13446 342 5 11900 13448
subst 13439 13440 13317 13445 13449
= 11981 11984
spec 6004 17 6005
spec 13451 5 13452
subst 13436 13437 13317 13450 13453
= 13306 12442
= 246 1
spec 8910 51 8911
= 1 4459
= 4459 1
= 4464 193
add0 17
law 13461
refl 13052
law 13463
subst 13460 13051 17 13462 13464
addS 17 0
law 13466
subst 13459 13052 168 13465 13467
refl 13046
law 13469
subst 13458 13046 168 13468 13470
subst 13456 13046 13028 13457 13471
refl 13304
law 13473
subst 13455 168 13028 13472 13474
subst 13433 13434 13317 13454 13475
refl 13430
law 13477
subst 13432 13304 13317 13476 13478
* 1 13306
= 13307 13480
subst 13481 246 4434 4477 13310
subst 13316 13430 13318 13479 13482
subst 13316 13318 13314 13429 13483
subst 13315 13305 13314 13484 13310
+ 5 11110
* 13028 13486
+ 17 4592
* 4434 13488
= 13489 1
+ 11134 12804
+ 13486 13491
+ 11112 12903
+ 13488 13493
= 13494 1
+ 11110 13491
+ 5 13496
+ 4592 13493
+ 17 13498
= 13499 25
= 13498 1
+ 11134 13338
+ 4592 12903
+ 11112 13503
= 13504 12502
refl 13502
law 13506
subst 13505 13338 13312 13342 13507
+ 4592 12502
+ 11112 12474
= 13509 13510
+ 4604 8
+ 5 4634
= 13512 13513
all 13514
spec 34 11110 1810
spec 13515 11134 13516
spec 13511 12804 13517
subst 13501 13502 13313 13508 13518
refl 13497
law 13520
subst 13500 13496 13313 13519 13521
+ 13488 1
+ 17 12474
= 13523 13524
spec 10447 11110 10448
spec 13525 13491 13526
subst 13495 13497 13314 13522 13527
* 51 13486
* 17 13486
+ 13529 13530
* 51 13488
* 112 13488
+ 13532 13533
= 13534 1
+ 13486 13530
+ 13488 13533
= 13537 13523
= 13533 1
+ 69 12939
* 112 4592
+ 873 13541
= 13542 1
+ 11134 12939
+ 11112 13541
= 13545 12502
= 13541 1
* 11134 112
spec 12576 112 12577
* 873 127
= 13550 4590
refl 12949
law 13552
subst 13551 69 11134 12705 13553
= 1 13550
spec 12847 112 12848
subst 13555 12949 12939 13556 13553
subst 13547 12949 13548 13554 13557
subst 13547 13548 12804 13549 13558
refl 13544
law 13560
subst 13546 12939 12804 13559 13561
+ 1 13541
= 13542 13563
refl 13540
law 13565
subst 13564 69 11134 12705 13566
subst 13543 13544 13491 13562 13567
* 112 25
+ 873 817
= 13569 13570
spec 11330 5 11331
spec 13571 11110 13572
subst 13539 13540 13491 13568 13573
refl 13536
law 13575
subst 13538 13530 13491 13574 13576
+ 1 13533
= 13534 13578
= 13532 1
+ 342 12612
* 51 4592
+ 6651 13582
= 13583 1
+ 5 12612
+ 17 13582
= 13586 25
spec 56 11110 1810
refl 13585
law 13589
subst 13587 12612 11110 13588 13590
+ 1 13582
= 13583 13592
refl 13581
law 13594
subst 13593 342 5 11900 13595
subst 13584 13585 13486 13591 13596
spec 11907 11110 11908
subst 13580 13581 13486 13597 13598
refl 13531
law 13600
subst 13579 13529 13486 13599 13601
subst 13535 13536 13492 13577 13602
spec 13451 13486 13452
subst 13490 13531 13492 13603 13604
subst 13490 13492 13314 13528 13605
* 13028 1822
* 4434 13148
= 13608 11981
= 13148 1
* 4434 5
* 3317 17
= 13612 1
+ 342 148
+ 6651 146
= 13615 1
+ 5 148
+ 17 146
= 13618 25
refl 13617
law 13620
subst 13619 148 11110 11841 13621
+ 1 146
= 13615 13623
refl 13614
law 13625
subst 13624 342 5 11900 13626
subst 13616 13617 13486 13622 13627
spec 12002 5 12003
subst 13613 13614 13486 13628 13629
= 13148 12442
refl 1822
law 13632
subst 13631 246 4434 4477 13633
subst 13610 13611 13486 13630 13634
refl 13607
law 13636
subst 13609 1822 13486 13635 13637
* 1 13148
= 13301 13639
refl 13295
law 13641
subst 13640 168 13028 13472 13642
subst 13303 13607 13487 13638 13643
subst 13303 13487 13314 13606 13644
subst 13303 13314 13305 13485 13645
subst 13303 13305 8949 13311 13646
subst 13302 13295 8949 13647 13642
* 9440 1
= 13649 13174
= 1 13298
= 13298 1
* 567 246
* 13653 8949
* 515 223
* 13655 9440
* 1 9440
= 13656 13657
= 4905 13232
spec 66 567 1810
spec 13659 246 13660
refl 13654
law 13662
subst 13658 13653 8949 13661 13663
= 1 13656
* 13655 1
* 515 234
= 13666 13667
* 655 5
* 13669 1
* 655 59
= 13670 13671
all 13672
spec 86 567 1810
spec 13673 246 13674
spec 13668 8949 13675
subst 13665 13654 13296 13676 13663
subst 13652 13654 13115 13664 13677
refl 13296
law 13679
subst 13651 13296 13115 13678 13680
refl 13116
law 13682
subst 13650 13115 13296 13681 13683
subst 13300 8949 13295 13648 13684
* 13148 1
* 7371 13686
* 13301 4905
= 13687 13688
* 7390 59
* 655 1
* 231 13691
= 13690 13692
all 13693
* 6517 59
* 664 70
= 13695 13696
all 13697
all 13698
spec 879 168 1810
spec 13699 567 13700
spec 13694 1822 13701
spec 13689 13157 13702
subst 13294 13297 13116 13685 13703
refl 13178
law 13705
subst 13293 13178 13116 13704 13706
refl 13172
law 13708
subst 13292 13116 13178 13707 13709
subst 13177 13180 13163 13290 13710
+ 13169 1
= 13170 13712
refl 13168
law 13714
subst 13713 13114 13117 1810 13715
subst 13171 13172 13163 13711 13716
+ 13150 1
* 9441 13718
+ 13169 13268
= 13719 13720
* 13138 8
+ 13139 13274
= 13722 13723
all 13724
spec 74 8950 1810
spec 13725 13158 13726
spec 13721 1 13727
subst 13166 13168 13163 13717 13728
mp 13164 13165 13729
intro 13730
mp 13156 13160 13731
intro 13732
mp 13147 1810 13733
intro 13734
gen 13735
mp 13120 13136 13736
intro 13737
dne 13738
mp 13113 1810 13739
intro 13740
gen 13741
mp 13007 13104 13742
intro 13743
dne 13744
mp 13004 1810 13745
intro 13746
gen 13747
mp 218 1810 13748
intro 13749
dne 13750
intro 13751
intro 13752
intro 13753
intro 13754
gen 13755
gen 13756
gen 13757
gen 13758
mp 921 12994 13759
intro 13760
* 1592 69
= 13762 1
* 112 83
* 112 69
* 127 13765
= 13766 1
* 112 11432
* 146 148
= 1 13769
spec 13373 70 13374
refl 875
law 13772
subst 13770 875 13768 13771 13773
= 13766 3240
= 13765 1
* 17 148
= 1 13777
= 13777 1
= 13777 70
refl 11432
law 13781
subst 13780 70 12442 12562 13782
subst 13779 12937 12800 12958 13783
subst 13778 11432 12800 13784 13782
* 17 64
= 13343 1
* 1 69
= 13352 59
refl 13788
law 13790
subst 13789 69 11134 12705 13791
* 12442 5
spec 12554 5 12555
* 70 5
= 13364 12442
refl 13795
law 13797
subst 13796 70 12442 12562 13798
= 1 13364
spec 12537 5 12567
subst 13800 13795 13786 13801 13798
subst 13787 13795 13793 13799 13802
subst 13787 13793 13788 13794 13803
subst 13787 13788 12800 13792 13804
= 13765 817
refl 83
law 13807
subst 13806 59 64 12530 13808
subst 13776 13786 12800 13805 13809
subst 13776 12800 11432 13785 13810
refl 13764
law 13812
subst 13775 83 11432 13811 13813
subst 13767 13768 875 13774 13814
spec 11815 59 11818
subst 13763 13764 875 13815 13816
gen 13817
gen 13818
gen 13819
gen 13820
mp 880 13761 13821
intro 13822
spec 862 1 1810
mp 808 13824 1810
* 168 1
* 17 12439
s 13827
= 13826 13828
imp 13829 89
all 13830
imp 13831 89
s 59
* 6 13833
= 13834 866
spec 13830 13833 1810
s 64
* 193 13837
* 1 1
* 1 13839
s 13840
= 13838 13841
subst 3243 5 193 1810 3247
* 6 5
s 13844
* 7865 13845
= 13846 1
+ 13839 13840
+ 13839 13848
+ 13839 13849
+ 1 13850
+ 1 13851
+ 1 13852
+ 51 13853
+ 51 13854
* 193 193
* 193 13856
s 13857
* 6 6
* 6 13859
s 13860
= 1 13861
= 13861 1
+ 13854 51
+ 864 865
+ 864 13865
+ 864 13866
+ 5 13867
+ 5 13868
+ 5 13869
+ 51 13870
+ 13871 51
= 13872 1
+ 13853 51
+ 51 13874
+ 13870 51
+ 51 13876
= 13877 341
= 13876 1
+ 51 13852
+ 1 13880
spec 11937 13852 11939
+ 13852 51
+ 1 13883
+ 13869 51
+ 5 13885
= 13886 8
= 13885 1
+ 51 13851
+ 1 13889
spec 11937 13851 11939
+ 13851 51
+ 1 13892
+ 13868 51
+ 5 13894
= 13895 8
= 13894 1
+ 51 13850
+ 1 13898
spec 11937 13850 11939
+ 13850 51
+ 1 13901
+ 13867 51
+ 5 13903
= 13904 8
= 13903 1
+ 51 13849
+ 13839 13907
+ 864 341
+ 864 1
+ 51 13910
= 13909 13911
+ 12439 8
+ 12439 1
+ 5 13914
= 13913 13915
all 13916
spec 34 13839 1810
spec 13917 51 13918
spec 13912 13849 13919
+ 13849 51
+ 13839 13921
+ 13866 51
+ 864 13923
= 13924 13910
= 13923 1
+ 51 13848
+ 13839 13927
spec 13912 13848 13919
+ 13848 51
+ 13839 13930
+ 13865 51
+ 864 13932
= 13933 13910
= 13932 1
+ 51 13840
+ 13839 13936
spec 13912 13840 13919
+ 13840 51
+ 13839 13939
+ 865 51
+ 864 13941
= 13942 13910
+ 865 1
+ 1 865
= 13944 13945
spec 15 13840 1810
spec 13946 51 13947
refl 13940
law 13949
subst 13943 13939 13936 13948 13950
+ 13865 1
+ 864 13944
= 13952 13953
+ 12439 5
+ 13955 1
= 13956 13913
all 13957
spec 23 13839 1810
spec 13958 13840 13959
spec 13954 51 13960
subst 13935 13940 13937 13951 13961
subst 13935 13937 13927 13938 13962
refl 13931
law 13964
subst 13934 13930 13927 13963 13965
+ 13866 1
+ 864 13952
= 13967 13968
spec 13958 13848 13959
spec 13969 51 13970
subst 13926 13931 13928 13966 13971
subst 13926 13928 13907 13929 13972
refl 13922
law 13974
subst 13925 13921 13907 13973 13975
+ 13867 1
+ 864 13967
= 13977 13978
spec 13958 13849 13959
spec 13979 51 13980
subst 13906 13922 13908 13976 13981
subst 13906 13908 13898 13920 13982
refl 13902
law 13984
subst 13905 13901 13898 13983 13985
+ 13868 1
+ 5 13977
= 13987 13988
spec 22 13850 10483
spec 13989 51 13990
subst 13897 13902 13899 13986 13991
subst 13897 13899 13889 13900 13992
refl 13893
law 13994
subst 13896 13892 13889 13993 13995
+ 13869 1
+ 5 13987
= 13997 13998
spec 22 13851 10483
spec 13999 51 14000
subst 13888 13893 13890 13996 14001
subst 13888 13890 13880 13891 14002
refl 13884
law 14004
subst 13887 13883 13880 14003 14005
+ 13870 1
+ 5 13997
= 14007 14008
spec 22 13852 10483
spec 14009 51 14010
subst 13879 13884 13881 14006 14011
subst 13879 13881 13854 13882 14012
refl 13875
law 14014
subst 13878 13874 13854 14013 14015
+ 13871 1
+ 51 14007
= 14017 14018
spec 3493 13853 3494
spec 14019 51 14020
subst 13873 13875 13855 14016 14021
s 13854
= 1 13872
+ 13854 0
s 14025
+ 13871 0
s 14027
= 14028 193
add0 13854
law 14030
refl 14026
law 14032
subst 14029 14025 13854 14031 14033
addS 13854 0
law 14035
subst 13873 14026 14023 14034 14036
refl 13864
law 14038
subst 14024 13864 14023 14037 14039
= 13861 193
= 13860 1
+ 1 13839
+ 1 14043
+ 51 14044
* 341 14045
+ 5 864
+ 5 14047
+ 51 14048
* 3489 14049
= 14050 1
+ 1 13849
+ 14045 14052
+ 5 13866
+ 14049 14054
= 14055 1
+ 14044 14052
+ 51 14057
+ 14048 14054
+ 51 14059
= 14060 341
= 14059 1
+ 14043 14052
+ 1 14063
+ 14047 14054
+ 5 14065
= 14066 8
= 14065 1
+ 13839 14052
+ 1 14069
+ 864 14054
+ 5 14071
= 14072 8
+ 864 8
+ 5 13910
= 14074 14075
spec 13917 1 13918
spec 14076 13849 14077
refl 14070
law 14079
subst 14073 14069 13851 14078 14080
+ 14047 1
= 14082 14075
spec 22 13839 10483
spec 14083 14052 14084
subst 14068 14070 13852 14081 14085
refl 14064
law 14087
subst 14067 14063 13852 14086 14088
+ 14048 1
+ 5 14082
= 14090 14091
spec 22 14043 10483
spec 14092 14052 14093
subst 14062 14064 13853 14089 14094
refl 14058
law 14096
subst 14061 14057 13853 14095 14097
+ 14049 1
+ 51 14090
= 14099 14100
spec 3493 14044 3494
spec 14101 14052 14102
subst 14056 14058 13854 14098 14103
* 51 14045
* 1 14045
+ 14105 14106
* 51 14049
* 5 14049
+ 14108 14109
= 14110 1
+ 14045 14106
+ 14049 14109
= 14113 14099
= 14109 1
* 1 14044
+ 52 14116
* 5 14048
+ 10533 14118
= 14119 1
+ 1 14116
+ 5 14118
= 14122 8
= 14118 1
* 1 14043
+ 13839 14125
* 5 14047
+ 864 14127
= 14128 13910
* 5 8
+ 864 59
= 14130 14131
spec 73 1 10586
spec 14132 13839 14133
refl 14126
law 14135
subst 14129 14125 13848 14134 14136
spec 14132 14043 14133
subst 14124 14126 13849 14137 14138
refl 14121
law 14140
subst 14123 14116 13849 14139 14141
+ 1 14118
= 14119 14143
refl 14117
law 14145
subst 14144 52 1 10594 14146
subst 14120 14121 14052 14142 14147
spec 10601 14044 10602
subst 14115 14117 14052 14148 14149
refl 14112
law 14151
subst 14114 14106 14052 14150 14152
+ 1 14109
= 14110 14154
= 14108 1
* 51 14044
+ 5814 14157
* 51 14048
+ 5814 14159
= 14160 1
+ 51 14157
+ 51 14159
= 14163 341
= 14159 1
* 51 14043
+ 55 14166
* 51 14047
+ 342 14168
= 14169 1
+ 1 14166
+ 5 14168
= 14172 8
= 14168 1
* 51 13839
+ 55 14175
* 51 864
+ 342 14177
= 14178 1
+ 1 14175
+ 5 14177
= 14181 8
spec 56 13839 1810
refl 14180
law 14184
subst 14182 14175 13839 14183 14185
+ 1 14177
= 14178 14187
refl 14176
law 14189
subst 14188 55 1 11041 14190
subst 14179 14180 14043 14186 14191
spec 5984 1 5985
spec 5983 13839 14193
subst 14174 14176 14043 14192 14194
refl 14171
law 14196
subst 14173 14166 14043 14195 14197
+ 1 14168
= 14169 14199
refl 14167
law 14201
subst 14200 55 1 11041 14202
subst 14170 14171 14044 14198 14203
spec 5983 14043 14193
subst 14165 14167 14044 14204 14205
refl 14162
law 14207
subst 14164 14157 14044 14206 14208
+ 1 14159
= 14160 14210
refl 14158
law 14212
subst 14211 5814 51 5927 14213
subst 14161 14162 14045 14209 14214
spec 5980 14044 5986
subst 14156 14158 14045 14215 14216
refl 14107
law 14218
subst 14155 14105 14045 14217 14219
subst 14111 14112 14053 14153 14220
spec 6004 1 6005
spec 6003 14045 14222
subst 14051 14107 14053 14221 14223
subst 14051 14053 13854 14104 14224
* 341 13856
* 3489 13859
= 14227 6001
= 13859 1
* 341 341
* 3489 3489
= 14231 1
+ 341 14043
spec 3492 14043 13072
* 1 341
+ 5978 14235
* 51 3489
* 5 3489
+ 14237 14238
= 14239 1
+ 341 14235
+ 3489 14238
= 14242 3490
= 14238 1
+ 52 13839
+ 10533 864
+ 1 864
= 14246 14247
refl 14245
law 14249
subst 14248 52 1 10594 14250
spec 10601 1 10602
subst 14244 14245 14043 14251 14252
refl 14241
law 14254
subst 14243 14235 14043 14253 14255
+ 1 14238
= 14239 14257
= 14237 1
+ 5814 342
= 14260 1
+ 51 55
+ 51 342
= 14263 341
refl 14262
law 14265
subst 14264 55 1 11041 14266
+ 1 342
= 14260 14268
refl 5979
law 14270
subst 14269 5814 51 5927 14271
subst 14261 14262 341 14267 14272
spec 5980 1 5986
subst 14259 5979 341 14273 14274
refl 14236
law 14276
subst 14258 5978 341 14275 14277
subst 14240 14241 14233 14256 14278
spec 6003 341 14222
subst 14232 14236 14233 14279 14280
subst 14232 14233 14045 14234 14281
* 341 193
* 3489 6
= 14284 6001
refl 14283
law 14286
subst 14285 193 341 13093 14287
* 1 6
= 13859 14289
refl 13856
law 14291
subst 14290 193 341 13093 14292
subst 14229 14283 14230 14288 14293
subst 14229 14230 14045 14282 14294
refl 14226
law 14296
subst 14228 13856 14045 14295 14297
* 1 13859
= 13860 14299
refl 13857
law 14301
subst 14300 193 341 13093 14302
subst 14042 14226 14046 14298 14303
subst 14042 14046 13854 14225 14304
refl 13858
law 14306
subst 14041 13857 13854 14305 14307
subst 13863 14023 13864 14040 14308
subst 13863 13864 13855 14022 14309
subst 13862 13858 13855 14310 14307
+ 51 14043
* 5955 14312
+ 51 3489
+ 51 14047
* 14314 14315
= 14316 1
+ 1 14052
+ 51 14318
+ 14312 14319
+ 5 14054
+ 51 14321
+ 14315 14322
= 14323 1
+ 14043 14319
+ 51 14325
+ 14047 14322
+ 51 14327
= 14328 341
= 14327 1
+ 13839 14319
+ 1 14331
+ 864 14322
+ 5 14333
= 14334 8
= 14333 1
+ 13839 14318
+ 51 14337
+ 864 14321
+ 51 14339
= 14340 341
= 14339 1
spec 14076 14052 14077
subst 14342 14070 13852 14081 14343
refl 14338
law 14345
subst 14341 14337 13852 14344 14346
spec 13912 14318 13919
subst 14336 14338 13880 14347 14348
refl 14332
law 14350
subst 14335 14331 13880 14349 14351
spec 14083 14319 14084
subst 14330 14332 13881 14352 14353
subst 14330 13881 13854 13882 14354
refl 14326
law 14356
subst 14329 14325 13854 14355 14357
+ 14315 1
+ 51 14082
= 14359 14360
spec 3493 14043 3494
spec 14361 14319 14362
subst 14324 14326 13855 14358 14363
* 51 14312
* 341 14312
+ 14365 14366
* 51 14315
* 3489 14315
+ 14368 14369
= 14370 1
+ 14312 14366
+ 14315 14369
= 14373 14359
= 14369 1
+ 1 13848
+ 14312 14376
+ 5 13865
+ 14315 14378
= 14379 1
+ 14043 14376
+ 51 14381
+ 14047 14378
+ 51 14383
= 14384 341
= 14383 1
+ 13839 14376
+ 1 14387
+ 864 14378
+ 5 14389
= 14390 8
spec 14076 13848 14077
refl 14388
law 14393
subst 14391 14387 14052 14392 14394
spec 14083 14376 14084
subst 14386 14388 14318 14395 14396
refl 14382
law 14398
subst 14385 14381 14318 14397 14399
spec 14361 14376 14362
subst 14380 14382 14319 14400 14401
* 1 14312
+ 14365 14403
* 5 14315
+ 14368 14405
= 14406 1
+ 14312 14403
+ 14315 14405
= 14409 14359
= 14405 1
+ 52 14125
+ 10533 14127
= 14413 1
+ 1 14125
+ 5 14127
= 14416 8
refl 14415
law 14418
subst 14417 14125 13848 14134 14419
+ 1 14127
= 14413 14421
refl 14412
law 14423
subst 14422 52 1 10594 14424
subst 14414 14415 14376 14420 14425
spec 10601 14043 10602
subst 14411 14412 14376 14426 14427
refl 14408
law 14429
subst 14410 14403 14376 14428 14430
+ 1 14405
= 14406 14432
= 14368 1
+ 5814 14166
+ 5814 14168
= 14436 1
+ 51 14166
+ 51 14168
= 14439 341
refl 14438
law 14441
subst 14440 14166 14043 14195 14442
= 14436 14199
refl 14435
law 14445
subst 14444 5814 51 5927 14446
subst 14437 14438 14312 14443 14447
spec 5980 14043 5986
subst 14434 14435 14312 14448 14449
refl 14404
law 14451
subst 14433 14365 14312 14450 14452
subst 14407 14408 14377 14431 14453
spec 6003 14312 14222
subst 14375 14404 14377 14454 14455
subst 14375 14377 14319 14402 14456
refl 14372
law 14458
subst 14374 14366 14319 14457 14459
+ 1 14369
= 14370 14461
refl 14367
law 14463
subst 14462 14365 14312 14450 14464
subst 14371 14372 14320 14460 14465
* 14314 1
+ 55 6001
= 14467 14468
spec 6004 341 6005
spec 14469 14312 14470
subst 14317 14367 14320 14466 14471
subst 14317 14320 13855 14364 14472
* 193 1
s 14474
* 5955 14475
* 14314 13845
= 14477 14467
= 13845 1
+ 14043 51
+ 14047 51
= 14481 1
+ 51 13839
+ 1 14483
spec 11937 13839 11939
+ 13839 51
+ 1 14486
+ 864 51
+ 5 14488
= 14489 8
= 13910 14247
spec 15 13839 1810
spec 14491 51 14492
refl 14487
law 14494
subst 14490 14486 14483 14493 14495
spec 14083 51 14084
subst 14482 14487 14484 14496 14497
subst 14482 14484 14312 14485 14498
s 14043
= 1 14481
+ 14043 0
s 14502
+ 14047 0
s 14504
= 14505 193
add0 14043
law 14507
refl 14503
law 14509
subst 14506 14502 14043 14508 14510
addS 14043 0
law 14512
subst 14482 14503 14500 14511 14513
refl 14480
law 14515
subst 14501 14480 14500 14514 14516
= 13845 193
= 13844 1
* 341 1
* 3489 5
= 14521 1
+ 55 13839
+ 342 864
= 14524 14247
refl 14523
law 14526
subst 14525 55 1 11041 14527
spec 6003 1 14222
subst 14522 14523 14043 14528 14529
= 13844 64
refl 14474
law 14532
subst 14531 193 341 13093 14533
subst 14519 14520 14043 14530 14534
refl 14475
law 14536
subst 14518 14474 14043 14535 14537
subst 14479 14500 14480 14517 14538
subst 14479 14480 14312 14499 14539
refl 14476
law 14541
subst 14478 14475 14312 14540 14542
* 1 13845
= 13846 14544
s 193
= 7865 1
+ 341 51
+ 3489 51
= 14549 1
+ 51 1929
+ 51 13044
= 14552 341
refl 14551
law 14554
subst 14553 1929 341 13077 14555
spec 3492 51 13072
subst 14550 14551 5955 14556 14557
s 341
= 1 14549
+ 341 0
s 14561
+ 3489 0
s 14563
= 14564 193
add0 341
law 14566
refl 14562
law 14568
subst 14565 14561 341 14567 14569
addS 341 0
law 14571
subst 14550 14562 14559 14570 14572
refl 14548
law 14574
subst 14560 14548 14559 14573 14575
= 7865 193
refl 14546
law 14578
subst 14577 193 341 13093 14579
subst 14547 14559 14548 14576 14580
subst 14547 14548 5955 14558 14581
* 14546 14475
refl 14583
law 14584
subst 14545 14546 5955 14582 14585
subst 13847 14476 14313 14543 14586
subst 13847 14313 13855 14473 14587
subst 13847 13855 13858 14311 14588
subst 13842 193 5 13843 14589
mp 13835 13836 14590
intro 14591
mp 13832 1810 14592
intro 14593
gen 14594
mp 196 13825 14595
intro 14596
dne 14597
intro 14598
gen 14599
mp 872 13823 14600
intro 14601
spec 198 1 1810
= 0 1
imp 14604 89
imp 808 14605
spec 189 0 1810
spec 14606 1 14607
mp 808 14608 1810
subst 3252 1 0 1810 3256
mp 14604 14609 14610
intro 14611
mp 192 14603 14612
intro 14613
gen 14614
mp 863 14602 14615
intro 14616
= 8 246
imp 14618 89
all 14619
imp 14620 89
imp 14621 847
imp 808 14622
all 14623
imp 14624 851
imp 14625 89
imp 14626 89
imp 808 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 859 14632
all 14633
= 8 0
imp 14635 89
all 14636
imp 14637 89
imp 14638 847
imp 808 14639
all 14640
imp 14641 200
imp 14642 89
imp 14643 89
imp 808 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
ind 859
= 59 168
imp 14651 89
all 14652
imp 14653 89
imp 14638 14654
imp 808 14655
all 14656
imp 102 89
imp 14657 14658
imp 14659 89
imp 14660 89
imp 490 14661
imp 14662 89
spec 14647 193 1810
mp 490 1810 13009
= 341 0
imp 14666 89
all 14667
imp 14668 89
spec 181 0 1810
imp 108 808
imp 804 14671
all 14672
spec 125 51 1810
spec 14673 1 14674
spec 14672 0 14675
mp 808 14676 1810
mp 14638 14677 1810
mp 14669 14670 14678
intro 14679
dne 14680
intro 14681
intro 14682
gen 14683
mp 14657 1810 14684
mp 102 14685 9829
intro 14686
mp 14660 14665 14687
intro 14688
mp 14663 14664 14689
intro 14690
mp 14649 14650 14691
= 8 223
imp 14693 89
all 14694
imp 14695 89
imp 14696 847
imp 808 14697
all 14698
imp 1064 89
imp 14699 14700
imp 14701 89
imp 14702 89
imp 808 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
* 5 168
= 341 14709
imp 14710 89
all 14711
imp 14712 89
* 17 246
= 59 14714
imp 14715 89
all 14716
imp 14717 89
imp 14621 14718
imp 808 14719
all 14720
= 113 14709
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 14721 14726
imp 14727 89
imp 14728 89
imp 14713 14729
imp 14730 89
spec 14706 14289 1810
= 341 168
imp 14733 89
all 14734
imp 14735 89
spec 815 1 1810
spec 814 6 14737
mp 808 14738 1810
spec 490 5 1810
mp 14736 14739 14740
mp 14713 1810 14741
= 1 168
imp 14743 89
= 70 112
imp 14745 89
all 14746
imp 14747 89
= 70 148
imp 14749 89
all 14750
imp 14751 89
imp 14748 14752
spec 828 1 1810
spec 827 5 14754
spec 14753 168 14755
imp 888 936
imp 808 14757
spec 14758 1 1810
mp 808 14759 1810
spec 830 17 12321
spec 209 168 12319
mp 14621 14762 1810
mp 14744 14763 1810
mp 263 14761 14764
mp 843 14760 14765
mp 847 14756 14766
mp 14718 1810 14767
intro 14768
= 64 14709
spec 14716 5 1810
= 12442 14714
subst 3252 1 168 1810 3256
* 1 246
= 251 14774
spec 66 168 1810
spec 14775 5 14776
subst 14772 168 1 14773 14777
mp 14770 14771 14778
intro 14779
mp 14718 1810 14780
intro 14781
mp 14744 14769 14782
intro 14783
dne 14784
intro 14785
intro 14786
gen 14787
mp 14721 1810 14788
= 8 14709
imp 14790 89
all 14791
imp 14792 89
spec 8903 1 8904
spec 10007 14289 14794
mp 121 14795 1810
spec 838 1 1810
spec 837 6 14797
mp 14736 14798 14740
mp 14793 14796 14799
mp 14725 14789 14800
intro 14801
mp 14728 14742 14802
intro 14803
mp 14731 14732 14804
intro 14805
intro 14806
mp 121 1810 1810
intro 14808
intro 14809
mp 852 1810 14810
intro 14811
dne 14812
mp 121 14807 14813
intro 14814
mp 850 1810 1810
intro 14816
intro 14817
mp 852 1810 14818
intro 14819
dne 14820
mp 850 14815 14821
intro 14822
mp 853 1810 1810
intro 14824
intro 14825
mp 855 1810 14826
intro 14827
dne 14828
mp 853 14823 14829
intro 14830
mp 855 1810 9077
intro 14832
dne 14833
mp 808 14831 14834
intro 14835
mp 856 14836 1810
mp 14708 1810 14837
intro 14838
gen 14839
mp 858 1810 14840
intro 14841
dne 14842
intro 14843
gen 14844
mp 14634 14692 14845
gen 14846
mp 861 14617 14847
intro 14848
+ 3263 1
= 14850 69
imp 14851 89
all 14852
imp 14853 89
= 25 3263
imp 14855 89
all 14856
imp 14857 89
= 113 3258
imp 14859 89
all 14860
imp 14861 89
+ 3258 1
= 14863 5
imp 14864 89
all 14865
imp 14866 89
imp 14867 121
imp 14862 14868
spec 10008 10533 10009
spec 14869 59 14870
= 5 10533
imp 9555 121
spec 110 5 1810
spec 14873 10533 14874
= 1 3263
refl 10533
law 14877
subst 14876 10533 5 10558 14878
mp 14872 14875 14879
mp 14858 14871 14880
= 14863 148
imp 14882 89
all 14883
imp 14884 89
imp 808 14885
imp 12128 14886
= 147 3390
imp 14888 89
all 14889
imp 14890 89
imp 108 14891
imp 10058 14892
all 14893
= 3321 112
imp 14895 89
all 14896
imp 14897 89
+ 4024 1
= 14899 148
imp 14900 89
all 14901
imp 14902 89
imp 108 14903
imp 14898 14904
all 14905
all 14906
spec 157 5 1810
spec 14907 5 14908
spec 14894 51 14909
spec 14887 1 14910
mp 9112 14911 9114
mp 808 14912 1810
mp 14854 14881 14913
intro 14914
gen 14915
gen 14916
mp 839 14849 14917
intro 14918
+ 13046 1
= 14920 13044
imp 14921 89
all 14922
imp 14923 89
= 11199 18
imp 14925 89
all 14926
imp 14927 89
imp 14928 10005
all 14929
spec 166 5 1810
spec 14930 1 14931
spec 164 51 14932
= 169 13044
imp 14934 89
all 14935
imp 14936 89
= 14920 168
imp 14938 89
all 14939
imp 14940 89
+ 4459 1
= 14942 246
imp 14943 89
all 14944
imp 14945 89
= 14942 5
imp 14947 89
all 14948
imp 14949 89
imp 9177 14950
imp 14946 14951
+ 3320 1
= 14953 17
imp 14954 89
all 14955
imp 14956 89
= 14953 5
imp 14958 89
all 14959
imp 14960 89
imp 108 14961
imp 14957 14962
all 14963
spec 125 13044 1810
spec 14964 6 14965
spec 14952 1929 14966
= 13044 6
imp 13048 14950
spec 110 13044 1810
spec 14969 6 14970
refl 6
law 14972
subst 14743 6 3489 13065 14973
subst 13048 3489 6 14974 13045
mp 14968 14971 14975
mp 14941 14967 14976
= 7 13044
imp 14978 89
all 14979
imp 14980 89
= 419 168
imp 14982 89
all 14983
imp 14984 89
imp 186 9177
imp 14985 14986
spec 9186 193 9187
spec 14987 1929 14988
mp 173 14989 1810
= 193 1929
imp 13075 186
spec 110 193 1810
spec 14992 1929 14993
subst 13078 1929 341 13077 13091
subst 13075 341 1929 14995 13093
mp 14991 14994 14996
mp 14981 14990 14997
mp 14937 14977 14998
mp 14924 14933 14999
intro 15000
gen 15001
gen 15002
mp 832 14919 15003
intro 15004
= 3240 873
imp 15006 89
all 15007
imp 15008 89
* 112 64
= 15010 69
spec 15007 64 1810
* 127 11134
= 15013 1
* 817 5
* 3390 17
= 15016 12442
refl 15015
law 15018
subst 15017 817 17 1810 15019
= 1 15016
spec 11816 1 11817
spec 11362 5 15022
subst 15021 15015 15010 15023 15019
subst 15014 15015 69 15020 15024
mp 15011 15012 15025
intro 15026
mp 15009 1810 15027
intro 15028
gen 15029
mp 820 1810 15030
intro 15031
dne 15032
intro 15033
gen 15034
gen 15035
gen 15036
mp 829 15005 15037
intro 15038
+ 5814 1
= 15040 69
imp 15041 89
all 15042
imp 15043 89
= 341 5814
imp 15045 89
all 15046
imp 15047 89
= 15040 5
imp 15049 89
all 15050
imp 15051 89
imp 15052 808
imp 15048 15053
spec 14673 5814 14674
spec 15054 59 15055
= 51 5814
= 51 1
imp 15058 808
spec 110 51 1810
spec 15059 5814 15060
= 1 5814
refl 5814
law 15063
subst 15062 5814 51 5927 15064
mp 15057 15061 15065
mp 15048 15056 15066
= 15040 148
imp 15068 89
all 15069
imp 15070 89
imp 808 15071
imp 998 15072
= 10073 3390
imp 15074 89
all 15075
imp 15076 89
imp 108 15077
imp 884 15078
all 15079
spec 10088 5 10089
spec 15080 51 15081
spec 15073 1 15082
mp 804 15083 1810
mp 808 15084 1810
mp 15044 15067 15085
intro 15086
intro 15087
gen 15088
gen 15089
mp 816 15039 15090
intro 15091
spec 798 1 1810
mp 724 1810 1810
intro 15094
intro 15095
mp 797 15093 15096
intro 15097
dne 15098
gen 15099
mp 800 15092 15100
intro 15101
= 224 1236
imp 15103 89
all 15104
imp 15105 89
+ 1241 127
= 17 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15106 15112
imp 15113 89
imp 15114 89
imp 1230 15115
imp 15116 89
imp 15117 89
imp 373 15118
imp 15119 89
imp 15120 89
imp 356 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 2977 104
imp 15129 15130
all 15131
all 15132
imp 15133 89
imp 795 15134
imp 15135 89
imp 798 15136
all 15137
imp 446 104
imp 3096 15139
all 15140
all 15141
= 224 360
imp 15143 89
all 15144
imp 15145 89
+ 365 127
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15146 15152
imp 15153 89
imp 15154 89
imp 456 15155
imp 15156 89
imp 15157 89
imp 373 15158
imp 15159 89
imp 15160 89
imp 356 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 483 104
imp 15169 15170
all 15171
all 15172
imp 15173 89
imp 15142 15174
imp 15175 89
ind 798
spec 447 1 1810
mp 446 15178 1810
subst 3252 1 0 15179 3256
subst 9555 0 1 15180 3245
intro 15181
intro 15182
gen 15183
gen 15184
mp 15142 1810 15185
spec 485 5 1810
mp 15169 15187 1810
subst 9555 51 1 3257 15188
intro 15189
intro 15190
gen 15191
gen 15192
mp 15173 15186 15193
intro 15194
mp 15176 15177 15195
mp 795 1810 1810
intro 15197
intro 15198
mp 797 1810 15199
intro 15200
dne 15201
mp 795 1810 15202
= 112 8
imp 15204 89
imp 5307 15205
imp 15206 89
imp 15207 89
imp 4116 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
all 15214
imp 2023 640
imp 15216 89
imp 15217 89
imp 5400 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 1464 15226
spec 653 17 1810
spec 15227 5 15228
mp 15129 15229 1810
= 112 17
= 127 8
imp 15232 89
imp 2139 15233
imp 15234 89
imp 15235 89
imp 3703 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
= 1370 4154
imp 15244 89
all 15245
imp 15246 89
+ 4159 225
= 17 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15247 15253
imp 15254 89
imp 15255 89
imp 4151 15256
imp 15257 89
imp 15258 89
imp 373 15259
imp 15260 89
imp 15261 89
imp 356 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 2300 640
imp 15271 89
imp 15272 89
imp 2260 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 4240 15281
spec 653 127 1810
spec 15282 17 15283
mp 15270 15284 1810
= 127 112
= 225 127
= 1274 1
subst 9859 127 8 1810 9861
= 6974 18
= 419 2232
imp 15291 89
all 15292
imp 15293 89
+ 2237 112
= 17 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15294 15300
imp 15301 89
imp 15302 89
imp 2229 15303
imp 15304 89
imp 15305 89
imp 373 15306
imp 15307 89
imp 15308 89
imp 356 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 9659
imp 2535 15318
= 419 2647
imp 15320 89
all 15321
imp 15322 89
+ 2652 112
= 17 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15323 15329
imp 15330 89
imp 15331 89
imp 2645 15332
imp 15333 89
imp 15334 89
imp 373 15335
imp 15336 89
imp 15337 89
imp 356 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 104
imp 2675 15347
all 15348
all 15349
= 224 2687
imp 15351 89
all 15352
imp 15353 89
+ 2692 127
= 17 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15354 15360
imp 15361 89
imp 15362 89
imp 2684 15363
imp 15364 89
imp 15365 89
imp 373 15366
imp 15367 89
imp 15368 89
imp 356 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 2715 104
imp 15377 15378
all 15379
all 15380
imp 15381 89
imp 15350 15382
mp 15350 1810 1810
intro 15384
intro 15385
mp 15383 1810 15386
intro 15387
dne 15388
spec 15349 112 15389
spec 15319 5 15390
mp 2100 15391 1810
mp 3703 15392 1810
refl 112
law 15394
subst 12275 112 5 15393 15395
= 25 18
= 1370 2111
imp 15398 89
all 15399
imp 15400 89
+ 2116 225
= 17 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
imp 15409 89
imp 2109 15410
imp 15411 89
imp 15412 89
imp 373 15413
imp 15414 89
imp 15415 89
imp 356 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
= 2070 2272
imp 15425 89
all 15426
imp 15427 89
+ 2277 567
= 17 15429
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15428 15434
imp 15435 89
imp 15436 89
imp 2269 15437
imp 15438 89
imp 15439 89
imp 373 15440
imp 15441 89
imp 15442 89
imp 356 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 2300 7835
imp 15451 15452
mp 15381 1810 1810
intro 15454
intro 15455
mp 15383 1810 15456
intro 15457
dne 15458
spec 15380 17 15459
spec 15453 1 15460
mp 15424 15461 1810
mp 2139 15462 1810
subst 7882 17 1 15463 7884
refl 8
law 15465
subst 15397 1 17 15464 15466
subst 15290 5 112 15396 15467
subst 15288 8 127 15289 15468
subst 7959 3388 127 15469 1810
intro 15470
mp 15232 1810 1810
intro 15472
intro 15473
mp 15234 1810 15474
intro 15475
dne 15476
mp 15232 15471 15477
intro 15478
mp 2139 1810 1810
intro 15480
intro 15481
mp 15234 1810 15482
intro 15483
dne 15484
mp 2139 15479 15485
intro 15486
mp 15235 1810 1810
intro 15488
intro 15489
mp 15237 1810 15490
intro 15491
dne 15492
mp 15235 15487 15493
intro 15494
mp 3703 1810 1810
intro 15496
intro 15497
mp 15237 1810 15498
intro 15499
dne 15500
mp 3703 15495 15501
intro 15502
mp 15238 15503 1810
mp 15287 1810 15504
intro 15505
gen 15506
mp 15240 1810 15507
intro 15508
dne 15509
mp 15286 1810 15510
intro 15511
gen 15512
mp 15243 15285 15513
intro 15514
dne 15515
intro 15516
mp 15204 1810 1810
intro 15518
intro 15519
mp 15206 1810 15520
intro 15521
dne 15522
mp 15204 15517 15523
intro 15524
mp 5307 1810 1810
intro 15526
intro 15527
mp 15206 1810 15528
intro 15529
dne 15530
mp 5307 15525 15531
intro 15532
mp 15207 1810 1810
intro 15534
intro 15535
mp 15209 1810 15536
intro 15537
dne 15538
mp 15207 15533 15539
intro 15540
mp 4116 1810 1810
intro 15542
intro 15543
mp 15209 1810 15544
intro 15545
dne 15546
mp 4116 15541 15547
intro 15548
mp 15210 15549 1810
mp 15231 1810 15550
intro 15551
gen 15552
mp 15212 1810 15553
intro 15554
dne 15555
mp 37 1810 15556
intro 15557
gen 15558
mp 15215 15230 15559
intro 15560
dne 15561
intro 15562
intro 15563
gen 15564
gen 15565
mp 15133 15203 15566
intro 15567
intro 15568
gen 15569
mp 15138 15196 15570
mp 799 15102 15571
intro 15572
imp 15215 89
imp 2023 15233
imp 15575 89
imp 15576 89
imp 5400 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
= 225 8
imp 15586 89
imp 2139 15587
imp 15588 89
imp 15589 89
imp 3703 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
* 608 112
s 15599
= 7 15600
imp 15601 89
all 15602
imp 15603 89
* 1 15600
+ 15605 5
= 127 15606
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 15604 15611
imp 15612 89
imp 15613 89
all 15614
imp 1173 89
all 15616
imp 15617 89
= 567 285
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 283 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
all 15628
spec 513 17 1810
spec 15629 5 15630
spec 15618 223 15631
= 567 8
imp 15633 89
imp 2300 15634
imp 15635 89
imp 15636 89
imp 2260 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
= 225 25
imp 15646 89
imp 2139 15647
imp 15648 89
imp 15649 89
imp 4271 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
spec 15643 5 1810
spec 15653 1 1810
= 225 349
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 347 15662
imp 15663 89
= 225 366
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 364 15669
imp 15670 89
= 655 314
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 312 15676
imp 15677 89
= 655 387
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 385 15683
imp 15684 89
= 655 405
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 403 15690
imp 15691 89
imp 15685 15692
imp 15678 15693
imp 3571 15694
all 15695
all 15696
all 15697
= 225 6298
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 6297 15703
imp 15704 89
imp 15705 89
imp 15698 15706
imp 15707 89
imp 15708 89
imp 15671 15709
imp 15710 89
imp 15711 89
imp 15664 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
spec 5398 112 1810
s 10040
= 341 15719
imp 15720 89
all 15721
imp 15722 89
* 1 15719
+ 15724 0
= 127 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15723 15730
imp 15731 89
* 357 112
s 15733
= 358 15734
imp 15735 89
all 15736
imp 15737 89
* 1 15734
+ 15739 51
= 127 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15738 15745
imp 15746 89
= 169 8950
imp 15748 89
all 15749
imp 15750 89
+ 8955 17
= 515 15752
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15751 15757
imp 15758 89
* 374 567
s 15760
= 7 15761
imp 15762 89
all 15763
imp 15764 89
* 1 15761
+ 15766 5
= 515 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15765 15772
imp 15773 89
* 397 567
s 15775
= 396 15776
imp 15777 89
all 15778
imp 15779 89
* 1 15776
+ 15781 18
= 515 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15780 15787
imp 15788 89
imp 15774 15789
imp 15759 15790
imp 562 15791
all 15792
all 15793
all 15794
* 568 112
s 15796
= 169 15797
imp 15798 89
all 15799
imp 15800 89
* 1 15797
+ 15802 17
= 127 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15801 15808
imp 15809 89
imp 15810 89
imp 15795 15811
imp 15812 89
imp 15813 89
imp 15747 15814
imp 15815 89
imp 15816 89
imp 15732 15817
imp 15818 89
spec 15715 17 1810
mp 15732 1810 1810
mp 15747 1810 1810
= 6174 2270
imp 15823 89
all 15824
imp 15825 89
= 419 9441
imp 15827 89
all 15828
imp 15829 89
+ 9446 112
= 655 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15830 15836
imp 15837 89
* 526 515
s 15839
= 7 15840
imp 15841 89
all 15842
imp 15843 89
* 1 15840
+ 15845 5
= 655 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15844 15851
imp 15852 89
* 527 515
s 15854
= 6776 15855
imp 15856 89
all 15857
imp 15858 89
* 1 15855
+ 15860 135
= 655 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15859 15866
imp 15867 89
imp 15853 15868
imp 15838 15869
imp 15826 15870
= 6185 2685
imp 15872 89
all 15873
imp 15874 89
= 169 13138
imp 15876 89
all 15877
imp 15878 89
* 1 13138
+ 15880 17
= 558 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15879 15886
imp 15887 89
* 734 655
s 15889
= 7 15890
imp 15891 89
all 15892
imp 15893 89
* 1 15890
+ 15895 5
= 558 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15894 15901
imp 15902 89
* 1234 655
s 15904
= 396 15905
imp 15906 89
all 15907
imp 15908 89
* 1 15905
+ 15910 18
= 558 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15909 15916
imp 15917 89
imp 15903 15918
imp 15888 15919
imp 15875 15920
all 15921
* 374 558
s 15923
= 7 15924
imp 15925 89
all 15926
imp 15927 89
* 1 15924
+ 15929 5
= 1669 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15928 15935
imp 15936 89
* 397 558
s 15938
= 396 15939
imp 15940 89
all 15941
imp 15942 89
* 1 15939
+ 15944 18
= 1669 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15943 15950
imp 15951 89
imp 15937 15952
imp 10209 15953
imp 3708 15954
all 15955
all 15956
spec 15957 17 1810
spec 15922 5 15958
spec 15871 1 15959
= 6909 1425
imp 15961 89
all 15962
imp 15963 89
= 6174 1669
imp 15965 89
all 15966
imp 15967 89
+ 1669 1
= 15969 5
imp 15970 89
all 15971
imp 15972 89
imp 15973 6182
imp 15968 15974
spec 6196 655 6198
spec 15975 1222 15976
mp 562 15977 1810
= 8158 1425
imp 15979 89
all 15980
imp 15981 89
= 6909 599
imp 15983 89
all 15984
imp 15985 89
= 15969 2230
imp 15987 89
all 15988
imp 15989 89
= 8047 5
imp 15991 89
all 15992
imp 15993 89
imp 15994 15973
imp 15990 15995
+ 1473 1
= 15997 17
imp 15998 89
all 15999
imp 16000 89
= 15997 5
imp 16002 89
all 16003
imp 16004 89
imp 108 16005
imp 16001 16006
all 16007
spec 125 655 1810
spec 16008 725 16009
spec 15996 1222 16010
spec 102 655 1810
mp 15986 16011 16012
= 8158 599
imp 16014 89
all 16015
imp 16016 89
imp 15994 15994
imp 8079 16018
= 8052 17
imp 16020 89
all 16021
imp 16022 89
imp 108 8087
imp 16023 16024
all 16025
spec 125 725 1810
spec 16026 725 16027
spec 16019 1222 16028
spec 92 725 1810
mp 16017 16029 16030
spec 102 725 1810
mp 15982 16031 16032
mp 15982 16013 16033
mp 15964 15978 16034
mp 1429 15960 16035
mp 15759 16036 1810
mp 15774 16037 1810
intro 16038
intro 16039
intro 16040
gen 16041
gen 16042
gen 16043
mp 15795 1810 16044
mp 15810 16045 1810
intro 16046
mp 15813 15822 16047
intro 16048
mp 15816 15821 16049
intro 16050
mp 15819 15820 16051
intro 16052
mp 15717 15718 16053
intro 16054
mp 5400 1810 16055
imp 3533 15694
all 16057
all 16058
all 16059
= 169 3539
imp 16061 89
all 16062
imp 16063 89
+ 3544 17
= 225 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
imp 16060 16073
imp 16074 89
imp 16075 89
imp 15671 16076
imp 16077 89
imp 16078 89
imp 15664 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
spec 2021 112 1810
imp 603 15791
all 16086
all 16087
all 16088
imp 16089 15614
imp 16090 89
imp 16091 89
imp 15747 16092
imp 16093 89
imp 16094 89
imp 15732 16095
imp 16096 89
spec 16082 17 1810
= 6174 2230
imp 16099 89
all 16100
imp 16101 89
imp 15994 6182
imp 16102 16103
spec 6196 725 6198
spec 16104 1222 16105
mp 603 16106 1810
mp 15982 16107 16032
mp 1429 15960 16108
mp 15759 16109 1810
mp 15774 16110 1810
intro 16111
intro 16112
intro 16113
gen 16114
gen 16115
gen 16116
mp 16089 1810 16117
mp 15613 16118 1810
intro 16119
mp 16091 15822 16120
intro 16121
mp 16094 15821 16122
intro 16123
mp 16097 16098 16124
intro 16125
mp 16084 16085 16126
intro 16127
mp 2023 1810 16128
* 1434 112
s 16130
= 396 16131
imp 16132 89
all 16133
imp 16134 89
* 1 16131
+ 16136 18
= 127 16137
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 16135 16142
imp 16143 89
= 1370 16131
imp 16145 89
all 16146
imp 16147 89
+ 16136 225
= 127 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16148 16154
imp 16155 89
* 4152 127
s 16157
= 2070 16158
imp 16159 89
all 16160
imp 16161 89
* 1 16158
+ 16163 567
= 225 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16162 16169
imp 16170 89
= 7 16158
imp 16172 89
all 16173
imp 16174 89
+ 16163 5
= 225 16176
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
imp 16183 1730
imp 16171 16184
* 3644 225
s 16186
= 169 16187
imp 16188 89
all 16189
imp 16190 89
* 1 16187
+ 16192 17
= 567 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16191 16198
imp 16199 89
= 7 16187
imp 16201 89
all 16202
imp 16203 89
+ 16192 5
= 567 16205
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 16204 16210
imp 16211 89
imp 16212 104
imp 16200 16213
all 16214
imp 9222 104
imp 15759 16216
all 16217
all 16218
= 655 326
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 325 16224
imp 16225 89
imp 16226 104
imp 15678 16227
all 16228
all 16229
all 16230
spec 339 112 1810
spec 16231 17 16232
spec 16219 734 16233
spec 16215 127 16234
spec 16185 8 16235
mp 16156 16236 1810
+ 608 1
= 16238 608
imp 16239 89
all 16240
imp 16241 89
+ 517 1
= 16243 517
imp 16244 89
all 16245
imp 16246 89
* 516 127
s 16248
= 419 16249
imp 16250 89
all 16251
imp 16252 89
* 1 16249
+ 16254 112
= 225 16255
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 16253 16260
imp 16261 89
* 517 127
s 16263
= 7 16264
imp 16265 89
all 16266
imp 16267 89
* 1 16264
+ 16269 5
= 225 16270
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
imp 16268 16275
imp 16276 89
= 6776 16158
imp 16278 89
all 16279
imp 16280 89
+ 16163 135
= 225 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 16281 16287
imp 16288 89
imp 16277 16289
imp 16262 16290
imp 16247 16291
+ 1222 1
= 16293 1222
imp 16294 89
all 16295
imp 16296 89
* 725 225
s 16298
= 169 16299
imp 16300 89
all 16301
imp 16302 89
* 1 16299
+ 16304 17
= 567 16305
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 16303 16310
imp 16311 89
* 1222 225
s 16313
= 7 16314
imp 16315 89
all 16316
imp 16317 89
* 1 16314
+ 16319 5
= 567 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16318 16325
imp 16326 89
= 396 16187
imp 16328 89
all 16329
imp 16330 89
+ 16192 18
= 567 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16331 16337
imp 16338 89
imp 16327 16339
imp 16312 16340
imp 16297 16341
all 16342
imp 1429 15791
all 16344
all 16345
spec 16346 225 1810
spec 16343 5 16347
spec 16292 1 16348
spec 92 734 1810
mp 16242 16349 16350
mp 15810 16351 1810
mp 15613 16352 1810
mp 16144 16237 16353
mp 15232 16129 16354
intro 16355
mp 15576 16056 16356
intro 16357
mp 15579 15657 16358
intro 16359
mp 15655 15656 16360
intro 16361
mp 15645 1810 16362
intro 16363
gen 16364
mp 15615 15632 16365
intro 16366
dne 16367
mp 15598 1810 16368
intro 16369
gen 16370
mp 6533 6547 16371
intro 16372
dne 16373
intro 16374
mp 542 1810 1810
intro 16376
intro 16377
mp 544 1810 16378
intro 16379
dne 16380
mp 542 16375 16381
intro 16382
mp 525 1810 1810
intro 16384
intro 16385
mp 544 1810 16386
intro 16387
dne 16388
mp 525 16383 16389
intro 16390
mp 545 1810 1810
intro 16392
intro 16393
mp 547 1810 16394
intro 16395
dne 16396
mp 545 16391 16397
intro 16398
mp 547 1810 8391
intro 16400
dne 16401
mp 373 16399 16402
intro 16403
mp 548 1810 1810
intro 16405
intro 16406
mp 550 1810 16407
intro 16408
dne 16409
mp 548 16404 16410
intro 16411
mp 550 1810 8407
intro 16413
dne 16414
mp 356 16412 16415
intro 16416
mp 551 16417 1810
mp 15585 1810 16418
intro 16419
gen 16420
mp 553 1810 16421
intro 16422
dne 16423
mp 15574 1810 16424
intro 16425
gen 16426
mp 556 1810 16427
intro 16428
dne 16429
intro 16430
gen 16431
gen 16432
mp 654 15573 16433
intro 16434
imp 301 89
all 16436
+ 975 5
= 16438 17
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 325 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
* 193 5
spec 502 16449 1810
spec 16448 17 16450
imp 333 89
all 16452
imp 16453 89
spec 16452 1 1810
= 16438 225
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 325 16460
imp 16461 89
imp 16462 333
* 901 1
+ 16464 5
= 16465 567
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 8763 16470
imp 16471 89
imp 16472 9152
all 16473
= 294 515
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
imp 283 16479
imp 16480 89
= 515 285
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 283 16486
imp 16487 89
imp 16481 16488
all 16489
all 16490
spec 507 112 1810
spec 16491 17 16492
spec 16474 5 16493
spec 16463 1 16494
mp 301 16495 1810
mp 292 16455 16496
intro 16497
mp 16454 1810 16498
intro 16499
gen 16500
mp 16437 16451 16501
intro 16502
dne 16503
gen 16504
gen 16505
gen 16506
mp 514 16435 16507
intro 16508
mp 283 1810 1810
intro 16510
intro 16511
mp 300 1810 16512
intro 16513
dne 16514
mp 283 1810 16515
mp 298 1810 1810
intro 16517
intro 16518
mp 300 1810 16519
intro 16520
dne 16521
spec 316 1 1810
+ 9942 17
= 16524 42
= 975 313
spec 66 279 1810
spec 16526 1 16527
refl 294
law 16529
subst 16525 293 284 16528 16530
= 1 16524
subst 16532 294 127 1810 16530
subst 1730 294 285 16531 16533
mp 286 16523 16534
intro 16535
mp 318 1810 16536
intro 16537
gen 16538
mp 297 16522 16539
intro 16540
dne 16541
mp 289 16516 16542
intro 16543
intro 16544
gen 16545
gen 16546
gen 16547
gen 16548
mp 508 16509 16549
intro 16550
= 264 168
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
imp 263 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 501 16561
all 16562
= 7 168
imp 16564 89
all 16565
imp 16566 89
+ 13826 5
= 16568 0
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16567 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
ind 501
+ 58 0
= 16580 0
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 490 16585
imp 16586 89
spec 16576 0 1810
* 193 0
+ 16589 0
= 16590 0
spec 16582 0 1810
* 6 0
+ 16593 0
= 16594 1
mul0 193
law 16596
add0 16589
law 16598
subst 16595 16589 0 16597 16599
mp 16591 16592 16600
intro 16601
mp 16584 14665 16602
intro 16603
mp 16587 16588 16604
intro 16605
mp 16578 16579 16606
+ 234 5
= 16608 246
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 12106 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
mp 495 1810 1810
intro 16619
intro 16620
mp 497 1810 16621
intro 16622
dne 16623
+ 13221 5
= 16625 223
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 12197 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
= 6 246
imp 16636 89
+ 6197 1
= 16638 223
imp 16639 89
all 16640
imp 16641 89
+ 234 168
= 16643 246
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
spec 16633 6 1810
imp 13043 89
= 375 5
imp 16653 89
all 16654
imp 16655 89
imp 16652 16656
imp 9177 16657
spec 210 6 1810
spec 16658 246 16659
mp 9120 16660 1810
mp 16637 16661 1810
mp 16642 1810 16662
+ 251 6
= 16664 168
spec 16645 1 1810
+ 231 168
= 16667 1
s 264
+ 231 17
s 16670
= 16671 193
refl 16669
law 16673
subst 16672 264 17 1810 16674
addS 251 5
law 16676
subst 16668 16669 168 16675 16677
mp 16665 16666 16678
intro 16679
mp 16647 16663 16680
intro 16681
mp 16650 16651 16682
intro 16683
mp 16635 1810 16684
intro 16685
+ 234 0
= 16687 246
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 10062 16692
imp 16693 89
spec 16633 0 1810
spec 490 112 1810
mp 10062 1810 16696
* 246 193
+ 16698 0
= 16699 168
spec 16689 193 1810
* 223 6
+ 16702 0
= 16703 1
+ 251 246
+ 231 223
= 16706 1
+ 64 1
+ 64 168
= 16708 16709
= 1 223
subst 14743 6 246 1810 14973
refl 246
law 16713
subst 16711 246 6 16712 16714
+ 58 6
refl 16716
law 16717
subst 16710 6 246 16715 16718
subst 16707 16664 168 16678 16719
mulS 246 1
law 16721
add0 16698
law 16723
subst 16704 16698 16705 16722 16724
subst 16704 16705 168 16720 16725
mp 16700 16701 16726
intro 16727
mp 16691 16697 16728
intro 16729
mp 16694 16695 16730
intro 16731
mp 16635 1810 16732
intro 16733
mp 16637 16686 16734
intro 16735
dne 16736
mp 16635 1810 16737
intro 16738
gen 16739
mp 494 16624 16740
intro 16741
dne 16742
intro 16743
mp 263 1810 1810
intro 16745
intro 16746
mp 497 1810 16747
intro 16748
dne 16749
mp 263 16744 16750
mp 16618 1810 16751
intro 16752
gen 16753
mp 500 1810 16754
intro 16755
dne 16756
intro 16757
gen 16758
mp 16563 16607 16759
gen 16760
mp 503 16551 16761
intro 16762
imp 97 490
spec 175 0 1810
spec 16764 1 16765
mp 97 16766 12088
gen 16767
mp 491 16763 16768
intro 16769
= 5 51
= 17 51
= 224 6667
imp 16773 89
all 16774
imp 16775 89
+ 6672 127
= 112 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 16776 16782
imp 16783 89
imp 7243 7835
imp 16784 16785
= 169 15734
imp 16787 89
all 16788
imp 16789 89
+ 15739 17
= 127 16791
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 16790 16796
imp 16797 89
= 7 15734
imp 16799 89
all 16800
imp 16801 89
+ 15739 5
= 127 16803
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16802 16808
imp 16809 89
imp 16810 104
imp 16798 16811
all 16812
= 567 326
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 325 16818
imp 16819 89
imp 16820 104
imp 7094 16821
all 16822
all 16823
all 16824
spec 339 5 1810
spec 16825 1 16826
spec 337 51 16827
spec 16813 17 16828
spec 16786 51 16829
mp 468 16830 1810
mp 373 16831 1810
intro 16832
mp 468 1810 1810
intro 16834
intro 16835
mp 470 1810 16836
intro 16837
dne 16838
mp 468 16833 16839
intro 16840
mp 456 1810 1810
intro 16842
intro 16843
mp 470 1810 16844
intro 16845
dne 16846
mp 456 16841 16847
intro 16848
mp 471 1810 1810
intro 16850
intro 16851
mp 473 1810 16852
intro 16853
dne 16854
mp 471 16849 16855
intro 16856
mp 473 1810 8391
intro 16858
dne 16859
mp 373 16857 16860
intro 16861
mp 474 1810 1810
intro 16863
intro 16864
mp 476 1810 16865
intro 16866
dne 16867
mp 474 16862 16868
intro 16869
mp 476 1810 8407
intro 16871
dne 16872
mp 356 16870 16873
intro 16874
mp 477 16875 1810
mp 16772 1810 16876
intro 16877
gen 16878
mp 479 1810 16879
intro 16880
dne 16881
mp 16771 1810 16882
intro 16883
gen 16884
mp 482 1810 16885
intro 16886
dne 16887
intro 16888
gen 16889
mp 486 16770 16890
intro 16891
= 5 0
= 17 0
= 224 6652
imp 16895 89
all 16896
imp 16897 89
+ 6657 127
= 112 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16898 16904
imp 16905 89
imp 7185 7835
imp 16906 16907
= 169 15719
imp 16909 89
all 16910
imp 16911 89
+ 15724 17
= 127 16913
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16912 16918
imp 16919 89
= 7 15719
imp 16921 89
all 16922
imp 16923 89
+ 15724 5
= 127 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16924 16930
imp 16931 89
imp 16932 104
imp 16920 16933
all 16934
spec 337 0 16827
spec 16935 17 16936
spec 16908 0 16937
mp 431 16938 1810
mp 356 16939 1810
intro 16940
mp 431 1810 1810
intro 16942
intro 16943
mp 433 1810 16944
intro 16945
dne 16946
mp 431 16941 16947
intro 16948
mp 418 1810 1810
intro 16950
intro 16951
mp 433 1810 16952
intro 16953
dne 16954
mp 418 16949 16955
intro 16956
mp 434 1810 1810
intro 16958
intro 16959
mp 436 1810 16960
intro 16961
dne 16962
mp 434 16957 16963
intro 16964
mp 436 1810 8391
intro 16966
dne 16967
mp 373 16965 16968
intro 16969
mp 437 1810 1810
intro 16971
intro 16972
mp 439 1810 16973
intro 16974
dne 16975
mp 437 16970 16976
intro 16977
mp 439 1810 8407
intro 16979
dne 16980
mp 356 16978 16981
intro 16982
mp 440 16983 1810
mp 16894 1810 16984
intro 16985
gen 16986
mp 442 1810 16987
intro 16988
dne 16989
mp 16893 1810 16990
intro 16991
gen 16992
mp 445 1810 16993
intro 16994
dne 16995
intro 16996
gen 16997
mp 448 16892 16998
intro 16999
+ 975 17
= 17001 225
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
imp 312 17006
imp 17007 89
+ 10114 112
= 17009 567
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 9923 17014
imp 17015 89
+ 10114 5
= 17017 567
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 7580 17022
imp 17023 89
imp 17024 9555
imp 17016 17025
+ 10126 17
= 17027 515
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
imp 9290 17032
imp 17033 89
= 7 9286
imp 17035 89
all 17036
imp 17037 89
+ 10126 5
= 17039 515
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17038 17044
imp 17045 89
imp 17046 104
imp 17034 17047
all 17048
= 252 655
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 250 17054
imp 17055 89
= 264 655
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 263 17061
imp 17062 89
imp 17063 104
imp 17056 17064
all 17065
all 17066
spec 276 127 1810
spec 17067 278 17068
spec 17049 5 17069
spec 17026 1 17070
imp 7589 17024
+ 10148 5
= 17073 515
imp 17074 89
all 17075
imp 17076 89
imp 17077 89
imp 1022 17078
imp 17079 89
imp 1031 17080
all 17081
= 655 285
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
imp 283 17087
imp 17088 89
= 294 655
imp 17090 89
all 17091
imp 17092 89
imp 17093 89
imp 283 17094
imp 17095 89
imp 17089 17096
all 17097
all 17098
spec 305 127 1810
spec 17099 112 17100
spec 17082 17 17101
spec 17072 5 17102
mp 321 17103 1810
mp 17008 17071 17104
spec 17072 1 17102
mp 333 17106 1810
mp 16462 17105 17107
intro 17108
intro 17109
gen 17110
gen 17111
gen 17112
gen 17113
gen 17114
mp 340 17000 17115
intro 17116
mp 291 1810 16512
intro 17118
dne 17119
mp 283 1810 17120
spec 17003 1 1810
= 16524 1
subst 17123 285 127 9862 16531
mp 295 17122 17124
intro 17125
mp 17005 1810 17126
intro 17127
gen 17128
mp 288 9852 17129
intro 17130
dne 17131
mp 298 17121 17132
intro 17133
intro 17134
gen 17135
gen 17136
gen 17137
gen 17138
mp 306 17117 17139
intro 17140
imp 236 89
all 17142
= 232 16670
= 3407 6974
imp 17145 15286
= 3322 13
= 225 5
imp 17147 17148
all 17149
spec 46 112 1810
spec 17150 17 17151
spec 17146 231 17152
+ 6517 127
= 17154 1
+ 13221 112
+ 6517 112
= 17156 17157
imp 843 9555
imp 121 17159
spec 214 5 1810
spec 17160 1 17161
= 419 226
imp 17163 89
all 17164
imp 17165 89
= 224 568
imp 17167 89
all 17168
imp 17169 89
+ 664 112
= 17171 567
+ 13221 127
= 17173 567
imp 17174 204
imp 17172 17175
imp 17170 17176
= 1370 516
imp 17178 89
all 17179
imp 17180 89
+ 569 127
= 17182 515
* 568 1
+ 17184 225
= 17185 515
imp 17186 204
imp 17183 17187
imp 17181 17188
all 17189
= 2070 725
imp 17191 89
all 17192
imp 17193 89
+ 3576 225
= 17195 655
* 516 1
+ 17197 17
= 17198 655
imp 17199 204
imp 17196 17200
imp 17194 17201
all 17202
all 17203
= 224 599
imp 17205 89
all 17206
imp 17207 89
+ 2032 112
= 17209 558
* 725 1
+ 17211 17
= 17212 558
imp 17213 204
imp 17210 17214
imp 17208 17215
all 17216
all 17217
all 17218
= 232 1669
= 235 1669
imp 17221 204
imp 17220 17222
imp 230 17223
all 17224
all 17225
all 17226
all 17227
spec 244 225 1810
spec 17228 127 17229
spec 17219 17 17230
spec 17204 112 17231
spec 17190 1 17232
spec 17177 5 17233
mp 17166 17234 1810
mp 236 17235 1810
mp 233 17236 1810
mp 108 17162 17237
= 1370 568
imp 17239 89
all 17240
imp 17241 89
= 17154 567
= 17156 567
imp 17244 843
imp 17243 17245
imp 17242 17246
= 2070 516
imp 17248 89
all 17249
imp 17250 89
+ 569 225
= 17252 515
+ 17184 127
= 17254 515
imp 17255 204
imp 17253 17256
imp 17251 17257
all 17258
= 1629 725
imp 17260 89
all 17261
imp 17262 89
+ 3576 567
= 17264 655
imp 17265 17200
imp 17263 17266
all 17267
all 17268
spec 17219 112 17230
spec 17269 17 17270
spec 17259 5 17271
spec 17247 1 17272
mp 230 17273 1810
mp 233 17274 1810
mp 236 17275 1810
mp 204 17238 17276
subst 3243 5 1 17277 3247
subst 3252 1 5 17278 3256
refl 16670
law 17280
subst 17158 5 1 17279 17281
= 1 17171
refl 235
law 17284
subst 17283 235 225 1810 17285
subst 7959 235 16670 17282 17286
subst 17155 225 16670 17287 1810
mp 17144 17153 17288
mp 15231 1810 17289
intro 17290
gen 17291
mp 17143 1810 17292
intro 17293
dne 17294
mp 37 1810 17295
intro 17296
gen 17297
mp 255 1810 17298
intro 17299
dne 17300
intro 17301
mp 268 1810 1810
intro 17303
intro 17304
mp 270 1810 17305
intro 17306
dne 17307
mp 268 17302 17308
intro 17309
mp 270 1810 16747
intro 17311
dne 17312
mp 263 17310 17313
intro 17314
mp 271 17315 1810
intro 17316
mp 256 1810 1810
intro 17318
intro 17319
mp 258 1810 17320
intro 17321
dne 17322
mp 256 17317 17323
intro 17324
mp 250 1810 1810
intro 17326
intro 17327
mp 258 1810 17328
intro 17329
dne 17330
mp 250 17325 17331
intro 17332
mp 259 17333 1810
intro 17334
intro 17335
gen 17336
gen 17337
gen 17338
gen 17339
mp 277 17141 17340
intro 17341
s 17154
+ 17343 1
= 17344 17154
imp 17345 89
all 17346
imp 17347 89
spec 181 232 1810
+ 17171 1
= 17350 17154
imp 17351 89
all 17352
imp 17353 89
= 17344 17171
imp 17355 89
all 17356
imp 17357 89
+ 15796 225
s 17359
+ 17360 1
* 568 17
+ 17362 127
= 17361 17363
imp 17364 89
all 17365
imp 17366 89
+ 17363 1
= 17368 5
imp 17369 89
all 17370
imp 17371 89
= 17361 5
imp 17373 89
all 17374
imp 17375 89
imp 17372 17376
imp 17367 17377
+ 16248 567
s 17379
+ 17380 1
= 17381 17
imp 17382 89
all 17383
imp 17384 89
= 17381 5
imp 17386 89
all 17387
imp 17388 89
imp 108 17389
imp 17385 17390
all 17391
s 232
spec 125 17393 1810
spec 17392 235 17394
spec 17378 232 17395
+ 6517 226
+ 17397 1
= 17398 17171
imp 17399 89
all 17400
imp 17401 89
= 17344 17397
imp 17403 89
all 17404
imp 17405 89
+ 15796 568
= 17361 17407
imp 17408 89
all 17409
imp 17410 89
+ 17407 1
= 17412 5
imp 17413 89
all 17414
imp 17415 89
imp 17416 17376
imp 17411 17417
spec 17392 16706 17394
spec 17418 235 17419
+ 6517 223
+ 17421 1
= 17422 17397
imp 17423 89
all 17424
imp 17425 89
= 17344 17421
imp 17427 89
all 17428
imp 17429 89
+ 15796 226
= 17361 17431
imp 17432 89
all 17433
imp 17434 89
+ 17431 1
= 17436 5
imp 17437 89
all 17438
imp 17439 89
imp 17440 17376
imp 17435 17441
+ 231 246
spec 17392 17443 17394
spec 17442 16706 17444
= 17393 17443
= 17343 1
imp 17447 17376
spec 110 17393 1810
spec 17448 17443 17449
= 1 17421
addS 231 112
law 17452
refl 17443
law 17454
subst 17451 17443 17393 17453 17455
mp 17446 17450 17456
mp 17430 17445 17457
+ 6517 1
= 17459 6517
imp 17460 89
all 17461
imp 17462 89
+ 15796 1
= 17464 15796
imp 17465 89
all 17466
imp 17467 89
+ 15796 5
= 17436 17469
imp 17470 89
all 17471
imp 17472 89
imp 7777 17473
imp 17468 17474
+ 16248 1
= 17476 16248
imp 17477 89
all 17478
imp 17479 89
+ 16248 17
+ 17481 1
+ 16248 5
= 17482 17483
imp 17484 89
all 17485
imp 17486 89
imp 108 17487
imp 17480 17488
all 17489
+ 16298 1
= 17491 112
imp 17492 89
all 17493
imp 17494 89
+ 16298 17
+ 17496 1
= 17497 135
imp 17498 89
all 17499
imp 17500 89
imp 108 17501
imp 17495 17502
all 17503
all 17504
spec 144 231 1810
spec 17505 231 17506
spec 17490 246 17507
spec 17475 223 17508
spec 92 231 1810
mp 17463 17509 17510
mp 230 17511 1810
mp 17426 17458 17512
mp 17406 17420 17513
+ 664 1
= 17515 17171
imp 17516 89
all 17517
imp 17518 89
= 17398 664
imp 17520 89
all 17521
imp 17522 89
= 17412 17362
imp 17524 89
all 17525
imp 17526 89
+ 17362 1
= 17528 5
imp 17529 89
all 17530
imp 17531 89
imp 17532 17416
imp 17527 17533
+ 16248 516
+ 17535 1
= 17536 17
imp 17537 89
all 17538
imp 17539 89
= 17536 5
imp 17541 89
all 17542
imp 17543 89
imp 108 17544
imp 17540 17545
all 17546
spec 125 16706 1810
spec 17547 234 17548
spec 17534 235 17549
* 226 168
+ 17551 1
= 17552 664
imp 17553 89
all 17554
imp 17555 89
= 17398 17551
imp 17557 89
all 17558
imp 17559 89
* 568 246
= 17412 17561
imp 17562 89
all 17563
imp 17564 89
+ 17561 1
= 17566 5
imp 17567 89
all 17568
imp 17569 89
imp 17570 17416
imp 17565 17571
spec 17547 16702 17548
spec 17572 234 17573
= 16706 16702
= 17397 1
imp 17576 17416
spec 110 16706 1810
spec 17577 16702 17578
= 1 17551
mulS 223 5
law 17581
refl 16702
law 17583
subst 17580 16702 16706 17582 17584
mp 17575 17579 17585
mp 17560 17574 17586
= 1370 226
imp 17588 89
all 17589
imp 17590 89
= 2070 568
imp 17592 89
all 17593
imp 17594 89
= 17566 569
imp 17596 89
all 17597
imp 17598 89
imp 9177 17599
imp 17595 17600
= 1629 516
imp 17602 89
all 17603
imp 17604 89
* 516 17
+ 17606 1
= 17607 3576
imp 17608 89
all 17609
imp 17610 89
imp 108 17611
imp 17605 17612
all 17613
= 1668 112
imp 17615 89
all 17616
imp 17617 89
* 725 17
+ 17619 1
= 17620 148
imp 17621 89
all 17622
imp 17623 89
imp 108 17624
imp 17618 17625
all 17626
all 17627
spec 157 223 1810
spec 17628 223 17629
spec 17614 6 17630
spec 17601 1 17631
spec 92 223 1810
mp 17591 17632 17633
mp 186 17634 1810
mp 17556 17587 17635
mp 17523 17550 17636
= 235 235
spec 17517 17 1810
mp 17638 17639 17285
intro 17640
mp 17519 17637 17641
mp 17402 17514 17642
mp 17358 17396 17643
= 235 232
= 17171 1
imp 17646 17372
spec 110 235 1810
spec 17647 232 17648
= 1 17154
refl 232
law 17651
subst 17650 232 225 1810 17652
subst 17646 225 232 17653 1810
mp 17645 17649 17654
mp 17354 17644 17655
mp 17348 17349 17656
intro 17657
imp 204 89
spec 221 1 1810
spec 220 5 17660
mp 17659 17661 1810
mp 186 17658 17662
intro 17663
dne 17664
intro 17665
intro 17666
intro 17667
gen 17668
gen 17669
gen 17670
gen 17671
gen 17672
gen 17673
mp 245 17342 17674
intro 17675
imp 3252 89
spec 209 5 12319
imp 851 843
spec 206 5 1810
spec 17679 1 17680
mp 200 17681 1810
mp 204 17678 17682
spec 14873 1 14874
subst 3252 1 5 1810 3256
mp 104 17684 17685
mp 108 1810 17686
intro 17687
mp 17677 17683 17688
intro 17689
gen 17690
gen 17691
mp 222 17676 17692
intro 17693
spec 9186 1 9187
spec 12082 5 17695
spec 9558 1 9559
mp 108 17697 1810
mp 187 17698 1810
mp 186 17696 17699
mp 204 17700 1810
mp 9168 9169 17701
intro 17702
dne 17703
intro 17704
intro 17705
gen 17706
gen 17707
mp 215 17694 17708
intro 17709
mp 192 14603 1810
= 224 112
imp 17712 89
all 17713
imp 17714 89
spec 17713 1 1810
+ 223 5
= 17717 1
= 1 133
refl 135
law 17720
subst 17719 135 17 1810 17721
subst 7882 17 135 17722 7884
= 17717 128
+ 51 6974
+ 112 193
+ 127 6
= 1 17727
= 17727 1
+ 112 341
+ 127 3489
= 17731 1
+ 51 113
+ 51 8715
= 17734 341
spec 3408 1 3409
refl 17733
law 17737
subst 17735 113 6974 17736 17738
spec 4380 1 4386
subst 17732 17733 17725 17739 17740
= 17727 128
refl 17726
law 17743
subst 17742 193 341 13093 17744
subst 17729 17730 17725 17741 17745
subst 17728 17726 17725 17746 17744
+ 4434 1
+ 3317 5
= 17749 1
+ 3317 1
= 17751 4379
spec 3493 112 3494
spec 17752 1 17753
subst 17750 17733 17725 17739 17754
= 17717 13
refl 419
law 17757
subst 17756 246 4434 4477 17758
subst 17718 17748 17725 17755 17759
subst 17718 17725 17726 17747 17760
subst 17724 193 5 13843 17761
subst 17718 135 17 17723 17762
mp 12077 17716 17763
intro 17764
mp 17715 1810 17765
intro 17766
gen 17767
mp 196 17711 17768
intro 17769
dne 17770
mp 12080 1810 17771
intro 17772
= 112 113
= 1 4463
refl 13051
law 17776
subst 17775 13051 17 13462 17777
subst 17774 0 1 14610 17778
subst 7835 25 5 1810 17779
mp 37 1810 17780
intro 17781
dne 17782
mp 12080 1810 17783
intro 17784
mp 192 17773 17785
intro 17786
dne 17787
mp 12080 1810 17788
intro 17789
gen 17790
mp 107 1810 17791
intro 17792
dne 17793
intro 17794
intro 17795
gen 17796
gen 17797
mp 211 17710 17798
intro 17799
imp 186 89
= 8 168
imp 17802 89
all 17803
imp 17804 89
imp 17801 17805
all 17806
imp 206 17807
all 17808
imp 97 89
imp 17810 14638
all 17811
ind 206
mp 97 1810 12088
intro 17814
dne 17815
intro 17816
gen 17817
mp 17812 17813 17818
= 25 246
imp 17820 89
all 17821
imp 17822 89
spec 175 1 1810
spec 174 17 17824
imp 14700 888
spec 17826 1 1810
imp 1064 7848
spec 175 17 1810
spec 17828 1 17829
mp 121 17830 1810
subst 7767 193 5 13843 17831
mp 12080 1810 17832
intro 17833
mp 851 17827 17834
mp 843 17825 17835
subst 14696 193 5 13843 17836
mp 17823 1810 17837
intro 17838
gen 17839
mp 196 17711 17840
intro 17841
dne 17842
mp 17805 1810 17843
intro 17844
spec 97 6 1810
subst 14621 0 1 14610 17846
mp 17805 1810 17847
intro 17848
mp 192 17845 17849
intro 17850
dne 17851
intro 17852
gen 17853
intro 17854
gen 17855
mp 17809 17819 17856
mp 207 17800 17857
intro 17858
= 193 0
imp 17860 89
= 6 193
imp 17862 89
all 17863
imp 17864 89
imp 17861 17865
imp 198 17866
all 17867
= 0 0
imp 17869 89
= 0 193
imp 17871 89
all 17872
imp 17873 89
imp 17870 17874
ind 198
refl 0
law 17877
mp 17869 1810 17878
intro 17879
dne 17880
intro 17881
mp 17875 17876 17882
= 193 193
spec 17863 1 1810
refl 193
law 17886
mp 17884 17885 17887
intro 17888
intro 17889
intro 17890
gen 17891
mp 17868 17883 17892
mp 199 17859 17893
intro 17894
mp 186 17696 1810
spec 110 1 1810
spec 109 5 17897
subst 3243 5 1 1810 3247
mp 3252 17898 17899
mp 204 17896 17900
mp 9168 9169 17901
intro 17902
intro 17903
gen 17904
gen 17905
mp 190 17895 17906
intro 17907
nz 1
law 17909
+ 5 193
= 17911 13049
+ 1 6
= 17913 5948
= 6 0
imp 17914 17915
+ 1 168
= 17917 13
= 168 5
imp 17918 17919
all 17920
spec 46 193 1810
spec 17921 0 17922
spec 17916 5 17923
+ 17 6
= 17925 1
= 1 13051
refl 13049
law 17928
subst 17927 13049 5 13055 17929
subst 13027 5 13049 17930 1810
+ 17 3489
= 17932 1
+ 17 341
= 17934 13037
spec 10749 51 10750
spec 17935 1 17936
subst 17933 3491 13024 13035 17937
= 17925 25
refl 17911
law 17940
subst 17939 193 341 13093 17941
subst 17926 11936 13024 17938 17942
subst 17926 13024 7 13070 17943
subst 17926 7 13049 17931 17944
mp 17912 17924 17945
mp 17860 17910 17946
mp 89 1810 17947
intro 17948
gen 17949
mp 179 1810 17950
intro 17951
dne 17952
intro 17953
gen 17954
mp 182 17908 17955
intro 17956
spec 14983 1 1810
+ 246 5
= 17959 193
= 1 135
refl 25
law 17962
subst 17961 25 5 1810 17963
subst 3243 5 25 17964 3247
= 17959 1
+ 51 42
s 25
= 1 6775
= 6775 1
+ 42 51
+ 4032 51
= 17972 1
+ 1 13028
spec 11937 17 11939
+ 1 13046
+ 5 4459
= 17977 8
refl 17976
law 17979
subst 17978 13046 13028 13457 17980
+ 4032 1
= 17982 4868
spec 22 17 10483
spec 17983 51 17984
subst 17973 17976 17974 17981 17985
subst 17973 17974 17967 17975 17986
s 42
= 1 17972
+ 42 0
s 17990
+ 4032 0
s 17992
= 17993 193
add0 42
law 17995
refl 17991
law 17997
subst 17994 17990 42 17996 17998
addS 42 0
law 18000
subst 17973 17991 17988 17999 18001
refl 17971
law 18003
subst 17989 17971 17988 18002 18004
= 6775 193
spec 8910 1 8911
refl 17968
law 18008
subst 18006 25 42 18007 18009
subst 17970 17988 17971 18005 18010
subst 17970 17971 17967 17987 18011
subst 17969 17968 17967 18012 18009
+ 4434 5
= 18014 1
+ 51 135
= 18016 341
refl 13037
law 18018
subst 18017 25 42 18007 18019
= 17748 17733
spec 3493 17 3494
spec 18021 1 18022
subst 18015 13037 17967 18020 18023
= 17959 13
refl 169
law 18026
subst 18025 168 13028 13472 18027
subst 17966 13036 17967 18024 18028
subst 17966 17967 17968 18013 18029
subst 17960 25 5 17965 18030
mp 170 17958 18031
intro 18032
mp 14985 1810 18033
intro 18034
gen 18035
mp 107 1810 18036
intro 18037
dne 18038
intro 18039
gen 18040
gen 18041
mp 176 17957 18042
intro 18043
spec 130 1 1810
+ 113 5
= 18046 18
= 11199 113
= 8715 112
imp 18048 18049
= 8585 8
= 8584 5
imp 18051 18052
all 18053
spec 40 113 1810
spec 18054 17 18055
spec 18050 5 18056
+ 8715 17
= 18058 1
+ 1 4032
+ 133 5
= 1 18061
= 18061 1
+ 17 127
+ 18064 5
= 18065 1
+ 5 6974
spec 32 112 10765
+ 17 8715
= 18069 25
refl 4868
law 18071
subst 18070 113 6974 17736 18072
+ 18064 1
+ 17 128
= 18074 18075
spec 10447 112 10448
spec 18076 1 18077
subst 18066 4868 18067 18073 18078
subst 18066 18067 18060 18068 18079
= 18061 13
spec 3408 5 3409
refl 159
law 18083
subst 18081 135 4032 18082 18084
subst 18063 17982 18060 18080 18085
subst 18062 159 18060 18086 18084
+ 6974 5
+ 5 127
+ 18089 17
= 18090 1
+ 1 135
+ 5 133
= 18093 8
refl 18092
law 18095
subst 18094 135 4032 18082 18096
+ 18089 1
= 18098 4871
spec 22 112 10483
spec 18099 5 18100
subst 18091 18092 18060 18097 18101
= 18058 42
refl 18046
law 18104
subst 18103 113 6974 17736 18105
subst 18059 18088 18060 18102 18106
subst 18059 18060 159 18087 18107
subst 18059 159 18 1810 18108
mp 18047 18057 18109
mp 114 18045 18110
intro 18111
mp 132 1810 18112
intro 18113
gen 18114
mp 162 1810 18115
intro 18116
dne 18117
intro 18118
gen 18119
gen 18120
gen 18121
mp 167 18044 18122
intro 18123
+ 2141 1
= 18125 146
imp 18126 89
all 18127
imp 18128 89
+ 3107 1
= 18130 2141
imp 18131 89
all 18132
imp 18133 89
+ 11110 3240
+ 2141 18135
= 18136 146
spec 18132 18135 1810
+ 4592 64
+ 3107 18139
= 18140 11600
= 1 10336
refl 980
law 18143
subst 18142 980 127 1810 18144
subst 9859 127 980 18145 9861
* 10336 5
+ 4592 18147
+ 3107 18148
* 10336 1
= 18149 18150
= 1 8715
refl 113
law 18153
subst 18152 113 17 1810 18154
subst 7882 17 113 18155 7884
= 18149 1
+ 11110 4604
+ 4591 18158
+ 64 18159
* 980 113
* 10336 8715
= 1 18162
= 18162 1
+ 5 225
* 18165 6974
+ 17 567
* 18167 18089
= 18168 1
+ 64 11110
+ 4591 4604
+ 18170 18171
+ 11134 4592
+ 4603 4637
+ 18173 18174
= 18175 1
+ 11110 18171
+ 64 18177
+ 4592 18174
+ 11134 18179
= 18180 11152
+ 4592 4616
+ 4603 12474
= 18182 18183
spec 13515 4591 13516
spec 18184 4604 18185
refl 18178
law 18187
subst 18181 18177 18159 18186 18188
+ 18173 1
+ 11134 12474
= 18190 18191
spec 11266 11110 11267
spec 18192 18171 18193
subst 18176 18178 18160 18189 18194
* 5 6974
* 225 6974
+ 18196 18197
* 17 18089
* 567 18089
+ 18199 18200
= 18201 1
+ 18170 18197
+ 18173 18200
= 18204 18190
= 18200 1
+ 4030 2141
+ 4581 3107
= 18208 1
+ 4591 2141
+ 4603 3107
= 18211 4616
spec 4736 112 4737
refl 18210
law 18214
subst 18212 2141 4604 18213 18215
+ 1 3107
= 18208 18217
refl 18207
law 18219
subst 18218 4030 4591 4755 18220
subst 18209 18210 18171 18216 18221
spec 4724 112 4910
subst 18206 18207 18171 18222 18223
refl 18203
law 18225
subst 18205 18197 18171 18224 18226
+ 1 18200
= 18201 18228
= 18199 1
+ 59 11110
+ 69 4592
= 18232 13339
refl 18231
law 18234
subst 18233 59 64 12530 18235
spec 10549 1 10550
spec 72 112 18237
subst 18230 18231 18170 18236 18238
refl 18198
law 18240
subst 18229 18196 18170 18239 18241
subst 18202 18203 18172 18227 18242
* 18167 1
+ 70 4578
= 18244 18245
* 135 1
+ 817 59
= 18247 18248
all 18249
spec 80 5 1810
spec 18250 225 18251
spec 18246 6974 18252
subst 18169 18198 18172 18243 18253
subst 18169 18172 18160 18195 18254
* 18165 113
* 18167 8715
= 18257 18244
refl 18256
law 18259
subst 18258 113 6974 17736 18260
* 1 8715
= 18162 18262
spec 2906 5 2907
refl 18161
law 18265
subst 18263 980 18165 18264 18266
subst 18164 18256 18166 18261 18267
subst 18164 18166 18160 18255 18268
subst 18163 18161 18160 18269 18266
+ 4591 11110
+ 64 18271
+ 4604 18272
+ 4603 4592
+ 11134 18274
+ 4637 18275
= 18276 1
+ 4604 18271
+ 64 18278
+ 4637 18274
+ 11134 18280
= 18281 11152
= 18280 1
+ 4604 11110
+ 4591 18284
+ 4637 4592
+ 4603 18286
= 18287 4616
+ 1 4637
= 4639 18289
spec 15 4604 1810
spec 18290 11110 18291
refl 18285
law 18293
subst 18288 18284 18158 18292 18294
+ 4637 4616
+ 4603 4639
= 18296 18297
* 225 515
+ 18299 8
+ 18299 1
+ 5 18301
= 18300 18302
all 18303
spec 34 4604 1810
spec 18304 4591 18305
spec 18298 11110 18306
subst 18283 18285 18159 18295 18307
refl 18279
law 18309
subst 18282 18278 18159 18308 18310
+ 4637 11152
+ 11134 4639
= 18312 18313
spec 18304 64 18305
spec 18314 18271 18315
subst 18277 18279 18160 18311 18316
* 980 1
+ 11110 18318
+ 4604 18319
+ 4637 18148
= 18321 4639
= 18148 1
+ 64 4591
+ 11110 18324
+ 11134 4603
+ 4592 18326
= 18327 1
+ 11110 4591
+ 64 18329
+ 4592 4603
+ 11134 18331
= 18332 11152
spec 13340 4591 13341
refl 18330
law 18335
subst 18333 18329 18271 18334 18336
+ 4592 11152
= 18338 18191
spec 13515 64 13516
spec 18339 4591 18340
subst 18328 18330 18272 18337 18341
= 18148 12474
= 18147 1
* 18165 1
* 18167 5
= 18346 1
+ 59 4030
+ 69 4581
= 18349 1
+ 64 4030
+ 11134 4581
= 18352 11152
refl 18351
law 18354
subst 18353 4030 4591 4755 18355
= 18349 10974
refl 18348
law 18358
subst 18357 59 64 12530 18359
subst 18350 18351 18324 18356 18360
spec 18246 1 18252
subst 18347 18348 18324 18361 18362
= 18147 64
refl 18318
law 18365
subst 18364 980 18165 18264 18366
subst 18344 18345 18324 18363 18367
refl 18319
law 18369
subst 18343 18318 18324 18368 18370
subst 18323 18325 18272 18342 18371
refl 18320
law 18373
subst 18322 18319 18272 18372 18374
+ 1 18148
= 18149 18376
+ 2141 18319
refl 18378
law 18379
subst 18377 2141 4604 18213 18380
subst 18157 18320 18273 18375 18381
subst 18157 18273 18160 18317 18382
subst 18157 18160 18161 18270 18383
subst 18151 113 17 18156 18384
subst 18141 980 127 18146 18385
mp 18137 18138 18386
intro 18387
mp 18134 1810 18388
intro 18389
gen 18390
mp 116 1810 18391
intro 18392
dne 18393
mp 18129 1810 18394
intro 18395
gen 18396
mp 131 1810 18397
intro 18398
dne 18399
intro 18400
intro 18401
gen 18402
gen 18403
gen 18404
gen 18405
mp 158 18124 18406
intro 18407
+ 1947 1
= 18409 133
imp 18410 89
all 18411
imp 18412 89
+ 567 127
+ 18414 1
= 18415 1947
imp 18416 89
all 18417
imp 18418 89
+ 1947 8
= 18420 133
spec 18417 8 1810
+ 18414 18
= 18423 6974
+ 10336 1
= 18423 18425
= 18423 1
+ 5 3942
+ 1 18428
+ 980 113
+ 10336 8715
= 1 18431
= 18431 1
+ 18165 6974
+ 18167 18089
= 18435 1
+ 1 3942
+ 5 18437
spec 32 3942 10765
+ 225 6974
+ 5 18440
+ 567 18089
+ 17 18442
= 18443 25
= 18442 1
+ 1 1947
+ 5 18414
= 18447 8
spec 2906 112 2907
refl 18446
law 18450
subst 18448 1947 3942 18449 18451
+ 567 8
+ 5 1868
= 18453 18454
spec 1875 1 1876
spec 18455 112 18456
subst 18445 18446 18437 18452 18457
refl 18441
law 18459
subst 18444 18440 18437 18458 18460
+ 18167 1
+ 17 1868
= 18462 18463
spec 10447 225 10448
spec 18464 6974 18465
subst 18436 18441 18438 18461 18466
subst 18436 18438 18429 18439 18467
+ 18165 113
+ 18167 8715
= 18470 18462
refl 18469
law 18472
subst 18471 113 6974 17736 18473
+ 1 8715
= 18431 18475
refl 18430
law 18477
subst 18476 980 18165 18264 18478
subst 18433 18469 18434 18474 18479
subst 18433 18434 18429 18468 18480
subst 18432 18430 18429 18481 18478
+ 3942 13
+ 4319 7886
= 18484 1
+ 1 18165
+ 112 18486
+ 5 18167
+ 127 18488
= 18489 1
+ 112 18165
+ 1 18491
+ 127 18167
+ 5 18493
= 18494 8
+ 127 25
= 18496 18075
spec 4384 5 4385
spec 18497 225 18498
refl 18492
law 18500
subst 18495 18491 18428 18499 18501
spec 4872 18165 10909
subst 18490 18492 18429 18502 18503
+ 225 13
+ 112 18505
+ 567 7886
+ 127 18507
= 18508 128
= 18507 1
+ 1 980
+ 5 10336
= 18512 8
refl 18511
law 18514
subst 18513 980 18165 18264 18515
spec 18455 5 18456
subst 18510 18511 18486 18516 18517
refl 18506
law 18519
subst 18509 18505 18486 18518 18520
+ 4319 1
+ 127 1868
= 18522 18523
spec 4399 225 4400
spec 18524 13 18525
subst 18485 18506 18487 18521 18526
subst 18485 18487 18429 18504 18527
+ 3942 8
+ 4319 18
= 18530 18522
refl 18529
law 18532
subst 18531 8 13 10709 18533
+ 1 18
= 18423 18535
refl 18420
law 18537
subst 18536 1947 3942 18449 18538
subst 18427 18529 18483 18534 18539
subst 18427 18483 18429 18528 18540
subst 18427 18429 18430 18482 18541
subst 18426 113 17 18156 18542
subst 18424 980 127 18146 18543
mp 18421 18422 18544
intro 18545
mp 18419 1810 18546
intro 18547
gen 18548
mp 116 1810 18549
intro 18550
dne 18551
mp 18413 1810 18552
intro 18553
gen 18554
mp 131 1810 18555
intro 18556
dne 18557
intro 18558
intro 18559
gen 18560
gen 18561
gen 18562
gen 18563
mp 145 18408 18564
intro 18565
= 4870 17
spec 14896 8 1810
+ 225 18
= 18569 1
= 18569 13
= 1 8584
subst 18572 8715 112 1810 8722
subst 12275 112 8715 18573 15395
+ 1 18089
+ 8584 5
= 1 18576
= 18576 1
+ 8907 5
= 18579 1
+ 5 3407
spec 32 127 10765
+ 17 980
= 18583 25
spec 3323 1 3324
refl 4871
law 18586
subst 18584 128 3407 18585 18587
+ 8907 1
+ 17 3321
= 18589 18590
spec 10447 127 10448
spec 18591 1 18592
subst 18580 4871 18581 18588 18593
subst 18580 18581 18575 18582 18594
= 18576 13
spec 3323 5 3324
refl 11199
law 18598
subst 18596 8715 18089 18597 18599
subst 18578 18098 18575 18595 18600
subst 18577 11199 18575 18601 18599
+ 127 13
+ 225 7886
= 18604 1
+ 5 8584
= 18606 8
refl 18475
law 18608
subst 18607 8715 18089 18597 18609
all 18455
spec 34 127 1810
spec 18611 1 18612
spec 4383 5 18613
subst 18605 18475 18575 18610 18614
= 18569 3321
refl 4870
law 18617
subst 18616 8 13 10709 18618
subst 18570 18603 18575 18615 18619
subst 18570 18575 11199 18602 18620
subst 18571 8715 112 18574 18621
subst 18570 113 17 18156 18622
mp 18567 18568 18623
intro 18624
mp 14898 1810 18625
intro 18626
gen 18627
mp 116 1810 18628
intro 18629
dne 18630
mp 10005 1810 18631
intro 18632
gen 18633
mp 116 1810 18634
intro 18635
dne 18636
intro 18637
intro 18638
gen 18639
gen 18640
gen 18641
mp 126 18566 18642
intro 18643
= 13049 1
spec 106 0 1810
= 13051 1
subst 18647 5 1 1810 13055
mp 18645 18646 18648
intro 18649
intro 18650
gen 18651
gen 18652
mp 111 18644 18653
intro 18654
= 1929 193
spec 100 51 1810
= 1 6
subst 18658 193 341 13093 17887
subst 13079 341 193 18659 13077
mp 18656 18657 18660
intro 18661
gen 18662
mp 103 18655 18663
intro 18664
spec 95 1 1810
spec 3 1 1810
mp 3 18666 18667
intro 18668
gen 18669
mp 98 18665 18670
intro 18671
= 5948 1
spec 90 0 1810
mp 18673 18674 13083
intro 18675
gen 18676
mp 93 18672 18677
intro 18678
* 69 193
* 5 193
* 17 18681
= 18680 18682
imp 84 18683
all 18684
* 59 0
* 1 0
* 5 18687
= 18686 18688
ind 84
* 69 0
= 18691 1
* 5 0
* 17 0
= 18694 70
= 1 18693
mul0 1
law 18697
refl 18687
law 18699
subst 18696 18687 0 18698 18700
refl 18693
law 18702
subst 18695 0 18687 18701 18703
= 1 18694
mul0 5
law 18706
subst 18705 18693 0 18707 18703
subst 14604 18693 18688 18704 18708
mul0 59
law 18710
subst 18692 0 18688 18709 18711
mp 18689 18690 18712
* 873 6
= 18714 1
+ 82 69
* 873 5
+ 18717 873
= 18718 1
+ 83 69
+ 13765 873
= 18721 1
+ 59 5
* 17 18723
+ 69 17
* 112 18725
= 18726 817
* 17 6
= 1 18728
mulS 5 1
law 18730
refl 18681
law 18732
subst 18729 18681 18723 18731 18733
refl 18724
law 18735
subst 18727 18723 18681 18734 18736
= 1 18726
+ 69 1
* 112 18739
+ 13765 817
= 18740 18741
spec 11330 59 11331
spec 18742 5 18743
subst 18738 18724 18720 18744 18736
subst 18722 18724 18682 18737 18745
= 18718 12829
refl 18716
law 18748
subst 18747 82 83 1810 18749
subst 18719 18720 18682 18746 18750
mulS 69 1
law 18752
subst 18715 18716 18682 18751 18753
intro 18754
gen 18755
mp 18685 18713 18756
gen 18757
gen 18758
mp 87 18679 18759
intro 18760
* 3388 5
= 18762 1
* 1 18
* 5 3388
= 18765 1
+ 12442 64
+ 11110 11134
= 18768 1
+ 70 64
+ 148 11134
+ 148 1
= 18771 18772
spec 66 1 1810
spec 65 5 18774
refl 18770
law 18776
subst 18773 64 59 18775 18777
+ 1 11134
= 18768 18779
spec 65 17 18774
refl 18767
law 18782
subst 18780 12442 70 18781 18783
subst 18769 18770 77 18778 18784
* 5 113
+ 11110 59
= 18786 18787
spec 73 17 10586
spec 18788 5 18789
subst 18766 18767 77 18785 18790
* 3388 1
* 1 3388
= 18792 18793
spec 66 18 1810
spec 18794 1 18795
subst 18763 18764 77 18791 18796
gen 18797
gen 18798
gen 18799
mp 81 18761 18800
intro 18801
* 17 17911
* 17 193
+ 69 18804
= 18803 18805
imp 72 18806
all 18807
* 5 5948
+ 59 18693
= 18809 18810
ind 72
* 17 13049
= 18813 1
= 69 1
+ 59 0
+ 69 0
= 18817 18739
refl 18816
law 18819
subst 18818 0 18693 18708 18820
= 1 18817
add0 59
law 18823
subst 18822 18816 59 18824 18820
subst 18815 18816 18810 18821 18825
= 18813 70
refl 18809
law 18828
subst 18827 5948 1 13083 18829
subst 18814 59 18810 18826 18830
mp 18811 18812 18831
* 112 17925
= 18833 1
* 17 9
* 112 395
= 18836 1
+ 68 17
+ 3391 112
= 18839 1
+ 71 17
+ 873 148
+ 18842 112
= 18843 1
+ 70 17
+ 69 18845
+ 148 112
+ 873 18847
+ 873 1
= 18848 18849
* 112 6
= 1 18851
mulS 17 1
law 18853
refl 18804
law 18855
subst 18852 18804 18845 18854 18856
refl 18846
law 18858
subst 18850 18845 18804 18857 18859
+ 18842 1
+ 873 18772
= 18861 18862
+ 1592 5
+ 18864 1
+ 1592 8
= 18865 18866
all 18867
spec 23 69 1810
spec 18868 70 18869
spec 18863 17 18870
subst 18844 18846 18805 18860 18871
= 18839 6974
refl 18838
law 18874
subst 18873 68 71 1810 18875
subst 18840 18841 18805 18872 18876
mulS 17 8
law 18878
subst 18837 18838 18805 18877 18879
= 18833 817
addS 5 1
law 18882
refl 18803
law 18884
subst 18881 17911 9 18883 18885
subst 18834 18835 18805 18880 18886
intro 18887
gen 18888
mp 18808 18832 18889
gen 18890
gen 18891
mp 75 18802 18892
intro 18893
= 18681 16449
imp 65 18895
all 18896
= 18687 48
ind 65
= 18693 1
* 0 5
= 1 18901
spec 49 1 1810
refl 48
law 18904
subst 18902 48 0 18903 18905
subst 18900 0 48 18906 18698
mp 18898 18899 18907
= 18728 1
= 18725 1
+ 64 5
* 6 17
= 1 18912
spec 62 1 1810
spec 61 5 18914
refl 16449
law 18916
subst 18913 16449 18911 18915 18917
= 18725 42
refl 18723
law 18920
subst 18919 59 64 1810 18921
subst 18910 18911 16449 18918 18922
subst 18909 18723 16449 18923 18731
intro 18924
gen 18925
mp 18897 18908 18926
gen 18927
mp 67 18894 18928
intro 18929
* 6 193
+ 18681 193
= 18931 18932
imp 61 18933
all 18934
+ 18687 0
= 16589 18936
ind 61
= 16593 1
+ 18693 0
= 1 18940
add0 18687
law 18942
refl 18936
law 18944
subst 18941 18936 18687 18943 18945
subst 14604 18687 18936 18946 18701
subst 18939 0 18936 18947 16597
mp 18937 18938 18948
* 168 6
= 18950 1
+ 13304 168
= 18952 1
+ 60 6
+ 69 5
+ 18955 168
= 18956 1
+ 60 5
s 18958
+ 18955 17
s 18960
= 18961 1
+ 18723 1
s 18963
+ 18725 5
s 18965
= 18966 1
+ 18723 193
+ 18725 6
= 18969 17913
refl 18968
law 18971
subst 18970 18723 18681 18734 18972
= 1 18969
addS 18723 1
law 18975
subst 18974 18968 18964 18976 18972
subst 18967 18968 18932 18973 18977
= 18961 193
+ 18955 1
+ 18739 5
= 18980 18981
+ 963 1
+ 18849 5
= 18983 18984
all 18985
spec 29 59 1810
spec 18986 1 18987
spec 18982 5 18988
refl 18959
law 18990
subst 18979 18958 18963 18989 18991
subst 18962 18964 18932 18978 18992
addS 60 5
law 18994
subst 18957 18959 18932 18993 18995
= 18952 17917
subst 18997 58 60 1810 16718
subst 18953 18954 18932 18996 18998
mulS 6 1
law 19000
subst 18951 16716 18932 18999 19001
intro 19002
gen 19003
mp 18935 18949 19004
gen 19005
mp 63 18930 19006
intro 19007
* 51 193
= 19009 193
imp 56 19010
all 19011
* 51 0
= 19013 0
ind 56
mul0 51
law 19016
mp 19014 19015 19017
* 51 6
= 19019 1
+ 55 51
+ 342 51
= 19022 1
+ 55 0
s 19024
+ 342 0
s 19026
= 19027 1
s 55
= 343 193
refl 19029
law 19031
subst 19030 55 1 1810 19032
= 19027 193
add0 55
law 19035
refl 19025
law 19037
subst 19034 19024 55 19036 19038
subst 19028 19029 193 19033 19039
addS 55 0
law 19041
subst 19023 19025 193 19040 19042
mulS 51 1
law 19044
subst 19020 19021 193 19043 19045
intro 19046
gen 19047
mp 19012 19018 19048
mp 57 19008 19049
intro 19050
= 10533 1
+ 18687 1
+ 18693 5
= 19054 1
= 19054 13
refl 19053
law 19057
subst 19056 18687 0 18698 19058
subst 19055 2 1 18667 19059
mulS 1 0
law 19061
subst 19052 19053 1 19060 19062
gen 19063
mp 54 19051 19064
intro 19065
* 0 193
= 19067 0
imp 49 19068
all 19069
* 0 0
= 19071 0
ind 49
mul0 0
law 19074
mp 19072 19073 19075
* 0 6
= 19077 1
+ 48 0
+ 18901 0
= 19080 1
add0 48
law 19082
subst 19081 48 0 1810 19083
mulS 0 1
law 19085
subst 19078 19079 0 19084 19086
intro 19087
gen 19088
mp 19070 19076 19089
mp 50 19066 19090
intro 19091
= 113 25
imp 19093 15231
= 128 8
= 127 5
imp 19095 19096
all 19097
spec 40 17 1810
spec 19098 5 19099
spec 19094 1 19100
= 135 1
= 4032 1
spec 14 5 13076
subst 19103 13 8 19104 1810
subst 19102 42 8 19105 18007
mp 36 19101 19106
intro 19107
gen 19108
gen 19109
gen 19110
mp 47 19092 19111
intro 19112
+ 17 193
= 19114 17911
imp 19115 37
imp 38 19116
all 19117
= 13049 5948
imp 19119 104
ind 38
subst 18647 5948 1 13083 1810
subst 9555 13049 1 19122 17930
intro 19123
mp 19120 19121 19124
= 17968 9
inj 25 8
law 19127
+ 112 6
= 19129 1
subst 19130 17911 9 18883 1810
= 1 19129
addS 17 1
law 19133
refl 19114
law 19135
subst 19132 19114 17968 19134 19136
subst 17970 19114 9 19131 19137
mp 19126 19128 19138
mp 36 1810 19139
intro 19140
intro 19141
gen 19142
mp 19118 19125 19143
gen 19144
gen 19145
mp 41 19113 19146
intro 19147
+ 112 18
= 19149 1
+ 3388 5
= 19151 1
+ 7886 1
+ 3405 1
= 19154 11179
spec 10447 17 10448
spec 19155 1 19156
= 19151 13
spec 8910 5 8911
refl 19
law 19160
subst 19158 18 7886 19159 19161
subst 19152 19153 31 19157 19162
= 1 19151
+ 3388 1
= 19165 11178
spec 11201 5 11202
spec 19166 1 19167
subst 19164 19 20 19168 19161
subst 19150 19 31 19163 19169
gen 19170
gen 19171
gen 19172
mp 35 19148 19173
intro 19174
+ 17 13
+ 135 17
= 1 19177
spec 11201 1 11202
spec 10446 5 19179
refl 26
law 19181
subst 19178 26 19176 19180 19182
= 19149 113
refl 20
law 19185
subst 19184 8 13 10709 19186
subst 19150 19176 26 19183 19187
subst 19152 20 26 19188 19168
gen 19189
gen 19190
gen 19191
mp 30 19175 19192
intro 19193
+ 18 193
+ 17 17911
= 19195 19196
imp 21 19197
all 19198
+ 8 0
+ 5 5948
= 19200 19201
ind 21
+ 18 0
= 19204 1
= 18 25
= 1 13049
refl 5948
law 19208
subst 19207 5948 1 13083 19209
subst 19206 1 5948 19210 15466
add0 8
law 19212
subst 19205 8 19201 19211 19213
mp 19202 19203 19214
+ 3388 6
= 19216 1
s 19
s 19151
= 19219 1
s 20
s 19149
= 19222 1
+ 17 9
+ 112 395
= 19225 113
= 1 17925
subst 19227 17911 9 18883 17941
refl 19224
law 19229
subst 19226 9 17911 19228 19230
= 1 19225
addS 17 8
law 19233
subst 19232 19224 19221 19234 19230
subst 19223 19224 19196 19231 19235
= 19219 193
refl 19218
law 19238
subst 19237 19 20 1810 19239
subst 19220 19221 19196 19236 19240
addS 18 1
law 19242
subst 19217 19218 19196 19241 19243
intro 19244
gen 19245
mp 19199 19215 19246
gen 19247
gen 19248
mp 24 19194 19249
intro 19250
= 17911 13019
imp 14 19252
all 19253
= 5948 2
ind 14
+ 0 5
= 1 19257
refl 2
law 19259
subst 19258 2 1 18667 19260
subst 18645 1 2 19261 13083
mp 19255 19256 19262
= 395 1
s 13
= 1 13022
spec 11 1 1810
spec 10 5 19267
subst 19266 13019 19265 19268 13095
= 395 193
refl 9
law 19271
subst 19270 8 13 1810 19272
subst 19264 19265 13019 19269 19273
subst 17926 9 13019 19274 18883
intro 19275
gen 19276
mp 19254 19263 19277
gen 19278
mp 16 19251 19279
intro 19280
+ 6 193
s 17911
= 19282 19283
imp 10 19284
all 19285
+ 193 0
= 19287 13080
ind 10
+ 6 0
= 19290 1
subst 17862 1 5948 19210 17887
add0 193
law 19293
subst 19291 193 13080 19292 19294
mp 19288 19289 19295
+ 168 6
= 19297 1
s 7
s 13025
= 19300 1
s 9
s 395
= 19303 193
refl 19302
law 19305
subst 19304 9 17911 19228 19306
= 19300 193
refl 19299
law 19309
subst 19308 7 9 1810 19310
subst 19301 19302 19283 19307 19311
addS 6 1
law 19313
subst 19298 19299 19283 19312 19314
intro 19315
gen 19316
mp 19286 19296 19317
gen 19318
mp 12 19281 19319
intro 19320
+ 0 193
= 19322 193
imp 3 19323
all 19324
+ 0 0
= 19326 0
ind 3
add0 0
law 19329
mp 19327 19328 19330
+ 0 6
= 19332 1
s 2
s 19257
= 19335 193
refl 19334
law 19337
subst 19336 2 1 1810 19338
addS 0 1
law 19340
subst 19333 19334 193 19339 19341
intro 19342
gen 19343
mp 19325 19331 19344
mp 4 19321 19345"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = ((n0 + n1) + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = ((n3 * n4) + (n5 * n6))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = ((n0 + n1) + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((n0 + n1) + (Nat.succ 0))) * n8))) + n2))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n4))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = (n1 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) + n6))))))))) → (n2 = ((n3 * n4) + (n5 * n6))))))))))))))) :=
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
